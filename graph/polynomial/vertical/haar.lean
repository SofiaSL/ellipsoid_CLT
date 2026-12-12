import graph.projected.identity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fintype
import graph.gaussian.centered_quadratic_moment
import graph.lifted_inverse_energy_event
import graph.offdiag.graph_terminal_decay
import Mathlib.Analysis.Convex.Integral

/-!
# Haar

This module collects the following parts, each in its own section:

- `haar`: A right-invariant probability law on real coordinate rotations
- `haar_orbit`: Averaging a symmetric matrix of rank at most k over k conjugates
- `haar_wishart`: Laplace domination of a random coordinate subspace by Gaussian Wishart
-/

/-! ## `haar` -/

section

/-! # A right-invariant probability law on real coordinate rotations -/
open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.SchurRotation
open ProjectedIdentityRotation
variable {d : ℕ}

instance compact_rotation : CompactSpace (Rotation d) := by
  apply isCompact_iff_compactSpace.mp
  let Q : Set (Mat d) := {M | M * Mᵀ = 1}
  have hQ : IsClosed Q := isClosed_eq (by fun_prop) continuous_const
  have hbox : IsCompact (Set.univ.pi (fun _ : Fin d=>Set.univ.pi (fun _ : Fin d=>Set.Icc (-1:ℝ) 1))) :=
    isCompact_univ_pi fun _=>isCompact_univ_pi fun _=>isCompact_Icc
  apply hbox.of_isClosed_subset ?_ ?_
  · have he : (↑(Rotation d) : Set (Mat d))=Q := Set.ext (fun M=>Matrix.mem_orthogonalGroup_iff ..)
    rwa [he]
  · intro M hM i _ j _
    have h := congrArg (fun A : Mat d=>A i i) ((Matrix.mem_orthogonalGroup_iff ..).mp hM)
    change (∑a,M i a*M i a)=(1:Mat d) i i at h
    rw [Matrix.one_apply_eq] at h
    have hs := Finset.single_le_sum (f:=fun j=>M i j*M i j) (fun j _=>mul_self_nonneg (M i j)) (Finset.mem_univ j)
    apply abs_le.mp
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,one_pow,pow_two]
    exact hs.trans h.le

private def rotationSpace (d : ℕ) : TopologicalSpace.PositiveCompacts (Rotation d) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

noncomputable def haarRotation (d : ℕ) : Measure (Rotation d) := (Measure.haarMeasure (rotationSpace d)).inv

instance haarRotation_right : (haarRotation d).IsMulRightInvariant := inferInstanceAs (Measure.haarMeasure _).inv.IsMulRightInvariant

instance haarRotation_probability : IsProbabilityMeasure (haarRotation d) where
  measure_univ := by
    rw [haarRotation,Measure.inv_apply]
    rw [Set.inv_univ]
    exact Measure.haarMeasure_self (K₀:=rotationSpace d)

def permRotation (π : Equiv.Perm (Fin d)) : Rotation d :=
  ⟨π.permMatrix ℝ, by
    rw [Matrix.mem_orthogonalGroup_iff,Matrix.transpose_permMatrix,←Matrix.permMatrix_mul,
      inv_mul_cancel,Matrix.permMatrix_one]⟩

theorem conjugate_permRotation (π : Equiv.Perm (Fin d)) (x : Fin d→ℝ) :
    conjugate (permRotation π) (diagonal x)=diagonal (x ∘ π) := by
  ext i j
  simp [conjugate,permRotation,Matrix.mul_apply,Matrix.diagonal_apply,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply]
  rw [Finset.sum_eq_single (π i)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem conjugate_comp (U V : Rotation d) (A : Mat d) :
    conjugate U (conjugate V A) = conjugate (U*V) A := by
  change (U:Mat d)*((V:Mat d)*A*(V:Mat d)ᵀ)*(U:Mat d)ᵀ=((U:Mat d)*(V:Mat d))*A*((U:Mat d)*(V:Mat d))ᵀ
  rw [Matrix.transpose_mul];simp only [Matrix.mul_assoc]

end EllipsoidFitting.Graph.SchurRotation

end

/-! ## `haar_orbit` -/

section

/-! # Averaging a symmetric matrix of rank at most k over k conjugates -/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.SchurRotation
open ProjectedIdentityRotation
variable {d : ℕ}

/-- Orthogonal projection onto the coordinates in the indicated set. -/
noncomputable def subsetProjection (S : Finset (Fin d)) : Mat d :=
  diagonal (fun i=>if i∈S then 1 else 0)

private theorem align_spectrum (W : Mat d) (hs : W.IsSymm) (S : Finset (Fin d)) (hr : W.rank≤ S.card) :
    ∃ (U : Rotation d) (a : Fin d→ℝ), conjugate U W=diagonal a ∧ (∀i∉S,a i=0) ∧ ∑i,a i=W.trace := by
  let H := Matrix.isHermitian_iff_isSymm.mpr hs
  let V : Rotation d := H.eigenvectorUnitary
  let a : Fin d→ℝ := H.eigenvalues
  have hd : W=conjugate V (diagonal a) := by
    have he := H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at he
    exact he
  have he : conjugate V⁻¹ W=diagonal a := by
    rw [hd,conjugate_comp,inv_mul_cancel];simp [conjugate]
  have hcard : (Finset.univ.filter (fun i=>a i≠0)).card≤ S.card := by
    have h : (diagonal a).rank≤ W.rank := by
      rw [←he]
      exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)
    simpa only [Matrix.rank_diagonal,Fintype.card_subtype] using h.trans hr
  obtain ⟨T,hsub,_,hsize⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hcard (Finset.card_le_univ S)
  let e : (↥S) ≃ (↥T) := Fintype.equivOfCardEq (by simp only [Fintype.card_coe];omega)
  let π := e.extendSubtype
  let b := a ∘ π
  refine ⟨permRotation π*V⁻¹,b,?_,?_,?_⟩
  · rw [←conjugate_comp,he,conjugate_permRotation]
  · intro i hi
    have ht : π i ∉T := e.extendSubtype_not_mem i hi
    by_contra hn
    exact ht (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  · change ∑i,a (π i)=W.trace
    rw [Equiv.sum_comp π a,hd,trace_conjugate,Matrix.trace_diagonal]

/-- The trace projector is the average of k actual orthogonal conjugates of W.
Only W in this deterministic statement enters the choice of eigenbasis. -/
theorem subset_orbit_sum (W : Mat d) (hs : W.IsSymm) (S : Finset (Fin d)) (hk : 0< S.card)
    (hr : W.rank≤ S.card) :
    ∃V : Fin S.card→ Rotation d,(∑j,conjugate (V j) W)=W.trace • subsetProjection S := by
  obtain ⟨U,a,hU,ha,htrace⟩ := align_spectrum W hs S hr
  let : NeZero S.card := ⟨hk.ne'⟩
  let e : Fin S.card ≃ (↥S) := (Fintype.equivFinOfCardEq (by simp : Fintype.card (↥S)=S.card)).symm
  let π (j : Fin S.card) := (Equiv.addRight j).extendDomain e
  refine ⟨fun j=>permRotation (π j)*U,?_⟩
  simp_rw [←conjugate_comp,hU,conjugate_permRotation]
  ext i l
  by_cases hil : i=l
  · subst l
    simp only [Matrix.sum_apply,Matrix.diagonal_apply_eq,subsetProjection,Matrix.smul_apply,smul_eq_mul,Function.comp_apply]
    by_cases hi : i∈S
    · rw [ite_eq_left hi,mul_one,←htrace]
      let z : Fin S.card := e.symm ⟨i,hi⟩
      have hz : (e z).val=i := congrArg Subtype.val (e.apply_symm_apply _)
      have hj (j : Fin S.card) : π j i=(e (z+j)).val := by
        rw [←hz,Equiv.Perm.extendDomain_apply_image];rfl
      simp_rw [hj]
      have hc := Equiv.sum_comp (Equiv.addLeft z) (fun r=>a (e r).val)
      change ∑j,a (e (z+j)).val=∑j,a (e j).val at hc
      rw [hc,Equiv.sum_comp e (fun r=>a r.val)]
      change ∑j : (↥S),a j.val=∑j,a j
      rw [Finset.sum_coe_sort S]
      exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hn=>ha i hn)
    · rw [ite_eq_right hi,mul_zero]
      exact Finset.sum_eq_zero fun j _=>by rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hi,ha i hi]
  · simp only [Matrix.sum_apply,Matrix.diagonal_apply_ne _ hil,subsetProjection,Matrix.smul_apply,smul_zero,Finset.sum_const_zero]

end EllipsoidFitting.Graph.SchurRotation

end

/-! ## `haar_wishart` -/

section

/-! # Laplace domination of a random coordinate subspace by Gaussian Wishart -/
open Matrix MeasureTheory
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.SchurRotation
open ProjectedIdentityRotation CompressedLiftGram
variable {d : ℕ}

noncomputable def orbitTest (F : Mat d) (t : ℝ) (U : Rotation d) (M : Mat d) : ℝ :=
  t*frobInner F (conjugate U M)

@[fun_prop] theorem continuous_orbitTest (F : Mat d) (t : ℝ) :
    Continuous (fun p : Rotation d × Mat d=>orbitTest F t p.1 p.2) := by
  unfold orbitTest conjugate
  simp only [frobInner_eq_sum]
  fun_prop

private theorem orbitTest_continuous_on {α : Type*} [TopologicalSpace α] (F : Mat d) (t : ℝ)
    (U : α→ Rotation d) (M : α→ Mat d) (hU : Continuous U) (hM : Continuous M) :
    Continuous (fun x=>orbitTest F t (U x) (M x)) := by
  unfold orbitTest conjugate
  simp only [frobInner_eq_sum]
  fun_prop

private theorem orbitTest_smul (F : Mat d) (t : ℝ) (U : Rotation d) (M : Mat d) (a : ℝ) :
    orbitTest F t U (a • M)=a*orbitTest F t U M := by
  simp only [orbitTest,conjugate_smul,frobInner_comm F,frobInner_smul_left]
  ring

private theorem orbitTest_sum {n : ℕ} (F : Mat d) (t : ℝ) (U : Rotation d) (M : Fin n→ Mat d) :
    orbitTest F t U (∑i,M i)=∑i,orbitTest F t U (M i) := by
  simp only [orbitTest,conjugate,Matrix.sum_mul,frobInner_eq_sum,Matrix.sum_apply,Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem exponential_orbit_le (η : Measure (Rotation d)) [η.IsMulRightInvariant]
    [IsProbabilityMeasure η] (F : Mat d) (t : ℝ) (W : Mat d) (hs : W.IsSymm) (S : Finset (Fin d))
    (hk : 0< S.card) (hr : W.rank≤ S.card) :
    (∫⁻U,ENNReal.ofReal (Real.exp (W.trace/(S.card:ℝ)*orbitTest F t U (subsetProjection S))) ∂η) ≤
      ∫⁻U,ENNReal.ofReal (Real.exp (orbitTest F t U W)) ∂η := by
  obtain ⟨V,hV⟩ := subset_orbit_sum W hs S hk hr
  let a : ℝ := (S.card:ℝ)⁻¹
  have hk0 : (0:ℝ)< S.card := Nat.cast_pos.mpr hk
  have ha : 0≤ a := (inv_pos.mpr hk0).le
  have hsum : ∑j : Fin S.card,a=1 := by simp [a,hk0.ne']
  let f (U : Rotation d) := Real.exp (orbitTest F t U W)
  have hf : Measurable f := (Real.continuous_exp.comp ((continuous_orbitTest F t).comp (continuous_id.prodMk continuous_const))).measurable
  have hI (U : Rotation d) :
      Real.exp (W.trace/(S.card:ℝ)*orbitTest F t U (subsetProjection S)) ≤ ∑j,a*f (U*V j) := by
    have h := congrArg (orbitTest F t U) hV
    rw [orbitTest_sum,orbitTest_smul] at h
    have hj j : orbitTest F t U (conjugate (V j) W)=orbitTest F t (U*V j) W := by
      simp only [orbitTest,conjugate_comp]
    simp_rw [hj] at h
    have he : W.trace/(S.card:ℝ)*orbitTest F t U (subsetProjection S)=
        ∑j : Fin S.card,a • orbitTest F t (U*V j) W := by
      simp only [smul_eq_mul,←Finset.mul_sum,h,a];ring
    rw [he]
    exact convexOn_exp.map_sum_le (fun _ _=>ha) hsum (fun _ _=>Set.mem_univ _)
  apply (lintegral_mono (fun U=>ENNReal.ofReal_le_ofReal (hI U))).trans_eq
  have he (U : Rotation d) : ENNReal.ofReal (∑j,a*f (U*V j))=∑j,ENNReal.ofReal a*ENNReal.ofReal (f (U*V j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg ha (show 0≤ f (U*V j) from (Real.exp_pos _).le))]
    simp only [ENNReal.ofReal_mul ha]
  simp_rw [he]
  rw [lintegral_finsetSum (f:=fun j U=>ENNReal.ofReal a*ENNReal.ofReal (f (U*V j))) _ (fun j _=>measurable_const.mul (ENNReal.measurable_ofReal.comp
    (hf.comp (measurable_mul_const (V j)))))]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_mul_right_eq_self (fun U=>ENNReal.ofReal (f U))]
  rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>ha),hsum,ENNReal.ofReal_one,one_mul]

private theorem jensen_exp_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α→ℝ} (hg : Integrable g μ) :
    ENNReal.ofReal (Real.exp (∫x,g x ∂μ))≤∫⁻x,ENNReal.ofReal (Real.exp (g x)) ∂μ := by
  let f := fun x=>Real.exp (g x)
  have hm : AEStronglyMeasurable f μ := Real.continuous_exp.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hn : 0≤ᵐ[μ] f := .of_forall fun _=>(Real.exp_pos _).le
  by_cases hi : Integrable f μ
  · rw [←ofReal_integral_eq_lintegral_ofReal hi hn]
    exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _=>Set.mem_univ _) hg hi)
  · have he : (∫⁻x,ENNReal.ofReal (f x) ∂μ)=∞ := not_ne_iff.mp (fun h=>hi ((lintegral_ofReal_ne_top_iff_integrable hm hn).mp h))
    rw [he]
    exact le_top

private noncomputable def wishart {k : ℕ} (x : Fin k→ Fin d→ℝ) : Mat d := liftMap x 1

private theorem wishart_eq_product {k : ℕ} (x : Matrix (Fin k) (Fin d) ℝ) :
    wishart x=xᵀ*x := by
  ext i j
  simp [wishart,liftMap,Matrix.mul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Matrix.transpose_apply]

private theorem wishart_trace {k : ℕ} (x : Fin k→ Fin d→ℝ) : (wishart x).trace=VerticalInverse.sampleSquaredNormSum x := by
  rw [wishart_eq_product (show Matrix (Fin k) (Fin d) ℝ from x)]
  change (∑i,∑j,x j i*x j i)=∑j,∑i,x j i*x j i
  exact Finset.sum_comm

private theorem wishart_test {k : ℕ} (F : Mat d) (x : Fin k→ Fin d→ℝ) :
    frobInner F (wishart x)=∑r,x r ⬝ᵥ (F *ᵥ x r) := by
  rw [wishart,frobInner_liftMap_right]
  simp [dotProduct,constraintMap_apply,Matrix.mulVec]

/-- No measurable eigenbasis choice is used. Finite orbit averaging is applied only
at a fixed Gaussian matrix, and its scalar trace is then integrated. -/
theorem haar_wishart_laplace_le (hd : 0< d) (F : Mat d) (t : ℝ) (S : Finset (Fin d)) :
    (∫⁻U,ENNReal.ofReal (Real.exp (orbitTest F t U (subsetProjection S))) ∂haarRotation d) ≤
      ∫⁻x : Fin S.card→ Fin d→ℝ,ENNReal.ofReal (Real.exp (t*∑r,x r ⬝ᵥ (F *ᵥ x r))) ∂gaussianSample d S.card := by
  by_cases hk : S.card=0
  · have hP : subsetProjection S=0 := by rw [Finset.card_eq_zero.mp hk];simp [subsetProjection]
    have hs (x : Fin S.card→ Fin d→ℝ) : (∑r,x r ⬝ᵥ (F *ᵥ x r))=0 := Finset.sum_eq_zero fun i _=>False.elim (by have h:=i.isLt;omega)
    simp_rw [hs,hP]
    simp [orbitTest,conjugate,frobInner_eq_sum]
  have hk0 : 0< S.card := Nat.pos_of_ne_zero hk
  let k := S.card
  let η := haarRotation d
  let μ := gaussianSample d k
  let W (x : Fin k→ Fin d→ℝ) := wishart x
  let g (U : Rotation d) (x : Fin k→ Fin d→ℝ) := (W x).trace/(k:ℝ)*orbitTest F t U (subsetProjection S)
  let f (U : Rotation d) (x : Fin k→ Fin d→ℝ) := orbitTest F t U (W x)
  let E (s : ℝ) := ENNReal.ofReal (Real.exp s)
  have hE : Measurable E := ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
  have cW : Continuous W := by change Continuous (fun x : Matrix (Fin k) (Fin d) ℝ=>wishart x);simp_rw [wishart_eq_product];fun_prop
  have cg : Continuous (Function.uncurry g) := by
    change Continuous (fun q : Rotation d × (Fin k→ Fin d→ℝ)=> (W q.2).trace/(k:ℝ)*orbitTest F t q.1 (subsetProjection S))
    apply Continuous.mul
    · exact (cW.comp continuous_snd).matrix_trace.div_const _
    · exact orbitTest_continuous_on F t Prod.fst (fun _=>subsetProjection S) continuous_fst continuous_const
  have cf : Continuous (Function.uncurry f) :=
    orbitTest_continuous_on F t Prod.fst (fun p=>W p.2) continuous_fst (cW.comp continuous_snd)
  have hW (x : Fin k→ Fin d→ℝ) : (W x).IsSymm := by change (liftMap x 1).IsSymm;exact liftMap_isSymm x 1
  have hr (x : Fin k→ Fin d→ℝ) : (W x).rank≤ k := by
    let A : Matrix (Fin k) (Fin d) ℝ := x
    rw [show W x=Aᵀ*A from wishart_eq_product A]
    simpa only [Fintype.card_fin] using (Matrix.rank_mul_le_right Aᵀ A).trans (Matrix.rank_le_card_height A)
  calc
    _ ≤ ∫⁻U,∫⁻x,E (g U x) ∂μ ∂η := lintegral_mono fun U=>by
      have htr := (VerticalInverse.sampleSquaredNormSum_isPolyFn (d:=d) (m:=k)).integrable
      have hi : Integrable (g U) μ := by
        change Integrable (fun x=> (wishart x).trace/(k:ℝ)*_) μ
        simp_rw [wishart_trace]
        exact (htr.div_const _).mul_const _
      have he : ∫x,g U x ∂μ=orbitTest F t U (subsetProjection S) := by
        change (∫x : Fin k→ Fin d→ℝ,(wishart x).trace/(k:ℝ)*_ ∂gaussianSample d k)=_
        simp_rw [wishart_trace]
        rw [integral_mul_const,integral_div,VerticalInverse.integral_sampleSquaredNormSum hd,div_self (Nat.cast_ne_zero.mpr hk),one_mul]
      exact he ▸ jensen_exp_lintegral hi
    _ = ∫⁻x,∫⁻U,E (g U x) ∂η ∂μ := lintegral_lintegral_swap (f:=fun U x=>E (g U x)) (hE.comp cg.measurable).aemeasurable
    _ ≤ ∫⁻x,∫⁻U,E (f U x) ∂η ∂μ := lintegral_mono fun x=>exponential_orbit_le η F t (W x) (hW x) S hk0 (hr x)
    _ = ∫⁻U,∫⁻x,E (f U x) ∂μ ∂η := (lintegral_lintegral_swap (f:=fun U x=>E (f U x)) (hE.comp cf.measurable).aemeasurable).symm
    _ = _ := by
      have he (U : Rotation d) : (∫⁻x,E (f U x) ∂μ)=(∫⁻x : Fin k→ Fin d→ℝ,E (t*∑r,x r ⬝ᵥ (F *ᵥ x r)) ∂μ) := by
        let Q (x : Fin k→ Fin d→ℝ) := E (t*∑r,x r ⬝ᵥ (F *ᵥ x r))
        have hQ : Measurable Q := hE.comp (by unfold dotProduct Matrix.mulVec;fun_prop)
        have hz (x) : E (f U x)=Q (rotateSample U x) := by
          change E (t*frobInner F (conjugate U (liftMap x 1)))=_
          rw [←liftMap_rotate,←show wishart (rotateSample U x)=liftMap (rotateSample U x) 1 from rfl,wishart_test]
        simp_rw [hz]
        exact (gaussianSample_measurePreserving_rotate U).lintegral_comp hQ
      simp_rw [he]
      simp [η,μ,k,E]

end EllipsoidFitting.Graph.SchurRotation

end
