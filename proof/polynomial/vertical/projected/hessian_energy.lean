import proof.polynomial.vertical.single
import graph.vertical.initial.derivative.divergence
import proof.vertical.long_single_initial_used_source_moment
import proof.polynomial.vertical.projected.row_deletion
import proof.initial.pair_lambda_coordinates
import proof.vertical.long_single_initial_root_moment
import proof.polynomial.angular
import graph.polynomial.vertical.recurrent_normal

/-!
# Hessian energy

This module collects the following parts, each in its own section:

- `creation`: Mixed contractions of the signed single-coordinate creation
- `fresh`: The normalized Hessian as a genuinely fresh quadratic measurement
- `hessian_energy`: Squared energy of the pure annihilation branch on the signed exclusive source
-/

/-! ## `creation` -/

section

/-! # Mixed contractions of the signed single-coordinate creation

The two- and four-creation sectors have different Hermite degrees. Their
orthogonality lets the mixed contraction use the energy of their signed sum.
-/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open GaussianPolynomialEnergy GaussianGraphEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  VerticalLongNormalOccupied DoubleHitMoments SingleHitMoments DoubleHit UsedBoundaryMoments

variable {d m : ℕ}

private theorem number_chaos {N : ℕ} {P : SamplePoly d m} (h : P ∈ chaosSubmodule d N) :
    numberOperator P=(N:ℝ) • P := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,hn,rfl⟩ := hx
    simpa only [hermiteTensorPolynomial,Function.Embedding.refl_apply,←Nat.cast_sum,hn] using
      numberOperator_hermite_product (d:=d) (Function.Embedding.refl (Fin m × Fin d)) n Finset.univ
  | zero => simpa only [map_zero,smul_zero] using numberOperator_C (d:=d) (m:=m) 0
  | add x y hx hy h1 h2 => rw [numberOperator_add,h1,h2,smul_add]
  | smul a x hx h => rw [numberOperator_smul,h,smul_comm]

private theorem orthogonal_chaos {N L : ℕ} (hne : N≠L) {P Q : SamplePoly d m}
    (hp : P∈chaosSubmodule d N) (hq : Q∈chaosSubmodule d L) :
    expectation d m (P*Q)=0 := by
  have h : expectation d m (P*numberOperator Q)=expectation d m (Q*numberOperator P) := by
    simp only [expectation_mul_numberOperator]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  rw [number_chaos hp,number_chaos hq,mul_smul_comm,mul_smul_comm,map_smul,map_smul,mul_comm Q P] at h
  simp only [smul_eq_mul] at h
  have hh : ((N:ℝ)-L)*expectation d m (P*Q)=0 := by linarith only [h]
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))

theorem energy_add_orthogonal {B : Type*} [Fintype B] {N L : ℕ} (hne : N≠L)
    {P Q : B → SamplePoly d m} (hP : ∀b,P b∈chaosSubmodule d N) (hQ : ∀b,Q b∈chaosSubmodule d L) :
    fieldEnergy (fun b => P b+Q b) = fieldEnergy P+fieldEnergy Q := by
  simp only [fieldEnergy,hilbertEnergyPolynomial,map_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [add_sq,map_add,map_add,show (2:SamplePoly d m)*P b*Q b=(2:ℝ) • (P b*Q b) by
    simp only [two_smul, two_mul,add_mul]]
  rw [map_smul,orthogonal_chaos hne (hP b) (hQ b),smul_zero,add_zero]

theorem created_sector_mem {N : ℕ} (hN : 1≤ N) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b,K a b∈chaosSubmodule d N) (a b : Fin d) :
    singleFourthPolynomial K a b∈chaosSubmodule d (N+4) ∧
    singleSecondPolynomial K a b∈chaosSubmodule d (N+2) := by
  have hmask (r : Fin m) (i u w : Fin d) : singleMaskLinear r i (K u w)∈chaosSubmodule d N := by
    rw [←nativeSingleCoefficient_apply (b:=b)]
    exact nativeSingleCoefficient_mem N hN K hK _ _ _ _ _
  rw [singleFourthPolynomial_eq_rows,singleSecondPolynomial_eq_rows]
  by_cases hab : a=b
  · simp only [hab,ite_true]
    exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  simp only [ite_eq_right hab]
  constructor
  · apply Submodule.sum_mem
    intro r _
    change (∑u : Fin d,∑w : Fin d,_)∈_
    apply Submodule.sum_mem
    intro u _
    apply Submodule.sum_mem
    intro w _
    exact creation_mem_chaosSubmodule _ _ _ (creation_mem_chaosSubmodule _ _ _
      (creation_mem_chaosSubmodule _ _ _ (creation_mem_chaosSubmodule _ _ _ (hmask _ _ _ _) _) _) _) _
  · apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro r _
    simp only [oneSecondRow,LinearMap.coe_mk,AddHom.coe_mk]
    repeat' apply Submodule.add_mem
    all_goals apply Submodule.sum_mem; intro u _
    all_goals exact creation_mem_chaosSubmodule _ _ _ (creation_mem_chaosSubmodule _ _ _ (hmask _ _ _ _) _) _

noncomputable def mixedCoordinates (K : PolyMat (Fin m × Fin d) d) : Fin m → SamplePoly d m :=
  initialDerivativeCoordinatesPolynomial (fun ij => K ij.1 ij.2)

theorem mixed_add (A B : PolyMat (Fin m × Fin d) d) :
    mixedCoordinates (A+B)=mixedCoordinates A+mixedCoordinates B := by
  funext r
  simp only [mixedCoordinates,initialDerivativeCoordinatesPolynomial,Matrix.add_apply,map_add,
    Pi.add_apply,Finset.sum_add_distrib,smul_add]
  abel

/-- After the first fresh hit, a mixed contraction of its actual measurement
loses one inverse dimension relative to the entire first-hit squared energy. -/
theorem mixed_created_energy {N : ℕ} (hd : 0< d) (hN : 1≤ N) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b,K a b∈chaosSubmodule d N) :
    fieldEnergy (mixedCoordinates (jointCreatedOperator K)) ≤
      (256*(N+5:ℝ)^2/d)*fieldEnergy (fun ij : Fin d × Fin d => jointCreatedOperator K ij.1 ij.2) := by
  let A := singleFourthPolynomial K+(singleFourthPolynomial K)ᵀ
  let B := singleSecondPolynomial K+(singleSecondPolynomial K)ᵀ
  have he : jointCreatedOperator K=A+B := by
    rw [jointCreatedOperator_eq_single_add_transpose]
    simp only [singleCreatedPolynomial,Matrix.transpose_add,A,B]
    abel
  have hA (ij : Fin d × Fin d) : A ij.1 ij.2∈chaosSubmodule d (N+4) :=
    Submodule.add_mem _ (created_sector_mem hN K hK _ _).1 (created_sector_mem hN K hK _ _).1
  have hB (ij : Fin d × Fin d) : B ij.1 ij.2∈chaosSubmodule d (N+2) :=
    Submodule.add_mem _ (created_sector_mem hN K hK _ _).2 (created_sector_mem hN K hK _ _).2
  have ha := initialDerivativeCoordinatesPolynomial_moment_le_divergence hd (N+4) _ hA 1
  have hb := initialDerivativeCoordinatesPolynomial_moment_le_divergence hd (N+2) _ hB 1
  simp only [Nat.cast_one,pow_one,mul_one,Nat.cast_add,Nat.cast_ofNat] at ha hb
  let C := 128*(N+5:ℝ)^2/d
  have ha' : fieldEnergy (mixedCoordinates A) ≤ C*fieldEnergy (fun ij : Fin d × Fin d => A ij.1 ij.2) := by
    simpa only [mixedCoordinates,C,show (N:ℝ)+4+1=N+5 by ring] using ha
  have hb' : fieldEnergy (mixedCoordinates B) ≤ C*fieldEnergy (fun ij : Fin d × Fin d => B ij.1 ij.2) := by
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (fieldEnergy_nonneg _)
    dsimp only [C]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity) (by linarith)
  rw [he,mixed_add]
  change fieldEnergy (fun r => mixedCoordinates A r+mixedCoordinates B r) ≤
    _*fieldEnergy (fun ij : Fin d × Fin d => A ij.1 ij.2+B ij.1 ij.2)
  rw [energy_add_orthogonal (by omega : N+4≠N+2) hA hB]
  apply ((fieldEnergy_add _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by norm_num))).trans_eq
  dsimp only [C]
  ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `fresh` -/

section

/-! # The normalized Hessian as a genuinely fresh quadratic measurement -/
open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening FreshQuadraticGate
  VerticalLongFiniteCoefficients VerticalTailVariance HorizontalSpaceSupport
variable {d n m : ℕ}

private theorem fresh_constraint_eval (τ : FramedShape) (v : Fin (n+1) → Fin d → ℝ) (r : Fin (n+1)) :
    MvPolynomial.eval (fun x => v x.1 x.2) (freshConstraintPolynomial τ r) =
      freshQuadratic (fun t : Fin n → Fin d → ℝ => τ.toShape.matrix t) r v := by
  rw [←rootPairFreshSampleWeight_eq_deleted_quadratic,rootPairFreshSampleWeight_eq_sourceFresh]
  simp only [freshConstraintPolynomial,sourceFreshSampleWeight,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : r∈Set.range s
  · simp only [h,not_true_eq_false,ite_false,map_zero,Finset.sum_const_zero]
  · simp only [h,not_false_eq_true,ite_true,map_mul,MvPolynomial.eval_X,sourceLabelPolynomial_eval]
    rfl

/-- Delete exactly the measured row before evaluating the same signed matrix.
At variance 1/d, its unconditional second moment is 2/d² times the passive
Frobenius energy. -/
theorem deleted_quadratic_energy
    (Y : (Fin n → Fin d → ℝ) → Mat d) (hY : Measurable Y) (hs : ∀v,(Y v).IsSymm)
    (ht : ∀v,(Y v).trace=0) (r : Fin (n+1))
    (hi : Integrable (fun v => (freshQuadratic Y r v)^2) (gaussianSample d (n+1))) :
    (∫v,(freshQuadratic Y r v)^2 ∂gaussianSample d (n+1)) =
      (2/(d:ℝ)^2)*(∫t,frobInner (Y t) (Y t) ∂gaussianSample d n) := by
  let f := fun v => (freshQuadratic Y r v)^2
  have hf : Measurable f := (measurable_freshQuadratic Y hY r).pow_const 2
  have hmp := ProductVariance.insertNth_measurePreserving (μ:=gaussianPoint d) r
  have hi' := hmp.integrable_comp_of_integrable hi
  have h := integral_map (μ := (gaussianPoint d).prod (gaussianSample d n))
    hmp.measurable.aemeasurable hf.aestronglyMeasurable
  change MeasurePreserving _ ((gaussianPoint d).prod (gaussianSample d n)) (gaussianSample d (n+1)) at hmp
  rw [hmp.map_eq] at h
  change (∫v,f v ∂gaussianSample d (n+1))=_
  change Integrable (fun p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) => f (r.insertNth p.1 p.2)) ((gaussianPoint d).prod (gaussianSample d n)) at hi'
  rw [h,integral_prod_symm _ hi']
  change (∫t,∫z,(freshQuadratic Y r (r.insertNth z t))^2 ∂gaussianPoint d ∂gaussianSample d n)=_
  simp_rw [freshQuadratic_insertNth,integral_gaussianPoint_quadratic_sq _ (hs _),ht,zero_pow (by decide : 2≠0),add_zero,
    show ∀ x : ℝ,2*x/(d:ℝ)^2=(2/(d:ℝ)^2)*x by intro x;ring,integral_const_mul]

noncomputable def normalizedHessianWeight (d : ℕ) (τ : FramedShape) : ℝ :=
  (2*((d-(τ.interior+2):ℕ):ℝ)*(τ.interior+2+2:ℝ))/(d:ℝ)^2

noncomputable def exclusiveStemPolynomial (H : FramedCombination) (j : ℕ) : PolyMat (Fin m × Fin d) d :=
  ∑τ∈H.support,H τ • exclusiveSource (FramedShape.stem j τ)

noncomputable def hessianStemField (H : FramedCombination) (j : ℕ) (v : Fin n → Fin d → ℝ) : Mat d :=
  ∑τ∈H.support,H τ • (normalizedHessianWeight d (FramedShape.stem j τ) • (FramedShape.stem j τ).toShape.matrix v)

theorem exclusive_stem_hessian (H : FramedCombination) (j : ℕ) (v : Fin (n+1) → Fin d → ℝ) (r : Fin (n+1)) :
    MvPolynomial.eval (fun x => v x.1 x.2) (((d:ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r (exclusiveStemPolynomial H j)) =
      freshQuadratic (hessianStemField H j) r v := by
  simp only [exclusiveStemPolynomial,map_sum,map_smul,Finset.smul_sum,exclusive_source_hessian,
    MvPolynomial.smul_eval,smul_eq_mul,map_sum,fresh_constraint_eval,hessianStemField,freshQuadratic,
    Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,normalizedHessianWeight]
  apply Finset.sum_congr rfl
  intros
  ring

private theorem hessianStem_poly (H : FramedCombination) (j : ℕ) (a b : Fin d) :
    IsPolyFn (fun v : Fin n → Fin d → ℝ => hessianStemField H j v a b) := by
  simp only [hessianStemField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ fun τ _ => (((FramedShape.stem j τ).toShape.matrix_isPolyFn a b).smul _).smul _

private theorem hessianStem_symm (H : FramedCombination) (hH : H∈horizontalSpace) (j : ℕ) (v : Fin n → Fin d → ℝ) :
    (hessianStemField H j v).IsSymm := by
  have hb (τ : FramedShape) (hτ : τ∈H.support) : (FramedShape.stem j τ).Balanced :=
    FramedShape.stem_balanced _ (by
      obtain ⟨k,hk,ts,hp,rfl⟩ := horizontalSpace_support hH τ hτ
      exact FramedShape.chain_balanced (by intro h; have hlen:=congrArg List.length h; simp at hlen; omega)
        (fun σ hσ => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hσ; exact Cactus.encode_balanced _))
  let w := fun (a : ℕ) => (2*((d-(2*a+1):ℕ):ℝ)*((2*a+1:ℕ)+2:ℝ))/(d:ℝ)^2
  have he : hessianStemField H j v=∑τ∈H.support,H τ • (w (FramedShape.stem j τ).squares • (FramedShape.stem j τ).toShape.matrix v) := by
    apply Finset.sum_congr rfl
    intro τ hτ
    have hbal := hb τ hτ
    unfold FramedShape.Balanced at hbal
    have hcard : (FramedShape.stem j τ).interior+2=2*(FramedShape.stem j τ).squares+1 := by omega
    congr 2
    dsimp only [normalizedHessianWeight,w]
    rw [←hcard]
    push_cast
    rfl
  rw [he]
  apply BetaInsertion.squareWeighted_initialStem_isSymm H hH

theorem hessian_stem_energy (H : FramedCombination) (hH : H∈horizontalSpace) (j : ℕ) (r : Fin (n+1)) :
    (∫v : Fin (n+1) → Fin d → ℝ,
      (MvPolynomial.eval (fun x => v x.1 x.2) (((d:ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r (exclusiveStemPolynomial H j)))^2 ∂gaussianSample d (n+1)) =
      (2/(d:ℝ)^2)*(∫t,frobInner (hessianStemField H j t) (hessianStemField H j t) ∂gaussianSample d n) := by
  simp_rw [exclusive_stem_hessian]
  apply deleted_quadratic_energy
  · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a => (hessianStem_poly H j i a).continuous.measurable
  · exact hessianStem_symm H hH j
  · intro v
    simp only [hessianStemField,Matrix.trace_sum,Matrix.trace_smul]
    apply Finset.sum_eq_zero
    intro τ _
    rw [show ((FramedShape.stem j τ).toShape.matrix v).trace=0 by simp [Matrix.trace,FramedShape.matrix_diag_eq_zero]]
    simp
  · simp_rw [←exclusive_stem_hessian]
    exact (IsPolyFn.pow (show IsPolyFn (fun v : Fin (n+1) → Fin d → ℝ => MvPolynomial.eval
      (fun x => v x.1 x.2) (((d:ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r (exclusiveStemPolynomial H j))) from ⟨_,fun _ => rfl⟩) 2).integrable

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `hessian_energy` -/

section

/-! # Squared energy of the pure annihilation branch on the signed exclusive source -/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP
  VerticalLongNormalOccupied FreshBoundaryCovariance VerticalLongFiniteCoefficients VerticalTailVariance
  HorizontalSpaceSupport
variable {d m n : ℕ}

private theorem stem_succ_right (τ : FramedShape) (j : ℕ) :
    FramedShape.stem (j+1) τ=FramedShape.stem j τ.wrap := by
  induction j with
  | zero => rfl
  | succ j ih => change (FramedShape.stem (j+1) τ).wrap=(FramedShape.stem j τ.wrap).wrap;rw [ih]

theorem stem_eq_frame (j : ℕ) (τ : FramedShape) : frameOf (boundarySourceDepth j) τ=FramedShape.stem j τ := by
  cases j with
  | zero => rfl
  | succ j => exact (stem_succ_right τ j).symm

theorem hessian_field_energy {D S T : ℕ} (hd : 0< d) {γ B : ℝ} (hg : 0≤γ) (hu : γ≤1)
    (hcal : (n:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (j : ℕ) (hj : j≤ T) :
    let H := properHorizontalPolynomial b D f
    let W := (3*(D*S)+1+T+4:ℝ)
    (∫ t : Fin n → Fin d → ℝ,frobInner (hessianStemField H j t) (hessianStemField H j t) ∂gaussianSample d n) ≤
      2*(D+1:ℝ)^2*B^2*(d:ℝ)*(4*W/d)^2 := by
  intro H W
  let R := 4*W/(d:ℝ)
  let w (τ : FramedShape) := min R (normalizedHessianWeight d (FramedShape.stem j τ))
  have hR : 0≤ R := by dsimp [R,W]; positivity
  have hw0 (τ : FramedShape) : 0≤ normalizedHessianWeight d (FramedShape.stem j τ) := by
    dsimp only [normalizedHessianWeight];positivity
  have hw (τ : FramedShape) (hτ : τ∈H.support) : normalizedHessianWeight d (FramedShape.stem j τ)≤ R := by
    have hcnt := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤3*(D*S)+1 at hcnt
    let U := FramedShape.stem j τ
    have hbal : U.Balanced := FramedShape.stem_balanced _ (by
      obtain ⟨k,hk,ts,hp,rfl⟩ := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf) τ hτ
      exact FramedShape.chain_balanced (by intro he;have he' := congrArg List.length he;simp at he';omega)
        (fun σ hσ => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hσ;exact Cactus.encode_balanced _))
    have hq : U.interior+2+2 ≤ 2*(3*(D*S)+1+T+4) := by
      have hsq : U.squares=j+τ.squares := FramedShape.stem_squares j τ
      unfold FramedShape.Balanced at hbal
      omega
    have hc : (U.interior:ℝ)+2+2 ≤ 2*W := by dsimp only [W];exact_mod_cast hq
    have hc' : ((d-(U.interior+2):ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le _ _
    have hd0 : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
    change 2*((d-(U.interior+2):ℕ):ℝ)*(U.interior+2+2:ℝ)/(d:ℝ)^2 ≤ _
    calc
      _ ≤ 2*(d:ℝ)*(2*W)/(d:ℝ)^2 := by gcongr
      _ = _ := by dsimp only [R];field_simp;ring
  have he (t : Fin n → Fin d → ℝ) : hessianStemField H j t=weightedLevel t (boundarySourceDepth j) w H := by
    unfold weightedLevel hessianStemField
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,stem_eq_frame]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [show w τ=normalizedHessianWeight d (FramedShape.stem j τ) from min_eq_right (hw τ hτ)]
  simp_rw [he]
  apply weighted_level_energy hd hg hu hcal f hf hm b hb _ w hR
  intro k _ a
  dsimp only [w]
  rw [abs_of_nonneg (le_min hR (hw0 _))]
  exact min_le_left _ _

noncomputable def signedExclusivePolynomial (H : FramedCombination) (T : ℕ) : PolyMat (Fin m × Fin d) d :=
  ∑j : Fin (T+1),(-(-1:ℝ)^j.val) • exclusiveStemPolynomial H j.val

noncomputable def exclusiveHessianCoordinates (H : FramedCombination) (T : ℕ)
    (v : Fin m → Fin d → ℝ) (r : Fin m) : ℝ :=
  MvPolynomial.eval (fun rc => v rc.1 rc.2)
    (((d:ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r (signedExclusivePolynomial H T))

theorem exclusive_hessian_energy {D S T : ℕ} (hd : 0< d) (hm' : n+1≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : ((n+1:ℕ):ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) :
    let H := properHorizontalPolynomial b D f
    let W := (3*(D*S)+1+T+4:ℝ)
    (∫v,∑r : Fin (n+1),(exclusiveHessianCoordinates H T v r)^2 ∂gaussianSample d (n+1)) ≤
      64*(T+1:ℝ)^2*(D+1:ℝ)^2*B^2*W^2/d := by
  intro H W
  let μ := gaussianSample d (n+1)
  let p (j : Fin (T+1)) (r : Fin (n+1)) : SamplePoly d (n+1) :=
    ((d:ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r (exclusiveStemPolynomial H j.val)
  let z (j : Fin (T+1)) (r : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) := MvPolynomial.eval (fun x => v x.1 x.2) (p j r)
  let e := 64*(D+1:ℝ)^2*B^2*W^2/(d:ℝ)^3
  have hi (j r) : Integrable (fun v => (z j r v)^2) μ := (IsPolyFn.pow (show IsPolyFn (z j r) from ⟨p j r,fun _ => rfl⟩) 2).integrable
  have hm (j : Fin (T+1)) (r : Fin (n+1)) : (∫v,(z j r v)^2 ∂μ)≤ e := by
    have hZ := hessian_stem_energy H (properHorizontalPolynomial_mem_horizontalSpace b D f hf) j.val r (d:=d)
    calc
      _ = _ := hZ
      _ ≤ (2/(d:ℝ)^2)*(2*(D+1:ℝ)^2*B^2*d*(4*W/d)^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hessian_field_energy hd hg hu ((div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (sq_nonneg _)).trans hcal)
          f hf hs hm b hb j.val (by omega)
      _ = e := by dsimp only [e];field_simp;ring
  have hp (r : Fin (n+1)) (v : Fin (n+1) → Fin d → ℝ) :
      exclusiveHessianCoordinates H T v r=∑ j : Fin (T+1),(-(-1:ℝ)^j.val)*(z j r v) := by
    simp only [exclusiveHessianCoordinates,signedExclusivePolynomial,z,p,map_sum,map_smul,Finset.smul_sum,MvPolynomial.smul_eval]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hrow (r : Fin (n+1)) : (∫v,(exclusiveHessianCoordinates H T v r)^2 ∂μ)≤(T+1:ℝ)^2*e := by
    have hbound (v) : (exclusiveHessianCoordinates H T v r)^2≤((T+1:ℕ):ℝ)*∑j : Fin (T+1),(z j r v)^2 := by
      rw [hp]
      apply (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j : Fin (T+1) => (-(-1:ℝ)^j.val)*z j r v)).trans_eq
      simp only [Finset.card_univ,Fintype.card_fin,mul_pow]
      simp_rw [show ∀j : Fin (T+1),(-(-1:ℝ)^j.val)^2=1 by intro j;rw [←sq_abs,abs_neg,abs_neg_one_pow,one_pow],one_mul]
    have h := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      ((integrable_finsetSum _ (fun j _ => hi j r)).const_mul ((T+1:ℕ):ℝ)) (Filter.Eventually.of_forall hbound)
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j r)] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hm j r)) (Nat.cast_nonneg _))).trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_two,mul_assoc])
  rw [integral_finsetSum]
  · apply (Finset.sum_le_sum (s:=Finset.univ) (fun r _ => hrow r)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hnc : ((n+1:ℕ):ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm'
    apply (mul_le_mul_of_nonneg_right hnc (by dsimp [e,W];positivity)).trans_eq
    dsimp only [e]
    field_simp
  · intro r _
    exact (IsPolyFn.pow (show IsPolyFn (fun v => exclusiveHessianCoordinates H T v r) from ⟨_,fun _ => rfl⟩) 2).integrable

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
