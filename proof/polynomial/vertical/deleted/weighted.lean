import proof.polynomial.vertical.deleted.raw_split
import graph.weighted.offdiag_measurement_response
import proof.polynomial.vertical.double
import graph.polynomial.vertical.canonical_mask

/-!
# Weighted

This module collects the following parts, each in its own section:

- `mask_fluctuation`: Averaging the squared operator error over the true source masks
- `slice_energy`: Frobenius energy of each square slice of the exact exclusive field
- `two_mask`: Two ordered fresh rows on the true exclusive signed source
- `weighted`: Restoring the mask compensation and the finite availability factor on true square slices
-/

/-! ## `mask_fluctuation` -/

section

/-! # Averaging the squared operator error over the true source masks -/
open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion FreshQuadraticGate RadialRowDecoupling OriginalEstimatesProof
variable {d m : ℕ}

theorem deleted_raw_fluctuation_energy (hd : 0< d) (hm : m≤ d^2) {p : ℝ} (hp : 0< p) (hu : p<1)
    (H : FramedCombination) (T : ℕ) {E : ℝ} (hE : ∀ n ≤ m,
      (∫v : RowStat d n,frobInner (compensatedExclusiveMatrix p H T v) (compensatedExclusiveMatrix p H T v) ∂gaussianSample d n)≤ E) :
    (∫v : RowStat d m,‖rawDeletedLift H T v-(2/(d:ℝ)^2) • availableExclusiveEval H T v‖^2 ∂gaussianSample d m) ≤
      Real.sqrt (2^45/(d:ℝ))*E := by
  let μ := gaussianSample d m
  let Y (b : Fin m → Bool) := maskedCenteredLift p H T b (d:=d)
  let w := maskMass (I:=Fin m) p
  have hw (b) : 0≤ w b := maskMass_nonneg hp.le hu.le b
  have hw1 : ∑b,w b=1 := maskMass_sum p
  have hb (b : Fin m → Bool) : Integrable (fun v => ‖Y b v‖^2) μ ∧
      (∫v,‖Y b v‖^2 ∂μ)≤ Real.sqrt (2^45/(d:ℝ))*E := by
    obtain ⟨n,e,he⟩ := exists_passiveSampleEmbedding b
    obtain ⟨k,f,hf'⟩ := exists_passiveSampleEmbedding (fun r => !(b r))
    have hf (r) : b r=true ↔ r∈Set.range f := by simpa only [Bool.not_eq_false'] using hf' r
    have hdj (a j) : e a≠f j := by
      intro h
      have h₁ := (he _).mpr ⟨a,rfl⟩
      have h₂ := (hf _).mpr ⟨j,h.symm⟩
      rw [h₁] at h₂
      contradiction
    have hn : n≤ m := by simpa using Fintype.card_le_of_embedding e
    have hk : k≤ m := by simpa using Fintype.card_le_of_embedding f
    have h := selected_centered_measured_energy hd (hk.trans hm) e f hdj _ (compensated_exclusive_poly p H T n)
      (compensated_exclusive_symm p H T) (compensated_exclusive_diag p H T)
    simp only [Y,masked_centered_select H T b e he f hf (p:=p)]
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (hE n hn) (Real.sqrt_nonneg _))⟩
  have hz (v : RowStat d m) : ‖∑b,w b • Y b v‖^2≤∑b,w b*‖Y b v‖^2 := by
    have h := norm_sum_le (Finset.univ : Finset (Fin m → Bool)) (fun b => w b • Y b v)
    simp only [norm_smul,Real.norm_of_nonneg (hw _)] at h
    have hj := (convexOn_pow (𝕜:=ℝ) 2).map_sum_le (t:=Finset.univ) (w:=w) (p:=fun b => ‖Y b v‖)
      (fun b _ => hw b) hw1 (fun b _ => norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hj
  simp_rw [raw_deleted_split hp hu]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => sq_nonneg _))
    (integrable_finsetSum _ (fun b _ => (hb b).1.const_mul (w b))) (Filter.Eventually.of_forall hz)).trans
  rw [integral_finsetSum _ (fun b _ => (hb b).1.const_mul _)]
  simp_rw [integral_const_mul]
  exact (Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hb b).2 (hw b))).trans_eq (by rw [←Finset.sum_mul,hw1,one_mul])

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `slice_energy` -/

section

/-! # Frobenius energy of each square slice of the exact exclusive field -/
open Matrix MeasureTheory
open scoped BigOperators Classical
set_option maxRecDepth 3000
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSourceMoments HorizontalSpaceSupport
  VerticalLongNormalOccupied FreshBoundaryCovariance VerticalLongFiniteCoefficients VerticalTailVariance
  HomogeneousSourceSlices GaussianMehler MPInsertion.GaussianIBP DoubleHit UsedBoundaryMoments DoubleHitMoments
variable {d m : ℕ}

private theorem slice_eq_weighted (H : FramedCombination) (n : ℕ) :
    weightedSourceCombination (fun τ => if τ.squares=n then 1 else 0) H=framedSquareSlice H n := by
  ext τ
  simp only [weightedSourceCombination,Finset.sum_apply',Finsupp.single_apply,framedSquareSlice,Finsupp.filter_apply]
  by_cases ht : τ∈H.support
  · rw [Finset.sum_eq_single τ]
    · split <;> simp_all
    · intro b _ hb; simp [hb]
    · simp [ht]
  · have hh : H τ=0 := by simpa only [Finsupp.mem_support_iff,not_not] using ht
    rw [Finset.sum_eq_zero]
    · simp [hh]
    · intro b hb
      have hh : b≠τ := fun he => ht (he ▸ hb)
      simp [hh]

private theorem centered_stem_exclusive (G : FramedCombination)
    (hG : ∀τ∈G.support,ProperHorizontalShape τ) (j : ℕ) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2) (exclusiveStemPolynomial G j)=
      principalCreatedStemSourceLinear v j G - (2:ℝ) • centeredSourceLinear v (boundarySourceDepth j) G := by
  have he (τ : FramedShape) : sourceShape (boundarySourceDepth j) τ=FramedShape.stem j τ := (show sourceShape (boundarySourceDepth j) τ=frameOf (boundarySourceDepth j) τ by cases j <;> rfl).trans (stem_eq_frame j τ)
  apply eq_sub_of_add_eq
  simp only [principalCreatedStemSourceLinear_apply,stemSourcePolynomial,exclusiveStemPolynomial,map_sum,map_smul,
    centeredSourceLinear,Finsupp.linearCombination_apply,Finsupp.sum,Finset.smul_sum,←Finset.sum_add_distrib,he]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [exclusive_source_eval _ (FramedShape.stem_degreeFourRows _ (InitialWrapHermite.degreeFourRows_of_horizontalShape (hG τ hτ)))
    (FramedShape.stem_regularColumns _ (InitialRootedWick.horizontal_source_regularColumns (hG τ hτ)))]
  module

private theorem frob_two_sub (A B : Mat d) :
    frobInner (A-(2:ℝ) • B) (A-(2:ℝ) • B) ≤ 2*(frobInner A A+4*frobInner B B) := by
  simp only [frobInner_eq_sum,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by nlinarith only [sq_nonneg (A i j+2*B i j)]))

theorem exclusive_slice_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (n j : ℕ) (hn : n≤3*(D*S)+1) (hj : j≤ T) :
    let V := 3*(D*S)+1
    let G := framedSquareSlice (properHorizontalPolynomial b D f) n
    let X := fun v : Fin m → Fin d → ℝ => evalPolyMatrix (fun rc => v rc.1 rc.2) (exclusiveStemPolynomial G j)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m) ≤
      2*((2:ℝ)^146*(V+T+2:ℝ)^15*(D+1:ℝ)^2*B^2 + 4*((V+1:ℝ)^2*2^145*((V+T+3:ℕ):ℝ)^14*(D+1:ℝ)^2*B^2/d)) := by
  intro V G X
  let p := boundarySourceDepth j
  let P := fun v : Fin m → Fin d → ℝ => principalCreatedStemSourceLinear v j G
  let C := fun v : Fin m → Fin d → ℝ => centeredSourceLinear v p G
  have hG : ∀τ∈G.support,ProperHorizontalShape τ := fun τ hτ =>
    horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf) τ (framedSquareSlice_support_subset _ _ hτ)
  have hP := principal_slice_energy (D:=D) hd hm' hg hcal f hf hm b hb n j hn hj
  have hC := double_source_energy (D:=D) (T:=T) hd hm' hg hu hcal f hf hs hm b hb p
    (by rw [show sourceDepthCost p=j from by dsimp only [p];cases j <;> rfl];omega)
    (fun τ => if τ.squares=n then 1 else 0) (by intro τ;split <;> norm_num)
  rw [slice_eq_weighted] at hC
  have pp : polyEntries P := fun i k => ⟨jointCreatedOperator (stemSourcePolynomial G j) i k,fun _ => rfl⟩
  have cp : polyEntries C := centeredSourceLinear_entry_isPolyFn G p
  have px : polyEntries X := fun i k => ⟨exclusiveStemPolynomial G j i k,fun _ => rfl⟩
  have hcomp := integral_mono (poly_frob px px).integrable
    (((poly_frob pp pp).add ((poly_frob cp cp).smul 4)).smul 2).integrable
    (fun v => (show frobInner (X v) (X v)≤_ from by rw [show X v=P v-(2:ℝ) • C v from centered_stem_exclusive G hG j v];exact frob_two_sub _ _))
  rw [integral_const_mul,integral_add (poly_frob pp pp).integrable ((poly_frob cp cp).smul 4).integrable,integral_const_mul] at hcomp
  apply hcomp.trans
  apply mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left hC (by norm_num))) (by norm_num)
  apply hP.trans
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hg hu)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `two_mask` -/

section

/-! # Two ordered fresh rows on the true exclusive signed source -/
open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP DerivativeFourier.Canonical
  CompressedLiftGram GaussianMehler
variable {d m : ℕ}

private theorem role_split_mass {i r : Fin m} (h : i≠r) :
    (∑c : Fin m → Bool,if c i=true ∧ c r=false then maskMass (1/2) c else 0)=1/4 := by
  let e : Fin 1 ↪ Fin m := ⟨fun _ => r,fun _ _ _ => Subsingleton.elim _ _⟩
  have he : i∉Set.range e := by rintro ⟨s,hs⟩;exact h hs.symm
  have hh := maskMass_root_source (1/2) i e he
  have hcond (b : Fin m → Bool) : (∀s,b (e s)=false) ↔ b r=false := ⟨fun ht => ht 0, fun ht _ => ht⟩
  simp_rw [hcond] at hh
  exact hh.trans (by norm_num)

noncomputable def pairPassiveWeight (p : ℝ) (k : ℕ) : ℝ := (4/p)*sparseRootWeight p k

private theorem compensated_two_mask {k : ℕ} {p : ℝ} (hp : 0< p) (hu : p<1) (i r q : Fin m) (s : Fin k ↪ Fin m)
    (hq : q∉Set.range s) :
    ((∑b : Fin m → Bool,if b i=true ∧ b r=true ∧ b q=false ∧ ∀j,b (s j)=false then maskMass p b else 0)*
     (∑c : Fin m → Bool,if c i=true ∧ c r=false then maskMass (1/2) c else 0))*pairPassiveWeight p (k+1) =
      if i≠r ∧ (i≠q ∧ i∉Set.range s) ∧ (r≠q ∧ r∉Set.range s) then 1 else 0 := by
  by_cases hir : i=r
  · subst r
    simp
  let e := Fin.Embedding.cons s hq
  have he (b : Fin m → Bool) : (∀j,b (e j)=false) ↔ b q=false ∧ ∀j,b (s j)=false := Fin.forall_fin_succ
  have hiff (t : Fin m) : t∉Set.range e ↔ t≠q ∧ t∉Set.range s := by
    change t∉Set.range (Fin.cons q s) ↔ _
    rw [Fin.range_cons]
    simp
  rw [role_split_mass hir]
  simp only [←hiff]
  by_cases hgood : i∉Set.range e ∧ r∉Set.range e
  · rw [ite_eq_left ⟨hir,hgood⟩]
    have hm := maskMass_two_roots p i r hir e hgood.1 hgood.2
    simp_rw [he] at hm
    rw [hm,pairPassiveWeight,sparseRootWeight]
    field_simp [hp.ne',ne_of_gt (sub_pos.mpr hu)]
  rw [ite_eq_right (fun h => hgood h.2)]
  have hm (b : Fin m → Bool) : ¬(b i=true ∧ b r=true ∧ b q=false ∧ ∀j,b (s j)=false) := by
    rintro ⟨hi,hr,hq',hs⟩
    have ht := (he b).mpr ⟨hq',hs⟩
    apply hgood
    exact ⟨fun ⟨a,ha⟩ => by rw [←ha,ht a] at hi;contradiction,
      fun ⟨a,ha⟩ => by rw [←ha,ht a] at hr;contradiction⟩
  simp [hm]

noncomputable def orderedFreshOrientation (τ : FramedShape) (i r : Fin m) : PolyMat (Fin m × Fin d) d :=
  ∑q : Fin m,∑s : Fin τ.squares ↪ Fin m,∑a : Fin (τ.interior+2) ↪ Fin d,
    if i≠r ∧ (i≠q ∧ i∉Set.range s) ∧ (r≠q ∧ r∉Set.range s) then exclusiveCreatedLabel τ q s a else 0

noncomputable def orderedFreshSource (τ : FramedShape) (i r : Fin m) : PolyMat (Fin m × Fin d) d :=
  orderedFreshOrientation τ i r + (orderedFreshOrientation τ i r)ᵀ

private theorem ordered_fresh_label {p : ℝ} (hp : 0< p) (hu : p<1) (τ : FramedShape)
    (i r q : Fin m) (s : Fin τ.squares ↪ Fin m) (a : Fin (τ.interior+2) ↪ Fin d) :
    (if i≠r ∧ (i≠q ∧ i∉Set.range s) ∧ (r≠q ∧ r∉Set.range s) then exclusiveCreatedLabel τ q s a else 0)=
    ∑b : Fin m → Bool,∑c : Fin m → Bool,
      (if b i=true ∧ b r=true ∧ c i=true ∧ c r=false then maskMass p b*maskMass (1/2) c else 0) •
      (pairPassiveWeight p (τ.squares+1) • (if b q=false ∧ ∀j,b (s j)=false then exclusiveCreatedLabel τ q s a else 0)) := by
  let M := exclusiveCreatedLabel τ q s a
  by_cases hq : q∈Set.range s
  · have hz : M=0 := by ext x y;simp [M,exclusiveCreatedLabel,hq]
    rw [show exclusiveCreatedLabel τ q s a=M from rfl]
    simp [hz]
  let w := pairPassiveWeight p (τ.squares+1)
  let u (b : Fin m → Bool) := if b i=true ∧ b r=true ∧ b q=false ∧ ∀j,b (s j)=false then maskMass p b else 0
  let z (c : Fin m → Bool) := if c i=true ∧ c r=false then maskMass (1/2) c else 0
  have h (b c : Fin m → Bool) :
      (if b i=true ∧ b r=true ∧ c i=true ∧ c r=false then maskMass p b*maskMass (1/2) c else 0) •
      (w • (if b q=false ∧ ∀j,b (s j)=false then M else 0))=(u b*z c) • (w • M) := by
    by_cases h1 : b i=true <;> by_cases h2 : b r=true <;> by_cases h3 : c i=true <;> by_cases h4 : c r=false <;> by_cases h5 : b q=false <;> by_cases h6 : ∀j,b (s j)=false <;> simp [u,z,h1,h2,h3,h4,h5,h6]
  rw [show exclusiveCreatedLabel τ q s a=M from rfl]
  change _=∑b : Fin m → Bool,∑c : Fin m → Bool,_
  simp_rw [show pairPassiveWeight p (τ.squares+1)=w from rfl,h]
  simp only [←Finset.sum_smul,←Finset.mul_sum,←Finset.sum_mul,smul_smul]
  rw [show ((∑b,u b)*(∑c,z c))*w=_ from compensated_two_mask hp hu i r q s hq]
  split <;> simp

theorem ordered_fresh_mask {p : ℝ} (hp : 0< p) (hu : p<1) (τ : FramedShape) (i r : Fin m) :
    orderedFreshSource (d:=d) τ i r=∑b : Fin m → Bool,∑c : Fin m → Bool,
      (if b i=true ∧ b r=true ∧ c i=true ∧ c r=false then maskMass p b*maskMass (1/2) c else 0) •
        (pairPassiveWeight p (τ.squares+1) • passiveExclusiveSource τ b) := by
  have ho : orderedFreshOrientation (d:=d) τ i r=∑b : Fin m → Bool,∑c : Fin m → Bool,
      (if b i=true ∧ b r=true ∧ c i=true ∧ c r=false then maskMass p b*maskMass (1/2) c else 0) •
        (pairPassiveWeight p (τ.squares+1) • passiveExclusiveOrientation τ b) := by
    unfold orderedFreshOrientation passiveExclusiveOrientation
    simp only [Finset.smul_sum]
    conv_rhs =>
      enter [2,b]
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    conv_rhs =>
      enter [2,b]
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    conv_rhs =>
      enter [2,b]
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact ordered_fresh_label hp hu τ i r q s a
  simp only [orderedFreshSource,ho,passiveExclusiveSource,Matrix.transpose_sum,Matrix.transpose_smul,
    smul_add,Finset.sum_add_distrib]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `weighted` -/

section

/-! # Restoring the mask compensation and the finite availability factor on true square slices -/
open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSourceMoments HorizontalSpaceSupport
  VerticalLongNormalOccupied FreshBoundaryCovariance VerticalLongFiniteCoefficients VerticalTailVariance
  HomogeneousSourceSlices GaussianMehler MPInsertion.GaussianIBP DoubleHit UsedBoundaryMoments DoubleHitMoments
  RadialRowDecoupling
variable {d m : ℕ}

noncomputable def weightedExclusivePolynomial (w : ℕ→ℕ→ℝ) (H : FramedCombination) (T : ℕ) : PolyMat (Fin m × Fin d) d :=
  ∑j : Fin (T+1),∑τ∈H.support,w j.val τ.squares • H τ • exclusiveSource (FramedShape.stem j.val τ)

private theorem weighted_slice_sum (w : ℕ→ℝ) (H : FramedCombination) (j V : ℕ) (hH : ∀τ∈H.support,τ.squares≤ V) :
    (∑τ∈H.support,w τ.squares • H τ • exclusiveSource (d:=d) (m:=m) (FramedShape.stem j τ))=
      ∑n : Fin (V+1),w n.val • exclusiveStemPolynomial (framedSquareSlice H n.val) j := by
  simp only [exclusiveStemPolynomial,framedSquareSlice_support,Finset.sum_filter]
  simp only [framedSquareSlice,Finsupp.filter_apply,Finset.smul_sum,smul_ite,smul_zero,zero_smul,ite_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ hτ
  let e : Fin (V+1) := ⟨τ.squares,by have := hH τ hτ;omega⟩
  rw [Finset.sum_eq_single e]
  · simp [e]
  · intro t _ ht
    have h : τ.squares≠t.val := fun h => ht (Fin.ext h.symm)
    simp [h]
  · simp

theorem weighted_exclusive_slices (w : ℕ→ℕ→ℝ) (H : FramedCombination) (T V : ℕ) (hH : ∀τ∈H.support,τ.squares≤ V) :
    weightedExclusivePolynomial (d:=d) (m:=m) w H T =
      ∑x : Fin (T+1) × Fin (V+1),w x.1.val x.2.val • exclusiveStemPolynomial (framedSquareSlice H x.2.val) x.1.val := by
  simp only [weightedExclusivePolynomial,Fintype.sum_prod_type,weighted_slice_sum (V:=V) (hH:=hH)]

theorem compensated_as_weighted (p : ℝ) (H : FramedCombination) (T : ℕ) (v : RowStat d m) :
    compensatedExclusiveMatrix p H T v=
      evalPolyMatrix (fun rc => v rc.1 rc.2) (weightedExclusivePolynomial
        (fun j n => -(-1:ℝ)^j*sparseRootWeight p (j+n+1)) H T) := by
  simp only [compensatedExclusiveMatrix,weightedExclusivePolynomial,map_sum,map_smul,Finset.smul_sum,FramedShape.stem_squares,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  ring

theorem available_as_weighted (H : FramedCombination) (T : ℕ) :
    availableExclusivePolynomial (d:=d) (m:=m) H T =
      (m:ℝ) • signedExclusivePolynomial H T - weightedExclusivePolynomial
        (fun j n => -(-1:ℝ)^j*(min m (j+n+1):ℕ)) H T := by
  simp only [availableExclusivePolynomial,signedExclusivePolynomial,exclusiveStemPolynomial,weightedExclusivePolynomial,
    Finset.smul_sum,←Finset.sum_sub_distrib,FramedShape.stem_squares,smul_smul,←sub_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  have he : ((m-(j.val+τ.squares+1):ℕ):ℝ)=(m:ℝ)-(min m (j.val+τ.squares+1):ℕ) := by
    by_cases h : m≤ j.val+τ.squares+1
    · rw [Nat.sub_eq_zero_of_le h,min_eq_left h];simp
    · rw [min_eq_right (by omega),Nat.cast_sub (by omega)]
  rw [he]
  ring

theorem frob_weighted_family {ι : Type*} [Fintype ι] (X : ι → RowStat d m → Mat d) (pX : ∀i,polyEntries (X i))
    (w : ι→ℝ) {Q E : ℝ} (hw : ∀i,|w i|≤ Q) (hE : ∀i,(∫v,frobInner (X i v) (X i v) ∂gaussianSample d m)≤ E) :
    (∫v,frobInner (∑i,w i • X i v) (∑i,w i • X i v) ∂gaussianSample d m) ≤
      (Fintype.card ι:ℝ)^2*Q^2*E := by
  let M := (Fintype.card ι:ℝ)
  have hi (i) := (poly_frob (pX i) (pX i)).integrable
  have hb (v) : frobInner (∑i,w i • X i v) (∑i,w i • X i v)≤ M*∑i,w i^2 * frobInner (X i v) (X i v) := by
    simpa only [frob_smul_self,Finset.card_univ,M] using frob_sum_le_card Finset.univ (fun i => w i • X i v)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => frobInner_self_nonneg _)
    ((integrable_finsetSum _ (fun i _ => (hi i).const_mul (w i^2))).const_mul M) (Filter.Eventually.of_forall hb)).trans
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp_rw [integral_const_mul]
  have hh (i) : w i^2*(∫v,frobInner (X i v) (X i v) ∂gaussianSample d m)≤ Q^2*E := mul_le_mul
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2) (hE i) (integral_nonneg fun _ => frobInner_self_nonneg _) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hh i)) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

theorem weighted_exclusive_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B Q : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (w : ℕ→ℕ→ℝ)
    (hw : ∀j≤ T,∀n≤3*(D*S)+1,|w j n|≤ Q) :
    let V := 3*(D*S)+1
    let H := properHorizontalPolynomial b D f
    let X := fun v : RowStat d m => evalPolyMatrix (fun rc => v rc.1 rc.2) (weightedExclusivePolynomial w H T)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m) ≤ ((T+1:ℝ)*(V+1:ℝ))^2*Q^2*
      (2*((2:ℝ)^146*(V+T+2:ℝ)^15*(D+1:ℝ)^2*B^2 + 4*((V+1:ℝ)^2*2^145*((V+T+3:ℕ):ℝ)^14*(D+1:ℝ)^2*B^2/d))) := by
  intro V H X
  have hH (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  let I := Fin (T+1) × Fin (V+1)
  let P (x : I) := exclusiveStemPolynomial (d:=d) (m:=m) (framedSquareSlice H x.2.val) x.1.val
  let E (x : I) (v : RowStat d m) := evalPolyMatrix (fun rc => v rc.1 rc.2) (P x)
  have h := frob_weighted_family E (fun x i j => ⟨P x i j,fun _ => rfl⟩)
    (fun x => w x.1.val x.2.val) (fun x => hw _ (by omega) _ (by omega))
    (fun x => exclusive_slice_energy (T:=T) hd hm' hg hu hcal f hf hs hm b hb x.2.val x.1.val (by omega) (by omega))
  simpa only [X,weighted_exclusive_slices w H T V hH,map_sum,map_smul,I,Fintype.card_prod,Fintype.card_fin,
    V,Nat.cast_mul,Nat.cast_add,Nat.cast_one,E,P] using h

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
