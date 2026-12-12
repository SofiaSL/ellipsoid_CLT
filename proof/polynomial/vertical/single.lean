import proof.polynomial.vertical.derivative
import proof.vertical.long_single_defect_moment
import proof.vertical.long_single_image_probability
import graph.polynomial.vertical.recurrent_normal
import proof.vertical.long_single_ward

/-!
# Single

This module collects the following parts, each in its own section:

- `energy`: Squared energy of the two single-coordinate orientations
- `source`: Degree-slice energy for single-coordinate collisions
- `response`: Image and finite root-return responses of the single-coordinate collision
-/

/-! ## `energy` -/

section

/-! # Squared energy of the two single-coordinate orientations -/

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.SingleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  UsedBoundaryMoments DoubleHitMoments RemainingScaffold.VerticalLong.SingleHitDefect

variable {d m : ℕ}

theorem single_coefficient_energy {B : Type*} [Fintype B] (hd : 0 < d) (D : ℕ) (hD : 1 ≤ D)
    (P : B → SamplePoly d m) (hP : ∀ b, P b ∈ chaosSubmodule d D) :
    fieldEnergy (singleHitCoefficientField P) ≤
      ((m:ℝ)*d*freshRowMomentConstant D*columnOccupancyMomentConstant D)*fieldEnergy P := by
  let Q : Fin d × (Fin d × B) → SamplePoly d m := fun ijb => columnOccupancyLinear ijb.1 (P ijb.2.2)
  have hrow := fresh_row_field_energy hd Prod.fst D (fun rb : Fin m × _ => Q rb.2)
    (fun rb => columnOccupancyField_mem D hD P hP (rb.2.1,rb.2.2.2))
  change fieldEnergy (singleHitCoefficientField P) ≤ freshRowMomentConstant D * expectation d m
    (hilbertEnergyPolynomial (fun rb : Fin m × _ => Q rb.2)) at hrow
  rw [hs_repeat_rows,show hilbertEnergyPolynomial Q = (d:ℝ) • hilbertEnergyPolynomial (columnOccupancyField P)
    from hs_single_column_free_output P,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hrow
  have hc := column_field_energy hd D hD P hP
  apply hrow.trans
  calc
    _ ≤ freshRowMomentConstant D*((m:ℝ)*((d:ℝ)*(columnOccupancyMomentConstant D*fieldEnergy P))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by unfold freshRowMomentConstant; positivity)
    _ = _ := by ring

/-- The fourth and second Hermite branches both gain four inverse powers
of the dimension in squared energy before the fresh sample label is counted. -/
theorem single_field_energy (hd : 0< d) (D : ℕ) (hD : 1≤ D) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀ a b, K a b ∈ chaosSubmodule d D) :
    fieldEnergy (fun ij : Fin d × Fin d => singleCreatedPolynomial K ij.1 ij.2) ≤
      ((m:ℝ)*d*singleHitMomentNumerator D/(d:ℝ)^4) *
        fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
  let E := expectation d m (∑ r : Fin m, ∑ a : Fin d, ∑ b : Fin d,
    ∑ u : Fin d, ∑ v : Fin d, nativeSingleCoefficient K r a b u v^2)
  have hh := offdiag_creation_energy D (nativeSingleCoefficient K) (nativeSingleCoefficient_mem D hD K hK)
    (contactBranch K) (fun k => by
      simpa only [Nat.cast_one,one_pow,mul_one,pow_one] using contactBranch_moment_le D hD K hK 1 k)
    (fun ij => singleFourthPolynomial K ij.1 ij.2) (fun ij => singleSecondPolynomial K ij.1 ij.2)
    (fun ij => singleFourthPolynomial_eq_masked K ij.1 ij.2) (fun ij => singleSecondPolynomial_eq_branches K ij.1 ij.2)
  change fieldEnergy (fun ij : Fin d × Fin d => singleCreatedPolynomial K ij.1 ij.2) ≤
    ((2:ℝ)^40*(D+4:ℝ)^4/(d:ℝ)^4)*E at hh
  have hcoeff := single_coefficient_energy hd D hD (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (fun ij => hK ij.1 ij.2)
  rw [show fieldEnergy (singleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)) = E
      from congrArg (expectation d m) (nativeSingleCoefficient_energy K).symm] at hcoeff
  exact hh.trans ((mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ (2:ℝ)^40*(D+4:ℝ)^4/(d:ℝ)^4)).trans_eq
    (by dsimp only [singleHitMomentNumerator]; ring))

theorem joint_field_energy (hd : 0 < d) (D : ℕ) (hD : 1 ≤ D) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀ a b, K a b ∈ chaosSubmodule d D) :
    fieldEnergy (fun ij : Fin d × Fin d => jointCreatedOperator K ij.1 ij.2) ≤
      (4*(m:ℝ)*d*singleHitMomentNumerator D/(d:ℝ)^4)*
        fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
  let P := fun ij : Fin d × Fin d => singleCreatedPolynomial K ij.1 ij.2
  have ht : fieldEnergy (fun ij : Fin d × Fin d => P (ij.2,ij.1)) = fieldEnergy P :=
    congrArg (expectation d m) (hilbertEnergyPolynomial_transpose P)
  have h := fieldEnergy_add P (fun ij : Fin d × Fin d => P (ij.2,ij.1))
  rw [ht] at h
  rw [jointCreatedOperator_eq_single_add_transpose]
  apply h.trans
  have hh := single_field_energy hd D hD K hK
  change fieldEnergy P ≤ _ at hh
  calc
    _ ≤ 2*((_ : ℝ)+_) := mul_le_mul_of_nonneg_left (add_le_add hh hh) (by norm_num)
    _ = _ := by ring

end EllipsoidFitting.Graph.SingleHitMoments

end

/-! ## `source` -/

section

/-! # Degree-slice energy for single-coordinate collisions -/

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HomogeneousSourceSlices
  GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied FreshBoundaryCovariance
  VerticalTailVariance DoubleHitMoments SingleHitMoments DoubleHit UsedBoundaryMoments

/-- Frobenius energy of the two orientations on a single homogeneous
square slice, with geometric decay in the original vertical depth. -/
theorem principal_slice_energy {d m D T V : ℕ} (hd : 0 < d) (hm' : m ≤ d^2) {γ B : ℝ}
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t) (hm : orderedMass γ f ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B) (n j : ℕ) (hn : n ≤ V) (hj : j ≤ T) :
    let H := framedSquareSlice (properHorizontalPolynomial b D f) n
    let X := fun v : Fin m → Fin d → ℝ => principalCreatedStemSourceLinear v j H
    (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) ≤
      (2:ℝ)^146*(V+T+2:ℝ)^15*(D+1:ℝ)^2*B^2*γ^j := by
  intro H resp
  let G := properHorizontalPolynomial b D f
  let p := boundarySourceDepth j
  let K := stemSourcePolynomial (d:=d) (m:=m) H j
  let s := 4*(n+j)
  let μ := gaussianSample d m
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hg := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  by_cases hz : n=0
  · subst n
    simp only [resp,H,framedSquareSlice_zero_of_horizontal_support _ hg,map_zero,frobInner_eq_sum,
      Matrix.zero_apply,zero_mul,Finset.sum_const_zero,integral_zero]
    positivity
  have hp : sourceDepthCost p=j := by cases j <;> rfl
  have hK : ∀ a b, K a b∈chaosSubmodule d s := by
    dsimp only [K]
    rw [stemSourcePolynomial_eq_sourceMap]
    simpa only [hp] using sourceMap_squareSlice_chaos (d:=d) (m:=m) G hg n p
  have h := joint_field_energy hd s (by dsimp only [s]; omega) K hK
  have hN : 0 ≤ singleHitMomentNumerator s := by
    unfold singleHitMomentNumerator freshRowMomentConstant columnOccupancyMomentConstant
    positivity
  have hc : 4*singleHitMomentNumerator s ≤ (2:ℝ)^145*(V+T+2:ℝ)^15 := by
    have h1 := jointCreated_geometric_coefficient_le n j
    change (_:ℝ)*8*(singleHitMomentNumerator s+1) ≤ _ at h1
    have h2 : 4*singleHitMomentNumerator s ≤ (n+1:ℝ)*8*(singleHitMomentNumerator s+1) := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) hN,Nat.cast_nonneg n (α:=ℝ),hN]
    exact (h2.trans h1).trans (by gcongr)
  have hc' : 4*(m:ℝ)*d*singleHitMomentNumerator s/(d:ℝ)^4 ≤ (2:ℝ)^145*(V+T+2:ℝ)^15/d := by
    have hmd : (m:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hm'
    calc
      _ ≤ 4*(d:ℝ)^2*d*singleHitMomentNumerator s/(d:ℝ)^4 := by gcongr
      _ = 4*singleHitMomentNumerator s/d := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hc hd'.le
  have hsrc : fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) ≤ 2*(D+1:ℝ)^2*B^2*d*γ^j := by
    have he := weighted_level_energy_decay (D:=D) hd hγ hcal f hf hm b hb p
      (fun τ => if τ.squares=n then (1:ℝ) else 0) (by norm_num : (0:ℝ) ≤ 1)
      (by intro i hi a; split <;> norm_num)
    have he' : (∫ v : Fin m → Fin d → ℝ, frobInner (evaluateFramed v (sourceMap H p))
        (evaluateFramed v (sourceMap H p)) ∂μ) ≤ 2*(D+1:ℝ)^2*B^2*d*1^2*γ^(p.elim 0 (fun r => r+1)) := by
      dsimp only [H]
      simp_rw [source_slice_level]
      exact he
    have he'': p.elim 0 (fun r => r+1)=j := by cases j <;> rfl
    simp only [one_pow,mul_one,he''] at he'
    change (∫ v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)) ∂μ) ≤ _
    simpa only [K,stemSourcePolynomial_eq_sourceMap,p,hilbertEnergyPolynomial,map_sum,map_pow,
      Fintype.sum_prod_type,framedPolynomial_eval,frobInner_eq_sum,pow_two,map_mul] using he'
  have hh := h.trans (mul_le_mul hc' hsrc (fieldEnergy_nonneg _) (by positivity))
  change (∫ v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc => v rc.1 rc.2)
    (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => jointCreatedOperator K ij.1 ij.2)) ∂μ) ≤ _ at hh
  apply (show (∫ v, frobInner (resp v) (resp v) ∂gaussianSample d m) ≤
      (2:ℝ)^145*(V+T+2:ℝ)^15/d*(2*(D+1:ℝ)^2*B^2*d*γ^j) by
    simpa only [resp,K,principalCreatedStemSourceLinear_apply,hilbertEnergyPolynomial,map_sum,map_pow,
      evalPolyMatrix_apply,Fintype.sum_prod_type,frobInner_eq_sum,pow_two,map_mul] using hh).trans_eq
  field_simp

/-- Summing dependent square slices costs at most the square of their
number. This also applies to the finite root-return weights. -/
theorem weighted_slice_sum_energy {d m D S T : ℕ} (hd : 0 < d) (hm' : m ≤ d^2) {γ B Q : ℝ}
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B)
    (j : ℕ) (hj : j ≤ T) (w : ℕ → ℝ) (hw : ∀ n ≤ 3*(D*S)+1, |w n| ≤ Q) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let X := fun v : Fin m → Fin d → ℝ => ∑ n ∈ Finset.range (V+1),
      w n • principalCreatedStemSourceLinear v j (framedSquareSlice H n)
    (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) ≤
      (V+1:ℝ)^2*Q^2*((2:ℝ)^146*(V+T+2:ℝ)^15*(D+1:ℝ)^2*B^2*γ^j) := by
  intro H V resp
  let μ := gaussianSample d m
  let E (n : ℕ) (v : Fin m → Fin d → ℝ) := principalCreatedStemSourceLinear v j (framedSquareSlice H n)
  let M := (2:ℝ)^146*(V+T+2:ℝ)^15*(D+1:ℝ)^2*B^2*γ^j
  have hi (n : ℕ) : Integrable (fun v => frobInner (E n v) (E n v)) μ := by
    have hp (a b : Fin d) : IsPolyFn (fun v => E n v a b) :=
      ⟨jointCreatedOperator (stemSourcePolynomial (framedSquareSlice H n) j) a b, fun _ => rfl⟩
    simpa only [pow_one] using frob_pow_integrable _ hp 1
  have ht := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => frobInner_self_nonneg (resp v)))
    ((integrable_finsetSum (Finset.range (V+1)) (fun n _ => (hi n).const_mul ((w n)^2))).const_mul ((V+1:ℕ):ℝ))
    (Filter.Eventually.of_forall (fun v => by
      simpa only [Finset.card_range,frob_smul_self] using frob_sum_le_card
        (Finset.range (V+1)) (fun n => w n • E n v)))
  apply ht.trans
  simp only [integral_const_mul,integral_finsetSum _ (fun n _ => (hi n).const_mul _)]
  have hbound (n : ℕ) (hn : n ∈ Finset.range (V+1)) :
      (w n)^2*(∫ v, frobInner (E n v) (E n v) ∂μ) ≤ Q^2*M := by
    have hn' := Finset.mem_range.mp hn
    apply mul_le_mul _ (principal_slice_energy (D:=D) hd hm' hγ hcal f hf hm b hb n j (by omega) hj)
      (integral_nonneg fun _ => frobInner_self_nonneg _) (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw n (by omega)) 2
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  dsimp only [M]
  generalize (2:ℝ)^146*(V+T+2:ℝ)^15*(D+1:ℝ)^2*B^2*γ^j = u
  rw [sq (V+1:ℝ)]
  ac_rfl

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `response` -/

section

/-! # Image and finite root-return responses of the single-coordinate collision -/

open Filter Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative UsedBoundaryMoments ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HomogeneousSourceSlices
  MPInsertion.GaussianIBP VerticalLongFiniteCoefficients VerticalLongNormalOccupied FreshBoundaryCovariance
  VerticalTailVariance DoubleHit CompressedLiftGram MPForcedRecurrence MPInverse

private theorem finite_energy_failure {d m T : ℕ} (hd : 0 < d) (P : ℕ → (Fin m → Fin d → ℝ) → Mat d)
    (hP : ∀ j, Integrable (fun v => frobInner (P j v) (P j v)) (gaussianSample d m))
    {M : ℝ} (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (h : ∀ j ≤ T, ∫ v, frobInner (P j v) (P j v) ∂gaussianSample d m ≤ M*a j) :
    gaussianSample d m {v | ∃ j ≤ T, (d:ℝ)*a j < frobInner (P j v) (P j v)} ≤
      ENNReal.ofReal ((T+1:ℝ)*M/d) := by
  let μ := gaussianSample d m
  let S (j : ℕ) := {v | (d:ℝ)*a j < frobInner (P j v) (P j v)}
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh (j : ℕ) (hj : j ∈ Finset.range (T+1)) : μ (S j) ≤ ENNReal.ofReal (M/d) := by
    have hp := mul_pos hd' (ha j)
    apply (((hP j).div_const ((d:ℝ)*a j)).measure_le_integral
      (.of_forall fun v => div_nonneg (frobInner_self_nonneg _) hp.le)
      (fun v hv => (one_le_div hp).mpr (le_of_lt hv))).trans
    rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right (h j (by have := Finset.mem_range.mp hj; omega)) hp.le).trans_eq
    field_simp [(ha j).ne']
  apply ((measure_mono (show {v | ∃ j ≤ T, (d:ℝ)*a j < frobInner (P j v) (P j v)} ⊆
      ⋃ j ∈ Finset.range (T+1), S j from fun v ⟨j,hj,hv⟩ =>
        Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),hv⟩⟩)).trans
    (measure_biUnion_finset_le _ _)).trans (le_trans (Finset.sum_le_sum hh) ?_)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  exact le_of_eq (by ring)

private theorem endpoint_of_source {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    {γ r : ℝ} (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (T : ℕ) (hr : 0 ≤ r)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (hs : frobInner (principalCreatedSource H v T) (principalCreatedSource H v T) ≤ (d:ℝ)*((15/16:ℝ)^T)^2)
    (hn : (8000000*(T+1:ℝ)^2*(15/16:ℝ)^T)^2*d ≤ r^2) :
    QFBound (principalKernelEndpoint H v γ T) r := by
  let a := Real.sqrt (d:ℝ)*(15/16:ℝ)^T
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have he : a^2=(d:ℝ)*((15/16:ℝ)^T)^2 := by rw [show a=Real.sqrt d*(15/16:ℝ)^T from rfl,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := JacobiKernel.qfBound_sub_offdiagInverseProjection v (isUnit_det_of_mp_window hγ hu hG)
    (principalCreatedSource_isSymm H v T) (offdiagProjection_eq_self_of_diag_zero _ (principalCreatedSource_diag H v T))
    ha (hs.trans_eq he.symm)
  have hcoeff : |γ/(1-γ)^2| ≤ 12 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ γ/(1-γ)^2)]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1-γ))).mpr
    nlinarith [sq_nonneg (γ-3/4)]
  have hnum : (8000000*(T+1:ℝ)^2)*a ≤ r := by
    apply (sq_le_sq₀ (by positivity) hr).mp
    rw [mul_pow,he]
    exact (le_of_eq (by ring)).trans hn
  apply ((h.smul ((-1:ℝ)^T)).smul (γ/(1-γ)^2)).mono
  rw [abs_neg_one_pow,one_mul]
  apply (mul_le_mul_of_nonneg_right hcoeff (by positivity : 0≤2*a)).trans
  apply le_trans _ hnum
  have h24 : 24 ≤ 8000000*(T+1:ℝ)^2 := by nlinarith [sq_nonneg (T:ℝ),Nat.cast_nonneg (α:=ℝ) T]
  nlinarith only [mul_le_mul_of_nonneg_right h24 ha]

/-- The geometric image and the finite root-return defect have simultaneous
operator bounds for an arbitrary signed retained source. -/
theorem single_responses_failure {d m D S T : ℕ} (hd : 0 < d) (hm' : m ≤ d^2) {γ B r : ℝ}
    (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hs : ∀ t ∈ f.support, t.cost ≤ S) (hm : orderedMass γ f ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B) (hr : 0 ≤ r) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := (V+T+2:ℝ)
    2*(V+T)+2 ≤ d →
    (8000000*(T+1:ℝ)^2*(15/16:ℝ)^T)^2*d ≤ r^2 →
    primitiveFrobConstant^2*(T+1:ℝ)^4*((d:ℝ)*(4*W/d)^2) ≤ r^2 →
    gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000:ℝ)) ∧
      (¬QFBound (principalImageResponse H v γ T) r ∨ ¬QFBound (principalKernelEndpoint H v γ T) r ∨
        ¬QFBound (centeredFiniteDefectResponse H v γ T) r ∨
        ∃ j ≤ T, (d:ℝ)*((15/16:ℝ)^j)^2 < frobInner (principalCreatedSource H v j) (principalCreatedSource H v j))} ≤
      ENNReal.ofReal (2*(T+1:ℝ)*(V+1:ℝ)^2*(2:ℝ)^146*W^15*(D+1:ℝ)^2*B^2/d) := by
  intro H V W hcap hnumI hnumD
  let μ := gaussianSample d m
  let Q := 4*W/(d:ℝ)
  let M := (V+1:ℝ)^2*((2:ℝ)^146*W^15*(D+1:ℝ)^2*B^2)
  let I := fun n (v : Fin m → Fin d → ℝ) => principalCreatedSource H v n
  let F := fun n (v : Fin m → Fin d → ℝ) => centeredDefectSource H v n
  let A := {v | ∃ j ≤ T, (d:ℝ)*((15/16:ℝ)^j)^2 < frobInner (I j v) (I j v)}
  let Z := {v | ∃ j ≤ T, (d:ℝ)*Q^2 < frobInner (F j v) (F j v)}
  have hQ : 0 < Q := by dsimp only [Q,W]; positivity
  have hM : 0 ≤ M := by dsimp only [M,W]; positivity
  have hpos : 0 ≤ γ := by linarith
  have hg := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hv (τ : FramedShape) (hτ : τ ∈ H.support) : τ.squares ≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2) ≤ V at h
    omega
  have hI : μ A ≤ ENNReal.ofReal ((T+1:ℝ)*M/d) := by
    refine finite_energy_failure hd I (fun j => ?_) (fun j => ((15/16:ℝ)^j)^2) (fun j => by positivity) ?_
    · simpa only [pow_one] using (frob_pow_integrable (I _) (principalCreatedSource_isPolyFn H _) 1)
    intro j hj
    have he (v : Fin m → Fin d → ℝ) : (∑ n ∈ Finset.range (V+1),
        (1:ℝ) • principalCreatedStemSourceLinear v j (framedSquareSlice H n)) = -I j v := by
      simp only [one_smul,←map_sum,sum_framedSquareSlice H V hv]
      simp only [principalCreatedStemSourceLinear_apply,I,principalCreatedSource,map_neg,neg_neg]
    have hh := weighted_slice_sum_energy (S:=S) (D:=D) hd hm' hpos hcal f hf hm b hb j hj
      (fun _ => 1) (Q:=1) (by intros; norm_num)
    change (∫ v, frobInner (∑ n ∈ Finset.range (V+1), (1:ℝ) • principalCreatedStemSourceLinear v j (framedSquareSlice H n))
      (∑ n ∈ Finset.range (V+1), (1:ℝ) • principalCreatedStemSourceLinear v j (framedSquareSlice H n)) ∂μ) ≤ _ at hh
    simp_rw [he] at hh
    simp only [frobInner_eq_sum,Matrix.neg_apply,neg_mul_neg,one_pow,mul_one] at hh
    simp only [frobInner_eq_sum]
    apply hh.trans
    have hpow : γ^j ≤ ((15/16:ℝ)^j)^2 := by
      rw [←pow_mul,Nat.mul_comm j 2,pow_mul]
      exact pow_le_pow_left₀ hpos (by linarith only [hu]) _
    apply (le_of_eq (show _ = M*γ^j by dsimp only [M,W,V]; ring)).trans (mul_le_mul_of_nonneg_left hpow hM)
  have hZ : μ Z ≤ ENNReal.ofReal ((T+1:ℝ)*M/d) := by
    refine finite_energy_failure hd F (fun j => ?_) (fun _ => Q^2) (fun _ => sq_pos_of_pos hQ) ?_
    · simpa only [pow_one] using (frob_pow_integrable (F _) (centeredDefectSource_isPolyFn H _) 1)
    intro j hj
    let w := fun n => rootReturnCoefficientAt d n j-1
    have hw (n : ℕ) (hn : n ≤ V) : |w n| ≤ Q := by
      apply (abs_rootReturnCoefficientAt_sub_one_le n j (by omega)).trans
      dsimp only [Q,W]
      gcongr
      push_cast
      linarith [show (n:ℝ) ≤ V by exact_mod_cast hn,show (j:ℝ) ≤ T by exact_mod_cast hj]
    have he (v : Fin m → Fin d → ℝ) : (∑ n ∈ Finset.range (V+1),
        w n • principalCreatedStemSourceLinear v j (framedSquareSlice H n)) = F j v := by
      have h := congrArg (centeredDefectSourceLinear v j) (sum_framedSquareSlice H V hv)
      rw [map_sum] at h
      change _ = centeredDefectSourceLinear v j H
      rw [←h]
      apply Finset.sum_congr rfl
      intro n _
      rw [centeredDefectSourceLinear_apply,jointCreated_rootDefect_squareSlice H
        (fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (hg τ hτ))
        (fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (hg τ hτ)),map_smul]
      rfl
    have hh := weighted_slice_sum_energy (S:=S) (D:=D) hd hm' hpos hcal f hf hm b hb j hj w hw
    change (∫ v, frobInner (∑ n ∈ Finset.range (V+1), w n • principalCreatedStemSourceLinear v j (framedSquareSlice H n))
      (∑ n ∈ Finset.range (V+1), w n • principalCreatedStemSourceLinear v j (framedSquareSlice H n)) ∂μ) ≤ _ at hh
    simp_rw [he] at hh
    apply hh.trans
    have hpow := pow_le_one₀ hpos (show γ ≤ 1 by linarith) (n:=j)
    calc
      _ = (M*Q^2)*γ^j := by
        have rearrange (a b c e : ℝ) : a*b*(c*e)=(a*c*b)*e := by ring
        exact rearrange _ _ _ _
      _ ≤ M*Q^2 := mul_le_of_le_one_right (mul_nonneg hM (sq_nonneg _)) hpow
  apply ((measure_mono (show _ ⊆ A ∪ Z from ?_)).trans (measure_union_le A Z)).trans ((add_le_add hI hZ).trans_eq ?_)
  · rintro v ⟨hG,hbad⟩
    by_contra! hn
    simp only [Set.mem_union,not_or,A,Z,Set.mem_ofPred_eq,not_exists,not_and,not_lt] at hn
    rcases hbad with h | h | h | ⟨j,hj,h⟩
    · exact h (QFBound_of_frobInner_self_le (principalImageResponse_isSymm H v γ T) hr
        ((principalImageResponse_frob_le H v hγ hu hG T (Nat.cast_nonneg _) hn.1).trans hnumI))
    · exact h (endpoint_of_source H v hγ hu T hr hG (hn.1 T le_rfl) hnumI)
    · apply h
      apply QFBound_of_frobInner_self_le (centeredFiniteDefectResponse_isSymm H v γ T) hr
      rw [centeredFiniteDefectResponse_eq_forcing_response]
      apply (finite_forcing_response_frob_le v hγ hu hG _ _ T (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg Q))
        (map_zero _) (fun j _ => offdiagProjection_eq_self_of_diag_zero _ (fun i => by simp [centeredDefectSource_diag]))
        (by simp [frobInner_eq_sum]; positivity) (fun j hj => ?_)).trans hnumD
      simpa only [frobInner_eq_sum,Matrix.neg_apply,neg_mul_neg] using hn.2 j hj.le
    · exact (not_lt_of_ge (hn.1 j hj)) h
  · rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    rw [←add_div,←two_mul]
    dsimp only [M]
    ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
