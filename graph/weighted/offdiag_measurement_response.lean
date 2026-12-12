import graph.backtrack_leading_covariance
import graph.variance.classes
import graph.polynomial.matrix_norm_moments
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import graph.offdiag.graph_terminal_decay

/-!
# Offdiag measurement response

This module collects the following parts, each in its own section:

- `backtrack_variance`: Signed coefficient summation of the finite backtrack norm correction
- `sum_moment_transfer`: Weighted finite convolution sums retain the sum of moment radii
- `offdiag_measurement_response`: Actual weighted sample response at the input operator-norm scale
-/

/-! ## `backtrack_variance` -/

section

/-!
# Signed coefficient summation of the finite backtrack norm correction

The finite extension ratio is constant on genuine graph-isomorphism classes.
Consequently signed coefficients are collected before bounding the depletion;
their entire leading covariance mass is the existing variance, not an L1 loss.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open Quantitative ProperRecursion BipartiteShape FramedShape

noncomputable def graphClassCost : Cactus.GraphClass → ℕ :=
  Quotient.lift (fun t : DerivationTree => t.cost) (by
    intro t u h
    obtain ⟨e⟩ := h
    simpa only [Fintype.card_fin,FramedShape.toShape_squares,Cactus.encode_squares] using
      Fintype.card_congr e.square)

@[simp] theorem graphClassCost_mk (t : DerivationTree) :
    graphClassCost (Cactus.graphClass t)=t.cost := rfl

noncomputable def weightedCovariance (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (r : Cactus.GraphClass → ℝ) : ℝ :=
  ∑ t ∈ f.support, ∑ u ∈ f.support,
    f t*f u*Cactus.leadingCovariance γ t u*r (Cactus.graphClass u)

theorem weightedCovariance_eq_classes (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (r : Cactus.GraphClass → ℝ) :
    weightedCovariance γ f r = ∑ C ∈ f.support.image Cactus.graphClass,
      (Cactus.classWeight γ C*r C)*(∑ t ∈ f.support with Cactus.graphClass t=C, f t)^2 := by
  unfold weightedCovariance
  calc
    _ = ∑ t ∈ f.support, ∑ u ∈ f.support, f t*f u*
        (if Cactus.graphClass t=Cactus.graphClass u then
          Cactus.classWeight γ (Cactus.graphClass t)*r (Cactus.graphClass t) else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro u hu
      rw [Cactus.leadingCovariance_eq_classWeight]
      by_cases h : Cactus.graphClass t=Cactus.graphClass u
      · simp only [h,ite_true]
        ring
      · simp only [h,ite_false,mul_zero,zero_mul]
    _ = _ := sum_class_kernel_eq f.support f Cactus.graphClass (fun C => Cactus.classWeight γ C*r C)

/-- A probability-weighted scalar depletion bound for arbitrary signed
coefficients; no separated or nonnegative expansion is assumed. -/
theorem weightedCovariance_depletion {γ : ℝ} (hγ : 0 ≤ γ)
    (f : DerivationTree →₀ ℝ) (hvar : leadingVariance γ f=1)
    (r : Cactus.GraphClass → ℝ) (B : ℝ)
    (hr0 : ∀ C ∈ f.support.image Cactus.graphClass, 0 ≤ r C)
    (hr1 : ∀ C ∈ f.support.image Cactus.graphClass, r C ≤ 1)
    (hrB : ∀ C ∈ f.support.image Cactus.graphClass, 1-r C ≤ B) :
    0 ≤ weightedCovariance γ f r ∧ 0 ≤ 1-weightedCovariance γ f r ∧
      1-weightedCovariance γ f r ≤ B := by
  let T := f.support.image Cactus.graphClass
  let w := fun C => Cactus.classWeight γ C*(∑ t ∈ f.support with Cactus.graphClass t=C, f t)^2
  have hw (C : Cactus.GraphClass) : 0 ≤ w C :=
    mul_nonneg (Cactus.classWeight_nonneg hγ C) (sq_nonneg _)
  have hm : (∑ C ∈ T, w C)=1 := by
    simpa only [leadingVariance_eq_sum_class_squares,T,w] using hvar
  have he : weightedCovariance γ f r=∑ C ∈ T, w C*r C := by
    rw [weightedCovariance_eq_classes]
    apply Finset.sum_congr rfl
    intro C hC
    dsimp only [w]
    ring
  have hd : 1-weightedCovariance γ f r=∑ C ∈ T, w C*(1-r C) := by
    rw [he]
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,hm]
  refine ⟨?_,?_,?_⟩
  · rw [he]
    exact Finset.sum_nonneg (fun C hC => mul_nonneg (hw C) (hr0 C hC))
  · rw [hd]
    exact Finset.sum_nonneg (fun C hC => mul_nonneg (hw C) (sub_nonneg.mpr (hr1 C hC)))
  · rw [hd]
    calc
      _ ≤ ∑ C ∈ T, w C*B := Finset.sum_le_sum (fun C hC =>
        mul_le_mul_of_nonneg_left (hrB C hC) (hw C))
      _ = B := by rw [← Finset.sum_mul,hm,one_mul]

noncomputable def classBacktrackRatio (ν : FramedShape) (d m : ℕ)
    (C : Cactus.GraphClass) : ℝ :=
  finiteExtensionRatio m ν.toShape.squares (graphClassCost C)*
    finiteExtensionRatio d ν.toShape.circles (2*graphClassCost C)

@[simp] theorem classBacktrackRatio_mk (ν : FramedShape) (d m : ℕ) (t : DerivationTree) :
    classBacktrackRatio ν d m (Cactus.graphClass t)=
      backtrackExtensionRatio (Cactus.encode t) ν d m := by
  simp only [classBacktrackRatio,graphClassCost_mk,backtrackExtensionRatio,
    FramedShape.toShape_squares,Cactus.encode_squares,Cactus.encode_circles,Nat.add_sub_cancel]

noncomputable def normTailCoefficient (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (ν : FramedShape) (d m : ℕ) : ℝ := weightedCovariance γ f (classBacktrackRatio ν d m)

/-- The entire signed backtrack coefficient has a uniform finite-label
error, with the variance normalization paying its isomorphism multiplicity. -/
theorem normTailCoefficient_depletion {γ : ℝ} (hγ : 0 ≤ γ)
    (f : DerivationTree →₀ ℝ) (hvar : leadingVariance γ f=1) {D d m : ℕ}
    (hd : 0 < d) (hm : 0 < m)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (ν : FramedShape) :
    0 ≤ normTailCoefficient γ f ν d m ∧
      0 ≤ 1-normTailCoefficient γ f ν d m ∧
      1-normTailCoefficient γ f ν d m ≤
        ((ν.toShape.circles+D:ℕ):ℝ)^2/d+((ν.toShape.squares+D:ℕ):ℝ)^2/m := by
  apply weightedCovariance_depletion hγ f hvar
  · intro C hC
    unfold classBacktrackRatio
    exact mul_nonneg (finiteExtensionRatio_nonneg _ _ _) (finiteExtensionRatio_nonneg _ _ _)
  · intro C hC
    have hx := finiteExtensionRatio_le_one hm ν.toShape.squares (graphClassCost C)
    have hy := finiteExtensionRatio_le_one hd ν.toShape.circles (2*graphClassCost C)
    have hx0 := finiteExtensionRatio_nonneg m ν.toShape.squares (graphClassCost C)
    have hy0 := finiteExtensionRatio_nonneg d ν.toShape.circles (2*graphClassCost C)
    unfold classBacktrackRatio
    nlinarith
  · intro C hC
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
    rw [classBacktrackRatio_mk]
    have hbudget := hsize t ht
    rw [BipartiteShape.vertexCount,FramedShape.toShape_squares,
      Cactus.encode_squares,Cactus.encode_circles] at hbudget
    have hsq : t.cost ≤ D := by omega
    have hci : 2*t.cost ≤ D := by omega
    have hh := (backtrackExtensionRatio_deficit_le (Cactus.encode t) ν hd hm).2
    simp only [FramedShape.toShape_squares,Cactus.encode_squares,Cactus.encode_circles,
      Nat.add_sub_cancel] at hh
    apply hh.trans
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.add_le_add_left hci ν.toShape.circles
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.add_le_add_left hsq ν.toShape.squares

noncomputable def classTerminalRatio (d m : ℕ) (C : Cactus.GraphClass) : ℝ :=
  finiteExtensionRatio m 0 (graphClassCost C)*finiteExtensionRatio d 1 (2*graphClassCost C)

@[simp] theorem classTerminalRatio_mk (d m : ℕ) (t : DerivationTree) :
    classTerminalRatio d m (Cactus.graphClass t)=terminalBacktrackRatio (Cactus.encode t) d m := by
  simp only [classTerminalRatio,graphClassCost_mk,terminalBacktrackRatio,
    FramedShape.toShape_squares,Cactus.encode_squares,Cactus.encode_circles,Nat.add_sub_cancel]

noncomputable def normTerminalCoefficient (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (d m : ℕ) : ℝ := weightedCovariance γ f (classTerminalRatio d m)

theorem normTerminalCoefficient_depletion {γ : ℝ} (hγ : 0 ≤ γ)
    (f : DerivationTree →₀ ℝ) (hvar : leadingVariance γ f=1) {D d m : ℕ}
    (hd : 0 < d) (hm : 0 < m)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) :
    0 ≤ normTerminalCoefficient γ f d m ∧
      0 ≤ 1-normTerminalCoefficient γ f d m ∧
      1-normTerminalCoefficient γ f d m ≤ (D:ℝ)^2/d+(D:ℝ)^2/m := by
  apply weightedCovariance_depletion hγ f hvar
  · intro C hC
    unfold classTerminalRatio
    exact mul_nonneg (finiteExtensionRatio_nonneg _ _ _) (finiteExtensionRatio_nonneg _ _ _)
  · intro C hC
    have hx := finiteExtensionRatio_le_one hm 0 (graphClassCost C)
    have hy := finiteExtensionRatio_le_one hd 1 (2*graphClassCost C)
    have hx0 := finiteExtensionRatio_nonneg m 0 (graphClassCost C)
    have hy0 := finiteExtensionRatio_nonneg d 1 (2*graphClassCost C)
    unfold classTerminalRatio
    nlinarith
  · intro C hC
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
    have hbudget := hsize t ht
    rw [BipartiteShape.vertexCount,FramedShape.toShape_squares,
      Cactus.encode_squares,Cactus.encode_circles] at hbudget
    have hs : t.cost ≤ D := by omega
    have hc : 1+2*t.cost ≤ D := by omega
    have hh := (finiteExtensionRatio_product_deficit_le hd hm 1 (2*t.cost) 0 t.cost).2
    change 1-(finiteExtensionRatio m 0 t.cost*finiteExtensionRatio d 1 (2*t.cost)) ≤ _
    rw [mul_comm]
    apply hh.trans
    simp only [zero_add]
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hc) 2
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) 2

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `sum_moment_transfer` -/

section

/-! # Weighted finite convolution sums retain the sum of moment radii -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Jensen with weights proportional to the desired radii. This pays the
sum of radii, without a factor equal to the number of summands. -/
theorem sum_pow_le_weighted_radii {ι : Type*} (s : Finset ι) (p : ℕ)
    (x r : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (hr : ∀ i ∈ s, 0 < r i)
    (hR : 0 < ∑ i ∈ s, r i) :
    (∑ i ∈ s, x i)^p ≤ (∑ i ∈ s, r i)^p*
      ∑ i ∈ s, (r i/(∑ i ∈ s, r i))*(x i/r i)^p := by
  let R := ∑ i ∈ s, r i
  have hR0 : 0 < R := hR
  have hw : ∑ i ∈ s, r i/R = 1 := by rw [← Finset.sum_div]; exact div_self hR0.ne'
  have hsum : ∑ i ∈ s, (r i/R)*(x i/r i) = (∑ i ∈ s, x i)/R := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [(hr i hi).ne',hR0.ne']
  have hj := (convexOn_pow (𝕜 := ℝ) p).map_sum_le
    (t := s) (w := fun i => r i/R) (p := fun i => x i/r i)
    (fun i hi => div_nonneg (hr i hi).le hR0.le) hw
    (fun i hi => div_nonneg (hx i hi) (hr i hi).le)
  simp only [smul_eq_mul] at hj
  rw [hsum,div_pow] at hj
  have hm := mul_le_mul_of_nonneg_left hj (pow_nonneg hR0.le p)
  simpa only [mul_div_cancel₀ _ (pow_ne_zero p hR0.ne')] using hm

/-- A finite sum of actual matrix-valued statistics has the sum of their
moment radii. Each input is an ordinary scalar norm moment. -/
theorem integral_norm_sum_pow_le_of_radii
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {d p : ℕ}
    (s : Finset ι) (A : ι → α → Mat d) (r : ι → ℝ) (hp : 0 < p)
    (hr : ∀ i ∈ s, 0 < r i) {M : ℝ}
    (hI : ∀ i ∈ s, Integrable (fun v => ‖A i v‖^p) μ)
    (hB : ∀ i ∈ s, (∫ v, ‖A i v‖^p ∂μ) ≤ M*(r i)^p) :
    (∫ v, ‖∑ i ∈ s, A i v‖^p ∂μ) ≤ M*(∑ i ∈ s, r i)^p := by
  by_cases hs : s.Nonempty
  · let R := ∑ i ∈ s, r i
    have hR : 0 < R := by
      obtain ⟨i,hi⟩ := hs
      exact Finset.sum_pos' (fun j hj => (hr j hj).le) ⟨i,hi,hr i hi⟩
    have hmajor : Integrable (fun v => R^p*∑ i ∈ s, (r i/R)*(‖A i v‖^p/(r i)^p)) μ := by
      exact (integrable_finsetSum s (fun i hi => ((hI i hi).div_const _).const_mul _)).const_mul _
    have hpoint (v : α) : ‖∑ i ∈ s, A i v‖^p ≤
        R^p*∑ i ∈ s, (r i/R)*(‖A i v‖^p/(r i)^p) := by
      apply (pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le s (fun i => A i v)) p).trans
      simpa only [div_pow] using sum_pow_le_weighted_radii s p
        (fun i => ‖A i v‖) r (fun i _ => norm_nonneg _) hr hR
    calc
      _ ≤ ∫ v, R^p*∑ i ∈ s, (r i/R)*(‖A i v‖^p/(r i)^p) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => pow_nonneg (norm_nonneg _) p))
          hmajor (Filter.Eventually.of_forall hpoint)
      _ = R^p*∑ i ∈ s, (r i/R)*((∫ v, ‖A i v‖^p ∂μ)/(r i)^p) := by
        rw [integral_const_mul,integral_finsetSum s
          (fun i hi => ((hI i hi).div_const _).const_mul _)]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_const_mul,integral_div]
      _ ≤ R^p*∑ i ∈ s, (r i/R)*M := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR.le p)
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (pow_pos (hr i hi) p)).mpr (hB i hi))
          (div_nonneg (hr i hi).le hR.le)
      _ = _ := by
        rw [← Finset.sum_mul,← Finset.sum_div]
        change R^p*(R/R*M) = M*R^p
        rw [div_self hR.ne',one_mul,mul_comm]
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he,hp.ne']

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `offdiag_measurement_response` -/

section

/-! # Actual weighted sample response at the input operator-norm scale

A sample multiplier of size η is transferred through any actual sample
matrix of norm C. The source norm is measured at its genuine d^(-1/2)
scale, so this estimate keeps the resulting factor η rather than losing
it to the Frobenius dimension.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem weighted_constraintMap_energy_le_scaled_norm {d m : ℕ} (hd : 0 < d)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (H : Mat d)
    (hH : offdiagProjection d H=H) (r : Fin m → ℝ) {η R : ℝ}
    (hη : 0 ≤ η) (_hR : 0 ≤ R) (hr : ∀ a, |r a| ≤ η)
    (hRH : ‖H‖ ≤ R/Real.sqrt (d : ℝ)) :
    (fun a => r a*constraintMap v H a) ⬝ᵥ (fun a => r a*constraintMap v H a) ≤
      (2*η*R)^2 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
  have hf : frobInner H H ≤ R^2 := by
    calc
      _ ≤ (d : ℝ)*‖H‖^2 := frobInner_self_le_dim_mul_opNorm_sq H
      _ ≤ (d : ℝ)*(R/Real.sqrt (d : ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hRH 2) hdR.le
      _ = R^2 := by rw [div_pow,Real.sq_sqrt hdR.le];field_simp
  calc
    _ ≤ 4*η^2*frobInner H H := weighted_constraintMap_energy_le v hγ0 hγ1 hG H hH r hη hr
    _ ≤ 4*η^2*R^2 := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

 theorem weighted_offdiag_measurement_qfBound {d m : ℕ} (hd : 0 < d)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (H : Mat d)
    (hH : offdiagProjection d H=H) (r : Fin m → ℝ) (A : Mat m) {η R C : ℝ}
    (hη : 0 ≤ η) (hR : 0 ≤ R) (hC : 0 ≤ C) (hr : ∀ a, |r a| ≤ η)
    (hRH : ‖H‖ ≤ R/Real.sqrt (d : ℝ)) (hA : ‖A‖ ≤ C) :
    QFBound (offdiagLift v (A*ᵥ(fun a => r a*constraintMap v H a))) (4*C*η*R) := by
  convert offdiagLift_mulVec_qfBound_of_mp_window v hγ0 hγ1 hG A
    (fun a => r a*constraintMap v H a) hC (by positivity : 0 ≤ 2*η*R) hA
    (weighted_constraintMap_energy_le_scaled_norm hd v hγ0 hγ1 hG H hH r hη hR hr hRH) using 1; ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
