import graph.truncation_variance

/-!
# Collecting signed coefficients by graph isomorphism class

The paired-label variance is a sum of squares of the coefficients after graph
isomorphism classes are collected. This identity permits comparison of exact
finite-dimensional covariance with leading variance for arbitrary signed
expansions, including cancellation between distinct ordered derivations.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
open Quantitative

namespace BipartiteShape.Iso

/-- Postcomposition transports automorphisms to isomorphisms to a fixed target. -/
def postcompEquiv {τ σ : BipartiteShape} (e : Iso τ σ) : Iso τ τ ≃ Iso τ σ where
  toFun f := f.trans e
  invFun f := f.trans e.symm
  left_inv f := by
    apply Iso.ext <;> ext x <;> simp [Iso.trans, Iso.symm]
  right_inv f := by
    apply Iso.ext <;> ext x <;> simp [Iso.trans, Iso.symm]

theorem card_eq_self {τ σ : BipartiteShape} (e : Iso τ σ) :
    Fintype.card (Iso τ σ) = Fintype.card (Iso τ τ) :=
  (Fintype.card_congr (postcompEquiv e)).symm

end BipartiteShape.Iso

namespace Cactus

/-- Boundary-preserving isomorphism of the concrete encoded graphs. -/
def graphSetoid : Setoid DerivationTree where
  r t u := Nonempty (BipartiteShape.Iso (encode t).toShape (encode u).toShape)
  iseqv := ⟨fun _ => ⟨BipartiteShape.Iso.refl _⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The actual graph isomorphism class of an ordered derivation. -/
def GraphClass := Quotient graphSetoid

def graphClass (t : DerivationTree) : GraphClass := Quotient.mk graphSetoid t

theorem graphClass_eq_iff (t u : DerivationTree) : graphClass t = graphClass u ↔
    Nonempty (BipartiteShape.Iso (encode t).toShape (encode u).toShape) :=
  Quotient.eq_iff_equiv

theorem leadingCovariance_eq_self (γ : ℝ) {t u : DerivationTree}
    (e : BipartiteShape.Iso (encode t).toShape (encode u).toShape) :
    leadingCovariance γ t u = leadingCovariance γ t t := by
  unfold leadingCovariance
  rw [e.card_eq_self]

theorem leadingCovariance_self_congr (γ : ℝ) {t u : DerivationTree}
    (h : graphSetoid.r t u) : leadingCovariance γ t t = leadingCovariance γ u u := by
  obtain ⟨e⟩ := h
  calc
    _ = leadingCovariance γ t u := (leadingCovariance_eq_self γ e).symm
    _ = leadingCovariance γ u t := leadingCovariance_symm γ t u
    _ = _ := leadingCovariance_eq_self γ e.symm

/-- Weight of an isomorphism class in the leading covariance kernel. -/
noncomputable def classWeight (γ : ℝ) : GraphClass → ℝ :=
  Quotient.lift (fun t => leadingCovariance γ t t) (fun _ _ h => leadingCovariance_self_congr γ h)

@[simp] theorem classWeight_graphClass (γ : ℝ) (t : DerivationTree) :
    classWeight γ (graphClass t) = leadingCovariance γ t t := rfl

theorem classWeight_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (C : GraphClass) :
    0 ≤ classWeight γ C := by
  induction C using Quotient.inductionOn with
  | h t => exact leadingCovariance_nonneg hγ t t

/-- The kernel is constant on a graph class and zero between distinct classes. -/
theorem leadingCovariance_eq_classWeight (γ : ℝ) (t u : DerivationTree) :
    leadingCovariance γ t u =
      if graphClass t = graphClass u then classWeight γ (graphClass t) else 0 := by
  by_cases h : graphClass t = graphClass u
  · rw [ite_eq_left h, classWeight_graphClass]
    obtain ⟨e⟩ := (graphClass_eq_iff t u).mp h
    exact leadingCovariance_eq_self γ e
  · rw [ite_eq_right h]
    have hz : Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) = 0 := by
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun e => h ((graphClass_eq_iff t u).mpr ⟨e⟩)⟩
    simp [leadingCovariance, hz]

end Cactus

/-- A class-constant diagonal kernel is the weighted sum of the squares of
its collected coefficients. No sign restriction on the coefficients is needed. -/
theorem sum_class_kernel_eq {α β : Type*} (s : Finset α) (c : α → ℝ)
    (classOf : α → β) (w : β → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, c a * c b *
      (if classOf a = classOf b then w (classOf a) else 0)) =
      ∑ C ∈ s.image classOf, w C * (∑ a ∈ s with classOf a = C, c a) ^ 2 := by
  classical
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := s.image classOf) (g := classOf)
    (fun a ha => Finset.mem_image_of_mem classOf ha)
    (fun a => ∑ b ∈ s, c a * c b *
      (if classOf a = classOf b then w (classOf a) else 0))
  rw [← hpart]
  apply Finset.sum_congr rfl
  intro C _hC
  have hinner (a : α) (ha : a ∈ s.filter (fun a => classOf a = C)) :
      (∑ b ∈ s, c a * c b * (if classOf a = classOf b then w (classOf a) else 0)) =
        c a * (∑ b ∈ s with classOf b = C, c b) * w C := by
    have haC := (Finset.mem_filter.mp ha).2
    rw [haC, Finset.sum_filter]
    simp only [mul_ite, mul_zero]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : classOf b = C
    · simp [h]
    · have h' : C ≠ classOf b := Ne.symm h
      simp [h, h']
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

namespace ProperRecursion

/-- Signed coefficients are collected over genuine graph isomorphism classes. -/
theorem leadingVariance_eq_sum_class_squares (γ : ℝ) (f : DerivationTree →₀ ℝ) :
    leadingVariance γ f = ∑ C ∈ f.support.image Cactus.graphClass,
      Cactus.classWeight γ C *
        (∑ t ∈ f.support with Cactus.graphClass t = C, f t) ^ 2 := by
  simp_rw [leadingVariance, Cactus.leadingCovariance_eq_classWeight]
  exact sum_class_kernel_eq f.support f Cactus.graphClass (Cactus.classWeight γ)

/-- Leading variance is nonnegative even when ordered coefficients have opposite signs. -/
theorem leadingVariance_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (f : DerivationTree →₀ ℝ) :
    0 ≤ leadingVariance γ f := by
  rw [leadingVariance_eq_sum_class_squares]
  exact Finset.sum_nonneg fun C _ => mul_nonneg (Cactus.classWeight_nonneg hγ C) (sq_nonneg _)

end ProperRecursion
end EllipsoidFitting.Graph
