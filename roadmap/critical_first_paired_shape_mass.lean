import roadmap.critical_first_paired_shape
import roadmap.critical_first_branch_moments

/-! # Summing reciprocal partner shapes over both source trees

The shape reconstruction price is at most quadratic in each of the two
source costs. The calibrated second cost moment thus pays for both source
choices and all target isomorphism classes simultaneously.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof ShortCollision
open private costMoment_filter_le from roadmap.critical_first_branch_moments

/-- The normalized weight of the two destination shapes over all compatible
codes of a fixed source copy. -/
noncomputable def firstPartnerOrbitSum {f : DerivationTree →₀ ℝ} (g : DerivationTree →₀ ℝ)
    (w : Fin 16 → f.support) (e : Fin 8) : ℝ :=
  ∑ code ∈ firstMutualShapeCodes w e,
    (∑ t ∈ g.support.filter (firstShapeCodeRealizes (firstSourceTrees w e) code true), firstPairedOrbitWeight t) *
    (∑ t ∈ g.support.filter (firstShapeCodeRealizes (firstSourceTrees w e) code false), firstPairedOrbitWeight t)

private theorem pair_cost_price {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (2*a+1)*(2*b+1)*(4+24*(a+b)) ≤ 468*a^2*b^2 := by
  have hx : a ≤ a*b := by simpa using Nat.mul_le_mul_left a hb
  have hy : b ≤ a*b := by simpa using Nat.mul_le_mul_right b ha
  have h1 : 1 ≤ a*b := Nat.mul_pos ha hb
  calc _ ≤ (3*a)*(3*b)*(52*(a*b)) :=
         Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
       _ = _ := by ring

/-- Squared amplitudes of the two varying source trees pay all normalized
compatible target-orbit weights with a bound uniform in the other fourteen
positions. Only the second tree-cost moment enters. -/
theorem first_partner_orbit_sum_le_cost_moment {f g : DerivationTree →₀ ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : ∀ t ∈ g.support, Cactus.Proper t) (e : Fin 8)
    (w : f.support → f.support → Fin 16 → f.support)
    (h₁ : ∀ x y, w x y (copyFirstTree e) = x) (h₂ : ∀ x y, w x y (copySecondTree e) = y) :
    let a := fun x : f.support => γ^x.val.cost*(f x.val)^2
    (∑ x, ∑ y, a x*a y*firstPartnerOrbitSum g (w x y) e) ≤ 468*(FiniteForcing.costMoment γ f)^2 := by
  intro a
  let m := fun x : f.support => a x*(x.val.cost:ℝ)^2
  have hm : ∑ x, m x = FiniteForcing.costMoment γ f := by
    unfold FiniteForcing.costMoment
    exact Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  calc
    _ ≤ ∑ x, ∑ y, (468:ℝ)*m x*m y := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      have h := first_mutual_shape_orbit_mass (w x y) hg e
      rw [h₁,h₂] at h
      have hc : firstPartnerOrbitSum g (w x y) e ≤ 468*(x.val.cost:ℝ)^2*(y.val.cost:ℝ)^2 :=
        h.trans (by exact_mod_cast pair_cost_price x.val.cost_pos y.val.cost_pos)
      exact (mul_le_mul_of_nonneg_left hc (by dsimp only [a]; positivity)).trans_eq
        (by dsimp only [m]; ring)
    _ = _ := by simp only [←Finset.mul_sum,←Finset.sum_mul,hm]; ring

/-- On either calibrated family, the two-source squared-amplitude sum of
the reconstructed partner shapes is bounded independently of dimension,
degree, the source support filter and the full proper target support. -/
theorem calibrated_first_partner_orbit_sum {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (P : DerivationTree → Prop) [DecidablePred P], let f := f₀.filter P
      ∀ (g : DerivationTree →₀ ℝ), (∀ t ∈ g.support, Cactus.Proper t) → ∀ (e : Fin 8)
        (w : f.support → f.support → Fin 16 → f.support),
        (∀ x y, w x y (copyFirstTree e) = x) → (∀ x y, w x y (copySecondTree e) = y) →
        let a := fun x : f.support => (aspect d (m d))^x.val.cost*(f x.val)^2
        (∑ x, ∑ y, a x*a y*firstPartnerOrbitSum g (w x y) e) ≤ 468*(300000000:ℝ)^2 := by
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hd f₀ P _ f g hg e w h₁ h₂
  have hγ : 0 ≤ aspect d (m d) := by unfold aspect; positivity
  have hm := (costMoment_filter_le hγ f₀ P).trans hd.2.2.2.2.2.2
  exact (first_partner_orbit_sum_le_cost_moment hγ hg e w h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun t _ =>
      mul_nonneg (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (sq_nonneg _)) hm _) (by norm_num))

end EllipsoidFitting.Roadmap.ProfileEscape
