import graph.offdiag.gram.quotient_extensions
import graph.offdiag.gram.wick.label_count
import graph.vertical.initial.refinement_mass

/-! # The exact extra-deficit cost of rooted refinements

At class ratio at least 1/8, every extra weighted class identification costs
at most 8/d relative to its actual least rooted pattern.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.GramExtensions
open OriginalEstimatesProof

theorem dimension_power_eq_refinement {k d : ℕ}
    (p0 p : GramWickPattern k) (hs : p0.sample ≤ p.sample) (hc : p0.coordinate ≤ p.coordinate)
    (hd : 0 < d) :
    (d : ℝ)^(2-gramDimensionDeficit p)=(d : ℝ)^(2-gramDimensionDeficit p0)*
      (d : ℝ)⁻¹^(weightedClassLoss p0 p) := by
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have he := deficit_sub_eq_weightedClassLoss p0 p hs hc
  have hexp : (2-gramDimensionDeficit p : ℤ)=
      (2-gramDimensionDeficit p0)-(weightedClassLoss p0 p : ℤ) := by omega
  rw [hexp,zpow_sub₀ hdne,zpow_natCast,div_eq_mul_inv,inv_pow]

theorem class_ratio_pow_le_refinement {k : ℕ}
    (p0 p : GramWickPattern k) (hs : p0.sample ≤ p.sample) (ρ : ℝ) (hρ : 1/8 ≤ ρ) :
    ρ^Nat.card (Quotient p.sample) ≤
      ρ^Nat.card (Quotient p0.sample)*(8 : ℝ)^(weightedClassLoss p0 p) := by
  have hpos : 0 < ρ := by linarith
  have hne : ρ ≠ 0 := ne_of_gt hpos
  have hinv : ρ⁻¹ ≤ 8 := by
    have h : (1 : ℝ)*ρ⁻¹ ≤ 8 := (mul_inv_le_iff₀ hpos).mpr (by linarith)
    simpa only [one_mul] using h
  have hr := MinimalMarkedWick.quotient_card_antitone hs
  let a := Nat.card (Quotient p0.sample)-Nat.card (Quotient p.sample)
  have ha : a ≤ weightedClassLoss p0 p := by unfold a weightedClassLoss;omega
  have hsum : Nat.card (Quotient p.sample)+a=Nat.card (Quotient p0.sample) := by
    dsimp only [a]
    omega
  have hprod : ρ^Nat.card (Quotient p.sample)*ρ^a=ρ^Nat.card (Quotient p0.sample) := by
    rw [←pow_add,hsum]
  have hid : ρ^Nat.card (Quotient p.sample)=
      ρ^Nat.card (Quotient p0.sample)*(ρ⁻¹)^a := by
    rw [←hprod,mul_assoc,←mul_pow,mul_inv_cancel₀ hne,one_pow,mul_one]
  calc
    _ = ρ^Nat.card (Quotient p0.sample)*(ρ⁻¹)^a := hid
    _ ≤ ρ^Nat.card (Quotient p0.sample)*(8 : ℝ)^a :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv a)
        (pow_nonneg hpos.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) ha)
      (pow_nonneg hpos.le _)

/-- The aspect-ratio and dimension powers together retain a geometric
factor per actual weighted excess, rather than charging baseline entropy. -/
theorem gram_weight_le_refinement {k d : ℕ}
    (p0 p : GramWickPattern k) (hs : p0.sample ≤ p.sample) (hc : p0.coordinate ≤ p.coordinate)
    (ρ : ℝ) (hρ : 1/8 ≤ ρ) (hd : 0 < d) :
    ρ^Nat.card (Quotient p.sample)*(d : ℝ)^(2-gramDimensionDeficit p) ≤
      (ρ^Nat.card (Quotient p0.sample)*(d : ℝ)^(2-gramDimensionDeficit p0))*
        (8/(d : ℝ))^(weightedClassLoss p0 p) := by
  rw [dimension_power_eq_refinement p0 p hs hc hd]
  have hrow := class_ratio_pow_le_refinement p0 p hs ρ hρ
  have hbound := mul_le_mul_of_nonneg_right hrow
    (mul_nonneg (zpow_nonneg (Nat.cast_nonneg d) (2-gramDimensionDeficit p0))
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (weightedClassLoss p0 p)))
  apply hbound.trans_eq
  rw [div_eq_mul_inv,mul_pow]
  ring

/-- Only genuine extensions of p0 contribute. Exact row-weighted loss pays
for their checked sparse-anchor count, yielding an absolute factor two. -/
theorem gram_extension_power_mass_le_two
    {k : ℕ} (p0 : GramWickPattern k) {x : ℝ}
    (hx : 0 ≤ x)
    (hsmall : (((max 2 (occurrencePool k) : ℕ) : ℝ)^3)*x ≤ 1/2) :
    (∑ p : GramWickPattern k,
      if p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate
      then x^(weightedClassLoss p0 p) else 0) ≤ 2 := by
  classical
  let P : ℕ := max 2 (occurrencePool k)
  let s : Finset (GramWickPattern k) :=
    Finset.univ.filter (fun p => p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate)
  have hcount (e : ℕ) :
      ((s.filter (fun p => weightedClassLoss p0 p ≤ e)).card : ℝ) ≤ ((P : ℝ)^3)^e := by
    have heq : (s.filter (fun p => weightedClassLoss p0 p ≤ e)).card=
        Nat.card (BoundedPatternExtensions p0 e) := by
      simp only [BoundedPatternExtensions,Nat.card_eq_fintype_card,Fintype.card_subtype,
        s,Finset.filter_filter,and_assoc]
    have hc : (s.filter (fun p => weightedClassLoss p0 p ≤ e)).card ≤ P^(3*e) := by
      rw [heq]
      exact boundedPatternExtensions_natCard_le_pool p0 e
    have hcR : ((s.filter (fun p => weightedClassLoss p0 p ≤ e)).card : ℝ) ≤
        (P : ℝ)^(3*e) := by exact_mod_cast hc
    simpa only [pow_mul] using hcR
  have hm := InitialRootedWick.finite_rank_power_mass_le_two s (weightedClassLoss p0)
    (B := (P : ℝ)^3) (by positivity) hx hsmall hcount
  simpa only [s,Finset.sum_filter] using hm

theorem gram_refinement_weight_mass_le_two {k d : ℕ}
    (p0 : GramWickPattern k) (ρ : ℝ) (hρ : 1/8 ≤ ρ) (hd : 0 < d)
    (hsmall : (((max 2 (occurrencePool k) : ℕ) : ℝ)^3)*(8/(d : ℝ)) ≤ 1/2) :
    (∑ p : GramWickPattern k,if p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate then
      ρ^Nat.card (Quotient p.sample)*(d : ℝ)^(2-gramDimensionDeficit p) else 0) ≤
      2*(ρ^Nat.card (Quotient p0.sample)*(d : ℝ)^(2-gramDimensionDeficit p0)) := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hbase : 0 ≤ ρ^Nat.card (Quotient p0.sample)*(d : ℝ)^(2-gramDimensionDeficit p0) :=
    mul_nonneg (pow_nonneg hρ0 _) (zpow_nonneg (Nat.cast_nonneg d) _)
  have hmass := gram_extension_power_mass_le_two p0
    (by positivity : (0 : ℝ) ≤ 8/(d : ℝ)) hsmall
  calc
    _ ≤ ∑ p : GramWickPattern k,
        (ρ^Nat.card (Quotient p0.sample)*(d : ℝ)^(2-gramDimensionDeficit p0))*
          (if p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate then
            (8/(d : ℝ))^(weightedClassLoss p0 p) else 0) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate
      · simp only [ite_eq_left hp]
        exact gram_weight_le_refinement p0 p hp.1 hp.2 ρ hρ hd
      · simp only [ite_eq_right hp,mul_zero,le_refl]
    _ = (ρ^Nat.card (Quotient p0.sample)*(d : ℝ)^(2-gramDimensionDeficit p0))*
        (∑ p : GramWickPattern k,if p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate then
          (8/(d : ℝ))^(weightedClassLoss p0 p) else 0) := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmass hbase).trans_eq (mul_comm _ _)

/-- A polynomial room condition on the original occurrence pool suffices
for the absolute extension factor; no additional baseline entropy is paid. -/
theorem gram_refinement_weight_mass_le_two_of_size {k d : ℕ}
    (p0 : GramWickPattern k) (ρ : ℝ) (hρ : 1/8 ≤ ρ) (hd : 0 < d)
    (hsize : 16*(max 2 (occurrencePool k))^3 ≤ d) :
    (∑ p : GramWickPattern k,if p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate then
      ρ^Nat.card (Quotient p.sample)*(d : ℝ)^(2-gramDimensionDeficit p) else 0) ≤
      2*(ρ^Nat.card (Quotient p0.sample)*(d : ℝ)^(2-gramDimensionDeficit p0)) := by
  apply gram_refinement_weight_mass_le_two p0 ρ hρ hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsizeR : 16*(((max 2 (occurrencePool k) : ℕ) : ℝ)^3) ≤ (d : ℝ) := by
    exact_mod_cast hsize
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hdR).mpr
  linarith

theorem normalized_gram_label_weight_le_ratio {k d m : ℕ}
    (p : GramWickPattern k) (hd : 0 < d) :
    (m.descFactorial (Nat.card (Quotient p.sample)) : ℝ)*
      (d.descFactorial (Nat.card (Quotient p.coordinate)) : ℝ)*
        (d : ℝ)⁻¹^(2*k) ≤
      ((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient p.sample)*
        (d : ℝ)^(2-gramDimensionDeficit p) := by
  rw [←gram_normalized_class_powers_identity p hd]
  have hS : (m.descFactorial (Nat.card (Quotient p.sample)) : ℝ) ≤
      (m : ℝ)^Nat.card (Quotient p.sample) := by
    exact_mod_cast Nat.descFactorial_le_pow m (Nat.card (Quotient p.sample))
  have hC : (d.descFactorial (Nat.card (Quotient p.coordinate)) : ℝ) ≤
      (d : ℝ)^Nat.card (Quotient p.coordinate) := by
    exact_mod_cast Nat.descFactorial_le_pow d (Nat.card (Quotient p.coordinate))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hS hC (by positivity) (by positivity)) (by positivity)

theorem normalized_gram_refinement_label_mass_le_two {k d m : ℕ}
    (p0 : GramWickPattern k) (ρ : ℝ) (hρ : 1/8 ≤ ρ) (hd : 0 < d)
    (hcal : (m : ℝ)/(d : ℝ)^2=ρ)
    (hsize : 16*(max 2 (occurrencePool k))^3 ≤ d) :
    (∑ p : GramWickPattern k,if p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate then
      (m.descFactorial (Nat.card (Quotient p.sample)) : ℝ)*
        (d.descFactorial (Nat.card (Quotient p.coordinate)) : ℝ)*
        (d : ℝ)⁻¹^(2*k) else 0) ≤
      2*(ρ^Nat.card (Quotient p0.sample)*(d : ℝ)^(2-gramDimensionDeficit p0)) := by
  apply (Finset.sum_le_sum (fun p (_ : p∈(Finset.univ : Finset (GramWickPattern k))) => ?_)).trans
    (gram_refinement_weight_mass_le_two_of_size p0 ρ hρ hd hsize)
  by_cases hp : p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate
  · simp only [ite_eq_left hp]
    simpa only [hcal] using normalized_gram_label_weight_le_ratio (m := m) p hd
  · simp only [ite_eq_right hp,le_refl]

end EllipsoidFitting.Graph.CompressedLiftGram.GramExtensions
