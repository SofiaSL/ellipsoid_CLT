import roadmap.critical_quarter_activation
import roadmap.critical_quarter_collision_energy
import roadmap.critical_escape_short_suffix

/-!
# Activation from the weighted localized collisions

On the calibrated spectral edge, the weighted operator norms of the
cost-localized collisions suffice for the whole horizontal witness. Removing
the cost truncation contributes at most `3/d²` over all activation locations.
-/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin
  OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision
  RemainingScaffold Quantitative.polynomialWitness ProfileEscape

private theorem localization_discrepancy {d m D J : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (hDJ : D ≤ J) :
    (∑ s ∈ Finset.Ico 1 D, ‖randomCollisionPart f s v - gramLocalizedCollision ε f s v‖) ≤
      ∑ s ∈ Finset.Ico 2 J, ‖randomCollisionPart f s v - suffixCostCollision ε f (s-2) v‖ := by
  let I := Finset.Ico 1 D
  let L := fun s => gramLocalizedCollision ε f s v
  let U := fun s => randomCollisionPart f s v - L s
  let E := fun s => ‖randomCollisionPart f s v - suffixCostCollision ε f (s-2) v‖
  have hsub : I.filter (fun s => s ≠ 1) ⊆ Finset.Ico 2 J := by
    intro s hs
    obtain ⟨hI,hne⟩ := Finset.mem_filter.mp hs
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hI
    exact Finset.mem_Ico.mpr ⟨by omega,hhi.trans_le hDJ⟩
  change (∑ s ∈ I, ‖U s‖) ≤ ∑ s ∈ Finset.Ico 2 J, E s
  calc
      _ = ∑ s ∈ I.filter (fun s => s ≠ 1), E s := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro s _
        by_cases he : s = 1 <;> simp [he, U, E, L, gramLocalizedCollision]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _

/-- Passing from the localized random collisions to the full collision uses
one unweighted cost-truncation sum and one weighted backtrack sum. -/
private theorem weighted_collision_le {d m D J : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (hDJ : D ≤ J) :
    (∑ s ∈ Finset.Ico 1 D, ‖semicircleCollision f s v‖/((s:ℝ)+1)) ≤
      (∑ s ∈ Finset.Ico 1 D, ‖gramLocalizedCollision ε f s v‖/((s:ℝ)+1)) +
      (∑ s ∈ Finset.Ico 1 D, ‖backtrackNormCorrection f s v‖/((s:ℝ)+1)) +
      ∑ s ∈ Finset.Ico 2 J, ‖randomCollisionPart f s v - suffixCostCollision ε f (s-2) v‖ := by
  let I := Finset.Ico 1 D
  let L := fun s => gramLocalizedCollision ε f s v
  let B := fun s => backtrackNormCorrection f s v
  let U := fun s => randomCollisionPart f s v - L s
  have herr := localization_discrepancy ε f v hDJ
  calc
    _ ≤ ∑ s ∈ I, (‖L s‖/((s:ℝ)+1) + ‖B s‖/((s:ℝ)+1) + ‖U s‖) := by
      apply Finset.sum_le_sum
      intro s hs
      have he := semicircleCollision_eq_three_sectors f (Finset.mem_Ico.mp hs).1 v
      change semicircleCollision f s v = randomCollisionPart f s v+B s at he
      have hnorm : ‖semicircleCollision f s v‖ ≤ ‖L s‖ + ‖B s‖ + ‖U s‖ := by
        rw [he, show randomCollisionPart f s v+B s = L s+B s+U s by dsimp [U]; abel]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      exact (div_le_div_of_nonneg_right hnorm (by positivity)).trans (by
        simp only [add_div]
        exact add_le_add le_rfl (div_le_self (norm_nonneg _) (by linarith only [Nat.cast_nonneg (α:=ℝ) s])))
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      exact add_le_add le_rfl herr

/-- A weighted localized radius `d⁻ᵃ` suffices whenever it beats the
inverse-cube slack and the finite backtrack meets the same radius.
In particular `ε = 6/25` permits `a = 4/15`. -/
theorem horizontal_control_of_weighted_localized {ε a : ℝ}
    (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) (hκ : exponent ε < 1/11)
    (hgap : 1/2-ε < a) (hbudget : a+exponent ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (low : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 1 (12*degree ε d+2),
        ‖gramLocalizedCollision ε (retainedWith ε c (witness hε hu).size d) s v‖ /
          ((s:ℝ)+1) ≤ (d:ℝ)^(-a))) :
    HorizontalWitnessControl ε m (witness hε hu).size c := by
  let S := (witness hε hu).size
  let R := fun d : ℕ => (d:ℝ)^(-a)
  have edge := calibrated_retained_edge_of_head_payment hε hu (by unfold exponent; linarith) hκ fam
  have btrack := calibrated_weighted_backtrack hε hu hs hbudget fam
  have suffix := calibrated_suffix_cost_sum hε hu hs fam
  have hsmall := neg_power_small hε hu hgap
  refine ⟨edge, fun d => (20*Real.exp 2)*R d, hsmall.const_mul_left _, ?_⟩
  apply (((edge.and low).and btrack).and suffix).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v hv
  let K := degree ε d
  let f := retainedWith ε c S d
  obtain ⟨⟨⟨he,hL⟩,hB⟩,hU⟩ := hv
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hpow : 1/(d:ℝ)^2 ≤ R d := by
    rw [one_div, ←Real.rpow_ofNat (d:ℝ) 2, ←Real.rpow_neg (Nat.cast_nonneg d)]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    linarith only [hbudget,exponent_pos hu]
  have hsum := (weighted_collision_le ε f v (polynomialEscapeLength_ge (degree ε) d)).trans
    (add_le_add (add_le_add hL hB) hU)
  have hr : ∑ s ∈ Finset.Ico 1 (12*K+2), ‖semicircleCollision f s v‖ / ((s:ℝ)+1) ≤ 5*R d :=
    hsum.trans (by
      change R d+R d+3/(d:ℝ)^2 ≤ 5*R d
      simp only [div_eq_mul_inv, one_mul] at hpow ⊢
      linarith only [hpow])
  obtain ⟨ht, ht', hts⟩ := edgeMargin_budget (ε:=ε) d
  change QFBound (horizonErr _ _ (evaluate v f) (evaluateFramed v
    (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f))) _
  apply RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm
  · rw [positiveLocalizedActivation_eq_variancePolynomial,
      horizonErr_variancePolynomial v _ (activationCoefficients_one K), Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ => ((semicircleError_isSymm f j.val v).smul _).eq
  · rw [activation_eq_propagatedCollision]
    exact (propagatedCollision_weighted K _ _ ht ht' hts he).trans
      ((mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4*Real.exp 2)).trans_eq (by ring))

/-- It suffices to control the cost-localized difference between the full
and short tree inputs. Removing the two suffix cutoffs costs `6/d²`. -/
theorem horizontal_control_of_weighted_marked_localized {ε η a : ℝ}
    (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) (hκ : exponent ε < 1/11)
    (hη : 0 < η) (hηu : η ≤ 1/4) (hgap : 1/2-ε < a) (hbudget : a+η+exponent ε ≤ 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (marked : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      let g := ShortCollision.shortInput (ShortCollision.markedTreeCutoff η d) f
      ∑ s ∈ Finset.Ico 1 (12*degree ε d+2),
        ‖gramLocalizedCollision ε f s v - gramLocalizedCollision ε g s v‖ / ((s:ℝ)+1) ≤
          (d:ℝ)^(-a))) :
    HorizontalWitnessControl ε m (witness hε hu).size c := by
  let S := (witness hε hu).size
  let T := ShortCollision.markedTreeCutoff η
  let R := fun d : ℕ => (d:ℝ)^(-a)
  have edge := calibrated_retained_edge_of_head_payment hε hu (by unfold exponent; linarith) hκ fam
  have suffix := calibrated_suffix_cost_sum hε hu hs fam
  have shortSuffix := calibrated_short_suffix_cost_sum hε hu hs fam T
  have hr := (neg_power_small hε hu hgap).const_mul_left (28*Real.exp 2)
  apply horizontalWitnessControl_of_longActivation hε hu hs hη hηu hbudget hgap fam edge hr
  apply (((edge.and marked).and suffix).and shortSuffix).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v hv
  let K := degree ε d
  let f := retainedWith ε c S d
  let g := ShortCollision.shortInput (T d) f
  let I := Finset.Ico 1 (12*K+2)
  let L := fun h s => gramLocalizedCollision ε h s v
  let C := fun h s => randomCollisionPart h s v
  let U := fun h s => C h s - L h s
  obtain ⟨⟨⟨hedge,hM⟩,hF⟩,hG⟩ := hv
  have hfull : (∑ s ∈ I, ‖U f s‖) ≤ 3/(d:ℝ)^2 :=
    (localization_discrepancy ε f v (polynomialEscapeLength_ge (degree ε) d)).trans hF
  have hshort : (∑ s ∈ I, ‖U g s‖) ≤ 3/(d:ℝ)^2 :=
    (localization_discrepancy ε g v (polynomialEscapeLength_ge (degree ε) d)).trans hG
  have hsum : (∑ s ∈ I, ‖C f s-C g s‖/((s:ℝ)+1)) ≤ R d+3/(d:ℝ)^2+3/(d:ℝ)^2 := by
    calc
      _ ≤ ∑ s ∈ I, (‖L f s-L g s‖/((s:ℝ)+1)+‖U f s‖+‖U g s‖) := by
        apply Finset.sum_le_sum
        intro s _
        have hnorm : ‖C f s-C g s‖ ≤ ‖L f s-L g s‖+‖U f s‖+‖U g s‖ := by
          rw [show C f s-C g s = (L f s-L g s)+U f s-U g s by dsimp only [U]; abel]
          exact (norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
        apply (div_le_div_of_nonneg_right hnorm (by positivity)).trans
        simp only [add_div]
        have hden : 1 ≤ (s:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) s]
        exact add_le_add (add_le_add le_rfl (div_le_self (norm_nonneg _) hden))
          (div_le_self (norm_nonneg _) hden)
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib]
        exact add_le_add (add_le_add hM hfull) hshort
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hpow : 1/(d:ℝ)^2 ≤ R d := by
    rw [one_div, ←Real.rpow_ofNat (d:ℝ) 2, ←Real.rpow_neg (Nat.cast_nonneg d)]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    linarith only [hbudget,hη,exponent_pos hu]
  have hR : R d+3/(d:ℝ)^2+3/(d:ℝ)^2 ≤ 7*R d := by
    simp only [div_eq_mul_inv,one_mul] at hpow ⊢
    linarith only [hpow]
  obtain ⟨ht,ht',hts⟩ := edgeMargin_budget (ε:=ε) d
  apply (propagatedCollision_weighted K _ _ ht ht' hts hedge).trans
  exact (mul_le_mul_of_nonneg_left (hsum.trans hR) (by positivity : 0 ≤ 4*Real.exp 2)).trans_eq
    (by change 4*Real.exp 2*(7*R d) = 28*Real.exp 2*R d; ring)

end EllipsoidFitting.Roadmap
