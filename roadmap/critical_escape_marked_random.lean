import roadmap.critical_escape_four_deficits
import roadmap.critical_escape_short_suffix
import roadmap.critical_escape_marked_suffix

/-! # Full random escape from the marked low-deficit suffix terms

The exact fourth moment of the suffix truncation remainder splits into its
signed contributions at deficits two through six and a summable absolute
tail. Together with the short-input escape and the suffix approximation,
a vanishing sum of fourth-root budgets bounds the full random collision. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  VerticalTailVariance ShortCollision HorizontalTasks
open private escape_length_decay from roadmap.critical_escape_minimum_stratum

private theorem marked_suffix_fourth_le_small_add_volume {d m n S : ℕ} {ε : ℝ} (hd : 0 < d)
    (T : ℕ) (f : DerivationTree →₀ ℝ) (hs : ∀ t ∈ f.support, t.cost ≤ S) (hn : n+2 < levels ε d) :
    (∫ v : Fin m → Fin d → ℝ,
      let A := suffixCostCollision ε f n v - suffixCostCollision ε (shortInput T f) n v
      ((A*A.transpose)^2).trace ∂gaussianSample d m) ≤
    smallMarkedSuffixFourth T ε d m n f + volumeTailFourth 7 d m (n+1) (suffixVolumeCap ε d S) f := by
  rw [suffix_remainder_fourth_eq_marked_wick, smallMarkedSuffixFourth, volumeTailFourth,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  by_cases hzero : collisionFourthTerm d m C X = 0
  · simp [hzero]
  have hz := collisionFourthTerm_deficit hd C X hzero
  let D := (dimensionDeficit X.trees X.pattern).toNat
  have hlo : 2 ≤ D := by dsimp [D]; omega
  let P := everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees
  let V := everyGroupVolume (suffixVolumeCap ε d S) (alternatingFlip 2) X.trees
  let a := collisionFourthTerm d m C X
  change (if P then a else 0) ≤ (if P ∧ 2 ≤ D ∧ D < 7 then a else 0) +
    (if V ∧ 7 ≤ D then |a| else 0)
  by_cases h : P
  · by_cases hsmall : D < 7
    · simp [h, hlo, hsmall, Nat.not_le.mpr hsmall]
    · have hv : V := everySuffixFits_volume hs hn (alternatingFlip 2) X.1 h.1
      simpa [h, hsmall, hv, Nat.le_of_not_gt hsmall] using le_abs_self a
  · simp only [h, false_and, ite_false, zero_add]
    split_ifs <;> positivity

private theorem marked_suffix_remainder_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (T : ℕ → ℕ) (H : SmallMarkedSuffixTask T ε m c (witness hε hu).size) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∑ s ∈ Finset.Ico 2 (levels ε d),
        ‖suffixCostCollision ε f (s-2) v - suffixCostCollision ε (shortInput (T d) f) (s-2) v‖ ≤ 1/16) := by
  obtain ⟨p,hp,hp'⟩ := exists_between (show exponent ε < 1/6 by unfold exponent; linarith)
  obtain ⟨b,hb,hlim⟩ := H
  let f := retainedWith ε c (witness hε hu).size
  let g (d : ℕ) := shortInput (T d) (f d)
  let X (d s : ℕ) (v : Fin (m d) → Fin d → ℝ) :=
    suffixCostCollision ε (f d) (s-2) v - suffixCostCollision ε (g d) (s-2) v
  let w (d s : ℕ) := b d s + (d:ℝ)^(-p)
  have hwlim : Tendsto (fun d => ∑ s ∈ Finset.Ico 2 (levels ε d), w d s) atTop (𝓝 0) := by
    simpa only [w, Finset.sum_add_distrib, add_zero] using hlim.add (escape_length_decay hε hu hp)
  change GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    ∑ s ∈ Finset.Ico 2 (levels ε d), ‖X d s v‖ ≤ 1/16)
  apply polynomialWitness.feedback_good_of_rate
    (r:=fun d => ENNReal.ofReal (((∑ s ∈ Finset.Ico 2 (levels ε d), w d s)/(1/16:ℝ))^4))
  · simpa using ENNReal.tendsto_ofReal ((hwlim.div_const (1/16)).pow 4)
  filter_upwards [hb, calibrated_volume_large_fourth hε hu fam hp hp', calibrated_profile_inputs hε hu fam]
    with d hsmall hlarge ⟨hd,_,_,_,hcut,_,_⟩
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hpos := Real.rpow_pos_of_pos hd' (-p)
  apply gaussian_trace_escape_failure _ (X d) (by norm_num) (w d)
    (fun s hi => add_pos_of_nonneg_of_pos (hsmall s hi).1 hpos)
  · intro s _
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (suffix_remainder_isPolyFn ε (T d) (f d) (s-2) i k).mul
      (suffix_remainder_isPolyFn ε (T d) (f d) (s-2) j k)
  · intro s hi
    obtain ⟨hl,hu'⟩ := Finset.mem_Ico.mp hi
    obtain ⟨hb0,hb4⟩ := hsmall s hi
    apply (marked_suffix_fourth_le_small_add_volume hd (T d) (f d) hcut
      (show s-2+2 < levels ε d by omega)).trans
    apply (add_le_add hb4 (hlarge (s-2+1))).trans
    rw [show (d:ℝ)^(-4*p) = ((d:ℝ)^(-p))^4 by rw [← Real.rpow_mul_natCast hd'.le]; congr 1; ring]
    exact pow_add_pow_le hb0 hpos.le (by decide : 4 ≠ 0)

private theorem sum_norm_le_of_suffix_bounds {E : Type*} [SeminormedAddCommGroup E]
    (I : Finset ℕ) (R F G : ℕ → E)
    (herr : ∑ s ∈ I, ‖R s - F s‖ ≤ 1/32)
    (hrem : ∑ s ∈ I, ‖F s - G s‖ ≤ 1/16)
    (hshort : ∑ s ∈ I, ‖G s‖ ≤ 1/32) : ∑ s ∈ I, ‖R s‖ ≤ 1/8 := by
  have ht := Finset.sum_le_sum (s:=I) (fun s _ => norm_le_norm_sub_add (R s) (F s))
  have ht' := Finset.sum_le_sum (s:=I) (fun s _ => norm_le_norm_sub_add (F s) (G s))
  simp only [Finset.sum_add_distrib] at ht ht'
  linarith only [ht, ht', herr, hrem, hshort]

/-- Summable signed bounds at deficits two through six for the four marked
copies suffice for the full random escape on either calibrated sample. -/
theorem calibrated_escape_of_small_marked_suffix {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 57*α < 1)
    (H : SmallMarkedSuffixTask (fun d : ℕ => ⌊(d:ℝ)^α⌋₊) ε m c (witness hε hu).size) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/8) := by
  let T (d : ℕ) := ⌊(d:ℝ)^α⌋₊
  let f := retainedWith ε c (witness hε hu).size
  let g (d : ℕ) := shortInput (T d) (f d)
  have hrem := marked_suffix_remainder_good hε hu fam T H
  have hshort := calibrated_short_suffix_escape hε hu hs fam hα hpow
  have herr := calibrated_suffix_cost_sum hε hu hs fam
  apply ((herr.and hrem).and hshort).mono
  filter_upwards [eventually_ge_atTop (16:ℕ)] with d hd v hv
  have he : 3/(d:ℝ)^2 ≤ 1/32 := by
    have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hd', sq_nonneg ((d:ℝ)-16)]
  exact sum_norm_le_of_suffix_bounds (Finset.Ico 2 (levels ε d))
    (fun s => randomCollisionPart (f d) s v) (fun s => suffixCostCollision ε (f d) (s-2) v)
    (fun s => suffixCostCollision ε (g d) (s-2) v) (hv.1.1.trans he) hv.1.2 hv.2

end EllipsoidFitting.Roadmap.ProfileEscape
