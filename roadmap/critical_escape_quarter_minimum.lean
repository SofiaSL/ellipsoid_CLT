import roadmap.critical_escape_minimum_stratum
import roadmap.critical_escape_minimum_early

/-! # Escape on the quarter schedule from late minimum-deficit terms

Every location below a power of the dimension with exponent less than
one twenty-eighth is controlled for the full retained tree family. The
remaining signed fourth-moment hypothesis only concerns marked terms of
deficit two at later locations. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

/-- A polynomial bound on the number of locations turns a uniform absolute
fourth-trace estimate into escape at any positive fixed radius. -/
theorem escape_of_fourth_power {m J : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {β p ρ : ℝ}
    (hρ : 0 < ρ) (hp : β < p) (hJ : ∀ᶠ d : ℕ in atTop, (J d:ℝ) ≤ (d:ℝ)^β)
    (hfourth : ∀ᶠ d : ℕ in atTop, ∀ n, n+1 < (J d) →
      (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput (f d) (4*(n+2)),
        |collisionFourthTerm d (m d) C X|) ≤ 2*(d:ℝ)^(-4*p)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 (J d), ‖randomCollisionPart (f d) s v‖ ≤ ρ) := by
  have hdecay : Tendsto (fun d : ℕ => (d:ℝ)^(-(4*(p-β)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < 4*(p-β) by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply polynomialWitness.feedback_good_of_rate
    (r:=fun d => ENNReal.ofReal ((2*ρ⁻¹^4)*(d:ℝ)^(-(4*(p-β)))))
  · simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hdecay.const_mul (2*ρ⁻¹^4))
  filter_upwards [hfourth,hJ,eventually_ge_atTop (1:ℕ)] with d h hJ hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (escape_failure_le_native (skip:=0) hρ _ (f d) (show 0 ≤ 2*(d:ℝ)^(-4*p) by positivity)
    (fun n hn => h n (Finset.mem_Ico.mp hn).2)).trans
  apply ENNReal.ofReal_le_ofReal
  have hj := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) hJ 4
  calc
    _ ≤ ρ⁻¹^4*((d:ℝ)^β)^4*(2*(d:ℝ)^(-4*p)) := by gcongr
    _ = (2*ρ⁻¹^4)*((d:ℝ)^β)^4*(d:ℝ)^(-4*p) := by ring
    _ = _ := by
      rw [mul_assoc,← Real.rpow_mul_natCast hd'.le,←Real.rpow_add hd']
      congr 2
      ring

private theorem split_weight_sum (j J : ℕ) {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ) :
    (∑ s ∈ Finset.Ico 2 J, if s< j then a else b s) ≤ (j:ℝ)*a + ∑s ∈ Finset.Ico (max 2 j) J,b s := by
  have he : ((Finset.Ico 2 J).filter (·< j)).card ≤ j :=
    (Finset.card_le_card (show (Finset.Ico 2 J).filter (·< j) ⊆ Finset.range j from
      fun _ hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)).trans_eq (Finset.card_range _)
  have hl : (Finset.Ico 2 J).filter (fun s => ¬s< j) = Finset.Ico (max 2 j) J := by
    ext s
    simp only [Finset.mem_Ico,Finset.mem_filter]
    omega
  rw [Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,hl]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) ha) (le_refl _)

/-- Full retained trees at every positive location below the polynomially
early horizon, with arbitrary fixed escape radius on the quarter schedule. -/
theorem calibrated_quarter_early_escape_of_compulsory_pins {β ρ : ℝ} (hρ : 0 < ρ) (hβ : 0 ≤ β) (hb : β < 1/28)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 ⌊(d:ℝ)^β⌋₊,
        ‖randomCollisionPart (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) s v‖ ≤ ρ) := by
  obtain ⟨v,hv,hmin⟩ := calibrated_quarter_early_pinned_minimum hβ hb fam
  let q : ℝ := 7/80
  have hhigh := calibrated_higher_deficit_fourth (ε:=1/4) (by norm_num) (by norm_num) fam
    (p:=q) (by norm_num [q,exponent]) (by norm_num [q])
  let p := min v q
  have hp : β < p := lt_min hv (by dsimp only [q]; linarith)
  apply escape_of_fourth_power _ hρ hp (.of_forall fun d => Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg d) β))
  filter_upwards [hmin,hhigh,eventually_ge_atTop (1:ℕ)] with d hm hh hd n hn
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hj : ⌊(d:ℝ)^β⌋₊ ≤ degree (1/4) d := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hd1
      (show β ≤ exponent (1/4) by unfold exponent; linarith)).trans (degree_bounds (by norm_num) hd).1)
  have hj' := polynomialEscapeLength_ge (degree (1/4)) d
  have hh' := hh n (show n+1 < levels (1/4) d by change n+1 < polynomialEscapeLength _ _; omega)
  apply (native_fourth_le_minimum_add_higher hd _).trans
  apply (add_le_add (hm n hn.le) hh').trans
  have h₁ := Real.rpow_le_rpow_of_exponent_le hd1 (show -4*v ≤ -4*p by dsimp only [p]; linarith only [min_le_left v q])
  have h₂ := Real.rpow_le_rpow_of_exponent_le hd1 (show -4*q ≤ -4*p by dsimp only [p]; linarith only [min_le_right v q])
  linarith only [h₁,h₂]

/-- Compatibility form for the earlier cutoff below one forty-fourth. -/
theorem calibrated_quarter_early_escape_of_minimum {β ρ : ℝ} (hρ : 0 < ρ) (hβ : 0 ≤ β) (hb : β < 1/44)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 ⌊(d:ℝ)^β⌋₊,
        ‖randomCollisionPart (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) s v‖ ≤ ρ) := by
  exact calibrated_quarter_early_escape_of_compulsory_pins hρ hβ (by linarith only [hb]) fam

/-- A summable fourth-root bound for signed, marked, minimum-deficit terms
at late locations alone suffices for the full quarter-schedule escape test. -/
theorem calibrated_quarter_escape_of_late_minimum_from_pinned_cutoff {α β : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1/28) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), 0 ≤ b d s ∧
      minimumMarkedFourth d (m d) ⌊(d:ℝ)^α⌋₊ (s-1)
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d : ℕ => ∑s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d),b d s) atTop (𝓝 0)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (levels (1/4) d),
        ‖randomCollisionPart (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) s v‖ ≤ 1/8) := by
  obtain ⟨v,hv,hmin⟩ := calibrated_quarter_early_pinned_minimum hβ hβ' fam
  let j := fun d : ℕ => ⌊(d:ℝ)^β⌋₊
  let w := fun d s : ℕ => if s < j d then (d:ℝ)^(-v) else b d s
  have hw : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 2 (levels (1/4) d), 0 ≤ w d s ∧
      minimumMarkedFourth d (m d) ⌊(d:ℝ)^α⌋₊ (s-1)
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (w d s)^4 := by
    filter_upwards [hb,hmin] with d hl he s hs
    obtain ⟨hs2,hsJ⟩ := Finset.mem_Ico.mp hs
    by_cases h : s < j d
    · simp only [w,ite_eq_left h]
      refine ⟨by positivity,(minimum_marked_le_absolute _ _ _ _ _).trans ?_⟩
      apply (he (s-1) (show s-1+1 ≤ j d by omega)).trans_eq
      rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
      congr 1
      ring
    · simpa only [w,ite_eq_right h] using hl s (Finset.mem_Ico.mpr ⟨max_le hs2 (le_of_not_gt h),hsJ⟩)
  apply calibrated_escape_of_minimum_marked (by norm_num) (by norm_num) fam
    (by norm_num [exponent]) hα hpow w hw
  have hdecay : Tendsto (fun d : ℕ => (d:ℝ)^(-(v-β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hv)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hupper : Tendsto (fun d : ℕ => (d:ℝ)^(-(v-β)) + ∑s ∈ Finset.Ico (max 2 (j d)) (levels (1/4) d), b d s)
      atTop (𝓝 0) := by simpa only [add_zero] using hdecay.add hlim
  apply squeeze_zero' (hw.mono fun _ h => Finset.sum_nonneg fun s hs => (h s hs).1) _ hupper
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (split_weight_sum (j d) (levels (1/4) d) (by positivity : 0 ≤ (d:ℝ)^(-v)) (b d)).trans
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hd'.le β)) (Real.rpow_nonneg hd'.le (-v))).trans_eq
  rw [←Real.rpow_add hd']
  congr 1
  ring

/-- Compatibility form for the earlier cutoff below one forty-fourth. -/
theorem calibrated_quarter_escape_of_late_minimum {α β : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1/44) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), 0 ≤ b d s ∧
      minimumMarkedFourth d (m d) ⌊(d:ℝ)^α⌋₊ (s-1)
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d : ℕ => ∑s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d),b d s) atTop (𝓝 0)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (levels (1/4) d),
        ‖randomCollisionPart (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) s v‖ ≤ 1/8) := by
  exact calibrated_quarter_escape_of_late_minimum_from_pinned_cutoff hα hpow hβ (by linarith only [hβ']) fam b hb hlim

end EllipsoidFitting.Roadmap.ProfileEscape
