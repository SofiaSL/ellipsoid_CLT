import roadmap.critical_escape_strata_extension
import roadmap.critical_escape_marked_words
import roadmap.critical_profile_escape_rate

/-! # The minimum-deficit contribution to calibrated random escape

For degree exponent below one eleventh, every fourth-trace stratum of deficit
at least three is summable throughout the escape horizon, uniformly over
locations and for both calibrated families. The signed contribution of
deficit two can therefore be isolated in the four-copy marked remainder. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private eventually_power_cap from roadmap.critical_profile_escape_rate

/-- Absolute fourth-trace mass from all higher deficits at one location. -/
noncomputable def higherDeficitFourth (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if 3 ≤ (dimensionDeficit X.trees X.pattern).toNat then |collisionFourthTerm d m C X| else 0

/-- The four marked copies at minimum deficit retain their physical signs. -/
noncomputable def minimumMarkedFourth (d m T n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if EveryCopyLong T (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat = 2
    then collisionFourthTerm d m C X else 0

/-- Discarding signs only above the minimum deficit bounds the marked moment. -/
theorem marked_fourth_le_minimum_add_higher {d m T n : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ) :
    markedWickFourth d m T n f ≤ minimumMarkedFourth d m T n f + higherDeficitFourth d m n f := by
  unfold markedWickFourth minimumMarkedFourth higherDeficitFourth
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  by_cases hzero : collisionFourthTerm d m C X = 0
  · simp [hzero]
  have hz := collisionFourthTerm_deficit hd C X hzero
  by_cases h : (dimensionDeficit X.trees X.pattern).toNat = 2
  · simp [h]
  · have hthree : 3 ≤ (dimensionDeficit X.trees X.pattern).toNat := by omega
    by_cases hm : EveryCopyLong T (alternatingFlip 2) X.trees
    · simpa [h,hm,hthree] using le_abs_self (collisionFourthTerm d m C X)
    · simp [h,hm,hthree]

private theorem eventually_scaled_power {X : ℕ → ℕ} {a b : ℝ} (C : ℝ) (k l : ℕ)
    (hab : a*k-l < b) (hX : ∀ᶠ d : ℕ in atTop, (X d:ℝ) ≤ (d:ℝ)^a) :
    ∀ᶠ d : ℕ in atTop, C*(X d:ℝ)^k/(d:ℝ)^l ≤ (d:ℝ)^b := by
  have hc := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C
  filter_upwards [hc,hX,eventually_ge_atTop (1:ℕ)] with d hc hx hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  change C ≤ (d:ℝ)^(b-(a*k-l)) at hc
  apply (div_le_div_of_nonneg_right (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hx k)
    (by positivity) (by positivity)) (by positivity : 0 ≤ (d:ℝ)^l)).trans_eq
  rw [← Real.rpow_mul_natCast hd'.le,← Real.rpow_add hd',← Real.rpow_natCast (d:ℝ) l,← Real.rpow_sub hd']
  congr 1
  ring

/-- Uniformly on the full calibrated horizon, the absolute fourth mass from
deficits at least three is at most `d^(-4p)` whenever `κ < p < 1/11`. -/
theorem calibrated_higher_deficit_fourth {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < p) (hp : p < 1/11) :
    ∀ᶠ d : ℕ in atTop, ∀ n, n+1 < levels ε d →
      higherDeficitFourth d (m d) n (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  let a := (exponent ε+p)/2
  have ha : exponent ε < a := by dsimp only [a]; linarith
  have hap : a < p := by dsimp only [a]; linarith
  let S := (witness hε hu).size
  let H := fun d => max (S d) (levels ε d+1)
  let N := fun d => 2*S d*(levels ε d+1)+1
  let B := recoveredProfileConstant
  let K := boundedDeficitConstant 300000000
  have hB : 0 ≤ B := by unfold B recoveredProfileConstant; positivity
  have hK : 0 ≤ K := boundedDeficitConstant_nonneg _
  have hsch := calibrated_escape_schedule_bounds hε hu ha
  have hH : ∀ᶠ d : ℕ in atTop, (H d:ℝ) ≤ (d:ℝ)^a := hsch.mono fun _ h => h.1
  have hN : ∀ᶠ d : ℕ in atTop, (N d:ℝ) ≤ (d:ℝ)^(2*a) := hsch.mono fun _ h => h.2
  have hdim := eventually_power_cap 1 16 (by norm_num; linarith : (1:ℝ)*(2*a)<1) hN
  have hcapH := eventually_power_cap 3 (2*B) (by linarith : (3:ℝ)*a<1) hH
  have hcapN := eventually_power_cap 4 (2*B) (by linarith : (4:ℝ)*(2*a)<1) hN
  have hsmall := eventually_scaled_power (8*B^6*K) 18 2 (b:=-4*p)
    (by norm_num; linarith) hH
  have hlarge := eventually_scaled_power (128*B^10) 30 6 (b:=-4*p)
    (by norm_num; linarith) hN
  filter_upwards [calibrated_profile_inputs hε hu fam,hdim,hcapH,hcapN,hsmall,hlarge]
    with d ⟨hd,hm,hdm,hf,hs,hv,hM⟩ hdim hcH hcN hsmall hlarge
  intro n hn
  have hnd : 16*N d ≤ d := by
    rw [pow_one] at hdim
    exact_mod_cast hdim
  have hnJ : n+1 ≤ levels ε d+1 := by omega
  have hSH : S d ≤ H d := le_max_left ..
  have hjH : levels ε d+1 ≤ H d := le_max_right ..
  have hNn : 2*((n+1)*S d)+1 ≤ N d := by
    dsimp only [N]
    rw [mul_comm (n+1) (S d),← mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hnJ) _
  let f := retainedWith ε c S d
  let A := 2*B^6*K*(H d:ℝ)^18/(d:ℝ)^2+32*B^10*(N d:ℝ)^30/(d:ℝ)^6
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hstr := native_fourth_filtered_of_strata (n:=n) hd f (fun z => 3 ≤ z) hA (fun C z _ hz =>
    higher_escape_strata_bound hd hm (hnd.trans hdm) hnd (by unfold aspect; positivity)
      (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
      f hf hs hv (by norm_num) hM (Nat.one_le_cast.mpr (by omega : 1 ≤ H d))
      (Nat.cast_le.mpr hSH) (Nat.cast_le.mpr (hnJ.trans hjH)) hNn hcH hcN hz C)
  unfold higherDeficitFourth
  have hh : 2*A ≤ (d:ℝ)^(-4*p) := by
    dsimp only [A]
    linear_combination hsmall / 2 + hlarge / 2
  convert hstr.trans hh using 1
  apply Finset.sum_congr rfl; intro _ _
  apply Finset.sum_congr rfl; intro _ _; split_ifs <;> rfl

/-- The absolute minimum-deficit family dominates every marked signed restriction. -/
theorem minimum_marked_le_absolute (d m T n : ℕ) (f : DerivationTree →₀ ℝ) :
    minimumMarkedFourth d m T n f ≤ ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if (dimensionDeficit X.trees X.pattern).toNat = 2 then |collisionFourthTerm d m C X| else 0 := by
  apply Finset.sum_le_sum
  intro C _
  apply Finset.sum_le_sum
  intro X _
  by_cases hz : (dimensionDeficit X.trees X.pattern).toNat = 2
  · by_cases hl : EveryCopyLong T (alternatingFlip 2) X.trees
    · simpa [hz,hl] using le_abs_self (collisionFourthTerm d m C X)
    · simp [hl,hz]
  · simp [hz]

/-- Partitioning the absolute native moment at its first possible deficit. -/
theorem native_fourth_le_minimum_add_higher {d m n : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ) :
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)), |collisionFourthTerm d m C X|) ≤
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if (dimensionDeficit X.trees X.pattern).toNat = 2 then |collisionFourthTerm d m C X| else 0) +
      higherDeficitFourth d m n f := by
  unfold higherDeficitFourth
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  by_cases hzero : collisionFourthTerm d m C X = 0
  · simp [hzero]
  have hz := collisionFourthTerm_deficit hd C X hzero
  by_cases h : (dimensionDeficit X.trees X.pattern).toNat = 2
  · simp [h]
  · have hthree : 3 ≤ (dimensionDeficit X.trees X.pattern).toNat := by omega
    simp [h,hthree]

private theorem escape_length_decay {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hκ : exponent ε < p) :
    Tendsto (fun d : ℕ => ∑ _s ∈ Finset.Ico 2 (levels ε d), (d:ℝ)^(-p)) atTop (𝓝 0) := by
  let a := (p+exponent ε)/2
  have ha : exponent ε < a := by dsimp [a]; linarith
  have hp : 0 < p-a := by dsimp [a]; linarith
  have hlim := (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg fun _ _ => by positivity) _ hlim
  filter_upwards [calibrated_escape_schedule_bounds hε hu ha,eventually_ge_atTop (1:ℕ)] with d hs hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  simp only [Finset.sum_const,nsmul_eq_mul,Function.comp_apply]
  have hcard : (Finset.Ico 2 (levels ε d)).card ≤ max ((witness hε hu).size d) (levels ε d+1) :=
    le_trans (by simp [Nat.card_Ico]; omega : (Finset.Ico 2 (levels ε d)).card ≤ levels ε d+1) (le_max_right ..)
  apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hs.1) (Real.rpow_nonneg hd'.le (-p))).trans_eq
  rw [← Real.rpow_add hd']; congr 1; ring

/-- On either calibrated sample with degree exponent below one eleventh, a
summable fourth-root estimate for the signed, four-marked deficit-two sum
suffices for the full random escape test. -/
theorem calibrated_escape_of_minimum_marked {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < 1/11) (hα : 0 ≤ α) (hpow : 57*α < 1) (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
      minimumMarkedFourth d (m d) ⌊(d:ℝ)^α⌋₊ (s-1) (retainedWith ε c (witness hε hu).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d => ∑ s ∈ Finset.Ico 2 (levels ε d),b d s) atTop (𝓝 0)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/8) := by
  obtain ⟨p,hp,hp'⟩ := exists_between hκ
  apply calibrated_escape_of_marked_moments hε hu fam hα hpow (fun d s => b d s+(d:ℝ)^(-p))
  · filter_upwards [hb,calibrated_higher_deficit_fourth hε hu fam hp hp',eventually_ge_atTop (1:ℕ)] with d hb hh hd
    intro s hs
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hs
    have hsn : s-1+1=s := by omega
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hx := Real.rpow_pos_of_pos hd' (-p)
    obtain ⟨hb0,hb4⟩ := hb s hs
    refine ⟨add_pos_of_nonneg_of_pos hb0 hx, (marked_fourth_le_minimum_add_higher hd _).trans ?_⟩
    apply (add_le_add hb4 (hh (s-1) (by simpa only [hsn] using hhi))).trans
    rw [show (d:ℝ)^(-4*p) = ((d:ℝ)^(-p))^4 by rw [← Real.rpow_mul_natCast hd'.le]; congr 1; ring]
    nlinarith only [mul_nonneg (pow_nonneg hb0 3) hx.le, mul_nonneg (sq_nonneg (b d s)) (sq_nonneg ((d:ℝ)^(-p))),
      mul_nonneg hb0 (pow_nonneg hx.le 3)]
  · simp only [Finset.sum_add_distrib]
    simpa only [add_zero] using hlim.add (escape_length_decay hε hu hp)

end EllipsoidFitting.Roadmap.ProfileEscape
