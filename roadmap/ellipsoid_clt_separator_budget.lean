import roadmap.ellipsoid_clt_separator_spread

/-!
# Reduction of full-sample regularity to a single tail estimate

Normalize a full separator to have absolute mass one. The head and bulk
estimates give all required bounds for sampling without replacement except
the first moment on coordinates exceeding a multiple of √(r/d) / m. The
deterministic normalization also preserves strict separation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology ENNReal
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow BlockSampling

variable {d m : ℕ}

def largeMass (d : ℕ) (a : ℝ) (y : Fin m → ℝ) :=
  ∑ i with a * √(ratio d) < |(m : ℝ) * y i|, |y i|

/-- The remaining tail estimate only needs to hold for one normalized separator. -/
def TailEstimate (n : ℕ → ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ η : ℕ → ℝ, (∀ d, 0 ≤ η d) ∧ Tendsto η atTop (𝓝 0) ∧
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ¬ CappedFit v ∧ ¬ ∃ y, Normalized v y ∧ tailScale d * largeMass d a y ≤ η d})
      atTop (𝓝 0)

private def scaled (d : ℕ) (y : Fin m → ℝ) (i : Fin m) :=
  ((m:ℝ) / √(lastBlockSize d)) * y i

private theorem block_card (hr : 0 < lastBlockSize d) (hm : lastBlockSize d ≤ m) :
    (block d m).card = lastBlockSize d := by
  let i : Fin m := ⟨pilotCount d m, by unfold pilotCount; omega⟩
  have he : block d m = Finset.Ici i := by
    ext j
    simp [block, i, Fin.le_def]
  rw [he, Fin.card_Ici]
  dsimp [i,pilotCount]
  omega

private theorem scaled_mass (hr : 0 < lastBlockSize d) (hm : lastBlockSize d ≤ m)
    {y : Fin m → ℝ} (hy : l1 y = 1) :
    total (block d m) (mass d (scaled d y)) = 2 := by
  have hp : 0 < m := hr.trans_le hm
  have hf (i) : mass d (scaled d y) i = (2*m/(lastBlockSize d : ℝ))*|y i| := by
    unfold mass scaled
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ) / √(lastBlockSize d))]
    field_simp
    rw [Real.sq_sqrt (by positivity),mul_comm]
  simp only [total, avg, hf, block_card hr hm, ← Finset.mul_sum]
  field_simp
  exact hy

private theorem scaled_variance (hr : 0 < lastBlockSize d) (hm : lastBlockSize d ≤ m)
    {y : Fin m → ℝ} :
    total (block d m) (fun i => mass d (scaled d y) i ^ 2) =
      (4*m/(lastBlockSize d:ℝ))*sqSum y := by
  have hp : 0 < m := hr.trans_le hm
  have hf (i) : mass d (scaled d y) i ^ 2 =
      (4*(m:ℝ)^2/(lastBlockSize d:ℝ)^2) * (y i)^2 := by
    unfold mass scaled
    rw [mul_pow, div_pow, sq_abs, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    ring
  simp only [total, avg, hf, block_card hr hm, ← Finset.mul_sum, sqSum]
  field_simp

private theorem scaled_bulk_eq (hr : 0 < lastBlockSize d)
    {y : Fin m → ℝ} (T : Finset (Fin m)) (i : Fin m) :
    bulk (scaled d y) T i = ((m:ℝ)^2/(lastBlockSize d:ℝ))*(offI T y i)^2 := by
  unfold bulk offI scaled
  split
  · simp
  · rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]

private theorem scaled_bulk (hr : 0 < lastBlockSize d) (hm : lastBlockSize d ≤ m)
    {y : Fin m → ℝ} (T : Finset (Fin m)) :
    total (block d m) (bulk (scaled d y) T) = (m:ℝ)*sqSum (offI T y) := by
  have hp : 0 < m := hr.trans_le hm
  simp only [total, avg, scaled_bulk_eq hr, block_card hr hm, ← Finset.mul_sum, sqSum]
  field_simp

private theorem scaled_fourth (hr : 0 < lastBlockSize d) (hm : lastBlockSize d ≤ m)
    {y : Fin m → ℝ} :
    total (block d m) (fun i => bulk (scaled d y) (exceptional d y) i ^ 2) ≤
      (m:ℝ)^3/(lastBlockSize d:ℝ)*(strength d / (d:ℝ)^2)^2*sqSum (offI (exceptional d y) y) := by
  have hp : 0 < m := hr.trans_le hm
  let u := offI (exceptional d y) y
  have he (i) : bulk (scaled d y) (exceptional d y) i ^ 2 ≤
      (((m:ℝ)^2/(lastBlockSize d:ℝ))^2*(strength d/(d:ℝ)^2)^2) * u i ^ 2 := by
    rw [scaled_bulk_eq hr, mul_pow, sq (u i ^ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (le_trans (off_exceptional _ _ _) (le_abs_self _))) (sq_nonneg _)) (sq_nonneg _)
  unfold total avg
  rw [block_card hr hm]
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => he i) (by positivity)) (by positivity)) (le_of_eq ?_)
  rw [← Finset.mul_sum]
  unfold u sqSum
  field_simp

private theorem scaled_head (hr : 0 < lastBlockSize d) (hm : lastBlockSize d ≤ m)
    {y : Fin m → ℝ} (T : Finset (Fin m)) :
    total (block d m) (headCost d (scaled d y) T) =
      √(lastBlockSize d) / ratio d * l1 (onI T y) := by
  have hp : 0 < m := hr.trans_le hm
  have hf (i) : headCost d (scaled d y) T i =
      ((m:ℝ)/√(lastBlockSize d)/ratio d) * |onI T y i| := by
    unfold headCost scaled onI
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ) / √(lastBlockSize d))]
    split <;> simp [div_mul_eq_mul_div]
  simp only [total, avg, hf, block_card hr hm, ← Finset.mul_sum, l1]
  calc _ = (√(lastBlockSize d))^2 *
        (((m:ℝ) / √(lastBlockSize d) / ratio d * ∑ i, |onI T y i|) / (m:ℝ)) := by
          rw [Real.sq_sqrt (by positivity)]
       _ = _ := by field_simp

private theorem scaled_tail (hd : 0 < d) (hr : 0 < lastBlockSize d) (hm : lastBlockSize d ≤ m)
    {y : Fin m → ℝ} (a : ℝ) :
    total (block d m) (tailCost d a (scaled d y)) = tailScale d * largeMass d a y := by
  have hp : 0 < m := hr.trans_le hm
  have hf (i) : tailCost d a (scaled d y) i =
      (tailScale d * m / (lastBlockSize d:ℝ)) *
        (if a * √(ratio d) < |(m:ℝ) * y i| then |y i| else 0) := by
    have ht : a / √d < |scaled d y i| ↔ a * √(ratio d) < |(m:ℝ) * y i| := by
      unfold scaled ratio
      rw [Real.sqrt_div (by positivity), abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (m:ℝ) / √(lastBlockSize d)),
        abs_of_nonneg (by positivity : 0 ≤ (m:ℝ))]
      field_simp
    unfold tailCost
    simp only [ht]
    split
    · unfold scaled
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ) / √(lastBlockSize d))]
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring
    · simp
  simp only [total, avg, hf, block_card hr hm, ← Finset.mul_sum, largeMass, Finset.sum_filter]
  field_simp


theorem eventually_ratio_large :
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ 2 ≤ log d ∧ (log d)^10 ≤ ratio d := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2]
    with d hd hp
  change 2 ≤ log d at hp
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hu : 1 ≤ log d := by linarith
  have hv : 1 ≤ (d:ℝ)*log d ^ 10 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hu)
  have hx : 2*((d:ℝ)*log d ^ 10) ≤ (d:ℝ)*log d ^ 1000 := by
    calc _ ≤ (d:ℝ)*log d ^ 10*log d :=
                (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hp (by linarith))
         _ = (d:ℝ)*log d ^ 11 := by rw [pow_succ (log d) 10, mul_assoc]
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide)) (by positivity)
  refine ⟨hd,hp, (le_div_iff₀ (by positivity : (0:ℝ)<d)).2 ?_⟩
  unfold lastBlockSize
  linarith only [Nat.lt_floor_add_one ((d:ℝ)*log d ^ 1000), hx,hv]

private theorem scalar_mass {D M r p C : ℝ} (hD : 1 ≤ D) (hM : M ≤ D^2) (hr : 0 < r)
    (hp : 2 ≤ p) (hL : p^10 ≤ r/D) (hC : 0 < C) :
    4*M/r*((C / (√D / p^4))^2+(C/D)^2) ≤ 8*C^2/p := by
  have hu : 1 ≤ p := by linarith
  have hp' : 0 < p := by linarith
  have hd : 0 < D := by linarith
  have h1 : (C / (√D / p^4))^2 = C^2*p^8/D := by
    rw [div_pow, div_pow, sq_sqrt hd.le]
    field_simp
  have h2 : (C / D)^2 ≤ C^2*p^8/D := by
    field_simp
    exact one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hu)
  have h3 : D*p^9 ≤ r :=
    (mul_comm _ _).le.trans ((le_div_iff₀ hd).mp ((pow_le_pow_right₀ hu (show 9 ≤ 10 by decide)).trans hL))
  rw [h1]
  calc _ ≤ 4*D^2/r*(C^2*p^8/D + C^2*p^8/D) := by gcongr
       _ ≤ _ := by
          rw [← two_mul]
          field_simp
          linarith only [h3]

private theorem scalar_fourth {D M r p C : ℝ} (hD : 1 ≤ D) (hM0 : 0 ≤ M) (hM : M ≤ D^2) (hr : 0 < r)
    (hp : 2 ≤ p) (hL : p^10 ≤ r/D) (hC : 0 < C) :
    M^3/r*(√D / p^4 / D^2)^2*(C/D)^2 ≤ C^2/p := by
  have hu : 1 ≤ p := by linarith
  have hp' : 0 < p := by linarith
  have hd : 0 < D := by linarith
  have hrD : D ≤ r := (one_le_div hd).mp ((one_le_pow₀ hu).trans hL)
  calc _ ≤ (D^2)^3/r*(√D / p^4 / D^2)^2*(C/D)^2 := by
                gcongr
       _ = C^2/p * (D/(r*p^7)) := by
                rw [div_pow, div_pow, sq_sqrt hd.le]
                field_simp
       _ ≤ _ := mul_le_of_le_one_right (by positivity)
                ((div_le_one (by positivity)).mpr (hrD.trans (le_mul_of_one_le_right hr.le (one_le_pow₀ hu))))

private theorem scalar_head {D r p C : ℝ} (hd : 0 < D) (hr : 0 < r)
    (hp : 2 ≤ p) (hL : p^10 ≤ r/D) (hC : 0 < C) :
    √r / (r/D) * (C / (√D / p^4)) ≤ C/p := by
  have hp' : 0 < p := by linarith
  have h1 : p^5*√D ≤ √r := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq_sqrt hd.le, ← pow_mul]
    exact (le_div_iff₀ hd).mp hL
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ √r * √D by positivity)
  rw [show p^5 * √D * (√r * √D) = √r * D * p^5 by
        linear_combination √r * p^5 * Real.sq_sqrt hd.le,
    ← mul_assoc, Real.mul_self_sqrt hr.le] at h2
  field_simp
  linarith only [h2]


private theorem scaled_certificate {v : Fin m → Fin d → ℝ} {C a η : ℝ}
    (hd : 0 < d) (hp : 2 ≤ log d) (hL : log d ^ 10 ≤ ratio d)
    (hm : lastBlockSize d ≤ m) (hm' : (m:ℝ) ≤ (d:ℝ)^2) (hC : 0 < C) (hs : Spread v C)
    {y : Fin m → ℝ} (hy : Normalized v y) (ht : tailScale d * largeMass d a y ≤ η) :
    HasCertificate v (C+1) a (η + (9*C^2+C)/log d) := by
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hL' : 1 < ratio d := (one_lt_pow₀ (show 1 < log d by linarith) (by decide : (10:ℕ) ≠ 0)).trans_le hL
  have hL0 : 0 < ratio d := by linarith
  have hl : 0 < log (ratio d) := log_pos hL'
  have hr : (0:ℝ) < lastBlockSize d := (div_pos_iff_of_pos_right (by positivity : (0:ℝ)<d)).mp hL0
  have hr' : 0 < lastBlockSize d := Nat.cast_pos.mp hr
  have hmp := hr'.trans_le hm
  let T := exceptional d y
  obtain ⟨hh,hb⟩ := hs y hy
  have hb' : sqSum (offI T y) ≤ (C/d)^2 := by
    have h := pow_le_pow_left₀ (l2_nonneg _) hb 2
    rwa [l2, Real.sq_sqrt (sqSum_nonneg _)] at h
  have ht' : sqSum y ≤ (C / strength d)^2 + (C/d)^2 := by
    rw [sqSum_onI_add_offI T]
    exact add_le_add ((sqSum_le_l1_sq _).trans (pow_le_pow_left₀ (l1_nonneg _) hh 2)) hb'
  refine ⟨scaled d y,T,?_,fun X hX htr => ?_⟩
  · refine ⟨hL0, by unfold tailScale; positivity, scaled_mass hr' hm hy.1, ?_, ?_⟩
    · rw [scaled_bulk hr' hm]
      have he : (m:ℝ)*sqSum (offI T y) ≤ C^2 := by
        calc _ ≤ (d:ℝ)^2*(C/d)^2 := by gcongr; exact sqSum_nonneg _
             _ = _ := by field_simp
      nlinarith only [he,hC]
    · rw [scaled_variance hr' hm, scaled_head hr' hm, scaled_tail hd hr' hm]
      have h1 := (mul_le_mul_of_nonneg_left ht' (show 0 ≤ 4*m/(lastBlockSize d:ℝ) by positivity)).trans
        (scalar_mass hD hm' hr hp hL hC)
      have h2 := (scaled_fourth hr' hm (y := y)).trans
        ((mul_le_mul_of_nonneg_left hb' (by positivity)).trans
          (scalar_fourth hD (by positivity) hm' hr hp hL hC))
      have h3 := (mul_le_mul_of_nonneg_left hh
        (show 0 ≤ √(lastBlockSize d) / ratio d by positivity)).trans
          (scalar_head (by positivity) hr hp hL hC)
      refine (add_le_add (add_le_add (add_le_add h1 h2) h3) ht).trans_eq ?_
      ring
  · simp only [lastScore,scaled,mul_assoc,← Finset.mul_sum]
    exact mul_pos (by positivity) (hy.2 X hX htr)

/-- Three of the four sampling costs follow unconditionally from the separator
inequality. The only extra input concerns the large-coordinate tail. -/
theorem fullSeparatorEstimate_of_tail {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α)
    (ht : TailEstimate n) : FullSeparatorEstimate n := by
  obtain ⟨C,hC,hsp⟩ := spread_high_probability hn
  refine ⟨C+1, by positivity, fun a ha => ?_⟩
  obtain ⟨η,hη,hηlim,hηbad⟩ := ht a ha
  refine ⟨fun d => η d + (9*C^2+C)/log d, fun d =>
    add_nonneg (hη d) (div_nonneg (by positivity) (Real.log_natCast_nonneg d)), ?_, ?_⟩
  · have hlim := hηlim.add
      ((tendsto_const_nhds (x := 9*C^2+C)).div_atTop
        (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    rw [add_zero] at hlim
    exact hlim
  · have hspr : Tendsto (fun d => (pilotLawMeasure d (n d)).real {v | ¬ Spread v C})
        atTop (𝓝 0) := by
      have hlim :=
        (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hsp
      rw [ENNReal.toReal_zero] at hlim
      exact hlim
    have hb := hηbad.add hspr
    rw [zero_add] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
        (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_ratio_large,hn.eventually_lastBlockSize_le,eventually_size hn]
      with d hd hm hm'
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    rintro v ⟨hf,hbad⟩
    by_cases h : Spread v C
    · left
      refine ⟨hf,?_⟩
      rintro ⟨y,hy,htail⟩
      exact hbad (scaled_certificate hd.1 hd.2.1 hd.2.2 hm
        (by nlinarith only [hm',sq_nonneg (d:ℝ)]) hC h hy htail)
    · exact Or.inr h

end EllipsoidFitting.CriticalCLT.Separator
