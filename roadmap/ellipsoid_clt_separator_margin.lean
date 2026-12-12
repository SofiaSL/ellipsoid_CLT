import roadmap.ellipsoid_clt_separator_sparse

/-!
# Reduction to a margin against exceptional, light directions

It suffices to find a matrix annihilating the head with nonpositive
score on each exceptional direction. The exceptional set only tests the
mass of large coordinates. A separate small absolute mass alternative is
unnecessary because the unconditional dual estimate controls the bulk norm.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology ENNReal
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow BlockSampling

variable {d m : ℕ}

def outlierSq (d : ℕ) (z : Fin m → ℝ) :=
  ∑ i with log d ^ 100 / d ≤ |z i|, (z i)^2

def ExceptionalDirection (d : ℕ) (H : Finset (Fin m)) (z : Fin m → ℝ) : Prop :=
  sqSum z = 1 ∧ (∀ i ∈ H, z i = 0) ∧ (∀ i, |z i| ≤ 1 / (√d * log d ^ 10000)) ∧
    1 / log d ^ 2200 ≤ outlierSq d z

def PassesHead (v : Fin m → Fin d → ℝ) (H : Finset (Fin m)) (X : Mat d) : Prop :=
  InSectionCone v 0 X ∧ X.trace = 1 ∧ ∀ i ∈ H, v i ⬝ᵥ (X *ᵥ v i) = 1 - 4/(d:ℝ)

def Margin (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ H : Finset (Fin m), (H.card:ℝ) ≤ d * log d ^ 20002 →
    ∀ z, ExceptionalDirection d H z → ∃ X, PassesHead v H X ∧ lastScore v z X ≤ 0

def MarginEstimate (n : ℕ → ℕ) : Prop :=
  Tendsto (fun d => (pilotLawMeasure d (n d)).real {v | ¬ Margin v}) atTop (𝓝 0)

private theorem score_factor {v : Fin m → Fin d → ℝ} {H : Finset (Fin m)} {X : Mat d}
    (hX : PassesHead v H X) {w z : Fin m → ℝ} {r : ℝ} (hw : ∀ i, offI H w i = r * z i) :
    lastScore v w X = r * lastScore v z X := by
  unfold lastScore
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← hw]
  by_cases h : i ∈ H
  · simp [hX.2.2 i h]
  · simp [offI, h]

theorem Margin.outlier_bound {v : Fin m → Fin d → ℝ} (hv : Margin v) {w : Fin m → ℝ}
    (hw : Normalized v w) {H : Finset (Fin m)} (hH : (H.card:ℝ) ≤ d * log d ^ 20002)
    {r : ℝ} (hr : 0 < r) {z : Fin m → ℝ} (he : ∀ i, offI H w i = r * z i)
    (hz : sqSum z = 1) (hz0 : ∀ i ∈ H, z i = 0)
    (hlight : ∀ i, |z i| ≤ 1 / (√d * log d ^ 10000)) :
    outlierSq d z ≤ 1 / log d ^ 2200 := by
  apply le_of_lt
  by_contra! h
  obtain ⟨X,hX,hs⟩ := hv H hH z ⟨hz,hz0,hlight,h⟩
  have hpos := hw.2 X hX.1 hX.2.1
  rw [score_factor hX he] at hpos
  exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hr.le hs)

attribute [local irreducible] ratio Margin outlierSq
private theorem tail_by_outlier {w z : Fin m → ℝ} {C r a B : ℝ} (hr : 0 < r)
    (hC : 0 < C) {H : Finset (Fin m)} (he : ∀ i, offI H w i = r * z i)
    (h1 : (m:ℝ) * r * (B) ≤ a * √(ratio d)) (h2 : r ≤ C * (B)) :
    largeMass d a w ≤ l1 (onI H w) + C * ∑ i with B ≤ |z i|, z i ^ 2 := by
  unfold largeMass l1
  rw [Finset.sum_filter,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : a * √(ratio d) < |(m:ℝ)*w i|
  · rw [ite_eq_left hi]
    by_cases hh : i ∈ H
    · simp only [onI,ite_eq_left hh]
      exact le_add_of_nonneg_right (mul_nonneg hC.le (by split <;> positivity))
    · have hx : w i = r * z i := by simpa [offI,hh] using he i
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)), hx, abs_mul,abs_of_pos hr,
        ← mul_assoc] at hi
      have hz : B ≤ |z i| :=
        le_of_not_gt fun h => not_le_of_gt (lt_of_le_of_lt h1 hi)
          (mul_le_mul_of_nonneg_left h.le (by positivity))
      rw [ite_eq_left hz,hx,abs_mul,abs_of_pos hr]
      refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg _))
      calc _ ≤ C * |z i| * |z i| := mul_le_mul_of_nonneg_right
                  (h2.trans (mul_le_mul_of_nonneg_left hz hC.le)) (abs_nonneg _)
           _ = _ := by rw [mul_assoc,← sq,sq_abs]
  · rw [ite_eq_right hi]
    exact add_nonneg (abs_nonneg _) (mul_nonneg hC.le (by split <;> positivity))

attribute [local semireducible] ratio
private theorem ratio_lower (hd : 0 < d) (hp : 2 ≤ log d) : log d ^ 202 ≤ ratio d := by
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hu : 1 ≤ log d := by linarith
  have hv : 1 ≤ (d:ℝ)*log d ^ 202 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hu)
  have hx : 2*((d:ℝ)*log d ^ 202) ≤ (d:ℝ)*log d ^ 1000 := by
    calc _ ≤ (d:ℝ)*log d ^ 202*log d :=
                (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hp (by linarith))
         _ = (d:ℝ)*log d ^ 203 := by rw [pow_succ (log d) 202, mul_assoc]
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide)) (by positivity)
  refine (le_div_iff₀ (by positivity : (0:ℝ)<d)).2 ?_
  unfold lastBlockSize
  linarith only [Nat.lt_floor_add_one ((d:ℝ)*log d ^ 1000), hx,hv]

attribute [local irreducible] ratio
theorem Margin.largeMass_bound {C a : ℝ} (hd : 0 < d) (hp : 2 ≤ log d)
    (hm : (m:ℝ) ≤ (d:ℝ)^2) (hC : 0 < C) (ha : 0 < a) (hCa : C/a ≤ log d)
    {v : Fin m → Fin d → ℝ} (hv : Margin v) {w : Fin m → ℝ}
    (hw : Normalized v w) (hs : Decomposed d C w) :
    largeMass d a w ≤ (1+C) / log d ^ 2200 := by
  obtain ⟨H,r,z,hH,hh,hr,hr',he,hz,hz0,hlight⟩ := hs
  have ho : outlierSq d z ≤ 1 / log d ^ 2200 := Margin.outlier_bound (H:=H) (z:=z) hv hw hH hr he hz hz0 hlight
  have h1 : 1 ≤ log d := by linarith
  have hp' : 0 < log d := by linarith
  have ht : (m:ℝ) * r * (log d ^ 100 / d) ≤ a * √(ratio d) := by
    calc _ ≤ (d:ℝ)^2 * (C/d) * (log d ^ 100 / d) := by gcongr
         _ = C * log d ^ 100 := by field_simp
         _ ≤ (a * log d) * log d ^ 100 := mul_le_mul_of_nonneg_right
               ((div_le_iff₀' ha).mp hCa) (by positivity)
         _ = a * log d ^ 101 := by rw [mul_assoc,← pow_succ']
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by
            rw [← pow_mul]; exact ratio_lower hd hp)) ha.le
  have h2 : r ≤ C * (log d ^ 100 / d) := by
    rw [← mul_div_assoc]
    exact hr'.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hC.le (one_le_pow₀ h1)) (by positivity))
  unfold outlierSq at ho
  exact (tail_by_outlier (a:=a) (d:=d) hr hC he ht h2).trans ((add_le_add hh
    (mul_le_mul_of_nonneg_left ho hC.le)).trans_eq (by ring))


attribute [local semireducible] ratio

private theorem tailScale_pos_bound (hd : 0 < d) (hp : 2 ≤ log d)
    (hr : (lastBlockSize d : ℝ) ≤ (d:ℝ)^2) :
    0 ≤ tailScale d ∧ tailScale d ≤ log d ^ 1002 := by
  have h1 : 1 ≤ log d := by linarith
  have hp' : 0 < log d := by linarith
  have hL := (one_le_pow₀ h1).trans (ratio_lower hd hp)
  have hL0 : 0 < ratio d := zero_lt_one.trans_le hL
  have hl := log_nonneg hL
  have hb : log (ratio d) ≤ log d := Real.log_le_log hL0
    ((div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr (by rwa [← sq]))
  have hsq : √(log (ratio d)) ≤ log d := Real.sqrt_le_iff.mpr
    ⟨hp'.le,hb.trans (le_self_pow₀ h1 (by decide))⟩
  have hL' : ratio d ≤ log d ^ 1000 := by
    refine (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr ?_
    rw [mul_comm]
    exact Nat.floor_le (by positivity : (0:ℝ) ≤ d * log d ^ 1000)
  unfold tailScale
  refine ⟨by positivity,?_⟩
  calc _ ≤ log d ^ 1000 * log d * log d := by gcongr
       _ = _ := by rw [← pow_succ,← pow_succ]

private theorem scale_scalar {C p T U : ℝ} (hC : 0 < C) (hp : 1 ≤ p)
    (hT : 0 ≤ T) (hT' : T ≤ p ^ 1002) (hU : U ≤ (1+C) / p ^ 2200) :
    T * U ≤ (1+C)/p := by
  have hp' : 0 < p := by linarith
  refine (mul_le_mul_of_nonneg_left hU hT).trans ?_
  calc _ ≤ p ^ 2199 * ((1+C)/p^2200) := mul_le_mul_of_nonneg_right
               (hT'.trans (pow_le_pow_right₀ hp (by decide))) (by positivity)
       _ = _ := by field_simp

theorem tailEstimate_of_margin {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α)
    (ht : MarginEstimate n) : TailEstimate n := by
  obtain ⟨C,hC,hdec⟩ := decomposition_high_probability hn
  intro a ha
  refine ⟨fun d => (1+C)/log d, fun d => div_nonneg (by positivity) (Real.log_natCast_nonneg d), ?_, ?_⟩
  · exact (tendsto_const_nhds (x := 1+C)).div_atTop
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  · unfold MarginEstimate at ht
    have hlim := ht.add hdec
    rw [zero_add] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_size hn, hn.eventually_lastBlockSize_le, eventually_ratio_large,
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (C/a)]
      with d hm hr hd hCa
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    rintro v ⟨hf,hbad⟩
    by_cases hv : Margin v
    · right
      obtain ⟨w,hw⟩ := exists_normalized hd.1 hf
      refine ⟨w,hw,fun hs => hbad ⟨w,hw,?_⟩⟩
      have hm' : (n d:ℝ) ≤ (d:ℝ)^2 := by nlinarith only [hm,sq_nonneg (d:ℝ)]
      have hT := tailScale_pos_bound hd.1 hd.2.1 ((Nat.cast_le.mpr hr).trans hm')
      exact scale_scalar hC (le_trans (by norm_num) hd.2.1) hT.1 hT.2
        (hv.largeMass_bound hd.1 hd.2.1 hm' hC ha hCa hw hs)
    · exact Or.inl hv

/-- A margin against exceptional light directions suffices for the full-sample
sampling estimate. The reduction includes the probability and rate estimates. -/
theorem fullSeparatorEstimate_of_margin {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α)
    (ht : MarginEstimate n) : FullSeparatorEstimate n :=
  fullSeparatorEstimate_of_tail hn (tailEstimate_of_margin hn ht)

end EllipsoidFitting.CriticalCLT.Separator
