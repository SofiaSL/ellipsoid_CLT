import roadmap.ellipsoid_clt_shift_terminal
import roadmap.ellipsoid_clt_level_free_average
import roadmap.ellipsoid_clt_level_shift_iteration

/-!
# Initial and terminal estimates on an uncapped level

The sign pair controls the directional test even when the uncapped
dimension exceeds the deterministic center. Use the larger of those
two numbers as the reference in the terminal estimate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral PilotWidth
open PilotWidth.Shift (Pair law D prev amp mult clock prev_control D_step D_lower D_upper
  D_mono eligible base_eligible prev_eligible cutoff_nonneg conditional_mgf clock_one clock_step
  clock_bound amp_one amp_bound late_eligible clipped regression_bound regression_error factor_one
  normalized_error slope Regime sign terminal_range)
variable {d m l : ℕ} {q c θ : ℝ}
def Base (θ : ℝ) (d : ℕ) : Prop :=
  ∀ {m : ℕ} (v : PilotWidth.Shift.Cloud d m) (i s : Bool) (q : ℝ),
    q ∈ Icc (0:ℝ) (log (d:ℝ)^80)⁻¹ →
    U (free θ v 0) i s q - D d 0*(1+q^2) ≤
      d*log (d:ℝ)^90 + D d 0*q^2/log (d:ℝ)^112

private theorem initial_scale {a L δ r q w c : ℝ} (ha : 1 ≤ a) (hL : 10^20 ≤ L)
    (hr : a^2/4 ≤ r) (hδ : δ-r ≤ 1) (hw : |w| = (L^80)⁻¹)
    (hq : q ∈ Icc (0:ℝ) (L^80)⁻¹) (hc : |c| ≤ 10^10*(a+q^2*a^2)) :
    (1+q^2)*δ + 2*(q*w)*c + (q*w)^2*(72*a)^2 - r*(1+q^2) ≤
      a*L^90 + r*q^2/L^112 := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hq' : q ≤ (L^80)⁻¹ := hq.2
  have hx := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=80) hL1)
  have hq1 := hq'.trans hx
  have hq0 := hq.1
  have h1 : (1+q^2)*δ - r*(1+q^2) ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ 1+q^2 by positivity),
      pow_le_one₀ hq0 hq1 (n:=2)]
  have h2 : 2*(q*w)*c ≤ 2*10^10*a + 2*10^10*q^2*a^2/L^160 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg hq0,hw]
    have hu := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(q*(L^80)⁻¹) by positivity)
    apply hu.trans
    have hq2 := mul_le_of_le_one_right hq0 hx
    have hq3 := mul_le_mul_of_nonneg_right hq' (show 0 ≤ (L^80)⁻¹ by positivity)
    rw [show (L^80)⁻¹*(L^80)⁻¹ = (L^160)⁻¹ by ring] at hq3
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_right (hq2.trans hq1)
        (show 0 ≤ a by linarith),mul_le_mul_of_nonneg_right hq3 (show 0 ≤ q^2*a^2 by positivity)]
  have h3 : (q*w)^2*(72*a)^2 = 72^2*q^2*a^2/L^160 := by
    rw [mul_pow,← sq_abs w,hw,inv_pow,← pow_mul,div_eq_mul_inv]
    ring
  have h4 : 2+2*10^10*a ≤ a*L^90 := by
    have hh := mul_le_mul_of_nonneg_left (hL.trans (le_self_pow₀ hL1
      (show (90:ℕ) ≠ 0 by decide))) (by linarith : 0 ≤ a)
    linarith
  have h5 : 2*10^10*q^2*a^2/L^160 + 72^2*q^2*a^2/L^160 ≤ r*q^2/L^112 := by
    rw [← add_div,show 160 = 48+112 by decide,pow_add,← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hh : 4*(2*10^10+72^2) ≤ L^48 :=
      (by linarith only [hL] : 4*(2*10^10+72^2) ≤ L).trans (le_self_pow₀ hL1 (by decide))
    have hr0 : 0 ≤ r := by linarith [sq_nonneg a]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ r*q^2 by positivity),
      mul_le_mul_of_nonneg_right hr (sq_nonneg q)]
  linarith only [h1,h2,h3,h4,h5]

open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot

theorem initial (θ : ℝ) : ∀ᶠ d in atTop, Base θ d := by
  filter_upwards [eventually_ge_atTop 2,Offset.large_log (10^20)] with d hd hl
  intro m v i s q hq
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hq.1,hq.2.trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hl])))⟩
  have hr : (d:ℝ)^2/4 ≤ D d 0 := by
    rw [D,haarCenter,Nat.cast_zero,sub_zero]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) d]
  have he : (free θ v 0).dimension - D d 0 ≤ 1 := by
    rw [D,Nat.cast_zero,sub_zero]
    rw [free_dimension_zero];linarith
  have hn : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  exact (sub_le_sub (U_upper (free θ v 0) i s hd hl hq') le_rfl).trans
    (initial_scale hn hl hr he (abs_weight d s) hq (regression_bound _ i hd hl hq'))

open private PilotWidth.Shift.mixed_size from roadmap.ellipsoid_clt_shift_terminal

private lemma slope_size {n L δ r c : ℝ} (h : Regime n L δ r)
    (hc : 2*δ + (2/L^80)*|c| ≤ 2*r + r/L^108) :
    |c| ≤ 2*r/L^24 := by
  have h0 := h.log0
  have hr := h.rpos
  have hh : n*L^70 ≤ r/L^108 := by
    rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.log1
      (show 70+108 ≤ 900 by decide)) h.pos.le).trans h.late
  have ht : (2/L^80)*|c| ≤ 4*r/L^108 := by
    rw [show 4*r/L^108 = 4*(r/L^108) by ring]
    linarith only [hc,hh,(abs_le.mp h.band).1,show 0 ≤ r/L^108 by positivity]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ h.log1 (by decide : 24 ≤ 28)))
  field_simp at ht ⊢
  linarith only [ht]

theorem angular (K : SectionCone (MatE d)) {r : ℝ} (hd : 2 ≤ d)
    (h : Regime d (log d) K.dimension r) (i : Bool)
    (ht : ∀ s, U K i s 1 - 2*r ≤ r/log d^108) :
    |mixed K (Late.test i)| ≤ (log d^23)⁻¹ * √K.dimension := by
  have hq : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  refine PilotWidth.Shift.mixed_size h (slope_size (c:=slope K i 1) h ?_) (factor_one i)
    (regression_error K i hd h.large hq) (normalized_error K i hd h.large)
  have he (s : Bool) := (U_lower K i s hd h.large hq).trans (sub_le_iff_le_add'.mp (ht s))
  rcases le_total 0 (slope K i 1) with h1|h1
  · rw [abs_of_nonneg h1]
    have he' := he true
    simp only [weight,PilotWidth.Shift.sign,↓reduceIte,one_mul,one_pow] at he'
    unfold PilotWidth.Shift.slope
    simp only [div_eq_mul_inv] at he' ⊢
    linarith only [he']
  · rw [abs_of_nonpos h1]
    have he' := he false
    simp only [weight,PilotWidth.Shift.sign,Bool.false_eq_true,↓reduceIte,one_mul,one_pow] at he'
    unfold PilotWidth.Shift.slope
    simp only [div_eq_mul_inv] at he' ⊢
    linarith only [he']

theorem terminal {a : ℝ} (hd : 4 < (d:ℝ)) (ha : a < d) (hl : 10^20 ≤ log d)
    (v : PilotWidth.Shift.Cloud d m) (hr : (d:ℝ)*log d^900 ≤ D d l) (hb : Band a v l)
    (ht : ∀ i s, U (free a v l) i s 1 - 2*D d l ≤ D d l/log d^108) :
    MixedBound (free a v l) (log d^23)⁻¹ := by
  have h := (widths hd ha hl hr hb).wide
  have hd' : 2 ≤ d := by exact_mod_cast (show 2 ≤ (d:ℝ) by linarith)
  have he := le_max_left (D d l) (free a v l).dimension
  have hu (i s) : U (free a v l) i s 1 - 2*max (D d l) (free a v l).dimension ≤
      max (D d l) (free a v l).dimension/log d^108 := by
    have hh : 0 ≤ log d := by linarith
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) _).trans
      ((ht i s).trans (div_le_div_of_nonneg_right he (by positivity)))
  exact ⟨angular _ hd' h false (hu false),angular _ hd' h true (hu true)⟩

end EllipsoidFitting.CriticalCLT.Level.Free
