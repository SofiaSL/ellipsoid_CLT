import roadmap.ellipsoid_clt_level_probe_moment
import roadmap.ellipsoid_clt_joint_stop
import roadmap.ellipsoid_clt_level_shift_simultaneous

/-!
# Uniform width control at any fixed level

The rescaled history has a different law from the pilot cloud.
Redrawing a single point of the original cloud gives precisely the
increment of the corresponding level. A stopped quadratic estimate
then controls every prefix including the final pilot index.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open PilotWidth (offset band bias offset_measurable offset_update remaining_sum
  eventually_small_sample log_atTop)
open PilotWidth.Shift (held)
open private PilotWidth.upper PilotWidth.offset_bound from roadmap.ellipsoid_clt_width_stop
open private PilotWidth.arithmetic from roadmap.ellipsoid_clt_width_control

variable {d m : ℕ} {a : ℝ}

namespace Joint

/-! ## Squared offset under an independent redraw -/

theorem level_increment (hd : 4 < (d:ℝ)) (ha : a < d)
    (v : Offset.Cloud d m) (i : Fin m) (g : Fin d → ℝ) :
    offset (i.val+1) (history a (Function.update v i g)) - offset i.val (history a v) =
      increment a (cone a v i.val) g := by
  have eu : cone a (Function.update v i g) i.val = cone a v i.val := by
    unfold cone
    rw [Shift.history_update,prefixCone_update]
  unfold offset increment
  change (cone a (Function.update v i g) (i.val+1)).dimension - _ - _ = _
  rw [cone_succ hd ha,eu,Function.update_self,cone]
  push_cast
  ring

def squareOffset (a : ℝ) (l : ℕ) (v : Offset.Cloud d m) := offset l (history a v) ^ 2

theorem square_process (a : ℝ) : Process (@squareOffset d m a) := by
  refine ⟨fun l => ((offset_measurable l).comp (Shift.history_meas a)).pow_const 2,
    fun l => ?_,fun l v => sq_nonneg _,fun l v i hi g => ?_⟩
  · have h : MemLp (fun v => offset l (history a v)) 2 (pilotLawMeasure d m) :=
      MemLp.of_bound ((offset_measurable _).comp (Shift.history_meas a)).aestronglyMeasurable
        (PilotWidth.upper d l) (.of_forall fun v => PilotWidth.offset_bound l (history a v))
    exact h.integrable_sq
  rw [squareOffset,squareOffset,Shift.history_update,offset_update _ _ _ hi]

private theorem square_drift (hd : 4 < (d:ℝ)) (ha : a < d)
    (i : Fin m) (v : Offset.Cloud d m) {B x y : ℝ}
    (hu : |offset i.val (history a v)| ≤ B)
    (hx : |∫ g, increment a (cone a v i.val) g ∂standardPointLaw d| ≤ x)
    (hy : (∫ g, increment a (cone a v i.val) g ^ 2 ∂standardPointLaw d) ≤ y) :
    Process.drift (squareOffset a) i v ≤ 2*B*x + y := by
  let X := increment a (cone a v i.val)
  have hi := inc_lp a (cone a v i.val)
  have he (g) : squareOffset a (i.val+1) (Function.update v i g) -
      squareOffset a i.val v = 2*offset i.val (history a v) * X g + X g ^ 2 := by
    unfold squareOffset X
    rw [← sub_add_cancel (offset (i.val+1) (history a (Function.update v i g)))
      (offset i.val (history a v)),level_increment hd ha]
    ring
  unfold Process.drift
  simp_rw [he]
  rw [integral_add ((hi.integrable (by norm_num)).const_mul _) hi.integrable_sq,
    integral_const_mul]
  refine add_le_add ((le_abs_self _).trans ?_) hy
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hx (abs_nonneg _)
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans hu))

/-! ## Harmonic envelope for the conditional mean -/

private theorem harmonic {k D p δ : ℝ} (hd : 1 ≤ D) (hp : 1 ≤ p) (hk : 0 < k)
    (hk' : k ≤ D^2) (hl : k/2 ≤ δ) :
    p^60*D/δ + 4/D^6 ≤ 100*p^60*D*(1/k) := by
  have hD : 0 < D := by linarith
  have hδ : 0 < δ := by linarith
  have h1 : p^60*D/δ ≤ 2*p^60*D*(1/k) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans_eq (by ring)
  have h2 := one_div_le_one_div_of_le hk (hk'.trans (pow_le_pow_right₀ hd (by decide : 2 ≤ (6:ℕ))))
  have h3 := (le_mul_of_one_le_left (show 0 ≤ 1/k by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 60) hp) hd))
  rw [show 4/D^6 = 4*(1/D^6) by ring]
  linarith only [h1,h2,h3,show 0 ≤ 1/k by positivity]

def squareBudget (d m l : ℕ) := 2*band d * bias 100 d m l + 100*log d^2

variable {n : ℕ → ℕ} {α : ℝ}

theorem local_drift (a : ℝ) (hm : CriticalScale n α) :
    ∀ᶠ d in atTop, ∀ (i : Fin (n d)), i.val < pilotCount d (n d) →
      ∀ v : Offset.Cloud d (n d), |offset i.val (history a v)| ≤ band d →
        Process.drift (squareOffset a) i v ≤ squareBudget d (n d) i.val := by
  filter_upwards [large,tail_est a,truncation a, PilotWidth.width_lower hm,
    eventually_small_sample hm,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop a),(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (a^2))] with d h ht he hw hn ha ha'
  intro i hi v hv
  have hd' : 5 ≤ (d:ℝ) := by exact_mod_cast h.dim
  have hd : 4 < (d:ℝ) := by linarith
  obtain ⟨hl,hδ⟩ := hw _ hi _ hv
  have htail : Tail a (cone a v i.val) := ht _ _ hδ
  have hK : Sym (cone a v i.val) := fun x hx =>
    ((mem_prefixCone (history a v) i.val x).mp hx).1.isHermitian
  refine square_drift hd ha i v hv ?_ (inc_second_of_sq h (by linarith) hK htail)
  obtain ⟨hm',_⟩ := he _ _ hδ
  have hu := (abs_sub_abs_le_abs_sub _ _).trans (inc_mean h htail)
  have h₁ : |∫ g, increment a (cone a v i.val) g ∂standardPointLaw d| ≤
      log d^60 * d / (cone a v i.val).dimension + 4/(d:ℝ)^6 := by
    unfold cone at *
    linarith only [hu,hm']
  exact h₁.trans (harmonic (by linarith) h.one
    (by exact_mod_cast Nat.sub_pos_of_lt i.isLt)
    ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn.1) hl)

/-! ## Stopping through the last pilot index -/

set_option maxRecDepth 4096 in
private theorem exit_cost (h : Large d) (hj : m ≤ d^2) (hm : log ((m:ℝ)+1) ≤ 3*log d)
    (h0 : ∀ v : Offset.Cloud d m, |offset 0 (history a v)| ≤ 1)
    (hs : ∀ (i : Fin m), i.val < pilotCount d m →
      ∀ v : Offset.Cloud d m, |offset i.val (history a v)| ≤ band d →
        Process.drift (squareOffset a) i v ≤ squareBudget d m i.val) :
    (pilotLawMeasure d m).real (history a ⁻¹' (held d m (pilotCount d m+1))ᶜ) ≤
      (1+13*100)/log d^9 := by
  let j := pilotCount d m
  have hj' : j ≤ m := Nat.sub_le _ _
  have hd := h.hd
  have hp := h.pos
  have hB : 0 < band d := by unfold band;positivity
  have hb : ∀ l < j, 0 ≤ squareBudget d m l := fun _ _ => by
    unfold squareBudget bias
    positivity
  have hpow (x : ℝ) : x^2 ≤ band d^2 ↔ |x| ≤ band d := by
    rw [← sq_abs x,sq_le_sq₀ (abs_nonneg _) hB.le]
  have hu := (square_process a).exit (squareBudget d m) (band d^2) hj'
    (by positivity) hb ∅ (fun v _ i hi hv => hs i hi v ((hpow _).mp (hv _ le_rfl)))
  dsimp only at hu
  rw [measureReal_empty,zero_add] at hu
  have hm' : (m:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hj
  have hinit : (∫ v, squareOffset a 0 v ∂pilotLawMeasure d m) ≤ 1 := by
    refine (integral_mono ((square_process a).int _) (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
    intro v
    unfold squareOffset
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h0 v) 2
  have hbudget : (∑ l ∈ Finset.range j, bias 100 d m l) ≤
      100*log d^60*d*(2*(3*log d)) := by
    unfold bias
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((remaining_sum j m hj').trans
      (mul_le_mul_of_nonneg_left hm (by norm_num))) (by positivity)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hu.trans ?_)
  · intro v hv
    by_contra he
    change ¬∃ l ≤ j, band d^2 < offset l (history a v)^2 at he
    apply hv
    intro l hl
    apply (hpow (offset l (history a v))).mp
    by_contra! hh
    apply he
    refine ⟨l,Nat.le_of_lt_succ hl,?_⟩
    exact hh
  apply PilotWidth.arithmetic (by exact_mod_cast hd) h.one (by norm_num : (0:ℝ) < 100)
    ((Nat.cast_le.mpr hj').trans hm') hbudget
  unfold squareBudget
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    show (d:ℝ)*log d^70 = band d from rfl,mul_div_cancel₀ _ (by positivity : band d^2 ≠ 0)]
  linarith only [hinit]

end Joint

namespace Shift
open Joint

/-- The band remains valid for an arbitrary fixed level, with probability
tending to one. The bound includes the terminal pilot index.
Paper: Coupling, Section 2, width control before the common stopping time. -/
theorem bandEstimate (θ : ℝ) {n : ℕ → ℕ} {α : ℝ} (hm : CriticalScale n α) :
    BandEstimate θ n := by
  have ht : Tendsto (fun d : ℕ => (1+13*100)/log d^9) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (9:ℕ) ≠ 0)).comp log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun d => measureReal_nonneg) ?_
  filter_upwards [large,eventually_small_sample hm,prefixCone_initial_bound,local_drift θ hm]
    with d h hn h0 hs
  exact Joint.exit_cost h (by exact_mod_cast hn.1) hn.2
    (fun v => by simpa [offset] using h0 (history θ v)) hs

end Shift
end EllipsoidFitting.CriticalCLT.Level
