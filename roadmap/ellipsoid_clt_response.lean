import roadmap.ellipsoid_clt_pairing
import roadmap.ellipsoid_clt_refresh
import roadmap.ellipsoid_clt_separator_margin

/-!
# Quantitative comparison with the normalized light coefficients

The deterministic trace shift in the equations can be omitted from the
residual direction at a cost of order one over the square root of the
dimension. Together with the discarded pairing bound this gives an error
smaller than the margin from the surplus.
-/

noncomputable section
open MeasureTheory Real Finset Matrix Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.SupportAlignment
open BlockSampling

variable {m d : ℕ}

def zVec (v : Fin m → Fin d → ℝ) (i : Fin m) :=
  if i ∈ block d m then residual (reference v) (v i) else 0

private lemma trace_error {D x r : ℝ} (hd : 0 < D) (hx : |x| ≤ √D)
    {w : Fin m → ℝ} (hw : (∑ i, |w i|) ≤ 2 * √r) :
    (∑ i, w i) * (4 / D * x / √2) ≤ 8 * √r / √D := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 4 / D),
    abs_of_pos (by positivity : 0 < √2)]
  calc
    _ ≤ 2*√r * (4 / D * √D / 1) := by
      gcongr
      · exact (abs_sum_le_sum_abs _ _).trans hw
      · exact Real.one_le_sqrt.mpr (by norm_num)
    _ = _ := by field_simp; rw [sq_sqrt hd.le]; ring

theorem response_pairing (v : Fin m → Fin d → ℝ) (hd : 0 < d) (hv : 0 < pilotDimension v)
    {w : Fin m → ℝ} (hw : ∀ i ∉ block d m, w i = 0)
    (hl : (∑ i, |w i|) ≤ 2 * √(lastBlockSize d)) :
    -(response v w (reference v)) ≤ zVec v ⬝ᵥ w + 8 * √(lastBlockSize d) / √d := by
  apply le_trans _ (add_le_add (le_refl _) (trace_error (by positivity) (reference_cap hv).trace hl))
  apply le_of_eq
  rw [response, neg_div,neg_neg,dotProduct,Finset.sum_div,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ block d m
  · rw [zVec,ite_eq_left hi,residual]; ring
  · simp [hw i hi]

def pairingRate (C L : ℝ) := 1/L + 4*(11/L + 3/√(log L) + C/√L)

private lemma scalar_cost {C p L r D H : ℝ} (hd : 0 < D) (hl : 2 ≤ L)
    (hp : p ≤ √L) (hr : 0 < r) (he : r = L*D) (hu : L^3 ≤ √D)
    (hlog : 0 < log L) (hh : H/√r ≤ 1/(L*log L*√(log L))) :
    (3*p*L + 3*log L*H + C*√(r/L^3)) + 8*√r/√D ≤
      (11/L + 3/√(log L) + C/√L) * √r / L := by
  have h : 0 < L := by linarith
  have hs : √r = √L*√D := by rw [he,sqrt_mul h.le]
  have h1 : 3*p*L ≤ (3/L)*√r/L := by
    rw [hs]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (by norm_num : (0:ℝ) ≤ 3)) h.le).trans
    field_simp
    exact hu
  have h2 : 8*√r/√D ≤ (8/L)*√r/L := by
    field_simp
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 2 ≤ 3)).trans hu
  have h3 : 3*log L*H ≤ (3/√(log L))*√r/L := by
    have hH := (div_le_iff₀ (by positivity : 0 < √r)).mp hh
    apply (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 3*log L)).trans
    exact le_of_eq (by field_simp)
  have h4 : C*√(r/L^3) = (C/√L)*√r/L := by
    rw [sqrt_div hr.le, pow_succ L 2, sqrt_mul (sq_nonneg _), sqrt_sq h.le]
    ring
  rw [h4]
  linear_combination h1 + h2 + h3

private lemma ratio_cost {U L W r b E Y : ℝ} (hw : 1/4 ≤ W)
    (hr : 0 < r) (hl : 0 < L) (he : 0 ≤ E)
    (hu : U / (W*√r) ≤ Y + 1/L^2 + b/(W*√r)) {a : ℝ}
    (hb : b+a ≤ E*√r/L) :
    (U+a)/(W*√r) ≤ Y + (1/L + 4*E) * (1/L) := by
  have hw' : 0 < W := by linarith
  have ht : (b+a)/(W*√r) ≤ 4*E*(1/L) := by
    rw [div_le_iff₀ (by positivity)]
    apply hb.trans
    field_simp
    nlinarith
  rw [add_div] at ht ⊢
  linear_combination hu + ht

def lightLength (d : ℕ) (a : ℝ) (w : Fin m → ℝ) :=
  length (light (a/√d) w)
def lightDirection (d : ℕ) (a : ℝ) (w : Fin m → ℝ) :=
  direction (light (a/√d) w)
def pairingScale (d : ℕ) (a : ℝ) (w : Fin m → ℝ) :=
  lightLength d a w * √(lastBlockSize d)

def Aligned (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (a ε : ℝ) : Prop :=
  let x := direction (zVec v)
  let y := lightDirection d a w
  let S := pairingScale d a w
  let h := (d:ℝ) / lastBlockSize d
  0 < S ∧ (∑ i, x i^2) = 1 ∧ (∑ i, y i^2) = 1 ∧
    (∀ i, |√d*x i| ≤ 2*(2*a)) ∧ (∀ i, |√d*y i| ≤ 2*(2*a)) ∧
    |cubic (√d) x| ≤ h ∧ fourth (√d) x ≤ (16*(8^4+1))*h ∧
    -(response v w (reference v)) / S ≤ x ⬝ᵥ y + ε*h/24

open private Separator.block_card from roadmap.ellipsoid_clt_separator_budget

private lemma zVec_sum (v : Fin m → Fin d → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (zVec v i) = ∑ i ∈ block d m, f (residual (reference v) (v i)) := by
  rw [← sum_subset (subset_univ (block d m)) (fun i _ hi => by simp [zVec,hi,hf])]
  exact sum_congr rfl fun i hi => by simp [zVec,hi]

private lemma zVec_facts (v : Fin m → Fin d → ℝ) (hr : 0 < lastBlockSize d)
    (hm : lastBlockSize d ≤ m)
    (hv : Typical (block d m) (ratio d) (log d) (fun i => residual (reference v) (v i))) :
      (|(∑ i, zVec v i^2) - lastBlockSize d| ≤ lastBlockSize d / ratio d^2 ∧
      |∑ i, zVec v i^3| ≤ lastBlockSize d / ratio d ∧
      (∑ i, zVec v i^4) ≤ (8^4+1)*(lastBlockSize d:ℝ) ∧
      (∀ i, |zVec v i| ≤ 3*log d) ∧
      (∑ i, excess (log (ratio d)) (zVec v i)) ≤ lastBlockSize d / ratio d^3) := by
  unfold Typical at hv
  rw [Separator.block_card hr hm] at hv
  rw [zVec_sum v (fun x => x^2) (by norm_num), zVec_sum v (fun x => x^3) (by norm_num),
    zVec_sum v (fun x => x^4) (by norm_num),
    zVec_sum v (excess (log (ratio d))) (by unfold excess; split <;> simp)]
  refine ⟨hv.1,hv.2.1,hv.2.2.1,?_,hv.2.2.2.2⟩
  intro i
  unfold zVec
  split
  · exact hv.2.2.2.1 i ‹_›
  · rw [abs_zero]; exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)

/-- Factors required for the deterministic comparison. -/
structure Scales (d : ℕ) (C a ε : ℝ) : Prop where
  dim : 0 < d
  count : 0 < lastBlockSize d
  large : 2 ≤ ratio d
  logs : 8 ≤ log (ratio d)
  root : 8 ≤ √(ratio d)
  small : ratio d ^ 3 ≤ √d
  scale : log d ≤ √(ratio d)
  flat : 3*log d ≤ 2*a*√(ratio d)
  rate : pairingRate C (ratio d) ≤ ε / 24

private lemma heavy_bound {L : ℝ} (hl : 2 ≤ L) (hlog : 8 ≤ log L) :
    1/(L*log L*√(log L)) ≤ 1/4 := by
  have h₁ : 2 ≤ √(log L) := Real.le_sqrt_of_sq_le (by linarith)
  have h₂ : 4 ≤ L*log L := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem aligned {C ε a : ℝ} (hC : 0 < C) (ha : 0 < a) (h : Scales d C a ε)
    (hm : lastBlockSize d ≤ m) {v : Fin m → Fin d → ℝ} (hdim : 0 < pilotDimension v)
    (hv : Typical (block d m) (ratio d) (log d) (fun i => residual (reference v) (v i)))
    {w : Fin m → ℝ} (hw : RegularWeight d C a w) : Aligned v w a ε := by
  let u := light (a/√d) w
  let r := (lastBlockSize d:ℝ)
  let L := ratio d
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.dim
  have hr : 0 < r := by unfold r; exact_mod_cast h.count
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) h.large
  have hlog : 0 < log L := lt_of_lt_of_le (by norm_num) h.logs
  have he : r = L * d := (div_mul_cancel₀ _ hd.ne').symm
  have hs : (d:ℝ)/r = 1/L := by rw [he]; field_simp
  obtain ⟨hw₀,hw₁,hw₂,hw₃⟩ := hw
  have hws (i) (hi : i ∉ block d m) : w i = 0 := by
    apply hw₀
    simpa [block] using hi
  have hh : heavy (a/√d) w / √r ≤ 1/(L*log L*√(log L)) := hw₃
  have hwt : 1/4 ≤ length u := by
    have hc := Separator.block_card h.count hm
    apply light_length (s := block d m) hws (by rw [hc]; exact h.count)
    · rw [hc]; exact hw₁.1
    · rw [hc]; exact hh.trans (heavy_bound h.large h.logs)
  have hu : 0 < length u := by linarith
  obtain ⟨hz₂,hz₃,hz₄,hzm,hze⟩ := zVec_facts v h.count hm hv
  obtain ⟨hx,hfx,hc,hf⟩ := direction_bounds hd h.large hr he (Real.log_natCast_nonneg _)
    h.root h.flat hz₂ hz₃ hz₄ hzm
  have hS : 0 < length u * √r := by positivity
  refine ⟨hS,hx,normed u hu,hfx,light_flat hd ha hwt,hc,hf,?_⟩
  have hb := discarded_pairing (a := a/√d) w (zVec v) (Real.log_natCast_nonneg _) hlog.le
    hC.le hw₂ hzm hze
  have hm := centered_pairing w (zVec v) (a/√d) hr h.large hwt hz₂ hb
  have hrw := response_pairing v h.dim hdim hws ((div_le_iff₀ (by positivity : 0 < √r)).mp hw₁.2)
  have hb' := scalar_cost (C := C) hd h.large h.scale hr he h.small hlog hh
  have hp : 0 ≤ 11/L + 3/√(log L) + C/√L := by positivity
  apply (div_le_div_of_nonneg_right hrw hS.le).trans
  apply (ratio_cost hwt hr hl hp hm hb').trans
  apply add_le_add (le_refl _)
  change pairingRate C L * (1/L) ≤ ε * ((d:ℝ)/r) / 24
  rw [hs, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h.rate (by positivity)
