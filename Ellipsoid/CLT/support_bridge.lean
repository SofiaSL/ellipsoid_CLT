import Ellipsoid.CLT.empirical
import Ellipsoid.CLT.support_gaussian

/-! # Completion from mixed moments and inward spectral comparison -/

noncomputable section
open Real Finset MeasureTheory Matrix Filter ProbabilityTheory
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow BlockSampling
variable {m d : ℕ} {a ε : ℝ}

/-- Error for the centered spectral comparison. The slope cost proportional
to the absolute cubic moment enters later, only for the pilot directions.
Paper: One comparison for both signs of support, equation (20). -/
def spectralLoss (d : ℕ) (a : ℝ) (w : Fin m → ℝ) :=
  6*a*fourth (√d) w + cubic (√d) w ^ 2 + unitScale d ^ 2

/-- The lower half of the signed support comparison. One loss works for all
direction sets and all scalar shifts, including the completion and score tests.
Paper: One comparison for both signs of support, equation (20). -/
def Inward (d : ℕ) (w : Fin m → ℝ) (C a : ℝ) : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ x ≤ C * spectralLoss d a w ∧
    ∀ (b : ℝ) {T : Set (MatE d)}, (∀ v ∈ T, ‖v‖ ≤ 1) → 0 ∈ T →
      (1-x)*(∫ g, support T (correctedGOE (cubic (√d) w) (fourth (√d) w) g)
        ∂stdGaussian (MatE d)) ≤
          (∫ z, support T (blockMatrix w b z) ∂pilotLawMeasure d m) + 3201/(d:ℝ)^2

def InwardEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ d : ℕ in atTop,
    ∀ {m : ℕ}, m ≤ d^2 → ∀ (s : Finset (Fin m)), s.card = lastBlockSize d →
    ∀ (w : Fin m → ℝ), (∀ i ∉ s, w i = 0) → (∑ i, w i^2 = 1) →
    (∀ i, |√d*w i| ≤ 8*a) → Inward d w C a

def PilotMixedEstimate (n : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ a : ℝ, 0 < a →
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | v ∈ pilotSurplus d (n d) ε ∧ ¬MixedBound (pilot v) a}) atTop (𝓝 0)

theorem light_moments {R b : ℝ} {w : Fin m → ℝ} (hw : ∑ i, w i^2 = 1)
    (hf : ∀ i, |R*w i| ≤ b) :
    |cubic R w| ≤ b ∧ 0 ≤ fourth R w ∧ fourth R w ≤ b^2 := by
  refine ⟨?_,by unfold fourth; positivity,?_⟩
  · calc
      _ ≤ ∑ i, |R*w i^3| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, b*w i^2 := Finset.sum_le_sum fun i _ => by
        rw [show R*w i^3 = (R*w i)*w i^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg (w i))]
        exact mul_le_mul_of_nonneg_right (hf i) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, hw, mul_one]
  · calc
      _ ≤ ∑ i, b^2*w i^2 := Finset.sum_le_sum fun i _ => by
        rw [show R^2*w i^4 = |R*w i|^2*w i^2 by rw [sq_abs];ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf i) 2) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, hw, mul_one]

theorem unit_moments {R b : ℝ} {w : Fin m → ℝ} (hw : ∑ i, w i^2 = 1)
    (hf : ∀ i, |R*w i| ≤ b) (hb : b ≤ 1) :
    |cubic R w| ≤ 1 ∧ 0 ≤ fourth R w ∧ |fourth R w| ≤ 1 := by
  obtain ⟨hq,hp,hu⟩ := light_moments hw (fun i => (hf i).trans hb)
  exact ⟨hq,hp,by rw [abs_of_nonneg hp]; simpa using hu⟩

private lemma mass_bound {w : Fin m → ℝ} {s : Finset (Fin m)} (hs : s.card = lastBlockSize d)
    (hz : ∀ i ∉ s, w i = 0) (hw : ∑ i, w i^2 = 1) :
    |∑ i, w i| ≤ √(lastBlockSize d) := by
  rw [← sum_subset (subset_univ s) (fun i _ hi => hz i hi)]
  have he : ∑ i ∈ s, w i^2 = 1 :=
    (sum_subset (subset_univ s) (fun i _ hi => by simp [hz i hi])).trans hw
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1:ℝ)) (fun i => |w i|)
  simp only [one_mul,sq_abs,one_pow,sum_const,nsmul_eq_mul,mul_one,hs,he,sqrt_one] at h
  exact (abs_sum_le_sum_abs _ _).trans h

private theorem expense {r D L B x y : ℝ} (hd : 1 ≤ D) (_hr : 0 < r)
    (hl : 1 ≤ L) (he : r = L*D) (hu : L^3 ≤ √D) (hb : r ≤ B)
    (hx : |x| ≤ √r) (hy : (D/r)^2 ≤ y) :
    3344 + (140 + (1 + |x * ((1-(1-4/D))*D/√2)| / √D) + 3201/D^2) ≤
      7000*√B*y := by
  have hd0 : 0 < D := by linarith
  have hl0 : 0 < L := by linarith
  have he' : √r = √L * √D := by rw [he,sqrt_mul hl0.le]
  have hc : |x * ((1-(1-4/D))*D/√2)| / √D ≤ 4 * √L := by
    rw [sub_sub_cancel, div_mul_cancel₀ _ hd0.ne',abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4/√2)]
    apply (div_le_iff₀ (by positivity)).mpr
    have h2 : (4:ℝ) / √2 ≤ 4 := div_le_self (by norm_num) (one_le_sqrt.mpr (by norm_num))
    apply (mul_le_mul hx h2 (by positivity) (sqrt_nonneg _)).trans
    rw [he']; exact le_of_eq (by ring)
  have hl' : √L ≤ √B*y := by
    have h2 : L^2 ≤ √D := (pow_le_pow_right₀ hl (by decide : 2 ≤ 3)).trans hu
    apply le_trans _ (mul_le_mul (sqrt_le_sqrt hb) hy (sq_nonneg _) (sqrt_nonneg _))
    rw [he',he]
    field_simp
    exact h2
  linarith [one_le_sqrt.mpr hl,div_le_self (by norm_num : (0:ℝ) ≤ 3201) (one_le_pow₀ (n:=2) hd)]

private theorem price_combine {B V F x y H C t : ℝ}
    (hb : 0 ≤ B) (hx : 0 ≤ x) (hxy : x ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : t ≤ C*y)
    (hc : 3344 + H ≤ 7000*B*y)
    (hv : B * (1-x) - 3344 ≤ V) (he : (1-t)*V ≤ F+H) :
    B * (1-(7001+C)*y) ≤ F := by
  have h1 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht')
  have h2 := mul_le_mul_of_nonneg_left hxy hb
  have h3 := mul_le_mul_of_nonneg_left hh hb
  linarith only [h1,h2,h3,hc,he,ht,mul_nonneg (mul_nonneg hb hx) ht]

open private scale_flat from Ellipsoid.CLT.support_from_mean
open private Separator.block_card from Ellipsoid.CLT.separator_budget

theorem fixed_light {C : ℝ} {v : Cloud m d} (hC : 0 < C) (h : SupportScales d 1 a ε)
    (hε : 0 < ε) (ha : 0 < a) (ha' : 8*a ≤ 1) (hd : 128 ≤ d)
    (hv : v ∈ pilotSurplus d m ε) (hdia : v ∉ wide d m) (hm : MixedBound (pilot v) a)
    (hr : lastBlockSize d ≤ m)
    (he : ∀ w : Fin m → ℝ, (∀ i ∉ block d m, w i = 0) → (∑ i, w i^2 = 1) →
      (∀ i, |√d*w i| ≤ 8*a) → Inward d w C a) :
    MeanBound (directions v) (pilotDimension v) (7001+C) a (unitScale d) (block d m) := by
  intro w hs hw hf
  have hdim : 0 < (d:ℝ) := by positivity
  have hd' : 128 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 1 ≤ log d := le_trans (by norm_num) h.p
  have hr0 : (0:ℝ) < lastBlockSize d := by exact_mod_cast h.count
  have hl : 1 ≤ ratio d := le_trans (by norm_num) h.large
  have hR : (lastBlockSize d : ℝ) = ratio d * (d:ℝ) := (div_mul_cancel₀ _ hdim.ne').symm
  have hδ : (lastBlockSize d : ℝ) ≤ pilotDimension v :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hε.le hdim.le)) hv
  have hbig : 128 * log d ≤ pilotDimension v := by
    refine le_trans ?_ hδ
    rw [hR,mul_comm]
    have hh : √(ratio d) ≤ ratio d := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    exact mul_le_mul (h.scale.trans hh) hd' (by norm_num) (by linarith)
  obtain ⟨hq',hp0,hp1⟩ := unit_moments hw hf ha'
  have hT := scale_flat v h hdia (lt_of_lt_of_le hr0 hδ)
  obtain ⟨x,hx0,hx1,hx2,hwidth⟩ := he w hs hw hf
  have hcomp := comparison hT (zero_directions v) hw (1-4/(d:ℝ)) (by omega) hq' hp1
    hx0 hx1 (hwidth _ hT (zero_directions v))
  have htest := corrected_lower hT (by omega) hp hbig hq' hp1 hm
  have hloss : a * (|cubic (√d) w| + |fourth (√d) w|) ≤ loss (2*a) (unitScale d) (√d) w := by
    rw [abs_of_nonneg hp0,loss]
    linarith only [mul_nonneg ha.le hp0,mul_nonneg ha.le (abs_nonneg (cubic (√d) w)),
      sq_nonneg (cubic (√d) w),sq_nonneg (unitScale d)]
  have hprice : spectralLoss d a w ≤ loss (2*a) (unitScale d) (√d) w := by
    unfold spectralLoss loss
    linarith only [mul_nonneg ha.le (abs_nonneg (cubic (√d) w))]
  have hx := mass_bound (Separator.block_card h.count hr) hs hw
  exact price_combine (sqrt_nonneg _) (by positivity) hloss hx0 hx1
    (hx2.trans (mul_le_mul_of_nonneg_left hprice hC.le))
    (expense (by linarith : 1 ≤ (d:ℝ)) hr0 hl hR h.small hδ hx
      (loss_floor (2*a) (unitScale d) (√d) (by positivity) w)) htest hcomp

theorem meanEstimate {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α)
    (hi : InwardEstimate) (hm : PilotMixedEstimate n) : MeanEstimate n := by
  intro ε hε
  obtain ⟨C,hC,hc⟩ := hi
  refine ⟨7001+C,by positivity,?_⟩
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), 8*a ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id').tendsto 0 |>.eventually_le_const (by norm_num))
  filter_upwards [hc,hs,eventually_mem_nhdsWithin] with a he ha' ha
  change 0 < a at ha
  have hl := (wide_rate hn).add (hm ε hε a ha)
  rw [zero_add] at hl
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hl
  filter_upwards [support_scales 1 ha hε,n_le_sq hn,hn.eventually_lastBlockSize_le,
    eventually_ge_atTop 128,he] with d hs hn' hr hd he
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro v ⟨hv,hb⟩
  by_contra h
  exact hb (fixed_light hC hs hε ha ha' hd hv (fun h' => h (.inl h'))
    (of_not_not fun h' => h (.inr ⟨hv,h'⟩)) hr
    (he hn' _ (Separator.block_card hs.count hr)))

theorem pilotSupport {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α)
    (hi : InwardEstimate) (hm : PilotMixedEstimate n) : PilotSupport n :=
  pilotSupport_of_gain hn (gain_of_fixed_weights hn (meanEstimate hn hi hm))

end EllipsoidFitting.CriticalCLT.Spectral
