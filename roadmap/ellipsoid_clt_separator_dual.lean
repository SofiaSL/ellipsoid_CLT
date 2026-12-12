import roadmap.ellipsoid_clt_sampling
import tighter.alptj_w3_final
import tighter.alptj51_consumers_windows_conditional
import tighter.comparison_variance

/-!
# Dual bounds for full-sample separators

Use the sparse and light-tail estimates for centered rank-one rows directly in dual
form, before the mean-zero restriction in the exactification theorem. Testing a
separator on trace-normalized perturbations of twice the identity bounds its
nuclear norm in terms of its correlation with the centered squared radii.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology ENNReal NNReal
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow

variable {d m : ℕ}

/-- The scale at which the sparse part of the dual estimate is effective. -/
def strength (d : ℕ) := √d / (log d)^4

def DualBound (v : Fin m → Fin d → ℝ) (D : ℝ) : Prop :=
  ∀ w : Fin m → ℝ, NucLe (adjMap v w) 1 → ∀ z : Fin m → ℝ, ∀ B : ℝ,
    0 ≤ B → (∀ i, |z i| ≤ B) →
    ∑ i, w i * z i ≤ D * (B / strength d + l2 z / d)

theorem eventually_size {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    ∀ᶠ d : ℕ in atTop, (n d : ℝ) ≤ 3 * (d : ℝ)^2 / 10 := by
  filter_upwards [hn.eventually_const_lt (show α-1 < α by linarith),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (20 * (2 - kappa - α)),
    eventually_gt_atTop (0 : ℕ)] with d hl hd hd0
  have hp : (0:ℝ) < d := by positivity
  have hx := (lt_div_iff₀ hp).1 hl
  rw [center_expanded] at hx
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) hp.le]

/-- Uniform control of every dual functional in the critical window, including those
with nonzero component along the constant vector. -/
theorem dualBound_high_probability {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    ∃ D : ℝ, 0 < D ∧
      Tendsto (fun d => stdGaussianSample d (n d) {v | ¬ DualBound v D}) atTop (𝓝 0) := by
  have hn' := eventually_size hn
  obtain ⟨C,K,γ,hC,hK,hγ,hup,hlt⟩ := ksLightTailUniform_of_frob (ksFrobUpperHyp_of_alptj51c alptj51c)
  obtain ⟨C44,hC44,h44⟩ := ks44UniformLog2Hyp_of_alptj51c alptj51c (5*K) (by positivity)
  let c := 1 / (C44 ^ 2 + 2 * C44 ^ 3 * Real.sqrt (5 * K) + 2 * (5 * K))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨Stretch.exConst C K γ C44, Stretch.exConst_pos hγ, ?_⟩
  have hsum := ((hup n hn').add (h44 n hn')).add (hlt (5*K) (by positivity) n hn')
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_exact_conditions hK hc hC.le, eventually_eps_small C44,
    eventually_ge_atTop 1] with d hcond heps hd
  obtain ⟨hd2,hKd,hlog,hk,hpow,h13,h13'⟩ := hcond
  have ha : 0 < strength d := by unfold strength; positivity
  have hsub : {v : Fin (n d) → Fin d → ℝ | ¬ DualBound v (Stretch.exConst C K γ C44)} ⊆
      ({v | ¬ UpperGood C v} ∪ {v | ¬ KS44GoodLog2 C44 (5 * K) v}) ∪
        {v | ¬ LightTailGood K γ (5 * K) v} := by
    intro v hv
    by_contra hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hbad
    have hS : SparseGood c (5*K) v :=
      sparseGood_of_ks44GoodLog2 hC44 (by positivity) hd heps.1 heps.2 hbad.1.2
    apply hv
    intro w hw z B hB hz
    exact exact_core v _ hγ hc ha hC.le hbad.1.1
      (fun h hh => hS h (le_trans (by exact_mod_cast hh) hk))
      (fun I hI => hbad.2 I (le_trans (by exact_mod_cast hI) hk))
      hd2 hKd hpow h13 h13' w hw z hz hB
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

/-- Strict separation on the original cap with unit total absolute mass. -/
def Normalized (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) : Prop :=
  l1 w = 1 ∧ ∀ X, InSectionCone v 0 X → X.trace = 1 → 0 < lastScore v w X

private lemma perturb_cap {Δ : Mat d} (hΔ : QFBound Δ 1) :
    let X := (2:ℝ) • (1 : Mat d) - Δ
    X.PosSemidef ∧ ((10 * X.trace) • (1 : Mat d) - (d:ℝ) • X).PosSemidef ∧
      (d:ℝ) ≤ X.trace ∧ X.trace ≤ 3*d := by
  intro X
  have htr : (d:ℝ) ≤ X.trace ∧ X.trace ≤ 3*d := by
    have hh := abs_le.mp (abs_trace_le_of_qfBound hΔ)
    simp only [X, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    constructor <;> linarith
  have hs : X.IsHermitian := (isHermitian_one.smul (by simp [IsSelfAdjoint])).sub (isHermitian_iff_isSymm.mpr hΔ.1)
  have hb (z : Fin d → ℝ) : 0 ≤ z ⬝ᵥ (X *ᵥ z) ∧ z ⬝ᵥ (X *ᵥ z) ≤ 3 * (z ⬝ᵥ z) := by
    have hz := abs_le.mp (hΔ.2 z)
    simp only [X, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    constructor <;> linarith [dot_self_nonneg z]
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg hs (fun z => by simpa using (hb z).1),
    PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_, htr⟩
  · exact (isHermitian_one.smul (by simp [IsSelfAdjoint])).sub (hs.smul (by simp [IsSelfAdjoint]))
  · intro z
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hp : (0:ℝ) ≤ d := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr htr.1) (dot_self_nonneg z),
      mul_nonneg hp (dot_self_nonneg z), mul_le_mul_of_nonneg_left (hb z).2 hp]

private lemma normalize_slice (v : Fin m → Fin d → ℝ) {X : Mat d}
    (hX : X.PosSemidef) (hc : ((10 * X.trace) • (1 : Mat d) - (d:ℝ) • X).PosSemidef)
    (ht : 0 < X.trace) :
    InSectionCone v 0 (X.trace⁻¹ • X) ∧ (X.trace⁻¹ • X).trace = 1 := by
  have hs : (X.trace⁻¹ • X).trace = 1 := by
    rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  refine ⟨⟨hX.smul (by positivity), ?_, fun i hi => by omega⟩, hs⟩
  rw [hs]
  have he : X.trace⁻¹ • ((10 * X.trace) • (1 : Mat d) - (d:ℝ) • X) =
      (10 * (1:ℝ)) • (1 : Mat d) - (d:ℝ) • (X.trace⁻¹ • X) := by
    rw [smul_sub, smul_smul, smul_comm X.trace⁻¹ (d:ℝ)]
    congr 2
    field_simp
  rw [← he]
  exact hc.smul (by positivity)

open private compact_pilot_slice convex_pilot_slice from roadmap.ellipsoid_clt_last_block

/-- No measurable selection is required. Every failed capped system has a strict
separator for the entire cloud, normalized after separation. -/
theorem exists_normalized {v : Fin m → Fin d → ℝ} (hd : 0 < d) (hf : ¬ CappedFit v) :
    ∃ w, Normalized v w := by
  let S := {X : Mat d | InSectionCone v 0 X ∧ X.trace = 1}
  let t : Fin m → ℝ := fun _ => 1 - 4/(d:ℝ)
  have hc : IsClosed (constraintMap v '' S) :=
    ((compact_pilot_slice v _).image (constraintMap v).continuous_of_finiteDimensional).isClosed
  have hn : t ∉ constraintMap v '' S := by
    rintro ⟨X, ⟨⟨hX,hcap,_⟩,ht⟩, he⟩
    rw [ht,mul_one] at hcap
    exact hf ⟨X,hX,ht,hcap,fun i => congrFun he i⟩
  obtain ⟨f,r,hr,hf⟩ := geometric_hahn_banach_point_closed
    ((convex_pilot_slice v _).linear_image (constraintMap v)) hc hn
  let y (i : Fin m) := f (Pi.single i 1)
  have hy (X : Mat d) (hX : InSectionCone v 0 X) (ht : X.trace = 1) : 0 < lastScore v y X := by
    let z := constraintMap v X - t
    have hz : 0 < f z := by
      rw [show z = constraintMap v X - t from rfl, map_sub]
      exact sub_pos.mpr (hr.trans (hf _ ⟨X, ⟨hX, ht⟩, rfl⟩))
    have he : z = ∑ i, z i • Pi.single i (1 : ℝ) := by ext i; simp [Pi.single_apply]
    rw [he, map_sum] at hz
    apply hz.trans_eq
    exact Finset.sum_congr rfl fun i _ => by simp [y,z,t,constraintMap_apply,mul_comm]
  have hp : 0 < l1 y := by
    obtain ⟨hp,hq,h1,_⟩ := perturb_cap (d := d) qfBound_zero_one
    obtain ⟨hY,ht⟩ := normalize_slice v hp hq (lt_of_lt_of_le (by positivity) h1)
    have hh := hy _ hY ht
    by_contra! hn
    have hz (i : Fin m) : y i = 0 := abs_nonpos_iff.mp <|
      (Finset.single_le_sum (f := fun j => |y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hn
    simp [lastScore,hz] at hh
  refine ⟨fun i => (l1 y)⁻¹ * y i, ?_, fun X hX ht => ?_⟩
  · simp only [l1, abs_mul, ← Finset.mul_sum]
    rw [abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hp.ne'
  · simp only [lastScore, mul_assoc, ← Finset.mul_sum]
    exact mul_pos (inv_pos.mpr hp) (hy X hX ht)

def radial (g : Fin d → ℝ) : ℝ := (g ⬝ᵥ g - (d:ℝ)) / √d

private lemma score_identity (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ)
    (X : Mat d) (ht : 0 < X.trace) :
    X.trace * lastScore v w (X.trace⁻¹ • X) / √d =
      frobInner (adjMap v w) X + 4 * X.trace / (d * √d) * ∑ i, w i := by
  rw [frobInner_adjMap_left]
  simp only [lastScore, smul_mulVec, dotProduct_smul, smul_eq_mul, features, frobInner_feature,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show X.trace * (w i * (X.trace⁻¹ * (v i ⬝ᵥ X *ᵥ v i) - (1 - 4 / d))) =
    w i * (v i ⬝ᵥ X *ᵥ v i) - X.trace * w i * (1 - 4 / d) by field_simp]
  ring

private lemma trace_pair (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    frobInner (adjMap v w) 1 = ∑ i, w i * radial (v i) := by
  rw [frobInner_adjMap_left]
  simp only [features, frobInner_feature, one_mulVec, trace_one, Fintype.card_fin,
    radial, inv_mul_eq_div]

private lemma normalized_cap_test (hd : 0 < d) {v : Fin m → Fin d → ℝ}
    {w : Fin m → ℝ} (hw : Normalized v w) {Δ : Mat d} (hΔ : QFBound Δ 1) :
    frobInner (adjMap v w) Δ < 2 * (∑ i, w i * radial (v i)) + 12 := by
  let X := (2:ℝ) • (1 : Mat d) - Δ
  obtain ⟨hp,hq,h1,h2⟩ := perturb_cap hΔ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 0 < X.trace := lt_of_lt_of_le (by positivity) h1
  obtain ⟨hY,hYt⟩ := normalize_slice v hp hq ht
  have hh := div_pos (mul_pos ht (hw.2 _ hY hYt)) (show 0 < √d by positivity)
  rw [score_identity v w X ht] at hh
  have hg : 4 * X.trace / (d * √d) * (∑ i, w i) ≤ 12 := by
    have hsum : (∑ i, w i) ≤ 1 := (Finset.sum_le_sum (fun i _ => le_abs_self (w i))).trans_eq hw.1
    refine (mul_le_of_le_one_right (by positivity) hsum).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hroot : 1 ≤ √d := Real.one_le_sqrt.mpr hd1
    change X.trace ≤ 3*d at h2
    nlinarith
  have he : frobInner (adjMap v w) X =
      2 * (∑ i, w i * radial (v i)) - frobInner (adjMap v w) Δ := by
    rw [show X = _ from rfl, frobInner_sub_right, frobInner_smul_right', trace_pair]
  rw [he] at hh
  linarith

theorem normalized_nuclear (hd : 0 < d) {v : Fin m → Fin d → ℝ} {w : Fin m → ℝ}
    (hw : Normalized v w) :
    let S := 2 * (∑ i, w i * radial (v i)) + 12
    0 < S ∧ NucLe (adjMap v w) S := by
  have hp := normalized_cap_test hd hw qfBound_zero_one
  rw [frobInner_comm, frobInner_zero_left] at hp
  exact ⟨hp, fun _ hΔ => (normalized_cap_test hd hw hΔ).le⟩

/-- Scale the dual inequality by an arbitrary positive nuclear norm bound. -/
theorem DualBound.pair {v : Fin m → Fin d → ℝ} {D : ℝ} (hv : DualBound v D)
    {w : Fin m → ℝ} {S : ℝ} (hS : 0 < S) (hw : NucLe (adjMap v w) S)
    (z : Fin m → ℝ) {B : ℝ} (hB : 0 ≤ B) (hz : ∀ i, |z i| ≤ B) :
    ∑ i, w i * z i ≤ S * D * (B / strength d + l2 z / d) := by
  have h : NucLe (adjMap v (fun i => S⁻¹ * w i)) 1 := by
    intro Δ hΔ
    rw [frobInner_adjMap_left]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← frobInner_adjMap_left, inv_mul_le_iff₀ hS, mul_one]
    exact hw Δ hΔ
  have hh := hv _ h z B hB hz
  simp only [mul_assoc, ← Finset.mul_sum] at hh
  rw [inv_mul_le_iff₀ hS, ← mul_assoc] at hh
  exact hh

/-- The centered radius above a fixed threshold. -/
def largeRadius (B : ℝ) (g : Fin d → ℝ) := if B < |radial g| then radial g else 0

/-- Absorb the contribution of atypical radii in the dual estimate. -/
theorem bounded_nuclear {v : Fin m → Fin d → ℝ} {D B M : ℝ}
    (hd : 0 < d) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hv : DualBound v D) (hm : ∀ i, |radial (v i)| ≤ M)
    (hsmall : D * (M / strength d + l2 (largeRadius B ∘ v) / d) ≤ 1/4)
    {w : Fin m → ℝ} (hw : Normalized v w) : NucLe (adjMap v w) (4*B+24) := by
  let z := largeRadius B ∘ v
  have hz (i : Fin m) : |z i| ≤ M := by
    simp only [z, Function.comp_apply, largeRadius]
    split <;> simp [hm i, hM]
  have hrem (i : Fin m) : |radial (v i) - z i| ≤ B := by
    simp only [z, Function.comp_apply, largeRadius]
    split <;> simp_all
  have hlow := sum_mul_le_l1_mul (x := w) (y := fun i => radial (v i) - z i) hrem
  rw [hw.1, one_mul] at hlow
  simp only [mul_sub, Finset.sum_sub_distrib] at hlow
  let S := 2 * (∑ i, w i * radial (v i)) + 12
  obtain ⟨hS,hN⟩ := normalized_nuclear hd hw
  have hp : ∑ i, w i * z i ≤ S * (1/4) :=
    (hv.pair hS hN z hM hz).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsmall hS.le)
  intro Δ hΔ
  refine (hN Δ hΔ).trans ?_
  unfold S at hp
  linarith

end EllipsoidFitting.CriticalCLT.Separator
