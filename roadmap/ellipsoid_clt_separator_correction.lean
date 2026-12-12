import roadmap.ellipsoid_clt_separator_sparse
import tighter.lower_duality

/-!
# Correcting the sparse rows in the primal width test

Convex duality produces a right inverse estimate for the feature map
without imposing centering on the target. On a sparse head the bound is
small enough to absorb the extra trace term by one additional interpolation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology ENNReal
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow

variable {d m : ℕ}

private theorem dual_interpolation {v : Fin m → Fin d → ℝ} {y : Fin m → ℝ} {T : ℝ}
    (hT : 0 < T) (h : ∀ z, NucLe (adjMap v z) 1 → ∑ i, z i * y i ≤ T) :
    ∃ Δ : Mat d, QFBound Δ T ∧ measureMap (features v) Δ = y := by
  let A : Mat d × ℝ →ₗ[ℝ] (Fin m → ℝ) :=
    (measureMap (features v)).comp (LinearMap.fst ℝ (Mat d) ℝ) -
      LinearMap.smulRight (LinearMap.snd ℝ (Mat d) ℝ) y
  have hA (p : Mat d × ℝ) : A p = measureMap (features v) p.1 - p.2 • y := rfl
  let K := qfBall d T ×ˢ ({1} : Set ℝ)
  have hK : IsCompact K := (isCompact_qfBall T).prod isCompact_singleton
  have hv : Convex ℝ K := (convex_qfBall T).prod (convex_singleton 1)
  have hne : K.Nonempty := ⟨(0,1), QFBound.zero hT.le,rfl⟩
  suffices ∀ z : Fin m → ℝ, z ≠ 0 → ∃ p ∈ K, 0 ≤ ∑ i, z i * A p i by
    obtain ⟨p,⟨hp,hp'⟩,he⟩ := exists_common_zero_of_forall_exists_nonneg A
      A.continuous_of_finiteDimensional hK hv hne this
    rw [hA,Set.mem_singleton_iff.mp hp',one_smul,sub_eq_zero] at he
    exact ⟨p.1,hp,he⟩
  intro z _
  have h0 : (0 : Mat d) ∈ qfBall d 1 := QFBound.zero zero_le_one
  obtain ⟨X,hX,hmax⟩ := (isCompact_qfBall (d:=d) 1).exists_isMaxOn ⟨0,h0⟩
    (continuous_frobInner_right' (adjMap v z)).continuousOn
  let s := frobInner (adjMap v z) X
  let a := ∑ i, z i * y i
  have hs : 0 ≤ s := by
    have hu : frobInner (adjMap v z) 0 ≤ s := hmax h0
    simpa [frobInner] using hu
  have hle : a ≤ T*s := by
    by_contra! ha
    have hb : 0 < a + T*s := by linarith only [ha,mul_nonneg hT.le hs]
    let c := 2*T/(a+T*s)
    have hc : 0 < c := by unfold c; positivity
    have hdual : NucLe (adjMap v (c • z)) 1 := by
      intro B hB
      rw [adjMap_smul,frobInner_smul_left]
      refine (mul_le_mul_of_nonneg_left (show frobInner (adjMap v z) B ≤ s from hmax hB)
        hc.le).trans ?_
      unfold c
      rw [div_mul_eq_mul_div,div_le_one hb]
      linarith only [ha]
    have hh := h _ hdual
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hh
    change 2*T/(a+T*s)*a ≤ T at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ hb] at hh
    linarith only [hh,mul_lt_mul_of_pos_left ha hT]
  have hX' : QFBound (T • X) T := by
    have hu := QFBound.smul hX T
    rwa [abs_of_pos hT,mul_one] at hu
  refine ⟨(T • X,1),⟨hX',rfl⟩,?_⟩
  rw [hA]
  simp only [one_smul,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,measureMap_apply]
  rw [← frobInner_adjMap,frobInner_smul_right']
  exact sub_nonneg.mpr hle

private lemma l2_of_head {H : Finset (Fin m)} {y : Fin m → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ i ∈ H, |y i| ≤ B) : l2 (onI H y) ≤ √H.card * B := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (by positivity), ← nsmul_eq_mul, ← Finset.sum_const]
  have he : sqSum (onI H y) = ∑ i ∈ H, y i ^ 2 := by
    simp [sqSum,onI,ite_pow]
  rw [he]
  exact Finset.sum_le_sum fun i hi =>
    sq_le_sq.mpr ((hy i hi).trans (le_abs_self _))

private theorem sparse_scalar {D p k C B : ℝ} (hD : 0 < D) (hp : 1 ≤ p) (hC : 0 < C)
    (hB : 0 < B) (hk : k ≤ D * p^20002) :
    C * (B / (√D / p^4) + √k * B / D) ≤ (2*C*p^10001/D*B) * √D := by
  have hp' : 0 < p := by linarith
  have h1 : √k ≤ √D * p^10001 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hD.le,← pow_mul]
    exact hk
  calc _ ≤ C*(B*p^10001/√D + (√D*p^10001)*B/D) := by
          rw [div_div_eq_mul_div]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC.le
          · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hp (by decide)) hB.le) (by positivity)
          · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hB.le) hD.le
       _ = _ := by
          field_simp
          rw [Real.sq_sqrt hD.le]
          ring

def correctionRate (d : ℕ) (C : ℝ) := 2*C*log d ^ 10001/d

theorem correctionRate_pos {C : ℝ} (hd : 0 < d) (hp : 0 < log d) (hC : 0 < C) :
    0 < correctionRate d C := by unfold correctionRate; positivity

attribute [local irreducible] correctionRate

/-- Interpolation for the unshifted quadratic measurements, uniformly over sparse heads. -/
theorem DualBound.interpolate {v : Fin m → Fin d → ℝ} {C : ℝ} (hv : DualBound v C)
    (hd : 0 < d) (hp : 1 ≤ log d) (hC : 0 < C)
    {H : Finset (Fin m)} (hH : (H.card:ℝ) ≤ d * log d ^ 20002)
    {y : Fin m → ℝ} {B : ℝ} (hB : 0 < B) (hy : ∀ i ∈ H, |y i| ≤ B) :
    ∃ Δ : Mat d, QFBound Δ (correctionRate d C * B) ∧
      ∀ i ∈ H, v i ⬝ᵥ (Δ *ᵥ v i) - Δ.trace = y i := by
  have hp' : 0 < log d := by linarith
  have hr : 0 < correctionRate d C := correctionRate_pos hd hp' hC
  have hz : ∀ i, |onI H y i| ≤ B := by
    intro i
    unfold onI
    split
    next hi => exact hy i hi
    next => simpa using hB.le
  have hh (z : Fin m → ℝ) (hz' : NucLe (adjMap v z) 1) :
      ∑ i, z i * onI H y i ≤ (correctionRate d C * B)*√d := by
    refine (hv z hz' _ B hB.le hz).trans ?_
    unfold correctionRate
    refine le_trans ?_ (sparse_scalar (by positivity) hp hC hB hH)
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right (l2_of_head hB.le hy) (by positivity))) hC.le
  obtain ⟨X,hX,he⟩ := dual_interpolation (by positivity) hh
  refine ⟨(√d)⁻¹ • X,?_,?_⟩
  · have hu := hX.smul (√d)⁻¹
    rw [abs_of_pos (by positivity : 0 < (√d)⁻¹),inv_mul_eq_div,mul_div_cancel_right₀ _
      (by positivity)] at hu
    exact hu
  · intro i hi
    have hi' := congrFun he i
    simp only [measureMap_apply,features,frobInner_feature,onI,ite_eq_left hi] at hi'
    rw [smul_mulVec,dotProduct_smul,trace_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
    exact hi'


private lemma qf_trace {X : Mat d} {b : ℝ} (h : QFBound X b) : |X.trace| ≤ (d:ℝ) * b := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => abs_entry_le_of_qfBound h i i)).trans_eq (by simp))

private lemma solve_trace {D b x u : ℝ} (hd : 0 < D) (hb : 0 < b)
    (hx : |x| ≤ D * (1/8*b)) (hu : |u| ≤ D * (1/8)) :
    ∃ c : ℝ, |c| ≤ b ∧ c * (D + 4*u) = 4*x := by
  have h : D * (1/2) ≤ D + 4*u := by linarith only [(abs_le.mp hu).1]
  have hp : 0 < D + 4*u := lt_of_lt_of_le (by positivity) h
  refine ⟨4*x/(D+4*u),?_,div_mul_cancel₀ _ hp.ne'⟩
  rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ hp]
  linarith only [hx,mul_le_mul_of_nonneg_left h hb.le]

/-- Shifted interpolation for the actual measurements. The second solve only
uses the constant target on the same head. -/
theorem DualBound.shifted {v : Fin m → Fin d → ℝ} {C : ℝ} (hv : DualBound v C)
    (hd : 0 < d) (hp : 1 ≤ log d) (hC : 0 < C) (hs : correctionRate d C ≤ 1/8)
    {H : Finset (Fin m)} (hH : (H.card:ℝ) ≤ d * log d ^ 20002)
    {y : Fin m → ℝ} {B : ℝ} (hB : 0 < B) (hy : ∀ i ∈ H, |y i| ≤ B) :
    ∃ Δ : Mat d, QFBound Δ (2*correctionRate d C * B) ∧
      ∀ i ∈ H, v i ⬝ᵥ (Δ *ᵥ v i) - (1-4/(d:ℝ)) * Δ.trace = y i := by
  obtain ⟨X,hX,hx⟩ := hv.interpolate hd hp hC hH hB hy
  obtain ⟨U,hU,hu⟩ := hv.interpolate hd hp hC hH (y:=fun _ => 1)
    zero_lt_one (fun _ _ => by simp)
  rw [mul_one] at hU
  have hD : (0:ℝ) < d := by positivity
  obtain ⟨c,hc,he⟩ := solve_trace hD hB
    (qf_trace (hX.mono (mul_le_mul_of_nonneg_right hs hB.le))) (qf_trace (hU.mono hs))
  refine ⟨X - c • U, (hX.sub (hU.smul c)).mono ?_, ?_⟩
  · have hp' : 0 < log d := by linarith
    linarith only [mul_le_mul_of_nonneg_right hc (correctionRate_pos hd hp' hC).le]
  · intro i hi
    rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,trace_sub,trace_smul,
      smul_eq_mul,smul_eq_mul]
    apply mul_left_cancel₀ hD.ne'
    linear_combination (norm := (field_simp; ring)) (d:ℝ) * hx i hi - (d:ℝ)*c * hu i hi - he

def SparseInterpolation (v : Fin m → Fin d → ℝ) (ε : ℝ) : Prop :=
  ∀ H : Finset (Fin m), (H.card:ℝ) ≤ d * log d ^ 20002 →
    ∀ (y : Fin m → ℝ) (B : ℝ), 0 < B → (∀ i ∈ H, |y i| ≤ B) →
    ∃ Δ : Mat d, QFBound Δ (ε * B) ∧
      ∀ i ∈ H, v i ⬝ᵥ (Δ *ᵥ v i) - (1-4/(d:ℝ)) * Δ.trace = y i

theorem eventually_correctionRate (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, correctionRate d C ≤ 1/8 ∧
      2 * correctionRate d C ≤ 1/(√d * log d ^ k) := by
  filter_upwards [eventually_ratio_large, eventually_log_gap (16*C) 10001 k]
    with d hd hl
  have hD := hd.1
  have h1 : 1 ≤ log d := by linarith only [hd.2.1]
  have hp : 0 < log d := by linarith
  have hs : 1 ≤ √d := Real.one_le_sqrt.mpr (by exact_mod_cast hD)
  have h2 : 8 * correctionRate d C ≤ 1 / (√d * log d ^ k) := by
    refine le_trans (le_of_eq ?_) (show (16*C*log d ^ 10001/√d)/√d ≤ _ from
      (div_le_div_of_nonneg_right hl (by positivity)).trans_eq
        (by rw [div_div, mul_comm]))
    unfold correctionRate
    rw [div_div,Real.mul_self_sqrt (by positivity)]
    ring
  have h3 : 1 / (√d * log d ^ k) ≤ 1 :=
    one_div_le_one_div_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ h1))
      |>.trans_eq (by simp)
  have h4 := correctionRate_pos hD hp hC
  constructor <;> linarith

/-- Every sparse head admits uniformly small corrections. The exponent in the
inverse logarithm is arbitrary and fixed before taking the dimension limit. -/
theorem sparseInterpolation_high_probability {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α)
    (k : ℕ) : Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ¬ SparseInterpolation v (1/(√d * log d ^ k))}) atTop (𝓝 0) := by
  obtain ⟨C,hC,hlim⟩ := dualBound_high_probability hn
  have hlim' := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hlim
  rw [ENNReal.toReal_zero] at hlim'
  have hb : Tendsto (fun d => (pilotLawMeasure d (n d)).real {v | ¬ DualBound v C})
      atTop (𝓝 0) := hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ratio_large,eventually_correctionRate C hC k] with d hd hs
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro v hf hv
  change DualBound v C at hv
  apply hf
  intro H hH y B hB hy
  obtain ⟨Δ,hΔ,he⟩ := hv.shifted hd.1 (by linarith only [hd.2.1]) hC hs.1 hH hB hy
  exact ⟨Δ,hΔ.mono (mul_le_mul_of_nonneg_right hs.2 hB.le),he⟩

end EllipsoidFitting.CriticalCLT.Separator
