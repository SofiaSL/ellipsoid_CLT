import roadmap.ellipsoid_clt_row_central

/-!
# The truncated rank-one estimate

For every deterministic section before stopping, the statistical
dimension puts the tilt and the target error in the admissible range.
The joint power event then supplies every matrix test needed for the
signed loss integral and for the escape probability.
-/

noncomputable section
open Real Matrix Filter Set
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow Spectral RowVariation

variable {d : ℕ} {K : SectionCone (MatE d)}

open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail
open private PilotWidth.length_range from roadmap.ellipsoid_clt_row_shift

/-! ## The scale at a deterministic section -/

def inverseWidth (K : SectionCone (MatE d)) := √((d:ℝ)/K.dimension)

theorem probeScale (hd : 4 ≤ d) (hp : 32000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ K.dimension) :
    ProbeScale d (log d) (inverseWidth K) := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL : 0 < log d := by linarith
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  unfold inverseWidth
  refine ⟨hd,hp,by positivity,?_,?_⟩
  · rw [← sq_le_sq₀ (by norm_num) (by positivity),mul_pow,Real.sq_sqrt hD.le,
      Real.sq_sqrt (by positivity),one_pow,← mul_div_assoc,one_le_div hδ,← sq]
    exact PilotWidth.dim_bound K
  rw [← sq_le_sq₀ (by positivity) (by norm_num),mul_pow,Real.sq_sqrt (by positivity),
    ← mul_div_assoc,div_le_iff₀ hδ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ (1/3)^2))
  have hh : 9*log d^40 ≤ log d^126 := by
    rw [show (126:ℕ) = 86+40 by decide,pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (by norm_num : (9:ℝ) ≤ 32000^2).trans ((pow_le_pow_left₀ (by norm_num) hp 2).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  linarith only [mul_le_mul_of_nonneg_right hh hD.le]

theorem inverseWidth_identity (K : SectionCone (MatE d)) (hδ : 0 < K.dimension) :
    inverseWidth K * √K.dimension = √d := by
  rw [inverseWidth,Real.sqrt_div (by positivity),div_mul_cancel₀ _ (Real.sqrt_pos.mpr hδ).ne']

theorem scaled_direction {v g : MatE d} {X : Mat d}
    (hd : 4 ≤ d) (hp : 32000 ≤ log d) (hl : (d:ℝ)*log d^126 ≤ K.dimension)
    (hg : DirectionalPowers K g) (hpg : PurePowers g) (hv : v ∈ coneDirections K)
    (hx : X = (d:ℝ) • toMat v) (hs : X.IsHermitian) (ho : ‖X‖ ≤ 10*√d) :
    DirectionData K g v X (inverseWidth K) := by
  have h := probeScale hd hp hl
  have hD := h.dim
  have hL := h.ppos
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  refine ⟨h,?_,?_,hg,hpg,hv,hx,hs,ho⟩
  · linarith only [h.tiny,h.upper,h.root,inverseWidth_identity K hδ]
  linarith only [h.tiny,h.root]

theorem tilt_bound {σ t : ℝ} (hd : 0 < d) (hs : σ^2 = 1)
    (hδ : 0 < K.dimension) (ht : 0 ≤ t) (ht' : t ≤ cutoffTime K) :
    |tilt d (σ*t)| ≤ log d*inverseWidth K := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have ha : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hs,one_pow])
  unfold Spectral.tilt
  rw [abs_div,abs_neg,abs_mul,ha,one_mul,abs_of_nonneg ht,
    abs_of_pos (by positivity : 0 < √d)]
  refine (div_le_div_of_nonneg_right ht' (by positivity)).trans_eq ?_
  rw [inverseWidth,Real.sqrt_div hD.le,cutoffTime]
  field_simp
  rw [sq_sqrt hD.le]

/-! ## The simultaneous endpoint and central tests -/

theorem probeTraces_of_powers {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 4 ≤ d) (hp : 32000 ≤ log d) (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    {x : MatE d} (hx : x ∈ lengthWindow (prefixCone v l))
    (hg : DirectionalPowers (prefixCone v l) x) (hpw : PurePowers x) :
    ProbeTraces (prefixCone v l) x := by
  let C := prefixCone v l
  let w := ‖C.proj x‖⁻¹ • C.proj x
  let X := endpointMatrix C x
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL : 0 < log d := by linarith
  have hδ : 0 < C.dimension := lt_of_lt_of_le (by positivity) hl
  have hn : 0 < ‖C.proj x‖ := (PilotWidth.length_range C hD hL hδ hx).1
  have hw : w ∈ coneDirections C := by
    refine ⟨C.smul_mem _ (C.proj_mem x) _ (by positivity),?_⟩
    rw [show w = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hX : X = (d:ℝ) • toMat w := by
    change _ = (d:ℝ) • ‖C.proj x‖⁻¹ • toMat (C.proj x)
    rw [smul_smul,← div_eq_mul_inv]
    rfl
  have hs : X.IsHermitian :=
    (((mem_prefixCone v l _).mp (C.proj_mem x)).1.isHermitian).smul (IsSelfAdjoint.all _)
  have h := scaled_direction hd hp hl hg hpw hw hX hs (prefix_endpoint_op v l x hn)
  refine ⟨fun σ hσ => h.endpoint (tilt_bound h.hd hσ hδ ?_ le_rfl) ?_,
    fun t ht σ hσ => h.segment (tilt_bound h.hd hσ hδ ht.1.le ht.2) hσ⟩
  · unfold cutoffTime
    positivity
  have ha : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hσ,one_pow])
  rw [abs_mul,ha,one_mul,abs_of_pos (by positivity : 0 < log d/2)]
  linarith

/-- The expected truncated projection loss agrees with the unit decrement
to summable relative error, with polynomially small escape probability.
Paper: Successive sections, Section 4, equation (7). -/
theorem truncatedEstimate {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    TruncatedEstimate m := by
  apply truncatedEstimate_of_powers hm
  filter_upwards [width_lower hm,eventually_ge_atTop 4,log_atTop.eventually_ge_atTop 32000]
    with d hw hd hp
  intro l hl v hv x hx hg hpw
  exact probeTraces_of_powers v l hd hp (hw l hl v hv).2 hx hg hpw

end EllipsoidFitting.CriticalCLT.PilotWidth
