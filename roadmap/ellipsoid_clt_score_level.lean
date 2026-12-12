import roadmap.ellipsoid_clt_score_event
import roadmap.ellipsoid_clt_offset_forced

/-!
# Pilot width hypotheses for fixed levels

The reference is the normalized projection selected from the capped
pilot section at level zero. Tests in the shifted slices themselves
do not have any operator cap.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped RealInnerProductSpace Topology Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow SupportAlignment
variable {d n : ℕ} {v : Cloud d n} {x B ε : ℝ}

def base (v : Cloud d n) := ofMat (reference v)
def unit (X : Mat d) := ‖ofMat X‖⁻¹ • ofMat X

def translated (v : Cloud d n) (x : ℝ) : Set (MatE d) :=
  {u | u = 0 ∨ ∃ X, InPilotSlice v x X ∧ u = unit X - base v}

theorem zero_mem (v : Cloud d n) (x : ℝ) : 0 ∈ translated v x := .inl rfl

/-- One fixed-level width and the location of the corresponding deficit. -/
def Level (v : Cloud d n) (x B ε : ℝ) : Prop :=
  ∃ W : ℝ, 0 ≤ W ∧ W ≤ 2*√(lastBlockSize d) ∧ Width (translated v x) W ∧
    |√(lastBlockSize d)*W - (lastBlockSize d - d*B/2)| ≤ ε*d

def levelDeficit (v : Cloud d n) (x : ℝ) := -pilotSurplusRV v + kappa/4*x^2

/-- The remaining fixed-level width statement. The common reference
and a diameter bound are derived from the base pilot estimates. -/
def Estimate (m : ℕ → ℕ) : Prop :=
  ∀ x : ℝ, |x| ≤ 1 → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ¬Level v x (levelDeficit v x) ε}) atTop (𝓝 0)

theorem base_reference (h : Large d) (hD : -pilotSurplusRV v ≤ log d) :
    Reference (base v) := by
  have hd := h.hd
  have hv : 0 < pilotDimension v := by
    rw [pilotSurplusRV,← neg_div,div_le_iff₀ (by positivity)] at hD
    have h1 : 4*log d ≤ log d^1000 := by
      have h2 : 4 ≤ log d^999 := by
        linarith only [h.big,le_self_pow₀ h.one (show (999:ℕ) ≠ 0 by decide)]
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right h2 h.pos.le
    linarith only [hD,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) d),h.lower,
      show 0 < log d * d by have := h.pos; positivity]
  have hr := reference_cap hv
  have hu : ‖base v‖ = 1 := by
    rw [base,← sqrt_sq (norm_nonneg _),norm_sq_ofMat,hr.unit,sqrt_one]
  have hc : InSectionCone v (pilotCount d n) (toMat (base v)) := by
    rw [base,toMat_ofMat]; exact reference_mem _
  exact ⟨hc.1.isHermitian,hu,(capped_unit hd hc hu).2.2⟩

theorem norm_pos {X : Mat d} (ht : X.trace = 1) : 0 < ‖ofMat X‖ := by
  exact norm_pos_iff.mpr fun he => by
    have h : X = 0 := by simpa using congrArg toMat he
    simp [h] at ht

theorem norm_unit {X : Mat d} (ht : X.trace = 1) : ‖unit X‖ = 1 := by
  rw [unit,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖ofMat X‖⁻¹),
    inv_mul_cancel₀ (norm_pos ht).ne']

attribute [local irreducible] radius in
theorem translated_small (h : Large d) (hr : Reference (base v))
    (hv : Localized v (pilotCount d n)) (ht : 2/5 ≤ traceCenter d) (hx : |x| ≤ 1) :
    ∀ u ∈ translated v x, ‖u‖ ≤ radius d := by
  rintro u (rfl|⟨X,hX,rfl⟩)
  · rw [norm_zero]; exact le_of_lt h.r0
  have hc := hv.smallDiameter (by linarith only [h.big]) (by linarith only [ht])
  have hn := (NearPilot.slice hx hX).smul (show 0 ≤ ‖ofMat X‖⁻¹ by positivity)
  have hy := NearPilot.section le_rfl (reference_mem v)
  have hd : diam d ≤ radius d := by
    rw [diam,radius]
    exact inv_anti₀ (by have := h.pos; positivity : 0 < log d^3000)
      (pow_le_pow_right₀ h.one (by decide : (3000:ℕ) ≤ 3500))
  exact (hc _ _ hn hy (norm_unit hX.2.1) hr.unit).trans hd

end EllipsoidFitting.CriticalCLT.Offset.Score
