import roadmap.ellipsoid_clt_level_free_test
import roadmap.ellipsoid_clt_joint_drift

/-!
# One-sided averaging for the uncapped section

Positivity permits restriction of the row integral to the joint test,
so the missing set costs only its probability times the scalar center.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral
open PilotWidth (inverseWidth cutoffTime probeDeviation)
open private Level.lower_width from roadmap.ellipsoid_clt_level_probe_estimate
variable {d m j : ℕ} {a r B : ℝ} {v : Fin m → Fin d → ℝ} {K C : SectionCone (MatE d)}
  {g : MatE d}

private theorem restricted_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hm : MeasurableSet E)
    {F H : Ω → ℝ} {b t u p : ℝ} (hp : μ.real Eᶜ ≤ p)
    (hi : Integrable F μ) (hf : ∀ x, 0 ≤ F x)
    (hh : IntegrableOn H E μ) (hu : |∫ x in E, H x ∂μ| ≤ u)
    (ht : 0 ≤ t) (ha : |b| ≤ 2) (h : ∀ x ∈ E, b + H x / 8 - t ≤ F x) :
    b - (∫ x, F x ∂μ) ≤ t + u/8 + 2*p := by
  have h1 : IntegrableOn (fun x => b + H x / 8 - t) E μ :=
    ((integrable_const _).add (hh.div_const 8)).sub (integrable_const _)
  have h2 := (setIntegral_mono_on h1 hi.integrableOn hm h).trans
    (setIntegral_le_integral hi (.of_forall hf))
  have hc : IntegrableOn (fun x => b + H x / 8) E μ :=
    (integrable_const _).add (hh.div_const 8)
  rw [integral_sub hc (integrable_const _),integral_add (integrable_const _) (hh.div_const 8),
    integral_div,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at h2
  have h3 := mul_le_mul (abs_le.mp ha).2 hp measureReal_nonneg (by norm_num)
  rw [measureReal_compl hm,probReal_univ] at h3
  linarith only [h2,h3,(abs_le.mp hu).1,mul_le_of_le_one_left ht (measureReal_le_one (μ:=μ) (s:=E))]

def rayError (a : ℝ) (K : SectionCone (MatE d)) (B : ℝ) :=
  inversionError a d (2*log d^12*inverseWidth K) B*(2*log d) +
    (3*Real.exp 32+2*profileSize a)*(inverseWidth K)^3

def driftCost (a : ℝ) :=
  16*(1002*Real.exp 2+profileSize a)+3*Real.exp 32+2*profileSize a+1

private theorem rayError_bound (h : Widths C K r) (hb : 0 ≤ B)
    (hc : driftCost a ≤ log d) (he : 2*Real.exp 2 ≤ log d) :
    rayError a K B + (log d^10/K.dimension)/8 ≤
      log d^2*B/d + log d^60*(inverseWidth K)^3 := by
  have hD := h.reg.pos
  have hL := h.reg.log0
  have hδ := h.dpos
  have hC := profileSize_pos a
  let η := inverseWidth K
  let L := log (d:ℝ)
  have hη : 0 ≤ η := sqrt_nonneg _
  have h1 : (log d^10/K.dimension)/8 ≤ L^55*η^3 := by
    apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans
    rw [← mul_one_div]
    exact mul_le_mul (pow_le_pow_right₀ h.reg.log1 (by decide))
      (Level.lower_width hδ h.reg.dim).2 (by positivity) (by positivity)
  have h2 : η^3 ≤ L^55*η^3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.reg.log1)
  have h3 : 2*Real.exp 2*L*(B/d) ≤ L^2*B/d := by
    rw [sq,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by gcongr) hD.le
  have h4 := (mul_le_mul_of_nonneg_right hc (show 0 ≤ L^55*η^3 by positivity)).trans
    (show L*(L^55*η^3) ≤ L^60*η^3 by
      rw [← mul_assoc,← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.reg.log1 (by decide)) (by positivity))
  unfold driftCost at h4
  unfold rayError inversionError
  change _ ≤ L^2*B/d+L^60*η^3
  linear_combination h1 + (3*Real.exp 32+2*profileSize a)*h2 + h3 + h4

private theorem tiny (h : Widths C K r) (hd : 1000000 ≤ d) :
    2*(6/(d:ℝ)^18) ≤ 2/(d:ℝ)^6 := by
  have hD := h.reg.pos
  field_simp
  exact (by exact_mod_cast (by omega : 6 ≤ d) : 6 ≤ (d:ℝ)).trans
    (le_self_pow₀ h.reg.dim (by decide))

theorem rough_mean (h : Widths C K r) (hd : 1000000 ≤ d) {E : Set (MatE d)}
    (hE : MeasurableSet E) (he : (stdGaussian (MatE d)).real Eᶜ ≤ 6/(d:ℝ)^18)
    (hx : ∀ g ∈ E, |pairedMean a K (cutoffTime K) g - 1/2| ≤ log d^40*(inverseWidth K)^2) :
    (∫ g, increment a K g ∂standardPointLaw d) ≤
      2*log d^60*d/K.dimension+4/(d:ℝ)^6 := by
  have ht := PilotWidth.Shift.cutoff_nonneg K
  have hD := h.reg.pos
  have hL := h.reg.log0
  have hδ := h.dpos
  have h1 := restricted_mean hE he (pairedMean_int a K ht) (pairedMean_nonneg a K _)
    (H:=fun _ => 0) (integrable_const _) (u:=0) (by simp)
    (t:=log d^40*(inverseWidth K)^2) (by positivity) (b:=1/2) (by norm_num)
    (fun g hg => by linarith only [(abs_le.mp (hx g hg)).1])
  have h2 : log d^40*(inverseWidth K)^2 ≤ log d^60*d/K.dimension := by
    rw [inverseWidth,sq_sqrt (by positivity),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.reg.log1 (by decide)) hD.le) hδ.le
  have h3 := tiny h hd
  have h4 := increment_le a K
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

theorem refined_mean (h : Widths C K r) (hd : 1000000 ≤ d) (hb : 0 ≤ B)
    (hc : driftCost a ≤ log d) (hexp : 2*Real.exp 2 ≤ log d) (hda : |drift a| ≤ d)
    (hs : ∀ x ∈ K, (toMat x).PosSemidef) {E : Set (MatE d)}
    (hE : MeasurableSet E) (he : (stdGaussian (MatE d)).real Eᶜ ≤ 6/(d:ℝ)^18)
    (hh : ∀ g ∈ E, Sample K g)
    (hx : ∀ g ∈ E, ‖(pairedMean a K (cutoffTime K) g:ℂ) -
      (1/2 + (probeDeviation K g:ℂ)/8 + drift a/d)‖ ≤ rayError a K B) :
    (∫ g, increment a K g ∂standardPointLaw d) ≤
      -2*drift a/d+4*(log d^2*B/d+log d^60*(inverseWidth K)^3)+4/(d:ℝ)^6 := by
  have ht := PilotWidth.Shift.cutoff_nonneg K
  have hD := h.reg.pos
  have hL := h.reg.log0
  have hδ := h.dpos
  have hC := profileSize_pos a
  have h1 : |1/2+drift a/d| ≤ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_div (drift a),abs_of_pos hD,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [(div_le_one hD).mpr hda]
  obtain ⟨hi,hu⟩ := deviation_mean h hd hs hE he hh
  have h2 := restricted_mean hE he (pairedMean_int a K ht) (pairedMean_nonneg a K _)
    hi hu (t:=rayError a K B) (by unfold rayError inversionError inverseWidth;positivity) h1
    (fun g hg => by
      have hy : |pairedMean a K (cutoffTime K) g - (1/2+probeDeviation K g/8+drift a/d)| ≤
          rayError a K B := by
        rw [← Real.norm_eq_abs,← Complex.norm_real]
        push_cast
        exact hx g hg
      linarith only [(abs_le.mp hy).1])
  have h3 := tiny h hd
  have h4 := increment_le a K
  have h5 := rayError_bound h hb hc hexp
  have h6 : 0 ≤ log d^2*B/d+log d^60*(inverseWidth K)^3 := by unfold inverseWidth;positivity
  simp only [div_eq_mul_inv] at h2 h3 h4 h5 h6 ⊢
  linarith only [h2,h3,h4,h5,h6]

end EllipsoidFitting.CriticalCLT.Level.Free
