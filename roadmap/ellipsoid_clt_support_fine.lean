import roadmap.ellipsoid_clt_support_directions
import roadmap.ellipsoid_clt_separator_radial

/-!
# Returning from the fine grid to arbitrary weights
-/
noncomputable section
open Real Finset MeasureTheory Matrix Filter
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow BlockSampling
open private Separator.radial_max_bound from roadmap.ellipsoid_clt_separator_radial
variable {m d : ℕ}

def irregular (d m : ℕ) := {v : Fin m → Fin d → ℝ | ¬ ∀ i, radiusSq (v i) ≤ 2*(d:ℝ)}

theorem irregular_budget (hd : 1 ≤ d) (hl : 64 ≤ log d)
    (hs : 4 * log d / √d ≤ 1) (hm : m ≤ d^2) :
    (pilotLawMeasure d m).real (irregular d m) ≤ 2/(d:ℝ)^2 := by
  have hd' : (0:ℝ) < d := by positivity
  have ha : log d ≤ √d := by linarith [(div_le_one (by positivity)).mp hs]
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (Separator.radial_max_bound hd hl hs (by exact_mod_cast hm : (m:ℝ) ≤ (d:ℝ)^2))
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  refine le_trans (measureReal_mono ?_) (show (pilotLawMeasure d m).real
    {v | ¬ ∀ i, |Separator.radial (v i)| ≤ log d} ≤ 2/(d:ℝ)^2 from hb)
  intro v h h'
  refine h fun i => ?_
  have hu := (div_le_iff₀ (by positivity : 0 < √d)).mp
    ((le_abs_self (Separator.radial (v i))).trans ((h' i).trans ha))
  rw [mul_self_sqrt (by positivity)] at hu
  simp only [dotProduct,← sq] at hu
  unfold radiusSq
  linarith

private theorem fine_scalar {D M : ℝ} (hd : 4 ≤ D) (hm : M ≤ D^2) :
    M * (1/D^6 * (2*D + √D)) ≤ 1 := by
  have h0 : 0 < D := by linarith
  have hs : √D ≤ D := sqrt_le_iff.mpr ⟨h0.le,by nlinarith⟩
  apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1/D^6 * (2*D+√D))).trans
  field_simp
  have hh : D ≤ D^3 := le_self_pow₀ (by linarith) (by decide)
  nlinarith [mul_le_mul_of_nonneg_right hh h0.le]

theorem fine_sample (hd : 4 ≤ d) (hm : m ≤ d^2) {w : Fin m → ℝ}
    (hw : ∀ i, |w i| ≤ fine d) {v : Fin m → Fin d → ℝ} (hv : v ∉ irregular d m) :
    ‖ofMat (sampleMatrix w (1-4/(d:ℝ)) v)‖ ≤ 1 := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 ≤ 1-4/(d:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd')
  have hu : ‖ofMat ((1-4/(d:ℝ)) • (1 : Mat d))‖ ≤ √d := by
    rw [norm_scalar,abs_of_nonneg hc,identity_norm]
    exact mul_le_of_le_one_left (sqrt_nonneg _) (sub_le_self _ (by positivity))
  apply (sample_norm w _ v).trans
  have hz : ∀ i, radiusSq (v i) ≤ 2*(d:ℝ) := not_not.mp hv
  apply le_trans _ (fine_scalar hd' (by exact_mod_cast hm : (m:ℝ) ≤ (d:ℝ)^2))
  conv_rhs => rw [← Fintype.card_fin m,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul ((div_le_self (abs_nonneg _) (one_le_sqrt.mpr (by norm_num))).trans (hw i))
    (add_le_add (hz i) hu) (add_nonneg (by unfold radiusSq; positivity) (norm_nonneg _))
    (by positivity)

theorem support_fine (hd : 4 ≤ d) (hm : m ≤ d^2) {T : Set (MatE d)}
    (hT : ∀ x ∈ T, ‖x‖ ≤ 1) (hz : 0 ∈ T) {v : Fin m → Fin d → ℝ}
    (hv : v ∉ irregular d m) {x y : Fin m → ℝ} (he : ∀ i, |x i - y i| ≤ fine d) :
    support T (sampleMatrix x (1-4/(d:ℝ)) v) ≤
      support T (sampleMatrix y (1-4/(d:ℝ)) v) + 1 := by
  let c := 1-4/(d:ℝ)
  have h := (supOnE_lipschitz hT ⟨0,hz⟩).dist_le_mul
    (ofMat (sampleMatrix x c v)) (ofMat (sampleMatrix y c v))
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul] at h
  have hs : sampleMatrix (x-y) c v = sampleMatrix x c v - sampleMatrix y c v := by
    simpa [sub_eq_add_neg] using sample_linear x y c 1 (-1) v
  have ha := fine_sample hd hm (w := x-y) he hv
  rw [show 1-4/(d:ℝ) = c from rfl,hs] at ha
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans ha))

end EllipsoidFitting.CriticalCLT.Spectral
