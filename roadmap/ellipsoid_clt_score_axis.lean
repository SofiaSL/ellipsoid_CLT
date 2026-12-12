import roadmap.ellipsoid_clt_score_residue

/-!
# Conditional Gaussian regression for the free polynomial support

Rotate two independent probes by π/4 and condition on their sum. Test
the rotated probe against a maximizing direction of the polynomial
probe. The residual contractions and the clipping error have bounded
expectation, independently of the cone.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral
variable {d : ℕ}

lemma proj_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (K : SectionCone (MatE d)) {f : Ω → MatE d} (hi : Integrable f μ) :
    Integrable (fun g => ‖K.proj (f g)‖) μ :=
  hi.norm.mono' ((K.continuous_proj.comp_aestronglyMeasurable hi.1).norm)
    (.of_forall fun g => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact K.proj_norm_le _)

def half := 1/√(2:ℝ)
def axis (d : ℕ) (i s : Bool) := Level.Free.weight d s * half^(degree i) / √2
def point (i s : Bool) (g : MatE d) := g + axis d i s • test i g

lemma point_int (hd : 2 ≤ d) (i s : Bool) : Integrable (point i s) (stdGaussian (MatE d)) := by
  have hi : Integrable (fun g : MatE d => g) (stdGaussian (MatE d)) := IsGaussian.integrable_id
  have hj : Integrable (fun g : MatE d => axis d i s • test i g) (stdGaussian (MatE d)) :=
    (unit_test_int hd i).smul (axis d i s)
  unfold point
  exact hi.fun_add hj

private def turn (p : Pair d) :=
  (half • p.1 + -half • p.2,half • p.1 + half • p.2)

lemma half_unit : half^2 + half^2 = 1 := by norm_num [half,div_pow]

private lemma turn_law (d : ℕ) : MeasurePreserving turn (law d) (law d) := by
  unfold turn
  simpa only [neg_neg] using GaussianPath.rotate_preserving (E:=MatE d)
    half (-half) (by rw [neg_sq]; exact half_unit)

private lemma turn_sum (p : Pair d) : (turn p).1 + (turn p).2 = √2 • p.1 := by
  have he : half+half = √2 := by unfold half;field_simp;norm_num
  simp only [turn,neg_smul]
  linear_combination (norm:=module) he • p.1

private def bill (K : SectionCone (MatE d)) (i s : Bool) (p : Pair d) :=
  ‖K.proj (Level.Free.probe i s 1 p)‖ + ‖test i p.2 - clipped i p.2‖

variable (K : SectionCone (MatE d)) (i s : Bool)

private lemma bill_mean (hd : 2 ≤ d) (hl : 10^20 ≤ log d) :
    Integrable (bill K i s) (law d) ∧
    (∫ p, bill K i s p ∂law d) ≤ √(Level.Free.U K i s 1) + 1 := by
  have hi : Integrable (fun p : Pair d => test i p.2) (law d) :=
    measurePreserving_snd.integrable_comp_of_integrable (unit_test_int hd i)
  have hj : Integrable (fun p : Pair d => clipped i p.2) (law d) :=
    measurePreserving_snd.integrable_comp_of_integrable ((clip_lp i 1).integrable le_rfl)
  have hx := proj_integrable K ((Level.Free.probe_lp i s 1 1 (by norm_num)).integrable le_rfl)
  have hs : Integrable (fun p => ‖K.proj (Level.Free.probe i s 1 p)‖ ^ 2) (law d) := by
    simp_rw [K.proj_norm_sq]
    exact Level.Free.energy_int _ _ _ _
  refine ⟨hx.add (hi.sub hj).norm,?_⟩
  unfold bill
  have hn : Integrable (fun p : Pair d => ‖test i p.2 - clipped i p.2‖) (law d) := (hi.sub hj).norm
  rw [integral_add hx hn]
  refine add_le_add (le_sqrt_of_sq_le ?_) (unit_clip_error hd hl i)
  have hh := (convexOn_pow 2).map_integral_le (by fun_prop) isClosed_Ici
    (.of_forall fun _ => norm_nonneg _) hx hs
  simp only [K.proj_norm_sq] at hh
  exact hh

private lemma test_le_bill (hl : 10^20 ≤ log d) (p : Pair d) {v : MatE d}
    (hv : v ∈ coneDirections K) :
    √2*⟪p.1,v⟫ + Level.Free.weight d s*⟪test i (turn p).2,v⟫ ≤ bill K i s (turn p) := by
  have hh := support_pair K (Level.Free.probe i s 1 (turn p)) hv
  rw [Level.Free.probe,Level.Free.Z,one_smul,← add_assoc,turn_sum,inner_add_left,
    real_inner_smul_left,real_inner_smul_left] at hh
  let x := test i (turn p).2 - clipped i (turn p).2
  have hw : |Level.Free.weight d s| ≤ 1 := by
    rw [Level.Free.abs_weight]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hu : Level.Free.weight d s*⟪x,v⟫ ≤ ‖x‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv.2))
  unfold x at hu
  rw [inner_sub_left] at hu
  rw [bill,Level.Free.probe,Level.Free.Z,one_smul,← add_assoc,turn_sum]
  linarith only [hu,hh]

private lemma conditional_point (hd : 2 ≤ d) (hl : 10^20 ≤ log d) (g : MatE d)
    (hi : Integrable (fun h => test i (turn (g,h)).2) (stdGaussian (MatE d)))
    (hj : Integrable (fun h => bill K i s (turn (g,h))) (stdGaussian (MatE d))) :
    √2 * ‖K.proj (point i s g)‖ ≤
      (∫ h, bill K i s (turn (g,h)) ∂stdGaussian (MatE d)) + charge g/d := by
  let v := unitProj K (point i s g)
  have hv := unit_mem K (point i s g)
  have h := integral_mono ((integrable_const (√2*⟪g,v⟫)).fun_add
    ((hi.inner_const (𝕜:=ℝ) v).const_mul (Level.Free.weight d s))) hj
    (fun h => test_le_bill K i s hl (g,h) hv)
  rw [integral_add (integrable_const _) ((hi.inner_const (𝕜:=ℝ) v).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul] at h
  have he : (∫ h, ⟪test i (turn (g,h)).2,v⟫ ∂stdGaussian (MatE d)) =
      half^(degree i)*⟪test i g,v⟫ + residual i half half g v :=
    regress (by omega) half_unit i g v (hi.inner_const v)
  rw [he] at h
  have hw : |Level.Free.weight d s| ≤ 1 := by
    rw [Level.Free.abs_weight]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hu : -(Level.Free.weight d s*residual i half half g v) ≤ charge g/d := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans
      (residual_unit (by omega) half_unit i g v hv.2)
  have hx : √2 * ‖K.proj (point i s g)‖ =
      √2*⟪g,v⟫ + (Level.Free.weight d s*half^(degree i))*⟪test i g,v⟫ := by
    rw [← support_attain]
    change √2 * ⟪point i s g,v⟫ = _
    rw [point,inner_add_left,real_inner_smul_left,axis]
    field_simp
  rw [hx]
  linarith only [h,hu]

theorem axis_estimate (hd : 2 ≤ d) (hl : 10^20 ≤ log d) :
    √2*(∫ g, ‖K.proj (point i s g)‖ ∂stdGaussian (MatE d)) ≤ √(Level.Free.U K i s 1)+4 := by
  have hr := turn_law d
  obtain ⟨hj,hb⟩ := bill_mean K i s hd hl
  have hi : Integrable (fun p : Pair d => test i p.2) (law d) :=
    measurePreserving_snd.integrable_comp_of_integrable (unit_test_int hd i)
  have hu := hr.integrable_comp_of_integrable hi
  have hv := hr.integrable_comp_of_integrable hj
  obtain ⟨hc,he⟩ := charge_cost (show 0 < d by omega)
  have hm := integral_mono_ae ((proj_integrable K (point_int hd i s)).const_mul (√2))
    (hv.integral_prod_left.fun_add (hc.div_const (d:ℝ))) (by
      filter_upwards [hu.prod_right_ae,hv.prod_right_ae] with g hg hg'
      exact conditional_point K i s hd hl g hg hg')
  rw [integral_const_mul,integral_add hv.integral_prod_left (hc.div_const _),
    ← integral_prod _ hv,integral_div,he] at hm
  have ht : (∫ p, (bill K i s ∘ turn) p ∂law d) = (∫ p, bill K i s p ∂law d) := by
    simp only [Function.comp_def]
    rw [← integral_map hr.measurable.aemeasurable (by rw [hr.map_eq]; exact hj.1),hr.map_eq]
  rw [ht,show 3*(d:ℝ)/d = 3 by field_simp [show (d:ℝ) ≠ 0 by positivity]] at hm
  linarith only [hm,hb]

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
