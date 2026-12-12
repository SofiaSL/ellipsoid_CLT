import roadmap.ellipsoid_clt_score_smooth

/-!
# Gaussian interpolation modulo a divergence-free field

For a Lipschitz observable, the expected change along a circular
interpolation only costs the part of its velocity that remains after
subtracting the derivative along a Gaussian divergence-free field.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Real
open scoped RealInnerProductSpace Topology NNReal
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open GaussianPath

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X Y : E → F} {φ : F → ℝ} {L : ℝ≥0}

/-- Weak divergence-free condition, including integrability. -/
def Preserving (V : E → E) : Prop :=
  ∀ {f : E → ℝ} {D : E → E} {n : ℕ} {C : ℝ}, Test f D n C →
    Integrable (fun x => ⟪D x,V x⟫) (stdGaussian E) ∧
    (∫ x, ⟪D x,V x⟫ ∂stdGaussian E) = 0

theorem preserving_fields {ι : Type*} [Fintype ι]
    (A : ι → E →L[ℝ] E) (b : ι → E) (c : ℝ)
    (hA : ∀ i x y, ⟪A i x,y⟫ = ⟪x,A i y⟫) (hb : ∀ i, A i (b i) = 0) :
    Preserving (fun x => c • ∑ i, field (A i) (b i) x) := by
  intro f D n C hf
  have hi (i) := hf.contract (field_growth (A i) (b i))
  simp only [real_inner_smul_right,inner_sum]
  refine ⟨(integrable_finsetSum _ fun i _ => hi i).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ fun i _ => hi i]
  simp [fun i => hf.cancel (hA i) (hb i)]

def mix (X Y : E → F) (t : ℝ) (x : E) := pos t (X x,Y x)
def speed (X Y : E → F) (t : ℝ) (x : E) := vel t (X x,Y x)
def mean (X Y : E → F) (φ : F → ℝ) (t : ℝ) := ∫ x, φ (mix X Y t x) ∂stdGaussian E
def slope (X Y : E → F) (φ : F → ℝ) (t : ℝ) (x : E) :=
  fderiv ℝ φ (mix X Y t x) (speed X Y t x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mix_growth (hX : HasTemperateGrowth X) (hY : HasTemperateGrowth Y) (t : ℝ) :
    HasTemperateGrowth (mix X Y t) :=
  ((HasTemperateGrowth.const (cos t)).smul hX).add ((HasTemperateGrowth.const (sin t)).smul hY)

theorem derivative (hX : HasTemperateGrowth X) (hY : HasTemperateGrowth Y)
    (hφ : LipschitzWith L φ) (hc : ContDiff ℝ 1 φ) (t : ℝ) :
    Integrable (slope X Y φ t) (stdGaussian E) ∧
    HasDerivAt (mean X Y φ) (∫ x, slope X Y φ t x ∂stdGaussian E) t := by
  have hd := hc.continuous_fderiv (by simp)
  have hx := hX.1.continuous
  have hy := hY.1.continuous
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s x => φ (mix X Y s x)) (F':=slope X Y φ) (s:=Set.univ)
    univ_mem (.of_forall fun s => (lip_int hφ (mix_growth hX hY s)).aestronglyMeasurable)
    (lip_int hφ (mix_growth hX hY t)) (by unfold slope mix speed pos vel; fun_prop)
    (.of_forall fun x s _ => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (norm_fderiv_le_of_lipschitz ℝ hφ) ?_ (norm_nonneg _) L.coe_nonneg)
      unfold speed vel
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,norm_neg,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
      · rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _))
    (((integrable_growth hX).norm.add (integrable_growth hY).norm).const_mul (L:ℝ))
    (.of_forall fun x s _ => (hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (pos_deriv s (X x,Y x)))

variable {V : E → E} {B : ℝ}

def residual (X Y : E → F) (V : E → E) (t : ℝ) (x : E) :=
  speed X Y t x - fderiv ℝ (mix X Y t) x (V x)

def Cost (X Y : E → F) (V : E → E) (B : ℝ) : Prop :=
  ∀ t, ∃ R : E → ℝ, Integrable R (stdGaussian E) ∧
    (∀ x, ‖residual X Y V t x‖ ≤ R x) ∧ (∫ x, R x ∂stdGaussian E) ≤ B

theorem slope_bound (hX : HasTemperateGrowth X) (hY : HasTemperateGrowth Y)
    (hv : Preserving V) (hB : Cost X Y V B) (hφ : LipschitzWith L φ)
    (hc : ContDiff ℝ 1 φ) (t : ℝ) :
    ‖∫ x, slope X Y φ t x ∂stdGaussian E‖ ≤ L*B := by
  obtain ⟨R,hi,hr,he⟩ := hB t
  obtain ⟨n,C,h⟩ := compose_test hφ hc (mix_growth hX hY t)
  obtain ⟨hj,hz⟩ := hv h
  rw [← sub_zero (∫ x, slope X Y φ t x ∂stdGaussian E),← hz,
    ← integral_sub (derivative hX hY hφ hc t).1 hj]
  refine (norm_integral_le_of_norm_le (hi.const_mul (L:ℝ))
    (.of_forall fun x => ?_)).trans ?_
  · rw [InnerProductSpace.toDual_symm_apply,ContinuousLinearMap.comp_apply,slope,← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hφ) (hr x) (norm_nonneg _) L.coe_nonneg)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he L.coe_nonneg

theorem smooth_compare (hX : HasTemperateGrowth X) (hY : HasTemperateGrowth Y)
    (hv : Preserving V) (hB : Cost X Y V B) (hφ : LipschitzWith L φ)
    (hc : ContDiff ℝ 1 φ) :
    (∫ x, φ (Y x) ∂stdGaussian E) ≤ (∫ x, φ (X x) ∂stdGaussian E) + 2*L*B := by
  have hp : 0 < π/2 := by positivity
  have hu := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := π/2) (f := mean X Y φ)
    (fun t _ => (derivative hX hY hφ hc t).2.hasDerivWithinAt)
    (fun t _ => slope_bound hX hY hv hB hφ hc t) (π/2) ⟨hp.le,le_rfl⟩
  simp only [mean,mix,pos,cos_zero,sin_zero,sin_pi_div_two,cos_pi_div_two,
    zero_smul,one_smul,zero_add,add_zero,Real.norm_eq_abs,sub_zero] at hu
  have hb := (norm_nonneg _).trans (slope_bound hX hY hv hB hφ hc 0)
  linarith only [(le_abs_self _).trans hu,mul_le_mul_of_nonneg_left
    (show π/2 ≤ 2 by linarith only [pi_le_four]) hb]

variable [FiniteDimensional ℝ F]

theorem compare (hX : HasTemperateGrowth X) (hY : HasTemperateGrowth Y)
    (hv : Preserving V) (hB : Cost X Y V B) (hφ : LipschitzWith L φ) :
    (∫ x, φ (Y x) ∂stdGaussian E) ≤ (∫ x, φ (X x) ∂stdGaussian E) + 2*L*B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε/(2*L+1)
  obtain ⟨ψ,hc,hψ,h⟩ := smooth hφ (show 0 < δ by unfold δ; positivity)
  have gap (Z : E → F) (hz : HasTemperateGrowth Z) :
      |(∫ x, ψ (Z x) ∂stdGaussian E) - ∫ x, φ (Z x) ∂stdGaussian E| ≤ L*δ := by
    rw [← integral_sub (lip_int hψ hz) (lip_int hφ hz),← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (integrable_const ((L:ℝ)*δ))
      (.of_forall fun x => by rw [← dist_eq_norm]; exact h (Z x))).trans_eq
      (by simp)
  have he : (2*L+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  have hp : 0 < δ := by unfold δ; positivity
  linarith only [(abs_le.mp (gap X hX)).2,(abs_le.mp (gap Y hY)).1,hp,he,
    smooth_compare hX hY hv hB hψ hc]

end EllipsoidFitting.CriticalCLT.Offset.Score
