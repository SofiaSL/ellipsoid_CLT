import roadmap.ellipsoid_clt_offset_interpolation
import roadmap.ellipsoid_clt_offset_splitting
import roadmap.ellipsoid_clt_offset_smooth_jets
import tighter.ks_prop_2_16_inputs

/-!
# The one-row comparison for Gaussian quadratic measurements

Embed a standard Gaussian vector and an independent standard matrix in
a common Euclidean space. The operator norm cap bounds all triple
contractions by the cubed cap times the squared length of the vector.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

variable {d : ℕ}

namespace Lift

abbrev Idx (d : ℕ) := Fin d ⊕ Index d
abbrev H (d : ℕ) := V (Idx d)
def g (x : H d) (i : Fin d) := x (.inl i)
def G (x : H d) : MatE d := toLp 2 fun i => x (.inr i)
def b (B : MatE d) : H d := toLp 2 (Sum.elim (fun _ => 0) (fun i => B i))

def A (T : Mat d) : H d →L[ℝ] H d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => toLp 2 (Sum.elim (T *ᵥ g x) (fun _ => 0))
      map_add' := by
        intro x y
        have h : g (x+y) = g x + g y := rfl
        ext (i|i) <;> simp [h,Matrix.mulVec_add]
      map_smul' := by
        intro a x
        have h : g (a • x) = a • g x := rfl
        ext (i|i) <;> simp [h,Matrix.mulVec_smul] }

theorem A_apply (T : Mat d) (x : H d) :
    A T x = toLp 2 (Sum.elim (T *ᵥ g x) (fun _ => 0)) := rfl

theorem g_A (T : Mat d) (x : H d) : g (A T x) = T *ᵥ g x := rfl
theorem G_b (B : MatE d) : G (b B) = B := rfl

theorem A_comp (T U : Mat d) : (A T).comp (A U) = A (T*U) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,A_apply,g_A,mulVec_mulVec,A_apply]

theorem A_b (T : Mat d) (B : MatE d) : A T (b B) = 0 := by
  rw [A_apply,show g (b B) = 0 by rfl,mulVec_zero]
  ext (i|i) <;> rfl

theorem A_inner (T : Mat d) (x y : H d) :
    ⟪A T x,y⟫ = g y ⬝ᵥ (T *ᵥ g x) := by
  rw [A_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_sum_type]
  simp [g,dotProduct]

theorem b_inner (B : MatE d) (x : H d) :
    ⟪b B,x⟫ = ⟪B,G x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Fintype.sum_sum_type]
  simp [b,G,dotProduct]

theorem A_symm {T : Mat d} (hT : T.IsHermitian) (x y : H d) :
    ⟪A T x,y⟫ = ⟪x,A T y⟫ := by
  have ht : Tᵀ = T := by rw [← conjTranspose_eq_transpose_of_trivial,hT.eq]
  rw [real_inner_comm (A T y),A_inner,A_inner,dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_comm]

/-! ## Gaussian marginals and covariance -/

theorem raw_preserving (d : ℕ) : MeasurePreserving (ofLp (p := 2))
    (stdGaussian (H d)) (stdGaussianOn (Idx d)) := by
  have h : MeasurePreserving (MeasurableEquiv.toLp 2 (Idx d → ℝ))
      (stdGaussianOn (Idx d)) (stdGaussian (H d)) :=
    ⟨(MeasurableEquiv.toLp _ _).measurable,map_pi_eq_stdGaussian⟩
  exact h.symm _

theorem g_preserving (d : ℕ) : MeasurePreserving g (stdGaussian (H d)) (stdGaussianPi d) :=
  measurePreserving_comp_inl.comp (raw_preserving d)

theorem G_preserving (d : ℕ) : MeasurePreserving G (stdGaussian (H d)) (stdGaussian (MatE d)) := by
  have h : MeasurePreserving (toLp 2) (stdGaussianOn (Index d)) (stdGaussian (MatE d)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  exact h.comp (measurePreserving_comp_inr.comp (raw_preserving d))

private lemma integral_pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ρ : Measure Y} {f : X → Y} {h : Y → ℝ}
    (hp : MeasurePreserving f ν ρ) (hh : Measurable h) :
    (∫ x, h (f x) ∂ν) = ∫ y, h y ∂ρ := by
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hh.aestronglyMeasurable]

theorem A_mean (T : Mat d) : quadMean (A T) = T.trace := by
  have he (x : Point d) : x ⬝ᵥ (symPart T *ᵥ x) = x ⬝ᵥ (T *ᵥ x) := by
    rw [symPart,smul_mulVec,dotProduct_smul,smul_eq_mul,add_mulVec,dotProduct_add,
      mulVec_transpose,dotProduct_comm x (x ᵥ* T),← dotProduct_mulVec]
    ring
  unfold quadMean
  simp_rw [A_inner,← he]
  rw [integral_pull (g_preserving d) (h := fun x => x ⬝ᵥ (symPart T *ᵥ x))
    (by unfold dotProduct mulVec; fun_prop), KS216.integral_quadForm_std (symPart_isHermitian _),
    trace_symPart]

theorem covariance {T U : MatE d} (hT : (toMat T).IsHermitian) :
    quadMean ((A (toMat T)).comp (A (toMat U))) = ⟪b T,b U⟫ := by
  have ht : (toMat T)ᵀ = toMat T := by rw [← conjTranspose_eq_transpose_of_trivial,hT.eq]
  rw [A_comp,A_mean,b_inner,G_b]
  have hu : ⟪T,U⟫ = frobInner (toMat T) (toMat U) := by
    rw [← ofMat_toMat T,← ofMat_toMat U,inner_ofMat,toMat_ofMat,toMat_ofMat]
  rw [hu,frobInner,ht]


/-! ## The concrete ensemble -/

variable {S : Set (MatE d)}

def ensemble (h : ∀ B ∈ S, (toMat B).IsHermitian) : Ensemble S (H d) where
  A B := A (toMat B)
  b B := b B
  symm B := A_symm (h _ B.property)
  orth _ _ := A_b _ _
  covariance _ B := covariance (h _ B.property)

theorem L_eq (h : ∀ B ∈ S, (toMat B).IsHermitian) (x : H d) :
    (ensemble h).L x = fun B : S => ⟪G x,B.val⟫ := by
  funext B
  exact (b_inner B x).trans (real_inner_comm _ _)

theorem Q_eq (h : ∀ B ∈ S, (toMat B).IsHermitian) (x : H d) :
    (ensemble h).Q x = fun B : S => ⟪feature (g x),B.val⟫ := by
  funext B
  simp only [ensemble,Ensemble.Q,A_inner,A_mean,feature_inner,rankOne_evaluation,div_eq_inv_mul]

theorem A_norm (T : Mat d) (x : H d) :
    ‖A T x‖ = ‖(toLp 2 (T *ᵥ g x) : V (Fin d))‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  simp [A_apply]

theorem norm_g (x : H d) : ‖(toLp 2 (g x) : V (Fin d))‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem A_bound {T : Mat d} {a : ℝ} (h : ‖T‖ ≤ a) (x : H d) :
    ‖A T x‖ ≤ a * ‖(toLp 2 (g x) : V (Fin d))‖ := by
  rw [A_norm]
  exact (Matrix.l2_opNorm_mulVec T (toLp 2 (g x))).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem triple_bound (h : ∀ B ∈ S, (toMat B).IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ B ∈ S, ‖toMat B‖ ≤ a) (x : H d) (i j k : S) :
    |(ensemble h).triple x i j k| ≤ a^3 * chiSq d (g x) := by
  let r := ‖(toLp 2 (g x) : V (Fin d))‖
  have hr : r^2 = chiSq d (g x) := EuclideanSpace.real_norm_sq_eq _
  have hi : ‖A (toMat i) x‖ ≤ a * r := A_bound (hc i i.property) x
  have hj : ‖A (toMat j) (A (toMat i) x)‖ ≤ a * (a * r) :=
    (A_bound (hc j j.property) _).trans
      (mul_le_mul_of_nonneg_left ((norm_g _).trans hi) ha)
  have hk : ‖A (toMat k) x‖ ≤ a * r := A_bound (hc k k.property) x
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul hk hj (norm_nonneg _) (by unfold r; positivity)).trans_eq ?_
  rw [← hr]
  ring

private lemma chi_imp (d : ℕ) : Integrable (fun x : H d => chiSq d (g x)) (stdGaussian (H d)) := by
  have h : Integrable (chiSq d) (stdGaussianPi d) := by
    have he : chiSq d = fun x => x ⬝ᵥ ((1 : Mat d) *ᵥ x) := by
      ext x
      simp [chiSq,dotProduct,sq]
    rw [he]
    exact KS216.integrable_quadForm_std _
  exact (g_preserving d).integrable_comp_of_integrable h

/-- Comparison for any bounded smooth test of finitely many scalar probes. -/
theorem compare [Fintype S] (h : ∀ B ∈ S, (toMat B).IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ B ∈ S, ‖toMat B‖ ≤ a) {F : (S → ℝ) → ℝ} {C : ℝ} (J : Jets F C) :
    (∫ x, F (fun B : S => ⟪x,B.val⟫) ∂stdGaussian (MatE d)) ≤
      (∫ x, F (fun B : S => ⟪feature x,B.val⟫) ∂stdGaussianPi d) + 4*C*(a^3*d) := by
  have hG : Measurable (fun x => F (fun B : S => ⟪x,B.val⟫)) :=
    J.cont.measurable.comp (show Measurable (fun (x : MatE d) (B : S) => ⟪x,B.val⟫) by fun_prop)
  have hg : Measurable (fun x => F (fun B : S => ⟪feature x,B.val⟫)) :=
    hG.comp (measurable_feature d)
  have hchi : Measurable (chiSq d) := by unfold chiSq; fun_prop
  have hp (x : H d) : 0 ≤ a^3 * chiSq d (g x) := by unfold chiSq; positivity
  have hu := (ensemble h).compare J ((chi_imp d).const_mul (a^3)) hp (triple_bound h ha hc)
  simp_rw [L_eq,Q_eq] at hu
  rw [integral_pull (G_preserving d) hG,integral_pull (g_preserving d) hg,
    integral_const_mul,integral_pull (g_preserving d) hchi,integral_chiSq] at hu
  exact hu

theorem differentiable_mean [Fintype S] (h : ∀ B ∈ S, (toMat B).IsHermitian)
    {F : (S → ℝ) → ℝ} {C : ℝ} (J : Derivatives F C (∃ K : ℝ, ∀ x, |F x| ≤ K*(1+‖x‖))) :
    Differentiable ℝ ((ensemble h).mean F) :=
  (ensemble h).differentiable_mean J

theorem deriv_bound [Fintype S] (h : ∀ B ∈ S, (toMat B).IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ B ∈ S, ‖toMat B‖ ≤ a) {F : (S → ℝ) → ℝ} {C : ℝ}
    (J : Derivatives F C (∃ K : ℝ, ∀ x, |F x| ≤ K*(1+‖x‖))) (t : ℝ) :
    ‖deriv ((ensemble h).mean F) t‖ ≤
      2 * ∫ x, J.mass ((ensemble h).mix t x) * (a^3 * chiSq d (g x)) ∂stdGaussian (H d) :=
  (ensemble h).deriv_bound J t ((chi_imp d).const_mul (a^3)) (triple_bound h ha hc)

end Lift

/-- The quantitative one-row replacement bound, uniform in every
deterministic cost vector and every scalar offset.
Paper: Diameter estimate, equation (3). -/
theorem quadratic_one_row :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℕ} (S : Set (MatE d)) [Fintype S],
      S.Nonempty → ∀ (a β : ℝ), 0 ≤ a → 0 < β →
      (∀ B ∈ S, (toMat B).IsHermitian ∧ ‖toMat B‖ ≤ a) →
      OneRowComparison S β (K*(1+β^2)*d*a^3) (stdGaussianPi d) feature := by
  obtain ⟨K,hK,h⟩ := smooth_jets
  refine ⟨4*K,by positivity,?_⟩
  intro d S _ hS a β ha hβ hc r w
  have := hS.to_subtype
  obtain ⟨J⟩ := h w β r hβ
  have hu := Lift.compare (S := S) (fun B hB => (hc B hB).1) ha (fun B hB => (hc B hB).2) J
  rw [show 4*K*(1+β^2)*d*a^3 = 4*(K*(1+β^2))*(a^3*d) by ring]
  exact hu

end EllipsoidFitting.CriticalCLT.Offset
