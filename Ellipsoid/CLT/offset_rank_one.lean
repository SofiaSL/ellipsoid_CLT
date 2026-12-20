import Ellipsoid.CLT.offset_rows
import Ellipsoid.CLT.offset_smooth_jets
import Ellipsoid.CLT.offset_splitting
import Ellipsoid.Library.tighter.ks_prop_2_16_inputs

/-! # The simultaneous comparison for Gaussian quadratic measurements -/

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

private theorem pull_rows {m : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ρ : Measure Y} [IsProbabilityMeasure ρ] {f : X → Y}
    {T : (Fin m → Y) → ℝ} (hp : MeasurePreserving f ν ρ) (ht : Measurable T) :
    (∫ x, T (fun r => f (x r)) ∂iid ν m) = ∫ y, T y ∂iid ρ m :=
  integral_pull (measurePreserving_pi _ _ (f:=fun _ => f) (fun _ => hp)) ht

/-- A common comparison for the shifted escape loss and the separator game.
The cost depends on the sum of the row weights times the squared row lengths. -/
theorem compare [Fintype S] {m : ℕ} (h : ∀ B ∈ S, (toMat B).IsHermitian)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ B ∈ S, ‖toMat B‖ ≤ a)
    {F : (Fin m → S → ℝ) → ℝ} {w : (Fin m → S → ℝ) → Fin m → ℝ} {C : ℝ}
    (H : RowTest F w C) {M : (Fin m → Lift.H d) → ℝ}
    (hM : Integrable M (iid (stdGaussian (Lift.H d)) m))
    (hcost : ∀ x b, (∑ r, w b r * chiSq d (g (x r))) ≤ M x) :
    |(∫ Γ, F (fun r (B : S) => ⟪Γ r,B.val⟫) ∂iid (stdGaussian (MatE d)) m) -
      (∫ v, F (fun r (B : S) => ⟪feature (v r),B.val⟫) ∂iid (stdGaussianPi d) m)| ≤
        4 * a^3 * ∫ x, M x ∂iid (stdGaussian (Lift.H d)) m := by
  have hu := H.compare (ensemble h) ((chi_imp d).const_mul (a^3))
    (fun _ => by unfold chiSq; positivity) (triple_bound h ha hc) (hM.const_mul (a^3))
    (by
      intro x b
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcost x b) (by positivity : 0 ≤ a^3))
      rw [Finset.mul_sum]
      exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _))
  have hm : Measurable (fun Γ : Fin m → MatE d => F (fun r (B : S) => ⟪Γ r,B.val⟫)) :=
    H.smooth.continuous.measurable.comp
      (show Measurable (fun (Γ : Fin m → MatE d) r (B : S) => ⟪Γ r,B.val⟫) by fun_prop)
  have hv : Measurable (fun (x : Fin m → Point d) r => feature (x r)) :=
    Measurable.of_eval (fun r => (measurable_feature d).comp (measurable_pi_apply r))
  rw [← pull_rows (G_preserving d) hm,← pull_rows (g_preserving d)
    (T:=fun v => F (fun r (B : S) => ⟪feature (v r),B.val⟫)) (hm.comp hv)]
  simp_rw [L_eq,Q_eq] at hu
  rw [integral_const_mul,← mul_assoc] at hu
  exact hu

end Lift

private def lossArray {I : Type} [Fintype I] {m : ℕ} (β : ℝ) (z : Fin m → ℝ)
    (b : Fin m → I → ℝ) := smooth β fun i => ∑ r, loss (b r i + z r)

/-- Each partial row of the escape objective is a scalar soft minimum.
The other rows contribute only deterministic competing costs. -/
private theorem loss_rows {I : Type} [Fintype I] [Nonempty I] {m : ℕ}
    {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (z : Fin m → ℝ)
    (h : ∀ (u : I → ℝ) (r : ℝ), ∃ D : Derivatives I C,
      ∀ x, D.F x = smooth β fun i => u i + loss (x i+r)) :
    RowTest (lossArray (I:=I) β z) (fun _ _ => C) C := by
  refine ⟨?_,?_,fun _ => continuous_const,fun _ _ => (Real.norm_of_nonneg hC).le,?_⟩
  · apply (smooth_contDiff β).comp (f:=fun b : Fin m → I → ℝ => fun i => ∑ r, loss (b r i + z r))
    unfold loss
    fun_prop
  · refine ⟨m + log (Fintype.card I) / β,fun b => ?_⟩
    refine le_trans (smooth_abs hβ (M:=(m:ℝ)) ?_) (le_add_of_nonneg_left (by positivity))
    intro i
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => loss_nonneg _)]
    exact (Finset.sum_le_sum (fun r _ => show loss (b r i + z r) ≤ 1 from
      sub_le_self _ (exp_pos _).le)).trans_eq (by simp)
  · intro b r
    let u (i : I) := ∑ k ∈ Finset.univ.erase r, loss (b k i + z k)
    obtain ⟨D,hD⟩ := h u (z r)
    refine ⟨D,?_,D.bound3⟩
    intro x
    rw [hD,lossArray]
    refine congrArg (smooth β) ?_
    funext i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),Function.update_self]
    exact congrArg (fun y => y + loss (x i + z r)) (Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])

private lemma row_energy (m d : ℕ) (C : ℝ) :
    ∃ M : (Fin m → Lift.H d) → ℝ, Integrable M (iid (stdGaussian (Lift.H d)) m) ∧
      (∀ x, (∑ r, C * chiSq d (Lift.g (x r))) ≤ M x) ∧
      (∫ x, M x ∂iid (stdGaussian (Lift.H d)) m) = m*(C*d) := by
  let μ := iid (stdGaussian (Lift.H d)) m
  let cost (r : Fin m) (x : Fin m → Lift.H d) := C * chiSq d (Lift.g (x r))
  have hi (r : Fin m) : Integrable (cost r) μ :=
    (measurePreserving_eval (fun _ : Fin m => stdGaussian (Lift.H d)) r).integrable_comp_of_integrable
      ((Lift.chi_imp d).const_mul C)
  have he (r : Fin m) : (∫ x, cost r x ∂μ) = C*d := by
    have hp : MeasurePreserving (fun x => Lift.g (x r)) μ (stdGaussianPi d) :=
      (Lift.g_preserving d).comp
      (measurePreserving_eval (fun _ : Fin m => stdGaussian (Lift.H d)) r)
    unfold cost
    rw [integral_const_mul,Lift.integral_pull hp (h:=chiSq d) (by unfold chiSq; fun_prop),
      integral_chiSq]
  refine ⟨_,integrable_finsetSum _ (fun r _ => hi r),fun _ => le_rfl,?_⟩
  rw [integral_finsetSum _ (fun r _ => hi r)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Simultaneous replacement of all Gaussian measurements by rank-one rows.
The estimate is uniform in the deterministic shift vector.
Paper: Proposition 3.5 (related estimate). -/
theorem quadratic_rows :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℕ} (S : Set (MatE d)) [Fintype S],
      S.Nonempty → ∀ (a β : ℝ), 0 ≤ a → 0 < β →
      (∀ B ∈ S, (toMat B).IsHermitian ∧ ‖toMat B‖ ≤ a) →
      RowComparison S β (K*(1+β^2)*d*a^3) (stdGaussianPi d) feature := by
  obtain ⟨K,hK,h⟩ := smooth_jets
  refine ⟨4*K,by positivity,?_⟩
  intro d S _ hS a β ha hβ hc m z
  have := hS.to_subtype
  let C := K*(1+β^2)
  have H := loss_rows (I:=S) hβ (by unfold C; positivity : 0 ≤ C) z (fun u r => h u β r hβ)
  obtain ⟨M,hM,hcost,hmean⟩ := row_energy m d C
  have hu := Lift.compare (S:=S) (fun B hB => (hc B hB).1) ha (fun B hB => (hc B hB).2) H
    hM (fun x _ => hcost x)
  rw [hmean,show 4*a^3*(m*(C*d)) = (m:ℝ)*(4*K*(1+β^2)*d*a^3) by unfold C; ring] at hu
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hu)

end EllipsoidFitting.CriticalCLT.Offset
