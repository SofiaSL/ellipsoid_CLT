import roadmap.ellipsoid_clt_score_path
import roadmap.ellipsoid_clt_support_heavy
import roadmap.ellipsoid_clt_offset_rank_one

/-!
# Joint Gaussian coordinates for the reserved rows and independent weights
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Real Matrix WithLp Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral

abbrev Idx (d m : ℕ) := Fin m ⊕ (Fin m × Fin d)
abbrev H (d m : ℕ) := V (Idx d m)

variable {d m : ℕ} (S : MatE d)
def w (x : H d m) (i : Fin m) := x (.inl i)
def g (x : H d m) (i : Fin m) (k : Fin d) := x (.inr (i,k))
def pair (x : H d m) := (w x,g x)
abbrev joint (d m : ℕ) := (stdGaussianPi m).prod (pilotLawMeasure d m)

theorem pair_law (d m : ℕ) : MeasurePreserving pair (stdGaussian (H d m)) (joint d m) := by
  have h : MeasurePreserving (MeasurableEquiv.toLp 2 (Idx d m → ℝ))
      (stdGaussianOn (Idx d m)) (stdGaussian (H d m)) :=
    ⟨(MeasurableEquiv.toLp _ _).measurable,map_pi_eq_stdGaussian⟩
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin d) ℝ)
      (stdGaussianOn (Fin m × Fin d)) (Measure.pi fun _ : Fin m => stdGaussianOn (Fin d)) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable, by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin d) => gaussianReal 0 1)⟩
  exact ((MeasurePreserving.id (stdGaussianPi m)).prod hc).comp
    ((measurePreserving_sumPiEquivProdPi (fun _ : Idx d m => gaussianReal 0 1)).comp (h.symm _))

theorem g_law (i : Fin m) :
    MeasurePreserving (fun x : H d m => g x i) (stdGaussian (H d m)) (stdGaussianPi d) :=
  (measurePreserving_eval (fun _ : Fin m => stdGaussianPi d) i).comp
    (measurePreserving_snd.comp (pair_law d m))

def b (d : ℕ) (i : Fin m) : H d m := toLp 2 (Sum.elim (Pi.single i 1) (fun _ => 0))

def A (i : Fin m) : H d m →L[ℝ] H d m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => toLp 2 (Sum.elim (fun _ => 0) fun p =>
        if p.1 = i then (toMat S *ᵥ g x i) p.2 else 0)
      map_add' := by
        intro x y
        have h : g (x+y) i = g x i + g y i := rfl
        ext (k|⟨j,k⟩) <;> simp [h,Matrix.mulVec_add,ite_add_ite]
      map_smul' := by
        intro a x
        have h : g (a • x) i = a • g x i := rfl
        ext (k|⟨j,k⟩) <;> simp [h,Matrix.mulVec_smul,mul_ite] }

theorem A_apply (i : Fin m) (x : H d m) :
    A S i x = toLp 2 (Sum.elim (fun _ => 0) fun p =>
      if p.1 = i then (toMat S *ᵥ g x i) p.2 else 0) := rfl

theorem A_inner (i : Fin m) (x y : H d m) :
    ⟪A S i x,y⟫ = g y i ⬝ᵥ (toMat S *ᵥ g x i) := by
  rw [A_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp [g,dotProduct,mul_ite]

theorem b_inner (i : Fin m) (x : H d m) : ⟪b d i,x⟫ = w x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_sum_type]
  simp [b,w,Pi.single_apply,mul_ite]

theorem A_symm (hs : (toMat S).IsHermitian) (i : Fin m) (x y : H d m) :
    ⟪A S i x,y⟫ = ⟪x,A S i y⟫ := by
  have ht : (toMat S)ᵀ = toMat S := by rw [← conjTranspose_eq_transpose_of_trivial,hs.eq]
  rw [real_inner_comm (A S i y),A_inner,A_inner,dotProduct_mulVec,← mulVec_transpose,ht,
    dotProduct_comm]

theorem A_b (i : Fin m) : A S i (b d i) = 0 := by
  rw [A_apply,show g (b d i) i = 0 by rfl,mulVec_zero]
  ext (k|⟨j,k⟩) <;> simp

theorem A_mean (hs : (toMat S).IsHermitian) (i : Fin m) :
    quadMean (A S i) = (toMat S).trace := by
  let f (v : Point d) := v ⬝ᵥ (toMat S *ᵥ v)
  have hf : Continuous f := by unfold f mulVec dotProduct; fun_prop
  have h := g_law (d:=d) i
  rw [← KS216.integral_quadForm_std hs]
  unfold quadMean
  simp_rw [A_inner]
  change (∫ x, f (g x i) ∂stdGaussian (H d m)) = ∫ v, f v ∂stdGaussianPi d
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

def fieldSum (x : H d m) := (-(√2)⁻¹) • ∑ i, field (A S i) (b d i) x

theorem preserving (hs : (toMat S).IsHermitian) : Preserving (fieldSum (m:=m) S) :=
  preserving_fields (A S) (b d) _ (A_symm S hs) (A_b S)

theorem w_field (hs : (toMat S).IsHermitian) (x : H d m) (i : Fin m) :
    w (fieldSum S x) i = testRow S 1 (g x i) := by
  simp only [← b_inner,fieldSum,real_inner_smul_right,inner_sum,field,inner_sub_right,
    A_mean S hs]
  simp only [real_inner_comm (A S _ _),A_inner,b_inner,
    show ∀ j, g (b d i) j = 0 from fun _ => rfl,zero_dotProduct]
  simp [w,b,Pi.single_apply,mul_ite,testRow]
  ring

theorem g_field (x : H d m) (i : Fin m) :
    g (fieldSum S x) i = (-(√2)⁻¹*w x i) • (toMat S *ᵥ g x i) := by
  funext k
  simp only [fieldSum,field,b_inner]
  unfold g
  simp [A_apply,b,mul_ite]
  ring_nf; rfl

end EllipsoidFitting.CriticalCLT.Offset.Score
