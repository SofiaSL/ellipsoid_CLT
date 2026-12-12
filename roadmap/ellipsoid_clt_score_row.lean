import roadmap.ellipsoid_clt_score_data

/-!
# Differentiating the coefficients and the rank-one measurements
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Real Matrix WithLp Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d m : ℕ} (S : MatE d)

def rank : Point d →L[ℝ] Point d →L[ℝ] MatE d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => LinearMap.toContinuousLinearMap
        { toFun := fun y => ofMat (vecMulVec x y)
          map_add' := by intro a b; ext ⟨i,j⟩; exact mul_add _ _ _
          map_smul' := by intro a b; ext ⟨i,j⟩; exact mul_left_comm _ _ _ }
      map_add' := by intro a b; ext z ⟨i,j⟩; exact add_mul _ _ _
      map_smul' := by intro a b; ext z ⟨i,j⟩; exact mul_assoc _ _ _ }

def row (x : Point d) := rank x x - ofMat (1 : Mat d)
def cross (x : Point d) := rank (toMat S *ᵥ x) x + rank x (toMat S *ᵥ x)
def test (x : Point d) := testRow S 1 x
def slopeSq (x : Point d) := (toMat S *ᵥ x) ⬝ᵥ (toMat S *ᵥ x)

def X (x : H d m) := ∑ i, (-w x i / √2) • row (g x i)
def Y (x : H d m) := ∑ i, (-test S (g x i) / √2) • row (g x i)

theorem sample_eq (z : Fin m → ℝ) (v : Cloud d m) :
    ofMat (sampleMatrix z 1 v) = ∑ i, (z i / √2) • row (v i) := by
  ext ⟨j,k⟩
  simp [sampleMatrix,ofMat,Matrix.sum_apply]
  rfl

theorem X_eq (x : H d m) : X x = ofMat (sampleMatrix (-w x) 1 (g x)) :=
  (sample_eq _ _).symm
theorem Y_eq (x : H d m) :
    Y S x = ofMat (sampleMatrix (fun i => -test S (g x i)) 1 (g x)) :=
  (sample_eq _ _).symm

def data (i : Fin m) : H d m →L[ℝ] Point d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => g x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem row_growth (i : Fin m) : HasTemperateGrowth (fun x : H d m => row (g x i)) :=
  ((rank (d:=d)).bilinear_hasTemperateGrowth (data i).hasTemperateGrowth
    (data i).hasTemperateGrowth).sub (.const _)

theorem test_eq (x : H d m) (i : Fin m) :
    test S (g x i) = (⟪A S i x,x⟫-(toMat S).trace) / √2 := by
  rw [A_inner,test,testRow,one_mul]

theorem test_growth (i : Fin m) : HasTemperateGrowth (fun x : H d m => test S (g x i)) := by
  simp_rw [test_eq,div_eq_mul_inv]
  have hq : HasTemperateGrowth (fun x => ⟪A S i x,x⟫) :=
    (innerSL ℝ).bilinear_hasTemperateGrowth (A S i).hasTemperateGrowth HasTemperateGrowth.id'
  exact (hq.sub (.const _)).mul (.const _)

theorem X_growth (d m : ℕ) : HasTemperateGrowth (X (d:=d) (m:=m)) := by
  unfold X
  simp_rw [div_eq_mul_inv,← b_inner]
  exact HasTemperateGrowth.sum fun i _ =>
    ((hasTemperateGrowth_inner_right (b d i)).neg.mul (.const _)).smul (row_growth i)

theorem Y_growth (m : ℕ) : HasTemperateGrowth (Y (m:=m) S) := by
  unfold Y
  simp_rw [div_eq_mul_inv]
  exact HasTemperateGrowth.sum fun i _ =>
    ((test_growth S i).neg.mul (.const _)).smul (row_growth i)

variable {γ : ℝ → H d m} {s : ℝ} (h : HasDerivAt γ (fieldSum S (γ s)) s)
include h

theorem w_deriv (hs : (toMat S).IsHermitian) (i : Fin m) :
    HasDerivAt (fun t => w (γ t) i) (test S (g (γ s) i)) s := by
  have h' := HasDerivAt.inner ℝ (hasDerivAt_const s (b d i)) h
  simpa only [b_inner,w_field S hs,inner_zero_left,add_zero,test] using h'

theorem test_deriv (hs : (toMat S).IsHermitian) (i : Fin m) :
    HasDerivAt (fun t => test S (g (γ t) i))
      (-(w (γ s) i)*slopeSq S (g (γ s) i)) s := by
  have h' := ((HasDerivAt.inner ℝ (clm_path (A S i) h) h).sub_const
    (toMat S).trace).div_const (√2)
  simp_rw [test_eq]
  convert h' using 1
  rw [A_symm S hs i (fieldSum _ _),real_inner_comm (A S i _),← two_mul,
    A_inner,g_field,smul_dotProduct,smul_eq_mul]
  unfold slopeSq
  field_simp
  rw [sq_sqrt (by norm_num)]

theorem row_deriv (i : Fin m) :
    HasDerivAt (fun t => row (g (γ t) i))
      ((-(√2)⁻¹*w (γ s) i) • cross S (g (γ s) i)) s := by
  have hg : HasDerivAt (fun t => g (γ t) i) (g (fieldSum S (γ s)) i) s := by
    exact (data i).hasFDerivAt.comp_hasDerivAt s h
  rw [g_field] at hg
  have h' := (((rank (d:=d)).hasFDerivAt.comp_hasDerivAt s hg).clm_apply hg).sub_const
    (ofMat (1 : Mat d))
  simpa only [Function.comp_apply,row,cross,map_smul,smul_apply,
    smul_add] using h'

end EllipsoidFitting.CriticalCLT.Offset.Score
