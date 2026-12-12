import Mathlib
import Ellipsoid.Library.tighter.gaussian_matrix_concentration

/-! # The corrected FIT_G width bound (proved, except for the operator-norm tail) -/

open MeasureTheory ProbabilityTheory Matrix WithLp Real
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-- `supOnE T g = sup_{v ∈ T} ⟨g, v⟫`. -/
noncomputable def supOnE (T : Set (MatE d)) (g : MatE d) : ℝ := sSup ((fun v => ⟪g, v⟫) '' T)

section supOnE
variable {T : Set (MatE d)} (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hne : T.Nonempty)
include hT

theorem supOnE_bdd (g : MatE d) : BddAbove ((fun v => ⟪g, v⟫) '' T) :=
  ⟨‖g‖, by
    rintro _ ⟨v, hv, rfl⟩
    exact (real_inner_le_norm g v).trans (mul_le_of_le_one_right (norm_nonneg g) (hT v hv))⟩

theorem le_supOnE (g : MatE d) {v : MatE d} (hv : v ∈ T) : ⟪g, v⟫ ≤ supOnE T g :=
  le_csSup (supOnE_bdd hT g) ⟨v, hv, rfl⟩

include hne

theorem neg_norm_le_supOnE (g : MatE d) : -‖g‖ ≤ supOnE T g := by
  obtain ⟨v, hv⟩ := hne
  have h1 := le_supOnE hT g hv
  have h2 := abs_real_inner_le_norm g v
  have h3 : ‖g‖ * ‖v‖ ≤ ‖g‖ := mul_le_of_le_one_right (norm_nonneg g) (hT v hv)
  have := neg_abs_le ⟪g, v⟫
  linarith

theorem supOnE_lipschitz : LipschitzWith 1 (supOnE T) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  obtain ⟨v0, hv0⟩ := hne
  refine csSup_le ⟨_, v0, hv0, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have h1 := le_supOnE hT y hv
  have h2 : ⟪x - y, v⟫ ≤ ‖x - y‖ :=
    (real_inner_le_norm _ v).trans (mul_le_of_le_one_right (norm_nonneg _) (hT v hv))
  have : ⟪x, v⟫ = ⟪y, v⟫ + ⟪x - y, v⟫ := by rw [inner_sub_left]; ring
  show ⟪x, v⟫ ≤ _
  rw [this, dist_eq_norm]; linarith

end supOnE

theorem ofMat_symPart_sub (g g' : MatE d) :
    ofMat (symPart (toMat (g - g'))) = ofMat (symPart (toMat g)) - ofMat (symPart (toMat g')) := by
  ext p; simp [ofMat, symPart, toMat]; ring

theorem norm_ofMat_one : ‖ofMat (1 : Mat d)‖ = Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_ofMat]
  congr 1
  rw [frobInner, transpose_one, Matrix.mul_one, trace_one, Fintype.card_fin]

theorem trace_symPart (A : Mat d) : (symPart A).trace = A.trace := by
  simp only [symPart, trace_smul, trace_add, trace_transpose, smul_eq_mul]; ring

/-- `coneSup g = ‖S₊‖_F` with Mathlib's spectral data of `S`. -/
theorem coneSup_eq_posPart (g : MatE d) :
    coneSup g = Real.sqrt (frobInner (posPart (symPart_isHermitian (toMat g)))
      (posPart (symPart_isHermitian (toMat g)))) := by
  set S := symPart (toMat g)
  have hS := symPart_isHermitian (toMat g)
  set lam := hS.eigenvalues
  set φ : Fin d → ℝ := fun i => max (lam i) 0
  set ψ : Fin d → ℝ := fun i => max (-lam i) 0
  have hφψ : ∀ i, φ i * ψ i = 0 := by
    intro i; rcases le_total (lam i) 0 with h | h
    · simp [φ, max_eq_right h]
    · simp [ψ, max_eq_right (neg_nonpos.mpr h)]
  have hdiff : (fun i => φ i - ψ i) = lam := by
    funext i; rcases le_total (lam i) 0 with h | h
    · simp [φ, ψ, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [φ, ψ, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  have hSeq : S = specMat hS φ - specMat hS ψ := by
    rw [← specMat_sub, hdiff]; exact eq_specMat_eigenvalues hS
  have h1 : coneSup g = Real.sqrt (∑ i, φ i ^ 2) :=
    coneSup_eq_of_spec g hS φ ψ (fun i => le_max_right _ _) (fun i => le_max_right _ _) hφψ
      fun v hv => by
        conv_lhs => rw [← ofMat_toMat v]
        have hSeq' : symPart (toMat g) = specMat hS φ - specMat hS ψ := hSeq
        have h3 : frobInner (symPart (toMat g)) (toMat v) =
            frobInner (specMat hS φ - specMat hS ψ) (toMat v) :=
          congrArg (fun X => frobInner X (toMat v)) hSeq'
        rw [inner_ofMat, ← frobInner_symPart _ hv, h3, frobInner_sub_left]
  rw [h1, posPart, frobInner_specMat]
  simp only [sq]; rfl

theorem integrable_norm_sq_matE : Integrable (fun g : MatE d => ‖g‖ ^ 2) (stdGaussian (MatE d)) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (MatE d))).integrable_norm_pow (by norm_num)

theorem integral_norm_sq_matE :
    ∫ g : MatE d, ‖g‖ ^ 2 ∂(stdGaussian (MatE d)) = (d : ℝ) ^ 2 := by
  have e : ∀ g : MatE d, ‖g‖ ^ 2 = ∑ p, g p * g p := by
    intro g; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [sq]
  simp_rw [e]
  rw [integral_finsetSum _ fun p _ => integrable_coord_mul p p]
  simp [integral_coord_mul, Fintype.card_prod, sq]

theorem mean_coneSup_ge (hd : 10 ≤ d) :
    (d : ℝ) / 2 - 1 / 2 ≤ ∫ g, coneSup g ∂(stdGaussian (MatE d)) := by
  have h := sq_mean_ge_matE (coneSup_lipschitz (d := d))
  rw [integral_coneSup_sq] at h
  have hm0 : 0 ≤ ∫ g, coneSup g ∂(stdGaussian (MatE d)) :=
    integral_nonneg coneSup_nonneg
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  unfold muD at h
  nlinarith [sq_nonneg (∫ g, coneSup g ∂(stdGaussian (MatE d)) - ((d : ℝ) / 2 - 1 / 2))]

theorem pi_sq_lt_ten : π ^ 2 < 10 := by
  have := pi_lt_d2; nlinarith [pi_pos]

/-- The operator-norm condition `|xᵀ S x| ≤ r xᵀx`. -/
def OpBound (S : Mat d) (r : ℝ) : Prop := ∀ x : Fin d → ℝ, |x ⬝ᵥ (S *ᵥ x)| ≤ r * (x ⬝ᵥ x)

theorem isClosed_opBound (r : ℝ) :
    IsClosed {g : MatE d | OpBound (symPart (toMat g)) r} := by
  simp only [OpBound, Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
  simp only [quadForm_eq_sum, symPart, toMat, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, of_apply, smul_eq_mul]
  fun_prop

end EllipsoidFitting.TighterWindow
