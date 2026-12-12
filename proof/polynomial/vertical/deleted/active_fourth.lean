import graph.vertical.physical.feature_moments
import proof.polynomial.angular
import graph.vertical.finite.forcing
import proof.matrix_fourth_variance
import graph.vertical.gaussian.pair_collision_probability
import proof.polynomial.vertical.deleted.trace

/-!
# Active fourth

This module collects the following parts, each in its own section:

- `gaussian`: One independent active row in the deleted measurement lift
- `gaussian_fourth`: A fourth-moment majorant for each independent active summand
- `row_centering`: Centering the matrix made from one measured active row
- `active_fourth`: Conditional fourth moment after centering all independently measured rows
-/

/-! ## `gaussian` -/

section

/-! # One independent active row in the deleted measurement lift -/
open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion CompressedLiftGram GaussianRidgeMoments GaussianQuadratic
  PhysicalReceiverMoments ProjectedIdentityRotation VerticalLongFiniteCoefficients
variable {d : ℕ}

noncomputable def offdiagRow (x : Fin d → ℝ) : Mat d := offdiagProjection d (vecMulVec x x)

noncomputable def measuredRow (A : Mat d) (x : Fin d → ℝ) : Mat d := (x ⬝ᵥ (A *ᵥ x)) • offdiagRow x

theorem offdiagRow_symm (x : Fin d → ℝ) : (offdiagRow x).IsSymm := by
  ext i j
  by_cases h : i=j <;> simp [offdiagRow,SeedAlgebra.seedOffDiag,h,Ne.symm,Matrix.vecMulVec_apply,mul_comm]

theorem measuredRow_symm (A : Mat d) (x : Fin d → ℝ) : (measuredRow A x).IsSymm := (offdiagRow_symm x).smul _

private theorem offdiagRow_test (x z : Fin d → ℝ) : z ⬝ᵥ (offdiagRow x *ᵥ z)=x ⬝ᵥ (offdiagRow z *ᵥ x) := by
  rw [←frobInner_vecMulVec_same_eq_quadratic,←frobInner_vecMulVec_same_eq_quadratic]
  change frobInner (offdiagProjection d _) _=frobInner (offdiagProjection d _) _
  rw [frob_offdiagProjection,frobInner_comm]

theorem measuredRow_test (A : Mat d) (z x : Fin d → ℝ) :
    z ⬝ᵥ (measuredRow A x *ᵥ z) = (x ⬝ᵥ (A *ᵥ x))*(x ⬝ᵥ (offdiagRow z *ᵥ x)) := by
  rw [measuredRow,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,offdiagRow_test]

private theorem gaussian_quad_mul_integrable (A B : Mat d) : Integrable
    (fun x => (x ⬝ᵥ (A *ᵥ x))*(x ⬝ᵥ (B *ᵥ x))) (gaussianPoint d) :=
  integrable_mul_of_squares _ _ (by fun_prop) (integrable_gaussianPoint_quadratic_pow _ 2) (integrable_gaussianPoint_quadratic_pow _ 2)

theorem measuredRow_integrable (A : Mat d) : Integrable (measuredRow A) (gaussianPoint d) := by
  apply integrable_symmetric_matrix_of_quadratic _ (measuredRow_symm _)
  intro z
  simp_rw [measuredRow_test]
  exact gaussian_quad_mul_integrable _ _

private theorem gaussian_quad_mul {A B : Mat d} (hA : A.IsSymm) (hB : B.IsSymm) :
    (∫x,(x ⬝ᵥ (A *ᵥ x))*(x ⬝ᵥ (B *ᵥ x)) ∂gaussianPoint d) =
      (2*frobInner A B+A.trace*B.trace)/(d:ℝ)^2 := by
  have h := integral_gaussianPoint_quadratic_sq (A+B) (hA.add hB)
  have he (x : Fin d → ℝ) : (x ⬝ᵥ ((A+B) *ᵥ x))^2=(x ⬝ᵥ (A *ᵥ x))^2+(x ⬝ᵥ (B *ᵥ x))^2+2*((x ⬝ᵥ (A *ᵥ x))*(x ⬝ᵥ (B *ᵥ x))) := by
    simp only [Matrix.add_mulVec,dotProduct_add];ring
  simp_rw [he] at h
  rw [integral_add (f:=fun x => (x ⬝ᵥ (A *ᵥ x))^2+(x ⬝ᵥ (B *ᵥ x))^2)
      (g:=fun x => 2*((x ⬝ᵥ (A *ᵥ x))*(x ⬝ᵥ (B *ᵥ x)))) ((integrable_gaussianPoint_quadratic_pow A 2).fun_add (integrable_gaussianPoint_quadratic_pow B 2))
      ((gaussian_quad_mul_integrable A B).const_mul 2),
    integral_add (integrable_gaussianPoint_quadratic_pow A 2) (integrable_gaussianPoint_quadratic_pow B 2),
    integral_const_mul,integral_gaussianPoint_quadratic_sq A hA,integral_gaussianPoint_quadratic_sq B hB,
    frobInner_add_right,frobInner_add_left,frobInner_add_left,frobInner_comm B A,Matrix.trace_add] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- Exact conditional mean on the actual Gaussian active row. -/
theorem measuredRow_mean (A : Mat d) (hs : A.IsSymm) (hz : ∀i,A i i=0) :
    (∫x,measuredRow A x ∂gaussianPoint d)=(2/(d:ℝ)^2) • A := by
  have hI := measuredRow_integrable A
  have hS := integral_matrix_isSymm hI (measuredRow_symm A)
  have ht : A.trace=0 := by simp [Matrix.trace,Matrix.diag,hz]
  have h (z : Fin d → ℝ) : z ⬝ᵥ ((∫x,measuredRow A x ∂gaussianPoint d) *ᵥ z)=
      z ⬝ᵥ (((2/(d:ℝ)^2) • A) *ᵥ z) := by
    rw [integral_matrix_quadratic hI]
    simp_rw [measuredRow_test]
    rw [gaussian_quad_mul hs (offdiagRow_symm _),ht,zero_mul,add_zero,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    unfold offdiagRow
    rw [←frob_offdiagProjection,offdiagProjection_eq_self_of_diag_zero A hz,frobInner_vecMulVec_same_eq_quadratic]
    ring
  apply Matrix.ext
  intro i j
  rw [symmetric_entry_polarization _ hS i j,symmetric_entry_polarization _ (hs.smul _) i j,h,h,h]

/-- The covariance of a test vector is suppressed by d⁻³ relative to the
squared Frobenius norm of its passive matrix, even though the weight and
the off-diagonal rank-one feature depend on the same active row. -/
theorem measuredRow_square_test (hd : 0< d) (A : Mat d) (hs : A.IsSymm) (ht : A.trace=0) (z : Fin d → ℝ) :
    (∫x, (measuredRow A x *ᵥ z) ⬝ᵥ (measuredRow A x *ᵥ z) ∂gaussianPoint d)≤
      (4096/(d:ℝ)^3)*frobInner A A*(z ⬝ᵥ z) := by
  let p := fun x => x ⬝ᵥ (A *ᵥ x)
  let B := 64/(d:ℝ)^2*frobInner A A
  have hB : 0≤ B := mul_nonneg (by positivity) (frobInner_self_nonneg _)
  have h4 : (∫x,p x^4 ∂gaussianPoint d) ≤ B^2 := (integral_gaussianPoint_traceZero_quadratic_fourth_le A hs ht).trans_eq (by
    dsimp only [B];ring)
  have hh := (physicalFeatureEnergy_weighted_control hd (LinearMap.id : Mat d →ₗ[ℝ] Mat d) (fun _ => le_rfl) z p
    (by dsimp [p];fun_prop) (integrable_gaussianPoint_quadratic_pow A 4) hB h4).2
  have h (x : Fin d → ℝ) : (measuredRow A x *ᵥ z) ⬝ᵥ (measuredRow A x *ᵥ z)=p x^2*physicalFeatureEnergy (LinearMap.id : Mat d →ₗ[ℝ] Mat d) z x := by
    simp only [measuredRow,Matrix.smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,pow_two,physicalFeatureEnergy,LinearMap.id_apply,p,offdiagRow,offdiagProjection_apply,mul_assoc]
  simp_rw [h]
  exact hh.trans_eq (by dsimp only [B];ring)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `gaussian_fourth` -/

section

/-! # A fourth-moment majorant for each independent active summand -/
open Matrix MeasureTheory
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Quantitative ProperRecursion CompressedLiftGram GaussianRidgeMoments GaussianQuadratic
  PhysicalReceiverMoments GaussianProductQuadratic ProjectedIdentityRotation VerticalLongFiniteCoefficients
variable {d : ℕ}

theorem offdiagRow_frob (x : Fin d → ℝ) :
    frobInner (offdiagRow x) (offdiagRow x)≤(x ⬝ᵥ x)^2 := by
  rw [←frobInner_vecMulVec_self_same]
  simp only [frobInner_eq_sum,offdiagRow,offdiagProjection_apply,SeedAlgebra.seedOffDiag]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split <;> simp [mul_self_nonneg]

noncomputable def rowFourthMajorant (A : Mat d) (x : Fin d → ℝ) : ℝ :=
  (x ⬝ᵥ (A *ᵥ x))^4*(x ⬝ᵥ x)^4

theorem measuredRow_frob_sq_le (A : Mat d) (x : Fin d → ℝ) :
    (frobInner (measuredRow A x) (measuredRow A x))^2 ≤ rowFourthMajorant A x := by
  rw [measuredRow,frobInner_smul_left,frobInner_comm (offdiagRow x),frobInner_smul_left]
  rw [←mul_assoc,←pow_two,mul_pow,←pow_mul]
  change (x ⬝ᵥ A *ᵥ x)^4*(frobInner (offdiagRow x) (offdiagRow x))^2≤(x ⬝ᵥ A *ᵥ x)^4*(x ⬝ᵥ x)^4
  rw [show (x ⬝ᵥ x)^4=((x ⬝ᵥ x)^2)^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobInner_self_nonneg _) (offdiagRow_frob x) 2) (by positivity)

theorem rowFourthMajorant_moment (hd : 0< d) (A : Mat d) (hs : A.IsSymm) (ht : A.trace=0) :
    Integrable (rowFourthMajorant A) (gaussianPoint d) ∧
      (∫x,rowFourthMajorant A x ∂gaussianPoint d)≤(2:ℝ)^40/(d:ℝ)^4*(frobInner A A)^2 := by
  let f := fun x => (x ⬝ᵥ (A *ᵥ x))^4
  let g := fun x : Fin d → ℝ => (x ⬝ᵥ x)^4
  have hf : Integrable (fun x => (f x)^2) (gaussianPoint d) := by
    simpa only [f,←pow_mul] using integrable_gaussianPoint_quadratic_pow A 8
  have hg : Integrable (fun x => (g x)^2) (gaussianPoint d) := by
    simpa only [g,←pow_mul] using integrable_gaussianPoint_squaredNorm_pow (d:=d) 8
  have hfg := integrable_mul_of_squares f g (by dsimp [f,g];fun_prop) hf hg
  refine ⟨hfg,?_⟩
  have hfb : (∫x,(f x)^2 ∂gaussianPoint d)≤16^8/(d:ℝ)^8*(frobInner A A)^4 := by
    have hh := integral_abs_centeredQuadraticVariance_even_le (d:ℝ≥0)⁻¹ A hs 4
    simp only [pow_abs_two_mul,centeredQuadraticVariance,ht,mul_zero,sub_zero,
      NNReal.coe_inv,NNReal.coe_natCast,inv_pow,Nat.cast_ofNat] at hh
    convert hh using 1
    · dsimp only [f,gaussianPoint,GaussianLinearHilbertMoment.iidGaussian]
      simp only [←pow_mul]
    · norm_num [div_eq_mul_inv]
  have hgb : (∫x,(g x)^2 ∂gaussianPoint d)≤2*34^8 := by
    simpa only [g,←pow_mul,Nat.cast_ofNat,show (8:ℝ)*4+2=34 by norm_num] using integral_gaussianPoint_squaredNorm_even_le hd 4
  have hpos := frobInner_self_nonneg A
  apply integral_mul_le_of_square_bounds f g hf hg hfg hfb hgb (by positivity) (by positivity)
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hh : (16:ℝ)^8*(2*34^8)≤((2:ℝ)^40)^2 := by norm_num
  convert mul_le_mul_of_nonneg_right hh (div_nonneg (pow_nonneg hpos 4) (pow_nonneg hd'.le 8)) using 1 <;> ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `row_centering` -/

section

/-! # Centering the matrix made from one measured active row -/
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProductVariance CompressedLiftGram PhysicalReceiverMoments ProperRecursion
variable {d n : ℕ}

noncomputable def activeSummand (A : Mat d) (x : Fin d → ℝ) : Mat d :=
  measuredRow A x-(2/(d:ℝ)^2) • A

@[fun_prop] theorem continuous_measuredRow (A : Mat d) : Continuous (measuredRow A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [measuredRow,offdiagRow,offdiagProjection_apply,SeedAlgebra.seedOffDiag,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  split <;> fun_prop

theorem measuredRow_law (r : Fin n) (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) :
    (∫v : RowStat d n,f (v r) ∂gaussianSample d n)=∫x,f x ∂gaussianPoint d := by
  have hp : MeasurePreserving (fun v : RowStat d n => v r) (gaussianSample d n) (gaussianPoint d) := measurePreserving_eval _ _
  rw [←hp.map_eq,integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

theorem measured_poly (A : Mat d) (r : Fin n) : polyEntries (fun v => measuredRow A (v r)) := by
  intro i j
  simp only [measuredRow,offdiagRow,offdiagProjection_apply,SeedAlgebra.seedOffDiag,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  have hp : IsPolyFn (fun v : RowStat d n => v r ⬝ᵥ (A *ᵥ v r)) := by
    apply IsPolyFn.sum _
    intro a _
    exact (IsPolyFn.coord r a).mul (IsPolyFn.sum (Finset.univ : Finset (Fin d)) (fun b _ => (IsPolyFn.coord r b).smul (A a b)))
  split <;> first | exact hp.mul (IsPolyFn.const _) | exact hp.mul ((IsPolyFn.coord r i).mul (IsPolyFn.coord r j))

theorem activeSummand_poly (A : Mat d) (r : Fin n) : polyEntries (fun v => activeSummand A (v r)) := by
  intro i j
  simpa only [activeSummand,Matrix.sub_apply,sub_eq_add_neg] using
    (measured_poly A r i j).add (IsPolyFn.const (-((2/(d:ℝ)^2) • A) i j))

theorem mean_measured (A : Mat d) (sa : A.IsSymm) (hz : ∀i,A i i=0) (r : Fin n) :
    entryMean (fun v => measuredRow A (v r))=(2/(d:ℝ)^2) • A := by
  ext i j
  unfold entryMean
  rw [measuredRow_law r (fun x => measuredRow A x i j) (continuous_apply_apply i j |>.comp (continuous_measuredRow A)),
    ←integral_matrix_entry (measuredRow_integrable _) i j,measuredRow_mean A sa hz]

theorem activeSummand_zero (A : Mat d) (sa : A.IsSymm) (hz : ∀i,A i i=0) (r : Fin n) :
    entryMean (fun v => activeSummand A (v r))=0 := by
  ext i j
  simp only [entryMean,activeSummand,Matrix.sub_apply,Matrix.zero_apply]
  rw [integral_sub (measured_poly A r i j).integrable (integrable_const _),integral_const,probReal_univ,one_smul]
  exact sub_eq_zero.mpr (congrArg (fun M : Mat d => M i j) (mean_measured A sa hz r))

theorem test_poly {F : RowStat d n → Mat d} (pf : polyEntries F) (z : Fin d → ℝ) (i : Fin d) :
    IsPolyFn (fun v => (F v *ᵥ z) i) := by
  exact IsPolyFn.sum (Finset.univ : Finset (Fin d)) (fun j _ => (pf i j).mul (IsPolyFn.const (z j)))

private theorem center_test {F : RowStat d n → Mat d} (pf : polyEntries F) (z : Fin d → ℝ) :
    (∫v,((F v-entryMean F) *ᵥ z) ⬝ᵥ ((F v-entryMean F) *ᵥ z) ∂gaussianSample d n)≤
      ∫v,(F v *ᵥ z) ⬝ᵥ (F v *ᵥ z) ∂gaussianSample d n := by
  simp only [Matrix.sub_mulVec, dotProduct,Pi.sub_apply,←pow_two]
  have h (i : Fin d) : (∫v,(F v *ᵥ z) i ∂gaussianSample d n)=(entryMean F *ᵥ z) i := by
    simp only [Matrix.mulVec,dotProduct,entryMean]
    rw [integral_finsetSum _ (fun j _ => ((pf i j).mul (IsPolyFn.const (z j))).integrable)]
    simp only [integral_mul_const]
  have cp (i : Fin d) : IsPolyFn (fun v => ((F v *ᵥ z) i-(entryMean F *ᵥ z) i)^2) := by
    simpa only [sub_eq_add_neg] using ((test_poly pf z i).add (IsPolyFn.const (-(entryMean F *ᵥ z) i))).pow 2
  rw [integral_finsetSum _ (fun i _ => (cp i).integrable),integral_finsetSum _ (fun i _ => ((test_poly pf z i).pow 2).integrable)]
  apply Finset.sum_le_sum
  intro i _
  let c := (entryMean F *ᵥ z) i
  have he (v) : ((F v *ᵥ z) i-c)^2=((F v *ᵥ z) i)^2-2*c*((F v *ᵥ z) i)+c^2 := by ring
  change (∫v,((F v *ᵥ z) i-c)^2 ∂_) ≤ _
  simp_rw [he]
  rw [integral_add (f:=fun v => ((F v *ᵥ z) i)^2-2*c*((F v *ᵥ z) i)) (g:=fun _ => c^2) ((((test_poly pf z i).pow 2).integrable.sub ((test_poly pf z i).integrable.const_mul (2*c)))) (integrable_const _),
    integral_sub ((test_poly pf z i).pow 2).integrable ((test_poly pf z i).integrable.const_mul _),
    integral_const_mul,h,integral_const,probReal_univ,one_smul]
  dsimp only [c]
  nlinarith only [sq_nonneg ((entryMean F *ᵥ z) i)]

theorem activeSummand_test (hd : 0< d) (A : Mat d) (sa : A.IsSymm) (hz : ∀i,A i i=0) (r : Fin n) (z : Fin d → ℝ) :
    (∫v : RowStat d n,(activeSummand A (v r) *ᵥ z) ⬝ᵥ (activeSummand A (v r) *ᵥ z) ∂gaussianSample d n)
      ≤(4096/(d:ℝ)^3)*frobInner A A*(z ⬝ᵥ z) := by
  have h := center_test (measured_poly A r) z
  rw [mean_measured A sa hz r,measuredRow_law r (fun x => (measuredRow A x *ᵥ z) ⬝ᵥ (measuredRow A x *ᵥ z)) (by fun_prop (disch := exact continuous_measuredRow A))] at h
  exact h.trans (measuredRow_square_test hd A sa (by simp [Matrix.trace,Matrix.diag,hz]) z)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `active_fourth` -/

section

/-! # Conditional fourth moment after centering all independently measured rows -/
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProductVariance CompressedLiftGram PhysicalReceiverMoments
variable {d n : ℕ}

private theorem frob_sub_four (A B : Mat d) :
    frobInner (A-B) (A-B)^2≤8*((frobInner A A)^2+(frobInner B B)^2) := by
  have h : frobInner (A-B) (A-B)≤2*(frobInner A A+frobInner B B) := by
    simp only [frobInner_eq_sum,Matrix.sub_apply,←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by nlinarith only [sq_nonneg (A i j+B i j)]))
  have h' := pow_le_pow_left₀ (frobInner_self_nonneg _) h 2
  nlinarith only [h',sq_nonneg (frobInner A A-frobInner B B)]

theorem activeSummand_fourth (hd : 0< d) (A : Mat d) (sa : A.IsSymm) (hz : ∀i,A i i=0) (r : Fin n) :
    (∫v : RowStat d n,((activeSummand A (v r))^4).trace ∂gaussianSample d n)
      ≤ (2:ℝ)^44/(d:ℝ)^4*(frobInner A A)^2 := by
  let M := (2/(d:ℝ)^2) • A
  let Y := fun v : RowStat d n => measuredRow A (v r)
  have pY : polyEntries Y := measured_poly A r
  have sqY := (poly_frob pY pY).pow 2
  have hF : (∫v,frobInner (Y v) (Y v)^2 ∂gaussianSample d n)≤(2:ℝ)^40/(d:ℝ)^4*(frobInner A A)^2 := by
    have hi := rowFourthMajorant_moment hd A sa (by simp [Matrix.trace,Matrix.diag,hz])
    rw [measuredRow_law r (fun x => frobInner (measuredRow A x) (measuredRow A x)^2)
      (by simp only [frobInner_eq_sum];fun_prop)]
    have hcont : Continuous (fun x => frobInner (measuredRow A x) (measuredRow A x)^2) := by simp only [frobInner_eq_sum];fun_prop
    have hint := ((measurePreserving_eval (μ:=fun _ : Fin n => gaussianPoint d) r).integrable_comp hcont.aestronglyMeasurable).mp sqY.integrable
    exact (integral_mono hint hi.1 (measuredRow_frob_sq_le A)).trans hi.2
  have hM : frobInner M M^2=(16/(d:ℝ)^8)*(frobInner A A)^2 := by
    dsimp only [M]
    rw [frobInner_smul_left,frobInner_comm A,frobInner_smul_left]
    ring
  have hg := integral_mono (IsPolyFn.trace_pow (activeSummand_poly A r) 4).integrable
    ((sqY.add (IsPolyFn.const (frobInner M M^2))).smul 8).integrable
    (fun v => (trace_four_le_frob_sq ((measuredRow_symm A (v r)).sub (sa.smul _))).trans (frob_sub_four (Y v) M))
  rw [integral_const_mul,integral_add sqY.integrable (integrable_const _),integral_const,probReal_univ,one_smul,hM] at hg
  have hdR : 1≤(d:ℝ) := by exact_mod_cast hd
  have hh : 16/(d:ℝ)^8 ≤ (2:ℝ)^40/(d:ℝ)^4 := by
    apply (div_le_div_of_nonneg_right (by norm_num : (16:ℝ)≤2^40) (by positivity : 0≤(d:ℝ)^8)).trans
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hdR (by decide : 4≤8))
  have hb := mul_le_mul_of_nonneg_right hh (sq_nonneg (frobInner A A))
  apply hg.trans
  calc
    _ ≤ 8*((2:ℝ)^40/(d:ℝ)^4*(frobInner A A)^2+2^40/(d:ℝ)^4*(frobInner A A)^2) := mul_le_mul_of_nonneg_left (add_le_add hF hb) (by norm_num)
    _ = _ := by ring

theorem activeSummand_frob (hd : 0< d) (A : Mat d) (sa : A.IsSymm) (hz : ∀i,A i i=0) (r : Fin n) :
    (∫v : RowStat d n,frobInner (activeSummand A (v r)) (activeSummand A (v r)) ∂gaussianSample d n)
      ≤(d:ℝ)*((4096/(d:ℝ)^3)*frobInner A A) := by
  let Y := fun v : RowStat d n => activeSummand A (v r)
  have hI (j : Fin d) : IsPolyFn (fun v => (Y v *ᵥ Pi.single j 1) ⬝ᵥ (Y v *ᵥ Pi.single j 1)) :=
    IsPolyFn.sum _ (fun i _ => (test_poly (activeSummand_poly A r) _ i).mul (test_poly (activeSummand_poly A r) _ i))
  change (∫v,frobInner (Y v) (Y v) ∂gaussianSample d n) ≤ _
  rw [show (fun v => frobInner (Y v) (Y v))=(fun v => ∑j : Fin d,(Y v *ᵥ Pi.single j 1) ⬝ᵥ (Y v *ᵥ Pi.single j 1)) from funext (fun v => frob_eq_sum_column_energy (Y v))]
  rw [integral_finsetSum _ (fun j _ => (hI j).integrable)]
  calc
    _ ≤ ∑_j : Fin d,(4096/(d:ℝ)^3)*frobInner A A := Finset.sum_le_sum (fun j _ => by
      simpa only [single_dotProduct,Pi.single_eq_same,one_mul,mul_one] using activeSummand_test hd A sa hz r (Pi.single j 1))
    _ = _ := by simp

/-- For any number of active rows up to d², the centered conditional
fourth trace gains an inverse dimension with only the squared Frobenius
energy of the independent passive matrix. -/
theorem centered_measured_rows_fourth (hd : 0< d) (A : Mat d) (sa : A.IsSymm) (hz : ∀i,A i i=0)
    (s : Finset (Fin n)) (hs : s.card≤ d^2) :
    (∫v : RowStat d n,((∑r ∈ s,activeSummand A (v r))^4).trace ∂gaussianSample d n)
      ≤ (2:ℝ)^45/(d:ℝ)*(frobInner A A)^2 := by
  let f := activeSummand A
  have fc : Continuous f := (continuous_measuredRow A).sub continuous_const
  have hi : iIndepFun (fun r (v : RowStat d n) => f (v r)) (gaussianSample d n) :=
    iIndepFun_pi (fun _ => fc.aemeasurable)
  have h := centered_row_sum_trace (fun r (v : RowStat d n) => f (v r)) (activeSummand_poly A)
    (fun _ v => (measuredRow_symm A _).sub (sa.smul _)) hi (activeSummand_zero A sa hz)
    (mul_nonneg (by positivity) (frobInner_self_nonneg A)) (activeSummand_test hd A sa hz)
    (activeSummand_frob hd A sa hz) (activeSummand_fourth hd A sa hz) s
  have hdR : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hsc : (s.card:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hs
  have h1 := mul_le_mul_of_nonneg_right hsc (by positivity : 0≤(2:ℝ)^44/(d:ℝ)^4*(frobInner A A)^2)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsc 2)
    (by positivity : 0≤3*(d:ℝ)*((4096/(d:ℝ)^3)*frobInner A A)^2)
  apply h.trans
  calc
    _ ≤ (d:ℝ)^2*((2:ℝ)^44/(d:ℝ)^4*(frobInner A A)^2)+((d:ℝ)^2)^2*(3*(d:ℝ)*((4096/(d:ℝ)^3)*frobInner A A)^2) := by nlinarith only [h1,h2]
    _ = (2:ℝ)^44/(d:ℝ)^2*(frobInner A A)^2+(3*4096^2)/(d:ℝ)*(frobInner A A)^2 := by field_simp
    _ ≤ _ := by
      have hle : (2:ℝ)^44/(d:ℝ)^2 ≤ 2^44/(d:ℝ) := div_le_div_of_nonneg_left (by positivity) hdR (by simpa only [pow_one] using pow_le_pow_right₀ (show 1≤(d:ℝ) by exact_mod_cast hd) (by decide : 1≤2))
      have hnum : ((2:ℝ)^44+3*4096^2)/(d:ℝ) ≤ 2^45/(d:ℝ) := div_le_div_of_nonneg_right (by norm_num) hdR.le
      have hsum := (add_le_add hle (le_refl (3*4096^2/(d:ℝ)))).trans (by simpa only [add_div] using hnum)
      simpa only [add_mul] using mul_le_mul_of_nonneg_right hsum (sq_nonneg (frobInner A A))

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
