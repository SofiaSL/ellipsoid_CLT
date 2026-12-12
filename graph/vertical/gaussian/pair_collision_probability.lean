import graph.vertical.gaussian.linear_hilbert_moment
import graph.gaussian.centered_quadratic_moment
import Mathlib.Analysis.Convex.Jensen
import graph.vertical.gaussian.cubic_hilbert_moment
import graph.vertical.gaussian.pair_polynomial_integrability

/-!
# Pair collision probability

This module collects the following parts, each in its own section:

- `quadratic_variance`
- `product_quadratic_energy`
- `product_quadratic_moment`
- `pair_collision_probability`
-/

/-! ## `quadratic_variance` -/

section

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal ENNReal
namespace EllipsoidFitting.Graph.GaussianProductQuadratic
open GaussianLinearHilbertMoment GaussianQuadratic

variable {n : ℕ}

noncomputable def centeredQuadraticVariance (ν : ℝ≥0) (A : Mat n) (x : Fin n→ℝ) : ℝ :=
  x ⬝ᵥ (A*ᵥx)-(ν : ℝ)*A.trace

 theorem integrable_centeredQuadraticVariance_pow (ν : ℝ≥0) (A : Mat n) (q : ℕ) :
    Integrable (fun x=>centeredQuadraticVariance ν A x^q) (iidGaussian (Fin n) ν) := by
  let P : MvPolynomial (Fin n) ℝ :=
    (∑i : Fin n,MvPolynomial.X i*linearPolynomial (A i))-
      MvPolynomial.C ((ν : ℝ)*A.trace)
  have he (x : Fin n→ℝ) : MvPolynomial.eval x P=centeredQuadraticVariance ν A x := by
    simp only [P,map_sub,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,
      eval_linearPolynomial,centeredQuadraticVariance,dotProduct,Matrix.mulVec]
  simpa only [map_pow,he] using integrable_iid_polynomial_eval ν (P^q)

 theorem integral_abs_centeredQuadraticVariance_even_le (ν : ℝ≥0) (A : Mat n)
    (hA : A.IsSymm) (q : ℕ) :
    (∫x,|centeredQuadraticVariance ν A x|^(2*q) ∂iidGaussian (Fin n) ν)≤
      (4*(q : ℝ))^(2*q)*(ν : ℝ)^(2*q)*(frobInner A A)^q := by
  have he (x : Fin n→ℝ) :
      centeredQuadraticVariance ν A (Real.sqrt (ν : ℝ) •x)=
        (ν : ℝ)*centeredQuadratic A x := by
    unfold centeredQuadraticVariance centeredQuadratic
    simp only [Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    rw [←mul_assoc,←sq,Real.sq_sqrt ν.coe_nonneg]
    ring
  rw [iidGaussian_eq_map_sqrt (Fin n) ν,
    integral_map (by fun_prop) (by unfold centeredQuadraticVariance; fun_prop)]
  simp_rw [he,abs_mul,abs_of_nonneg ν.coe_nonneg,mul_pow]
  rw [integral_const_mul]
  have hm:=integral_abs_centeredQuadratic_pow_even_le A hA q
  change (ν : ℝ)^(2*q)*(∫x,|centeredQuadratic A x|^(2*q) ∂standardGaussian n)≤_
  exact (mul_le_mul_of_nonneg_left hm (pow_nonneg ν.coe_nonneg _)).trans_eq (by ring)

/-- Finite weighted Jensen followed by integration, with no dependence on
how many nonnegative summands occur. -/
 theorem weighted_power_moment_le {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : I→ℝ) (z : I→Ω→ℝ)
    (q : ℕ) (hq : 0< q) (hw : ∀i,0≤ w i) (hz : ∀i x,0≤ z i x)
    (hzint : ∀i,Integrable (fun x=>z i x^q) μ)
    {C : ℝ} (hm : ∀i,(∫x,z i x^q ∂μ)≤ C) :
    (∫x,(∑i : I,w i*z i x)^q ∂μ)≤ C*(∑i : I,w i)^q := by
  let S : ℝ:=∑i : I,w i
  have hS0 : 0≤ S:=Finset.sum_nonneg (fun i _=>hw i)
  by_cases hzero : S=0
  · have hwzero (i : I) : w i=0 := by
      have hb : w i≤ S:=Finset.single_le_sum (fun j _=>hw j) (Finset.mem_univ i)
      rw [hzero] at hb
      exact le_antisymm hb (hw i)
    simp only [hwzero,zero_mul,Finset.sum_const_zero,zero_pow hq.ne',integral_zero,
      mul_zero,le_refl]
  have hS : 0< S:=lt_of_le_of_ne hS0 (Ne.symm hzero)
  have hW (i : I) : 0≤ w i/S:=div_nonneg (hw i) hS.le
  have hsum : (∑i : I,w i/S)=1:=by rw [←Finset.sum_div];exact div_self hS.ne'
  have hj (x : Ω) : ((∑i : I,w i*z i x)/S)^q≤∑i : I,(w i/S)*z i x^q := by
    have hh:=(convexOn_pow q).map_sum_le (t:=Finset.univ)
      (w:=fun i=>w i/S) (p:=fun i=>z i x) (fun i _=>hW i) hsum (fun i _=>hz i x)
    simp only [smul_eq_mul] at hh
    convert hh using 2
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hrint : Integrable (fun x=>∑i : I,(w i/S)*z i x^q) μ:=
    integrable_finsetSum _ (fun i _=>(hzint i).const_mul _)
  have hint : (∫x,((∑i : I,w i*z i x)/S)^q ∂μ)≤ C := by
    apply (integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun x=>pow_nonneg
        (div_nonneg (Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) (hz i x))) hS.le) q))
      hrint (Filter.Eventually.of_forall hj)).trans
    rw [integral_finsetSum _ (fun i _=>(hzint i).const_mul _)]
    simp only [integral_const_mul]
    calc
      _≤∑i : I,(w i/S)*C:=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hm i) (hW i))
      _=C:=by rw [←Finset.sum_mul,hsum,one_mul]
  simp_rw [div_pow] at hint
  rw [integral_div] at hint
  exact (div_le_iff₀ (pow_pos hS q)).mp hint

end EllipsoidFitting.Graph.GaussianProductQuadratic

end

/-! ## `product_quadratic_energy` -/

section

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal ENNReal
namespace EllipsoidFitting.Graph.GaussianProductQuadratic
open GaussianLinearHilbertMoment GaussianQuadratic
variable {n : ℕ}

noncomputable def diagonalSandwich (A : Mat n) (x : Fin n→ℝ) : Mat n :=
  Matrix.of fun i j=>x i*A i j*x j

noncomputable def weightedFrobeniusEnergy (A : Mat n) (x : Fin n→ℝ) : ℝ :=
  ∑ab : Fin n×Fin n,(A ab.1 ab.2)^2*(x ab.1)^2*(x ab.2)^2

 theorem diagonalSandwich_isSymm (A : Mat n) (hA : A.IsSymm) (x : Fin n→ℝ) :
    (diagonalSandwich A x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [diagonalSandwich,Matrix.of_apply,hA.apply i j]
  ring

 theorem diagonalSandwich_frob (A : Mat n) (x : Fin n→ℝ) :
    frobInner (diagonalSandwich A x) (diagonalSandwich A x)=weightedFrobeniusEnergy A x := by
  simp only [frobInner_eq_sum,diagonalSandwich,Matrix.of_apply,weightedFrobeniusEnergy,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

 theorem integrable_weightedFrobeniusEnergy_pow (ν : ℝ≥0) (A : Mat n) (q : ℕ) :
    Integrable (fun x=>weightedFrobeniusEnergy A x^q) (iidGaussian (Fin n) ν) := by
  let P : MvPolynomial (Fin n) ℝ :=∑ab : Fin n×Fin n,
    MvPolynomial.C ((A ab.1 ab.2)^2)*MvPolynomial.X ab.1^2*MvPolynomial.X ab.2^2
  have he (x : Fin n→ℝ) : MvPolynomial.eval x P=weightedFrobeniusEnergy A x := by
    simp only [P,map_sum,map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X,
      weightedFrobeniusEnergy]
  simpa only [map_pow,he] using integrable_iid_polynomial_eval ν (P^q)

/-- A random diagonal sandwich has a dimension-free Frobenius moment.
Its original matrix coefficients are summed before applying the bound. -/
 theorem integral_weightedFrobeniusEnergy_pow_le (ν : ℝ≥0) (A : Mat n) (q : ℕ) :
    (∫x,weightedFrobeniusEnergy A x^q ∂iidGaussian (Fin n) ν)≤
      (4*(q : ℝ)*(ν : ℝ))^(2*q)*(frobInner A A)^q := by
  let a : Fin n×Fin n→ Fin n→ℝ:=fun ab=>Pi.single ab.1 1
  let b : Fin n×Fin n→ Fin n→ℝ:=fun ab=>Pi.single ab.2 (A ab.1 ab.2)
  have ha (ab : Fin n×Fin n) (x : Fin n→ℝ) : linearForm (a ab) x=x ab.1 := by
    change Pi.single ab.1 (1 : ℝ) ⬝ᵥx=_
    simp only [single_dotProduct,one_mul]
  have hb (ab : Fin n×Fin n) (x : Fin n→ℝ) : linearForm (b ab) x=A ab.1 ab.2*x ab.2 := by
    change Pi.single ab.2 (A ab.1 ab.2) ⬝ᵥx=_
    rw [single_dotProduct]
  have he (x : Fin n→ℝ) : GaussianProductLinearMoment.productHilbertEnergy a b x=
      weightedFrobeniusEnergy A x := by
    unfold GaussianProductLinearMoment.productHilbertEnergy weightedFrobeniusEnergy
    apply Finset.sum_congr rfl
    intro ab _
    rw [ha,hb]
    ring
  have hc : GaussianProductLinearMoment.productCoefficientEnergy a b=frobInner A A := by
    simp only [GaussianProductLinearMoment.productCoefficientEnergy,a,b,Pi.single_apply]
    simp only [ite_pow,one_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,one_mul]
    simp only [frobInner_eq_sum,Fintype.sum_prod_type,pow_two]
  have hm:=GaussianProductLinearMoment.integral_productHilbertEnergy_pow_le ν a b q
  rw [hc] at hm
  simp_rw [he] at hm
  convert hm using 1
  simp only [mul_pow,←pow_mul]
end EllipsoidFitting.Graph.GaussianProductQuadratic

end

/-! ## `product_quadratic_moment` -/

section

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal ENNReal
namespace EllipsoidFitting.Graph.GaussianProductQuadratic
open GaussianLinearHilbertMoment GaussianQuadratic
variable {n : ℕ}

noncomputable def coordinateProduct (x y : Fin n→ℝ) : Fin n→ℝ:=fun i=>x i*y i

noncomputable def productCenteredQuadratic (ν : ℝ≥0) (A : Mat n) (x y : Fin n→ℝ) : ℝ :=
  coordinateProduct x y ⬝ᵥ (A*ᵥcoordinateProduct x y)-(ν : ℝ)^2*A.trace

 theorem coordinateProduct_quadratic_eq_diagonalSandwich (A : Mat n) (x y : Fin n→ℝ) :
    coordinateProduct x y ⬝ᵥ (A*ᵥcoordinateProduct x y)=y ⬝ᵥ (diagonalSandwich A x*ᵥy) := by
  simp only [dotProduct,Matrix.mulVec,coordinateProduct,diagonalSandwich,Matrix.of_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

 theorem diagonalSandwich_trace (A : Mat n) (x : Fin n→ℝ) :
    (diagonalSandwich A x).trace=x ⬝ᵥ (Matrix.diagonal (fun i=>A i i)*ᵥx) := by
  simp only [Matrix.trace,Matrix.diag,diagonalSandwich,Matrix.of_apply,dotProduct,Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

 theorem productCenteredQuadratic_eq_conditional (ν : ℝ≥0) (A : Mat n) (x y : Fin n→ℝ) :
    productCenteredQuadratic ν A x y=
      centeredQuadraticVariance ν (diagonalSandwich A x) y+
        (ν : ℝ)*centeredQuadraticVariance ν (Matrix.diagonal (fun i=>A i i)) x := by
  unfold productCenteredQuadratic centeredQuadraticVariance
  rw [coordinateProduct_quadratic_eq_diagonalSandwich,diagonalSandwich_trace,Matrix.trace_diagonal]
  change _=_+((ν : ℝ)*(_-(ν : ℝ)*A.trace))
  ring

 theorem frob_diagonal_le (A : Mat n) :
    frobInner (Matrix.diagonal (fun i=>A i i)) (Matrix.diagonal (fun i=>A i i))≤ frobInner A A := by
  have he : frobInner (Matrix.diagonal (fun i=>A i i)) (Matrix.diagonal (fun i=>A i i))=
      ∑i : Fin n,(A i i)^2 := by
    simp [frobInner_eq_sum,Matrix.diagonal_apply,pow_two]
  rw [he,frobInner_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [pow_two] using
    (Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>sq_nonneg (A i j)) (Finset.mem_univ i))

private theorem abs_add_even_le (a b : ℝ) (q : ℕ) :
    |a+b|^(2*q)≤(2 : ℝ)^(2*q-1)*(|a|^(2*q)+|b|^(2*q)) := by
  have he : Even (2*q):=⟨q,by omega⟩
  simpa only [pow_abs_two_mul] using he.add_pow_le (a:=a) (b:=b)

noncomputable def productQuadraticMomentConstant (q : ℕ) : ℝ :=
  (2 : ℝ)^(2*q-1)*((4*(q : ℝ))^(4*q)+(4*(q : ℝ))^(2*q))

/-- A centered quadratic form in independent coordinatewise products of
Gaussians has no dimension loss. The matrix may retain arbitrary signed
entries; only its literal squared Frobenius norm is paid. -/
 theorem integral_productCenteredQuadratic_even_le (ν : ℝ≥0) (A : Mat n)
    (hA : A.IsSymm) (q : ℕ) :
    (∫x,∫y,|productCenteredQuadratic ν A x y|^(2*q)
      ∂iidGaussian (Fin n) ν ∂iidGaussian (Fin n) ν)≤
      productQuadraticMomentConstant q*(ν : ℝ)^(4*q)*(frobInner A A)^q := by
  let D : Mat n:=Matrix.diagonal (fun i=>A i i)
  let c : ℝ:=(2 : ℝ)^(2*q-1)
  let k : ℝ:=(4*(q : ℝ))^(2*q)
  let v : ℝ:=(ν : ℝ)^(2*q)
  have hc : 0≤ c:=pow_nonneg (by norm_num) _
  have hk : 0≤ k:=pow_nonneg (by positivity) _
  have hv : 0≤ v:=pow_nonneg ν.coe_nonneg _
  have hD : D.IsSymm:=Matrix.isSymm_diagonal _
  have hQint (B : Mat n) : Integrable
      (fun y=>|centeredQuadraticVariance ν B y|^(2*q)) (iidGaussian (Fin n) ν) := by
    simpa only [pow_abs_two_mul] using integrable_centeredQuadraticVariance_pow ν B (2*q)
  have hpoint (x : Fin n→ℝ) :
      (∫y,|productCenteredQuadratic ν A x y|^(2*q) ∂iidGaussian (Fin n) ν)≤
        c*(k*v*(weightedFrobeniusEnergy A x)^q+v*|centeredQuadraticVariance ν D x|^(2*q)) := by
    let b : ℝ:=(ν : ℝ)*centeredQuadraticVariance ν D x
    have hi : Integrable (fun y=>c*(|centeredQuadraticVariance ν (diagonalSandwich A x) y|^(2*q)+|b|^(2*q)))
        (iidGaussian (Fin n) ν):=((hQint _).add (integrable_const _)).const_mul _
    have hh : (∫y,|productCenteredQuadratic ν A x y|^(2*q) ∂iidGaussian (Fin n) ν)≤
        ∫y,c*(|centeredQuadraticVariance ν (diagonalSandwich A x) y|^(2*q)+|b|^(2*q))
          ∂iidGaussian (Fin n) ν :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>by positivity)) hi
        (Filter.Eventually.of_forall (fun y=>by
          change |productCenteredQuadratic ν A x y|^(2*q)≤
            c*(|centeredQuadraticVariance ν (diagonalSandwich A x) y|^(2*q)+|b|^(2*q))
          rw [productCenteredQuadratic_eq_conditional]
          exact abs_add_even_le _ _ q))
    rw [integral_const_mul,integral_add (hQint _) (integrable_const _)] at hh
    have hb : (∫y : Fin n→ℝ,|b|^(2*q) ∂iidGaussian (Fin n) ν)=
        v*|centeredQuadraticVariance ν D x|^(2*q) := by
      simp only [b,abs_mul,abs_of_nonneg ν.coe_nonneg,mul_pow,integral_const,
        probReal_univ,one_smul,v]
    rw [hb] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hc
    apply add_le_add _ le_rfl
    simpa only [diagonalSandwich_frob,k,v] using
      integral_abs_centeredQuadraticVariance_even_le ν (diagonalSandwich A x)
        (diagonalSandwich_isSymm A hA x) q
  have hrint : Integrable (fun x=>c*(k*v*(weightedFrobeniusEnergy A x)^q+
      v*|centeredQuadraticVariance ν D x|^(2*q))) (iidGaussian (Fin n) ν):=
    (((integrable_weightedFrobeniusEnergy_pow ν A q).const_mul _).add ((hQint D).const_mul _)).const_mul _
  have hh:=integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun _=>integral_nonneg (fun _=>by positivity))) hrint
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul,integral_add
    ((integrable_weightedFrobeniusEnergy_pow ν A q).const_mul _) ((hQint D).const_mul _),
    integral_const_mul,integral_const_mul] at hh
  have hF : (∫x,weightedFrobeniusEnergy A x^q ∂iidGaussian (Fin n) ν)≤
      k*v*(frobInner A A)^q := by
    simpa only [mul_pow,k,v,mul_assoc] using integral_weightedFrobeniusEnergy_pow_le ν A q
  have hQ : (∫x,|centeredQuadraticVariance ν D x|^(2*q) ∂iidGaussian (Fin n) ν)≤
      k*v*(frobInner A A)^q := by
    apply (integral_abs_centeredQuadraticVariance_even_le ν D hD q).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (frobInner_self_nonneg D) (frob_diagonal_le A) q) (mul_nonneg hk hv)
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hF (mul_nonneg hk hv))
    (mul_le_mul_of_nonneg_left hQ hv)) hc).trans_eq
  have hp (a : ℝ) : a^(2*q)*a^(2*q)=a^(4*q) := by
    rw [←pow_add]
    congr 1
    omega
  dsimp only [productQuadraticMomentConstant,c,k,v]
  rw [show (4*(q : ℝ))^(4*q)=(4*(q : ℝ))^(2*q)*(4*(q : ℝ))^(2*q) from (hp _).symm,
    show (ν : ℝ)^(4*q)=(ν : ℝ)^(2*q)*(ν : ℝ)^(2*q) from (hp _).symm]
  ring

end EllipsoidFitting.Graph.GaussianProductQuadratic

end

/-! ## `pair_collision_probability` -/

section

open MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.GaussianPairCollisionProbability
open GaussianLinearHilbertMoment GaussianConditionalCubicMoment GaussianProductQuadratic
  GaussianCreationMoment

theorem nonnegative_moment_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : ∀x, 0 ≤ f x) (q : ℕ)
    (hi : Integrable (fun x => f x ^ q) μ) (r M : ℝ) (hr : 0 < r)
    (hm : (∫x, f x ^ q ∂μ) ≤ M) :
    μ {x | r < f x} ≤ ENNReal.ofReal (M / r ^ q) := by
  have h := (hi.div_const (r ^ q)).measure_le_integral (s := {x | r < f x})
    (Filter.Eventually.of_forall (fun x => div_nonneg (pow_nonneg (hf x) q)
      (pow_nonneg hr.le q)))
    (fun x (hx : r < f x) => (le_div_iff₀ (pow_pos hr q)).mpr
      (by simpa only [one_mul] using pow_le_pow_left₀ hr.le hx.le q))
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  exact div_le_div_of_nonneg_right hm (pow_nonneg hr.le q)

noncomputable def cubicField {I J : Type*} [Fintype I]
    (A : I → I → ℝ) (Z : J → I → ℝ) (i : I) (c : J) : MvPolynomial I ℝ :=
  MvPolynomial.X i * ∑j, MvPolynomial.C (A i j * Z c j) * MvPolynomial.X j

theorem cubicField_eval {I J : Type*} [Fintype I]
    (A : I → I → ℝ) (Z : J → I → ℝ) (x : I → ℝ) (i : I) (c : J) :
    MvPolynomial.eval x (cubicField A Z i c) =
      x i * linearForm (fun j => A i j * Z c j) x := by
  simp only [cubicField, map_mul, map_sum, MvPolynomial.eval_X,
    MvPolynomial.eval_C, linearForm]

theorem linearKernel_cubicField {I J : Type*} [Fintype I]
    (A : I → I → ℝ) (Z : J → I → ℝ) (x y : I → ℝ) (c : J) :
    linearKernel (cubicField A Z) x y c = cubicForm A (Z c) x y := by
  simp only [linearKernel, cubicField_eval, cubicForm]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem integrable_cubicHilbertEnergy_pow {I J : Type*} [Fintype I] [Fintype J]
    (ν : ℝ≥0) (A : I → I → ℝ) (Z : J → I → ℝ) (q : ℕ) :
    Integrable (fun p : (I → ℝ) × (I → ℝ) => cubicHilbertEnergy A Z p.1 p.2 ^ q)
      ((iidGaussian I ν).prod (iidGaussian I ν)) := by
  apply (integrable_linearKernel_energy_pow ν (cubicField A Z) q).congr
  filter_upwards [] with p
  simp only [linearKernel_cubicField, cubicHilbertEnergy]

theorem cubic_energy_tail_le {I J : Type*} [Fintype I] [Fintype J]
    (ν : ℝ≥0) (A : I → I → ℝ) (Z : J → I → ℝ) (C : ℝ)
    (hcol : ∀j, ∑i, A i j ^ 2 ≤ C ^ 2) (q : ℕ) (r : ℝ) (hr : 0 < r) :
    ((iidGaussian I ν).prod (iidGaussian I ν))
      {p | r < cubicHilbertEnergy A Z p.1 p.2} ≤
      ENNReal.ofReal (((2 * (q : ℝ)) * (4 * (q : ℝ)) ^ 2 * (ν : ℝ) ^ 3 *
        (C ^ 2 * ∑c, ∑j, Z c j ^ 2)) ^ q / r ^ q) := by
  apply nonnegative_moment_tail_le _ _
    (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) q
    (integrable_cubicHilbertEnergy_pow ν A Z q) _ _ hr
  change (∫p : (I → ℝ) × (I → ℝ), cubicHilbertEnergy A Z p.1 p.2 ^ q
    ∂(iidGaussian I ν).prod (iidGaussian I ν)) ≤ _
  rw [integral_prod _ (integrable_cubicHilbertEnergy_pow ν A Z q)]
  exact integral_cubicHilbertEnergy_pow_le_of_column_energy ν A Z C hcol q

noncomputable def productCoordinatePolynomial {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)

noncomputable def productQuadraticPolynomial {n : ℕ} (ν : ℝ≥0) (A : Mat n) :
    MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  (∑i : Fin n, ∑j : Fin n, MvPolynomial.C (A i j) *
    productCoordinatePolynomial i * productCoordinatePolynomial j) -
      MvPolynomial.C ((ν : ℝ) ^ 2 * A.trace)

theorem productQuadraticPolynomial_eval {n : ℕ} (ν : ℝ≥0)
    (A : Mat n) (x y : Fin n → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (productQuadraticPolynomial ν A) =
      productCenteredQuadratic ν A x y := by
  simp only [productQuadraticPolynomial, productCoordinatePolynomial, map_sub, map_sum,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
    productCenteredQuadratic, coordinateProduct, dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integrable_productCenteredQuadratic_abs_even {n : ℕ}
    (ν : ℝ≥0) (A : Mat n) (q : ℕ) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      |productCenteredQuadratic ν A p.1 p.2| ^ (2 * q))
      ((iidGaussian (Fin n) ν).prod (iidGaussian (Fin n) ν)) := by
  apply (integrable_pairPolynomial ν ((productQuadraticPolynomial ν A) ^ (2 * q))).congr
  filter_upwards [] with p
  simp only [map_pow, productQuadraticPolynomial_eval, pow_abs_two_mul]

theorem product_quadratic_tail_le {n : ℕ}
    (ν : ℝ≥0) (A : Mat n) (hA : A.IsSymm) (q : ℕ) (r : ℝ) (hr : 0 < r) :
    ((iidGaussian (Fin n) ν).prod (iidGaussian (Fin n) ν))
      {p | r < |productCenteredQuadratic ν A p.1 p.2|} ≤
      ENNReal.ofReal (productQuadraticMomentConstant q * (ν : ℝ) ^ (4 * q) *
        frobInner A A ^ q / r ^ (2 * q)) := by
  apply nonnegative_moment_tail_le _ _ (fun _ => abs_nonneg _) (2 * q)
    (integrable_productCenteredQuadratic_abs_even ν A q) _ _ hr
  rw [integral_prod _ (integrable_productCenteredQuadratic_abs_even ν A q)]
  exact integral_productCenteredQuadratic_even_le ν A hA q

end EllipsoidFitting.Graph.GaussianPairCollisionProbability

end
