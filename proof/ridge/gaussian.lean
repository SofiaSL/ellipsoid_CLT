import graph.gaussian.centered_quadratic_moment
import graph.projected.identity_source_feedback_probability

/-!
# Gaussian

This module collects the following parts, each in its own section:

- `gaussian_scalar`: Dimension-normalized Gaussian quadratic moments and scalar integral estimates.
- `gaussian_vector`: Gaussian vector fourth moments for Frobenius contractions and quadratic cross moments.
-/

/-! ## `gaussian_scalar` -/

section

/-!
# Dimension-normalized Gaussian quadratic moments and scalar integral estimates.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments
open GaussianQuadratic

private theorem abs_add_even_pow_le (u t : ℝ) (n : ℕ) :
    |u+t|^n≤(2 : ℝ)^n*(|u|^n+|t|^n) := by
  calc
    _≤(|u|+|t|)^n := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) n
    _≤(2 : ℝ)^(n-1)*(|u|^n+|t|^n) := add_pow_le (abs_nonneg u) (abs_nonneg t) n
    _≤_ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2) (by omega)) (by positivity)

theorem integral_standard_quadratic_even_le {d : ℕ} (C : Mat d) (hC : C.IsSymm)
    {B : ℝ} (hB : 0≤ B) (htrace : |C.trace|≤ B) (henergy : frobInner C C≤ B^2)
    (q : ℕ) :
    (∫z : Fin d → ℝ,|z ⬝ᵥ (C*ᵥz)|^(2*q) ∂standardGaussian d)≤
      2*(((8*(q : ℝ)+2)*B)^(2*q)) := by
  have hcint : Integrable (fun z : Fin d → ℝ=>|centeredQuadratic C z|^(2*q))
      (standardGaussian d) := by
    simpa only [Real.norm_eq_abs,abs_pow] using (integrable_centeredQuadratic_pow C (2*q)).norm
  have hpoint (z : Fin d → ℝ) : |z ⬝ᵥ (C*ᵥz)|^(2*q)≤
      (2 : ℝ)^(2*q)*(|centeredQuadratic C z|^(2*q)+|C.trace|^(2*q)) := by
    convert abs_add_even_pow_le (centeredQuadratic C z) C.trace (2*q) using 1
    unfold centeredQuadratic
    congr 2
    ring
  have hbound := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z : Fin d → ℝ=>pow_nonneg (abs_nonneg _) _))
    ((hcint.add (integrable_const _)).const_mul ((2 : ℝ)^(2*q)))
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hbound
  simp only [Pi.add_apply] at hbound
  rw [integral_add hcint (integrable_const _)] at hbound
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hbound
  have hcenter := integral_abs_centeredQuadratic_pow_even_le C hC q
  have hcen : (∫z : Fin d → ℝ,|centeredQuadratic C z|^(2*q) ∂standardGaussian d)≤
      ((4*(q : ℝ))*B)^(2*q) := by
    calc
      _≤(4*(q : ℝ))^(2*q)*(B^2)^q := hcenter.trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (frobInner_self_nonneg C) henergy q) (by positivity))
      _=_ := by rw [mul_pow (4*(q : ℝ)) B (2*q),←pow_mul]
  have htr : |C.trace|^(2*q)≤ B^(2*q) := pow_le_pow_left₀ (abs_nonneg _) htrace _
  have hfour : ((4*(q : ℝ))*B)^(2*q)≤((4*(q : ℝ)+1)*B)^(2*q) :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hone : B^(2*q)≤((4*(q : ℝ)+1)*B)^(2*q) :=
    pow_le_pow_left₀ hB (by nlinarith [Nat.cast_nonneg (α:=ℝ) q]) _
  calc
    _≤(2 : ℝ)^(2*q)*(((4*(q : ℝ))*B)^(2*q)+B^(2*q)) :=
      hbound.trans (mul_le_mul_of_nonneg_left (add_le_add hcen htr) (by positivity))
    _≤(2 : ℝ)^(2*q)*(2*((4*(q : ℝ)+1)*B)^(2*q)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _=_ := by
      rw [show (8*(q : ℝ)+2)*B=2*((4*(q : ℝ)+1)*B) by ring,mul_pow (2 : ℝ) ((4*(q : ℝ)+1)*B) (2*q)]
      ring


end EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments
open GaussianQuadratic

theorem integral_gaussianPoint_quadratic_even_le {d : ℕ} (C : Mat d) (hC : C.IsSymm)
    {B : ℝ} (hB : 0≤ B) (htrace : |C.trace|≤ B) (henergy : frobInner C C≤ B^2)
    (q : ℕ) :
    (∫z : Fin d → ℝ,|z ⬝ᵥ(C*ᵥz)|^(2*q) ∂gaussianPoint d)≤
      2*((((8*(q : ℝ)+2)*B)/(d : ℝ))^(2*q)) := by
  have hr : ((Real.sqrt (d : ℝ))⁻¹)^2=(d : ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  have he (z : Fin d → ℝ) :
      |((Real.sqrt (d : ℝ))⁻¹ • z) ⬝ᵥ (C*ᵥ((Real.sqrt (d : ℝ))⁻¹ • z))|^(2*q)=
        ((d : ℝ)⁻¹)^(2*q)*|z ⬝ᵥ(C*ᵥz)|^(2*q) := by
    simp only [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [←mul_assoc,←pow_two,hr,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)),mul_pow]
  rw [gaussianPoint_eq_map_smul,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [he]
  rw [integral_const_mul]
  have hb:=integral_standard_quadratic_even_le C hC hB htrace henergy q
  calc
    _≤((d : ℝ)⁻¹)^(2*q)*(2*(((8*(q : ℝ)+2)*B)^(2*q))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _=_ := by rw [div_eq_mul_inv,mul_pow ((8*(q : ℝ)+2)*B) ((d : ℝ)⁻¹) (2*q)];ring


end EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments
open GaussianQuadratic ProjectedIdentityRotation

theorem integrable_gaussianPoint_squaredNorm_pow {d : ℕ} (n : ℕ) :
    Integrable (fun z : Fin d → ℝ=>(z ⬝ᵥz)^n) (gaussianPoint d) := by
  rw [gaussianPoint_eq_map_smul]
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  change Integrable (fun z : Fin d → ℝ=>
    (((Real.sqrt (d : ℝ))⁻¹ • z) ⬝ᵥ((Real.sqrt (d : ℝ))⁻¹ • z))^n) (standardGaussian d)
  have he (z : Fin d → ℝ) :
      (((Real.sqrt (d : ℝ))⁻¹ • z) ⬝ᵥ((Real.sqrt (d : ℝ))⁻¹ • z))^n=
        (((Real.sqrt (d : ℝ))⁻¹)^2)^n*(z ⬝ᵥz)^n := by
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [←mul_assoc,←pow_two,mul_pow]
  simp_rw [he]
  exact (integrable_probe_squaredNorm_pow n).const_mul _

theorem integral_gaussianPoint_squaredNorm_even_le {d : ℕ} (hd : 0< d) (q : ℕ) :
    (∫z : Fin d → ℝ,(z ⬝ᵥz)^(2*q) ∂gaussianPoint d)≤2*(8*(q : ℝ)+2)^(2*q) := by
  have hdR : (1 : ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hsym : (1 : Mat d).IsSymm := by simp
  have htr : |(1 : Mat d).trace|≤(d : ℝ) := by simp
  have he : frobInner (1 : Mat d) 1≤(d : ℝ)^2 := by
    have hidentity : frobInner (1 : Mat d) 1=(d : ℝ) := by simp [frobInner]
    rw [hidentity]
    nlinarith
  have hb:=integral_gaussianPoint_quadratic_even_le (1 : Mat d) hsym (Nat.cast_nonneg d) htr he q
  have hp (z : Fin d → ℝ) : |z ⬝ᵥ((1 : Mat d)*ᵥz)|=z ⬝ᵥz := by
    rw [Matrix.one_mulVec,abs_of_nonneg (by simpa using dotProduct_star_self_nonneg z)]
  simp_rw [hp] at hb
  rwa [mul_div_cancel_right₀ _ hd0] at hb


end EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments
open GaussianQuadratic

theorem normalized_gaussianPoint_quadratic_even_le {d : ℕ}
    (C : Mat d) (hC : C.IsSymm) (ht : 0≤ C.trace) (he : frobInner C C≤ C.trace)
    {B : ℝ} (hB : 1≤ B) (q : ℕ) :
    (∫z : Fin d → ℝ,|(z ⬝ᵥ(C*ᵥz))/(B+C.trace)|^(2*q) ∂gaussianPoint d)≤
      2*(((8*(q : ℝ)+2)/(d : ℝ))^(2*q)) := by
  let a:=(B+C.trace)⁻¹
  have hden : 0< B+C.trace := by linarith
  have ha : 0≤ a := inv_nonneg.mpr hden.le
  have htr : |(a • C).trace|≤1 := by
    rw [Matrix.trace_smul,smul_eq_mul,abs_of_nonneg (mul_nonneg ha ht)]
    change (B+C.trace)⁻¹*C.trace≤1
    rw [mul_comm,←div_eq_mul_inv]
    exact (div_le_one hden).mpr (by linarith)
  have hsq : C.trace≤(B+C.trace)^2 := by
    have hd1 : 1≤ B+C.trace := by linarith
    have hh : B+C.trace≤(B+C.trace)^2 := by nlinarith
    linarith
  have henergy : frobInner (a • C) (a • C)≤1^2 := by
    have hf : frobInner (a • C) (a • C)=a^2*frobInner C C := by
      rw [frobInner_smul_left,frobInner_comm,frobInner_smul_left,frobInner_comm]
      ring
    rw [hf]
    calc
      _≤ a^2*C.trace := mul_le_mul_of_nonneg_left he (sq_nonneg a)
      _≤ a^2*(B+C.trace)^2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
      _=_ := by dsimp [a];field_simp [hden.ne']
  have hh:=integral_gaussianPoint_quadratic_even_le (a • C) (hC.smul a)
    (by norm_num : (0 : ℝ)≤1) htr henergy q
  simpa only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_one,one_mul,a,
    div_eq_mul_inv,mul_comm] using hh

theorem integrable_standard_quadratic_pow {d : ℕ} (C : Mat d) (n : ℕ) :
    Integrable (fun z : Fin d → ℝ=>(z ⬝ᵥ(C*ᵥz))^n) (standardGaussian d) := by
  let p:=centeredQuadraticPolynomial C+MvPolynomial.C C.trace
  have he (z : Fin d → ℝ) : MvPolynomial.eval z p=z ⬝ᵥ(C*ᵥz) := by
    simp only [p,map_add,eval_centeredQuadraticPolynomial,MvPolynomial.eval_C,centeredQuadratic]
    ring
  simpa only [MvPolynomial.eval_pow,he] using integrable_polynomial_eval (p^n)

theorem integrable_gaussianPoint_quadratic_pow {d : ℕ} (C : Mat d) (n : ℕ) :
    Integrable (fun z : Fin d → ℝ=>(z ⬝ᵥ(C*ᵥz))^n) (gaussianPoint d) := by
  rw [gaussianPoint_eq_map_smul]
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  change Integrable (fun z : Fin d → ℝ=>
    (((Real.sqrt (d : ℝ))⁻¹ • z) ⬝ᵥ(C*ᵥ((Real.sqrt (d : ℝ))⁻¹ • z)))^n) (standardGaussian d)
  have hr : ((Real.sqrt (d : ℝ))⁻¹)^2=(d : ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  have he (z : Fin d → ℝ) :
      (((Real.sqrt (d : ℝ))⁻¹ • z) ⬝ᵥ(C*ᵥ((Real.sqrt (d : ℝ))⁻¹ • z)))^n=
        ((d : ℝ)⁻¹)^n*(z ⬝ᵥ(C*ᵥz))^n := by
    simp only [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [←mul_assoc,←pow_two,hr,mul_pow]
  simp_rw [he]
  exact (integrable_standard_quadratic_pow C n).const_mul _

theorem integrable_normalized_gaussianPoint_quadratic_pow {d : ℕ} (C : Mat d) (B : ℝ) (n : ℕ) :
    Integrable (fun z : Fin d → ℝ=>((z ⬝ᵥ(C*ᵥz))/(B+C.trace))^n) (gaussianPoint d) := by
  simp_rw [div_eq_mul_inv,mul_pow]
  exact (integrable_gaussianPoint_quadratic_pow C n).mul_const _

theorem normalized_gaussianPoint_quadratic_pow_even_le {d : ℕ}
    (C : Mat d) (hC : C.IsSymm) (ht : 0≤ C.trace) (he : frobInner C C≤ C.trace)
    {B : ℝ} (hB : 1≤ B) (q : ℕ) :
    (∫z : Fin d → ℝ,((z ⬝ᵥ(C*ᵥz))/(B+C.trace))^(2*q) ∂gaussianPoint d)≤
      2*(((8*(q : ℝ)+2)/(d : ℝ))^(2*q)) := by
  simpa only [pow_abs_two_mul] using normalized_gaussianPoint_quadratic_even_le C hC ht he hB q

end EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments

open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments

theorem integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α → ℝ) (hff : Integrable (fun x=>(f x)^2) μ)
    (hgg : Integrable (fun x=>(g x)^2) μ)
    (hfg : Integrable (fun x=>f x*g x) μ) :
    (∫x,f x*g x ∂μ)^2≤(∫x,(f x)^2 ∂μ)*(∫x,(g x)^2 ∂μ) := by
  let a:=∫x,(f x)^2 ∂μ
  let b:=∫x,(g x)^2 ∂μ
  let c:=∫x,f x*g x ∂μ
  have ha : 0≤ a := integral_nonneg (fun x=>sq_nonneg _)
  have hb : 0≤ b := integral_nonneg (fun x=>sq_nonneg _)
  have hn (t : ℝ) : 0≤ a*t^2+2*t*c+b := by
    have he (x : α) : (t*f x+g x)^2=t^2*(f x)^2+(2*t)*(f x*g x)+(g x)^2 := by ring
    have hi : 0≤∫x,(t*f x+g x)^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
    simp_rw [he] at hi
    have hfirst : Integrable (fun x=>t^2*(f x)^2+(2*t)*(f x*g x)) μ :=
      (hff.const_mul _).add (hfg.const_mul _)
    have hsum1 : (∫x,t^2*(f x)^2+(2*t)*(f x*g x) ∂μ)=t^2*a+(2*t)*c := by
      simpa only [Pi.add_apply,integral_const_mul,a,c] using
        integral_add (hff.const_mul (t^2)) (hfg.const_mul (2*t))
    have hsum2 : (∫x,(t^2*(f x)^2+(2*t)*(f x*g x))+(g x)^2 ∂μ)=
        (∫x,t^2*(f x)^2+(2*t)*(f x*g x) ∂μ)+b := by
      simpa only [Pi.add_apply,b] using integral_add hfirst hgg
    rw [hsum2,hsum1] at hi
    simpa only [a,b,c,mul_comm] using hi
  by_cases ha0 : a=0
  · by_cases hc0 : c=0
    · change c^2≤ a*b
      rw [ha0,hc0]
      norm_num
    · have hi:=hn (-(b+1)/(2*c))
      rw [ha0,zero_mul,zero_add] at hi
      have he : 2*(-(b+1)/(2*c))*c+b=(-1 : ℝ) := by field_simp [hc0];ring
      rw [he] at hi
      norm_num at hi
  · have hap : 0< a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hi:=mul_nonneg ha (hn (-c/a))
    have he : a*(a*(-c/a)^2+2*(-c/a)*c+b)=a*b-c^2 := by field_simp [ha0];ring
    rw [he] at hi
    change c^2≤ a*b
    linarith

theorem integrable_mul_of_squares {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α → ℝ) (hfg : AEStronglyMeasurable (fun x=>f x*g x) μ)
    (hff : Integrable (fun x=>(f x)^2) μ) (hgg : Integrable (fun x=>(g x)^2) μ) :
    Integrable (fun x=>f x*g x) μ := by
  apply ((hff.add hgg).div_const 2).mono' hfg
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (f x-g x),sq_nonneg (f x+g x)]

theorem integral_mul_le_of_square_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α → ℝ) (hff : Integrable (fun x=>(f x)^2) μ)
    (hgg : Integrable (fun x=>(g x)^2) μ) (hfg : Integrable (fun x=>f x*g x) μ)
    {a b R : ℝ} (hf : (∫x,(f x)^2 ∂μ)≤ a) (hg : (∫x,(g x)^2 ∂μ)≤ b)
    (ha : 0≤ a) (hR : 0≤ R) (hab : a*b≤ R^2) : (∫x,f x*g x ∂μ)≤ R := by
  have hcs:=integral_mul_sq_le f g hff hgg hfg
  have hbp : 0≤∫x,(g x)^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  have hs:=(hcs.trans (mul_le_mul hf hg hbp ha)).trans hab
  nlinarith

end EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments

end

/-! ## `gaussian_vector` -/

section

/-!
# Gaussian vector fourth moments for Frobenius contractions and quadratic cross moments.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments
open GaussianQuadratic

noncomputable def symRow {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : Mat d :=
  (1/2 : ℝ) • (vecMulVec (Pi.single i 1) x+vecMulVec x (Pi.single i 1))

private theorem symRow_isSymm {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : (symRow x i).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  simp only [symRow,Matrix.smul_apply,Matrix.add_apply,vecMulVec_apply,smul_eq_mul]
  ring

private theorem frob_symRow {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (Y : Mat d)
    (hY : Y.IsSymm) : frobInner (symRow x i) Y=(Y*ᵥx) i := by
  have hl : frobInner (vecMulVec (Pi.single i 1) x) Y=∑j,x j*Y i j := by
    simp [frobInner_eq_sum,vecMulVec_apply,Pi.single_apply,ite_mul]
  have hr : frobInner (vecMulVec x (Pi.single i 1)) Y=∑j,x j*Y j i := by
    simp [frobInner_eq_sum,vecMulVec_apply,Pi.single_apply,mul_ite,ite_mul]
  rw [symRow,frobInner_smul_left,frobInner_add_left,hl,hr]
  have hs (j : Fin d) : Y j i=Y i j := hY.apply i j
  simp_rw [hs]
  simp only [Matrix.mulVec,dotProduct]
  have he : (∑j,Y i j*x j)=∑j,x j*Y i j := Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  rw [he]
  ring

private theorem symRow_energy_le {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    frobInner (symRow x i) (symRow x i)≤ x ⬝ᵥx := by
  have he := frob_symRow x i (symRow x i) (symRow_isSymm x i)
  rw [he]
  simp only [symRow,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,op_smul_eq_smul]
  simp only [dotProduct,Pi.single_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hxi : x i*x i≤∑j,x j*x j :=
    Finset.single_le_sum (fun j _=>mul_self_nonneg (x j)) (Finset.mem_univ i)
  nlinarith

private theorem frob_rankOne_quadratic {d : ℕ} (z : Fin d → ℝ) (Q : Mat d) :
    frobInner Q (vecMulVec z z)=z ⬝ᵥ(Q*ᵥz) := by
  simp only [frobInner_eq_sum,vecMulVec_apply,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem mulVec_energy_le_frob {d : ℕ} (C : Mat d) (x : Fin d → ℝ) :
    (C*ᵥx) ⬝ᵥ(C*ᵥx)≤ frobInner C C*(x ⬝ᵥx) := by
  have he (i : Fin d) : ((C*ᵥx) i)^2≤(∑j,(C i j)^2)*(x ⬝ᵥx) := by
    simpa only [Matrix.mulVec,dotProduct,pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (C i) x
  calc
    _=∑i,((C*ᵥx) i)^2 := by simp only [dotProduct,pow_two]
    _≤∑i,(∑j,(C i j)^2)*(x ⬝ᵥx) := Finset.sum_le_sum (fun i _=>he i)
    _=_ := by rw [←Finset.sum_mul,frobInner_eq_sum];simp only [pow_two]

private theorem vector_add_fourth_le {d : ℕ} (u v : Fin d → ℝ) :
    ((u+v) ⬝ᵥ(u+v))^2≤8*((u ⬝ᵥu)^2+(v ⬝ᵥv)^2) := by
  have hu : 0≤ u ⬝ᵥu := by simpa using dotProduct_star_self_nonneg u
  have hv : 0≤ v ⬝ᵥv := by simpa using dotProduct_star_self_nonneg v
  have hsum : (u+v) ⬝ᵥ(u+v)≤2*(u ⬝ᵥu)+2*(v ⬝ᵥv) := by
    change (∑i,(u i+v i)*(u i+v i))≤_
    calc
      _≤∑i,(2*(u i)^2+2*(v i)^2) := Finset.sum_le_sum (fun i _=>by nlinarith [sq_nonneg (u i-v i)])
      _=_ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum,dotProduct,pow_two]
  have hsum0 : 0≤(u+v) ⬝ᵥ(u+v) := by simpa using dotProduct_star_self_nonneg (u+v)
  have hs := pow_le_pow_left₀ hsum0 hsum 2
  nlinarith [sq_nonneg ((u ⬝ᵥu)-(v ⬝ᵥv))]

/-- A selfadjoint Frobenius contraction sends one Gaussian rank-one form
into an output with the correct dimension-normalized fourth moment. -/
theorem standard_contraction_rankOne_mulVec_fourth_control {d : ℕ}
    (P : Mat d →ₗ[ℝ] Mat d)
    (hself : ∀A B : Mat d,frobInner (P A) B=frobInner A (P B))
    (hsymm : ∀A : Mat d,A.IsSymm → (P A).IsSymm)
    (hcontract : ∀A : Mat d,frobInner (P A) (P A)≤ frobInner A A)
    (hidentity : frobInner (P 1) (P 1)≤ d) (x : Fin d → ℝ) :
    Integrable (fun z : Fin d → ℝ=>((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))^2)
      (standardGaussian d) ∧
    (∫z : Fin d → ℝ,((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))^2
      ∂standardGaussian d)≤65536*(d : ℝ)^2*(x ⬝ᵥx)^2 := by
  let Q : Fin d → Mat d:=fun i=>P (symRow x i)
  let C : Mat d:=P 1
  let u : (Fin d → ℝ) → Fin d → ℝ:=fun z i=>centeredQuadratic (Q i) z
  have hC : C.IsSymm := hsymm 1 (by simp)
  have hQ (i : Fin d) : (Q i).IsSymm := hsymm _ (symRow_isSymm x i)
  have hqenergy (i : Fin d) : frobInner (Q i) (Q i)≤ x ⬝ᵥx :=
    (hcontract _).trans (symRow_energy_le x i)
  have htrace (i : Fin d) : (Q i).trace=(C*ᵥx) i := by
    rw [←frobInner_one_left,frobInner_comm,hself]
    exact frob_symRow x i C hC
  have heq (z : Fin d → ℝ) : P (vecMulVec z z)*ᵥx=u z+C*ᵥx := by
    ext i
    have hr := frob_symRow x i (P (vecMulVec z z))
      (hsymm _ (Matrix.IsSymm.ext (fun i j=>by simp [vecMulVec,mul_comm])))
    rw [←hr,←hself,frob_rankOne_quadratic]
    simp only [u,centeredQuadratic,Pi.add_apply,htrace,sub_add_cancel]
    rfl
  have hx : 0≤ x ⬝ᵥx := by simpa using dotProduct_star_self_nonneg x
  have hm (i : Fin d) :
      (∫z : Fin d → ℝ,(u z i)^4 ∂standardGaussian d)≤4096*(x ⬝ᵥx)^2 := by
    have hh := integral_abs_centeredQuadratic_pow_even_le (Q i) (hQ i) 2
    norm_num [pow_mul,sq_abs] at hh
    have habs (z : Fin d → ℝ) : |centeredQuadratic (Q i) z|^4=(centeredQuadratic (Q i) z)^4 := by
      rw [show (4 : ℕ)=2*2 from rfl,pow_abs_two_mul]
    simp_rw [habs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (frobInner_self_nonneg _) (hqenergy i) 2) (by norm_num))
  have hcenter (z : Fin d → ℝ) : (u z ⬝ᵥu z)^2≤(d : ℝ)*∑i,(u z i)^4 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun i=>(u z i)^2) (fun _=>1)
    have h4 (t : ℝ) : (t^2)^2=t^4 := by ring
    have he : u z ⬝ᵥu z=∑i,(u z i)^2 := by simp only [dotProduct,pow_two]
    rw [he]
    simpa only [mul_one,one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,h4,mul_comm] using hh
  have hmean : ((C*ᵥx) ⬝ᵥ(C*ᵥx))^2≤(d : ℝ)^2*(x ⬝ᵥx)^2 := by
    have hh := (mulVec_energy_le_frob C x).trans
      (mul_le_mul_of_nonneg_right hidentity hx)
    have hh0 : 0≤(C*ᵥx) ⬝ᵥ(C*ᵥx) := by simpa using dotProduct_star_self_nonneg (C*ᵥx)
    simpa only [mul_pow] using pow_le_pow_left₀ hh0 hh 2
  have hint : Integrable (fun z : Fin d → ℝ=>8*((d : ℝ)*(∑i,(u z i)^4)+
      ((C*ᵥx) ⬝ᵥ(C*ᵥx))^2)) (standardGaussian d) := by
    exact (((integrable_finsetSum _ (fun i _=>integrable_centeredQuadratic_pow (Q i) 4)).const_mul
      (d : ℝ)).add (integrable_const _)).const_mul 8
  have hpoint (z : Fin d → ℝ) :
      ((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))^2≤
        8*((d : ℝ)*(∑i,(u z i)^4)+((C*ᵥx) ⬝ᵥ(C*ᵥx))^2) := by
    rw [heq]
    exact (vector_add_fourth_le (u z) (C*ᵥx)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hcenter z) le_rfl) (by norm_num))
  have hP : Continuous P := P.continuous_of_finiteDimensional
  have hY : Continuous (fun z : Fin d → ℝ=>P (vecMulVec z z)*ᵥx) := by fun_prop
  have hfun : Continuous (fun z : Fin d → ℝ=>
      ((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))^2) := by fun_prop
  refine ⟨hint.mono' hfun.aestronglyMeasurable (Filter.Eventually.of_forall (fun z=>?_)),?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg
      ((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx)))]
    exact hpoint z
  have hi := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z : Fin d → ℝ=>sq_nonneg _)) hint
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul,integral_add,integral_const_mul,integral_finsetSum] at hi
  · simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hi
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hm i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d : (0 : ℝ)≤ d)
    have htotal := hi.trans (mul_le_mul_of_nonneg_left (add_le_add hmul hmean) (by norm_num))
    nlinarith [sq_nonneg (x ⬝ᵥx),sq_nonneg (d : ℝ)]
  · intro i _
    exact integrable_centeredQuadratic_pow (Q i) 4
  · exact (integrable_finsetSum _ (fun i _=>integrable_centeredQuadratic_pow (Q i) 4)).const_mul (d : ℝ)
  · exact integrable_const _

theorem integral_standard_contraction_rankOne_mulVec_fourth_le {d : ℕ}
    (P : Mat d →ₗ[ℝ] Mat d)
    (hself : ∀A B : Mat d,frobInner (P A) B=frobInner A (P B))
    (hsymm : ∀A : Mat d,A.IsSymm → (P A).IsSymm)
    (hcontract : ∀A : Mat d,frobInner (P A) (P A)≤ frobInner A A)
    (hidentity : frobInner (P 1) (P 1)≤ d) (x : Fin d → ℝ) :
    (∫z : Fin d → ℝ,((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))^2
      ∂standardGaussian d)≤65536*(d : ℝ)^2*(x ⬝ᵥx)^2 :=
  (standard_contraction_rankOne_mulVec_fourth_control P hself hsymm hcontract hidentity x).2

end EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments
open GaussianQuadratic

theorem gaussianPoint_contraction_rankOne_mulVec_fourth_control {d : ℕ}
    (P : Mat d →ₗ[ℝ] Mat d)
    (hself : ∀A B : Mat d,frobInner (P A) B=frobInner A (P B))
    (hsymm : ∀A : Mat d,A.IsSymm → (P A).IsSymm)
    (hcontract : ∀A : Mat d,frobInner (P A) (P A)≤ frobInner A A)
    (hidentity : frobInner (P 1) (P 1)≤ d) (x : Fin d → ℝ) :
    Integrable (fun z : Fin d → ℝ=>((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))^2)
      (gaussianPoint d) ∧
    (∫z : Fin d → ℝ,((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))^2
      ∂gaussianPoint d)≤(65536/(d : ℝ)^2)*(x ⬝ᵥx)^2 := by
  by_cases hd : d=0
  · subst d
    simp [dotProduct]
  have hd0 : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd
  have hr : ((Real.sqrt (d : ℝ))⁻¹)^2=(d : ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  have he (z : Fin d → ℝ) :
      vecMulVec ((Real.sqrt (d : ℝ))⁻¹ • z) ((Real.sqrt (d : ℝ))⁻¹ • z)=
        (d : ℝ)⁻¹ • vecMulVec z z := by
    ext i j
    simp only [vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
    calc
      _=((Real.sqrt (d : ℝ))⁻¹)^2*(z i*z j) := by ring
      _=_ := by rw [hr]
  have hP : Continuous P := P.continuous_of_finiteDimensional
  have hY : Continuous (fun z : Fin d → ℝ=>P (vecMulVec z z)*ᵥx) := by fun_prop
  have hfun : Continuous (fun z : Fin d → ℝ=>
      ((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))^2) := by fun_prop
  have hscalar (t : ℝ) : ((d : ℝ)⁻¹*((d : ℝ)⁻¹*t))^2=((d : ℝ)⁻¹)^4*t^2 := by ring
  have hstd:=(standard_contraction_rankOne_mulVec_fourth_control P hself hsymm hcontract hidentity x).1
  have hint : Integrable (fun z : Fin d → ℝ=>
      ((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))^2) (gaussianPoint d) := by
    rw [gaussianPoint_eq_map_smul]
    apply (integrable_map_measure hfun.aestronglyMeasurable (by fun_prop)).mpr
    change Integrable (fun z : Fin d → ℝ=>
      ((P (vecMulVec ((Real.sqrt (d : ℝ))⁻¹ • z) ((Real.sqrt (d : ℝ))⁻¹ • z))*ᵥx) ⬝ᵥ
       (P (vecMulVec ((Real.sqrt (d : ℝ))⁻¹ • z) ((Real.sqrt (d : ℝ))⁻¹ • z))*ᵥx))^2)
      (standardGaussian d)
    simp_rw [he]
    simp only [map_smul,Matrix.smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    simp_rw [hscalar]
    exact hstd.const_mul _
  refine ⟨hint,?_⟩
  rw [gaussianPoint_eq_map_smul,integral_map (by fun_prop) hfun.aestronglyMeasurable]
  simp_rw [he]
  simp only [map_smul,Matrix.smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  simp_rw [hscalar]
  rw [integral_const_mul]
  have hb:=integral_standard_contraction_rankOne_mulVec_fourth_le P hself hsymm hcontract hidentity x
  calc
    _≤((d : ℝ)⁻¹)^4*(65536*(d : ℝ)^2*(x ⬝ᵥx)^2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _=_ := by field_simp [hd0]

theorem integral_gaussianPoint_contraction_rankOne_mulVec_fourth_le {d : ℕ}
    (P : Mat d →ₗ[ℝ] Mat d)
    (hself : ∀A B : Mat d,frobInner (P A) B=frobInner A (P B))
    (hsymm : ∀A : Mat d,A.IsSymm → (P A).IsSymm)
    (hcontract : ∀A : Mat d,frobInner (P A) (P A)≤ frobInner A A)
    (hidentity : frobInner (P 1) (P 1)≤ d) (x : Fin d → ℝ) :
    (∫z : Fin d → ℝ,((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))^2
      ∂gaussianPoint d)≤(65536/(d : ℝ)^2)*(x ⬝ᵥx)^2 :=
  (gaussianPoint_contraction_rankOne_mulVec_fourth_control P hself hsymm hcontract hidentity x).2

end EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments
open GaussianQuadratic

theorem quadratic_sq_rankOne_energy_control {d : ℕ}
    (P : Mat d →ₗ[ℝ] Mat d)
    (hself : ∀A B : Mat d,frobInner (P A) B=frobInner A (P B))
    (hsymm : ∀A : Mat d,A.IsSymm → (P A).IsSymm)
    (hcontract : ∀A : Mat d,frobInner (P A) (P A)≤ frobInner A A)
    (hidentity : frobInner (P 1) (P 1)≤ d)
    (C : Mat d) (hC : C.IsSymm) (ht : 0≤ C.trace) (he : frobInner C C≤ C.trace)
    {B : ℝ} (hB : 1≤ B) (x : Fin d → ℝ) :
    Integrable (fun z : Fin d → ℝ=>((z ⬝ᵥ(C*ᵥz))/(B+C.trace))^2*
      ((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx))) (gaussianPoint d) ∧
    (∫z : Fin d → ℝ,((z ⬝ᵥ(C*ᵥz))/(B+C.trace))^2*
      ((P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx)) ∂gaussianPoint d)≤
        (1000000/(d : ℝ)^3)*(x ⬝ᵥx) := by
  let f : (Fin d → ℝ) → ℝ:=fun z=>((z ⬝ᵥ(C*ᵥz))/(B+C.trace))^2
  let g : (Fin d → ℝ) → ℝ:=fun z=>(P (vecMulVec z z)*ᵥx) ⬝ᵥ(P (vecMulVec z z)*ᵥx)
  have hf : Integrable (fun z=>(f z)^2) (gaussianPoint d) := by
    simpa only [f,←pow_mul] using integrable_normalized_gaussianPoint_quadratic_pow C B 4
  have hg:= (gaussianPoint_contraction_rankOne_mulVec_fourth_control P hself hsymm hcontract hidentity x).1
  have hP : Continuous P := P.continuous_of_finiteDimensional
  have hY : Continuous (fun z : Fin d → ℝ=>P (vecMulVec z z)*ᵥx) := by fun_prop
  have hfg : Integrable (fun z=>f z*g z) (gaussianPoint d) :=
    integrable_mul_of_squares f g (by dsimp [f,g];fun_prop) hf hg
  have hfb := normalized_gaussianPoint_quadratic_pow_even_le C hC ht he hB 2
  have hgb := integral_gaussianPoint_contraction_rankOne_mulVec_fourth_le P hself hsymm hcontract hidentity x
  have hfb' : (∫z,(f z)^2 ∂gaussianPoint d)≤2*((18 : ℝ)/(d : ℝ))^4 := by
    simpa only [f,←pow_mul,Nat.cast_ofNat,show (8*(2 : ℝ)+2)=18 by norm_num] using hfb
  have hnum : (2*18^4*65536 : ℝ)≤1000000^2 := by norm_num
  have hab : (2*((18 : ℝ)/(d : ℝ))^4)*((65536/(d : ℝ)^2)*(x ⬝ᵥx)^2)≤
      ((1000000/(d : ℝ)^3)*(x ⬝ᵥx))^2 := by
    calc
      _=(2*18^4*65536)*(((d : ℝ)⁻¹)^6*(x ⬝ᵥx)^2) := by
        simp only [div_eq_mul_inv,←inv_pow,mul_pow]
        ring
      _≤1000000^2*(((d : ℝ)⁻¹)^6*(x ⬝ᵥx)^2) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      _=_ := by simp only [div_eq_mul_inv,←inv_pow,mul_pow];ring
  have hR : 0≤(1000000/(d : ℝ)^3)*(x ⬝ᵥx) :=
    mul_nonneg (by positivity) (by simpa using dotProduct_star_self_nonneg x)
  exact ⟨hfg,integral_mul_le_of_square_bounds f g hf hg hfg hfb' hgb (by positivity) hR hab⟩

theorem quadratic_fourth_squaredNorm_fourth_control {d : ℕ} (hd : 0< d)
    (C : Mat d) (hC : C.IsSymm) (ht : 0≤ C.trace) (he : frobInner C C≤ C.trace)
    {B : ℝ} (hB : 1≤ B) :
    Integrable (fun z : Fin d → ℝ=>((z ⬝ᵥ(C*ᵥz))/(B+C.trace))^4*(z ⬝ᵥz)^4)
      (gaussianPoint d) ∧
    (∫z : Fin d → ℝ,((z ⬝ᵥ(C*ᵥz))/(B+C.trace))^4*(z ⬝ᵥz)^4 ∂gaussianPoint d)≤
      (2*(34 : ℝ)^8)/(d : ℝ)^4 := by
  let f : (Fin d → ℝ) → ℝ:=fun z=>((z ⬝ᵥ(C*ᵥz))/(B+C.trace))^4
  let g : (Fin d → ℝ) → ℝ:=fun z=>(z ⬝ᵥz)^4
  have hf : Integrable (fun z=>(f z)^2) (gaussianPoint d) := by
    simpa only [f,←pow_mul] using integrable_normalized_gaussianPoint_quadratic_pow C B 8
  have hg : Integrable (fun z=>(g z)^2) (gaussianPoint d) := by
    simpa only [g,←pow_mul] using integrable_gaussianPoint_squaredNorm_pow 8
  have hfg : Integrable (fun z=>f z*g z) (gaussianPoint d) :=
    integrable_mul_of_squares f g (by dsimp [f,g];fun_prop) hf hg
  have hfb := normalized_gaussianPoint_quadratic_pow_even_le C hC ht he hB 4
  have hgb := integral_gaussianPoint_squaredNorm_even_le hd 4
  have hfb' : (∫z,(f z)^2 ∂gaussianPoint d)≤2*((34 : ℝ)/(d : ℝ))^8 := by
    simpa only [f,←pow_mul,Nat.cast_ofNat,show (8*(4 : ℝ)+2)=34 by norm_num] using hfb
  have hgb' : (∫z,(g z)^2 ∂gaussianPoint d)≤2*(34 : ℝ)^8 := by
    simpa only [g,←pow_mul,Nat.cast_ofNat,show (8*(4 : ℝ)+2)=34 by norm_num] using hgb
  have hab : (2*((34 : ℝ)/(d : ℝ))^8)*(2*(34 : ℝ)^8)≤
      ((2*(34 : ℝ)^8)/(d : ℝ)^4)^2 := by
    apply le_of_eq
    simp only [div_eq_mul_inv,←inv_pow,mul_pow]
    ring
  exact ⟨hfg,integral_mul_le_of_square_bounds f g hf hg hfg hfb' hgb' (by positivity) (by positivity) hab⟩

end EllipsoidFitting.Graph.RemainingScaffold.GaussianRidgeMoments

end
