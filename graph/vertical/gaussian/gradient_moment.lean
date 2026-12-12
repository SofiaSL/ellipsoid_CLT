import graph.vertical.gaussian.chaos_closure
import Mathlib.LinearAlgebra.Matrix.Symmetric
import random_matrix.gaussian
import graph.vertical.gaussian.gradient_smoothing
import graph.vertical.gaussian.pair_polynomial_integrability

/-!
# Gradient moment

This module collects the following parts, each in its own section:

- `quartic_normal_order`
- `quartic_matrix_contraction`
- `sample_bridge`
- `sample_pair_smoothing`
- `gradient_moment`
-/

/-! ## `quartic_normal_order` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.GaussianMehler
variable {σ : Type*}

/-- The exact Kronecker contraction in the original coordinate ring. -/
noncomputable def coordinateDelta (i j : σ) : MvPolynomial σ ℝ:=
  if i=j then 1 else 0

/-- The complete fourth Wick polynomial, including every single and
double coordinate coincidence, with the original sample variance. -/
noncomputable def fourthWickPolynomial (d : ℕ) (i j k l : σ) : MvPolynomial σ ℝ:=
  let ν : MvPolynomial σ ℝ:=MvPolynomial.C ((d : ℝ)⁻¹)
  MvPolynomial.X i*MvPolynomial.X j*MvPolynomial.X k*MvPolynomial.X l-
    ν*(coordinateDelta i j*MvPolynomial.X k*MvPolynomial.X l+
      coordinateDelta i k*MvPolynomial.X j*MvPolynomial.X l+
      coordinateDelta i l*MvPolynomial.X j*MvPolynomial.X k+
      coordinateDelta j k*MvPolynomial.X i*MvPolynomial.X l+
      coordinateDelta j l*MvPolynomial.X i*MvPolynomial.X k+
      coordinateDelta k l*MvPolynomial.X i*MvPolynomial.X j)+
    ν^2*(coordinateDelta i j*coordinateDelta k l+
      coordinateDelta i k*coordinateDelta j l+coordinateDelta i l*coordinateDelta j k)

private theorem creationOperator_apply_C (d : ℕ) (i : σ) (P : MvPolynomial σ ℝ) :
    creationOperator d i P=MvPolynomial.X i*P-
      MvPolynomial.C ((d : ℝ)⁻¹)*MvPolynomial.pderiv i P := by
  simp only [creationOperator,LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.smul_eq_C_mul]

private theorem pderiv_coordinateDelta (i j k : σ) :
    MvPolynomial.pderiv i (coordinateDelta j k)=0 := by
  unfold coordinateDelta
  split_ifs <;> simp

private theorem pderiv_X_eq_coordinateDelta (i j : σ) :
    MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial σ ℝ)=coordinateDelta i j := by
  by_cases h : i=j
  · subst j
    simp [coordinateDelta]
  · simp [coordinateDelta,h,Ne.symm h]

/-- Four actual Gaussian creation operations are exactly the complete
fourth Wick polynomial, also when any coordinate indices coincide. -/
theorem fourth_creation_one (d : ℕ) (i j k l : σ) :
    creationOperator d i (creationOperator d j (creationOperator d k (creationOperator d l 1)))=
      fourthWickPolynomial d i j k l := by
  let ν : MvPolynomial σ ℝ:=MvPolynomial.C ((d : ℝ)⁻¹)
  have htwo : creationOperator d k (creationOperator d l 1)=
      MvPolynomial.X k*MvPolynomial.X l-ν*coordinateDelta k l := by
    simp only [creationOperator_apply_C,MvPolynomial.pderiv_one,mul_zero,sub_zero,mul_one,
      pderiv_X_eq_coordinateDelta,ν]
  rw [htwo]
  have hthree : creationOperator d j (MvPolynomial.X k*MvPolynomial.X l-ν*coordinateDelta k l)=
      MvPolynomial.X j*MvPolynomial.X k*MvPolynomial.X l-
        ν*(coordinateDelta j k*MvPolynomial.X l+coordinateDelta j l*MvPolynomial.X k+
          coordinateDelta k l*MvPolynomial.X j) := by
    simp only [creationOperator_apply_C,map_sub,MvPolynomial.pderiv_mul,
      pderiv_X_eq_coordinateDelta,pderiv_coordinateDelta,MvPolynomial.pderiv_C,ν]
    ring
  rw [hthree]
  simp only [creationOperator_apply_C,map_sub,map_add,MvPolynomial.pderiv_mul,
    pderiv_X_eq_coordinateDelta,pderiv_coordinateDelta,MvPolynomial.pderiv_C,ν,fourthWickPolynomial]
  ring

/-- A source independent of an opened coordinate can be kept as one
signed polynomial throughout a Gaussian creation operation. -/
theorem creationOperator_mul_of_pderiv_eq_zero (d : ℕ) (i : σ)
    (P Q : MvPolynomial σ ℝ) (hQ : MvPolynomial.pderiv i Q=0) :
    creationOperator d i (P*Q)=creationOperator d i P*Q := by
  simp only [creationOperator_apply_C,MvPolynomial.pderiv_mul,hQ,mul_zero,add_zero]
  ring

/-- The exact fourth-order fresh-coordinate normal ordering of the
original source; every boundary coincidence remains in the displayed Wick
polynomial, and no derivative of the source is discarded without a proof. -/
theorem fourth_creation_mul_of_fresh (d : ℕ) (i j k l : σ) (P : MvPolynomial σ ℝ)
    (hi : MvPolynomial.pderiv i P=0) (hj : MvPolynomial.pderiv j P=0)
    (hk : MvPolynomial.pderiv k P=0) (hl : MvPolynomial.pderiv l P=0) :
    creationOperator d i (creationOperator d j (creationOperator d k (creationOperator d l P)))=
      fourthWickPolynomial d i j k l*P := by
  have he : creationOperator d l P=creationOperator d l 1*P := by
    simpa only [one_mul] using creationOperator_mul_of_pderiv_eq_zero d l 1 P hl
  rw [he,creationOperator_mul_of_pderiv_eq_zero d k _ P hk,
    creationOperator_mul_of_pderiv_eq_zero d j _ P hj,
    creationOperator_mul_of_pderiv_eq_zero d i _ P hi,fourth_creation_one]

end EllipsoidFitting.Graph.GaussianMehler

end

/-! ## `quartic_matrix_contraction` -/

section

open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.GaussianMehler
variable {I R : Type*} [Fintype I] [CommRing R]

noncomputable def fourthWickExpression (ν : R) (x : I→ R) (i j k l : I) : R:=
  let δ : I→ I→ R:=fun a b=>if a=b then 1 else 0
  x i*x j*x k*x l-
    ν*(δ i j*x k*x l+δ i k*x j*x l+δ i l*x j*x k+
      δ j k*x i*x l+δ j l*x i*x k+δ k l*x i*x j)+
    ν^2*(δ i j*δ k l+δ i k*δ j l+δ i l*δ j k)

/-- Exact matrix contraction of the fourth Wick polynomial. The trace,
row, and column contractions are kept separately, before symmetry or
zero-diagonal source facts are used. -/
theorem fourthWickExpression_contract (ν : R) (x : I→ R) (H : Matrix I I R)
    (i j : I) (hij : i≠j) :
    (∑k : I,∑l : I,fourthWickExpression ν x i j k l*H k l)=
      x i*x j*(∑k : I,∑l : I,x k*x l*H k l)-
      ν*(x j*(∑k : I,x k*H i k)+x j*(∑k : I,x k*H k i)+
        x i*(∑k : I,x k*H j k)+x i*(∑k : I,x k*H k j)+
        x i*x j*H.trace)+ν^2*(H i j+H j i) := by
  simp only [fourthWickExpression,hij,ite_false,zero_mul,zero_add]
  simp only [sub_mul,add_mul,mul_add,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_irrel,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const_zero]
  simp only [mul_assoc,←Finset.mul_sum,Matrix.trace,Matrix.diag]
  ring

/-- For a symmetric offdiagonal source, the double-boundary contraction
is literally 2ν²H. The remaining single-boundary contractions stay explicit. -/
theorem fourthWickExpression_contract_offdiag_symm (ν : R) (x : I→ R)
    (H : Matrix I I R) (hH : H.IsSymm) (hdiag : ∀k,H k k=0)
    (i j : I) (hij : i≠j) :
    (∑k : I,∑l : I,fourthWickExpression ν x i j k l*H k l)=
      x i*x j*(∑k : I,∑l : I,x k*x l*H k l)-
        2*ν*(x j*(∑k : I,x k*H i k)+x i*(∑k : I,x k*H j k))+2*ν^2*H i j := by
  rw [fourthWickExpression_contract ν x H i j hij]
  have hi : (∑k : I,x k*H k i)=∑k : I,x k*H i k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hH.apply i k]
  have hj : (∑k : I,x k*H k j)=∑k : I,x k*H j k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hH.apply j k]
  have ht : H.trace=0:=by simp only [Matrix.trace,Matrix.diag,hdiag,Finset.sum_const_zero]
  rw [hi,hj,ht,hH.apply i j]
  ring


variable {σ : Type*}

omit [Fintype I] in
/-- The original coordinate embedding changes no Kronecker contraction. -/
theorem fourthWickPolynomial_injective (d : ℕ) (ι : I→σ) (hι : Function.Injective ι)
    (i j k l : I) :
    fourthWickPolynomial d (ι i) (ι j) (ι k) (ι l)=
      fourthWickExpression (MvPolynomial.C ((d : ℝ)⁻¹))
        (fun a=>MvPolynomial.X (ι a)) i j k l := by
  simp only [fourthWickPolynomial,fourthWickExpression,coordinateDelta,hι.eq_iff]

/-- Exact fresh-row quartic opening of an entire signed polynomial source.
The literal main term is 2ν²H and the single-boundary contractions remain
displayed; no cutoff comparison or concentration estimate is a premise. -/
theorem fourth_creation_contract_fresh_offdiag (d : ℕ) (ι : I→σ) (hι : Function.Injective ι)
    (H : Matrix I I (MvPolynomial σ ℝ)) (hH : H.IsSymm) (hdiag : ∀k,H k k=0)
    (hfresh : ∀a k l,MvPolynomial.pderiv (ι a) (H k l)=0)
    (i j : I) (hij : i≠j) :
    (∑k : I,∑l : I,creationOperator d (ι i) (creationOperator d (ι j)
      (creationOperator d (ι k) (creationOperator d (ι l) (H k l)))))=
      MvPolynomial.X (ι i)*MvPolynomial.X (ι j)*
        (∑k : I,∑l : I,MvPolynomial.X (ι k)*MvPolynomial.X (ι l)*H k l)-
      2*MvPolynomial.C ((d : ℝ)⁻¹)*
        (MvPolynomial.X (ι j)*(∑k : I,MvPolynomial.X (ι k)*H i k)+
         MvPolynomial.X (ι i)*(∑k : I,MvPolynomial.X (ι k)*H j k))+
      2*MvPolynomial.C ((d : ℝ)⁻¹)^2*H i j := by
  have he (k l : I) : creationOperator d (ι i) (creationOperator d (ι j)
      (creationOperator d (ι k) (creationOperator d (ι l) (H k l))))=
      fourthWickExpression (MvPolynomial.C ((d : ℝ)⁻¹))
        (fun a=>MvPolynomial.X (ι a)) i j k l*H k l := by
    rw [fourth_creation_mul_of_fresh d (ι i) (ι j) (ι k) (ι l) (H k l)
      (hfresh i k l) (hfresh j k l) (hfresh k k l) (hfresh l k l)]
    rw [fourthWickPolynomial_injective d ι hι]
  simp_rw [he]
  exact fourthWickExpression_contract_offdiag_symm (MvPolynomial.C ((d : ℝ)⁻¹))
    (fun a=>MvPolynomial.X (ι a)) H hH hdiag i j hij

end EllipsoidFitting.Graph.GaussianMehler

end

/-! ## `sample_bridge` -/

section

open MeasureTheory ProbabilityTheory
open scoped Classical NNReal
namespace EllipsoidFitting.Graph.GaussianMehler

theorem measurePreserving_curry (d m : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin d) ℝ)
      (GaussianLinearHilbertMoment.iidGaussian (Fin m×Fin d) (d : NNReal)⁻¹) (gaussianSample d m) :=
  ⟨(MeasurableEquiv.curry (Fin m) (Fin d) ℝ).measurable,gaussianSample_eq_map_curry d m⟩

theorem measurePreserving_uncurry (d m : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin d) ℝ).symm
      (gaussianSample d m) (GaussianLinearHilbertMoment.iidGaussian (Fin m×Fin d) (d : NNReal)⁻¹) :=
  (measurePreserving_curry d m).symm

theorem integral_flat_eq_sample (d m : ℕ) (f : (Fin m→ Fin d→ℝ)→ℝ) :
    (∫x : Fin m×Fin d→ℝ,f (fun i a=>x (i,a))
      ∂GaussianLinearHilbertMoment.iidGaussian (Fin m×Fin d) (d : NNReal)⁻¹)=
      ∫v,f v ∂gaussianSample d m :=
  (measurePreserving_curry d m).integral_comp' f

theorem integral_sample_eq_flat (d m : ℕ) (f : (Fin m×Fin d→ℝ)→ℝ) :
    (∫v : Fin m→ Fin d→ℝ,f (fun x=>v x.1 x.2) ∂gaussianSample d m)=
      ∫x,f x ∂GaussianLinearHilbertMoment.iidGaussian (Fin m×Fin d) (d : NNReal)⁻¹ :=
  (measurePreserving_uncurry d m).integral_comp' f

end EllipsoidFitting.Graph.GaussianMehler

end

/-! ## `sample_pair_smoothing` -/

section

open Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace EllipsoidFitting.Graph.GaussianMehler
open GaussianPolynomialEnergy

def samplePairRotate {d m : ℕ} (t s : ℝ)
    (p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ)) :=
  ((fun i a => t * p.1 i a + s * p.2 i a),
    (fun i a => s * p.1 i a - t * p.2 i a))

theorem samplePairRotate_involutive {d m : ℕ} (t s : ℝ)
    (ht : t ^ 2 + s ^ 2 = 1) :
    Function.Involutive (samplePairRotate (d := d) (m := m) t s) := by
  intro p
  apply Prod.ext
  · funext i a
    change t * (t * p.1 i a + s * p.2 i a) +
      s * (s * p.1 i a - t * p.2 i a) = p.1 i a
    calc
      _ = (t ^ 2 + s ^ 2) * p.1 i a := by ring
      _ = _ := by rw [ht, one_mul]
  · funext i a
    change s * (t * p.1 i a + s * p.2 i a) -
      t * (s * p.1 i a - t * p.2 i a) = p.2 i a
    calc
      _ = (t ^ 2 + s ^ 2) * p.2 i a := by ring
      _ = _ := by rw [ht, one_mul]

noncomputable def samplePairRotateEquiv {d m : ℕ} (t s : ℝ)
    (ht : t ^ 2 + s ^ 2 = 1) :
    ((Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ)) ≃ᵐ
      ((Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ)) where
  toFun := samplePairRotate t s
  invFun := samplePairRotate t s
  left_inv := samplePairRotate_involutive t s ht
  right_inv := samplePairRotate_involutive t s ht
  measurable_toFun := by change Measurable (samplePairRotate t s); unfold samplePairRotate; fun_prop
  measurable_invFun := by change Measurable (samplePairRotate t s); unfold samplePairRotate; fun_prop

theorem samplePairRotate_measurePreserving (d m : ℕ) (t s : ℝ) (ht : t ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (samplePairRotate (d := d) (m := m) t s)
      ((gaussianSample d m).prod (gaussianSample d m))
      ((gaussianSample d m).prod (gaussianSample d m)) := by
  have hc := (measurePreserving_curry d m).prod (measurePreserving_curry d m)
  have hu := (measurePreserving_uncurry d m).prod (measurePreserving_uncurry d m)
  have hr := pairRotate_measurePreserving (σ := Fin m × Fin d) (d : NNReal)⁻¹ t s ht
  convert hc.comp (hr.comp hu) using 1
  funext p
  rfl

theorem integrable_sample_pair_affine {d m : ℕ} (P : SamplePoly d m)
    (t s : ℝ) (ht : t ^ 2 + s ^ 2 = 1) :
    Integrable (fun p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
      MvPolynomial.eval (fun i => t * p.1 i.1 i.2 + s * p.2 i.1 i.2) P)
      ((gaussianSample d m).prod (gaussianSample d m)) := by
  exact (samplePairRotate_measurePreserving d m t s ht).integrable_comp_of_integrable
    ((integrable_eval P).comp_fst (gaussianSample d m))

/-- Two independent original samples may be orthogonally mixed before
evaluating any polynomial, including an entire high-moment energy. -/
theorem integral_sample_pair_affine {d m : ℕ} (P : SamplePoly d m)
    (t s : ℝ) (ht : t ^ 2 + s ^ 2 = 1) :
    (∫x : Fin m → Fin d → ℝ, ∫y : Fin m → Fin d → ℝ,
      MvPolynomial.eval (fun i => t * x i.1 i.2 + s * y i.1 i.2) P
        ∂gaussianSample d m ∂gaussianSample d m) = expectation d m P := by
  rw [integral_integral (integrable_sample_pair_affine P t s ht)]
  have h := (samplePairRotate_measurePreserving d m t s ht).integral_comp
    (samplePairRotateEquiv (d := d) (m := m) t s ht).measurableEmbedding
    (fun p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
      MvPolynomial.eval (fun i => p.1 i.1 i.2) P)
  change (∫p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ),
      MvPolynomial.eval (fun i => t * p.1 i.1 i.2 + s * p.2 i.1 i.2) P
      ∂(gaussianSample d m).prod (gaussianSample d m)) = _ at h
  rw [h, integral_prod _ ((integrable_eval P).comp_fst (gaussianSample d m))]
  simp [expectation]

end EllipsoidFitting.Graph.GaussianMehler

end

/-! ## `gradient_moment` -/

section

open Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open GaussianMehler

noncomputable def hilbertEnergyPolynomial {d m : ℕ} {A : Type*} [Fintype A]
    (P : A → SamplePoly d m) : SamplePoly d m := ∑a, (P a) ^ 2

noncomputable def gradientEnergyPolynomial {d m : ℕ} {A : Type*} [Fintype A]
    (P : A → SamplePoly d m) : SamplePoly d m :=
  ∑a, ∑i : Fin m × Fin d, (MvPolynomial.pderiv i (P a)) ^ 2

theorem affine_energy_moment {d m : ℕ} {A : Type*} [Fintype A]
    (P : A → SamplePoly d m) (t s : ℝ) (x : Fin m → Fin d → ℝ) (q : ℕ) :
    (∑a, (affineSamplePolynomial t s x (P a)) ^ 2) ^ q =
      affineSamplePolynomial t s x ((hilbertEnergyPolynomial P) ^ q) := by
  simp only [affineSamplePolynomial, hilbertEnergyPolynomial, map_pow, map_sum]

theorem integral_affine_energy_moment {d m : ℕ} {A : Type*} [Fintype A]
    (P : A → SamplePoly d m) (t s : ℝ) (ht : t ^ 2 + s ^ 2 = 1) (q : ℕ) :
    (∫x : Fin m → Fin d → ℝ,
      expectation d m ((∑a, (affineSamplePolynomial t s x (P a)) ^ 2) ^ q)
        ∂gaussianSample d m) = expectation d m ((hilbertEnergyPolynomial P) ^ q) := by
  simp_rw [affine_energy_moment, expectation, LinearMap.coe_mk, AddHom.coe_mk,
    affineSamplePolynomial_eval]
  exact integral_sample_pair_affine _ t s ht

/-- Integrated Gaussian Bessel plus actual two-copy rotational invariance.
Only the first-moment identity remains as a source-specific hypothesis. -/
theorem gradient_energy_moment_le_of_first_moment {d m : ℕ} {A : Type*}
    [Fintype A] (P : A → SamplePoly d m) (t s : ℝ)
    (ht : t ^ 2 + s ^ 2 = 1) (D q : ℕ)
    (hfirst : ∀x : Fin m → Fin d → ℝ, ∀a (i : Fin m × Fin d),
      expectation d m (MvPolynomial.X i * affineSamplePolynomial t s x (P a)) =
        (d : ℝ)⁻¹ * s * t ^ D *
          MvPolynomial.eval (fun j => x j.1 j.2) (MvPolynomial.pderiv i (P a))) :
    (((d : ℝ)⁻¹ * s * t ^ D) ^ 2) ^ q *
        expectation d m ((gradientEnergyPolynomial P) ^ q) ≤
      ((d : ℝ)⁻¹) ^ q * expectation d m ((hilbertEnergyPolynomial P) ^ q) := by
  have hleft : Integrable (fun x : Fin m → Fin d → ℝ =>
      (∑a, ∑i : Fin m × Fin d,
        (MvPolynomial.eval (fun j => x j.1 j.2) (MvPolynomial.pderiv i (P a))) ^ 2) ^ q)
      (gaussianSample d m) := by
    simpa only [gradientEnergyPolynomial, map_pow, map_sum] using
      integrable_eval ((gradientEnergyPolynomial P) ^ q)
  have hright : Integrable (fun x : Fin m → Fin d → ℝ =>
      expectation d m ((∑a, (affineSamplePolynomial t s x (P a)) ^ 2) ^ q))
      (gaussianSample d m) := by
    simpa only [affine_energy_moment, expectation, LinearMap.coe_mk, AddHom.coe_mk,
      affineSamplePolynomial_eval] using
      (integrable_sample_pair_affine ((hilbertEnergyPolynomial P) ^ q) t s ht).integral_prod_left
  have h := integral_mono
    (hleft.const_mul ((((d : ℝ)⁻¹ * s * t ^ D) ^ 2) ^ q))
    (hright.const_mul (((d : ℝ)⁻¹) ^ q))
    (fun x => gradient_moment_le_of_first_moment P x t s D q (hfirst x))
  rw [integral_const_mul, integral_const_mul, integral_affine_energy_moment P t s ht q] at h
  simpa only [expectation, LinearMap.coe_mk, AddHom.coe_mk,
    gradientEnergyPolynomial, map_pow, map_sum] using h

end EllipsoidFitting.Graph.GaussianPolynomialEnergy

end
