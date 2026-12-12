import graph.radial.gaussian
import model.invariance
import graph.radial.gaussian_compact_cutoff

/-!
# Gaussian concrete stein

This module collects the following parts, each in its own section:

- `gaussian_stein`
- `gaussian_cutoff_stein`
- `gaussian_concrete_stein`
-/

/-! ## `gaussian_stein` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Topology ENNReal NNReal

namespace EllipsoidFitting.Graph.RadialGaussianStein
variable {d : ℕ}

theorem hasLineDerivAt_radial_flux (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h)
    (x : Fin d → ℝ) (i : Fin d) :
    HasLineDerivAt ℝ (fun y=>y i*h (sqRadius y))
      (h (sqRadius x)+2*(x i)^2*deriv h (sqRadius x)) x (Pi.single i 1) := by
  have hq := hasLineDerivAt_sqRadius x i
  have hc := ((hh.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp 0 hq
  have hx : HasDerivAt (fun t : ℝ=>(x+t • (Pi.single i 1 : Fin d → ℝ)) i) (1 : ℝ) 0 := by
    convert! (hasDerivAt_id (0 : ℝ)).const_add (x i) using 1
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one,id_eq]
  change HasDerivAt (fun t : ℝ=>(x+t • (Pi.single i 1 : Fin d → ℝ)) i*h (sqRadius (x+t • Pi.single i 1))) _ 0
  convert! hx.mul hc using 1
  simp only [Function.comp_apply,zero_smul,add_zero,one_mul]
  ring

theorem integral_radial_coordinate_identity (hd : 0< d)
    (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (i : Fin d) :
    (∫x : Fin d → ℝ,h (sqRadius x)+2*(x i)^2*deriv h (sqRadius x) ∂gaussianPoint d)=
      (d : ℝ)*(∫x : Fin d → ℝ,(x i)^2*h (sqRadius x) ∂gaussianPoint d) := by
  let u : (Fin d → ℝ) → ℝ := fun x=>x i*h (sqRadius x)
  let u' : (Fin d → ℝ) → ℝ := fun x=>h (sqRadius x)+2*(x i)^2*deriv h (sqRadius x)
  have hrad : HasCompactSupport (fun x : Fin d → ℝ=>h (sqRadius x)) := HasCompactSupport.comp_sqRadius hs
  have hrad' : HasCompactSupport (fun x : Fin d → ℝ=>deriv h (sqRadius x)) := HasCompactSupport.comp_sqRadius hs.deriv
  have hu : Continuous u := (continuous_apply i).mul (hh.continuous.comp continuous_sqRadius)
  have hu' : Continuous u' := (hh.continuous.comp continuous_sqRadius).add
    ((continuous_const.mul ((continuous_apply i).pow 2)).mul
      ((hh.continuous_deriv le_rfl).comp continuous_sqRadius))
  have hus : HasCompactSupport u := hrad.mul_left
  have hu's : HasCompactSupport u' := hrad.add hrad'.mul_left
  have hρ := continuous_radialDensity (d:=d)
  have hi₀ : Integrable (fun x=>radialDensity d x*u x) :=
    (hρ.mul hu).integrable_of_hasCompactSupport hus.mul_left
  have hi₁ : Integrable (fun x=> (-(d : ℝ)*x i*radialDensity d x)*u x) :=
    (((continuous_const.mul (continuous_apply i)).mul hρ).mul hu).integrable_of_hasCompactSupport hus.mul_left
  have hi₂ : Integrable (fun x=>radialDensity d x*u' x) :=
    (hρ.mul hu').integrable_of_hasCompactSupport hu's.mul_left
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ:=volume) (B:=ContinuousLinearMap.mul ℝ ℝ) hi₁ hi₂ hi₀
    (fun x _=>hasLineDerivAt_radialDensity x i)
    (fun x _=>hasLineDerivAt_radial_flux h hh x i)
  change (∫x,radialDensity d x*u' x)= -∫x,(-(d : ℝ)*x i*radialDensity d x)*u x at hibp
  rw [integral_gaussianPoint_eq_density hd,integral_gaussianPoint_eq_density hd]
  change (∫x,radialDensity d x*u' x)=_
  rw [hibp,←integral_neg,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  dsimp [u]
  ring

/-- Analytic radial Gaussian Stein identity. Compact support justifies
all derivative transfers; h need not be a polynomial. -/
theorem integral_radial_stein (hd : 0< d)
    (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) (hs : HasCompactSupport h) :
    (∫x : Fin d → ℝ,(sqRadius x-1)*h (sqRadius x) ∂gaussianPoint d)=
      (2/(d : ℝ))*(∫x : Fin d → ℝ,sqRadius x*deriv h (sqRadius x) ∂gaussianPoint d) := by
  have hrad : HasCompactSupport (fun x : Fin d → ℝ=>h (sqRadius x)) := HasCompactSupport.comp_sqRadius hs
  have hrad' : HasCompactSupport (fun x : Fin d → ℝ=>deriv h (sqRadius x)) := HasCompactSupport.comp_sqRadius hs.deriv
  have hc := hh.continuous.comp (continuous_sqRadius (d:=d))
  have hc' := (hh.continuous_deriv le_rfl).comp (continuous_sqRadius (d:=d))
  have hi : Integrable (fun x : Fin d → ℝ=>h (sqRadius x)) (gaussianPoint d) :=
    hc.integrable_of_hasCompactSupport hrad
  have hi' (i : Fin d) : Integrable (fun x : Fin d → ℝ=>(x i)^2*deriv h (sqRadius x)) (gaussianPoint d) :=
    (((continuous_apply i).pow 2).mul hc').integrable_of_hasCompactSupport hrad'.mul_left
  have hiq (i : Fin d) : Integrable (fun x : Fin d → ℝ=>(x i)^2*h (sqRadius x)) (gaussianPoint d) :=
    (((continuous_apply i).pow 2).mul hc).integrable_of_hasCompactSupport hrad.mul_left
  have hj : Integrable (fun x : Fin d → ℝ=>sqRadius x*h (sqRadius x)) (gaussianPoint d) :=
    (continuous_sqRadius.mul hc).integrable_of_hasCompactSupport hrad.mul_left
  have hEach (i : Fin d) :
      (∫x : Fin d → ℝ,h (sqRadius x) ∂gaussianPoint d)+
        2*(∫x : Fin d → ℝ,(x i)^2*deriv h (sqRadius x) ∂gaussianPoint d)=
        (d : ℝ)*(∫x : Fin d → ℝ,(x i)^2*h (sqRadius x) ∂gaussianPoint d) := by
    have ht := integral_radial_coordinate_identity hd h hh hs i
    simp_rw [mul_assoc] at ht
    rw [integral_add hi ((hi' i).const_mul 2),integral_const_mul] at ht
    exact ht
  have he := congrArg (fun f : Fin d → ℝ=>∑i,f i) (funext hEach)
  simp only [Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,
    ←integral_finsetSum _ (fun i _=>hi' i),←integral_finsetSum _ (fun i _=>hiq i)] at he
  simp only [←Finset.sum_mul] at he
  change (d : ℝ)*(∫x : Fin d → ℝ,h (sqRadius x) ∂gaussianPoint d)+
    2*(∫x : Fin d → ℝ,sqRadius x*deriv h (sqRadius x) ∂gaussianPoint d)=
    (d : ℝ)*(∫x : Fin d → ℝ,sqRadius x*h (sqRadius x) ∂gaussianPoint d) at he
  have hdR : (d : ℝ)≠0 := (Nat.cast_pos.mpr hd : (0 : ℝ)< d).ne'
  simp only [sub_mul,one_mul,integral_sub hj hi]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hdR).mpr
  nlinarith only [he]

end EllipsoidFitting.Graph.RadialGaussianStein

end

/-! ## `gaussian_cutoff_stein` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Topology ENNReal NNReal

namespace EllipsoidFitting.Graph.RadialGaussianStein
variable {d : ℕ}

theorem integrable_radial_of_compact (g : ℝ → ℝ) (hg : Continuous g)
    (hs : HasCompactSupport g) :
    Integrable (fun x : Fin d → ℝ=>g (sqRadius x)) (gaussianPoint d) :=
  (hg.comp continuous_sqRadius).integrable_of_hasCompactSupport
    (HasCompactSupport.comp_sqRadius hs)

/-- A compact C¹ cutoff is sufficient for an arbitrary C¹ test. No
global boundedness hypothesis on the test or its derivative is needed. -/
theorem integral_radial_cutoff_stein (hd : 0< d) (χ f : ℝ → ℝ)
    (hχ : ContDiff ℝ 1 χ) (hχsupp : HasCompactSupport χ) (hf : ContDiff ℝ 1 f) :
    (∫x : Fin d → ℝ,((sqRadius x-1)*χ (sqRadius x)-
      (2/(d : ℝ))*sqRadius x*deriv χ (sqRadius x))*f (sqRadius x) ∂gaussianPoint d)=
      (2/(d : ℝ))*(∫x : Fin d → ℝ,
        sqRadius x*χ (sqRadius x)*deriv f (sqRadius x) ∂gaussianPoint d) := by
  let A : (Fin d → ℝ) → ℝ := fun x=>(sqRadius x-1)*χ (sqRadius x)*f (sqRadius x)
  let B : (Fin d → ℝ) → ℝ := fun x=>sqRadius x*deriv χ (sqRadius x)*f (sqRadius x)
  let C : (Fin d → ℝ) → ℝ := fun x=>sqRadius x*χ (sqRadius x)*deriv f (sqRadius x)
  have hA : Integrable A (gaussianPoint d) := integrable_radial_of_compact
    (fun t=>(t-1)*χ t*f t)
    (((continuous_id.sub continuous_const).mul hχ.continuous).mul hf.continuous)
    (hχsupp.mul_left.mul_right)
  have hB : Integrable B (gaussianPoint d) := integrable_radial_of_compact
    (fun t=>t*deriv χ t*f t)
    ((continuous_id.mul (hχ.continuous_deriv le_rfl)).mul hf.continuous)
    (hχsupp.deriv.mul_left.mul_right)
  have hC : Integrable C (gaussianPoint d) := integrable_radial_of_compact
    (fun t=>t*χ t*deriv f t)
    ((continuous_id.mul hχ.continuous).mul (hf.continuous_deriv le_rfl))
    (hχsupp.mul_left.mul_right)
  have hder : deriv (fun t=>χ t*f t)=fun t=>deriv χ t*f t+χ t*deriv f t := by
    funext t
    exact deriv_mul ((hχ.differentiable (by norm_num)).differentiableAt)
      ((hf.differentiable (by norm_num)).differentiableAt)
  have hh := integral_radial_stein hd (fun t=>χ t*f t) (hχ.mul hf) hχsupp.mul_right
  rw [hder] at hh
  have he : (fun x : Fin d → ℝ=>sqRadius x*(deriv χ (sqRadius x)*f (sqRadius x)+
      χ (sqRadius x)*deriv f (sqRadius x)))=fun x=>B x+C x := by
    funext x
    dsimp [B,C]
    ring
  rw [he,integral_add hB hC] at hh
  have hleft : (fun x : Fin d → ℝ=>(sqRadius x-1)*(χ (sqRadius x)*f (sqRadius x)))=A := by
    funext x
    dsimp [A]
    ring
  rw [hleft] at hh
  have htarget : (fun x : Fin d → ℝ=>((sqRadius x-1)*χ (sqRadius x)-
      (2/(d : ℝ))*sqRadius x*deriv χ (sqRadius x))*f (sqRadius x))=
      fun x=>A x-(2/(d : ℝ))*B x := by
    funext x
    dsimp [A,B]
    ring
  rw [htarget,integral_sub hA (hB.const_mul _),integral_const_mul]
  change (∫x,A x ∂gaussianPoint d)-(2/(d : ℝ))*(∫x,B x ∂gaussianPoint d)=
    (2/(d : ℝ))*(∫x,C x ∂gaussianPoint d)
  linarith only [hh]

/-- The concrete Stein pair needed by a matrix-moment consumer, obtained
by composing the same unrestricted C¹ test with the bounded cutoff coefficient. -/
theorem integral_radial_cutoff_composed_stein (hd : 0< d) (χ ψ : ℝ → ℝ)
    (hχ : ContDiff ℝ 1 χ) (hχsupp : HasCompactSupport χ) (hψ : ContDiff ℝ 1 ψ)
    (hψeq : ∀t,ψ t=(t-1)*χ t-(2/(d : ℝ))*t*deriv χ t)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫x : Fin d → ℝ,ψ (sqRadius x)*f (ψ (sqRadius x)) ∂gaussianPoint d)=
      ∫x : Fin d → ℝ,((2/(d : ℝ))*sqRadius x*χ (sqRadius x)*deriv ψ (sqRadius x))*
        deriv f (ψ (sqRadius x)) ∂gaussianPoint d := by
  calc
    _ = ∫x : Fin d → ℝ,((sqRadius x-1)*χ (sqRadius x)-
        (2/(d : ℝ))*sqRadius x*deriv χ (sqRadius x))*f (ψ (sqRadius x)) ∂gaussianPoint d := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hψeq (sqRadius x)]
    _ = (2/(d : ℝ))*(∫x : Fin d → ℝ,sqRadius x*χ (sqRadius x)*
        deriv (fun t=>f (ψ t)) (sqRadius x) ∂gaussianPoint d) :=
      integral_radial_cutoff_stein hd χ (fun t=>f (ψ t)) hχ hχsupp (hf.comp hψ)
    _ = _ := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      have hchain : deriv (fun t=>f (ψ t)) (sqRadius x)=
          deriv f (ψ (sqRadius x))*deriv ψ (sqRadius x) := by
        convert! deriv_comp (sqRadius x) ((hf.differentiable (by norm_num)).differentiableAt)
          ((hψ.differentiable (by norm_num)).differentiableAt) using 1
      rw [hchain]
      ring

end EllipsoidFitting.Graph.RadialGaussianStein

end

/-! ## `gaussian_concrete_stein` -/

section

open MeasureTheory Set
open scoped BigOperators Topology ContDiff

namespace EllipsoidFitting.Graph.RadialGaussianStein

/-- A bounded smooth replacement for the centered squared radius. It agrees
with the centered radius on the fixed annulus where the cutoff is one. -/
noncomputable def concreteRadialZeta (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  radialSteinCoefficient d (sqRadius x)

/-- The signed derivative factor in the exact scalar Stein identity. -/
noncomputable def concreteRadialEta (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  (2/(d : ℝ))*sqRadius x*compactRadialCutoff (sqRadius x)*
    deriv (radialSteinCoefficient d) (sqRadius x)

theorem concreteRadialZeta_continuous (d : ℕ) : Continuous (concreteRadialZeta d) :=
  (radialSteinCoefficient_contDiff d).continuous.comp continuous_sqRadius

theorem concreteRadialEta_continuous (d : ℕ) : Continuous (concreteRadialEta d) := by
  exact (((continuous_const.mul continuous_sqRadius).mul
    (compactRadialCutoff_contDiff.continuous.comp continuous_sqRadius)).mul
    (((radialSteinCoefficient_contDiff d).continuous_deriv (by simp)).comp
      continuous_sqRadius))

theorem concreteRadialZeta_measurable (d : ℕ) : Measurable (concreteRadialZeta d) :=
  (concreteRadialZeta_continuous d).measurable

theorem concreteRadialEta_measurable (d : ℕ) : Measurable (concreteRadialEta d) :=
  (concreteRadialEta_continuous d).measurable

theorem concreteRadialZeta_hasCompactSupport (d : ℕ) :
    HasCompactSupport (concreteRadialZeta d) :=
  HasCompactSupport.comp_sqRadius (radialSteinCoefficient_hasCompactSupport d)

theorem concreteRadialEta_hasCompactSupport (d : ℕ) :
    HasCompactSupport (concreteRadialEta d) := by
  exact (HasCompactSupport.comp_sqRadius
    compactRadialCutoff_hasCompactSupport).mul_left.mul_right

theorem concreteRadialZeta_eq_centered (d : ℕ) {x : Fin d → ℝ}
    (hx : sqRadius x ∈ Icc (1/2 : ℝ) 2) :
    concreteRadialZeta d x = sqRadius x-1 :=
  radialSteinCoefficient_eq_centered d hx

theorem concreteRadialEta_eq_twice_radius_div (d : ℕ) {x : Fin d → ℝ}
    (hx : sqRadius x ∈ Icc (1/2 : ℝ) 2) :
    concreteRadialEta d x = 2*sqRadius x/(d : ℝ) := by
  rw [concreteRadialEta,compactRadialCutoff_eq_one hx,
    deriv_radialSteinCoefficient_eq_one d hx]
  ring

theorem integrable_concreteRadialZeta_test (d : ℕ) (f : ℝ → ℝ)
    (hf : Continuous f) :
    Integrable (fun x : Fin d → ℝ=>concreteRadialZeta d x*
      f (concreteRadialZeta d x)) (gaussianPoint d) :=
  ((concreteRadialZeta_continuous d).mul
    (hf.comp (concreteRadialZeta_continuous d))).integrable_of_hasCompactSupport
      (concreteRadialZeta_hasCompactSupport d).mul_right

theorem integrable_concreteRadialEta_test (d : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) :
    Integrable (fun x : Fin d → ℝ=>concreteRadialEta d x*
      deriv f (concreteRadialZeta d x)) (gaussianPoint d) :=
  ((concreteRadialEta_continuous d).mul
    ((hf.continuous_deriv le_rfl).comp
      (concreteRadialZeta_continuous d))).integrable_of_hasCompactSupport
        (concreteRadialEta_hasCompactSupport d).mul_right

/-- Exact Stein identity on the actual Gaussian row. Compact support of the
cutoff supplies integrability for every C¹ scalar test. -/
theorem integral_concreteRadialStein (d : ℕ) (hd : 0< d) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) :
    (∫x : Fin d → ℝ,concreteRadialZeta d x*f (concreteRadialZeta d x)
      ∂gaussianPoint d)=
    ∫x : Fin d → ℝ,concreteRadialEta d x*deriv f (concreteRadialZeta d x)
      ∂gaussianPoint d := by
  exact integral_radial_cutoff_composed_stein hd compactRadialCutoff
    (radialSteinCoefficient d) (compactRadialCutoff_contDiff.of_le (by simp))
    compactRadialCutoff_hasCompactSupport
    ((radialSteinCoefficient_contDiff d).of_le (by simp)) (fun _=>rfl) f hf

/-- Dimension-independent bounds for the concrete pair. The derivative factor
is signed; only its absolute value is used in the matrix moment estimate. -/
theorem exists_concreteRadialStein_uniform_bounds :
    ∃B K : ℝ, 0< B ∧ 0< K ∧ ∀d : ℕ, 1≤ d → ∀x : Fin d → ℝ,
      |concreteRadialZeta d x|≤ B ∧ |concreteRadialEta d x|≤ K/(d : ℝ) := by
  obtain ⟨B,K,hB,hK,hbound⟩ := exists_radialSteinCoefficient_uniform_bounds
  refine ⟨B,K,hB,hK,?_⟩
  intro d hd x
  exact ⟨(hbound d hd (sqRadius x)).1,(hbound d hd (sqRadius x)).2.2⟩

/-- The complete scalar input package for the bounded Stein pair construction.
No conditioning or radial event is used in the expectation identity. -/
theorem concreteRadialStein_package :
    ∃B K : ℝ, 0< B ∧ 0< K ∧ ∀d : ℕ, 1≤ d →
      Measurable (concreteRadialZeta d) ∧ Measurable (concreteRadialEta d) ∧
      (∀x : Fin d → ℝ, |concreteRadialZeta d x|≤ B ∧
        |concreteRadialEta d x|≤ K/(d : ℝ)) ∧
      ∀(f : ℝ → ℝ), ContDiff ℝ 1 f →
        Integrable (fun x : Fin d → ℝ=>concreteRadialZeta d x*
          f (concreteRadialZeta d x)) (gaussianPoint d) ∧
        Integrable (fun x : Fin d → ℝ=>concreteRadialEta d x*
          deriv f (concreteRadialZeta d x)) (gaussianPoint d) ∧
        (∫x : Fin d → ℝ,concreteRadialZeta d x*f (concreteRadialZeta d x)
          ∂gaussianPoint d)=
        ∫x : Fin d → ℝ,concreteRadialEta d x*deriv f (concreteRadialZeta d x)
          ∂gaussianPoint d := by
  obtain ⟨B,K,hB,hK,hbound⟩ := exists_concreteRadialStein_uniform_bounds
  refine ⟨B,K,hB,hK,?_⟩
  intro d hd
  refine ⟨concreteRadialZeta_measurable d,concreteRadialEta_measurable d,
    hbound d hd,?_⟩
  intro f hf
  exact ⟨integrable_concreteRadialZeta_test d f hf.continuous,
    integrable_concreteRadialEta_test d f hf,
    integral_concreteRadialStein d (by omega) f hf⟩

end EllipsoidFitting.Graph.RadialGaussianStein

end
