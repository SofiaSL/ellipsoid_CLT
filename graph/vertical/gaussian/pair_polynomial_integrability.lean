import graph.vertical.gaussian.chaos_closure
import Mathlib.Algebra.MvPolynomial.Monad
import graph.vertical.gaussian.linear_hilbert_moment

/-!
# Pair polynomial integrability

This module collects the following parts, each in its own section:

- `mehler_chaos`
- `creation_mehler`
- `pair_rotation`
- `pair_polynomial_integrability`
-/

/-! ## `mehler_chaos` -/

section

open Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.GaussianMehler
variable {σ : Type*} [Fintype σ]

noncomputable def affineSubstitute (t s : ℝ) (x : σ→ℝ) :
    MvPolynomial σ ℝ→ₐ[ℝ]MvPolynomial σ ℝ :=
  MvPolynomial.bind₁ (fun i=>MvPolynomial.C (t*x i)+MvPolynomial.C s*MvPolynomial.X i)

omit [Fintype σ] in
theorem affineSubstitute_eval (t s : ℝ) (x y : σ→ℝ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.eval y (affineSubstitute t s x P)=
      MvPolynomial.eval (fun i=>t*x i+s*y i) P := by
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) y
    (MvPolynomial.bind₁ (fun i=>MvPolynomial.C (t*x i)+MvPolynomial.C s*MvPolynomial.X i) P)=_
  rw [MvPolynomial.eval₂Hom_bind₁]
  simp only [map_add,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.id_apply]
  rfl

theorem integrable_shiftedPolynomial (ν : NNReal) (P : MvPolynomial σ ℝ)
    (t s : ℝ) (x : σ→ℝ) :
    Integrable (fun y : σ→ℝ=>MvPolynomial.eval (fun i=>t*x i+s*y i) P)
      (GaussianLinearHilbertMoment.iidGaussian σ ν) := by
  simpa only [affineSubstitute_eval] using
    EllipsoidFitting.Graph.GaussianLinearHilbertMoment.integrable_iid_polynomial_eval ν (affineSubstitute t s x P)

theorem integrable_coordinate_shiftedPolynomial (ν : NNReal) (P : MvPolynomial σ ℝ)
    (t s : ℝ) (x : σ→ℝ) (i : σ) :
    Integrable (fun y : σ→ℝ=>y i*MvPolynomial.eval (fun j=>t*x j+s*y j) P)
      (GaussianLinearHilbertMoment.iidGaussian σ ν) := by
  have hf : (fun y : σ→ℝ=>MvPolynomial.eval y (MvPolynomial.X i*affineSubstitute t s x P))=
      fun y=>y i*MvPolynomial.eval (fun j=>t*x j+s*y j) P := by
    funext y
    rw [map_mul,MvPolynomial.eval_X,affineSubstitute_eval]
  rw [←hf]
  exact EllipsoidFitting.Graph.GaussianLinearHilbertMoment.integrable_iid_polynomial_eval ν (MvPolynomial.X i*affineSubstitute t s x P)

noncomputable def noiseAverage (ν : NNReal) (t s : ℝ) (x : σ→ℝ) :
    MvPolynomial σ ℝ→ₗ[ℝ]ℝ where
  toFun P:=∫y : σ→ℝ,MvPolynomial.eval (fun i=>t*x i+s*y i) P ∂GaussianLinearHilbertMoment.iidGaussian σ ν
  map_add' P Q:=by
    simp only [map_add]
    exact integral_add (integrable_shiftedPolynomial ν P t s x)
      (integrable_shiftedPolynomial ν Q t s x)
  map_smul' c P:=by
    simp only [MvPolynomial.smul_eval,smul_eq_mul,RingHom.id_apply]
    exact integral_const_mul c _

noncomputable def noiseFirstAverage (ν : NNReal) (t s : ℝ) (x : σ→ℝ) (i : σ) :
    MvPolynomial σ ℝ→ₗ[ℝ]ℝ where
  toFun P:=∫y : σ→ℝ,y i*MvPolynomial.eval (fun j=>t*x j+s*y j) P ∂GaussianLinearHilbertMoment.iidGaussian σ ν
  map_add' P Q:=by
    simp only [map_add,mul_add]
    exact integral_add (integrable_coordinate_shiftedPolynomial ν P t s x i)
      (integrable_coordinate_shiftedPolynomial ν Q t s x i)
  map_smul' c P:=by
    simp only [MvPolynomial.smul_eval,smul_eq_mul,RingHom.id_apply]
    calc
      _=∫y : σ→ℝ,c*(y i*MvPolynomial.eval (fun j=>t*x j+s*y j) P)
          ∂GaussianLinearHilbertMoment.iidGaussian σ ν :=by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
      _=_:=integral_const_mul c _

/-- The Mehler eigenvalue is proved on the actual Hermite span, rather
than assumed as a premise about an arbitrary source. -/
theorem integral_chaos (d D : ℕ) (P : MvPolynomial σ ℝ)
    (hP : P∈chaosSubmodule d D) (x : σ→ℝ) (t s : ℝ) (ht : t^2+s^2=1) :
    (∫y : σ→ℝ,MvPolynomial.eval (fun i=>t*x i+s*y i) P
      ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹)=t^D*MvPolynomial.eval x P := by
  let L : MvPolynomial σ ℝ→ₗ[ℝ]ℝ:=noiseAverage (d : NNReal)⁻¹ t s x-
    t^D •(MvPolynomial.aeval x).toLinearMap
  have hspan : chaosSubmodule (σ:=σ) d D≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro Q ⟨n,hn,rfl⟩
    change (∫y : σ→ℝ,MvPolynomial.eval (fun i=>t*x i+s*y i) (hermiteTensorPolynomial d n)
      ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹)-t^D*MvPolynomial.eval x (hermiteTensorPolynomial d n)=0
    rw [integral_hermiteTensor d n x t s ht,hn]
    ring
  have h:=LinearMap.mem_ker.mp (hspan hP)
  change (∫y : σ→ℝ,MvPolynomial.eval (fun i=>t*x i+s*y i) P
    ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹)-t^D*MvPolynomial.eval x P=0 at h
  exact sub_eq_zero.mp h

/-- Exact noise first moment on every actual homogeneous Hermite source. -/
theorem integral_coordinate_chaos (d D : ℕ) (P : MvPolynomial σ ℝ)
    (hP : P∈chaosSubmodule d D) (x : σ→ℝ) (i : σ)
    (t s : ℝ) (ht : t^2+s^2=1) :
    (∫y : σ→ℝ,y i*MvPolynomial.eval (fun j=>t*x j+s*y j) P
      ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹)=
      (d : ℝ)⁻¹*s*t^(D-1)*MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
  let L : MvPolynomial σ ℝ→ₗ[ℝ]ℝ:=noiseFirstAverage (d : NNReal)⁻¹ t s x i-
    ((d : ℝ)⁻¹*s*t^(D-1)) •
      ((MvPolynomial.aeval x).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap)
  have hspan : chaosSubmodule (σ:=σ) d D≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro Q ⟨n,hn,rfl⟩
    change (∫y : σ→ℝ,y i*MvPolynomial.eval (fun j=>t*x j+s*y j) (hermiteTensorPolynomial d n)
      ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹)-
      (d : ℝ)⁻¹*s*t^(D-1)*MvPolynomial.eval x (MvPolynomial.pderiv i (hermiteTensorPolynomial d n))=0
    rw [integral_coordinate_hermiteTensor d n x i t s ht,hn]
    ring
  have h:=LinearMap.mem_ker.mp (hspan hP)
  change (∫y : σ→ℝ,y i*MvPolynomial.eval (fun j=>t*x j+s*y j) P
    ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹)-
    (d : ℝ)⁻¹*s*t^(D-1)*MvPolynomial.eval x (MvPolynomial.pderiv i P)=0 at h
  exact sub_eq_zero.mp h

end EllipsoidFitting.Graph.GaussianMehler

end

/-! ## `creation_mehler` -/

section

open Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.GaussianMehler
variable {σ : Type*} [Fintype σ]

theorem integrable_rotated_coordinate_shiftedPolynomial (ν : NNReal)
    (P : MvPolynomial σ ℝ) (t s : ℝ) (x : σ→ℝ) (i : σ) :
    Integrable (fun y : σ→ℝ=>(s*x i-t*y i)*MvPolynomial.eval (fun j=>t*x j+s*y j) P)
      (GaussianLinearHilbertMoment.iidGaussian σ ν) := by
  have h:=((integrable_shiftedPolynomial ν P t s x).const_mul (s*x i)).sub
    ((integrable_coordinate_shiftedPolynomial ν P t s x i).const_mul t)
  apply h.congr
  filter_upwards [] with y
  simp only [Pi.sub_apply]
  ring

/-- The weighted Mehler identity is the exact Gaussian creation operator;
its derivative term includes all derivatives of the actual original source. -/
theorem integral_rotated_coordinate_chaos (d D : ℕ) (P : MvPolynomial σ ℝ)
    (hP : P∈chaosSubmodule d D) (x : σ→ℝ) (i : σ)
    (t s : ℝ) (ht : t^2+s^2=1) :
    (∫y : σ→ℝ,(s*x i-t*y i)*MvPolynomial.eval (fun j=>t*x j+s*y j) P
      ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹)=
      s*t^D*MvPolynomial.eval x (creationOperator d i P) := by
  have he : (fun y : σ→ℝ=>(s*x i-t*y i)*MvPolynomial.eval (fun j=>t*x j+s*y j) P)=
      fun y=>s*x i*MvPolynomial.eval (fun j=>t*x j+s*y j) P-
        t*(y i*MvPolynomial.eval (fun j=>t*x j+s*y j) P) := by funext y;ring
  rw [he,integral_sub
    ((integrable_shiftedPolynomial (d : NNReal)⁻¹ P t s x).const_mul (s*x i))
    ((integrable_coordinate_shiftedPolynomial (d : NNReal)⁻¹ P t s x i).const_mul t),
    integral_const_mul,integral_const_mul,integral_chaos d D P hP x t s ht,
    integral_coordinate_chaos d D P hP x i t s ht,creationOperator_eval]
  cases D with
  | zero =>
    rw [pderiv_eq_zero_of_chaos_zero d P hP i,map_zero]
    simp only [pow_zero,mul_one,mul_zero,sub_zero]
    ring
  | succ n =>
    simp only [Nat.add_sub_cancel,pow_succ]
    ring

/-- Simultaneous Hilbert-coordinate creation, before any norm estimate. -/
theorem integral_sum_rotated_coordinate_chaos (d D : ℕ)
    (P : σ→ MvPolynomial σ ℝ) (hP : ∀i,P i∈chaosSubmodule d D)
    (x : σ→ℝ) (t s : ℝ) (ht : t^2+s^2=1) :
    (∫y : σ→ℝ,∑i : σ,(s*x i-t*y i)*MvPolynomial.eval (fun j=>t*x j+s*y j) (P i)
      ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹)=
      s*t^D*MvPolynomial.eval x (∑i : σ,creationOperator d i (P i)) := by
  rw [integral_finsetSum _ (fun i _=>
    integrable_rotated_coordinate_shiftedPolynomial (d : NNReal)⁻¹ (P i) t s x i)]
  simp_rw [integral_rotated_coordinate_chaos d D _ (hP _) x _ t s ht]
  rw [map_sum,Finset.mul_sum]

end EllipsoidFitting.Graph.GaussianMehler

end

/-! ## `pair_rotation` -/

section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianMehler
open ProjectedIdentityRotation
variable {σ : Type*} [Fintype σ]

noncomputable def twoCopyRotation (t s : ℝ) (ht : t^2+s^2=1) : Rotation 2 :=
  ⟨!![t,s;s,-t],by
    apply (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
      nlinarith [ht]⟩

/-- The same orthogonal two-copy map at arbitrary variance. -/
theorem coordinateGaussian_finTwo_map_rotate (ν : NNReal) (U : Rotation 2) :
    (GaussianLinearHilbertMoment.iidGaussian (Fin 2) ν).map (rotatePoint U)=GaussianLinearHilbertMoment.iidGaussian (Fin 2) ν := by
  rw [EllipsoidFitting.Graph.GaussianLinearHilbertMoment.iidGaussian_eq_map_sqrt (Fin 2) ν]
  calc
    _=((GaussianLinearHilbertMoment.iidGaussian (Fin 2) 1).map (rotatePoint U)).map
        (fun x : Fin 2→ℝ=>Real.sqrt (ν : ℝ) •x) := by
      rw [Measure.map_map (measurable_rotatePoint U) (by fun_prop),
        Measure.map_map (by fun_prop) (measurable_rotatePoint U)]
      congr 1
      funext x
      exact Matrix.mulVec_smul (U : Mat 2) (Real.sqrt (ν : ℝ)) x
    _=_:=by unfold GaussianLinearHilbertMoment.iidGaussian;rw [standardPoint_map_rotate]

def scalarPairRotate (t s : ℝ) (p : ℝ×ℝ) : ℝ×ℝ :=
  (t*p.1+s*p.2,s*p.1-t*p.2)

theorem scalarPairRotate_involutive (t s : ℝ) (ht : t^2+s^2=1) :
    Function.Involutive (scalarPairRotate t s) := by
  rintro ⟨x,y⟩
  apply Prod.ext
  · change t*(t*x+s*y)+s*(s*x-t*y)=x
    calc
      _=(t^2+s^2)*x:=by ring
      _=x:=by rw [ht,one_mul]
  · change s*(t*x+s*y)-t*(s*x-t*y)=y
    calc
      _=(t^2+s^2)*y:=by ring
      _=y:=by rw [ht,one_mul]

noncomputable def scalarPairRotateEquiv (t s : ℝ) (ht : t^2+s^2=1) :
    (ℝ×ℝ)≃ᵐ(ℝ×ℝ) where
  toFun:=scalarPairRotate t s
  invFun:=scalarPairRotate t s
  left_inv:=scalarPairRotate_involutive t s ht
  right_inv:=scalarPairRotate_involutive t s ht
  measurable_toFun:=by change Measurable (scalarPairRotate t s);unfold scalarPairRotate;fun_prop
  measurable_invFun:=by change Measurable (scalarPairRotate t s);unfold scalarPairRotate;fun_prop

theorem scalarPairRotate_measurePreserving (ν : NNReal) (t s : ℝ) (ht : t^2+s^2=1) :
    MeasurePreserving (scalarPairRotateEquiv t s ht)
      ((gaussianReal 0 ν).prod (gaussianReal 0 ν))
      ((gaussianReal 0 ν).prod (gaussianReal 0 ν)) := by
  have hp : MeasurePreserving (rotatePoint (twoCopyRotation t s ht))
      (GaussianLinearHilbertMoment.iidGaussian (Fin 2) ν) (GaussianLinearHilbertMoment.iidGaussian (Fin 2) ν) :=
    ⟨measurable_rotatePoint _,coordinateGaussian_finTwo_map_rotate ν _⟩
  have he:=measurePreserving_finTwoArrow (gaussianReal 0 ν)
  have h:=he.comp (hp.comp he.symm)
  convert h using 1
  funext p
  apply Prod.ext
  · change t*p.1+s*p.2=(rotatePoint (twoCopyRotation t s ht)
      ((MeasurableEquiv.finTwoArrow : (Fin 2→ℝ)≃ᵐ(ℝ×ℝ)).symm p)) 0
    simp only [rotatePoint,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    rfl
  · change s*p.1-t*p.2=(rotatePoint (twoCopyRotation t s ht)
      ((MeasurableEquiv.finTwoArrow : (Fin 2→ℝ)≃ᵐ(ℝ×ℝ)).symm p)) 1
    simp only [rotatePoint,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    change s*p.1-t*p.2=s*p.1+(-t)*p.2
    ring

def pairRotate (t s : ℝ) (p : (σ→ℝ)×(σ→ℝ)) : (σ→ℝ)×(σ→ℝ) :=
  (fun i=>t*p.1 i+s*p.2 i,fun i=>s*p.1 i-t*p.2 i)

noncomputable def pairRotateEquiv (t s : ℝ) (ht : t^2+s^2=1) :
    ((σ→ℝ)×(σ→ℝ))≃ᵐ((σ→ℝ)×(σ→ℝ)) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ σ).symm.trans
    ((MeasurableEquiv.piCongrRight fun _ : σ=>scalarPairRotateEquiv t s ht).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ σ))

omit [Fintype σ] in
@[simp] theorem pairRotateEquiv_apply (t s : ℝ) (ht : t^2+s^2=1)
    (p : (σ→ℝ)×(σ→ℝ)) : pairRotateEquiv t s ht p=pairRotate t s p := rfl

/-- The two copies retain their original variance and product law. -/
theorem pairRotate_measurePreserving (ν : NNReal) (t s : ℝ) (ht : t^2+s^2=1) :
    MeasurePreserving (pairRotateEquiv (σ:=σ) t s ht)
      ((GaussianLinearHilbertMoment.iidGaussian σ ν).prod (GaussianLinearHilbertMoment.iidGaussian σ ν))
      ((GaussianLinearHilbertMoment.iidGaussian σ ν).prod (GaussianLinearHilbertMoment.iidGaussian σ ν)) := by
  have hE:=measurePreserving_arrowProdEquivProdArrow ℝ ℝ σ
    (fun _=>gaussianReal 0 ν) (fun _=>gaussianReal 0 ν)
  have hPi:=measurePreserving_pi
    (fun _ : σ=>(gaussianReal 0 ν).prod (gaussianReal 0 ν))
    (fun _ : σ=>(gaussianReal 0 ν).prod (gaussianReal 0 ν))
    (fun _=>scalarPairRotate_measurePreserving ν t s ht)
  exact hE.comp (hPi.comp hE.symm)

theorem integral_pairRotate (ν : NNReal) (t s : ℝ) (ht : t^2+s^2=1)
    (f : ((σ→ℝ)×(σ→ℝ))→ℝ) :
    (∫p,f (pairRotate t s p) ∂((GaussianLinearHilbertMoment.iidGaussian σ ν).prod (GaussianLinearHilbertMoment.iidGaussian σ ν)))=
      ∫p,f p ∂((GaussianLinearHilbertMoment.iidGaussian σ ν).prod (GaussianLinearHilbertMoment.iidGaussian σ ν)) :=
  (pairRotate_measurePreserving ν t s ht).integral_comp' f

end EllipsoidFitting.Graph.GaussianMehler

end

/-! ## `pair_polynomial_integrability` -/

section

open Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace EllipsoidFitting.Graph.GaussianCreationMoment
open GaussianMehler

variable {σ A : Type*} [Fintype σ] [Fintype A]

noncomputable def fieldEnergyPolynomial (H : σ → A → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ a : A, ∑ i : σ, H i a ^ 2

noncomputable def linearColumnPairPolynomial (H : σ → A → MvPolynomial σ ℝ) (a : A) :
    MvPolynomial (σ ⊕ σ) ℝ :=
  ∑ i : σ, MvPolynomial.X (Sum.inr i) * MvPolynomial.rename Sum.inl (H i a)

noncomputable def linearEnergyPairPolynomial (H : σ → A → MvPolynomial σ ℝ) :
    MvPolynomial (σ ⊕ σ) ℝ := ∑ a : A, linearColumnPairPolynomial H a ^ 2

def linearKernel (H : σ → A → MvPolynomial σ ℝ) (x y : σ → ℝ) (a : A) : ℝ :=
  ∑ i : σ, y i * MvPolynomial.eval x (H i a)

def rotatedKernel (H : σ → A → MvPolynomial σ ℝ) (t s : ℝ)
    (x y : σ → ℝ) (a : A) : ℝ :=
  ∑ i : σ, (s * x i - t * y i) *
    MvPolynomial.eval (fun j => t * x j + s * y j) (H i a)

noncomputable def rotatedColumnPolynomial (H : σ → A → MvPolynomial σ ℝ)
    (t s : ℝ) (x : σ → ℝ) (a : A) : MvPolynomial σ ℝ :=
  ∑ i : σ, (MvPolynomial.C (s * x i) - MvPolynomial.C t * MvPolynomial.X i) *
    affineSubstitute t s x (H i a)

@[simp] theorem eval_fieldEnergyPolynomial (H : σ → A → MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.eval x (fieldEnergyPolynomial H) =
      ∑ a : A, ∑ i : σ, MvPolynomial.eval x (H i a) ^ 2 := by
  simp only [fieldEnergyPolynomial, map_sum, map_pow]

omit [Fintype A] in
@[simp] theorem eval_linearColumnPairPolynomial (H : σ → A → MvPolynomial σ ℝ)
    (x y : σ → ℝ) (a : A) :
    MvPolynomial.eval (Sum.elim x y) (linearColumnPairPolynomial H a) = linearKernel H x y a := by
  simp only [linearColumnPairPolynomial, map_sum, map_mul, MvPolynomial.eval_X,
    Sum.elim_inr, MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inl, linearKernel]

@[simp] theorem eval_linearEnergyPairPolynomial (H : σ → A → MvPolynomial σ ℝ)
    (x y : σ → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (linearEnergyPairPolynomial H) =
      ∑ a : A, linearKernel H x y a ^ 2 := by
  simp only [linearEnergyPairPolynomial, map_sum, map_pow, eval_linearColumnPairPolynomial]

omit [Fintype A] in
@[simp] theorem eval_rotatedColumnPolynomial (H : σ → A → MvPolynomial σ ℝ)
    (t s : ℝ) (x y : σ → ℝ) (a : A) :
    MvPolynomial.eval y (rotatedColumnPolynomial H t s x a) = rotatedKernel H t s x y a := by
  simp only [rotatedColumnPolynomial, map_sum, map_mul, map_sub, MvPolynomial.eval_C,
    MvPolynomial.eval_X, affineSubstitute_eval, rotatedKernel]

/-- A polynomial on the two actual coordinate copies is integrable under
exactly their product Gaussian law. -/
theorem integrable_pairPolynomial (ν : NNReal) (P : MvPolynomial (σ ⊕ σ) ℝ) :
    Integrable (fun p : (σ → ℝ) × (σ → ℝ) => MvPolynomial.eval (Sum.elim p.1 p.2) P)
      ((GaussianLinearHilbertMoment.iidGaussian σ ν).prod (GaussianLinearHilbertMoment.iidGaussian σ ν)) := by
  have hm := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : σ ⊕ σ => gaussianReal 0 ν)
  exact hm.integrable_comp_of_integrable
    (GaussianLinearHilbertMoment.integrable_iid_polynomial_eval ν P)

theorem integrable_linearKernel_energy_pow (ν : NNReal)
    (H : σ → A → MvPolynomial σ ℝ) (q : ℕ) :
    Integrable (fun p : (σ → ℝ) × (σ → ℝ) => (∑ a : A, linearKernel H p.1 p.2 a ^ 2) ^ q)
      ((GaussianLinearHilbertMoment.iidGaussian σ ν).prod (GaussianLinearHilbertMoment.iidGaussian σ ν)) := by
  simpa only [map_pow, eval_linearEnergyPairPolynomial] using
    integrable_pairPolynomial ν (linearEnergyPairPolynomial H ^ q)

theorem integrable_rotatedKernel_energy_pow (ν : NNReal)
    (H : σ → A → MvPolynomial σ ℝ) (q : ℕ) (t s : ℝ) (ht : t ^ 2 + s ^ 2 = 1) :
    Integrable (fun p : (σ → ℝ) × (σ → ℝ) => (∑ a : A, rotatedKernel H t s p.1 p.2 a ^ 2) ^ q)
      ((GaussianLinearHilbertMoment.iidGaussian σ ν).prod (GaussianLinearHilbertMoment.iidGaussian σ ν)) := by
  exact (pairRotate_measurePreserving ν t s ht).integrable_comp_of_integrable
    (integrable_linearKernel_energy_pow ν H q)

theorem integral_rotatedKernel_energy_pow (ν : NNReal)
    (H : σ → A → MvPolynomial σ ℝ) (q : ℕ) (t s : ℝ) (ht : t ^ 2 + s ^ 2 = 1) :
    (∫ x, ∫ y, (∑ a : A, rotatedKernel H t s x y a ^ 2) ^ q
      ∂GaussianLinearHilbertMoment.iidGaussian σ ν ∂GaussianLinearHilbertMoment.iidGaussian σ ν) =
    ∫ x, ∫ y, (∑ a : A, linearKernel H x y a ^ 2) ^ q
      ∂GaussianLinearHilbertMoment.iidGaussian σ ν ∂GaussianLinearHilbertMoment.iidGaussian σ ν := by
  rw [integral_integral (integrable_rotatedKernel_energy_pow ν H q t s ht),
    integral_integral (integrable_linearKernel_energy_pow ν H q)]
  exact integral_pairRotate ν t s ht
    (fun p : (σ → ℝ) × (σ → ℝ) => (∑ a : A, linearKernel H p.1 p.2 a ^ 2) ^ q)

theorem integral_linearKernel_energy_pow_le (ν : NNReal)
    (H : σ → A → MvPolynomial σ ℝ) (q : ℕ) :
    (∫ x, ∫ y, (∑ a : A, linearKernel H x y a ^ 2) ^ q
      ∂GaussianLinearHilbertMoment.iidGaussian σ ν ∂GaussianLinearHilbertMoment.iidGaussian σ ν) ≤
    ((2 * (q : ℝ)) ^ q * (ν : ℝ) ^ q) *
      ∫ x, MvPolynomial.eval x (fieldEnergyPolynomial H) ^ q ∂GaussianLinearHilbertMoment.iidGaussian σ ν := by
  have hi : Integrable (fun x =>
      GaussianLinearHilbertMoment.coefficientEnergy (fun i a => MvPolynomial.eval x (H i a)) ^ q)
      (GaussianLinearHilbertMoment.iidGaussian σ ν) := by
    simpa only [map_pow, eval_fieldEnergyPolynomial, GaussianLinearHilbertMoment.coefficientEnergy] using
      EllipsoidFitting.Graph.GaussianLinearHilbertMoment.integrable_iid_polynomial_eval ν (fieldEnergyPolynomial H ^ q)
  have h := GaussianLinearHilbertMoment.integral_conditional_hilbertEnergy_pow_le
    (GaussianLinearHilbertMoment.iidGaussian σ ν) ν (fun x i a => MvPolynomial.eval x (H i a)) q hi
  simpa only [GaussianLinearHilbertMoment.hilbertEnergy, GaussianLinearHilbertMoment.linearForm,
    GaussianLinearHilbertMoment.coefficientEnergy, GaussianLinearHilbertMoment.iidGaussian,
    GaussianLinearHilbertMoment.iidGaussian, linearKernel, eval_fieldEnergyPolynomial, mul_comm] using h

end EllipsoidFitting.Graph.GaussianCreationMoment

end
