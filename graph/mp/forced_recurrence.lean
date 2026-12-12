import graph.mp.inverse
import Mathlib.Algebra.BigOperators.Fin

/-!
# Forced recurrence

This module collects the following parts, each in its own section:

- `finite_jacobi_shift`: The genuine finite unilateral shift and its exact square-sum contractions. It is the lower bidiagonal factor of the finite MP Jacobi matrix; its boundary coordinate is retained.
- `finite_jacobi_window`: The finite Jacobi matrix has the true MP boundary diagonal. Its window follows from the actual unilateral shift, including its missing last coordinate, rather than from an assumed limiting spectral la
- `finite_jacobi_units`: Literal coordinate vectors and exact boundary/interior actions of finite MP Jacobi matrices. The top truncation is kept in every identity.
- `forced_recurrence`: Exact finite propagation of a forced MP recurrence
-/

/-! ## `finite_jacobi_shift` -/

section

/-! The genuine finite unilateral shift and its exact square-sum
contractions. It is the lower bidiagonal factor of the finite MP Jacobi
matrix; its boundary coordinate is retained. -/
open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpFiniteShift (N : ℕ) : Mat (N+1):=
  fun i j=>if i.val=j.val+1 then 1 else 0

 theorem mpFiniteShift_mulVec_zero (N : ℕ) (x : Fin (N+1) → ℝ) :
    ((mpFiniteShift N).mulVec x) 0=0:=by
  change (∑j : Fin (N+1),(if (0 : Fin (N+1)).val=j.val+1 then (1 : ℝ) else 0)*x j)=0
  apply Finset.sum_eq_zero
  intro j _
  have hj : ¬(0 : Fin (N+1)).val=j.val+1:=by simp only [Fin.val_zero];omega
  simp only [ite_eq_right hj,zero_mul]

 theorem mpFiniteShift_mulVec_succ (N : ℕ) (x : Fin (N+1) → ℝ) (i : Fin N) :
    ((mpFiniteShift N).mulVec x) i.succ=x i.castSucc:=by
  change (∑j : Fin (N+1),(if i.succ.val=j.val+1 then (1 : ℝ) else 0)*x j)=x i.castSucc
  rw [Finset.sum_eq_single i.castSucc]
  · simp only [Fin.val_succ,Fin.val_castSucc,ite_true,one_mul]
  · intro j _ hji
    have hj : ¬i.succ.val=j.val+1:=by
      intro he
      apply hji
      apply Fin.ext
      change j.val=i.val
      change i.val+1=j.val+1 at he
      omega
    simp only [ite_eq_right hj,zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

 theorem mpFiniteShift_transpose_mulVec_castSucc (N : ℕ) (x : Fin (N+1) → ℝ) (i : Fin N) :
    ((mpFiniteShift N).transpose.mulVec x) i.castSucc=x i.succ:=by
  change (∑j : Fin (N+1),(if j.val=i.castSucc.val+1 then (1 : ℝ) else 0)*x j)=x i.succ
  rw [Finset.sum_eq_single i.succ]
  · simp only [Fin.val_succ,Fin.val_castSucc,ite_true,one_mul]
  · intro j _ hji
    have hj : ¬j.val=i.castSucc.val+1:=by
      intro he
      exact hji (Fin.ext he)
    simp only [ite_eq_right hj,zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

 theorem mpFiniteShift_transpose_mulVec_last (N : ℕ) (x : Fin (N+1) → ℝ) :
    ((mpFiniteShift N).transpose.mulVec x) (Fin.last N)=0:=by
  change (∑j : Fin (N+1),(if j.val=(Fin.last N).val+1 then (1 : ℝ) else 0)*x j)=0
  apply Finset.sum_eq_zero
  intro j _
  have hj : ¬j.val=(Fin.last N).val+1:=by have h:=j.isLt;change ¬j.val=N+1;omega
  simp only [ite_eq_right hj,zero_mul]

 theorem mpFiniteShift_square_sum (N : ℕ) (x : Fin (N+1) → ℝ) :
    (((mpFiniteShift N).mulVec x) ⬝ᵥ ((mpFiniteShift N).mulVec x))=∑i : Fin N,(x i.castSucc)^2:=by
  rw [dotProduct,Fin.sum_univ_succ]
  simp only [mpFiniteShift_mulVec_zero,mpFiniteShift_mulVec_succ,zero_mul,zero_add,pow_two]

 theorem mpFiniteShift_transpose_square_sum (N : ℕ) (x : Fin (N+1) → ℝ) :
    (((mpFiniteShift N).transpose.mulVec x) ⬝ᵥ ((mpFiniteShift N).transpose.mulVec x))=∑i : Fin N,(x i.succ)^2:=by
  rw [dotProduct,Fin.sum_univ_castSucc]
  simp only [mpFiniteShift_transpose_mulVec_castSucc,mpFiniteShift_transpose_mulVec_last,zero_mul,add_zero,pow_two]

 theorem mpFiniteShift_square_sum_le (N : ℕ) (x : Fin (N+1) → ℝ) :
    (((mpFiniteShift N).mulVec x) ⬝ᵥ ((mpFiniteShift N).mulVec x)) ≤ x ⬝ᵥ x:=by
  rw [mpFiniteShift_square_sum,dotProduct,Fin.sum_univ_castSucc]
  simp only [←pow_two]
  exact le_add_of_nonneg_right (sq_nonneg _)

 theorem mpFiniteShift_transpose_square_sum_le (N : ℕ) (x : Fin (N+1) → ℝ) :
    (((mpFiniteShift N).transpose.mulVec x) ⬝ᵥ ((mpFiniteShift N).transpose.mulVec x)) ≤ x ⬝ᵥ x:=by
  rw [mpFiniteShift_transpose_square_sum,dotProduct,Fin.sum_univ_succ]
  simp only [←pow_two]
  exact le_add_of_nonneg_left (sq_nonneg _)

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `finite_jacobi_window` -/

section

/-! The finite Jacobi matrix has the true MP boundary diagonal. Its
window follows from the actual unilateral shift, including its missing
last coordinate, rather than from an assumed limiting spectral law. -/
open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpFiniteJacobiFactor (N : ℕ) (r : ℝ) : Mat (N+1) :=
  1+r • mpFiniteShift N

noncomputable def mpFiniteJacobi (N : ℕ) (γ : ℝ) : Mat (N+1) :=
  mpFiniteJacobiFactor N (Real.sqrt γ)*
    (mpFiniteJacobiFactor N (Real.sqrt γ)).transpose

 theorem mpFiniteJacobi_isSymm (N : ℕ) (γ : ℝ) :
    (mpFiniteJacobi N γ).IsSymm :=
  Matrix.isSymm_mul_transpose_self _

 theorem mpFiniteJacobiFactor_transpose_mulVec (N : ℕ) (r : ℝ)
    (x : Fin (N+1) → ℝ) :
    (mpFiniteJacobiFactor N r).transpose.mulVec x=
      x+r • (mpFiniteShift N).transpose.mulVec x:=by
  simp only [mpFiniteJacobiFactor,transpose_add,transpose_smul,transpose_one,
    add_mulVec,one_mulVec,smul_mulVec]

 theorem mpFiniteJacobi_quadratic (N : ℕ) {γ : ℝ} (hγ : 0≤γ)
    (x : Fin (N+1) → ℝ) :
    x ⬝ᵥ (mpFiniteJacobi N γ).mulVec x=
      x ⬝ᵥ x+2*Real.sqrt γ*(x ⬝ᵥ (mpFiniteShift N).transpose.mulVec x)+
        γ*((mpFiniteShift N).transpose.mulVec x ⬝ᵥ
          (mpFiniteShift N).transpose.mulVec x):=by
  unfold mpFiniteJacobi
  rw [←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,
    mpFiniteJacobiFactor_transpose_mulVec]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm ((mpFiniteShift N).transpose.mulVec x) x]
  have hh:=congrArg (fun z : ℝ=>z*((mpFiniteShift N).transpose.mulVec x ⬝ᵥ
    (mpFiniteShift N).transpose.mulVec x)) (Real.sq_sqrt hγ)
  nlinarith only [hh]

 theorem mpFiniteJacobi_window (N : ℕ) {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤1) :
    QFBound (mpFiniteJacobi N γ-(1+γ) • (1 : Mat (N+1))) (2*Real.sqrt γ):=by
  refine ⟨(mpFiniteJacobi_isSymm N γ).sub (Matrix.isSymm_one.smul _),?_⟩
  intro x
  let y:=(mpFiniteShift N).transpose.mulVec x
  let v:=x ⬝ᵥ x
  let u:=y ⬝ᵥ y
  let t:=x ⬝ᵥ y
  have huv : u≤ v:=mpFiniteShift_transpose_square_sum_le N x
  have hplus : 0≤ v+2*t+u:=by
    have hh : 0≤(x+y) ⬝ᵥ (x+y):=Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
    simpa only [add_dotProduct,dotProduct_add,dotProduct_comm y x,
      show x ⬝ᵥ x+ x ⬝ᵥ y+(x ⬝ᵥ y+y ⬝ᵥ y)=v+2*t+u by dsimp [v,u,t];ring] using hh
  have hminus : 0≤ v-2*t+u:=by
    have hh : 0≤(x-y) ⬝ᵥ (x-y):=Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
    simpa only [sub_dotProduct,dotProduct_sub,dotProduct_comm y x,
      show x ⬝ᵥ x- x ⬝ᵥ y-(x ⬝ᵥ y-y ⬝ᵥ y)=v-2*t+u by dsimp [v,u,t];ring] using hh
  have hr : 0≤ Real.sqrt γ:=Real.sqrt_nonneg _
  have hr1 : Real.sqrt γ≤1:=by nlinarith [Real.sq_sqrt hγ]
  have hγr : γ≤ Real.sqrt γ:=by nlinarith [Real.sq_sqrt hγ]
  have hupper:=mul_nonneg hr hminus
  have hlower:=mul_nonneg hr hplus
  have hgapUpper:=mul_nonneg (show 0≤ Real.sqrt γ+γ by positivity) (sub_nonneg.mpr huv)
  have hgapLower:=mul_nonneg (show 0≤ Real.sqrt γ-γ by linarith) (sub_nonneg.mpr huv)
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    mpFiniteJacobi_quadratic N hγ]
  change |v+2*Real.sqrt γ*t+γ*u-(1+γ)*v|≤2*Real.sqrt γ*v
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `finite_jacobi_units` -/

section

/-! Literal coordinate vectors and exact boundary/interior actions of
finite MP Jacobi matrices. The top truncation is kept in every identity. -/
open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpFiniteUnit (N n : ℕ) : Fin (N+1) → ℝ:=
  fun i=>if i.val=n then 1 else 0

 theorem mpFiniteShift_mulVec_unit (N n : ℕ) :
    (mpFiniteShift N).mulVec (mpFiniteUnit N n)=mpFiniteUnit N (n+1):=by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [mpFiniteShift_mulVec_zero]
    simp [mpFiniteUnit]
  · rw [mpFiniteShift_mulVec_succ]
    simp only [mpFiniteUnit,Fin.val_castSucc,Fin.val_succ,Nat.add_right_cancel_iff]

 theorem mpFiniteShift_transpose_mulVec_unit_zero (N : ℕ) :
    (mpFiniteShift N).transpose.mulVec (mpFiniteUnit N 0)=0:=by
  ext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · rw [mpFiniteShift_transpose_mulVec_last];rfl
  · rw [mpFiniteShift_transpose_mulVec_castSucc]
    simp [mpFiniteUnit]

 theorem mpFiniteShift_transpose_mulVec_unit_succ (N n : ℕ) (hn : n< N) :
    (mpFiniteShift N).transpose.mulVec (mpFiniteUnit N (n+1))=mpFiniteUnit N n:=by
  ext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · rw [mpFiniteShift_transpose_mulVec_last]
    simp only [mpFiniteUnit,Fin.val_last]
    rw [ite_eq_right (by omega)]
  · rw [mpFiniteShift_transpose_mulVec_castSucc]
    simp only [mpFiniteUnit,Fin.val_succ,Fin.val_castSucc,Nat.add_right_cancel_iff]

 theorem mpFiniteJacobi_mulVec_unit_zero (N : ℕ) (γ : ℝ) :
    (mpFiniteJacobi N γ).mulVec (mpFiniteUnit N 0)=
      mpFiniteUnit N 0+Real.sqrt γ • mpFiniteUnit N 1:=by
  unfold mpFiniteJacobi
  rw [←mulVec_mulVec,mpFiniteJacobiFactor_transpose_mulVec,
    mpFiniteShift_transpose_mulVec_unit_zero,smul_zero,add_zero]
  simp only [mpFiniteJacobiFactor,add_mulVec,one_mulVec,smul_mulVec,
    mpFiniteShift_mulVec_unit]

 theorem mpFiniteJacobi_mulVec_unit_succ (N n : ℕ) {γ : ℝ}
    (hγ : 0≤γ) (hn : n< N) :
    (mpFiniteJacobi N γ).mulVec (mpFiniteUnit N (n+1))=
      Real.sqrt γ • mpFiniteUnit N n+(1+γ) • mpFiniteUnit N (n+1)+
        Real.sqrt γ • mpFiniteUnit N (n+2):=by
  unfold mpFiniteJacobi
  rw [←mulVec_mulVec,mpFiniteJacobiFactor_transpose_mulVec,
    mpFiniteShift_transpose_mulVec_unit_succ N n hn]
  simp only [mpFiniteJacobiFactor,add_mulVec,one_mulVec,smul_mulVec,
    mulVec_add,mulVec_smul,mpFiniteShift_mulVec_unit]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hh:=congrArg (fun z : ℝ=>z*mpFiniteUnit N (n+1) i) (Real.sq_sqrt hγ)
  nlinarith only [hh]

 theorem mpFiniteUnit_dotProduct (N n k : ℕ) (hn : n≤ N) :
    mpFiniteUnit N n ⬝ᵥ mpFiniteUnit N k=if n=k then 1 else 0:=by
  have he : mpFiniteUnit N n=Pi.single (⟨n,by omega⟩ : Fin (N+1)) 1:=by
    ext i
    simp only [mpFiniteUnit,Pi.single_apply,Fin.ext_iff]
  rw [he,single_dotProduct,one_mul]
  rfl

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `forced_recurrence` -/

section

/-!
# Exact finite propagation of a forced MP recurrence

The propagator is the shifted MP orthogonal polynomial of the actual linear
operator.  The forcing is defined as the recurrence residual of the given
sequence, so the finite convolution is an identity rather than an assumed
recurrence or an estimate on its errors.
-/

open Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPForcedRecurrence

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def shiftedOperator (γ : ℝ) (T : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  T - (1 + γ) • LinearMap.id

noncomputable def propagator (γ : ℝ) (T : V →ₗ[ℝ] V) : ℕ → (V →ₗ[ℝ] V)
  | 0 => LinearMap.id
  | 1 => shiftedOperator γ T
  | n + 2 => (shiftedOperator γ T).comp (propagator γ T (n + 1)) -
      γ • propagator γ T n

@[simp] theorem propagator_zero (γ : ℝ) (T : V →ₗ[ℝ] V) :
    propagator γ T 0 = LinearMap.id := rfl

@[simp] theorem propagator_one (γ : ℝ) (T : V →ₗ[ℝ] V) :
    propagator γ T 1 = shiftedOperator γ T := rfl

theorem propagator_add_two_apply (γ : ℝ) (T : V →ₗ[ℝ] V) (n : ℕ) (x : V) :
    propagator γ T (n + 2) x =
      shiftedOperator γ T (propagator γ T (n + 1) x) - γ • propagator γ T n x := rfl

/-- Retain the orthogonal-polynomial operator rather than its absolute
coefficient sum. This is the cancellation needed at logarithmic cutoffs. -/
theorem propagator_eq_aeval (γ : ℝ) (T : V →ₗ[ℝ] V) (n : ℕ) :
    propagator γ T n = aeval T (MPInverse.mpOrthogonal γ n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Module.End.one_eq_id]
  | one =>
    simp only [propagator_one, MPInverse.mpOrthogonal_one, map_sub, aeval_X, aeval_C]
    apply LinearMap.ext
    intro x
    simp [shiftedOperator, Module.algebraMap_end_apply, add_smul]
  | more n ih₀ ih₁ =>
    rw [propagator, MPInverse.mpOrthogonal_add_two]
    simp only [map_sub, map_mul, aeval_X, aeval_C, ih₀, ih₁]
    apply LinearMap.ext
    intro x
    simp only [shiftedOperator, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      LinearMap.id_apply]

noncomputable def impulse (γ : ℝ) (T : V →ₗ[ℝ] V) : ℕ → (V →ₗ[ℝ] V)
  | 0 => 0
  | n + 1 => propagator γ T n

@[simp] theorem impulse_zero (γ : ℝ) (T : V →ₗ[ℝ] V) : impulse γ T 0 = 0 := rfl

@[simp] theorem impulse_succ (γ : ℝ) (T : V →ₗ[ℝ] V) (n : ℕ) :
    impulse γ T (n + 1) = propagator γ T n := rfl

theorem impulse_add_two_apply (γ : ℝ) (T : V →ₗ[ℝ] V) (n : ℕ) (x : V) :
    impulse γ T (n + 2) x =
      shiftedOperator γ T (impulse γ T (n + 1) x) - γ • impulse γ T n x := by
  cases n with
  | zero => simp
  | succ n => exact propagator_add_two_apply γ T n x

noncomputable def response (γ : ℝ) (T : V →ₗ[ℝ] V) (F : ℕ → V) (n : ℕ) : V :=
  ∑ r ∈ Finset.range n, impulse γ T (n - r) (F r)

@[simp] theorem response_zero (γ : ℝ) (T : V →ₗ[ℝ] V) (F : ℕ → V) :
    response γ T F 0 = 0 := by simp [response]

@[simp] theorem response_one (γ : ℝ) (T : V →ₗ[ℝ] V) (F : ℕ → V) :
    response γ T F 1 = F 0 := by simp [response]

/-- The exact convolution responds once to the next actual defect. -/
theorem response_add_two (γ : ℝ) (T : V →ₗ[ℝ] V) (F : ℕ → V) (n : ℕ) :
    response γ T F (n + 2) =
      shiftedOperator γ T (response γ T F (n + 1)) -
        γ • response γ T F n + F (n + 1) := by
  have htwo : n + 1 + 1 - n = 2 := by omega
  have hsplit : response γ T F (n + 2) =
      (∑ r ∈ Finset.range n, impulse γ T (n + 2 - r) (F r)) +
        shiftedOperator γ T (F n) + F (n + 1) := by
    simp only [response, show n + 2 = (n + 1) + 1 by omega,
      Finset.sum_range_succ, Nat.add_sub_cancel_left, htwo,
      impulse_succ, propagator_zero, propagator_one, LinearMap.id_apply]
  have hstep :
      (∑ r ∈ Finset.range n, impulse γ T (n + 2 - r) (F r)) =
        shiftedOperator γ T
          (∑ r ∈ Finset.range n, impulse γ T (n + 1 - r) (F r)) -
        γ • response γ T F n := by
    simp only [response, Finset.smul_sum]
    rw [map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hrn : r < n := Finset.mem_range.mp hr
    have h₂ : n + 2 - r = (n - r) + 2 := by omega
    have h₁ : n + 1 - r = (n - r) + 1 := by omega
    rw [h₂, h₁, impulse_add_two_apply]
  rw [hsplit, hstep]
  have hnext : response γ T F (n + 1) =
      (∑ r ∈ Finset.range n, impulse γ T (n + 1 - r) (F r)) + F n := by
    simp only [response, Finset.sum_range_succ, Nat.add_sub_cancel_left,
      impulse_succ, propagator_zero, LinearMap.id_apply]
  rw [hnext, map_add]
  abel

/-- The input defect at time zero records the actual initial condition. -/
noncomputable def forcing (γ : ℝ) (T : V →ₗ[ℝ] V) (g : ℕ → V) : ℕ → V
  | 0 => g 1 - shiftedOperator γ T (g 0)
  | n + 1 => g (n + 2) - shiftedOperator γ T (g (n + 1)) + γ • g n

/-- Every sequence is its homogeneous MP evolution plus the finite sum of
its actual residuals, with no recurrence assumption on that sequence. -/
theorem sequence_eq_propagator_add_response (γ : ℝ) (T : V →ₗ[ℝ] V)
    (g : ℕ → V) (n : ℕ) :
    g n = propagator γ T n (g 0) + response γ T (forcing γ T g) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [forcing]
  | more n ih₀ ih₁ =>
    rw [propagator_add_two_apply, response_add_two, forcing]
    rw [ih₀, ih₁, map_add]
    module

end EllipsoidFitting.Graph.MPForcedRecurrence

end
