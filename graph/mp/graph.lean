import graph.mp.inverse
import graph.mp.forced_recurrence

/-!
# Graph

This module collects the following parts, each in its own section:

- `graph_polynomial`: Finite MP graph polynomials and the joint kernel term
- `graph_forced_recurrence`: Exact finite forced recurrence with the graph MP initial condition
- `graph_forcing_primitive`: An exact alternating primitive of MP forcing
- `graph_spectral_bounds`: Spectral bounds for the genuine MP graph initial condition
- `graph_kernel_window_bound`: The genuine MP graph mode on the positive band and the kernel
- `graph_kernel_window`: The genuine graph polynomial on a positive MP window and its kernel
-/

/-! ## `graph_polynomial` -/

section

/-! # Finite MP graph polynomials and the joint kernel term

The graph sequence starts with X-γ. Its zero-eigenvalue contribution is
geometric and is retained together with the lifted inverse polynomial.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpGraphPolynomial (γ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => mpOrthogonal γ (n+1)+mpOrthogonal γ n

@[simp] theorem mpGraphPolynomial_zero (γ : ℝ) : mpGraphPolynomial γ 0=1 := rfl

theorem mpGraphPolynomial_succ (γ : ℝ) (n : ℕ) :
    mpGraphPolynomial γ (n+1)=mpOrthogonal γ (n+1)+mpOrthogonal γ n := rfl

@[simp] theorem mpGraphPolynomial_one (γ : ℝ) : mpGraphPolynomial γ 1=X-C γ := by
  rw [mpGraphPolynomial_succ,mpOrthogonal_one,mpOrthogonal_zero]
  simp only [map_add,map_one]
  ring

/-- The actual graph initial condition differs from the MP orthogonal one. -/
theorem mpGraphPolynomial_add_two (γ : ℝ) (n : ℕ) :
    mpGraphPolynomial γ (n+2)=
      (X-C (1+γ))*mpGraphPolynomial γ (n+1)-C γ*mpGraphPolynomial γ n := by
  cases n with
  | zero =>
    rw [mpGraphPolynomial_succ,mpGraphPolynomial_one,mpGraphPolynomial_zero,
      mpOrthogonal_add_two,mpOrthogonal_one,mpOrthogonal_zero]
    simp only [map_add,map_one]
    ring
  | succ n =>
    rw [mpGraphPolynomial_succ,mpGraphPolynomial_succ,mpGraphPolynomial_succ,
      mpOrthogonal_add_two γ (n+1),mpOrthogonal_add_two γ n]
    ring

/-- One inverse mode and the geometric kernel mode give the next graph mode. -/
theorem mpGraphPolynomial_step (γ : ℝ) (n : ℕ) :
    mpGraphPolynomial γ (n+1)=X*mpOrthogonal γ n-C γ*mpGraphPolynomial γ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mpGraphPolynomial_succ,mpGraphPolynomial_succ,mpOrthogonal_add_two]
    simp only [map_add,map_one]
    ring

/-- At zero the whole graph polynomial has the true geometric kernel value. -/
theorem mpGraphPolynomial_eval_zero (γ : ℝ) (n : ℕ) :
    (mpGraphPolynomial γ n).eval 0=(-γ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mpGraphPolynomial_step]
    simp only [eval_sub,eval_mul,eval_X,zero_mul,eval_C,zero_sub,ih,pow_succ]
    ring

noncomputable def mpGraphPartialSum (γ : ℝ) (L : ℕ) : ℝ[X] :=
  ∑ l ∈ Finset.range (L+1),(-1 : ℝ[X])^l*mpGraphPolynomial γ (l+1)

/-- Exact finite comparison with the inverse polynomial. No inverse on the
kernel of the lifted d×d operator is introduced or estimated separately. -/
theorem mpGraphPartialSum_identity (γ : ℝ) (L : ℕ) :
    (1-C γ)*mpGraphPartialSum γ L=
      X*mpInversePolynomial γ L-C γ-C γ*(-1 : ℝ[X])^L*mpGraphPolynomial γ (L+1) := by
  induction L with
  | zero =>
    simp [mpGraphPartialSum]
    ring
  | succ L ih =>
    have hS : mpGraphPartialSum γ (L+1)=mpGraphPartialSum γ L+
        (-1 : ℝ[X])^(L+1)*mpGraphPolynomial γ (L+2) := by
      exact Finset.sum_range_succ _ _
    rw [hS,mul_add,ih,mpInversePolynomial_succ,mul_add]
    rw [show L+2=(L+1)+1 by omega,mpGraphPolynomial_step γ (L+1),pow_succ]
    ring

/-- The finite graph sum equals the projected inverse correction and one
explicit endpoint term, throughout γ≠1. -/
theorem mpGraphPartialSum_eq (γ : ℝ) (hγ : γ ≠ 1) (L : ℕ) :
    mpGraphPartialSum γ L=
      C ((1-γ)⁻¹)*(X*mpInversePolynomial γ L-C γ)-
        C (γ/(1-γ))*(-1 : ℝ[X])^L*mpGraphPolynomial γ (L+1) := by
  have hne : (1-γ : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have h := mpGraphPartialSum_identity γ L
  have hc : C (1-γ)*C ((1-γ)⁻¹)=(1 : ℝ[X]) := by
    rw [← C_mul,mul_inv_cancel₀ hne,C_1]
  have hc' : C (1-γ)*C (γ/(1-γ))=C γ := by
    rw [← C_mul]
    congr 1
    field_simp
  apply (mul_left_cancel₀ (show C (1-γ) ≠ (0 : ℝ[X]) by exact C_ne_zero.mpr hne))
  rw [mul_sub,← mul_assoc,hc,one_mul,← mul_assoc,← mul_assoc,hc']
  simpa only [map_sub,map_one] using h

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `graph_forced_recurrence` -/

section

/-! # Exact finite forced recurrence with the graph MP initial condition

The leading previous-level term at time zero belongs to the graph polynomial,
not to the small forcing. Recurrence assumptions are required only through
the requested finite cutoff. No norm or probabilistic bound is assumed.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPForcedRecurrence

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem graphPolynomial_one_apply (γ : ℝ) (P : V →ₗ[ℝ] V) (y : V) :
    aeval P (MPInverse.mpGraphPolynomial γ 1) y=P y-γ • y := by
  rw [MPInverse.mpGraphPolynomial_one]
  simp only [map_sub,aeval_X,aeval_C,LinearMap.sub_apply,Module.algebraMap_end_apply]

theorem graphPolynomial_add_two_apply (γ : ℝ) (P : V →ₗ[ℝ] V) (n : ℕ) (y : V) :
    aeval P (MPInverse.mpGraphPolynomial γ (n+2)) y=
      shiftedOperator γ P (aeval P (MPInverse.mpGraphPolynomial γ (n+1)) y)-
        γ • aeval P (MPInverse.mpGraphPolynomial γ n) y := by
  rw [MPInverse.mpGraphPolynomial_add_two]
  simp only [map_sub,map_mul,aeval_X,aeval_C,LinearMap.sub_apply,
    Module.End.mul_apply,Module.algebraMap_end_apply,shiftedOperator,
    LinearMap.smul_apply,LinearMap.id_apply]

theorem graphPolynomial_two_apply (γ : ℝ) (P : V →ₗ[ℝ] V) (y : V) :
    aeval P (MPInverse.mpGraphPolynomial γ 2) y=
      shiftedOperator γ P (aeval P (MPInverse.mpGraphPolynomial γ 1) y)-γ • y := by
  simpa only [Nat.zero_add,MPInverse.mpGraphPolynomial_zero,map_one,
    Module.End.one_eq_id,LinearMap.id_apply] using graphPolynomial_add_two_apply γ P 0 y

private theorem graphPolynomial_succ_add_two_apply (γ : ℝ) (P : V →ₗ[ℝ] V)
    (n : ℕ) (y : V) :
    aeval P (MPInverse.mpGraphPolynomial γ (n+2+1)) y=
      shiftedOperator γ P (aeval P (MPInverse.mpGraphPolynomial γ (n+1+1)) y)-
        γ • aeval P (MPInverse.mpGraphPolynomial γ (n+1)) y := by
  simpa only [Nat.add_assoc] using graphPolynomial_add_two_apply γ P (n+1) y

/-- Extract the leading previous source at the initial step. The remaining
errors are propagated by orthogonal MP polynomials at their exact signs. -/
theorem sequence_eq_graphPolynomial_add_response (γ : ℝ) (P : V →ₗ[ℝ] V)
    (g : ℕ → V) (y i : V) (E : ℕ → V) (N : ℕ)
    (hzero : g 0=P y-γ • y+i)
    (hone : 1 ≤ N → g 1=shiftedOperator γ P (g 0)-γ • y+E 0)
    (hrec : ∀ r : ℕ,r+2 ≤ N →
      g (r+2)=shiftedOperator γ P (g (r+1))-γ • g r+E (r+1)) :
    g N=aeval P (MPInverse.mpGraphPolynomial γ (N+1)) y+
      propagator γ P N i+response γ P E N := by
  have hall : ∀ n : ℕ,n ≤ N →
      g n=aeval P (MPInverse.mpGraphPolynomial γ (n+1)) y+
        propagator γ P n i+response γ P E n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero =>
      intro _
      simp only [Nat.zero_add,hzero,graphPolynomial_one_apply,propagator_zero,response_zero,
        LinearMap.id_apply,add_zero]
    | one =>
      intro hn
      rw [hone hn,hzero,graphPolynomial_two_apply,graphPolynomial_one_apply,
        propagator_one,response_one]
      simp only [map_add]
      abel
    | more n ih₀ ih₁ =>
      intro hn
      rw [hrec n hn,ih₁ (by omega),ih₀ (by omega),
        graphPolynomial_succ_add_two_apply,propagator_add_two_apply,response_add_two]
      simp only [map_add]
      module
  exact hall N le_rfl

/-- The finite forcing formulation needs information only at r< N. Its
initial value explicitly contains the leading -γ source, rather than a
purported small collision residual. -/
theorem sequence_eq_graphPolynomial_add_response_of_forcing
    (γ : ℝ) (P : V →ₗ[ℝ] V) (g : ℕ → V) (y i : V) (E : ℕ → V) (N : ℕ)
    (hzero : g 0=P y-γ • y+i)
    (hforcing : ∀ r : ℕ,r < N →
      forcing γ P g r=if r=0 then -γ • y+E r else E r) :
    g N=aeval P (MPInverse.mpGraphPolynomial γ (N+1)) y+
      propagator γ P N i+response γ P E N := by
  apply sequence_eq_graphPolynomial_add_response γ P g y i E N hzero
  · intro hN
    have hf := hforcing 0 (by omega)
    simp only [forcing,ite_true] at hf
    calc
      g 1=(-γ • y+E 0)+shiftedOperator γ P (g 0) := sub_eq_iff_eq_add.mp hf
      _ = _ := by module
  · intro r hr
    have hf := hforcing (r+1) (by omega)
    simp only [forcing,show r+1 ≠ 0 by omega,ite_false] at hf
    rw [← hf]
    abel

end EllipsoidFitting.Graph.MPForcedRecurrence

end

/-! ## `graph_forcing_primitive` -/

section

/-! # An exact alternating primitive of MP forcing

The primitive retains all actual signs. Its convolution uses the graph MP
polynomials, whose zero mode is geometric, rather than incorrectly damping
an orthogonal MP propagator on its kernel. No size bound on the primitive
is asserted or assumed here.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPForcedRecurrence

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def forcingPrimitive (i : V) (E : ℕ → V) : ℕ → V
  | 0 => i
  | n+1 => E n-forcingPrimitive i E n

omit [Module ℝ V] in
@[simp] theorem forcingPrimitive_zero (i : V) (E : ℕ → V) :
    forcingPrimitive i E 0=i := rfl

omit [Module ℝ V] in
@[simp] theorem forcingPrimitive_succ (i : V) (E : ℕ → V) (n : ℕ) :
    forcingPrimitive i E (n+1)=E n-forcingPrimitive i E n := rfl

omit [Module ℝ V] in
theorem forcingPrimitive_pair (i : V) (E : ℕ → V) (n : ℕ) :
    forcingPrimitive i E (n+1)+forcingPrimitive i E n=E n := by
  rw [forcingPrimitive_succ]
  abel

theorem graphPolynomial_eq_propagator_add_impulse (γ : ℝ) (P : V →ₗ[ℝ] V) (n : ℕ) :
    aeval P (MPInverse.mpGraphPolynomial γ n)=propagator γ P n+impulse γ P n := by
  cases n with
  | zero => simp [MPInverse.mpGraphPolynomial_zero,Module.End.one_eq_id]
  | succ n =>
    rw [MPInverse.mpGraphPolynomial_succ,map_add,←propagator_eq_aeval,
      ←propagator_eq_aeval,impulse_succ]

noncomputable def primitiveGraphResponse (γ : ℝ) (P : V →ₗ[ℝ] V)
    (G : ℕ → V) (n : ℕ) : V :=
  ∑ j∈Finset.range (n+1),aeval P (MPInverse.mpGraphPolynomial γ (n-j)) (G j)

private theorem propagator_sum_shift (γ : ℝ) (P : V →ₗ[ℝ] V)
    (G : ℕ → V) (n : ℕ) :
    (∑ j∈Finset.range (n+1),propagator γ P (n-j) (G j))=
      propagator γ P n (G 0)+response γ P (fun r => G (r+1)) n := by
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  have hs : (∑ j∈Finset.range n,propagator γ P (n-(j+1)) (G (j+1)))=
      response γ P (fun r => G (r+1)) n := by
    unfold response
    apply Finset.sum_congr rfl
    intro j hj
    have hn := Finset.mem_range.mp hj
    have hd : n-j=(n-(j+1))+1 := by omega
    rw [hd,impulse_succ]
  rw [hs]
  abel

private theorem impulse_sum_extend (γ : ℝ) (P : V →ₗ[ℝ] V)
    (G : ℕ → V) (n : ℕ) :
    (∑ j∈Finset.range (n+1),impulse γ P (n-j) (G j))=response γ P G n := by
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self,impulse_zero,LinearMap.zero_apply,add_zero,response]

/-- Combining neighboring forcing values produces the graph initial
condition at every impulse, with all finite boundary terms retained. -/
theorem primitiveGraphResponse_eq_propagator_add_response (γ : ℝ) (P : V →ₗ[ℝ] V)
    (G : ℕ → V) (n : ℕ) :
    primitiveGraphResponse γ P G n=
      propagator γ P n (G 0)+response γ P (fun r => G (r+1)+G r) n := by
  have hadd : response γ P (fun r => G (r+1)+G r) n=
      response γ P (fun r => G (r+1)) n+response γ P G n := by
    simp only [response,map_add,Finset.sum_add_distrib]
  simp only [primitiveGraphResponse,graphPolynomial_eq_propagator_add_impulse,
    LinearMap.add_apply,Finset.sum_add_distrib]
  rw [propagator_sum_shift,impulse_sum_extend,hadd]
  abel

/-- This rewrites the actual U-response exactly. Estimating its new
primitive remains a separate graph-counting obligation. -/
theorem propagator_add_response_eq_graph_primitive (γ : ℝ) (P : V →ₗ[ℝ] V)
    (i : V) (E : ℕ → V) (n : ℕ) :
    propagator γ P n i+response γ P E n=
      primitiveGraphResponse γ P (forcingPrimitive i E) n := by
  have he : (fun r => forcingPrimitive i E (r+1)+forcingPrimitive i E r)=E := by
    funext r
    exact forcingPrimitive_pair i E r
  rw [primitiveGraphResponse_eq_propagator_add_response,forcingPrimitive_zero,he]

noncomputable def alternatingSourcePrefix (y : V) (g : ℕ → V) : ℕ → V
  | 0 => y
  | n+1 => g n-alternatingSourcePrefix y g n

omit [Module ℝ V] in
@[simp] theorem alternatingSourcePrefix_zero (y : V) (g : ℕ → V) :
    alternatingSourcePrefix y g 0=y := rfl

omit [Module ℝ V] in
@[simp] theorem alternatingSourcePrefix_succ (y : V) (g : ℕ → V) (n : ℕ) :
    alternatingSourcePrefix y g (n+1)=g n-alternatingSourcePrefix y g n := rfl

/-- For a genuine finite recurrence, the primitive is an explicit signed
combination of its actual sequence values, not a chosen small error. -/
theorem forcingPrimitive_eq_sequence_residual (γ : ℝ) (P : V →ₗ[ℝ] V)
    (g : ℕ → V) (y i : V) (E : ℕ → V) (N : ℕ)
    (hzero : g 0=P y-γ • y+i)
    (hforcing : ∀ r : ℕ,r< N →
      forcing γ P g r=if r=0 then -γ • y+E r else E r) :
    ∀ r : ℕ,r< N → forcingPrimitive i E (r+1)=
      g (r+1)-P (g r)+γ • g r+P (alternatingSourcePrefix y g r) := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hf := hforcing 0 hr
    simp only [forcing,ite_true] at hf
    have he : E 0=g 1-shiftedOperator γ P (g 0)+γ • y := by
      rw [hf]
      module
    have hi : i=g 0-P y+γ • y := by
      rw [hzero]
      module
    rw [forcingPrimitive_succ,forcingPrimitive_zero,he,hi,alternatingSourcePrefix_zero]
    change g 1-(P (g 0)-(1+γ) • g 0)+γ • y-(g 0-P y+γ • y)=
      g 1-P (g 0)+γ • g 0+P y
    simp only [add_smul,one_smul]
    module
  | succ r ih =>
    intro hr
    have hf := hforcing (r+1) hr
    simp only [forcing,show r+1≠0 by omega,ite_false] at hf
    rw [forcingPrimitive_succ,←hf,ih (by omega),alternatingSourcePrefix_succ]
    change (g (r+2)-(P (g (r+1))-(1+γ) • g (r+1))+γ • g r)-
      (g (r+1)-P (g r)+γ • g r+P (alternatingSourcePrefix y g r))=
      g (r+2)-P (g (r+1))+γ • g (r+1)+P (g r-alternatingSourcePrefix y g r)
    rw [map_sub]
    simp only [add_smul,one_smul]
    module

end EllipsoidFitting.Graph.MPForcedRecurrence

end

/-! ## `graph_spectral_bounds` -/

section

/-! # Spectral bounds for the genuine MP graph initial condition

The graph endpoint and the lifted inverse retain their exact common kernel
contribution. All estimates here are deterministic scalar polynomial facts.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative

theorem mpGraphPolynomial_eval_bound {γ R x : ℝ} (hγ : 0 < γ) (hR : 1 ≤ R)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*R) (n : ℕ) :
    |(mpGraphPolynomial γ (n+1)).eval x| ≤
      (((n+2 : ℕ) : ℝ)*(Real.sqrt γ*chebRatio R)+((n+1 : ℕ) : ℝ))*
        (Real.sqrt γ*chebRatio R)^n := by
  rw [mpGraphPolynomial_succ,eval_add]
  calc
    _ ≤ |(mpOrthogonal γ (n+1)).eval x|+|(mpOrthogonal γ n).eval x| := abs_add_le _ _
    _ ≤ ((n+1+1 : ℕ) : ℝ)*(Real.sqrt γ*chebRatio R)^(n+1)+
        ((n+1 : ℕ) : ℝ)*(Real.sqrt γ*chebRatio R)^n :=
      add_le_add (mpOrthogonal_eval_bound hγ hR hx (n+1))
        (mpOrthogonal_eval_bound hγ hR hx n)
    _ = _ := by rw [pow_succ]; push_cast; ring

/-- The endpoint of the actual graph recurrence has a geometric bound on
this fixed enlargement of the MP support. -/
theorem mpGraphPolynomial_uniform_eval_bound {γ x : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*(1001/1000 : ℝ)) (n : ℕ) :
    |(mpGraphPolynomial γ (n+1)).eval x| ≤
      2*((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n := by
  have hρ := mp_window_geometric_ratio hγ1
  have hρ1 : Real.sqrt γ*chebRatio (1001/1000 : ℝ) ≤ 1 := by linarith [hρ.2]
  have hcoef : ((n+2 : ℕ) : ℝ)*(Real.sqrt γ*chebRatio (1001/1000 : ℝ))+
      ((n+1 : ℕ) : ℝ) ≤ 2*((n+2 : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hρ1 (Nat.cast_nonneg (n+2) : (0 : ℝ) ≤ (n+2 : ℕ))
    push_cast at hmul ⊢
    linarith
  exact (mpGraphPolynomial_eval_bound (by linarith) (by norm_num) hx n).trans
    (mul_le_mul hcoef (pow_le_pow_left₀ hρ.1 hρ.2 n)
      (pow_nonneg hρ.1 n) (by positivity))

private theorem signed_kernel_endpoint (γ : ℝ) (n : ℕ) :
    (-1 : ℝ)^n*(-γ)^(n+1)=-(γ^(n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (-1 : ℝ),pow_succ (-γ) (n+1)]
    calc
      _ = γ*((-1 : ℝ)^n*(-γ)^(n+1)) := by ring
      _ = _ := by rw [ih,pow_succ]; ring

/-- The kernel contribution is a geometric remainder of the entire signed
sum, with no estimate of separate orthogonal modes. -/
theorem mpGraphPartialSum_eval_zero_error {γ : ℝ} (hγ : γ ≠ 1) (L : ℕ) :
    (mpGraphPartialSum γ L).eval 0+γ/(1-γ)=γ^(L+2)/(1-γ) := by
  have hne : (1-γ : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hi : (1-γ)*(mpGraphPartialSum γ L).eval 0 = -γ+γ^(L+2) := by
    calc
      _ = -γ-γ*((-1 : ℝ)^L*(-γ)^(L+1)) := by
        simpa only [eval_mul,eval_sub,eval_one,eval_C,eval_X,zero_mul,zero_sub,
          eval_pow,eval_neg,mpGraphPolynomial_eval_zero,mul_assoc] using
          congrArg (Polynomial.eval 0) (mpGraphPartialSum_identity γ L)
      _ = _ := by rw [signed_kernel_endpoint,pow_succ]; ring
  apply (eq_div_iff hne).mpr
  calc
    _ = (1-γ)*(mpGraphPartialSum γ L).eval 0+γ := by field_simp
    _ = _ := by linarith

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `graph_kernel_window_bound` -/

section

/-! # The genuine MP graph mode on the positive band and the kernel

The graph initial condition retains geometric decay at zero. Combining that
exact kernel value with the positive MP-window bound gives one spectral
estimate valid for the full lifted operator. No damping of the orthogonal
propagator is asserted.
-/

open Matrix Polynomial
open scoped Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInverse

/-- Both spectral branches have the same geometric graph-mode bound. -/
theorem mpGraphPolynomial_zero_or_window_eval_bound {γ x : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hx : x=0 ∨ |x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)) (n : ℕ) :
    |(mpGraphPolynomial γ (n+1)).eval x|≤
      2*((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n := by
  rcases hx with hx|hx
  · subst x
    have hγ0 : 0≤γ := by linarith
    rw [mpGraphPolynomial_eval_zero,abs_pow,abs_neg,abs_of_nonneg hγ0,pow_succ]
    calc
      _≤γ^n := by
        exact mul_le_of_le_one_right (pow_nonneg hγ0 n) (by linarith : γ≤1)
      _≤(15/16 : ℝ)^n := pow_le_pow_left₀ hγ0 (by linarith) n
      _≤2*((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n := by
        have hn : (1 : ℝ)≤2*((n+2 : ℕ) : ℝ) := by
          push_cast
          have hh := Nat.cast_nonneg (α := ℝ) n
          linarith
        exact le_mul_of_one_le_left (pow_nonneg (by norm_num : (0 : ℝ)≤15/16) n) hn
  · exact mpGraphPolynomial_uniform_eval_bound hγ hγ1 hx n

/-- Deterministic matrix transfer of the joint positive/kernel estimate.
Actual random spectral confinement remains a separate hypothesis to prove. -/
theorem norm_mpGraphPolynomial_le_of_zero_or_window {s : ℕ} {A : Mat s} {γ : ℝ}
    (hA : A.IsSymm) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hwindow : ∀ x∈spectrum ℝ A,x=0 ∨
      |x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)) (n : ℕ) :
    ‖aeval A (mpGraphPolynomial γ (n+1))‖≤
      2*((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n := by
  have hself : IsSelfAdjoint A := (isHermitian_iff_isSymm.mpr hA).isSelfAdjoint
  rw [←cfc_polynomial _ A hself]
  apply norm_cfc_le (by positivity)
  intro x hx
  simpa only [Real.norm_eq_abs] using
    mpGraphPolynomial_zero_or_window_eval_bound hγ hγ1 (hwindow x hx) n

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `graph_kernel_window` -/

section

/-! # The genuine graph polynomial on a positive MP window and its kernel

The zero mode belongs to the same geometric graph bound, unlike the
orthogonal propagator. No invertibility of an operator is needed.
-/

open Polynomial
namespace EllipsoidFitting.Graph.MPInverse

theorem mpGraphPolynomial_kernel_uniform_bound {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (n : ℕ) :
    |(mpGraphPolynomial γ (n+1)).eval 0| ≤
      2*((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n := by
  have hγ0 : 0 ≤ γ := by linarith
  rw [mpGraphPolynomial_eval_zero,abs_pow,abs_neg,abs_of_nonneg hγ0,pow_succ']
  have hp : γ^n ≤ (15/16 : ℝ)^n :=
    pow_le_pow_left₀ hγ0 (by linarith) n
  have hc : (1 : ℝ) ≤ 2*((n+2 : ℕ) : ℝ) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    linarith
  calc
    _ ≤ 1*(15/16 : ℝ)^n :=
      mul_le_mul (by linarith : γ ≤ 1) hp (pow_nonneg hγ0 n) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end EllipsoidFitting.Graph.MPInverse

end
