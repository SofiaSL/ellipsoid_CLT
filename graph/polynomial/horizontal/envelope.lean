import graph.polynomial.terminal_chain
import graph.polynomial.spectral_escape
import graph.offdiag.graph_terminal_decay
import graph.vertical.mp_collision_recurrence
import quantitative.polynomial

/-!
# Envelope

This module collects the following parts, each in its own section:

- `energy`: Empirical Gram matrix of the horizontal recurrence
- `envelope`: A simultaneous Frobenius bound for the horizontal recurrence
-/

/-! ## `energy` -/

section

/-! # Empirical Gram matrix of the horizontal recurrence

Moving the symmetric first level from one side of a Frobenius pairing to the
other gives a scalar recurrence along adjacent diagonals of the Gram matrix.
Its boundary values are exact because every positive injective level is traceless.
-/

open Matrix Filter MeasureTheory Topology Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.ProperRecursion
open OriginalEstimatesProof Quantitative

private theorem pair_bound {d : ℕ} (H E : Mat d) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hH : frobInner H H ≤ (d:ℝ)*M^2) (hE : ‖E‖ ≤ r) :
    |frobInner H E| ≤ (d:ℝ)*M*r := by
  have h := (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq E).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg E) hE 2) (Nat.cast_nonneg d))
  have hh := (CompressedLiftGram.frobInner_sq_le_self_mul_self H E).trans
    (mul_le_mul hH h (frobInner_self_nonneg _) (by positivity))
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; nlinarith only [hh])

private theorem frob_move_left {d : ℕ} (W A B : Mat d) (hs : W.IsSymm) :
    frobInner (W*A) B = frobInner A (W*B) := by simp only [frobInner, transpose_mul, hs.eq, Matrix.mul_assoc]

/-- Pairwise empirical orthogonality of two injective levels under a collision
bound and an envelope on their normalized Frobenius norms. -/
theorem horizontal_gram_close {d m N : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hH : ∀ j ≤ N, frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v) ≤ (d:ℝ)*M^2)
    (hc : ∀ s ∈ Finset.Ico 1 N, ‖semicircleCollision f s v‖ ≤ r)
    (i j : ℕ) (hij : i+j ≤ N) :
    |frobInner (horizontalRecurrenceLevel f i v) (horizontalRecurrenceLevel f j v) -
      (if i=j then (d:ℝ) else 0)| ≤ (2*(i:ℝ)*(j:ℝ))*((d:ℝ)*M*r) := by
  let H := fun j => horizontalRecurrenceLevel f j v
  let E := fun j => semicircleCollision f j v
  let g := fun i j => frobInner (H i) (H j)
  let e := (d:ℝ)*M*r
  have he : 0 ≤ e := by dsimp [e]; positivity
  have pair (a s : ℕ) (ha : a ≤ N) (hs : 1 ≤ s) (hs' : s < N) :
      |frobInner (H a) (E s)| ≤ e := pair_bound _ _ hM hr (hH _ ha) (hc _ (Finset.mem_Ico.mpr ⟨hs,hs'⟩))
  have hzero (n : ℕ) : g 0 n = (if n=0 then (d:ℝ) else 0) := by
    cases n with
    | zero => simp [g,H,frobInner_one_left]
    | succ n => simp only [g, H, horizontalRecurrenceLevel_zero, frobInner_one_left,
        horizontalRecurrenceLevel_pos f (Nat.succ_pos n), VerticalMPCollision.evaluateFramed_trace_eq_zero, Nat.succ_ne_zero, ite_false]
  have recurrence (a b : ℕ) (hh : a+b+3 ≤ N+1) :
      |(g (a+2) (b+1) - g (a+1) (b+2)) - (g (a+1) b - g a (b+1))| ≤ 2*e := by
    have h := frob_move_left (evaluate v f) (H (a+1)) (H (b+1)) (evaluate_isSymm f v)
    change frobInner (evaluate v f * horizontalRecurrenceLevel f (a+1) v) _ =
      frobInner _ (evaluate v f * horizontalRecurrenceLevel f (b+1) v) at h
    rw [horizontal_collision_recurrence, horizontal_collision_recurrence] at h
    simp only [frobInner_add_left, frobInner_add_right] at h
    have lhs : (g (a+2) (b+1) - g (a+1) (b+2)) - (g (a+1) b - g a (b+1)) =
        frobInner (H (a+1)) (E (b+1)) - frobInner (H (b+1)) (E (a+1)) := by
      rw [frobInner_comm (H (b+1)) (E (a+1))]
      dsimp only [g,H,E]; linarith only [h]
    rw [lhs]
    have h₁ := pair (a+1) (b+1) (by omega) (by omega) (by omega)
    have h₂ := pair (b+1) (a+1) (by omega) (by omega) (by omega)
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have shift (a n : ℕ) (hh : 2*a+n+2 ≤ N) :
      |(g (a+1) (a+1+n) - g a (a+2+n)) - (if n=0 then (d:ℝ) else 0)| ≤ 2*((a:ℝ)+1)*e := by
    induction a with
    | zero =>
      have hf := congrArg (frobInner (H 0)) (horizontal_collision_recurrence f n v)
      have hx := frob_move_left (evaluate v f) (H 0) (H (n+1)) (evaluate_isSymm f v)
      simp only [H,horizontalRecurrenceLevel_zero,mul_one] at hx
      simp only [H,horizontalRecurrenceLevel_zero,frobInner_add_right] at hf
      have heq : (g 1 (1+n) - g 0 (2+n)) - (if n=0 then (d:ℝ) else 0) = frobInner (H 0) (E (n+1)) := by
        rw [←hzero n]
        simp only [g,H,E,horizontalRecurrenceLevel_zero,horizontalRecurrenceLevel_one,Nat.add_comm 1 n,Nat.add_comm 2 n]
        linarith only [hx,hf]
      simpa only [Nat.cast_zero, zero_add,heq] using
        (show |(g 1 (1+n) - g 0 (2+n)) - (if n=0 then (d:ℝ) else 0)| ≤ 2*(0+1)*e by
          rw [heq]; linarith only [pair 0 (n+1) (by omega) (by omega) (by omega),he])
    | succ a ih =>
      have hrec := recurrence a (a+1+n) (by omega)
      have hprev := ih (by omega)
      have htri := abs_add_le
        ((g (a+2) (a+2+n) - g (a+1) (a+3+n)) - (g (a+1) (a+1+n) - g a (a+2+n)))
        ((g (a+1) (a+1+n) - g a (a+2+n)) - (if n=0 then (d:ℝ) else 0))
      simp only [sub_add_sub_cancel] at htri
      simp only [show a+1+n+1 = a+2+n by omega, show a+1+n+2 = a+3+n by omega] at hrec
      push_cast
      linarith only [htri,hrec,hprev]
  have upper (a n : ℕ) (hh : 2*a+n ≤ N) :
      |g a (a+n) - (if n=0 then (d:ℝ) else 0)| ≤ ((a:ℝ)*((a:ℝ)+1))*e := by
    induction a generalizing n with
    | zero => simp [hzero]
    | succ a ih =>
      have hp := ih (n+2) (by omega)
      simp only [show n+2 ≠ 0 by omega, ite_false, sub_zero, show a+(n+2)=a+2+n by omega] at hp
      have hs := shift a n (by omega)
      have ht := abs_add_le ((g (a+1) (a+1+n) - g a (a+2+n)) - (if n=0 then (d:ℝ) else 0)) (g a (a+2+n))
      rw [show ∀ x y z : ℝ, (x-y-z)+y=x-z by intros; ring] at ht
      push_cast
      nlinarith only [ht,hp,hs]
  have ordered (a n : ℕ) (hh : 2*a+n ≤ N) :
      |g a (a+n) - (if a=a+n then (d:ℝ) else 0)| ≤ (2*(a:ℝ)*(a+n:ℕ))*e := by
    simp only [show a=a+n ↔ n=0 by omega]
    apply (upper a n hh).trans
    apply mul_le_mul_of_nonneg_right _ he
    cases a with
    | zero => simp
    | succ a => push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) a]
  by_cases h : i ≤ j
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ordered i n (by omega)
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [frobInner_comm, mul_right_comm 2]
    simp only [show j+n=j ↔ j=j+n by omega]
    exact ordered j n (by omega)


private theorem frob_sum_left {ι : Type*} {d : ℕ} (s : Finset ι) (A : ι → Mat d) (Y : Mat d) :
    frobInner (∑ i ∈ s, A i) Y = ∑ i ∈ s, frobInner (A i) Y := by
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert i s hi ih => simp only [Finset.sum_insert hi, frobInner_add_left, ih]

private theorem frob_sum_right {ι : Type*} {d : ℕ} (s : Finset ι) (A : ι → Mat d) (Y : Mat d) :
    frobInner Y (∑ i ∈ s, A i) = ∑ i ∈ s, frobInner Y (A i) := by
  rw [frobInner_comm, frob_sum_left]
  exact Finset.sum_congr rfl fun _ _ => frobInner_comm _ _

/-- Finite error for the empirical energy of the complete nonlinear activation. -/
theorem activation_empirical_energy {d m K : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hH : ∀ j ≤ 2*(12*K+2), frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v) ≤ (d:ℝ)*M^2)
    (hc : ∀ s ∈ Finset.Ico 1 (2*(12*K+2)), ‖semicircleCollision f s v‖ ≤ r) :
    let D := 12*K+2
    let b := activationCoefficients K
    let A := evaluateFramed v (properHorizontalPolynomial b D f)
    |frobInner A A - (d:ℝ)*(∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val), b j.val^2)| ≤
      (d:ℝ)*(32*(D+1:ℕ)*M*r) := by
  let D := 12*K+2
  let S := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let b := fun j : Fin (D+1) => activationCoefficients K j.val
  let H := fun j : Fin (D+1) => horizontalRecurrenceLevel f j.val v
  let a := fun j : Fin (D+1) => (j.val:ℝ)*|b j|
  let g := fun i j : Fin (D+1) => frobInner (H i) (H j) - if i=j then (d:ℝ) else 0
  have hsum : (∑ j ∈ S, a j)^2 ≤ 16*(D+1:ℕ) := by
    have h₂ := activation_nonlinear_energy K (12*K+1)
    rw [show 2+(12*K+1) = D+1 by dsimp [D]; omega] at h₂
    have ha : ∑ j ∈ S, (a j)^2 ≤ 16 := by simpa only [a,b,mul_pow,sq_abs] using h₂
    have hcard : (S.card:ℝ) ≤ (D+1:ℕ) := by exact_mod_cast (show S.card ≤ D+1 by simpa only [Fintype.card_fin] using Finset.card_le_univ S)
    have hh := Finset.sum_mul_sq_le_sq_mul_sq S a (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hh
    exact hh.trans ((mul_le_mul ha hcard (Nat.cast_nonneg _) (by norm_num)).trans_eq (by ring))
  have hmode (j : Fin (D+1)) (hj : j ∈ S) : evaluateFramed v (properHorizontalChain f j.val) = H j :=
    (horizontalRecurrenceLevel_pos f (by have := (Finset.mem_filter.mp hj).2; omega) v).symm
  have hex : evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) D f) =
      ∑ j ∈ S, b j • H j := by
    rw [evaluate_properHorizontalPolynomial]
    exact Finset.sum_congr rfl fun j hj => congrArg (b j • ·) (hmode j hj)
  have herr (i j : Fin (D+1)) : |g i j| ≤ 2*(i.val:ℝ)*j.val*((d:ℝ)*M*r) := by
    have h := horizontal_gram_close f v hM hr hH hc i.val j.val (by have := i.isLt; have := j.isLt; dsimp [D] at *; omega)
    simpa only [g, H, Fin.ext_iff] using h
  have heq : frobInner (∑ j ∈ S, b j • H j) (∑ j ∈ S, b j • H j) - d * (∑ j ∈ S, b j^2) =
      ∑ i ∈ S, ∑ j ∈ S, (b i * b j) * g i j := by
    have hrsm (i j) : frobInner (H i) (b j • H j) = b j * frobInner (H i) (H j) := by
      rw [frobInner_comm, frobInner_smul_left, frobInner_comm]
    rw [frob_sum_left, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [g, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, hi, ite_true,
      frobInner_smul_left, frob_sum_right, hrsm, mul_assoc]
    ring
  dsimp only
  rw [hex, heq]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, |(b i*b j)*g i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, a i*(a j*(2*(d:ℝ)*M*r)) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left (herr i j) (abs_nonneg _)).trans_eq
      simp only [abs_mul,a]; ring
    _ = (∑ i ∈ S, a i)^2*(2*(d:ℝ)*M*r) := by
      simp only [←Finset.mul_sum, ←Finset.sum_mul]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)

/-- The first level is empirically orthogonal to the nonlinear horizontal source,
at the same tolerance as its squared energy. -/
theorem activation_empirical_mixed {d m K : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hH : ∀ j ≤ 2*(12*K+2), frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v) ≤ (d:ℝ)*M^2)
    (hc : ∀ s ∈ Finset.Ico 1 (2*(12*K+2)), ‖semicircleCollision f s v‖ ≤ r) :
    let D := 12*K+2
    let A := evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) D f)
    |frobInner (evaluate v f) A| ≤ (d:ℝ)*(32*(D+1:ℕ)*M*r) := by
  let D := 12*K+2
  let S := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let W := evaluate v f
  let H := fun j : Fin (D+1) => evaluateFramed v (properHorizontalChain f j.val)
  let b := fun j : Fin (D+1) => activationCoefficients K j.val
  have h₂ := activation_nonlinear_energy K (12*K+1)
  rw [show 2+(12*K+1) = D+1 by dsimp [D]; omega] at h₂
  dsimp only
  rw [evaluate_properHorizontalPolynomial, frob_sum_right]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hterm (j : Fin (D+1)) (hj : j ∈ S) : |frobInner W (b j • H j)| ≤ 8*((d:ℝ)*M*r) := by
    have hj2 := (Finset.mem_filter.mp hj).2
    have hcoef : ((j.val:ℝ)*|b j|)^2 ≤ 16 := by
      rw [mul_pow,sq_abs]
      exact (Finset.single_le_sum (f := fun j : Fin (D+1) => (j.val:ℝ)^2*(b j)^2)
        (fun j _ => by positivity) hj).trans h₂
    have hcoef' : (j.val:ℝ)*|b j| ≤ 4 := by nlinarith only [hcoef,sq_nonneg ((j.val:ℝ)*|b j|-4)]
    have h := horizontal_gram_close f v hM hr hH hc 1 j.val (by have := j.isLt; dsimp [D] at *; omega)
    rw [horizontalRecurrenceLevel_one,horizontalRecurrenceLevel_pos f (by omega : 0< j.val),
      ite_eq_right (by omega),sub_zero,Nat.cast_one,mul_one] at h
    rw [frobInner_comm,frobInner_smul_left, frobInner_comm (H j), abs_mul]
    apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
    have hh := mul_le_mul_of_nonneg_right hcoef' (show 0 ≤ 2*((d:ℝ)*M*r) by positivity)
    nlinarith only [hh]
  apply (Finset.sum_le_sum hterm).trans
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≤ (D+1:ℕ) := by
    exact_mod_cast (show S.card ≤ D+1 by simpa only [Fintype.card_fin] using Finset.card_le_univ S)
  have hh := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 8*((d:ℝ)*M*r) by positivity)
  have hp : 0 ≤ ((D+1 : ℕ):ℝ)*((d:ℝ)*M*r) := by positivity
  change (S.card:ℝ)*_ ≤ (d:ℝ)*(32*((D+1:ℕ):ℝ)*M*r)
  nlinarith only [hh,hp]

/-- The nonlinear modes exclude the constant coefficient from the activation energy. -/
theorem nonlinear_activation_mass_le (K : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val), (activationCoefficients K j.val)^2) ≤
      activationMass (fun x => (positiveLocalizedActivation K).eval x) - (activationCoefficients K 0)^2 := by
  let S := Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val)
  have hz : (0 : Fin (12*K+2+1)) ∉ S := by simp [S]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert 0 S))
    (fun (i : Fin (12*K+2+1)) _ _ => sq_nonneg (activationCoefficients K i.val))
  rw [Finset.sum_insert hz] at hle
  have hm := primalActivationCoefficients_mass K
  simp only [primalActivationCoefficients, neg_sq] at hm
  rw [hm] at hle
  change (∑ j ∈ S, _) ≤ _
  exact le_sub_iff_add_le.mpr (by simpa only [Fin.val_zero, add_comm] using hle)

end EllipsoidFitting.Graph.ProperRecursion

end

/-! ## `envelope` -/

section

/-! # A simultaneous Frobenius bound for the horizontal recurrence

A union bound over the first twice the activation degree costs only one power
of degree. The radius `K^(3/4)` for the normalized Frobenius norm absorbs
that cost while leaving room for the scalar Gram recurrence.
-/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion EllipsoidFitting.Graph.OriginalEstimatesProof

local notation "K" => polynomialDegree

noncomputable def horizontalEnergyEnvelope (d : ℕ) : ℝ := (K d : ℝ)^(3/4:ℝ)

noncomputable def horizontalGramRadius (d : ℕ) : ℝ :=
  32*((12*K d+3:ℕ):ℝ)*horizontalEnergyEnvelope d*polynomialCollisionRadius K d

theorem horizontalGramRadius_ge (d : ℕ) :
    2*horizontalEnergyEnvelope d*polynomialCollisionRadius K d ≤ horizontalGramRadius d := by
  unfold horizontalGramRadius
  have h : (2:ℝ) ≤ 32*((12*K d+3:ℕ):ℝ) := by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) (K d)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem horizontalGramRadius_small : horizontalGramRadius =o[atTop] inverseDegreeCube K := by
  apply IsBigO.trans_isLittleO (g:=fun d => (K d:ℝ)^(-(13/4):ℝ)) _
    (quadraticDegree.neg_power polynomialDegree.tendsto_degree (by norm_num))
  apply IsBigO.of_bound 480
  filter_upwards [polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hk
  have hk1 : (1:ℝ) ≤ K d := by exact_mod_cast hk
  have hk0 : 0 < (K d:ℝ) := zero_lt_one.trans_le hk1
  have hpow : (K d:ℝ)*(K d:ℝ)^(3/4:ℝ)*(K d:ℝ)^(-5:ℝ) = (K d:ℝ)^(-(13/4):ℝ) := by
    nth_rw 1 [←Real.rpow_one (K d:ℝ)]
    rw [←Real.rpow_add hk0,←Real.rpow_add hk0]
    norm_num
  unfold horizontalGramRadius horizontalEnergyEnvelope polynomialCollisionRadius
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),←hpow]
  push_cast
  calc
    _ ≤ (480*(K d:ℝ))*(K d:ℝ)^(3/4:ℝ)*(K d:ℝ)^(-5:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith only [hk1]
    _ = _ := by ring

private theorem level_expectation_le {d m : ℕ} (hd : 0 < d) (c : ℕ → ℝ) (L D S j : ℕ)
    (hc : c 1=0) (hv : leadingVariance (aspect d m) (retained c L D S) ≤ 1) :
    (∫ v, let H := horizontalRecurrenceLevel (retained c L D S) j v
          frobInner H H ∂gaussianSample d m) ≤ 2*d := by
  let f := retained c L D S
  have hcal : (m:ℝ)/(d:ℝ)^2 ≤ aspect d m/2 := by unfold aspect; apply le_of_eq; ring
  have hγ : 0 ≤ aspect d m := by unfold aspect; positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  by_cases h0 : j=0
  · subst j
    simp only [horizontalRecurrenceLevel_zero,frobInner_one_one,integral_const,probReal_univ,one_smul]
    linarith
  by_cases h1 : j=1
  · subst j
    have he (v : Fin m → Fin d → ℝ) : frobInner (evaluate v f) (evaluate v f)=(evaluate v f ^ 2).trace := by
      change ((evaluate v f).transpose * evaluate v f).trace = _
      rw [(evaluate_isSymm f v).eq,pow_two]
    simp only [horizontalRecurrenceLevel_one]
    change (∫ v, frobInner (evaluate v f) (evaluate v f) ∂gaussianSample d m) ≤ _
    simp_rw [he]
    exact (evaluate_second_trace_moment_le f d m hd hcal).trans (by linarith only [mul_le_mul_of_nonneg_left hv hd'.le,hd'.le])
  have hmass : VerticalTailVariance.orderedMass (aspect d m) f ≤ 1 := by
    rwa [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hmn : 0 ≤ VerticalTailVariance.orderedMass (aspect d m) f := Finset.sum_nonneg fun _ _ => by positivity
  have he := TerminalChain.chain_energy_le hd hγ hcal f (retained_support_proper _ _ _ _ hc) j (by omega)
  simp_rw [horizontalRecurrenceLevel_pos _ (by omega : 0< j)]
  apply (div_le_iff₀ hd').mp
  exact he.trans (by linarith only [pow_le_one₀ hmn hmass (n:=j)])

private theorem level_failure {d m : ℕ} (hd : 0 < d) (c : ℕ → ℝ) (L D S j : ℕ)
    (hc : c 1=0) (hv : leadingVariance (aspect d m) (retained c L D S) ≤ 1)
    {M : ℝ} (hM : 0 < M) :
    gaussianSample d m {v | let H := horizontalRecurrenceLevel (retained c L D S) j v
                            (d:ℝ)*M^2 < frobInner H H} ≤ ENNReal.ofReal (2/M^2) := by
  let f := retained c L D S
  let μ := gaussianSample d m
  let H := fun v : Fin m → Fin d → ℝ => horizontalRecurrenceLevel f j v
  let E := {v | (d:ℝ)*M^2 ≤ frobInner (H v) (H v)}
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hpoly (a b : Fin d) : IsPolyFn (fun v => H v a b) := by
    by_cases h : j=0
    · subst j; simpa only [H,horizontalRecurrenceLevel_zero] using IsPolyFn.const (d:=d) (m:=m) ((1:Mat d) a b)
    · simp only [H,horizontalRecurrenceLevel_pos _ (Nat.pos_of_ne_zero h)]
      exact evaluateFramed_isPolyFn _ _ _
  have hint : Integrable (fun v => frobInner (H v) (H v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => ((hpoly a b).pow 2).integrable))
  have hmark : (d:ℝ)*M^2*μ.real E ≤ ∫ v, frobInner (H v) (H v) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _) hint _
  have h := hmark.trans (level_expectation_le hd c L D S j hc hv)
  have hsub : {v | (d:ℝ)*M^2 < frobInner (H v) (H v)} ⊆ E := by
    intro v hv
    exact le_of_lt (show (d:ℝ)*M^2 < frobInner (H v) (H v) from hv)
  apply (measure_mono hsub).trans
  rw [←ofReal_measureReal (measure_ne_top μ E)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
  exact (mul_le_mul_iff_right₀ hd').mp (by linarith only [h])

/-- The whole horizontal family, including the identity and first level,
satisfies the normalized Frobenius envelope with probability tending to one. -/
theorem horizontal_energy_probability (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ j ∈ Finset.range (2*(12*K d+2)+1),
      let H := horizontalRecurrenceLevel (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) j v
      (d:ℝ)*(horizontalEnergyEnvelope d)^2 < frobInner H H}) atTop (𝓝 0) := by
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (tendsto_natCast_atTop_atTop.comp polynomialDegree.tendsto_degree)).const_mul 58
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim) (.of_forall fun _ => zero_le)
  filter_upwards [hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with d hc hv hk hd
  let M := horizontalEnergyEnvelope d
  let J := 2*(12*K d+2)+1
  let H := fun j (v : Fin (m d) → Fin d → ℝ) => horizontalRecurrenceLevel
    (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) j v
  let B := fun j => {v | (d:ℝ)*M^2 < frobInner (H j v) (H j v)}
  have hk1 : (1:ℝ) ≤ K d := by exact_mod_cast hk
  have hk0 : 0 < (K d:ℝ) := zero_lt_one.trans_le hk1
  have hM : 0 < M := Real.rpow_pos_of_pos hk0 _
  have hsub : {v | ∃ j ∈ Finset.range J, v ∈ B j} ⊆ ⋃ j ∈ Finset.range J, B j := by
    rintro v ⟨j,hj,h⟩
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩
  apply ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans
  apply (Finset.sum_le_sum (fun j _ => level_failure hd (c d) (K d) (12*K d+2) (polynomialWitness.size d) j hc hv hM)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hJ : (J:ℝ) ≤ 29*(K d:ℝ) := by dsimp [J]; push_cast; linarith only [hk1]
  calc
    _ ≤ 29*(K d:ℝ)*(2/M^2) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = 58*(K d:ℝ)^(-(1/2):ℝ) := by
      dsimp only [M,horizontalEnergyEnvelope]
      rw [←Real.rpow_natCast ((K d:ℝ)^(3/4:ℝ)), ←Real.rpow_mul hk0.le]
      nth_rw 1 [←Real.rpow_one (K d:ℝ)]
      rw [show (3/4:ℝ)*(2:ℕ)=3/2 by norm_num, div_eq_mul_inv, ←Real.rpow_neg hk0.le]
      rw [←show (1:ℝ)+-(3/2) = -(1/2) by norm_num, Real.rpow_add hk0]
      ring

end EllipsoidFitting.Quantitative.polynomialWitness

end
