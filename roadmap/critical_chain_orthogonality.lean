import roadmap.critical_row_fourier
import graph.polynomial.horizontal.envelope
import graph.centered.semicircle_trace_copies
import model.invariance
import graph.horizontal.source_small_failure
import roadmap.critical_remainder_first_centering
import graph.orbit_equality
import graph.vertical.mp_collision_recurrence

/-!
# Critical chain orthogonality

This module collects the following parts, each in its own section:

- `critical_gram`: Scalar collision tests for the upper critical window
- `critical_chain_orthogonality`: Gaussian orthogonality of the horizontal recurrence levels
-/

/-! ## `critical_gram` -/

section

/-! # Scalar collision tests for the upper critical window

The normalized Gram matrix of the injective horizontal levels should be close to
the identity in the three directions tested by the dual certificate. The identities
below keep the signs of the activation coefficients and expose the collision terms
along adjacent diagonals of this Gram matrix.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof

variable {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)

noncomputable def defect (i j : ℕ) : ℝ :=
  frobInner (horizontalRecurrenceLevel f i v) (horizontalRecurrenceLevel f j v) -
    (if i = j then (d : ℝ) else 0)

private theorem boundary (j : ℕ) :
    (horizontalRecurrenceLevel f j v).trace = if j = 0 then (d : ℝ) else 0 := by
  cases j with
  | zero => simp
  | succ j => simp [horizontalRecurrenceLevel_pos f (Nat.succ_pos j),
      VerticalMPCollision.evaluateFramed_trace_eq_zero]

/-- The first row of the defect costs only a scalar collision trace. -/
theorem first_row (j : ℕ) :
    defect f v 1 (j+1) = (semicircleCollision f (j+1) v).trace := by
  have h := congrArg Matrix.trace (horizontal_collision_recurrence f j v)
  simp only [Matrix.trace_add, boundary, show j + 2 ≠ 0 by omega, ite_false, zero_add] at h
  rw [defect, horizontalRecurrenceLevel_one, frobInner, (evaluate_isSymm f v).eq, h]
  simp only [show 1 = j+1 ↔ j = 0 by omega]
  ring

/-- The signed scalar forcing for later rows. This identity, the zero boundary
and the first row can be used before summing with the activation weights. -/
theorem adjacent_rows (i j : ℕ) :
    defect f v (i+2) (j+1) - defect f v (i+1) (j+2) -
      (defect f v (i+1) j - defect f v i (j+1)) =
      frobInner (horizontalRecurrenceLevel f (i+1) v) (semicircleCollision f (j+1) v) -
      frobInner (semicircleCollision f (i+1) v) (horizontalRecurrenceLevel f (j+1) v) := by
  have h : frobInner (evaluate v f * horizontalRecurrenceLevel f (i+1) v)
      (horizontalRecurrenceLevel f (j+1) v) =
      frobInner (horizontalRecurrenceLevel f (i+1) v)
        (evaluate v f * horizontalRecurrenceLevel f (j+1) v) := by
    simp only [frobInner, transpose_mul, (evaluate_isSymm f v).eq, Matrix.mul_assoc]
  rw [horizontal_collision_recurrence, horizontal_collision_recurrence] at h
  simp only [frobInner_add_left, frobInner_add_right] at h
  simp only [defect, show i+2 = j+1 ↔ i+1 = j by omega,
    show i+1 = j+2 ↔ i = j+1 by omega]
  linarith only [h]

theorem zero_row (j : ℕ) : defect f v 0 j = 0 := by
  simp [defect, frobInner_one_left, boundary, eq_comm]

/-- Collision terms accumulated along one diagonal of the adjacent-row recurrence. -/
noncomputable def collisionIncrement (n k : ℕ) : ℝ :=
  (semicircleCollision f (k+1) v).trace +
    ∑ s ∈ Finset.range n,
      (frobInner (horizontalRecurrenceLevel f (s+1) v) (semicircleCollision f (s+k+2) v) -
       frobInner (semicircleCollision f (s+1) v) (horizontalRecurrenceLevel f (s+k+2) v))

/-- The first difference of neighboring Gram rows telescopes to one trace plus
the signed collision pairings along the preceding diagonal. -/
theorem adjacent_rows_telescope (n k : ℕ) :
    defect f v (n+1) (n+k+1) - defect f v n (n+k+2) = collisionIncrement f v n k := by
  induction n with
  | zero => simp [collisionIncrement, first_row, zero_row]
  | succ n ih =>
    have step := adjacent_rows f v n (n+k+1)
    simp only [collisionIncrement, Finset.sum_range_succ] at ih ⊢
    simp only [Nat.add_assoc, Nat.add_comm 1 k] at step ih ⊢
    linarith only [step, ih]

/-- The full upper-triangular Gram defect as a finite sum of collision traces
and pairings. Each step toward row zero shifts the offset by two. -/
noncomputable def collisionDiagonal (n k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range n, collisionIncrement f v r (k + 2 * (n - 1 - r))

theorem defect_eq_collisionDiagonal (n k : ℕ) :
    defect f v n (n+k) = collisionDiagonal f v n k := by
  induction n generalizing k with
  | zero => simp [collisionDiagonal, zero_row]
  | succ n ih =>
    have hs := adjacent_rows_telescope f v n k
    have hprev := ih (k+2)
    rw [show n+(k+2) = n+k+2 by omega] at hprev
    rw [show n+1+k = n+k+1 by omega, collisionDiagonal, Finset.sum_range_succ]
    simp only [Nat.succ_sub_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    have hsum : (∑ r ∈ Finset.range n, collisionIncrement f v r (k+2*(n-r))) =
        collisionDiagonal f v n (k+2) := by
      apply Finset.sum_congr rfl
      intro r hr
      have := Finset.mem_range.mp hr
      congr 1; omega
    rw [hsum]
    linarith only [hs, hprev]

/-- Pairing of level one with the signed nonlinear activation. -/
noncomputable def mixedTrace (K : ℕ) : ℝ :=
  ∑ j ∈ modes K, activationCoefficients K j.val * (semicircleCollision f j.val v).trace

/-- Nonlinear diagonal mass has been subtracted inside the sum. -/
noncomputable def quadraticDefect (K : ℕ) : ℝ :=
  ∑ i ∈ modes K, ∑ j ∈ modes K,
    (activationCoefficients K i.val * activationCoefficients K j.val) * defect f v i.val j.val

/-- Signed activation test expressed entirely in collision traces and pairings.
Reflecting the lower triangle preserves every coefficient and both ordered
copies of each off-diagonal entry. -/
theorem quadraticDefect_eq_collision_sum (K : ℕ) :
    quadraticDefect f v K =
      ∑ i ∈ modes K, ∑ j ∈ modes K, (activationCoefficients K i.val * activationCoefficients K j.val) *
        collisionDiagonal f v (min i.val j.val) (max i.val j.val - min i.val j.val) := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rcases le_total i.val j.val with hij | hji
  · simp only [min_eq_left hij, max_eq_right hij]
    simpa only [Nat.add_sub_of_le hij] using defect_eq_collisionDiagonal f v i.val (j.val-i.val)
  · simp only [min_eq_right hji, max_eq_left hji]
    have hs : defect f v i.val j.val = defect f v j.val i.val := by
      simp only [defect, frobInner_comm (horizontalRecurrenceLevel f i.val v), eq_comm]
    rw [hs]
    simpa only [Nat.add_sub_of_le hji] using defect_eq_collisionDiagonal f v j.val (i.val-j.val)

/-- A uniform bound on the scalar trace and antisymmetric pairing which force the
Gram recurrence up to level `D`. -/
def ForcingBound (D : ℕ) (B : ℝ) : Prop :=
  (∀ j, 1 ≤ j → j ≤ D → |(semicircleCollision f j v).trace| ≤ B) ∧
  ∀ a b, 1 ≤ a → a ≤ D → 1 ≤ b → b ≤ D →
    |frobInner (horizontalRecurrenceLevel f a v) (semicircleCollision f b v) -
      frobInner (semicircleCollision f a v) (horizontalRecurrenceLevel f b v)| ≤ B

/-- Each of the `n` diagonal increments costs at most `n` scalar forcing terms.
All indices lie at or below the sum of the two Gram indices. -/
theorem collisionDiagonal_abs_le {n k D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ForcingBound f v D B) (hD : 2*n+k ≤ D) :
    |collisionDiagonal f v n k| ≤ (n:ℝ)^2*B := by
  calc
    _ ≤ ∑ r ∈ Finset.range n, |collisionIncrement f v r (k+2*(n-1-r))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range n, (n:ℝ)*B := by
      apply Finset.sum_le_sum
      intro r hr
      have hrn := Finset.mem_range.mp hr
      let j := k+2*(n-1-r)
      have ht := h.1 (j+1) (by omega) (by dsimp [j]; omega)
      have hp : ∀ s ∈ Finset.range r,
          |frobInner (horizontalRecurrenceLevel f (s+1) v) (semicircleCollision f (s+j+2) v) -
           frobInner (semicircleCollision f (s+1) v) (horizontalRecurrenceLevel f (s+j+2) v)| ≤ B := by
        intro s hs
        have hsr := Finset.mem_range.mp hs
        apply h.2 <;> (try dsimp [j]) <;> omega
      have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hp)
      change |collisionIncrement f v r j| ≤ _
      unfold collisionIncrement
      apply (abs_add_le _ _).trans ((add_le_add ht hs).trans ?_)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hr' : (r:ℝ)+1 ≤ n := by exact_mod_cast hrn
      nlinarith only [mul_le_mul_of_nonneg_right hr' hB]
    _ = _ := by simp [sq, mul_assoc]

/-- The first weighted absolute mass of the activation is harmonic in its cutoff. -/
noncomputable def weightBound (K : ℕ) : ℝ := 540000 + 8*(1+Real.log (12*K+2 : ℕ))

theorem mixedTrace_abs_le {K : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ForcingBound f v (2*(12*K+2)) B) :
    |mixedTrace f v K| ≤ weightBound K*B := by
  calc
    _ ≤ ∑ j ∈ modes K, |activationCoefficients K j.val * (semicircleCollision f j.val v).trace| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ modes K, ((j.val:ℝ)*|activationCoefficients K j.val|)*B := by
      apply Finset.sum_le_sum
      intro j hj
      have hj2 := (Finset.mem_filter.mp hj).2
      have hjD := j.isLt
      have hj1 : (1:ℝ) ≤ j.val := by exact_mod_cast (by omega : 1 ≤ j.val)
      rw [abs_mul]
      apply mul_le_mul _ (h.1 _ (by omega) (by omega)) (abs_nonneg _) (by positivity)
      exact le_mul_of_one_le_left (abs_nonneg _) hj1
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (activation_first_weighted_abs K) hB

/-- Bounding every scalar forcing by `B` costs only the square of the harmonic
coefficient mass, uniformly over both triangular halves of the Gram matrix. -/
theorem quadraticDefect_abs_le {K : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ForcingBound f v (2*(12*K+2)) B) :
    |quadraticDefect f v K| ≤ (weightBound K)^2*B := by
  let w (i : Fin (12*K+2+1)) := (i.val:ℝ)*|activationCoefficients K i.val|
  have hw (i : Fin (12*K+2+1)) : 0 ≤ w i := by dsimp [w]; positivity
  have hsw : (∑ i ∈ modes K, w i) ≤ weightBound K := activation_first_weighted_abs K
  rw [quadraticDefect_eq_collision_sum]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ modes K, ∑ j ∈ modes K, w i * w j * B := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      have hi := i.isLt
      have hj := j.isLt
      let n := min i.val j.val
      let k := max i.val j.val - n
      have hD : 2*n+k ≤ 2*(12*K+2) := by dsimp [n,k]; omega
      have hn : (n:ℝ)^2 ≤ (i.val:ℝ)*j.val := by
        rw [sq]
        exact mul_le_mul (mod_cast min_le_left _ _) (mod_cast min_le_right _ _) (by positivity) (by positivity)
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left (collisionDiagonal_abs_le f v hB h hD) (abs_nonneg _)).trans
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hB) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
      dsimp [w]; ring
    _ = (∑ i ∈ modes K, w i)^2 * B := by
      simp only [←Finset.sum_mul, ←Finset.mul_sum, sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hw i) hsw 2) hB

private theorem source_expansion (K : ℕ) :
    evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f) =
      ∑ j ∈ modes K, activationCoefficients K j.val • horizontalRecurrenceLevel f j.val v := by
  rw [evaluate_properHorizontalPolynomial]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [horizontalRecurrenceLevel_pos f (by have := (Finset.mem_filter.mp hj).2; omega)]

private theorem sum_left {ι : Type*} (s : Finset ι) (A : ι → Mat d) (Y : Mat d) :
    frobInner (∑ i ∈ s, A i) Y = ∑ i ∈ s, frobInner (A i) Y := by
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert i s hi ih => simp [hi, frobInner_add_left, ih]

private theorem sum_right {ι : Type*} (s : Finset ι) (A : ι → Mat d) (Y : Mat d) :
    frobInner Y (∑ i ∈ s, A i) = ∑ i ∈ s, frobInner Y (A i) := by
  rw [frobInner_comm, sum_left]
  exact Finset.sum_congr rfl fun i _ => frobInner_comm _ _

theorem mixed_eq (K : ℕ) :
    frobInner (evaluate v f)
      (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f)) =
      mixedTrace f v K := by
  rw [source_expansion, sum_right, mixedTrace]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 := (Finset.mem_filter.mp hj).2
  obtain ⟨n, hn⟩ : ∃ n, j.val = n+1 := ⟨j.val-1, by omega⟩
  have h := first_row f v n
  rw [← hn, defect, horizontalRecurrenceLevel_one, ite_eq_right (by omega), sub_zero] at h
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm, h]

theorem quadratic_eq (K : ℕ) :
    let H := evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f)
    frobInner H H - d * (∑ j ∈ modes K, (activationCoefficients K j.val)^2) =
      quadraticDefect f v K := by
  dsimp only
  rw [source_expansion, sum_left, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [frobInner_smul_left, sum_right, Finset.mul_sum]
  have hs (j : Fin (12*K+2+1)) :
      frobInner (horizontalRecurrenceLevel f i.val v)
          (activationCoefficients K j.val • horizontalRecurrenceLevel f j.val v) =
        activationCoefficients K j.val * frobInner (horizontalRecurrenceLevel f i.val v)
          (horizontalRecurrenceLevel f j.val v) := by
    rw [frobInner_comm, frobInner_smul_left, frobInner_comm]
  simp only [hs, defect, ← Fin.ext_iff, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, hi, ite_true, mul_assoc]
  ring


/-- The part of the activation polynomial tested by the nonlinear horizontal
source, with its constant and linear terms removed. -/
noncomputable def nonlinearPolynomial (K : ℕ) : Polynomial ℝ :=
  positiveLocalizedActivation K - Polynomial.C (activationCoefficients K 0) - Polynomial.X

open scoped Matrix.Norms.L2Operator
open private pair_bound from graph.polynomial.horizontal.envelope

/-- The signed horizon bound transports both nonlinear Gram scores to ordinary
polynomial traces of the retained matrix. The error after dividing by dimension
is linear in the horizon radius when the operator norms are bounded. -/
theorem spectral_score_transfer (K : ℕ) {r M B : ℝ}
    (hW : ‖evaluate v f‖ ≤ M)
    (hQ : ‖Polynomial.aeval (evaluate v f) (nonlinearPolynomial K)‖ ≤ B)
    (hE : ‖horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
      (evaluate v f) (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K)
        (12*K+2) f))‖ ≤ r) :
    let W := evaluate v f
    let q := nonlinearPolynomial K
    |mixedTrace f v K - (Polynomial.aeval W (Polynomial.X*q)).trace| ≤ d*M*r ∧
      |quadraticDefect f v K - ((Polynomial.aeval W (q^2)).trace -
        d*∑ j ∈ modes K, (activationCoefficients K j.val)^2)| ≤ d*(2*B*r+r^2) := by
  intro W q
  let Q := Polynomial.aeval W q
  let H := evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f)
  let E := Q-H
  have he : ‖E‖ ≤ r := by
    simpa only [E,Q,W,q,H,nonlinearPolynomial,map_sub,Polynomial.aeval_C,Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one,horizonErr] using hE
  have hr := (norm_nonneg E).trans he
  have hb := (norm_nonneg Q).trans hQ
  have hw := (norm_nonneg W).trans hW
  have frob_le (A : Mat d) {s : ℝ} (ha : ‖A‖ ≤ s) : frobInner A A ≤ (d:ℝ)*s^2 :=
    (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq A).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg A) ha 2) (Nat.cast_nonneg d))
  have hwe := pair_bound W E hw hr (frob_le W hW) he
  have hqe := pair_bound Q E hb hr (frob_le Q hQ) he
  have hws : W.IsSymm := evaluate_isSymm f v
  have hqs : Q.IsSymm := matrix_aeval_isSymm hws q
  have hmix : (Polynomial.aeval W (Polynomial.X*q)).trace = frobInner W Q := by
    rw [map_mul,Polynomial.aeval_X,frobInner,hws.eq]
  have hquad : (Polynomial.aeval W (q^2)).trace = frobInner Q Q := by
    rw [map_pow,frobInner,hqs.eq,pow_two]
  have hHE : H = Q-E := by dsimp [E]; abel
  rw [←mixed_eq,hmix,←quadratic_eq,hquad]
  change |frobInner W H-frobInner W Q| ≤ _ ∧ |frobInner H H - _ - (frobInner Q Q - _)| ≤ _
  rw [hHE, frobInner_sub_right, sub_sub_cancel_left, abs_neg]
  refine ⟨hwe, ?_⟩
  have hf : frobInner (Q-E) (Q-E) = frobInner Q Q - 2*frobInner Q E + frobInner E E := by
    rw [frobInner_sub_right (Q-E) Q E, frobInner_comm (Q-E) Q, frobInner_comm (Q-E) E,
      frobInner_sub_right Q Q E, frobInner_sub_right E Q E, frobInner_comm E Q]
    ring
  rw [hf]
  apply abs_le.mpr
  constructor
  · nlinarith only [(abs_le.mp hqe).2, frobInner_self_nonneg E,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg r)]
  · nlinarith only [(abs_le.mp hqe).1, frob_le E he]

/-- The tests keep the linear energy, mixed pairing and nonlinear energy separate. -/
inductive Test where
  | linear | mixed | nonlinear

noncomputable def score (K : ℕ) : Test → ℝ
  | .linear => (semicircleCollision f 1 v).trace
  | .mixed => mixedTrace f v K
  | .nonlinear => quadraticDefect f v K

theorem score_poly (K : ℕ) (t : Test) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => score f v K t) := by
  have tr (i : ℕ) : IsPolyFn (fun v : Fin m → Fin d → ℝ => (semicircleCollision f i v).trace) :=
    IsPolyFn.sum _ fun a _ => semicircleCollision_isPolyFn f i a a
  cases t with
  | linear => exact tr 1
  | mixed =>
    simp only [score, mixedTrace]
    exact IsPolyFn.sum (modes K) fun j _ => (tr j.val).smul _
  | nonlinear =>
    simp only [score, quadraticDefect]
    apply IsPolyFn.sum (modes K)
    intro i _
    apply IsPolyFn.sum (modes K)
    intro j _
    apply IsPolyFn.smul
    have hp : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
        frobInner (horizontalRecurrenceLevel f i.val v) (horizontalRecurrenceLevel f j.val v)) := by
      simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact IsPolyFn.sum Finset.univ fun a _ => IsPolyFn.sum Finset.univ fun b _ =>
        (horizontalRecurrenceLevel_isPolyFn f i.val b a).mul
          (horizontalRecurrenceLevel_isPolyFn f j.val b a)
    simpa only [defect, sub_eq_add_neg] using hp.add (IsPolyFn.const (-(if i.val=j.val then (d:ℝ) else 0)))

open MeasureTheory Filter Topology

/-- Every nonlinear mode has zero Gaussian mean by entrywise Hermite orthogonality. -/
theorem integral_mixedTrace_eq_zero (K : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, mixedTrace f v K ∂gaussianSample d m) = 0 := by
  unfold mixedTrace
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro j hj
    rw [integral_const_mul]
    simp only [Matrix.trace, Matrix.diag]
    rw [integral_finsetSum]
    · simp only [semicircleCollision_mean_eq_zero f (Finset.mem_filter.mp hj).2,
        Finset.sum_const_zero, mul_zero]
    · exact fun i _ => (semicircleCollision_isPolyFn f j.val i i).integrable
  · intro j _
    exact ((IsPolyFn.sum Finset.univ fun i _ => semicircleCollision_isPolyFn f j.val i i).smul _).integrable

/-- Capping the square at d² discards extreme outliers while keeping the
Markov threshold below the cap for η < 1/2. -/
def ClippedSecondMoment {n : ℕ → ℕ} (η : ℝ)
    (X : (d : ℕ) → (Fin (n d) → Fin d → ℝ) → ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, (∫ v, min ((X d v)^2) ((d : ℝ)^2) ∂gaussianSample d (n d)) ≤
    (d : ℝ)^(1+η)

theorem good_of_clippedSecondMoment {n : ℕ → ℕ} {η : ℝ} (hη : 0 < η) (hu : η ≤ 1/2)
    {X : (d : ℕ) → (Fin (n d) → Fin d → ℝ) → ℝ} (hp : ∀ d, IsPolyFn (X d))
    (hM : ClippedSecondMoment η X) :
    GaussianSampleGood (fun d v => |X d v| ≤ (d : ℝ)^(1/2+η)) := by
  have hlim := (tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
    (.of_forall fun _ => zero_le)
  filter_upwards [hM, eventually_ge_atTop (1 : ℕ)] with d h hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  let r := (d : ℝ)^(1/2+η)
  have hr : 0 < r := Real.rpow_pos_of_pos hd0 _
  have hrle : r ≤ d := by
    rw [← Real.rpow_one (d:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  let F := fun v => min ((X d v)^2) ((d : ℝ)^2)
  have hsq := ((hp d).pow 2).integrable
  have hi : Integrable F (gaussianSample d (n d)) := by
    apply hsq.mono' (hsq.aestronglyMeasurable.inf aestronglyMeasurable_const)
    exact .of_forall fun v => by
      change ‖min ((X d v)^2) ((d:ℝ)^2)‖ ≤ (X d v)^2
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_left _ _
  calc
    _ ≤ ENNReal.ofReal (∫ v, F v / r^2 ∂gaussianSample d (n d)) := by
      apply (hi.div_const _).measure_le_integral
      · exact .of_forall fun v => div_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      · intro v hv
        apply (one_le_div (by positivity : 0 < r^2)).mpr
        apply le_min
        · simpa only [sq_abs] using pow_le_pow_left₀ hr.le (le_of_not_ge hv) 2
        · exact pow_le_pow_left₀ hr.le hrle 2
    _ ≤ ENNReal.ofReal ((d:ℝ)^(1+η) / r^2) := by
      rw [integral_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h (sq_nonneg _))
    _ = _ := by
      change ENNReal.ofReal _ = ENNReal.ofReal ((d : ℝ)^(-η))
      unfold r
      rw [← Real.rpow_mul_natCast hd0.le, ← Real.rpow_sub hd0]
      congr 2
      push_cast
      ring

end EllipsoidFitting.Roadmap.CriticalGram

end

/-! ## `critical_chain_orthogonality` -/

section

/-! # Gaussian orthogonality of the horizontal recurrence levels

Wrapping a nonempty chain around a fresh root turns its length into the number
of children of that root. This count survives local orientation reversals and
therefore graph isomorphism. Hermite orthogonality then separates every pair of
different levels, for arbitrary finite signed cactus expansions.
-/

open Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof BipartiteShape

private def rootArity : SquareTree → ℕ
  | .node ts => ts.length

private theorem rootArity_eq {t u : SquareTree} (h : SquareTree.Reoriented t u) :
    rootArity t = rootArity u := by
  refine SquareTree.Reoriented.rec
    (motive_1 := fun t u _ => rootArity t = rootArity u)
    (motive_2 := fun ts us _ => ts.length = us.length) ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun _ => rfl
  · exact fun ts => ts.length_reverse
  · intro _ _ _ ih; exact ih
  · intro _ _ _ _ _ h₁ h₂; exact h₁.trans h₂
  · rfl
  · intro _ _ _ _ _ _ _ ih; exact congrArg Nat.succ ih

private abbrev wordShape (ts : List DerivationTree) := FramedShape.chain (ts.map Cactus.encode)
private abbrev rootWord (ts : List DerivationTree) := SquareTree.node (ts.map SquareTree.expand)

private theorem wrap_word {ts : List DerivationTree} (h : ts ≠ []) :
    (rootWord ts).encode = (wordShape ts).wrap := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    simp [wordShape, SquareTree.encode, FramedShape.terminal, List.map_map,
      Function.comp_def, SquareTree.encode_expand]

/-- Isomorphic nonempty horizontal chains have the same number of factors. -/
theorem chain_length_of_iso {ts us : List DerivationTree} (ht : ts ≠ []) (hu : us ≠ [])
    (e : Iso (wordShape ts).toShape (wordShape us).toShape) : ts.length = us.length := by
  have E : Iso (rootWord ts).encode.toShape (rootWord us).encode.toShape := by
    rw [wrap_word ht,wrap_word hu]
    exact FramedShape.wrapCongrIso e
  let G := (rootWord us).encode.toShape
  have hcol : G.H1NeighborsUnique := by
    dsimp only [G]; rw [←SquareTree.encode_compress]; exact Cactus.encode_h1NeighborsUnique _
  have hp : G.ParentPairs := by
    dsimp only [G]; rw [←SquareTree.encode_compress]; exact Cactus.encode_parentPairs _
  have hh := SquareTree.Realization.reoriented_of_same_graph hcol hp
    (SquareTree.outgoingAssignment (rootWord us))
    ⟨rootWord ts,E⟩ ⟨rootWord us,Iso.refl G⟩
  simpa only [rootWord, rootArity,List.length_map] using rootArity_eq hh

private theorem chain_data {ts : List DerivationTree} (ht : ts ≠ []) :
    let G := (wordShape ts).toShape
    (∀ a b, G.index a b ≤ 2) ∧ (∀ a, ∃ b, G.index a b ≠ 0) ∧ (∀ b, ∃ a, G.index a b ≠ 0) := by
  let σ := wordShape ts
  have hne : ts.map Cactus.encode ≠ [] := by simpa using ht
  have hi : σ.SquareIncidence := FramedShape.chain_squareIncidence hne (by
    intro s hs; obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs; exact Cactus.encode_squareIncidence t)
  have hc : σ.RegularColumns := FramedShape.chain_regularColumns hne (by
    intro s hs; obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs; exact Cactus.encode_regularColumns t)
  have hb : σ.BoundedIndex := FramedShape.chain_boundedIndex _ (by
    intro s hs; obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs; exact Cactus.encode_boundedIndex t)
  refine ⟨fun a b => hb a b,?_,?_⟩
  · intro a
    obtain ⟨c,hc',he⟩ := hi a a.isLt
    have ha : a.val < σ.squares := a.isLt
    exact ⟨⟨c,hc'⟩, by simpa [FramedShape.value,FramedShape.toShape, ha,hc',σ] using he⟩
  · intro b
    have hcol := hc b
    have hb' : b.val < σ.interior+2 := b.isLt
    have hp : 0 < σ.column b := by rw [hcol]; split_ifs <;> omega
    obtain ⟨a,_,ha⟩ := Finset.sum_pos_iff.mp hp
    exact ⟨a,by simpa [FramedShape.value,FramedShape.toShape,a.isLt,hb',σ] using ha.ne'⟩

/-- Every pair of encoded chains of distinct positive lengths has zero covariance
at each fixed entry. -/
theorem integral_word_entry_mul {d m : ℕ} {ts us : List DerivationTree} (ht : ts ≠ [])
    (hu : us ≠ []) (hne : ts.length ≠ us.length) (a b : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, (wordShape ts).toShape.matrix v a b *
      (wordShape us).toShape.matrix v a b ∂gaussianSample d m) = 0 := by
  obtain ⟨htB,htR,htC⟩ := chain_data ht
  obtain ⟨huB,huR,huC⟩ := chain_data hu
  exact integral_matrix_entry_mul_eq_zero _ _ htB huB htR htC huR huC
    (fun ⟨e⟩ => hne (chain_length_of_iso ht hu e)) a b

private theorem sum_covariance {α β : Type*} [Fintype α] [Fintype β] {d m : ℕ}
    (F : α → (Fin m → Fin d → ℝ) → ℝ) (H : β → (Fin m → Fin d → ℝ) → ℝ)
    (hF : ∀ a, IsPolyFn (F a)) (hH : ∀ b, IsPolyFn (H b))
    (hzero : ∀ a b, (∫ v, F a v * H b v ∂gaussianSample d m) = 0) :
    (∫ v, (∑ a, F a v)*(∑ b, H b v) ∂gaussianSample d m) = 0 := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ fun b _ => (IsPolyFn.sum _ (fun a _ => (hF a).mul (hH b))).integrable]
  apply Finset.sum_eq_zero
  intro b _
  rw [integral_finsetSum _ fun a _ => ((hF a).mul (hH b)).integrable]
  exact Finset.sum_eq_zero fun a _ => hzero a b

/-- The product of the two horizontal levels at a fixed entry has mean zero
whenever the two positive arities differ. The input expansions may be different. -/
theorem integral_horizontal_entry_mul {d m i j : ℕ} (f g : DerivationTree →₀ ℝ)
    (hi : 0 < i) (hj : 0 < j) (hne : i ≠ j) (a b : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, horizontalRecurrenceLevel f i v a b *
      horizontalRecurrenceLevel g j v a b ∂gaussianSample d m) = 0 := by
  simp only [horizontalRecurrenceLevel_pos _ hi,horizontalRecurrenceLevel_pos _ hj,
    properHorizontalChain,map_sum,evaluateFramed,Finsupp.linearCombination_single,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply sum_covariance
  · exact fun t => (BipartiteShape.matrix_isPolyFn _ a b).smul _
  · exact fun t => (BipartiteShape.matrix_isPolyFn _ a b).smul _
  · intro t u
    let ts := List.ofFn (fun p : Fin i => (t p).val)
    let us := List.ofFn (fun p : Fin j => (u p).val)
    have ht : ts.length=i := List.length_ofFn
    have hu : us.length=j := List.length_ofFn
    have hz := integral_word_entry_mul (m:=m) (ts:=ts) (us:=us)
      (fun he => by rw [he] at ht; simp at ht; omega)
      (fun he => by rw [he] at hu; simp at hu; omega)
      (by rwa [ht,hu]) a b
    simp only [ts,us,wordShape,List.map_ofFn, Function.comp_def] at hz
    simp_rw [mul_mul_mul_comm (∏ p, f (t p).val) _ (∏ p, g (u p).val),
      integral_const_mul,hz,mul_zero]

/-- Off-diagonal horizontal Gram entries are exactly centered in every finite
dimension, including the identity level. -/
theorem integral_horizontal_frob_of_ne {d m i j : ℕ} (f g : DerivationTree →₀ ℝ) (hne : i ≠ j) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (horizontalRecurrenceLevel f i v)
      (horizontalRecurrenceLevel g j v) ∂gaussianSample d m) = 0 := by
  by_cases hi : i=0
  · subst i
    simp [horizontalRecurrenceLevel_pos g (show 0 < j by omega),frobInner_one_left,
      VerticalMPCollision.evaluateFramed_trace_eq_zero]
  by_cases hj : j=0
  · subst j
    simp [horizontalRecurrenceLevel_pos f (show 0 < i by omega),frobInner_comm _ (1:Mat d),
      frobInner_one_left,VerticalMPCollision.evaluateFramed_trace_eq_zero]
  have hpoly (a b : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      horizontalRecurrenceLevel f i v a b * horizontalRecurrenceLevel g j v a b) := by
    simp only [horizontalRecurrenceLevel_pos f (show 0 < i by omega),horizontalRecurrenceLevel_pos g (show 0 < j by omega)]
    exact (evaluateFramed_isPolyFn _ a b).mul (evaluateFramed_isPolyFn _ a b)
  simp only [frobInner_eq_sum]
  rw [integral_finsetSum _ fun a _ => (IsPolyFn.sum _ fun b _ => hpoly a b).integrable]
  apply Finset.sum_eq_zero
  intro a _
  rw [integral_finsetSum _ fun b _ => (hpoly a b).integrable]
  exact Finset.sum_eq_zero fun b _ => integral_horizontal_entry_mul f g (by omega) (by omega) hne a b

/-- The entire deterministic bias of the nonlinear score comes from the
energy deficit within each level. The double sum collapses without taking
absolute values of any off-diagonal coefficient product. -/
theorem integral_quadraticDefect_eq_diagonal {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, quadraticDefect f v K ∂gaussianSample d m) =
    ∑ i ∈ modes K, (activationCoefficients K i.val)^2 *
      ((∫ v, frobInner (horizontalRecurrenceLevel f i.val v)
        (horizontalRecurrenceLevel f i.val v) ∂gaussianSample d m) - d) := by
  let H (i j : ℕ) (v : Fin m → Fin d → ℝ) :=
    frobInner (horizontalRecurrenceLevel f i v) (horizontalRecurrenceLevel f j v)
  have hH (i j : ℕ) : IsPolyFn (H i j) := by
    simp only [H, frobInner_eq_sum]
    exact IsPolyFn.sum Finset.univ fun a _ => IsPolyFn.sum Finset.univ fun b _ =>
      (horizontalRecurrenceLevel_isPolyFn f i a b).mul (horizontalRecurrenceLevel_isPolyFn f j a b)
  have hD (i j : ℕ) : IsPolyFn (fun v : Fin m → Fin d → ℝ => defect f v i j) := by
    simpa only [defect, H, sub_eq_add_neg] using
      (hH i j).add (IsPolyFn.const (-(if i=j then (d:ℝ) else 0)))
  let w (i : Fin (12*K+2+1)) := activationCoefficients K i.val
  have hTerm (i j : Fin (12*K+2+1)) := (hD i.val j.val).smul (w i*w j)
  unfold quadraticDefect
  rw [integral_finsetSum _ fun i _ => (IsPolyFn.sum (modes K) fun j _ => hTerm i j).integrable]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ fun j _ => (hTerm i j).integrable,Finset.sum_eq_single i]
  · rw [integral_const_mul, ←sq,show (fun v : Fin m → Fin d → ℝ => defect f v i.val i.val) =
        (fun v => H i.val i.val v - (d:ℝ)) by funext; simp [defect,H],
      integral_sub (hH _ _).integrable (integrable_const (d:ℝ)),integral_const,probReal_univ,one_smul]
  · intro j _ hne
    have hval : i.val ≠ j.val := fun he => hne (Fin.ext he.symm)
    simp only [defect,ite_eq_right hval,sub_zero,integral_const_mul,
      integral_horizontal_frob_of_ne f f hval,mul_zero]
  · exact fun hn => (hn hi).elim

end EllipsoidFitting.Roadmap.CriticalGram

end
