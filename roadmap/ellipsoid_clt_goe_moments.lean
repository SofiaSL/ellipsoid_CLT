import graph.vertical.original_source_ibp
import graph.vertical.gaussian.linear_hilbert_moment
import graph.semicircle.coarse_moment_transfer
import tighter.gordon_escape_bilinear

/-!
# Fixed-order moments of the Gaussian orthogonal ensemble

Gaussian integration by parts gives a recursion for products of normalized
traces. Differentiation either cuts the first trace, removes two factors from
it, or joins it to another trace. Only the cut contributes to the limit.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix MvPolynomial
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.GOE
open Graph.MPInsertion.GaussianIBP Graph.GaussianLinearHilbertMoment Graph.GaussianQuadratic
open TighterWindow

abbrev Idx (d : ℕ) := Fin d × Fin d
abbrev Poly (d : ℕ) := MvPolynomial (Idx d) ℝ

variable {d : ℕ}

/-- Standard product Gaussian expectation as a linear form on polynomials. -/
def expect (d : ℕ) : Poly d →ₗ[ℝ] ℝ where
  toFun P := ∫ z, eval z P ∂stdGaussianOn (Idx d)
  map_add' P Q := by
    simp only [map_add]
    exact integral_add (integrable_iid_polynomial_eval 1 P) (integrable_iid_polynomial_eval 1 Q)
  map_smul' c P := by simp only [smul_eval, integral_const_mul, smul_eq_mul, RingHom.id_apply]

theorem expect_C_mul (r : ℝ) (P : Poly d) :
    expect d (C r * P) = r * expect d P := by rw [C_mul',map_smul,smul_eq_mul]

theorem expect_ibp (i : Idx d) (P : Poly d) :
    expect d (X i * P) = expect d (pderiv i P) := by
  let e := Fintype.equivFin (Idx d)
  have h := integral_coordinate_mul_eval (e i) (rename e P)
  rw [pderiv_rename e.injective] at h
  change (∫ z, eval z (X i * P) ∂stdGaussianOn (Idx d)) =
    ∫ z, eval z (pderiv i P) ∂stdGaussianOn (Idx d)
  rw [integral_reindex e, integral_reindex e]
  simpa only [standardGaussian, stdGaussianPi, eval_rename, Function.comp_def, map_mul, eval_X] using h

def coeff (d : ℕ) := Real.sqrt 2 / (2 * Real.sqrt d)

def H (d : ℕ) : PolyMat (Idx d) d :=
  Matrix.of fun i j => C (coeff d) * (X (i,j) + X (j,i))

def T (d n : ℕ) : Poly d := C (d : ℝ)⁻¹ * (H d ^ n).trace

def M (d : ℕ) (L : List ℕ) : Poly d := (L.map (T d)).prod

theorem H_symm (n : ℕ) (i j : Fin d) : (H d ^ n) i j = (H d ^ n) j i := by
  have hh : (H d).IsSymm := by
    ext a b
    simp only [H, transpose_apply, of_apply, add_comm]
  exact congrFun (congrFun (hh.pow n).eq j) i

private theorem partial_H (i j : Fin d) :
    partialPolyMatrix (i,j) (H d) =
      Matrix.single i j (C (coeff d)) + Matrix.single j i (C (coeff d)) := by
  ext a b
  simp only [partialPolyMatrix_apply, H, of_apply, pderiv_mul, pderiv_C, zero_mul, zero_add,
    map_add, pderiv_X, Pi.single_apply, Matrix.add_apply, Matrix.single_apply, Prod.mk.injEq]
  simp [mul_add, eq_comm, and_comm]

private theorem partial_pow (i j : Fin d) (n : ℕ) :
    partialPolyMatrix (i,j) (H d ^ n) =
      ∑ k ∈ Finset.range n, H d ^ k * partialPolyMatrix (i,j) (H d) * H d ^ (n-1-k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', partialPolyMatrix_mul, ih, Finset.sum_range_succ', Finset.mul_sum,
      pow_zero, Matrix.one_mul, Nat.add_sub_cancel, Nat.sub_zero, add_comm]
    refine congrArg (fun x : PolyMat (Idx d) d => x + partialPolyMatrix (i,j) (H d) * H d ^ n) ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ',show n - (k + 1) = n - 1 - k by omega]
    simp only [Matrix.mul_assoc]

private lemma single_between (A B : PolyMat (Idx d) d) (i j a b : Fin d) (c : Poly d) :
    (A * Matrix.single i j c * B) a b = c * (A a i * B j b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same]; ring
  · intro l _ hlj
    rw [Matrix.mul_single_apply_of_ne c i j a l hlj, zero_mul]
  · simp

theorem partial_entry (i j a b : Fin d) (n : ℕ) :
    pderiv (i,j) ((H d ^ n) a b) =
      ∑ k ∈ Finset.range n, C (coeff d) * ((H d ^ k) a i * (H d ^ (n-1-k)) j b +
        (H d ^ k) a j * (H d ^ (n-1-k)) i b) := by
  rw [← partialPolyMatrix_apply, partial_pow, partial_H, Matrix.sum_apply]
  simp only [Matrix.add_mul, Matrix.add_apply, single_between, mul_add]


private lemma sum_entries (i j : Fin d) (a b : ℕ) :
    (∑ l, (H d ^ a) l i * (H d ^ b) j l) = (H d ^ (a+b)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [H_symm a l i, H_symm b j l]

private lemma trace_entries (a b : ℕ) :
    (∑ i, ∑ j, (H d ^ a) i j * (H d ^ b) i j) = (H d ^ (a+b)).trace := by
  rw [pow_add]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [H_symm b i j]

theorem partial_T (i j : Fin d) (n : ℕ) :
    pderiv (i,j) (T d n) =
      C ((d:ℝ)⁻¹ * (n:ℝ) * (2 * coeff d)) * (H d ^ (n-1)) i j := by
  simp only [T, pderiv_mul, pderiv_C, zero_mul, zero_add, Matrix.trace, Matrix.diag_apply,
    map_sum, partial_entry]
  rw [Finset.sum_comm]
  have h (k : ℕ) (hk : k ∈ Finset.range n) :
      (∑ l, C (coeff d) * ((H d ^ k) l i * (H d ^ (n-1-k)) j l +
        (H d ^ k) l j * (H d ^ (n-1-k)) i l)) =
        C (coeff d) * (2 * (H d ^ (n-1)) i j) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_entries, sum_entries,
      show k + (n-1-k) = n-1 from by have := Finset.mem_range.mp hk; omega,
      H_symm _ j i, two_mul]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [map_mul, map_natCast, map_ofNat]
  ring

private theorem divergence_H (n : ℕ) :
    (∑ i, ∑ j, pderiv (i,j) ((H d ^ n) i j)) =
      ∑ k ∈ Finset.range n, C (coeff d) *
        ((H d ^ k).trace * (H d ^ (n-1-k)).trace + (H d ^ (n-1)).trace) := by
  simp only [partial_entry]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, trace_entries]
  rw [show k + (n-1-k) = n-1 from by have := Finset.mem_range.mp hk; omega]
  simp only [Matrix.trace, Matrix.diag_apply, ← Finset.sum_mul]


/-! ## Gaussian integration by parts for arbitrary trace products -/

private lemma coeff_identity (d : ℕ) : 2 * coeff d * coeff d = (d:ℝ)⁻¹ := by
  unfold coeff
  rw [mul_assoc, ← sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [div_eq_mul_inv, mul_inv]
  ring

private def J (n : ℕ) (P : Poly d) :=
  C ((d:ℝ)⁻¹ * (2 * coeff d)) *
    ∑ i, ∑ j, (H d ^ n) i j * pderiv (i,j) P

private lemma J_mul (n : ℕ) (P Q : Poly d) :
    J n (P * Q) = J n P * Q + J n Q * P := by
  simp only [J, pderiv_mul, mul_add, Finset.sum_add_distrib]
  simp only [mul_assoc, Finset.sum_mul]
  rw [show (∑ i, ∑ j, (H d ^ n) i j * (P * pderiv (i,j) Q)) =
      (∑ i, ∑ j, (H d ^ n) i j * (pderiv (i,j) Q * P)) by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm P]]

private lemma J_T (n b : ℕ) :
    J (d := d) n (T d b) = C ((d:ℝ)⁻¹ ^ 2 * (2 * b)) * T d (n+(b-1)) := by
  unfold J
  simp only [partial_T, mul_left_comm ((H d ^ n) _ _) (C _), ← Finset.mul_sum, trace_entries]
  rw [T, ← mul_assoc (C _) (C _), ← mul_assoc (C _) (C _), ← map_mul, ← map_mul]
  have h : (d:ℝ)⁻¹ * (2 * coeff d) * ((d:ℝ)⁻¹ * (b:ℝ) * (2 * coeff d)) =
      (d:ℝ)⁻¹ ^ 2 * (2 * b) * (d:ℝ)⁻¹ := by
    calc
      _ = (d:ℝ)⁻¹ ^ 2 * (2 * b) * (2 * coeff d * coeff d) := by ring
      _ = _ := by rw [coeff_identity]
  rw [h]

private lemma trace_succ_eq (d n : ℕ) :
    (H d ^ (n+1)).trace = C (2 * coeff d) * ∑ i, ∑ j, X (i,j) * (H d ^ n) i j := by
  rw [pow_succ']
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h (i j : Fin d) : H d i j * (H d ^ n) j i =
      C (coeff d) * (X (i,j) * (H d ^ n) i j + X (j,i) * (H d ^ n) j i) := by
    rw [H_symm n i j]
    change C _ * (X _ + X _) * _ = _
    ring
  simp only [h, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => X (j,i) * (H d ^ n) j i)]
  rw [map_mul, map_ofNat]
  ring

private lemma ibp_traces (n : ℕ) (P : Poly d) :
    expect d (T d (n+1) * P) =
      expect d (C ((d:ℝ)⁻¹ * (2 * coeff d)) *
        (∑ i, ∑ j, pderiv (i,j) ((H d ^ n) i j)) * P) + expect d (J n P) := by
  rw [T, trace_succ_eq, ← mul_assoc, ← map_mul, mul_assoc, expect_C_mul, Finset.sum_mul]
  simp only [Finset.sum_mul, map_sum, mul_assoc (X _), expect_ibp, pderiv_mul, map_add,
    Finset.sum_add_distrib, J, expect_C_mul, mul_add]
  rw [mul_assoc (C _)]
  simp only [expect_C_mul, Finset.sum_mul, map_sum]


private lemma cut_terms (n : ℕ) :
    C ((d:ℝ)⁻¹ * (2 * coeff d)) *
      (∑ i, ∑ j, pderiv (i,j) ((H d ^ n) i j)) =
      ∑ k ∈ Finset.range n, (T d k * T d (n-1-k) + C (d:ℝ)⁻¹ * T d (n-1)) := by
  rw [divergence_H, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc (C _) (C _), ← map_mul, mul_assoc (d:ℝ)⁻¹, coeff_identity]
  simp only [map_mul, T]
  ring

private lemma expect_succ (n : ℕ) (P : Poly d) :
    expect d (T d (n+1) * P) =
      (∑ k ∈ Finset.range n, (expect d (T d k * (T d (n-1-k) * P)) +
        (d:ℝ)⁻¹ * expect d (T d (n-1) * P))) + expect d (J n P) := by
  rw [ibp_traces, cut_terms, Finset.sum_mul, map_sum]
  simp only [add_mul, map_add, mul_assoc, expect_C_mul]


/-! ## The Catalan recursion and asymptotic factorization -/

open Graph.OriginalEstimatesProof

private lemma even_sum (f : ℕ → ℝ) (h : ∀ i, f (2*i+1) = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (2*n+1), f k = ∑ k ∈ Finset.range (n+1), f (2*k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) + 1 = 2*n+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, h n, add_zero, Finset.sum_range_succ _ (n+1)]
    rw [show 2*n+1+1 = 2*(n+1) by omega]

theorem semicircle_recursion (n : ℕ) :
    unitSemicircleMoment (n+1) =
      ∑ k ∈ Finset.range n, unitSemicircleMoment k * unitSemicircleMoment (n-1-k) := by
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [unitSemicircleMoment_odd (show Odd (2*q+1) from ⟨q,rfl⟩)]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have := Finset.mem_range.mp hk
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [unitSemicircleMoment_odd (show Odd (2*q-1-2*r) from ⟨q-1-r,by omega⟩), mul_zero]
    · rw [unitSemicircleMoment_odd (show Odd (2*r+1) from ⟨r,rfl⟩), zero_mul]
  · rw [show 2*q+1+1 = 2*(q+1) by omega, unitSemicircleMoment_even, catalan_succ',
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => catalan x * catalan y) q,
      even_sum _ (fun i => by rw [unitSemicircleMoment_odd (show Odd (2*i+1) from ⟨i,rfl⟩),
        zero_mul])]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 2*q-2*k = 2*(q-k) by omega, unitSemicircleMoment_even, unitSemicircleMoment_even]

def reference (L : List ℕ) := (L.map unitSemicircleMoment).prod

private def weight (L : List ℕ) := L.sum + L.length

private lemma weight_cons (n : ℕ) (L : List ℕ) : weight (n :: L) = weight L + n + 1 := by
  simp only [weight, List.sum_cons, List.length_cons]
  omega

private lemma weight_append (L K : List ℕ) : weight (L ++ K) = weight L + weight K := by
  simp only [weight, List.sum_append, List.length_append]
  omega

theorem M_cons (d n : ℕ) (L : List ℕ) : M d (n :: L) = T d n * M d L := by simp [M]

private lemma M_append (d : ℕ) (L K : List ℕ) : M d (L ++ K) = M d L * M d K := by simp [M]

private lemma inv_dim : Tendsto (fun d : ℕ => (d:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.inv_tendsto_atTop

private lemma join_vanish {N : ℕ}
    (ih : ∀ L : List ℕ, weight L < N →
      Tendsto (fun d => expect d (M d L)) atTop (𝓝 (reference L)))
    (n : ℕ) (L K : List ℕ) (hw : weight K + weight L + n + 2 ≤ N) :
    Tendsto (fun d => expect d (J n (M d L) * M d K)) atTop (𝓝 0) := by
  induction L generalizing K with
  | nil =>
    simp only [M,List.map_nil,List.prod_nil,J,pderiv_one,mul_zero,Finset.sum_const_zero,
      zero_mul,map_zero]
    exact tendsto_const_nhds
  | cons b L hi =>
    rw [weight_cons] at hw
    have h1 := ih ((n + (b-1)) :: (L ++ K)) (by rw [weight_cons,weight_append]; omega)
    have h2 := hi (b :: K) (by rw [weight_cons]; omega)
    have h := ((((inv_dim.pow 2).mul_const (2 * (b:ℝ))).mul h1).add h2)
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_mul, add_zero, M_cons, M_append] at h
    simp only [M_cons,J_mul,J_T,add_mul,map_add,mul_assoc,expect_C_mul]
    simpa only [mul_assoc] using h


private lemma reference_cons (n : ℕ) (L : List ℕ) :
    reference (n :: L) = unitSemicircleMoment n * reference L := by simp [reference]

lemma T_zero (hd : 0 < d) : T d 0 = 1 := by
  have hp : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [T,pow_zero,Matrix.trace_one,Fintype.card_fin,
    ← map_natCast (C (σ := Idx d) (R := ℝ)) d, ← map_mul, inv_mul_cancel₀ hp, map_one]

private lemma traces_succ {N : ℕ}
    (ih : ∀ L : List ℕ, weight L < N →
      Tendsto (fun d => expect d (M d L)) atTop (𝓝 (reference L)))
    (n : ℕ) (L : List ℕ) (hw : weight L + n + 2 = N) :
    Tendsto (fun d => expect d (M d ((n+1) :: L))) atTop (𝓝 (reference ((n+1) :: L))) := by
  have hj := join_vanish ih n L [] (by simp [weight] at hw ⊢; omega)
  have he : ∀ d, M d [] = 1 := by simp [M]
  simp only [he,mul_one] at hj
  have hh (k : ℕ) (hk : k ∈ Finset.range n) :
      Tendsto (fun d => expect d (T d k * (T d (n-1-k) * M d L)) +
        (d:ℝ)⁻¹ * expect d (T d (n-1) * M d L)) atTop
        (𝓝 (unitSemicircleMoment k * unitSemicircleMoment (n-1-k) * reference L)) := by
    have := Finset.mem_range.mp hk
    have h1 := ih (k :: (n-1-k) :: L) (by rw [weight_cons,weight_cons]; omega)
    have h2 := ih ((n-1) :: L) (by rw [weight_cons]; omega)
    simpa only [zero_mul,add_zero,reference_cons,M_cons,mul_assoc] using h1.add (inv_dim.mul h2)
  simp only [M_cons,expect_succ,reference_cons,semicircle_recursion n, Finset.sum_mul]
  simpa only [add_zero] using (tendsto_finsetSum _ hh).add hj

/-- Joint convergence of all expected products of normalized traces. -/
theorem moments (L : List ℕ) :
    Tendsto (fun d => expect d (M d L)) atTop (𝓝 (reference L)) := by
  generalize hw : weight L = N
  induction N using Nat.strong_induction_on generalizing L with
  | ind N ih =>
    have hp (K : List ℕ) (hk : weight K < N) := ih (weight K) hk K rfl
    cases L with
    | nil =>
      have he (d : ℕ) : expect d (M d []) = 1 := by
        change (∫ z, eval z (M d []) ∂stdGaussianOn (Idx d)) = 1
        simp [M, stdGaussianOn]
      simp only [he,reference,List.map_nil,List.prod_nil]
      exact tendsto_const_nhds
    | cons a L =>
      rw [weight_cons] at hw
      cases a with
      | zero =>
        have h0 : unitSemicircleMoment 0 = 1 := by
          simpa only [Nat.mul_zero, catalan_zero, Nat.cast_one] using unitSemicircleMoment_even 0
        rw [reference_cons,h0,one_mul]
        refine (hp L (by omega)).congr' ?_
        filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
        rw [M_cons,T_zero hd,one_mul]
      | succ n => exact traces_succ hp n L (by omega)

/-- Expected empirical moments of the GOE with limiting support [-2,2]. -/
theorem moment (n : ℕ) :
    Tendsto (fun d => expect d (T d n)) atTop (𝓝 (unitSemicircleMoment n)) := by
  simpa [M,reference] using moments [n]

/-- The single-trace recursion at finite dimension. -/
theorem single_recursion (d n : ℕ) :
    expect d (T d (n+1)) =
      ∑ k ∈ Finset.range n, (expect d (T d k * T d (n-1-k)) +
        (d:ℝ)⁻¹ * expect d (T d (n-1))) := by
  simpa only [mul_one,J,pderiv_one,mul_zero,Finset.sum_const_zero,map_zero,add_zero]
    using expect_succ n (1 : Poly d)

/-- The two-trace recursion, retaining the finite-dimensional join term. -/
theorem pair_recursion (d n b : ℕ) :
    expect d (T d (n+1) * T d b) =
      (∑ k ∈ Finset.range n, (expect d (T d k * (T d (n-1-k) * T d b)) +
        (d:ℝ)⁻¹ * expect d (T d (n-1) * T d b))) +
      (d:ℝ)⁻¹ ^ 2 * (2 * b) * expect d (T d (n+(b-1))) := by
  rw [expect_succ,J_T,expect_C_mul]

end EllipsoidFitting.CriticalCLT.GOE
