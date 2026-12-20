import Ellipsoid.CLT.game_derivatives
import Ellipsoid.CLT.offset_rank_one

/-! # A simultaneous comparison for both orders of finite play

Every strategy pair selects a matrix and a direction in the row space.
Their joint Gibbs weights are the same for every partial derivative, so
the total cost is bounded by the largest cubic sum of a direction.
-/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset

variable {I J K : Type*} {m : ℕ}

/-- The deterministic payoff can depend on both strategies, as can the
row direction and the matrix selected for measurement. -/
def pay (w : I → J → ℝ) (a : I → J → Fin m → ℝ) (k : I → J → K)
    (b : Fin m → K → ℝ) (i : I) (j : J) :=
  w i j + ∑ r, a i j r * b r (k i j)

variable [Fintype I] [Fintype J]
variable (w : I → J → ℝ) (a : I → J → Fin m → ℝ) (k : I → J → K)

/-- The third derivative bound for one row, averaged with the Gibbs
weights of the full table of payoffs. -/
def mass3 (β : ℝ) (b : Fin m → K → ℝ) (r : Fin m) :=
  24*β^2 * pairMean β (pay w a k b) (fun i j => |a i j r|^3)

theorem mass3_nonneg (β : ℝ) (b : Fin m → K → ℝ) (r : Fin m) :
    0 ≤ mass3 w a k β b r := by
  unfold mass3 pairMean
  positivity

private lemma mean_le {T : Type*} [Fintype T] [Nonempty T] (v f : T → ℝ) {C : ℝ}
    (hf : ∀ i, f i ≤ C) : ∑ i, exp (v i) / (∑ t, exp (v t)) * f i ≤ C := by
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (by positivity)).trans_eq ?_
  rw [← Finset.sum_mul,← Finset.sum_div,div_self (ne_of_gt (Finset.sum_pos
    (fun _ _ => exp_pos _) Finset.univ_nonempty)),one_mul]

private lemma sum_pairMean (β : ℝ) (u : I → J → ℝ) (f : Fin m → I → J → ℝ) :
    (∑ r, pairMean β u (f r)) = pairMean β u (fun i j => ∑ r, f r i j) := by
  unfold pairMean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [Finset.mul_sum]

variable [Nonempty I] [Nonempty J]

/-- The same Gibbs law is used in every row. Summing before bounding
the mean therefore incurs no factor depending on the number of rows.
Paper: Lemma 3.4. -/
theorem mass3_sum {β ε : ℝ} (hn : ∀ i j, (∑ r, a i j r ^ 2) ≤ 1)
    (he : ∀ i j r, |a i j r| ≤ ε) (hε : 0 ≤ ε) (b : Fin m → K → ℝ) :
    (∑ r, mass3 w a k β b r) ≤ 24*β^2*ε := by
  unfold mass3
  rw [← Finset.mul_sum,sum_pairMean]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mean_le _ _
  intro i
  apply mean_le _ _
  intro j
  calc
    _ ≤ ∑ r, a i j r ^ 2 * ε := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [pow_succ,sq_abs]
      exact mul_le_mul_of_nonneg_left (he i j r) (sq_nonneg _)
    _ ≤ ε := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hε (hn i j)

private lemma pairMean_cont (β : ℝ) (f : I → J → ℝ) :
    Continuous (fun u => pairMean β u f) := by
  have ho (i : I) : Continuous (fun u : I → J → ℝ => exp (-β * smooth (-β) (u i))) :=
    (continuous_const.mul ((smooth_contDiff _).continuous.comp (continuous_apply i))).rexp
  have hi (i : I) (j : J) : Continuous (fun u : I → J → ℝ => exp (β * u i j)) := by fun_prop
  unfold pairMean
  refine continuous_finsetSum _ fun i _ =>
    ((ho i).div (continuous_finsetSum _ fun l _ => ho l) (fun _ =>
      ne_of_gt (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty))).mul ?_
  exact continuous_finsetSum _ fun j _ =>
    ((hi i j).div (continuous_finsetSum _ fun l _ => hi i l) (fun _ =>
      ne_of_gt (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty))).mul_const _

variable [Fintype K]

theorem pay_contDiff (β : ℝ) : ContDiff ℝ 1 (fun b => minmax β (pay w a k b)) := by
  apply (smooth_contDiff (I:=I) β).comp (f:=fun b => fun i => smooth (-β) (pay w a k b i))
  refine contDiff_pi.mpr fun i => (smooth_contDiff (I:=J) (-β)).comp
    (f:=fun b => pay w a k b i) ?_
  unfold pay
  fun_prop

theorem pay_abs {β : ℝ} (ha : ∀ i j r, |a i j r| ≤ 1) (hβ : 0 < β) (b : Fin m → K → ℝ) :
    |minmax β (pay w a k b)| ≤
      (∑ r, ‖b r‖) + ‖w‖ + log (Fintype.card J) / β + log (Fintype.card I) / β := by
  refine minmax_abs hβ fun i j => ?_
  rw [add_comm _ ‖w‖,pay]
  refine (abs_add_le _ _).trans (add_le_add ?_
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)))
  · simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (w i) j).trans (norm_le_pi_norm w i)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha i j r)).trans
      (by simpa using norm_le_pi_norm (b r) (k i j))

variable [Nonempty K]

/-- Both orders of the finite game use a single comparison. A partial
row is affine, since all other rows contribute to its constant term.
Paper: Lemma 3.4. -/
theorem pay_rows {β : ℝ} (hn : ∀ i j, (∑ r, a i j r ^ 2) ≤ 1) (hβ : 0 < β) :
    RowTest (fun b => minmax β (pay w a k b)) (mass3 w a k β) (24*(1+β^2)) := by
  classical
  have ha (i : I) (j : J) (r : Fin m) : |a i j r| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow]
    exact (Finset.single_le_sum (f := fun l => a i j l ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ r)).trans (hn i j)
  refine ⟨pay_contDiff w a k β,?_,?_,?_,?_⟩
  · refine ⟨‖w‖ + log (Fintype.card J) / β + log (Fintype.card I) / β,fun b => ?_⟩
    rw [← add_assoc,← add_assoc]
    exact pay_abs w a k ha hβ b
  · intro r
    exact ((pairMean_cont β (fun i j => |a i j r|^3)).comp
      (show Continuous (pay w a k) by unfold pay; fun_prop)).const_mul _
  · intro b r
    rw [Real.norm_of_nonneg (mass3_nonneg _ _ _ _ _ _)]
    exact (Finset.single_le_sum (f:=mass3 w a k β b) (fun _ _ => mass3_nonneg _ _ _ _ _ _)
      (Finset.mem_univ r)).trans ((mass3_sum w a k hn ha zero_le_one b).trans (by linarith))
  · intro b r
    let c (i : I) (j : J) := w i j + ∑ l ∈ Finset.univ.erase r, a i j l * b l (k i j)
    have hu (x : K → ℝ) : pay w a k (Function.update b r x) =
        fun i j => c i j + a i j r * x (k i j) := by
      funext i j
      unfold c pay
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),Function.update_self,add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    obtain ⟨D,hf,hm⟩ := game_derivatives c (fun i j => a i j r) k hβ (fun i j => ha i j r)
    refine ⟨D,fun x => ?_,fun x => ?_⟩
    · rw [hu,hf]
    · rw [mass3,hu]
      exact hm x

/-- The row restrictions of a smooth finite game admit third derivative
bounds whose sum is at most `24*β^2*ε` at every array. Taking `k i j = (i,j)`
gives the full array of the paper. Repeated coordinates are allowed.
Paper: Lemma 3.4. -/
theorem common_weight_bound {β ε : ℝ} (hn : ∀ i j, (∑ r, a i j r ^ 2) ≤ 1)
    (he : ∀ i j r, |a i j r| ≤ ε) (hε : 0 ≤ ε) (hβ : 0 < β) :
    RowTest (fun b => minmax β (pay w a k b)) (mass3 w a k β) (24*(1+β^2)) ∧
    ∀ b, (∑ r, mass3 w a k β b r) ≤ 24*β^2*ε :=
  ⟨pay_rows w a k hn hβ, mass3_sum w a k hn he hε⟩

end EllipsoidFitting.CriticalCLT.Separator.Soft
