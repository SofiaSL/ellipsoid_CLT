import roadmap.ellipsoid_clt_separator_soft

/-!
# Summing third derivatives over all rows of a soft min-max

All rows have the same outer Gibbs probability at a given array of payoffs.
For unit directions with coordinate bound ε, the sum of the third derivative
masses therefore costs at most 24 β² ε.
-/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset Offset.Gibbs
open private smooth_le le_smooth from roadmap.ellipsoid_clt_offset_smoothing

variable {J I R : Type*} [Fintype J] [Fintype I] [Fintype R]
variable [Nonempty I] [Nonempty J]

def minmax (β : ℝ) (u : I → J → ℝ) :=
  smooth β fun i => smooth (-β) (u i)

omit [Nonempty I] in
lemma neg_beta (β : ℝ) (u : I → ℝ) :
    smooth (-β) u = -smooth β (fun i => -u i) := by
  simp [smooth,neg_div,div_neg]

private lemma smooth_abs {β : ℝ} (hβ : 0 < β) {u : I → ℝ} {M : ℝ}
    (h : ∀ i, |u i| ≤ M) :
    |smooth β u| ≤ M + log (Fintype.card I) / β := by
  apply abs_le.mpr
  constructor
  · rw [neg_add]
    exact le_smooth hβ u fun i => (abs_le.mp (h i)).1
  · classical
    let i := Classical.arbitrary I
    exact ((smooth_le hβ u i).trans (abs_le.mp (h i)).2).trans
      (le_add_of_nonneg_right (div_nonneg (log_natCast_nonneg _) hβ.le))

theorem minmax_abs {β : ℝ} (hβ : 0 < β) {u : I → J → ℝ} {M : ℝ}
    (h : ∀ i j, |u i j| ≤ M) :
    |minmax β u| ≤ M + log (Fintype.card J) / β + log (Fintype.card I) / β := by
  refine smooth_abs hβ fun i => ?_
  rw [neg_beta,abs_neg]
  exact smooth_abs hβ fun j => by simpa using h i j

variable [DecidableEq J]

theorem minmaxTest_value (w : I → J → ℝ) (a : I → ℝ) {β : ℝ} (hβ : 0 < β) (x : J → ℝ) :
    (minmaxTest w a hβ).F x = minmax β (fun i j => w i j + a i * x j) := rfl

theorem minmaxTest_growth (w : I → J → ℝ) {a : I → ℝ} {β : ℝ} (hβ : 0 < β)
    (ha : ∀ i, |a i| ≤ 1) :
    ∃ K : ℝ, ∀ x, |(minmaxTest w a hβ).F x| ≤ K * (1+‖x‖) := by
  let M := ∑ i, ∑ j, |w i j|
  let C := M + log (Fintype.card J) / β + log (Fintype.card I) / β
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0 ≤ C := add_nonneg (add_nonneg hM (div_nonneg (log_natCast_nonneg _) hβ.le))
    (div_nonneg (log_natCast_nonneg _) hβ.le)
  refine ⟨C+1,fun x => ?_⟩
  rw [minmaxTest_value]
  have hu (i : I) (j : J) : |w i j + a i * x j| ≤ M + ‖x‖ := by
    have hj : |x j| ≤ ‖x‖ := by simpa using norm_le_pi_norm x j
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.single_le_sum (f:=fun k => |w i k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun k => ∑ l, |w k l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans hj
  refine (minmax_abs hβ hu).trans ?_
  change _ ≤ (C+1)*(1+‖x‖)
  calc _ = C+‖x‖ := by unfold C; ring
       _ ≤ _ := by linarith only [mul_nonneg hC (norm_nonneg x)]

def score (z : I → R → ℝ) (b : R → J → ℝ) (i : I) (j : J) := ∑ r, z i r * b r j

def offset [DecidableEq R] (z : I → R → ℝ) (b : R → J → ℝ) (r : R) (i : I) (j : J) :=
  ∑ s ∈ Finset.univ.erase r, z i s * b s j

def rowTest [DecidableEq R] (z : I → R → ℝ) (b : R → J → ℝ) {β : ℝ} (hβ : 0 < β)
    (r : R) := minmaxTest (offset z b r) (fun i => z i r) hβ

variable [DecidableEq R]

omit [Fintype J] [Fintype I] [Nonempty I] [Nonempty J] [DecidableEq J] in
theorem offset_add (z : I → R → ℝ) (b : R → J → ℝ) (r : R) (i : I) (j : J) :
    offset z b r i j + z i r * b r j = score z b i j :=
  Finset.sum_erase_add _ (fun s => z i s * b s j) (Finset.mem_univ r)

theorem rowTest_value (z : I → R → ℝ) (b : R → J → ℝ) {β : ℝ} (hβ : 0 < β) (r : R) :
    (rowTest z b hβ r).F (b r) = minmax β (score z b) := by
  rw [rowTest,minmaxTest_value]
  simp only [offset_add]

theorem rowTest_update (z : I → R → ℝ) (b : R → J → ℝ) {β : ℝ} (hβ : 0 < β) (r : R)
    (x : J → ℝ) :
    (rowTest z b hβ r).F x = minmax β (score z (Function.update b r x)) := by
  rw [rowTest,minmaxTest_value]
  congr 1
  funext i j
  rw [← offset_add z (Function.update b r x) r i j, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun s hs => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]

private def softProb (β : ℝ) (u : I → J → ℝ) (i : I) :=
  exp (-β * smooth (-β) (u i)) / (∑ k, exp (-β * smooth (-β) (u k)))

omit [Nonempty I] in
private theorem mass_eq (z : I → R → ℝ) (b : R → J → ℝ) {β : ℝ} (hβ : 0 < β) (r : R) :
    rowMass (offset z b r) (fun i => z i r) hβ (b r) 3 =
      ∑ i, softProb β (score z b) i * |z i r|^3 := by
  have he (i : I) : (innerTest (offset z b r i) (z i r) hβ).F (b r) =
      smooth (-β) (score z b i) := by
    change smooth (-β) (fun j => offset z b r i j + z i r*b r j) = _
    simp only [offset_add]
  simp only [rowMass,avg,prob,Z,wt,softProb,he]

omit [Nonempty J] [DecidableEq J] [DecidableEq R] [Fintype R] in
private theorem softProb_sum (β : ℝ) (u : I → J → ℝ) : ∑ i, softProb β u i = 1 := by
  unfold softProb
  rw [← Finset.sum_div,div_self (ne_of_gt (Finset.sum_pos (fun _ _ => exp_pos _)
    Finset.univ_nonempty))]

theorem rowTest_third_sum (z : I → R → ℝ) (b : R → J → ℝ) {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hz : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε) :
    ∑ r, (rowTest z b hβ r).m3 (b r) ≤ 24*β^2*ε := by
  have h r := (minmax_bounds (offset z b r) (fun i => z i r) hβ (b r)).2.2
  refine (Finset.sum_le_sum fun r _ => h r).trans ?_
  simp_rw [mass_eq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc _ ≤ ∑ i, softProb β (score z b) i * ε := by
          apply Finset.sum_le_sum
          intro i _
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by unfold softProb; positivity)
          calc _ ≤ ∑ r, z i r ^ 2 * ε := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  rw [pow_succ, sq_abs]
                  exact mul_le_mul_of_nonneg_left (he _ _) (sq_nonneg _)
               _ = ε := by rw [← Finset.sum_mul,hz,one_mul]
       _ = _ := by rw [← Finset.sum_mul,softProb_sum,one_mul]


omit [Fintype R] [DecidableEq R] in
theorem rowMass_le_one (w : I → J → ℝ) {a : I → ℝ} {β : ℝ} (hβ : 0 < β)
    (ha : ∀ i, |a i| ≤ 1) (x : J → ℝ) (k : ℕ) : rowMass w a hβ x k ≤ 1 :=
  (avg_mono _ _ _ (fun i => pow_le_one₀ (abs_nonneg _) (ha i))).trans_eq (avg_const _ _ _ _)

def derivatives (w : I → J → ℝ) {a : I → ℝ} {β : ℝ} (hβ : 0 < β) (ha : ∀ i, |a i| ≤ 1) :
    let F := (minmaxTest w a hβ).F
    Derivatives F (24*(1+β^2)) (∃ K : ℝ, ∀ x, |F x| ≤ K*(1+‖x‖)) := by
  let U := minmaxTest w a hβ
  refine ⟨U.d1,U.d2,U.d3,U.cont,U.cont1,U.cont2,U.cont3,minmaxTest_growth w hβ ha,
    ?_,?_,?_,by positivity,U.chain,U.chain1,U.chain2⟩
  · intro x i
    have h := (minmax_bounds w a hβ x).1.trans (rowMass_le_one w hβ ha x 1)
    exact (Finset.single_le_sum (f:=fun j => |U.d1 x j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (h.trans (by linarith only [sq_nonneg β]))
  · intro x i j
    have h := (minmax_bounds w a hβ x).2.1.trans
      (mul_le_of_le_one_right (by positivity) (rowMass_le_one w hβ ha x 2))
    have h4 : 4*β ≤ 24*(1+β^2) := by nlinarith only [sq_nonneg β,sq_nonneg (β-1)]
    exact (Finset.single_le_sum (f:=fun k => |U.d2 x i k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans ((Finset.single_le_sum (f:=fun k => ∑ l, |U.d2 x k l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (h.trans h4))
  · intro x
    exact (minmax_bounds w a hβ x).2.2.trans
      ((mul_le_of_le_one_right (by positivity) (rowMass_le_one w hβ ha x 3)).trans (by linarith))

theorem row_derivatives_sum (z : I → R → ℝ) (b : R → J → ℝ) {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hz : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (h1 : ∀ i r, |z i r| ≤ 1) :
    ∑ r, (derivatives (offset z b r) hβ (a := fun i => z i r) (fun i => h1 i r)).mass (b r) ≤
      24*β^2*ε := rowTest_third_sum z b hβ hz he

end EllipsoidFitting.CriticalCLT.Separator.Soft
