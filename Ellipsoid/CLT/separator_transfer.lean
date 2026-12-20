import Ellipsoid.CLT.game_discrete
import Ellipsoid.CLT.game_rows
import Ellipsoid.Library.tighter.comparison_variance

/-! # Comparing Gaussian and rank-one finite games in either order of play -/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset TighterWindow
open private integral_pull from Ellipsoid.CLT.offset_rank_one

variable {d m : ℕ}

private def excess (x : Point d) := (chiSq d x - d)^4 / (d:ℝ)^3

private def majorant (x : Fin m → Lift.H d) :=
  2*(d:ℝ) + ∑ r, excess (Lift.g (x r))

private theorem majorant_nonneg (x : Fin m → Lift.H d) : 0 ≤ majorant x := by
  unfold majorant excess
  positivity

private theorem chi_le_majorant (hd : 0 < d) (x : Fin m → Lift.H d) (r : Fin m) :
    chiSq d (Lift.g (x r)) ≤ majorant x := by
  have h : 0 < (d:ℝ) := by positivity
  have hh (j : Fin m) : 0 ≤ excess (Lift.g (x j)) := by unfold excess; positivity
  unfold majorant
  refine le_trans ?_ (add_le_add le_rfl (Finset.single_le_sum
    (f := fun i => excess (Lift.g (x i))) (fun i _ => hh i) (Finset.mem_univ r)))
  by_cases hu : chiSq d (Lift.g (x r)) ≤ 2*d
  · exact hu.trans (le_add_of_nonneg_right (hh r))
  let u := chiSq d (Lift.g (x r)) - d
  have hv : (d:ℝ) ≤ u := by unfold u; linarith
  have hw : u ≤ u^4 / (d:ℝ)^3 := by
    rw [le_div_iff₀ (by positivity),pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le hv 3) (h.le.trans hv)
  exact le_trans (show chiSq d (Lift.g (x r)) ≤ 2*d + u by unfold u; linarith)
    (add_le_add le_rfl hw)

private theorem excess_int (d : ℕ) : Integrable (excess (d:=d)) (stdGaussianPi d) := by
  unfold excess
  exact (integrable_chiSq_sub_pow d 4).div_const _

private theorem integrable_pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ρ : Measure Y} {f : X → Y} {h : Y → ℝ}
    (hp : MeasurePreserving f ν ρ) (hh : Integrable h ρ) : Integrable (fun x => h (f x)) ν :=
  hp.integrable_comp_of_integrable hh

private theorem majorant_estimate (hd : 0 < d) (hm : m ≤ d^2) :
    Integrable (majorant (d:=d) (m:=m)) (iid (stdGaussian (Lift.H d)) m) ∧
    (∫ x, majorant x ∂iid (stdGaussian (Lift.H d)) m) ≤ 62*d := by
  let μ := iid (stdGaussian (Lift.H d)) m
  have hp (r : Fin m) : MeasurePreserving (fun x => Lift.g (x r)) μ (stdGaussianPi d) :=
    (Lift.g_preserving d).comp (measurePreserving_eval _ r)
  have hi (r : Fin m) : Integrable (fun x => excess (Lift.g (x r))) μ :=
    integrable_pull (hp r) (excess_int d)
  have hs : Integrable (fun x => ∑ r, excess (Lift.g (x r))) μ :=
    integrable_finsetSum _ fun r _ => hi r
  refine ⟨(integrable_const _).add hs, ?_⟩
  unfold majorant
  rw [integral_add (integrable_const _) hs,integral_finsetSum _ (fun r _ => hi r),integral_const]
  simp only [probReal_univ,one_smul]
  have h1 (r : Fin m) : (∫ x, excess (Lift.g (x r)) ∂μ) ≤ 60 * (d:ℝ)^2 / (d:ℝ)^3 := by
    rw [integral_pull (hp r) (h:=excess) (by unfold excess chiSq; fun_prop)]
    unfold excess
    rw [integral_div]
    exact div_le_div_of_nonneg_right (integral_chiSq_sub_fourth d) (by positivity)
  refine (add_le_add le_rfl (Finset.sum_le_sum fun r _ => h1 r)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm' : (m:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hm
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm' (by positivity))).trans_eq ?_
  field_simp
  ring

variable {I : Type*} [Fintype I] [Nonempty I] {S : Set (MatE d)} [Fintype S] [Nonempty S]

variable {J : Type*} [Fintype J] [Nonempty J]

/-- A coefficient vector and a matrix are assigned to each pair of
strategies. Taking the matrix from either player gives the two orders
of optimization. The fixed term also allows a shift in each observation. -/
def table (w : I → J → ℝ) (y : I → J → Fin m → ℝ) (k : I → J → S)
    (b : Fin m → MatE d) := pay w y k (fun r (B : S) => ⟪b r,B.val⟫)

omit [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] [Fintype J] [Nonempty J] in
private theorem table_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Ω → MatE d)
    (hi : ∀ B : MatE d, Integrable (fun x => ⟪f x,B⟫) μ)
    (w : I → J → ℝ) (y : I → J → Fin m → ℝ) (k : I → J → S) (i : I) (j : J) :
    Integrable (fun x => table w y k (fun r => f (x r)) i j) (iid μ m) := by
  unfold table pay
  have hx : Integrable (fun x : Fin m → Ω => ∑ r, y i j r * ⟪f (x r),(k i j).val⟫) (iid μ m) := by
    refine integrable_finsetSum _ fun r _ => ?_
    exact ((measurePreserving_eval (fun _ : Fin m => μ) r).integrable_comp_of_integrable
      (hi (k i j).val)).const_mul _
  exact (integrable_const (w i j)).add hx

private theorem gaussian_int (B : MatE d) :
    Integrable (fun x => ⟪x,B⟫) (stdGaussian (MatE d)) :=
  IsGaussian.integrable_id.inner_const B

private theorem rank_int (B : MatE d) :
    Integrable (fun x => ⟪feature x,B⟫) (stdGaussianPi d) := by
  simp_rw [feature_inner,rankOne_evaluation]
  exact ((KS216.integrable_quadForm_std (toMat B)).sub (integrable_const _)).const_mul _

/-- Smooth comparison in either order of play.
Paper: Proposition 3.5. -/
theorem smooth_comparison (hd : 0 < d) (hm : m ≤ d^2) {a ε β : ℝ}
    (w : I → J → ℝ) (y : I → J → Fin m → ℝ) (k : I → J → S)
    (hn : ∀ i j, (∑ r, y i j r ^ 2) ≤ 1) (he : ∀ i j r, |y i j r| ≤ ε)
    (hε : 0 ≤ ε) (hβ : 0 < β) (h : ∀ B ∈ S, (toMat B).IsHermitian) (ha : 0 ≤ a)
    (hc : ∀ B ∈ S, ‖toMat B‖ ≤ a) :
    |(∫ b, minmax β (table w y k b) ∂iid (stdGaussian (MatE d)) m) -
      (∫ x, minmax β (table w y k (fun r => feature (x r))) ∂iid (stdGaussianPi d) m)| ≤
        5952 * β^2 * ε * a^3 * d := by
  obtain ⟨hrows,hsum⟩ := common_weight_bound w y k hn he hε hβ
  obtain ⟨hi,hu⟩ := majorant_estimate hd hm
  have hc' (x : Fin m → Lift.H d) (b : Fin m → S → ℝ) :
      ∑ r, mass3 w y k β b r * chiSq d (Lift.g (x r)) ≤ (24*β^2*ε) * majorant x := by
    refine (Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
      (chi_le_majorant hd x r) (mass3_nonneg w y k β b r))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hsum b) (majorant_nonneg x)
  have hv := Lift.compare h ha hc hrows (hi.const_mul (24*β^2*ε)) hc'
  rw [integral_const_mul] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity))
    (by positivity)).trans_eq (by ring))

/-- Finite min-max comparison with explicit entropy and interpolation costs.
The matrix can depend on the minimizing strategy, the maximizing strategy
or both. A shift `z` contributes `w i j = ∑ r, y i j r * z r`.
Paper: Proposition 3.5. -/
theorem finite_comparison (hd : 0 < d) (hm : m ≤ d^2) {K ε β : ℝ}
    (w : I → J → ℝ) (y : I → J → Fin m → ℝ) (k : I → J → S)
    (hn : ∀ i j, (∑ r, y i j r ^ 2) ≤ 1) (he : ∀ i j r, |y i j r| ≤ ε)
    (hε : 0 ≤ ε) (hβ : 0 < β) (h : ∀ B ∈ S, (toMat B).IsHermitian) (hK : 0 ≤ K)
    (hc : ∀ B ∈ S, ‖toMat B‖ ≤ K / √d) :
    |(∫ b, finiteValue (table w y k b) ∂iid (stdGaussian (MatE d)) m) -
      (∫ x, finiteValue (table w y k (fun r => feature (x r))) ∂iid (stdGaussianPi d) m)| ≤
      Real.log (Fintype.card I * Fintype.card J : ℝ)/β + 5952 * β^2 * ε * K^3 / √d := by
  have ht := expected_comparison (μ:=iid (stdGaussian (MatE d)) m) (ν:=iid (stdGaussianPi d) m)
    hβ (table w y k) (fun x => table w y k (fun r => feature (x r)))
    (table_int (fun b => b) gaussian_int w y k) (table_int feature rank_int w y k)
  refine ht.trans (add_le_add le_rfl ?_)
  refine (smooth_comparison hd hm w y k hn he hε hβ h (a:=K/√d) (by positivity) hc).trans_eq ?_
  rw [div_pow,show (√(d:ℝ))^3 = d * √d by rw [pow_succ,Real.sq_sqrt (by positivity)]]
  field_simp

/-- Rank-one versus GOE comparison for the exact finite game. Each strategy
pair chooses its own matrix, direction and shift. Transposing the table
exchanges the players, and negating both `w` and `y` reverses the extrema.
Paper: Proposition 3.5. -/
theorem finite_game_comparison (hd : 0 < d) (hm : m ≤ d^2) {K ε β : ℝ}
    (w : I → J → ℝ) (y : I → J → Fin m → ℝ) (X : I → J → MatE d)
    (hn : ∀ i j, (∑ r, y i j r ^ 2) ≤ 1) (he : ∀ i j r, |y i j r| ≤ ε)
    (hε : 0 ≤ ε) (hβ : 0 < β) (h : ∀ i j, (toMat (X i j)).IsHermitian) (hK : 0 ≤ K)
    (hc : ∀ i j, ‖toMat (X i j)‖ ≤ K / √d) :
    |(∫ x, finiteValue (fun i j => w i j + ∑ r, y i j r * ⟪feature (x r),X i j⟫)
        ∂iid (stdGaussianPi d) m) -
      (∫ b, finiteValue (fun i j => w i j + ∑ r, y i j r * ⟪b r,X i j⟫)
        ∂iid (stdGaussian (MatE d)) m)| ≤
      Real.log (Fintype.card I * Fintype.card J : ℝ)/β + 5952 * β^2 * ε * K^3 / √d := by
  let S := Set.range (Function.uncurry X)
  let : Fintype S := (Set.finite_range (Function.uncurry X)).fintype
  let k : I → J → S := fun i j => ⟨X i j, ⟨(i,j), rfl⟩⟩
  let : Nonempty S := ⟨k (Classical.arbitrary I) (Classical.arbitrary J)⟩
  rw [abs_sub_comm]
  refine finite_comparison hd hm w y k hn he hε hβ ?_ hK ?_
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact h i j
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact hc i j

omit [Nonempty I] [Nonempty J] in
private theorem full_eq (z : I → Fin m → ℝ) (β : ℝ) :
    full (J:=J) z β = fun b => minmax β (pay (0 : I → J → ℝ) (fun i _ => z i) (fun _ j => j) b) := by
  funext b
  unfold full
  apply congrArg (minmax β)
  funext i j
  simp only [score,pay,Pi.zero_apply,zero_add]

theorem full_abs {z : I → Fin m → ℝ} (hz : ∀ i r, |z i r| ≤ 1)
    {β : ℝ} (hβ : 0 < β) (b : Fin m → J → ℝ) :
    |full z β b| ≤ (∑ r, ‖b r‖) + log (Fintype.card J) / β + log (Fintype.card I) / β := by
  rw [full_eq]
  simpa only [norm_zero,add_zero] using pay_abs (0 : I → J → ℝ)
    (fun i _ => z i) (fun _ j => j) (fun i _ => hz i) hβ b

def game (z : I → Fin m → ℝ) (S : Set (MatE d)) [Fintype S] (β : ℝ)
    (b : Fin m → MatE d) := full z β (fun r (B : S) => ⟪b r,B.val⟫)

theorem game_cont (z : I → Fin m → ℝ) (β : ℝ) : Continuous (game z S β) := by
  have hc : Continuous (full (J:=S) z β) := by
    rw [full_eq]
    exact (pay_contDiff _ _ _ β).continuous
  exact hc.comp
    (show Continuous (fun (x : Fin m → MatE d) r (B : S) => ⟪x r,B.val⟫) by fun_prop)

/-- Universality for a smooth min-max with a light outer direction and
an operator norm cap on each matrix in the inner family. -/
theorem transfer (hd : 0 < d) (hm : m ≤ d^2) {a ε β : ℝ} {z : I → Fin m → ℝ}
    (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (hε : 0 ≤ ε) (hβ : 0 < β) (h : ∀ B ∈ S, (toMat B).IsHermitian) (ha : 0 ≤ a)
    (hc : ∀ B ∈ S, ‖toMat B‖ ≤ a) :
    (∫ b, game z S β b ∂iid (stdGaussian (MatE d)) m) ≤
      (∫ x, game z S β (fun r => feature (x r)) ∂iid (stdGaussianPi d) m) +
        5952 * β^2 * ε * a^3 * d := by
  have hv := smooth_comparison hd hm (fun (_ : I) (_ : S) => 0)
    (fun i (_ : S) => z i) (fun _ B => B) (fun i _ => (hn i).le) (fun i _ => he i)
    hε hβ h ha hc
  have ht (b : Fin m → MatE d) :
      minmax β (table (fun (_ : I) (_ : S) => 0) (fun i (_ : S) => z i) (fun _ B => B) b) =
        game z S β b := by rw [game,full_eq]; rfl
  simp_rw [ht] at hv
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hv)

end EllipsoidFitting.CriticalCLT.Separator.Soft
