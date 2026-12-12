import roadmap.ellipsoid_clt_separator_interpolation
import tighter.comparison_variance

/-!
# Transferring a Gaussian min-max margin to centered rank-one rows

The fourth moment of a centered chi-square variable gives a convenient
integrable majorant for the maximum of the row lengths squared. The cost
of interpolation is independent of the number of rows up to d squared.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset TighterWindow
open private chi_imp integral_pull from roadmap.ellipsoid_clt_offset_rank_one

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

def game (z : I → Fin m → ℝ) (S : Set (MatE d)) [Fintype S] (β : ℝ)
    (b : Fin m → MatE d) := full z β (fun r (B : S) => ⟪b r,B.val⟫)

theorem game_cont (z : I → Fin m → ℝ) (β : ℝ) : Continuous (game z S β) := by
  exact (full_contDiff z β).continuous.comp
    (show Continuous (fun (x : Fin m → MatE d) r (B : S) => ⟪x r,B.val⟫) by fun_prop)

/- Universality for a smooth min-max with a light outer direction and
an operator norm cap on each matrix in the inner family. -/
private theorem raw_transfer (hd : 0 < d) (hm : m ≤ d^2) {a ε β : ℝ} {z : I → Fin m → ℝ}
    (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (hε : 0 ≤ ε) (hβ : 0 < β) (h : ∀ B ∈ S, (toMat B).IsHermitian) (ha : 0 ≤ a)
    (hc : ∀ B ∈ S, ‖toMat B‖ ≤ a) :
    (∫ x, game z S β (fun r => Lift.G (x r)) ∂iid (stdGaussian (Lift.H d)) m) ≤
      (∫ x, game z S β (fun r => feature (Lift.g (x r))) ∂iid (stdGaussian (Lift.H d)) m) +
        5952 * β^2 * ε * a^3 * d := by
  obtain ⟨hi,hu⟩ := majorant_estimate hd hm
  have hv := compare (Lift.ensemble h) hn he hε hβ ((chi_imp d).const_mul (a^3))
    (fun x => by unfold chiSq; positivity) (Lift.triple_bound h ha hc)
    (hi.const_mul (a^3)) (fun x => mul_nonneg (by positivity) (majorant_nonneg x))
    (fun x r => mul_le_mul_of_nonneg_left (chi_le_majorant hd x r) (by positivity))
  simp_rw [Lift.L_eq,Lift.Q_eq] at hv
  rw [integral_const_mul] at hv
  refine hv.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity))
    (by positivity)).trans_eq (by ring)

private theorem pull_rows {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ρ : Measure Y} [IsProbabilityMeasure ρ] {f : X → Y}
    {T : (Fin m → Y) → ℝ} (hp : MeasurePreserving f ν ρ) (ht : Measurable T) :
    (∫ x, T (fun r => f (x r)) ∂iid ν m) = ∫ y, T y ∂iid ρ m :=
  integral_pull (measurePreserving_pi _ _ (f:=fun _ => f) (fun _ => hp)) ht

private theorem pull_L (z : I → Fin m → ℝ) (β : ℝ) :
    (∫ x, game z S β (fun r => Lift.G (x r)) ∂iid (stdGaussian (Lift.H d)) m) =
    (∫ b, game z S β b ∂iid (stdGaussian (MatE d)) m) :=
  pull_rows (Lift.G_preserving d) (game_cont z β).measurable

private theorem pull_Q (z : I → Fin m → ℝ) (β : ℝ) :
    (∫ x, game z S β (fun r => feature (Lift.g (x r))) ∂iid (stdGaussian (Lift.H d)) m) =
    (∫ x, game z S β (fun r => feature (x r)) ∂iid (stdGaussianPi d) m) := by
  have hF : Measurable (fun (x : Fin m → Point d) r => feature (x r)) :=
    Measurable.of_eval (fun r => (measurable_feature d).comp (measurable_pi_apply r))
  have hB := (game_cont (S:=S) z β).measurable
  exact pull_rows (Lift.g_preserving d) (T:=fun x => game z S β (fun r => feature (x r)))
    (hB.comp hF)

/-- Universality for a smooth min-max with a light outer direction and
an operator norm cap on each matrix in the inner family. -/
theorem transfer (hd : 0 < d) (hm : m ≤ d^2) {a ε β : ℝ} {z : I → Fin m → ℝ}
    (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (hε : 0 ≤ ε) (hβ : 0 < β) (h : ∀ B ∈ S, (toMat B).IsHermitian) (ha : 0 ≤ a)
    (hc : ∀ B ∈ S, ‖toMat B‖ ≤ a) :
    (∫ b, game z S β b ∂iid (stdGaussian (MatE d)) m) ≤
      (∫ x, game z S β (fun r => feature (x r)) ∂iid (stdGaussianPi d) m) +
        5952 * β^2 * ε * a^3 * d := by
  rw [← pull_L,← pull_Q]
  exact raw_transfer hd hm hn he hε hβ h ha hc

end EllipsoidFitting.CriticalCLT.Separator.Soft
