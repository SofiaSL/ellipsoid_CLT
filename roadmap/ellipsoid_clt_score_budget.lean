import roadmap.ellipsoid_clt_score_moment

/-!
# Expected cost of replacing the dependent weights

Outside the usual operator norm event we bound the design by its
squared Frobenius norm. A pointwise quadratic bound on each row's
length makes the exceptional-event contribution linear in the number
of rows.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Real Matrix Finset
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d m : ℕ} {S : MatE d}

theorem pull {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'} {F : Ω' → ℝ}
    (hf : MeasurePreserving f μ ν) (hF : Integrable F ν) :
    (∫ x, F (f x) ∂μ) = ∫ y, F y ∂ν := by
  rw [← hf.map_eq] at hF ⊢
  exact (integral_map hf.measurable.aemeasurable hF.aestronglyMeasurable).symm

def penalty (z : Cloud d m) :=
  {y : Cloud d m | ¬designGood univ y}.indicator (fun _ => 2*(d:ℝ)) z

def price (z : Cloud d m) (i : Fin m) :=
  (z i ⬝ᵥ z i - d)^2 / (d:ℝ) + penalty z

def budget (z : Cloud d m) := 25*m + ∑ i, price z i

theorem budget_nonneg (z : Cloud d m) : 0 ≤ budget z := by
  have hp : 0 ≤ penalty z := Set.indicator_nonneg (fun _ _ => by positivity) z
  unfold budget price
  positivity

theorem budget_bound (hd : 0 < d) (z : Cloud d m) : ColBound z univ (budget z) := by
  by_cases h : designGood univ z
  · intro u
    refine (h u).trans (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg _))
    rw [card_univ,Fintype.card_fin]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => add_nonneg (by positivity)
      (Set.indicator_nonneg (fun _ _ => by positivity) z))
  · have hp : penalty z = 2*(d:ℝ) := Set.indicator_of_mem h _
    have he (i : Fin m) : z i ⬝ᵥ z i ≤ price z i := by
      rw [price,hp,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (2*(z i ⬝ᵥ z i) - 3*d),sq_nonneg (d:ℝ)]
    intro u
    calc
      _ ≤ ∑ i, price z i * (u ⬝ᵥ u) := by
        refine sum_le_sum fun i _ => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (he i) (dot_self_nonneg _))
        simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (z i) u
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (dot_self_nonneg _)

private theorem design_error (hd : 0 < d) (hm : 20*d ≤ m) :
    (pilotLawMeasure d m).real {z | ¬ designGood univ z} ≤ 1/(d:ℝ) := by
  refine (design_tail hd univ).trans ?_
  have h : 9 ≤ exp (9:ℝ) := by linarith only [add_one_le_exp (9:ℝ)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h d) (by positivity)).trans ?_
  rw [card_univ,Fintype.card_fin,← exp_nat_mul,← exp_add]
  have h' : 20*(d:ℝ) ≤ m := by exact_mod_cast hm
  refine (exp_le_exp.mpr (show (d:ℝ)*9 + -(m:ℝ) ≤ -(d:ℝ) by linarith)).trans ?_
  rw [exp_neg,one_div]
  exact inv_anti₀ (by positivity) (by linarith only [add_one_le_exp (d:ℝ)])

theorem price_mean (hd : 0 < d) (hm : 20*d ≤ m) (i : Fin m) :
    Integrable (fun z : Cloud d m => price z i) (pilotLawMeasure d m) ∧
    (∫ z : Cloud d m, price z i ∂pilotLawMeasure d m) ≤ 4 := by
  have he : MeasurePreserving (fun z : Cloud d m => z i)
      (pilotLawMeasure d m) (stdGaussianPi d) :=
    measurePreserving_eval (fun _ : Fin m => stdGaussianPi d) i
  have hi : Integrable (fun z : Cloud d m => (z i ⬝ᵥ z i - d)^2 / (d:ℝ))
      (pilotLawMeasure d m) :=
    (he.integrable_comp_of_integrable (length_int d).1).div_const _
  have hE : MeasurableSet {z : Cloud d m | ¬ designGood univ z} :=
    (designGood_closed _).measurableSet.compl
  have hj : Integrable (penalty (d:=d) (m:=m)) (pilotLawMeasure d m) :=
    (integrable_const _).indicator hE
  refine ⟨hi.add hj,?_⟩
  have hh : (∫ z : Cloud d m, (z i ⬝ᵥ z i - d)^2 ∂pilotLawMeasure d m) = 2*d :=
    (pull he (length_int d).1).trans (length_int d).2
  unfold price
  rw [integral_add hi hj,integral_div,hh]
  unfold penalty
  rw [integral_indicator_const _ hE,smul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (design_error hd hm)
    (by positivity))).trans ?_
  field_simp
  linarith

theorem budget_mean (hd : 0 < d) (hm : 20*d ≤ m) :
    Integrable (@budget d m) (pilotLawMeasure d m) ∧
    (∫ z : Cloud d m, budget z ∂pilotLawMeasure d m) ≤ 29*m := by
  have hi := integrable_finsetSum univ fun i _ => (price_mean hd hm i).1
  refine ⟨(integrable_const _).add hi,?_⟩
  unfold budget
  rw [integral_add (integrable_const _) hi,integral_finsetSum _ fun i _ => (price_mean hd hm i).1,
    integral_const,probReal_univ,one_smul]
  refine (add_le_add le_rfl (sum_le_sum fun i _ => (price_mean hd hm i).2)).trans_eq ?_
  simp; ring

def weight (u : ℝ) := u^2+u^4

theorem weight_mean : Integrable weight (gaussianReal 0 1) ∧
    (∫ u, weight u ∂gaussianReal 0 1) = 4 := by
  have he (u : ℝ) : weight u = (u^2)^1 + (u^2)^2 := by unfold weight; ring
  simp_rw [show weight = _ from funext he]
  have hi := integrable_sq_pow_gaussian 1
  have hj := integrable_sq_pow_gaussian 2
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_sq_pow_gaussian,integral_sq_pow_gaussian]
  norm_num [prod_range_succ]

def payment (S : MatE d) (i : Fin m) (x : H d m) :=
  weight (w x i)*packet S (g x i)

theorem payment_mean (hd : 0 < d) (h : Reference S) (i : Fin m) :
    Integrable (payment S i) (stdGaussian (H d m)) ∧
    (∫ x, payment S i x ∂stdGaussian (H d m)) ≤ 12000000 := by
  have he : MeasurePreserving (fun x : H d m => (w x i,g x i)) (stdGaussian (H d m))
      ((gaussianReal 0 1).prod (stdGaussianPi d)) :=
    ((measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i).prod
      (measurePreserving_eval (fun _ : Fin m => stdGaussianPi d) i)).comp (pair_law d m)
  have hi := weight_mean.1.mul_prod (packet_mean hd h).1
  refine ⟨he.integrable_comp_of_integrable hi,(pull he hi).le.trans ?_⟩
  rw [integral_prod_mul,weight_mean.2]
  linarith only [(packet_mean hd h).2]

theorem drift_cost (hd : 0 < d) (hm : 20*d ≤ m) (h : Reference S) :
    Cost X (Y (m:=m) S) (fieldSum S) (13000000*m) := by
  have he : MeasurePreserving g (stdGaussian (H d m)) (pilotLawMeasure d m) :=
    measurePreserving_snd.comp (pair_law d m)
  have hi : Integrable (fun x : H d m => budget (g x)) (stdGaussian (H d m)) :=
    he.integrable_comp_of_integrable (budget_mean hd hm).1
  have hj := integrable_finsetSum univ fun i _ => (payment_mean hd h (m:=m) i).1
  intro t
  refine ⟨fun x => 3*budget (g x)+m+∑ i, payment S i x,
    (((hi.const_mul 3).add (integrable_const _)).add hj),fun x => ?_,?_⟩
  · rw [residual_eq S t h.sym]
    exact (drift_bound (budget_nonneg _) (budget_bound hd _) S t _).trans
      (add_le_add le_rfl (sum_le_sum fun i _ => allowance_le hd _ _ _))
  · have hb : (∫ x, budget (g x) ∂stdGaussian (H d m)) ≤ 29*m :=
      (pull he (budget_mean hd hm).1).le.trans (budget_mean hd hm).2
    rw [integral_add ((hi.const_mul 3).fun_add (integrable_const _)) hj,
      integral_add (hi.const_mul 3) (integrable_const _),integral_const,probReal_univ,
      one_smul,integral_const_mul,integral_finsetSum _ fun i _ => (payment_mean hd h i).1]
    have hp := sum_le_sum (s:=univ) fun i _ => (payment_mean hd h (m:=m) i).2
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hp
    linarith only [hp,hb,Nat.cast_nonneg (α:=ℝ) m]

end EllipsoidFitting.CriticalCLT.Offset.Score
