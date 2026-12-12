import graph.sharpened_truncation
import quantitative.witness_geometry

/-! # Second cost moment of retained trees

The squared coefficients are dominated by the subcritical decorated branching
law. Two derivatives of its finite generating polynomial give a bound uniform
in the depth, arity, and the two cost cutoffs.
-/
open Polynomial Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.RetainedCost
open Quantitative Graph Graph.ProperRecursion

private noncomputable def mark (q : ℝ[X]) := X*q.derivative
private noncomputable def moment (k : ℕ) (q : ℝ[X]) := ((mark^[k]) q).eval 1

private theorem mark_add (f g : ℝ[X]) : mark (f+g) = mark f+mark g := by
  simp [mark,mul_add]
private theorem mark_mul (f g : ℝ[X]) : mark (f*g) = mark f*g+f*mark g := by
  simp [mark,derivative_mul]; ring
private theorem mark_monomial (w : ℝ) (n : ℕ) : mark (C w*X^n) = C (w*n)*X^n := by
  cases n with
  | zero => simp [mark]
  | succ n =>
    simp only [mark,derivative_C_mul,derivative_X_pow,Nat.succ_sub_one,map_mul]
    push_cast
    rw [pow_succ]; ring

private theorem mark_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    mark (∑ i ∈ s, f i) = ∑ i ∈ s, mark (f i) := by
  simp only [mark, map_sum, Finset.mul_sum]

private theorem moment_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    moment k (∑ i ∈ s, f i) = ∑ i ∈ s, moment k (f i) := by
  have h (k : ℕ) : (mark^[k]) (∑ i ∈ s, f i) = ∑ i ∈ s, (mark^[k]) (f i) := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [Function.iterate_succ_apply',ih] using mark_sum s (fun i => (mark^[k]) (f i))
  simp [moment,h,eval_finsetSum]

private theorem moment_monomial (k n : ℕ) (w : ℝ) :
    moment k (C w*X^n) = w*(n:ℝ)^k := by
  have h (k : ℕ) : (mark^[k]) (C w*X^n) = C (w*(n:ℝ)^k)*X^n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih, mark_monomial,pow_succ,mul_assoc]
  simp [moment,h]

private theorem prod_one (f g : ℝ[X]) : moment 1 (f*g) = moment 1 f*moment 0 g + moment 0 f*moment 1 g := by
  simp [moment, mark_mul]
private theorem prod_two (f g : ℝ[X]) : moment 2 (f*g) =
    moment 2 f*moment 0 g + 2*moment 1 f*moment 1 g + moment 0 f*moment 2 g := by
  simp [moment, Function.iterate_succ_apply',mark_add,mark_mul]; ring
private theorem moment_C_mul (k : ℕ) (w : ℝ) (f : ℝ[X]) : moment k (C w*f) = w*moment k f := by
  have h (f : ℝ[X]) : mark (C w*f) = C w*mark f := by simp [mark,derivative_C_mul];ring
  have hi (k : ℕ) : (mark^[k]) (C w*f) = C w*(mark^[k]) f := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,h,Function.iterate_succ_apply']
  simp [moment,hi]

private theorem moment_nonneg {f : ℝ[X]} (hf : NonnegativeCoefficients f) (k : ℕ) :
    0 ≤ moment k f := by
  have h (f : ℝ[X]) (hh : NonnegativeCoefficients f) : NonnegativeCoefficients (mark f) := by
    apply NonnegativeCoefficients.X.mul
    intro i
    rw [coeff_derivative]; positivity [hh (i+1)]
  have hk (k : ℕ) : NonnegativeCoefficients ((mark^[k]) f) := by
    induction k with
    | zero => exact hf
    | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact (hk k).eval_nonneg zero_le_one

private theorem moment_powers {f : ℝ[X]} (hf : NonnegativeCoefficients f) (h0 : moment 0 f ≤ 1)
    (j : ℕ) :
    moment 1 (f^j) ≤ (j:ℝ)*moment 1 f ∧
    moment 2 (f^j) ≤ (j:ℝ)*moment 2 f+(j:ℝ)^2*(moment 1 f)^2 := by
  have hbase : 0 ≤ moment 0 f := moment_nonneg hf _
  have hp0 (j : ℕ) : moment 0 (f^j) ≤ 1 := by
    change (f^j).eval 1 ≤ 1
    rw [eval_pow]; exact pow_le_one₀ hbase h0
  induction j with
  | zero => simp [moment,mark]
  | succ j ih =>
    rw [pow_succ,prod_one,prod_two]
    have h11 := mul_le_of_le_one_right (moment_nonneg (hf.pow j) 1) h0
    have h12 := mul_le_of_le_one_left (moment_nonneg hf 1) (hp0 j)
    have h21 := mul_le_of_le_one_right (moment_nonneg (hf.pow j) 2) h0
    have h22 := mul_le_mul_of_nonneg_right ih.1 (moment_nonneg hf 1)
    have h23 := mul_le_of_le_one_left (moment_nonneg hf 2) (hp0 j)
    push_cast
    constructor
    · nlinarith only [ih.1,h11,h12]
    · nlinarith only [ih.2,h21,h22,h23,sq_nonneg (moment 1 f)]


private theorem geometric_square_sum (N : ℕ) :
    (∑ l ∈ Finset.range N, ((l:ℝ)+1)^2*(3/4 : ℝ)^l) ≤ 112 := by
  have h (n : ℕ) : (∑ l ∈ Finset.range n, ((l:ℝ)+1)^2*(3/4:ℝ)^l) +
      (4*(n:ℝ)^2+32*n+112)*(3/4:ℝ)^n = 112 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ (3/4 : ℝ)]
      push_cast
      linear_combination ih
  exact (le_add_of_nonneg_right (by positivity)).trans_eq (h N)

private theorem root_cost_moments {γ : ℝ} (hg : 0≤γ) (hu : γ≤3/4) (L : ℕ) :
    moment 0 (geometricCost γ L) ≤ 1 ∧ moment 1 (geometricCost γ L) ≤ 112 ∧
      moment 2 (geometricCost γ L) ≤ 112 := by
  have hw (l : ℕ) : (1-γ)*γ^l ≤ (3/4:ℝ)^l := by
    exact (mul_le_of_le_one_left (pow_nonneg hg _) (by linarith)).trans (pow_le_pow_left₀ hg hu _)
  have h (k : ℕ) (hk : k ≤ 2) : moment k (geometricCost γ L) ≤ 112 := by
    unfold geometricCost
    rw [moment_sum]
    apply le_trans _ (geometric_square_sum (L+1))
    apply Finset.sum_le_sum
    intro l _
    rw [moment_monomial,mul_comm]
    push_cast
    apply mul_le_mul (pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) l] : 1 ≤ (l:ℝ)+1) hk) (hw l) (mul_nonneg (by linarith only [hu]) (pow_nonneg hg _)) (by positivity)
  exact ⟨by change (geometricCost γ L).eval 1 ≤ 1; rw [geometricCost_eval_one]; linarith only [pow_nonneg hg (L+1)],
    h 1 (by decide), h 2 le_rfl⟩

private theorem offspring_moments {D : ℕ} (p : OffspringLaw D) {f : ℝ[X]}
    (hf : NonnegativeCoefficients f) (h0 : moment 0 f ≤ 1) :
    let g := ∑ j, C (p.mass j)*f^(j:ℕ)
    moment 0 g ≤ 1 ∧ moment 1 g ≤ p.mean*moment 1 f ∧
      moment 2 g ≤ p.mean*moment 2 f+p.secondMoment*(moment 1 f)^2 := by
  intro g
  have h0f := moment_nonneg hf 0
  have hx (j : Fin (D+1)) : moment 0 (f^(j:ℕ)) ≤ 1 := by
    change (f^(j:ℕ)).eval 1 ≤ 1
    rw [eval_pow]; exact pow_le_one₀ h0f h0
  constructor
  · unfold g
    rw [moment_sum,←p.total]
    exact Finset.sum_le_sum fun j _ => by
      rw [moment_C_mul]; exact mul_le_of_le_one_right (p.nonneg j) (hx j)
  constructor
  · unfold g OffspringLaw.mean
    rw [moment_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [moment_C_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (moment_powers hf h0 _).1 (p.nonneg j)
  · unfold g OffspringLaw.mean OffspringLaw.secondMoment
    rw [moment_sum,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [moment_C_mul]
    exact (mul_le_mul_of_nonneg_left (moment_powers hf h0 _).2 (p.nonneg j)).trans_eq (by ring)

private theorem tree_moments {D : ℕ} (p : OffspringLaw D) (hm : p.mean ≤ 8/9)
    (hv : p.secondMoment ≤ 32) {γ : ℝ} (hg : 0≤γ) (hu : γ≤3/4) (L n : ℕ) :
    let f := p.decoratedProgenyPolynomial (geometricCost γ L) n
    moment 0 f ≤ 1 ∧ moment 1 f ≤ 1008 ∧ moment 2 f ≤ 300000000 := by
  let cost := geometricCost γ L
  have hc : NonnegativeCoefficients cost := geometricCost_nonnegative hg (by linarith) L
  have hcM := root_cost_moments hg hu L
  induction n with
  | zero => simp [OffspringLaw.decoratedProgenyPolynomial, OffspringLaw.totalProgenyPolynomial,moment,mark]
  | succ n ih =>
    let f := p.decoratedProgenyPolynomial cost n
    have hf : NonnegativeCoefficients f := (p.totalProgeny_nonnegative n).comp hc
    let g := ∑ j, C (p.mass j)*f^(j:ℕ)
    have hg' : NonnegativeCoefficients g := NonnegativeCoefficients.sum _ _ fun j _ =>
      (NonnegativeCoefficients.C (p.nonneg j)).mul (hf.pow _)
    obtain ⟨hf0,hf1,hf2⟩ := ih
    obtain ⟨hz,hm1,hm2⟩ := offspring_moments p hf hf0
    have h1 : moment 1 g ≤ (8/9:ℝ)*1008 := hm1.trans (mul_le_mul hm hf1 (moment_nonneg hf _) (by norm_num))
    have h2 : moment 2 g ≤ (8/9:ℝ)*300000000+32*1008^2 :=
      hm2.trans (add_le_add (mul_le_mul hm hf2 (moment_nonneg hf _) (by norm_num))
        (mul_le_mul hv (pow_le_pow_left₀ (moment_nonneg hf 1) hf1 2) (sq_nonneg _) (by norm_num)))
    rw [OffspringLaw.decoratedProgeny_succ]
    change moment 0 (cost*g) ≤ 1 ∧ moment 1 (cost*g) ≤ 1008 ∧ moment 2 (cost*g) ≤ 300000000
    have hroot (j : ℕ) : moment j cost*moment 0 g ≤ moment j cost := mul_le_of_le_one_right (moment_nonneg hc j) hz
    have hbranch (j : ℕ) : moment 0 cost*moment j g ≤ moment j g := mul_le_of_le_one_left (moment_nonneg hg' j) hcM.1
    refine ⟨?_, ?_, ?_⟩
    · change (cost*g).eval 1 ≤ 1
      rw [eval_mul]
      exact (hroot 0).trans hcM.1
    · rw [prod_one]
      linarith only [hroot 1, hbranch 1, hcM.2.1,h1]
    · rw [prod_two]
      have hcross := mul_le_mul hcM.2.1 h1 (moment_nonneg hg' 1) (by norm_num : (0:ℝ)≤112)
      linarith only [hroot 2,hbranch 2,hcM.2.2,h2,hcross]

/-- A uniform second moment for the actual signed retained expansion. Subcritical
calibration suffices, including the floor in the primal sample size. -/
theorem retained_second_cost (b : ℕ → ℝ) (L D S : ℕ)
    (hA : 0 < ∑ j : Fin (D+1), b j.val^2) {γ : ℝ} (hg : 0≤γ) (hu : γ≤3/4)
    (hcrit : γ*(∑ j : Fin (D+1), b j.val^2) ≤ 1-γ)
    (hm : (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA).mean ≤ 8/9)
    (hv : (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA).secondMoment ≤ 32) :
    let f := retained b L D S
    (∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)^2) ≤ 300000000 := by
  intro f
  let p := OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA
  let U := (Finset.univ : Finset (BoundedTree D L (S+1)))
  have hsub : f.support ⊆ U.image BoundedTree.derivation := by
    intro t ht
    have hS := retained_support_cost b L D S t ht
    have he : f t=fullCoefficient b L D t := ite_eq_left hS
    have hne := he ▸ Finsupp.mem_support_iff.mp ht
    obtain ⟨u,hu⟩ := BoundedTree.exists_of_admissible_cost_lt (S+1) t
      (fullCoefficient_nonzero_admissible b L D t hne) (by omega)
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩
  calc
    _ = ∑ t ∈ f.support, γ^t.cost*(fullCoefficient b L D t)^2*(t.cost:ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [show f t = fullCoefficient b L D t from ite_eq_left (retained_support_cost b L D S t ht)]
    _ ≤ ∑ t ∈ U.image BoundedTree.derivation, γ^t.cost*(fullCoefficient b L D t)^2*(t.cost:ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ u ∈ U, BoundedTree.weight p γ u*(u.cost:ℝ)^2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => BoundedTree.derivation_injective _ h)]
      simp only [BoundedTree.derivation_cost,BoundedTree.fullCoefficient_derivation]
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
        (BoundedTree.squared_amplitude_le_weight _ hA hg hcrit u) (sq_nonneg _)
    _ = moment 2 (p.decoratedProgenyPolynomial (geometricCost γ L) (S+1)) := by
      rw [←BoundedTree.sum_massMonomial, moment_sum]
      exact Finset.sum_congr rfl fun u _ => (moment_monomial 2 u.cost _).symm
    _ ≤ _ := (tree_moments p hm hv hg hu L (S+1)).2.2

/-- Both calibrated witnesses obey the same cost moment at any diverging degree. -/
theorem calibrated_second_cost {η : ℝ} {slack margin : ℕ → ℝ} (P : WitnessGeometry η slack margin) :
    ∀ᶠ d : ℕ in atTop,
      (∑ t ∈ (P.primalExpansion d).support, (P.aspectMinus d)^t.cost*(P.primalExpansion d t)^2*(t.cost:ℝ)^2) ≤ 300000000 ∧
      (∑ t ∈ (P.dualExpansion d).support, (P.aspectPlus d)^t.cost*(P.dualExpansion d t)^2*(t.cost:ℝ)^2) ≤ 300000000 := by
  filter_upwards [P.eventually_primal_mass, P.eventually_dual_mass, P.eventually_scalar_parameters,
    P.degree_tendsto.eventually positiveLocalizedOffspringLaw_moment_bounds] with d hm hp hpar hlaw
  let K := P.degree d
  let γ := P.aspectPlus d
  have hρ := hpar.2.2.2.1
  have hcrit := hpar.2.2.2.2.2.1
  have hA : dualRatio γ * (∑ j, positiveLocalizedOffspringCoefficients K j^2) ≤ 1 := by
    rw [positiveLocalizedOffspringCoefficients_mass]; exact hcrit
  have hC : positiveLocalizedOffspringCoefficients K 0 ≠ 0 := by
    have hc := hpar.2.2.2.2.2.2.1
    change 1/2 ≤ positiveLocalizedOffspringCoefficients K 0 at hc
    linarith only [hc]
  constructor
  · apply retained_second_cost _ _ _ _ hm.1 hpar.1 (by linarith only [hpar.2.1]) hm.2
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => primalActivationCoefficients K j.val) _).mean ≤ 8/9
      rw [primalActivationCoefficients_law]; exact hlaw.1
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => primalActivationCoefficients K j.val) _).secondMoment ≤ 32
      rw [primalActivationCoefficients_law]; exact hlaw.2
  · apply retained_second_cost _ _ _ _ hp.1 (by linarith only [hpar.2.2.1.1]) hpar.2.2.1.2 hp.2
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => dualActivationCoefficients K (dualRatio γ) j.val) _).mean ≤ 8/9
      rw [dualActivationCoefficients_law K _ hρ hA hC]
      exact (dualOffspringLaw_mean_le _ _ hρ hA hC (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hlaw.1
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => dualActivationCoefficients K (dualRatio γ) j.val) _).secondMoment ≤ 32
      rw [dualActivationCoefficients_law K _ hρ hA hC]
      exact (dualOffspringLaw_secondMoment_le _ _ hρ hA hC (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hlaw.2

end EllipsoidFitting.Roadmap.RetainedCost
