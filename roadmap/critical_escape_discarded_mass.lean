import roadmap.critical_profile_escape_cutoff

/-! # Third cost moment of the discarded trees

The localized activation has logarithmic third offspring moment, uniformly up to
its degree. Subcritical branching transfers this bound to the cost of the whole
decorated tree. The squared coefficient mass above cost `T` thus has an inverse
cubic bound with a logarithmic factor in the degree. -/

open Filter Topology Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion VerticalTailVariance ShortCollision
open private relu_nonlinear_weighted_abs from graph.polynomial.horizon
open private reciprocal_modes from roadmap.critical_remainder_first_centering
open private mark moment mark_add mark_mul moment_sum moment_monomial moment_C_mul moment_nonneg
  moment_powers root_cost_moments tree_moments offspring_moments from roadmap.retained_cost_moment

private noncomputable def offspringCubeBound (K : ℕ) : ℝ :=
  10^13+128*(1+Real.log (12*(K:ℝ)+2))

private theorem offspringCubeBound_nonneg (K : ℕ) : 0 ≤ offspringCubeBound K := by
  have h := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) K] : 1 ≤ 12*(K:ℝ)+2)
  unfold offspringCubeBound
  positivity

private noncomputable def offspringCube {D : ℕ} (p : OffspringLaw D) : ℝ :=
  ∑ j,p.mass j*(j.val:ℝ)^3

private theorem activation_third (K : ℕ) : offspringCube (positiveLocalizedOffspringLaw K) ≤ offspringCubeBound K := by
  let D := 12*K+2
  let J := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let p := positiveLocalizedActivation K
  let e (j : Fin (D+1)) := activationCoefficients K j.val-chebCoeff outerF j.val
  let x := 2*(K:ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hJ (j) (hj : j ∈ J) : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
  have hF := continuous_outerF
  have he (j : Fin (D+1)) (hj : j ∈ J) : chebCoeff (fun x => p.eval x - outerF x) j.val = e j := by
    have hne : j.val ≠ 1 := by have := hJ j hj; omega
    simp only [e,p,activationCoefficients, ite_eq_right hne, chebCoeff, sub_mul]
    exact MeasureTheory.integral_sub
      (integrable_mul_semicircleDensity (g:=fun x => (positiveLocalizedActivation K).eval x*(Chebyshev.U ℝ j.val).eval (x/2)) (by fun_prop))
      (integrable_mul_semicircleDensity (g:=fun x => outerF x*(Chebyshev.U ℝ j.val).eval (x/2)) (by fun_prop))
  have herr : (∑ j ∈ J,(e j)^2)*x^3 ≤ 4*16386^2+8*16386+9 := by
    apply (le_div_iff₀ (pow_pos hx 3)).mp
    have h := sum_chebCoeff_sq_le_integral_sq (f:=fun x => p.eval x - outerF x) (by fun_prop) (J.image Fin.val)
    rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)] at h
    exact (Finset.sum_congr rfl (fun j hj => by rw [he j hj])).ge.trans (h.trans (positiveLocalizedActivation_squaredError_le K))
  have hpt (j : Fin (D+1)) (hj : j ∈ J) :
      (activationCoefficients K j.val)^2*(j.val:ℝ)^3 ≤ 2*(6*x)^3*(e j)^2+128*(j.val:ℝ)⁻¹ := by
    have hj0 : 0 < (j.val:ℝ) := by exact_mod_cast (show 0 < j.val by have := hJ j hj; omega)
    have hmax : (j.val:ℝ) ≤ 6*x := by
      have hh : (j.val:ℝ) ≤ D := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      dsimp [D,x] at *; push_cast at hh; linarith
    let F := chebCoeff outerF j.val
    have hF : F^2*(j.val:ℝ)^3 ≤ 64*(j.val:ℝ)⁻¹ := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (j.val:ℝ)^2*|F|) (relu_nonlinear_weighted_abs (hJ j hj)) 2
      rw [mul_pow,sq_abs,←pow_mul] at hh
      rw [←div_eq_mul_inv]
      apply (le_div_iff₀ hj0).mpr
      calc _ = (j.val:ℝ)^(2*2)*F^2 := by ring
           _ ≤ 8^2 := hh
           _ = 64 := by norm_num
    have ha : (activationCoefficients K j.val)^2 ≤ 2*(e j)^2+2*F^2 := by dsimp [F,e]; nlinarith only [sq_nonneg (activationCoefficients K j.val-2*chebCoeff outerF j.val)]
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj0.le hmax 3) (sq_nonneg (e j))
    nlinarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg hj0.le 3),hb,hF]
  have hsum := Finset.sum_le_sum (s:=J) hpt
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hsum
  have hr := reciprocal_modes D J hJ
  have hbound : (∑ j ∈ J,(activationCoefficients K j.val)^2*(j.val:ℝ)^3) ≤ offspringCubeBound K := by
    apply hsum.trans
    change _ ≤ 10^13+128*(1+Real.log (12*(K:ℝ)+2))
    dsimp only [D] at hr
    push_cast at hr
    nlinarith only [herr,mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤128)]
  let A := ∑ j, positiveLocalizedOffspringCoefficients K j ^ 2
  have hA : 1 ≤ A := by
    dsimp [A]; rw [positiveLocalizedOffspringCoefficients_mass]; linarith only [positiveLocalizedActivation_gap_nonneg K]
  change (∑ j : Fin (D+1), (activationCoefficients K j.val)^2/A*(j.val:ℝ)^3) ≤ _
  apply le_trans (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg _) hA) (by positivity)))
  apply le_trans (le_of_eq ?_) hbound
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j _ hj
  have hsmall : j.val < 2 := by simpa [J] using hj
  rcases (show j.val=0 ∨ j.val=1 by omega) with hj | hj <;> simp [hj]

private theorem dual_cube_le {D : ℕ} (b : Fin (D+1) → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hA : ρ*(∑j,b j^2) ≤ 1) (hC : b 0 ≠ 0) (hB : 0 < ∑j,b j^2) :
    offspringCube (dualOffspringLaw b ρ hρ hA hC) ≤ offspringCube (OffspringLaw.ofSquaredCoefficients b hB) := by
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j=0
  · subst j; simp
  rw [dualOffspringLaw_mass_of_ne_zero b ρ hρ hA hC hB j hj]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left ((OffspringLaw.ofSquaredCoefficients b hB).nonneg j) hA) (by positivity)

private theorem prod_three (f g : ℝ[X]) : moment 3 (f*g) =
    moment 3 f * moment 0 g + 3*moment 2 f*moment 1 g +
      3*moment 1 f*moment 2 g + moment 0 f*moment 3 g := by
  simp [moment, Function.iterate_succ_apply',mark_add,mark_mul]
  ring

private theorem powers_three {f : ℝ[X]} (hf : NonnegativeCoefficients f) (h0 : moment 0 f ≤ 1)
    (j : ℕ) : moment 3 (f^j) ≤ (j:ℝ)*moment 3 f +
      3*(j:ℝ)^2*moment 1 f*moment 2 f + (j:ℝ)^3*(moment 1 f)^3 := by
  induction j with
  | zero => simp [moment,mark]
  | succ j ih =>
    have hp : moment 0 (f^j) ≤ 1 := by
      change (f^j).eval 1 ≤ 1
      rw [eval_pow]
      exact pow_le_one₀ (moment_nonneg hf 0) h0
    obtain ⟨h1,h2⟩ := moment_powers hf h0 j
    rw [pow_succ,prod_three]
    push_cast
    nlinarith only [ih,mul_le_of_le_one_right (moment_nonneg (hf.pow j) 3) h0,
      mul_le_of_le_one_left (moment_nonneg hf 3) hp,
      mul_le_mul_of_nonneg_right h1 (moment_nonneg hf 2),
      mul_le_mul_of_nonneg_right h2 (moment_nonneg hf 1),
      mul_nonneg (moment_nonneg hf 1) (moment_nonneg hf 2),pow_nonneg (moment_nonneg hf 1) 3,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (pow_nonneg (moment_nonneg hf 1) 3)]

private theorem geometric_third {γ : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 3/4) (L : ℕ) :
    moment 3 (geometricCost γ L) ≤ 1168 := by
  have h (n : ℕ) : (∑ l ∈ Finset.range n, ((l:ℝ)+1)^3*(3/4:ℝ)^l) +
      (4*(n:ℝ)^3+48*(n:ℝ)^2+336*n+1168)*(3/4:ℝ)^n = 1168 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ (3/4:ℝ)]
      push_cast
      linear_combination ih
  unfold geometricCost
  rw [moment_sum]
  apply le_trans _ ((le_add_of_nonneg_right (by positivity)).trans_eq (h (L+1)))
  apply Finset.sum_le_sum
  intro l _
  rw [moment_monomial,mul_comm]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_of_le_one_left (pow_nonneg hg _) (by linarith)).trans (pow_le_pow_left₀ hg hu _)

private theorem tree_third {D : ℕ} (p : OffspringLaw D) (hm : p.mean ≤ 8/9)
    (hv : p.secondMoment ≤ 32) {A : ℝ} (hA : 0 ≤ A) (h3 : offspringCube p ≤ A)
    {γ : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 3/4) (L n : ℕ) :
    moment 3 (p.decoratedProgenyPolynomial (geometricCost γ L) n) ≤ 10^16*(1+A) := by
  let cap := (10:ℝ)^16*(1+A)
  let cost := geometricCost γ L
  have hc : NonnegativeCoefficients cost := geometricCost_nonnegative hg (by linarith) L
  obtain ⟨hc0,hc1,hc2⟩ := root_cost_moments hg hu L
  induction n with
  | zero =>
    simp [OffspringLaw.decoratedProgenyPolynomial,OffspringLaw.totalProgenyPolynomial,moment,mark]
    positivity
  | succ n ih =>
    let f := p.decoratedProgenyPolynomial cost n
    have hf : NonnegativeCoefficients f := (p.totalProgeny_nonnegative n).comp hc
    obtain ⟨hf0,hf1,hf2⟩ := tree_moments p hm hv hg hu L n
    let g := ∑ j,C (p.mass j)*f^(j.val)
    have hn : NonnegativeCoefficients g := NonnegativeCoefficients.sum _ _ fun j _ =>
      (NonnegativeCoefficients.C (p.nonneg j)).mul (hf.pow _)
    obtain ⟨hg0,hg1,hg2⟩ := offspring_moments p hf hf0
    change moment 1 g ≤ p.mean*moment 1 f at hg1
    change moment 2 g ≤ p.mean*moment 2 f+p.secondMoment*(moment 1 f)^2 at hg2
    have h1 : moment 1 g ≤ 1008 := hg1.trans (by
      apply le_trans (mul_le_mul hm hf1 (moment_nonneg hf _) (by norm_num)); norm_num)
    have h2 : moment 2 g ≤ 400000000 := hg2.trans (by
      apply (add_le_add (mul_le_mul hm hf2 (moment_nonneg hf _) (by norm_num))
        (mul_le_mul hv (pow_le_pow_left₀ (moment_nonneg hf _) hf1 2) (sq_nonneg _) (by norm_num))).trans
      norm_num)
    have h3g : moment 3 g ≤ p.mean*moment 3 f +
          p.secondMoment*(3*moment 1 f*moment 2 f)+offspringCube p*(moment 1 f)^3 := by
      dsimp only [g,OffspringLaw.mean,OffspringLaw.secondMoment,offspringCube]
      rw [moment_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [moment_C_mul]
      exact (mul_le_mul_of_nonneg_left (powers_three hf hf0 j.val) (p.nonneg j)).trans_eq (by ring)
    have h3g' : moment 3 g ≤ (8/9:ℝ)*cap+32*(3*1008*300000000)+A*1008^3 := by
      apply h3g.trans
      apply add_le_add (add_le_add (mul_le_mul hm ih (moment_nonneg hf _) (by norm_num)) ?_)
        (mul_le_mul h3 (pow_le_pow_left₀ (moment_nonneg hf _) hf1 3) (pow_nonneg (moment_nonneg hf _) 3) hA)
      apply mul_le_mul hv _ (mul_nonneg (mul_nonneg (by norm_num) (moment_nonneg hf 1)) (moment_nonneg hf 2)) (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by norm_num)) hf2 (moment_nonneg hf _) (by norm_num)
    rw [OffspringLaw.decoratedProgeny_succ]
    change moment 3 (cost*g) ≤ cap
    rw [prod_three]
    have hroot := (mul_le_of_le_one_right (moment_nonneg hc 3) hg0).trans (geometric_third hg hu L)
    have hh := (mul_le_of_le_one_left (moment_nonneg hn 3) hc0).trans h3g'
    have hc21 := mul_le_mul hc2 h1 (moment_nonneg hn 1) (by norm_num : (0:ℝ)≤112)
    have hc12 := mul_le_mul hc1 h2 (moment_nonneg hn 2) (by norm_num : (0:ℝ)≤112)
    change moment 3 cost * moment 0 g ≤ 1168 at hroot
    change moment 2 cost * moment 1 g ≤ _ at hc21
    change moment 1 cost * moment 2 g ≤ _ at hc12
    dsimp only [cap] at *
    linarith only [hroot,hh,hc21,hc12,hA]

private theorem retained_third_cost (b : ℕ → ℝ) (L D S : ℕ)
    (hA : 0 < ∑ j : Fin (D+1), b j.val^2) {γ : ℝ} (hg : 0≤γ) (hu : γ≤3/4)
    (hcrit : γ*(∑ j : Fin (D+1), b j.val^2) ≤ 1-γ)
    (hm : (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA).mean ≤ 8/9)
    (hv : (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA).secondMoment ≤ 32)
    {A : ℝ} (hA₃ : 0 ≤ A) (h3 : offspringCube (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA) ≤ A) :
    let f := retained b L D S
    (∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ 10^16*(1+A) := by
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
    _ = ∑ t ∈ f.support, γ^t.cost*(fullCoefficient b L D t)^2*(t.cost:ℝ)^3 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [show f t = fullCoefficient b L D t from ite_eq_left (retained_support_cost b L D S t ht)]
    _ ≤ ∑ t ∈ U.image BoundedTree.derivation, γ^t.cost*(fullCoefficient b L D t)^2*(t.cost:ℝ)^3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ u ∈ U, BoundedTree.weight p γ u*(u.cost:ℝ)^3 := by
      rw [Finset.sum_image (fun _ _ _ _ h => BoundedTree.derivation_injective _ h)]
      simp only [BoundedTree.derivation_cost,BoundedTree.fullCoefficient_derivation]
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
        (BoundedTree.squared_amplitude_le_weight _ hA hg hcrit u) (by positivity)
    _ = moment 3 (p.decoratedProgenyPolynomial (geometricCost γ L) (S+1)) := by
      rw [←BoundedTree.sum_massMonomial, moment_sum]
      exact Finset.sum_congr rfl fun u _ => (moment_monomial 3 u.cost _).symm
    _ ≤ _ := tree_third p hm hv hA₃ h3 hg hu L (S+1)

/-- The constants come from the uniform branching and stem moment estimates. -/
noncomputable def thirdCostBound (K : ℕ) : ℝ :=
  10^16*(1+(10^13+128*(1+Real.log (12*(K:ℝ)+2))))

private theorem witness_third_cost {η : ℝ} {slack margin : ℕ → ℝ} (P : WitnessGeometry η slack margin) :
    ∀ᶠ d : ℕ in atTop,
      (∑ t ∈ (P.primalExpansion d).support, (P.aspectMinus d)^t.cost*(P.primalExpansion d t)^2*(t.cost:ℝ)^3) ≤ thirdCostBound (P.degree d) ∧
      (∑ t ∈ (P.dualExpansion d).support, (P.aspectPlus d)^t.cost*(P.dualExpansion d t)^2*(t.cost:ℝ)^3) ≤ thirdCostBound (P.degree d) := by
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
  · apply retained_third_cost _ _ _ _ hm.1 hpar.1 (by linarith only [hpar.2.1]) hm.2
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => primalActivationCoefficients K j.val) _).mean ≤ 8/9
      rw [primalActivationCoefficients_law]; exact hlaw.1
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => primalActivationCoefficients K j.val) _).secondMoment ≤ 32
      rw [primalActivationCoefficients_law]; exact hlaw.2
    · exact offspringCubeBound_nonneg K
    · change offspringCube (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => primalActivationCoefficients K j.val) _) ≤ _
      rw [primalActivationCoefficients_law]
      exact activation_third K
  · apply retained_third_cost _ _ _ _ hp.1 (by linarith only [hpar.2.2.1.1]) hpar.2.2.1.2 hp.2
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => dualActivationCoefficients K (dualRatio γ) j.val) _).mean ≤ 8/9
      rw [dualActivationCoefficients_law K _ hρ hA hC]
      exact (dualOffspringLaw_mean_le _ _ hρ hA hC (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hlaw.1
    · change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => dualActivationCoefficients K (dualRatio γ) j.val) _).secondMoment ≤ 32
      rw [dualActivationCoefficients_law K _ hρ hA hC]
      exact (dualOffspringLaw_secondMoment_le _ _ hρ hA hC (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hlaw.2
    · exact offspringCubeBound_nonneg K
    · change offspringCube (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => dualActivationCoefficients K (dualRatio γ) j.val) _) ≤ _
      rw [dualActivationCoefficients_law K _ hρ hA hC]
      exact (dual_cube_le _ _ hρ hA hC (positiveLocalizedOffspringCoefficients_mass_pos K)).trans (activation_third K)

/-- Both calibrated witnesses have third tree-cost moment logarithmic in the degree. -/
theorem calibrated_third_cost {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      (∑ t ∈ f.support,(aspect d (m d))^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ thirdCostBound (degree ε d) := by
  have h := witness_third_cost (witness hε hu).toWitnessGeometry
  rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.mono (fun _ h => h.1)
  · exact h.mono (fun _ h => h.2)

/-- A discarded tree can pay for up to three factors of its cost. Every
unused factor produces an inverse power of the truncation threshold. -/
theorem calibrated_discarded_cost_moments {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ T q : ℕ, q ≤ 3 → let f := retainedWith ε c (witness hε hu).size d
      (∑ t ∈ f.support.filter (T < ·.cost), (aspect d (m d))^t.cost*(f t)^2*(t.cost:ℝ)^q) ≤
        thirdCostBound (degree ε d) / ((T:ℝ)+1)^(3-q) := by
  filter_upwards [calibrated_third_cost hε hu fam] with d hd T q hq
  let f := retainedWith ε c (witness hε hu).size d
  let p (t : DerivationTree) := (aspect d (m d))^t.cost*(f t)^2
  have hp (t : DerivationTree) : 0 ≤ p t := by dsimp [p,aspect]; positivity
  apply (le_div_iff₀ (by positivity)).mpr
  rw [Finset.sum_mul]
  apply le_trans _ hd
  apply (Finset.sum_le_sum (g:=fun t => p t*(t.cost:ℝ)^3) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => mul_nonneg (hp t) (by positivity)))
  intro t ht
  have hcost : T+1 ≤ t.cost := (Finset.mem_filter.mp ht).2
  calc
    _ ≤ (p t*(t.cost:ℝ)^q)*(t.cost:ℝ)^(3-q) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcost) _) (mul_nonneg (hp t) (by positivity))
    _ = _ := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le hq]

/-- The squared coefficient mass of all trees exceeding the cutoff is bounded by
the inverse cube of its successor times a logarithmic function of the degree. -/
theorem calibrated_discarded_mass_inverse_cube {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, let f := retainedWith ε c (witness hε hu).size d
      let γ := aspect d (m d)
      orderedMass γ f - orderedMass γ (shortInput T f) ≤ thirdCostBound (degree ε d) / ((T:ℝ)+1)^3 := by
  filter_upwards [calibrated_discarded_cost_moments hε hu fam] with d hd T
  let f := retainedWith ε c (witness hε hu).size d
  let γ := aspect d (m d)
  let p (t : DerivationTree) := γ^t.cost*(f t)^2
  change orderedMass γ f - orderedMass γ (shortInput T f) ≤ _
  rw [orderedMass_shortInput]
  change (∑t ∈ f.support,p t) - (∑t ∈ f.support.filter (·.cost ≤ T),p t) ≤ _
  rw [←Finset.sum_filter_add_sum_filter_not f.support (fun t => t.cost ≤ T) p,add_sub_cancel_left]
  simpa only [not_le,pow_zero,mul_one,Nat.sub_zero] using hd T 0 (by decide)

/-- At the schedules used by the endpoint the logarithmic order of the third
cost moment is necessary. Each shell up to a fixed fraction of the degree
contributes to the lower bound. -/
theorem calibrated_third_cost_lower {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      Real.log (((degree ε d / 10000:ℕ):ℝ)+1)/40000 ≤
        ∑ t ∈ f.support,(aspect d (m d))^t.cost*(f t)^2*(t.cost:ℝ)^3 := by
  filter_upwards [calibrated_long_mass_linear hε hu hs fam] with d htail
  let B := degree ε d / 10000
  let f := retainedWith ε c (witness hε hu).size d
  let p (t : DerivationTree) := (aspect d (m d))^t.cost*(f t)^2
  have hp (t : DerivationTree) : 0 ≤ p t := by dsimp [p,aspect]; positivity
  let I := Finset.Icc 1 B
  have hone (k : ℕ) (hk : k ∈ I) : (k:ℝ)⁻¹/40000 ≤
      ∑t ∈ f.support, (if k ≤ t.cost then p t*(k:ℝ)^2 else 0) := by
    obtain ⟨hk1,hkB⟩ := Finset.mem_Icc.mp hk
    have hdeg : 10000*((k-1)+1) ≤ degree ε d := by
      have := Nat.div_mul_le_self (degree ε d) 10000
      dsimp [B] at hkB
      omega
    have h := htail (k-1) hdeg
    have hstep : ((k-1:ℕ):ℝ)+1 = k := by exact_mod_cast (show k-1+1=k by omega)
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
    change 1/(40000*(((k-1:ℕ):ℝ)+1)^3) ≤ ∑t ∈ f.support.filter (k-1 < ·.cost),p t at h
    rw [hstep] at h
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (k:ℝ))
    rw [Finset.sum_mul,Finset.sum_filter] at hh
    calc
      _ = 1/(40000*(k:ℝ)^3)*(k:ℝ)^2 := by field_simp
      _ ≤ _ := hh
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        split_ifs <;> first | rfl | omega
  have hor := log_add_one_le_harmonic B
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one] at hor
  change Real.log ((B:ℝ)+1)/40000 ≤ ∑t ∈ f.support,p t*(t.cost:ℝ)^3
  apply (div_le_div_of_nonneg_right hor (by norm_num : (0:ℝ)≤40000)).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (s:=I) hone).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro t _
  rw [←Finset.sum_filter]
  let U := I.filter (· ≤ t.cost)
  have hcard : U.card ≤ t.cost := by
    have hh : U ⊆ Finset.Icc 1 t.cost := fun k hk => Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1,(Finset.mem_filter.mp hk).2⟩
    simpa using Finset.card_le_card hh
  calc
    _ ≤ ∑ k ∈ U,p t*(t.cost:ℝ)^2 := Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast (Finset.mem_filter.mp hk).2) 2) (hp t))
    _ = (U.card:ℝ)*(p t*(t.cost:ℝ)^2) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (t.cost:ℝ)*(p t*(t.cost:ℝ)^2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (hp t) (sq_nonneg _))
    _ = _ := by ring

end EllipsoidFitting.Roadmap.ProfileEscape
