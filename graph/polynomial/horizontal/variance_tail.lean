import graph.polynomial.horizontal.switches
import quantitative.polynomial
import proof.polynomial.vertical

/-! # Squared mass lost at the logarithmic horizontal tree cutoff

A tree of small total cost cannot have a root with more children than its
entire cost. The high even modes of the actual localized activation therefore
give a lower bound for the squared coefficient mass lost at that cutoff. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.BoundedTree
open Quantitative

private theorem nonneg_weight {D L : ℕ} (p : OffspringLaw D) {γ : ℝ}
    (hγ : 0 ≤ γ) (hu : γ ≤ 1) : {n : ℕ} → (t : BoundedTree D L n) → 0 ≤ weight p γ t
  | 0, t => PEmpty.elim t
  | _n+1, ⟨_l,j,cs⟩ =>
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hγ _)) (p.nonneg j))
      (Finset.prod_nonneg (fun i _ => nonneg_weight p hγ hu (cs i)))

/-- At every finite height the small trees have mass at most the probability
that the root offspring count is at most their cost bound. -/
theorem short_weight_le_root_mass {D L : ℕ} (p : OffspringLaw D) {γ : ℝ}
    (hγ : 0 ≤ γ) (hu : γ ≤ 1) (n T : ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t : BoundedTree D L (n+1) => t.cost ≤ T),
      weight p γ t) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => j.val ≤ T), p.mass j := by
  let A := ∑ t : BoundedTree D L n, weight p γ t
  have hA : A ≤ 1 := sum_weight_le_one p hγ hu n
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun t _ => nonneg_weight p hγ hu t)
  let z := fun l : Fin (L+1) => (1-γ)*γ^l.val
  have hz (l : Fin (L+1)) : 0 ≤ z l := mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hγ _)
  have hz1 : ∑ l, z l ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => (1-γ)*γ^l), ← Finset.mul_sum, mul_comm,
      geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hγ _)
  let M := ∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => j.val ≤ T), p.mass j
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun j _ => p.nonneg j)
  calc
    _ ≤ ∑ t : BoundedTree D L (n+1), if t.2.1.val ≤ T then weight p γ t else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      rintro ⟨l,j,cs⟩ _
      have hsize : j.val ≤ ∑ i, (cs i).cost := by
        have h := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin j.val) _ =>
          show 1 ≤ (cs i).cost by rw [← derivation_cost]; exact Nat.succ_le_of_lt (cs i).derivation.cost_pos)
        simpa using h
      change (if 1+l.val+∑ i, (cs i).cost ≤ T then _ else 0) ≤ (if j.val ≤ T then _ else 0)
      split_ifs <;> first | exact le_rfl | omega | exact nonneg_weight p hγ hu _
    _ = ∑ l : Fin (L+1), z l * ∑ j : Fin (D+1), if j.val ≤ T then p.mass j * A^j.val else 0 := by
      change (∑ t : Σ _l : Fin (L+1), Σ j : Fin (D+1), (Fin j.val → BoundedTree D L n), _) = _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      rw [Fintype.sum_sigma,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val ≤ T
      · simp only [hj,ite_true,weight,← Finset.mul_sum, ← Fintype.sum_pow]
        exact mul_assoc _ _ _
      · simp [hj]
    _ ≤ ∑ l : Fin (L+1), z l * M := by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ (hz l)
      dsimp only [M]
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro j _
      split_ifs <;> first | exact le_rfl | exact mul_le_of_le_one_right (p.nonneg _) (pow_le_one₀ hA0 hA)
    _ ≤ M := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hM0 hz1

end EllipsoidFitting.Graph.BoundedTree

namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion VerticalTailVariance

/-- The normalized square mass in all high arities is missing from the short-tree
expansion, including when sample rounding makes the recursion subcritical. -/
theorem short_retained_mass_le {L D S T : ℕ} (b : ℕ → ℝ) {γ : ℝ}
    (hA : 0 < ∑ j : Fin (D+1), b j.val ^ 2) (hγ : 0 ≤ γ)
    (hc : γ * (∑ j : Fin (D+1), b j.val ^ 2) ≤ 1-γ) :
    let f := retained b L D S
    (∑ t ∈ f.support.filter (fun t => t.cost ≤ T), γ^t.cost * (f t)^2)
      + (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => T < j.val), b j.val ^ 2) /
        (∑ j : Fin (D+1), b j.val ^ 2) ≤ 1 := by
  let f := retained b L D S
  let s := f.support.filter (fun t => t.cost ≤ T)
  let p := OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA
  have hs := finite_full_squared_mass_le_weight b L D hA hγ hc s (fun t => t.cost ≤ T)
    (fun _ h => (Finset.mem_filter.mp h).2)
  simp only [BoundedTree.derivation_cost] at hs
  have hle := hs.trans (BoundedTree.short_weight_le_root_mass p hγ (by nlinarith only [hc,mul_nonneg hγ hA.le]) _ _)
  have he : (∑ t ∈ s, γ^t.cost * (f t)^2) =
      ∑ t ∈ s, γ^t.cost * (fullCoefficient b L D t)^2 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [show f t = fullCoefficient b L D t from ite_eq_left
      (retained_support_cost b L D S t (Finset.mem_filter.mp ht).1)]
  have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (D+1)))
    (fun j => j.val ≤ T) p.mass
  rw [p.total] at htot
  simp only [not_le] at htot
  change (∑ t ∈ s, _) + _ ≤ _
  rw [he,Finset.sum_div]
  exact (add_le_add_left hle _).trans_eq htot

private theorem even_mode_lower (K T i : ℕ) (hi : i ≤ T)
    (hscale : ((T:ℝ)+1)^4 ≤ K) (hK : (10:ℝ)^14 ≤ K) :
    1/(1024*((T:ℝ)+1)^4) ≤ activationCoefficients K (2*(T+i)+2)^2 := by
  let j := 2*(T+i)+2
  let r := (T:ℝ)+1
  let F := chebCoeff outerF j
  let f := chebCoeff (fun x => (positiveLocalizedActivation K).eval x) j
  have hr : 0 < r := by dsimp only [r]; positivity
  have hi' : (i:ℝ) ≤ T := by exact_mod_cast hi
  have hF : 1/(256*r^4) ≤ F^2 := by
    dsimp only [F,j]
    rw [chebCoeff_outerF_even_sq]
    push_cast
    have ha : 2*((T:ℝ)+i)+1 ≤ 5*r := by dsimp [r]; linarith
    have hb : 2*((T:ℝ)+i)+5 ≤ 5*r := by dsimp [r]; linarith
    have hden : Real.pi^2*(2*((T:ℝ)+i)+1)^2*(2*((T:ℝ)+i)+5)^2 ≤
        (4:ℝ)^2*(5*r)^2*(5*r)^2 := by gcongr; exact Real.pi_lt_four.le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hden,pow_nonneg hr.le 4]
  have he := (chebCoeff_error_sq_le (p:=fun x => (positiveLocalizedActivation K).eval x)
    (by fun_prop) j).trans (positiveLocalizedActivation_squaredError_le K)
  have hE : (f-F)^2 ≤ 1/(1024*r^4) := by
    apply he.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left (show r^4 ≤ K from hscale)
      (by norm_num : 0 ≤ (4*16386^2+8*16386+9:ℝ)*1024)
    have hk := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α:=ℝ) K)
    nlinarith only [h,hk,hK,pow_nonneg (Nat.cast_nonneg (α:=ℝ) K) 3]
  have h : 1/(256*r^4) = 4*(1/(1024*r^4)) := by field_simp; norm_num
  change _ ≤ activationCoefficients K j ^ 2
  rw [activationCoefficients,ite_eq_right (show j ≠ 1 by dsimp [j]; omega)]
  change 1/(1024*r^4) ≤ f^2
  nlinarith only [hF,hE,h,sq_nonneg (2*f-F)]

private theorem high_arity_sum {K T D : ℕ} (b : ℕ → ℝ) (hD : 4*T+2 ≤ D)
    (hscale : ((T:ℝ)+1)^4 ≤ K) (hK : (10:ℝ)^14 ≤ K)
    (hb : ∀ j, 2 ≤ j → (activationCoefficients K j)^2 ≤ 9*(b j)^2) :
    1/(9216*((T:ℝ)+1)^3) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => T < j.val), b j.val ^ 2 := by
  let mode (i : Fin (T+1)) : Fin (D+1) := ⟨2*(T+i.val)+2, by have := i.isLt; omega⟩
  have hinj : Function.Injective mode := by
    intro i j h
    have he := congrArg Fin.val h
    dsimp only [mode] at he
    exact Fin.ext (by omega)
  have hsub : Finset.univ.image mode ⊆ Finset.univ.filter (fun j : Fin (D+1) => T < j.val) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [mode]; omega⟩
  calc
    _ = ∑ _i : Fin (T+1), 1/(9216*((T:ℝ)+1)^4) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp
    _ ≤ ∑ i : Fin (T+1), b (mode i).val^2 := by
      apply Finset.sum_le_sum
      intro i _
      have he := even_mode_lower K T i (by have := i.isLt; omega) hscale hK
      have hh := hb (mode i).val (by dsimp [mode]; omega)
      change _ ≤ 9 * (b (2*(T+i.val)+2))^2 at hh
      change _ ≤ (b (2*(T+i.val)+2))^2
      have hid : 1/(1024*((T:ℝ)+1)^4) = 9*(1/(9216*((T:ℝ)+1)^4)) := by field_simp; norm_num
      linarith only [hh,he,hid]
    _ = ∑ j ∈ Finset.univ.image mode, b j.val^2 :=
      by rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

private theorem cutoff_le_power {a : ℝ} (ha : 0 < a) : ∀ᶠ d in atTop,
    (horizontalLogCutoff d : ℝ)+1 ≤ (d:ℝ)^a := by
  let y := fun d : ℕ => (d:ℝ)^a
  have hlog := (isLittleO_log_rpow_atTop ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hy := (tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound (by norm_num : (0:ℝ)<1),hy.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℕ)] with d hl hu hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hL := Real.log_nonneg hd1
  have hlogd : Real.log (d:ℝ) ≤ y d := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg hL,
      Real.norm_of_nonneg (Real.rpow_nonneg hd0 _),one_mul] using hl
  have hT : (horizontalLogCutoff d:ℝ) ≤ Real.log d/1024 := Nat.floor_le (by positivity)
  change 2 ≤ y d at hu
  change _ ≤ y d
  linarith

private theorem cutoff_fourth_le_degree : ∀ᶠ d in atTop,
    ((horizontalLogCutoff d : ℝ)+1)^4 ≤ polynomialDegree d := by
  filter_upwards [cutoff_le_power (by norm_num : (0:ℝ)<1/1200),
    eventually_ge_atTop (1:ℕ)] with d hle hd
  have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  apply (pow_le_pow_left₀ (by positivity) hle 4).trans
  rw [← Real.rpow_natCast,← Real.rpow_mul hd0]
  refine le_trans ?_ (polynomialDegree.bounds hd).1
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by simpa using cutoff_fourth_exponent)

/-- For both polynomial witnesses the short-tree cutoff omits at least an
inverse cube in the logarithmic cost cutoff in actual ordered squared mass. -/
theorem eventually_long_retained_squared_mass :
    ∀ᶠ d in atTop, ∀ pair ∈ ({(polynomialWitness.aspectMinus d,polynomialWitness.primalCoefficients d),
      (polynomialWitness.aspectPlus d,polynomialWitness.dualCoefficients d)} : Set (ℝ × (ℕ → ℝ))),
      let f := retained pair.2 (polynomialDegree d) (polynomialWitness.arity d) (polynomialWitness.size d)
      1/(40000*((horizontalLogCutoff d:ℝ)+1)^3) ≤
        ∑ t ∈ f.support.filter (fun t => horizontalLogCutoff d < t.cost), pair.1^t.cost*(f t)^2 := by
  let P := polynomialWitness
  have hlim := (polynomialDegree.pow_div_dimension 1 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  filter_upwards [cutoff_fourth_le_degree,polynomialDegree.tendsto_degree.eventually_ge_atTop (10^14),
    P.eventually_scalar_parameters,P.eventually_primal_mass,P.eventually_dual_mass,
    P.eventually_dual_mass_eq,retained_variance,
    (positiveLocalizedActivation_mass_tendsto.comp polynomialDegree.tendsto_degree).eventually_le_const
      (by norm_num : (1:ℝ)<2),hlim.eventually_le_const (by norm_num : (0:ℝ)<1/40000),
    eventually_gt_atTop (0:ℕ)] with d hscale hK hs hpri hdual hm hv ha hdim hd
  let T := horizontalLogCutoff d
  let K := polynomialDegree d
  let r := (T:ℝ)+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : 1 ≤ r := by dsimp [r]; linarith only [Nat.cast_nonneg (α:=ℝ) T]
  have hsc : r^4 ≤ K := hscale
  have hK' : (10:ℝ)^14 ≤ K := by exact_mod_cast hK
  have hdegree : 4*T+2 ≤ P.arity d := by
    have hl : (T:ℝ) ≤ K := (by dsimp [r]; linarith : (T:ℝ) ≤ r).trans
      ((by simpa using pow_le_pow_right₀ hr1 (by decide : 1 ≤ 4) : r ≤ r^4).trans hsc)
    change 4*T+2 ≤ 12*K+2
    exact_mod_cast (by linarith : 4*(T:ℝ)+2 ≤ 12*(K:ℝ)+2)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  simp only [pow_one,Real.rpow_one] at hdim
  have hdim' : (K:ℝ) ≤ (d:ℝ)/40000 := by linarith only [(div_le_iff₀ hd0).mp hdim]
  have hr3 : r^3 ≤ K := (pow_le_pow_right₀ hr1 (by decide : 3 ≤ 4)).trans hsc
  have hsmall : 1/(d:ℝ) ≤ 1/(40000*r^3) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [hr3,hdim']
  intro pair hpair
  let γ := pair.1
  let b := pair.2
  let f := retained b K (P.arity d) (P.size d)
  let A := ∑ j : Fin (P.arity d + 1), b j.val ^ 2
  have hparams : 0 ≤ γ ∧ 0 < A ∧ A ≤ 2 ∧ γ*A ≤ 1-γ ∧
      (∀ j, 2 ≤ j → activationCoefficients K j ^ 2 ≤ 9 * b j ^ 2) ∧
      1-1/(d:ℝ) ≤ orderedMass γ f := by
    rcases hpair with h | h
    · subst pair
      refine ⟨hs.1,hpri.1,?_,hpri.2,?_,?_⟩
      · change (∑ j : Fin (P.arity d+1), P.primalCoefficients d j.val ^ 2) ≤ 2
        rw [P.primal_mass_eq]
        exact ha
      · intro j _
        change _ ≤ 9*(-activationCoefficients K j)^2
        nlinarith only [sq_nonneg (activationCoefficients K j)]
      · change 1-1/(d:ℝ) ≤ ∑ t ∈ (P.primalExpansion d).support,
          (P.aspectMinus d)^t.cost*(P.primalExpansion d t)^2
        exact hv.1.1.trans_eq (retained_leadingVariance_eq (P.primalCoefficients d) K (P.arity d) (P.size d) (primalActivationCoefficients_one K) (P.aspectMinus d))
    · subst pair
      obtain ⟨_,_,hγ,hρ,hρ1,_⟩ := hs
      refine ⟨by change 0 ≤ P.aspectPlus d; linarith only [hγ.1],hdual.1,?_,hdual.2,?_,?_⟩
      · change (∑ j : Fin (P.arity d+1), P.dualCoefficients d j.val ^ 2) ≤ 2
        rw [hm]
        linarith only [hρ1]
      · intro j hj
        have hρ3 : (1/3:ℝ) ≤ dualRatio (P.aspectPlus d) := by
          unfold dualRatio
          apply (le_div_iff₀ (by linarith only [hγ.1])).mpr
          linarith only [hγ.2]
        change _ ≤ 9*(P.dualCoefficients d j)^2
        rw [P.dualCoefficients_positive_arity d j hj,mul_pow]
        change _ ≤ 9 * (dualRatio (P.aspectPlus d)^2 * activationCoefficients K j ^ 2)
        have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) hρ3 2
        nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (activationCoefficients K j))]
      · change 1-1/(d:ℝ) ≤ ∑ t ∈ (P.dualExpansion d).support,
          (P.aspectPlus d)^t.cost*(P.dualExpansion d t)^2
        exact hv.2.1.trans_eq (retained_leadingVariance_eq (P.dualCoefficients d) K (P.arity d) (P.size d) (dualActivationCoefficients_one K _) (P.aspectPlus d))
  obtain ⟨hγ,hA,hA2,hc,hb,hfull⟩ := hparams
  let B := ∑ j ∈ Finset.univ.filter (fun j : Fin (P.arity d+1) => T < j.val), b j.val ^ 2
  have hB : 1/(9216*r^3) ≤ B := high_arity_sum b hdegree hsc hK' hb
  have hnormalized : 1/(18432*r^3) ≤ B/A := by
    apply (le_div_iff₀ hA).mpr
    apply (mul_le_mul_of_nonneg_left hA2 (by positivity)).trans
    convert hB using 1; field_simp; ring
  have hshort := short_retained_mass_le (L:=K) (S:=P.size d) (T:=T) b hA hγ hc
  change (∑ t ∈ f.support.filter (fun t => t.cost ≤ T), γ^t.cost*(f t)^2) + B/A ≤ 1 at hshort
  have htotal := Finset.sum_filter_add_sum_filter_not f.support (fun t => t.cost ≤ T)
    (fun t => γ^t.cost*(f t)^2)
  simp only [not_le] at htotal
  change 1-1/(d:ℝ) ≤ ∑ t ∈ f.support, γ^t.cost*(f t)^2 at hfull
  rw [← htotal] at hfull
  have htwice : 2 * (1/(40000*r^3)) ≤ 1/(18432*r^3) := by
    field_simp
    nlinarith only [pow_nonneg hr.le 3]
  change 1/(40000*r^3) ≤ ∑ t ∈ f.support.filter (fun t => T < t.cost), γ^t.cost*(f t)^2
  linarith only [hshort,hsmall,hfull,hnormalized,htwice]

/-- Multiplying the discarded ordered mass by any positive degree power
makes it diverge for either sample, even if the choice varies with dimension. -/
theorem long_retained_squared_mass_exceeds_inverse_degree_powers {a : ℝ} (ha : 0 < a)
    (pair : ℕ → ℝ × (ℕ → ℝ))
    (hp : ∀ᶠ d in atTop, pair d ∈ ({(polynomialWitness.aspectMinus d,polynomialWitness.primalCoefficients d),
      (polynomialWitness.aspectPlus d,polynomialWitness.dualCoefficients d)} : Set (ℝ × (ℕ → ℝ)))) :
    Tendsto (fun d =>
      let f := retained (pair d).2 (polynomialDegree d) (polynomialWitness.arity d) (polynomialWitness.size d)
      (polynomialDegree d:ℝ)^a * ∑ t ∈ f.support.filter (fun t => horizontalLogCutoff d < t.cost),
        (pair d).1^t.cost*(f t)^2) atTop atTop := by
  let e := a * polynomialExponent / 4
  have he : 0 < e := by dsimp only [e]; have := polynomialExponent_pos; positivity
  have hdiv := ((tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_mul_const
    (by norm_num : (0:ℝ)<1/40000)
  apply tendsto_atTop_mono' _ _ hdiv
  filter_upwards [cutoff_le_power he, eventually_long_retained_squared_mass, hp,
    eventually_ge_atTop (1:ℕ)] with d hT hm hp hd
  let r := (horizontalLogCutoff d:ℝ)+1
  let y := (d:ℝ)^e
  have hr : 0 < r := by dsimp only [r]; positivity
  have hy : 0 < y := Real.rpow_pos_of_pos (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd) : (0:ℝ)< d) _
  have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hdegree : y^4 ≤ (polynomialDegree d : ℝ)^a := by
    apply le_trans _ (Real.rpow_le_rpow (Real.rpow_nonneg hd0 _) (polynomialDegree.bounds hd).1 ha.le)
    dsimp only [y,e]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0, ← Real.rpow_mul hd0]
    apply le_of_eq
    congr 1
    ring
  calc
    _ ≤ (polynomialDegree d : ℝ)^a*(1/(40000*r^3)) := by
      change y*(1/40000) ≤ _
      simp only [mul_one_div]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hT 3) hy.le
      change y*r^3 ≤ y*y^3 at hpow
      nlinarith only [hpow,hdegree]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm (pair d) hp) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end EllipsoidFitting.Quantitative.polynomialWitness
