import quantitative.witness_geometry
import graph.coefficient_bounds

/-! # Absolute coefficient costs of the actual retained witnesses

A family of decorated binary combs gives an exponential lower bound on the
absolute coefficient mass of both retained witnesses. Its effect on the
coefficient factor used for collision estimates persists even if one uses
the true coefficient mass and support size.
-/

open Filter Topology
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative

private def decoratedComb : (n : ℕ) → (Fin n → Fin 128) → DerivationTree
  | 0, _ => .node 0 []
  | n+1, w => .node (w 0).val [.node 0 [], decoratedComb n (Fin.tail w)]

private theorem decoratedComb_injective (n : ℕ) : Function.Injective (decoratedComb n) := by
  induction n with
  | zero => intro u v _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro u v h
    simp only [decoratedComb, DerivationTree.node.injEq, List.cons.injEq, true_and,
      and_true] at h
    funext i
    exact Fin.cases (Fin.ext h.1) (fun j => congrFun (ih h.2) j) i

private theorem decoratedComb_cost (n : ℕ) (w : Fin n → Fin 128) :
    (decoratedComb n w).cost ≤ 129*n+1 := by
  induction n with
  | zero => simp [decoratedComb, DerivationTree.cost_node]
  | succ n ih =>
    have h := ih (Fin.tail w)
    have hroot := (w 0).isLt
    simp only [decoratedComb, DerivationTree.cost_node, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

private theorem decoratedComb_abs (b : ℕ → ℝ) {L D : ℕ} (hL : 127 ≤ L) (hD : 2 ≤ D)
    (n : ℕ) (w : Fin n → Fin 128) :
    |fullCoefficient b L D (decoratedComb n w)| = |b 0| * (|b 2| * |b 0|)^n := by
  induction n with
  | zero => simp [decoratedComb, fullCoefficient]
  | succ n ih =>
    have hroot : (w 0).val ≤ L := by have := (w 0).isLt; omega
    simp [decoratedComb, fullCoefficient, hroot, hD, abs_mul, abs_pow, ih, pow_succ]
    ring

/-- A height-`n` comb has 128 independent choices per fork, each affecting only the
sign of its coefficient. All these ordered derivations occur in the retained sum. -/
theorem retained_l1_ge_two_pow (b : ℕ → ℝ) {L D S n : ℕ}
    (hL : 127 ≤ L) (hD : 2 ≤ D) (hS : 129*n+1 ≤ S)
    (hzero : 1/6 ≤ |b 0|) (htwo : 1/9 ≤ |b 2|) :
    (1/6 : ℝ)*2^n ≤ finiteCoefficientL1 (retained b L D S) := by
  classical
  let f := retained b L D S
  let s := Finset.univ.image (decoratedComb n)
  have hvalue (w : Fin n → Fin 128) :
      |f (decoratedComb n w)| = |b 0| * (|b 2| * |b 0|)^n := by
    change |retainedCoefficient b L D S _| = _
    rw [retainedCoefficient, ite_eq_left ((decoratedComb_cost n w).trans hS)]
    exact decoratedComb_abs b hL hD n w
  have hpos : 0 < |b 0| * (|b 2| * |b 0|)^n := by
    have h0 : 0 < |b 0| := lt_of_lt_of_le (by norm_num) hzero
    have h2 : 0 < |b 2| := lt_of_lt_of_le (by norm_num) htwo
    positivity
  have hsub : s ⊆ f.support := by
    intro t ht
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finsupp.mem_support_iff.mpr (abs_pos.mp (hvalue w ▸ hpos))
  have hp : (2 : ℝ) ≤ 128 * (|b 2| * |b 0|) := by
    have := mul_le_mul htwo hzero (by norm_num) (abs_nonneg _)
    linarith
  calc
    (1/6 : ℝ)*2^n ≤ |b 0| * (128*(|b 2| * |b 0|))^n :=
      mul_le_mul hzero (pow_le_pow_left₀ (by norm_num) hp _) (by positivity) (abs_nonneg _)
    _ = ∑ w : Fin n → Fin 128, |f (decoratedComb n w)| := by
      simp [hvalue, mul_pow]; ring
    _ = ∑ t ∈ s, |f t| :=
      by
      dsimp only [s]
      rw [Finset.sum_image (fun _ _ _ _ h => decoratedComb_injective n h)]
    _ ≤ finiteCoefficientL1 f :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)

/-- A supported leaf of path length `K` forces every valid vertex budget to contain `K`. -/
private theorem degree_le_vertex_budget (b : ℕ → ℝ) {K D S V : ℕ}
    (hS : K+1 ≤ S) (hb : b 0 ≠ 0)
    (hV : ∀ t ∈ (retained b K D S).support, (Cactus.encode t).toShape.vertexCount ≤ V) :
    K ≤ V := by
  let t : DerivationTree := .node K []
  have hcost : t.cost = 1+K := by simp [t, DerivationTree.cost_node]
  have ht : t ∈ (retained b K D S).support := by
    apply Finsupp.mem_support_iff.mpr
    change retainedCoefficient b K D S t ≠ 0
    rw [retainedCoefficient, ite_eq_left (by omega : t.cost ≤ S)]
    simp [t, fullCoefficient, hb]
  have hv := hV t ht
  rw [Cactus.encode_vertexCount, hcost] at hv
  omega

/-- The absolute coefficient factor at the true mass and any admissible vertex budget
is at least `2^(K²)` for the actual signed retained expansion. -/
theorem retained_coefficientMomentFactor_lower (b : ℕ → ℝ) {K D S V : ℕ} {A q : ℝ}
    (hK : 127 ≤ K) (hD : 2 ≤ D) (hS : 129*K+1 ≤ S)
    (hzero : 1/6 ≤ |b 0|) (htwo : 1/9 ≤ |b 2|)
    (hA : finiteCoefficientL1 (retained b K D S) ≤ A) (hq : 1 ≤ q)
    (hV : ∀ t ∈ (retained b K D S).support, (Cactus.encode t).toShape.vertexCount ≤ V) :
    (2 : ℝ)^(K*K) ≤ coefficientMomentFactor A q V := by
  have h₀ : b 0 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hzero)
  have hv := degree_le_vertex_budget b (by omega : K+1 ≤ S) h₀ hV
  have hmass := (retained_l1_ge_two_pow b hK hD hS hzero htwo).trans hA
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [pow_succ] at hmass
  have hbase : (2 : ℝ)^k ≤ 3*A := by linarith
  have hbase1 : (1 : ℝ) ≤ 3*A := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hbase
  have hpow : (k+1)*(k+1) ≤ k*(3*V) := by
    have h₁ : k+1 ≤ 2*k := by omega
    calc
      _ ≤ (2*k)*V := Nat.mul_le_mul h₁ hv
      _ ≤ k*(3*V) := by rw [Nat.mul_comm 2 k, Nat.mul_assoc]; exact Nat.mul_le_mul_left k (Nat.mul_le_mul_right V (by decide))
  have hqv : (1 : ℝ) ≤ q * V := one_le_mul_of_one_le_of_one_le hq
    (by exact_mod_cast (by omega : 1 ≤ V))
  calc
    (2 : ℝ)^((k+1)*(k+1)) ≤ 2^(k*(3*V)) := pow_le_pow_right₀ (by norm_num) hpow
    _ = ((2 : ℝ)^k)^(3*V) := pow_mul _ _ _
    _ ≤ (3*A)^(3*V) := pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ _ := le_mul_of_one_le_right (by positivity : 0 ≤ (3*A)^(3*V)) (one_le_pow₀ hqv)

private theorem eventually_second_mode :
    ∀ᶠ K : ℕ in atTop, 1/3 ≤ activationCoefficients K 2 := by
  have hl : (1/3 : ℝ) < chebCoeff outerF 2 := by
    change (1/3 : ℝ) < chebCoeff outerF (2*0+2)
    rw [chebCoeff_outerF_even]
    norm_num
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [Real.pi_lt_four]
  simpa [activationCoefficients] using
    (positiveLocalizedActivation_coefficient_tendsto 2).eventually_const_le hl

/-- Both coefficient vectors of the calibrated witnesses satisfy the zeroth and
second mode lower bounds used in the comb enumeration. -/
private theorem eventually_witness_modes {η : ℝ} {δ τ : ℕ → ℝ} (P : WitnessGeometry η δ τ) :
    ∀ᶠ d in atTop, ∀ b ∈ ({P.primalCoefficients d, P.dualCoefficients d} : Set (ℕ → ℝ)),
      1/6 ≤ |b 0| ∧ 1/9 ≤ |b 2| := by
  filter_upwards [P.eventually_scalar_parameters, P.slack_pos,
    P.degree_tendsto.eventually eventually_second_mode] with d hP hδ h₂
  rcases hP with ⟨_, _, hγ, hρ, _, _, hC, _, hF, _⟩
  have hbound : 1/3 ≤ dualRatio (P.aspectPlus d) := by
    unfold dualRatio
    apply (le_div_iff₀ (by linarith [hγ.1])).mpr
    linarith [hγ.2]
  have hρF : dualRatio (P.aspectPlus d) ≤ P.dualFactor d := by
    apply le_trans _ hF
    apply le_mul_of_one_le_right hρ.le
    linarith
  have hc : 0 < P.constant d := by linarith
  change 1/3 ≤ P.coefficients d 2 at h₂
  intro b hb
  rcases hb with h | h
  · subst b
    change 1/6 ≤ |-(P.constant d)| ∧ 1/9 ≤ |-(P.coefficients d 2)|
    simp only [abs_neg]
    constructor <;> apply le_trans _ (le_abs_self _) <;> linarith
  · have heq : b = P.dualCoefficients d := h
    subst b
    rw [P.dualCoefficients_zero, P.dualCoefficients_positive_arity _ _ (by decide)]
    have hF' := hbound.trans hρF
    constructor
    · apply le_trans _ (le_abs_self _)
      linarith only [mul_le_mul hC hF' (by norm_num : (0:ℝ) ≤ 1/3) hc.le]
    · apply le_trans _ (le_abs_self _)
      linarith only [mul_le_mul hbound h₂ (by norm_num : (0:ℝ) ≤ 1/3) hρ.le]

/-- The absolute coefficient mass and the collision coefficient factor of each retained
witness grow exponentially in the degree and its square, respectively. The coefficient
and vertex budgets may be chosen separately for each witness. -/
theorem eventually_witness_collision_cost {η : ℝ} {δ τ : ℕ → ℝ}
    (P : WitnessGeometry η δ τ) (hcut : 130 ≤ P.cutoff) :
    ∀ᶠ d in atTop, ∀ f ∈ ({P.primalExpansion d, P.dualExpansion d} : Set (DerivationTree →₀ ℝ)),
      (1/6 : ℝ)*2^(P.degree d) ≤ finiteCoefficientL1 f ∧
      ∀ (A q : ℝ) (V : ℕ), finiteCoefficientL1 f ≤ A → 1 ≤ q →
        (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ V) →
        (2 : ℝ)^(P.degree d * P.degree d) ≤ coefficientMomentFactor A q V := by
  filter_upwards [eventually_witness_modes P, P.degree_tendsto.eventually_ge_atTop 127] with d hb hK
  have hD : 2 ≤ P.arity d := by unfold WitnessGeometry.arity; omega
  have hS : 129*P.degree d+1 ≤ P.size d := by
    have hdeg : (1 : ℝ) ≤ P.degree d := by exact_mod_cast (by omega : 1 ≤ P.degree d)
    have hc := (localizedSizeCutoff_bounds P.cutoff_pos.le (P.degree d)).1
    change _ ≤ (P.size d : ℝ) at hc
    have hm := mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg (α := ℝ) (P.degree d))
    exact_mod_cast (show 129*(P.degree d : ℝ)+1 ≤ (P.size d : ℝ) by linarith)
  have hh (b : ℕ → ℝ) (h : b ∈ ({P.primalCoefficients d, P.dualCoefficients d} : Set _)) := by
    let f := retained b (P.degree d) (P.arity d) (P.size d)
    exact And.intro (retained_l1_ge_two_pow b hK hD hS (hb b h).1 (hb b h).2)
      (show ∀ (A q : ℝ) (V : ℕ), finiteCoefficientL1 f ≤ A → 1 ≤ q →
        (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ V) →
        (2 : ℝ)^(P.degree d * P.degree d) ≤ coefficientMomentFactor A q V from
        fun _ _ _ => retained_coefficientMomentFactor_lower b hK hD hS (hb b h).1 (hb b h).2)
  intro f hf
  rcases hf with he | he
  · subst f
    exact hh (P.primalCoefficients d) (by simp)
  · have heq : f = P.dualExpansion d := he
    subst f
    exact hh (P.dualCoefficients d) (by simp)

/-- At any positive power-law degree, the absolute collision factor for either witness
eventually exceeds every fixed positive dimension power. -/
theorem eventually_witness_collision_cost_gt_rpow {η α p : ℝ} {δ τ : ℕ → ℝ}
    (P : WitnessGeometry η δ τ) (hcut : 130 ≤ P.cutoff) (hα : 0 < α) (hp : 0 < p)
    (hK : ∀ᶠ d : ℕ in atTop, (d : ℝ)^α ≤ P.degree d) :
    ∀ᶠ d in atTop, ∀ f ∈ ({P.primalExpansion d, P.dualExpansion d} : Set (DerivationTree →₀ ℝ)),
      ∀ (A q : ℝ) (V : ℕ), finiteCoefficientL1 f ≤ A → 1 ≤ q →
        (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ V) →
        (d : ℝ)^p < coefficientMomentFactor A q V := by
  have hlog := (isLittleO_log_rpow_atTop hα).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_witness_collision_cost P hcut, hK,
    hlog.def (div_pos htwo hp), P.degree_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℕ)] with d hf hK hlog hdeg hd f hmem A q V hA hq hV
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := zero_lt_one.trans_le hd1
  change ‖Real.log (d : ℝ)‖ ≤ _ * ‖(d : ℝ)^α‖ at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg hd1), Real.norm_of_nonneg (Real.rpow_nonneg hd0.le α)] at hlog
  have hdeg' : (P.degree d : ℝ) < (P.degree d * P.degree d : ℕ) := by
    exact_mod_cast (show P.degree d < P.degree d*P.degree d by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < P.degree d by omega) (by omega : 0 < P.degree d))
  apply lt_of_lt_of_le _ ((hf f hmem).2 A q V hA hq hV)
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hd0 p) (pow_pos (by norm_num) _)).mp
  rw [Real.log_rpow hd0, Real.log_pow]
  have hscaled : Real.log (d : ℝ)*p ≤ Real.log 2*(d : ℝ)^α := by
    apply (le_div_iff₀ hp).mp
    linarith only [hlog, div_mul_eq_mul_div (Real.log 2) p ((d : ℝ)^α)]
  calc
    _ ≤ Real.log 2*(P.degree d : ℝ) := by
      rw [mul_comm p]; exact hscaled.trans (mul_le_mul_of_nonneg_left hK htwo.le)
    _ < _ := by simpa only [mul_comm] using mul_lt_mul_of_pos_right hdeg' htwo

end EllipsoidFitting.Graph.ProperRecursion
