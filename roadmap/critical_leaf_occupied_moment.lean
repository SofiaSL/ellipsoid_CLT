import roadmap.critical_leaf_occupied_score
import roadmap.critical_mixed_leaf_fresh

/-! # The occupied-row contribution from the leaf to the mixed Gram trace -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.MixedLeaf
open EllipsoidFitting.Graph Quantitative ProperRecursion ChainEnergy OriginalEstimatesProof
open RemainingScaffold.FreshQuadraticGate RemainingScaffold.ProductVariance
open private row_poly from roadmap.critical_mixed_leaf_fresh
open private freshTest_poly from roadmap.critical_mixed_leaf_fresh
open private delta_poly from roadmap.critical_mixed_leaf_covariance
variable {d n : ℕ}

set_option maxHeartbeats 1600000

/-- Complete leaf contribution against the horizontal polynomial. The fresh
part uses the aspect after one deletion, whereas the occupied part uses the
aspect of the original sample. -/
theorem leaf_mixed_trace_second (hd : 0< d) {γ γ₀ : ℝ} (hg : 0≤γ) (hg₀ : 0≤γ₀)
    (hcal : ((n+2:ℕ):ℝ)/(d:ℝ)^2=γ/2) (hcal₀ : ((n+1:ℕ):ℝ)/(d:ℝ)^2=γ₀/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1=0)
    (hV : leadingVariance γ (retained c L D S) ≤ 1)
    (hV₀ : leadingVariance γ₀ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (∫ v : Fin (n+2) → Fin d → ℝ, (frobInner (FramedShape.leaf.toShape.matrix v)
      (evaluateFramed v H))^2 ∂gaussianSample d (n+2)) ≤
      2*(((n+2:ℕ):ℝ)/(d:ℝ)^2*(2*leafConstant)*(32+16*FiniteForcing.costMoment γ₀ f)) +
      2*((((12*K+2)*S:ℕ):ℝ)*((9:ℝ)^4*leafConstant*16*FiniteForcing.costMoment γ f)) := by
  intro f H
  let U := fun (r : Fin (n+2)) (v : Fin (n+2) → Fin d → ℝ) =>
    frobInner (leafRow (v r)) (evaluateFramed v H - evaluateFramed (deleteRow r v) H)
  let A := fun v : Fin (n+2) → Fin d → ℝ => freshLeafScore H v
  let B := fun v : Fin (n+2) → Fin d → ℝ => ∑ r, U r v
  have hpA : IsPolyFn A := IsPolyFn.sum _ fun r _ =>
    freshTest_poly r _ (fun i j => evaluateFramed_isPolyFn H i j)
  have hpB : IsPolyFn B := by
    apply IsPolyFn.sum
    intro r _
    simp only [U,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ =>
      (row_poly r i j).mul (delta_poly r (evaluateFramed_isPolyFn H i j) (evaluateFramed_isPolyFn H i j))
  have he (v : Fin (n+2) → Fin d → ℝ) :
      frobInner (FramedShape.leaf.toShape.matrix v) (evaluateFramed v H) = A v+B v :=
    leaf_pair_split H v
  simp_rw [he]
  have h := integral_mono ((hpA.add hpB).pow 2).integrable
    (((hpA.pow 2).smul 2).add ((hpB.pow 2).smul 2)).integrable
    (fun v => show (A v+B v)^2 ≤ 2*(A v)^2+2*(B v)^2 by nlinarith only [sq_nonneg (A v-B v)])
  rw [integral_add (((hpA.pow 2).smul 2).integrable) (((hpB.pow 2).smul 2).integrable),
    integral_const_mul,integral_const_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (retained_fresh_leaf_bound hd hg₀ hcal₀ c L D S K hc hV₀) (by norm_num))
    (mul_le_mul_of_nonneg_left (occupied_leaf_score_second hd hg hcal c L D S K hc hV) (by norm_num)))

/-- A single calibration suffices for the full leaf estimate. Removing one
point decreases every nonnegative summand in both retained moments. -/
theorem leaf_mixed_trace_one_aspect (hd : 0< d) {γ : ℝ}
    (hcal : ((n+2:ℕ):ℝ)/(d:ℝ)^2=γ/2) (hdim : ((n+2:ℕ):ℝ) ≤ (d:ℝ)^2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1=0)
    (hV : leadingVariance γ (retained c L D S) ≤ 1) {M : ℝ}
    (hcost : FiniteForcing.costMoment γ (retained c L D S) ≤ M) :
    let f := retained c L D S
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (∫ v : Fin (n+2) → Fin d → ℝ, (frobInner (FramedShape.leaf.toShape.matrix v)
      (evaluateFramed v H))^2 ∂gaussianSample d (n+2)) ≤
      4*leafConstant*(32+16*M) + 2*((((12*K+2)*S:ℕ):ℝ)*((9:ℝ)^4*leafConstant*16*M)) := by
  intro f H
  let γ₀ := 2*(((n+1:ℕ):ℝ)/(d:ℝ)^2)
  have h₀ : ((n+1:ℕ):ℝ)/(d:ℝ)^2=γ₀/2 := by dsimp only [γ₀]; ring
  have g₀ : 0≤γ₀ := by dsimp only [γ₀]; positivity
  have gg : γ₀≤γ := by
    have hn : (((n+1:ℕ):ℝ)/(d:ℝ)^2) ≤ ((n+2:ℕ):ℝ)/(d:ℝ)^2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show n+1≤ n+2 by omega)) (sq_nonneg _)
    linarith only [hn,h₀,hcal]
  have hP (s : ℕ) : γ₀^s ≤ γ^s := pow_le_pow_left₀ g₀ gg s
  have V₀ : leadingVariance γ₀ f ≤ 1 := by
    apply le_trans _ hV
    simp only [f,retained_leadingVariance_eq c L D S hc]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hP t.cost) (sq_nonneg _)
  have M₀ : FiniteForcing.costMoment γ₀ f ≤ M := by
    apply le_trans _ hcost
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hP t.cost) (sq_nonneg _)) (sq_nonneg _)
  have ratio : ((n+2:ℕ):ℝ)/(d:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr hdim
  apply (leaf_mixed_trace_second hd (g₀.trans gg) g₀ hcal h₀ c L D S K hc hV V₀).trans
  have hm₀ : 0 ≤ FiniteForcing.costMoment γ₀ f := Finset.sum_nonneg fun _ _ => by positivity
  have hm : 0≤ M := hm₀.trans M₀
  have hl := leafConstant_nonneg
  calc
    _ ≤ 2*(1*(2*leafConstant)*(32+16*M)) + 2*((((12*K+2)*S:ℕ):ℝ)*((9:ℝ)^4*leafConstant*16*M)) := by
      gcongr
    _ = _ := by ring

open Filter Topology

/-- On either witness schedule the full leaf pairing has ordinary second
moment at most a fixed multiple of the square of the degree cutoff. -/
theorem calibrated_leaf_mixed_second {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ C : ℝ, 0< C ∧ ∀ᶠ d : ℕ in atTop,
      (∫ v : Fin (m d) → Fin d → ℝ, (frobInner (FramedShape.leaf.toShape.matrix v)
        (evaluateFramed v (source ε c (witness hε hu).size d)))^2 ∂gaussianSample d (m d)) ≤
        C*(degree ε d : ℝ)^2 := by
  let M : ℝ := 300000000
  let A := 4*leafConstant*(32+16*M)
  let B := (9:ℝ)^4*leafConstant*16*M
  have ha : 0 ≤ A := by dsimp [A,M]; positivity [leafConstant_nonneg]
  have hb : 0 ≤ B := by dsimp [B,M]; positivity [leafConstant_nonneg]
  have hw := witnessCutoff_pos
  refine ⟨1+A+28*(witnessCutoff+1)*B,by positivity,?_⟩
  have had : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  let P := witness hε hu
  have hcV : ∀ᶠ d in atTop, c d 1 = 0 ∧ leadingVariance (aspect d (m d)) (retainedWith ε c P.size d) ≤ 1 ∧
      FiniteForcing.costMoment (aspect d (m d)) (retainedWith ε c P.size d) ≤ M := by
    have costs := RetainedCost.calibrated_second_cost P.toWitnessGeometry
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · filter_upwards [P.eventually_primal_coefficients,witness_primal_variance hε hu hs,costs] with d hc hv hm
      exact ⟨hc.1,hv.2,hm.1⟩
    · filter_upwards [P.eventually_dual_coefficients,witness_dual_variance hε hu hs,costs] with d hc hv hm
      exact ⟨hc.1,hv.2,hm.2⟩
  filter_upwards [hcV,polynomialWitness.feedback_dimensions had,eventually_ge_atTop (8:ℕ)] with d ⟨hc,hV,hM⟩ hdim hd8
  have hd : 0< d := by omega
  have hd8' : (8:ℝ)≤ d := by exact_mod_cast hd8
  have hdm : d ≤ m d := by exact_mod_cast (show (d:ℝ) ≤ m d by nlinarith only [hdim.1,hd8',sq_nonneg ((d:ℝ)-8)])
  obtain ⟨n,hn⟩ : ∃ n : ℕ, m d = n+2 := ⟨m d-2,by omega⟩
  have hnlim : (m d:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hdim.2.1
  rw [hn] at hnlim hV hM ⊢
  let K := degree ε d
  let S := (witness hε hu).size d
  have hK : (1:ℝ) ≤ K := (Real.one_le_rpow (by exact_mod_cast hd : (1:ℝ) ≤ d)
    (exponent_pos hu).le).trans (degree_bounds hu hd).1
  have hS : (S:ℝ) ≤ (witnessCutoff+1)*(K:ℝ) := witness_size_le hε hu d
  have hR : ((((12*K+2)*S):ℕ):ℝ) ≤ 14*(witnessCutoff+1)*(K:ℝ)^2 := by
    push_cast
    calc
      _ ≤ (14*(K:ℝ))*((witnessCutoff+1)*(K:ℝ)) :=
        mul_le_mul (by linarith only [hK]) hS (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hfit := leaf_mixed_trace_one_aspect hd (γ:=aspect d (n+2)) (by unfold aspect; ring)
    hnlim (c d) K (12*K+2) S K hc hV hM
  apply hfit.trans
  change A+2*(((((12*K+2)*S):ℕ):ℝ)*B) ≤ (1+A+28*(witnessCutoff+1)*B)*(K:ℝ)^2
  have hK2 : (1:ℝ) ≤ (K:ℝ)^2 := one_le_pow₀ hK
  nlinarith only [mul_le_mul_of_nonneg_right hR hb, mul_le_mul_of_nonneg_left hK2 ha,hK2]

end EllipsoidFitting.Roadmap.MixedLeaf
