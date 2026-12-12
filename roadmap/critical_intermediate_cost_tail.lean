import roadmap.critical_intermediate_creation
import roadmap.critical_remainder_word_mass

/-! At degree at most d^(1/45), words of total child cost greater than
d^(1/40) have squared coefficient mass smaller than every inverse power of d.
The conclusion is uniform in all nonlinear arities of the witness. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  VerticalTailVariance Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients CompressedLiftGram
open private wordFrame level_poly weighted_level_word_energy from graph.polynomial.finite_forcing

/-- The total arity cost and logarithmic tail tilt fit below any power
strictly above the calibrated degree exponent. -/
theorem calibrated_linear_cost_budget {ε β : ℝ} (hu : ε < 1/2) (hgap : exponent ε < β)
    (A : ℝ) (hA : 0 < A) :
    ∀ᶠ d : ℕ in atTop, ∀ j ≤ 12*degree ε d+2,
      let V := (witnessCutoff+1)*(degree ε d:ℝ)
      0 < V ∧ V⁻¹*Real.exp (V⁻¹*V) ≤ 1 ∧
        2*300000000*(j:ℝ)+A*Real.log d*V ≤ (d:ℝ)^β := by
  let C := witnessCutoff+1
  have hC : 1 ≤ C := by dsimp [C];linarith only [witnessCutoff_pos]
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := ((isLittleO_log_rpow_atTop (sub_pos.mpr hgap)).const_mul_left (2*A*C)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.bound (by norm_num : (0:ℝ)<1/2),hlim.eventually_ge_atTop (2*2*300000000*30:ℝ),
    (degree_tendsto hu).eventually_ge_atTop ⌈Real.exp 1⌉₊,(degree_tendsto hu).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d hlog hbig hk hk1 hd j hj V
  let k : ℝ := degree ε d
  let P := (d:ℝ)^(exponent ε)
  let Q := (d:ℝ)^(β-exponent ε)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have he : Real.exp 1 ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hk0 : 0 < k := (Real.exp_pos _).trans_le he
  have hV : k ≤ V := le_mul_of_one_le_left hk0.le hC
  have hV0 := hk0.trans_le hV
  refine ⟨hV0,?_,?_⟩
  · rw [inv_mul_cancel₀ hV0.ne',inv_mul_le_iff₀ hV0,mul_one];exact he.trans hV
  have hK : k ≤ 2*P := (degree_bounds hu hd).2
  have hlog0 := Real.log_nonneg hd1
  have hlog' : (2*A*C)*Real.log d ≤ 1/2*Q := by
    change ‖(2*A*C)*Real.log (d:ℝ)‖ ≤ 1/2*‖Q‖ at hlog
    rw [Real.norm_of_nonneg (by positivity [zero_le_one.trans hC]),Real.norm_of_nonneg (by dsimp only [Q];positivity)] at hlog
    exact hlog
  have hj' : (j:ℝ) ≤ 15*k := by
    have hh : (j:ℝ) ≤ 12*k+2 := by dsimp only [k];exact_mod_cast hj
    have hk' : 1 ≤ k := by dsimp only [k];exact_mod_cast hk1
    linarith only [hh,hk']
  have hb : 2*300000000*30 + (2*A*C)*Real.log d ≤ Q := by
    change 2*2*300000000*30 ≤ Q at hbig
    linarith only [hbig,hlog']
  have hAlog : 0 ≤ A*Real.log d := mul_nonneg hA.le hlog0
  calc
    _ ≤ 2*300000000*(15*(2*P)) + (A*Real.log d)*(C*(2*P)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hj'.trans (mul_le_mul_of_nonneg_left hK (by norm_num))) (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (zero_le_one.trans hC)) hAlog)
    _ = (2*300000000*30+(2*A*C)*Real.log d)*P := by ring
    _ ≤ Q*P := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by dsimp only [P,Q];rw [←Real.rpow_add (zero_lt_one.trans_le hd1)];ring_nf

/-- Exponential tilting of the actual retained subprobability law controls
every word above the physical cost cutoff, uniformly through arity 12K+2. -/
theorem calibrated_word_cost_tail_mass {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ d : ℕ in atTop, ∀ j ≤ 12*degree ε d+2,
      let f := retainedWith ε c (witness hε hu).size d
      let γ := aspect d (m d)
      (∑ w : Fin j → f.support, if (d:ℝ)^(1/40:ℝ) < ∑ i, ((w i).val.cost:ℝ)
        then ∏ i, γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤ (d:ℝ)^(-A) := by
  filter_upwards [calibrated_linear_cost_budget hu (by linarith only [hκ] : exponent ε < 1/40) A hA,ProfileEscape.calibrated_profile_inputs hε hu fam]
    with d hbudget hdata j hj f γ
  let V := (witnessCutoff+1)*(degree ε d:ℝ)
  let L := A*Real.log d*V
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  have hp (t) : 0 ≤ p t := by dsimp only [p,γ,aspect];positivity
  obtain ⟨hd,_,_,_,_,hm,hM⟩ := hdata
  obtain ⟨hV,hsmall,hcap⟩ := hbudget j hj
  change 0 < V at hV
  change 2*300000000*(j:ℝ)+L ≤ _ at hcap
  have hmass : ∑ t, p t ≤ 1 := by
    rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)];exact hm
  have hcost : ∑ t : f.support, p t*(t.val.cost:ℝ)^2 ≤ 300000000 := by
    rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)]; exact hM
  have hS (t : f.support) : (t.val.cost:ℝ) ≤ V :=
    (Nat.cast_le.mpr (retained_support_cost _ _ _ _ _ t.property)).trans (witness_size_le hε hu d)
  have hh := HorizontalTasks.word_mass_above_linear_cost p (fun t => (t.val.cost:ℝ)) hp
    (fun t => by exact_mod_cast t.val.cost_pos) hS hmass hcost (inv_pos.mpr hV).le hsmall j L
  apply le_trans _ hh |>.trans_eq
  · change Real.exp (-(V⁻¹*L)) = _
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hd)]
    congr 1; dsimp only [L];field_simp [hV.ne']
  · apply Finset.sum_le_sum
    intro w _
    by_cases hw : (d:ℝ)^(1/40:ℝ) < ∑ i, ((w i).val.cost:ℝ)
    · simp only [hw,hcap.trans_lt hw,ite_true];exact le_rfl
    · simp only [hw,ite_false];split <;> first | exact Finset.prod_nonneg (fun i _ => hp _) | exact le_rfl

/-- Summing parent energies against the actual nonlinear activation incurs a
factor sixteen, uniformly in the arity cutoff. -/
private theorem parent_energy_of_words {d m K : ℕ} (f : DerivationTree →₀ ℝ)
    (p : Option ℕ) (w : FramedShape → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hword : ∀ j, 2 ≤ j → j ≤ 12*K+2 →
      let X := fun v : Fin m → Fin d → ℝ => weightedLevel v p w (properHorizontalChain f j)
      (∫v, frobInner (X v) (X v) ∂gaussianSample d m) ≤ B) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let X := fun v : Fin m → Fin d → ℝ => weightedLevel v p w H
    (∫v, frobInner (X v) (X v) ∂gaussianSample d m) ≤ 16*B := by
  intro H X
  let J := Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val)
  let b := fun j : Fin (12*K+2+1) => activationCoefficients K j.val
  let Y := fun (j : Fin (12*K+2+1)) (v : Fin m → Fin d → ℝ) => weightedLevel v p w (properHorizontalChain f j.val)
  let E := fun j v => frobInner (Y j v) (Y j v)
  let L := ∑j∈J,|b j|
  have hn : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hi (j) : Integrable (E j) (gaussianSample d m) := by
    simp only [E,Y,frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ((level_poly p w _ i k).pow 2).integrable
  have he (j) (hj : j∈J) : (∫v,E j v ∂gaussianSample d m) ≤ B := hword j.val (Finset.mem_filter.mp hj).2 (by omega)
  have hlin (v) : X v = ∑j∈J, b j • Y j v := by simp only [X,H,properHorizontalPolynomial,map_sum,map_smul,J,b,Y]
  apply (integral_mono_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _)
    ((integrable_finsetSum J (fun j _ => (hi j).const_mul |b j|)).const_mul L) (.of_forall fun v => ?_)).trans
  · simp only [integral_const_mul,integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
    have h := Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (he j hj) (abs_nonneg (b j)))
    rw [←Finset.sum_mul] at h
    apply (mul_le_mul_of_nonneg_left h hn).trans
    calc L*(L*B) = L^2*B := by ring
         _ ≤ (4:ℝ)^2*B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (activation_nonlinear_abs_sum K) _) hB
         _ = _ := by norm_num
  · change frobInner (X v) (X v) ≤ L*(∑ j∈J,|b j| * E j v)
    rw [←frobeniusCoordinates_norm_sq,hlin,map_sum]
    simpa only [map_smul,frobeniusCoordinates_norm_sq,Nat.reduceSubDiff,pow_one,L,E] using
      norm_weighted_sum_pow_le J b (fun j => frobeniusCoordinates d (Y j v)) 2 (by decide)

/-- All stemmed or unstemmed parents have energy at most 32d times the square
of a uniform shape weight, including weights selecting any subset of shapes. -/
theorem calibrated_masked_parent_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ (p : Option ℕ) (w : FramedShape → ℝ) (W : ℝ),
      0 ≤ W → (∀ τ, |w τ| ≤ W) →
      let H := source ε c (witness hε hu).size d
      let X := fun v : Fin (m d) → Fin d → ℝ => weightedLevel v p w H
      (∫v, frobInner (X v) (X v) ∂gaussianSample d (m d)) ≤ 32*d*W^2 := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [ProfileEscape.calibrated_profile_inputs hε hu fam,ha.aspect_range] with
    d hdata hg p w W hW hw H X
  let γ := aspect d (m d)
  let f := retainedWith ε c (witness hε hu).size d
  have hγ : 0 ≤ γ := by unfold γ aspect;positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2 ≤ γ/2 := by unfold γ aspect;exact le_of_eq (by ring)
  apply (parent_energy_of_words f p w (by positivity : 0 ≤ 2*(d:ℝ)*W^2) _).trans_eq (by ring)
  intro j hj _
  have h := weighted_level_word_energy hdata.1 hγ hcal f hdata.2.2.2.1 hdata.2.2.2.2.2.1 j hj p w hW (fun _ => hw _)
  exact h.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ (hg.2.trans (by norm_num))))

/-- A bounded shape weight supported above the physical cost cutoff preserves
the arbitrary inverse power of the coefficient tail after Gaussian integration. -/
theorem calibrated_cost_tail_parent_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ d : ℕ in atTop, ∀ (p : Option ℕ) (w : FramedShape → ℝ) (W : ℝ),
      0 ≤ W → (∀ τ, |w τ| ≤ W) → (∀ τ, (τ.squares:ℝ) ≤ (d:ℝ)^(1/40:ℝ) → w τ=0) →
      let H := source ε c (witness hε hu).size d
      let X := fun v : Fin (m d) → Fin d → ℝ => weightedLevel v p w H
      (∫v, frobInner (X v) (X v) ∂gaussianSample d (m d)) ≤ 32*d*W^2*(d:ℝ)^(-A) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [calibrated_word_cost_tail_mass hε hu hκ fam hA,ProfileEscape.calibrated_profile_inputs hε hu fam,
    ha.aspect_range] with d htail hdata hg p w W hW hw hz H X
  let γ := aspect d (m d)
  let f := retainedWith ε c (witness hε hu).size d
  have hγ : 0 ≤ γ := by unfold γ aspect;positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2 ≤ γ/2 := by unfold γ aspect;exact le_of_eq (by ring)
  apply (parent_energy_of_words f p w (by positivity : 0 ≤ (2*(d:ℝ))*(W^2*(d:ℝ)^(-A))) _).trans_eq (by ring)
  intro j hj hjD
  have hh := FiniteForcing.weighted_word_energy hdata.1 hγ (hg.2.trans (by norm_num)) hcal f hdata.2.2.2.1 j hj p w
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (htail j hjD) (sq_nonneg W))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let mass := ∏ i, γ^(a i).val.cost*(f (a i).val)^2
  have hn : 0 ≤ mass := Finset.prod_nonneg fun _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have hcost : ((wordFrame a).squares:ℝ) = ∑i,((a i).val.cost:ℝ) := by exact_mod_cast horizontalChain_squares f j a
  by_cases hc : (d:ℝ)^(1/40:ℝ) < ∑i,((a i).val.cost:ℝ)
  · rw [ite_eq_left hc]
    exact (mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw (wordFrame a)) 2) hn).trans_eq (mul_comm ..)
  · rw [ite_eq_right hc,hz (wordFrame a) (hcost.trans_le (le_of_not_gt hc))]
    simp

end EllipsoidFitting.Roadmap.VerticalPolynomial
