import roadmap.critical_first_minimum_taylor
import roadmap.critical_first_minimum_matchings

/-! # Signed row moments after summing matched tree words

First remove the multiplicity covered by the isomorphism pairings of the
sixteen positions. Only the excess over that multiplicity enters the five
critical row moments and the absolute mass used for their error estimate. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortCollision
open private BareInput bareMinimumInputs criticalTerm rowCount colCount minimum_label_identity
  from roadmap.critical_first_minimum_labels
open private calibrated_first_taylor_factors from roadmap.critical_first_minimum_taylor

private noncomputable def selectedInputs (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector) :
    Finset (BareInput f) :=
  Finset.univ.sigma (fun w => if activationCopiesFit ε d (some T) (fun i => (w i).val) then
    P (fun i => (w i).val) else ∅)

private theorem selectedInputs_subset {ε : ℝ} {d T : ℕ} {f : DerivationTree →₀ ℝ} {P : FirstPatternSelector}
    (hP : ∀ ts, P ts ⊆ firstUnpaidBarePatterns d ts) :
    selectedInputs ε d T f P ⊆ bareMinimumInputs ε d T f := by
  intro X hx
  refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,?_⟩
  have h := (Finset.mem_sigma.mp hx).2
  split_ifs at h ⊢ with ht
  · exact hP _ h
  · exact h

private theorem selected_physical_sum (ε : ℝ) {d m T : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector) (hP : ∀ ts, P ts ⊆ firstUnpaidBarePatterns d ts) :
    (d:ℝ)^3 * firstSelectedMinimum ε d m T f P =
      ∑ X ∈ selectedInputs ε d T f P,
        (finiteLabelRatio d (colCount X)*finiteLabelRatio m (rowCount X)*(4*((m:ℝ)/(d:ℝ)^2))^(rowCount X))*
        criticalTerm f X := by
  let val (w : Fin (2*4*(0+2)) → f.support) :=
    let ts := fun i => (w i).val
    if activationCopiesFit ε d (some T) ts then (∏ i, f (ts i))*(2:ℝ)^((∑ i, (ts i).leafCount)/2)*
      ∑ p ∈ P ts, minimumFiberLabel d m 4 ((∑ i,(ts i).cost),(squareSeparatorBlocks p).card) else 0
  have hw : firstSelectedMinimum ε d m T f P = ∑ w, val w := by
    let e := Fin.appendEquiv (α:=f.support) 8 8
    change (∑ x, ∑ y, val (e (x,y))) = ∑ w, val w
    rw [← Fintype.sum_prod_type (fun z => val (e z))]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hw,Finset.mul_sum,selectedInputs,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  let ts := fun i => (w i).val
  dsimp only [val]
  by_cases h : activationCopiesFit ε d (some T) ts
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have he := minimum_label_identity hd hm ts p (Finset.mem_filter.mp (hP ts hp)).1
    change _ = (finiteLabelRatio d (Nat.card (Quotient p.circle))*finiteLabelRatio m (Nat.card (Quotient p.square))*
      (4*((m:ℝ)/(d:ℝ)^2))^(Nat.card (Quotient p.square)))*
      ((∏ i, f (ts i))*(2:ℝ)^((∑ i, (ts i).leafCount)/2)*(1/4:ℝ)^(Nat.card (Quotient p.square)))
    dsimp only at he
    linear_combination ((∏ i, f (ts i))*(2:ℝ)^((∑ i, (ts i).leafCount)/2))*he
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,Finset.sum_empty]

private noncomputable def residualInputs (p ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) :=
  selectedInputs ε d T f (firstMatchingResidualAt d ⌊(d:ℝ)^(3-p)⌋₊)

/-- Degree-four signed test restricted to multiplicities left by every matching. -/
noncomputable def firstMatchingTaylor (p ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X ∈ residualInputs p ε d T f,
    (∑ j ∈ Finset.range 5, ((rowCount X).choose j:ℝ)*(4*((m:ℝ)/(d:ℝ)^2)-1)^j)*criticalTerm f X

/-- Absolute critical mass on the same residual patterns. -/
noncomputable def firstMatchingMass (p ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X ∈ residualInputs p ε d T f, |criticalTerm f X|

/-- Both the signed test and its absolute error mass may omit all multiplicity
paid by tree isomorphisms. In the normalized minimum the discarded term costs
only the allowed d^(3-p). -/
theorem calibrated_first_matching_taylor {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hlo : 6/25 ≤ ε)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (p : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
        ∀ T : ℕ, (d:ℝ)^3*firstUnpaidMinimumPatterns ε d (m d) T f ≤ firstMatchingTaylor p ε d (m d) T f +
          E*(d:ℝ)^(-(62/75:ℝ))*firstMatchingMass p ε d T f + E*(d:ℝ)^(3-p) := by
  obtain ⟨C,hC,hfact⟩ := calibrated_first_taylor_factors hε hu hlo hs fam
  let K := (4:ℝ)^8*(Nat.factorial 16:ℝ)
  have hK : 0 ≤ K := by positivity
  let E := max C K
  refine ⟨E,hC.trans (le_max_left ..),?_⟩
  filter_upwards [hfact,calibrated_first_minimum_sub_matchingResidual_power hε hu fam p,
    calibrated_profile_inputs hε hu fam] with d he hmatch hc f₀ keep inst f T
  let P := firstMatchingResidualAt d ⌊(d:ℝ)^(3-p)⌋₊
  have hP (ts) : P ts ⊆ firstUnpaidBarePatterns d ts := firstMatchingResidualAt_subset _ _ ts
  have hd0 : (0:ℝ) < d := by exact_mod_cast hc.1
  have hsub : f.support ⊆ f₀.support := Finset.filter_subset _ _
  have hres : (d:ℝ)^3 * firstSelectedMinimum ε d (m d) T f P - firstMatchingTaylor p ε d (m d) T f ≤
      E*(d:ℝ)^(-(62/75:ℝ))*firstMatchingMass p ε d T f := by
    rw [selected_physical_sum ε hc.1 (hc.1.trans_le hc.2.2.1) f P hP,firstMatchingTaylor,
      firstMatchingMass, show residualInputs p ε d T f = selectedInputs ε d T f P by rfl,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro X hX
    have herr := he f hsub T X (selectedInputs_subset hP hX)
    rw [←sub_mul]
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact herr.trans (mul_le_mul_of_nonneg_right (le_max_left C K) (Real.rpow_nonneg hd0.le _))
  have hcoeff : (d:ℝ)^3*(K*(d:ℝ)^(-p)) ≤ E*(d:ℝ)^(3-p) := by
    rw [sub_eq_add_neg, Real.rpow_add hd0,Real.rpow_ofNat]
    calc _ = K*((d:ℝ)^3*(d:ℝ)^(-p)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right C K) (by positivity)
  have hpay := (mul_le_mul_of_nonneg_left (abs_le.mp (hmatch keep T)).2 (pow_nonneg hd0.le 3)).trans hcoeff
  change (d:ℝ)^3*(firstUnpaidMinimumPatterns ε d (m d) T f-firstSelectedMinimum ε d (m d) T f P) ≤ _ at hpay
  linarith only [hpay,hres]

end EllipsoidFitting.Roadmap.ProfileEscape
