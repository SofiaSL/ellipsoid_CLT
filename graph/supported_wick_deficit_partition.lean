import graph.reference.marked_strata_count
import graph.partially_centered_trace_overlap
import graph.core.exceptional_encoding
import graph.positive.rank_one_inverse_error
import graph.fixed.word

/-!
# Supported wick deficit partition

This module collects the following parts, each in its own section:

- `surviving_wick_mass_transfer`: Actual surviving Wick weights transfer to the counted supported inputs
- `supported_wick_deficit_partition`: Exact actual supported Wick deficit fibers and finite sector partition
-/

/-! ## `surviving_wick_mass_transfer` -/

section

/-! # Actual surviving Wick weights transfer to the counted supported inputs -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

noncomputable local instance survivingOverlapWitnessFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

noncomputable instance supportedOriginalWickInputFintype
    (f : DerivationTree →₀ ℝ) (k : ℕ) : Fintype (SupportedOriginalWickInput f k) :=
  Sigma.instFintype

/-- The exact compensated Wick expansion has one label factor per actual
surviving mate witness. No contraction multiplicity or centering factor is
added to the counted input weight. -/
theorem partiallyCenteredOverlapWeight_eq_actual_surviving_wicks
    {k : ℕ} (ts : Fin k → DerivationTree) (d m : ℕ)
    {G : Type*} [Fintype G] (group : Fin k → G) (marked : Finset G)
    (p : TraceOverlapPattern (Shapes ts)) :
    partiallyCenteredOverlapWeight d m group marked p =
      ∑ W : OverlapWickWitness p,
        if Disjoint marked (wickIsolatedCopies group W) then actualWickLabelFactor ts d m p else 0 := by
  classical
  have hslots : Fintype.card (FourierSlotOccurrence (Shapes ts))/2 = 2*∑ i, (ts i).cost := by
    rw [← Nat.card_eq_fintype_card,original_slot_card_eq_four_total_cost]
    omega
  unfold partiallyCenteredOverlapWeight partiallyCenteredOverlapMoment actualWickLabelFactor
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro W _
  rw [hslots]
  split_ifs <;> simp [← Finset.mul_sum]

/-- A filtered original-pattern sum is exactly a sum over supported words,
actual patterns, and surviving literal mate witnesses. -/
theorem weighted_partialCentered_patterns_eq_supported_wicks
    {k d m : ℕ} (f : DerivationTree →₀ ℝ)
    {G : Type*} [Fintype G] (group : Fin k → G) (marked : Finset G)
    (sector : ∀ ts : Fin k → DerivationTree, TraceOverlapPattern (Shapes ts) → Prop) :
    (∑ word : Fin k → f.support, (∏ i, |f (word i).val|)*
      ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern (Shapes (fun i => (word i).val)))).filter
        (sector (fun i => (word i).val)), partiallyCenteredOverlapWeight d m group marked p) =
    ∑ X : SupportedOriginalWickInput f k,
      if sector X.trees X.pattern ∧ Disjoint marked (wickIsolatedCopies group X.witness)
        then supportedOriginalWickWeight d m X else 0 := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro word _
  rw [Finset.mul_sum]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [partiallyCenteredOverlapWeight_eq_actual_surviving_wicks,Finset.mul_sum]
  by_cases h : sector (fun i => (word i).val) p
  · simp only [h,ite_true,true_and]
    apply Finset.sum_congr rfl
    intro W _
    change (∏ i, |f (word i).val|)*(if Disjoint marked (wickIsolatedCopies group W) then
      actualWickLabelFactor (fun i => (word i).val) d m p else 0) = _
    split_ifs <;> simp [supportedOriginalWickWeight,SupportedOriginalWickInput.trees]
  · simp only [h,ite_false,false_and,Finset.sum_const_zero]

/-- Structural membership is enough to apply the actual survivor count.
The upper sum includes each supported pattern/witness once. -/
theorem weighted_partialCentered_patterns_le_supported_property
    {k d m : ℕ} (f : DerivationTree →₀ ℝ)
    {G : Type*} [Fintype G] (group : Fin k → G) (marked : Finset G)
    (sector : ∀ ts : Fin k → DerivationTree, TraceOverlapPattern (Shapes ts) → Prop)
    (P : SupportedOriginalWickInput f k → Prop)
    (hP : ∀ X : SupportedOriginalWickInput f k,
      sector X.trees X.pattern → Disjoint marked (wickIsolatedCopies group X.witness) → P X) :
    (∑ word : Fin k → f.support, (∏ i, |f (word i).val|)*
      ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern (Shapes (fun i => (word i).val)))).filter
        (sector (fun i => (word i).val)), partiallyCenteredOverlapWeight d m group marked p) ≤
    ∑ X : SupportedOriginalWickInput f k, if P X then supportedOriginalWickWeight d m X else 0 := by
  classical
  rw [weighted_partialCentered_patterns_eq_supported_wicks]
  apply Finset.sum_le_sum
  intro X _
  have hw : 0 ≤ supportedOriginalWickWeight d m X :=
    mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (actualWickLabelFactor_nonneg _ _ _ _)
  by_cases hs : sector X.trees X.pattern ∧ Disjoint marked (wickIsolatedCopies group X.witness)
  · simp [hs,hP X hs.1 hs.2]
  · simp only [hs,ite_false]
    split_ifs <;> positivity

/-- Finite actual labels are needed only for terms with a nonzero label
factor. Overdepleted partitions contribute exactly zero to the true sum. -/
theorem weighted_partialCentered_patterns_le_supported_property_of_nonzero
    {k d m : ℕ} (f : DerivationTree →₀ ℝ)
    {G : Type*} [Fintype G] (group : Fin k → G) (marked : Finset G)
    (sector : ∀ ts : Fin k → DerivationTree, TraceOverlapPattern (Shapes ts) → Prop)
    (P : SupportedOriginalWickInput f k → Prop)
    (hP : ∀ X : SupportedOriginalWickInput f k,
      sector X.trees X.pattern → Disjoint marked (wickIsolatedCopies group X.witness) →
        actualWickLabelFactor X.trees d m X.pattern ≠ 0 → P X) :
    (∑ word : Fin k → f.support, (∏ i, |f (word i).val|)*
      ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern (Shapes (fun i => (word i).val)))).filter
        (sector (fun i => (word i).val)), partiallyCenteredOverlapWeight d m group marked p) ≤
    ∑ X : SupportedOriginalWickInput f k, if P X then supportedOriginalWickWeight d m X else 0 := by
  classical
  rw [weighted_partialCentered_patterns_eq_supported_wicks]
  apply Finset.sum_le_sum
  intro X _
  by_cases hz : actualWickLabelFactor X.trees d m X.pattern=0
  · have hw : supportedOriginalWickWeight d m X=0 := by
      simp only [supportedOriginalWickWeight,hz,mul_zero]
    simp only [hw,ite_self]
    exact le_rfl
  · have hw : 0 ≤ supportedOriginalWickWeight d m X :=
      mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (actualWickLabelFactor_nonneg _ _ _ _)
    by_cases hs : sector X.trees X.pattern ∧ Disjoint marked (wickIsolatedCopies group X.witness)
    · simp [hs,hP X hs.1 hs.2 hz]
    · simp only [hs,ite_false]
      split_ifs <;> positivity

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `supported_wick_deficit_partition` -/

section

/-! # Exact actual supported Wick deficit fibers and finite sector partition -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

abbrev SupportedNonzeroDeficitWickInput (f : DerivationTree →₀ ℝ) (k d δ : ℕ) :=
  {X : SupportedOriginalWickInput f k //
    overlapMoment d X.pattern ≠ 0 ∧ dimensionDeficit X.trees X.pattern=(δ : ℤ)}

noncomputable instance supportedNonzeroDeficitWickInputFintype (f : DerivationTree →₀ ℝ) (k d δ : ℕ) :
    Fintype (SupportedNonzeroDeficitWickInput f k d δ) := Fintype.ofFinite _

theorem actualDeficitCoefficientSum_eq_supported_deficit_wicks
    (f : DerivationTree →₀ ℝ) (k d m δ : ℕ) :
    actualDeficitCoefficientSum f d m k δ =
      ∑ X : SupportedNonzeroDeficitWickInput f k d δ, supportedOriginalWickWeight d m X.val := by
  classical
  let : ∀ (ts : Fin k → f.support)
      (p : GreedyNonzeroDeficitPattern (fun i => (ts i).val) d (δ : ℤ)),
      Fintype (OverlapWickWitness p.val) := fun _ _ => Fintype.ofFinite _
  let E : SupportedNonzeroDeficitWickInput f k d δ ≃
      Σ ts : Fin k → f.support,
        Σ p : GreedyNonzeroDeficitPattern (fun i => (ts i).val) d (δ : ℤ), OverlapWickWitness p.val :=
    { toFun := fun X => ⟨X.val.1,⟨X.val.pattern,X.property⟩,X.val.witness⟩
      invFun := fun Y => ⟨⟨Y.1,⟨Y.2.1.val,Y.2.2⟩⟩,Y.2.1.property⟩
      left_inv := by rintro ⟨⟨ts,p,W⟩,h⟩; rfl
      right_inv := by rintro ⟨ts,⟨p,h⟩,W⟩; rfl }
  symm
  calc
    _ = ∑ Y : Σ ts : Fin k → f.support,
          Σ p : GreedyNonzeroDeficitPattern (fun i => (ts i).val) d (δ : ℤ), OverlapWickWitness p.val,
        (∏ i,|f (Y.1 i).val|)*actualWickLabelFactor (fun i => (Y.1 i).val) d m Y.2.1.val := by
      apply Fintype.sum_equiv E
      intro X
      rfl
    _ = ∑ ts : Fin k → f.support, (∏ i,|f (ts i).val|)*
        ∑ p : GreedyNonzeroDeficitPattern (fun i => (ts i).val) d (δ : ℤ), overlapWeight d m p.val := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro ts _
      rw [Fintype.sum_sigma,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      change (∑ _W : OverlapWickWitness p.val,
        (∏ i,|f (ts i).val|)*actualWickLabelFactor (fun i => (ts i).val) d m p.val) = _
      rw [←Finset.mul_sum]
      congr 1
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
        overlapWickWitness_card,overlapWeight_eq_labelFactor_mul_contractionCount]
      ring
    _ = _ := rfl

theorem supportedWick_ite_sum_le_property {f : DerivationTree →₀ ℝ} {k d m : ℕ}
    (P Q : SupportedOriginalWickInput f k → Prop)
    [Qfintype : Fintype {X : SupportedOriginalWickInput f k // Q X}]
    (hPQ : ∀ X, P X → Q X) :
    (∑ X : SupportedOriginalWickInput f k, if P X then supportedOriginalWickWeight d m X else 0) ≤
      ∑ X : {X : SupportedOriginalWickInput f k // Q X}, supportedOriginalWickWeight d m X.val := by
  classical
  let : Fintype {X : SupportedOriginalWickInput f k // P X} := inferInstance
  let : Fintype {X : SupportedOriginalWickInput f k // Q X} := inferInstance
  let enc : {X : SupportedOriginalWickInput f k // P X} → {X : SupportedOriginalWickInput f k // Q X} :=
    fun X => ⟨X.val,hPQ X.val X.property⟩
  have hinj : Function.Injective enc := by
    intro X Y h
    have he : X.val=Y.val := congrArg (fun Z : {Z : SupportedOriginalWickInput f k // Q Z} => Z.val) h
    exact Subtype.ext he
  have hsub : (∑ X : SupportedOriginalWickInput f k, if P X then supportedOriginalWickWeight d m X else 0) =
      ∑ X : {X : SupportedOriginalWickInput f k // P X}, supportedOriginalWickWeight d m X.val := by
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype _ (by intro X; simp only [Finset.mem_filter,Finset.mem_univ,true_and]) _
  rw [hsub]
  calc
    _ = ∑ X : {X : SupportedOriginalWickInput f k // P X}, supportedOriginalWickWeight d m (enc X).val := rfl
    _ = ∑ Y ∈ Finset.univ.image enc, supportedOriginalWickWeight d m Y.val := by
      rw [Finset.sum_image]
      exact fun X _ Y _ h => hinj h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun X _ _ =>
      mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (actualWickLabelFactor_nonneg _ _ _ _))

theorem supportedWick_ite_sum_le_actual_deficit {f : DerivationTree →₀ ℝ} {k d m δ : ℕ}
    (P : SupportedOriginalWickInput f k → Prop)
    (hP : ∀ X, P X → overlapMoment d X.pattern ≠ 0 ∧ dimensionDeficit X.trees X.pattern=(δ : ℤ)) :
    (∑ X : SupportedOriginalWickInput f k, if P X then supportedOriginalWickWeight d m X else 0) ≤
      actualDeficitCoefficientSum f d m k δ := by
  rw [actualDeficitCoefficientSum_eq_supported_deficit_wicks]
  exact supportedWick_ite_sum_le_property (Qfintype := supportedNonzeroDeficitWickInputFintype f k d δ) P _ hP

/-- This is an exact finite partition of actual original inputs. No
trace-moment or coefficient estimate is part of the hypothesis. -/
theorem supportedWick_property_mass_eq_deficit_partition
    {f : DerivationTree →₀ ℝ} {k d m q T : ℕ}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T)
    (P : SupportedOriginalWickInput f k → Prop)
    (hP : ∀ X, P X → 0 ≤ dimensionDeficit X.trees X.pattern ∧
      q ≤ (dimensionDeficit X.trees X.pattern).toNat) :
    (∑ X : SupportedOriginalWickInput f k, if P X then supportedOriginalWickWeight d m X else 0) =
      ∑ δ ∈ Finset.Ico q (2*k*T+2),
        ∑ X : SupportedOriginalWickInput f k,
          if P X ∧ dimensionDeficit X.trees X.pattern=(δ : ℤ) then supportedOriginalWickWeight d m X else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hPX : P X
  swap
  · simp only [hPX,false_and,ite_false,Finset.sum_const_zero]
  let δX := (dimensionDeficit X.trees X.pattern).toNat
  have hdef : dimensionDeficit X.trees X.pattern=(δX : ℤ) := (Int.toNat_of_nonneg (hP X hPX).1).symm
  have htotal : (∑ i, (X.trees i).cost) ≤ k*T := by
    calc
      _ ≤ ∑ _i : Fin k,T := Finset.sum_le_sum (fun i _ => hcost _ (X.1 i).property)
      _ = _ := by simp
  have hcap : (dimensionDeficit X.trees X.pattern).toNat ≤ 2*k*T+1 := by
    simpa only [Nat.mul_assoc] using (dimensionDeficit_toNat_le X.trees X.pattern).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 htotal) 1)
  have hmem : δX ∈ Finset.Ico q (2*k*T+2) := Finset.mem_Ico.mpr ⟨(hP X hPX).2,by dsimp only [δX]; omega⟩
  simp only [hPX,true_and,hdef,Nat.cast_inj]
  simp [hmem]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
