import graph.vertical.initial.rooted.trace_count
import graph.vertical.initial.rooted.weight_bound
import graph.vertical.initial.trace.moment
import graph.vertical.initial.circle.slot_coordinates

/-!
# Outer root skeleton

This module collects the following parts, each in its own section:

- `weighted_trace_bound`: Actual initial trace moments reduced to rooted deficit sums
- `outer_root_skeleton`: Actual outer-root skeleton from physical source-circle pruning
-/

/-! ## `weighted_trace_bound` -/

section

/-! # Actual initial trace moments reduced to rooted deficit sums

The finite label multiplicities are bounded by their literal class powers.
Calibration retains the sample-class ratio (γ/2)^R and the exact signed
integer deficit. No deficit gap or structural entropy bound is assumed.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite ProperRecursion Quantitative HorizontalMPEvolution

/-- The actual marked structural pairing sum with its calibrated class ratio
and signed dimension power. It contains no numerical label choices. -/
noncomputable def rootedGammaDiagramMass {K : ℕ} (τ : Fin K → FramedShape) (γ : ℝ)
    (d : ℕ) : ℝ :=
  ∑ k : Fin K → Fin 5,∑ p : Pattern τ,
    if AllSectorMarked p k then
      (Nat.card (Pairing p k) : ℝ)*(γ/2)^Nat.card (Quotient p.square)*
        (d : ℝ)^(1-dimensionDeficit p) else 0

/-- The coarser true structural sum drops only its subunit aspect-ratio factor. -/
noncomputable def rootedDeficitDiagramMass {K : ℕ} (τ : Fin K → FramedShape) (d : ℕ) : ℝ :=
  ∑ k : Fin K → Fin 5,∑ p : Pattern τ,
    if AllSectorMarked p k then (Nat.card (Pairing p k) : ℝ)*
      (d : ℝ)^(1-dimensionDeficit p) else 0

/-- Each actual normalized trace configuration is bounded by its genuine
rooted-pattern deficit weight, at the original calibrated label pools. -/
theorem initialTraceMass_le_rootedGammaDiagramMass {K d m : ℕ}
    (τ : Fin K → FramedShape) (hd : 0< d) (γ : ℝ)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) :
    initialTraceMass τ (fun _ => false) d m ≤ rootedGammaDiagramMass τ γ d := by
  classical
  rw [initialTraceMass_eq_rooted_sum,Finset.sum_mul]
  unfold rootedGammaDiagramMass
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  by_cases hm : AllSectorMarked p k
  · simp only [ite_eq_left hm]
    calc
      _ = (Nat.card (Pairing p k) : ℝ)*
          ((m.descFactorial (Nat.card (Quotient p.square)) : ℝ)*
            (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ)*
              (d : ℝ)⁻¹^(2*(∑ b,((τ b).squares+1)))) := by ring
      _ ≤ (Nat.card (Pairing p k) : ℝ)*
          ((γ/2)^Nat.card (Quotient p.square)*(d : ℝ)^(1-dimensionDeficit p)) :=
        mul_le_mul_of_nonneg_left (normalized_label_weight_le_gamma p hd γ hcal) (Nat.cast_nonneg _)
      _ = _ := by ring
  · simp only [ite_eq_right hm,zero_mul,le_refl]

/-- Only the aspect ratio is discarded; every actual marked pairing and
its possibly negative dimension deficit are still counted. -/
theorem rootedGammaDiagramMass_le_deficit {K : ℕ} (τ : Fin K → FramedShape) (d : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    rootedGammaDiagramMass τ γ d ≤ rootedDeficitDiagramMass τ d := by
  classical
  unfold rootedGammaDiagramMass rootedDeficitDiagramMass
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro p _
  by_cases hm : AllSectorMarked p k
  · simp only [ite_eq_left hm]
    have hp : (γ/2)^Nat.card (Quotient p.square) ≤ 1 :=
      pow_le_one₀ (by positivity) (by linarith)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (Nat.card (Pairing p k))))
      (zpow_nonneg (Nat.cast_nonneg d) (1-dimensionDeficit p))
    simpa only [mul_one] using hh
  · simp only [ite_eq_right hm,le_refl]

theorem initialTraceMass_le_rootedDeficitDiagramMass {K d m : ℕ}
    (τ : Fin K → FramedShape) (hd : 0< d) {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) :
    initialTraceMass τ (fun _ => false) d m ≤ rootedDeficitDiagramMass τ d :=
  (initialTraceMass_le_rootedGammaDiagramMass τ hd γ hcal).trans
    (rootedGammaDiagramMass_le_deficit τ d hγ hγ1)

/-- Quantitative norm reduction for the actual horizontal positive collision
matrix. The original absolute source coefficient product is paid once per copy. -/
theorem integral_horizontalPositiveInitialCollision_norm_even_le_rootedGammaDiagramMass
    {d m q : ℕ} (H : FramedCombination) (hH : H∈horizontalSpace) (hq : 0< q) (hd : 0< d)
    (γ : ℝ) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) :
    (∫ v : Fin m → Fin d → ℝ,‖horizontalPositiveInitialCollision H v‖^(2*q)
      ∂gaussianSample d m) ≤
      ∑ word : Fin (2*q) → H.support,(∏ b,|H (word b).val|)*
        rootedGammaDiagramMass (fun b => (word b).val) γ d := by
  apply (integral_horizontalPositiveInitialCollision_norm_even_le_count H hH hq).trans
  apply Finset.sum_le_sum
  intro word _
  exact mul_le_mul_of_nonneg_left
    (initialTraceMass_le_rootedGammaDiagramMass (fun b => (word b).val) hd γ hcal)
    (Finset.prod_nonneg (fun b _ => abs_nonneg _))

/-- A subunit calibrated aspect ratio leaves a pure rooted deficit sum,
without supplying any deficit lower bound or counting estimate. -/
theorem integral_horizontalPositiveInitialCollision_norm_even_le_rootedDeficitDiagramMass
    {d m q : ℕ} (H : FramedCombination) (hH : H∈horizontalSpace) (hq : 0< q) (hd : 0< d)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) :
    (∫ v : Fin m → Fin d → ℝ,‖horizontalPositiveInitialCollision H v‖^(2*q)
      ∂gaussianSample d m) ≤
      ∑ word : Fin (2*q) → H.support,(∏ b,|H (word b).val|)*
        rootedDeficitDiagramMass (fun b => (word b).val) d := by
  apply (integral_horizontalPositiveInitialCollision_norm_even_le_count H hH hq).trans
  apply Finset.sum_le_sum
  intro word _
  exact mul_le_mul_of_nonneg_left
    (initialTraceMass_le_rootedDeficitDiagramMass (fun b => (word b).val) hd hγ hγ1 hcal)
    (Finset.prod_nonneg (fun b _ => abs_nonneg _))

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `outer_root_skeleton` -/

section

/-! # Actual outer-root skeleton from physical source-circle pruning

Pairing the two local slots of each source circle exposes only the two
outer root factors per copy. The full retained-partner record is exact and
injective. Its outer-root projection preserves the actual circle classes.
No sharp entropy bound for the additional excursion record is asserted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

noncomputable def sourceCircleOrder {K : ℕ} (τ : Fin K → FramedShape) :
    SourceCircleIndex τ ≃ Fin (Fintype.card (SourceCircleIndex τ)) := Fintype.equivFin _

noncomputable def circleIteratedCoordinates {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    FullSlots τ ≃ IteratedSlots (OuterSlots K) (Fintype.card (SourceCircleIndex τ)) :=
  (fullCirclePairCoordinates τ hshape).trans
    ((Equiv.sumCongr (Equiv.refl (OuterSlots K))
      (Equiv.prodCongr (sourceCircleOrder τ) (Equiv.refl Bool))).trans
      (iteratedSlotsEquiv (OuterSlots K) (Fintype.card (SourceCircleIndex τ))).symm)

@[simp] theorem circleIteratedCoordinates_outer {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : OuterSlots K) :
    iteratedSlotsEquiv (OuterSlots K) (Fintype.card (SourceCircleIndex τ))
      (circleIteratedCoordinates τ hshape (outerFullSlot τ r))=Sum.inl r := by
  simp only [circleIteratedCoordinates,Equiv.trans_apply,Equiv.apply_symm_apply,
    fullCirclePairCoordinates_outer,Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply]

@[simp] theorem circleIteratedCoordinates_local {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K)
    (e : Fin ((τ b).interior+2)) (x : LocalSourceSlots (τ b) e) :
    iteratedSlotsEquiv (OuterSlots K) (Fintype.card (SourceCircleIndex τ))
      (circleIteratedCoordinates τ hshape
        (localSourceSlot τ (fun _ => 0) b (Or.inl rfl) e x))=
      Sum.inr (sourceCircleOrder τ ⟨b,e⟩,localCircleCoordinates (τ b) (hshape b) e x) := by
  simp only [circleIteratedCoordinates,Equiv.trans_apply,Equiv.apply_symm_apply,
    fullCirclePairCoordinates_local,Equiv.sumCongr_apply,Sum.map_inr,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]

theorem circleIteratedCoordinates_Q {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K)
    (e : Fin ((τ b).interior+2)) (x : LocalSourceSlots (τ b) e) :
    iteratedSlotsEquiv (OuterSlots K) (Fintype.card (SourceCircleIndex τ))
      (circleIteratedCoordinates τ hshape (sourceCircleQSlot τ hshape b e x))=
      Sum.inr (sourceCircleOrder τ ⟨b,e⟩,!(localCircleCoordinates (τ b) (hshape b) e x)) := by
  simp only [circleIteratedCoordinates,Equiv.trans_apply,Equiv.apply_symm_apply,
    fullCirclePairCoordinates_Q,Equiv.sumCongr_apply,Sum.map_inr,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]

noncomputable def actualCirclePruningRecord {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) :
    PruningRecord (OuterSlots K) (Fintype.card (SourceCircleIndex τ)) :=
  pruneRecord (OuterSlots K) (Fintype.card (SourceCircleIndex τ))
    (plainMatchingEquiv (circleIteratedCoordinates τ hshape) (forgetColors W))

theorem restore_actualCirclePruningRecord {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) :
    restoreRecord (OuterSlots K) (Fintype.card (SourceCircleIndex τ))
      (actualCirclePruningRecord τ hshape W)=
      plainMatchingEquiv (circleIteratedCoordinates τ hshape) (forgetColors W) :=
  restore_pruneRecord _ _ _

theorem actualCirclePruningRecord_injective {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    Function.Injective (actualCirclePruningRecord τ hshape) := by
  intro W V h
  apply forgetColors_injective
  apply (plainMatchingEquiv (circleIteratedCoordinates τ hshape)).injective
  exact pruneRecord_injective _ _ h

noncomputable def actualOuterRootMatching {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) : PlainMatching (OuterSlots K) :=
  recordRootMatching (OuterSlots K) (Fintype.card (SourceCircleIndex τ))
    (actualCirclePruningRecord τ hshape W)

/-- Only K pairs of exposed outer slots remain. This is the alphabet of
the actual root projection, not a count of its entire reconstruction code. -/
theorem outerRootMatching_alphabet_bound (K : ℕ) :
    Nat.card (PlainMatching (OuterSlots K)) ≤ (2*K)^K := by
  have h := Wick.pairing_card_le_pow_half (id : Fin K × Fin 2 → Fin K × Fin 2)
  have hc : Fintype.card (Fin K × Fin 2)=2*K := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    omega
  rw [hc] at h
  have hh : 2*K/2=K := by omega
  simpa only [OuterSlots,PlainMatching,hh] using h

noncomputable def outerCircleLabel {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : OuterSlots K → Quotient p.circle :=
  fun r => Quotient.mk p.circle (outerCircle τ r.1 r.2)

noncomputable def sourceCircleLabel {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Fin (Fintype.card (SourceCircleIndex τ)) → Quotient p.circle :=
  fun i => Quotient.mk p.circle (sourceCircle τ
    ((sourceCircleOrder τ).symm i).1 ((sourceCircleOrder τ).symm i).2)

noncomputable def iteratedCircleLabel {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : IteratedSlots (OuterSlots K) (Fintype.card (SourceCircleIndex τ)) →
      Quotient p.circle :=
  fun z => Sum.elim (outerCircleLabel p) (fun a => sourceCircleLabel p a.1)
    (iteratedSlotsEquiv (OuterSlots K) (Fintype.card (SourceCircleIndex τ)) z)

theorem iteratedCircleLabel_fullCoordinates {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b)) (z : FullSlots τ) :
    iteratedCircleLabel p (circleIteratedCoordinates τ hshape z)=
      Quotient.mk p.circle (factorCircle τ z.1) := by
  obtain ⟨a,rfl⟩ := (physicalCircleSlotEquiv τ).surjective z
  cases a with
  | inl r =>
    change iteratedCircleLabel p (circleIteratedCoordinates τ hshape (outerFullSlot τ r))=
      Quotient.mk p.circle (factorCircle τ (outerFullSlot τ r).1)
    unfold iteratedCircleLabel
    rw [circleIteratedCoordinates_outer]
    exact congrArg (Quotient.mk p.circle) (physicalCircleSlot_outer_circle τ r.1 r.2).symm
  | inr a =>
    rcases a with ⟨⟨b,e⟩,x⟩
    change iteratedCircleLabel p (circleIteratedCoordinates τ hshape
      (localSourceSlot τ (fun _ => 0) b (Or.inl rfl) e x))=
      Quotient.mk p.circle (factorCircle τ
        (localSourceSlot τ (fun _ => 0) b (Or.inl rfl) e x).1)
    rw [localSourceSlot_circle]
    unfold iteratedCircleLabel
    rw [circleIteratedCoordinates_local]
    exact congrArg (fun z : SourceCircleIndex τ =>
      Quotient.mk p.circle (sourceCircle τ z.1 z.2))
      ((sourceCircleOrder τ).symm_apply_apply ⟨b,e⟩)

/-- Physical circle-Q contraction preserves the original actual circle
classes on the two exposed outer factors of every copy. -/
theorem actualOuterRootMatching_preserves_circleClass {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (W : Pairing p (fun _ => 0))
    (r : OuterSlots K) :
    Quotient.mk p.circle (outerCircle τ
      ((actualOuterRootMatching τ hshape W.val).val r).1
      ((actualOuterRootMatching τ hshape W.val).val r).2)=
      Quotient.mk p.circle (outerCircle τ r.1 r.2) := by
  let E := circleIteratedCoordinates τ hshape
  let P := plainMatchingEquiv E (forgetColors W.val)
  have hP (z : IteratedSlots (OuterSlots K) (Fintype.card (SourceCircleIndex τ))) :
      iteratedCircleLabel p (P.val z)=iteratedCircleLabel p z := by
    obtain ⟨a,rfl⟩ := E.surjective z
    rw [show P.val (E a)=E (W.val.val a) from plainMatchingEquiv_apply E _ a]
    rw [iteratedCircleLabel_fullCoordinates,iteratedCircleLabel_fullCoordinates]
    exact congrArg Prod.snd (W.property a)
  have hQ : FixedPairConstant (OuterSlots K) (Fintype.card (SourceCircleIndex τ))
      (iteratedCircleLabel p) :=
    fixedPairConstant_coordinateLabel _ (outerCircleLabel p) _ (sourceCircleLabel p)
  have h := prunedRootMatching_preserves_label (OuterSlots K) _ P
    (iteratedCircleLabel p) hP hQ r
  simpa only [iteratedCircleLabel,iteratedSlotsEquiv_rootInclusion,Sum.elim_inl,
    outerCircleLabel,P,E,actualOuterRootMatching,actualCirclePruningRecord,prunedRootMatching] using h

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end
