import graph.offdiag.schur.endpoint.angular_fault_budget
import graph.finite.quotient.boundary_merge
import graph.finite.partition.opened_kernel

/-!
# Normal factor matching

This module collects the following parts, each in its own section:

- `circle_continuation_bridge`
- `normal_circle_mates`: Literal normal-circle reconstruction for the true endpoint carrier. The FULL circle relation retains the active cyclic projector joins. A physical Gram circle still has exactly its two original H1 slo
- `normal_endpoint_mates`: Actual original H2 slots outside large PT can only mate another H2 factor. A Gram target would make its two proper numerical ports equal.
- `normal_factor_matching`: Normal H2 original factor colors carry a genuine matching, rather than independent arbitrary mate addresses. Broken original factors select one of their own large PT slots. Both endpoint ordinals are 
-/

/-! ## `circle_continuation_bridge` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite MatchingEdges MatchingFiber FiniteIncidence
variable {j : ℕ}

noncomputable local instance endpointCircleContinuationBridgeEdgeFintype
    (l : Fin j → ℕ) : Fintype (Edge (circleMatching l)) := Fintype.ofFinite _

/-- The literal original Q-edge is the physical circle containing its two
original slots. The inverse uses its actual ordinal0 slot, not a class count. -/
noncomputable def endpointCircleEdgeEquiv (l : Fin j → ℕ) :
    Edge (circleMatching l) ≃ Circle l where
  toFun := Quotient.lift (slotCircle l) (by
    intro a b h
    have hh : (Setoid.ker (slotCircle l)).r a b := by
      rw [← circleMatchingSetoid_eq_kernel]
      exact h
    exact hh)
  invFun c := edgeOf (circleMatching l) (circleSlotEquiv l (c,0))
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h z =>
      apply Quotient.sound
      change (matchingSetoid (circleMatching l)).r
        (circleSlotEquiv l (slotCircle l z,0)) z
      have hk : (Setoid.ker (slotCircle l)).r
          (circleSlotEquiv l (slotCircle l z,0)) z :=
        circleSlotEquiv_circle l (slotCircle l z) 0
      exact (circleMatchingSetoid_eq_kernel l).symm ▸ hk
  right_inv c := circleSlotEquiv_circle l c 0

@[simp] theorem endpointCircleEdgeEquiv_edgeOf (l : Fin j → ℕ) (z : Slot l) :
    endpointCircleEdgeEquiv l (edgeOf (circleMatching l) z) = slotCircle l z := rfl

/-- Both directions use the SAME original raw P generators. This is a true
physical-carrier rename and can therefore reflect the relation in both ways. -/
theorem endpointCircleEdge_relation_iff (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) (a b : Edge (circleMatching l)) :
    (imageSetoid (rawSlotMatching l P) (edgeOf (circleMatching l))).r a b ↔
      (circleSetoid P).r (endpointCircleEdgeEquiv l a) (endpointCircleEdgeEquiv l b) := by
  let E := endpointCircleEdgeEquiv l
  let r := imageSetoid (rawSlotMatching l P) (edgeOf (circleMatching l))
  have he (z : Slot l) : E (edgeOf (circleMatching l) z) = slotCircle l z := rfl
  have hi (z : Slot l) : E.symm (slotCircle l z) = edgeOf (circleMatching l) z := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (he z).symm
  have hforward : r ≤ Setoid.comap E (circleSetoid P) := by
    apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | edge z =>
      change (circleSetoid P).r (E (edgeOf (circleMatching l) (P.val z)))
        (E (edgeOf (circleMatching l) z))
      rw [he,he]
      exact circleSetoid_mate P z
  have hback : circleSetoid P ≤ Setoid.comap E.symm r := by
    apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z =>
      change r.r (E.symm (slotCircle l (P.val z))) (E.symm (slotCircle l z))
      rw [hi,hi]
      exact Relation.EqvGen.rel _ _ (EdgeStep.edge z)
  constructor
  · exact fun h => hforward h
  · intro h
    have hh := hback h
    change r.r (E.symm (E a)) (E.symm (E b)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

/-- The raw circle continuation used by the actual decoder agrees exactly
with the original physical circle continuation, including singleton classes. -/
theorem endpointCircleEdge_continuationCost_eq (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) :
    quotientContinuationCost (imageSetoid (rawSlotMatching l P) (edgeOf (circleMatching l))) =
      quotientContinuationCost (circleSetoid P) := by
  apply Nat.le_antisymm
  · exact quotientContinuationCost_le_embedding _ _ (endpointCircleEdgeEquiv l).toEmbedding
      (endpointCircleEdge_relation_iff l P)
  · apply quotientContinuationCost_le_embedding _ _ (endpointCircleEdgeEquiv l).symm.toEmbedding
    intro a b
    change (circleSetoid P).r a b ↔
      (imageSetoid (rawSlotMatching l P) (edgeOf (circleMatching l))).r
        ((endpointCircleEdgeEquiv l).symm a) ((endpointCircleEdgeEquiv l).symm b)
    have h := endpointCircleEdge_relation_iff l P
      ((endpointCircleEdgeEquiv l).symm a) ((endpointCircleEdgeEquiv l).symm b)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- Enumerations of finite quotients need not be definitionally identical.
The two actual continuation definitions are the same finite-support sum. -/
private theorem endpointCircle_nativeContinuation_eq {A : Type*} [Fintype A]
    (r : Setoid A) (FQ : Fintype (Quotient r)) :
    @FinitePartitionContinuation.continuationCost A (Quotient r) _ FQ (Quotient.mk r) =
      quotientContinuationCost r := by
  unfold FinitePartitionContinuation.continuationCost quotientContinuationCost
  apply Finset.sum_congr
  · ext q
    simp only [Finset.mem_univ]
  · intro q hq
    apply congrArg (fun n : ℕ => n-2)
    apply congrArg Finset.card
    ext a
    simp only [FinitePartitionContinuation.fiberSupport,quotientPhysicalSupport,
      Finset.mem_filter,Finset.mem_univ,true_and]

private theorem endpointCircle_nativeContinuation_le {A : Type*} [Fintype A]
    (s t : Setoid A) {FS : Fintype (Quotient s)} {FT : Fintype (Quotient t)}
    (h : @FinitePartitionContinuation.continuationCost A (Quotient s) _ FS (Quotient.mk s) ≤
      @FinitePartitionContinuation.continuationCost A (Quotient t) _ FT (Quotient.mk t)) :
    quotientContinuationCost s ≤ quotientContinuationCost t :=
  (endpointCircle_nativeContinuation_eq s FS).symm.le.trans
    (h.trans (endpointCircle_nativeContinuation_eq t FT).le)

/-- This step uses ONLY actual coarsening: active cyclic projector joins
may merge raw circle classes. No reflected/iff embedding is asserted here. -/
theorem endpointCircle_continuationCost_le_sector (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j)) :
    quotientContinuationCost (circleSetoid P) ≤
      quotientContinuationCost (sectorCircleSetoid P S) := by
  exact endpointCircle_nativeContinuation_le (circleSetoid P) (sectorCircleSetoid P S)
    (FinitePartitionContinuation.continuationCost_quotient_mono
      (circleSetoid P) (sectorCircleSetoid P S) le_sup_left)

/-- The final canonical decoder's genuine Q-circle address allowance is
bounded by the SAME sector circle resource in the actual dimension ledger. -/
theorem endpointCircleEdge_continuationCost_le_sector (l : Fin j → ℕ)
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j)) :
    quotientContinuationCost (imageSetoid (rawSlotMatching l P) (edgeOf (circleMatching l))) ≤
      quotientContinuationCost (sectorCircleSetoid P S) := by
  rw [endpointCircleEdge_continuationCost_eq]
  exact endpointCircle_continuationCost_le_sector l P S

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `normal_circle_mates` -/

section

/-! Literal normal-circle reconstruction for the true endpoint carrier.
The FULL circle relation retains the active cyclic projector joins. A
physical Gram circle still has exactly its two original H1 slots; projector
edges join only retained endpoint circles. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite OriginalEstimatesProof
variable {j : ℕ} {l : Fin j → ℕ}

abbrev EndpointGramEdge (l : Fin j → ℕ) := Σb : Fin j,Fin (l b)
def endpointGramCircle (l : Fin j → ℕ) (a : EndpointGramEdge l) (u : Fin 2) : Circle l :=
  Sum.inl ⟨a.1,a.2,u⟩

theorem endpointGramCircle_slots_cover (a : EndpointGramEdge l) (u : Fin 2)
    (z : Slot l) (hz : slotCircle l z=endpointGramCircle l a u) :
    ∃t : Fin 2,z=gramSlot l a.1 a.2 u t := by
  obtain ⟨⟨c,t⟩,rfl⟩ := (circleSlotEquiv l).surjective z
  have hc : c=endpointGramCircle l a u := by simpa only [circleSlotEquiv_circle] using hz
  subst c
  exact ⟨t,rfl⟩

private theorem endpoint_two_eq_or_rev (u v : Fin 2) : u=v ∨ u=v.rev := by
  fin_cases u <;> fin_cases v <;> decide

private theorem endpointGramCircle_closed_kernel (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (a : EndpointGramEdge l) (u : Fin 2)
    (hclosed : ∀z : Slot l,slotCircle l z=endpointGramCircle l a u →
      slotCircle l (P.val z)=endpointGramCircle l a u) :
    sectorCircleSetoid P S ≤ Setoid.ker (fun c : Circle l => c=endpointGramCircle l a u) := by
  apply sup_le
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z =>
      apply propext
      constructor
      · intro hp
        have hh := hclosed (P.val z) hp
        rw [P.property.1] at hh
        exact hh
      · exact hclosed z
  · apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | active b hb =>
      apply propext
      simp only [endpointGramCircle,Sum.inr_ne_inl]

/-- A mate staying in one physical Gram circle would close that entire
circle by itself. Such a circle cannot have a two-circle generated class. -/
theorem endpointGramCircle_normal_mate_ne (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (a : EndpointGramEdge l) (u t : Fin 2)
    (hC : (quotientPhysicalSupport (sectorCircleSetoid P S)
      (Quotient.mk _ (endpointGramCircle l a u))).card=2) :
    slotCircle l (P.val (gramSlot l a.1 a.2 u t)) ≠ endpointGramCircle l a u := by
  intro hm
  obtain ⟨v,hv⟩ := endpointGramCircle_slots_cover a u _ hm
  have hne : v≠t := by
    intro he
    subst v
    exact P.property.2 _ (congrArg Sigma.fst hv)
  have hv' : v=t.rev := by
    rcases endpoint_two_eq_or_rev v t with h|h
    · exact False.elim (hne h)
    · exact h
  have hf : P.val (gramSlot l a.1 a.2 u t)=gramSlot l a.1 a.2 u t.rev :=
    hv.trans (congrArg (gramSlot l a.1 a.2 u) hv')
  have hclosed : ∀z : Slot l,slotCircle l z=endpointGramCircle l a u →
      slotCircle l (P.val z)=endpointGramCircle l a u := by
    intro z hz
    obtain ⟨v,rfl⟩ := endpointGramCircle_slots_cover a u z hz
    rcases endpoint_two_eq_or_rev v t with rfl|rfl
    · rw [hf,slotCircle_gramSlot]
      rfl
    · have hh := congrArg P.val hf
      rw [P.property.1] at hh
      rw [←hh,slotCircle_gramSlot]
      rfl
  let R := sectorCircleSetoid P S
  have hrel := endpointGramCircle_closed_kernel P S a u hclosed
  have hsub : quotientPhysicalSupport R (Quotient.mk R (endpointGramCircle l a u)) ⊆
      {endpointGramCircle l a u} := by
    intro c hc
    apply Finset.mem_singleton.mpr
    have hh := hrel (Quotient.exact (Finset.mem_filter.mp hc).2)
    exact (Iff.of_eq hh).mpr rfl
  have hb := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hb
  change (quotientPhysicalSupport R (Quotient.mk R (endpointGramCircle l a u))).card=2 at hC
  omega

/-- On a genuine two-circle class, one original Gram mate determines the
other original side. No numerical independence or source injection occurs. -/
theorem endpointGramCircle_normal_complement (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (a b : EndpointGramEdge l) (u v t z : Fin 2)
    (hcir : endpointGramCircle l a u ≠ endpointGramCircle l b v)
    (hC : (quotientPhysicalSupport (sectorCircleSetoid P S)
      (Quotient.mk _ (endpointGramCircle l a u))).card=2)
    (hm : P.val (gramSlot l a.1 a.2 u t)=gramSlot l b.1 b.2 v z) :
    P.val (gramSlot l a.1 a.2 u t.rev)=gramSlot l b.1 b.2 v z.rev := by
  let R := sectorCircleSetoid P S
  have hmate (w : Slot l) : Quotient.mk R (slotCircle l (P.val w))=
      Quotient.mk R (slotCircle l w) :=
    Quotient.sound ((le_sup_left : circleSetoid P ≤ R) (circleSetoid_mate P w))
  have hq : Quotient.mk R (endpointGramCircle l b v)=Quotient.mk R (endpointGramCircle l a u) := by
    have hh := hmate (gramSlot l a.1 a.2 u t)
    rw [hm,slotCircle_gramSlot,slotCircle_gramSlot] at hh
    exact hh
  have hsub : ({endpointGramCircle l a u,endpointGramCircle l b v} : Finset (Circle l)) ⊆
      quotientPhysicalSupport R (Quotient.mk R (endpointGramCircle l a u)) := by
    intro c hc
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hc) with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩
  have heq : ({endpointGramCircle l a u,endpointGramCircle l b v} : Finset (Circle l)) =
      quotientPhysicalSupport R (Quotient.mk R (endpointGramCircle l a u)) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hcir,hC])
  have hmem : slotCircle l (P.val (gramSlot l a.1 a.2 u t.rev)) ∈
      quotientPhysicalSupport R (Quotient.mk R (endpointGramCircle l a u)) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact (hmate _).trans (congrArg (Quotient.mk R) (slotCircle_gramSlot l a.1 a.2 u t.rev))
  rw [←heq] at hmem
  have hnot := endpointGramCircle_normal_mate_ne P S a u t.rev hC
  have htarget : slotCircle l (P.val (gramSlot l a.1 a.2 u t.rev))=endpointGramCircle l b v := by
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hmem) with h|h
    · exact False.elim (hnot h)
    · exact h
  obtain ⟨q,hq⟩ := endpointGramCircle_slots_cover b v _ htarget
  have hne : q≠z := by
    intro he
    subst q
    have hh := P.val.injective (hq.trans hm.symm)
    have hh' : (endpointGramCircle l a u,t.rev)=(endpointGramCircle l a u,t) :=
      (circleSlotEquiv l).injective hh
    have ht : t.rev=t := congrArg Prod.snd hh'
    fin_cases t <;> norm_num at ht
  have hqz : q=z.rev := by
    rcases endpoint_two_eq_or_rev q z with h|h
    · exact False.elim (hne h)
    · exact h
  exact hq.trans (congrArg (gramSlot l b.1 b.2 v) hqz)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `normal_endpoint_mates` -/

section

/-! Actual original H2 slots outside large PT can only mate another H2
factor. A Gram target would make its two proper numerical ports equal. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite MatchingEdges MatchingFiber
variable {j d m : ℕ} {l : Fin j→ℕ}

theorem endpointLargePairSlots_mate_iff (P : SchurEndpointRawPairing l) (z : Slot l) :
    P.val z ∈ largePairSlots (rawSlotMatching l P) (angularMatching l) ↔
      z ∈ largePairSlots (rawSlotMatching l P) (angularMatching l) := by
  have hq : Quotient.mk (pairSetoid (rawSlotMatching l P) (angularMatching l)) (P.val z)=
      Quotient.mk _ z := Quotient.sound
        ((le_sup_left : matchingSetoid (rawSlotMatching l P) ≤
          pairSetoid (rawSlotMatching l P) (angularMatching l)) (Or.inr rfl))
  simp only [largePairSlots,Finset.mem_filter,Finset.mem_univ,true_and,hq]

theorem endpointLargePairSlots_angular_iff (P : SchurEndpointRawPairing l) (z : Slot l) :
    (angularMatching l).val z ∈ largePairSlots (rawSlotMatching l P) (angularMatching l) ↔
      z ∈ largePairSlots (rawSlotMatching l P) (angularMatching l) := by
  have hq : Quotient.mk (pairSetoid (rawSlotMatching l P) (angularMatching l))
      ((angularMatching l).val z)=Quotient.mk _ z := Quotient.sound
        ((le_sup_right : matchingSetoid (angularMatching l) ≤
          pairSetoid (rawSlotMatching l P) (angularMatching l)) (Or.inr rfl))
  simp only [largePairSlots,Finset.mem_filter,Finset.mem_univ,true_and,hq]

theorem endpointLargePairSlots_endpoint_rev_iff (P : SchurEndpointRawPairing l)
    (f : SchurCyclicRoot j) (v : Fin 2) :
    endpointSlot l f.1 f.2 v.rev ∈ largePairSlots (rawSlotMatching l P) (angularMatching l) ↔
      endpointSlot l f.1 f.2 v ∈ largePairSlots (rawSlotMatching l P) (angularMatching l) := by
  simpa only [angularMatching_endpointSlot] using
    endpointLargePairSlots_angular_iff P (endpointSlot l f.1 f.2 v)

theorem endpointOffLarge_mate_endpoint (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (f : SchurCyclicRoot j) (v : Fin 2)
    (hoff : endpointSlot l f.1 f.2 v ∉ largePairSlots (rawSlotMatching l P) (angularMatching l)) :
    ∃g : SchurCyclicRoot j,∃w : Fin 2,
      P.val (endpointSlot l f.1 f.2 v)=endpointSlot l g.1 g.2 w := by
  have hcomm := pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching l P) (angularMatching l)
    (raw_ne_angular l X.samples X.gram X.root P X.preserving X.gram_distinct)
    (endpointSlot l f.1 f.2 v) hoff
  change P.val ((angularMatching l).val (endpointSlot l f.1 f.2 v))=
    (angularMatching l).val (P.val (endpointSlot l f.1 f.2 v)) at hcomm
  obtain ⟨⟨a,t⟩,ha⟩ := (circleSlotEquiv l).surjective
    (P.val (endpointSlot l f.1 f.2 v))
  cases a with
  | inr g => exact ⟨g,t,ha.symm⟩
  | inl a =>
    rcases a with ⟨b,e,u⟩
    have hm : P.val (endpointSlot l f.1 f.2 v)=gramSlot l b e u t := ha.symm
    have hh : P.val (endpointSlot l f.1 f.2 v.rev)=gramSlot l b e u.rev t := by
      simpa only [hm,angularMatching_endpointSlot,angularMatching_gramSlot] using hcomm
    have h0 := congrArg Prod.snd (X.preserving (endpointSlot l f.1 f.2 v))
    have h1 := congrArg Prod.snd (X.preserving (endpointSlot l f.1 f.2 v.rev))
    change (schurEndpointCoordinate X.samples X.gram X.root
      (P.val (endpointSlot l f.1 f.2 v)).1).2=
        (schurEndpointCoordinate X.samples X.gram X.root (endpointSlot l f.1 f.2 v).1).2 at h0
    change (schurEndpointCoordinate X.samples X.gram X.root
      (P.val (endpointSlot l f.1 f.2 v.rev)).1).2=
        (schurEndpointCoordinate X.samples X.gram X.root (endpointSlot l f.1 f.2 v.rev).1).2 at h1
    rw [hm,gramSlot_coordinate,endpointSlot_coordinate] at h0
    rw [hh,gramSlot_coordinate,endpointSlot_coordinate] at h1
    change ![(X.gram b e).1,(X.gram b e).2] u=X.root f at h0
    change ![(X.gram b e).1,(X.gram b e).2] u.rev=X.root f at h1
    have he := h0.trans h1.symm
    fin_cases u
    · exact False.elim (X.gram_distinct b e he)
    · exact False.elim (X.gram_distinct b e he.symm)

theorem endpointOffLarge_mate_complement (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (f g : SchurCyclicRoot j) (v w : Fin 2)
    (hoff : endpointSlot l f.1 f.2 v ∉ largePairSlots (rawSlotMatching l P) (angularMatching l))
    (hm : P.val (endpointSlot l f.1 f.2 v)=endpointSlot l g.1 g.2 w) :
    P.val (endpointSlot l f.1 f.2 v.rev)=endpointSlot l g.1 g.2 w.rev := by
  have hcomm := pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching l P) (angularMatching l)
    (raw_ne_angular l X.samples X.gram X.root P X.preserving X.gram_distinct)
    (endpointSlot l f.1 f.2 v) hoff
  change P.val ((angularMatching l).val (endpointSlot l f.1 f.2 v))=
    (angularMatching l).val (P.val (endpointSlot l f.1 f.2 v)) at hcomm
  simpa only [hm,angularMatching_endpointSlot] using hcomm

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `normal_factor_matching` -/

section

/-! Normal H2 original factor colors carry a genuine matching, rather
than independent arbitrary mate addresses. Broken original factors select
one of their own large PT slots. Both endpoint ordinals are recovered. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite MatchingEdges
variable {j d m : ℕ} {l : Fin j→ℕ}

noncomputable def endpointBrokenFactors (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    Finset (SchurCyclicRoot j) := Finset.univ.filter (fun f =>
      endpointSlot l f.1 f.2 0 ∈ largePairSlots (rawSlotMatching l P) (angularMatching l))

abbrev endpointNormalFactor (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :=
  {f : SchurCyclicRoot j // f∉endpointBrokenFactors l P}

theorem endpointNormalFactor_off_large (P : SchurEndpointRawPairing l)
    (f : endpointNormalFactor l P) :
    endpointSlot l f.val.1 f.val.2 0 ∉ largePairSlots (rawSlotMatching l P) (angularMatching l) := by
  simpa only [endpointBrokenFactors,Finset.mem_filter,Finset.mem_univ,true_and] using f.property

private theorem endpointNormalFactor_partner_exists (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) (f : endpointNormalFactor l P) :
    ∃g : endpointNormalFactor l P,∃w : Fin 2,
      P.val (endpointSlot l f.val.1 f.val.2 0)=endpointSlot l g.val.1 g.val.2 w := by
  obtain ⟨g,w,hm⟩ := endpointOffLarge_mate_endpoint P S X f.val 0 (endpointNormalFactor_off_large P f)
  have hw : endpointSlot l g.1 g.2 w ∉ largePairSlots (rawSlotMatching l P) (angularMatching l) := by
    rw [←hm,endpointLargePairSlots_mate_iff]
    exact endpointNormalFactor_off_large P f
  have h0 : endpointSlot l g.1 g.2 0 ∉ largePairSlots (rawSlotMatching l P) (angularMatching l) := by
    fin_cases w
    · exact hw
    · have hh := endpointLargePairSlots_endpoint_rev_iff P g (1 : Fin 2)
      simpa only [show (1 : Fin 2).rev=0 by decide] using mt hh.mp hw
  have hg : g∉endpointBrokenFactors l P := by
    simpa only [endpointBrokenFactors,Finset.mem_filter,Finset.mem_univ,true_and] using h0
  exact ⟨⟨g,hg⟩,w,hm⟩

noncomputable def endpointNormalMate (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) :
    endpointNormalFactor l P→ endpointNormalFactor l P :=
  fun f => Classical.choose (endpointNormalFactor_partner_exists P S X f)

noncomputable def endpointNormalTwist (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m)
    (f : endpointNormalFactor l P) : Fin 2 :=
  Classical.choose (Classical.choose_spec (endpointNormalFactor_partner_exists P S X f))

theorem endpointNormalMate_spec (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) (f : endpointNormalFactor l P) :
    P.val (endpointSlot l f.val.1 f.val.2 0)=
      endpointSlot l (endpointNormalMate P S X f).val.1 (endpointNormalMate P S X f).val.2
        (endpointNormalTwist P S X f) :=
  Classical.choose_spec (Classical.choose_spec (endpointNormalFactor_partner_exists P S X f))

theorem endpointNormalMate_complement (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) (f : endpointNormalFactor l P) :
    P.val (endpointSlot l f.val.1 f.val.2 1)=
      endpointSlot l (endpointNormalMate P S X f).val.1 (endpointNormalMate P S X f).val.2
        (endpointNormalTwist P S X f).rev := by
  exact endpointOffLarge_mate_complement P S X f.val (endpointNormalMate P S X f).val 0
    (endpointNormalTwist P S X f) (endpointNormalFactor_off_large P f) (endpointNormalMate_spec P S X f)

theorem endpointNormalMate_involutive (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) :
    Function.Involutive (endpointNormalMate P S X) := by
  intro f
  let g := endpointNormalMate P S X f
  have h0 := endpointNormalMate_spec P S X f
  have h1 := endpointNormalMate_complement P S X f
  have hg := endpointNormalMate_spec P S X g
  have hf : (P.val (endpointSlot l g.val.1 g.val.2 0)).1=Sum.inr f.val := by
    cases hv : endpointNormalTwist P S X f using Fin.cases with
    | zero =>
      rw [hv] at h0
      have hh := congrArg P.val h0
      rw [P.property.1] at hh
      exact congrArg Sigma.fst hh.symm
    | succ v =>
      have he : v=0 := Subsingleton.elim _ _
      subst v
      rw [hv] at h1
      change P.val (endpointSlot l f.val.1 f.val.2 1)=endpointSlot l g.val.1 g.val.2 0 at h1
      have hh := congrArg P.val h1
      rw [P.property.1] at hh
      exact congrArg Sigma.fst hh.symm
  apply Subtype.ext
  have hh := congrArg Sigma.fst hg
  change (P.val (endpointSlot l g.val.1 g.val.2 0)).1=
    Sum.inr (endpointNormalMate P S X g).val at hh
  exact Sum.inr.inj (hh.symm.trans hf)

theorem endpointNormalMate_ne (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) (f : endpointNormalFactor l P) :
    endpointNormalMate P S X f≠f := by
  intro he
  have hm := endpointNormalMate_spec P S X f
  rw [he] at hm
  have hh := congrArg (fun z : Slot l => z.1) hm
  exact P.property.2 (endpointSlot l f.val.1 f.val.2 0) hh

noncomputable def endpointNormalPairing (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) :
    Wick.Pairing (id : endpointNormalFactor l P→ endpointNormalFactor l P) :=
  ⟨(endpointNormalMate_involutive P S X).toPerm (endpointNormalMate P S X),
    endpointNormalMate_involutive P S X,endpointNormalMate_ne P S X⟩

theorem endpointBrokenFactors_card_le_largePairSlots (P : SchurEndpointRawPairing l) :
    (endpointBrokenFactors l P).card ≤
      (largePairSlots (rawSlotMatching l P) (angularMatching l)).card := by
  let enc : {f // f∈endpointBrokenFactors l P}→
      {z // z∈largePairSlots (rawSlotMatching l P) (angularMatching l)} :=
    fun f => ⟨endpointSlot l f.val.1 f.val.2 0,(Finset.mem_filter.mp f.property).2⟩
  have hi : Function.Injective enc := by
    intro f g h
    apply Subtype.ext
    have hh := congrArg (fun z => z.val.1) h
    change (Sum.inr f.val : SchurEndpointFactor l)=Sum.inr g.val at hh
    exact Sum.inr.inj hh
  have hc := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hc

theorem endpointBrokenFactors_card_le_twenty_slack (P : SchurEndpointRawPairing l)
    (S : Finset (Fin j)) (X : NumericSectorLabels P S d m) :
    ((endpointBrokenFactors l P).card : ℤ)≤20*endpointPairSlack l P := by
  have h := endpointBrokenFactors_card_le_largePairSlots P
  have hl := endpointLargePairSlots_card_le_twenty_slack l X.samples X.gram X.root
    P X.preserving X.gram_distinct
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end
