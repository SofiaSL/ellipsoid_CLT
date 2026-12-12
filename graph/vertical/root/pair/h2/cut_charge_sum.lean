import graph.vertical.root.pair.normal.h2_receiver_charge

/-! # Actual row-cut H₂ anomalies fit the exact global circle continuation

A class is charged only when a genuine generated row cut crosses it.
The true physical fibers partition the charged H₂ circles, so their total
cardinality is bounded by the original continuation sum with coefficient
one. Each copy's active marked H₂ circle is a literal injective address;
uncut ghost copies are retained explicitly for the remaining normal ledger.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

noncomputable local instance rootPairCutSumQuotientFintype {X : Type*} [Finite X]
    (r : Setoid X) : Fintype (Quotient r):=Fintype.ofFinite _

omit [Fintype B] in
noncomputable def chargedH2PhysicalCircles (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) : Finset (PhysicalCircle τ l) :=
  Finset.univ.filter (fun c=>IsH2PhysicalCircle τ l k c ∧
    ∃R : Quotient (generatedRowSetoid τ k l P),
      (circleRowCutBoundary τ l k P R (Quotient.mk (pretraceCircleSetoid τ k l P) c)).Nonempty)

 theorem chargedH2PhysicalCircles_card_le_continuation
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    (chargedH2PhysicalCircles τ l k P).card≤ pretraceCircleContinuationCost τ k l P := by
  let A:=chargedH2PhysicalCircles τ l k P
  let r:=pretraceCircleSetoid τ k l P
  have hpoint (C : Quotient r) :
      (A.filter (fun c=>Quotient.mk r c=C)).card≤(quotientPhysicalSupport r C).card-2 := by
    by_cases hx : ∃R : Quotient (generatedRowSetoid τ k l P),(circleRowCutBoundary τ l k P R C).Nonempty
    · obtain ⟨R,hR⟩:=hx
      have hsub : A.filter (fun c=>Quotient.mk r c=C)⊆h2PhysicalCirclesInClass τ l k P C := by
        intro c hc
        obtain ⟨ha,hc⟩:=Finset.mem_filter.mp hc
        have hh:=(Finset.mem_filter.mp ha).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,hh⟩
      exact (Finset.card_le_card hsub).trans
        (h2PhysicalCirclesInClass_card_le_continuation_of_rowCut τ l k hshape P R C hR)
    · have he : A.filter (fun c=>Quotient.mk r c=C)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        obtain ⟨ha,hc⟩:=Finset.mem_filter.mp hc
        obtain ⟨R,hR⟩:=(Finset.mem_filter.mp ha).2.2
        apply hx
        refine ⟨R,?_⟩
        change (circleRowCutBoundary τ l k P R (Quotient.mk r c)).Nonempty at hR
        rw [hc] at hR
        exact hR
      rw [he,Finset.card_empty]
      exact Nat.zero_le _
  have hs:=Finset.sum_card_fiberwise_eq_card_filter A (Finset.univ : Finset (Quotient r)) (Quotient.mk r)
  simp only [Finset.mem_univ,Finset.filter_true] at hs
  change A.card≤∑C : Quotient r,((quotientPhysicalSupport r C).card-2)
  calc
    A.card=∑C : Quotient r,(A.filter (fun c=>Quotient.mk r c=C)).card:=hs.symm
    _≤_:=Finset.sum_le_sum (fun C _=>hpoint C)

 def activeMarkedPort (k : B→ Fin 3) (b : B) : Fin 2 := if k b=2 then 1 else 0

 def activeMarkedPhysicalCircle (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (b : B) : PhysicalCircle τ l := NormalMarkedGram.markCircle τ l b (activeMarkedPort k b)

 omit [Fintype B] in
 theorem activeMarkedPhysicalCircle_injective (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) :
    Function.Injective (activeMarkedPhysicalCircle τ l k) := by
  intro b c h
  exact congrArg (physicalCircleCopy τ l) h

 omit [Fintype B] in
 theorem activeMarkedPhysicalCircle_isH2 (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (b : B) : IsH2PhysicalCircle τ l k (activeMarkedPhysicalCircle τ l k b) := by
  have hcircle (u : Fin 2) : factorCircle τ l (NormalMarkedGram.markFactor τ l b u)=
      NormalMarkedGram.markCircle τ l b u := by fin_cases u <;> rfl
  by_cases hk:k b=2
  · refine ⟨NormalMarkedGram.markFactor τ l b 1,?_,?_⟩
    · change VerticalRootPairWick.extraDegree (k b) (3 : Fin 6)=2
      simp [VerticalRootPairWick.extraDegree,hk]
    · rw [hcircle]
      simp only [activeMarkedPhysicalCircle,activeMarkedPort,ite_eq_left hk]
  · refine ⟨NormalMarkedGram.markFactor τ l b 0,?_,?_⟩
    · change VerticalRootPairWick.extraDegree (k b) (2 : Fin 6)=2
      simp [VerticalRootPairWick.extraDegree,hk]
    · rw [hcircle]
      simp only [activeMarkedPhysicalCircle,activeMarkedPort,ite_eq_right hk]

noncomputable def chargedMarkedCopies (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) : Finset B :=
  Finset.univ.filter (fun b=>activeMarkedPhysicalCircle τ l k b∈chargedH2PhysicalCircles τ l k P)

 theorem chargedMarkedCopies_card_le_continuation
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    (chargedMarkedCopies τ l k P).card≤ pretraceCircleContinuationCost τ k l P := by
  have hsub : (chargedMarkedCopies τ l k P).image (activeMarkedPhysicalCircle τ l k)⊆
      chargedH2PhysicalCircles τ l k P := by
    intro c hc
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hb).2
  calc
    (chargedMarkedCopies τ l k P).card=
        ((chargedMarkedCopies τ l k P).image (activeMarkedPhysicalCircle τ l k)).card:=
      (Finset.card_image_of_injective _ (activeMarkedPhysicalCircle_injective τ l k)).symm
    _≤(chargedH2PhysicalCircles τ l k P).card:=Finset.card_le_card hsub
    _≤_:=chargedH2PhysicalCircles_card_le_continuation τ l k hshape P

noncomputable def uncutGhostCopies (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) : Finset B :=
  Finset.univ.filter (fun b=>k b≠0 ∧activeMarkedPhysicalCircle τ l k b∉chargedH2PhysicalCircles τ l k P)

 theorem ghostCopies_card_le_continuation_add_uncut
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    (Finset.univ.filter (fun b : B=>k b≠0)).card≤
      pretraceCircleContinuationCost τ k l P+(uncutGhostCopies τ l k P).card := by
  have hsub : Finset.univ.filter (fun b : B=>k b≠0)⊆
      chargedMarkedCopies τ l k P∪uncutGhostCopies τ l k P := by
    intro b hb
    have hk:=(Finset.mem_filter.mp hb).2
    by_cases h:activeMarkedPhysicalCircle τ l k b∈chargedH2PhysicalCircles τ l k P
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,h⟩)
  have h1:=Finset.card_le_card hsub
  have h2:=Finset.card_union_le (chargedMarkedCopies τ l k P) (uncutGhostCopies τ l k P)
  have h3:=chargedMarkedCopies_card_le_continuation τ l k hshape P
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick
