import graph.vertical.root.pair.actual.run_payload
import graph.vertical.root.pair.generated.label_equiv
import graph.vertical.root.pair.normal.source_boundary_copy

/-!
# Normal source boundary

This module collects the following parts, each in its own section:

- `run_payload`: Rooted original-run compression on the genuine generated minimum
- `normal_source_boundary`: True generated normality transports literal source boundary ports
-/

/-! ## `run_payload` -/

section

/-! # Rooted original-run compression on the genuine generated minimum

Normality and the original-source cut are imposed on actual mate-generated
classes. Canonical finite labels then invoke the checked rooted run codec
without identifying unrelated numerical classes or changing any raw mate.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload OriginalEstimatesProof
variable {B : Type*} [Fintype B]

noncomputable def protectedStemBaseGeneratedRows (σ : B→ FramedShape) (r : B→ℕ)
    (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing (stemFamily σ r) k l) :
    Finset (Quotient (generatedRowSetoid (stemFamily σ r) k l P)) :=
  (Finset.univ.image (fun b => generatedSourceRowClass (stemFamily σ r) k l P b 0)) ∪
    (Finset.univ.image (fun x : Σb : B,Fin (σ b).squares =>
      generatedSourceRowClass (stemFamily σ r) k l P x.1
        (stemOriginalSourceRow (σ x.1) (r x.1) x.2).succ))

 theorem protectedStemBaseGeneratedRows_card_le (σ : B→ FramedShape) (r : B→ℕ)
    (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing (stemFamily σ r) k l) :
    (protectedStemBaseGeneratedRows σ r k l P).card≤ Fintype.card B+∑b : B,(σ b).squares := by
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · exact (Finset.card_image_le).trans_eq (Finset.card_univ)
  · have h:=Finset.card_image_le (s := (Finset.univ : Finset (Σb : B,Fin (σ b).squares)))
      (f := fun x => generatedSourceRowClass (stemFamily σ r) k l P x.1
        (stemOriginalSourceRow (σ x.1) (r x.1) x.2).succ)
    simpa only [Finset.card_univ,Fintype.card_sigma,Fintype.card_fin] using h

variable {K d m : ℕ}

 theorem exists_actual_generated_normal_run_rooted_payload
    (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (C : ∀b,Fin ((stemFamily σ r b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : Fin K→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0) (htrace : ∀b,j b=i (nextIndex b))
    (W : GlobalNumericPairing (productDegree (stemFamily σ r) k l)
      (productCoordinate (stemFamily σ r) l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : Fin K) (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (hN : 2≤ n+1)
    (hrows : ∀a : Fin (n+1),Nat.card {x : PhysicalRow (stemFamily σ r) l //
      (generatedRowSetoid (stemFamily σ r) k l W.val).r x
        (Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩)}=2)
    (hprotect : ∀a : Fin (n+1),Quotient.mk (generatedRowSetoid (stemFamily σ r) k l W.val)
      (Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩)∉
        protectedStemBaseGeneratedRows σ r k l W.val)
    (hcircles : ∀c : Fin ((stemFamily σ r b).interior+2),
      (∃a : Fin (n+1),0<(stemFamily σ r b).edge (literalStemRunRow σ r b offset n hbudget a) c)→
      Nat.card {t : PhysicalCircle (stemFamily σ r) l //
        (generatedCircleSetoid (stemFamily σ r) k l nextIndex W.val).r t
          (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)}=2) :
    ∃p : RootedReceiverLadderPayload σ r k l (n+1) hN
      (W.val.val (literalStemRunSlot σ r k l b offset n hbudget ⟨0,by omega⟩ ⟨0,by omega⟩)),
      ∀a u,W.val.val (literalStemRunSlot σ r k l b offset n hbudget a u)=rootedReceiverPayloadMate p a u := by
  let τ:=stemFamily σ r
  let Sg:=generatedFiniteSourceRows τ k l S C A D i j W hanchor
  let Cg:=generatedFiniteSourceCircles τ k l S C A D i j W nextIndex htrace
  let Ag:=generatedFiniteWalkRows τ k l W.val
  let Dg:=generatedFiniteGramCircles τ k l nextIndex W.val
  let Ig:=generatedFiniteOuterLeft τ k l nextIndex W.val
  let Jg:=generatedFiniteOuterRight τ k l nextIndex W.val
  have hr (a : Fin (n+1)) : Nat.card {x : PhysicalRow τ l //
      rowLabel τ l Sg Ag x=Sg b (literalStemRunRow σ r b offset n hbudget a).succ}=2 := by
    let E : {x : PhysicalRow τ l //
        rowLabel τ l Sg Ag x=Sg b (literalStemRunRow σ r b offset n hbudget a).succ} ≃
      {x : PhysicalRow τ l // (generatedRowSetoid τ k l W.val).r x
        (Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩)} :=
      Equiv.subtypeEquivRight (fun x => by
        change rowLabel τ l Sg Ag x=generatedFiniteRowLabel τ k l W.val
          (Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩) ↔ _
        rw [generatedFinite_rowLabel τ k l S C A D i j W hanchor]
        exact generatedFiniteRowLabel_eq_iff τ k l W.val _ _)
    exact (Nat.card_congr E).trans (hrows a)
  have hp (a : Fin (n+1)) : Sg b (literalStemRunRow σ r b offset n hbudget a).succ∉
      protectedSourceSampleLabels σ r Sg := by
    intro h
    apply hprotect a
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨c,_,hc⟩:=Finset.mem_image.mp h
      have hh : generatedSourceRowClass τ k l W.val c 0=
          Quotient.mk (generatedRowSetoid τ k l W.val)
            (Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩) :=
        (generatedQuotientFin _).injective hc
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,hh⟩)
    · obtain ⟨⟨c,v⟩,_,hc⟩:=Finset.mem_image.mp h
      have hh : generatedSourceRowClass τ k l W.val c (stemOriginalSourceRow (σ c) (r c) v).succ=
          Quotient.mk (generatedRowSetoid τ k l W.val)
            (Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩) :=
        (generatedQuotientFin _).injective hc
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨c,v⟩,Finset.mem_univ _,hh⟩)
  have hcir (c : Fin ((τ b).interior+2))
      (hc : ∃a : Fin (n+1),0<(τ b).edge (literalStemRunRow σ r b offset n hbudget a) c) :
      Nat.card {t : PhysicalCircle τ l // circleLabel τ l Cg Dg Ig Jg t=
        circleLabel τ l Cg Dg Ig Jg (sourcePhysicalCircle τ l ⟨b,c⟩)}=2 := by
    let E : {t : PhysicalCircle τ l // circleLabel τ l Cg Dg Ig Jg t=
        circleLabel τ l Cg Dg Ig Jg (sourcePhysicalCircle τ l ⟨b,c⟩)} ≃
      {t : PhysicalCircle τ l // (generatedCircleSetoid τ k l nextIndex W.val).r t
        (sourcePhysicalCircle τ l ⟨b,c⟩)} := Equiv.subtypeEquivRight (fun t => by
          rw [generatedFinite_circleLabel τ k l S C A D i j W nextIndex htrace,
            generatedFinite_circleLabel τ k l S C A D i j W nextIndex htrace]
          exact generatedFiniteCircleLabel_eq_iff τ k l nextIndex W.val _ _)
    exact (Nat.card_congr E).trans (hcircles c hc)
  exact exists_actual_normal_run_rooted_payload σ r k l Sg Cg Ag Dg Ig Jg
    (generatedFinite_anchor τ k l S C A D i j W hanchor)
    (generatedFinite_trace τ k l nextIndex W.val)
    (generatedFinitePairing τ k l S C A D i j W hanchor nextIndex htrace)
    b offset n hbudget hN hr hp hcir

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `normal_source_boundary` -/

section

/-! # True generated normality transports literal source boundary ports

Canonical finite labels are formed from the actual generated row setoid
and MATE-ONLY circle setoid, retaining the same original raw pairing. Thus
the source transport applies even when its original numerical labels have
additional cross-copy coincidences or chronological trace identifications.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 theorem generated_normal_source_boundary_root_mates_same_other_copy
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0) (b : B) (hshape : ProperHorizontalShape (τ b))
    (hR : ∀q : Fin (τ b).squares,
      (quotientPhysicalSupport (generatedRowSetoid τ k l W.val) (Quotient.mk _ (Sum.inl ⟨b,q⟩))).card=2)
    (hC : ∀c : Fin ((τ b).interior+2),
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) (Quotient.mk _ (sourcePhysicalCircle τ l ⟨b,c⟩))).card=2) :
    ∃g : B,g≠b ∧
      (∀(q : Fin (τ b).squares)(u : SourceRowSlots (τ b) q),(W.val.val (sourceSlot τ k l b q u)).1.1=g) ∧
      ∀v : Fin 2,(W.val.val (NormalMarkedGram.boundaryRootSlot τ k l b v)).1.1=g := by
  let S':=generatedFiniteSourceRows τ k l S C A D i j W hanchor
  let C':=pretraceFiniteSourceCircles τ k l S C A D i j W
  let A':=generatedFiniteWalkRows τ k l W.val
  let D':=pretraceFiniteGramCircles τ k l W.val
  let i':=pretraceFiniteOuterLeft τ k l W.val
  let j':=pretraceFiniteOuterRight τ k l W.val
  let V:=pretraceFinitePairing τ k l S C A D i j W hanchor
  have ha : ∀a,A' a (Fin.last (l a))=S' a 0:=generatedFinite_anchor τ k l S C A D i j W hanchor
  have hr (q : Fin (τ b).squares) : Nat.card {r : PhysicalRow τ l //
      rowLabel τ l S' A' r=rowLabel τ l S' A' (Sum.inl ⟨b,q⟩)}=2:=
    (pretraceFinite_row_fiber_card τ k l S C A D i j W hanchor (Sum.inl ⟨b,q⟩)).trans (hR q)
  have hc (c : Fin ((τ b).interior+2)) : Nat.card {r : PhysicalCircle τ l //
      circleLabel τ l C' D' i' j' r=circleLabel τ l C' D' i' j' (sourcePhysicalCircle τ l ⟨b,c⟩)}=2:=
    (pretraceFinite_circle_fiber_card τ k l S C A D i j W (sourcePhysicalCircle τ l ⟨b,c⟩)).trans (hC c)
  exact normal_source_boundary_root_mates_same_other_copy τ k l S' C' A' D' i' j' V ha b hshape hr hc

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
