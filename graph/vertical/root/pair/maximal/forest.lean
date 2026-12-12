import graph.vertical.root.pair.linear.interval_maximal
import graph.vertical.root.pair.deleted.gap
import graph.vertical.root.pair.chronological

/-!
# Forest

This module collects the following parts, each in its own section:

- `forest_slots`: Exact original-slot partition of the genuine maximal leading forest. The independent summands here are actual maximal components, not an ear history. The full compressed-word family equivalence is sti
- `forest_edges`: Canonical retained chronological edges of the maximal actual forest. The increasing embedding is computed from the complement of its original edge union. No erasure order or interval-address field is 
- `forest_gaps`: The computed nonempty chronological gaps are exactly the actual maximal leading components. Their addresses are derived from the increasing retained edge embedding; no interval address is stored indep
- `forest_boundary_join`: The two actual original sample positions bounding every computed maximal forest gap are joined by the original mate-generated kernel. Empty gaps have equal endpoints. The joins give literal numeric ro
- `forest_raw_split`: Exact same-original-color raw matching split at the maximal forest. The complement is a genuine proper matching on the retained ORIGINAL slots. Each removed summand is its actual leading local Gram ma
- `forest_retained_range`: The increasing residual chronology enumerates exactly the retained ORIGINAL slots, fixing every original source factor and its Hermite ordinal. Mate closure follows from the genuine maximal forest par
- `forest_residual_raw`: The genuine proper shorter original source/Gram raw word obtained by simultaneously removing all maximal leading intervals. The decoder is constructed by restriction to the computed increasing retaine
- `forest_compressed_split`: Exact original raw rebuild using the computed compressed residual word and the actual maximal leading decorations. The source factors retain all original colors and ordinals. Independent numeric fiber
-/

/-! ## `forest_slots` -/

section

/-! Exact original-slot partition of the genuine maximal leading forest.
The independent summands here are actual maximal components, not an ear
history. The full compressed-word family equivalence is still separate. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

abbrev MaximalSite := {I : LinearSite l // MaximalLeading τ k next P X I}

def Removed (z : GlobalSlots (productDegree τ k l)) : Prop :=
  ∃ I : MaximalSite τ k next P X,On τ k I.val z

abbrev RemovedSlots := {z : GlobalSlots (productDegree τ k l) // Removed τ k next P X z}

private def gramRank (f : ProductFactor τ l) : ℕ :=
  match f with | ⟨_,Sum.inl _⟩ => 0 | ⟨_,Sum.inr x⟩ => x.1.val

 omit [Fintype B] in
 theorem maximalSlot_owner_eq (I J : MaximalSite τ k next P X)
    (w : GramWickSlot I.val.length) (v : GramWickSlot J.val.length)
    (h : slot τ k I.val w=slot τ k J.val v) : I=J := by
  apply Subtype.ext
  by_contra hne
  have hc : I.val.1=J.val.1 := congrArg (fun z : GlobalSlots (productDegree τ k l) => z.1.1) h
  have hv := congrArg (fun z : GlobalSlots (productDegree τ k l) => gramRank τ z.1) h
  change I.val.start+w.1.1.val=J.val.start+v.1.1.val at hv
  have hI := start_add_length I.val
  have hJ := start_add_length J.val
  have hw := w.1.1.isLt
  have hv' := v.1.1.isLt
  have hs := maximal_leading_separated τ k next P X I.val J.val I.property J.property hc hne
  rcases hs with hs|hs <;> omega

noncomputable def removedSlotMap : (Σ I : MaximalSite τ k next P X,GramWickSlot I.val.length) →
    RemovedSlots τ k next P X := fun z => ⟨slot τ k z.1.val z.2,z.1,⟨z.2,rfl⟩⟩

 omit [Fintype B] in
 theorem removedSlotMap_injective : Function.Injective (removedSlotMap τ k next P X) := by
  rintro ⟨I,w⟩ ⟨J,v⟩ h
  have he : slot τ k I.val w=slot τ k J.val v := congrArg Subtype.val h
  have hI := maximalSlot_owner_eq τ k next P X I J w v he
  subst J
  have hw : w=v := slot_injective τ k I.val he
  subst v
  rfl

 omit [Fintype B] in
 theorem removedSlotMap_surjective : Function.Surjective (removedSlotMap τ k next P X) := by
  rintro ⟨z,I,w,hw⟩
  refine ⟨⟨I,w⟩,?_⟩
  exact Subtype.ext hw

noncomputable def removedSlotEquiv : (Σ I : MaximalSite τ k next P X,GramWickSlot I.val.length) ≃
    RemovedSlots τ k next P X := Equiv.ofBijective (removedSlotMap τ k next P X)
      ⟨removedSlotMap_injective τ k next P X,removedSlotMap_surjective τ k next P X⟩

 omit [Fintype B] in
 theorem removed_mate (z : GlobalSlots (productDegree τ k l))
    (h : Removed τ k next P X z) : Removed τ k next P X (P.val z) := by
  obtain ⟨I,hw⟩ := h
  obtain ⟨hc,_⟩ := I.property.1
  exact ⟨I,Closed.on τ k I.val P hc hw⟩

 omit [Fintype B] in
 theorem removed_mate_iff (z : GlobalSlots (productDegree τ k l)) :
    Removed τ k next P X (P.val z) ↔ Removed τ k next P X z := by
  constructor
  · intro h
    have hh := removed_mate τ k next P X (P.val z) h
    rwa [P.property.1] at hh
  · exact removed_mate τ k next P X z
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_edges` -/

section

/-! Canonical retained chronological edges of the maximal actual forest.
The increasing embedding is computed from the complement of its original
edge union. No erasure order or interval-address field is stored. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

private def edgeRank (f : ProductFactor τ l) : ℕ :=
  match f with | ⟨_,Sum.inl _⟩ => 0 | ⟨_,Sum.inr x⟩ => x.1.val

 omit [Fintype B] in
 theorem on_literal_iff (I : LinearSite l) (b : B) (e : Fin (l b)) (u : Fin 4) :
    On τ k I (literalGramSlot τ k l b e u) ↔ I.1=b ∧ I.start ≤ e.val ∧ e.val < I.stop := by
  constructor
  · rintro ⟨w,hw⟩
    have hc : I.1=b := congrArg (fun z : GlobalSlots (productDegree τ k l) => z.1.1) hw
    have he := congrArg (fun z : GlobalSlots (productDegree τ k l) => edgeRank τ z.1) hw
    change I.start+w.1.1.val=e.val at he
    have hlen := start_add_length I
    have hwlt := w.1.1.isLt
    exact ⟨hc,by omega,by omega⟩
  · rintro ⟨hc,hs,ht⟩
    subst b
    exact (on_iff τ k I _).mpr ⟨e,u,rfl,hs,ht⟩

 omit [Fintype B] in
 theorem removed_literal_iff (b : B) (e : Fin (l b)) (u : Fin 4) :
    Removed τ k next P X (literalGramSlot τ k l b e u) ↔
      ∃ I : MaximalSite τ k next P X,I.val.1=b ∧ I.val.start ≤ e.val ∧ e.val < I.val.stop := by
  constructor
  · rintro ⟨I,hI⟩
    exact ⟨I,(on_literal_iff τ k I.val b e u).mp hI⟩
  · rintro ⟨I,hI⟩
    exact ⟨I,(on_literal_iff τ k I.val b e u).mpr hI⟩

 omit [Fintype B] in
 theorem removed_literal_port_iff (b : B) (e : Fin (l b)) (u v : Fin 4) :
    Removed τ k next P X (literalGramSlot τ k l b e u) ↔
      Removed τ k next P X (literalGramSlot τ k l b e v) := by
  rw [removed_literal_iff,removed_literal_iff]

noncomputable def forestRemovedEdges (b : B) : Finset (Fin (l b)) :=
  Finset.univ.filter (fun e => Removed τ k next P X (literalGramSlot τ k l b e 0))

noncomputable def forestRetainedEdges (b : B) : Finset (Fin (l b)) :=
  Finset.univ\forestRemovedEdges τ k next P X b

noncomputable def forestResidualLength (b : B) : ℕ := (forestRetainedEdges τ k next P X b).card

noncomputable def forestRetainedEmbedding (b : B) :
    Fin (forestResidualLength τ k next P X b) ↪o Fin (l b) :=
  (forestRetainedEdges τ k next P X b).orderEmbOfFin rfl

 omit [Fintype B] in
 theorem forestRetainedEmbedding_mem (b : B) (e : Fin (forestResidualLength τ k next P X b)) :
    forestRetainedEmbedding τ k next P X b e ∈ forestRetainedEdges τ k next P X b :=
  (forestRetainedEdges τ k next P X b).orderEmbOfFin_mem rfl e

 omit [Fintype B] in
 theorem forestRetainedEmbedding_range (b : B) : Set.range (forestRetainedEmbedding τ k next P X b)=
    (forestRetainedEdges τ k next P X b : Set (Fin (l b))) :=
  (forestRetainedEdges τ k next P X b).range_orderEmbOfFin rfl

 omit [Fintype B] in
 theorem forestRetainedEmbedding_range_iff (b : B) (e : Fin (l b)) :
    e ∈ Set.range (forestRetainedEmbedding τ k next P X b) ↔
      ¬Removed τ k next P X (literalGramSlot τ k l b e 0) := by
  rw [forestRetainedEmbedding_range]
  simp only [Finset.mem_coe,forestRetainedEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,
    forestRemovedEdges,Finset.mem_filter,true_and]

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_gaps` -/

section

/-! The computed nonempty chronological gaps are exactly the actual maximal
leading components. Their addresses are derived from the increasing
retained edge embedding; no interval address is stored independently. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

 omit [Fintype B] in
 theorem maximal_stop_not_removed (I : MaximalSite τ k next P X) (b : B)
    (hc : I.val.1=b) (hs : I.val.stop < l b) :
    ¬Removed τ k next P X (literalGramSlot τ k l b ⟨I.val.stop,hs⟩ 0) := by
  intro h
  obtain ⟨J,hJc,hJs,hJt⟩ := (removed_literal_iff τ k next P X b ⟨I.val.stop,hs⟩ 0).mp h
  change J.val.start ≤ I.val.stop at hJs
  change I.val.stop < J.val.stop at hJt
  have hne : I.val≠J.val := by
    intro he
    rw [←he] at hJt
    exact (Nat.lt_irrefl _ hJt)
  have hc' : I.val.1=J.val.1 := hc.trans hJc.symm
  have hsep := maximal_leading_separated τ k next P X I.val J.val I.property J.property hc' hne
  have hpos := I.val.2.property
  change I.val.start < I.val.stop at hpos
  rcases hsep with hsep|hsep <;> omega

 omit [Fintype B] in
 theorem maximal_edges_same_gap (I : MaximalSite τ k next P X) (b : B) (hc : I.val.1=b)
    (e f : Fin (l b)) (he : I.val.start ≤ e.val) (he' : e.val < I.val.stop)
    (hf : I.val.start ≤ f.val) (hf' : f.val < I.val.stop) :
    chronologicalGap (forestRetainedEmbedding τ k next P X b).toEmbedding e=
      chronologicalGap (forestRetainedEmbedding τ k next P X b).toEmbedding f := by
  apply (chronologicalGap_eq_iff _ e f).mpr
  intro a
  have hn := (forestRetainedEmbedding_range_iff τ k next P X b
    (forestRetainedEmbedding τ k next P X b a)).mp ⟨a,rfl⟩
  have houtside : ¬(I.val.start ≤ (forestRetainedEmbedding τ k next P X b a).val ∧
      (forestRetainedEmbedding τ k next P X b a).val < I.val.stop) := by
    intro h
    exact hn ((removed_literal_iff τ k next P X b _ 0).mpr ⟨I,hc,h⟩)
  change (forestRetainedEmbedding τ k next P X b a).val < e.val ↔
    (forestRetainedEmbedding τ k next P X b a).val < f.val
  omega

noncomputable def maximalGapAt (b : B) (I : MaximalSite τ k next P X) (hc : I.val.1=b) :
    Fin (forestResidualLength τ k next P X b+1) :=
  chronologicalGap (forestRetainedEmbedding τ k next P X b).toEmbedding
    ⟨I.val.start,by
      have hp := I.val.2.property
      have ht := I.val.2.val.2.isLt
      change I.val.start < I.val.stop at hp
      change I.val.stop < l I.val.1+1 at ht
      rw [hc] at ht
      omega⟩

 omit [Fintype B] in
 theorem maximalGapAt_eq_of_mem (b : B) (I : MaximalSite τ k next P X) (hc : I.val.1=b)
    (e : Fin (l b)) (he : I.val.start ≤ e.val) (he' : e.val < I.val.stop) :
    chronologicalGap (forestRetainedEmbedding τ k next P X b).toEmbedding e=
      maximalGapAt τ k next P X b I hc := by
  apply maximal_edges_same_gap τ k next P X I b hc e _ he he' (le_refl _)
  exact I.val.2.property

omit [Fintype B] in
private theorem maximalGapAt_ne_of_stop_lt (b : B)
    (I J : MaximalSite τ k next P X) (hc : I.val.1=b) (hd : J.val.1=b)
    (hs : I.val.stop < J.val.start) :
    maximalGapAt τ k next P X b I hc≠maximalGapAt τ k next P X b J hd := by
  intro hgap
  have hp := J.val.2.property
  have ht := J.val.2.val.2.isLt
  change J.val.start < J.val.stop at hp
  change J.val.stop < l J.val.1+1 at ht
  rw [hd] at ht
  have his : I.val.stop < l b := by omega
  have hret := (forestRetainedEmbedding_range_iff τ k next P X b ⟨I.val.stop,his⟩).mpr
    (maximal_stop_not_removed τ k next P X I b hc his)
  obtain ⟨a,ha⟩ := hret
  have hv : (forestRetainedEmbedding τ k next P X b a).val=I.val.stop := congrArg Fin.val ha
  have hiff := (chronologicalGap_eq_iff
    (forestRetainedEmbedding τ k next P X b).toEmbedding _ _).mp hgap a
  change (forestRetainedEmbedding τ k next P X b a).val < I.val.start ↔
    (forestRetainedEmbedding τ k next P X b a).val < J.val.start at hiff
  have hi := I.val.2.property
  change I.val.start < I.val.stop at hi
  omega

 omit [Fintype B] in
 theorem maximalGapAt_injective (b : B) (I J : MaximalSite τ k next P X)
    (hc : I.val.1=b) (hd : J.val.1=b)
    (hgap : maximalGapAt τ k next P X b I hc=maximalGapAt τ k next P X b J hd) : I=J := by
  apply Subtype.ext
  by_contra hne
  have hc' : I.val.1=J.val.1 := hc.trans hd.symm
  rcases maximal_leading_separated τ k next P X I.val J.val I.property J.property hc' hne with hs|hs
  · exact maximalGapAt_ne_of_stop_lt τ k next P X b I J hc hd hs hgap
  · exact maximalGapAt_ne_of_stop_lt τ k next P X b J I hd hc hs hgap.symm

 omit [Fintype B] in
 theorem mem_maximalGap_iff (b : B) (I : MaximalSite τ k next P X) (hc : I.val.1=b)
    (e : Fin (l b)) :
    e ∈ chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding
      (maximalGapAt τ k next P X b I hc) ↔ I.val.start ≤ e.val ∧ e.val < I.val.stop := by
  rw [mem_chronologicalGapEdges]
  constructor
  · rintro ⟨hn,hgap⟩
    have hr : Removed τ k next P X (literalGramSlot τ k l b e 0) := by
      by_contra hr
      exact hn ((forestRetainedEmbedding_range_iff τ k next P X b e).mpr hr)
    obtain ⟨J,hd,hJs,hJt⟩ := (removed_literal_iff τ k next P X b e 0).mp hr
    have hJgap := maximalGapAt_eq_of_mem τ k next P X b J hd e hJs hJt
    have hIJ := maximalGapAt_injective τ k next P X b I J hc hd (hgap.symm.trans hJgap)
    subst J
    exact ⟨hJs,hJt⟩
  · rintro ⟨hs,ht⟩
    refine ⟨?_,maximalGapAt_eq_of_mem τ k next P X b I hc e hs ht⟩
    intro he
    have hn := (forestRetainedEmbedding_range_iff τ k next P X b e).mp he
    exact hn ((removed_literal_iff τ k next P X b e 0).mpr ⟨I,hc,hs,ht⟩)

 omit [Fintype B] in
 theorem exists_unique_maximal_at_nonempty_gap (b : B)
    (j : Fin (forestResidualLength τ k next P X b+1))
    (hj : (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).Nonempty) :
    ∃! I : MaximalSite τ k next P X,∃ hc : I.val.1=b,maximalGapAt τ k next P X b I hc=j := by
  obtain ⟨e,he⟩ := hj
  obtain ⟨hn,hgap⟩ := (mem_chronologicalGapEdges _ j e).mp he
  have hr : Removed τ k next P X (literalGramSlot τ k l b e 0) := by
    by_contra hr
    exact hn ((forestRetainedEmbedding_range_iff τ k next P X b e).mpr hr)
  obtain ⟨I,hc,hs,ht⟩ := (removed_literal_iff τ k next P X b e 0).mp hr
  have hi : maximalGapAt τ k next P X b I hc=j :=
    (maximalGapAt_eq_of_mem τ k next P X b I hc e hs ht).symm.trans hgap
  refine ⟨I,⟨hc,hi⟩,?_⟩
  rintro J ⟨hd,hj⟩
  exact maximalGapAt_injective τ k next P X b J I hd hc (hj.trans hi.symm)

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_boundary_join` -/

section

/-! The two actual original sample positions bounding every computed maximal
forest gap are joined by the original mate-generated kernel. Empty gaps
have equal endpoints. The joins give literal numeric row equalities while
all original source and outer labels remain fixed. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar

private theorem positive_interval_bounds_eq {r : ℕ} (lo hi a z : Fin (r+1))
    (haz : a.val < z.val)
    (hm : ∀ e : Fin r,(lo.val ≤ e.val ∧ e.val < hi.val) ↔
      (a.val ≤ e.val ∧ e.val < z.val)) : lo.val=a.val ∧ hi.val=z.val := by
  have hz := z.isLt
  have hhi := hi.isLt
  let ea : Fin r := ⟨a.val,by omega⟩
  have ha := (hm ea).mpr ⟨le_refl _,haz⟩
  change lo.val ≤ a.val ∧ a.val < hi.val at ha
  have hlo : a.val ≤ lo.val := by
    by_contra hn
    let e : Fin r := ⟨lo.val,by omega⟩
    have he := (hm e).mp ⟨le_refl _,by change lo.val < hi.val;omega⟩
    change a.val ≤ lo.val ∧ lo.val < z.val at he
    omega
  have hup : hi.val ≤ z.val := by
    by_contra hn
    let e : Fin r := ⟨z.val,by omega⟩
    have he := (hm e).mp ⟨by change lo.val ≤ z.val;omega,by change z.val < hi.val;omega⟩
    change a.val ≤ z.val ∧ z.val < z.val at he
    omega
  let ez : Fin r := ⟨z.val-1,by omega⟩
  have hez := (hm ez).mpr ⟨by change a.val ≤ z.val-1;omega,by change z.val-1 < z.val;omega⟩
  change lo.val ≤ z.val-1 ∧ z.val-1 < hi.val at hez
  omega

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

 omit [Fintype B] in
 theorem maximal_boundary_join (I : MaximalSite τ k next P X) :
    (generatedRowSetoid τ k l P).r
      (Sum.inr ⟨I.val.1,I.val.2.val.1⟩) (Sum.inr ⟨I.val.1,I.val.2.val.2⟩) := by
  obtain ⟨h,hδ⟩ := I.property.1
  have hr := leading_boundary τ k next I.val P X h hδ
  have hstart : row τ I.val 0=Sum.inr ⟨I.val.1,I.val.2.val.1⟩ := by
    apply congrArg Sum.inr
    apply congrArg (Sigma.mk I.val.1)
    apply Fin.ext
    change I.val.start+0=I.val.start
    omega
  have hstop : row τ I.val (Fin.last I.val.length)=Sum.inr ⟨I.val.1,I.val.2.val.2⟩ := by
    apply congrArg Sum.inr
    apply congrArg (Sigma.mk I.val.1)
    apply Fin.ext
    exact start_add_length I.val
  simpa only [hstart,hstop] using hr

 omit [Fintype B] in
 theorem maximalGapAt_boundaries (b : B) (I : MaximalSite τ k next P X) (hc : I.val.1=b) :
    (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding
      (maximalGapAt τ k next P X b I hc)).val=I.val.start ∧
    (chronologicalGapRight (forestRetainedEmbedding τ k next P X b)
      (maximalGapAt τ k next P X b I hc)).val=I.val.stop := by
  have ht := I.val.2.val.2.isLt
  change I.val.stop < l I.val.1+1 at ht
  rw [hc] at ht
  let a : Fin (l b+1) := ⟨I.val.start,by have hp:=I.val.2.property;change I.val.start < I.val.stop at hp;omega⟩
  let z : Fin (l b+1) := ⟨I.val.stop,ht⟩
  apply positive_interval_bounds_eq _ _ a z I.val.2.property
  intro e
  exact ((mem_chronologicalGapEdges_iff_boundaries (forestRetainedEmbedding τ k next P X b)
    (maximalGapAt τ k next P X b I hc) e).symm.trans
      (mem_maximalGap_iff τ k next P X b I hc e))

 omit [Fintype B] in
 theorem forestGap_boundary_join (b : B) (j : Fin (forestResidualLength τ k next P X b+1)) :
    (generatedRowSetoid τ k l P).r
      (Sum.inr ⟨b,retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding j⟩)
      (Sum.inr ⟨b,chronologicalGapRight (forestRetainedEmbedding τ k next P X b) j⟩) := by
  by_cases hn : (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).Nonempty
  · obtain ⟨I,⟨hc,hj⟩,_⟩ := exists_unique_maximal_at_nonempty_gap τ k next P X b j hn
    subst b
    rw [←hj]
    have hb := maximalGapAt_boundaries τ k next P X I.val.1 I rfl
    have hl : retainedPositionMap (forestRetainedEmbedding τ k next P X I.val.1).toEmbedding
        (maximalGapAt τ k next P X I.val.1 I rfl)=I.val.2.val.1 := Fin.ext hb.1
    have hr : chronologicalGapRight (forestRetainedEmbedding τ k next P X I.val.1)
        (maximalGapAt τ k next P X I.val.1 I rfl)=I.val.2.val.2 := Fin.ext hb.2
    rw [hl,hr]
    exact maximal_boundary_join τ k next P X I
  · have hc : (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).card=0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    rw [chronologicalGapEdges_card_eq_boundaries] at hc
    have hle := chronologicalGap_boundaries_le (forestRetainedEmbedding τ k next P X b) j
    have he : retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding j=
        chronologicalGapRight (forestRetainedEmbedding τ k next P X b) j := by
      apply Fin.ext
      change (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding j).val ≤
        (chronologicalGapRight (forestRetainedEmbedding τ k next P X b) j).val at hle
      omega
    rw [he]

 omit [Fintype B] in
 theorem forestGap_numeric_boundary (b : B) (j : Fin (forestResidualLength τ k next P X b+1)) :
    X.walkRows b (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding j)=
      X.walkRows b (chronologicalGapRight (forestRetainedEmbedding τ k next P X b) j) := by
  exact generatedRowSetoid_le_numeric τ k l X.sourceRows X.sourceCircles X.walkRows X.gramCircles
    X.outerLeft X.outerRight X.pairing X.anchor (forestGap_boundary_join τ k next P X b j)

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_raw_split` -/

section

/-! Exact same-original-color raw matching split at the maximal forest.
The complement is a genuine proper matching on the retained ORIGINAL
slots. Each removed summand is its actual leading local Gram matching.
No compressed residual word or full independent family is presumed. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

abbrev RetainedSlots := {z : GlobalSlots (productDegree τ k l) // ¬Removed τ k next P X z}
abbrev LocalForestSlots := Σ I : MaximalSite τ k next P X,GramWickSlot I.val.length

noncomputable def retainedMate (z : RetainedSlots τ k next P X) : RetainedSlots τ k next P X :=
  ⟨P.val z.val,fun h => z.property ((removed_mate_iff τ k next P X z.val).mp h)⟩

 omit [Fintype B] in
 theorem retainedMate_involutive : Function.Involutive (retainedMate τ k next P X) := by
  intro z
  apply Subtype.ext
  exact P.property.1 z.val

noncomputable def retainedRaw : Wick.Pairing (fun z : RetainedSlots τ k next P X => z.val.1) := by
  let f := retainedMate τ k next P X
  have hf : Function.Involutive f := retainedMate_involutive τ k next P X
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro z h
  exact P.property.2 z.val h

noncomputable def maximalClosed (I : MaximalSite τ k next P X) : Closed τ k I.val P :=
  Classical.choose I.property.1

noncomputable def maximalLocalRaw (I : MaximalSite τ k next P X) : GramRawPairing I.val.length :=
  raw τ k I.val P (maximalClosed τ k next P X I)

 omit [Fintype B] in
 theorem maximalLocal_deficit (I : MaximalSite τ k next P X) :
    gramDimensionDeficit (pattern τ k next I.val P X (maximalClosed τ k next P X I))=0 :=
  Classical.choose_spec I.property.1

noncomputable def forestSlotEquiv : GlobalSlots (productDegree τ k l) ≃
    RetainedSlots τ k next P X ⊕ LocalForestSlots τ k next P X :=
  ((Equiv.sumCompl (Removed τ k next P X)).symm.trans (Equiv.sumComm _ _)).trans
    (Equiv.sumCongr (Equiv.refl _) (removedSlotEquiv τ k next P X).symm)

 omit [Fintype B] in
 theorem forestSlotEquiv_symm_retained (z : RetainedSlots τ k next P X) :
    (forestSlotEquiv τ k next P X).symm (Sum.inl z)=z.val := rfl

 omit [Fintype B] in
 theorem forestSlotEquiv_symm_local (I : MaximalSite τ k next P X)
    (z : GramWickSlot I.val.length) :
    (forestSlotEquiv τ k next P X).symm (Sum.inr ⟨I,z⟩)=slot τ k I.val z := rfl

noncomputable def forestMate : Equiv.Perm
    (RetainedSlots τ k next P X ⊕ LocalForestSlots τ k next P X) :=
  Equiv.sumCongr (retainedRaw τ k next P X).val
    (Equiv.sigmaCongrRight (fun I => (maximalLocalRaw τ k next P X I).val))

 omit [Fintype B] in
 theorem forestSlotEquiv_mate (z : GlobalSlots (productDegree τ k l)) :
    forestSlotEquiv τ k next P X (P.val z)=
      forestMate τ k next P X (forestSlotEquiv τ k next P X z) := by
  let E := forestSlotEquiv τ k next P X
  obtain ⟨v,rfl⟩ := E.symm.surjective z
  rw [E.apply_symm_apply]
  apply E.symm.injective
  rw [E.symm_apply_apply]
  cases v with
  | inl v => rfl
  | inr v =>
    rcases v with ⟨I,v⟩
    exact (raw_original τ k I.val P (maximalClosed τ k next P X I) v).symm

 omit [Fintype B] in
 theorem originalMate_eq_forestSplit : P.val=
    ((forestSlotEquiv τ k next P X).trans (forestMate τ k next P X)).trans
      (forestSlotEquiv τ k next P X).symm := by
  apply Equiv.ext
  intro z
  apply (forestSlotEquiv τ k next P X).injective
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact forestSlotEquiv_mate τ k next P X z
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_retained_range` -/

section

/-! The increasing residual chronology enumerates exactly the retained
ORIGINAL slots, fixing every original source factor and its Hermite
ordinal. Mate closure follows from the genuine maximal forest partition. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

private def gramKind (f : ProductFactor τ l) : Bool :=
  match f with | ⟨_,Sum.inl _⟩ => false | ⟨_,Sum.inr _⟩ => true

 omit [Fintype B] in
 theorem source_not_removed (z : GlobalSlots (productDegree τ k l)) (b : B)
    (f : VerticalRootPairWick.Factor (τ b)) (hz : z.1=⟨b,Sum.inl f⟩) :
    ¬Removed τ k next P X z := by
  rintro ⟨I,w,hw⟩
  have hh := congrArg (fun z : GlobalSlots (productDegree τ k l) => gramKind τ z.1) hw
  rw [hz] at hh
  change true=false at hh
  cases hh

noncomputable def forestEdgeEmbedding (b : B) :
    Fin (forestResidualLength τ k next P X b) ↪ Fin (l b) :=
  (forestRetainedEmbedding τ k next P X b).toEmbedding

noncomputable def forestRetainedSlotMap :
    GlobalSlots (productDegree τ k (forestResidualLength τ k next P X)) ↪
      GlobalSlots (productDegree τ k l) :=
  retainedSlotMap τ k (forestEdgeEmbedding τ k next P X)

omit [Fintype B] in
private theorem originalSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (z w : GlobalSlots (productDegree τ k l)) (hf : z.1=w.1) (ho : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,a⟩
  rcases w with ⟨g,b⟩
  change f=g at hf
  subst g
  have he : a=b := Fin.ext ho
  subst b
  rfl

 omit [Fintype B] in
 theorem forestRetainedSlotMap_range_iff (z : GlobalSlots (productDegree τ k l)) :
    z ∈ Set.range (forestRetainedSlotMap τ k next P X) ↔ ¬Removed τ k next P X z := by
  rcases z with ⟨⟨b,f⟩,a⟩
  cases f with
  | inl f =>
    constructor
    · intro _
      exact source_not_removed τ k next P X _ b f rfl
    · intro _
      refine ⟨⟨⟨b,Sum.inl f⟩,a⟩,?_⟩
      apply originalSlot_ext
      · rfl
      · rfl
  | inr f =>
    rcases f with ⟨e,u⟩
    have hz : (⟨⟨b,Sum.inr (e,u)⟩,a⟩ : GlobalSlots (productDegree τ k l))=
        literalGramSlot τ k l b e u := literalGramSlot_eq_of_factor τ k l _ b e u rfl
    rw [hz]
    change literalGramSlot τ k l b e u ∈
        Set.range (retainedSlotMap τ k (forestEdgeEmbedding τ k next P X)) ↔ _
    rw [literalGramSlot_mem_retained_range_iff]
    change e ∈ Set.range (forestRetainedEmbedding τ k next P X b) ↔ _
    exact (forestRetainedEmbedding_range_iff τ k next P X b e).trans
      (not_congr (removed_literal_port_iff τ k next P X b e 0 u))

 omit [Fintype B] in
 theorem forestRetainedSlotMap_mate_range_iff (z : GlobalSlots (productDegree τ k l)) :
    P.val z ∈ Set.range (forestRetainedSlotMap τ k next P X) ↔
      z ∈ Set.range (forestRetainedSlotMap τ k next P X) := by
  rw [forestRetainedSlotMap_range_iff,forestRetainedSlotMap_range_iff]
  exact not_congr (removed_mate_iff τ k next P X z)
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_residual_raw` -/

section

/-! The genuine proper shorter original source/Gram raw word obtained by
simultaneously removing all maximal leading intervals. The decoder is
constructed by restriction to the computed increasing retained chronology;
no matching or decoder equation is supplied as an assumption. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

noncomputable def forestResidualMate
    (z : GlobalSlots (productDegree τ k (forestResidualLength τ k next P X))) :
    GlobalSlots (productDegree τ k (forestResidualLength τ k next P X)) :=
  Classical.choose ((forestRetainedSlotMap_mate_range_iff τ k next P X
    (forestRetainedSlotMap τ k next P X z)).mpr ⟨z,rfl⟩)

 omit [Fintype B] in
 theorem forestResidualMate_original
    (z : GlobalSlots (productDegree τ k (forestResidualLength τ k next P X))) :
    forestRetainedSlotMap τ k next P X (forestResidualMate τ k next P X z)=
      P.val (forestRetainedSlotMap τ k next P X z) :=
  Classical.choose_spec ((forestRetainedSlotMap_mate_range_iff τ k next P X
    (forestRetainedSlotMap τ k next P X z)).mpr ⟨z,rfl⟩)

 omit [Fintype B] in
 theorem forestResidualMate_involutive : Function.Involutive (forestResidualMate τ k next P X) := by
  intro z
  apply (forestRetainedSlotMap τ k next P X).injective
  rw [forestResidualMate_original,forestResidualMate_original,P.property.1]

noncomputable def forestResidualRaw : RawPairing τ k (forestResidualLength τ k next P X) := by
  let f := forestResidualMate τ k next P X
  have hf : Function.Involutive f := forestResidualMate_involutive τ k next P X
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro z h
  have hh := congrArg (retainedFactorMap τ (forestEdgeEmbedding τ k next P X)) h
  change (forestRetainedSlotMap τ k next P X (f z)).1=
    (forestRetainedSlotMap τ k next P X z).1 at hh
  rw [forestResidualMate_original] at hh
  exact P.property.2 _ hh

 omit [Fintype B] in
 theorem forestResidualRaw_original
    (z : GlobalSlots (productDegree τ k (forestResidualLength τ k next P X))) :
    P.val (forestRetainedSlotMap τ k next P X z)=
      forestRetainedSlotMap τ k next P X ((forestResidualRaw τ k next P X).val z) :=
  (forestResidualMate_original τ k next P X z).symm

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_compressed_split` -/

section

/-! Exact original raw rebuild using the computed compressed residual word
and the actual maximal leading decorations. The source factors retain
all original colors and ordinals. Independent numeric fibers and maximal
parser stability under arbitrary insertion remain separate obligations. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

noncomputable def forestRetainedSlotEquiv :
    GlobalSlots (productDegree τ k (forestResidualLength τ k next P X)) ≃ RetainedSlots τ k next P X :=
  Equiv.ofBijective (fun z => ⟨forestRetainedSlotMap τ k next P X z,
    (forestRetainedSlotMap_range_iff τ k next P X _).mp ⟨z,rfl⟩⟩) (by
    constructor
    · intro z w h
      exact (forestRetainedSlotMap τ k next P X).injective (congrArg Subtype.val h)
    · rintro ⟨z,hz⟩
      obtain ⟨w,hw⟩ := (forestRetainedSlotMap_range_iff τ k next P X z).mpr hz
      exact ⟨w,Subtype.ext hw⟩)

 omit [Fintype B] in
 theorem forestRetainedSlotEquiv_val
    (z : GlobalSlots (productDegree τ k (forestResidualLength τ k next P X))) :
    (forestRetainedSlotEquiv τ k next P X z).val=forestRetainedSlotMap τ k next P X z := rfl

noncomputable def forestCompressedSlotEquiv : GlobalSlots (productDegree τ k l) ≃
    GlobalSlots (productDegree τ k (forestResidualLength τ k next P X)) ⊕ LocalForestSlots τ k next P X :=
  (forestSlotEquiv τ k next P X).trans
    (Equiv.sumCongr (forestRetainedSlotEquiv τ k next P X).symm (Equiv.refl _))

 omit [Fintype B] in
 theorem forestCompressedSlotEquiv_symm_retained
    (z : GlobalSlots (productDegree τ k (forestResidualLength τ k next P X))) :
    (forestCompressedSlotEquiv τ k next P X).symm (Sum.inl z)=forestRetainedSlotMap τ k next P X z := by
  change (forestSlotEquiv τ k next P X).symm
    (Sum.inl (forestRetainedSlotEquiv τ k next P X z))=_
  rw [forestSlotEquiv_symm_retained,forestRetainedSlotEquiv_val]

 omit [Fintype B] in
 theorem forestCompressedSlotEquiv_symm_local (I : MaximalSite τ k next P X)
    (z : GramWickSlot I.val.length) :
    (forestCompressedSlotEquiv τ k next P X).symm (Sum.inr ⟨I,z⟩)=slot τ k I.val z := by
  change (forestSlotEquiv τ k next P X).symm (Sum.inr ⟨I,z⟩)=_
  exact forestSlotEquiv_symm_local τ k next P X I z

noncomputable def forestCompressedMate : Equiv.Perm
    (GlobalSlots (productDegree τ k (forestResidualLength τ k next P X)) ⊕ LocalForestSlots τ k next P X) :=
  Equiv.sumCongr (forestResidualRaw τ k next P X).val
    (Equiv.sigmaCongrRight (fun I => (maximalLocalRaw τ k next P X I).val))

 omit [Fintype B] in
 theorem forestCompressedSlotEquiv_mate (z : GlobalSlots (productDegree τ k l)) :
    forestCompressedSlotEquiv τ k next P X (P.val z)=
      forestCompressedMate τ k next P X (forestCompressedSlotEquiv τ k next P X z) := by
  let E := forestCompressedSlotEquiv τ k next P X
  obtain ⟨v,rfl⟩ := E.symm.surjective z
  rw [E.apply_symm_apply]
  apply E.symm.injective
  rw [E.symm_apply_apply]
  cases v with
  | inl v =>
    change P.val ((forestCompressedSlotEquiv τ k next P X).symm (Sum.inl v))=
      (forestCompressedSlotEquiv τ k next P X).symm (Sum.inl ((forestResidualRaw τ k next P X).val v))
    rw [forestCompressedSlotEquiv_symm_retained,forestCompressedSlotEquiv_symm_retained]
    exact forestResidualRaw_original τ k next P X v
  | inr v =>
    rcases v with ⟨I,v⟩
    change P.val ((forestCompressedSlotEquiv τ k next P X).symm (Sum.inr ⟨I,v⟩))=
      (forestCompressedSlotEquiv τ k next P X).symm (Sum.inr ⟨I,(maximalLocalRaw τ k next P X I).val v⟩)
    rw [forestCompressedSlotEquiv_symm_local,forestCompressedSlotEquiv_symm_local]
    exact (raw_original τ k I.val P (maximalClosed τ k next P X I) v).symm

 omit [Fintype B] in
 theorem originalMate_eq_compressedForestSplit : P.val=
    ((forestCompressedSlotEquiv τ k next P X).trans (forestCompressedMate τ k next P X)).trans
      (forestCompressedSlotEquiv τ k next P X).symm := by
  apply Equiv.ext
  intro z
  apply (forestCompressedSlotEquiv τ k next P X).injective
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact forestCompressedSlotEquiv_mate τ k next P X z
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
