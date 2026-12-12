import graph.finite.open.clean_containing_interval
import graph.stationary.source_leading_interval_hereditary
import graph.stationary.open_clean
import graph.offdiag.gram.open
import graph.offdiag.gram.linear_leading

/-!
# Open clean leading lift inside

This module collects the following parts, each in its own section:

- `open_clean_compressed_restriction`: Actual old-slot membership and mate closure of the compressed interval. Both fresh edges are removed by a literal chart; old mates that could have entered a retained source factor are excluded by uppe
- `open_clean_restricted_boundary`: Restricting a genuine selected endpoint pair to an actual containing old interval preserves its sorted literal addresses and its raw crossing law. Closed upper intervals contain both selected old edge
- `open_clean_inside_raw`: Exact original raw comparison in the containing-inside branch. Both selected old endpoint addresses are retained in the compressed interval; the upper local restriction is the genuine computed OPEN in
- `open_clean_inside_leading`: In the containing-inside branch, an upper leading interval forces a lower leading interval. Local minimality, root connection and deficit invariance are all derived from actual original raw restrictio
- `open_clean_interval_lift`: Literal closure lift in the OPEN chart. Every original slot is old or fresh; old mate closure comes from the actual compressed interval, and all fresh mates remain inside its two fresh edges.
- `open_clean_leading_lift_inside`: Reverse leading transport in the genuine containing-inside branch. The upper interval and its closure are constructed literally. The sample root connection and deficit comparison are the generated min
-/

/-! ## `open_clean_compressed_restriction` -/

section

/-! Actual old-slot membership and mate closure of the compressed interval.
Both fresh edges are removed by a literal chart; old mates that could have
entered a retained source factor are excluded by upper interval closure. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
open FiniteOpenDoubleGap.ContainingInterval
variable {F : Type} {n N : ℕ}

private theorem on_source_false (r : F→ℕ) (I : Site N) (f : F) (u : Fin (r f)) :
    ¬On r I ⟨.inl f,u⟩ := by
  rintro ⟨w,hw⟩
  have hf:=congrArg Sigma.fst hw
  change Sum.inr (edge I w.1.1,w.1.2)=Sum.inl f at hf
  cases hf

theorem on_gramSlot_iff (r : F→ℕ) (I : Site N) (e : Fin N) (u : Fin 4) :
    On r I (LeadingInterval.gramSlot r e u)↔ContainsEdge I e := by
  constructor
  · rintro ⟨w,hw⟩
    have hf:=Sum.inr.inj (congrArg Sigma.fst hw)
    exact ⟨w.1.1,congrArg Prod.fst hf⟩
  · rintro ⟨i,hi⟩
    refine ⟨⟨(i,u),0⟩,?_⟩
    apply Sigma.ext
    · change Sum.inr (edge I i,u)=Sum.inr (e,u)
      rw [hi]
    · rfl

@[simp] theorem cleanSlotEquiv_old_gramSlot (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (e : Fin n) (u : Fin 4) :
    cleanSlotEquiv r L (.inl (LeadingInterval.gramSlot r e u))=LeadingInterval.gramSlot r (FiniteOpenDoubleGap.old L e) u := rfl

section Compression
variable (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n) (I : Site (n+2))
  (h0 : ContainsEdge I (FiniteOpenDoubleGap.left L))
  (h1 : ContainsEdge I (FiniteOpenDoubleGap.right L)) (hgap : L.leftGap≠L.rightGap)

/-- Full original-slot membership, including all retained source colors. -/
theorem compressed_on_old_iff (z : GlobalSlots (degree r n)) :
    On r I (cleanSlotEquiv r L (.inl z))↔On r (compressedSite L I h0 h1 hgap) z := by
  rcases z with ⟨f,u⟩
  cases f with
  | inl f=>
    change On r I ⟨.inl f,u⟩↔On r (compressedSite L I h0 h1 hgap) ⟨.inl f,u⟩
    constructor
    · intro h
      exact False.elim (on_source_false r I f u h)
    · intro h
      exact False.elim (on_source_false r (compressedSite L I h0 h1 hgap) f u h)
  | inr f=>
    rcases f with ⟨e,v⟩
    have hu : u=⟨0,by change 0<1;omega⟩ := by
      apply Fin.ext
      change u.val=0
      have h:=u.isLt
      change u.val<1 at h
      omega
    subst u
    change On r I (cleanSlotEquiv r L (.inl (LeadingInterval.gramSlot r e v)))↔
      On r (compressedSite L I h0 h1 hgap) (LeadingInterval.gramSlot r e v)
    rw [cleanSlotEquiv_old_gramSlot,on_gramSlot_iff,on_gramSlot_iff,contains_old_iff]

/-- Lower closure is proved from the SAME original upper involution. -/
theorem compressed_closed (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hI : Closed r I (cleanRawInsert r L side π P)) :
    Closed r (compressedSite L I h0 h1 hgap) P := by
  intro z
  have hu : On r I (cleanSlotEquiv r L
      (.inl (slot r (compressedSite L I h0 h1 hgap) z))) :=
    (compressed_on_old_iff r L I h0 h1 hgap _).mpr ⟨z,rfl⟩
  have hv:=hI.on r I (cleanRawInsert r L side π P) hu
  rw [cleanRawInsert_old] at hv
  exact (compressed_on_old_iff r L I h0 h1 hgap _).mp hv

end Compression
end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

end

/-! ## `open_clean_restricted_boundary` -/

section

/-! Restricting a genuine selected endpoint pair to an actual containing
old interval preserves its sorted literal addresses and its raw crossing
law. Closed upper intervals contain both selected old edges or neither. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap.Boundary
open StationaryGramSource.LeadingInterval StationaryGramSource.OpenClean.Interval
variable {n : ℕ}

def restrictToSite (B : Boundary n) (J : Site n)
    (hB : ∀j : Fin 2,ContainsEdge J (B.endpoint j).1) : Boundary J.length where
  endpoint:={
    toFun:=fun j=>(⟨(B.endpoint j).1.val-J.start,by
      have h:=(containsEdge_iff J (B.endpoint j).1).mp (hB j)
      have hh:=start_add_length J
      omega⟩,(B.endpoint j).2)
    inj':=by
      intro i j h
      apply B.endpoint.injective
      have hi:=(containsEdge_iff J (B.endpoint i).1).mp (hB i)
      have hj:=(containsEdge_iff J (B.endpoint j).1).mp (hB j)
      apply Prod.ext
      · apply Fin.ext
        have he:=congrArg (fun x : Fin J.length×Fin 2=>x.1.val) h
        change (B.endpoint i).1.val-J.start=(B.endpoint j).1.val-J.start at he
        omega
      · exact congrArg (fun x : Fin J.length×Fin 2=>x.2) h }
  ordered:=by
    have hi:=(containsEdge_iff J (B.endpoint 0).1).mp (hB 0)
    have hj:=(containsEdge_iff J (B.endpoint 1).1).mp (hB 1)
    have ho:=B.ordered
    rw [endpointKey_eq,endpointKey_eq] at ho ⊢
    change 2*((B.endpoint 0).1.val-J.start)+1+(B.endpoint 0).2.val<
      2*((B.endpoint 1).1.val-J.start)+1+(B.endpoint 1).2.val
    omega

@[simp] theorem restrictToSite_edge (B : Boundary n) (J : Site n)
    (hB : ∀j : Fin 2,ContainsEdge J (B.endpoint j).1) (j : Fin 2) :
    StationaryGramSource.LeadingInterval.edge J ((B.restrictToSite J hB).endpoint j).1=(B.endpoint j).1 := by
  apply Fin.ext
  have hj:=(containsEdge_iff J (B.endpoint j).1).mp (hB j)
  change J.start+((B.endpoint j).1.val-J.start)=(B.endpoint j).1.val
  omega

@[simp] theorem restrictToSite_side (B : Boundary n) (J : Site n)
    (hB : ∀j : Fin 2,ContainsEdge J (B.endpoint j).1) (j : Fin 2) :
    (B.restrictToSite J hB).side j=B.side j := rfl

theorem restrictToSite_endpointIndex_val (B : Boundary n) (J : Site n)
    (hB : ∀j : Fin 2,ContainsEdge J (B.endpoint j).1) (j : Fin 2) :
    (endpointIndex ((B.restrictToSite J hB).endpoint j)).val=
      (endpointIndex (B.endpoint j)).val-J.start := by
  have hj:=(containsEdge_iff J (B.endpoint j).1).mp (hB j)
  rw [endpointIndex_val,endpointIndex_val]
  change (B.endpoint j).1.val-J.start+(B.endpoint j).2.val=
    (B.endpoint j).1.val+(B.endpoint j).2.val-J.start
  omega

private theorem layout_ext {k : ℕ} (L M : Layout k)
    (hl : L.leftGap=M.leftGap) (hr : L.rightGap=M.rightGap) : L=M := by
  cases L
  cases M
  cases hl
  cases hr
  rfl

theorem restrictToCompressed_layout (B : Boundary n) (I : Site (n+2))
    (h0 : ContainsEdge I (left B.layout)) (h1 : ContainsEdge I (right B.layout))
    (hgap : B.layout.leftGap≠B.layout.rightGap)
    (hB : ∀j : Fin 2,ContainsEdge
      (ContainingInterval.compressedSite B.layout I h0 h1 hgap) (B.endpoint j).1) :
    (B.restrictToSite (ContainingInterval.compressedSite B.layout I h0 h1 hgap) hB).layout=
      ContainingInterval.localLayout B.layout I h0 h1 hgap := by
  apply layout_ext
  · apply Fin.ext
    exact restrictToSite_endpointIndex_val B _ hB 0
  · apply Fin.ext
    exact restrictToSite_endpointIndex_val B _ hB 1

end EllipsoidFitting.Graph.FiniteOpenDoubleGap.Boundary

namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
variable {F : Type} {n : ℕ}

theorem slot_endpoint (r : F→ℕ) (J : Site n) (a : Fin J.length×Fin 2) (u : Fin 2) :
    slot r J (gramEndpointSlot a u)=endpointSlot r (StationaryGramSource.LeadingInterval.edge J a.1,a.2) u := by
  rcases a with ⟨e,t⟩
  fin_cases t <;> fin_cases u <;> rfl

/-- The local crossing follows from the actual old raw restriction. -/
theorem restricted_boundary_crossMates (r : F→ℕ) (B : Boundary n) (P : RawPairing r n)
    (hP : CrossMates r B P) (J : Site n) (hJ : Closed r J P)
    (hB : ∀j : Fin 2,ContainsEdge J (B.endpoint j).1) :
    ∀j u : Fin 2,∃v : Fin 2,
      (raw r J P hJ).val (gramEndpointSlot ((B.restrictToSite J hB).endpoint j) u)=
        gramEndpointSlot ((B.restrictToSite J hB).endpoint j.rev) v := by
  intro j u
  obtain ⟨v,hv⟩:=hP j u
  refine ⟨v,?_⟩
  apply slot_injective r J
  rw [raw_original,slot_endpoint,slot_endpoint]
  have hj:=B.restrictToSite_edge J hB j
  have hr:=B.restrictToSite_edge J hB j.rev
  change StationaryGramSource.LeadingInterval.edge J ((B.restrictToSite J hB).endpoint j).1=(B.endpoint j).1 at hj
  change StationaryGramSource.LeadingInterval.edge J ((B.restrictToSite J hB).endpoint j.rev).1=(B.endpoint j.rev).1 at hr
  rw [hj,hr]
  exact hv

theorem endpointSlot_factor (r : F→ℕ) (a : Fin n×Fin 2) (u : Fin 2) :
    (endpointSlot r a u).1=.inr (a.1,(gramEndpointSlot a u).1.2) := by
  change Sum.inr (gramEndpointSlot a u).1=Sum.inr (a.1,(gramEndpointSlot a u).1.2)
  apply congrArg Sum.inr
  apply Prod.ext
  · exact gramEndpointSlot_edge a u
  · rfl

/-- Original crossing forces simultaneous membership of the two selected
old edges in any closed upper interval. -/
theorem closed_contains_selected_reverse (r : F→ℕ) (B : Boundary n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hP : CrossMates r B P)
    (I : Site (n+2)) (hI : Closed r I (cleanRawInsert r B.layout B.side π P))
    (j : Fin 2) (hj : ContainsEdge I (FiniteOpenDoubleGap.old B.layout (B.endpoint j).1)) :
    ContainsEdge I (FiniteOpenDoubleGap.old B.layout (B.endpoint j.rev).1) := by
  obtain ⟨v,hv⟩:=hP j 0
  let a : Fin (n+2)×Fin 2:=(FiniteOpenDoubleGap.old B.layout (B.endpoint j).1,(B.endpoint j).2)
  let a' : Fin (n+2)×Fin 2:=(FiniteOpenDoubleGap.old B.layout (B.endpoint j.rev).1,(B.endpoint j.rev).2)
  have hm : (cleanRawInsert r B.layout B.side π P).val (endpointSlot r a 0)=endpointSlot r a' v := by
    dsimp only [a,a']
    rw [←cleanSlotEquiv_old_endpoint,cleanRawInsert_old,hv,cleanSlotEquiv_old_endpoint]
  exact closed_mate_contains r I _ hI (endpointSlot r a 0) a.1 a'.1
    (gramEndpointSlot a 0).1.2 (gramEndpointSlot a' v).1.2
    (endpointSlot_factor r a 0) ((congrArg Sigma.fst hm).trans (endpointSlot_factor r a' v)) hj

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

end

/-! ## `open_clean_inside_raw` -/

section

/-! Exact original raw comparison in the containing-inside branch. Both
selected old endpoint addresses are retained in the compressed interval;
the upper local restriction is the genuine computed OPEN insertion into
the actual lower raw restriction. Terminal gap n is kept literally. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
open FiniteOpenDoubleGap.ContainingInterval
variable {F : Type} {n : ℕ}
private theorem originalSlot_ext {r : F→ℕ} {N : ℕ}
    (z w : GlobalSlots (degree r N)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b := Fin.ext hv
  subst b
  rfl

section Inside
variable (r : F→ℕ) (B : Boundary n) (I : Site (n+2))
  (h0 : ContainsEdge I (FiniteOpenDoubleGap.left B.layout))
  (h1 : ContainsEdge I (FiniteOpenDoubleGap.right B.layout))
  (hgap : B.layout.leftGap≠B.layout.rightGap)
  (hB : ∀j : Fin 2,ContainsEdge (compressedSite B.layout I h0 h1 hgap) (B.endpoint j).1)

private theorem inside_slot_old
    (z : GramWickSlot (compressedSite B.layout I h0 h1 hgap).length) :
    slot r I (gramWickSlotLengthCast (compressedSite_length B.layout I h0 h1 hgap)
      (gramOpenCleanOriginalSlotEquiv
        (B.restrictToSite (compressedSite B.layout I h0 h1 hgap) hB).layout (.inl z)))=
      cleanSlotEquiv r B.layout (.inl (slot r (compressedSite B.layout I h0 h1 hgap) z)) := by
  let J:=compressedSite B.layout I h0 h1 hgap
  let L:=(B.restrictToSite J hB).layout
  let hl:=compressedSite_length B.layout I h0 h1 hgap
  apply originalSlot_ext
  · rw [cleanSlotEquiv_old_factor]
    change Sum.inr (edge I (gramWickSlotLengthCast hl (gramOpenCleanOriginalSlotEquiv L (.inl z))).1.1,
      (gramWickSlotLengthCast hl (gramOpenCleanOriginalSlotEquiv L (.inl z))).1.2)=
        cleanFactorEquiv B.layout (.inl (.inr (edge J z.1.1,z.1.2)))
    rw [cleanFactorEquiv_old]
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      change I.start+(gramWickSlotLengthCast hl (gramOpenCleanOriginalSlotEquiv L (.inl z))).1.1.val=
        (FiniteOpenDoubleGap.old B.layout (edge J z.1.1)).val
      rw [gramWickSlotLengthCast_edge_val]
      change I.start+(FiniteOpenDoubleGap.old L z.1.1).val=_
      have he:=local_old_edge B.layout I h0 h1 hgap z.1.1
      have hL : L=localLayout B.layout I h0 h1 hgap:=B.restrictToCompressed_layout I h0 h1 hgap hB
      rw [hL]
      exact congrArg Fin.val he
    · rw [gramWickSlotLengthCast_port]
      rfl
  · rfl

private theorem inside_slot_new (z : GramWickSlot 2) :
    slot r I (gramWickSlotLengthCast (compressedSite_length B.layout I h0 h1 hgap)
      (gramOpenCleanOriginalSlotEquiv
        (B.restrictToSite (compressedSite B.layout I h0 h1 hgap) hB).layout (.inr z)))=
      cleanSlotEquiv r B.layout (.inr z) := by
  let J:=compressedSite B.layout I h0 h1 hgap
  let L:=(B.restrictToSite J hB).layout
  let hl:=compressedSite_length B.layout I h0 h1 hgap
  apply originalSlot_ext
  · rw [cleanSlotEquiv_new_factor,cleanFactorEquiv_new]
    change Sum.inr (edge I (gramWickSlotLengthCast hl (gramOpenCleanOriginalSlotEquiv L (.inr z))).1.1,
      (gramWickSlotLengthCast hl (gramOpenCleanOriginalSlotEquiv L (.inr z))).1.2)=
        Sum.inr (FiniteOpenDoubleGap.edgeEquiv B.layout (.inr z.1.1),z.1.2)
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      change I.start+(gramWickSlotLengthCast hl (gramOpenCleanOriginalSlotEquiv L (.inr z))).1.1.val=_
      rw [gramWickSlotLengthCast_edge_val]
      change I.start+(FiniteOpenDoubleGap.edgeEquiv L (.inr z.1.1)).val=_
      have hL : L=localLayout B.layout I h0 h1 hgap:=B.restrictToCompressed_layout I h0 h1 hgap hB
      rw [hL]
      rcases z with ⟨⟨j,u⟩,a⟩
      fin_cases j
      · exact congrArg Fin.val (local_left_edge B.layout I h0 h1 hgap)
      · exact congrArg Fin.val (local_right_edge B.layout I h0 h1 hgap)
    · rw [gramWickSlotLengthCast_port]
      rfl
  · change 0=z.2.val
    have hz:=z.2.isLt
    change z.2.val<1 at hz
    omega

/-- The whole local raw word is reconstructed, rather than supplied as
an independent matching or inferred from class counts. -/
theorem containing_inside_raw (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hI : Closed r I (cleanRawInsert r B.layout B.side π P)) :
    gramRawLengthCast (compressedSite_length B.layout I h0 h1 hgap)
      (gramOpenCleanRawPairing
        (B.restrictToSite (compressedSite B.layout I h0 h1 hgap) hB) π
        (raw r (compressedSite B.layout I h0 h1 hgap) P
          (compressed_closed r B.layout I h0 h1 hgap B.side π P hI)))=
      raw r I (cleanRawInsert r B.layout B.side π P) hI := by
  let J:=compressedSite B.layout I h0 h1 hgap
  let A:=B.restrictToSite J hB
  let hJ:=compressed_closed r B.layout I h0 h1 hgap B.side π P hI
  let P0:=raw r J P hJ
  let E:=gramWickSlotLengthCast (compressedSite_length B.layout I h0 h1 hgap)
  have hs : A.side=B.side := by funext j;rfl
  have hcomm (z : GramWickSlot (J.length+2)) :
      (cleanRawInsert r B.layout B.side π P).val (slot r I (E z))=
        slot r I (E ((gramOpenCleanRawPairing A π P0).val z)) := by
    obtain ⟨x,rfl⟩:=(gramOpenCleanOriginalSlotEquiv A.layout).surjective z
    cases x with
    | inl z=>
      rw [gramOpenCleanRawPairing_old]
      rw [inside_slot_old,inside_slot_old,cleanRawInsert_old,raw_original]
    | inr z=>
      rw [gramOpenCleanRawPairing_new,hs]
      rw [inside_slot_new,inside_slot_new,cleanRawInsert_new]
  apply Wick.Pairing.ext
  intro z
  obtain ⟨z,rfl⟩:=E.surjective z
  rw [gramRawLengthCast_mate]
  apply slot_injective r I
  rw [raw_original]
  exact (hcomm z).symm

end Inside
end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

end

/-! ## `open_clean_inside_leading` -/

section

/-! In the containing-inside branch, an upper leading interval forces a
lower leading interval. Local minimality, root connection and deficit
invariance are all derived from actual original raw restrictions. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
open FiniteOpenDoubleGap.ContainingInterval
variable {F C : Type} {n : ℕ}

theorem castBackRaw {a b : ℕ} (h : a=b) (Q : GramMinimalConfiguration b)
    (P : GramRawPairing a) (hr : gramRawLengthCast h P=gramMinimalConfigurationRaw Q) :
    gramMinimalConfigurationRaw (gramMinimalConfigurationLengthEquiv h.symm Q)=P := by
  cases h
  exact hr.symm

/-- Genuine old closure is computed, not a premise of the theorem. -/
theorem containing_inside_leading (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (B : Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hP : CrossMates r B P)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (cleanRawInsert r B.layout B.side π P))
    (I : Site (n+2))
    (h0 : ContainsEdge I (FiniteOpenDoubleGap.left B.layout))
    (h1 : ContainsEdge I (FiniteOpenDoubleGap.right B.layout))
    (hgap : B.layout.leftGap≠B.layout.rightGap)
    (hB : ∀j : Fin 2,ContainsEdge (compressedSite B.layout I h0 h1 hgap) (B.endpoint j).1)
    (hI : Leading r fc U I (cleanRawInsert r B.layout B.side π P) hp') :
    Leading r fc U (compressedSite B.layout I h0 h1 hgap) P hp := by
  obtain ⟨hclosed,hδ⟩:=hI
  let J:=compressedSite B.layout I h0 h1 hgap
  let A:=B.restrictToSite J hB
  let hJ:=compressed_closed r B.layout I h0 h1 hgap B.side π P hclosed
  let P0:=raw r J P hJ
  let p:=pattern r fc U J P hp hJ
  let W:=pairing r fc U J P hp hJ
  let Q : GramMinimalConfiguration I.length:=
    ⟨pattern r fc U I (cleanRawInsert r B.layout B.side π P) hp' hclosed,
      ⟨pairing r fc U I (cleanRawInsert r B.layout B.side π P) hp' hclosed,
        minimal r fc U I (cleanRawInsert r B.layout B.side π P) hp' hclosed⟩⟩
  let hl:=compressedSite_length B.layout I h0 h1 hgap
  let Q':=gramMinimalConfigurationLengthEquiv hl.symm Q
  have hraw : gramMinimalConfigurationRaw Q'=gramOpenCleanRawPairing A π P0 :=
    castBackRaw hl Q _ (containing_inside_raw r B I h0 h1 hgap hB π P hclosed)
  have hδ' : gramDimensionDeficit Q'.1=0 :=
    (gramMinimalConfigurationLengthEquiv_deficit hl.symm Q).trans hδ
  have hcross0:=restricted_boundary_crossMates r B P hP J hJ hB
  have hcross : CrossMates NoSource.sourceDegree A ((NoSource.rawEquiv J.length).symm P0) :=
    (gramOpenClean_crossMates_iff A P0).mpr hcross0
  have hrootNew:=(gramOpenedSample_root_connected_of_zero_deficit Q'.1 Q'.2.val
    (by omega : 0< J.length+2) hδ')
  change (gramOpenedSampleSetoid (gramMinimalConfigurationRaw Q')).r 0 (Fin.last (J.length+2)) at hrootNew
  rw [hraw] at hrootNew
  have hroot:=(gramOpenClean_root_connected_iff A π P0 hcross).mp hrootNew
  have hd:=gramOpenClean_minimal_deficit A π p W (minimal r fc U J P hp hJ)
    Q'.1 Q'.2.val Q'.2.property hraw hcross J.length_pos hroot
  exact ⟨hJ,hd.symm.trans hδ'⟩

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

end

/-! ## `open_clean_interval_lift` -/

section

/-! Literal closure lift in the OPEN chart. Every original slot is old
or fresh; old mate closure comes from the actual compressed interval,
and all fresh mates remain inside its two fresh edges. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
open FiniteOpenDoubleGap.ContainingInterval
variable {F : Type} {n : ℕ}

private theorem on_clean_new (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (I : Site (n+2)) (h0 : ContainsEdge I (FiniteOpenDoubleGap.left L))
    (h1 : ContainsEdge I (FiniteOpenDoubleGap.right L)) (z : GramWickSlot 2) :
    On r I (cleanSlotEquiv r L (.inr z)) := by
  rcases z with ⟨⟨j,u⟩,v⟩
  have hv : v=⟨0,by change 0<1;omega⟩ := Subsingleton.elim _ _
  subst v
  change On r I (LeadingInterval.gramSlot r (FiniteOpenDoubleGap.edgeEquiv L (.inr j)) u)
  apply (on_gramSlot_iff r I _ u).mpr
  fin_cases j
  · exact h0
  · exact h1

theorem containing_closed_of_compressed_closed (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (I : Site (n+2)) (h0 : ContainsEdge I (FiniteOpenDoubleGap.left L))
    (h1 : ContainsEdge I (FiniteOpenDoubleGap.right L)) (hgap : L.leftGap≠L.rightGap)
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hJ : Closed r (compressedSite L I h0 h1 hgap) P) :
    Closed r I (cleanRawInsert r L side π P) := by
  intro z
  obtain ⟨x,hx⟩:=(cleanSlotEquiv r L).surjective (slot r I z)
  cases x with
  | inl w=>
    have hz : On r I (cleanSlotEquiv r L (.inl w)):=⟨z,hx.symm⟩
    obtain ⟨q,hq⟩:=(compressed_on_old_iff r L I h0 h1 hgap w).mp hz
    have hq' : On r (compressedSite L I h0 h1 hgap) (P.val w) := by
      obtain ⟨v,hv⟩:=hJ q
      exact ⟨v,by simpa only [hq] using hv⟩
    have hu:=(compressed_on_old_iff r L I h0 h1 hgap (P.val w)).mpr hq'
    rw [←hx,cleanRawInsert_old]
    exact hu
  | inr w=>
    have hu:=on_clean_new r L I h0 h1 ((gramCorePathNewRawPairing side π).val w)
    rw [←hx,cleanRawInsert_new]
    exact hu

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
open StationaryGramSource.LeadingInterval StationaryGramSource.OpenClean.Interval
namespace ContainingInterval
variable {n : ℕ}

/-- The true containing lift of an old interval containing both selected
endpoint addresses. Its terminal boundary is shifted by exactly two. -/
def expandedSite (J : Site n) : Site (n+2) :=
  ⟨(),⟨(⟨J.start,by
    change J.start< n+3
    have hs:=J.2.val.1.isLt
    change J.start< n+1 at hs
    omega⟩,⟨J.stop+2,by
    change J.stop+2< n+3
    have hs:=J.2.val.2.isLt
    change J.stop< n+1 at hs
    omega⟩),by
      change J.start< J.stop+2
      have hp:=J.2.property
      change J.start< J.stop at hp
      omega⟩⟩

theorem expanded_contains_fresh (B : Boundary n) (J : Site n)
    (hB : ∀j : Fin 2,ContainsEdge J (B.endpoint j).1) :
    ContainsEdge (expandedSite J) (left B.layout) ∧
      ContainsEdge (expandedSite J) (right B.layout) := by
  have h0:=(containsEdge_iff J _).mp (hB 0)
  have h1:=(containsEdge_iff J _).mp (hB 1)
  have hs0:=(B.endpoint 0).2.isLt
  have hs1:=(B.endpoint 1).2.isLt
  have hi0:=Boundary.endpointIndex_val (B.endpoint 0)
  have hi1:=Boundary.endpointIndex_val (B.endpoint 1)
  constructor
  · apply (containsEdge_iff _ _).mpr
    change J.start≤ B.layout.leftGap.val ∧ B.layout.leftGap.val< J.stop+2
    change B.layout.leftGap.val=(B.endpoint 0).1.val+(B.endpoint 0).2.val at hi0
    omega
  · apply (containsEdge_iff _ _).mpr
    change J.start≤ B.layout.rightGap.val+1 ∧ B.layout.rightGap.val+1< J.stop+2
    change B.layout.rightGap.val=(B.endpoint 1).1.val+(B.endpoint 1).2.val at hi1
    omega

theorem compressed_expanded_eq (B : Boundary n) (J : Site n)
    (hB : ∀j : Fin 2,ContainsEdge J (B.endpoint j).1)
    (hgap : B.layout.leftGap≠B.layout.rightGap) :
    compressedSite B.layout (expandedSite J)
      (expanded_contains_fresh B J hB).1 (expanded_contains_fresh B J hB).2 hgap=J := by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    rfl
  · apply Fin.ext
    change (J.stop+2)-2=J.stop
    omega

end ContainingInterval
end EllipsoidFitting.Graph.FiniteOpenDoubleGap

end

/-! ## `open_clean_leading_lift_inside` -/

section

/-! Reverse leading transport in the genuine containing-inside branch.
The upper interval and its closure are constructed literally. The sample
root connection and deficit comparison are the generated minimum laws. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval
open InitialWrapHermite CompressedLiftGram LeadingInterval
open FiniteOpenDoubleGap.ContainingInterval
variable {F C : Type} {n : ℕ}

theorem expanded_inside_leading (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (B : Boundary n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hP : CrossMates r B P)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (cleanRawInsert r B.layout B.side π P))
    (J : Site n) (hB : ∀j : Fin 2,ContainsEdge J (B.endpoint j).1)
    (hgap : B.layout.leftGap≠B.layout.rightGap) (hJ : Leading r fc U J P hp) :
    Leading r fc U (expandedSite J) (cleanRawInsert r B.layout B.side π P) hp' := by
  let I:=expandedSite J
  have hf:=expanded_contains_fresh B J hB
  let J':=compressedSite B.layout I hf.1 hf.2 hgap
  have hJJ : J'=J := compressed_expanded_eq B J hB hgap
  have hlead : Leading r fc U J' P hp := by simpa only [hJJ] using hJ
  have hB' (j : Fin 2) : ContainsEdge J' (B.endpoint j).1 := by
    simpa only [hJJ] using hB j
  have hclosed:=containing_closed_of_compressed_closed r B.layout I hf.1 hf.2 hgap B.side π P hlead.choose
  let A:=B.restrictToSite J' hB'
  let hJ':=compressed_closed r B.layout I hf.1 hf.2 hgap B.side π P hclosed
  let P0:=raw r J' P hJ'
  let p:=pattern r fc U J' P hp hJ'
  let W:=pairing r fc U J' P hp hJ'
  let Q : GramMinimalConfiguration I.length:=
    ⟨pattern r fc U I (cleanRawInsert r B.layout B.side π P) hp' hclosed,
      ⟨pairing r fc U I (cleanRawInsert r B.layout B.side π P) hp' hclosed,
        minimal r fc U I (cleanRawInsert r B.layout B.side π P) hp' hclosed⟩⟩
  let hl:=compressedSite_length B.layout I hf.1 hf.2 hgap
  let Q':=gramMinimalConfigurationLengthEquiv hl.symm Q
  have hraw : gramMinimalConfigurationRaw Q'=gramOpenCleanRawPairing A π P0 :=
    castBackRaw hl Q _ (containing_inside_raw r B I hf.1 hf.2 hgap hB' π P hclosed)
  have hcross0:=restricted_boundary_crossMates r B P hP J' hJ' hB'
  have hcross : CrossMates NoSource.sourceDegree A ((NoSource.rawEquiv J'.length).symm P0) :=
    (gramOpenClean_crossMates_iff A P0).mpr hcross0
  have hδp : gramDimensionDeficit p=0 := hlead.choose_spec
  have hroot:=gramOpenedSample_root_connected_of_zero_deficit p W J'.length_pos hδp
  change (gramOpenedSampleSetoid P0).r 0 (Fin.last J'.length) at hroot
  have hd:=gramOpenClean_minimal_deficit A π p W (minimal r fc U J' P hp hJ')
    Q'.1 Q'.2.val Q'.2.property hraw hcross J'.length_pos hroot
  have hδ' : gramDimensionDeficit Q'.1=0:=hd.trans hδp
  have hc : gramDimensionDeficit Q'.1=gramDimensionDeficit Q.1:=
    gramMinimalConfigurationLengthEquiv_deficit hl.symm Q
  exact ⟨hclosed,hc.symm.trans hδ'⟩

end EllipsoidFitting.Graph.StationaryGramSource.OpenClean.Interval

end
