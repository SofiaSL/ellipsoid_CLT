import graph.multi.walk.clean.open_outward_rebuild
import graph.vertical.root.pair.fixed.source_walk_no_leading
import graph.offdiag.schur.leading
import graph.linear_interval_one_gap

/-!
# Gap no leading

This module collects the following parts, each in its own section:

- `literal_slot_transport`: Literal full-slot and raw-mate transport under an actual equality of copy lengths. This retains every original source factor and port.
- `intrinsic_no_leading`: The original closed-interval deficit is intrinsic to the actual raw matching. The external circle diagram is used only to derive properness, not as hidden state data. On every proper actual diagram th
- `intrinsic_interval_transport`: Exact original-slot recovery transports the entire local raw matching and hence its true deficit. Neither a global circle kernel nor an assumed leading predicate is part of the recovery data.
- `self_interval_chart`: The canonical per-walk interval is a literal original Gram interval, including both endpoint indices and every original Gaussian port. The whole-slot chart conjugates the original matching exactly.
- `no_leading_reference`: A per-walk original no-leading predicate is independent of the reference length used by the actual selected-walk chart. This follows from the literal interval sites, original slots, and conjugated mat
- `no_leading_walk_transport`: An exact original-slot embedding transports a full per-walk leading predicate only after matching ALL positive interval slots and all mates. Concrete clean branches supply these identities from their 
- `leading_interval_transport`: Pointwise leading interval transport is proved from the actual original-slot commuting square. This supplies the unequal-length gap branches without assuming any no-leading admissibility preservation.
- `gap_no_leading`: Actual original-slot single-gap transport of the whole per-walk no-leading condition. The concrete branches prove the old/fresh edge exclusions from genuine cross-copy mates before applying this lemma
-/

/-! ## `literal_slot_transport` -/

section

/-! Literal full-slot and raw-mate transport under an actual equality
of copy lengths. This retains every original source factor and port. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
variable {F I : Type} [Fintype I]

noncomputable def slotLengthCast (r : F→ℕ) {l k : I→ℕ} (h : l=k) :
    GlobalSlots (degree r l)≃GlobalSlots (degree r k):=by
  cases h
  exact Equiv.refl _

omit [Fintype I] in
theorem slotLengthCast_source (r : F→ℕ) {l k : I→ℕ} (h : l=k)
    (f : F) (u : Fin (r f)) :
    slotLengthCast r h ⟨.inl f,u⟩=⟨.inl f,u⟩:=by
  cases h
  rfl

omit [Fintype I] in
theorem slotLengthCast_gramSlot (r : F→ℕ) {l k : I→ℕ} (h : l=k)
    (a : Edge l) (u t : Fin 2) :
    slotLengthCast r h (gramSlot r l a u t)=gramSlot r k (edgeLengthCast h a) u t:=by
  cases h
  rfl

omit [Fintype I] in
theorem rawLengthCast_mate (r : F→ℕ) {l k : I→ℕ} (h : l=k)
    (P : RawPairing r l) (z : GlobalSlots (degree r l)) :
    (rawLengthCast r h P).val (slotLengthCast r h z)=slotLengthCast r h (P.val z):=by
  cases h
  rfl
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `intrinsic_no_leading` -/

section

/-! The original closed-interval deficit is intrinsic to the actual raw
matching. The external circle diagram is used only to derive properness,
not as hidden state data. On every proper actual diagram this predicate
is exactly the existing leading-interval predicate. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.IntrinsicLeading
open InitialWrapHermite CompressedLiftGram LeadingInterval
variable {F G C : Type} {n N : ℕ}

noncomputable def deficit (r : F→ℕ) (J : Site n) (P : RawPairing r n) (h : Closed r J P) : ℤ:=
  2*(J.length : ℤ)+2-(2*(Nat.card (Quotient (gramSampleSetoid (raw r J P h))) : ℤ)+
    (Nat.card (Quotient (gramCoordinateSetoid (raw r J P h))) : ℤ))

def Leading (r : F→ℕ) (J : Site n) (P : RawPairing r n) : Prop:=
  ∃h : Closed r J P,deficit r J P h=0

def NoLeading (r : F→ℕ) (P : RawPairing r n) : Prop:=∀J : Site n,¬Leading r J P

 theorem deficit_eq_pattern (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (J : Site n) (P : RawPairing r n) (hp : GramProper r fc U P) (h : Closed r J P) :
    deficit r J P h=gramDimensionDeficit (pattern r fc U J P hp h):=rfl

 theorem leading_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (J : Site n) (P : RawPairing r n) (hp : GramProper r fc U P) :
    Leading r J P↔LeadingInterval.Leading r fc U J P hp:=Iff.rfl

 theorem noLeading_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (P : RawPairing r n) (hp : GramProper r fc U P) :
    NoLeading r P↔LeadingInterval.NoLeading r fc U P hp:=Iff.rfl

 theorem embedded_closed_iff (r : F→ℕ) (s : G→ℕ)
    (J : Site n) (K : Site N) (P : RawPairing r n) (Q : RawPairing s N)
    (H : GlobalSlots (degree r n)↪GlobalSlots (degree s N))
    (E : GramWickSlot K.length≃GramWickSlot J.length)
    (hslot : ∀z,slot s K z=H (slot r J (E z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) : Closed s K Q↔Closed r J P := by
  constructor
  · intro h z
    obtain ⟨w,hw⟩:=h (E.symm z)
    refine ⟨E w,?_⟩
    rw [hslot,hslot,hm] at hw
    have hh:=H.injective hw
    simpa only [E.apply_symm_apply] using hh
  · intro h z
    obtain ⟨w,hw⟩:=h (E z)
    refine ⟨E.symm w,?_⟩
    rw [hslot,hslot,hm,E.apply_symm_apply]
    exact congrArg H hw

 theorem embedded_raw (r : F→ℕ) (s : G→ℕ)
    (J : Site n) (K : Site N) (P : RawPairing r n) (Q : RawPairing s N)
    (H : GlobalSlots (degree r n)↪GlobalSlots (degree s N))
    (hL : K.length=J.length)
    (hslot : ∀z,slot s K z=H (slot r J (gramWickSlotLengthCast hL z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) (h : Closed r J P) (h' : Closed s K Q) :
    gramRawLengthCast hL (raw s K Q h')=raw r J P h := by
  let E:=gramWickSlotLengthCast hL
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩:=E.surjective z
  have hh:=raw_original s K Q h' w
  rw [hslot,hslot,hm] at hh
  have he:=H.injective hh
  rw [gramRawLengthCast_mate]
  exact slot_injective r J (he.trans (raw_original r J P h (E w)).symm)
end EllipsoidFitting.Graph.StationaryGramSource.IntrinsicLeading

namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F I C : Type}

noncomputable def NoLeadingWalk (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l) (b : I) : Prop:=
  StationaryGramSource.IntrinsicLeading.NoLeading (OpenClean.retainedDegree r l b)
    (OpenClean.selfRaw r l b P)

 theorem noLeadingWalk_iff (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l) (b : I)
    (fc : OpenClean.RetainedFactor (F:=F) l b→ C) (U : Setoid C)
    (hp : StationaryGramSource.LeadingInterval.GramProper (OpenClean.retainedDegree r l b)
      fc U (OpenClean.selfRaw r l b P)) :
    NoLeadingWalk r l P b↔StationaryGramSource.LeadingInterval.NoLeading
      (OpenClean.retainedDegree r l b) fc U (OpenClean.selfRaw r l b P) hp:=Iff.rfl
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `intrinsic_interval_transport` -/

section

/-! Exact original-slot recovery transports the entire local raw
matching and hence its true deficit. Neither a global circle kernel nor
an assumed leading predicate is part of the recovery data. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource.IntrinsicLeading
open InitialWrapHermite CompressedLiftGram LeadingInterval
variable {F G : Type} {n N : ℕ}

noncomputable def rawDeficit {n : ℕ} (P : GramRawPairing n) : ℤ:=
  2*(n : ℤ)+2-(2*(Nat.card (Quotient (gramSampleSetoid P)) : ℤ)+
    (Nat.card (Quotient (gramCoordinateSetoid P)) : ℤ))

 theorem rawDeficit_lengthCast {n N : ℕ} (h : n=N) (P : GramRawPairing n) :
    rawDeficit (gramRawLengthCast h P)=rawDeficit P := by
  cases h
  rfl

 theorem embedded_deficit (r : F→ℕ) (s : G→ℕ)
    (J : Site n) (K : Site N) (P : RawPairing r n) (Q : RawPairing s N)
    (H : GlobalSlots (degree r n)↪GlobalSlots (degree s N))
    (hL : K.length=J.length)
    (hslot : ∀z,slot s K z=H (slot r J (gramWickSlotLengthCast hL z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) (h : Closed r J P) (h' : Closed s K Q) :
    deficit s K Q h'=deficit r J P h := by
  have hr:=embedded_raw r s J K P Q H hL hslot hm h h'
  change rawDeficit (raw s K Q h')=rawDeficit (raw r J P h)
  exact (rawDeficit_lengthCast hL (raw s K Q h')).symm.trans (congrArg rawDeficit hr)

 theorem embedded_leading_iff (r : F→ℕ) (s : G→ℕ)
    (J : Site n) (K : Site N) (P : RawPairing r n) (Q : RawPairing s N)
    (H : GlobalSlots (degree r n)↪GlobalSlots (degree s N))
    (hL : K.length=J.length)
    (hslot : ∀z,slot s K z=H (slot r J (gramWickSlotLengthCast hL z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) :
    Leading s K Q↔Leading r J P := by
  have hc:=embedded_closed_iff r s J K P Q H (gramWickSlotLengthCast hL) hslot hm
  constructor
  · rintro ⟨h',hδ⟩
    exact ⟨hc.mp h',(embedded_deficit r s J K P Q H hL hslot hm (hc.mp h') h').symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(embedded_deficit r s J K P Q H hL hslot hm h (hc.mpr h)).trans hδ⟩

/-- A computed bijection of all literal positive intervals gives the
whole no-leading equivalence; it is not enough to compare raw streams. -/
 theorem noLeading_iff_of_site_equiv (r : F→ℕ) (s : G→ℕ)
    (P : RawPairing r n) (Q : RawPairing s N) (E : Site n≃Site N)
    (H : GlobalSlots (degree r n)↪GlobalSlots (degree s N))
    (hL : ∀J,(E J).length=J.length)
    (hslot : ∀J z,slot s (E J) z=H (slot r J (gramWickSlotLengthCast (hL J) z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) : NoLeading s Q↔NoLeading r P := by
  constructor
  · intro hno J hJ
    exact hno (E J) ((embedded_leading_iff r s J (E J) P Q H (hL J) (hslot J) hm).mpr hJ)
  · intro hno K hK
    obtain ⟨J,rfl⟩:=E.surjective K
    exact hno J ((embedded_leading_iff r s J (E J) P Q H (hL J) (hslot J) hm).mp hK)
end EllipsoidFitting.Graph.StationaryGramSource.IntrinsicLeading

end

/-! ## `self_interval_chart` -/

section

/-! The canonical per-walk interval is a literal original Gram interval,
including both endpoint indices and every original Gaussian port. The
whole-slot chart conjugates the original matching exactly. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open StationaryGramSource.LeadingInterval
variable {F I : Type} [Fintype I]

noncomputable def selfSlots (r : F→ℕ) (l : I→ℕ) (b : I) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) (l b))≃
      GlobalSlots (MultiWalkSource.degree r l):=
  (slotEquiv r l b (l b)).trans (slotLengthCast r (SchurSourcePhysical.Stationary.setLength_restore l b))

omit [Fintype I] in
private theorem cast_raw_mate (r : F→ℕ) {l k : I→ℕ} (h : l=k)
    (P : MultiWalkSource.RawPairing r k) (z : GlobalSlots (MultiWalkSource.degree r l)) :
    P.val (slotLengthCast r h z)=slotLengthCast r h
      ((Equiv.cast (congrArg (MultiWalkSource.RawPairing r) h.symm) P).val z) := by
  cases h
  rfl

 omit [Fintype I] in
 theorem selfSlots_mate (r : F→ℕ) (l : I→ℕ) (b : I)
    (P : MultiWalkSource.RawPairing r l)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) (l b))) :
    P.val (selfSlots r l b z)=selfSlots r l b ((selfRaw r l b P).val z) := by
  have hh:=cast_raw_mate r (SchurSourcePhysical.Stationary.setLength_restore l b) P (slotEquiv r l b (l b) z)
  rw [←selfRaw_rebuild r l b P,rawPairingEquiv_mate] at hh
  exact hh

 omit [Fintype I] in
 theorem slotLengthCast_fourPort (r : F→ℕ) {l k : I→ℕ} (h : l=k)
    (b : I) (e : Fin (l b)) (u : Fin 4) :
    slotLengthCast r h ⟨.inr ⟨b,(e,u)⟩,⟨0,by change 0<1;omega⟩⟩=
      ⟨.inr ⟨b,(Fin.cast (congrArg (fun L : I→ℕ=>L b) h) e,u)⟩,⟨0,by change 0<1;omega⟩⟩ := by
  cases h
  rfl

 omit [Fintype I] in
 theorem selfSlots_fourPort (r : F→ℕ) (l : I→ℕ) (b : I)
    (e : Fin (l b)) (u : Fin 4) :
    selfSlots r l b ⟨.inr (e,u),⟨0,by change 0<1;omega⟩⟩=
      ⟨.inr ⟨b,(e,u)⟩,⟨0,by change 0<1;omega⟩⟩ := by
  let e' : Fin (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength l b (l b) b):=
    ⟨e.val,by simpa only [CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_same] using e.isLt⟩
  change slotLengthCast r (SchurSourcePhysical.Stationary.setLength_restore l b)
    ⟨.inr ⟨b,(e',u)⟩,⟨0,by change 0<1;omega⟩⟩=_
  rw [slotLengthCast_fourPort]
  have he : Fin.cast (congrArg (fun L : I→ℕ=>L b) (SchurSourcePhysical.Stationary.setLength_restore l b)) e'=e:=Fin.ext rfl
  rw [he]

def intervalSlot (r : F→ℕ) (l : I→ℕ) (b : I) (J : Site (l b))
    (z : GramWickSlot J.length) : GlobalSlots (MultiWalkSource.degree r l):=
  ⟨.inr ⟨b,(edge J z.1.1,z.1.2)⟩,⟨0,by change 0<1;omega⟩⟩

 omit [Fintype I] in
 theorem selfSlots_interval (r : F→ℕ) (l : I→ℕ) (b : I) (J : Site (l b))
    (z : GramWickSlot J.length) :
    selfSlots r l b (slot (retainedDegree r l b) J z)=intervalSlot r l b J z :=
  selfSlots_fourPort r l b (edge J z.1.1) z.1.2

 omit [Fintype I] in
 theorem self_closed_iff (r : F→ℕ) (l : I→ℕ) (b : I)
    (P : MultiWalkSource.RawPairing r l) (J : Site (l b)) :
    Closed (retainedDegree r l b) J (selfRaw r l b P)↔
      ∀z : GramWickSlot J.length,∃w : GramWickSlot J.length,
        intervalSlot r l b J w=P.val (intervalSlot r l b J z) := by
  constructor
  · intro h z
    obtain ⟨w,hw⟩:=h z
    refine ⟨w,?_⟩
    have hh:=congrArg (selfSlots r l b) hw
    rw [←selfSlots_mate,selfSlots_interval,selfSlots_interval] at hh
    exact hh
  · intro h z
    obtain ⟨w,hw⟩:=h z
    refine ⟨w,?_⟩
    apply (selfSlots r l b).injective
    rw [←selfSlots_mate,selfSlots_interval,selfSlots_interval]
    exact hw
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `no_leading_reference` -/

section

/-! A per-walk original no-leading predicate is independent of the
reference length used by the actual selected-walk chart. This follows
from the literal interval sites, original slots, and conjugated mates;
no raw stream equivalence or circle oracle is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open StationaryGramSource.LeadingInterval
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same)
variable {F I : Type} [Fintype I]

omit [Fintype I] in
noncomputable def siteLengthEquiv {n N : ℕ} (h : n=N) : Site n≃Site N := by
  cases h
  exact Equiv.refl _

 theorem siteLengthEquiv_start {n N : ℕ} (h : n=N) (J : Site n) :
    (siteLengthEquiv h J).start=J.start := by cases h;rfl
 theorem siteLengthEquiv_length {n N : ℕ} (h : n=N) (J : Site n) :
    (siteLengthEquiv h J).length=J.length := by cases h;rfl

 omit [Fintype I] in
 theorem slotEquiv_fourPort (r : F→ℕ) (L : I→ℕ) (b : I) (n : ℕ)
    (e : Fin n) (u : Fin 4) :
    slotEquiv r L b n ⟨.inr (e,u),⟨0,by change 0<1;omega⟩⟩=
      ⟨.inr ⟨b,(Fin.cast (setLength_same L b n).symm e,u)⟩,⟨0,by change 0<1;omega⟩⟩:=rfl

noncomputable def referenceSelfSlots (r : F→ℕ) (L : I→ℕ) (b : I) (n : ℕ) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree r L b) n)≃
      GlobalSlots (StationaryGramSource.degree (retainedDegree r (setLength L b n) b)
        (setLength L b n b)):=
  (slotEquiv r L b n).trans (selfSlots r (setLength L b n) b).symm

 omit [Fintype I] in
 theorem referenceSelfSlots_mate (r : F→ℕ) (L : I→ℕ) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree r L b) n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r L b) n)) :
    (selfRaw r (setLength L b n) b (rawPairingEquiv r L b n P)).val
      (referenceSelfSlots r L b n z)=referenceSelfSlots r L b n (P.val z) := by
  apply (selfSlots r (setLength L b n) b).injective
  simp only [referenceSelfSlots,Equiv.trans_apply,Equiv.apply_symm_apply]
  have hh:=selfSlots_mate r (setLength L b n) b (rawPairingEquiv r L b n P)
    ((selfSlots r (setLength L b n) b).symm (slotEquiv r L b n z))
  simp only [Equiv.apply_symm_apply] at hh
  exact hh.symm.trans (rawPairingEquiv_mate r L b n P z)

 omit [Fintype I] in
 theorem referenceSelfSlots_interval (r : F→ℕ) (L : I→ℕ) (b : I) (n : ℕ)
    (J : Site n) (z : GramWickSlot (siteLengthEquiv (setLength_same L b n).symm J).length) :
    slot (retainedDegree r (setLength L b n) b)
      (siteLengthEquiv (setLength_same L b n).symm J) z=
      referenceSelfSlots r L b n (slot (retainedDegree r L b) J
        (gramWickSlotLengthCast (siteLengthEquiv_length (setLength_same L b n).symm J) z)) := by
  let K:=siteLengthEquiv (setLength_same L b n).symm J
  let hK:=siteLengthEquiv_length (setLength_same L b n).symm J
  let E:=gramWickSlotLengthCast hK
  apply (selfSlots r (setLength L b n) b).injective
  change selfSlots r (setLength L b n) b (slot (retainedDegree r (setLength L b n) b) K z)=
    selfSlots r (setLength L b n) b (referenceSelfSlots r L b n (slot (retainedDegree r L b) J (E z)))
  rw [selfSlots_interval]
  simp only [referenceSelfSlots,Equiv.trans_apply,Equiv.apply_symm_apply]
  change intervalSlot r (setLength L b n) b K z=
    slotEquiv r L b n ⟨.inr (edge J (E z).1.1,(E z).1.2),⟨0,by change 0<1;omega⟩⟩
  rw [slotEquiv_fourPort]
  have he : edge K z.1.1=Fin.cast (setLength_same L b n).symm (edge J (E z).1.1) := by
    apply Fin.ext
    change K.start+z.1.1.val=J.start+(E z).1.1.val
    have hs : K.start=J.start:=siteLengthEquiv_start (setLength_same L b n).symm J
    rw [hs]
    exact congrArg (fun a : ℕ=>J.start+a) (gramWickSlotLengthCast_edge_val hK z).symm
  have hp : z.1.2=(E z).1.2:=(gramWickSlotLengthCast_port hK z).symm
  exact congrArg (fun eu : Fin (setLength L b n b)×Fin 4=>
    (⟨.inr ⟨b,eu⟩,⟨0,by change 0<1;omega⟩⟩ : GlobalSlots (MultiWalkSource.degree r (setLength L b n))))
      (Prod.ext he hp)

 omit [Fintype I] in
 theorem noLeadingWalk_reference_iff (r : F→ℕ) (L : I→ℕ) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree r L b) n) :
    MultiWalkSource.NoLeadingWalk r (setLength L b n) (rawPairingEquiv r L b n P) b↔
      StationaryGramSource.IntrinsicLeading.NoLeading (retainedDegree r L b) P :=
  StationaryGramSource.IntrinsicLeading.noLeading_iff_of_site_equiv
    (retainedDegree r L b) (retainedDegree r (setLength L b n) b) P
    (selfRaw r (setLength L b n) b (rawPairingEquiv r L b n P))
    (siteLengthEquiv (setLength_same L b n).symm) (referenceSelfSlots r L b n).toEmbedding
    (siteLengthEquiv_length (setLength_same L b n).symm)
    (referenceSelfSlots_interval r L b n) (referenceSelfSlots_mate r L b n P)
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `no_leading_walk_transport` -/

section

/-! An exact original-slot embedding transports a full per-walk leading
predicate only after matching ALL positive interval slots and all mates.
Concrete clean branches supply these identities from their actual charts. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open StationaryGramSource.LeadingInterval
variable {F I : Type} [Fintype I]

 omit [Fintype I] in
 theorem noLeadingWalk_transport_iff (r : F→ℕ) (l k : I→ℕ) (b c : I)
    (P : MultiWalkSource.RawPairing r l) (Q : MultiWalkSource.RawPairing r k)
    (H : GlobalSlots (MultiWalkSource.degree r l)↪GlobalSlots (MultiWalkSource.degree r k))
    (hn : l b=k c)
    (hslot : ∀(J : Site (l b)) (z : GramWickSlot (siteLengthEquiv hn J).length),
      intervalSlot r k c (siteLengthEquiv hn J) z=
        H (intervalSlot r l b J (gramWickSlotLengthCast (siteLengthEquiv_length hn J) z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) :
    MultiWalkSource.NoLeadingWalk r k Q c↔MultiWalkSource.NoLeadingWalk r l P b := by
  let A:=selfSlots r l b
  let D:=selfSlots r k c
  let E : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) (l b))↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree r k c) (k c)):=
    A.toEmbedding.trans (H.trans D.symm.toEmbedding)
  have hE (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) (l b))) :
      (selfRaw r k c Q).val (E z)=E ((selfRaw r l b P).val z) := by
    apply D.injective
    simp only [E,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
    have hh:=selfSlots_mate r k c Q (D.symm (H (A z)))
    change Q.val (D (D.symm (H (A z))))=D ((selfRaw r k c Q).val (D.symm (H (A z)))) at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm.trans ((hm (A z)).trans (congrArg H (selfSlots_mate r l b P z)))
  have hs (J : Site (l b)) (z : GramWickSlot (siteLengthEquiv hn J).length) :
      slot (retainedDegree r k c) (siteLengthEquiv hn J) z=
        E (slot (retainedDegree r l b) J (gramWickSlotLengthCast (siteLengthEquiv_length hn J) z)) := by
    apply D.injective
    change D (slot (retainedDegree r k c) (siteLengthEquiv hn J) z)=
      D (D.symm (H (A (slot (retainedDegree r l b) J
        (gramWickSlotLengthCast (siteLengthEquiv_length hn J) z)))))
    rw [Equiv.apply_symm_apply]
    exact (selfSlots_interval r k c (siteLengthEquiv hn J) z).trans
      ((hslot J z).trans (congrArg H (selfSlots_interval r l b J _)).symm)
  exact StationaryGramSource.IntrinsicLeading.noLeading_iff_of_site_equiv
    (retainedDegree r l b) (retainedDegree r k c) (selfRaw r l b P) (selfRaw r k c Q)
    (siteLengthEquiv hn) E (siteLengthEquiv_length hn) hs hE
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `leading_interval_transport` -/

section

/-! Pointwise leading interval transport is proved from the actual
original-slot commuting square. This supplies the unequal-length gap
branches without assuming any no-leading admissibility preservation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite CompressedLiftGram
open StationaryGramSource.LeadingInterval
variable {F I : Type} [Fintype I]

noncomputable def WalkLeading (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l) (b : I)
    (J : Site (l b)) : Prop:=
  StationaryGramSource.IntrinsicLeading.Leading (OpenClean.retainedDegree r l b) J
    (OpenClean.selfRaw r l b P)

namespace OpenClean
 omit [Fintype I] in
 theorem leadingWalk_interval_transport_iff (r : F→ℕ) (l k : I→ℕ) (b c : I)
    (P : MultiWalkSource.RawPairing r l) (Q : MultiWalkSource.RawPairing r k)
    (H : GlobalSlots (MultiWalkSource.degree r l)↪GlobalSlots (MultiWalkSource.degree r k))
    (J : Site (l b)) (K : Site (k c)) (hL : K.length=J.length)
    (hslot : ∀z,intervalSlot r k c K z=H (intervalSlot r l b J (gramWickSlotLengthCast hL z)))
    (hm : ∀z,Q.val (H z)=H (P.val z)) : WalkLeading r k Q c K↔WalkLeading r l P b J := by
  let A:=selfSlots r l b
  let D:=selfSlots r k c
  let E : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) (l b))↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree r k c) (k c)):=
    A.toEmbedding.trans (H.trans D.symm.toEmbedding)
  have hE (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) (l b))) :
      (selfRaw r k c Q).val (E z)=E ((selfRaw r l b P).val z) := by
    apply D.injective
    simp only [E,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
    have hh:=selfSlots_mate r k c Q (D.symm (H (A z)))
    change Q.val (D (D.symm (H (A z))))=D ((selfRaw r k c Q).val (D.symm (H (A z)))) at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm.trans ((hm (A z)).trans (congrArg H (selfSlots_mate r l b P z)))
  have hs (z : GramWickSlot K.length) :
      slot (retainedDegree r k c) K z=E (slot (retainedDegree r l b) J (gramWickSlotLengthCast hL z)) := by
    apply D.injective
    change D (slot (retainedDegree r k c) K z)=
      D (D.symm (H (A (slot (retainedDegree r l b) J (gramWickSlotLengthCast hL z)))))
    rw [Equiv.apply_symm_apply]
    exact (selfSlots_interval r k c K z).trans
      ((hslot z).trans (congrArg H (selfSlots_interval r l b J _)).symm)
  exact StationaryGramSource.IntrinsicLeading.embedded_leading_iff
    (retainedDegree r l b) (retainedDegree r k c) J K (selfRaw r l b P) (selfRaw r k c Q) E hL hs hE
end OpenClean
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `gap_no_leading` -/

section

/-! Actual original-slot single-gap transport of the whole per-walk
no-leading condition. The concrete branches prove the old/fresh edge
exclusions from genuine cross-copy mates before applying this lemma. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open StationaryGramSource.LeadingInterval
variable {F I : Type} [Fintype I]

def walkPortSlot (r : F→ℕ) (l : I→ℕ) (b : I) (e : Fin (l b)) (u : Fin 4) :
    GlobalSlots (MultiWalkSource.degree r l):=⟨.inr ⟨b,(e,u)⟩,⟨0,by change 0<1;omega⟩⟩

private theorem siteCast_length {n N : ℕ} (h : n=N) (J : Site n) :
    (siteLengthCast h J).length=J.length := by cases h;rfl

 omit [Fintype I] in
 theorem actualGap_noLeadingWalk_iff (r : F→ℕ) (l L : I→ℕ) (b : I)
    (P : MultiWalkSource.RawPairing r l) (Q : MultiWalkSource.RawPairing r L)
    (H : GlobalSlots (MultiWalkSource.degree r l)↪GlobalSlots (MultiWalkSource.degree r L))
    (hlen : L b=l b+1) (p : Fin (l b+1))
    (hm : ∀z,Q.val (H z)=H (P.val z))
    (hg : ∀(e : Fin (l b)) (u : Fin 4),H (walkPortSlot r l b e u)=
      walkPortSlot r L b (Fin.cast hlen.symm (p.succAbove e)) u)
    (hOld : ∀J : Site (l b),Closed (retainedDegree r l b) J (selfRaw r l b P)→
      J.stop≤ p.val ∨ p.val≤ J.start)
    (hNew : ∀K : Site (L b),Closed (retainedDegree r L b) K (selfRaw r L b Q)→
      ¬(K.start≤ p.val ∧ p.val< K.stop)) :
    MultiWalkSource.NoLeadingWalk r L Q b↔MultiWalkSource.NoLeadingWalk r l P b := by
  change (∀K : Site (L b),¬WalkLeading r L Q b K)↔∀J : Site (l b),¬WalkLeading r l P b J
  constructor
  · intro hno J hJ
    let ho:=hOld J hJ.1
    let K0:=liftSiteAway p J ho
    let K:=siteLengthCast hlen.symm K0
    have hc : K.length=K0.length:=siteCast_length hlen.symm K0
    have hL : K.length=J.length:=hc.trans (liftSiteAway_length p J ho)
    apply hno K
    apply (leadingWalk_interval_transport_iff r l L b b P Q H J K hL ?_ hm).mpr hJ
    intro z
    let w:=gramWickSlotLengthCast hL z
    have hew : Fin.cast (liftSiteAway_length p J ho) (Fin.cast hc z.1.1)=w.1.1 := by
      apply Fin.ext
      simpa only [Fin.val_cast] using (gramWickSlotLengthCast_edge_val hL z).symm
    have he0:=liftSiteAway_edge p J ho (Fin.cast hc z.1.1)
    rw [hew] at he0
    have he : edge K z.1.1=Fin.cast hlen.symm (p.succAbove (edge J w.1.1)) := by
      apply Fin.ext
      change K.start+z.1.1.val=(p.succAbove (edge J w.1.1)).val
      have hs : K.start=K0.start:=siteLengthCast_start hlen.symm K0
      rw [hs]
      have hh:=congrArg Fin.val he0
      simpa only [Fin.val_cast,edge] using hh
    have hp : z.1.2=w.1.2:=(gramWickSlotLengthCast_port hL z).symm
    have hpair : ((edge K z.1.1,z.1.2) : Fin (L b)×Fin 4)=
        (Fin.cast hlen.symm (p.succAbove (edge J w.1.1)),w.1.2):=Prod.ext he hp
    have hleft : intervalSlot r L b K z=walkPortSlot r L b
        (Fin.cast hlen.symm (p.succAbove (edge J w.1.1))) w.1.2 :=
      congrArg (fun eu : Fin (L b)×Fin 4=>walkPortSlot r L b eu.1 eu.2) hpair
    exact hleft.trans (hg (edge J w.1.1) w.1.2).symm
  · intro hno K hK
    let K0:=siteLengthCast hlen K
    have hc : K0.length=K.length:=siteCast_length hlen K
    have hn : ¬(K0.start≤ p.val ∧ p.val< K0.stop) := by
      simpa only [K0,siteLengthCast_start,siteLengthCast_stop] using hNew K hK.1
    let J:=lowerSiteAway p K0 hn
    have hL : K.length=J.length:=hc.symm.trans (lowerSiteAway_length p K0 hn).symm
    apply hno J
    apply (leadingWalk_interval_transport_iff r l L b b P Q H J K hL ?_ hm).mp hK
    intro z
    let w:=gramWickSlotLengthCast hL z
    let i : Fin K0.length:=Fin.cast hc.symm z.1.1
    have hew : Fin.cast (lowerSiteAway_length p K0 hn).symm i=w.1.1 := by
      apply Fin.ext
      simpa only [i,Fin.val_cast] using (gramWickSlotLengthCast_edge_val hL z).symm
    have he0:=lowerSiteAway_edge p K0 hn i
    rw [hew] at he0
    have he : edge K z.1.1=Fin.cast hlen.symm (p.succAbove (edge J w.1.1)) := by
      apply Fin.ext
      change K.start+z.1.1.val=(p.succAbove (edge J w.1.1)).val
      have hh:=congrArg Fin.val he0
      change (p.succAbove (edge J w.1.1)).val=K0.start+i.val at hh
      have hs : K0.start=K.start:=siteLengthCast_start hlen K
      rw [hs] at hh
      simpa only [i,Fin.val_cast] using hh.symm
    have hp : z.1.2=w.1.2:=(gramWickSlotLengthCast_port hL z).symm
    have hpair : ((edge K z.1.1,z.1.2) : Fin (L b)×Fin 4)=
        (Fin.cast hlen.symm (p.succAbove (edge J w.1.1)),w.1.2):=Prod.ext he hp
    have hleft : intervalSlot r L b K z=walkPortSlot r L b
        (Fin.cast hlen.symm (p.succAbove (edge J w.1.1))) w.1.2 :=
      congrArg (fun eu : Fin (L b)×Fin 4=>walkPortSlot r L b eu.1 eu.2) hpair
    exact hleft.trans (hg (edge J w.1.1) w.1.2).symm
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end
