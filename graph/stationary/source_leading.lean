import graph.stationary.source
import graph.vertical.root.pair.linear.interval
import graph.stationary.source_gram
import graph.offdiag.gram.linear_leading

/-!
# Source leading

This module collects the following parts, each in its own section:

- `source_leading_intervals`: Positive literal Gram intervals in an arbitrary stationary original Hermite source. Only the source-free finite chronology is reused from the mixed-walk model. The retained factor type and degrees rem
- `source_leading_restriction`: Exact direct-interval restriction for arbitrary stationary sources. The shorter length and insertion position are computed from the literal site. Both raw matchings are recovered, and a genuine leadin
- `source_leading_parser`: Literal interval parsing for an arbitrary stationary Hermite source. The original retained factors never enter the local Gram chronology. Before/after intervals retain their exact matching, while a co
-/

/-! ## `source_leading_intervals` -/

section

/-! Positive literal Gram intervals in an arbitrary stationary original
Hermite source. Only the source-free finite chronology is reused from the
mixed-walk model. The retained factor type and degrees remain arbitrary;
no FramedShape realization is postulated. -/

open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F R C : Type} {n : ℕ}

/-- The singleton copy index carries chronology only, with no source data. -/
abbrev Site (n : ℕ) := LinearSite (fun _ : Unit=>n)

 theorem start_add_length (I : Site n) : I.start+I.length=I.stop :=
  VerticalRootPairGramWick.FreeLinearInterval.start_add_length I

 def edge (I : Site n) (e : Fin I.length) : Fin n:=
  ⟨I.start+e.val,by
    have h:=I.2.val.2.isLt
    have he:=e.isLt
    have hs:=start_add_length I
    change I.stop< n+1 at h
    omega⟩

 def factor (I : Site n) (f : GramTraceFactor I.length) : Factor F n:=.inr (edge I f.1,f.2)

 def slot (r : F→ℕ) (I : Site n) (z : GramWickSlot I.length) : GlobalSlots (degree r n):=
  ⟨factor I z.1,⟨0,by change 0<1;omega⟩⟩

 theorem factor_injective (I : Site n) : Function.Injective (factor (F:=F) I) := by
  intro x y h
  have hp:=Sum.inr.inj h
  apply Prod.ext
  · apply Fin.ext
    have he:=congrArg (fun z : Fin n×Fin 4=>z.1.val) hp
    change I.start+x.1.val=I.start+y.1.val at he
    omega
  · exact congrArg (fun z : Fin n×Fin 4=>z.2) hp

 theorem slot_injective (r : F→ℕ) (I : Site n) : Function.Injective (slot r I) := by
  intro z w h
  apply Sigma.ext (factor_injective I (congrArg Sigma.fst h))
  exact heq_of_eq (Subsingleton.elim _ _)

 def Closed (r : F→ℕ) (I : Site n) (P : RawPairing r n) : Prop:=
  ∀z : GramWickSlot I.length,∃w : GramWickSlot I.length,slot r I w=P.val (slot r I z)

noncomputable def mate (r : F→ℕ) (I : Site n) (P : RawPairing r n) (h : Closed r I P)
    (z : GramWickSlot I.length) : GramWickSlot I.length:=Classical.choose (h z)

 theorem mate_original (r : F→ℕ) (I : Site n) (P : RawPairing r n) (h : Closed r I P)
    (z : GramWickSlot I.length) : slot r I (mate r I P h z)=P.val (slot r I z):=
  Classical.choose_spec (h z)

 theorem mate_involutive (r : F→ℕ) (I : Site n) (P : RawPairing r n) (h : Closed r I P) :
    Function.Involutive (mate r I P h) := by
  intro z
  apply slot_injective r I
  rw [mate_original,mate_original,P.property.1]

noncomputable def raw (r : F→ℕ) (I : Site n) (P : RawPairing r n) (h : Closed r I P) :
    GramRawPairing I.length := by
  let f:=mate r I P h
  have hf : Function.Involutive f:=mate_involutive r I P h
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro z he
  have hh:=congrArg (factor (F:=F) I) he
  change (slot r I (f z)).1=(slot r I z).1 at hh
  rw [mate_original] at hh
  exact P.property.2 _ hh

 theorem raw_original (r : F→ℕ) (I : Site n) (P : RawPairing r n) (h : Closed r I P)
    (z : GramWickSlot I.length) : slot r I ((raw r I P h).val z)=P.val (slot r I z) :=
  mate_original r I P h z

 def circle (I : Site n) (c : GramCoordinateOccurrence I.length) : PhysicalCircle C n:=
  .inr (edge I c.1,c.2)

 def row (I : Site n) (j : Fin (I.length+1)) : PhysicalRow R n:=
  .inr ⟨I.start+j.val,by
    have h:=I.2.val.2.isLt
    have hj:=j.isLt
    have hs:=start_add_length I
    change I.stop< n+1 at h
    omega⟩

 theorem factor_circle (fc : F→ C) (I : Site n) (f : GramTraceFactor I.length) :
    factorCircle fc n (factor I f)=circle (C:=C) I (gramFactorCoordinate f) := by
  rcases f with ⟨e,u⟩
  fin_cases u <;> norm_num [factorCircle,factor,circle,gramFactorCoordinate,edge]

 theorem factor_row (a : F→ R ⊕ Fin 2) (I : Site n) (f : GramTraceFactor I.length) :
    factorRow a n (factor I f)=row (R:=R) I (gramFactorOpenedSample f) := by
  rcases f with ⟨e,u⟩
  fin_cases u
  · rfl
  · rfl
  · apply congrArg Sum.inr
    apply Fin.ext
    change I.start+e.val+1=I.start+(e.val+1)
    omega
  · apply congrArg Sum.inr
    apply Fin.ext
    change I.start+e.val+1=I.start+(e.val+1)
    omega

 theorem coordinate_le (r : F→ℕ) (fc : F→ C) (U : Setoid C) (I : Site n)
    (P : RawPairing r n) (h : Closed r I P) :
    gramCoordinateSetoid (raw r I P h) ≤ Setoid.comap (circle (C:=C) I) (circleSetoid r fc n U P) := by
  apply Setoid.eqvGen_le
  intro a b hab
  cases hab with
  | mate z =>
    have hh:=circleSetoid_mate r fc n U P (slot r I z)
    rw [←raw_original r I P h z] at hh
    change (circleSetoid r fc n U P).r
      (factorCircle fc n (factor I ((raw r I P h).val z).1)) (factorCircle fc n (factor I z.1)) at hh
    rw [factor_circle,factor_circle] at hh
    exact hh

 theorem opened_le (r : F→ℕ) (a : F→ R ⊕ Fin 2) (I : Site n)
    (P : RawPairing r n) (h : Closed r I P) :
    gramOpenedSampleSetoid (raw r I P h) ≤ Setoid.comap (row (R:=R) I) (rowSetoid r a n P) := by
  apply Setoid.eqvGen_le
  intro x y hxy
  cases hxy with
  | mate z =>
    have hh:=rowSetoid_mate r a n P (slot r I z)
    rw [←raw_original r I P h z] at hh
    change (rowSetoid r a n P).r
      (factorRow a n (factor I ((raw r I P h).val z).1)) (factorRow a n (factor I z.1)) at hh
    rw [factor_row,factor_row] at hh
    exact hh

 def GramProper (r : F→ℕ) (fc : F→ C) (U : Setoid C) (P : RawPairing r n) : Prop:=
  ∀e : Fin n,¬(circleSetoid r fc n U P).r (.inr (e,0)) (.inr (e,1))

 theorem gramProper_of_label_distinct (r : F→ℕ) (fc : F→ C) (U : Setoid C) (P : RawPairing r n)
    {d : ℕ} (L : Quotient (circleSetoid r fc n U P)→ Fin d)
    (hL : ∀e : Fin n,L (Quotient.mk _ (.inr (e,0)))≠L (Quotient.mk _ (.inr (e,1)))) :
    GramProper r fc U P := by
  intro e he
  exact hL e (congrArg L (Quotient.sound he))

noncomputable def pattern (r : F→ℕ) (fc : F→ C) (U : Setoid C) (I : Site n)
    (P : RawPairing r n) (hp : GramProper r fc U P) (h : Closed r I P) : GramWickPattern I.length where
  sample:=gramSampleSetoid (raw r I P h)
  coordinate:=gramCoordinateSetoid (raw r I P h)
  coordinate_distinct e he:=hp (edge I e) (coordinate_le r fc U I P h he)

noncomputable def pairing (r : F→ℕ) (fc : F→ C) (U : Setoid C) (I : Site n)
    (P : RawPairing r n) (hp : GramProper r fc U P) (h : Closed r I P) :
    GramPatternPairing (pattern r fc U I P hp h) := by
  refine ⟨raw r I P h,?_⟩
  intro z
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate z))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate z))

 theorem minimal (r : F→ℕ) (fc : F→ C) (U : Setoid C) (I : Site n)
    (P : RawPairing r n) (hp : GramProper r fc U P) (h : Closed r I P) :
    gramMinimalPattern (pairing r fc U I P hp h)=pattern r fc U I P hp h :=
  GramWickPattern.ext rfl rfl

 def Leading (r : F→ℕ) (fc : F→ C) (U : Setoid C) (I : Site n)
    (P : RawPairing r n) (hp : GramProper r fc U P) : Prop:=
  ∃h : Closed r I P,gramDimensionDeficit (pattern r fc U I P hp h)=0

 theorem leading_boundary (r : F→ℕ) (a : F→ R ⊕ Fin 2) (fc : F→ C) (U : Setoid C) (I : Site n)
    (P : RawPairing r n) (hp : GramProper r fc U P) (h : Closed r I P)
    (hδ : gramDimensionDeficit (pattern r fc U I P hp h)=0) :
    (rowSetoid r a n P).r (row (R:=R) I 0) (row (R:=R) I (Fin.last I.length)) :=
  opened_le r a I P h (gramOpenedSample_root_connected_of_zero_deficit
    (pattern r fc U I P hp h) (pairing r fc U I P hp h) I.length_pos hδ)

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_leading_restriction` -/

section

/-! Exact direct-interval restriction for arbitrary stationary sources.
The shorter length and insertion position are computed from the literal
site. Both raw matchings are recovered, and a genuine leading local word
preserves the full original Gaussian dimension deficit. -/

open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
variable {F R C : Type} {n N : ℕ}

noncomputable def rawLengthCast (r : F→ℕ) (h : n=N) (P : RawPairing r n) : RawPairing r N:=
  cast (congrArg (RawPairing r) h) P

noncomputable def slotLengthEquiv (r : F→ℕ) (h : n=N) :
    GlobalSlots (degree r n)≃GlobalSlots (degree r N):=
  Equiv.cast (congrArg (fun s=>GlobalSlots (degree r s)) h)

noncomputable def factorLengthEquiv (h : n=N) : Factor F n≃Factor F N:=
  Equiv.cast (congrArg (Factor F) h)

 theorem slotLengthEquiv_factor (r : F→ℕ) (h : n=N) (z : GlobalSlots (degree r n)) :
    (slotLengthEquiv r h z).1=factorLengthEquiv h z.1:=by cases h;rfl

 theorem slotLengthEquiv_ordinal (r : F→ℕ) (h : n=N) (z : GlobalSlots (degree r n)) :
    (slotLengthEquiv r h z).2.val=z.2.val:=by cases h;rfl

 theorem factorLengthEquiv_gram (h : n=N) (e : Fin n) (u : Fin 4) :
    factorLengthEquiv (F:=F) h (.inr (e,u))=.inr (Fin.cast h e,u):=by cases h;rfl

 theorem rawLengthCast_unmate (r : F→ℕ) (h : n=N) (P : RawPairing r N)
    (z : GlobalSlots (degree r n)) :
    slotLengthEquiv r h ((rawLengthCast r h.symm P).val z)=P.val (slotLengthEquiv r h z):=by cases h;rfl

 theorem rawLengthCast_apply_symm (r : F→ℕ) (h : n=N) (P : RawPairing r N) :
    rawLengthCast r h (rawLengthCast r h.symm P)=P:=by cases h;rfl

 theorem gramProper_rawLengthCast_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (h : n=N) (P : RawPairing r n) :
    GramProper r fc U (rawLengthCast r h P)↔GramProper r fc U P:=by cases h;rfl

 def lowerLength (I : Site n) : ℕ:=n-I.length

 theorem lower_add_length (I : Site n) : lowerLength I+I.length=n:=by
  have h : I.length≤ n:=I.length_le
  exact Nat.sub_add_cancel h

 def position (I : Site n) : Fin (lowerLength I+1):=
  ⟨I.start,by
    have hs:=I.2.property
    have ht:=I.2.val.2.isLt
    change I.start< I.stop at hs
    change I.stop< n+1 at ht
    dsimp [lowerLength,VerticalRootPairGramWick.FreeInterval.LinearSite.length]
    omega⟩

private theorem originalSlot_ext {r : F→ℕ} {n : ℕ} (z w : GlobalSlots (degree r n))
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b:=Fin.ext hv
  subst b
  rfl

 theorem siteSlot_graft (r : F→ℕ) (I : Site n) (z : GramWickSlot I.length) :
    slotLengthEquiv r (lower_add_length I)
      (StationaryGramSource.slotEquiv r (position I) (.inr z))=slot r I z:=by
  apply originalSlot_ext
  · rw [slotLengthEquiv_factor,StationaryGramSource.slotEquiv_new_factor,StationaryGramSource.factorEquiv_new]
    rw [factorLengthEquiv_gram]
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      rfl
    · rfl
  · rw [slotLengthEquiv_ordinal]
    change z.2.val=0
    have hz:=z.2.isLt
    change z.2.val<1 at hz
    omega

 theorem closed_iff_intervalMateClosed (r : F→ℕ) (I : Site n) (P : RawPairing r n) :
    Closed r I P↔IntervalMateClosed r (position I) (rawLengthCast r (lower_add_length I).symm P):=by
  let h:=lower_add_length I
  let Q:=rawLengthCast r h.symm P
  let E:=slotLengthEquiv r h
  constructor
  · intro hI z
    obtain ⟨w,hw⟩:=hI z
    refine ⟨w,?_⟩
    apply E.injective
    calc
      E (StationaryGramSource.slotEquiv r (position I) (.inr w))=slot r I w:=siteSlot_graft r I w
      _=P.val (slot r I z):=hw
      _=P.val (E (StationaryGramSource.slotEquiv r (position I) (.inr z))):=
        congrArg P.val (siteSlot_graft r I z).symm
      _=E (Q.val (StationaryGramSource.slotEquiv r (position I) (.inr z))):=
        (rawLengthCast_unmate r h P _).symm
  · intro hI z
    obtain ⟨w,hw⟩:=hI z
    refine ⟨w,?_⟩
    calc
      slot r I w=E (StationaryGramSource.slotEquiv r (position I) (.inr w)):=(siteSlot_graft r I w).symm
      _=E (Q.val (StationaryGramSource.slotEquiv r (position I) (.inr z))):=congrArg E hw
      _=P.val (E (StationaryGramSource.slotEquiv r (position I) (.inr z))):=rawLengthCast_unmate r h P _
      _=P.val (slot r I z):=congrArg P.val (siteSlot_graft r I z)

noncomputable def retainedRaw (r : F→ℕ) (I : Site n) (P : RawPairing r n) (h : Closed r I P) :
    RawPairing r (lowerLength I):=
  intervalRetainedRaw r (position I) (rawLengthCast r (lower_add_length I).symm P)
    ((closed_iff_intervalMateClosed r I P).mp h)

 theorem localRaw_eq (r : F→ℕ) (I : Site n) (P : RawPairing r n) (h : Closed r I P) :
    raw r I P h=intervalLocalRaw r (position I) (rawLengthCast r (lower_add_length I).symm P)
      ((closed_iff_intervalMateClosed r I P).mp h):=by
  let hN:=lower_add_length I
  let Q:=rawLengthCast r hN.symm P
  let hI:=(closed_iff_intervalMateClosed r I P).mp h
  apply Wick.Pairing.ext
  intro z
  apply slot_injective r I
  calc
    slot r I ((raw r I P h).val z)=P.val (slot r I z):=raw_original r I P h z
    _=P.val (slotLengthEquiv r hN (StationaryGramSource.slotEquiv r (position I) (.inr z))):=
      congrArg P.val (siteSlot_graft r I z).symm
    _=slotLengthEquiv r hN (Q.val (StationaryGramSource.slotEquiv r (position I) (.inr z))):=
      (rawLengthCast_unmate r hN P _).symm
    _=slotLengthEquiv r hN (StationaryGramSource.slotEquiv r (position I)
        (.inr ((intervalLocalRaw r (position I) Q hI).val z))):=
      congrArg (slotLengthEquiv r hN) (intervalLocalMate_spec r (position I) Q hI z).symm
    _=slot r I ((intervalLocalRaw r (position I) Q hI).val z):=siteSlot_graft r I _

 theorem raw_rebuild (r : F→ℕ) (I : Site n) (P : RawPairing r n) (h : Closed r I P) :
    rawLengthCast r (lower_add_length I) (rawInsert r (position I) (raw r I P h) (retainedRaw r I P h))=P:=by
  let hN:=lower_add_length I
  let Q:=rawLengthCast r hN.symm P
  let hI:=(closed_iff_intervalMateClosed r I P).mp h
  have hr : rawInsert r (position I) (raw r I P h) (retainedRaw r I P h)=Q:=
    (congrArg (fun L : GramRawPairing I.length=>rawInsert r (position I) L (retainedRaw r I P h))
      (localRaw_eq r I P h)).trans (intervalRaw_rebuild r (position I) Q hI)
  exact (congrArg (rawLengthCast r hN) hr).trans (rawLengthCast_apply_symm r hN P)

 theorem dimensionDeficit_rawLengthCast [Finite R] [Finite C] (r : F→ℕ)
    (a : F→ R ⊕ Fin 2) (fc : F→ C) (U : Setoid C) (B : ℕ) (h : n=N) (P : RawPairing r n) :
    dimensionDeficit r a fc U B N (rawLengthCast r h P)=dimensionDeficit r a fc U B n P:=by cases h;rfl

 theorem leading_retained_deficit [Finite R] [Finite C] (r : F→ℕ)
    (a : F→ R ⊕ Fin 2) (fc : F→ C) (U : Setoid C) (B : ℕ) (I : Site n)
    (P : RawPairing r n) (hp : GramProper r fc U P) (h : Closed r I P)
    (hδ : gramDimensionDeficit (pattern r fc U I P hp h)=0) :
    dimensionDeficit r a fc U B (lowerLength I) (retainedRaw r I P h)=dimensionDeficit r a fc U B n P:=by
  have hd:=leading_rawInsert_deficit r a fc U B (position I)
    (pattern r fc U I P hp h) (pairing r fc U I P hp h) I.length_pos hδ (retainedRaw r I P h)
  calc
    dimensionDeficit r a fc U B (lowerLength I) (retainedRaw r I P h)=
        dimensionDeficit r a fc U B (lowerLength I+I.length)
          (rawInsert r (position I) (raw r I P h) (retainedRaw r I P h)):=hd.symm
    _=dimensionDeficit r a fc U B n
        (rawLengthCast r (lower_add_length I) (rawInsert r (position I) (raw r I P h) (retainedRaw r I P h))):=
      (dimensionDeficit_rawLengthCast r a fc U B (lower_add_length I) _).symm
    _=dimensionDeficit r a fc U B n P:=congrArg (dimensionDeficit r a fc U B n) (raw_rebuild r I P h)

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_leading_parser` -/

section

/-! Literal interval parsing for an arbitrary stationary Hermite source.
The original retained factors never enter the local Gram chronology.
Before/after intervals retain their exact matching, while a containing
interval splits into its actual lower matching and the inserted word. -/

open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F R C : Type} {n t : ℕ}

private theorem originalSlot_ext_source_leading_parser {r : F→ℕ} {N : ℕ} (z w : GlobalSlots (degree r N))
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b:=Fin.ext hv
  subst b
  rfl

/-- The supplied leading word is recovered, rather than recorded as an
extra matching or generated-kernel assumption. -/
noncomputable def localLeading (r : F→ℕ) (fc : F→ C) (U : Setoid C) (I : Site n)
    (P : RawPairing r n) (hp : GramProper r fc U P) (h : Closed r I P)
    (hδ : gramDimensionDeficit (pattern r fc U I P hp h)=0) : GramZeroDefectSlice I.length:=
  ⟨⟨pattern r fc U I P hp h,⟨pairing r fc U I P hp h,minimal r fc U I P hp h⟩⟩,hδ⟩

 theorem localLeading_raw (r : F→ℕ) (fc : F→ C) (U : Setoid C) (I : Site n)
    (P : RawPairing r n) (hp : GramProper r fc U P) (h : Closed r I P)
    (hδ : gramDimensionDeficit (pattern r fc U I P hp h)=0) :
    gramMinimalConfigurationRaw (localLeading r fc U I P hp h hδ).val=raw r I P h:=rfl

 theorem rawInsert_interval_closed (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) :
    IntervalMateClosed r p (rawInsert r p Q P):=by
  intro z
  exact ⟨Q.val z,(rawInsert_new r p Q P z).symm⟩

 theorem rawInsert_interval_restrictions (r : F→ℕ) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n)
    (h : IntervalMateClosed r p (rawInsert r p Q P)) :
    intervalLocalRaw r p (rawInsert r p Q P) h=Q ∧
      intervalRetainedRaw r p (rawInsert r p Q P) h=P:=by
  have hh : (intervalLocalRaw r p (rawInsert r p Q P) h,
      intervalRetainedRaw r p (rawInsert r p Q P) h)=(Q,P):=
    rawInsert_joint_injective r p (intervalRaw_rebuild r p (rawInsert r p Q P) h)
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

noncomputable def graftSite (p : Fin (n+1)) (ht : 0< t) : Site (n+t):=
  ⟨(),⟨(⟨p.val,by change p.val< n+t+1;have h:=p.isLt;omega⟩,
    ⟨p.val+t,by change p.val+t< n+t+1;have h:=p.isLt;omega⟩),by dsimp;omega⟩⟩

 theorem graftSite_length (p : Fin (n+1)) (ht : 0< t) : (graftSite p ht).length=t:=by
  change p.val+t-p.val=t
  omega

 theorem graftSite_slot (r : F→ℕ) (p : Fin (n+1)) (ht : 0< t)
    (w : GramWickSlot (graftSite p ht).length) :
    slot r (graftSite p ht) w=StationaryGramSource.slotEquiv (t:=t) r p
      (.inr (gramWickSlotLengthCast (graftSite_length p ht) w)):=by
  apply originalSlot_ext_source_leading_parser
  · rw [StationaryGramSource.slotEquiv_new_factor,StationaryGramSource.factorEquiv_new]
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      change p.val+w.1.1.val=p.val+(gramWickSlotLengthCast (graftSite_length p ht) w).1.1.val
      rw [gramWickSlotLengthCast_edge_val]
    · exact (gramWickSlotLengthCast_port (graftSite_length p ht) w).symm
  · change 0=(gramWickSlotLengthCast (graftSite_length p ht) w).2.val
    have h:=(gramWickSlotLengthCast (graftSite_length p ht) w).2.isLt
    change _<1 at h
    omega

 theorem graftSite_closed (r : F→ℕ) (p : Fin (n+1)) (ht : 0< t)
    (Q : GramRawPairing t) (P : RawPairing r n) :
    Closed r (graftSite p ht) (rawInsert r p Q P):=by
  let E:=gramWickSlotLengthCast (graftSite_length p ht)
  intro w
  refine ⟨E.symm (Q.val (E w)),?_⟩
  rw [graftSite_slot,graftSite_slot]
  change StationaryGramSource.slotEquiv r p (.inr (E (E.symm (Q.val (E w)))))=_
  rw [E.apply_symm_apply,rawInsert_new]

 theorem graftSite_raw (r : F→ℕ) (p : Fin (n+1)) (ht : 0< t)
    (Q : GramRawPairing t) (P : RawPairing r n)
    (h : Closed r (graftSite p ht) (rawInsert r p Q P)) :
    gramRawLengthCast (graftSite_length p ht) (raw r (graftSite p ht) (rawInsert r p Q P) h)=Q:=by
  let E:=gramWickSlotLengthCast (graftSite_length p ht)
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩:=E.surjective z
  have hh:=raw_original r (graftSite p ht) (rawInsert r p Q P) h w
  rw [graftSite_slot,graftSite_slot,rawInsert_new] at hh
  have he:=Sum.inr.inj ((StationaryGramSource.slotEquiv r p).injective hh)
  rw [gramRawLengthCast_mate]
  exact he

 theorem graftSite_leading (r : F→ℕ) (fc : F→ C) (U : Setoid C) (p : Fin (n+1))
    (ht : 0< t) (Q : GramZeroDefectSlice t) (P : RawPairing r n)
    (hp : GramProper r fc U (rawInsert r p (gramMinimalConfigurationRaw Q.val) P)) :
    Leading r fc U (graftSite p ht) (rawInsert r p (gramMinimalConfigurationRaw Q.val) P) hp:=by
  let h:=graftSite_closed r p ht (gramMinimalConfigurationRaw Q.val) P
  refine ⟨h,?_⟩
  have hr : HEq (raw r (graftSite p ht) _ h) (gramMinimalConfigurationRaw Q.val):=
    (gramRawLengthCast_heq (graftSite_length p ht) _).trans
      (heq_of_eq (graftSite_raw r p ht _ P h))
  have hd:=gramDimensionDeficit_eq_of_minimal_raw_heq
    (pattern r fc U (graftSite p ht) _ hp h) Q.val.1
    (pairing r fc U (graftSite p ht) _ hp h) Q.val.2.val
    (minimal r fc U (graftSite p ht) _ hp h) Q.val.2.property
    (graftSite_length p ht) hr
  exact hd.trans Q.property

/-- A local retained chart transfers actual mate closure in both directions. -/
 theorem retained_closed_iff (r : F→ℕ) (I : Site n) (J : Site (n+t)) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) (E : GramWickSlot J.length≃GramWickSlot I.length)
    (hE : ∀w,slot r J w=StationaryGramSource.slotEquiv r p (.inl (slot r I (E w)))) :
    Closed r J (rawInsert r p Q P)↔Closed r I P:=by
  let G:=StationaryGramSource.slotEquiv (t:=t) r p
  constructor
  · intro h w
    obtain ⟨v,hv⟩:=h (E.symm w)
    refine ⟨E v,?_⟩
    rw [hE,hE,rawInsert_old] at hv
    have he:=Sum.inl.inj (G.injective hv)
    simpa only [E.apply_symm_apply] using he
  · intro h w
    obtain ⟨v,hv⟩:=h (E w)
    refine ⟨E.symm v,?_⟩
    rw [hE,hE,rawInsert_old]
    simpa only [E.apply_symm_apply] using congrArg (fun z=>G (.inl z)) hv

 theorem retained_raw (r : F→ℕ) (I : Site n) (J : Site (n+t)) (p : Fin (n+1))
    (Q : GramRawPairing t) (P : RawPairing r n) (hL : J.length=I.length)
    (hE : ∀w,slot r J w=StationaryGramSource.slotEquiv r p
      (.inl (slot r I (gramWickSlotLengthCast hL w))))
    (h : Closed r I P) (h' : Closed r J (rawInsert r p Q P)) :
    gramRawLengthCast hL (raw r J (rawInsert r p Q P) h')=raw r I P h:=by
  let E:=gramWickSlotLengthCast hL
  let G:=StationaryGramSource.slotEquiv (t:=t) r p
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩:=E.surjective z
  have hh:=raw_original r J (rawInsert r p Q P) h' w
  rw [hE,hE,rawInsert_old] at hh
  have he:=Sum.inl.inj (G.injective hh)
  rw [gramRawLengthCast_mate]
  exact slot_injective r I (he.trans (raw_original r I P h (E w)).symm)

 theorem retained_leading_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I : Site n) (J : Site (n+t)) (p : Fin (n+1)) (Q : GramRawPairing t) (P : RawPairing r n)
    (hL : J.length=I.length)
    (hE : ∀w,slot r J w=StationaryGramSource.slotEquiv r p
      (.inl (slot r I (gramWickSlotLengthCast hL w))))
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (rawInsert r p Q P)) :
    Leading r fc U J (rawInsert r p Q P) hp'↔Leading r fc U I P hp:=by
  have hc:=retained_closed_iff r I J p Q P (gramWickSlotLengthCast hL) hE
  have hd (h : Closed r I P) (h' : Closed r J (rawInsert r p Q P)) :
      gramDimensionDeficit (pattern r fc U J _ hp' h')=gramDimensionDeficit (pattern r fc U I P hp h):=by
    have hr : HEq (raw r J _ h') (raw r I P h):=
      (gramRawLengthCast_heq hL _).trans (heq_of_eq (retained_raw r I J p Q P hL hE h h'))
    exact gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern r fc U J _ hp' h') (pattern r fc U I P hp h)
      (pairing r fc U J _ hp' h') (pairing r fc U I P hp h)
      (minimal r fc U J _ hp' h') (minimal r fc U I P hp h) hL hr
  constructor
  · rintro ⟨h',hδ⟩
    exact ⟨hc.mp h',(hd (hc.mp h') h').symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(hd h (hc.mpr h)).trans hδ⟩

noncomputable def beforeGraftSite (I : Site n) (p : Fin (n+1)) (_hp : I.stop≤ p.val) : Site (n+t):=
  ⟨(),⟨(⟨I.start,by change I.start< n+t+1;have h:=I.2.val.1.isLt;change I.start< n+1 at h;omega⟩,
    ⟨I.stop,by change I.stop< n+t+1;have h:=I.2.val.2.isLt;change I.stop< n+1 at h;omega⟩),I.2.property⟩⟩

 theorem beforeGraftSite_length (I : Site n) (p : Fin (n+1)) (hp : I.stop≤ p.val) :
    (beforeGraftSite (t:=t) I p hp).length=I.length:=rfl

 theorem beforeGraftSite_slot (r : F→ℕ) (I : Site n) (p : Fin (n+1)) (hp : I.stop≤ p.val)
    (w : GramWickSlot (beforeGraftSite (t:=t) I p hp).length) :
    slot r (beforeGraftSite (t:=t) I p hp) w=StationaryGramSource.slotEquiv (t:=t) r p
      (.inl (slot r I (gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w))):=by
  apply originalSlot_ext_source_leading_parser
  · rw [StationaryGramSource.slotEquiv_old_factor]
    change (factor (beforeGraftSite (t:=t) I p hp) w.1)=
      StationaryGramSource.factorEquiv p (.inl (.inr (edge I (gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w).1.1,(gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w).1.2)))
    rw [StationaryGramSource.factorEquiv_old]
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have he:=gramWickSlotLengthCast_edge_val (beforeGraftSite_length (t:=t) I p hp) w
      have hs:=start_add_length I
      have hw:=(gramWickSlotLengthCast (beforeGraftSite_length (t:=t) I p hp) w).1.1.isLt
      change I.start+w.1.1.val=if I.start+(gramWickSlotLengthCast _ w).1.1.val< p.val
        then I.start+(gramWickSlotLengthCast _ w).1.1.val else I.start+(gramWickSlotLengthCast _ w).1.1.val+t
      rw [ite_eq_left (by omega),he]
    · exact (gramWickSlotLengthCast_port (beforeGraftSite_length (t:=t) I p hp) w).symm
  · rfl

 theorem beforeGraftSite_leading_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I : Site n) (p : Fin (n+1)) (hbefore : I.stop≤ p.val) (Q : GramRawPairing t) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (rawInsert r p Q P)) :
    Leading r fc U (beforeGraftSite (t:=t) I p hbefore) (rawInsert r p Q P) hp'↔Leading r fc U I P hp:=
  retained_leading_iff r fc U I _ p Q P (beforeGraftSite_length I p hbefore)
    (beforeGraftSite_slot r I p hbefore) hp hp'

noncomputable def afterGraftSite (I : Site n) (p : Fin (n+1)) (_hp : p.val≤ I.start) : Site (n+t):=
  ⟨(),⟨(⟨I.start+t,by change I.start+t< n+t+1;have h:=I.2.val.1.isLt;change I.start< n+1 at h;omega⟩,
    ⟨I.stop+t,by change I.stop+t< n+t+1;have h:=I.2.val.2.isLt;change I.stop< n+1 at h;omega⟩),by
      have h:=I.2.property;change I.start< I.stop at h;dsimp;omega⟩⟩

 theorem afterGraftSite_length (I : Site n) (p : Fin (n+1)) (hp : p.val≤ I.start) :
    (afterGraftSite (t:=t) I p hp).length=I.length:=by
  change (I.stop+t)-(I.start+t)=I.stop-I.start
  omega

 theorem afterGraftSite_slot (r : F→ℕ) (I : Site n) (p : Fin (n+1)) (hp : p.val≤ I.start)
    (w : GramWickSlot (afterGraftSite (t:=t) I p hp).length) :
    slot r (afterGraftSite (t:=t) I p hp) w=StationaryGramSource.slotEquiv (t:=t) r p
      (.inl (slot r I (gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp) w))):=by
  apply originalSlot_ext_source_leading_parser
  · rw [StationaryGramSource.slotEquiv_old_factor]
    change (factor (afterGraftSite (t:=t) I p hp) w.1)=
      StationaryGramSource.factorEquiv p (.inl (.inr (edge I (gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp) w).1.1,(gramWickSlotLengthCast (afterGraftSite_length (t:=t) I p hp) w).1.2)))
    rw [StationaryGramSource.factorEquiv_old]
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have he:=gramWickSlotLengthCast_edge_val (afterGraftSite_length (t:=t) I p hp) w
      change I.start+t+w.1.1.val=if I.start+(gramWickSlotLengthCast _ w).1.1.val< p.val
        then I.start+(gramWickSlotLengthCast _ w).1.1.val else I.start+(gramWickSlotLengthCast _ w).1.1.val+t
      rw [ite_eq_right (by omega),he]
      omega
    · exact (gramWickSlotLengthCast_port (afterGraftSite_length (t:=t) I p hp) w).symm
  · rfl

 theorem afterGraftSite_leading_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I : Site n) (p : Fin (n+1)) (hafter : p.val≤ I.start) (Q : GramRawPairing t) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (rawInsert r p Q P)) :
    Leading r fc U (afterGraftSite (t:=t) I p hafter) (rawInsert r p Q P) hp'↔Leading r fc U I P hp:=
  retained_leading_iff r fc U I _ p Q P (afterGraftSite_length I p hafter)
    (afterGraftSite_slot r I p hafter) hp hp'

noncomputable def aroundGraftSite (I : Site n) : Site (n+t):=
  ⟨(),⟨(⟨I.start,by change I.start< n+t+1;have h:=I.2.val.1.isLt;change I.start< n+1 at h;omega⟩,
    ⟨I.stop+t,by change I.stop+t< n+t+1;have h:=I.2.val.2.isLt;change I.stop< n+1 at h;omega⟩),by
      have h:=I.2.property;change I.start< I.stop at h;dsimp;omega⟩⟩

 theorem aroundGraftSite_length (I : Site n) : (aroundGraftSite (t:=t) I).length=I.length+t:=by
  have h:=I.2.property
  change I.start< I.stop at h
  change (I.stop+t)-I.start=(I.stop-I.start)+t
  omega

 def aroundGraftGap (I : Site n) (p : Fin (n+1)) (hl : I.start≤ p.val) (hr : p.val≤ I.stop) :
    Fin (I.length+1):=⟨p.val-I.start,by have h:=start_add_length I;omega⟩

noncomputable def aroundGraftSlotEquiv (I : Site n) (p : Fin (n+1)) (hl : I.start≤ p.val) (hr : p.val≤ I.stop) :
    GramWickSlot I.length ⊕ GramWickSlot t≃GramWickSlot (aroundGraftSite (t:=t) I).length:=
  (gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr)).trans
    (gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm)

 theorem aroundGraftSite_slot_old (r : F→ℕ) (I : Site n) (p : Fin (n+1))
    (hl : I.start≤ p.val) (hr : p.val≤ I.stop) (w : GramWickSlot I.length) :
    slot r (aroundGraftSite (t:=t) I) (aroundGraftSlotEquiv I p hl hr (.inl w))=
      StationaryGramSource.slotEquiv (t:=t) r p (.inl (slot r I w)):=by
  apply originalSlot_ext_source_leading_parser
  · rw [StationaryGramSource.slotEquiv_old_factor]
    change (factor (aroundGraftSite (t:=t) I) (aroundGraftSlotEquiv I p hl hr (.inl w)).1)=
      StationaryGramSource.factorEquiv p (.inl (.inr (edge I (w).1.1,(w).1.2)))
    rw [StationaryGramSource.factorEquiv_old]
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      change I.start+(gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm
        (gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr) (.inl w))).1.1.val=
        if I.start+w.1.1.val< p.val then I.start+w.1.1.val else I.start+w.1.1.val+t
      rw [gramWickSlotLengthCast_edge_val]
      change I.start+(if w.1.1.val< p.val-I.start then w.1.1.val else w.1.1.val+t)=_
      split_ifs <;> omega
    · change (gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm
        (gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr) (.inl w))).1.2=w.1.2
      rw [gramWickSlotLengthCast_port]
      rfl
  · rfl

 theorem aroundGraftSite_slot_new (r : F→ℕ) (I : Site n) (p : Fin (n+1))
    (hl : I.start≤ p.val) (hr : p.val≤ I.stop) (w : GramWickSlot t) :
    slot r (aroundGraftSite (t:=t) I) (aroundGraftSlotEquiv I p hl hr (.inr w))=
      StationaryGramSource.slotEquiv (t:=t) r p (.inr w):=by
  apply originalSlot_ext_source_leading_parser
  · rw [StationaryGramSource.slotEquiv_new_factor,StationaryGramSource.factorEquiv_new]
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      change I.start+(gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm
        (gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr) (.inr w))).1.1.val=p.val+w.1.1.val
      rw [gramWickSlotLengthCast_edge_val]
      change I.start+(p.val-I.start+w.1.1.val)=p.val+w.1.1.val
      omega
    · change (gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm
        (gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr) (.inr w))).1.2=w.1.2
      rw [gramWickSlotLengthCast_port]
      rfl
  · change 0=w.2.val
    have h:=w.2.isLt
    change w.2.val<1 at h
    omega

 theorem aroundGraftSite_closed_iff (r : F→ℕ) (I : Site n) (p : Fin (n+1))
    (hl : I.start≤ p.val) (hr : p.val≤ I.stop) (Q : GramRawPairing t) (P : RawPairing r n) :
    Closed r (aroundGraftSite (t:=t) I) (rawInsert r p Q P)↔Closed r I P:=by
  let E:=aroundGraftSlotEquiv (t:=t) I p hl hr
  let G:=StationaryGramSource.slotEquiv (t:=t) r p
  constructor
  · intro hc w
    obtain ⟨v,hv⟩:=hc (E (.inl w))
    obtain ⟨v,rfl⟩:=E.surjective v
    rw [aroundGraftSite_slot_old,rawInsert_old] at hv
    cases v with
    | inl v=>
      rw [aroundGraftSite_slot_old] at hv
      exact ⟨v,Sum.inl.inj (G.injective hv)⟩
    | inr v=>
      rw [aroundGraftSite_slot_new] at hv
      have hh:=G.injective hv
      cases hh
  · intro hc w
    obtain ⟨w,rfl⟩:=E.surjective w
    cases w with
    | inl w=>
      obtain ⟨v,hv⟩:=hc w
      refine ⟨E (.inl v),?_⟩
      rw [aroundGraftSite_slot_old,aroundGraftSite_slot_old,rawInsert_old]
      exact congrArg (fun z=>G (.inl z)) hv
    | inr w=>
      refine ⟨E (.inr (Q.val w)),?_⟩
      rw [aroundGraftSite_slot_new,aroundGraftSite_slot_new,rawInsert_new]

private theorem rawCast_unmap_mate {L N : ℕ} (h : L=N) (Q : GramRawPairing L) (z : GramWickSlot N) :
    gramWickSlotLengthCast h.symm ((gramRawLengthCast h Q).val z)=Q.val (gramWickSlotLengthCast h.symm z):=by
  cases h
  rfl

noncomputable def localConfiguration (r : F→ℕ) (fc : F→ C) (U : Setoid C) (I : Site n)
    (P : RawPairing r n) (hp : GramProper r fc U P) (h : Closed r I P) : GramMinimalConfiguration I.length:=
  ⟨pattern r fc U I P hp h,⟨pairing r fc U I P hp h,minimal r fc U I P hp h⟩⟩

 theorem aroundGraftSite_raw_eq_linear (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I : Site n) (p : Fin (n+1)) (hl : I.start≤ p.val) (hr : p.val≤ I.stop)
    (ht : 0< t) (Q : GramZeroDefectSlice t) (P : RawPairing r n) (hp : GramProper r fc U P)
    (h : Closed r I P)
    (h' : Closed r (aroundGraftSite (t:=t) I) (rawInsert r p (gramMinimalConfigurationRaw Q.val) P)) :
    gramRawLengthCast (aroundGraftSite_length (t:=t) I)
      (raw r (aroundGraftSite (t:=t) I) (rawInsert r p (gramMinimalConfigurationRaw Q.val) P) h')=
    gramMinimalConfigurationRaw (gramLinearLeadingInsert I.length_pos ht (aroundGraftGap I p hl hr) Q
      (localConfiguration r fc U I P hp h)):=by
  let K:=aroundGraftSite (t:=t) I
  let E:=gramLinearLeadingSlotEquiv (t:=t) (aroundGraftGap I p hl hr)
  let H : GramWickSlot (I.length+t)→ GlobalSlots (degree r (n+t)):=
    fun z=>slot r K (gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm z)
  have hH : Function.Injective H:=
    (slot_injective r K).comp (gramWickSlotLengthCast (aroundGraftSite_length (t:=t) I).symm).injective
  have hHo (z : GramWickSlot I.length) : H (E (.inl z))=
      StationaryGramSource.slotEquiv r p (.inl (slot r I z)):=aroundGraftSite_slot_old r I p hl hr z
  have hHn (z : GramWickSlot t) : H (E (.inr z))=
      StationaryGramSource.slotEquiv r p (.inr z):=aroundGraftSite_slot_new r I p hl hr z
  have hmate (z : GramWickSlot (I.length+t)) :
      H ((gramRawLengthCast (aroundGraftSite_length (t:=t) I) (raw r K _ h')).val z)=
        (rawInsert r p (gramMinimalConfigurationRaw Q.val) P).val (H z):=by
    change slot r K (gramWickSlotLengthCast _ ((gramRawLengthCast _ _).val z))=_
    rw [rawCast_unmap_mate]
    exact raw_original r K _ h' _
  apply Wick.Pairing.ext
  intro z
  obtain ⟨z,rfl⟩:=E.surjective z
  apply hH
  cases z with
  | inl z=>
    rw [hmate,hHo,rawInsert_old,gramLinearLeadingInsert_old_mate]
    change _=H (E (.inl ((raw r I P h).val z)))
    rw [hHo,raw_original]
  | inr z=>
    rw [hmate,hHn,rawInsert_new,gramLinearLeadingInsert_new_mate,hHn]

 theorem aroundGraftSite_deficit (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I : Site n) (p : Fin (n+1)) (hl : I.start≤ p.val) (hr : p.val≤ I.stop)
    (ht : 0< t) (Q : GramZeroDefectSlice t) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (rawInsert r p (gramMinimalConfigurationRaw Q.val) P))
    (h : Closed r I P)
    (h' : Closed r (aroundGraftSite (t:=t) I) (rawInsert r p (gramMinimalConfigurationRaw Q.val) P)) :
    gramDimensionDeficit (pattern r fc U (aroundGraftSite (t:=t) I) _ hp' h')=
      gramDimensionDeficit (pattern r fc U I P hp h):=by
  let A:=localConfiguration r fc U I P hp h
  let Z:=gramLinearLeadingInsert I.length_pos ht (aroundGraftGap I p hl hr) Q A
  have hraw : HEq (raw r (aroundGraftSite (t:=t) I) _ h') (gramMinimalConfigurationRaw Z):=
    (gramRawLengthCast_heq (aroundGraftSite_length (t:=t) I) _).trans
      (heq_of_eq (aroundGraftSite_raw_eq_linear r fc U I p hl hr ht Q P hp h h'))
  have hd:=gramDimensionDeficit_eq_of_minimal_raw_heq
    (pattern r fc U (aroundGraftSite (t:=t) I) _ hp' h') Z.1
    (pairing r fc U (aroundGraftSite (t:=t) I) _ hp' h') Z.2.val
    (minimal r fc U (aroundGraftSite (t:=t) I) _ hp' h') Z.2.property
    (aroundGraftSite_length (t:=t) I) hraw
  exact hd.trans (gramLinearLeadingInsert_deficit I.length_pos ht (aroundGraftGap I p hl hr) Q A)

 theorem aroundGraftSite_leading_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I : Site n) (p : Fin (n+1)) (hl : I.start≤ p.val) (hr : p.val≤ I.stop)
    (ht : 0< t) (Q : GramZeroDefectSlice t) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (rawInsert r p (gramMinimalConfigurationRaw Q.val) P)) :
    Leading r fc U (aroundGraftSite (t:=t) I) (rawInsert r p (gramMinimalConfigurationRaw Q.val) P) hp'↔
      Leading r fc U I P hp:=by
  have hc:=aroundGraftSite_closed_iff r I p hl hr (gramMinimalConfigurationRaw Q.val) P
  constructor
  · rintro ⟨h',hδ⟩
    exact ⟨hc.mp h',(aroundGraftSite_deficit r fc U I p hl hr ht Q P hp hp' (hc.mp h') h').symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(aroundGraftSite_deficit r fc U I p hl hr ht Q P hp hp' h (hc.mpr h)).trans hδ⟩

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end
