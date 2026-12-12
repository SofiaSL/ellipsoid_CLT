import graph.offdiag.schur.endpoint.native
import graph.offdiag.schur.endpoint.singleton
import Mathlib.Data.List.FinRange

/-! Actual complete all-copy native numerical forest. This body
repackages independent local labels and the actual residual numerical
word, then iterates only over distinct original copies. No global
NoLeading field is supplied: it is proved from the local parser and the
literal other-copy interval transport. No source/injective label domain. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray IndependentLeadingGapLabels)
variable {j d m : ℕ}

noncomputable local instance nativeAllCopyEndpointWordFintype
    (L : Fin j→ℕ) (S : Finset (Fin j)) :
    Fintype (EndpointNumericWord L S d m) := Fintype.ofFinite _

/-- The existing exact original per-walk predicate, without replacement. -/
def NativeNoLeadingAt {S : Finset (Fin j)} (L : Fin j→ℕ) (X : EndpointNumericWord L S d m) (b : Fin j) : Prop :=
  MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) L (multiWalkRawEquiv L X.1) b

section LocalRepack
variable (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j))

private noncomputable def nativeNoLeadingSigmaEquiv (q : ℕ) :
    (ΣP : {P : ProperRaw (EndpointInterior.retainedDegree l b)
      (retainedFactorCircle l b) (retainedProjector l b S) q //
        NoLeading (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
          (retainedProjector l b S) P.val P.property},
      NumericSectorLabels (EndpointInterior.rawChart l b q P.val.val) S d m) ≃
    {X : ProperNativeEndpointWord l b S (d:=d) (m:=m) q //
      NoLeading (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
        (retainedProjector l b S) X.1.val X.1.property} where
  toFun X:=⟨⟨X.1.val,X.2⟩,X.1.property⟩
  invFun X:=⟨⟨X.val.1,X.property⟩,X.val.2⟩
  left_inv X:=by rcases X with ⟨⟨P,h⟩,Y⟩;rfl
  right_inv X:=by rcases X with ⟨⟨P,Y⟩,h⟩;rfl

/-- Selected numerical labels give real properness, and the existing
intrinsic/reference iff gives exactly the native raw NoLeading field. -/
noncomputable def selectedNativeNoLeadingWordEquiv (q : ℕ) :
    (ΣP : {P : ProperRaw (EndpointInterior.retainedDegree l b)
      (retainedFactorCircle l b) (retainedProjector l b S) q //
        NoLeading (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
          (retainedProjector l b S) P.val P.property},
      NumericSectorLabels (EndpointInterior.rawChart l b q P.val.val) S d m) ≃
    {X : EndpointNumericWord (setLength l b q) S d m // NativeNoLeadingAt _ X b} :=
  (nativeNoLeadingSigmaEquiv l b S q).trans
    ((endpointNumericWordProperEquiv l b S q).symm.subtypeEquiv (fun X=>by
      change NoLeading (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
        (retainedProjector l b S) X.1.val X.1.property ↔
        MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b q)
          (multiWalkRawEquiv _ (EndpointInterior.rawChart l b q X.1.val)) b
      rw [EndpointInterior.multiWalk_rawChart]
      exact ((MultiWalkSource.OpenClean.noLeadingWalk_reference_iff
        (endpointSourceDegree j) l b q X.1.val).trans
          (StationaryGramSource.IntrinsicLeading.noLeading_iff
            (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
            (retainedProjector l b S) X.1.val X.1.property)).symm))

private theorem selectedNativeNoLeadingWordEquiv_val (q : ℕ)
    (W : ΣP : {P : ProperRaw (EndpointInterior.retainedDegree l b)
      (retainedFactorCircle l b) (retainedProjector l b S) q //
        NoLeading (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
          (retainedProjector l b S) P.val P.property},
      NumericSectorLabels (EndpointInterior.rawChart l b q P.val.val) S d m) :
    (selectedNativeNoLeadingWordEquiv l b S q W).val=
      (⟨EndpointInterior.rawChart l b q W.1.val.val,W.2⟩ :
        EndpointNumericWord (setLength l b q) S d m) := by
  rcases W with ⟨⟨⟨P,hp⟩,hn⟩,Y⟩
  change (⟨EndpointInterior.rawChart l b q P,
    (numericSectorLabelsChartEquiv l b q S P d m).symm
      ((numericSectorLabelsChartEquiv l b q S P d m) Y)⟩ :
        EndpointNumericWord (setLength l b q) S d m)=⟨EndpointInterior.rawChart l b q P,Y⟩
  exact congrArg
    (fun Z=> (⟨EndpointInterior.rawChart l b q P,Z⟩ :
      EndpointNumericWord (setLength l b q) S d m))
    ((numericSectorLabelsChartEquiv l b q S P d m).symm_apply_apply Y)

/-- The local forest metadata has no copy of the retained labels: its
only old word is the actual selected-NoLeading residual at the end. -/
abbrev ParsedNativeEndpointFamily (N : ℕ) :=
  Σq : Fin (N+1),ΣA : IndependentLeadingGapArray (q.val+1) (N-q.val),
    IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A ×
      {X : EndpointNumericWord (setLength l b q.val) S d m //NativeNoLeadingAt _ X b}

noncomputable def nativeLocalMetadataEquiv (N : ℕ) :
    FactoredNativeEndpointForestFamily l b S (d:=d) (m:=m) N ≃
      ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N where
  toFun X:=⟨X.1.1,X.1.2.1,X.2.2,
    selectedNativeNoLeadingWordEquiv l b S X.1.1.val ⟨X.1.2.2,X.2.1⟩⟩
  invFun X:=
    let Y := (selectedNativeNoLeadingWordEquiv l b S X.1.val).symm X.2.2.2
    ⟨⟨X.1,X.2.1,Y.1⟩,Y.2,X.2.2.1⟩
  left_inv X:=by
    rcases X with ⟨⟨q,A,P⟩,Y,G⟩
    exact congrArg
      (fun Z=> (⟨⟨q,A,Z.1⟩,Z.2,G⟩ : FactoredNativeEndpointForestFamily l b S N))
      ((selectedNativeNoLeadingWordEquiv l b S q.val).symm_apply_apply ⟨P,Y⟩)
  right_inv X:=by
    rcases X with ⟨q,A,G,Y⟩
    exact congrArg
      (fun Z=> (⟨q,A,G,Z⟩ : ParsedNativeEndpointFamily l b S N))
      ((selectedNativeNoLeadingWordEquiv l b S q.val).apply_symm_apply Y)

theorem nativeLocalMetadataEquiv_residual (N : ℕ)
    (X : ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N) :
    nativeForestResidualWord l b S N ((nativeLocalMetadataEquiv l b S N).symm X)=X.2.2.2.val := by
  rcases X with ⟨q,A,G,Y⟩
  let W := (selectedNativeNoLeadingWordEquiv l b S q.val).symm Y
  have hval := selectedNativeNoLeadingWordEquiv_val l b S q.val W
  have hY := congrArg Subtype.val
    ((selectedNativeNoLeadingWordEquiv l b S q.val).apply_symm_apply Y)
  change (⟨EndpointInterior.rawChart l b q.val W.1.val.val,W.2⟩ :
    EndpointNumericWord (setLength l b q.val) S d m)=Y.val
  exact hval.symm.trans hY

noncomputable def localNativeEndpointWordEquiv (N : ℕ) :
    ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N≃
      EndpointNumericWord (setLength l b N) S d m :=
  (nativeLocalMetadataEquiv l b S N).symm.trans
    (factoredNativeEndpointForestWordEquiv l b S N)

theorem localNativeEndpointWordEquiv_other_noLeading_iff (N : ℕ) (c : Fin j) (hc : c≠b)
    (X : ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N) :
    NativeNoLeadingAt _ (localNativeEndpointWordEquiv l b S N X) c ↔
      NativeNoLeadingAt _ X.2.2.2.val c := by
  have h := factoredNativeEndpointForest_other_noLeadingWalk_iff l b c hc S N
    ((nativeLocalMetadataEquiv l b S N).symm X)
  rw [nativeLocalMetadataEquiv_residual] at h
  exact h

theorem localNativeEndpointWordEquiv_crosses_iff (N : ℕ)
    (X : ParsedNativeEndpointFamily l b S (d:=d) (m:=m) N) :
    EverySchurEndpointGroupCrosses (localNativeEndpointWordEquiv l b S N X).1 ↔
      EverySchurEndpointGroupCrosses X.2.2.2.val.1 := by
  have h := factoredNativeEndpointForestWordEquiv_crosses_iff l b S N
    ((nativeLocalMetadataEquiv l b S N).symm X)
  rw [nativeLocalMetadataEquiv_residual] at h
  exact h
end LocalRepack

noncomputable def nativeEndpointWordLengthEquiv {S : Finset (Fin j)}
    {L K : Fin j→ℕ} (h : L=K) :
    EndpointNumericWord L S d m≃EndpointNumericWord K S d m := by
  cases h
  exact Equiv.refl _

private theorem nativeEndpointWordLengthEquiv_apply {S : Finset (Fin j)}
    {L K : Fin j→ℕ} (h : L=K) (X : EndpointNumericWord L S d m) :
    nativeEndpointWordLengthEquiv h X=h ▸ X := by
  cases h
  rfl

/-- One recursively constructed codec; each local residual replaces the
previous old word via a true Equiv. Independent gap labels occur exactly
once per actual copy; no intermediate retained-label choice is duplicated. -/
noncomputable def allCopyNativeCodec (S : Finset (Fin j)) :
    (bs : List (Fin j))→(L : Fin j→ℕ)→
      ΣA : Type,A≃EndpointNumericWord L S d m
  | [],L=>⟨EndpointNumericWord L S d m,Equiv.refl _⟩
  | b::bs,L=>
    let D (q : Fin (L b+1)) := allCopyNativeCodec S bs (setLength L b q.val)
    let A := Σq : Fin (L b+1),ΣG : IndependentLeadingGapArray (q.val+1) (L b-q.val),
      IndependentLeadingGapLabels d m (q.val+1) (L b-q.val) G ×
        {Y : (D q).1 //NativeNoLeadingAt _ ((D q).2 Y) b}
    let E : A≃ParsedNativeEndpointFamily L b S (d:=d) (m:=m) (L b) :=
      Equiv.sigmaCongrRight (fun q=>Equiv.sigmaCongrRight (fun _G=>
        Equiv.prodCongr (Equiv.refl _) ((D q).2.subtypeEquiv (fun _=>Iff.rfl))))
    let F := E.trans (localNativeEndpointWordEquiv L b S (L b))
    let he : setLength L b (L b)=L := SchurSourcePhysical.Stationary.setLength_restore L b
    ⟨A,F.trans (nativeEndpointWordLengthEquiv he)⟩

abbrev AllCopyNativeFamily (S : Finset (Fin j)) (bs : List (Fin j)) (L : Fin j→ℕ) :=
  (allCopyNativeCodec (d:=d) (m:=m) S bs L).1

noncomputable def allCopyNativeWordEquiv (S : Finset (Fin j))
    (bs : List (Fin j)) (L : Fin j→ℕ) :
    AllCopyNativeFamily (d:=d) (m:=m) S bs L≃EndpointNumericWord L S d m :=
  (allCopyNativeCodec S bs L).2

/-- Final actual residual word. Its profile is constructed by the real
per-copy maximal readers; it is not an independent supplied profile. -/
noncomputable def allCopyNativeTerminal (S : Finset (Fin j)) :
    (bs : List (Fin j))→(L : Fin j→ℕ)→ AllCopyNativeFamily (d:=d) (m:=m) S bs L→
      Σk : Fin j→ℕ,EndpointNumericWord k S d m
  | [],L,X=>⟨L,X⟩
  | b::bs,L,X=>allCopyNativeTerminal S bs (setLength L b X.1.val) X.2.2.2.val

private theorem nativeNoLeading_lengthCast (S : Finset (Fin j))
    {L K : Fin j→ℕ} (h : L=K) (X : EndpointNumericWord L S d m) (c : Fin j) :
    NativeNoLeadingAt K (h ▸ X) c ↔NativeNoLeadingAt L X c := by cases h;rfl

private theorem nativeCrosses_lengthCast (S : Finset (Fin j))
    {L K : Fin j→ℕ} (h : L=K) (X : EndpointNumericWord L S d m) :
    EverySchurEndpointGroupCrosses (h ▸ X).1 ↔EverySchurEndpointGroupCrosses X.1 := by cases h;rfl

/-- Every untouched copy is transported through ALL later parsed copies. -/
theorem allCopyNative_other_noLeading_iff (S : Finset (Fin j))
    (bs : List (Fin j)) (L : Fin j→ℕ) (c : Fin j) (hc : c∉bs)
    (X : AllCopyNativeFamily (d:=d) (m:=m) S bs L) :
    NativeNoLeadingAt L (allCopyNativeWordEquiv S bs L X) c ↔
      NativeNoLeadingAt (allCopyNativeTerminal S bs L X).1
        (allCopyNativeTerminal S bs L X).2 c := by
  induction bs generalizing L with
  | nil=>rfl
  | cons b bs ih=>
    have hcb : c≠b := by intro h;subst c;exact hc List.mem_cons_self
    have htail : c∉bs := fun h=>hc (List.mem_cons_of_mem _ h)
    let q := X.1
    let Y := X.2.2.2
    let Z : ParsedNativeEndpointFamily L b S (d:=d) (m:=m) (L b) :=
      ⟨q,X.2.1,X.2.2.1,allCopyNativeWordEquiv S bs (setLength L b q.val) Y.val,Y.property⟩
    have hlocal := localNativeEndpointWordEquiv_other_noLeading_iff L b S (L b) c hcb Z
    have hcast := nativeNoLeading_lengthCast S
      (SchurSourcePhysical.Stationary.setLength_restore L b)
      (localNativeEndpointWordEquiv L b S (L b) Z) c
    have hword : allCopyNativeWordEquiv S (b::bs) L X=
        (SchurSourcePhysical.Stationary.setLength_restore L b) ▸
          (localNativeEndpointWordEquiv L b S (L b) Z) := by
      change nativeEndpointWordLengthEquiv
        (SchurSourcePhysical.Stationary.setLength_restore L b)
        (localNativeEndpointWordEquiv L b S (L b) Z)=_
      exact nativeEndpointWordLengthEquiv_apply _ _
    rw [hword]
    exact hcast.trans (hlocal.trans (ih (setLength L b q.val) htail Y.val))

theorem allCopyNative_crosses_iff (S : Finset (Fin j))
    (bs : List (Fin j)) (L : Fin j→ℕ)
    (X : AllCopyNativeFamily (d:=d) (m:=m) S bs L) :
    EverySchurEndpointGroupCrosses (allCopyNativeWordEquiv S bs L X).1 ↔
      EverySchurEndpointGroupCrosses (allCopyNativeTerminal S bs L X).2.1 := by
  induction bs generalizing L with
  | nil=>rfl
  | cons b bs ih=>
    let q := X.1
    let Y := X.2.2.2
    let Z : ParsedNativeEndpointFamily L b S (d:=d) (m:=m) (L b) :=
      ⟨q,X.2.1,X.2.2.1,allCopyNativeWordEquiv S bs (setLength L b q.val) Y.val,Y.property⟩
    have hlocal := localNativeEndpointWordEquiv_crosses_iff L b S (L b) Z
    have hcast := nativeCrosses_lengthCast S
      (SchurSourcePhysical.Stationary.setLength_restore L b)
      (localNativeEndpointWordEquiv L b S (L b) Z)
    have hword : allCopyNativeWordEquiv S (b::bs) L X=
        (SchurSourcePhysical.Stationary.setLength_restore L b) ▸
          (localNativeEndpointWordEquiv L b S (L b) Z) := by
      change nativeEndpointWordLengthEquiv
        (SchurSourcePhysical.Stationary.setLength_restore L b)
        (localNativeEndpointWordEquiv L b S (L b) Z)=_
      exact nativeEndpointWordLengthEquiv_apply _ _
    rw [hword]
    exact hcast.trans (hlocal.trans (ih (setLength L b q.val) Y.val))

/-- The terminal satisfies the exact per-copy NoLeading predicate on
EVERY processed copy. Distinctness is used only for other-copy transport. -/
theorem allCopyNative_terminal_noLeading (S : Finset (Fin j))
    (bs : List (Fin j)) (hbs : bs.Nodup) (L : Fin j→ℕ)
    (X : AllCopyNativeFamily (d:=d) (m:=m) S bs L) :
    ∀b∈bs,NativeNoLeadingAt (allCopyNativeTerminal S bs L X).1
      (allCopyNativeTerminal S bs L X).2 b := by
  induction bs generalizing L with
  | nil=>simp
  | cons b bs ih=>
    intro c hc
    have hn := List.nodup_cons.mp hbs
    rcases List.mem_cons.mp hc with hcb|hct
    · subst c
      exact (allCopyNative_other_noLeading_iff S bs (setLength L b X.1.val) b hn.1
        X.2.2.2.val).mp X.2.2.2.property
    · exact ih hn.2 (setLength L b X.1.val) X.2.2.2.val c hct

abbrev AllOriginalCopyNativeFamily (S : Finset (Fin j)) (L : Fin j→ℕ) :=
  AllCopyNativeFamily (d:=d) (m:=m) S (List.ofFn (id : Fin j→ Fin j)) L

noncomputable def allOriginalCopyNativeWordEquiv (S : Finset (Fin j)) (L : Fin j→ℕ) :
    AllOriginalCopyNativeFamily (d:=d) (m:=m) S L≃EndpointNumericWord L S d m :=
  allCopyNativeWordEquiv S _ L

/-- This is the GLOBAL original predicate needed by the protected codec,
proved only AFTER all genuine original copies have been parsed. -/
theorem allOriginalCopyNative_terminal_allNoLeading (S : Finset (Fin j)) (L : Fin j→ℕ)
    (X : AllOriginalCopyNativeFamily (d:=d) (m:=m) S L) :
    MultiWalkSource.AllNoLeading (endpointSourceDegree j)
      (allCopyNativeTerminal S (List.ofFn id) L X).1
      (multiWalkRawEquiv _ (allCopyNativeTerminal S (List.ofFn id) L X).2.1) := by
  intro b
  exact allCopyNative_terminal_noLeading S (List.ofFn id)
    (List.nodup_ofFn_ofInjective Function.injective_id) L X b
      (List.mem_ofFn.mpr ⟨b,rfl⟩)

noncomputable local instance allOriginalCopyNativeFintype (S : Finset (Fin j)) (L : Fin j→ℕ) :
    Fintype (AllOriginalCopyNativeFamily (d:=d) (m:=m) S L) := by
  letI : Finite (AllOriginalCopyNativeFamily (d:=d) (m:=m) S L) :=
    Finite.of_equiv (EndpointNumericWord L S d m) (allOriginalCopyNativeWordEquiv S L).symm
  exact Fintype.ofFinite _

/-- Actual full signed family reindex, before any absolute value. All
local words, all proper numerical labels and the fixed projector sector
remain inside the same genuine global inverse. -/
theorem sum_allOriginalCopyNative_words (S : Finset (Fin j)) (L : Fin j→ℕ)
    (f : EndpointNumericWord L S d m→ℝ) :
    (∑X : EndpointNumericWord L S d m,f X)=
      ∑Z : AllOriginalCopyNativeFamily (d:=d) (m:=m) S L,
        f (allOriginalCopyNativeWordEquiv S L Z) := by
  let : Fintype (EndpointNumericWord L S d m) := Fintype.ofFinite _
  exact ((allOriginalCopyNativeWordEquiv S L).sum_comp f).symm

abbrev CenteredAllOriginalCopyNativeFamily (S : Finset (Fin j)) (L : Fin j→ℕ) :=
  {X : AllOriginalCopyNativeFamily (d:=d) (m:=m) S L //
    EverySchurEndpointGroupCrosses
      (allCopyNativeTerminal S (List.ofFn id) L X).2.1}

noncomputable def centeredAllOriginalCopyNativeWordEquiv
    (S : Finset (Fin j)) (L : Fin j→ℕ) :
    CenteredAllOriginalCopyNativeFamily (d:=d) (m:=m) S L≃
      {X : EndpointNumericWord L S d m //EverySchurEndpointGroupCrosses X.1} :=
  (allOriginalCopyNativeWordEquiv S L).subtypeEquiv
    (fun X=>(allCopyNative_crosses_iff S (List.ofFn id) L X).symm)

/-- The actual residual is in the exact GLOBAL selector used by the
protected singleton profile. The projector sector is unchanged. -/
theorem centeredAllOriginalCopyNative_terminal_leadingFree
    (S : Finset (Fin j)) (L : Fin j→ℕ)
    (X : CenteredAllOriginalCopyNativeFamily (d:=d) (m:=m) S L) :
    LeadingFreeCentered (allCopyNativeTerminal S (List.ofFn id) L X.val).1
      (allCopyNativeTerminal S (List.ofFn id) L X.val).2.1 :=
  ⟨X.property,allOriginalCopyNative_terminal_allNoLeading S L X.val⟩

noncomputable local instance centeredAllOriginalCopyNativeFintype
    (S : Finset (Fin j)) (L : Fin j→ℕ) :
    Fintype (CenteredAllOriginalCopyNativeFamily (d:=d) (m:=m) S L) := by
  letI : Finite (CenteredAllOriginalCopyNativeFamily (d:=d) (m:=m) S L) :=
    Finite.of_equiv {X : EndpointNumericWord L S d m //EverySchurEndpointGroupCrosses X.1}
      (centeredAllOriginalCopyNativeWordEquiv S L).symm
  exact Fintype.ofFinite _

theorem sum_centeredAllOriginalCopyNative_words (S : Finset (Fin j)) (L : Fin j→ℕ)
    (f : EndpointNumericWord L S d m→ℝ) :
    (∑X : {X : EndpointNumericWord L S d m //EverySchurEndpointGroupCrosses X.1},f X.val)=
      ∑Z : CenteredAllOriginalCopyNativeFamily (d:=d) (m:=m) S L,
        f (centeredAllOriginalCopyNativeWordEquiv S L Z).val := by
  let : Fintype (EndpointNumericWord L S d m) := Fintype.ofFinite _
  exact ((centeredAllOriginalCopyNativeWordEquiv S L).sum_comp (fun X=>f X.val)).symm

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
