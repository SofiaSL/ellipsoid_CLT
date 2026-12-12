import graph.offdiag.schur.endpoint.singleton_primitive
import graph.offdiag.schur.endpoint.singleton_walk_transport
import graph.offdiag.schur.endpoint.singleton
import graph.stationary.source_native_forest_family
import graph.vertical.root.pair.independent.gap_builder
import graph.multi.walk.gap_no_leading

/-!
# Native

This module collects the following parts, each in its own section:

- `native_forest_numeric_family`: Actual one-copy native proper numerical forest, retaining the original active projector and every proper numerical label.
- `native_other_copy_no_leading`: Exact unselected-copy interval transport for the actual native maximal-forest chart. No properness or global NoLeading oracle.
-/

/-! ## `native_forest_numeric_family` -/

section

/-! Actual one-copy native proper numerical forest, retaining the original active projector and every proper numerical label. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray LeadingWordLabels IndependentLeadingGapLabels)
variable {j d m : ℕ}
section NativeNumeric
variable (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j))

noncomputable def rawLengthCastNumericLabelsEquiv {n n' : ℕ} (h : n=n')
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n) :
    NumericSectorLabels (EndpointInterior.rawChart l b n'
      (rawLengthCast (EndpointInterior.retainedDegree l b) h P)) S d m≃
      NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m := by
  cases h
  exact Equiv.refl _

noncomputable def leadingRawGraftNumericLabelsEquiv (n : ℕ) (p : Fin (n+1)) :
    (t : ℕ)→(Q : GramRootedLeadingWord t)→
      (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)→
    NumericSectorLabels (EndpointInterior.rawChart l b (n+t)
      (leadingRawGraft (EndpointInterior.retainedDegree l b) n p t Q P)) S d m≃
      NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m×LeadingWordLabels d m t Q
  | 0,Q,P=>by
    let E := rawLengthCastNumericLabelsEquiv l b S (d:=d) (m:=m) (Nat.add_zero n).symm P
    exact E.trans {
      toFun:=fun X=>(X,())
      invFun:=Prod.fst
      left_inv:=fun _=>rfl
      right_inv:=fun X=>Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _) }
  | t+1,Q,P=>leadingNumericLabelProductEquiv l b S p Q.val.1 Q.val.2.val (by omega) Q.property P

/-- Complete old labels and complete proper local labels; arbitrary
cross-piece coincidences stay allowed. The true original S is fixed. -/
noncomputable def nativeGapNumericLabelsEquiv :
    (g total n : ℕ)→(hg : g ≤ n+1)→(A : IndependentLeadingGapArray g total)→
      (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)→
    NumericSectorLabels (EndpointInterior.rawChart l b (n+total)
      (leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) g total n hg A P)) S d m≃
      NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m×
        IndependentLeadingGapLabels d m g total A
  | 0,0,n,_,A,P=>by
    let E := rawLengthCastNumericLabelsEquiv l b S (d:=d) (m:=m) (Nat.add_zero n).symm P
    exact E.trans {
      toFun:=fun X=>(X,())
      invFun:=Prod.fst
      left_inv:=fun _=>rfl
      right_inv:=fun X=>Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _) }
  | 0,total+1,_,_,A,_=>nomatch A
  | g+1,total,n,hg,A,P=>
    let p : Fin (n+1) := ⟨g,by omega⟩
    let R := leadingRawGraft (EndpointInterior.retainedDegree l b) n p A.1.val A.2.1 P
    let hg' : g ≤ n+A.1.val+1 := by omega
    let R' := leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) g (total-A.1.val)
      (n+A.1.val) hg' A.2.2 R
    let E := rawLengthCastNumericLabelsEquiv l b S (d:=d) (m:=m)
      (length_comp n total A.1.val (by have h:=A.1.isLt;omega)) R'
    E.trans ((nativeGapNumericLabelsEquiv g (total-A.1.val) (n+A.1.val) hg' A.2.2 R).trans
      ((Equiv.prodCongr (leadingRawGraftNumericLabelsEquiv l b S n p A.1.val A.2.1 P)
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

abbrev ProperNativeEndpointWord (n : ℕ) :=
  ΣP : ProperRaw (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b) (retainedProjector l b S) n,
    NumericSectorLabels (EndpointInterior.rawChart l b n P.val) S d m

private noncomputable def chartWordProperRawEquiv (n : ℕ) :
    ProperSelectedChartWord l b S n d m≃ProperNativeEndpointWord l b S (d:=d) (m:=m) n where
  toFun X:=⟨⟨X.1,gramProper_of_label_distinct (EndpointInterior.retainedDegree l b)
    (retainedFactorCircle l b) (retainedProjector l b S) X.1 X.2.val.2 X.2.property.2⟩,
    (numericSectorLabelsChartEquiv l b n S X.1 d m).symm X.2⟩
  invFun X:=⟨X.1.val,numericSectorLabelsChartEquiv l b n S X.1.val d m X.2⟩
  left_inv X:=by
    rcases X with ⟨P,Y⟩
    change (⟨P,(numericSectorLabelsChartEquiv l b n S P d m)
      ((numericSectorLabelsChartEquiv l b n S P d m).symm Y)⟩ :
        ProperSelectedChartWord l b S n d m)=⟨P,Y⟩
    exact congrArg (fun Z=> (⟨P,Z⟩ : ProperSelectedChartWord l b S n d m))
      ((numericSectorLabelsChartEquiv l b n S P d m).apply_symm_apply Y)
  right_inv X:=by
    rcases X with ⟨⟨P,hp⟩,Y⟩
    change (⟨⟨P,hp⟩,(numericSectorLabelsChartEquiv l b n S P d m).symm
      ((numericSectorLabelsChartEquiv l b n S P d m) Y)⟩ :
        ProperNativeEndpointWord l b S n)=⟨⟨P,hp⟩,Y⟩
    exact congrArg (fun Z=> (⟨⟨P,hp⟩,Z⟩ : ProperNativeEndpointWord l b S n))
      ((numericSectorLabelsChartEquiv l b n S P d m).symm_apply_apply Y)

noncomputable def endpointNumericWordProperEquiv (n : ℕ) :
    EndpointNumericWord (setLength l b n) S d m≃ProperNativeEndpointWord l b S (d:=d) (m:=m) n :=
  (endpointNumericWordChartEquiv l b S n).symm.trans (chartWordProperRawEquiv l b S n)

abbrev NativeEndpointForest (N : ℕ) :=
  NativeRawForestFamily (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b) (retainedProjector l b S) N

abbrev NativeEndpointForestWordFamily (N : ℕ) :=
  ΣZ : NativeEndpointForest l b S N,
    NumericSectorLabels (EndpointInterior.rawChart l b N
      ((nativeRawForestEquiv (EndpointInterior.retainedDegree l b)
        (retainedFactorCircle l b) (retainedProjector l b S) N) Z).val) S d m

/-- Native raw maximal-forest inverse lifted through COMPLETE actual
proper numerical words. Improper raw pairings have no numerical word. -/
noncomputable def nativeEndpointForestWordEquiv (N : ℕ) :
    NativeEndpointForestWordFamily l b S (d:=d) (m:=m) N≃EndpointNumericWord (setLength l b N) S d m :=
  (Equiv.sigmaCongr (nativeRawForestEquiv (EndpointInterior.retainedDegree l b)
    (retainedFactorCircle l b) (retainedProjector l b S) N) (fun _=>Equiv.refl _)).trans
      (endpointNumericWordProperEquiv l b S N).symm

abbrev FactoredNativeEndpointForestFamily (N : ℕ) :=
  ΣZ : NativeEndpointForest l b S N,
    NumericSectorLabels (EndpointInterior.rawChart l b Z.1.val Z.2.2.val.val) S d m×
      IndependentLeadingGapLabels d m (Z.1.val+1) (N-Z.1.val) Z.2.1

noncomputable def nativeForestFiberLabelEquiv (N : ℕ) (Z : NativeEndpointForest l b S N) :
    NumericSectorLabels (EndpointInterior.rawChart l b N
      ((nativeRawForestEquiv (EndpointInterior.retainedDegree l b)
        (retainedFactorCircle l b) (retainedProjector l b S) N) Z).val) S d m≃
    NumericSectorLabels (EndpointInterior.rawChart l b Z.1.val Z.2.2.val.val) S d m×
      IndependentLeadingGapLabels d m (Z.1.val+1) (N-Z.1.val) Z.2.1 :=
  (rawLengthCastNumericLabelsEquiv l b S (d:=d) (m:=m) (nativeRawForestLengthEq N Z.1)
    (leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) (Z.1.val+1) (N-Z.1.val)
      Z.1.val le_rfl Z.2.1 Z.2.2.val.val)).trans
        (nativeGapNumericLabelsEquiv l b S (Z.1.val+1) (N-Z.1.val) Z.1.val le_rfl Z.2.1 Z.2.2.val.val)

/-- Actual finite native forest with independent rooted local numerical
labels and the SAME old original numerical word, not a count premise. -/
noncomputable def factoredNativeEndpointForestWordEquiv (N : ℕ) :
    FactoredNativeEndpointForestFamily l b S (d:=d) (m:=m) N≃EndpointNumericWord (setLength l b N) S d m :=
  (Equiv.sigmaCongrRight (fun Z=>(nativeForestFiberLabelEquiv l b S (d:=d) (m:=m) N Z).symm)).trans
    (nativeEndpointForestWordEquiv l b S N)

theorem factoredNativeEndpointForestWordEquiv_raw (N : ℕ)
    (X : FactoredNativeEndpointForestFamily l b S (d:=d) (m:=m) N) :
    (factoredNativeEndpointForestWordEquiv l b S N X).1=
      EndpointInterior.rawChart l b N
        (nativeRawForestDecode (EndpointInterior.retainedDegree l b)
          (retainedFactorCircle l b) (retainedProjector l b S) X.1).val := by rfl

noncomputable def nativeForestResidualWord (N : ℕ)
    (X : FactoredNativeEndpointForestFamily l b S (d:=d) (m:=m) N) :
    EndpointNumericWord (setLength l b X.1.1.val) S d m :=
  ⟨EndpointInterior.rawChart l b X.1.1.val X.1.2.2.val.val,X.2.1⟩

/-- The actual SELECTED residual is leading-free. No global conclusion
for unselected copies is assumed or inferred from the raw forest Equiv. -/
theorem nativeForestResidualWord_selected_noLeading (N : ℕ)
    (X : FactoredNativeEndpointForestFamily l b S (d:=d) (m:=m) N) :
    MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b X.1.1.val)
      (multiWalkRawEquiv _ (nativeForestResidualWord l b S N X).1) b := by
  change MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b X.1.1.val)
    (multiWalkRawEquiv _ (EndpointInterior.rawChart l b X.1.1.val X.1.2.2.val.val)) b
  rw [EndpointInterior.multiWalk_rawChart]
  apply (MultiWalkSource.OpenClean.noLeadingWalk_reference_iff
    (endpointSourceDegree j) l b X.1.1.val X.1.2.2.val.val).mpr
  exact (StationaryGramSource.IntrinsicLeading.noLeading_iff (EndpointInterior.retainedDegree l b)
    (retainedFactorCircle l b) (retainedProjector l b S) X.1.2.2.val.val X.1.2.2.val.property).mpr
      X.1.2.2.property

private theorem nativeSlotLength_source {n n' : ℕ} (h : n=n')
    (f : EndpointInterior.Retained l b) (u : Fin (EndpointInterior.retainedDegree l b f)) :
    slotLengthEquiv (EndpointInterior.retainedDegree l b) h ⟨.inl f,u⟩=⟨.inl f,u⟩ := by
  cases h
  rfl

private theorem nativeSlotLength_group {n n' : ℕ} (h : n=n')
    (z : GlobalSlots (StationaryGramSource.degree (EndpointInterior.retainedDegree l b) n)) :
    EndpointInterior.stationaryGroup l b n'
      (slotLengthEquiv (EndpointInterior.retainedDegree l b) h z).1=
      EndpointInterior.stationaryGroup l b n z.1 := by cases h;rfl

private theorem leadingRawOldSlots_source (n : ℕ) (p : Fin (n+1)) (t : ℕ)
    (Q : GramRootedLeadingWord t) (f : EndpointInterior.Retained l b)
    (u : Fin (EndpointInterior.retainedDegree l b f)) :
    leadingRawOldSlots (EndpointInterior.retainedDegree l b) n p t Q ⟨.inl f,u⟩=⟨.inl f,u⟩ := by
  cases t with
  | zero=>exact nativeSlotLength_source l b (Nat.add_zero n).symm f u
  | succ t=>exact StationaryGramSource.slotEquiv_source (EndpointInterior.retainedDegree l b) p f u

private theorem leadingRawOldSlots_group (n : ℕ) (p : Fin (n+1)) (t : ℕ)
    (Q : GramRootedLeadingWord t)
    (z : GlobalSlots (StationaryGramSource.degree (EndpointInterior.retainedDegree l b) n)) :
    EndpointInterior.stationaryGroup l b (n+t)
      (leadingRawOldSlots (EndpointInterior.retainedDegree l b) n p t Q z).1=
      EndpointInterior.stationaryGroup l b n z.1 := by
  cases t with
  | zero=>exact nativeSlotLength_group l b (Nat.add_zero n).symm z
  | succ t=>
    change EndpointInterior.stationaryGroup l b (n+(t+1))
      (StationaryGramSource.slotEquiv (t:=t+1) (EndpointInterior.retainedDegree l b) p (.inl z)).1=_
    rw [StationaryGramSource.slotEquiv_old_factor]
    rcases z with ⟨f,u⟩
    cases f <;> rfl

private theorem leadingArrayOldSlots_source (g total n : ℕ) (hg : g ≤ n+1)
    (A : IndependentLeadingGapArray g total) (f : EndpointInterior.Retained l b)
    (u : Fin (EndpointInterior.retainedDegree l b f)) :
    leadingArrayOldSlots (EndpointInterior.retainedDegree l b) g total n hg A ⟨.inl f,u⟩=⟨.inl f,u⟩ := by
  induction g generalizing total n with
  | zero=>cases total with
    | zero=>exact nativeSlotLength_source l b (Nat.add_zero n).symm f u
    | succ total=>exact Empty.elim A
  | succ g ih=>
    change (Σs : Fin (total+1),GramRootedLeadingWord s.val ×
      IndependentLeadingGapArray g (total-s.val)) at A
    rcases A with ⟨s,Q,T⟩
    let p : Fin (n+1) := ⟨g,by omega⟩
    let h := length_comp n total s.val (by have hh:=s.isLt;omega)
    let E := leadingRawOldSlots (EndpointInterior.retainedDegree l b) n p s.val Q
    let H := leadingArrayOldSlots (EndpointInterior.retainedDegree l b) g (total-s.val)
      (n+s.val) (by omega) T
    change slotLengthEquiv (EndpointInterior.retainedDegree l b) h (H (E ⟨.inl f,u⟩))=_
    have hE : E ⟨.inl f,u⟩=⟨.inl f,u⟩ := leadingRawOldSlots_source l b n p s.val Q f u
    have hH : H ⟨.inl f,u⟩=⟨.inl f,u⟩ := ih (total-s.val) (n+s.val) (by omega) T
    exact (congrArg (slotLengthEquiv (EndpointInterior.retainedDegree l b) h)
      ((congrArg H hE).trans hH)).trans (nativeSlotLength_source l b h f u)

private theorem leadingArrayOldSlots_group (g total n : ℕ) (hg : g ≤ n+1)
    (A : IndependentLeadingGapArray g total)
    (z : GlobalSlots (StationaryGramSource.degree (EndpointInterior.retainedDegree l b) n)) :
    EndpointInterior.stationaryGroup l b (n+total)
      (leadingArrayOldSlots (EndpointInterior.retainedDegree l b) g total n hg A z).1=
      EndpointInterior.stationaryGroup l b n z.1 := by
  induction g generalizing total n with
  | zero=>cases total with
    | zero=>exact nativeSlotLength_group l b (Nat.add_zero n).symm z
    | succ total=>exact Empty.elim A
  | succ g ih=>
    change (Σs : Fin (total+1),GramRootedLeadingWord s.val ×
      IndependentLeadingGapArray g (total-s.val)) at A
    rcases A with ⟨s,Q,T⟩
    let p : Fin (n+1) := ⟨g,by omega⟩
    let h := length_comp n total s.val (by have hh:=s.isLt;omega)
    let E := leadingRawOldSlots (EndpointInterior.retainedDegree l b) n p s.val Q
    let H := leadingArrayOldSlots (EndpointInterior.retainedDegree l b) g (total-s.val)
      (n+s.val) (by omega) T
    change EndpointInterior.stationaryGroup l b (n+total)
      (slotLengthEquiv (EndpointInterior.retainedDegree l b) h (H (E z))).1=_
    have hH := ih (total-s.val) (n+s.val) (by omega) T (E z)
    have hE := leadingRawOldSlots_group l b n p s.val Q z
    exact (nativeSlotLength_group l b h (H (E z))).trans (hH.trans hE)

/-- Literal mate-group equality at EVERY original H2 endpoint ordinal. -/
theorem nativeGap_endpoint_mate_group (g total n : ℕ) (hg : g ≤ n+1)
    (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)
    (a : Fin j) (t v : Fin 2) :
    schurEndpointGroup (setLength l b (n+total))
      ((EndpointInterior.rawChart l b (n+total)
        (leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) g total n hg A P)).val
        (endpointSlot (setLength l b (n+total)) a t v)).1=
      schurEndpointGroup (setLength l b n)
        ((EndpointInterior.rawChart l b n P).val (endpointSlot (setLength l b n) a t v)).1 := by
  let z : GlobalSlots (StationaryGramSource.degree (EndpointInterior.retainedDegree l b) n) :=
    ⟨.inl (.inl (a,t)),v⟩
  have he : leadingArrayOldSlots (EndpointInterior.retainedDegree l b) g total n hg A z=
      (⟨.inl (.inl (a,t)),v⟩ : GlobalSlots
        (StationaryGramSource.degree (EndpointInterior.retainedDegree l b) (n+total))) :=
    leadingArrayOldSlots_source l b g total n hg A (.inl (a,t)) v
  rw [←EndpointInterior.slotChart_endpoint l b (n+total) a t v,EndpointInterior.rawChart_mate]
  rw [←he,leadingRawGapArrayInsert_old_mate,EndpointInterior.slotChart_group,leadingArrayOldSlots_group]
  rw [←EndpointInterior.slotChart_endpoint l b n a t v,EndpointInterior.rawChart_mate,
    EndpointInterior.slotChart_group]

private theorem nativeCrosses_iff_endpoint_mates (L : Fin j→ℕ) (P : SchurEndpointRawPairing L) :
    EverySchurEndpointGroupCrosses P ↔∀a : Fin j,∃t v : Fin 2,
      schurEndpointGroup L (P.val (endpointSlot L a t v)).1 ≠ some a := by
  constructor
  · intro h a
    obtain ⟨⟨f,v⟩,hf,hout⟩ := h a
    cases f with
    | inl f=>change (none : Option (Fin j))=some a at hf;cases hf
    | inr f=>
      rcases f with ⟨c,t⟩
      change some c=some a at hf
      have hc : c=a := Option.some.inj hf
      subst c
      exact ⟨t,v,hout⟩
  · intro h a
    obtain ⟨t,v,hout⟩ := h a
    exact ⟨endpointSlot L a t v,rfl,hout⟩

theorem nativeGap_crosses_iff (g total n : ℕ) (hg : g ≤ n+1)
    (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n) :
    EverySchurEndpointGroupCrosses (EndpointInterior.rawChart l b (n+total)
      (leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) g total n hg A P)) ↔
      EverySchurEndpointGroupCrosses (EndpointInterior.rawChart l b n P) := by
  rw [nativeCrosses_iff_endpoint_mates,nativeCrosses_iff_endpoint_mates]
  simp_rw [nativeGap_endpoint_mate_group]

private theorem nativeRawLengthCast_crosses_iff {n n' : ℕ} (h : n=n')
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n) :
    EverySchurEndpointGroupCrosses (EndpointInterior.rawChart l b n'
      (rawLengthCast (EndpointInterior.retainedDegree l b) h P)) ↔
      EverySchurEndpointGroupCrosses (EndpointInterior.rawChart l b n P) := by cases h;rfl

theorem nativeRawForestDecode_crosses_iff (N : ℕ) (Z : NativeEndpointForest l b S N) :
    EverySchurEndpointGroupCrosses (EndpointInterior.rawChart l b N
      (nativeRawForestDecode (EndpointInterior.retainedDegree l b)
        (retainedFactorCircle l b) (retainedProjector l b S) Z).val) ↔
      EverySchurEndpointGroupCrosses (EndpointInterior.rawChart l b Z.1.val Z.2.2.val.val) := by
  change EverySchurEndpointGroupCrosses (EndpointInterior.rawChart l b N
    (rawLengthCast (EndpointInterior.retainedDegree l b) (nativeRawForestLengthEq N Z.1)
      (leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) (Z.1.val+1) (N-Z.1.val)
        Z.1.val le_rfl Z.2.1 Z.2.2.val.val))) ↔_
  rw [nativeRawLengthCast_crosses_iff]
  exact nativeGap_crosses_iff l b (Z.1.val+1) (N-Z.1.val) Z.1.val le_rfl Z.2.1 Z.2.2.val.val

theorem factoredNativeEndpointForestWordEquiv_crosses_iff (N : ℕ)
    (X : FactoredNativeEndpointForestFamily l b S (d:=d) (m:=m) N) :
    EverySchurEndpointGroupCrosses (factoredNativeEndpointForestWordEquiv l b S N X).1 ↔
      EverySchurEndpointGroupCrosses (nativeForestResidualWord l b S N X).1 := by
  rw [factoredNativeEndpointForestWordEquiv_raw]
  exact nativeRawForestDecode_crosses_iff l b S N X.1

abbrev CenteredNativeEndpointForestFamily (N : ℕ) :=
  {X : FactoredNativeEndpointForestFamily l b S (d:=d) (m:=m) N //
    EverySchurEndpointGroupCrosses (nativeForestResidualWord l b S N X).1}

noncomputable def centeredNativeEndpointForestWordEquiv (N : ℕ) :
    CenteredNativeEndpointForestFamily l b S (d:=d) (m:=m) N≃
      {X : EndpointNumericWord (setLength l b N) S d m //EverySchurEndpointGroupCrosses X.1} :=
  Equiv.subtypeEquiv (factoredNativeEndpointForestWordEquiv l b S N)
    (fun X=>(factoredNativeEndpointForestWordEquiv_crosses_iff l b S N X).symm)

noncomputable local instance nativeEndpointWordFintype (N : ℕ) :
    Fintype (EndpointNumericWord (setLength l b N) S d m) := Fintype.ofFinite _

noncomputable local instance centeredNativeEndpointForestFintype (N : ℕ) :
    Fintype (CenteredNativeEndpointForestFamily l b S (d:=d) (m:=m) N) := by
  letI : Finite (CenteredNativeEndpointForestFamily l b S (d:=d) (m:=m) N) :=
    Finite.of_equiv {X : EndpointNumericWord (setLength l b N) S d m //EverySchurEndpointGroupCrosses X.1}
      (centeredNativeEndpointForestWordEquiv l b S N).symm
  exact Fintype.ofFinite _

/-- Exact COMPLETE finite signed numerical family reindex. The arbitrary
weight is evaluated on the actual reconstructed original word. No
absolute value, numerical independence assumption, or global NoLeading
residual premise is supplied. -/
theorem sum_centered_nativeEndpointForest_words (N : ℕ)
    (f : EndpointNumericWord (setLength l b N) S d m→ℝ) :
    (∑X : {X : EndpointNumericWord (setLength l b N) S d m //EverySchurEndpointGroupCrosses X.1},f X.val)=
      ∑Z : CenteredNativeEndpointForestFamily l b S (d:=d) (m:=m) N,
        f (centeredNativeEndpointForestWordEquiv l b S N Z).val :=
  ((centeredNativeEndpointForestWordEquiv l b S N).sum_comp (fun X=>f X.val)).symm

end NativeNumeric
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `native_other_copy_no_leading` -/

section

/-! Exact unselected-copy interval transport for the actual
native maximal-forest chart. No properness or global NoLeading oracle. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval (IndependentLeadingGapArray)
variable {j d m : ℕ}

private theorem nativeOtherSlot_ext {F : Type} {r : F→ℕ}
    (z w : GlobalSlots r) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  dsimp only at hf
  subst g
  have hu : u=v := Fin.ext hv
  subst v
  rfl

private theorem nativeRawOldSlots_source {F : Type} (r : F→ℕ)
    (n : ℕ) (p : Fin (n+1)) (t : ℕ) (Q : GramRootedLeadingWord t)
    (f : F) (u : Fin (r f)) :
    leadingRawOldSlots r n p t Q ⟨.inl f,u⟩=⟨.inl f,u⟩ := by
  cases t with
  | zero=>change slotLengthEquiv r (Nat.add_zero n).symm ⟨.inl f,u⟩=⟨.inl f,u⟩
          cases Nat.add_zero n
          rfl
  | succ t=>exact StationaryGramSource.slotEquiv_source r p f u

private theorem nativeOtherSlotLength_source {F : Type} (r : F→ℕ)
    {n n' : ℕ} (h : n=n') (f : F) (u : Fin (r f)) :
    slotLengthEquiv r h ⟨.inl f,u⟩=⟨.inl f,u⟩ := by
  cases h
  rfl

private theorem nativeArrayOldSlots_source {F : Type} (r : F→ℕ)
    (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total)
    (f : F) (u : Fin (r f)) :
    leadingArrayOldSlots r g total n hg A ⟨.inl f,u⟩=⟨.inl f,u⟩ := by
  induction g generalizing total n with
  | zero=>cases total with
    | zero=>exact nativeOtherSlotLength_source r (Nat.add_zero n).symm f u
    | succ total=>exact Empty.elim A
  | succ g ih=>
    change (Σs : Fin (total+1),GramRootedLeadingWord s.val ×
      IndependentLeadingGapArray g (total-s.val)) at A
    rcases A with ⟨s,Q,T⟩
    let p : Fin (n+1) := ⟨g,by omega⟩
    let h := length_comp n total s.val (by have hh:=s.isLt;omega)
    let E := leadingRawOldSlots r n p s.val Q
    let H := leadingArrayOldSlots r g (total-s.val) (n+s.val) (by omega) T
    change slotLengthEquiv r h (H (E ⟨.inl f,u⟩))=_
    have hE : E ⟨.inl f,u⟩=⟨.inl f,u⟩ := nativeRawOldSlots_source r n p s.val Q f u
    have hH : H ⟨.inl f,u⟩=⟨.inl f,u⟩ := ih (total-s.val) (n+s.val) (by omega) T
    exact (congrArg (slotLengthEquiv r h) ((congrArg H hE).trans hH)).trans
      (nativeOtherSlotLength_source r h f u)

/-- The complete genuine old-slot embedding, including every retained
source factor and every unchanged unselected Gram ordinal. -/
noncomputable def nativeArrayOldMultiWalkSlots (l : Fin j→ℕ) (b : Fin j)
    (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total) :
    GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b n)) ↪
      GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b (n+total))) :=
  (MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n).symm.toEmbedding.trans
    ((leadingArrayOldSlots (EndpointInterior.retainedDegree l b) g total n hg A).trans
      (MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b (n+total)).toEmbedding)

theorem nativeArrayOldMultiWalkSlots_mate (l : Fin j→ℕ) (b : Fin j)
    (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)
    (z : GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b n))) :
    (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+total)
      (leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) g total n hg A P)).val
        (nativeArrayOldMultiWalkSlots l b g total n hg A z)=
      nativeArrayOldMultiWalkSlots l b g total n hg A
        ((MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P).val z) := by
  let E0 := MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n
  let E1 := MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b (n+total)
  let H := leadingArrayOldSlots (EndpointInterior.retainedDegree l b) g total n hg A
  have hback : E0.symm
      ((MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P).val z)=
        P.val (E0.symm z) := by
    have h := MultiWalkSource.OpenClean.rawPairingEquiv_mate
      (endpointSourceDegree j) l b n P (E0.symm z)
    change (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b n P).val
      (E0 (E0.symm z))=E0 (P.val (E0.symm z)) at h
    rw [Equiv.apply_symm_apply] at h
    exact (congrArg E0.symm h).trans (E0.symm_apply_apply (P.val (E0.symm z)))
  change (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) l b (n+total)
      (leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) g total n hg A P)).val
        (E1 (H (E0.symm z)))=
      E1 (H (E0.symm ((MultiWalkSource.OpenClean.rawPairingEquiv
        (endpointSourceDegree j) l b n P).val z)))
  exact (MultiWalkSource.OpenClean.rawPairingEquiv_mate
    (endpointSourceDegree j) l b (n+total)
    (leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) g total n hg A P)
    (H (E0.symm z))).trans
      ((congrArg E1 (leadingRawGapArrayInsert_old_mate
        (EndpointInterior.retainedDegree l b) g total n hg A P (E0.symm z))).trans
        (congrArg (fun w=>E1 (H w)) hback.symm))

private noncomputable def nativeOtherRetainedSlot (l : Fin j→ℕ) (b c : Fin j)
    (k : ℕ) (e : Fin (setLength l b 0 c)) (u : Fin 4) :
    GlobalSlots (StationaryGramSource.degree
      (MultiWalkSource.OpenClean.retainedDegree (endpointSourceDegree j) l b) k) :=
  ⟨.inl (.inr ⟨c,(e,u)⟩),⟨0,by change 0 < 1;omega⟩⟩

private theorem nativeOtherRetainedSlot_chart (l : Fin j→ℕ) (b c : Fin j)
    (hc : c≠b) (k : ℕ) (e : Fin (setLength l b 0 c)) (u : Fin 4) :
    MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b k
      (nativeOtherRetainedSlot l b c k e u)=
      (⟨.inr ⟨c,(Fin.cast ((setLength_other l b c 0 hc).trans
        (setLength_other l b c k hc).symm) e,u)⟩,
          ⟨0,by change 0 < 1;omega⟩⟩ : GlobalSlots
        (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b k))) := by
  apply nativeOtherSlot_ext
  · change MultiWalkSource.OpenClean.factorForward l b k (.inl (.inr ⟨c,(e,u)⟩))=_
    simp only [MultiWalkSource.OpenClean.factorForward,dite_eq_right hc]
    rfl
  · rfl

theorem nativeArrayOldMultiWalkSlots_other_fourPort (l : Fin j→ℕ) (b c : Fin j)
    (hc : c≠b) (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total)
    (a : Fin (setLength l b n c)) (u : Fin 4) :
    nativeArrayOldMultiWalkSlots l b g total n hg A
      ⟨.inr ⟨c,(a,u)⟩,⟨0,by change 0 < 1;omega⟩⟩=
      (⟨.inr ⟨c,(Fin.cast ((setLength_other l b c n hc).trans
        (setLength_other l b c (n+total) hc).symm) a,u)⟩,
          ⟨0,by change 0 < 1;omega⟩⟩ : GlobalSlots
        (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b (n+total)))) := by
  let a0 : Fin (setLength l b 0 c) := ⟨a.val,by
    simpa only [setLength_other l b c n hc,setLength_other l b c 0 hc] using a.isLt⟩
  let E0 := MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b n
  let E1 := MultiWalkSource.OpenClean.slotEquiv (endpointSourceDegree j) l b (n+total)
  let H := leadingArrayOldSlots (EndpointInterior.retainedDegree l b) g total n hg A
  let z := nativeOtherRetainedSlot l b c n a0 u
  let z' := nativeOtherRetainedSlot l b c (n+total) a0 u
  let w : GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) (setLength l b n)) :=
    ⟨.inr ⟨c,(a,u)⟩,⟨0,by change 0 < 1;omega⟩⟩
  have hlo : E0 z=w :=
    (nativeOtherRetainedSlot_chart l b c hc n a0 u).trans (by
      apply nativeOtherSlot_ext <;> rfl)
  have hback : E0.symm w=z :=
    (congrArg E0.symm hlo.symm).trans (E0.symm_apply_apply z)
  have hsource : H z=z' :=
    nativeArrayOldSlots_source (EndpointInterior.retainedDegree l b) g total n hg A
      (.inr ⟨c,(a0,u)⟩) ⟨0,by change 0 < 1;omega⟩
  change E1 (H (E0.symm w))=_
  exact (congrArg (fun v=>E1 (H v)) hback).trans
    ((congrArg E1 hsource).trans
      ((nativeOtherRetainedSlot_chart l b c hc (n+total) a0 u).trans (by
        apply nativeOtherSlot_ext <;> rfl)))

/-- This is an exact actual interval iff on EVERY unselected copy,
including all positive sites and the original mate restriction. -/
theorem nativeArray_other_noLeadingWalk_iff (l : Fin j→ℕ) (b c : Fin j)
    (hc : c≠b) (g total n : ℕ) (hg : g ≤ n+1) (A : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n) :
    MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b (n+total))
      (multiWalkRawEquiv _ (EndpointInterior.rawChart l b (n+total)
        (leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) g total n hg A P))) c ↔
      MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b n)
        (multiWalkRawEquiv _ (EndpointInterior.rawChart l b n P)) c := by
  rw [EndpointInterior.multiWalk_rawChart,EndpointInterior.multiWalk_rawChart]
  let lo := setLength l b n
  let up := setLength l b (n+total)
  let hn : lo c=up c := (setLength_other l b c n hc).trans
    (setLength_other l b c (n+total) hc).symm
  apply MultiWalkSource.OpenClean.noLeadingWalk_transport_iff (endpointSourceDegree j)
    lo up c c _ _ (nativeArrayOldMultiWalkSlots l b g total n hg A) hn ?_
      (nativeArrayOldMultiWalkSlots_mate l b g total n hg A P)
  intro J z
  let K := MultiWalkSource.OpenClean.siteLengthEquiv hn J
  let hK := MultiWalkSource.OpenClean.siteLengthEquiv_length hn J
  let E := gramWickSlotLengthCast hK
  have he : edge K z.1.1=Fin.cast hn (edge J (E z).1.1) := by
    apply Fin.ext
    change K.start+z.1.1.val=J.start+(E z).1.1.val
    have hs : K.start=J.start := MultiWalkSource.OpenClean.siteLengthEquiv_start hn J
    rw [hs]
    exact congrArg (fun a : ℕ=>J.start+a) (gramWickSlotLengthCast_edge_val hK z).symm
  have hp : z.1.2=(E z).1.2 := (gramWickSlotLengthCast_port hK z).symm
  have hleft : MultiWalkSource.OpenClean.intervalSlot (endpointSourceDegree j) up c K z=
      (⟨.inr ⟨c,(Fin.cast hn (edge J (E z).1.1),(E z).1.2)⟩,
        ⟨0,by change 0 < 1;omega⟩⟩ : GlobalSlots (MultiWalkSource.degree (endpointSourceDegree j) up)) :=
    congrArg (fun eu : Fin (up c)×Fin 4=>
      (⟨.inr ⟨c,eu⟩,⟨0,by change 0 < 1;omega⟩⟩ : GlobalSlots
        (MultiWalkSource.degree (endpointSourceDegree j) up))) (Prod.ext he hp)
  exact hleft.trans
    (nativeArrayOldMultiWalkSlots_other_fourPort l b c hc g total n hg A
      (edge J (E z).1.1) (E z).1.2).symm

private theorem nativeCast_other_noLeadingWalk_iff (l : Fin j→ℕ) (b c : Fin j)
    {n n' : ℕ} (h : n=n')
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n) :
    MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b n')
      (multiWalkRawEquiv _ (EndpointInterior.rawChart l b n'
        (rawLengthCast (EndpointInterior.retainedDegree l b) h P))) c ↔
      MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b n)
        (multiWalkRawEquiv _ (EndpointInterior.rawChart l b n P)) c := by cases h;rfl

theorem factoredNativeEndpointForest_other_noLeadingWalk_iff
    (l : Fin j→ℕ) (b c : Fin j) (hc : c≠b) (S : Finset (Fin j)) (N : ℕ)
    (X : FactoredNativeEndpointForestFamily l b S (d:=d) (m:=m) N) :
    MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b N)
      (multiWalkRawEquiv _ (factoredNativeEndpointForestWordEquiv l b S N X).1) c ↔
      MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b X.1.1.val)
        (multiWalkRawEquiv _ (nativeForestResidualWord l b S N X).1) c := by
  rw [factoredNativeEndpointForestWordEquiv_raw]
  change MultiWalkSource.NoLeadingWalk (endpointSourceDegree j) (setLength l b N)
    (multiWalkRawEquiv _ (EndpointInterior.rawChart l b N
      (rawLengthCast (EndpointInterior.retainedDegree l b) (nativeRawForestLengthEq N X.1.1)
        (leadingRawGapArrayInsert (EndpointInterior.retainedDegree l b) (X.1.1.val+1)
          (N-X.1.1.val) X.1.1.val le_rfl X.1.2.1 X.1.2.2.val.val)))) c ↔_
  rw [nativeCast_other_noLeadingWalk_iff]
  exact nativeArray_other_noLeadingWalk_iff l b c hc (X.1.1.val+1) (N-X.1.1.val)
    X.1.1.val le_rfl X.1.2.1 X.1.2.2.val.val

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end
