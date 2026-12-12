import graph.vertical.root.pair.stationary.full_kernels
import graph.vertical.root.pair.singleton.unified_flags
import graph.stationary.source_singleton_no_leading
import graph.vertical.root.pair.retained.gap_locality
import graph.stationary.source_singleton

/-!
# Singleton raw

This module collects the following parts, each in its own section:

- `interval_chart`: The one-walk chart preserves each actual original interval raw restriction. Its generated minimum therefore has the exact same deficit. In particular generic stationary NoLeading is precisely the actu
- `no_leading_chart`: The stationary chronology lists exactly all actual intervals in the selected original copy. This is a literal Site inverse, so NoLeading is reflected in both directions with genuine Fin3 labels and tr
- `singleton_slots`: The actual Fin3 singleton and the stationary one-walk singleton are literally the same original slot substitution. The equality retains all stationary factors, the true four Gram ports and the same pe
- `singleton_raw`: Exact conjugacy of the two actual original Gaussian matching constructors. Only literal factor/slot length transport is used; no sample kernel, admissibility or reconstruction premise is supplied.
-/

/-! ## `interval_chart` -/

section

/-! The one-walk chart preserves each actual original interval raw
restriction. Its generated minimum therefore has the exact same deficit.
In particular generic stationary NoLeading is precisely the actual
selected-copy predicate; no numerical source/trace data is discarded. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B]

noncomputable def intervalSite (l : B→ℕ) (b : B) {n : ℕ}
    (I : StationaryGramSource.LeadingInterval.Site n) : FreeInterval.LinearSite (setLength l b n) :=
  ⟨b,⟨(⟨I.start,by
    rw [setLength_same]
    exact I.2.val.1.isLt⟩,
    ⟨I.stop,by
      rw [setLength_same]
      exact I.2.val.2.isLt⟩),I.2.property⟩⟩

omit [Fintype B] in
@[simp] theorem intervalSite_length (l : B→ℕ) (b : B) {n : ℕ}
    (I : StationaryGramSource.LeadingInterval.Site n) : (intervalSite l b I).length=I.length := rfl

omit [Fintype B] in
theorem intervalSite_slot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) {n : ℕ}
    (I : StationaryGramSource.LeadingInterval.Site n) (z : GramWickSlot I.length) :
    FreeLinearInterval.slot τ k (intervalSite l b I) z=
      slotEquiv τ k l b n (StationaryGramSource.LeadingInterval.slot (retainedDegree τ k l b) I z) := rfl

section Actual
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (n : ℕ) (next : B→ B)
  (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)
  {d m : ℕ} (X : SameRawNumericLabels τ k (setLength l b n) next (rawPairingEquiv τ k l b n P) d m)

omit [Fintype B] in
theorem intervalSite_closed_iff (I : StationaryGramSource.LeadingInterval.Site n) :
    FreeLinearInterval.Closed τ k (intervalSite l b I) (rawPairingEquiv τ k l b n P)↔
      StationaryGramSource.LeadingInterval.Closed (retainedDegree τ k l b) I P := by
  have hm (z : GramWickSlot I.length) :
      (rawPairingEquiv τ k l b n P).val (FreeLinearInterval.slot τ k (intervalSite l b I) z)=
        slotEquiv τ k l b n (P.val (StationaryGramSource.LeadingInterval.slot (retainedDegree τ k l b) I z)) :=
    (congrArg (rawPairingEquiv τ k l b n P).val (intervalSite_slot τ k l b I z)).trans
      (rawPairingEquiv_mate τ k l b n P _)
  constructor
  · intro h z
    obtain ⟨w,hw⟩:=h z
    exact ⟨w,(slotEquiv τ k l b n).injective
      ((intervalSite_slot τ k l b I w).symm.trans (hw.trans (hm z)))⟩
  · intro h z
    obtain ⟨w,hw⟩:=h z
    exact ⟨w,(intervalSite_slot τ k l b I w).trans
      ((congrArg (slotEquiv τ k l b n) hw).trans (hm z).symm)⟩

omit [Fintype B] in
theorem intervalSite_raw (I : StationaryGramSource.LeadingInterval.Site n)
    (h : StationaryGramSource.LeadingInterval.Closed (retainedDegree τ k l b) I P)
    (h' : FreeLinearInterval.Closed τ k (intervalSite l b I) (rawPairingEquiv τ k l b n P)) :
    FreeLinearInterval.raw τ k (intervalSite l b I) (rawPairingEquiv τ k l b n P) h'=
      StationaryGramSource.LeadingInterval.raw (retainedDegree τ k l b) I P h := by
  apply Wick.Pairing.ext
  intro z
  have hh:=FreeLinearInterval.raw_original τ k (intervalSite l b I) (rawPairingEquiv τ k l b n P) h' z
  have hm : (rawPairingEquiv τ k l b n P).val
        (FreeLinearInterval.slot τ k (intervalSite l b I) z)=
      slotEquiv τ k l b n (P.val (StationaryGramSource.LeadingInterval.slot (retainedDegree τ k l b) I z)) :=
    (congrArg (rawPairingEquiv τ k l b n P).val (intervalSite_slot τ k l b I z)).trans
      (rawPairingEquiv_mate τ k l b n P _)
  have he:=(slotEquiv τ k l b n).injective
    ((intervalSite_slot τ k l b I ((FreeLinearInterval.raw τ k (intervalSite l b I) _ h').val z)).symm.trans
      (hh.trans hm))
  exact StationaryGramSource.LeadingInterval.slot_injective (retainedDegree τ k l b) I
    (he.trans (StationaryGramSource.LeadingInterval.raw_original (retainedDegree τ k l b) I P h z).symm)

omit [Fintype B] in
theorem intervalSite_leading_iff (I : StationaryGramSource.LeadingInterval.Site n) :
    FreeLinearInterval.LeadingAt τ k next (rawPairingEquiv τ k l b n P) X (intervalSite l b I)↔
      StationaryGramSource.LeadingInterval.Leading (retainedDegree τ k l b)
        (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) I P
        (gramProper_of_actual_labels τ k l b n next P X) := by
  let hp:=gramProper_of_actual_labels τ k l b n next P X
  have hc:=intervalSite_closed_iff τ k l b n P I
  have hd (h : StationaryGramSource.LeadingInterval.Closed (retainedDegree τ k l b) I P)
      (h' : FreeLinearInterval.Closed τ k (intervalSite l b I) (rawPairingEquiv τ k l b n P)) :
      gramDimensionDeficit (FreeLinearInterval.pattern τ k next (intervalSite l b I) _ X h')=
        gramDimensionDeficit (StationaryGramSource.LeadingInterval.pattern (retainedDegree τ k l b)
          (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) I P hp h) := by
    exact gramDimensionDeficit_eq_of_minimal_raw_heq _ _
      (FreeLinearInterval.pairing τ k next (intervalSite l b I) _ X h')
      (StationaryGramSource.LeadingInterval.pairing (retainedDegree τ k l b)
        (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) I P hp h)
      (FreeLinearInterval.minimal τ k next (intervalSite l b I) _ X h')
      (StationaryGramSource.LeadingInterval.minimal (retainedDegree τ k l b)
        (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) I P hp h) rfl
      (heq_of_eq (intervalSite_raw τ k l b n P I h h'))
  constructor
  · rintro ⟨h',hδ⟩
    exact ⟨hc.mp h',(hd (hc.mp h') h').symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(hd h (hc.mpr h)).trans hδ⟩
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end

/-! ## `no_leading_chart` -/

section

/-! The stationary chronology lists exactly all actual intervals in the
selected original copy. This is a literal Site inverse, so NoLeading is
reflected in both directions with genuine Fin3 labels and trace gluing. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B]

omit [Fintype B] in
noncomputable def selectedSite (l : B→ℕ) (b : B) {n : ℕ}
    (J : FreeInterval.LinearSite (setLength l b n)) (hc : J.1=b) :
    StationaryGramSource.LeadingInterval.Site n :=
  ⟨(),⟨(⟨J.start,by
    have h : J.start < setLength l b n J.1+1:=J.2.val.1.isLt
    rw [hc,setLength_same] at h
    exact h⟩,⟨J.stop,by
      have h : J.stop < setLength l b n J.1+1:=J.2.val.2.isLt
      rw [hc,setLength_same] at h
      exact h⟩),J.2.property⟩⟩

 omit [Fintype B] in
 theorem intervalSite_selectedSite (l : B→ℕ) (b : B) {n : ℕ}
    (J : FreeInterval.LinearSite (setLength l b n)) (hc : J.1=b) :
    intervalSite l b (selectedSite l b J hc)=J := by
  rcases J with ⟨c,⟨⟨s,t⟩,h⟩⟩
  change c=b at hc
  subst c
  rfl

 omit [Fintype B] in
 theorem selectedSite_intervalSite (l : B→ℕ) (b : B) {n : ℕ}
    (I : StationaryGramSource.LeadingInterval.Site n) :
    selectedSite l b (intervalSite l b I) rfl=I := by
  rcases I with ⟨c,⟨⟨s,t⟩,h⟩⟩
  cases c
  rfl

 omit [Fintype B] in
 theorem noLeading_selected_iff (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (n : ℕ) (next : B→ B) (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n)
    {d m : ℕ} (X : SameRawNumericLabels τ k (setLength l b n) next (rawPairingEquiv τ k l b n P) d m) :
    (∀J : FreeInterval.LinearSite (setLength l b n), J.1=b→
      ¬FreeLinearInterval.LeadingAt τ k next (rawPairingEquiv τ k l b n P) X J) ↔
    StationaryGramSource.LeadingInterval.NoLeading (retainedDegree τ k l b)
      (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next) P
      (gramProper_of_actual_labels τ k l b n next P X) := by
  constructor
  · intro h I hI
    exact h (intervalSite l b I) rfl ((intervalSite_leading_iff τ k l b n next P X I).mpr hI)
  · intro h J hc hJ
    have hJ' : FreeLinearInterval.LeadingAt τ k next (rawPairingEquiv τ k l b n P) X
        (intervalSite l b (selectedSite l b J hc)) :=
      (intervalSite_selectedSite l b J hc).symm ▸ hJ
    exact h (selectedSite l b J hc)
      ((intervalSite_leading_iff τ k l b n next P X (selectedSite l b J hc)).mp hJ')

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end

/-! ## `singleton_slots` -/

section

/-! The actual Fin3 singleton and the stationary one-walk singleton are
literally the same original slot substitution. The equality retains all
stationary factors, the true four Gram ports and the same permutation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem singletonChartLength (l : B→ℕ) (b : B) (n : ℕ) :
    FreeSqueeze.growLength (setLength l b n) b=setLength l b (n+1) := by
  funext c
  by_cases hc : c=b
  · subst c;simp [setLength]
  · simp [setLength,hc]

 def singletonChartEdge (l : B→ℕ) (b : B) {n : ℕ} (e : Fin n) : Fin (setLength l b n b) :=
  ⟨e.val,by simpa only [setLength_same] using e.isLt⟩

omit [Fintype B] in
private theorem singletonRetainedEdge_val (l : B→ℕ) (b : B) {n : ℕ} (e a : Fin n) :
    (FreeSqueeze.retainedEdge (setLength l b n) b (singletonChartEdge l b e) b
      (singletonChartEdge l b a)).val=
      (FreeInterval.oldEdge (t:=1) e.succ a).val := by
  change (if b=b ∧ e.val+1 ≤ a.val then a.val+1 else a.val)=
    (if a.val < e.val+1 then a.val else a.val+1)
  simp only [true_and]
  split_ifs <;> omega

omit [Fintype B] in
private theorem singletonFactorNew_outgoing (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) {n : ℕ} (e : Fin n) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    FreeSqueeze.factorEquiv τ (setLength l b n) b (singletonChartEdge l b e) π
      (.inr (gramOutgoingSlot (0 : Fin 1) u).1)=
      ⟨b,.inr (gramOutgoingSlot
        (FreeSqueeze.newSplitEdge (setLength l b n) b (singletonChartEdge l b e)) (π u)).1⟩ := by
  have h:=congrArg Sigma.fst (FreeSqueeze.slotEquiv_new_outgoing τ k (setLength l b n) b
    (singletonChartEdge l b e) π u)
  rw [FreeSqueeze.slotEquiv_new_factor] at h
  exact h

omit [Fintype B] in
private theorem singletonFactorNew_incoming (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) {n : ℕ} (e : Fin n) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    FreeSqueeze.factorEquiv τ (setLength l b n) b (singletonChartEdge l b e) π
      (.inr (gramIncomingSlot (0 : Fin 1) u).1)=
      ⟨b,.inr (gramIncomingSlot
        (FreeSqueeze.oldSplitEdge (setLength l b n) b (singletonChartEdge l b e)) u).1⟩ := by
  have h:=congrArg Sigma.fst (FreeSqueeze.slotEquiv_new_incoming τ k (setLength l b n) b
    (singletonChartEdge l b e) π u)
  rw [FreeSqueeze.slotEquiv_new_factor] at h
  fin_cases u <;> exact h

private theorem singletonGenericNew_outgoing {F : Type} {n : ℕ} (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    StationaryGramSource.singletonFactorEquiv (F:=F) e π (.inr (gramOutgoingSlot (0 : Fin 1) u).1)=
      .inr (gramOutgoingSlot e.succ (π u)).1 := by
  exact congrArg Sigma.fst
    (StationaryGramSource.singletonSlotEquiv_new_outgoing (fun _ : F=>1) e π u)

private theorem singletonGenericNew_incoming {F : Type} {n : ℕ} (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    StationaryGramSource.singletonFactorEquiv (F:=F) e π (.inr (gramIncomingSlot (0 : Fin 1) u).1)=
      .inr (gramIncomingSlot e.castSucc u).1 := by
  exact congrArg Sigma.fst
    (StationaryGramSource.singletonSlotEquiv_new_incoming (fun _ : F=>1) e π u)

 omit [Fintype B] in
 theorem singletonFactorSquare (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    {n : ℕ} (e : Fin n) (π : Equiv.Perm (Fin 2))
    (f : StationaryGramSource.Factor (RetainedFactor τ l b) n ⊕ GramTraceFactor 1) :
    ProtectedFreeEar.factorLengthEquiv τ (singletonChartLength l b n)
      (FreeSqueeze.factorEquiv τ (setLength l b n) b (singletonChartEdge l b e) π
        (Sum.map (factorEquiv τ l b n) id f))=
      factorEquiv τ l b (n+1) (StationaryGramSource.singletonFactorEquiv e π f) := by
  have hgram (a : Fin (FreeSqueeze.growLength (setLength l b n) b b))
      (c : Fin (n+1)) (u : Fin 4) (hval : a.val=c.val) :
      ProtectedFreeEar.factorLengthEquiv τ (singletonChartLength l b n) ⟨b,.inr (a,u)⟩=
        factorEquiv τ l b (n+1) (.inr (c,u)) := by
    rw [ProtectedFreeEar.factorLengthEquiv_gram]
    change (⟨b,.inr (Fin.cast _ a,u)⟩ : ProductFactor τ (setLength l b (n+1)))=
      ⟨b,.inr (⟨c.val,_⟩,u)⟩
    exact congrArg (fun j : Fin (setLength l b (n+1) b)=>
      (⟨b,.inr (j,u)⟩ : ProductFactor τ (setLength l b (n+1)))) (Fin.ext hval)
  cases f with
  | inl f=>
    cases f with
    | inl f=>
      rcases f with ⟨c,f⟩
      cases f with
      | inl f=>
        change ProtectedFreeEar.factorLengthEquiv τ (singletonChartLength l b n)
          (FreeSqueeze.factorEquiv τ (setLength l b n) b (singletonChartEdge l b e) π
            (.inl ⟨c,.inl f⟩))=⟨c,.inl f⟩
        rw [FreeSqueeze.factorEquiv_source,ProtectedFreeEar.factorLengthEquiv_source]
      | inr f=>
        rcases f with ⟨a,u⟩
        by_cases hc : c=b
        · have he : False:=by simpa only [setLength,hc,ite_true,Nat.not_lt_zero] using a.isLt
          exact he.elim
        · simp only [Sum.map_inl,StationaryGramSource.singletonFactorEquiv_source]
          change ProtectedFreeEar.factorLengthEquiv τ (singletonChartLength l b n)
            (FreeSqueeze.factorEquiv τ (setLength l b n) b (singletonChartEdge l b e) π
              (.inl (factorForward τ l b n (.inl ⟨c,.inr (a,u)⟩))))=
            factorForward τ l b (n+1) (.inl ⟨c,.inr (a,u)⟩)
          rw [factorForward,dite_eq_right hc,FreeSqueeze.factorEquiv_other τ _ b _ π c hc,
            ProtectedFreeEar.factorLengthEquiv_gram,factorForward,dite_eq_right hc]
          apply congrArg (fun j : Fin (setLength l b (n+1) c)=>
            (⟨c,.inr (j,u)⟩ : ProductFactor τ (setLength l b (n+1))))
          apply Fin.ext
          change (if c=b ∧ _ then _ else a.val)=a.val
          rw [ite_eq_right (by simp [hc])]
    | inr f=>
      rcases f with ⟨a,u⟩
      have hout (v : Fin 2) :
          ProtectedFreeEar.factorLengthEquiv τ (singletonChartLength l b n)
            (FreeSqueeze.factorEquiv τ (setLength l b n) b (singletonChartEdge l b e) π
              (.inl (factorEquiv τ l b n (.inr (gramOutgoingSlot a v).1))))=
            factorEquiv τ l b (n+1)
              (StationaryGramSource.singletonFactorEquiv e π (.inl (.inr (gramOutgoingSlot a v).1))) := by
        change ProtectedFreeEar.factorLengthEquiv τ _
          (FreeSqueeze.factorEquiv τ _ b _ π
            (.inl ⟨b,.inr (gramOutgoingSlot (singletonChartEdge l b a) v).1⟩))=_
        rw [FreeSqueeze.factorEquiv_outgoing,StationaryGramSource.singletonFactorEquiv_old_outgoing]
        exact hgram _ _ _ (singletonRetainedEdge_val l b e a)
      have hin (v : Fin 2) :
          ProtectedFreeEar.factorLengthEquiv τ (singletonChartLength l b n)
            (FreeSqueeze.factorEquiv τ (setLength l b n) b (singletonChartEdge l b e) π
              (.inl (factorEquiv τ l b n (.inr (gramIncomingSlot a v).1))))=
            factorEquiv τ l b (n+1)
              (StationaryGramSource.singletonFactorEquiv e π (.inl (.inr (gramIncomingSlot a v).1))) := by
        change ProtectedFreeEar.factorLengthEquiv τ _
          (FreeSqueeze.factorEquiv τ _ b _ π
            (.inl ⟨b,.inr (gramIncomingSlot (singletonChartEdge l b a) v).1⟩))=_
        by_cases ha : a=e
        · subst a
          rw [FreeSqueeze.factorEquiv_incoming_selected,
            StationaryGramSource.singletonFactorEquiv_old_incoming_split]
          apply hgram
          exact (FreeSqueeze.newSplitEdge_val _ _ _).trans rfl
        · have hae : singletonChartEdge l b a ≠ singletonChartEdge l b e := by
            intro h
            have hv:=congrArg (fun z : Fin (setLength l b n b)=>z.val) h
            exact ha (Fin.ext hv)
          rw [FreeSqueeze.factorEquiv_incoming_other τ _ b _ π _ hae,
            StationaryGramSource.singletonFactorEquiv_old_incoming_other e π a ha]
          exact hgram _ _ _ (singletonRetainedEdge_val l b e a)
      fin_cases u
      · exact hout 0
      · exact hout 1
      · exact hin 0
      · exact hin 1
  | inr f=>
    rcases f with ⟨a,u⟩
    have ha : a=0:=Subsingleton.elim _ _
    subst a
    have hout (v : Fin 2) :
        ProtectedFreeEar.factorLengthEquiv τ (singletonChartLength l b n)
          (FreeSqueeze.factorEquiv τ (setLength l b n) b (singletonChartEdge l b e) π
            (.inr (gramOutgoingSlot (0 : Fin 1) v).1))=
          factorEquiv τ l b (n+1)
            (StationaryGramSource.singletonFactorEquiv e π (.inr (gramOutgoingSlot (0 : Fin 1) v).1)) := by
      rw [singletonFactorNew_outgoing τ k,singletonGenericNew_outgoing]
      exact hgram _ _ _ ((FreeSqueeze.newSplitEdge_val _ _ _).trans rfl)
    have hin (v : Fin 2) :
        ProtectedFreeEar.factorLengthEquiv τ (singletonChartLength l b n)
          (FreeSqueeze.factorEquiv τ (setLength l b n) b (singletonChartEdge l b e) π
            (.inr (gramIncomingSlot (0 : Fin 1) v).1))=
          factorEquiv τ l b (n+1)
            (StationaryGramSource.singletonFactorEquiv e π (.inr (gramIncomingSlot (0 : Fin 1) v).1)) := by
      rw [singletonFactorNew_incoming τ k,singletonGenericNew_incoming]
      exact hgram _ _ _ ((FreeSqueeze.oldSplitEdge_val _ _ _).trans rfl)
    fin_cases u
    · exact hout 0
    · exact hout 1
    · exact hin 0
    · exact hin 1

omit [Fintype B] in
private theorem singletonSquareSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (z w : GlobalSlots (productDegree τ k l)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  have h : u=v:=Fin.ext hv
  subst v
  rfl

 omit [Fintype B] in
 theorem singletonSlotSquare (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    {n : ℕ} (e : Fin n) (π : Equiv.Perm (Fin 2))
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ k l b) n) ⊕ GramWickSlot 1) :
    ProtectedFreeEar.slotLengthEquiv τ k (singletonChartLength l b n)
      (FreeSqueeze.slotEquiv τ k (setLength l b n) b (singletonChartEdge l b e) π
        ((Equiv.sumCongr (slotEquiv τ k l b n) (Equiv.refl _)) z))=
      slotEquiv τ k l b (n+1)
        (StationaryGramSource.singletonSlotEquiv (retainedDegree τ k l b) e π z) := by
  apply singletonSquareSlot_ext
  · rw [ProtectedFreeEar.slotLengthEquiv_factor,slotEquiv_factor,
      StationaryGramSource.singletonSlotEquiv_factor]
    cases z with
    | inl z=>
      simp only [Equiv.sumCongr_apply,Sum.map_inl]
      rw [FreeSqueeze.slotEquiv_old_factor,slotEquiv_factor]
      exact singletonFactorSquare τ k l b e π (.inl z.1)
    | inr z=>
      simp only [Equiv.sumCongr_apply,Sum.map_inr]
      rw [FreeSqueeze.slotEquiv_new_factor]
      exact singletonFactorSquare τ k l b e π (.inr z.1)
  · rw [ProtectedFreeEar.slotLengthEquiv_ordinal]
    cases z <;> rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end

/-! ## `singleton_raw` -/

section

/-! Exact conjugacy of the two actual original Gaussian matching
constructors. Only literal factor/slot length transport is used; no
sample kernel, admissibility or reconstruction premise is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B]

omit [Fintype B] in
noncomputable def rawLengthEquiv (τ : B→ FramedShape) (k : B→ Fin 3) {l L : B→ℕ} (h : l=L) :
    RawPairing τ k l≃RawPairing τ k L := by cases h;exact Equiv.refl _

 omit [Fintype B] in
 theorem rawLengthEquiv_mate (τ : B→ FramedShape) (k : B→ Fin 3) {l L : B→ℕ} (h : l=L)
    (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    (rawLengthEquiv τ k h P).val (ProtectedFreeEar.slotLengthEquiv τ k h z)=
      ProtectedFreeEar.slotLengthEquiv τ k h (P.val z) := by cases h;rfl

 omit [Fintype B] in
 theorem singletonRawSquare (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    {n : ℕ} (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ k l b) n) :
    rawLengthEquiv τ k (singletonChartLength l b n)
      (FreeSqueeze.rawInsert τ k (setLength l b n) b (singletonChartEdge l b e) π
        (rawPairingEquiv τ k l b n P))=
      rawPairingEquiv τ k l b (n+1)
        (StationaryGramSource.singletonRawInsert (retainedDegree τ k l b) e π P) := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨v,rfl⟩:=((StationaryGramSource.singletonSlotEquiv (retainedDegree τ k l b) e π).trans
    (slotEquiv τ k l b (n+1))).surjective z
  cases v with
  | inl z=>
    change (rawLengthEquiv τ k _ _).val (slotEquiv τ k l b (n+1)
      (StationaryGramSource.singletonSlotEquiv _ e π (.inl z)))=_
    calc
      _=(rawLengthEquiv τ k (singletonChartLength l b n)
          (FreeSqueeze.rawInsert τ k (setLength l b n) b (singletonChartEdge l b e) π
            (rawPairingEquiv τ k l b n P))).val
          (ProtectedFreeEar.slotLengthEquiv τ k (singletonChartLength l b n)
            (FreeSqueeze.slotEquiv τ k (setLength l b n) b (singletonChartEdge l b e) π
              (.inl (slotEquiv τ k l b n z)))) :=
        congrArg (rawLengthEquiv τ k (singletonChartLength l b n) _).val
          (singletonSlotSquare τ k l b e π (.inl z)).symm
      _=ProtectedFreeEar.slotLengthEquiv τ k (singletonChartLength l b n)
          (FreeSqueeze.slotEquiv τ k (setLength l b n) b (singletonChartEdge l b e) π
            (.inl (slotEquiv τ k l b n (P.val z)))) := by
        rw [rawLengthEquiv_mate,FreeSqueeze.rawInsert_old,rawPairingEquiv_mate]
      _=slotEquiv τ k l b (n+1)
          (StationaryGramSource.singletonSlotEquiv _ e π (.inl (P.val z))) :=
        singletonSlotSquare τ k l b e π (.inl (P.val z))
      _=_ := by
        have h:=rawPairingEquiv_mate τ k l b (n+1)
          (StationaryGramSource.singletonRawInsert (retainedDegree τ k l b) e π P)
          (StationaryGramSource.singletonSlotEquiv (retainedDegree τ k l b) e π (.inl z))
        exact (congrArg (slotEquiv τ k l b (n+1))
          (StationaryGramSource.singletonRawInsert_old (retainedDegree τ k l b) e π P z)).symm.trans h.symm
  | inr z=>
    change (rawLengthEquiv τ k _ _).val (slotEquiv τ k l b (n+1)
      (StationaryGramSource.singletonSlotEquiv _ e π (.inr z)))=_
    calc
      _=(rawLengthEquiv τ k (singletonChartLength l b n)
          (FreeSqueeze.rawInsert τ k (setLength l b n) b (singletonChartEdge l b e) π
            (rawPairingEquiv τ k l b n P))).val
          (ProtectedFreeEar.slotLengthEquiv τ k (singletonChartLength l b n)
            (FreeSqueeze.slotEquiv τ k (setLength l b n) b (singletonChartEdge l b e) π (.inr z))) :=
        congrArg (rawLengthEquiv τ k (singletonChartLength l b n) _).val
          (singletonSlotSquare τ k l b e π (.inr z)).symm
      _=ProtectedFreeEar.slotLengthEquiv τ k (singletonChartLength l b n)
          (FreeSqueeze.slotEquiv τ k (setLength l b n) b (singletonChartEdge l b e) π
            (.inr (gramOneLoopRawPairing.val z))) := by
        rw [rawLengthEquiv_mate,FreeSqueeze.rawInsert_new]
      _=slotEquiv τ k l b (n+1)
          (StationaryGramSource.singletonSlotEquiv _ e π (.inr (gramOneLoopRawPairing.val z))) :=
        singletonSlotSquare τ k l b e π (.inr (gramOneLoopRawPairing.val z))
      _=_ := by
        have h:=rawPairingEquiv_mate τ k l b (n+1)
          (StationaryGramSource.singletonRawInsert (retainedDegree τ k l b) e π P)
          (StationaryGramSource.singletonSlotEquiv (retainedDegree τ k l b) e π (.inr z))
        exact (congrArg (slotEquiv τ k l b (n+1))
          (StationaryGramSource.singletonRawInsert_new (retainedDegree τ k l b) e π P z)).symm.trans h.symm

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end
