import graph.offdiag.schur.leading
import graph.offdiag.schur.singleton.fixed_degree_equiv

/-!
# Other

This module collects the following parts, each in its own section:

- `other_copy_slots`: Literal other-copy slot transport for singleton surgery. The terminal surgery exchanges the selected source boundary pair, so the proof fixes only the actual other-copy Gram factors; it does not asser
- `other_no_leading`: Complete singleton smoothing preserves every other copy's genuine NoLeadingRaw predicate. Properness is derived from the complete actual numerical word; terminal source-boundary motion is handled by t
- `other_rows`: Singleton smoothing preserves the exact non-singleton status of every other copy's original free row. This is literal generated-row transport, including terminal surgery and empty selected walks.
-/

/-! ## `other_copy_slots` -/

section

/-! Literal other-copy slot transport for singleton surgery. The
terminal surgery exchanges the selected source boundary pair, so the
proof fixes only the actual other-copy Gram factors; it does not assert
that every stationary factor is fixed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {n N : ℕ}

noncomputable def singletonOtherGramFactor (τ : I → FramedShape) (l : I → ℕ) (b c : I) (hc : c≠b)
    (e : Fin (l c)) (u : Fin 4) : RetainedFactor τ l b :=
  .inl ⟨c,.inr (⟨e.val,by simpa only [setLength_other l b c 0 hc] using e.isLt⟩,u)⟩

noncomputable def singletonOtherGramSlot (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b) (e : Fin (l c)) (u : Fin 4) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) :=
  ⟨.inl (singletonOtherGramFactor τ l b c hc e u),⟨0,by change 0 < 1;omega⟩⟩

omit [Fintype I] in
private theorem singletonOtherSlot_ext {A : Type} {r : A → ℕ}
    (z w : GlobalSlots r) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  dsimp only at hf
  subst g
  have hu : u=v := Fin.ext hv
  subst v
  rfl

 omit [Fintype I] in
 theorem singletonOtherGramSlot_chart (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b) (k : ℕ) (e : Fin (l c)) (u : Fin 4) :
    slotEquiv τ l s b k (singletonOtherGramSlot τ l s b c hc e u)=
      actualGramSlot τ (setLength l b k) s c
        ⟨e.val,by simpa only [setLength_other l b c k hc] using e.isLt⟩ u := by
  apply singletonOtherSlot_ext
  · change factorForward τ l b k (.inl (singletonOtherGramFactor τ l b c hc e u))=_
    simp only [singletonOtherGramFactor,factorForward,dite_eq_right hc]
    rfl
  · rfl

 omit [Fintype I] in
 theorem singletonOtherGramSlot_internal (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b) (i : Fin n) (π : Equiv.Perm (Fin 2)) (e : Fin (l c)) (u : Fin 4) :
    StationaryGramSource.singletonSlotEquiv (retainedDegree τ l s b) i π
      (.inl (singletonOtherGramSlot τ l s b c hc e u))=singletonOtherGramSlot τ l s b c hc e u :=
  StationaryGramSource.singletonSlotEquiv_source _ i π _ _

 omit [Fintype I] in
 theorem singletonOtherGramSlot_terminal (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b) (π : Equiv.Perm (Fin 2)) (e : Fin (l c)) (u : Fin 4) :
    StationaryGramSource.terminalSlotEquiv (n:=n) (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b)
      (rightBoundaryFactor_degree τ l s b) π (.inl (singletonOtherGramSlot τ l s b c hc e u))=
        singletonOtherGramSlot τ l s b c hc e u := by
  have hn : singletonOtherGramFactor τ l b c hc e u ∉ Set.range (rightBoundaryEmbedding τ l b) := by
    rintro ⟨v,hv⟩
    have hh := congrArg (fun f : RetainedFactor τ l b=>match f with
      | .inl ⟨_,.inr _⟩ => true | _ => false) hv
    change false=true at hh
    cases hh
  apply singletonOtherSlot_ext
  · exact (StationaryGramSource.terminalSlotEquiv_factor (retainedDegree τ l s b)
      (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π
      (.inl (singletonOtherGramSlot τ l s b c hc e u))).trans
        (StationaryGramSource.terminalFactorEquiv_source_other (rightBoundaryEmbedding τ l b) π _ hn)
  · rfl

 omit [Fintype I] in
 theorem singletonOtherCopy_interval (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b c : I) (hc : c≠b)
    (E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
      GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N))
    (hE : ∀(e : Fin (l c)) (u : Fin 4),E (singletonOtherGramSlot τ l s b c hc e u)=
      singletonOtherGramSlot τ l s b c hc e u)
    (J : Site (setLength l b n c)) (z : GramWickSlot (otherCopySite l b c n N hc J).length) :
    slot (retainedDegree τ (setLength l b N) s c) (otherCopySite l b c n N hc J) z=
      otherCopyOldSlots τ l s b c E
        (slot (retainedDegree τ (setLength l b n) s c) J (gramWickSlotLengthCast (otherCopySite_length l b c n N hc J) z)) := by
  apply (actualCopySlots τ (setLength l b N) s c).injective
  rw [actualCopySlots_interval,otherCopyOldSlots_actual,actualCopySlots_interval]
  let w:=gramWickSlotLengthCast (otherCopySite_length l b c n N hc J) z
  let e : Fin (l c):=⟨(edge J w.1.1).val,by have h:=(edge J w.1.1).isLt;simpa only [setLength_other l b c n hc] using h⟩
  have hmap : actualRetainedOldSlots τ l s b E
      (actualGramSlot τ (setLength l b n) s c ⟨e.val,by simpa only [setLength_other l b c n hc] using e.isLt⟩ w.1.2)=
      actualGramSlot τ (setLength l b N) s c ⟨e.val,by simpa only [setLength_other l b c N hc] using e.isLt⟩ w.1.2 := by
    rw [←singletonOtherGramSlot_chart τ l s b c hc n e w.1.2,actualRetainedOldSlots_chart,hE,
      singletonOtherGramSlot_chart τ l s b c hc N e w.1.2]
  have hlow : (⟨e.val,by simpa only [setLength_other l b c n hc] using e.isLt⟩ : Fin (setLength l b n c))=edge J w.1.1 := Fin.ext rfl
  have he : edge (otherCopySite l b c n N hc J) z.1.1=
      (⟨e.val,by simpa only [setLength_other l b c N hc] using e.isLt⟩ : Fin (setLength l b N c)) := by
    apply Fin.ext
    change (otherCopySite l b c n N hc J).start+z.1.1.val=J.start+w.1.1.val
    rw [otherCopySite_start]
    exact congrArg (fun a : ℕ=>J.start+a) (gramWickSlotLengthCast_edge_val (otherCopySite_length l b c n N hc J) z).symm
  have hu : z.1.2=w.1.2 := (gramWickSlotLengthCast_port (otherCopySite_length l b c n N hc J) z).symm
  exact (congrArg₂ (actualGramSlot τ (setLength l b N) s c) he hu).trans
    (hmap.symm.trans (congrArg (fun a=>actualRetainedOldSlots τ l s b E
      (actualGramSlot τ (setLength l b n) s c a w.1.2)) hlow))
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `other_no_leading` -/

section

/-! Complete singleton smoothing preserves every other copy's genuine
NoLeadingRaw predicate. Properness is derived from the complete actual
numerical word; terminal source-boundary motion is handled by the narrow
other-copy slot chart, not an assertion that all sources are fixed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {n N d m : ℕ}
section Generic
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b c : I) (hc : c≠b)
  (E : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ↪
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) N))
  (hE : ∀(e : Fin (l c)) (u : Fin 4),E (singletonOtherGramSlot τ l s b c hc e u)=
    singletonOtherGramSlot τ l s b c hc e u)
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (Q : StationaryGramSource.RawPairing (retainedDegree τ l s b) N)
  (hm : ∀z,Q.val (E z)=E (P.val z))

include hc E hE hm

 omit [Fintype I] in
 theorem singletonOtherCopy_leading_iff
    (hp : ActualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c)
    (hp' : ActualCopyProper τ (setLength l b N) s (rawPairingEquiv τ l s b N Q) c)
    (J : Site (setLength l b n c)) :
    ActualCopyLeading τ (setLength l b N) s (rawPairingEquiv τ l s b N Q) c hp'
      (otherCopySite l b c n N hc J) ↔
      ActualCopyLeading τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c hp J :=
  embedded_leading_iff _ _ _ _ _ _ J (otherCopySite l b c n N hc J) _ _
    (otherCopyOldSlots τ l s b c E) (otherCopySite_length l b c n N hc J)
    (singletonOtherCopy_interval τ l s b c hc E hE J)
    (otherCopyOldSlots_mate τ l s b c E P Q hm) hp hp'

 omit [Fintype I] in
 theorem singletonOtherCopy_noLeadingRaw_iff
    (hp : ActualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c)
    (hp' : ActualCopyProper τ (setLength l b N) s (rawPairingEquiv τ l s b N Q) c) :
    ActualCopyNoLeadingRaw τ (setLength l b N) s (rawPairingEquiv τ l s b N Q) c ↔
      ActualCopyNoLeadingRaw τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c := by
  constructor
  · intro h hpp J hJ
    exact h hp' (otherCopySite l b c n N hc J)
      ((singletonOtherCopy_leading_iff τ l s b c hc E hE P Q hm hpp hp' J).mpr hJ)
  · intro h hpp' K hK
    let hlen:=otherCopyLengthEq l b c n N hc
    let J:=siteLengthCast hlen.symm K
    have he : otherCopySite l b c n N hc J=K := siteLengthCast_apply_symm hlen K
    exact h hp J ((singletonOtherCopy_leading_iff τ l s b c hc E hE P Q hm hp hpp' J).mp (he.symm ▸ hK))
end Generic

section Words
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

def ProperChartCopyNoLeadingRaw {n : ℕ} (X : ProperChartWord τ l s b n d m) (c : I) : Prop :=
  ActualCopyNoLeadingRaw τ (setLength l b n) s (rawPairingEquiv τ l s b n X.1) c

 omit [Fintype I] in
 theorem properChartWord_actualCopyProper {n : ℕ} (X : ProperChartWord τ l s b n d m) (c : I) :
    ActualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n X.1) c :=
  GeneratedLabels.actualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n X.1)
    ((generatedLabelsChartEquiv τ l s b n X.1).symm X.2) c

 omit [Fintype I] in
 theorem unifiedSingletonWord_other_noLeadingRaw_iff {n : ℕ} (i : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) (c : I) (hc : c≠b) :
    ProperChartCopyNoLeadingRaw τ l s b (unifiedSingletonWord τ l s b i X) c ↔
      ProperChartCopyNoLeadingRaw τ l s b X.2.1 c := by
  by_cases hi : i.val < n
  · rw [unifiedSingletonWord_internal τ l s b i hi X]
    let e : Fin n:=⟨i.val,hi⟩
    let E := Function.Embedding.inl.trans
      (StationaryGramSource.singletonSlotEquiv (retainedDegree τ l s b) e X.1).toEmbedding
    exact singletonOtherCopy_noLeadingRaw_iff τ l s b c hc E
      (singletonOtherGramSlot_internal τ l s b c hc e X.1) X.2.1.1
      (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e X.1 X.2.1.1)
      (StationaryGramSource.singletonRawInsert_old (retainedDegree τ l s b) e X.1 X.2.1.1)
      (properChartWord_actualCopyProper τ l s b X.2.1 c)
      (properChartWord_actualCopyProper τ l s b (singletonPrimitiveWord τ l s b e X) c)
  · rw [unifiedSingletonWord_terminal τ l s b i hi X]
    let E := Function.Embedding.inl.trans
      (StationaryGramSource.terminalSlotEquiv (n:=n) (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b)
        (rightBoundaryFactor_degree τ l s b) X.1).toEmbedding
    exact singletonOtherCopy_noLeadingRaw_iff τ l s b c hc E
      (singletonOtherGramSlot_terminal τ l s b c hc X.1) X.2.1.1
      (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b)
        (rightBoundaryFactor_degree τ l s b) X.1 X.2.1.1)
      (StationaryGramSource.terminalRawInsert_old (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b)
        (rightBoundaryFactor_degree τ l s b) X.1 X.2.1.1)
      (properChartWord_actualCopyProper τ l s b X.2.1 c)
      (properChartWord_actualCopyProper τ l s b (terminalSingletonPrimitiveWord τ l s b X) c)

 omit [Fintype I] in
 theorem singletonProfileWriter_other_noLeadingRaw_iff (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) (c : I) (hc : c≠b) :
    ProperChartCopyNoLeadingRaw τ l s b (singletonProfileWriter τ l s b i xs X) c ↔
      ProperChartCopyNoLeadingRaw τ l s b X.val c := by
  induction xs generalizing i with
  | nil => rfl
  | cons t xs ih => cases t with
    | none => exact ih (i+1) X
    | some t => exact (unifiedSingletonWord_other_noLeadingRaw_iff τ l s b _ _ c hc).trans (ih i X)
end Words
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `other_rows` -/

section

/-! Singleton smoothing preserves the exact non-singleton status of
every other copy's original free row. This is literal generated-row
transport, including terminal surgery and empty selected walks. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

 def ActualCopyNoLaterSingleton (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (c : I) : Prop :=
  ∀q : Fin (l c),¬∀r : Row τ l,(rowSetoid τ l s P).r r (.inr ⟨c,q.succ⟩) → r = .inr ⟨c,q.succ⟩

variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

 omit [Fintype I] in
 theorem singletonPhysicalRow_chart_iff (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (v : StationaryGramSource.PhysicalRow (RetainedRow τ l b) n) :
    StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b) (retainedAttachment τ l b) P v ↔
      ∀r : Row τ (setLength l b n),
        (rowSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P)).r r (rowEquiv τ l b n v)→
          r=rowEquiv τ l b n v := by
  constructor
  · intro h r hr
    let w:=(rowEquiv τ l b n).symm r
    have hw : (StationaryGramSource.rowSetoid (retainedDegree τ l s b) (retainedAttachment τ l b) n P).r w v := by
      apply (rowSetoid_chart_iff τ l s b n P w v).mpr
      simpa only [w,Equiv.apply_symm_apply] using hr
    have he:=h w hw
    exact ((rowEquiv τ l b n).apply_symm_apply r).symm.trans (congrArg (rowEquiv τ l b n) he)
  · intro h w hw
    apply (rowEquiv τ l b n).injective
    exact h _ ((rowSetoid_chart_iff τ l s b n P w v).mp hw)

 omit [Fintype I] in
 theorem singletonOtherRows_chart_iff (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) (c : I) (hc : c≠b) :
    ActualCopyNoLaterSingleton τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c ↔
      ∀q : Fin (l c),¬StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b) (retainedAttachment τ l b)
        P (.inl (.inr ⟨⟨c,hc⟩,q.succ⟩)) := by
  constructor
  · intro h q hq
    let q' : Fin (setLength l b n c):=⟨q.val,by simpa only [setLength_other l b c n hc] using q.isLt⟩
    apply h q'
    exact (singletonPhysicalRow_chart_iff τ l s b n P (.inl (.inr ⟨⟨c,hc⟩,q.succ⟩))).mp hq
  · intro h q hq
    let q' : Fin (l c):=⟨q.val,by simpa only [setLength_other l b c n hc] using q.isLt⟩
    apply h q'
    apply (singletonPhysicalRow_chart_iff τ l s b n P (.inl (.inr ⟨⟨c,hc⟩,q'.succ⟩))).mpr
    exact hq

 omit [Fintype I] in
 theorem unifiedSingletonWord_other_rows_iff {n : ℕ} (i : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) (c : I) (hc : c≠b) :
    ActualCopyNoLaterSingleton τ (setLength l b (n+1)) s
      (rawPairingEquiv τ l s b (n+1) (unifiedSingletonWord τ l s b i X).1) c ↔
      ActualCopyNoLaterSingleton τ (setLength l b n) s (rawPairingEquiv τ l s b n X.2.1.1) c := by
  rw [singletonOtherRows_chart_iff τ l s b (n+1) _ c hc,singletonOtherRows_chart_iff τ l s b n _ c hc]
  apply forall_congr'
  intro q
  exact not_congr (unifiedSingletonWord_old_singleton_iff τ l s b i X (.inl (.inr ⟨⟨c,hc⟩,q.succ⟩)))

 omit [Fintype I] in
 theorem singletonProfileWriter_other_rows_iff (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) (c : I) (hc : c≠b) :
    ActualCopyNoLaterSingleton τ (setLength l b (singletonProfileLength i xs)) s
      (rawPairingEquiv τ l s b (singletonProfileLength i xs) (singletonProfileWriter τ l s b i xs X).1) c ↔
      ActualCopyNoLaterSingleton τ (setLength l b (singletonProfileBase i xs)) s
        (rawPairingEquiv τ l s b (singletonProfileBase i xs) X.val.1) c := by
  induction xs generalizing i with
  | nil=>rfl
  | cons t xs ih=>cases t with
    | none=>exact ih (i+1) X
    | some t=>exact (unifiedSingletonWord_other_rows_iff τ l s b _ _ c hc).trans (ih i X)

 omit [Fintype I] in
 theorem noLaterSingleton_selected_chart_iff {n : ℕ} (X : ProperChartWord τ l s b n d m) :
    NoLaterSingleton τ l s b X ↔
      ActualCopyNoLaterSingleton τ (setLength l b n) s (rawPairingEquiv τ l s b n X.1) b := by
  constructor
  · intro h q hq
    let q' : Fin n:=⟨q.val,by simpa only [setLength_same] using q.isLt⟩
    apply h q'
    apply (singletonPhysicalRow_chart_iff τ l s b n X.1 (.inr q'.succ)).mpr
    exact hq
  · intro h q hq
    let q' : Fin (setLength l b n b):=⟨q.val,by simpa only [setLength_same] using q.isLt⟩
    apply h q'
    exact (singletonPhysicalRow_chart_iff τ l s b n X.1 (.inr q.succ)).mp hq

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
