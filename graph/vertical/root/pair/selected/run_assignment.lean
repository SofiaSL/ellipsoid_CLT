import graph.vertical.root.pair.generated.normal_source_boundary
import graph.vertical.root.pair.generated.label_equiv
import graph.vertical.root.pair.maximal.normal_stem_runs

/-!
# Run assignment

This module collects the following parts, each in its own section:

- `normal_source_rows`: A canonical one-per-class choice of actual normal introduced source rows. Source/source pairs choose the smaller original copy; source/Gram pairs choose their source row. The selected class map is inj
- `stem_run_coverage`: Exact coverage by the canonical smaller-copy source selection. A source receiver of a good source row is itself a good introduced source row. Thus the selected ORIGINAL row classes recover all unselec
- `run_assignment`: The canonical source selection is constant on each actual maximal normal run. Selected source rows give exactly one representative of every generated row class touched by a good introduced source.
-/

/-! ## `normal_source_rows` -/

section

/-! A canonical one-per-class choice of actual normal introduced source
rows. Source/source pairs choose the smaller original copy; source/Gram
pairs choose their source row. The selected class map is injective, and
all original Gaussian mates stay in the computed other physical row. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRows
open InitialWrapHermite VerticalRepeatedRowSplit OriginalEstimatesProof
variable {K d m : ℕ}
variable (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
  (P : RawPairing (stemFamily σ r) κ l)

abbrev Index := Σb : Fin K,Fin (r b+1)
def physical (z : Index r) : PhysicalRow (stemFamily σ r) l:=
  .inl ⟨z.1,stemBackboneRow (σ z.1) (r z.1) z.2⟩
def rowClass (x : PhysicalRow (stemFamily σ r) l) :=
  Quotient.mk (generatedRowSetoid (stemFamily σ r) κ l P) x
def Normal (x : PhysicalRow (stemFamily σ r) l) : Prop:=
  Nat.card {y : PhysicalRow (stemFamily σ r) l //
    rowClass σ r κ l P y=rowClass σ r κ l P x}=2
noncomputable def other (x : PhysicalRow (stemFamily σ r) l) : PhysicalRow (stemFamily σ r) l:=
  normalFiberPartner (rowClass σ r κ l P) x

theorem physical_injective : Function.Injective (physical σ r l) := by
  intro x y he
  have hh : stemReceiverPhysical σ r l (.inl x)=stemReceiverPhysical σ r l (.inl y):=he
  exact Sum.inl.inj (stemReceiverPhysical_injective σ r l hh)

theorem other_class (x : PhysicalRow (stemFamily σ r) l) :
    rowClass σ r κ l P (other σ r κ l P x)=rowClass σ r κ l P x :=
  normalFiberPartner_label _ x

theorem other_involutive : Function.Involutive (other σ r κ l P) :=
  normalFiberPartner_involutive _

theorem other_spec (x : PhysicalRow (stemFamily σ r) l) (hx : Normal σ r κ l P x) :
    rowClass σ r κ l P (other σ r κ l P x)=rowClass σ r κ l P x ∧
    other σ r κ l P x≠x ∧
    ∀y,rowClass σ r κ l P y=rowClass σ r κ l P x→ y=x ∨ y=other σ r κ l P x :=
  normalFiberPartner_spec _ x hx

theorem other_normal (x : PhysicalRow (stemFamily σ r) l) (hx : Normal σ r κ l P x) :
    Normal σ r κ l P (other σ r κ l P x) := by
  unfold Normal
  rw [other_class]
  exact hx

def Selected (z : Index r) : Prop:=
  match other σ r κ l P (physical σ r l z) with
  | .inl y=>z.1< y.1
  | .inr _=>True

abbrev SelectedRow := {z : Index r //
  Normal σ r κ l P (physical σ r l z) ∧ Selected σ r κ l P z}

theorem selected_class_injective : Function.Injective
    (fun z : SelectedRow σ r κ l P=>rowClass σ r κ l P (physical σ r l z.val)) := by
  intro x y he
  have hs:=other_spec σ r κ l P (physical σ r l x.val) x.property.1
  rcases hs.2.2 (physical σ r l y.val) he.symm with hsame|hother
  · exact Subtype.ext (physical_injective σ r l hsame.symm)
  · have hy : other σ r κ l P (physical σ r l y.val)=physical σ r l x.val := by
      rw [hother]
      exact other_involutive σ r κ l P (physical σ r l x.val)
    have hxlt : x.val.1< y.val.1 := by
      have hh:=x.property.2
      unfold Selected at hh
      rw [←hother] at hh
      exact hh
    have hylt : y.val.1< x.val.1 := by
      have hh:=y.property.2
      unfold Selected at hh
      rw [hy] at hh
      exact hh
    exact False.elim (lt_asymm hxlt hylt)

section Numeric
variable (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)

include X in
theorem source_other_copy_ne (z : Index r)
    (hn : Normal σ r κ l P (physical σ r l z))
    (c : Fin K) (q : Fin (stemFamily σ r c).squares)
    (he : other σ r κ l P (physical σ r l z)=.inl ⟨c,q⟩) : c≠z.1 := by
  intro hc
  subst c
  have hs:=other_spec σ r κ l P (physical σ r l z) hn
  have hh:=hs.1
  rw [he] at hh
  change generatedSourceRowClass (stemFamily σ r) κ l P z.1 q.succ=
    generatedSourceRowClass (stemFamily σ r) κ l P z.1
      (stemBackboneRow (σ z.1) (r z.1) z.2).succ at hh
  have hi:=X.toGenerated.sourceRow_injective z.1 (congrArg X.toGenerated.row hh)
  have hq : q=stemBackboneRow (σ z.1) (r z.1) z.2:=Fin.succ_injective _ hi
  apply hs.2.1
  rw [he,hq]
  rfl

include X in
theorem source_mate_row (z : Index r)
    (hn : Normal σ r κ l P (physical σ r l z))
    (u : SourceRowSlots (stemFamily σ r z.1) (stemBackboneRow (σ z.1) (r z.1) z.2)) :
    factorRow (stemFamily σ r) l
      (P.val (sourceSlot (stemFamily σ r) κ l z.1
        (stemBackboneRow (σ z.1) (r z.1) z.2) u)).1=
      other σ r κ l P (physical σ r l z) := by
  have hs:=other_spec σ r κ l P (physical σ r l z) hn
  have hm:=generatedRowSetoid_mate (stemFamily σ r) κ l P
    (sourceSlot (stemFamily σ r) κ l z.1 (stemBackboneRow (σ z.1) (r z.1) z.2) u)
  rcases hs.2.2 _ (Quotient.sound hm) with he|he
  · exact False.elim (source_slot_mate_row_ne (stemFamily σ r) κ l X.sourceRows
      X.sourceCircles X.walkRows X.gramCircles X.outerLeft X.outerRight X.pairing
      z.1 (stemBackboneRow (σ z.1) (r z.1) z.2) u he)
  · exact he

include X in
theorem source_pair_reverse (z w : Index r)
    (hn : Normal σ r κ l P (physical σ r l z))
    (he : other σ r κ l P (physical σ r l z)=physical σ r l w)
    (v : SourceRowSlots (stemFamily σ r w.1) (stemBackboneRow (σ w.1) (r w.1) w.2)) :
    ∃u : SourceRowSlots (stemFamily σ r z.1) (stemBackboneRow (σ z.1) (r z.1) z.2),
      P.val (sourceSlot (stemFamily σ r) κ l z.1
        (stemBackboneRow (σ z.1) (r z.1) z.2) u)=
      sourceSlot (stemFamily σ r) κ l w.1 (stemBackboneRow (σ w.1) (r w.1) w.2) v := by
  have hw : Normal σ r κ l P (physical σ r l w) := by
    rw [←he]
    exact other_normal σ r κ l P (physical σ r l z) hn
  have hp : other σ r κ l P (physical σ r l w)=physical σ r l z := by
    rw [←he]
    exact other_involutive σ r κ l P (physical σ r l z)
  have hm:=source_mate_row σ r κ l P X w hw v
  rw [hp] at hm
  obtain ⟨u,hu⟩:=sourceSlot_covers (stemFamily σ r) κ l z.1
    (stemBackboneRow (σ z.1) (r z.1) z.2) ⟨_,hm⟩
  refine ⟨u,?_⟩
  rw [hu]
  exact P.property.1 _

end Numeric
end EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRows

end

/-! ## `stem_run_coverage` -/

section

/-! Exact coverage by the canonical smaller-copy source selection. A
source receiver of a good source row is itself a good introduced source
row. Thus the selected ORIGINAL row classes recover all unselected mates
by involution; no reciprocal maximal interval or receiver-address field
is imposed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRows
open InitialWrapHermite VerticalRepeatedRowSplit OriginalEstimatesProof
variable {K d m : ℕ}
variable (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
  (P : RawPairing (stemFamily σ r) κ l)

theorem normal_iff_generated_support (x : PhysicalRow (stemFamily σ r) l) :
    Normal σ r κ l P x ↔ Nat.card {y : PhysicalRow (stemFamily σ r) l //
      (generatedRowSetoid (stemFamily σ r) κ l P).r y x}=2 := by
  have he:=Nat.card_congr (Equiv.subtypeEquivRight (fun y : PhysicalRow (stemFamily σ r) l=>
    (show rowClass σ r κ l P y=rowClass σ r κ l P x ↔
      (generatedRowSetoid (stemFamily σ r) κ l P).r y x from
      ⟨Quotient.exact,Quotient.sound⟩)))
  unfold Normal
  rw [he]

theorem good_normal (z : Index r)
    (hz : NormalStemRuns.GoodDepth σ r κ l P z.1 z.2) :
    Normal σ r κ l P (physical σ r l z) :=
  (normal_iff_generated_support σ r κ l P _).mpr hz.1

theorem source_partner_introduced (z : Index r)
    (hz : NormalStemRuns.GoodDepth σ r κ l P z.1 z.2)
    (c : Fin K) (q : Fin (stemFamily σ r c).squares)
    (he : other σ r κ l P (physical σ r l z)=.inl ⟨c,q⟩) :
    ∃a : Fin (r c+1),other σ r κ l P (physical σ r l z)=physical σ r l ⟨c,a⟩ := by
  cases hsplit : (stemRowSplitEquiv (σ c) (r c)).symm q with
  | inl a=>
    have hq:=congrArg (stemRowSplitEquiv (σ c) (r c)) hsplit
    rw [Equiv.apply_symm_apply] at hq
    change q=stemBackboneRow (σ c) (r c) a at hq
    refine ⟨a,?_⟩
    rw [he,hq]
    rfl
  | inr a=>
    have hq:=congrArg (stemRowSplitEquiv (σ c) (r c)) hsplit
    rw [Equiv.apply_symm_apply] at hq
    change q=stemOriginalSourceRow (σ c) (r c) a at hq
    have hclass:=other_class σ r κ l P (physical σ r l z)
    rw [he,hq] at hclass
    apply False.elim
    apply hz.2.1
    change rowClass σ r κ l P (physical σ r l z)∈protectedStemBaseGeneratedRows σ r κ l P
    rw [←hclass]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨c,a⟩,Finset.mem_univ _,rfl⟩)

section Numeric
variable (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)

include X in
theorem source_partner_good (z w : Index r)
    (hz : NormalStemRuns.GoodDepth σ r κ l P z.1 z.2)
    (he : other σ r κ l P (physical σ r l z)=physical σ r l w) :
    NormalStemRuns.GoodDepth σ r κ l P w.1 w.2 := by
  have hn:=good_normal σ r κ l P z hz
  have hw : Normal σ r κ l P (physical σ r l w) := by
    rw [←he]
    exact other_normal σ r κ l P (physical σ r l z) hn
  have hclass:=other_class σ r κ l P (physical σ r l z)
  rw [he] at hclass
  refine ⟨(normal_iff_generated_support σ r κ l P _).mp hw,?_,?_⟩
  · change rowClass σ r κ l P (physical σ r l w)∉protectedStemBaseGeneratedRows σ r κ l P
    rw [hclass]
    exact hz.2.1
  · intro c hc
    let v : SourceRowSlots (stemFamily σ r w.1) (stemBackboneRow (σ w.1) (r w.1) w.2):=
      ⟨c,⟨0,hc⟩⟩
    obtain ⟨u,hu⟩:=source_pair_reverse σ r κ l P X z w hn he v
    have hm:=generatedCircleSetoid_mate (stemFamily σ r) κ l nextIndex P
      (sourceSlot (stemFamily σ r) κ l z.1 (stemBackboneRow (σ z.1) (r z.1) z.2) u)
    rw [hu] at hm
    change (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P).r
      (sourcePhysicalCircle (stemFamily σ r) l ⟨w.1,c⟩)
      (sourcePhysicalCircle (stemFamily σ r) l ⟨z.1,u.1⟩) at hm
    let E : {x : PhysicalCircle (stemFamily σ r) l //
        (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P).r x
          (sourcePhysicalCircle (stemFamily σ r) l ⟨w.1,c⟩)} ≃
      {x : PhysicalCircle (stemFamily σ r) l //
        (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P).r x
          (sourcePhysicalCircle (stemFamily σ r) l ⟨z.1,u.1⟩)} :=
      Equiv.subtypeEquivRight (fun x=>⟨fun h=>(generatedCircleSetoid _ _ _ _ _).trans h hm,
        fun h=>(generatedCircleSetoid _ _ _ _ _).trans h ((generatedCircleSetoid _ _ _ _ _).symm hm)⟩)
    exact (Nat.card_congr E).trans (hz.2.2 u.1 (lt_of_le_of_lt (Nat.zero_le _) u.2.isLt))

include X in
theorem selected_pair_covers_good (z : Index r)
    (hz : NormalStemRuns.GoodDepth σ r κ l P z.1 z.2) :
    Selected σ r κ l P z ∨ ∃w : Index r,
      NormalStemRuns.GoodDepth σ r κ l P w.1 w.2 ∧ Selected σ r κ l P w ∧
      other σ r κ l P (physical σ r l z)=physical σ r l w := by
  by_cases hs : Selected σ r κ l P z
  · exact Or.inl hs
  · right
    cases he : other σ r κ l P (physical σ r l z) with
    | inr a=>
      exact False.elim (hs (by unfold Selected;rw [he];trivial))
    | inl a=>
      rcases a with ⟨c,q⟩
      have hn:=good_normal σ r κ l P z hz
      have hne:=source_other_copy_ne σ r κ l P X z hn c q he
      have hnl : ¬z.1< c := by
        intro h
        apply hs
        unfold Selected
        rw [he]
        exact h
      have hlt : c< z.1:=by omega
      obtain ⟨a,ha⟩:=source_partner_introduced σ r κ l P z hz c q he
      let w : Index r:=⟨c,a⟩
      have hg:=source_partner_good σ r κ l P X z w hz ha
      have hp : other σ r κ l P (physical σ r l w)=physical σ r l z := by
        rw [←ha]
        exact other_involutive σ r κ l P (physical σ r l z)
      refine ⟨w,hg,?_,he.symm.trans ha⟩
      unfold Selected
      rw [hp]
      exact hlt

include X in
theorem selected_mates_determine_all_good
    (Q : RawPairing (stemFamily σ r) κ l)
    (hselected : ∀z : Index r,NormalStemRuns.GoodDepth σ r κ l P z.1 z.2→
      Selected σ r κ l P z→
      ∀u : SourceRowSlots (stemFamily σ r z.1) (stemBackboneRow (σ z.1) (r z.1) z.2),
        Q.val (sourceSlot (stemFamily σ r) κ l z.1 (stemBackboneRow (σ z.1) (r z.1) z.2) u)=
        P.val (sourceSlot (stemFamily σ r) κ l z.1 (stemBackboneRow (σ z.1) (r z.1) z.2) u))
    (z : Index r) (hz : NormalStemRuns.GoodDepth σ r κ l P z.1 z.2)
    (u : SourceRowSlots (stemFamily σ r z.1) (stemBackboneRow (σ z.1) (r z.1) z.2)) :
    Q.val (sourceSlot (stemFamily σ r) κ l z.1 (stemBackboneRow (σ z.1) (r z.1) z.2) u)=
      P.val (sourceSlot (stemFamily σ r) κ l z.1 (stemBackboneRow (σ z.1) (r z.1) z.2) u) := by
  rcases selected_pair_covers_good σ r κ l P X z hz with hs|⟨w,hw,hs,he⟩
  · exact hselected z hz hs u
  · have hp : other σ r κ l P (physical σ r l w)=physical σ r l z := by
      rw [←he]
      exact other_involutive σ r κ l P (physical σ r l z)
    obtain ⟨v,hv⟩:=source_pair_reverse σ r κ l P X w z (good_normal σ r κ l P w hw) hp u
    have hQ:= (hselected w hw hs v).trans hv
    calc
      _=Q.val (Q.val (sourceSlot (stemFamily σ r) κ l w.1
          (stemBackboneRow (σ w.1) (r w.1) w.2) v)):=congrArg Q.val hQ.symm
      _=sourceSlot (stemFamily σ r) κ l w.1 (stemBackboneRow (σ w.1) (r w.1) w.2) v:=Q.property.1 _
      _=P.val (P.val (sourceSlot (stemFamily σ r) κ l w.1
          (stemBackboneRow (σ w.1) (r w.1) w.2) v)):=(P.property.1 _).symm
      _=P.val (sourceSlot (stemFamily σ r) κ l z.1
          (stemBackboneRow (σ z.1) (r z.1) z.2) u):=congrArg P.val hv
end Numeric
end EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRows

end

/-! ## `run_assignment` -/

section

/-! The canonical source selection is constant on each actual maximal
normal run. Selected source rows give exactly one representative of every
generated row class touched by a good introduced source. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRuns
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload OriginalEstimatesProof
variable {K d m : ℕ}
variable (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
  (P : RawPairing (stemFamily σ r) κ l)

noncomputable def indexAt (b : Fin K) (q : Run σ r κ l P b)
    (i : Fin (predLength σ r κ l P b q+1)) : NormalStemRows.Index r:=
  ⟨b,(depthAt σ r κ l P b q i).val⟩

theorem literalSlot_eq_backbone (b : Fin K) (q : Run σ r κ l P b)
    (i : Fin (predLength σ r κ l P b q+1)) (u : Fin 4) :
    literalStemRunSlot σ r κ l b (offset σ r κ l P b q) (predLength σ r κ l P b q)
      (budget σ r κ l P b q) i u=
      sourceSlot (stemFamily σ r) κ l b
        (stemBackboneRow (σ b) (r b) (depthAt σ r κ l P b q i).val)
        (backboneSourceSlot (σ b) (r b) (depthAt σ r κ l P b q i).val u) := by
  unfold literalStemRunSlot literalStemRunRow
  rw [literalDepth_eq]

section Numeric
variable (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)
include X

theorem other_indexAt_of_payload (b : Fin K) (q : Run σ r κ l P b)
    (hN : 2≤ predLength σ r κ l P b q+1)
    (p : RootedReceiverLadderPayload σ r κ l (predLength σ r κ l P b q+1) hN
      (P.val (literalStemRunSlot σ r κ l b (offset σ r κ l P b q)
        (predLength σ r κ l P b q) (budget σ r κ l P b q) 0 0)))
    (hp : ∀i u,P.val (literalStemRunSlot σ r κ l b (offset σ r κ l P b q)
      (predLength σ r κ l P b q) (budget σ r κ l P b q) i u)=rootedReceiverPayloadMate p i u)
    (i : Fin (predLength σ r κ l P b q+1)) :
    NormalStemRows.other σ r κ l P (NormalStemRows.physical σ r l (indexAt σ r κ l P b q i))=
      stemReceiverPhysical σ r l (receiverLadderRow r l p.1 (p.2.2.2.val.val.1 i)) := by
  have hm:=NormalStemRows.source_mate_row σ r κ l P X (indexAt σ r κ l P b q i)
    (NormalStemRows.good_normal σ r κ l P _ (depthAt σ r κ l P b q i).property)
    (backboneSourceSlot (σ b) (r b) (depthAt σ r κ l P b q i).val 0)
  have hh:=congrArg (fun z : GlobalSlots (productDegree (stemFamily σ r) κ l)=>
    factorRow (stemFamily σ r) l z.1) (hp i 0)
  rw [rootedReceiverPayloadMate_row,literalSlot_eq_backbone] at hh
  exact hm.symm.trans hh

theorem selected_indexAt_iff_tag (b : Fin K) (q : Run σ r κ l P b)
    (hN : 2≤ predLength σ r κ l P b q+1)
    (p : RootedReceiverLadderPayload σ r κ l (predLength σ r κ l P b q+1) hN
      (P.val (literalStemRunSlot σ r κ l b (offset σ r κ l P b q)
        (predLength σ r κ l P b q) (budget σ r κ l P b q) 0 0)))
    (hp : ∀i u,P.val (literalStemRunSlot σ r κ l b (offset σ r κ l P b q)
      (predLength σ r κ l P b q) (budget σ r κ l P b q) i u)=rootedReceiverPayloadMate p i u)
    (i : Fin (predLength σ r κ l P b q+1)) :
    NormalStemRows.Selected σ r κ l P (indexAt σ r κ l P b q i) ↔
      match p.1 with | .inl c=>b< c | .inr _=>True := by
  unfold NormalStemRows.Selected
  rw [other_indexAt_of_payload σ r κ l P X b q hN p hp i]
  rcases p with ⟨tag,a,c,pp⟩
  cases tag <;> rfl

theorem selected_run_constant (b : Fin K) (q : Run σ r κ l P b)
    (i j : Fin (predLength σ r κ l P b q+1)) :
    NormalStemRows.Selected σ r κ l P (indexAt σ r κ l P b q i) ↔
      NormalStemRows.Selected σ r κ l P (indexAt σ r κ l P b q j) := by
  rcases run_length_cases σ r κ l P b q with h1|hN
  · have he : i=j:=Fin.ext (by have hi:=i.isLt;have hj:=j.isLt;omega)
    subst j
    rfl
  · obtain ⟨p,hp⟩:=exists_run_payload σ r κ l P X b q hN
    exact (selected_indexAt_iff_tag σ r κ l P X b q hN p hp i).trans
      (selected_indexAt_iff_tag σ r κ l P X b q hN p hp j).symm
end Numeric

abbrev GoodIndex := {z : NormalStemRows.Index r //GoodDepth σ r κ l P z.1 z.2}
abbrev SelectedGoodIndex := {z : NormalStemRows.Index r //
  GoodDepth σ r κ l P z.1 z.2 ∧ NormalStemRows.Selected σ r κ l P z}
noncomputable instance goodIndexFintype : Fintype (GoodIndex σ r κ l P):=Fintype.ofFinite _
noncomputable instance selectedGoodIndexFintype : Fintype (SelectedGoodIndex σ r κ l P):=Fintype.ofFinite _
noncomputable def goodClasses : Finset (Quotient (generatedRowSetoid (stemFamily σ r) κ l P)):=
  Finset.univ.image (fun z : GoodIndex σ r κ l P=>
    NormalStemRows.rowClass σ r κ l P (NormalStemRows.physical σ r l z.val))

noncomputable def selectedGoodClassesEquiv
    (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m) :
    SelectedGoodIndex σ r κ l P≃{Q //Q∈goodClasses σ r κ l P}:=
  Equiv.ofBijective (fun z=>⟨NormalStemRows.rowClass σ r κ l P (NormalStemRows.physical σ r l z.val),
    Finset.mem_image.mpr ⟨⟨z.val,z.property.1⟩,Finset.mem_univ _,rfl⟩⟩) (by
    constructor
    · intro z w he
      let Z : NormalStemRows.SelectedRow σ r κ l P:=
        ⟨z.val,NormalStemRows.good_normal σ r κ l P z.val z.property.1,z.property.2⟩
      let W : NormalStemRows.SelectedRow σ r κ l P:=
        ⟨w.val,NormalStemRows.good_normal σ r κ l P w.val w.property.1,w.property.2⟩
      have hh : Z=W:=NormalStemRows.selected_class_injective σ r κ l P (congrArg Subtype.val he)
      have hv : z.val=w.val:=congrArg (fun q : NormalStemRows.SelectedRow σ r κ l P=>q.val) hh
      exact Subtype.ext hv
    · intro Q
      obtain ⟨z,_,hz⟩:=Finset.mem_image.mp Q.property
      rcases NormalStemRows.selected_pair_covers_good σ r κ l P X z.val z.property with hs|⟨w,hw,hs,he⟩
      · exact ⟨⟨z.val,z.property,hs⟩,Subtype.ext hz⟩
      · refine ⟨⟨w,hw,hs⟩,Subtype.ext ?_⟩
        have hk:=NormalStemRows.other_class σ r κ l P (NormalStemRows.physical σ r l z.val)
        rw [he] at hk
        exact hk.trans hz)

theorem selectedGoodIndex_card
    (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m) :
    Nat.card (SelectedGoodIndex σ r κ l P)=(goodClasses σ r κ l P).card :=
  (Nat.card_congr (selectedGoodClassesEquiv σ r κ l P X)).trans
    (by simp only [Nat.card_eq_fintype_card,Fintype.card_coe])
end EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRuns

end
