import graph.vertical.root.pair.generated.label_equiv
import graph.vertical.root.pair.rooted.receiver
import graph.finite.quotient.singleton_sector_counts
import graph.vertical.root.pair.selected.run_assignment
import graph.vertical.root.pair.maximal.normal_stem_runs
import graph.vertical.root.pair.trace.circle
import graph.vertical.root.pair.normal.free_row_backward
import graph.vertical.root.pair.backbone.slot_chart
import graph.vertical.root.pair.normal.boundary_partners

/-!
# Entry recovery

This module collects the following parts, each in its own section:

- `circle_cut`: Actual introduced rows incident to a nonnormal source circle cost at most six circle-continuation units. The original four-port stem chart supplies the two-row incidence bound, and actual Wick exclusi
- `normal_cut`: The actual introduced-source cut is bounded by the ORIGINAL sigma rows and genuine generated continuation costs. No source depth r enters the protected budget. Introduced source-row nonsingletonness f
- `run_partition`: Literal maximal normal components partition the good introduced rows. Their starts are either the true copy boundary or follow an actual cut. The selected-run length sum therefore counts each selected
- `entry_recovery`: Actual a normal source-circle entry is determined by the genuine mate on the preceding cut/root slot. Only actual SourceGeometry supplies circle-slot cardinality; no global P/Q commutation is assumed.
-/

/-! ## `circle_cut` -/

section

/-! Actual introduced rows incident to a nonnormal source circle cost at
most six circle-continuation units. The original four-port stem chart
supplies the two-row incidence bound, and actual Wick exclusion forbids a
singleton occupied source circle. No introduced depth is charged to the
original source budget. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.StemCircleCut
open InitialWrapHermite VerticalRepeatedRowSplit OriginalEstimatesProof
variable {K d m : ℕ}
variable (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
  (P : RawPairing (stemFamily σ r) κ l)
def portCircle (z : NormalStemRows.Index r) (u : Fin 4) : PhysicalCircle (stemFamily σ r) l:=
  sourcePhysicalCircle (stemFamily σ r) l ⟨z.1,backboneColumn (σ z.1) (r z.1) z.2 u⟩
noncomputable def supportSize (c : PhysicalCircle (stemFamily σ r) l) : ℕ:=
  (quotientPhysicalSupport (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P)
    (Quotient.mk _ c)).card
noncomputable def badDepths : Finset (NormalStemRows.Index r):=
  Finset.univ.filter (fun z=>∃u : Fin 4,supportSize σ r κ l P (portCircle σ r l z u)≠2)
noncomputable def badPort (z : NormalStemRows.Index r) (hz : z∈badDepths σ r κ l P) : Fin 4:=
  Classical.choose (Finset.mem_filter.mp hz).2

theorem badPort_spec (z : NormalStemRows.Index r) (hz : z∈badDepths σ r κ l P) :
    supportSize σ r κ l P (portCircle σ r l z (badPort σ r κ l P z hz))≠2 :=
  Classical.choose_spec (Finset.mem_filter.mp hz).2

private theorem address_eq (z w : NormalStemRows.Index r) (u v : Fin 4)
    (hc : portCircle σ r l z u=portCircle σ r l w v) (hb : u.val/2=v.val/2) : z=w := by
  rcases z with ⟨b,a⟩
  rcases w with ⟨c,a'⟩
  have hcir : (⟨b,(backboneColumn (σ b) (r b) a u).succ.succ⟩ : SourceCircles (stemFamily σ r))=
      ⟨c,(backboneColumn (σ c) (r c) a' v).succ.succ⟩:=Sum.inl.inj hc
  have hcopy:=congrArg Sigma.fst hcir
  change b=c at hcopy
  subst c
  have hval:=congrArg (fun x : SourceCircles (stemFamily σ r)=>x.2.val) hcir
  change 2*a.val+u.val+1+1=2*a'.val+v.val+1+1 at hval
  have hu:=u.isLt
  have hv:=v.isLt
  have ha : a=a':=Fin.ext (by omega)
  subst a'
  rfl

section Numeric
variable (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)

include X in
theorem portCircle_support_ge_two (z : NormalStemRows.Index r) (u : Fin 4) :
    2 ≤ supportSize σ r κ l P (portCircle σ r l z u) := by
  let R:=generatedCircleSetoid (stemFamily σ r) κ l nextIndex P
  let c:=portCircle σ r l z u
  have hp : 0<(quotientPhysicalSupport R (Quotient.mk R c)).card:=
    Finset.card_pos.mpr (quotientPhysicalSupport_nonempty R (Quotient.mk R c))
  by_contra hn
  have h1 : (quotientPhysicalSupport R (Quotient.mk R c)).card=1:=by
    change ¬2≤(quotientPhysicalSupport R (Quotient.mk R c)).card at hn
    omega
  let v:=backboneSourceSlot (σ z.1) (r z.1) z.2 u
  let slot:=sourceSlot (stemFamily σ r) κ l z.1
    (stemBackboneRow (σ z.1) (r z.1) z.2) v
  have hm : R.r (factorCircle (stemFamily σ r) l (P.val slot).1) c:=
    generatedCircleSetoid_mate (stemFamily σ r) κ l nextIndex P slot
  have he:= (quotientPhysicalSupport_card_one_iff R c).mp h1 _ hm
  exact source_slot_mate_circle_ne (stemFamily σ r) κ l X.sourceRows X.sourceCircles
    X.walkRows X.gramCircles X.outerLeft X.outerRight X.pairing z.1
      (stemBackboneRow (σ z.1) (r z.1) z.2) v he

noncomputable def badCode
    (Y : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)
    (z : {z : NormalStemRows.Index r //z∈badDepths σ r κ l P}) :
    {c : PhysicalCircle (stemFamily σ r) l //
      c∈QuotientNormalCut.largeRows (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P)}×Fin 2:=
  let u:=badPort σ r κ l P z.val z.property
  (⟨portCircle σ r l z.val u,by
    apply (QuotientNormalCut.mem_largeRows _ _).mpr
    have hmin : 2 ≤ supportSize σ r κ l P (portCircle σ r l z.val u):=
      portCircle_support_ge_two σ r κ l P Y z.val u
    have hbad : supportSize σ r κ l P (portCircle σ r l z.val u)≠2:=
      badPort_spec σ r κ l P z.val z.property
    have hthree : 3 ≤ supportSize σ r κ l P (portCircle σ r l z.val u):=by omega
    exact hthree⟩,⟨u.val/2,by have hu:=u.isLt;omega⟩)

include X in
theorem badCode_injective : Function.Injective (badCode σ r κ l P X) := by
  intro z w he
  apply Subtype.ext
  exact address_eq σ r l z.val w.val _ _
    (congrArg (fun q=>q.1.val) he) (congrArg (fun q=>q.2.val) he)

include X in
theorem badDepths_card_le_six_continuation :
    (badDepths σ r κ l P).card≤
      6*quotientContinuationCost (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P) := by
  have h:=Nat.card_le_card_of_injective (badCode σ r κ l P X)
    (badCode_injective σ r κ l P X)
  have hb : (badDepths σ r κ l P).card≤
      (QuotientNormalCut.largeRows (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P)).card*2:=by
    simpa only [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using h
  have hc:=Nat.mul_le_mul_right 2 (QuotientNormalCut.largeRows_card_le
    (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P))
  exact hb.trans (hc.trans_eq (by ring))
end Numeric
end EllipsoidFitting.Graph.VerticalRootPairGramWick.StemCircleCut

end

/-! ## `normal_cut` -/

section

/-! The actual introduced-source cut is bounded by the ORIGINAL sigma
rows and genuine generated continuation costs. No source depth r enters
the protected budget. Introduced source-row nonsingletonness follows
directly from its genuine external original mate, without a free-row flag. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRuns
open InitialWrapHermite VerticalRepeatedRowSplit OriginalEstimatesProof HorizontalSpaceSupport
variable {K d m : ℕ}

private theorem support_card {A : Type*} [Fintype A] (R : Setoid A) (a : A) :
    Nat.card {x : A //R.r x a}=(quotientPhysicalSupport R (Quotient.mk R a)).card := by
  let E : {x : A //R.r x a}≃{x : A //x∈quotientPhysicalSupport R (Quotient.mk R a)}:=
    Equiv.subtypeEquivRight (fun x=>by
      simp only [quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨Quotient.sound,Quotient.exact⟩)
  exact (Nat.card_congr E).trans (by simp only [Nat.card_eq_fintype_card,Fintype.card_coe])

variable (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
  (P : RawPairing (stemFamily σ r) κ l)

noncomputable def cutDepths : Finset (NormalStemRows.Index r):=
  Finset.univ.filter (fun z=>¬GoodDepth σ r κ l P z.1 z.2)
noncomputable def rowCutDepths : Finset (NormalStemRows.Index r):=
  Finset.univ.filter (fun z=>(quotientPhysicalSupport (generatedRowSetoid (stemFamily σ r) κ l P)
    (Quotient.mk _ (NormalStemRows.physical σ r l z))).card≠2)
noncomputable def protectedCutDepths : Finset (NormalStemRows.Index r):=
  Finset.univ.filter (fun z=>Quotient.mk (generatedRowSetoid (stemFamily σ r) κ l P)
    (NormalStemRows.physical σ r l z)∈protectedStemBaseGeneratedRows σ r κ l P ∧
    (quotientPhysicalSupport (generatedRowSetoid (stemFamily σ r) κ l P)
      (Quotient.mk _ (NormalStemRows.physical σ r l z))).card=2)

theorem good_iff_circle_cut (z : NormalStemRows.Index r) :
    GoodDepth σ r κ l P z.1 z.2 ↔
      Nat.card {x : PhysicalRow (stemFamily σ r) l //
        (generatedRowSetoid (stemFamily σ r) κ l P).r x (NormalStemRows.physical σ r l z)}=2 ∧
      Quotient.mk (generatedRowSetoid (stemFamily σ r) κ l P)
        (NormalStemRows.physical σ r l z)∉protectedStemBaseGeneratedRows σ r κ l P ∧
      z∉StemCircleCut.badDepths σ r κ l P := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    intro hb
    obtain ⟨u,hu⟩:=(Finset.mem_filter.mp hb).2
    apply hu
    have hn:=h.2.2 (backboneColumn (σ z.1) (r z.1) z.2 u) (by
      rw [backboneColumn_edge];norm_num)
    exact (support_card (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P)
      (StemCircleCut.portCircle σ r l z u)).symm.trans hn
  · rintro ⟨hr,hp,hc⟩
    refine ⟨hr,hp,?_⟩
    intro c he
    let v : SourceRowSlots (stemFamily σ r z.1) (stemBackboneRow (σ z.1) (r z.1) z.2):=
      ⟨c,⟨0,he⟩⟩
    obtain ⟨u,hu⟩:=backboneSourceSlot_covers (σ z.1) (r z.1) z.2 v
    have hcol : backboneColumn (σ z.1) (r z.1) z.2 u=c:=congrArg Sigma.fst hu
    have hn : StemCircleCut.supportSize σ r κ l P (StemCircleCut.portCircle σ r l z u)=2 := by
      by_contra h
      exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨u,h⟩⟩)
    rw [←hcol]
    exact (support_card (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P)
      (StemCircleCut.portCircle σ r l z u)).trans hn

theorem cutDepths_eq : cutDepths σ r κ l P=
    (rowCutDepths σ r κ l P ∪ protectedCutDepths σ r κ l P) ∪ StemCircleCut.badDepths σ r κ l P := by
  ext z
  simp only [cutDepths,rowCutDepths,protectedCutDepths,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_union,good_iff_circle_cut]
  rw [support_card]
  tauto

theorem protectedCutDepths_card_le :
    (protectedCutDepths σ r κ l P).card≤2*(K+∑b : Fin K,(σ b).squares) := by
  let R:=generatedRowSetoid (stemFamily σ r) κ l P
  let Q:=protectedStemBaseGeneratedRows σ r κ l P
  let B : Finset (PhysicalRow (stemFamily σ r) l):=Finset.univ.filter (fun x=>
    Quotient.mk R x∈Q ∧ (quotientPhysicalSupport R (Quotient.mk R x)).card=2)
  have hi : (protectedCutDepths σ r κ l P).card≤ B.card :=
    Finset.card_le_card_of_injOn (NormalStemRows.physical σ r l)
      (fun z hz=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩)
      (fun z _ w _ he=>NormalStemRows.physical_injective σ r l he)
  have hB:=QuotientNormalCut.normal_rows_in_classes_card_le R Q
  have hQ : Q.card≤ K+∑b : Fin K,(σ b).squares := by
    simpa only [Fintype.card_fin] using protectedStemBaseGeneratedRows_card_le σ r κ l P
  exact hi.trans (hB.trans (Nat.mul_le_mul_left 2 hQ))

theorem introduced_row_support_ge_two
    (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)
    (z : NormalStemRows.Index r) :
    2 ≤ (quotientPhysicalSupport (generatedRowSetoid (stemFamily σ r) κ l P)
      (Quotient.mk _ (NormalStemRows.physical σ r l z))).card := by
  let R:=generatedRowSetoid (stemFamily σ r) κ l P
  let a:=NormalStemRows.physical σ r l z
  have hp : 0<(quotientPhysicalSupport R (Quotient.mk R a)).card:=
    Finset.card_pos.mpr (quotientPhysicalSupport_nonempty R (Quotient.mk R a))
  by_contra hn
  change ¬ (2 ≤ (quotientPhysicalSupport R (Quotient.mk R a)).card) at hn
  have h1 : (quotientPhysicalSupport R (Quotient.mk R a)).card=1:=by omega
  let u:=backboneSourceSlot (σ z.1) (r z.1) z.2 0
  let slot:=sourceSlot (stemFamily σ r) κ l z.1
    (stemBackboneRow (σ z.1) (r z.1) z.2) u
  have hm : R.r (factorRow (stemFamily σ r) l (P.val slot).1) a:=
    generatedRowSetoid_mate (stemFamily σ r) κ l P slot
  have he:=(quotientPhysicalSupport_card_one_iff R a).mp h1 _ hm
  exact source_slot_mate_row_ne (stemFamily σ r) κ l X.sourceRows X.sourceCircles
    X.walkRows X.gramCircles X.outerLeft X.outerRight X.pairing z.1
      (stemBackboneRow (σ z.1) (r z.1) z.2) u he

theorem cutDepths_card_le_original_budget
    (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m) :
    (cutDepths σ r κ l P).card≤
      3*quotientContinuationCost (generatedRowSetoid (stemFamily σ r) κ l P)+
      2*(K+∑b : Fin K,(σ b).squares)+
      6*quotientContinuationCost (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P) := by
  let R:=generatedRowSetoid (stemFamily σ r) κ l P
  have hi : (rowCutDepths σ r κ l P).card≤(QuotientNormalCut.largeRows R).card := by
    apply Finset.card_le_card_of_injOn (NormalStemRows.physical σ r l)
    · intro z hz
      apply (QuotientNormalCut.mem_largeRows R _).mpr
      have hne:=(Finset.mem_filter.mp hz).2
      have hmin:=introduced_row_support_ge_two σ r κ l P X z
      change 2 ≤ (quotientPhysicalSupport R (Quotient.mk R (NormalStemRows.physical σ r l z))).card at hmin
      change (quotientPhysicalSupport R (Quotient.mk R (NormalStemRows.physical σ r l z))).card≠2 at hne
      omega
    · intro z _ w _ he
      exact NormalStemRows.physical_injective σ r l he
  have hR:=hi.trans (QuotientNormalCut.largeRows_card_le R)
  dsimp only [R] at hR
  have hP:=protectedCutDepths_card_le σ r κ l P
  have hC:=StemCircleCut.badDepths_card_le_six_continuation σ r κ l P X
  rw [cutDepths_eq]
  have h1:=Finset.card_union_le (rowCutDepths σ r κ l P) (protectedCutDepths σ r κ l P)
  have h2:=Finset.card_union_le (rowCutDepths σ r κ l P ∪ protectedCutDepths σ r κ l P)
    (StemCircleCut.badDepths σ r κ l P)
  omega
end EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRuns

end

/-! ## `run_partition` -/

section

/-! Literal maximal normal components partition the good introduced rows.
Their starts are either the true copy boundary or follow an actual cut.
The selected-run length sum therefore counts each selected generated row
class exactly once, independently of introduced depth. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRuns
open InitialWrapHermite VerticalRepeatedRowSplit OriginalEstimatesProof
variable {K d m : ℕ}
variable (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
  (P : RawPairing (stemFamily σ r) κ l)

 theorem depthAt_class (b : Fin K) (q : Run σ r κ l P b)
    (i : Fin (predLength σ r κ l P b q+1)) :
    Quotient.mk (stepSetoid σ r κ l P b) (depthAt σ r κ l P b q i)=q := by
  have h : (stepSetoid σ r κ l P b).r (root σ r κ l P b q)
      (depthAt σ r κ l P b q i):=((coordinates σ r κ l P b q).symm i).property
  exact (Quotient.sound h).symm.trans (Quotient.out_eq q)

 theorem offset_injective (b : Fin K) : Function.Injective (offset σ r κ l P b) := by
  intro q q' he
  have hd : depthAt σ r κ l P b q 0=depthAt σ r κ l P b q' 0 := by
    apply Subtype.ext
    apply Fin.ext
    rw [depthAt_position,depthAt_position]
    exact congrArg (fun a=>a+0) he
  exact (depthAt_class σ r κ l P b q 0).symm.trans
    ((congrArg (Quotient.mk (stepSetoid σ r κ l P b)) hd).trans
      (depthAt_class σ r κ l P b q' 0))

abbrev AllRuns := Σb : Fin K,Run σ r κ l P b
abbrev RunPosition := Σq : AllRuns σ r κ l P,Fin (predLength σ r κ l P q.1 q.2+1)
noncomputable instance allRunsFintype : Fintype (AllRuns σ r κ l P):=Fintype.ofFinite _
noncomputable instance runPositionFintype : Fintype (RunPosition σ r κ l P):=Fintype.ofFinite _

noncomputable def runPositionEquiv : RunPosition σ r κ l P≃GoodIndex σ r κ l P:=
  Equiv.ofBijective (fun z=>⟨⟨z.1.1,(depthAt σ r κ l P z.1.1 z.1.2 z.2).val⟩,
    (depthAt σ r κ l P z.1.1 z.1.2 z.2).property⟩) (by
    constructor
    · rintro ⟨⟨b,q⟩,i⟩ ⟨⟨c,q'⟩,j⟩ he
      have hb : b=c:=congrArg (fun z : GoodIndex σ r κ l P=>z.val.1) he
      subst c
      have hd : depthAt σ r κ l P b q i=depthAt σ r κ l P b q' j :=
        Subtype.ext (Fin.ext (congrArg (fun z : GoodIndex σ r κ l P=>z.val.2.val) he))
      have hq : q=q':=(depthAt_class σ r κ l P b q i).symm.trans
        ((congrArg (Quotient.mk (stepSetoid σ r κ l P b)) hd).trans
          (depthAt_class σ r κ l P b q' j))
      subst q'
      have hi : i=j := by
        apply (coordinates σ r κ l P b q).symm.injective
        exact Subtype.ext hd
      subst j
      rfl
    · intro z
      obtain ⟨q,i,hi⟩:=good_depth_covered σ r κ l P z.val.1 ⟨z.val.2,z.property⟩
      exact ⟨⟨⟨z.val.1,q⟩,i⟩,Subtype.ext (Sigma.ext rfl (heq_of_eq hi))⟩)

 theorem goodIndex_card_eq_sum_run_lengths :
    Nat.card (GoodIndex σ r κ l P)=∑q : AllRuns σ r κ l P,
      (predLength σ r κ l P q.1 q.2+1) := by
  rw [←Nat.card_congr (runPositionEquiv σ r κ l P)]
  change Nat.card (Σq : AllRuns σ r κ l P,Fin (predLength σ r κ l P q.1 q.2+1))=_
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]

abbrev SelectedRun := {q : AllRuns σ r κ l P //
  NormalStemRows.Selected σ r κ l P (indexAt σ r κ l P q.1 q.2 0)}
abbrev SelectedRunPosition := Σq : SelectedRun σ r κ l P,
  Fin (predLength σ r κ l P q.val.1 q.val.2+1)
noncomputable instance selectedRunFintype : Fintype (SelectedRun σ r κ l P):=Fintype.ofFinite _
noncomputable instance selectedRunPositionFintype : Fintype (SelectedRunPosition σ r κ l P):=Fintype.ofFinite _

noncomputable def selectedRunPositionEquiv
    (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m) :
    SelectedRunPosition σ r κ l P≃SelectedGoodIndex σ r κ l P:=
  Equiv.ofBijective (fun z=>⟨indexAt σ r κ l P z.1.val.1 z.1.val.2 z.2,
    (depthAt σ r κ l P z.1.val.1 z.1.val.2 z.2).property,
    (selected_run_constant σ r κ l P X z.1.val.1 z.1.val.2 0 z.2).mp z.1.property⟩) (by
    constructor
    · rintro ⟨⟨⟨b,q⟩,hq⟩,i⟩ ⟨⟨⟨c,q'⟩,hq'⟩,j⟩ he
      have hi : indexAt σ r κ l P b q i=indexAt σ r κ l P c q' j :=
        congrArg (fun z : SelectedGoodIndex σ r κ l P=>z.val) he
      have hfull : (runPositionEquiv σ r κ l P ⟨⟨b,q⟩,i⟩)=
          (runPositionEquiv σ r κ l P ⟨⟨c,q'⟩,j⟩):=by
        apply Subtype.ext
        exact hi
      have hh:=(runPositionEquiv σ r κ l P).injective hfull
      cases hh
      rfl
    · intro z
      let q:=(runPositionEquiv σ r κ l P).symm ⟨z.val,z.property.1⟩
      have hq : indexAt σ r κ l P q.1.1 q.1.2 q.2=z.val:=
        congrArg Subtype.val ((runPositionEquiv σ r κ l P).apply_symm_apply ⟨z.val,z.property.1⟩)
      have hs : NormalStemRows.Selected σ r κ l P (indexAt σ r κ l P q.1.1 q.1.2 q.2):=by
        rw [hq]
        exact z.property.2
      have hfirst:= (selected_run_constant σ r κ l P X q.1.1 q.1.2 0 q.2).mpr hs
      exact ⟨⟨⟨q.1,hfirst⟩,q.2⟩,Subtype.ext hq⟩)

 theorem selected_run_lengths_eq_class_card
    (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m) :
    (∑q : SelectedRun σ r κ l P,(predLength σ r κ l P q.val.1 q.val.2+1))=
      (goodClasses σ r κ l P).card := by
  have h:=Nat.card_congr (selectedRunPositionEquiv σ r κ l P X)
  change Nat.card (Σq : SelectedRun σ r κ l P,
    Fin (predLength σ r κ l P q.val.1 q.val.2+1))=Nat.card (SelectedGoodIndex σ r κ l P) at h
  rw [Nat.card_sigma] at h
  simp only [Nat.card_fin] at h
  exact h.trans (selectedGoodIndex_card σ r κ l P X)

 theorem selected_run_row_weight (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)
    (γ : ℝ) :
    (∏q : SelectedRun σ r κ l P,(γ/2)^(predLength σ r κ l P q.val.1 q.val.2+1))=
      (γ/2)^((goodClasses σ r κ l P).card) := by
  rw [Finset.prod_pow_eq_pow_sum,selected_run_lengths_eq_class_card σ r κ l P X]

noncomputable def runStartCode (q : AllRuns σ r κ l P) :
    Fin K⊕{z : NormalStemRows.Index r //z∈cutDepths σ r κ l P}:=
  if h : offset σ r κ l P q.1 q.2=0 then .inl q.1 else
    .inr ⟨⟨q.1,⟨offset σ r κ l P q.1 q.2-1,by
      have hb:=budget σ r κ l P q.1 q.2;omega⟩⟩,by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      exact predecessor_not_good σ r κ l P q.1 q.2 _ (by
        change (offset σ r κ l P q.1 q.2-1)+1=offset σ r κ l P q.1 q.2
        omega)⟩

private def startCopy : Fin K⊕{z : NormalStemRows.Index r //z∈cutDepths σ r κ l P}→ Fin K:=
  Sum.elim id (fun z=>z.val.1)
private def startOffset : Fin K⊕{z : NormalStemRows.Index r //z∈cutDepths σ r κ l P}→ℕ:=
  Sum.elim (fun _=>0) (fun z=>z.val.2.val+1)

private theorem runStartCode_copy (q : AllRuns σ r κ l P) :
    startCopy σ r κ l P (runStartCode σ r κ l P q)=q.1 := by
  dsimp only [runStartCode]
  split_ifs <;> rfl

private theorem runStartCode_offset (q : AllRuns σ r κ l P) :
    startOffset σ r κ l P (runStartCode σ r κ l P q)=offset σ r κ l P q.1 q.2 := by
  dsimp only [runStartCode]
  split_ifs with h
  · exact h.symm
  · change (offset σ r κ l P q.1 q.2-1)+1=offset σ r κ l P q.1 q.2
    omega

 theorem runStartCode_injective : Function.Injective (runStartCode σ r κ l P) := by
  rintro ⟨b,q⟩ ⟨c,q'⟩ he
  have hbc:=congrArg (startCopy σ r κ l P) he
  rw [runStartCode_copy,runStartCode_copy] at hbc
  change b=c at hbc
  subst c
  have hv:=congrArg (startOffset σ r κ l P) he
  rw [runStartCode_offset,runStartCode_offset] at hv
  change offset σ r κ l P b q=offset σ r κ l P b q' at hv
  have hq : q=q':=offset_injective σ r κ l P b hv
  subst q'
  rfl

 theorem allRuns_card_le_cut_add_copies :
    Nat.card (AllRuns σ r κ l P)≤ K+(cutDepths σ r κ l P).card := by
  have h:=Nat.card_le_card_of_injective (runStartCode σ r κ l P)
    (runStartCode_injective σ r κ l P)
  rw [Nat.card_sum,Nat.card_fin] at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

 theorem allRuns_card_le_original_budget
    (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m) :
    Nat.card (AllRuns σ r κ l P)≤ K+
      (3*quotientContinuationCost (generatedRowSetoid (stemFamily σ r) κ l P)+
      2*(K+∑b : Fin K,(σ b).squares)+
      6*quotientContinuationCost (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P)) :=
  (allRuns_card_le_cut_add_copies σ r κ l P).trans
    (Nat.add_le_add_left (cutDepths_card_le_original_budget σ r κ l P X) K)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRuns

end

/-! ## `entry_recovery` -/

section

/-! Actual a normal source-circle entry is determined by
the genuine mate on the preceding cut/root slot. Only actual SourceGeometry
supplies circle-slot cardinality; no global P/Q commutation is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.StemEntry
open InitialWrapHermite VerticalRepeatedRowSplit OriginalEstimatesProof
variable {K d m : ℕ}

theorem source_mate_complement
    (τ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ κ l)
    (X : SameRawNumericLabels τ κ l nextIndex P d m)
    (b : Fin K) (q : Fin (τ b).squares) (u : SourceRowSlots (τ b) q)
    (y : GlobalSlots (productDegree τ κ l))
    (hy : factorCircle τ l y.1=sourcePhysicalCircle τ l ⟨b,u.1⟩)
    (hne : y≠sourceSlot τ κ l b q u)
    (hN : Nat.card {c : PhysicalCircle τ l //
      (generatedCircleSetoid τ κ l nextIndex P).r c (sourcePhysicalCircle τ l ⟨b,u.1⟩)}=2) :
    P.val (sourceSlot τ κ l b q u)=RootPairTrace.circleMate τ κ l (P.val y) := by
  let z:=sourceSlot τ κ l b q u
  let c:=sourcePhysicalCircle τ l ⟨b,u.1⟩
  let R:=generatedCircleSetoid τ κ l nextIndex P
  have hz : factorCircle τ l z.1=c:=rfl
  have hactive : ¬sourceCircleGhost (τ b) (κ b) u.1.succ.succ := by
    intro hg
    exact sourceCircleGhost_has_no_original_slot τ κ l b u.1.succ.succ hg z hz
  have hslot : Nat.card (CircleSlotFiber τ κ l c)=2:=
    SourceGeometry.sourceCircleSlots_card_two τ κ l G b u.1.succ.succ hactive
  have hkey : Nat.card {a : PhysicalCircle τ l //Quotient.mk R a=Quotient.mk R c}=2 :=
    (Nat.card_congr (Equiv.subtypeEquivRight (fun a : PhysicalCircle τ l=>
      (show Quotient.mk R a=Quotient.mk R c ↔ R.r a c from
        ⟨Quotient.exact,Quotient.sound⟩)))).trans hN
  have hs:=normalFiberPartner_spec (Quotient.mk R) c hkey
  have hzne : factorCircle τ l (P.val z).1≠c :=
    source_slot_mate_circle_ne τ κ l X.sourceRows X.sourceCircles X.walkRows X.gramCircles
      X.outerLeft X.outerRight X.pairing b q u
  have hzother : factorCircle τ l (P.val z).1=normalFiberPartner (Quotient.mk R) c := by
    rcases hs.2.2 _ (Quotient.sound (generatedCircleSetoid_mate τ κ l nextIndex P z)) with he|he
    · exact False.elim (hzne he)
    · exact he
  have hyrel : R.r (factorCircle τ l (P.val y).1) c := by
    have hm:=generatedCircleSetoid_mate τ κ l nextIndex P y
    rw [hy] at hm
    exact hm
  have hyother : factorCircle τ l (P.val y).1=normalFiberPartner (Quotient.mk R) c := by
    rcases hs.2.2 _ (Quotient.sound hyrel) with he|he
    · have hc:=two_slot_circle_internal_mate_closed τ κ l P c hslot y hy he
      exact False.elim (hzne (hc z hz))
    · exact he
  have htrace : RootPairTrace.tracedSlotCircle τ κ l (P.val z)=
      RootPairTrace.tracedSlotCircle τ κ l (P.val y) :=
    congrArg (RootPairTrace.tracedPhysicalCircle τ l) (hzother.trans hyother.symm)
  rcases (RootPairTrace.circleMate_spec τ κ l G (P.val y)).2.2 _ htrace with he|he
  · exact False.elim (hne (P.val.injective he).symm)
  · exact he

def backboneSlot (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
    (b : Fin K) (a : Fin (r b+1)) (u : Fin 4) : GlobalSlots (productDegree (stemFamily σ r) κ l):=
  sourceSlot (stemFamily σ r) κ l b (stemBackboneRow (σ b) (r b) a)
    (backboneSourceSlot (σ b) (r b) a u)

def predecessorSlot (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
    (b : Fin K) (a : Fin (r b+1)) : GlobalSlots (productDegree (stemFamily σ r) κ l):=
  if ha : a.val=0 then NormalMarkedGram.boundaryRootSlot (stemFamily σ r) κ l b 0 else
    backboneSlot σ r κ l b ⟨a.val-1,by have h:=a.isLt;omega⟩ 2

theorem predecessorSlot_circle (σ : Fin K→ FramedShape) (r : Fin K→ℕ)
    (κ : Fin K→ Fin 3) (l : Fin K→ℕ) (b : Fin K) (a : Fin (r b+1)) :
    factorCircle (stemFamily σ r) l (predecessorSlot σ r κ l b a).1=
      sourcePhysicalCircle (stemFamily σ r) l ⟨b,backboneColumn (σ b) (r b) a 0⟩ := by
  unfold predecessorSlot
  split_ifs with ha
  · rw [NormalMarkedGram.boundaryRootSlot_circle]
    change sourcePhysicalCircle (stemFamily σ r) l
      ⟨b,NormalMarkedGram.boundaryColumn (stemFamily σ r b) 0⟩=_
    apply congrArg (fun c : Fin ((stemFamily σ r b).interior+2)=>
      sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)
    apply Fin.ext
    change 0=2*a.val+0
    omega
  · change sourcePhysicalCircle (stemFamily σ r) l
      ⟨b,backboneColumn (σ b) (r b) ⟨a.val-1,by have h:=a.isLt;omega⟩ 2⟩=_
    apply congrArg (fun c : Fin ((stemFamily σ r b).interior+2)=>
      sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)
    apply Fin.ext
    change 2*(a.val-1)+2=2*a.val+0
    omega

theorem predecessorSlot_ne (σ : Fin K→ FramedShape) (r : Fin K→ℕ)
    (κ : Fin K→ Fin 3) (l : Fin K→ℕ) (b : Fin K) (a : Fin (r b+1)) :
    predecessorSlot σ r κ l b a≠backboneSlot σ r κ l b a 0 := by
  intro he
  unfold predecessorSlot at he
  split_ifs at he with ha
  · have hr:=congrArg (fun z=>factorRow (stemFamily σ r) l z.1) he
    rw [NormalMarkedGram.boundaryRootSlot_row] at hr
    change (Sum.inr _ : PhysicalRow (stemFamily σ r) l)=.inl _ at hr
    cases hr
  · have hr:=congrArg (fun z=>factorRow (stemFamily σ r) l z.1) he
    have hh:=congrArg (fun x : SourceRows (stemFamily σ r)=>x.2.val) (Sum.inl.inj hr)
    change a.val-1=a.val at hh
    omega

theorem entering_mate_recovered (σ : Fin K→ FramedShape) (r : Fin K→ℕ)
    (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
    (hσ : ∀b,HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (P : RawPairing (stemFamily σ r) κ l)
    (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)
    (b : Fin K) (a : Fin (r b+1))
    (hN : Nat.card {c : PhysicalCircle (stemFamily σ r) l //
      (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P).r c
        (sourcePhysicalCircle (stemFamily σ r) l ⟨b,backboneColumn (σ b) (r b) a 0⟩)}=2) :
    P.val (backboneSlot σ r κ l b a 0)=RootPairTrace.circleMate (stemFamily σ r) κ l
      (P.val (predecessorSlot σ r κ l b a)) :=
  source_mate_complement (stemFamily σ r) κ l (stemFamilySourceGeometry σ r hσ) P X b
    (stemBackboneRow (σ b) (r b) a) (backboneSourceSlot (σ b) (r b) a 0)
    (predecessorSlot σ r κ l b a) (predecessorSlot_circle σ r κ l b a)
    (predecessorSlot_ne σ r κ l b a) hN
end EllipsoidFitting.Graph.VerticalRootPairGramWick.StemEntry

end
