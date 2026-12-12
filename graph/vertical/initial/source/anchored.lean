import graph.vertical.initial.source.component_count

/-!
# Anchored

This module collects the following parts, each in its own section:

- `anchored_decoder`: A boundary-seeded source decoder with no extra target address
- `anchored_count`: Actual component-data fibers at a supplied boundary mate
-/

/-! ## `anchored_decoder` -/

section

/-! # A boundary-seeded source decoder with no extra target address

An arbitrary physically supplied source slot is the entering slot at the
root of the exploration. Its actual mate may therefore come directly from
the root/role skeleton. Only six-valued row symbols are recorded here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport BipartiteShape

private theorem source_square_reach_symm (σ : FramedShape)
    (D : Finset σ.toShape.Vertex) (C : PhysicalCut.Component σ.toShape D)
    {a b : PhysicalCut.Square σ.toShape D C}
    (h : Relation.ReflTransGen (PhysicalCut.squareStep σ.toShape D C) a b) :
    Relation.ReflTransGen (PhysicalCut.squareStep σ.toShape D C) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨hne,c,hac,hbc⟩ := hstep
    exact (Relation.ReflTransGen.single ⟨Ne.symm hne,c,hbc,hac⟩).trans ih

theorem sourceAnchorGeometry (σ : FramedShape) (D : Finset σ.toShape.Vertex)
    (C : PhysicalCut.Component σ.toShape D)
    (root : PhysicalCut.Square σ.toShape D C) (rootEnter : VerticalRootPairGramWick.SourceRowSlots σ root.val) :
    ∃ (enter : ∀ a : PhysicalCut.Square σ.toShape D C,VerticalRootPairGramWick.SourceRowSlots σ a.val)
      (rank : PhysicalCut.Square σ.toShape D C → ℕ),
      enter root=rootEnter ∧
      ∀ a, a≠root → ∃ prev,rank prev< rank a ∧
        ∃ c : PhysicalCut.Circle σ.toShape D C,
          σ.toShape.index prev.val c.val≠0 ∧ (enter a).1=c.val := by
  let hC : PhysicalCut.HasSquare σ.toShape D C := ⟨root⟩
  have hback : Relation.ReflTransGen (PhysicalCut.squareStep σ.toShape D C)
      root (PhysicalCut.rootSquare σ.toShape D C hC) :=
    source_square_reach_symm σ D C (PhysicalCut.square_connected σ.toShape D C hC root)
  have hconnected (a : PhysicalCut.Square σ.toShape D C) :
      Relation.ReflTransGen (PhysicalCut.squareStep σ.toShape D C) root a :=
    hback.trans (PhysicalCut.square_connected σ.toShape D C hC a)
  obtain ⟨rank,_,hprev⟩ := TraceTransport.exists_source_rank
    (PhysicalCut.squareStep σ.toShape D C) root hconnected
  have hex (a : PhysicalCut.Square σ.toShape D C) (ha : a≠root) :
      ∃ prev,rank prev< rank a ∧
        ∃ c : PhysicalCut.Circle σ.toShape D C,
          σ.toShape.index prev.val c.val≠0 ∧ σ.toShape.index a.val c.val≠0 := by
    obtain ⟨prev,hr,_,c,hpc,hac⟩ := hprev a ha
    exact ⟨prev,hr,c,hpc,hac⟩
  let parent (a : PhysicalCut.Square σ.toShape D C) (ha : a≠root) := (hex a ha).choose
  let circle (a : PhysicalCut.Square σ.toShape D C) (ha : a≠root) :=
    (hex a ha).choose_spec.2.choose
  let enter (a : PhysicalCut.Square σ.toShape D C) : VerticalRootPairGramWick.SourceRowSlots σ a.val :=
    if ha : a=root then ha.symm ▸ rootEnter
    else ⟨(circle a ha).val,⟨0,Nat.pos_of_ne_zero (hex a ha).choose_spec.2.choose_spec.2⟩⟩
  refine ⟨enter,rank,?_,?_⟩
  · simp only [enter,dite_eq_left rfl]
  · intro a ha
    refine ⟨parent a ha,(hex a ha).choose_spec.1,circle a ha,
      (hex a ha).choose_spec.2.choose_spec.1,?_⟩
    dsimp only [enter]
    rw [dite_eq_right ha]

noncomputable def sourceAnchorEnter (σ : FramedShape) (D : Finset σ.toShape.Vertex)
    (C : PhysicalCut.Component σ.toShape D)
    (root : PhysicalCut.Square σ.toShape D C) (rootEnter : VerticalRootPairGramWick.SourceRowSlots σ root.val) :
    ∀ a : PhysicalCut.Square σ.toShape D C,VerticalRootPairGramWick.SourceRowSlots σ a.val :=
  (sourceAnchorGeometry σ D C root rootEnter).choose

noncomputable def sourceAnchorRank (σ : FramedShape) (D : Finset σ.toShape.Vertex)
    (C : PhysicalCut.Component σ.toShape D)
    (root : PhysicalCut.Square σ.toShape D C) (rootEnter : VerticalRootPairGramWick.SourceRowSlots σ root.val) :
    PhysicalCut.Square σ.toShape D C → ℕ :=
  (sourceAnchorGeometry σ D C root rootEnter).choose_spec.choose

@[simp] theorem sourceAnchorEnter_root (σ : FramedShape) (D : Finset σ.toShape.Vertex)
    (C : PhysicalCut.Component σ.toShape D)
    (root : PhysicalCut.Square σ.toShape D C) (rootEnter : VerticalRootPairGramWick.SourceRowSlots σ root.val) :
    sourceAnchorEnter σ D C root rootEnter root=rootEnter :=
  (sourceAnchorGeometry σ D C root rootEnter).choose_spec.choose_spec.1

theorem sourceAnchorPredecessor (σ : FramedShape) (D : Finset σ.toShape.Vertex)
    (C : PhysicalCut.Component σ.toShape D)
    (root : PhysicalCut.Square σ.toShape D C) (rootEnter : VerticalRootPairGramWick.SourceRowSlots σ root.val) :
    ∀ a,a≠root → ∃ prev,
      sourceAnchorRank σ D C root rootEnter prev< sourceAnchorRank σ D C root rootEnter a ∧
        ∃ c : PhysicalCut.Circle σ.toShape D C,
          σ.toShape.index prev.val c.val≠0 ∧
            (sourceAnchorEnter σ D C root rootEnter a).1=c.val :=
  (sourceAnchorGeometry σ D C root rootEnter).choose_spec.choose_spec.2

noncomputable def sourceAnchoredComponentCode {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (i : Fin K)
    (D : Finset (τ i).toShape.Vertex) (C : PhysicalCut.Component (τ i).toShape D)
    (root : PhysicalCut.Square (τ i).toShape D C)
    (rootEnter : VerticalRootPairGramWick.SourceRowSlots (τ i) root.val)
    (partner : PhysicalCut.Square (τ i).toShape D C → OldRow τ)
    (hp : ∀ a,TwoOldRowClass p ⟨i,a.val⟩ (partner a)) :
    PhysicalCut.Square (τ i).toShape D C → Fin 6 :=
  fun a => sourceRowMateCode p k W hshape ⟨i,a.val⟩ (partner a) (hp a)
    (sourceAnchorEnter (τ i) D C root rootEnter a)

/-- An already known actual boundary-slot mate seeds the entire pruned
source component. No independent seed address occurs in this code. -/
theorem sourceAnchoredComponentCode_determines_mates {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (V : Pairing q k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (i : Fin K)
    (D : Finset (τ i).toShape.Vertex) (C : PhysicalCut.Component (τ i).toShape D)
    (root : PhysicalCut.Square (τ i).toShape D C)
    (rootEnter : VerticalRootPairGramWick.SourceRowSlots (τ i) root.val)
    (partnerP partnerQ : PhysicalCut.Square (τ i).toShape D C → OldRow τ)
    (hp : ∀ a,TwoOldRowClass p ⟨i,a.val⟩ (partnerP a))
    (hq : ∀ a,TwoOldRowClass q ⟨i,a.val⟩ (partnerQ a))
    (hnp : ∀ c : PhysicalCut.Circle (τ i).toShape D C,SourceCircleNormal p ⟨i,c.val⟩)
    (hnq : ∀ c : PhysicalCut.Circle (τ i).toShape D C,SourceCircleNormal q ⟨i,c.val⟩)
    (hseed : W.val.val (sourceRowSlot τ k i root.val rootEnter)=
      V.val.val (sourceRowSlot τ k i root.val rootEnter))
    (hcode : sourceAnchoredComponentCode p k W hshape i D C root rootEnter partnerP hp=
      sourceAnchoredComponentCode q k V hshape i D C root rootEnter partnerQ hq) :
    ∀ (a : PhysicalCut.Square (τ i).toShape D C) (x : VerticalRootPairGramWick.SourceRowSlots (τ i) a.val),
      W.val.val (sourceRowSlot τ k i a.val x)=V.val.val (sourceRowSlot τ k i a.val x) := by
  let enter := sourceAnchorEnter (τ i) D C root rootEnter
  let rank := sourceAnchorRank (τ i) D C root rootEnter
  have hsymbols (a : PhysicalCut.Square (τ i).toShape D C) :
      sourceRowMateCode p k W hshape ⟨i,a.val⟩ (partnerP a) (hp a) (enter a)=
      sourceRowMateCode q k V hshape ⟨i,a.val⟩ (partnerQ a) (hq a) (enter a) :=
    congrFun hcode a
  have hpred := sourceAnchorPredecessor (τ i) D C root rootEnter
  intro a
  induction hn : rank a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    apply sourceRowMateCode_determines_mates_without_partner_address p q k W V hshape
      ⟨i,a.val⟩ (partnerP a) (partnerQ a) (hp a) (hq a) (enter a) ?_ (hsymbols a)
    by_cases haroot : a=root
    · subst a
      have he : enter root=rootEnter := sourceAnchorEnter_root (τ i) D C root rootEnter
      exact (congrArg (fun x => W.val.val (sourceRowSlot τ k i root.val x)) he).trans
        (hseed.trans (congrArg (fun x => V.val.val (sourceRowSlot τ k i root.val x)) he).symm)
    · obtain ⟨prev,hprev,c,hpc,hec⟩ := hpred a haroot
      change (enter a).1=c.val at hec
      have hprev' : rank prev< n := by change rank prev< rank a at hprev;omega
      have hprevious := ih (rank prev) hprev' prev rfl
      let sp : VerticalRootPairGramWick.SourceRowSlots (τ i) prev.val := ⟨c.val,⟨0,Nat.pos_of_ne_zero hpc⟩⟩
      let target := partnerP prev
      let t := sourceRowMateEquiv p k W ⟨i,prev.val⟩ target (hp prev) sp
      have hW : W.val.val (sourceRowSlot τ k i prev.val sp)=
          sourceRowSlot τ k target.1 target.2 t :=
        sourceRowMateEquiv_mate p k W ⟨i,prev.val⟩ target (hp prev) sp
      have hV : V.val.val (sourceRowSlot τ k i prev.val sp)=
          sourceRowSlot τ k target.1 target.2 t := (hprevious sp).symm.trans hW
      have hrows : prev.val≠a.val := by
        intro heq
        have hsub : prev=a := Subtype.ext heq
        subst prev
        omega
      exact source_circle_forces_next_entering_mate_of_normal p q k W V hshape
        i target.1 prev.val a.val hrows target.2 sp (enter a) t
        (by change c.val=(enter a).1;exact hec.symm) (hec.symm ▸ hnp c) (hec.symm ▸ hnq c)
        (partnerP a) (partnerQ a) (hp a) (hq a) hW hV

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `anchored_count` -/

section

/-! # Actual component-data fibers at a supplied boundary mate

The seed is fixed by the enclosing root/role record. The remaining literal
source-mate data have at most six choices per retained row, jointly over
all actual rooted patterns and all actual Wick completions.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

abbrev SeededActualSourceComponentMateData {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (i : Fin K) (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D)
    (root : PhysicalCut.Square (τ i).toShape D C)
    (rootEnter : VerticalRootPairGramWick.SourceRowSlots (τ i) root.val) (target : GlobalSlots (copyDegree τ k)) :=
  {F : ActualSourceComponentMateData τ k i D C // F.val root rootEnter=target}

noncomputable def encodeSeededActualSourceComponentMateData {K : ℕ}
    {τ : Fin K → FramedShape} (k : Fin K → Fin 5)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (i : Fin K)
    (D : Finset (τ i).toShape.Vertex) (C : PhysicalCut.Component (τ i).toShape D)
    (root : PhysicalCut.Square (τ i).toShape D C)
    (rootEnter : VerticalRootPairGramWick.SourceRowSlots (τ i) root.val) (target : GlobalSlots (copyDegree τ k))
    (F : SeededActualSourceComponentMateData τ k i D C root rootEnter target) :
    PhysicalCut.Square (τ i).toShape D C → Fin 6 :=
  let R := actualSourceComponentRealization F.val
  sourceAnchoredComponentCode R.pattern k R.wick hshape i D C root rootEnter R.partner R.rows

theorem encodeSeededActualSourceComponentMateData_injective {K : ℕ}
    {τ : Fin K → FramedShape} (k : Fin K → Fin 5)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (i : Fin K)
    (D : Finset (τ i).toShape.Vertex) (C : PhysicalCut.Component (τ i).toShape D)
    (root : PhysicalCut.Square (τ i).toShape D C)
    (rootEnter : VerticalRootPairGramWick.SourceRowSlots (τ i) root.val) (target : GlobalSlots (copyDegree τ k)) :
    Function.Injective (encodeSeededActualSourceComponentMateData k hshape i D C root rootEnter target) := by
  intro F G hcode
  let R := actualSourceComponentRealization F.val
  let S := actualSourceComponentRealization G.val
  have hR : R.mates=F.val.val := actualSourceComponentRealization_mates F.val
  have hS : S.mates=G.val.val := actualSourceComponentRealization_mates G.val
  have hRT : R.mates root rootEnter=target :=
    (congrFun (congrFun hR root) rootEnter).trans F.property
  have hST : S.mates root rootEnter=target :=
    (congrFun (congrFun hS root) rootEnter).trans G.property
  have hmates := sourceAnchoredComponentCode_determines_mates R.pattern S.pattern k R.wick S.wick
    hshape i D C root rootEnter R.partner S.partner R.rows S.rows R.circles S.circles
    (hRT.trans hST.symm) hcode
  apply Subtype.ext
  apply Subtype.ext
  rw [←hR,←hS]
  funext a x
  exact hmates a x

/-- Once an actual boundary mate has been provided, no global-address
factor remains in the pruned component's source-data count. -/
theorem seededActualSourceComponentMateData_card_le {K : ℕ}
    {τ : Fin K → FramedShape} (k : Fin K → Fin 5)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (i : Fin K)
    (D : Finset (τ i).toShape.Vertex) (C : PhysicalCut.Component (τ i).toShape D)
    (root : PhysicalCut.Square (τ i).toShape D C)
    (rootEnter : VerticalRootPairGramWick.SourceRowSlots (τ i) root.val) (target : GlobalSlots (copyDegree τ k)) :
    Nat.card (SeededActualSourceComponentMateData τ k i D C root rootEnter target)≤
      6^Nat.card (PhysicalCut.Square (τ i).toShape D C) := by
  apply (Nat.card_le_card_of_injective _
    (encodeSeededActualSourceComponentMateData_injective k hshape i D C root rootEnter target)).trans_eq
  rw [Nat.card_fun,Nat.card_fin]

end EllipsoidFitting.Graph.InitialRootedWick

end
