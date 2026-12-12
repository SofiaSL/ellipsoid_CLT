import graph.vertical.initial.rooted.mate_directions
import graph.vertical.initial.local.separator_geometry
import graph.physical.wick_transport
import graph.cut.partition
import graph.vertical.initial.rooted.weight_bound
import graph.component.transport_code
import graph.vertical.initial.rooted.positive_deficit

/-!
# Row pruning

This module collects the following parts, each in its own section:

- `circle_hits`: Only one source circle is hit when the circle loss is one
- `component_anchors`: Every pruned horizontal source component has a literal anchor
- `row_transport`: Actual old-source row transports and six-symbol reconstruction
- `row_pruning`: Pruning actual source rows outside the rooted skeleton
-/

/-! ## `circle_hits` -/

section

/-! # Only one source circle is hit when the circle loss is one -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick

/-- A physical old source circle meets one of the two actual outer ports. -/
def SourceCircleHitsOuter {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (e : Fin ((τ b).interior+2)) : Prop :=
  ∃ u : Fin 2,p.circle.r (sourceCircle τ b e) (outerCircle τ b u)

theorem outer_indicator_eq_one_of_source_hit {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (e : Fin ((τ b).interior+2)) (u : Fin 2)
    (h : p.circle.r (sourceCircle τ b e) (outerCircle τ b u)) :
    outerSourceIndicator p b u=1 := by
  have hm := (outer_mem_sourceCirclesAt_iff p b u).mpr ⟨e,h⟩
  simp only [outerSourceIndicator,ite_eq_left hm]

theorem circleLoss_one_source_hit_unique {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (hL : circleLoss p b=1)
    (e f : Fin ((τ b).interior+2))
    (he : SourceCircleHitsOuter p b e) (hf : SourceCircleHitsOuter p b f) : e=f := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨v,hv⟩ := hf
  by_cases huv : u=v
  · subst v
    exact p.source_circle_injective b e f (p.circle.trans hu (p.circle.symm hv))
  · have hiu := outer_indicator_eq_one_of_source_hit p b e u hu
    have hiv := outer_indicator_eq_one_of_source_hit p b f v hv
    have hsum := circleLoss_eq_indicators p b
    fin_cases u <;> fin_cases v <;> simp_all

theorem two_sources_one_avoids_outer_of_loss_one {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (hL : circleLoss p b=1)
    (e f : Fin ((τ b).interior+2)) (hne : e ≠ f) :
    ¬SourceCircleHitsOuter p b e ∨ ¬SourceCircleHitsOuter p b f := by
  by_cases he : SourceCircleHitsOuter p b e
  · exact Or.inr (fun hf => hne (circleLoss_one_source_hit_unique p b hL e f he hf))
  · exact Or.inl he

theorem source_avoids_outer_iff {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (e : Fin ((τ b).interior+2)) :
    ¬SourceCircleHitsOuter p b e ↔
      ∀ u : Fin 2,¬p.circle.r (sourceCircle τ b e) (outerCircle τ b u) := by
  simp only [SourceCircleHitsOuter,not_exists]

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `component_anchors` -/

section

/-! # Every pruned horizontal source component has a literal anchor

A genuine horizontal source is connected before pruning. Its physical
retained components therefore start at the exposed source-left port, or
at an actual incidence to a removed source vertex. No independent
component-cover hypothesis or target seed is introduced.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open BipartiteShape HorizontalSpaceSupport CactusSeparatorProof

theorem horizontal_source_boundary_connected {σ : FramedShape}
    (hσ : ProperHorizontalShape σ) : σ.toShape.BoundaryConnected := by
  obtain ⟨j,hj,ts,hp,rfl⟩ := hσ
  apply FramedShape.chain_boundaryConnected
  · intro h
    have hh := congrArg List.length h
    simp only [List.length_ofFn,List.length_nil] at hh
    omega
  · intro ν hν
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hν
    exact Cactus.encode_boundaryConnected (ts b)

/-- Collapse only the new wrap root and its outer ports to source-left.
The original old source vertices retain their exact physical indices. -/
def sourceUnwrapVertex (σ : FramedShape) :
    σ.wrap.toShape.Vertex → σ.toShape.Vertex :=
  Sum.elim
    (Fin.cases (Sum.inr σ.toShape.left) (fun q => Sum.inl q))
    (Fin.cases (Sum.inr σ.toShape.left)
      (Fin.cases (Sum.inr σ.toShape.left) (fun e => Sum.inr e)))

@[simp] theorem sourceUnwrapVertex_old (σ : FramedShape) (x : σ.toShape.Vertex) :
    sourceUnwrapVertex σ (σ.wrapEmbedding.vertexEmbedding x)=x := by
  cases x <;> rfl

private theorem sourceUnwrap_row_circle_reach (σ : FramedShape)
    (hb : σ.toShape.BoundaryConnected)
    (a : Fin σ.wrap.squares) (c : Fin σ.wrap.toShape.circles)
    (h : σ.wrap.toShape.index a c≠0) :
    Relation.ReflTransGen σ.toShape.Adjacent
      (sourceUnwrapVertex σ (Sum.inl a)) (sourceUnwrapVertex σ (Sum.inr c)) := by
  revert h
  refine Fin.cases ?_ (fun q => ?_) a
  · refine Fin.cases ?_ (Fin.cases ?_ (fun e => ?_)) c
    · intro _
      exact .refl
    · intro _
      exact .refl
    · intro h
      have he : e.val<2 := by
        by_contra hn
        have hh : ¬e.val+2<4 := by omega
        change σ.wrap.edge 0 (e.val+2)≠0 at h
        simp only [FramedShape.wrap,ite_true,ite_eq_right hh] at h
        exact h rfl
      have he' : e=σ.toShape.left ∨ e=σ.toShape.right := by
        have hh : e.val=0 ∨ e.val=1 := by omega
        exact hh.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
      rcases he' with he' | he'
      · subst e
        exact .refl
      · subst e
        exact hb
  · refine Fin.cases ?_ (Fin.cases ?_ (fun e => ?_)) c
    · intro h
      change σ.wrap.edge (q.val+1) 0≠0 at h
      simp [FramedShape.wrap] at h
    · intro h
      change σ.wrap.edge (q.val+1) 1≠0 at h
      simp [FramedShape.wrap] at h
    · intro h
      apply Relation.ReflTransGen.single
      change σ.toShape.index q e≠0
      have he := σ.wrapEmbedding.edge q e
      change σ.wrap.edge (q.val+1) (e.val+2)=σ.toShape.index q e at he
      change σ.wrap.edge (q.val+1) (e.val+2)≠0 at h
      rw [←he]
      exact h

private theorem source_reach_symm {σ : FramedShape} {x y : σ.toShape.Vertex}
    (h : Relation.ReflTransGen σ.toShape.Adjacent x y) :
    Relation.ReflTransGen σ.toShape.Adjacent y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

theorem sourceUnwrapVertex_step_reach (σ : FramedShape)
    (hb : σ.toShape.BoundaryConnected) {x y : σ.wrap.toShape.Vertex}
    (h : σ.wrap.toShape.Adjacent x y) :
    Relation.ReflTransGen σ.toShape.Adjacent
      (sourceUnwrapVertex σ x) (sourceUnwrapVertex σ y) := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact h.elim
    | inr c => exact sourceUnwrap_row_circle_reach σ hb a c h
  | inr c =>
    cases y with
    | inr e => exact h.elim
    | inl a => exact source_reach_symm (sourceUnwrap_row_circle_reach σ hb a c h)

theorem sourceUnwrapVertex_reach (σ : FramedShape)
    (hb : σ.toShape.BoundaryConnected) {x y : σ.wrap.toShape.Vertex}
    (h : Relation.ReflTransGen σ.wrap.toShape.Adjacent x y) :
    Relation.ReflTransGen σ.toShape.Adjacent
      (sourceUnwrapVertex σ x) (sourceUnwrapVertex σ y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (sourceUnwrapVertex_step_reach σ hb hstep)

/-- Connectivity follows from the actual proper-child grammar; it is not
an extra hypothesis on the pruned component code. -/
theorem horizontal_source_connected {σ : FramedShape}
    (hσ : ProperHorizontalShape σ) (x : σ.toShape.Vertex) :
    Relation.ReflTransGen σ.toShape.Adjacent (Sum.inr σ.toShape.left) x := by
  obtain ⟨t,_,ht⟩ := horizontal_source_wrap_is_proper hσ
  have hwrap : ∀ y : σ.wrap.toShape.Vertex,
      Relation.ReflTransGen σ.wrap.toShape.Adjacent
        (Sum.inr σ.wrap.toShape.left) y := by
    rw [ht]
    exact encode_connected t
  have h := sourceUnwrapVertex_reach σ (horizontal_source_boundary_connected hσ)
    (hwrap (σ.wrapEmbedding.vertexEmbedding x))
  have hleft : sourceUnwrapVertex σ (Sum.inr σ.wrap.toShape.left)=Sum.inr σ.toShape.left := rfl
  simpa only [sourceUnwrapVertex_old,hleft] using h

theorem horizontal_source_component_has_anchor {σ : FramedShape}
    (hσ : ProperHorizontalShape σ) (D : Finset σ.toShape.Vertex)
    (C : PhysicalCut.Component σ.toShape D) :
    ∃ a : TraceCut.Retained D,
      Quotient.mk (PhysicalCut.componentSetoid σ.toShape D) a=C ∧
        (a.val=Sum.inr σ.toShape.left ∨ ∃ d∈D,σ.toShape.Adjacent d a.val) := by
  induction C using Quotient.inductionOn with
  | h x =>
    obtain ⟨a,ha,hreach⟩ := TraceCut.exists_component_start D (Sum.inr σ.toShape.left)
      (horizontal_source_connected hσ x.val) x.property
    exact ⟨a,Quotient.sound hreach,ha⟩

/-- The boundary-port factor counts actual removed-to-retained incidences.
It is not an independent collection of target addresses. -/
theorem horizontal_source_component_card_le {σ : FramedShape}
    (hσ : ProperHorizontalShape σ) (D : Finset σ.toShape.Vertex) :
    Nat.card (PhysicalCut.Component σ.toShape D)≤
      1+Nat.card (TraceCut.BoundaryPort σ.toShape.Adjacent D) :=
  TraceCut.component_card_le σ.toShape.Adjacent (fun _ _ h => h.symm) D
    (Sum.inr σ.toShape.left) (horizontal_source_connected hσ)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `row_transport` -/

section

/-! # Actual old-source row transports and six-symbol reconstruction

On a class containing exactly two old rows and no root occurrence, the
original colored involution exchanges their complete Fourier fibers.
An entering mate and one six-valued symbol determine all actual mates in
that row. Source injectivity is used only inside each old source.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

abbrev OldRow {K : ℕ} (τ : Fin K → FramedShape) := Σ b : Fin K,Fin (τ b).squares

/-- Literal physical row-class support, including the exclusion of all root
occurrences. No whole-wrap injectivity is required. -/
structure TwoOldRowClass {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a b : OldRow τ) : Prop where
  distinct : a≠b
  classifies : ∀ z : RowOccurrence τ,
    p.square.r z (Sum.inl a) ↔ z=Sum.inl a ∨ z=Sum.inl b

theorem TwoOldRowClass.symm {K : ℕ} {τ : Fin K → FramedShape}
    {p : Pattern τ} {a b : OldRow τ} (h : TwoOldRowClass p a b) :
    TwoOldRowClass p b a := by
  have hba : p.square.r (Sum.inl b) (Sum.inl a) :=
    (h.classifies _).mpr (Or.inr rfl)
  refine ⟨Ne.symm h.distinct,?_⟩
  intro z
  constructor
  · intro hz
    rcases (h.classifies z).mp (p.square.trans hz hba) with hz | hz
    · exact Or.inr hz
    · exact Or.inl hz
  · rintro (rfl | rfl)
    · exact p.square.refl _
    · exact p.square.symm hba

/-- Even when the root shares an old sample, an old slot cannot have its
mate in that SAME old row. Original Hermite colors exclude the last case. -/
theorem source_slot_mate_row_ne_self {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (b : Fin K) (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    factorRow τ (W.val.val (sourceRowSlot τ k b q x)).1≠Sum.inl ⟨b,q⟩ := by
  intro hrow
  have hc := congrArg Prod.snd (W.property (sourceRowSlot τ k b q x))
  have hne := W.val.property.2 (sourceRowSlot τ k b q x)
  change Quotient.mk p.circle
      (factorCircle τ (W.val.val (sourceRowSlot τ k b q x)).1)=
    Quotient.mk p.circle (sourceCircle τ b x.1) at hc
  rcases hm : W.val.val (sourceRowSlot τ k b q x) with ⟨⟨c,f⟩,r⟩
  rw [hm] at hrow hc hne
  cases f with
  | inr u => cases hrow
  | inl z =>
    have hrows : (⟨c,z.1⟩ : OldRow τ)=⟨b,q⟩ := Sum.inl.inj hrow
    have hcopy : c=b := congrArg Sigma.fst hrows
    subst c
    have hz : z.1=q := eq_of_heq (Sigma.mk.inj hrows).2
    have he : z.2=x.1 := p.source_circle_injective b z.2 x.1 (Quotient.exact hc)
    apply hne
    exact congrArg (fun z => (⟨b,Sum.inl z⟩ : CopyFactor τ)) (Prod.ext hz he)

/-- Extracting the physical fiber uses the actual row occurrence equality,
rather than assuming that the full wrapped label map is injective. -/
theorem slot_eq_sourceRowSlot_of_factorRow_eq {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5)
    (b : OldRow τ) (z : GlobalSlots (copyDegree τ k))
    (hz : factorRow τ z.1=Sum.inl b) :
    ∃ y : VerticalRootPairGramWick.SourceRowSlots (τ b.1) b.2,z=sourceRowSlot τ k b.1 b.2 y := by
  rcases b with ⟨b,q⟩
  rcases z with ⟨⟨c,f⟩,r⟩
  cases f with
  | inr u => cases hz
  | inl z =>
    have hrows : (⟨c,z.1⟩ : OldRow τ)=⟨b,q⟩ := Sum.inl.inj hz
    have hcopy : c=b := congrArg Sigma.fst hrows
    subst c
    have hq : z.1=q := eq_of_heq (Sigma.mk.inj hrows).2
    rcases z with ⟨q',e⟩
    change q'=q at hq
    subst q'
    exact ⟨⟨e,r⟩,rfl⟩

theorem source_row_mates_in_partner {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (a b : OldRow τ) (h : TwoOldRowClass p a b)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2) :
    ∃ y : VerticalRootPairGramWick.SourceRowSlots (τ b.1) b.2,
      W.val.val (sourceRowSlot τ k a.1 a.2 x)=sourceRowSlot τ k b.1 b.2 y := by
  have hr := congrArg Prod.fst (W.property (sourceRowSlot τ k a.1 a.2 x))
  have hrel : p.square.r (factorRow τ (W.val.val
      (sourceRowSlot τ k a.1 a.2 x)).1) (Sum.inl a) := Quotient.exact hr
  have hpartner : factorRow τ (W.val.val (sourceRowSlot τ k a.1 a.2 x)).1=Sum.inl b :=
    ((h.classifies _).mp hrel).resolve_left (source_slot_mate_row_ne_self p k W a.1 a.2 x)
  exact slot_eq_sourceRowSlot_of_factorRow_eq τ k b _ hpartner

noncomputable def sourceRowMateMap {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (a b : OldRow τ) (h : TwoOldRowClass p a b) :
    VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2 → VerticalRootPairGramWick.SourceRowSlots (τ b.1) b.2 :=
  fun x => Classical.choose (source_row_mates_in_partner p k W a b h x)

theorem sourceRowMateMap_spec {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (a b : OldRow τ) (h : TwoOldRowClass p a b)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2) :
    W.val.val (sourceRowSlot τ k a.1 a.2 x)=
      sourceRowSlot τ k b.1 b.2 (sourceRowMateMap p k W a b h x) :=
  Classical.choose_spec (source_row_mates_in_partner p k W a b h x)

theorem sourceRowMateMap_inverse {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (a b : OldRow τ) (h : TwoOldRowClass p a b)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2) :
    sourceRowMateMap p k W b a h.symm (sourceRowMateMap p k W a b h x)=x := by
  apply sourceRowSlot_injective τ k a.1 a.2
  rw [←sourceRowMateMap_spec,←sourceRowMateMap_spec]
  exact W.val.property.1 _

/-- The original involution supplies both directions of the full row map. -/
noncomputable def sourceRowMateEquiv {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (a b : OldRow τ) (h : TwoOldRowClass p a b) :
    VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2 ≃ VerticalRootPairGramWick.SourceRowSlots (τ b.1) b.2 where
  toFun := sourceRowMateMap p k W a b h
  invFun := sourceRowMateMap p k W b a h.symm
  left_inv := sourceRowMateMap_inverse p k W a b h
  right_inv := sourceRowMateMap_inverse p k W b a h.symm

theorem sourceRowMateEquiv_mate {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (a b : OldRow τ) (h : TwoOldRowClass p a b)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2) :
    W.val.val (sourceRowSlot τ k a.1 a.2 x)=
      sourceRowSlot τ k b.1 b.2 (sourceRowMateEquiv p k W a b h x) :=
  sourceRowMateMap_spec p k W a b h x

theorem sourceRowMateEquiv_circle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (a b : OldRow τ) (h : TwoOldRowClass p a b)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2) :
    p.circle.r (sourceCircle τ b.1 (sourceRowMateEquiv p k W a b h x).1)
      (sourceCircle τ a.1 x.1) := by
  have hc := congrArg Prod.snd (W.property (sourceRowSlot τ k a.1 a.2 x))
  rw [sourceRowMateEquiv_mate p k W a b h x] at hc
  exact Quotient.exact hc

/-- Fixed source-only coordinates; neither the quotient nor the mate
permutation can choose the local symbol alphabet. -/
noncomputable def sourceRowCoordinates (σ : FramedShape) (hσ : ProperHorizontalShape σ)
    (q : Fin σ.squares) : VerticalRootPairGramWick.SourceRowSlots σ q ≃ FourSlot.Slot :=
  Fintype.equivOfCardEq (by rw [sourceRowSlots_card σ hσ q];decide)

noncomputable def normalizedSourceRowMate {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : OldRow τ) (h : TwoOldRowClass p a b) : FourSlot.Slot ≃ FourSlot.Slot :=
  (sourceRowCoordinates (τ a.1) (hshape a.1) a.2).symm.trans
    ((sourceRowMateEquiv p k W a b h).trans
      (sourceRowCoordinates (τ b.1) (hshape b.1) b.2))

noncomputable def sourceRowMateCode {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : OldRow τ) (h : TwoOldRowClass p a b)
    (enter : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2) : Fin 6 :=
  FourSlot.rootedCode (sourceRowCoordinates (τ a.1) (hshape a.1) a.2 enter)
    (normalizedSourceRowMate p k W hshape a b h)

/-- An ACTUAL known entering mate and one finite six-symbol cell recover
every mate in this row, even when the two ambient quotient patterns differ. -/
theorem sourceRowMateCode_determines_mates {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (V : Pairing q k)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : OldRow τ) (hp : TwoOldRowClass p a b) (hq : TwoOldRowClass q a b)
    (enter : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2)
    (he : W.val.val (sourceRowSlot τ k a.1 a.2 enter)=
      V.val.val (sourceRowSlot τ k a.1 a.2 enter))
    (hc : sourceRowMateCode p k W hshape a b hp enter=
      sourceRowMateCode q k V hshape a b hq enter) :
    ∀ x : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2,
      W.val.val (sourceRowSlot τ k a.1 a.2 x)=V.val.val (sourceRowSlot τ k a.1 a.2 x) := by
  have henter : sourceRowMateEquiv p k W a b hp enter=sourceRowMateEquiv q k V a b hq enter := by
    apply sourceRowSlot_injective τ k b.1 b.2
    rw [←sourceRowMateEquiv_mate,←sourceRowMateEquiv_mate]
    exact he
  have hnormalized := FourSlot.rootedCode_determines
    (sourceRowCoordinates (τ a.1) (hshape a.1) a.2 enter)
    (normalizedSourceRowMate p k W hshape a b hp)
    (normalizedSourceRowMate q k V hshape a b hq) (by
      simpa only [normalizedSourceRowMate,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using
        congrArg (sourceRowCoordinates (τ b.1) (hshape b.1) b.2) henter) hc
  intro x
  rw [sourceRowMateEquiv_mate p k W a b hp x,sourceRowMateEquiv_mate q k V a b hq x]
  apply congrArg (sourceRowSlot τ k b.1 b.2)
  apply (sourceRowCoordinates (τ b.1) (hshape b.1) b.2).injective
  have hx := Equiv.congr_fun hnormalized
    (sourceRowCoordinates (τ a.1) (hshape a.1) a.2 x)
  simpa only [normalizedSourceRowMate,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using hx

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `row_pruning` -/

section

/-! # Pruning actual source rows outside the rooted skeleton

A class avoiding every middle/duplicate role and every physical root has
exactly two old source rows. The actual Wick involution therefore gives
the full six-symbol local transport, without whole-wrap injectivity.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

theorem source_row_two_old_class_of_role_support_absent
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (a : OldRow τ)
    (habsent : ∀ x∈rootedRowRoleSupport p,
      Quotient.mk p.square x≠Quotient.mk p.square (Sum.inl a))
    (hnoroot : ∀ b : Fin K,¬p.square.r (Sum.inr b) (Sum.inl a)) :
    ∃ b : OldRow τ,TwoOldRowClass p a b := by
  obtain ⟨x,y,hne,hclass⟩ := rowRoleSupport_absent_class_two_rows p hrepeat
    (Quotient.mk p.square (Sum.inl a)) habsent
  have hxold : ∃ c : OldRow τ,x=Sum.inl c := by
    cases x with
    | inl c => exact ⟨c,rfl⟩
    | inr b =>
      exact False.elim (hnoroot b (Quotient.exact ((hclass _).mpr (Or.inl rfl))))
  have hyold : ∃ c : OldRow τ,y=Sum.inl c := by
    cases y with
    | inl c => exact ⟨c,rfl⟩
    | inr b =>
      exact False.elim (hnoroot b (Quotient.exact ((hclass _).mpr (Or.inr rfl))))
  obtain ⟨c,rfl⟩ := hxold
  obtain ⟨d,rfl⟩ := hyold
  rcases (hclass (Sum.inl a)).mp rfl with ha | ha
  · have hac : a=c := Sum.inl.inj ha
    subst c
    refine ⟨d,⟨?_,?_⟩⟩
    · intro h
      exact hne (congrArg Sum.inl h)
    · intro z
      constructor
      · intro hz
        exact (hclass z).mp (Quotient.sound hz)
      · intro hz
        exact Quotient.exact ((hclass z).mpr hz)
  · have had : a=d := Sum.inl.inj ha
    subst d
    refine ⟨c,⟨?_,?_⟩⟩
    · intro h
      exact hne (congrArg Sum.inl h.symm)
    · intro z
      constructor
      · intro hz
        exact Or.symm ((hclass z).mp (Quotient.sound hz))
      · intro hz
        exact Quotient.exact ((hclass z).mpr (Or.symm hz))

/-- The chronological repetition premise itself is derived from the actual
colored pairing and literal five-sector survival markers. -/
theorem source_row_two_old_class_of_actual_roles
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (a : OldRow τ)
    (habsent : ∀ x∈rootedRowRoleSupport p,
      Quotient.mk p.square x≠Quotient.mk p.square (Sum.inl a))
    (hnoroot : ∀ b : Fin K,¬p.square.r (Sum.inr b) (Sum.inl a)) :
    ∃ b : OldRow τ,TwoOldRowClass p a b :=
  source_row_two_old_class_of_role_support_absent p
    (rowFirst_lt_rowLast p k W hshape hm) a habsent hnoroot

end EllipsoidFitting.Graph.InitialRootedWick

end
