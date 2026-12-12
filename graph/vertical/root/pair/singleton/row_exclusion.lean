import graph.vertical.root.pair.pretrace.ghost_budget
import graph.vertical.root.pair.free.bubble_raw
import graph.vertical.root.pair.gram.root_survival

/-! # Every singleton sample class is a genuine free walk position

The original source factors and retained marked H₂ supply actual mates at
other physical rows. This is a statement about the mate-generated kernel,
without numerical-label injectivity on the free Gram walk.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B] {d m : ℕ}
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
    (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
    (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
    (i j : B → Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))

 omit [Fintype B] in
 theorem source_row_has_other_generated (b : B) (q : Fin (τ b).squares)
    (hp : 0 < ∑ c : Fin ((τ b).interior+2), (τ b).edge q c) :
    ∃ y : PhysicalRow τ l, y ≠ Sum.inl ⟨b,q⟩ ∧
      (generatedRowSetoid τ k l W.val).r y (Sum.inl ⟨b,q⟩) := by
  have hn : 0 < Fintype.card (SourceRowSlots (τ b) q) := by
    simpa only [SourceRowSlots,Fintype.card_sigma,Fintype.card_fin] using hp
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hn
  refine ⟨factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1,
    source_slot_mate_row_ne τ k l S C A D i j W b q u, ?_⟩
  exact generatedRowSetoid_mate τ k l W.val (sourceSlot τ k l b q u)

 omit [Fintype B] in
 theorem marked_root_has_other_generated (b : B) (hij : i b ≠ j b)
    (hD : ∀ e, (D b e).1 ≠ (D b e).2) :
    ∃ y : PhysicalRow τ l, y ≠ markedRootRow τ l b ∧
      (generatedRowSetoid τ k l W.val).r y (markedRootRow τ l b) := by
  obtain ⟨r,hr⟩ := marked_root_has_external_slot τ k l S C A D i j W b hij hD
  refine ⟨factorRow τ l (W.val.val (markedSlot τ k l b r)).1,hr,?_⟩
  have hm : factorRow τ l (markedSlot τ k l b r).1=markedRootRow τ l b := by
    by_cases hk : k b=2 <;>
      simp [markedSlot,markedFactor,factorRow,VerticalRootPairWick.highPort,hk,markedRootRow]
  simpa only [hm] using generatedRowSetoid_mate τ k l W.val (markedSlot τ k l b r)

 theorem singleton_generated_row_is_free
    (hrows : ∀ b (q : Fin (τ b).squares), 0 < ∑ c : Fin ((τ b).interior+2), (τ b).edge q c)
    (hij : ∀ b, i b ≠ j b) (hD : ∀ b e, (D b e).1 ≠ (D b e).2)
    (Q : Quotient (generatedRowSetoid τ k l W.val))
    (hQ : Q ∈ generatedSingletonRows τ k l W.val) :
    ∃ b, ∃ q : Fin (l b), GeneratedFreeSingleton τ k l W.val b q ∧
      Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inr ⟨b,q.castSucc⟩)=Q := by
  have h1 : (quotientPhysicalSupport (generatedRowSetoid τ k l W.val) Q).card=1 :=
    (Finset.mem_filter.mp hQ).2
  obtain ⟨x,hx⟩ := Quotient.exists_rep Q
  have hs : ∀ y, (generatedRowSetoid τ k l W.val).r y x → y=x := by
    apply (quotientPhysicalSupport_card_one_iff _ x).mp
    simpa only [hx] using h1
  cases x with
  | inl x =>
    obtain ⟨y,hy,hr⟩ := source_row_has_other_generated τ k l S C A D i j W x.1 x.2 (hrows x.1 x.2)
    exact False.elim (hy (hs y hr))
  | inr x =>
    rcases x with ⟨b,q⟩
    induction q using Fin.lastCases with
    | last =>
      obtain ⟨y,hy,hr⟩ := marked_root_has_other_generated τ k l S C A D i j W b (hij b) (hD b)
      exact False.elim (hy (hs y hr))
    | cast q => exact ⟨b,q,hs,hx⟩

 theorem generatedSingletonRows_eq_empty_of_no_free_singleton
    (hrows : ∀ b (q : Fin (τ b).squares), 0 < ∑ c : Fin ((τ b).interior+2), (τ b).edge q c)
    (hij : ∀ b, i b ≠ j b) (hD : ∀ b e, (D b e).1 ≠ (D b e).2)
    (hf : ∀ b (q : Fin (l b)), ¬ GeneratedFreeSingleton τ k l W.val b q) :
    generatedSingletonRows τ k l W.val=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro Q hQ
  obtain ⟨b,q,hq,_⟩ := singleton_generated_row_is_free τ k l S C A D i j W hrows hij hD Q hQ
  exact hf b q hq
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick
