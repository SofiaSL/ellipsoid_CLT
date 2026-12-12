import graph.actual.centered_collision_survivors
import graph.finite.matching_sparse_count
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Walk bridge single excursion

This module collects the following parts, each in its own section:

- `literal_interval_mark_alphabet`: A finite local alphabet for one literal collision per residual copy
- `stored_literal_mark_interval`: A stored literal interval pair supplies the genuine minimal mark
- `walk_bridge_single_excursion`: The literal chronology visits the far side of a bridge once
-/

/-! ## `literal_interval_mark_alphabet` -/

section

/-! # A finite local alphabet for one literal collision per residual copy

A symbol stores vertex kind, target offset within its own interval, and two
bounded local vertex indices. Its decoder gives a within-copy mark record
for every tree word, so summing symbols never repeats a global copy address.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

abbrev LiteralIntervalMarkCode (B D : ℕ) := Bool × Fin B × Fin D × Fin D

/-- This alphabet is local in the interval length and vertex bound. -/
theorem literalIntervalMarkCode_card (B D : ℕ) :
    Nat.card (LiteralIntervalMarkCode B D) = 2*B*D^2 := by
  simp only [LiteralIntervalMarkCode,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

theorem literalIntervalMarkFamilies_card (n B D : ℕ) :
    Nat.card (Fin n → LiteralIntervalMarkCode B D) = (2*B*D^2)^n := by
  rw [Nat.card_fun,literalIntervalMarkCode_card,Nat.card_fin]

/-- Source block is prescribed by the residual interval. Target offset
counts only positions of that interval, never an independent global block. -/
def IntervalCodeMatches {k B D : ℕ} {v : Fin k → ℕ}
    (i j : Fin k) (code : LiteralIntervalMarkCode B D)
    (z : (Σ t : Fin k, Fin (v t)) × (Σ t : Fin k, Fin (v t))) : Prop :=
  z.1.1 = i ∧ z.2.1.val = i.val+1+code.2.1.val ∧ z.2.1 ≤ j ∧
    z.1.2.val = code.2.2.1.val ∧ z.2.2.val = code.2.2.2.val

noncomputable def intervalCodeMarks {k B D : ℕ} {C : Type*} [Fintype C]
    (τ : Fin k → BipartiteShape) (copy : Fin k → C) (i j : C → Fin k)
    (hij : ∀ c, i c ≤ j c)
    (hcopy : ∀ c t, i c ≤ t → t ≤ j c → copy t = c)
    (code : C → LiteralIntervalMarkCode B D) : WithinCopyCollisionMarks τ copy where
  square := Finset.univ.filter (fun z => ∃ c, (code c).1 = false ∧ IntervalCodeMatches (i c) (j c) (code c) z)
  circle := Finset.univ.filter (fun z => ∃ c, (code c).1 = true ∧ IntervalCodeMatches (i c) (j c) (code c) z)
  square_copy := by
    intro z hz
    obtain ⟨c,_,hsrc,htgt,hend,_,_⟩ := (Finset.mem_filter.mp hz).2
    have hgt : i c < z.2.1 := by change (i c).val < z.2.1.val; omega
    exact (hcopy c z.1.1 (by rw [hsrc]) (by rw [hsrc]; exact hij c)).trans
      (hcopy c z.2.1 hgt.le hend).symm
  circle_copy := by
    intro z hz
    obtain ⟨c,_,hsrc,htgt,hend,_,_⟩ := (Finset.mem_filter.mp hz).2
    have hgt : i c < z.2.1 := by change (i c).val < z.2.1.val; omega
    exact (hcopy c z.1.1 (by rw [hsrc]) (by rw [hsrc]; exact hij c)).trans
      (hcopy c z.2.1 hgt.le hend).symm
  square_blocks_ne := by
    intro z hz
    obtain ⟨c,_,hsrc,htgt,_,_,_⟩ := (Finset.mem_filter.mp hz).2
    intro he
    have hh := congrArg Fin.val (hsrc.symm.trans he)
    omega
  circle_blocks_ne := by
    intro z hz
    obtain ⟨c,_,hsrc,htgt,_,_,_⟩ := (Finset.mem_filter.mp hz).2
    intro he
    have hh := congrArg Fin.val (hsrc.symm.trans he)
    omega

private theorem occurrence_eq_of_coordinates {k : ℕ} {v : Fin k → ℕ}
    (a b : Σ t : Fin k, Fin (v t)) (hb : a.1 = b.1) (hv : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change i = j at hb
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hv)

noncomputable def encodeLocatedPair {k B D : ℕ} {v : Fin k → ℕ}
    (i j : Fin k) (kind : Bool)
    (z : (Σ t : Fin k, Fin (v t)) × (Σ t : Fin k, Fin (v t)))
    (_hs : z.1.1 = i) (hgt : i < z.2.1) (hend : z.2.1 ≤ j)
    (hwidth : j.val ≤ i.val+B)
    (ha : z.1.2.val < D) (hb : z.2.2.val < D) : LiteralIntervalMarkCode B D :=
  (kind,⟨z.2.1.val-i.val-1,by have hgv : i.val < z.2.1.val := hgt; have hev : z.2.1.val ≤ j.val := hend; omega⟩,
    ⟨z.1.2.val,ha⟩,⟨z.2.2.val,hb⟩)

/-- Literal bounded coordinate roundtrip; this is why the same finite
symbol determines the actual chosen pair in every input tree word. -/
theorem encodeLocatedPair_matches_iff {k B D : ℕ} {v : Fin k → ℕ}
    (i j : Fin k) (kind : Bool)
    (z : (Σ t : Fin k, Fin (v t)) × (Σ t : Fin k, Fin (v t)))
    (hs : z.1.1 = i) (hgt : i < z.2.1) (hend : z.2.1 ≤ j)
    (hwidth : j.val ≤ i.val+B)
    (ha : z.1.2.val < D) (hb : z.2.2.val < D)
    (w : (Σ t : Fin k, Fin (v t)) × (Σ t : Fin k, Fin (v t))) :
    IntervalCodeMatches i j (encodeLocatedPair i j kind z hs hgt hend hwidth ha hb) w ↔ w = z := by
  have hn : i.val+1+(z.2.1.val-i.val-1) = z.2.1.val := by
    change i.val < z.2.1.val at hgt
    omega
  constructor
  · rintro ⟨hws,hwt,hwj,hwa,hwb⟩
    have hw1 := occurrence_eq_of_coordinates w.1 z.1 (hws.trans hs.symm) hwa
    have hw2 := occurrence_eq_of_coordinates w.2 z.2 (Fin.ext (hwt.trans hn)) hwb
    exact Prod.ext hw1 hw2
  · rintro rfl
    exact ⟨hs,hn.symm,hend,rfl,rfl⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end

/-! ## `stored_literal_mark_interval` -/

section

/-! # A stored literal interval pair supplies the genuine minimal mark -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

def WithinCopyCollisionMarks.ContainsLiteral {K : ℕ} {τ : Fin K → BipartiteShape}
    {C : Type*} {copy : Fin K → C} (M : WithinCopyCollisionMarks τ copy)
    (a : LiteralCollisionMark τ) : Prop :=
  match a with
  | .inl z => z ∈ M.square
  | .inr z => z ∈ M.circle

/-- Only membership of the native pair is needed. Its actual old-label
location and exclusion of the prescribed boundary glue are retained. -/
theorem WithinCopyCollisionMarks.marksInterval_of_containsLiteral
    {K : ℕ} {τ : Fin K → BipartiteShape} {p : TraceOverlapPattern τ}
    {C : Type*} {copy : Fin K → C} (M : WithinCopyCollisionMarks τ copy)
    (a : LiteralCollisionMark τ) (i n j : Fin K)
    (ha : a.RealizedIn p i n j) (hmem : M.ContainsLiteral a) : M.MarksInterval i n j := by
  cases a with
  | inl z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ at ha
    obtain ⟨rfl,hi,hj,_⟩ := ha
    exact ⟨v,hi,hj,Or.inl ⟨a,b,hmem⟩⟩
  | inr z =>
    rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change u=i ∧ i < v ∧ v ≤ j ∧ _ ∧ _ at ha
    obtain ⟨rfl,hi,hj,_,hbad⟩ := ha
    exact ⟨v,hi,hj,Or.inr ⟨a,b,hmem,hbad⟩⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end

/-! ## `walk_bridge_single_excursion` -/

section

/-! # The literal chronology visits the far side of a bridge once

All changes of a deleted-edge component color use that original edge.
Therefore a walk with at most two occurrences of the edge has one interval
of visits to its far component. The result counts the actual edge list and
retains the original walk positions; it does not replace the walk by a path.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CyclicCutCount

noncomputable def walkColorWord {A : Type*} {G : SimpleGraph A} {a b : A}
    (f : A → Bool) (w : G.Walk a b) : Fin (w.length+1) → Bool :=
  fun i => f (w.getVert i.val)

private def colorChange (a b : Bool) : ℕ := if a=b then 0 else 1

private theorem walk_change_sum_le_edge_count {A : Type*} [DecidableEq A]
    (G : SimpleGraph A) (f : A → Bool) (e : Sym2 A)
    (hstep : ∀ a b,G.Adj a b → f a≠f b → s(a,b)=e)
    {a b : A} (w : G.Walk a b) :
    (∑ i : Fin w.length,colorChange (f (w.getVert i.val)) (f (w.getVert (i.val+1)))) ≤ w.edges.count e := by
  induction w with
  | nil => simp [colorChange]
  | @cons a c b hadj w ih =>
    rw [SimpleGraph.Walk.length_cons,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_cons_succ]
    by_cases hcolor : f a=f c
    · have hz : colorChange (f a) (f c)=0 := by simp [colorChange,hcolor]
      rw [hz,Nat.zero_add]
      by_cases he : s(a,c)=e <;>
        simp [SimpleGraph.Walk.edges_cons,he] <;> omega
    · have he := hstep a c hadj hcolor
      have hone : colorChange (f a) (f c)=1 := by simp [colorChange,hcolor]
      rw [hone]
      simpa [SimpleGraph.Walk.edges_cons,List.count_cons,he,Nat.add_comm] using
        Nat.add_le_add_left ih 1

/-- A closed color word has no extra wrap transition. Its actual cyclic
cut count is bounded by the multiplicity of the one possible cut edge. -/
theorem walkColorWord_cut_card_le_edge_count {A : Type*} [DecidableEq A]
    (G : SimpleGraph A) (f : A → Bool) (e : Sym2 A)
    (hstep : ∀ a b,G.Adj a b → f a≠f b → s(a,b)=e)
    {a b : A} (w : G.Walk a b) (hends : f a=f b) :
    (cyclicBoolCutEdges (walkColorWord f w)).card ≤ w.edges.count e := by
  have hnextlast : nextIndex (Fin.last w.length)=(0 : Fin (w.length+1)) := by
    apply Fin.ext
    exact Nat.mod_self _
  have hlast : (if walkColorWord f w (Fin.last w.length)≠
      walkColorWord f w (nextIndex (Fin.last w.length)) then (1 : ℕ) else 0)=0 := by
    rw [hnextlast]
    simp [walkColorWord,hends]
  have hcard : (cyclicBoolCutEdges (walkColorWord f w)).card=
      ∑ i : Fin w.length,colorChange (f (w.getVert i.val)) (f (w.getVert (i.val+1))) := by
    rw [cyclicBoolCutEdges,Finset.card_filter,Fin.sum_univ_castSucc,hlast,Nat.add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have hi : nextIndex i.castSucc=i.succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.succ.isLt
    rw [hi]
    by_cases hc : f (w.getVert i.val)=f (w.getVert (i.val+1)) <;>
      simp [walkColorWord,colorChange,hc]
  rw [hcard]
  exact walk_change_sum_le_edge_count G f e hstep w

noncomputable def bridgeSide {A : Type*} (G : SimpleGraph A) (e : Sym2 A) (v a : A) : Bool :=
  decide ((G.deleteEdges {e}).Reachable v a)

private theorem bridgeSide_change_edge {A : Type*} (G : SimpleGraph A)
    (e : Sym2 A) (v a b : A) (hab : G.Adj a b)
    (hcolor : bridgeSide G e v a≠bridgeSide G e v b) : s(a,b)=e := by
  classical
  by_contra he
  have hadj : (G.deleteEdges {e}).Adj a b :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hab,by simpa only [Set.mem_singleton_iff] using he⟩
  apply hcolor
  by_cases ha : (G.deleteEdges {e}).Reachable v a
  · have hb := ha.trans hadj.reachable
    simp [bridgeSide,ha,hb]
  · have hb : ¬(G.deleteEdges {e}).Reachable v b :=
      fun hb => ha (hb.trans hadj.symm.reachable)
    simp [bridgeSide,ha,hb]

/-- These are the original positions whose vertices lie on the far side,
not an independently chosen replacement walk. -/
noncomputable def bridgeVisitPositions {A : Type*} (G : SimpleGraph A) (e : Sym2 A)
    (v : A) {a b : A} (w : G.Walk a b) : Finset (Fin (w.length+1)) :=
  truePositions (walkColorWord (bridgeSide G e v) w)

/-- The exact far-component visits form one strictly internal interval,
using only original endpoint locations and the actual bridge multiplicity. -/
theorem bridgeVisitPositions_single_interval {A : Type*} [DecidableEq A]
    (G : SimpleGraph A) (e : Sym2 A) (v : A) {a b : A} (w : G.Walk a b)
    (ha : ¬(G.deleteEdges {e}).Reachable v a)
    (hb : ¬(G.deleteEdges {e}).Reachable v b)
    (hcount : w.edges.count e ≤ 2) (hne : (bridgeVisitPositions G e v w).Nonempty) :
    ∃ lo hi : Fin (w.length+1),0 < lo ∧ hi < Fin.last w.length ∧
      bridgeVisitPositions G e v w=Finset.Icc lo hi ∧
      ∀ i : Fin (w.length+1),
        (G.deleteEdges {e}).Reachable v (w.getVert i.val) ↔ lo ≤ i ∧ i ≤ hi := by
  let f := walkColorWord (bridgeSide G e v) w
  have hf0 : f 0=false := by simp [f,walkColorWord,bridgeSide,ha]
  have hflast : f (Fin.last w.length)=false := by simp [f,walkColorWord,bridgeSide,hb]
  have hcuts : (cyclicBoolCutEdges f).card ≤ 2 :=
    (walkColorWord_cut_card_le_edge_count G (bridgeSide G e v) e
      (bridgeSide_change_edge G e v) w (by simp [bridgeSide,ha,hb])).trans hcount
  have heq := truePositions_eq_Icc f hflast hcuts hne
  have hends := truePositions_internal_endpoints f hf0 hflast hne
  refine ⟨_,_,hends.1,hends.2,heq,?_⟩
  intro i
  have hm := Finset.ext_iff.mp heq i
  simpa only [mem_truePositions,f,walkColorWord,bridgeSide,decide_eq_true_eq,
    Finset.mem_Icc] using hm

end EllipsoidFitting.Graph.OriginalEstimatesProof.CyclicCutCount

end
