import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
import graph.adjacent.deletion
import graph.finite.allocation_composition_count

/-!
# Coefficient contraction

This module collects the following parts, each in its own section:

- `simple_graph_acyclic_disjoint_paths`: Two edge-disjoint subgraphs of a forest cannot connect the same pair of distinct vertices. The proof compares actual simple paths.
- `simple_unit_step_sequence`: A simple nearest-neighbor depth sequence is one literal interval
- `coefficient_contraction`: Exact coefficient contraction at two fixed adjacent positions
-/

/-! ## `simple_graph_acyclic_disjoint_paths` -/

section

/-! Two edge-disjoint subgraphs of a forest cannot connect the same
pair of distinct vertices. The proof compares actual simple paths. -/

namespace SimpleGraph

 theorem IsAcyclic.eq_of_reachable_edge_disjoint {V : Type*}
    {G H J : SimpleGraph V} (hG : G.IsAcyclic) (hH : H ≤ G) (hJ : J ≤ G)
    (hdis : ∀ u v, H.Adj u v → J.Adj u v → False)
    {x y : V} (hx : H.Reachable x y) (hy : J.Reachable x y) : x = y := by
  classical
  by_contra hne
  obtain ⟨p,hp⟩ := hx.exists_isPath
  obtain ⟨q,hq⟩ := hy.exists_isPath
  have heq : (p.mapLe hH).edges = (q.mapLe hJ).edges :=
    congrArg Walk.edges (congrArg Subtype.val
      (hG.subsingleton_path x y |>.elim ⟨p.mapLe hH,hp.mapLe hH⟩
        ⟨q.mapLe hJ,hq.mapLe hJ⟩))
  simp only [Walk.edges_mapLe_eq_edges] at heq
  have hn : ¬p.Nil := fun h => hne h.eq
  have he : s(x,p.snd) ∈ q.edges := heq ▸ Walk.mk_start_snd_mem_edges hn
  exact hdis x p.snd (p.adj_snd hn) (q.adj_of_mem_edges he)

end SimpleGraph

end

/-! ## `simple_unit_step_sequence` -/

section

/-! # A simple nearest-neighbor depth sequence is one literal interval

Injectivity forbids a reversal at any interior point. The finite sequence
therefore has one global orientation. This elementary fact is used after
actual Wick incidence transport has established the unit-step property.
-/

namespace EllipsoidFitting.Graph.RootedStemPayload

/-- No depth or independent orientation choices occur inside a simple run. -/
theorem injective_unit_step_sequence (f : ℕ→ℕ) (N : ℕ)
    (hinj : ∀a,N>a→∀b,N>b→ f a=f b→ a=b)
    (hstep : ∀t,t+1< N→ f t+1=f (t+1) ∨ f (t+1)+1=f t) :
    (∀t,t< N→ f t=f 0+t) ∨ (∀t,t< N→ f t+t=f 0) := by
  by_cases hN : N≤1
  · left
    intro t ht
    have ht0 : t=0:=by omega
    subst t
    omega
  · have h01:=hstep 0 (by omega)
    change f 0+1=f 1 ∨ f 1+1=f 0 at h01
    rcases h01 with h01|h01
    · left
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih=>
        intro ht
        by_cases ht0 : t=0
        · subst t;omega
        by_cases ht1 : t=1
        · subst t;omega
        have hp:=ih (t-1) (by omega) (by omega)
        have hpp:=ih (t-2) (by omega) (by omega)
        have hs:=hstep (t-1) (by omega)
        have he : t-1+1=t:=by omega
        rw [he] at hs
        rcases hs with hs|hs
        · omega
        · have hback : f t=f (t-2):=by omega
          have hh:=hinj t ht (t-2) (by omega) hback
          omega
    · right
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih=>
        intro ht
        by_cases ht0 : t=0
        · subst t;omega
        by_cases ht1 : t=1
        · subst t;omega
        have hp:=ih (t-1) (by omega) (by omega)
        have hpp:=ih (t-2) (by omega) (by omega)
        have hs:=hstep (t-1) (by omega)
        have he : t-1+1=t:=by omega
        rw [he] at hs
        rcases hs with hs|hs
        · have hback : f t=f (t-2):=by omega
          have hh:=hinj t ht (t-2) (by omega) hback
          omega
        · omega

end EllipsoidFitting.Graph.RootedStemPayload

end

/-! ## `coefficient_contraction` -/

section

/-! # Exact coefficient contraction at two fixed adjacent positions -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def adjacentIndexEquiv {n : ℕ} (a : Fin (n + 1)) :
    Fin n ⊕ Fin 2 ≃ Fin (n + 2) := by
  let g (r : Fin 2) : Fin (n + 2) := ⟨a.val + r.val, by have := a.isLt; have := r.isLt; omega⟩
  apply sumEquivOfInjectionsCover (adjacentSkip a) g (adjacentSkip_strictMono a).injective
  · intro r s hrs
    apply Fin.ext
    have hh := congrArg Fin.val hrs
    change a.val + r.val = a.val + s.val at hh
    omega
  · intro r s
    fin_cases s
    · exact adjacentSkip_ne_source a r
    · exact adjacentSkip_ne_target a r
  · intro t
    by_cases hs : t = a.castSucc
    · exact Or.inr ⟨0, hs.symm⟩
    · by_cases ht : t = a.succ
      · exact Or.inr ⟨1, ht.symm⟩
      · exact Or.inl (adjacentSkip_cover a t hs ht)

@[simp] theorem adjacentIndexEquiv_left {n : ℕ} (a : Fin (n + 1)) (r : Fin n) :
    adjacentIndexEquiv a (Sum.inl r) = adjacentSkip a r := rfl

@[simp] theorem adjacentIndexEquiv_zero {n : ℕ} (a : Fin (n + 1)) :
    adjacentIndexEquiv a (Sum.inr 0) = a.castSucc := rfl

@[simp] theorem adjacentIndexEquiv_one {n : ℕ} (a : Fin (n + 1)) :
    adjacentIndexEquiv a (Sum.inr 1) = a.succ := rfl

/-- A word is its retained ordered word and the two removed entries. -/
noncomputable def adjacentWordEquiv {n : ℕ} (a : Fin (n + 1)) (T : Type*) :
    (Fin (n + 2) → T) ≃ (Fin n → T) × T × T :=
  (Equiv.arrowCongr (adjacentIndexEquiv a).symm (Equiv.refl T)).trans
    ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin 2) T).trans
      (Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv T)))

@[simp] theorem adjacentWordEquiv_prefix {n : ℕ} (a : Fin (n + 1)) (T : Type*)
    (ts : Fin (n + 2) → T) (r : Fin n) :
    (adjacentWordEquiv a T ts).1 r = ts (adjacentSkip a r) := rfl

@[simp] theorem adjacentWordEquiv_source {n : ℕ} (a : Fin (n + 1)) (T : Type*)
    (ts : Fin (n + 2) → T) : (adjacentWordEquiv a T ts).2.1 = ts a.castSucc := rfl

@[simp] theorem adjacentWordEquiv_target {n : ℕ} (a : Fin (n + 1)) (T : Type*)
    (ts : Fin (n + 2) → T) : (adjacentWordEquiv a T ts).2.2 = ts a.succ := rfl

theorem coefficient_prod_adjacent {n : ℕ} (a : Fin (n + 1)) {T : Type*}
    (c : T → ℝ) (ts : Fin (n + 2) → T) :
    (∏ i, c (ts i)) = (∏ r : Fin n, c (ts (adjacentSkip a r))) *
      c (ts a.castSucc) * c (ts a.succ) := by
  have hh := (adjacentIndexEquiv a).prod_comp (fun i => c (ts i))
  rw [Fintype.prod_sum_type, Fin.prod_univ_two] at hh
  change (∏ r : Fin n, c (ts (adjacentSkip a r))) *
    (c (ts a.castSucc) * c (ts a.succ)) = _ at hh
  exact hh.symm.trans (by ring)

/-- Pair contraction is exact. The retained-word function may be arbitrary;
no matching or graph decoding property is assumed. -/
theorem sum_coefficient_adjacent_contraction {n : ℕ} (a : Fin (n + 1))
    {T : Type*} [Fintype T] (c : T → ℝ) (K : T → T → ℝ) (H : (Fin n → T) → ℝ) :
    (∑ ts : Fin (n + 2) → T,
      (∏ i, c (ts i)) * K (ts a.castSucc) (ts a.succ) *
        H (fun r => ts (adjacentSkip a r))) =
      (∑ u : T, ∑ v : T, c u * c v * K u v) *
        ∑ ts : Fin n → T, (∏ i, c (ts i)) * H ts := by
  classical
  calc
    _ = ∑ w : (Fin n → T) × T × T,
        ((∏ i, c (w.1 i)) * c w.2.1 * c w.2.2) * K w.2.1 w.2.2 * H w.1 := by
      apply Fintype.sum_equiv (adjacentWordEquiv a T)
      intro ts
      rw [coefficient_prod_adjacent a c ts]
      rfl
    _ = ∑ ts : Fin n → T, (∑ u : T, ∑ v : T, c u * c v * K u v) *
        ((∏ i, c (ts i)) * H ts) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro ts _
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := (Finset.mul_sum _ _ _).symm

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
