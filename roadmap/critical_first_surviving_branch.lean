import roadmap.critical_first_surviving_reciprocity

/-! # A branching column on any surviving subset of the trace polygon

Choose a shortest clockwise arc with both endpoints and an interior surviving
vertex on the same column. Any second branching column at that vertex either
crosses the first column's gap or gives a shorter arc. This works for every
nonempty subset of the eight labeled copies. -/

open scoped Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open private shift shift_add shift_wrap gap_iff crosses_some_gap from roadmap.critical_first_regular_ears

private abbrev Copy := Fin 8

private theorem three_positions (S : Finset Copy) (e : Copy) (he : e ∈ S) (hc : 2 < S.card) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ v ≤ 7 ∧ shift e u ∈ S ∧ shift e v ∈ S := by
  obtain ⟨g,hg⟩ := crosses_some_gap S e he hc
  obtain ⟨_,⟨u,hu,hu',hs⟩,v,hv,hv',ht⟩ := (gap_iff (fun _ : Unit => S) () e g).mp hg
  exact ⟨u,v,hu,by omega,hv',hs,ht⟩

/-- Any nonempty subset of the eight copies has a vertex incident to at most
one column that still visits three copies. Only uniqueness of the original
gap crossings is needed in the shortest-arc argument. -/
theorem surviving_polygon_branch {α : Type*} [Nonempty α] (S : α → Finset Copy)
    (uniqueGap : ∀ (i : Copy) (g : Fin 6) (x y : α), crossesCopyGap (S x) i g → crossesCopyGap (S y) i g → x = y)
    (U : Finset Copy) (nonempty : U.Nonempty) :
    ∃ e ∈ U, ∃ x : α, ∀ y, e ∈ S y → 2 < (S y ∩ U).card → y=x := by
  let arc (n : ℕ) := n ≤ 7 ∧ ∃ (a : Copy) (i : ℕ) (x : α), 0 < i ∧ i < n ∧
    a ∈ S x ∩ U ∧ shift a i ∈ S x ∩ U ∧ shift a n ∈ S x ∩ U
  by_cases occ : ∃ n, arc n
  · let n := Nat.find occ
    obtain ⟨hn,a,i,x,hi,hin,hA,hE,hB⟩ := Nat.find_spec occ
    change i < n at hin
    change n ≤ 7 at hn
    let e := shift a i
    refine ⟨e,(Finset.mem_inter.mp hE).2,x,?_⟩
    intro y hey hcount
    obtain ⟨u,v,hu,huv,hv,hU,hV⟩ := three_positions (S y ∩ U) e
      (Finset.mem_inter.mpr ⟨hey,(Finset.mem_inter.mp hE).2⟩) hcount
    have min_arc {m : ℕ} (hm : m < n) : ¬arc m := Nat.find_min occ hm
    have hLow : n-i < v := by
      by_contra! h
      exact min_arc (by omega : v < n) ⟨hv,e,u,y,hu,huv,Finset.mem_inter.mpr ⟨hey,(Finset.mem_inter.mp hE).2⟩,hU,hV⟩
    have hHigh : u < 8-i := by
      by_contra! h
      apply min_arc (by omega : 8-u < n)
      refine ⟨by omega,shift e u,v-u,y,by omega,by omega,hU,?_,?_⟩
      · rwa [shift_add,Nat.add_sub_of_le huv.le]
      · rw [shift_wrap e u (by omega)]
        exact Finset.mem_inter.mpr ⟨hey,(Finset.mem_inter.mp hE).2⟩
    let t := max u (n-i)
    let g : Fin 6 := ⟨t-1,by dsimp [t]; omega⟩
    have gt : g.val+1 = t := by dsimp [g,t]; omega
    apply uniqueGap e g
    · apply (gap_iff S y e g).mpr
      rw [gt]
      exact ⟨hey,⟨u,hu,le_max_left ..,(Finset.mem_inter.mp hU).1⟩,v,by dsimp [t]; omega,hv,(Finset.mem_inter.mp hV).1⟩
    · apply (gap_iff S x e g).mpr
      rw [gt]
      have left : shift e (n-i) = shift a n := by
        change shift (shift a i) (n-i) = _
        rw [shift_add,Nat.add_sub_of_le hin.le]
      have right : shift e (8-i) = a := shift_wrap a i (by omega)
      exact ⟨(Finset.mem_inter.mp hE).1,⟨n-i,by omega,le_max_right ..,left ▸ (Finset.mem_inter.mp hB).1⟩,
        8-i,by dsimp [t]; omega,by omega,right ▸ (Finset.mem_inter.mp hA).1⟩
  · obtain ⟨e,he⟩ := nonempty
    refine ⟨e,he,Classical.ofNonempty,?_⟩
    intro y hey hc
    obtain ⟨u,v,hu,huv,hv,hU,hV⟩ := three_positions _ _ (Finset.mem_inter.mpr ⟨hey,he⟩) hc
    exact (occ ⟨v,hv,e,u,y,hu,huv,Finset.mem_inter.mpr ⟨hey,he⟩,hU,hV⟩).elim

/-- Native minimum patterns have a relative one-branch copy on any nonempty
surviving subset, including subsets formed by removing internally mated slots. -/
theorem first_survivors_probe {f : DerivationTree →₀ ℝ} (w : Fin (2*4*(0+2)) → f.support)
    (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (U : Finset (Fin 8)) (hu : U.Nonempty) :
    ∃ e ∈ U, ∃ x : Quotient p.circle, FirstSurvivingBranch w p U e x := by
  let S := classCopies p.circle (fun a => copyOf a.1)
  obtain ⟨x,_,_⟩ := first_minimum_unique_gap_circle w p hp 0 0
  let : Nonempty (Quotient p.circle) := ⟨x⟩
  exact surviving_polygon_branch S (fun i g _ _ => (first_minimum_unique_gap_circle w p hp i g).unique) U hu

end EllipsoidFitting.Roadmap.ShortCollision
