import graph.vertical.root.pair.source.geometry
import proof.wrap_traversal
import proof.lift.pattern_traversal
import graph.vertical.root.pair.generated.continuation_ledger
import proof.geometric.word_traversal
import proof.lift.pattern_order

/-!
# Horizontal source

This module collects the following parts, each in its own section:

- `horizontal_source_geometry`
- `horizontal_source_branch_weight`
-/

/-! ## `horizontal_source_geometry` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord

private inductive Steps (τ : BipartiteShape) (root : τ.Vertex) : ℕ → τ.Vertex → Prop
  | nil : Steps τ root 0 root
  | cons {n x} (h : Steps τ root n x) {y} (hxy : τ.Adjacent x y) :
      Steps τ root (n+1) y

private theorem steps_exists {τ : BipartiteShape} {root x : τ.Vertex}
    (h : Relation.ReflTransGen τ.Adjacent root x) : ∃ n, Steps τ root n x := by
  induction h with
  | refl => exact ⟨0,.nil⟩
  | tail h hxy ih => obtain ⟨n,hn⟩ := ih; exact ⟨n+1,.cons hn hxy⟩

private noncomputable def distance (τ : BipartiteShape) (root : τ.Vertex)
    (hc : ∀x,Relation.ReflTransGen τ.Adjacent root x) (x : τ.Vertex) : ℕ :=
  Nat.find (steps_exists (hc x))

private theorem distance_parent (τ : BipartiteShape) (root : τ.Vertex)
    (hc : ∀x,Relation.ReflTransGen τ.Adjacent root x) {x : τ.Vertex} (hx : x≠root) :
    ∃ y,τ.Adjacent y x ∧ distance τ root hc y < distance τ root hc x := by
  have hs := Nat.find_spec (steps_exists (hc x))
  change Steps τ root (distance τ root hc x) x at hs
  have hi {k : ℕ} {z : τ.Vertex} (hs : Steps τ root k z) (hz : z≠root) :
      ∃ n y,Steps τ root n y ∧ τ.Adjacent y z ∧ n< k := by
    cases hs with
    | nil => exact (hz rfl).elim
    | cons h hxy => exact ⟨_,_,h,hxy,by omega⟩
  obtain ⟨n,y,hy,hyx,hn⟩ := hi hs hx
  exact ⟨y,hyx,(Nat.find_min' (steps_exists (hc y)) hy).trans_lt hn⟩

/-- A connected active graph has a traversal with exactly one root. The injective rank orders
vertices by graph distance, breaking ties by the finite vertex enumeration. -/
noncomputable def connectedTraversal (τ : BipartiteShape) (root : τ.Vertex)
    (hc : ∀x,Relation.ReflTransGen τ.Adjacent root x) : Traversal τ := by
  let e := Fintype.equivFin τ.Vertex
  let n := Fintype.card τ.Vertex
  let rank := fun x => distance τ root hc x*n+(e x).val
  let parent := fun x => if hx : x=root then root else (distance_parent τ root hc hx).choose
  refine ⟨{root},rank,?_,parent,?_,?_⟩
  · intro x y hxy
    have hx := (e x).isLt
    have hy := (e y).isLt
    have he := congrArg (fun z => z%n) hxy
    dsimp [rank] at he
    simp only [Nat.mul_add_mod_self_right] at he
    have hxmod : (e x).val%n=(e x).val := Nat.mod_eq_of_lt hx
    have hymod : (e y).val%n=(e y).val := Nat.mod_eq_of_lt hy
    rw [hxmod,hymod] at he
    exact e.injective (Fin.ext he)
  · intro x hx
    have hne : x≠root := by simpa using hx
    simp only [parent,dite_eq_right hne]
    exact (distance_parent τ root hc hne).choose_spec.1
  · intro x hx
    have hne : x≠root := by simpa using hx
    have hlt := (distance_parent τ root hc hne).choose_spec.2
    have hp := (e ((distance_parent τ root hc hne).choose)).isLt
    have hx' := (e x).isLt
    simp only [parent,dite_eq_right hne,rank]
    have hm := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
    dsimp [n] at *
    nlinarith

@[simp] theorem connectedTraversal_roots_card (τ : BipartiteShape) (root : τ.Vertex)
    (hc : ∀x,Relation.ReflTransGen τ.Adjacent root x) :
    (connectedTraversal τ root hc).roots.card=1 := by
  simp [connectedTraversal]

/-- The coarse exception cost depends only on the original source size. -/
theorem exceptionalCount_le_vertexCount {τ : BipartiteShape} (T : Traversal τ) :
    T.exceptionalCount ≤ τ.vertexCount := by
  exact (Finset.card_filter_le _ _).trans_eq (by
    simp [BipartiteShape.vertexCount,BipartiteShape.Vertex])

/-- Translate the active-graph notion of connectivity into the circle walk used by word bounds. -/
theorem reach_of_connected {τ : BipartiteShape}
    (hc : ∀x,Relation.ReflTransGen τ.Adjacent (Sum.inr τ.left) x)
    (c : Fin τ.circles) : Reach τ c := by
  have hi (x : τ.Vertex) (hx : Relation.ReflTransGen τ.Adjacent (Sum.inr τ.left) x) :
      Sum.elim (fun s => ∃c,Reach τ c ∧ 0<τ.index s c) (Reach τ) x := by
    induction hx with
    | refl => exact Reach.base
    | @tail x y hx hxy ih =>
      rcases x with s | c <;> rcases y with t | e
      · exact hxy.elim
      · obtain ⟨c,hc,hsc⟩ := ih; exact Reach.step s hc hsc (Nat.pos_of_ne_zero hxy)
      · exact ⟨c,ih,Nat.pos_of_ne_zero hxy⟩
      · exact hxy.elim
  exact hi (.inr c) (hc _)

theorem activeDegree_inl_le (τ : BipartiteShape) (s : Fin τ.squares) :
    activeDegree τ (.inl s) ≤ ∑ c,τ.index s c := by
  classical
  unfold activeDegree
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_sum_type]
  have hz : (∑ a : Fin τ.squares,if τ.Adjacent (.inl s) (.inl a) then (1:ℕ) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (by exact fun h => h)
  rw [hz,zero_add]
  apply Finset.sum_le_sum
  intro c _
  split_ifs with hc
  · exact Nat.pos_of_ne_zero hc
  · exact Nat.zero_le _

theorem activeDegree_inr_le (τ : BipartiteShape) (c : Fin τ.circles) :
    activeDegree τ (.inr c) ≤ ∑ s,τ.index s c := by
  classical
  unfold activeDegree
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_sum_type]
  have hz : (∑ a : Fin τ.circles,if τ.Adjacent (.inr c) (.inr a) then (1:ℕ) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (by exact fun h => h)
  rw [hz,add_zero]
  apply Finset.sum_le_sum
  intro s _
  split_ifs with hs
  · exact Nat.pos_of_ne_zero hs
  · exact Nat.zero_le _

end EllipsoidFitting.Graph.GeometricWord

namespace EllipsoidFitting.Graph.HorizontalSpaceSupport
open GeometricWord

/-- Every horizontal source retains the original first/second Hermite modes. -/
theorem ProperHorizontalShape.boundedIndex {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    τ.BoundedIndex := by
  obtain ⟨j,hj,ts,hp,rfl⟩ := hτ
  apply FramedShape.chain_boundedIndex
  intro σ hσ
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hσ
  exact Cactus.encode_boundedIndex _

theorem ProperHorizontalShape.row_sum {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (s : Fin τ.toShape.squares) : (∑c,τ.toShape.index s c)=4 :=
  InitialWrapHermite.degreeFourRows_of_horizontalShape hτ s s.isLt

theorem ProperHorizontalShape.column_sum {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (c : Fin τ.toShape.circles) :
    (∑s,τ.toShape.index s c)=if c.val<2 then 1 else 2 := by
  calc
    (∑s,τ.toShape.index s c)=τ.column c.val := by
      apply Finset.sum_congr rfl
      intro s _
      exact (ite_eq_left (show s.val<τ.squares ∧ c.val<τ.interior+2 from ⟨s.isLt,c.isLt⟩)).symm
    _ = _ := by
      rw [InitialRootedWick.horizontal_source_regularColumns hτ c]
      rw [ite_eq_left (show c.val<τ.interior+2 from c.isLt)]


theorem ProperHorizontalShape.admissible {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    GeometricWord.Admissible τ.toShape := by
  refine ⟨?_,?_,reach_of_connected (InitialRootedWick.horizontal_source_connected hτ) _⟩
  · intro s
    have hpos : 0<∑c,τ.toShape.index s c := by rw [hτ.row_sum]; omega
    obtain ⟨c,_,hc⟩ := Finset.sum_pos_iff.mp hpos
    exact ⟨c,hc.ne'⟩
  · intro c
    have hpos : 0<∑s,τ.toShape.index s c := by rw [hτ.column_sum]; split_ifs <;> omega
    obtain ⟨s,_,hs⟩ := Finset.sum_pos_iff.mp hpos
    exact ⟨s,hs.ne'⟩

theorem ProperHorizontalShape.activeDegree_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (x : τ.toShape.Vertex) : activeDegree τ.toShape x≤4 := by
  rcases x with s | c
  · exact (activeDegree_inl_le _ _).trans_eq (hτ.row_sum s)
  · apply (activeDegree_inr_le _ _).trans
    rw [hτ.column_sum]
    split_ifs <;> omega

/-- The traversal starts from the original left port. Its root cost is uniform over sources. -/
noncomputable def ProperHorizontalShape.traversal {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    Traversal τ.toShape :=
  connectedTraversal τ.toShape (.inr τ.toShape.left)
    (InitialRootedWick.horizontal_source_connected hτ)

@[simp] theorem ProperHorizontalShape.traversal_roots_card {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) : hτ.traversal.roots.card=1 :=
  connectedTraversal_roots_card _ _ _

theorem ProperHorizontalShape.traversal_exceptionalCount_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) : hτ.traversal.exceptionalCount≤τ.toShape.vertexCount :=
  exceptionalCount_le_vertexCount _

theorem ProperHorizontalShape.twiceExponent {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    GeometricWord.twiceExponent τ.toShape=0 := by
  have hb := VerticalRootPairGramWick.properHorizontalShape_balanced hτ
  have hi : GeometricWord.totalIndex τ.toShape=4*τ.squares := by
    unfold GeometricWord.totalIndex
    simp_rw [hτ.row_sum]
    change (∑ _ : Fin τ.squares, (4:ℕ))=4*τ.squares
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  unfold GeometricWord.twiceExponent
  rw [hi]
  simp only [FramedShape.toShape_squares,FramedShape.toShape_circles]
  unfold FramedShape.Balanced at hb
  omega

end EllipsoidFitting.Graph.HorizontalSpaceSupport

end

/-! ## `horizontal_source_branch_weight` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted

/-- A branching bound at one vertex uses that vertex's degree, without increasing the
collision-loss degree parameter for every other vertex. -/
theorem branching_le_factorial_of_degree {σ : BipartiteShape} (T : Traversal σ)
    (x : σ.Vertex) {D : ℕ} (hx : activeDegree σ x≤ D) : T.branching x≤ D.factorial := by
  have hcl := T.childCount_le_laterDegree x
  have h : T.branching x≤(T.laterDegree x).factorial := by
    unfold Traversal.branching
    rw [← Nat.factorial_mul_descFactorial hcl]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  exact h.trans (Nat.factorial_le ((T.laterDegree_le_activeDegree x).trans hx))

/-- Cost twelve suffices at every exceptional vertex of a regular cactus traversal. -/
theorem branching_le_twelve {σ : BipartiteShape} (T : Traversal σ)
    (hs : ∀s,activeDegree σ (.inl s)≤4) (hc : ∀c,activeDegree σ (.inr c)≤2)
    (x : σ.Vertex) : T.branching x≤12*(if x.isLeft then 2 else 1) := by
  rcases x with s | c
  · exact (branching_le_factorial_of_degree T _ (hs s)).trans (by norm_num)
  · exact (branching_le_factorial_of_degree T _ (hc c)).trans (by norm_num)

noncomputable def exceptionalWeights {σ : BipartiteShape} (T : Traversal σ)
    (hbranch : ∀x,T.branching x≤12*(if x.isLeft then 2 else 1)) : BranchWeights T where
  weight x := if T.IsExceptional x then 12 else 1
  positive x := by split_ifs <;> omega
  branching_le x := by
    by_cases hx : T.IsExceptional x
    · simpa only [hx,ite_true] using hbranch x
    · simp only [hx,ite_false,one_mul]
      rcases x with s | c
      · have h : ¬2< T.branching (.inl s) := hx
        simpa using Nat.le_of_not_lt h
      · have h : ¬1< T.branching (.inr c) := hx
        simpa using Nat.le_of_not_lt h

@[simp] theorem exceptionalWeights_factor {σ : BipartiteShape} (T : Traversal σ)
    (hbranch : ∀x,T.branching x≤12*(if x.isLeft then 2 else 1)) :
    (exceptionalWeights T hbranch).factor=12^T.exceptionalCount := by
  unfold BranchWeights.factor exceptionalWeights Traversal.exceptionalCount
  rw [← Finset.prod_filter,Finset.prod_const]

/-- A local graph surgery pays its large factorial only at the touched vertices. -/
noncomputable def localWeights {σ : BipartiteShape} (T : Traversal σ) (B : Finset σ.Vertex)
    {D : ℕ} (hd : ∀x,activeDegree σ x≤ D)
    (hbranch : ∀x,x∉B → T.branching x≤12*(if x.isLeft then 2 else 1)) : BranchWeights T where
  weight x := if T.IsExceptional x then (if x∈B then D.factorial else 12) else 1
  positive x := by split_ifs <;> first | exact Nat.factorial_pos _ | omega
  branching_le x := by
    by_cases he : T.IsExceptional x
    · simp only [he,ite_true]
      by_cases hx : x∈B
      · rw [ite_eq_left hx]
        apply (T.branching_le_factorial hd x).trans
        exact Nat.le_mul_of_pos_right _ (by split_ifs <;> omega)
      · rw [ite_eq_right hx]
        exact hbranch x hx
    · simp only [he,ite_false,one_mul]
      rcases x with s | c
      · have h : ¬2< T.branching (.inl s) := he
        simpa using Nat.le_of_not_lt h
      · have h : ¬1< T.branching (.inr c) := he
        simpa using Nat.le_of_not_lt h

theorem localWeights_factor_le {σ : BipartiteShape} (T : Traversal σ) (B : Finset σ.Vertex)
    {D : ℕ} (hd : ∀x,activeDegree σ x≤ D)
    (hbranch : ∀x,x∉B → T.branching x≤12*(if x.isLeft then 2 else 1)) :
    (localWeights T B hd hbranch).factor ≤ 12^T.exceptionalCount*D.factorial^B.card := by
  unfold BranchWeights.factor
  calc _ ≤ ∏x,((if T.IsExceptional x then (12:ℕ) else 1)*
      (if x∈B then D.factorial else 1)) := by
        apply Finset.prod_le_prod
        intro x _
        dsimp [localWeights]
        have hp := Nat.factorial_pos D
        split_ifs <;> omega
    _ = _ := by
      rw [Finset.prod_mul_distrib,← Finset.prod_filter,← Finset.prod_filter]
      simp [Traversal.exceptionalCount]

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

namespace EllipsoidFitting.Graph.FramedShape
open GeometricWord GeometricWord.BranchWeighted

theorem row_activeDegree_le {τ : FramedShape} (hrow : τ.DegreeFourRows)
    (s : Fin τ.toShape.squares) : activeDegree τ.toShape (.inl s)≤4 :=
  (activeDegree_inl_le _ _).trans_eq (hrow s s.isLt)

theorem column_activeDegree_le {τ : FramedShape} (hcol : τ.RegularColumns)
    (c : Fin τ.toShape.circles) : activeDegree τ.toShape (.inr c)≤2 := by
  apply (activeDegree_inr_le _ _).trans
  have he : (∑s,τ.toShape.index s c)=τ.column c.val := by
    apply Finset.sum_congr rfl
    intro s _
    exact (ite_eq_left (show s.val<τ.squares ∧ c.val<τ.interior+2 from ⟨s.isLt,c.isLt⟩)).symm
  rw [he,hcol]
  split_ifs <;> omega

theorem branching_le_twelve {τ : FramedShape} (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (T : Traversal τ.toShape) (x : τ.toShape.Vertex) :
    T.branching x≤12*(if x.isLeft then 2 else 1) :=
  BranchWeighted.branching_le_twelve T (row_activeDegree_le hrow)
    (column_activeDegree_le hcol) x

/-- The exact second-Hermite modes cost at most four per source row. -/
theorem hermiteFactorialWeight_le {τ : FramedShape} (hrow : τ.DegreeFourRows)
    (hidx : τ.BoundedIndex) : hermiteFactorialWeight τ.toShape≤4^τ.squares := by
  have hrow' (s : Fin τ.toShape.squares) :
      (∏c,(τ.toShape.index s c).factorial)≤4 := by
    have hi (c : Fin τ.toShape.circles) :
        (τ.toShape.index s c).factorial≤2^(τ.toShape.index s c/2) := by
      have h := hidx s c
      have hle : τ.toShape.index s c≤2 := h
      interval_cases he : τ.toShape.index s c <;> norm_num
    have hsum : (∑c,τ.toShape.index s c/2)≤2 := by
      have hn : 2*(∑c,τ.toShape.index s c/2)≤∑c,τ.toShape.index s c := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun c _ => by omega
      have he : (∑c,τ.toShape.index s c)=4 := hrow s s.isLt
      omega
    calc (∏c,(τ.toShape.index s c).factorial)≤∏c,2^(τ.toShape.index s c/2) :=
        Finset.prod_le_prod fun c _ => hi c
      _ = 2^(∑c,τ.toShape.index s c/2) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2^2 := Nat.pow_le_pow_right (by omega) hsum
      _ = 4 := by norm_num
  unfold hermiteFactorialWeight
  calc (∏s,∏c,(τ.toShape.index s c).factorial)≤∏ _s : Fin τ.squares,4 :=
      Finset.prod_le_prod fun s _ => hrow' s
    _ = _ := by simp

end EllipsoidFitting.Graph.FramedShape

namespace EllipsoidFitting.Graph.HorizontalSpaceSupport
open GeometricWord GeometricWord.BranchWeighted

noncomputable def ProperHorizontalShape.stemWeights {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (k : ℕ) :
    BranchWeights (stemTraversal τ hτ.traversal k) :=
  exceptionalWeights _ (FramedShape.branching_le_twelve
    (FramedShape.stem_degreeFourRows k (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ))
    (FramedShape.stem_regularColumns k (InitialRootedWick.horizontal_source_regularColumns hτ)) _)

theorem ProperHorizontalShape.stemWeights_factor_le {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (k : ℕ) :
    (hτ.stemWeights k).factor≤12^(τ.toShape.vertexCount+2) := by
  unfold ProperHorizontalShape.stemWeights
  rw [exceptionalWeights_factor]
  exact Nat.pow_le_pow_right (by omega) ((stemTraversal_exceptionalCount_le _ _ _).trans
    (Nat.add_le_add_right hτ.traversal_exceptionalCount_le _))

end EllipsoidFitting.Graph.HorizontalSpaceSupport

namespace EllipsoidFitting.Graph.PatternExpansion
open GeometricWord GeometricWord.BranchWeighted

/-- Outside the literal touched set, the local surgery cannot increase a vertex's branching. -/
theorem termTraversal_branching_le_twelve {τ : FramedShape}
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (T : Traversal τ.toShape)
    (π : Pattern τ.toShape) (b : Fin 4→ Bool)
    (x : (termShape τ.toShape π b).Vertex) (hx : x∉touched τ.toShape π b) :
    (termTraversal τ.toShape T π b).branching x≤12*(if x.isLeft then 2 else 1) := by
  let e := termTransfer τ.toShape π b
  obtain ⟨N,hN⟩ : ∃N,termTraversal τ.toShape T π b=T.transfer e N := ⟨_,rfl⟩
  have hnc : x∉e.changed := fun hh => hx (termTransfer_changed_subset _ _ _ hh)
  obtain ⟨⟨v,hv⟩,-⟩ := e.not_changed hnc
  rw [hN]
  have hb := Traversal.branching_le_of_le T (T.transfer e N)
    (e.laterDegree_transfer_le T N hnc hv) (e.childCount_transfer_le T N hnc hv)
  have hk := e.old_kind x v hv
  apply hb.trans
  simpa only [hk] using FramedShape.branching_le_twelve hrow hcol T v

noncomputable def termWeights {τ : FramedShape}
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (T : Traversal τ.toShape)
    (π : Pattern τ.toShape) (b : Fin 4→ Bool) :
    BranchWeights (termTraversal τ.toShape T π b) :=
  localWeights _ (touched τ.toShape π b)
    (termShape_activeDegree_le τ.toShape (fun x => by
      rcases x with s | c
      · exact FramedShape.row_activeDegree_le hrow s
      · exact (FramedShape.column_activeDegree_le hcol c).trans (by omega)) π b)
    (termTraversal_branching_le_twelve hrow hcol T π b)

theorem termWeights_factor_le {τ : FramedShape}
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (T : Traversal τ.toShape)
    (π : Pattern τ.toShape) (b : Fin 4→ Bool) :
    (termWeights hrow hcol T π b).factor ≤
      12^(T.exceptionalCount+5)*Nat.factorial 8^5 := by
  unfold termWeights
  apply (localWeights_factor_le _ _ _ _).trans
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (by omega) (termTraversal_exceptionalCount_le _ _ _ _)
  · exact Nat.pow_le_pow_right (Nat.factorial_pos _) (card_touched_le _ _ _)

end EllipsoidFitting.Graph.PatternExpansion

end
