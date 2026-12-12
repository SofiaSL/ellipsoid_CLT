import roadmap.critical_first_interior_tree_alignment
import roadmap.critical_first_sparse_copy_peeling
import roadmap.critical_first_confined_rows

/-! # Transport of tree interiors across a sparse pair

In a row-sharing target copy an incoming column class reaches only one
tree. On a nonroot source row the incoming row class also reaches only
one target tree. Connectedness of the interior columns therefore gives
one target tree for the entire source interior.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ProfileEscape
open private copy_eq_iff copy_trees_ne from roadmap.critical_first_copy_columns
open private external_of_mates from roadmap.critical_first_confined_rows
open private treeFiber treeFiber_card from roadmap.critical_first_paired_trees

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Sl := FourierSlotOccurrence (T w)
private abbrev slot (k : Pos) (s : Fin (T w k).squares) (c : Fin (T w k).circles)
    (l : Fin ((T w k).index s c)) : Sl w := ⟨⟨k,s,c⟩,l⟩
private abbrev interior (a : Sl w) :=
  a.1.2.2 ≠ (T w a.1.1).left ∧ a.1.2.2 ≠ (T w a.1.1).right

variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)
private noncomputable abbrev tree (a : Sl w) := (W.mate a).1.1

/-- A sparse tree interior wholly exported to a row-sharing copy meets
a single tree of that copy. -/
theorem first_sparse_interior_target_tree (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {k : Pos} {v : Fin 8} (outside : copyOf k ≠ v)
    (shared : (firstExternalSharedClasses p.square v).Nonempty)
    (move : ∀ a : Sl w, a.1.1=k → interior w a → copyOf (tree w p W a)=v) :
    ∃ j, copyOf j=v ∧ ∀ a : Sl w, a.1.1=k → interior w a → tree w p W a=j := by
  let A := copyFirstTree v
  let B := copySecondTree v
  let color := fun c : Fin (T w k).circles => decide (∃ t : Fin (T w A).circles,
    Quotient.mk p.circle ⟨A,t⟩ = Quotient.mk p.circle ⟨k,c⟩)
  have none : firstExternalSharedClasses p.circle v = ∅ := by
    have bd := first_shared_interface_weight w p hp v
    have pos := Finset.card_pos.mpr shared
    exact Finset.card_eq_zero.mp (by omega)
  have bit (s c l) (hi : c ≠ (T w k).left ∧ c ≠ (T w k).right) :
      color c = true ↔ tree w p W (slot w k s c l)=A := by
    change decide _ = true ↔ _
    rw [decide_eq_true_eq]
    let a := slot w k s c l
    have q := W.mate_circle_class a
    constructor
    · rintro ⟨t,ht⟩
      by_contra other
      have atB := ((copy_eq_iff _ _).mp (move a rfl hi)).resolve_left other
      have rep (b : Sl w) (h : b.1.1=B) :
          ∃ u : Fin (T w B).circles, Quotient.mk p.circle ⟨B,u⟩ = Quotient.mk p.circle (slotCircle (ts w) b) := by
        rcases b with ⟨⟨i,r,u⟩,n⟩
        change i=B at h
        subst i
        exact ⟨u,rfl⟩
      obtain ⟨u,hu⟩ := rep (W.mate a) atB
      have both : Quotient.mk p.circle ⟨k,c⟩ ∈ firstExternalSharedClasses p.circle v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨t,ht⟩,⟨u,hu.trans q⟩,⟨k,c⟩,rfl,outside⟩
      exact Finset.notMem_empty _ (none ▸ both)
    · intro h
      have rep (b : Sl w) (h : b.1.1=A) :
          ∃ u : Fin (T w A).circles, Quotient.mk p.circle ⟨A,u⟩ = Quotient.mk p.circle (slotCircle (ts w) b) := by
        rcases b with ⟨⟨i,r,u⟩,n⟩
        change i=A at h
        subst i
        exact ⟨u,rfl⟩
      obtain ⟨u,hu⟩ := rep (W.mate a) h
      exact ⟨u,hu.trans q⟩
  obtain ⟨b,hb⟩ := first_interior_column_color (ts w) k color (by
    intro s ns c d hc hd pc pd
    let a := slot w k s c ⟨0,pc⟩
    let z := slot w k s d ⟨0,pd⟩
    have same : tree w p W z=tree w p W a := by
      by_contra he
      let u := slotSquare (ts w) (W.mate a)
      let t := slotSquare (ts w) (W.mate z)
      have hx := external_of_mates p.square (a:=u) (b:=t) (z:=slotSquare (ts w) a)
        (move a rfl hc) (move z rfl hd) he
        (Quotient.exact ((W.mate_square_class z).trans (W.mate_square_class a).symm)) outside
        (Quotient.exact (W.mate_square_class a).symm)
      exact ns (first_external_class_all_roots w p hp v _ hx (slotSquare (ts w) a) (W.mate_square_class a).symm)
    have cc := bit s c ⟨0,pc⟩ hc
    have dd := bit s d ⟨0,pd⟩ hd
    change color c = true ↔ tree w p W a=A at cc
    change color d = true ↔ tree w p W z=A at dd
    rw [same] at dd
    cases hc' : color c <;> cases hd' : color d <;> simp_all)
  cases b with
  | true =>
    refine ⟨A,(copy_eq_iff _ _).mpr (.inl rfl),?_⟩
    rintro ⟨⟨i,s,c⟩,l⟩ h hi
    change i=k at h
    subst i
    exact (bit s c l hi).mp (hb c hi)
  | false =>
    refine ⟨B,(copy_eq_iff _ _).mpr (.inr rfl),?_⟩
    rintro a ha hi
    obtain ⟨⟨i,s,c⟩,l⟩ := a
    change i=k at ha
    subst i
    refine ((copy_eq_iff _ _).mp (move _ rfl hi)).resolve_left (fun he => ?_)
    exact Bool.false_ne_true ((hb c hi).symm.trans ((bit s c l hi).mpr he))

private abbrev colInterior (q : CircleOccurrence (T w)) :=
  q.2 ≠ (T w q.1).left ∧ q.2 ≠ (T w q.1).right

private theorem fiber_circle (a z : Sl w) (hz : z ∈ treeFiber w p a.1.1 a.1.2.2) :
    slotCircle (ts w) z = slotCircle (ts w) a := by
  rcases a with ⟨⟨i,r,c⟩,n⟩
  rcases z with ⟨⟨j,s,d⟩,m⟩
  obtain ⟨h,key⟩ := (Finset.mem_filter.mp hz).2
  change j=i at h
  subst j
  have hd : d=c := p.circle_injective i d c (Quotient.exact (Finset.mem_singleton.mp key))
  subst d
  rfl

/-- An interior column of a tree supplies two distinct slots. If all its
interior slots go to one target tree, their column cannot be degree one. -/
theorem first_interior_lands_interior {k j : Pos}
    (send : ∀ a : Sl w, a.1.1=k → interior w a → tree w p W a=j)
    (a : Sl w) (ha : a.1.1=k) (hi : interior w a) : interior w (W.mate a) := by
  let b := W.mate a
  let D := treeFiber w p a.1.1 a.1.2.2
  let F := treeFiber w p b.1.1 b.1.2.2
  have sub : D.image W.mate ⊆ F := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    have eq := fiber_circle w p a z hz
    have hin : colInterior w (slotCircle (ts w) z) := eq ▸ (show colInterior w (slotCircle (ts w) a) from hi)
    have hk : z.1.1=k := (congrArg Sigma.fst eq).trans ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(send z hk hin).trans (send a ha hi).symm,Finset.mem_singleton.mpr ?_⟩
    exact (W.mate_circle_class z).trans ((congrArg (Quotient.mk p.circle) eq).trans (W.mate_circle_class a).symm)
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ W.mate.injective] at bound
  change (treeFiber w p a.1.1 a.1.2.2).card ≤ (treeFiber w p b.1.1 b.1.2.2).card at bound
  rw [treeFiber_card,treeFiber_card,ite_eq_right (not_or_intro hi.1 hi.2)] at bound
  by_contra hn
  have boundary : b.1.2.2=(T w b.1.1).left ∨ b.1.2.2=(T w b.1.1).right := by by_contra! hi'; exact hn hi'
  rw [ite_eq_left boundary] at bound
  omega

/-- Every encoded cactus has at least one interior Fourier slot, including
the cost-one cactus. -/
theorem first_exists_interior_slot (k : Pos) : ∃ a : Sl w, a.1.1=k ∧ interior w a := by
  have h : 2 < (T w k).circles := by
    change 2 < (Cactus.encode ((ts w) k)).toShape.circles
    rw [Cactus.encode_circles]
    have := ((ts w) k).cost_pos
    omega
  let c : Fin (T w k).circles := ⟨2,h⟩
  obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated ((ts w) k) c
  exact ⟨slot w k s c ⟨0,Nat.pos_of_ne_zero hs⟩,rfl,
    fun h => (by decide : (2:ℕ)≠0) (congrArg Fin.val h),fun h => (by decide : (2:ℕ)≠1) (congrArg Fin.val h)⟩


private abbrev pos (e : Fin 8) (i : Fin 2) : Pos := finProdFinEquiv (e,i)

private theorem at_copy (e : Fin 8) (i : Fin 2) : copyOf (pos e i)=e := by
  simp [copyOf,pos]

/-- The interior slots of the indicated source tree land on interior
columns in the indicated target tree. -/
def FirstInteriorTreeTransport (k j : Pos) : Prop :=
  ∀ a : Sl w, a.1.1=k → interior w a → tree w p W a=j ∧ interior w (W.mate a)

private theorem sparse_tree_map (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e v : Fin 8} (ne : e≠v) (hv : (firstExternalSharedClasses p.square v).Nonempty)
    (move : ∀ a : Sl w, copyOf a.1.1=e → interior w a → copyOf (tree w p W a)=v) :
    ∃ m : Fin 2 → Fin 2, ∀ i, FirstInteriorTreeTransport w p W (pos e i) (pos v (m i)) := by
  have dest (i : Fin 2) : ∃ l, FirstInteriorTreeTransport w p W (pos e i) (pos v l) := by
    have hk := at_copy e i
    obtain ⟨j,hj,tr⟩ := first_sparse_interior_target_tree w p W hp (fun h => ne (hk.symm.trans h)) hv
      (fun a ha hi => move a ((congrArg copyOf ha).trans hk) hi)
    obtain ⟨⟨d,l⟩,rfl⟩ := finProdFinEquiv.surjective j
    have hv' : d=v := (at_copy d l).symm.trans hj
    subst d
    exact ⟨l,fun a ha hi => ⟨tr a ha hi,first_interior_lands_interior w p W tr a ha hi⟩⟩
  choose m hm using dest
  exact ⟨m,hm⟩

private theorem maps_inverse {e v : Fin 8} {m n : Fin 2 → Fin 2}
    (fw : ∀ i, FirstInteriorTreeTransport w p W (pos e i) (pos v (m i)))
    (bw : ∀ j, FirstInteriorTreeTransport w p W (pos v j) (pos e (n j))) :
    Function.LeftInverse n m := by
  intro i
  obtain ⟨a,ha,hi⟩ := first_exists_interior_slot w (pos e i)
  obtain ⟨hj,hb⟩ := fw i a ha hi
  have hh := (bw (m i) (W.mate a) hj hb).1
  change (W.mate (W.mate a)).1.1=pos e (n (m i)) at hh
  rw [W.mate_involutive,ha] at hh
  exact congrArg Prod.snd (finProdFinEquiv.injective hh.symm)

/-- For two reciprocally exporting sparse copies, the original matching
induces a permutation between their two trees' interiors. -/
theorem first_sparse_tree_permutation (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e v : Fin 8} (ne : e≠v) (he : (firstExternalSharedClasses p.square e).Nonempty)
    (hv : (firstExternalSharedClasses p.square v).Nonempty)
    (fw : ∀ a : Sl w, copyOf a.1.1=e → interior w a → copyOf (tree w p W a)=v)
    (bw : ∀ a : Sl w, copyOf a.1.1=v → interior w a → copyOf (tree w p W a)=e) :
    ∃ m : Equiv.Perm (Fin 2), ∀ i, FirstInteriorTreeTransport w p W (pos e i) (pos v (m i)) ∧
      FirstInteriorTreeTransport w p W (pos v (m i)) (pos e i) := by
  obtain ⟨m,hm⟩ := sparse_tree_map w p W hp ne hv fw
  obtain ⟨n,hn⟩ := sparse_tree_map w p W hp ne.symm he bw
  have left := maps_inverse w p W hm hn
  have right := maps_inverse w p W hn hm
  refine ⟨⟨m,n,left,right⟩,fun i => ⟨hm i,?_⟩⟩
  change FirstInteriorTreeTransport w p W (pos v (m i)) (pos e i)
  have hh := hn (m i)
  rw [left i] at hh
  exact hh

/-- For a copy with an external shared row, failure of the dense condition
forces every interior slot to export. -/
theorem first_sparse_of_not_dense (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e : Fin 8} (he : (firstExternalSharedClasses p.square e).Nonempty) (nd : ¬ FirstDenseCopy w p W e) :
    FirstSparseCopy w p W e := by
  obtain ⟨b,mode,card⟩ := first_external_row_copy_interiors w p hp e he W
  have hb : b≠true := fun ht => nd ((first_dense_iff_two_root_exports w p W hp he).mpr (by simpa [ht] using card))
  exact fun a ha hi stays => hb ((mode a ha hi).mp stays)

open private root_name from roadmap.critical_first_root_partners

/-- A nondense row-sharing copy with a single surviving branch has a
reciprocal partner whose two interiors match its own by a permutation.
The roots on each matched pair have the same original row class. -/
theorem first_sparse_branch_tree_matching (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {J : Finset (Fin 8)} {e : Fin 8} (he : e ∈ J) (closed : FirstSurvivingCopies w p W J)
    {x : Quotient p.circle} (hx : FirstSurvivingBranch w p J e x)
    {y : Quotient p.square} (hy : y ∈ firstExternalSharedClasses p.square e) (nd : ¬ FirstDenseCopy w p W e) :
    ∃ v ∈ J, v≠e ∧ ∃ m : Equiv.Perm (Fin 2), ∀ i,
      p.square.r ⟨pos e i,encodedRootRow (ts w) (pos e i)⟩
        ⟨pos v (m i),encodedRootRow (ts w) (pos v (m i))⟩ ∧
      FirstInteriorTreeTransport w p W (pos e i) (pos v (m i)) ∧
      FirstInteriorTreeTransport w p W (pos v (m i)) (pos e i) := by
  obtain ⟨v,hv,ne,hyv,dense,fw,bw⟩ := first_shared_surviving_branch_reciprocal w p W hp he closed hx hy
  have sp := first_sparse_of_not_dense w p W hp ⟨_,hy⟩ nd
  have sp' := first_sparse_of_not_dense w p W hp ⟨_,hyv⟩ (fun h => nd (dense.mpr h))
  obtain ⟨m,hm⟩ := first_sparse_tree_permutation w p W hp ne.symm ⟨_,hy⟩ ⟨_,hyv⟩
    (fun a ha hi => fw a ha (sp a ha hi)) (fun a ha hi => bw a ha (sp' a ha hi))
  exact ⟨v,hv,ne,m,fun i => ⟨Quotient.exact ((root_name w p hp hy _ (at_copy e i)).trans
    (root_name w p hp hyv _ (at_copy v (m i))).symm),hm i⟩⟩

/-- In any fixed reciprocal pair, an externally shared root and a nondense
source force two original shape isomorphisms, up to a permutation of the
two target trees. Every nonboundary column and every row is aligned in the
original pattern. -/
theorem first_sparse_reciprocal_alignments (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e v : Fin 8} (ne : v≠e) (shared : (firstExternalSharedClasses p.square e).Nonempty)
    (nd : ¬ FirstDenseCopy w p W e)
    (fw : ∀ a : Sl w, copyOf a.1.1=e → copyOf (tree w p W a)≠e → copyOf (tree w p W a)=v)
    (bw : ∀ a : Sl w, copyOf a.1.1=v → copyOf (tree w p W a)≠v → copyOf (tree w p W a)=e) :
    ∃ m : Equiv.Perm (Fin 2), ∀ i, ∃ E, FirstSparseAlignment (ts w) p (pos e i) (pos v (m i)) E := by
  obtain ⟨y,hy⟩ := shared
  obtain ⟨u,_,support,hyu,balance⟩ := first_shared_root_partner w p hp W hy
  let a := criticalLeftBoundarySlot (ts w) (copyFirstTree e)
  have ha : copyOf a.1.1=e := at_copy e 0
  have out : copyOf (tree w p W a)≠e := (first_external_row_boundary_mates w p hp e ⟨_,hy⟩ W).2.1
  have hu := first_shared_root_export_to_partner w p W hp hy support a ha rfl out
  have heq : u=v := hu.symm.trans (fw a ha out)
  rw [heq] at hyu balance
  have snd : ¬ FirstDenseCopy w p W v := fun dense => nd ((first_dense_iff_two_root_exports w p W hp ⟨y,hy⟩).mpr
    (balance.trans ((first_dense_iff_two_root_exports w p W hp ⟨y,hyu⟩).mp dense)))
  have sp := first_sparse_of_not_dense w p W hp ⟨y,hy⟩ nd
  have sp' := first_sparse_of_not_dense w p W hp ⟨y,hyu⟩ snd
  obtain ⟨m,hm⟩ := first_sparse_tree_permutation w p W hp ne.symm ⟨y,hy⟩ ⟨y,hyu⟩
    (fun z hz hi => fw z hz (sp z hz hi)) (fun z hz hi => bw z hz (sp' z hz hi))
  exact ⟨m,fun i => first_interior_tree_alignment (ts w) p W _ _ (Quotient.exact
    ((root_name w p hp hy _ (at_copy e i)).trans (root_name w p hp hyu _ (at_copy v (m i))).symm)) (hm i).1⟩

end EllipsoidFitting.Roadmap.ShortCollision
