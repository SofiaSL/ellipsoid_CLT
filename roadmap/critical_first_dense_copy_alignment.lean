import roadmap.critical_first_shared_copy_peeling
import roadmap.critical_first_external_row

/-! # Tree isomorphisms when a copy exports only its outer boundaries

With all nonboundary slots matched internally, join the two outer columns
in a two-tree trace. Each original incidence embeds with its multiplicity;
the added outer incidences are both the root's unique index-one boundary.
This gives a reversal aligning the original rows and every other column.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ProfileEscape
open private copy_eq_iff copy_trees_ne next_first seam_mem from roadmap.critical_first_copy_columns
open private left_ne_right from roadmap.critical_confined_block_reversal
open private first_prev second_next from roadmap.critical_first_external_row

private abbrev Pos := Fin 16
private abbrev A := copyFirstTree
private abbrev B := copySecondTree

/-- A reversed isomorphism aligns every row and every column except the first
tree's outer boundary. The exceptional boundary maps to the second outer boundary. -/
def FirstDenseAlignment (ts : Pos → DerivationTree) (p : TraceOverlapPattern (Shapes ts)) (e : Fin 8)
    (E : BipartiteShape.Iso (Shapes ts (A e)).transpose (Shapes ts (B e))) : Prop :=
  (∀ r, p.square.r ⟨A e,r⟩ ⟨B e,E.square r⟩) ∧
    ∀ c, c ≠ (Shapes ts (A e)).left → p.circle.r ⟨A e,c⟩ ⟨B e,E.circle c⟩

variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)

/-- Each Fourier slot except the two outward boundary slots mates within
the copy. An internal pair at an outer boundary is allowed by the predicate. -/
def FirstDenseCopyOn (trees : Pos → DerivationTree) (pattern : TraceOverlapPattern (Shapes trees))
    (witness : OverlapWickWitness pattern) (e : Fin 8) : Prop :=
  (∀ (r : Fin (Shapes trees (A e)).squares) (c : Fin (Shapes trees (A e)).circles) (n : Fin ((Shapes trees (A e)).index r c)),
    c ≠ (Shapes trees (A e)).left → copyOf (q:=4) (witness.mate ⟨⟨A e,r,c⟩,n⟩).1.1 = e) ∧
  ∀ (r : Fin (Shapes trees (B e)).squares) (c : Fin (Shapes trees (B e)).circles) (n : Fin ((Shapes trees (B e)).index r c)),
    c ≠ (Shapes trees (B e)).right → copyOf (q:=4) (witness.mate ⟨⟨B e,r,c⟩,n⟩).1.1 = e

abbrev FirstDenseCopy := FirstDenseCopyOn (ts w) p W

private abbrev pos (e : Fin 8) (a : Fin 2) : Pos := finProdFinEquiv (e,a)
private abbrev localTrees (e : Fin 8) := ts w ∘ pos e
private abbrev localShapes (e : Fin 8) := Shapes (localTrees w e)
private abbrev outer (e : Fin 8) (i : Fin 2) : Fin (localShapes w e i).circles :=
  if i=0 then (localShapes w e i).left else (localShapes w e i).right

private noncomputable def markedName {α β : Type*} (key : α → β) (out c : α) : Option β :=
  if c=out then none else some (key c)

private theorem marked_self {α β : Type*} (key : α → β) (out : α) : markedName key out out = none := by
  simp [markedName]

private theorem marked_other {α β : Type*} (key : α → β) {out c : α} (h : c≠out) :
    markedName key out c = some (key c) := by simp [markedName,h]

private theorem marked_injective {α β : Type*} (key : α → β) (hk : Function.Injective key) (out : α) :
    Function.Injective (markedName key out) := by
  intro a b h
  by_cases ha : a=out
  · subst a
    by_contra hn
    rw [marked_self,marked_other key (Ne.symm hn)] at h
    contradiction
  · by_cases hb : b=out
    · subst b
      rw [marked_self,marked_other key ha] at h
      contradiction
    · rw [marked_other key ha,marked_other key hb] at h
      exact hk (Option.some.inj h)

private def key (k : Pos) (c : Fin (T w k).circles) := Quotient.mk p.circle ⟨k,c⟩

private noncomputable def columnTag (e : Fin 8) (a : CircleOccurrence (localShapes w e)) :=
  markedName (key w p (pos e a.1)) (outer w e a.1) a.2

private theorem tag_first (e : Fin 8) (c : Fin (T w (A e)).circles) :
    columnTag w p e ⟨0,c⟩ = markedName (key w p (A e)) (T w (A e)).left c := by
  have h : outer w e 0 = (T w (A e)).left := by simp only [outer,ite_true]; rfl
  exact congrArg (fun t => markedName (key w p (A e)) t c) h

private theorem tag_second (e : Fin 8) (c : Fin (T w (B e)).circles) :
    columnTag w p e ⟨1,c⟩ = markedName (key w p (B e)) (T w (B e)).right c := by
  have h : outer w e 1 = (T w (B e)).right := by simp only [outer,one_ne_zero,ite_false]; rfl
  exact congrArg (fun t => markedName (key w p (B e)) t c) h

private noncomputable def jointPattern (e : Fin 8) : TraceOverlapPattern (localShapes w e) where
  square := Setoid.comap (fun a : SquareOccurrence (localShapes w e) => (⟨pos e a.1,a.2⟩ : SquareOccurrence (T w))) p.square
  circle := Setoid.ker (columnTag w p e)
  square_injective _ _ _ h := p.square_injective _ _ _ h
  circle_injective j a b h := marked_injective _ (fun x y eq => p.circle_injective (pos e j) x y (Quotient.exact eq))
    (outer w e j) h
  trace_boundary j := by
    fin_cases j
    · change columnTag w p e ⟨0,(T w (A e)).right⟩ = columnTag w p e ⟨1,(T w (B e)).left⟩
      rw [tag_first,tag_second,marked_other _ (left_ne_right ((ts w) (A e))).symm,marked_other _ (left_ne_right ((ts w) (B e)))]
      exact congrArg some (Quotient.sound (Finset.mem_filter.mp (seam_mem p e)).2)
    · change columnTag w p e ⟨1,(T w (B e)).right⟩ = columnTag w p e ⟨0,(T w (A e)).left⟩
      exact (tag_second w p e _).trans ((marked_self _ _).trans ((tag_first w p e _).trans (marked_self _ _)).symm)

private theorem target_outer_disjoint (e : Fin 8) (noext : firstExternalSharedClasses p.circle e = ∅)
    (c : Fin (T w (A e)).circles) :
    ¬ p.circle.r ⟨A e,c⟩ ⟨B e,(T w (B e)).right⟩ := by
  intro h
  have seam := p.trace_boundary (B e)
  have hmem : Quotient.mk p.circle ⟨B e,(T w (B e)).right⟩ ∈ firstExternalSharedClasses p.circle e :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,Quotient.sound h⟩,⟨_,rfl⟩,
      ⟨nextIndex (B e),(T w (nextIndex (B e))).left⟩,(Quotient.sound seam).symm,second_next e⟩
  exact Finset.notMem_empty _ (noext ▸ hmem)

/-- A copy with an externally shared row and no exports away from its two outer
boundary slots has a reversed tree isomorphism preserving all original row
classes and all original column classes except the two outer names. -/
theorem first_dense_copy_alignment
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (e : Fin 8)
    (hex : (firstExternalSharedClasses p.square e).Nonempty) (dense : FirstDenseCopy w p W e) :
    ∃ E, FirstDenseAlignment (ts w) p e E := by
  let i := A e
  let j := B e
  let q := jointPattern w p e
  let L := localTrees w e
  have hroot : p.square.r ⟨j,encodedRootRow (ts w) j⟩ ⟨i,encodedRootRow (ts w) i⟩ := by
    obtain ⟨x,hx⟩ := hex
    obtain ⟨h₁,h₂⟩ := first_external_shared_roots w p hp e x hx
    exact Quotient.exact (h₂.trans h₁.symm)
  have noext : firstExternalSharedClasses p.circle e = ∅ := by
    have bound := first_shared_interface_weight w p hp e
    have pos := Finset.card_pos.mpr hex
    exact Finset.card_eq_zero.mp (by omega)
  have embed (b : Fin (T w i).squares) (c : Fin (T w i).circles) (hc : 0 < (T w i).index b c) :
      ∃ u v, (T w i).index b c ≤ (T w j).index u v ∧
        Quotient.mk q.square ⟨1,u⟩ = Quotient.mk q.square ⟨0,b⟩ ∧
        Quotient.mk q.circle ⟨1,v⟩ = Quotient.mk q.circle ⟨0,c⟩ := by
    by_cases outerC : c = (T w i).left
    · subst c
      have hi := encoded_boundary_circle_index (ts w) i _ (Or.inl rfl) b
      have hb : b=encodedRootRow (ts w) i := by by_contra h; rw [hi,ite_eq_right h] at hc; omega
      subst b
      have hj := encoded_boundary_circle_index (ts w) j _ (Or.inr rfl) (encodedRootRow (ts w) j)
      refine ⟨encodedRootRow (ts w) j,(T w j).right,?_,Quotient.sound hroot,Quotient.sound ?_⟩
      · exact (hi.trans hj.symm).le
      · change columnTag w p e ⟨1,(T w j).right⟩ = columnTag w p e ⟨0,(T w i).left⟩
        exact (tag_second w p e _).trans ((marked_self _ _).trans ((tag_first w p e _).trans (marked_self _ _)).symm)
    · have send (n : Fin ((T w i).index b c)) : (W.mate ⟨⟨i,b,c⟩,n⟩).1.1 = j :=
        ((copy_eq_iff _ e).mp (dense.1 b c n outerC)).resolve_left (W.mate_block_ne _)
      obtain ⟨u,v,h,hr,hc'⟩ := first_incidence_of_confined_mates (ts w) p W i j b c hc send
      have hv : v ≠ (T w j).right := by
        rintro rfl
        exact target_outer_disjoint w p e noext c (Quotient.exact hc'.symm)
      refine ⟨u,v,h,Quotient.sound (show p.square.r ⟨j,u⟩ ⟨i,b⟩ from Quotient.exact hr),Quotient.sound ?_⟩
      change columnTag w p e ⟨1,v⟩ = columnTag w p e ⟨0,c⟩
      rw [tag_second,tag_first,marked_other _ hv,marked_other _ outerC]
      exact congrArg some hc'
  obtain ⟨E,rows,cols⟩ := block_reversed_of_incidence_embedding L q 0 1 embed (Or.inl (q.trace_boundary 0))
  refine ⟨E,rows,fun c hc => ?_⟩
  have hv : E.circle c ≠ (T w j).right := fun h => hc (E.circle.injective (h.trans E.right.symm))
  have h := cols c
  change columnTag w p e ⟨0,c⟩ = columnTag w p e ⟨1,E.circle c⟩ at h
  have h1 : columnTag w p e ⟨0,c⟩ = some (key w p i c) := (tag_first w p e c).trans (marked_other _ hc)
  have h2 : columnTag w p e ⟨1,E.circle c⟩ = some (key w p j (E.circle c)) := (tag_second w p e _).trans (marked_other _ hv)
  exact Quotient.exact (Option.some.inj ((h1.symm.trans h).trans h2))

end EllipsoidFitting.Roadmap.ShortCollision

