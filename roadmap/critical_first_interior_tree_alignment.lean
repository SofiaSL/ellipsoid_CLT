import roadmap.critical_first_shared_copy_peeling

/-! # Recovering a tree from its exported interior

When every interior slot of one tree lands in the interior of a fixed
tree with the same root class, the two trees are isomorphic. Giving
their two pairs of opposite boundaries fresh names makes the incidence
embedding onto, with the original labels preserved on all interiors.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ProfileEscape
open private left_ne_right from roadmap.critical_confined_block_reversal

variable {k : ℕ} (ts : Fin k → DerivationTree)
private abbrev T := Shapes ts
private abbrev Sl := FourierSlotOccurrence (T ts)
variable (p : TraceOverlapPattern (T ts)) (i j : Fin k)
private abbrev pos (b : Fin 2) : Fin k := if b=0 then i else j
private abbrev localTrees := ts ∘ pos i j
private abbrev localT := Shapes (localTrees ts i j)

/-- All original rows and interior columns are aligned. Both outside
columns are boundary labels of the isomorphism. -/
def FirstSparseAlignment (E : BipartiteShape.Iso (T ts i).transpose (T ts j)) : Prop :=
  (∀ r, p.square.r ⟨i,r⟩ ⟨j,E.square r⟩) ∧
    ∀ c, c ≠ (T ts i).left → c ≠ (T ts i).right → p.circle.r ⟨i,c⟩ ⟨j,E.circle c⟩

private noncomputable def tagAt (u : Fin k) (flip : Bool) (c : Fin (T ts u).circles) : Bool ⊕ Quotient p.circle :=
  if c=(T ts u).left then .inl flip else if c=(T ts u).right then .inl (!flip) else .inr (Quotient.mk p.circle ⟨u,c⟩)

private theorem tag_left (u : Fin k) (f : Bool) : tagAt ts p u f (T ts u).left = Sum.inl f := by
  unfold tagAt
  rw [ite_eq_left (rfl : (T ts u).left=(T ts u).left)]

private theorem tag_right (u : Fin k) (f : Bool) : tagAt ts p u f (T ts u).right = Sum.inl (!f) := by
  unfold tagAt
  have ne : (T ts u).right ≠ (T ts u).left := (left_ne_right _).symm
  rw [ite_eq_right ne,ite_eq_left (rfl : (T ts u).right=(T ts u).right)]

private theorem tag_inj (u : Fin k) (flip : Bool) : Function.Injective (tagAt ts p u flip) := by
  intro c d h
  have lr := left_ne_right (ts u)
  unfold tagAt at h
  split_ifs at h <;> first
  | solve | subst_vars; rfl
  | solve | cases flip <;> simp_all
  | solve | exact p.circle_injective u _ _ (Quotient.exact (Sum.inr.inj h))

private noncomputable def tag (a : CircleOccurrence (localT ts i j)) :=
  tagAt ts p (pos i j a.1) (decide (a.1=0)) a.2

private noncomputable def marked : TraceOverlapPattern (localT ts i j) where
  square := Setoid.comap (fun a : SquareOccurrence (localT ts i j) => (⟨pos i j a.1,a.2⟩ : SquareOccurrence (T ts))) p.square
  circle := Setoid.ker (tag ts p i j)
  square_injective _ _ _ h := p.square_injective _ _ _ h
  circle_injective _ _ _ h := tag_inj ts p _ _ h
  trace_boundary b := by
    fin_cases b
    · change tagAt ts p i true (T ts i).right = tagAt ts p j false (T ts j).left
      rw [tag_right,tag_left]; rfl
    · change tagAt ts p j false (T ts j).right = tagAt ts p i true (T ts i).left
      rw [tag_right,tag_left]; rfl

private abbrev interior (a : Sl ts) := a.1.2.2 ≠ (T ts a.1.1).left ∧ a.1.2.2 ≠ (T ts a.1.1).right

/-- Sending all interiors to one partner tree with aligned roots recovers
a reversal, including every original row label and every interior label. -/
theorem first_interior_tree_alignment (W : OverlapWickWitness p) (i j : Fin k)
    (roots : p.square.r ⟨i,encodedRootRow ts i⟩ ⟨j,encodedRootRow ts j⟩)
    (send : ∀ a : Sl ts, a.1.1=i → interior ts a → (W.mate a).1.1=j ∧ interior ts (W.mate a)) :
    ∃ E, FirstSparseAlignment ts p i j E := by
  let q := marked ts p i j
  have embed (s : Fin (T ts i).squares) (c : Fin (T ts i).circles) (hc : 0 < (T ts i).index s c) :
      ∃ r d, (T ts i).index s c ≤ (T ts j).index r d ∧ Quotient.mk q.square ⟨1,r⟩=Quotient.mk q.square ⟨0,s⟩ ∧
        Quotient.mk q.circle ⟨1,d⟩=Quotient.mk q.circle ⟨0,c⟩ := by
    have boundary {d : Fin (T ts j).circles} (ca : c=(T ts i).left ∨ c=(T ts i).right)
        (db : d=(T ts j).left ∨ d=(T ts j).right) (same : tagAt ts p j false d=tagAt ts p i true c) :
        ∃ r d, (T ts i).index s c ≤ (T ts j).index r d ∧ Quotient.mk q.square ⟨1,r⟩=Quotient.mk q.square ⟨0,s⟩ ∧
          Quotient.mk q.circle ⟨1,d⟩=Quotient.mk q.circle ⟨0,c⟩ := by
      have hi := encoded_boundary_circle_index ts i c ca s
      have sr : s=encodedRootRow ts i := by by_contra h; rw [hi,ite_eq_right h] at hc; omega
      subst s
      have hj := encoded_boundary_circle_index ts j d db (encodedRootRow ts j)
      exact ⟨_,d,(hi.trans hj.symm).le,Quotient.sound (p.square.symm roots),Quotient.sound same⟩
    by_cases cl : c=(T ts i).left
    · exact boundary (.inl cl) (.inr rfl) (by rw [cl,tag_right,tag_left]; rfl)
    by_cases cr : c=(T ts i).right
    · exact boundary (.inr cr) (.inl rfl) (by rw [cr,tag_left,tag_right]; rfl)
    let a (n : Fin ((T ts i).index s c)) : Sl ts := ⟨⟨i,s,c⟩,n⟩
    have sends n := send (a n) rfl ⟨cl,cr⟩
    obtain ⟨r,d,le,hr,hd⟩ := first_incidence_of_confined_mates ts p W i j s c hc (fun n => (sends n).1)
    have di : d ≠ (T ts j).left ∧ d ≠ (T ts j).right := by
      let z := a ⟨0,hc⟩
      obtain ⟨block,hi⟩ := sends ⟨0,hc⟩
      have same := (W.mate_circle_class z).trans hd.symm
      change (W.mate z).1.1=j at block
      change interior ts (W.mate z) at hi
      generalize eqn : W.mate z = v at block hi same
      rcases v with ⟨⟨t,b,u⟩,m⟩
      change t=j at block
      subst t
      have eq := p.circle_injective j u d (Quotient.exact same)
      exact eq ▸ hi
    refine ⟨r,d,le,Quotient.sound (show p.square.r ⟨j,r⟩ ⟨i,s⟩ from Quotient.exact hr),Quotient.sound ?_⟩
    change tagAt ts p j false d = tagAt ts p i true c
    simp only [tagAt,ite_eq_right cl,ite_eq_right cr,ite_eq_right di.1,ite_eq_right di.2]
    exact congrArg Sum.inr hd
  obtain ⟨E,rows,cols⟩ := block_reversed_of_incidence_embedding (localTrees ts i j) q 0 1 embed (Or.inl (q.trace_boundary 0))
  refine ⟨E,rows,fun c cl cr => ?_⟩
  have dl : E.circle c ≠ (T ts j).left := fun h => cr (E.circle.injective (h.trans E.left.symm))
  have dr : E.circle c ≠ (T ts j).right := fun h => cl (E.circle.injective (h.trans E.right.symm))
  have eq := cols c
  change tagAt ts p i true c=tagAt ts p j false (E.circle c) at eq
  simp only [tagAt,ite_eq_right cl,ite_eq_right cr,ite_eq_right dl,ite_eq_right dr,Sum.inr.injEq] at eq
  exact Quotient.exact eq

end EllipsoidFitting.Roadmap.ShortCollision

