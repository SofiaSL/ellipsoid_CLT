import roadmap.critical_first_shared_interfaces

/-! # Wick mates exported by each native copy

At the first minimum, each of the two trees sends a Fourier slot outside
its copy under every Wick witness. Confinement to the partner would embed
all of the first tree's incidences into that partner, including their
multiplicities. The opposite trace boundary forces an exact reversal.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ProfileEscape
open private factor_eq_of_coordinate_eq_of_block_eq from graph.overlap.wick_witness
open private isoTranspose from roadmap.critical_confined_block_reversal
open private copy_eq_iff copy_trees_ne next_first from roadmap.critical_first_copy_columns

private theorem fixed_fiber_le {α : Type*} {d : α → ℕ} {n : ℕ} (z : α)
    (g : Fin n → Σ a, Fin (d a)) (hinj : Function.Injective g) (fixed : ∀ i, (g i).1 = z) :
    n ≤ d z := by
  let h (i : Fin n) : Fin (d z) := (congrArg d (fixed i)) ▸ (g i).2
  have norm (u : Σ a, Fin (d a)) (b : α) (eq : u.1 = b) :
      u = ⟨b,(congrArg d eq) ▸ u.2⟩ := by
    subst b
    rfl
  have rep (i : Fin n) : g i = ⟨z,h i⟩ := norm (g i) z (fixed i)
  have inject : Function.Injective h := fun i j he => hinj ((rep i).trans
    ((congrArg (fun b => Sigma.mk z b) he).trans (rep j).symm))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective h inject

/-- On one source coordinate, if every Wick mate lies in the same target
tree then its corresponding target incidence has at least the full source
multiplicity. -/
theorem first_incidence_of_confined_mates {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p) (i j : Fin k)
    (b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (pos : 0 < (Shapes ts i).index b c)
    (send : ∀ n : Fin ((Shapes ts i).index b c), (W.mate ⟨⟨i,b,c⟩,n⟩).1.1 = j) :
    ∃ u v, (Shapes ts i).index b c ≤ (Shapes ts j).index u v ∧
      Quotient.mk p.square ⟨j,u⟩ = Quotient.mk p.square ⟨i,b⟩ ∧
      Quotient.mk p.circle ⟨j,v⟩ = Quotient.mk p.circle ⟨i,c⟩ := by
  let slot (n : Fin ((Shapes ts i).index b c)) : FourierSlotOccurrence (Shapes ts) := ⟨⟨i,b,c⟩,n⟩
  let m := fun n => W.mate (slot n)
  let l : Fin ((Shapes ts i).index b c) := ⟨0,pos⟩
  have fix (n) : (m n).1 = (m l).1 :=
    factor_eq_of_coordinate_eq_of_block_eq p (m n) (m l)
      ((W.mate_coordinate (slot n)).trans (W.mate_coordinate (slot l)).symm)
      ((send n).trans (send l).symm)
  have hinj : Function.Injective m := fun a b he => by
    exact (Sigma.mk.inj (W.mate.injective he)).2.eq
  have h := fixed_fiber_le (d:=fun a : OverlapIncidence (Shapes ts) => (Shapes ts a.1).index a.2.1 a.2.2)
    (m l).1 m hinj fix
  have hs := W.mate_square_class (slot l)
  have hc := W.mate_circle_class (slot l)
  have hj : (m l).1.1 = j := send l
  change Quotient.mk p.square ⟨(m l).1.1,(m l).1.2.1⟩ = Quotient.mk p.square ⟨i,b⟩ at hs
  change Quotient.mk p.circle ⟨(m l).1.1,(m l).1.2.2⟩ = Quotient.mk p.circle ⟨i,c⟩ at hc
  generalize (m l).1 = z at hj h hs hc
  rcases z with ⟨z,u,v⟩
  change z=j at hj
  subst z
  exact ⟨u,v,h,hs,hc⟩

/-- Confinement of even one tree's actual Wick mates to a second tree
glued at opposite boundaries suffices for a class-identity reversal. -/
theorem first_reversal_of_confined_tree_mates {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p) (i j : Fin k)
    (send : ∀ a : FourierSlotOccurrence (Shapes ts), a.1.1 = i → (W.mate a).1.1 = j)
    (seam : p.circle.r ⟨i,(Shapes ts i).right⟩ ⟨j,(Shapes ts j).left⟩ ∨
      p.circle.r ⟨i,(Shapes ts i).left⟩ ⟨j,(Shapes ts j).right⟩) :
    PairBacktracks p i j := by
  apply block_reversed_of_incidence_embedding ts p i j _ seam
  intro b c pos
  exact first_incidence_of_confined_mates ts p W i j b c pos (fun _ => send _ rfl)

private theorem reversal_symm {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (i j : Fin k) (h : PairBacktracks p i j) : PairBacktracks p j i := by
  obtain ⟨E,hs,hc⟩ := h
  refine ⟨(isoTranspose E).symm, fun a => ?_, fun c => ?_⟩
  · exact (congrArg (fun x => p.square.r ⟨j,x⟩ ⟨i,E.square.symm a⟩)
      (E.square.apply_symm_apply a)).mp (p.square.symm (hs (E.square.symm a)))
  · exact (congrArg (fun x => p.circle.r ⟨j,x⟩ ⟨i,E.circle.symm c⟩)
      (E.circle.apply_symm_apply c)).mp (p.circle.symm (hc (E.circle.symm c)))

/-- Both trees of every native minimum copy send a Fourier slot out of
the copy in every individual Wick witness. -/
theorem first_minimum_each_tree_exports {f : DerivationTree →₀ ℝ}
    (w : Fin 16 → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (W : OverlapWickWitness p) (k : Fin 16) :
    ∃ a : FourierSlotOccurrence (Shapes (fun i => (w i).val)), a.1.1=k ∧ copyOf (q:=4) (W.mate a).1.1 ≠ copyOf k := by
  by_contra! internal
  let e := copyOf (q:=4) k
  let i := copyFirstTree e
  let j := copySecondTree e
  have no := ((recoveredPatternSector_iff_trace _ _ _ p).mp (Finset.mem_filter.mp hp).2.2.2.1) e
  change PairNonfresh p i j ∧ ¬PairBacktracks p i j at no
  have seam := p.trace_boundary i
  rw [show nextIndex i=j from next_first e] at seam
  have choices (a) (h : a.1.1 = k) : (W.mate a).1.1 = i ∨ (W.mate a).1.1 = j :=
    (copy_eq_iff _ e).mp (internal a h)
  have hk : k=i ∨ k=j := (copy_eq_iff _ e).mp rfl
  rcases hk with ha | ha
  · apply no.2
    apply first_reversal_of_confined_tree_mates _ p W i j _ (Or.inl seam)
    intro a h
    exact (choices a (h.trans ha.symm)).resolve_left (fun eq => W.mate_block_ne a (eq.trans h.symm))
  · apply no.2
    apply reversal_symm p j i
    apply first_reversal_of_confined_tree_mates _ p W j i _ (Or.inr (p.circle.symm seam))
    intro a h
    exact (choices a (h.trans ha.symm)).resolve_right (fun eq => W.mate_block_ne a (eq.trans h.symm))

end EllipsoidFitting.Roadmap.ShortCollision

