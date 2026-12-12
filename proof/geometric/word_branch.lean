import proof.geometric.word_traversal
import proof.shape.iso
import proof.wrap_traversal
import proof.lift.pattern_order
import proof.lift.pattern_traversal

/-!
# Word branch

This module collects the following parts, each in its own section:

- `word_branch_transfer`
- `word_branch_stem`
-/

/-! ## `word_branch_transfer` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted

noncomputable def BranchWeights.transpose {τ : BipartiteShape} {T : Traversal τ}
    (W : BranchWeights T) : BranchWeights T.transpose where
  weight := W.weight
  positive := W.positive
  branching_le x := by
    have hl : T.transpose.laterDegree x=T.laterDegree x := by
      unfold Traversal.laterDegree
      refine Finset.card_equiv (Equiv.refl _) (fun y => ?_)
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact and_congr (adjacent_transpose_iff τ x y) Iff.rfl
    have h : T.transpose.branching x=T.branching x := by
      unfold Traversal.branching
      rw [hl]
      rfl
    rw [h]
    exact W.branching_le x

@[simp] theorem BranchWeights.factor_transpose {τ : BipartiteShape} {T : Traversal τ}
    (W : BranchWeights T) : W.transpose.factor=W.factor := rfl

/-- Transport literal branching costs through graph surgery. Only exceptional changed vertices
pay the new degree factorial. Every surviving untouched vertex keeps its previous cost. -/
noncomputable def BranchWeights.transfer {τ σ : BipartiteShape} {T : Traversal τ}
    (W : BranchWeights T) (e : Transfer τ σ) (N : e.NewData) {D : ℕ}
    (hd : ∀x,activeDegree σ x≤ D) : BranchWeights (T.transfer e N) where
  weight x := if x∈e.changed then
    (if (T.transfer e N).IsExceptional x then D.factorial else 1)
    else (e.old x).elim 1 W.weight
  positive x := by
    split_ifs
    · exact Nat.factorial_pos _
    · omega
    · cases e.old x with
      | none => exact le_rfl
      | some v => exact W.positive v
  branching_le x := by
    by_cases hx : x∈e.changed
    · simp only [hx,ite_true]
      by_cases he : (T.transfer e N).IsExceptional x
      · rw [ite_eq_left he]
        exact ((T.transfer e N).branching_le_factorial hd x).trans
          (Nat.le_mul_of_pos_right _ (by split_ifs <;> omega))
      · rw [ite_eq_right he,one_mul]
        rcases x with s | c
        · have h : ¬2<(T.transfer e N).branching (.inl s) := he
          simpa using Nat.le_of_not_lt h
        · have h : ¬1<(T.transfer e N).branching (.inr c) := he
          simpa using Nat.le_of_not_lt h
    · simp only [hx,ite_false]
      obtain ⟨⟨v,hv⟩,-⟩ := e.not_changed hx
      rw [hv]
      have hk := e.old_kind x v hv
      apply (Traversal.branching_le_of_le T (T.transfer e N)
        (e.laterDegree_transfer_le T N hx hv) (e.childCount_transfer_le T N hx hv)).trans
      simpa only [hk,Option.elim_some] using W.branching_le v

theorem BranchWeights.factor_transfer_le {τ σ : BipartiteShape} {T : Traversal τ}
    (W : BranchWeights T) (e : Transfer τ σ) (N : e.NewData) {D : ℕ}
    (hd : ∀x,activeDegree σ x≤ D) :
    (W.transfer e N hd).factor ≤ W.factor *
      D.factorial^(e.changed.filter (T.transfer e N).IsExceptional).card := by
  let φ : σ.Vertex→τ.Vertex := fun x => (e.old x).getD (.inr τ.left)
  have houtside : ∀x,x∉e.changed → ∃v,e.old x=some v := by
    intro x hx
    exact (e.not_changed hx).1
  have hprod : (∏ x∈Finset.univ.filter (fun x => x∉e.changed),(e.old x).elim 1 W.weight)≤
      W.factor := by
    apply Finset.prod_le_prod_of_injOn φ ?_ (Finset.subset_univ _) ?_ ?_
    · intro x hx y hy hxy
      obtain ⟨v,hv⟩ := houtside x (Finset.mem_filter.mp hx).2
      obtain ⟨u,hu⟩ := houtside y (Finset.mem_filter.mp hy).2
      have hvu : v=u := by simpa only [φ,hv,hu,Option.getD_some] using hxy
      subst hvu
      exact e.old_inj x y v hv hu
    · intro x hx
      obtain ⟨v,hv⟩ := houtside x (Finset.mem_filter.mp hx).2
      simp [φ,hv]
    · intro v _ _
      exact W.positive v
  have heq : (W.transfer e N hd).factor=
      (∏x∈Finset.univ.filter (fun x => x∉e.changed),(e.old x).elim 1 W.weight)*
      D.factorial^(e.changed.filter (T.transfer e N).IsExceptional).card := by
    unfold BranchWeights.factor BranchWeights.transfer
    have hsplit (x : σ.Vertex) :
        (if x∈e.changed then (if (T.transfer e N).IsExceptional x then D.factorial else 1)
          else (e.old x).elim 1 W.weight)=
        (if x∉e.changed then (e.old x).elim 1 W.weight else 1)*
        (if x∈e.changed ∧ (T.transfer e N).IsExceptional x then D.factorial else 1) := by
      split_ifs <;> simp_all
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib,← Finset.prod_filter,← Finset.prod_filter,Finset.prod_const]
    have hf : Finset.univ.filter (fun x => x∈e.changed ∧ (T.transfer e N).IsExceptional x)=
        e.changed.filter (T.transfer e N).IsExceptional := by
      ext x
      simp
    rw [hf]
  rw [heq]
  exact Nat.mul_le_mul_right _ hprod

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted
open scoped Classical BigOperators

theorem isoTransfer_changed_eq_empty {τ σ : BipartiteShape} (e : BipartiteShape.Iso τ σ) :
    (isoTransfer e).changed=∅ := by
  rw [Transfer.changed,Finset.filter_eq_empty_iff]
  rintro w - (h | ⟨u,hadj,hno⟩)
  · exact Option.some_ne_none _ h
  · apply hno
    refine ⟨e.vertexEquiv.symm w,e.vertexEquiv.symm u,rfl,rfl,?_⟩
    rw [← e.adjacent_vertexEquiv,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact hadj

noncomputable def BranchWeights.ofIso {τ σ : BipartiteShape} {T : Traversal τ}
    (W : BranchWeights T) (e : BipartiteShape.Iso τ σ) : BranchWeights (T.ofIso e) :=
  W.transfer (isoTransfer e) (isoNewData e) (D:=σ.vertexCount) (fun x =>
    (Finset.card_filter_le _ _).trans_eq (by
      simp [BipartiteShape.Vertex,BipartiteShape.vertexCount]))

-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false in
theorem BranchWeights.factor_ofIso_le {τ σ : BipartiteShape} {T : Traversal τ}
    (W : BranchWeights T) (e : BipartiteShape.Iso τ σ) : (W.ofIso e).factor≤ W.factor := by
  unfold BranchWeights.ofIso
  have h := W.factor_transfer_le (isoTransfer e) (isoNewData e)
    (D:=σ.vertexCount) (fun x => (Finset.card_filter_le _ _).trans_eq (by
      simp [BipartiteShape.Vertex,BipartiteShape.vertexCount]))
  simpa only [isoTransfer_changed_eq_empty,Finset.filter_empty,Finset.card_empty,pow_zero,mul_one] using h

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end

/-! ## `word_branch_stem` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted

/-- The first wrap pays at most two large local costs; subsequent wraps pay none. -/
noncomputable def BranchWeights.stem {τ : FramedShape} {T : Traversal τ.toShape}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀x,activeDegree τ.toShape x≤Δ) :
    ∀k,BranchWeights (stemTraversal τ T k)
  | 0 => W
  | k+1 => (W.stem hdeg k).transfer (Wrap.transfer (FramedShape.stem k τ))
      (Wrap.newData (FramedShape.stem k τ)) (FramedShape.activeDegree_stem_le (k+1) τ hdeg)

theorem BranchWeights.factor_stem_le {τ : FramedShape} {T : Traversal τ.toShape}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀x,activeDegree τ.toShape x≤Δ) (k : ℕ) :
    (W.stem hdeg k).factor≤ W.factor*(max (Δ+1) 4).factorial^2 := by
  cases k with
  | zero =>
    exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos _) _)
  | succ k =>
    induction k with
    | zero =>
      apply (W.factor_transfer_le _ _ _).trans
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right (Nat.factorial_pos _) (wrap_changed_exceptional_card_le T)
    | succ k ih =>
      have h := (W.stem hdeg (k+1)).factor_transfer_le
        (Wrap.transfer (FramedShape.stem (k+1) τ)) (Wrap.newData _)
        (FramedShape.activeDegree_stem_le (k+2) τ hdeg)
      have hbd := wrap_boundary_laterDegree_eq_zero (stemTraversal τ T k)
      have he := wrap_changed_exceptional_eq_empty (stemTraversal τ T (k+1)) hbd.1 hbd.2
      change _≤(W.stem hdeg (k+1)).factor*
        (max (Δ+1) 4).factorial^((Wrap.transfer (FramedShape.stem (k+1) τ)).changed.filter
          (stemTraversal τ T (k+1)).wrap.IsExceptional).card at h
      rw [he,Finset.card_empty,pow_zero,mul_one] at h
      exact h.trans ih

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted
open PatternExpansion

noncomputable def BranchWeights.term {σ : BipartiteShape} {T : Traversal σ}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀x,activeDegree σ x≤Δ)
    (π : Pattern σ) (b : Fin 4→ Bool) : BranchWeights (termTraversal σ T π b) :=
  W.transfer (termTransfer σ π b)
    (Transfer.NewData.greedy (termTransfer σ π b)
      (fun w => (Fintype.equivFin (termShape σ π b).Vertex w : ℕ))
      (fun _ _ _ _ h => (Fintype.equivFin _).injective (Fin.ext h)))
    (termShape_activeDegree_le σ hdeg π b)

theorem BranchWeights.factor_term_le {σ : BipartiteShape} {T : Traversal σ}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀x,activeDegree σ x≤Δ)
    (π : Pattern σ) (b : Fin 4→ Bool) :
    (W.term hdeg π b).factor≤ W.factor*(Δ+4).factorial^5 := by
  unfold BranchWeights.term
  apply (W.factor_transfer_le _ _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.factorial_pos _)
  exact (Finset.card_filter_le _ _).trans ((Finset.card_le_card
    (termTransfer_changed_subset σ π b)).trans (card_touched_le σ π b))

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end
