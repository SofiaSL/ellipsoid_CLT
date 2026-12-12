import graph.vertical.root.pair.free.interval
import graph.pointed_label_gluing
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.gram.zero.deficit_minimal
import graph.vertical.root.pair.generated.label_equiv

/-!
# Interval label coordinates

This module collects the following parts, each in its own section:

- `interval_rows`: Physical sample positions of a whole inserted Gram interval
- `interval_row_labels`: The actual shared-root sample labels of a mixed interval graft
- `interval_retained_sample_lift`: Genuine retained sample-generator lift through a leading interval
- `interval_sample_kernel`: The exact generated sample quotient of a genuine leading graft
- `interval_deficit`: Exact dimension deficit of a genuine whole leading interval graft
- `interval_label_coordinates`: Literal source and port coordinates of a genuine leading graft
-/

/-! ## `interval_rows` -/

section

/-! # Physical sample positions of a whole inserted Gram interval

Old positions use the literal retained chronology. The t additional
physical positions are the positive opened positions of the local word;
the two root endpoints have not been identified by this occurrence map.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {t : ℕ}
namespace FreeInterval

private noncomputable def rowSigmaSelected (α : B → Type*) (b : B) :
    (Σ c, α c) ≃ α b ⊕ (Σ c : {c : B // c ≠ b}, α c.val) where
  toFun x := if h : x.1=b then Sum.inl (h ▸ x.2) else Sum.inr ⟨⟨x.1,h⟩,x.2⟩
  invFun x := match x with | Sum.inl y => ⟨b,y⟩ | Sum.inr y => ⟨y.1.val,y.2⟩
  left_inv x := by rcases x with ⟨c,x⟩;by_cases h:c=b;subst c;simp; simp [h]
  right_inv x := by
    cases x with
    | inl x => simp
    | inr x => rcases x with ⟨⟨c,hc⟩,x⟩;simp [hc]

private theorem rowSigmaSelected_same (α : B → Type*) (b : B) (x : α b) :
    rowSigmaSelected α b ⟨b,x⟩ = Sum.inl x := by simp [rowSigmaSelected]

private theorem rowSigmaSelected_other (α : B → Type*) (b c : B) (hc : c ≠ b) (x : α c) :
    rowSigmaSelected α b ⟨c,x⟩ = Sum.inr ⟨⟨c,hc⟩,x⟩ := by simp [rowSigmaSelected,hc]

private def rowSumMoveRight (α β ν : Type*) : (α ⊕ β) ⊕ ν ≃ (α ⊕ ν) ⊕ β where
  toFun x := match x with
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr b
    | Sum.inr v => Sum.inl (Sum.inr v)
  invFun x := match x with
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr v) => Sum.inr v
    | Sum.inr b => Sum.inl (Sum.inr b)
  left_inv x := by rcases x with (a | b) | v <;> rfl
  right_inv x := by rcases x with (a | v) | b <;> rfl

private noncomputable def rowSigmaSplice (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) :
    (Σ c, α c) ⊕ ν ≃ Σ c, β c :=
  (Equiv.sumCongr (rowSigmaSelected α b) (Equiv.refl _)).trans
    ((rowSumMoveRight _ _ _).trans
      ((Equiv.sumCongr e (Equiv.sigmaCongrRight f)).trans (rowSigmaSelected β b).symm))

private theorem rowSigmaSplice_same (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : α b) :
    rowSigmaSplice α β b ν e f (Sum.inl ⟨b,x⟩) = ⟨b,e (Sum.inl x)⟩ := by
  simp only [rowSigmaSplice,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,rowSigmaSelected_same]
  rfl

private theorem rowSigmaSplice_other (α β : B → Type*) (b c : B) (hc : c ≠ b) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : α c) :
    rowSigmaSplice α β b ν e f (Sum.inl ⟨c,x⟩) = ⟨c,f ⟨c,hc⟩ x⟩ := by
  simp only [rowSigmaSplice,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,rowSigmaSelected_other α b c hc]
  rfl

private theorem rowSigmaSplice_new (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : ν) :
    rowSigmaSplice α β b ν e f (Sum.inr x) = ⟨b,e (Sum.inr x)⟩ := rfl


private noncomputable def selectedWalkEquiv (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    Fin (l b+1) ⊕ Fin t ≃ Fin (growLength l b t b+1) :=
  (edgeEquiv (t:=t) p.succ).trans (finCongr (by rw [growLength_same];omega))

private noncomputable def otherWalkEquiv (l : B → ℕ) (b : B) (c : {c : B // c ≠ b}) :
    Fin (l c.val+1) ≃ Fin (growLength l b t c.val+1) :=
  finCongr (by rw [growLength_other l b c.val c.property])

noncomputable def walkRowEquiv (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    WalkRows l ⊕ Fin t ≃ WalkRows (growLength l b t) :=
  rowSigmaSplice (fun c => Fin (l c+1)) (fun c => Fin (growLength l b t c+1)) b
    (Fin t) (selectedWalkEquiv (t:=t) l b p) (otherWalkEquiv (t:=t) l b)

noncomputable def rowEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    PhysicalRow τ l ⊕ Fin t ≃ PhysicalRow τ (growLength l b t) :=
  (Equiv.sumAssoc (SourceRows τ) (WalkRows l) (Fin t)).trans
    (Equiv.sumCongr (Equiv.refl _) (walkRowEquiv (t:=t) l b p))

theorem rowEquiv_source (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (q : SourceRows τ) : rowEquiv (t:=t) τ l b p (Sum.inl (Sum.inl q)) = Sum.inl q := rfl

theorem rowEquiv_walk_same (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (q : Fin (l b+1)) : rowEquiv (t:=t) τ l b p (Sum.inl (Sum.inr ⟨b,q⟩)) =
      Sum.inr ⟨b,selectedWalkEquiv l b p (Sum.inl q)⟩ := by
  change Sum.inr (walkRowEquiv (t:=t) l b p (Sum.inl ⟨b,q⟩)) = _
  exact congrArg Sum.inr (rowSigmaSplice_same (fun c => Fin (l c+1))
    (fun c => Fin (growLength l b t c+1)) b (Fin t) (selectedWalkEquiv (t:=t) l b p) (otherWalkEquiv (t:=t) l b) q)

theorem rowEquiv_walk_other (τ : B → FramedShape) (l : B → ℕ) (b c : B) (hc : c ≠ b)
    (p : Fin (l b+1)) (q : Fin (l c+1)) : rowEquiv (t:=t) τ l b p (Sum.inl (Sum.inr ⟨c,q⟩)) =
      Sum.inr ⟨c,otherWalkEquiv l b ⟨c,hc⟩ q⟩ := by
  change Sum.inr (walkRowEquiv (t:=t) l b p (Sum.inl ⟨c,q⟩)) = _
  exact congrArg Sum.inr (rowSigmaSplice_other (fun c => Fin (l c+1))
    (fun c => Fin (growLength l b t c+1)) b c hc (Fin t) (selectedWalkEquiv (t:=t) l b p) (otherWalkEquiv (t:=t) l b) q)

theorem rowEquiv_new (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) (j : Fin t) :
    rowEquiv (t:=t) τ l b p (Sum.inr j) = Sum.inr ⟨b,selectedWalkEquiv l b p (Sum.inr j)⟩ := by
  change Sum.inr (walkRowEquiv (t:=t) l b p (Sum.inr j)) = _
  exact congrArg Sum.inr (rowSigmaSplice_new (fun c => Fin (l c+1))
    (fun c => Fin (growLength l b t c+1)) b (Fin t) (selectedWalkEquiv (t:=t) l b p) (otherWalkEquiv (t:=t) l b) j)

theorem rowEquiv_walk_literal (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (q : Fin (l c+1)) :
    rowEquiv (t:=t) τ l b p (Sum.inl (Sum.inr ⟨c,q⟩))=
      Sum.inr ⟨c,retainedPosition l b p c q⟩ := by
  by_cases hc : c=b
  · subst c
    rw [rowEquiv_walk_same]
    apply congrArg (fun r : Fin (growLength l b t b+1) =>
      (Sum.inr (⟨b,r⟩ : WalkRows (growLength l b t)) : PhysicalRow τ (growLength l b t)))
    apply Fin.ext
    change (if q.val< p.val+1 then q.val else q.val+t)=
      (if b=b ∧ p.val< q.val then q.val+t else q.val)
    simp only [true_and]
    split_ifs <;> omega
  · rw [rowEquiv_walk_other τ l b c hc]
    apply congrArg (fun r : Fin (growLength l b t c+1) =>
      (Sum.inr (⟨c,r⟩ : WalkRows (growLength l b t)) : PhysicalRow τ (growLength l b t)))
    apply Fin.ext
    change q.val=(if c=b ∧ p.val< q.val then q.val+t else q.val)
    simp [hc]

theorem rowEquiv_new_literal (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (j : Fin t) :
    rowEquiv (t:=t) τ l b p (Sum.inr j)=intervalRow τ l b p j.succ := by
  rw [rowEquiv_new]
  apply congrArg Sum.inr
  apply congrArg (fun r : Fin (growLength l b t b+1) => (⟨b,r⟩ : WalkRows (growLength l b t)))
  apply Fin.ext
  change p.val+1+j.val=p.val+(j.val+1)
  omega

theorem rowEquiv_boundary_zero (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    rowEquiv (t:=t) τ l b p (Sum.inl (Sum.inr ⟨b,p⟩))=intervalRow τ l b p 0 := by
  rw [rowEquiv_walk_literal]
  apply congrArg Sum.inr
  apply congrArg (fun r : Fin (growLength l b t b+1) => (⟨b,r⟩ : WalkRows (growLength l b t)))
  apply Fin.ext
  change (if b=b ∧ p.val< p.val then p.val+t else p.val)=p.val+0
  simp

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_row_labels` -/

section

/-! # The actual shared-root sample labels of a mixed interval graft

The retained source quotient and local sample quotient meet at exactly
one declared root in the candidate label domain. Every actual raw mate
preserves this label; the reverse generated-kernel statement is separate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B] {t : ℕ}
namespace FreeInterval

omit [Fintype B] in
theorem retainedPosition_left_value {Z : Type*} [Finite Z] (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (A : ∀ c,Fin (growLength l b t c+1) → Z)
    (hjoin : A b (intervalPosition (t:=t) l b p 0)=A b (intervalPosition (t:=t) l b p (Fin.last t)))
    (c : B) (e : Fin (l c)) :
    A c (retainedPosition (t:=t) l b p c e.castSucc)=A c (retainedEdge (t:=t) l b p c e).castSucc := by
  let : Fintype Z:=Fintype.ofFinite _
  let E:=Fintype.equivFin Z
  apply E.injective
  exact retainedPosition_left_label (t:=t) l b p (fun c r => E (A c r)) (congrArg E hjoin) c e

omit [Fintype B] in
theorem retainedPosition_last_value {Z : Type*} [Finite Z] (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (A : ∀ c,Fin (growLength l b t c+1) → Z)
    (hjoin : A b (intervalPosition (t:=t) l b p 0)=A b (intervalPosition (t:=t) l b p (Fin.last t)))
    (c : B) :
    A c (retainedPosition (t:=t) l b p c (Fin.last (l c)))=A c (Fin.last (growLength l b t c)) := by
  let : Fintype Z:=Fintype.ofFinite _
  let E:=Fintype.equivFin Z
  apply E.injective
  exact retainedPosition_last_label (t:=t) l b p (fun c r => E (A c r)) (congrArg E hjoin) c

noncomputable def oldRowRoot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) : Quotient (generatedRowSetoid τ k l P) :=
  Quotient.mk _ (Sum.inr ⟨b,p⟩)

def localRowRoot (g : GramWickPattern t) (ht : 0< t) : Quotient g.sample := Quotient.mk _ ⟨0,ht⟩

abbrev RowDomain (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (ht : 0< t) (P : RawPairing τ k l) :=
  SharedRootDomain (oldRowRoot τ k l b p P) (localRowRoot g ht)

noncomputable def rowRight (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (ht : 0< t) (P : RawPairing τ k l)
    (C : Quotient g.sample) : RowDomain τ k l b p g ht P :=
  sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht) C

noncomputable def rowLabel (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (ht : 0< t) (P : RawPairing τ k l)
    (x : PhysicalRow τ (growLength l b t)) : RowDomain τ k l b p g ht P :=
  match (rowEquiv (t:=t) τ l b p).symm x with
  | Sum.inl r => Sum.inl (Quotient.mk _ r)
  | Sum.inr j => rowRight τ k l b p g ht P (Quotient.mk g.sample (openedIndexFold ht j.succ))

section Labels
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
  (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (ht : 0< t) (P : RawPairing τ k l)

omit [Fintype B] in
theorem rowLabel_old (x : PhysicalRow τ l) :
    rowLabel τ k l b p g ht P (rowEquiv (t:=t) τ l b p (Sum.inl x))=Sum.inl (Quotient.mk _ x) := by
  simp only [rowLabel,Equiv.symm_apply_apply]

omit [Fintype B] in
theorem rowLabel_new (j : Fin t) :
    rowLabel τ k l b p g ht P (rowEquiv (t:=t) τ l b p (Sum.inr j))=
      rowRight τ k l b p g ht P (Quotient.mk g.sample (openedIndexFold ht j.succ)) := by
  simp only [rowLabel,Equiv.symm_apply_apply]

omit [Fintype B] in
theorem rowLabel_interval (a : Fin (t+1)) :
    rowLabel τ k l b p g ht P (intervalRow τ l b p a)=
      rowRight τ k l b p g ht P (Quotient.mk g.sample (openedIndexFold ht a)) := by
  induction a using Fin.cases with
  | zero =>
    rw [←rowEquiv_boundary_zero,rowLabel_old]
    have hz : openedIndexFold ht (0 : Fin (t+1))=(⟨0,ht⟩ : Fin t) := by
      apply Fin.ext
      exact Nat.zero_mod t
    rw [hz]
    exact (sharedRootRight_root (oldRowRoot τ k l b p P) (localRowRoot g ht)).symm
  | succ j => rw [←rowEquiv_new_literal,rowLabel_new]

omit [Fintype B] in
theorem rowLabel_boundary :
    rowLabel τ k l b p g ht P (intervalRow τ l b p (0 : Fin (t+1)))=
      rowLabel τ k l b p g ht P (intervalRow τ l b p (Fin.last t)) := by
  rw [rowLabel_interval,rowLabel_interval,openedIndexFold_last]
  have hz : openedIndexFold ht (0 : Fin (t+1))=(⟨0,ht⟩ : Fin t) := by
    apply Fin.ext
    exact Nat.zero_mod t
  rw [hz]

omit [Fintype B] in
theorem rowLabel_source (x : SourceRows τ) :
    rowLabel τ k l b p g ht P (Sum.inl x)=Sum.inl (Quotient.mk _ (Sum.inl x)) := by
  have h:=rowLabel_old τ k l b p g ht P (Sum.inl x)
  rw [rowEquiv_source] at h
  exact h

omit [Fintype B] in
theorem rowLabel_retained (c : B) (q : Fin (l c+1)) :
    rowLabel τ k l b p g ht P (Sum.inr ⟨c,retainedPosition (t:=t) l b p c q⟩)=
      Sum.inl (Quotient.mk _ (Sum.inr ⟨c,q⟩)) := by
  have h:=rowLabel_old τ k l b p g ht P (Sum.inr ⟨c,q⟩)
  rw [rowEquiv_walk_literal] at h
  exact h

omit [Fintype B] in
theorem rowLabel_walk_zero (c : B) :
    rowLabel τ k l b p g ht P (Sum.inr ⟨c,(0 : Fin (growLength l b t c+1))⟩)=
      Sum.inl (Quotient.mk _ (Sum.inr ⟨c,(0 : Fin (l c+1))⟩)) := by
  have h:=rowLabel_retained τ k l b p g ht P c (0 : Fin (l c+1))
  rw [retainedPosition_zero] at h
  exact h

theorem rowLabel_walk_last (c : B) :
    rowLabel τ k l b p g ht P (Sum.inr ⟨c,Fin.last (growLength l b t c)⟩)=
      Sum.inl (Quotient.mk _ (Sum.inr ⟨c,Fin.last (l c)⟩)) := by
  have h:=retainedPosition_last_value l b p
    (fun c r => rowLabel τ k l b p g ht P (Sum.inr ⟨c,r⟩)) (rowLabel_boundary τ k l b p g ht P) c
  exact h.symm.trans (rowLabel_retained τ k l b p g ht P c _)

theorem rowLabel_retained_left (c : B) (e : Fin (l c)) :
    rowLabel τ k l b p g ht P (Sum.inr ⟨c,(retainedEdge (t:=t) l b p c e).castSucc⟩)=
      Sum.inl (Quotient.mk _ (Sum.inr ⟨c,e.castSucc⟩)) := by
  have h:=retainedPosition_left_value l b p
    (fun c r => rowLabel τ k l b p g ht P (Sum.inr ⟨c,r⟩)) (rowLabel_boundary τ k l b p g ht P) c e
  exact h.symm.trans (rowLabel_retained τ k l b p g ht P c _)

omit [Fintype B] in
theorem rowLabel_retained_right (c : B) (e : Fin (l c)) :
    rowLabel τ k l b p g ht P (Sum.inr ⟨c,(retainedEdge (t:=t) l b p c e).succ⟩)=
      Sum.inl (Quotient.mk _ (Sum.inr ⟨c,e.succ⟩)) := by
  rw [←retainedPosition_succ]
  exact rowLabel_retained τ k l b p g ht P c _

theorem factorRow_old_label (f : ProductFactor τ l) :
    rowLabel τ k l b p g ht P (factorRow τ (growLength l b t) (factorEquiv (t:=t) τ l b p (Sum.inl f)))=
      Sum.inl (Quotient.mk _ (factorRow τ l f)) := by
  rcases f with ⟨c,f⟩
  cases f with
  | inl f =>
    rw [factorEquiv_source_literal]
    cases f with
    | inl x => exact rowLabel_source τ k l b p g ht P ⟨c,x.1⟩
    | inr u =>
      fin_cases u
      · exact rowLabel_walk_zero τ k l b p g ht P c
      · exact rowLabel_walk_zero τ k l b p g ht P c
      · exact rowLabel_walk_last τ k l b p g ht P c
      · exact rowLabel_walk_last τ k l b p g ht P c
      · exact rowLabel_walk_last τ k l b p g ht P c
      · exact rowLabel_walk_last τ k l b p g ht P c
  | inr x =>
    rcases x with ⟨e,u⟩
    rw [factorEquiv_old_literal]
    fin_cases u
    · exact rowLabel_retained_left τ k l b p g ht P c e
    · exact rowLabel_retained_left τ k l b p g ht P c e
    · exact rowLabel_retained_right τ k l b p g ht P c e
    · exact rowLabel_retained_right τ k l b p g ht P c e

theorem slotRow_old_label (z : GlobalSlots (productDegree τ k l)) :
    rowLabel τ k l b p g ht P (factorRow τ (growLength l b t) (slotEquiv (t:=t) τ k l b p (Sum.inl z)).1)=
      Sum.inl (Quotient.mk _ (factorRow τ l z.1)) := by
  rw [slotEquiv_old_factor,factorRow_old_label]

omit [Fintype B] in
theorem slotRow_new_label (z : GramWickSlot t) :
    rowLabel τ k l b p g ht P (factorRow τ (growLength l b t) (slotEquiv (t:=t) τ k l b p (Sum.inr z)).1)=
      rowRight τ k l b p g ht P (Quotient.mk g.sample (gramFactorSample z.1)) := by
  rw [slotRow_new,rowLabel_interval,gramFactorOpenedSample_fold]

theorem rowSetoid_le_label (W : GramPatternPairing g) :
    generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)≤
      Setoid.ker (rowLabel τ k l b p g ht P) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    obtain ⟨v,rfl⟩:=(slotEquiv (t:=t) τ k l b p).surjective z
    cases v with
    | inl z =>
      change rowLabel τ k l b p g ht P (factorRow τ (growLength l b t)
        ((rawInsert τ k l b p W.val P).val (slotEquiv (t:=t) τ k l b p (Sum.inl z))).1)=_
      rw [rawInsert_old,slotRow_old_label,slotRow_old_label]
      exact congrArg Sum.inl (Quotient.sound (generatedRowSetoid_mate τ k l P z))
    | inr z =>
      change rowLabel τ k l b p g ht P (factorRow τ (growLength l b t)
        ((rawInsert τ k l b p W.val P).val (slotEquiv (t:=t) τ k l b p (Sum.inr z))).1)=_
      rw [rawInsert_new,slotRow_new_label,slotRow_new_label]
      exact congrArg (rowRight τ k l b p g ht P) (congrArg Prod.fst (W.property z))
end Labels
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_retained_sample_lift` -/

section

/-! # Genuine retained sample-generator lift through a leading interval

The actual local opened root chain supplies the boundary join. Every
retained factor row is then related to its literal old sample section,
so all old generated sample paths lift through original mixed mates.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t : ℕ}
namespace FreeInterval

noncomputable def oldRowMap (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (x : PhysicalRow τ l) : PhysicalRow τ (growLength l b t) :=
  rowEquiv (t:=t) τ l b p (Sum.inl x)

section Lift
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (p : Fin (l b+1))
  (g : GramWickPattern t) (W : GramPatternPairing g) (ht : 0< t)
  (hδ : gramDimensionDeficit g=0) (P : RawPairing τ k l)
include ht hδ

theorem factorRow_old_quotient (f : ProductFactor τ l) :
    Quotient.mk (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P))
      (oldRowMap τ l b p (factorRow τ l f))=
    Quotient.mk _ (factorRow τ (growLength l b t) (factorEquiv (t:=t) τ l b p (Sum.inl f))) := by
  let R:=generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)
  let A : ∀ c,Fin (growLength l b t c+1) → Quotient R := fun c r => Quotient.mk R (Sum.inr ⟨c,r⟩)
  have hj : A b (intervalPosition (t:=t) l b p 0)=A b (intervalPosition (t:=t) l b p (Fin.last t)) :=
    Quotient.sound (leading_boundary_join τ k l b p g W ht hδ P)
  have ha (c : B) (q : Fin (l c+1)) :
      Quotient.mk R (oldRowMap τ l b p (Sum.inr ⟨c,q⟩))=A c (retainedPosition (t:=t) l b p c q) := by
    rw [oldRowMap,rowEquiv_walk_literal]
  have hz (c : B) : Quotient.mk R (oldRowMap τ l b p (Sum.inr ⟨c,(0 : Fin (l c+1))⟩))=
      A c (0 : Fin (growLength l b t c+1)) :=
    (ha c 0).trans (congrArg (A c) (retainedPosition_zero (t:=t) l b p c))
  have hl (c : B) : Quotient.mk R (oldRowMap τ l b p (Sum.inr ⟨c,Fin.last (l c)⟩))=
      A c (Fin.last (growLength l b t c)) :=
    (ha c _).trans (retainedPosition_last_value l b p A hj c)
  have heL (c : B) (e : Fin (l c)) : Quotient.mk R (oldRowMap τ l b p (Sum.inr ⟨c,e.castSucc⟩))=
      A c (retainedEdge (t:=t) l b p c e).castSucc :=
    (ha c _).trans (retainedPosition_left_value l b p A hj c e)
  have heR (c : B) (e : Fin (l c)) : Quotient.mk R (oldRowMap τ l b p (Sum.inr ⟨c,e.succ⟩))=
      A c (retainedEdge (t:=t) l b p c e).succ :=
    (ha c _).trans (congrArg (A c) (retainedPosition_succ (t:=t) l b p c e))
  rcases f with ⟨c,f⟩
  cases f with
  | inl f =>
    rw [factorEquiv_source_literal]
    cases f with
    | inl x =>
      change Quotient.mk R (rowEquiv (t:=t) τ l b p (Sum.inl (Sum.inl ⟨c,x.1⟩)))=Quotient.mk R (Sum.inl ⟨c,x.1⟩)
      rw [rowEquiv_source]
    | inr u =>
      fin_cases u
      · exact hz c
      · exact hz c
      · exact hl c
      · exact hl c
      · exact hl c
      · exact hl c
  | inr x =>
    rcases x with ⟨e,u⟩
    rw [factorEquiv_old_literal]
    fin_cases u
    · exact heL c e
    · exact heL c e
    · exact heR c e
    · exact heR c e

theorem oldSampleSetoid_lift : generatedRowSetoid τ k l P≤
    Setoid.comap (oldRowMap τ l b p)
      (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have hL:=Quotient.exact (factorRow_old_quotient τ k l b p g W ht hδ P (P.val z).1)
    have hR:=Quotient.exact (factorRow_old_quotient τ k l b p g W ht hδ P z.1)
    have hg:=generatedRowSetoid_mate τ k (growLength l b t) (rawInsert τ k l b p W.val P)
      (slotEquiv (t:=t) τ k l b p (Sum.inl z))
    rw [rawInsert_old,slotEquiv_old_factor,slotEquiv_old_factor] at hg
    exact (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)).trans hL
      ((generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)).trans hg
        ((generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)).symm hR))
end Lift
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_sample_kernel` -/

section

/-! # The exact generated sample quotient of a genuine leading graft

The actual old and local generated sample maps meet at their literal
shared root and nowhere else. Both inverse maps are constructed from
original mate paths. No sample pushout, root closure or count is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B] {t : ℕ}
namespace FreeInterval
section Kernel
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (p : Fin (l b+1))
  (g : GramWickPattern t) (W : GramPatternPairing g) (ht : 0< t)
  (hδ : gramDimensionDeficit g=0) (P : RawPairing τ k l)
include ht hδ

omit [Fintype B] in
theorem localSampleSetoid_lift : g.sample≤ Setoid.comap
    (fun a : Fin t => intervalRow τ l b p a.castSucc)
      (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)) := by
  intro a c hac
  apply openedSampleSetoid_lift τ k l b p W.val P
  rw [gramOpenedSampleSetoid_eq_comap_of_zero_deficit g W ht hδ]
  change g.sample.r (openedIndexFold ht a.castSucc) (openedIndexFold ht c.castSucc)
  rw [openedIndexFold_castSucc,openedIndexFold_castSucc]
  exact hac

noncomputable def oldSampleMap : Quotient (generatedRowSetoid τ k l P) →
    Quotient (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)) :=
  Quotient.map (oldRowMap τ l b p) (fun _ _ h => oldSampleSetoid_lift τ k l b p g W ht hδ P h)

noncomputable def localSampleMap : Quotient g.sample →
    Quotient (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)) :=
  Quotient.map (fun a : Fin t => intervalRow τ l b p a.castSucc)
    (fun _ _ h => localSampleSetoid_lift τ k l b p g W ht hδ P h)

omit [Fintype B] in
theorem localSampleMap_opened (a : Fin (t+1)) :
    localSampleMap τ k l b p g W ht hδ P (Quotient.mk g.sample (openedIndexFold ht a))=
      Quotient.mk _ (intervalRow τ l b p a) := by
  apply Quotient.sound
  apply openedSampleSetoid_lift τ k l b p W.val P
  rw [gramOpenedSampleSetoid_eq_comap_of_zero_deficit g W ht hδ]
  change g.sample.r (openedIndexFold ht (openedIndexFold ht a).castSucc) (openedIndexFold ht a)
  rw [openedIndexFold_castSucc]

 theorem oldSampleMap_root :
    oldSampleMap τ k l b p g W ht hδ P (oldRowRoot τ k l b p P)=
      Quotient.mk _ (intervalRow τ l b p (0 : Fin (t+1))) := by
  change Quotient.mk _ (rowEquiv (t:=t) τ l b p (Sum.inl (Sum.inr ⟨b,p⟩)))=_
  rw [rowEquiv_boundary_zero]

 omit [Fintype B] in
 theorem localSampleMap_root :
    localSampleMap τ k l b p g W ht hδ P (localRowRoot g ht)=
      Quotient.mk _ (intervalRow τ l b p (0 : Fin (t+1))) := by
  have h:=localSampleMap_opened τ k l b p g W ht hδ P (0 : Fin (t+1))
  have hz : openedIndexFold ht (0 : Fin (t+1))=(⟨0,ht⟩ : Fin t) := by
    apply Fin.ext
    exact Nat.zero_mod t
  rw [hz] at h
  exact h

noncomputable def rowEncode : RowDomain τ k l b p g ht P →
    Quotient (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)) :=
  Sum.elim (oldSampleMap τ k l b p g W ht hδ P)
    (fun C => localSampleMap τ k l b p g W ht hδ P C.val)

theorem rowEncode_right (C : Quotient g.sample) :
    rowEncode τ k l b p g W ht hδ P (rowRight τ k l b p g ht P C)=
      localSampleMap τ k l b p g W ht hδ P C := by
  by_cases hc : C=localRowRoot g ht
  · subst C
    change rowEncode τ k l b p g W ht hδ P
      (sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht) (localRowRoot g ht))=_
    rw [sharedRootRight_root]
    exact (oldSampleMap_root τ k l b p g W ht hδ P).trans
      (localSampleMap_root τ k l b p g W ht hδ P).symm
  · change rowEncode τ k l b p g W ht hδ P
      (sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht) C)=_
    simp only [sharedRootRight,dite_eq_right hc,rowEncode,Sum.elim_inr]

noncomputable def rowDecode :
    Quotient (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)) →
      RowDomain τ k l b p g ht P :=
  Quotient.lift (rowLabel τ k l b p g ht P)
    (fun _ _ h => rowSetoid_le_label τ k l b p g ht P W h)

theorem rowDecode_localSampleMap (C : Quotient g.sample) :
    rowDecode τ k l b p g W ht P (localSampleMap τ k l b p g W ht hδ P C)=
      rowRight τ k l b p g ht P C := by
  induction C using Quotient.inductionOn with
  | h a =>
    change rowLabel τ k l b p g ht P (intervalRow τ l b p a.castSucc)=
      rowRight τ k l b p g ht P (Quotient.mk g.sample a)
    rw [rowLabel_interval,openedIndexFold_castSucc]

theorem rowDecode_rowEncode (x : RowDomain τ k l b p g ht P) :
    rowDecode τ k l b p g W ht P (rowEncode τ k l b p g W ht hδ P x)=x := by
  cases x with
  | inl C =>
    induction C using Quotient.inductionOn with
    | h x => exact rowLabel_old τ k l b p g ht P x
  | inr C =>
    change rowDecode τ k l b p g W ht P (localSampleMap τ k l b p g W ht hδ P C.val)=Sum.inr C
    rw [rowDecode_localSampleMap]
    change sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht) C.val=Sum.inr C
    simp only [sharedRootRight,dite_eq_right C.property]

theorem rowEncode_rowDecode
    (x : Quotient (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P))) :
    rowEncode τ k l b p g W ht hδ P (rowDecode τ k l b p g W ht P x)=x := by
  induction x using Quotient.inductionOn with
  | h x =>
    obtain ⟨v,rfl⟩:=(rowEquiv (t:=t) τ l b p).surjective x
    cases v with
    | inl x =>
      change rowEncode τ k l b p g W ht hδ P
        (rowLabel τ k l b p g ht P (rowEquiv (t:=t) τ l b p (Sum.inl x)))=_
      rw [rowLabel_old]
      rfl
    | inr j =>
      change rowEncode τ k l b p g W ht hδ P
        (rowLabel τ k l b p g ht P (rowEquiv (t:=t) τ l b p (Sum.inr j)))=_
      rw [rowLabel_new,rowEncode_right,localSampleMap_opened,rowEquiv_new_literal]

noncomputable def rowQuotientEquiv :
    Quotient (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)) ≃
      RowDomain τ k l b p g ht P where
  toFun:=rowDecode τ k l b p g W ht P
  invFun:=rowEncode τ k l b p g W ht hδ P
  left_inv:=rowEncode_rowDecode τ k l b p g W ht hδ P
  right_inv:=rowDecode_rowEncode τ k l b p g W ht hδ P

 theorem rowQuotient_card :
    Nat.card (Quotient (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)))=
      Nat.card (Quotient (generatedRowSetoid τ k l P))+Nat.card (Quotient g.sample)-1 := by
  rw [Nat.card_congr (rowQuotientEquiv τ k l b p g W ht hδ P)]
  exact sharedRootDomain_card (oldRowRoot τ k l b p P) (localRowRoot g ht)
end Kernel
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_deficit` -/

section

/-! # Exact dimension deficit of a genuine whole leading interval graft

The local zero-deficit matching generates its full kernels. The mixed
sample quotient shares one root and its coordinate quotient is disjoint,
so insertion preserves the actual original mixed dimension deficit.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t : ℕ}
namespace FreeInterval

theorem sum_growLength (l : B → ℕ) (b : B) :
    ∑ c,growLength l b t c=(∑ c,l c)+t := by
  calc
    ∑ c,growLength l b t c=∑ c,(l c+if c=b then t else 0) := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c=b
      · subst c;simp [growLength]
      · simp [growLength,hc]
    _=(∑ c,l c)+(∑ c : B,if c=b then t else 0) := Finset.sum_add_distrib
    _=(∑ c,l c)+t := by simp

theorem interval_edgeCount (τ : B → FramedShape) (l : B → ℕ) (b : B) :
    generatedClassEdgeCount τ (growLength l b t)=generatedClassEdgeCount τ l+t := by
  simp only [generatedClassEdgeCount,Finset.sum_add_distrib]
  rw [sum_growLength]
  omega

theorem leading_rawInsert_deficit (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (p : Fin (l b+1)) (g : GramWickPattern t)
    (W : GramPatternPairing g) (ht : 0< t) (hδ : gramDimensionDeficit g=0) (P : RawPairing τ k l) :
    generatedClassDeficit τ k (growLength l b t) next (rawInsert τ k l b p W.val P)=
      generatedClassDeficit τ k l next P := by
  have hr:=rowQuotient_card τ k l b p g W ht hδ P
  change generatedRowCount τ k (growLength l b t) (rawInsert τ k l b p W.val P)=
    generatedRowCount τ k l P+Nat.card (Quotient g.sample)-1 at hr
  have hc:=circleQuotient_card τ k l next b p W.val P
  have hm : gramCoordinateSetoid W.val=g.coordinate :=
    congrArg GramWickPattern.coordinate (gramMinimalPattern_eq_of_zero_deficit g W ht hδ)
  rw [hm] at hc
  change generatedCircleCount τ k (growLength l b t) next (rawInsert τ k l b p W.val P)=
    generatedCircleCount τ k l next P+Nat.card (Quotient g.coordinate) at hc
  let : Nonempty (Quotient g.sample):=⟨localRowRoot g ht⟩
  have hp : 0< Nat.card (Quotient g.sample):=Nat.card_pos
  have hs : 1≤ generatedRowCount τ k l P+Nat.card (Quotient g.sample) := by omega
  have hz:=hδ
  unfold gramDimensionDeficit at hz
  unfold generatedClassDeficit
  rw [hr,hc,interval_edgeCount,Nat.cast_sub hs]
  push_cast at hz ⊢
  omega

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_label_coordinates` -/

section

/-! # Literal source and port coordinates of a genuine leading graft

The old source maps remain in the retained summand. Every local original
Gram coordinate lies in the separate local summand; its sample root is
shared only at the actual boundary row.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t : ℕ}
namespace FreeInterval

noncomputable def intervalEdge (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin t) :
    Fin (growLength l b t b) :=
  ⟨p.val+e.val,by rw [growLength_same];have hp:=p.isLt;have he:=e.isLt;omega⟩

section Fixed
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0 < t) (hδ : gramDimensionDeficit g=0) (P : RawPairing τ k l)

theorem rowQuotient_source (c : B) (a : Fin ((τ c).squares+1)) :
    rowQuotientEquiv τ k l b p g W ht hδ P
      (generatedSourceRowClass τ k (growLength l b t) (rawInsert τ k l b p W.val P) c a)=
        Sum.inl (generatedSourceRowClass τ k l P c a) := by
  induction a using Fin.cases with
  | zero => exact rowLabel_walk_last τ k l b p g ht P c
  | succ a => exact rowLabel_source τ k l b p g ht P ⟨c,a⟩

omit [Fintype B] in
theorem circleQuotient_source (c : B) (a : Fin ((τ c).interior+4)) :
    circleQuotientEquiv τ k l next b p W.val P
      (generatedSourceCircleClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P) c a)=
        Sum.inl (generatedSourceCircleClass τ k l next P c a) := by
  have h:=circleLabel_old τ k l next b p W.val P (Sum.inl ⟨c,a⟩)
  rw [circleEquiv_source] at h
  exact h

omit [Fintype B] in
theorem circleQuotient_outer (c : B) (u : Fin 2) :
    circleQuotientEquiv τ k l next b p W.val P
      (Quotient.mk _ (Sum.inr (Sum.inl (c,u))))=
        Sum.inl (Quotient.mk _ (Sum.inr (Sum.inl (c,u)))) := by
  have h:=circleLabel_old τ k l next b p W.val P (Sum.inr (Sum.inl (c,u)))
  rw [circleEquiv_outer] at h
  exact h

omit [Fintype B] in
theorem circleEquiv_gram_retained (c : B) (e : Fin (l c)) (u : Fin 2) :
    circleEquiv (t:=t) τ l b p (Sum.inl (Sum.inr (Sum.inr ⟨c,e,u⟩)))=
      Sum.inr (Sum.inr ⟨c,retainedEdge (t:=t) l b p c e,u⟩) := by
  have h:=factorCircle_old (t:=t) τ l b p ⟨c,Sum.inr (gramOutgoingSlot e u).1⟩
  rw [factorEquiv_old_literal] at h
  fin_cases u <;> exact h.symm

omit [Fintype B] in
theorem circleEquiv_gram_interval (e : Fin t) (u : Fin 2) :
    circleEquiv (t:=t) τ l b p (Sum.inr (e,u))=
      Sum.inr (Sum.inr ⟨b,intervalEdge (t:=t) l b p e,u⟩) := by
  have h:=factorCircle_new (t:=t) τ l b p (gramOutgoingSlot e u).1
  rw [factorEquiv_new_literal] at h
  fin_cases u <;> exact h.symm

omit [Fintype B] in
theorem circleQuotient_retained (c : B) (e : Fin (l c)) (u : Fin 2) :
    circleQuotientEquiv τ k l next b p W.val P
      (generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P)
        c (retainedEdge (t:=t) l b p c e) u)=
          Sum.inl (generatedGramClass τ k l next P c e u) := by
  have h:=circleLabel_old τ k l next b p W.val P (Sum.inr (Sum.inr ⟨c,e,u⟩))
  rw [circleEquiv_gram_retained] at h
  exact h

omit [Fintype B] in
theorem circleQuotient_interval (e : Fin t) (u : Fin 2) :
    circleQuotientEquiv τ k l next b p W.val P
      (generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P)
        b (intervalEdge (t:=t) l b p e) u)=
          Sum.inr (Quotient.mk (gramCoordinateSetoid W.val) (e,u)) := by
  have h:=circleLabel_new τ k l next b p W.val P (e,u)
  rw [circleEquiv_gram_interval] at h
  exact h
end Fixed

omit [Fintype B] in
theorem gramEdge_old_or_interval (l : B → ℕ) (b : B) (p : Fin (l b+1)) (c : B)
    (e : Fin (growLength l b t c)) :
    (∃f : Fin (l c),e=retainedEdge (t:=t) l b p c f) ∨
      ∃h : c=b,∃f : Fin t,Fin.cast (congrArg (growLength l b t) h) e=intervalEdge (t:=t) l b p f := by
  by_cases hc:c=b
  · subst c
    have he:e.val < l b+t:=by simpa only [growLength_same] using e.isLt
    by_cases h0:e.val < p.val
    · left
      refine ⟨⟨e.val,by have hp:=p.isLt;omega⟩,?_⟩
      apply Fin.ext
      change e.val=(if b=b ∧ p.val ≤ e.val then e.val+t else e.val)
      simp only [true_and,show ¬p.val ≤ e.val from by omega,ite_false]
    · by_cases h1:e.val < p.val+t
      · right
        refine ⟨rfl,⟨e.val-p.val,by omega⟩,?_⟩
        apply Fin.ext
        change e.val=p.val+(e.val-p.val)
        omega
      · left
        refine ⟨⟨e.val-t,by omega⟩,?_⟩
        apply Fin.ext
        change e.val=(if b=b ∧ p.val ≤ e.val-t then e.val-t+t else e.val-t)
        simp only [true_and,show p.val ≤ e.val-t from by omega,ite_true]
        omega
  · left
    refine ⟨⟨e.val,by simpa only [growLength_other l b c hc] using e.isLt⟩,?_⟩
    apply Fin.ext
    change e.val=(if c=b ∧ p.val ≤ e.val then e.val+t else e.val)
    simp only [hc,false_and,ite_false]

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
