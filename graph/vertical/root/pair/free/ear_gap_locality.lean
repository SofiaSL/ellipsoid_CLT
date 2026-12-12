import graph.vertical.root.pair.retained.gap_locality
import graph.vertical.root.pair.deleted.row_paths
import graph.vertical.root.pair.free.bubble_forward_regular

/-!
# Ear gap locality

This module collects the following parts, each in its own section:

- `ear_retained_maps`: Actual chronological retained maps for both protected free-ear deletions
- `ear_deleted_rows`: Actual retained-factor row joins use deleted ear slots only
- `ear_gap_locality`: Individual chronological gaps are respected by each actual ear cut
-/

/-! ## `ear_retained_maps` -/

section

/-! # Actual chronological retained maps for both protected free-ear deletions

The maps use the literal one-edge/two-edge cut positions. They fix all
source slots and intertwine the genuine old and new original matchings.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

omit [Fintype B] in
private theorem retainedOriginalSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s:=Fin.ext hv
  subst s
  rfl

noncomputable def loopRetainedEdges (l : B → ℕ) (b : B) (e : Fin (l b))
    (c : B) : Fin (loopLowerLength l b c) ↪ Fin (l c) where
  toFun f := Fin.cast (congrFun (loopGrow_eq l b e) c)
    (FreeLoop.retainedEdge (loopLowerLength l b) b (loopGap l b e) c f)
  inj' := by
    intro f g h
    have hv:=congrArg Fin.val h
    change (if c=b ∧ (loopGap l b e).val ≤ f.val then f.val+1 else f.val)=
      (if c=b ∧ (loopGap l b e).val ≤ g.val then g.val+1 else g.val) at hv
    apply Fin.ext
    by_cases hc : c=b
    · subst c
      simp only [true_and] at hv
      split_ifs at hv <;> omega
    · simp only [hc,false_and,ite_false] at hv
      exact hv

omit [Fintype B] in
theorem loopRetainedEdges_strictMono (l : B → ℕ) (b : B) (e : Fin (l b)) (c : B) :
    StrictMono (loopRetainedEdges l b e c) := by
  intro f g hfg
  change (if c=b ∧ (loopGap l b e).val ≤ f.val then f.val+1 else f.val)<
    (if c=b ∧ (loopGap l b e).val ≤ g.val then g.val+1 else g.val)
  have hv : f.val< g.val:=hfg
  by_cases hc : c=b
  · subst c
    simp only [true_and]
    split_ifs <;> omega
  · simp only [hc,false_and,ite_false]
    exact hv

omit [Fintype B] in
theorem loopRetainedEdges_slot (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (b : B) (e : Fin (l b)) (z : GlobalSlots (productDegree τ k (loopLowerLength l b))) :
    retainedSlotMap τ k (loopRetainedEdges l b e) z=
      slotLengthEquiv τ k (loopGrow_eq l b e)
        (FreeLoop.slotEquiv τ k (loopLowerLength l b) b (loopGap l b e) (Sum.inl z)) := by
  apply retainedOriginalSlot_ext
  · rw [retainedSlotMap_factor,slotLengthEquiv_factor,FreeLoop.slotEquiv_old_factor]
    rcases z with ⟨⟨c,f⟩,u⟩
    cases f with
    | inl f =>
      rw [FreeLoop.factorEquiv_source_literal,factorLengthEquiv_source]
      rfl
    | inr f =>
      rcases f with ⟨f,v⟩
      rw [FreeLoop.factorEquiv_old_literal,factorLengthEquiv_gram]
      rfl
  · rw [retainedSlotMap_ordinal,slotLengthEquiv_ordinal]
    rfl

noncomputable def bubbleRetainedEdges (l : B → ℕ) (b : B) (q : Fin (l b)) (hq : 0 < q.val)
    (c : B) : Fin (bubbleLowerLength l b c) ↪ Fin (l c) where
  toFun f := Fin.cast (congrFun (bubbleGrow_eq l b q hq) c)
    (FreeBubble.retainedEdge (bubbleLowerLength l b) b (bubbleGap l b q hq) c f)
  inj' := by
    intro f g h
    have hv:=congrArg Fin.val h
    change (if c=b ∧ (bubbleGap l b q hq).val ≤ f.val then f.val+2 else f.val)=
      (if c=b ∧ (bubbleGap l b q hq).val ≤ g.val then g.val+2 else g.val) at hv
    apply Fin.ext
    by_cases hc : c=b
    · subst c
      simp only [true_and] at hv
      split_ifs at hv <;> omega
    · simp only [hc,false_and,ite_false] at hv
      exact hv

omit [Fintype B] in
theorem bubbleRetainedEdges_strictMono (l : B → ℕ) (b : B) (q : Fin (l b)) (hq : 0 < q.val) (c : B) :
    StrictMono (bubbleRetainedEdges l b q hq c) := by
  intro f g hfg
  change (if c=b ∧ (bubbleGap l b q hq).val ≤ f.val then f.val+2 else f.val)<
    (if c=b ∧ (bubbleGap l b q hq).val ≤ g.val then g.val+2 else g.val)
  have hv : f.val< g.val:=hfg
  by_cases hc : c=b
  · subst c
    simp only [true_and]
    split_ifs <;> omega
  · simp only [hc,false_and,ite_false]
    exact hv

omit [Fintype B] in
theorem bubbleRetainedEdges_slot (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (b : B) (q : Fin (l b)) (hq : 0 < q.val) (z : GlobalSlots (productDegree τ k (bubbleLowerLength l b))) :
    retainedSlotMap τ k (bubbleRetainedEdges l b q hq) z=
      slotLengthEquiv τ k (bubbleGrow_eq l b q hq)
        (FreeBubble.slotEquiv τ k (bubbleLowerLength l b) b (bubbleGap l b q hq) (Sum.inl z)) := by
  apply retainedOriginalSlot_ext
  · rw [retainedSlotMap_factor,slotLengthEquiv_factor,FreeBubble.slotEquiv_old_factor]
    rcases z with ⟨⟨c,f⟩,u⟩
    cases f with
    | inl f =>
      rw [FreeBubble.factorEquiv_source_literal,factorLengthEquiv_source]
      rfl
    | inr f =>
      rcases f with ⟨f,v⟩
      rw [FreeBubble.factorEquiv_old_literal,factorLengthEquiv_gram]
      rfl
  · rw [retainedSlotMap_ordinal,slotLengthEquiv_ordinal]
    rfl

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B)

omit [Fintype B] in
theorem eraseLoopWord_retains (e : Fin (l b)) (he : loopAt τ k next X b e) :
    Retains τ k next X (eraseLoopWord τ k next X b e he)
      (loopRetainedEdges l b e) := by
  intro z
  rw [loopRetainedEdges_slot,wordCast_raw_inverse]
  have hm : (loopUpperWord τ k next X b e).1.val
      (FreeLoop.slotEquiv τ k (loopLowerLength l b) b (loopGap l b e) (Sum.inl z))=
        FreeLoop.slotEquiv τ k (loopLowerLength l b) b (loopGap l b e)
          (Sum.inl ((eraseLoopWord τ k next X b e he).1.val z)) := by
    rw [←eraseLoopWord_raw_rebuild τ k next X b e he,FreeLoop.rawInsert_old]
  change slotLengthEquiv τ k (loopGrow_eq l b e)
      ((loopUpperWord τ k next X b e).1.val _) = _
  rw [hm]
  exact (loopRetainedEdges_slot τ k l b e _).symm

theorem eraseBubbleWord_retains (q : Fin (l b)) (hq : bubbleAt τ k next X b q) :
    Retains τ k next X (eraseBubbleWord τ k next X b q hq)
      (bubbleRetainedEdges l b q hq.1) := by
  intro z
  rw [bubbleRetainedEdges_slot,wordCast_raw_inverse]
  have hm : (bubbleUpperWord τ k next X b q hq.1).1.val
      (FreeBubble.slotEquiv τ k (bubbleLowerLength l b) b (bubbleGap l b q hq.1) (Sum.inl z))=
        FreeBubble.slotEquiv τ k (bubbleLowerLength l b) b (bubbleGap l b q hq.1)
          (Sum.inl ((eraseBubbleWord τ k next X b q hq).1.val z)) := by
    rw [←eraseBubbleWord_raw_rebuild τ k next X b q hq,FreeBubble.rawInsert_old]
  change slotLengthEquiv τ k (bubbleGrow_eq l b q hq.1)
      ((bubbleUpperWord τ k next X b q hq.1).1.val _) = _
  rw [hm]
  exact (bubbleRetainedEdges_slot τ k l b q hq.1 _).symm

end Actual
end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ear_deleted_rows` -/

section

/-! # Actual retained-factor row joins use deleted ear slots only

Each one-edge or two-edge cut has a literal new-slot boundary mate. The
physical-row kernel proof therefore uses no retained original mate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

omit [Fintype B] in
private theorem deletedRowOriginalSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s:=Fin.ext hv
  subst s
  rfl

noncomputable def loopOldEdges (l : B → ℕ) (b : B) (p : Fin (l b+1)) (c : B) :
    Fin (l c) ↪ Fin (FreeLoop.growLength l b c) where
  toFun := FreeLoop.retainedEdge l b p c
  inj' := by
    intro e f h
    have hv:=congrArg Fin.val h
    change (if c=b ∧ p.val ≤ e.val then e.val+1 else e.val)=
      (if c=b ∧ p.val ≤ f.val then f.val+1 else f.val) at hv
    apply Fin.ext
    by_cases hc : c=b
    · subst c
      simp only [true_and] at hv
      split_ifs at hv <;> omega
    · simp only [hc,false_and,ite_false] at hv
      exact hv

omit [Fintype B] in
theorem loopOldEdges_slot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GlobalSlots (productDegree τ k l)) :
    retainedSlotMap τ k (loopOldEdges l b p) z=FreeLoop.slotEquiv τ k l b p (Sum.inl z) := by
  rcases z with ⟨⟨c,f⟩,a⟩
  apply deletedRowOriginalSlot_ext
  · rw [retainedSlotMap_factor,FreeLoop.slotEquiv_old_factor]
    cases f with
    | inl f => exact (FreeLoop.factorEquiv_source_literal τ l b c p f).symm
    | inr f => exact (FreeLoop.factorEquiv_old_literal τ l b c p f.1 f.2).symm
  · rfl

omit [Fintype B] in
theorem loopOldEdges_row (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (x : PhysicalRow τ l) :
    retainedRowMap τ (loopOldEdges l b p) x=FreeLoop.rowEquiv τ l b p (Sum.inl x) := by
  cases x with
  | inl x => rw [FreeLoop.rowEquiv_source];rfl
  | inr x =>
    rcases x with ⟨c,a⟩
    rw [FreeLoop.rowEquiv_walk_literal]
    apply congrArg (fun a : Fin (FreeLoop.growLength l b c+1) => (Sum.inr ⟨c,a⟩ : PhysicalRow τ (FreeLoop.growLength l b)))
    refine Fin.cases ?_ (fun e => ?_) a
    · rw [retainedPositionMap_zero]
      apply Fin.ext
      change 0=(if c=b ∧ p.val<0 then 0+1 else 0)
      simp
    · rw [retainedPositionMap_succ,FreeLoop.retainedPosition_succ]
      rfl

omit [Fintype B] in
theorem loopOldEdges_new_slot_not_mem (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (w : GramWickSlot 1) :
    FreeLoop.slotEquiv τ k l b p (Sum.inr w) ∉ Set.range (retainedSlotMap τ k (loopOldEdges l b p)) := by
  rintro ⟨z,hz⟩
  rw [loopOldEdges_slot] at hz
  have h:=(FreeLoop.slotEquiv τ k l b p).injective hz
  cases h

omit [Fintype B] in
theorem loopRawInsert_deletedRowRetains (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) :
    DeletedRowRetains τ k (FreeLoop.rawInsert τ k l b p P) (loopOldEdges l b p) := by
  let R:=deletedRowSetoid τ k (FreeLoop.rawInsert τ k l b p P) (loopOldEdges l b p)
  have hj : R.r (FreeLoop.rowEquiv τ l b p (Sum.inl (Sum.inr ⟨b,p⟩)))
      (FreeLoop.rowEquiv τ l b p (Sum.inr 0)) := by
    have hg:=deletedRowSetoid_mate τ k (FreeLoop.rawInsert τ k l b p P) (loopOldEdges l b p)
      (FreeLoop.slotEquiv τ k l b p (Sum.inr (gramOutgoingSlot (0 : Fin 1) 0)))
      (loopOldEdges_new_slot_not_mem τ k l b p _)
    rw [FreeLoop.rawInsert_new,gramOneLoopRawPairing_outgoing,FreeLoop.slotEquiv_new_outgoing,
      FreeLoop.slotEquiv_new_incoming,freeOutgoingSlot_row,gramEdgeRightSlot_row,
      FreeLoop.upperEdge_castSucc_position,FreeLoop.upperEdge_succ_position] at hg
    rw [FreeLoop.rowEquiv_walk_literal,FreeLoop.rowEquiv_new_literal]
    have he : FreeLoop.retainedPosition l b p b p=FreeLoop.loopPosition l b p 0 := by
      apply Fin.ext
      change (if b=b ∧ p.val< p.val then p.val+1 else p.val)=p.val+0
      simp
    rw [he]
    exact R.symm hg
  have hk:=FreeLoop.rowCollapse_kernel_le τ l b p R hj
  intro z
  rw [loopOldEdges_slot,loopOldEdges_row]
  apply hk
  exact (FreeLoop.slotRow_old_collapse τ k l b p z).trans (FreeLoop.rowCollapse_old τ l b p (factorRow τ l z.1)).symm

noncomputable def bubbleOldEdges (l : B → ℕ) (b : B) (p : Fin (l b+1)) (c : B) :
    Fin (l c) ↪ Fin (FreeBubble.growLength l b c) where
  toFun := FreeBubble.retainedEdge l b p c
  inj' := by
    intro e f h
    have hv:=congrArg Fin.val h
    change (if c=b ∧ p.val ≤ e.val then e.val+2 else e.val)=
      (if c=b ∧ p.val ≤ f.val then f.val+2 else f.val) at hv
    apply Fin.ext
    by_cases hc : c=b
    · subst c
      simp only [true_and] at hv
      split_ifs at hv <;> omega
    · simp only [hc,false_and,ite_false] at hv
      exact hv

omit [Fintype B] in
theorem bubbleOldEdges_slot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GlobalSlots (productDegree τ k l)) :
    retainedSlotMap τ k (bubbleOldEdges l b p) z=FreeBubble.slotEquiv τ k l b p (Sum.inl z) := by
  rcases z with ⟨⟨c,f⟩,a⟩
  apply deletedRowOriginalSlot_ext
  · rw [retainedSlotMap_factor,FreeBubble.slotEquiv_old_factor]
    cases f with
    | inl f => exact (FreeBubble.factorEquiv_source_literal τ l b c p f).symm
    | inr f => exact (FreeBubble.factorEquiv_old_literal τ l b c p f.1 f.2).symm
  · rfl

omit [Fintype B] in
theorem bubbleOldEdges_row (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (x : PhysicalRow τ l) :
    retainedRowMap τ (bubbleOldEdges l b p) x=FreeBubble.rowEquiv τ l b p (Sum.inl x) := by
  cases x with
  | inl x => rw [FreeBubble.rowEquiv_source];rfl
  | inr x =>
    rcases x with ⟨c,a⟩
    rw [FreeBubble.rowEquiv_walk_literal]
    apply congrArg (fun a : Fin (FreeBubble.growLength l b c+1) => (Sum.inr ⟨c,a⟩ : PhysicalRow τ (FreeBubble.growLength l b)))
    refine Fin.cases ?_ (fun e => ?_) a
    · rw [retainedPositionMap_zero]
      apply Fin.ext
      change 0=(if c=b ∧ p.val<0 then 0+2 else 0)
      simp
    · rw [retainedPositionMap_succ,FreeBubble.retainedPosition_succ]
      rfl

omit [Fintype B] in
theorem bubbleOldEdges_new_slot_not_mem (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (w : GramWickSlot 2) :
    FreeBubble.slotEquiv τ k l b p (Sum.inr w) ∉ Set.range (retainedSlotMap τ k (bubbleOldEdges l b p)) := by
  rintro ⟨z,hz⟩
  rw [bubbleOldEdges_slot] at hz
  have h:=(FreeBubble.slotEquiv τ k l b p).injective hz
  cases h

omit [Fintype B] in
theorem bubbleRawInsert_deletedRowRetains (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    DeletedRowRetains τ k (FreeBubble.rawInsert τ k l b p π P) (bubbleOldEdges l b p) := by
  let R:=deletedRowSetoid τ k (FreeBubble.rawInsert τ k l b p π P) (bubbleOldEdges l b p)
  have hj : R.r (FreeBubble.rowEquiv τ l b p (Sum.inl (Sum.inr ⟨b,p⟩)))
      (FreeBubble.rowEquiv τ l b p (Sum.inr 1)) := by
    have hg:=deletedRowSetoid_mate τ k (FreeBubble.rawInsert τ k l b p π P) (bubbleOldEdges l b p)
      (FreeBubble.slotEquiv τ k l b p (Sum.inr (gramIncomingSlot (1 : Fin 2) 0)))
      (bubbleOldEdges_new_slot_not_mem τ k l b p _)
    rw [FreeBubble.rawInsert_new,FreeBubble.localRaw_other,FreeBubble.slotEquiv_new_outgoing,
      FreeBubble.slotEquiv_new_incoming,freeOutgoingSlot_row,gramEdgeRightSlot_row,
      FreeBubble.upperEdge_castSucc_position,FreeBubble.upperEdge_succ_position] at hg
    rw [FreeBubble.rowEquiv_walk_literal,FreeBubble.rowEquiv_new_literal]
    have he : FreeBubble.retainedPosition l b p b p=FreeBubble.bubblePosition l b p 0 := by
      apply Fin.ext
      change (if b=b ∧ p.val< p.val then p.val+2 else p.val)=p.val+0
      simp
    rw [he]
    exact hg
  have hk:=FreeBubble.rowCollapse_kernel_le τ l b p R hj
  intro z
  rw [bubbleOldEdges_slot,bubbleOldEdges_row]
  apply hk
  exact (FreeBubble.slotRow_old_collapse τ k l b p z).trans (FreeBubble.rowCollapse_old τ l b p (factorRow τ l z.1)).symm

omit [Fintype B] in
theorem deletedRowRetains_wordCast (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r s : B → ℕ} (h : r=s) (X : Word τ k next d m s)
    (E : ∀ b,Fin (l b) ↪ Fin (r b))
    (hR : DeletedRowRetains τ k (wordCast τ k next h.symm X).1 E) :
    DeletedRowRetains τ k X.1 (fun b => (E b).trans (finCongr (congrFun h b)).toEmbedding) := by
  cases h
  exact hR

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B)

omit [Fintype B] in
theorem eraseLoopWord_deletedRowRetains (e : Fin (l b)) (he : loopAt τ k next X b e) :
    DeletedRowRetains τ k X.1 (loopRetainedEdges l b e) := by
  change DeletedRowRetains τ k X.1 (fun c =>
    (loopOldEdges (loopLowerLength l b) b (loopGap l b e) c).trans
      (finCongr (congrFun (loopGrow_eq l b e) c)).toEmbedding)
  apply deletedRowRetains_wordCast τ k next (loopGrow_eq l b e) X
  change DeletedRowRetains τ k (loopUpperWord τ k next X b e).1 _
  rw [←eraseLoopWord_raw_rebuild τ k next X b e he]
  exact loopRawInsert_deletedRowRetains τ k (loopLowerLength l b) b (loopGap l b e) _

theorem eraseBubbleWord_deletedRowRetains (q : Fin (l b)) (hq : bubbleAt τ k next X b q) :
    DeletedRowRetains τ k X.1 (bubbleRetainedEdges l b q hq.1) := by
  change DeletedRowRetains τ k X.1 (fun c =>
    (bubbleOldEdges (bubbleLowerLength l b) b (bubbleGap l b q hq.1) c).trans
      (finCongr (congrFun (bubbleGrow_eq l b q hq.1) c)).toEmbedding)
  apply deletedRowRetains_wordCast τ k next (bubbleGrow_eq l b q hq.1) X
  change DeletedRowRetains τ k (bubbleUpperWord τ k next X b q hq.1).1 _
  rw [←eraseBubbleWord_raw_rebuild τ k next X b q hq]
  exact bubbleRawInsert_deletedRowRetains τ k (bubbleLowerLength l b) b (bubbleGap l b q hq.1)
    (bubbleOrientation τ k next X b q hq) _

end Actual
end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ear_gap_locality` -/

section

/-! # Individual chronological gaps are respected by each actual ear cut

The proof uses the literal original-slot decomposition and the actual raw
rebuild. Deleted mates stay in the selected copy and on the same side of
every retained edge; this is stronger than total deleted-range closure.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar
section Facts
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B)

omit [Fintype B] in
theorem eraseLoopWord_deletedIntervals (e : Fin (l b)) (he : loopAt τ k next X b e) :
    DeletedIntervals τ k X.1 (loopRetainedEdges l b e) := by
  intro z hz
  let Q : GramRawPairing 1:=gramOneLoopRawPairing
  let h:=loopGrow_eq l b e
  have hfactor (w : GramWickSlot 1) :
      (slotLengthEquiv τ k h (FreeLoop.slotEquiv τ k (loopLowerLength l b) b (loopGap l b e) (Sum.inr w))).1=
        ⟨b,Sum.inr (Fin.cast (congrFun h b) (FreeLoop.upperEdge (loopLowerLength l b) b (loopGap l b e) w.1.1),w.1.2)⟩ := by
    rw [slotLengthEquiv_factor,FreeLoop.slotEquiv_new_factor]
    rcases w with ⟨⟨a,u⟩,r⟩
    rw [FreeLoop.factorEquiv_new_literal,factorLengthEquiv_gram]
  obtain ⟨a,ha⟩:=(FreeLoop.slotEquiv τ k (loopLowerLength l b) b (loopGap l b e)).surjective
    ((slotLengthEquiv τ k h).symm z)
  have hza : slotLengthEquiv τ k h (FreeLoop.slotEquiv τ k (loopLowerLength l b) b (loopGap l b e) a)=z :=
    (congrArg (slotLengthEquiv τ k h) ha).trans ((slotLengthEquiv τ k h).apply_symm_apply z)
  cases a with
  | inl w =>
    exact False.elim (hz ⟨w,(loopRetainedEdges_slot τ k l b e w).trans hza⟩)
  | inr w =>
    have hm : X.1.val z=slotLengthEquiv τ k h
        (FreeLoop.slotEquiv τ k (loopLowerLength l b) b (loopGap l b e) (Sum.inr (Q.val w))) := by
      rw [←hza,wordCast_raw_inverse]
      change slotLengthEquiv τ k h
        ((loopUpperWord τ k next X b e).1.val
          (FreeLoop.slotEquiv τ k (loopLowerLength l b) b (loopGap l b e) (Sum.inr w))) = _
      rw [←eraseLoopWord_raw_rebuild τ k next X b e he,FreeLoop.rawInsert_new]
    refine ⟨b,Fin.cast (congrFun h b) (FreeLoop.upperEdge (loopLowerLength l b) b (loopGap l b e) w.1.1),
      Fin.cast (congrFun h b) (FreeLoop.upperEdge (loopLowerLength l b) b (loopGap l b e) (Q.val w).1.1),
        w.1.2,(Q.val w).1.2,?_,?_,?_⟩
    · exact (congrArg (fun x : GlobalSlots (productDegree τ k l) => x.1) hza).symm.trans (hfactor w)
    · exact (congrArg (fun x : GlobalSlots (productDegree τ k l) => x.1) hm).trans (hfactor (Q.val w))
    · intro a
      change ((if b=b ∧ (loopGap l b e).val ≤ a.val then a.val+1 else a.val)<
        (loopGap l b e).val+w.1.1.val) ↔
        ((if b=b ∧ (loopGap l b e).val ≤ a.val then a.val+1 else a.val)<
          (loopGap l b e).val+(Q.val w).1.1.val)
      have hw:=w.1.1.isLt
      have hv:=(Q.val w).1.1.isLt
      simp only [true_and]
      split_ifs <;> omega

theorem eraseBubbleWord_deletedIntervals (q : Fin (l b)) (hq : bubbleAt τ k next X b q) :
    DeletedIntervals τ k X.1 (bubbleRetainedEdges l b q hq.1) := by
  intro z hz
  let Q : GramRawPairing 2:=FreeBubble.localRaw (bubbleOrientation τ k next X b q hq)
  let h:=bubbleGrow_eq l b q hq.1
  have hfactor (w : GramWickSlot 2) :
      (slotLengthEquiv τ k h (FreeBubble.slotEquiv τ k (bubbleLowerLength l b) b (bubbleGap l b q hq.1) (Sum.inr w))).1=
        ⟨b,Sum.inr (Fin.cast (congrFun h b) (FreeBubble.upperEdge (bubbleLowerLength l b) b (bubbleGap l b q hq.1) w.1.1),w.1.2)⟩ := by
    rw [slotLengthEquiv_factor,FreeBubble.slotEquiv_new_factor]
    rcases w with ⟨⟨a,u⟩,r⟩
    rw [FreeBubble.factorEquiv_new_literal,factorLengthEquiv_gram]
  obtain ⟨a,ha⟩:=(FreeBubble.slotEquiv τ k (bubbleLowerLength l b) b (bubbleGap l b q hq.1)).surjective
    ((slotLengthEquiv τ k h).symm z)
  have hza : slotLengthEquiv τ k h (FreeBubble.slotEquiv τ k (bubbleLowerLength l b) b (bubbleGap l b q hq.1) a)=z :=
    (congrArg (slotLengthEquiv τ k h) ha).trans ((slotLengthEquiv τ k h).apply_symm_apply z)
  cases a with
  | inl w =>
    exact False.elim (hz ⟨w,(bubbleRetainedEdges_slot τ k l b q hq.1 w).trans hza⟩)
  | inr w =>
    have hm : X.1.val z=slotLengthEquiv τ k h
        (FreeBubble.slotEquiv τ k (bubbleLowerLength l b) b (bubbleGap l b q hq.1) (Sum.inr (Q.val w))) := by
      rw [←hza,wordCast_raw_inverse]
      change slotLengthEquiv τ k h
        ((bubbleUpperWord τ k next X b q hq.1).1.val
          (FreeBubble.slotEquiv τ k (bubbleLowerLength l b) b (bubbleGap l b q hq.1) (Sum.inr w))) = _
      rw [←eraseBubbleWord_raw_rebuild τ k next X b q hq,FreeBubble.rawInsert_new]
    refine ⟨b,Fin.cast (congrFun h b) (FreeBubble.upperEdge (bubbleLowerLength l b) b (bubbleGap l b q hq.1) w.1.1),
      Fin.cast (congrFun h b) (FreeBubble.upperEdge (bubbleLowerLength l b) b (bubbleGap l b q hq.1) (Q.val w).1.1),
        w.1.2,(Q.val w).1.2,?_,?_,?_⟩
    · exact (congrArg (fun x : GlobalSlots (productDegree τ k l) => x.1) hza).symm.trans (hfactor w)
    · exact (congrArg (fun x : GlobalSlots (productDegree τ k l) => x.1) hm).trans (hfactor (Q.val w))
    · intro a
      change ((if b=b ∧ (bubbleGap l b q hq.1).val ≤ a.val then a.val+2 else a.val)<
        (bubbleGap l b q hq.1).val+w.1.1.val) ↔
        ((if b=b ∧ (bubbleGap l b q hq.1).val ≤ a.val then a.val+2 else a.val)<
          (bubbleGap l b q hq.1).val+(Q.val w).1.1.val)
      have hw:=w.1.1.isLt
      have hv:=(Q.val w).1.1.isLt
      simp only [true_and]
      split_ifs <;> omega

end Facts
end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
