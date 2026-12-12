import graph.vertical.root.pair.free.loop
import graph.vertical.root.pair.generated.label_equiv

/-!
# Loop numeric erasure

This module collects the following parts, each in its own section:

- `loop_row_transport`: Original sample transport and the actual free-loop boundary join
- `loop_row_kernel`: Exact generated sample quotient of the actual free-loop primitive
- `loop_numeric_erasure`: Actual numeric shorter word and generated counts after loop erasure
-/

/-! ## `loop_row_transport` -/

section

/-! # Original sample transport and the actual free-loop boundary join

Every retained factor commutes with sample collapse, including initial
and terminal root incidences. Actual new mates join the sole repeated
physical sample position; no generated sample kernel is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeLoop

theorem rowEquiv_walk_literal (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (q : Fin (l c+1)) :
    rowEquiv τ l b p (Sum.inl (Sum.inr ⟨c,q⟩)) = Sum.inr ⟨c,retainedPosition l b p c q⟩ := by
  by_cases hc : c=b
  · subst c
    rw [rowEquiv_walk_same]
    apply congrArg (fun r : Fin (growLength l b b+1) =>
      (Sum.inr (⟨b,r⟩ : WalkRows (growLength l b)) : PhysicalRow τ (growLength l b)))
    apply Fin.ext
    change (if q.val < p.val+1 then q.val else q.val+1) =
      (if b=b ∧ p.val < q.val then q.val+1 else q.val)
    simp only [true_and]
    split_ifs <;> omega
  · rw [rowEquiv_walk_other τ l b c hc]
    apply congrArg (fun r : Fin (growLength l b c+1) =>
      (Sum.inr (⟨c,r⟩ : WalkRows (growLength l b)) : PhysicalRow τ (growLength l b)))
    apply Fin.ext
    change q.val = (if c=b ∧ p.val < q.val then q.val+1 else q.val)
    simp only [hc,false_and,ite_false]

theorem rowEquiv_new_literal (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (j : Fin 1) :
    rowEquiv τ l b p (Sum.inr j) = Sum.inr ⟨b,loopPosition l b p j.succ⟩ := by
  rw [rowEquiv_new]
  apply congrArg (fun r : Fin (growLength l b b+1) =>
    (Sum.inr (⟨b,r⟩ : WalkRows (growLength l b)) : PhysicalRow τ (growLength l b)))
  apply Fin.ext
  change p.val+1+j.val=p.val+(j.val+1)
  omega

theorem rowCollapse_source (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (x : SourceRows τ) :
    rowCollapse τ l b p (Sum.inl x) = Sum.inl x := by
  have h:=rowCollapse_old τ l b p (Sum.inl x)
  rw [rowEquiv_source] at h
  exact h

theorem rowCollapse_retained (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (q : Fin (l c+1)) :
    rowCollapse τ l b p (Sum.inr ⟨c,retainedPosition l b p c q⟩) = Sum.inr ⟨c,q⟩ := by
  have h:=rowCollapse_old τ l b p (Sum.inr ⟨c,q⟩)
  rw [rowEquiv_walk_literal] at h
  exact h

theorem rowCollapse_boundary_zero (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) :
    rowCollapse τ l b p (Sum.inr ⟨b,loopPosition l b p 0⟩) = Sum.inr ⟨b,p⟩ := by
  have he : retainedPosition l b p b p = loopPosition l b p 0 := by
    apply Fin.ext
    change (if b=b ∧ p.val < p.val then p.val+1 else p.val)=p.val+0
    simp
  rw [←he]
  exact rowCollapse_retained τ l b b p p

theorem rowCollapse_boundary_one (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) :
    rowCollapse τ l b p (Sum.inr ⟨b,loopPosition l b p 1⟩)=Sum.inr ⟨b,p⟩ := by
  have h:=rowCollapse_new τ l b p (0 : Fin 1)
  rw [rowEquiv_new_literal] at h
  simpa using h

theorem rowCollapse_walk_zero (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) :
    rowCollapse τ l b p (Sum.inr ⟨c,(0 : Fin (growLength l b c+1))⟩) =
      Sum.inr ⟨c,(0 : Fin (l c+1))⟩ := by
  have h:=rowCollapse_retained τ l b c p (0 : Fin (l c+1))
  rw [retainedPosition_zero] at h
  exact h

theorem rowCollapse_walk_last (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) :
    rowCollapse τ l b p (Sum.inr ⟨c,Fin.last (growLength l b c)⟩) =
      Sum.inr ⟨c,Fin.last (l c)⟩ := by
  by_cases hc : c=b
  · subst c
    by_cases hp : p.val=l b
    · have hl : Fin.last (growLength l b b)=loopPosition l b p 1 := by
        apply Fin.ext
        change growLength l b b=p.val+1
        rw [growLength_same,hp]
      have he : p=Fin.last (l b) := Fin.ext hp
      rw [hl,rowCollapse_boundary_one,he]
    · have he : retainedPosition l b p b (Fin.last (l b))=Fin.last (growLength l b b) := by
        apply Fin.ext
        change (if b=b ∧ p.val < l b then l b+1 else l b)=growLength l b b
        rw [growLength_same]
        have h:=p.isLt
        simp only [true_and]
        split_ifs <;> omega
      rw [←he]
      exact rowCollapse_retained τ l b b p _
  · have he : retainedPosition l b p c (Fin.last (l c))=Fin.last (growLength l b c) := by
      apply Fin.ext
      change (if c=b ∧ p.val < l c then l c+1 else l c)=growLength l b c
      simp [hc]
    rw [←he]
    exact rowCollapse_retained τ l b c p _

theorem rowCollapse_retained_left (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (e : Fin (l c)) :
    rowCollapse τ l b p (Sum.inr ⟨c,(retainedEdge l b p c e).castSucc⟩) =
      Sum.inr ⟨c,e.castSucc⟩ := by
  by_cases hc : c=b
  · subst c
    by_cases he : e.val=p.val
    · have h2 : (retainedEdge l b p b e).castSucc=loopPosition l b p 1 := by
        apply Fin.ext
        change (if b=b ∧ p.val ≤ e.val then e.val+1 else e.val)=p.val+1
        simp [he]
      have he' : e.castSucc=p := Fin.ext he
      rw [h2,rowCollapse_boundary_one,he']
    · have ht : (retainedEdge l b p b e).castSucc=retainedPosition l b p b e.castSucc := by
        apply Fin.ext
        change (if b=b ∧ p.val ≤ e.val then e.val+1 else e.val)=
          (if b=b ∧ p.val < e.val then e.val+1 else e.val)
        simp only [true_and]
        split_ifs <;> omega
      rw [ht]
      exact rowCollapse_retained τ l b b p _
  · have ht : (retainedEdge l b p c e).castSucc=retainedPosition l b p c e.castSucc := by
      apply Fin.ext
      simp [retainedEdge,retainedPosition,hc]
    rw [ht]
    exact rowCollapse_retained τ l b c p _

theorem rowCollapse_retained_right (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (e : Fin (l c)) :
    rowCollapse τ l b p (Sum.inr ⟨c,(retainedEdge l b p c e).succ⟩) =
      Sum.inr ⟨c,e.succ⟩ := by
  rw [←retainedPosition_succ]
  exact rowCollapse_retained τ l b c p _

theorem upperEdge_castSucc_position (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin 1) :
    (upperEdge l b p e).castSucc = loopPosition l b p e.castSucc := by apply Fin.ext;rfl

theorem upperEdge_succ_position (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin 1) :
    (upperEdge l b p e).succ = loopPosition l b p e.succ := by apply Fin.ext;change p.val+e.val+1=p.val+(e.val+1);omega

theorem rowCollapse_new_outgoing (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (e : Fin 1) (u : Fin 2) :
    rowCollapse τ l b p (factorRow τ (growLength l b) (slotEquiv τ k l b p
      (Sum.inr (gramOutgoingSlot e u))).1)=Sum.inr ⟨b,p⟩ := by
  rw [slotEquiv_new_outgoing,freeOutgoingSlot_row,upperEdge_castSucc_position]
  fin_cases e
  exact rowCollapse_boundary_zero τ l b p

theorem rowCollapse_new_incoming (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (e : Fin 1) (u : Fin 2) :
    rowCollapse τ l b p (factorRow τ (growLength l b) (slotEquiv τ k l b p
      (Sum.inr (gramIncomingSlot e u))).1)=Sum.inr ⟨b,p⟩ := by
  rw [slotEquiv_new_incoming,gramEdgeRightSlot_row,upperEdge_succ_position]
  fin_cases e
  exact rowCollapse_boundary_one τ l b p

theorem raw_boundary_join (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) :
    (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).r
      (rowEquiv τ l b p (Sum.inl (Sum.inr ⟨b,p⟩))) (rowEquiv τ l b p (Sum.inr 0)) := by
  have hg:=generatedRowSetoid_mate τ k (growLength l b) (rawInsert τ k l b p P)
    (slotEquiv τ k l b p (Sum.inr (gramOutgoingSlot (0 : Fin 1) 0)))
  rw [rawInsert_new,gramOneLoopRawPairing_outgoing,slotEquiv_new_outgoing,slotEquiv_new_incoming,
    freeOutgoingSlot_row,gramEdgeRightSlot_row,upperEdge_castSucc_position,upperEdge_succ_position] at hg
  rw [rowEquiv_walk_literal,rowEquiv_new_literal]
  have he : retainedPosition l b p b p=loopPosition l b p 0 := by
    apply Fin.ext
    change (if b=b ∧ p.val< p.val then p.val+1 else p.val)=p.val+0
    simp
  rw [he]
  exact (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).symm hg

theorem rowCollapse_kernel_le_inserted (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) :
    Setoid.ker (rowCollapse τ l b p) ≤ generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P) :=
  rowCollapse_kernel_le τ l b p _ (raw_boundary_join τ k l b p P)

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_row_kernel` -/

section

/-! # Exact generated sample quotient of the actual free-loop primitive

The two physical loop endpoints are genuinely joined by new mates, and
every retained sample generator lifts. The generated sample quotient is
therefore the old quotient, with no extra or deleted sample class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeLoop

theorem factorRow_old_collapse (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : ProductFactor τ l) :
    rowCollapse τ l b p (factorRow τ (growLength l b) (factorEquiv τ l b p (Sum.inl f))) =
      factorRow τ l f := by
  rcases f with ⟨c,f⟩
  cases f with
  | inl f =>
    rw [factorEquiv_source_literal]
    cases f with
    | inl x => exact rowCollapse_source τ l b p ⟨c,x.1⟩
    | inr u =>
      fin_cases u
      · exact rowCollapse_walk_zero τ l b c p
      · exact rowCollapse_walk_zero τ l b c p
      · exact rowCollapse_walk_last τ l b c p
      · exact rowCollapse_walk_last τ l b c p
      · exact rowCollapse_walk_last τ l b c p
      · exact rowCollapse_walk_last τ l b c p
  | inr x =>
    rcases x with ⟨e,u⟩
    rw [factorEquiv_old_literal]
    fin_cases u
    · exact rowCollapse_retained_left τ l b c p e
    · exact rowCollapse_retained_left τ l b c p e
    · exact rowCollapse_retained_right τ l b c p e
    · exact rowCollapse_retained_right τ l b c p e

theorem slotRow_old_collapse (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GlobalSlots (productDegree τ k l)) :
    rowCollapse τ l b p (factorRow τ (growLength l b) (slotEquiv τ k l b p (Sum.inl z)).1) =
      factorRow τ l z.1 := by rw [slotEquiv_old_factor,factorRow_old_collapse]

theorem slotRow_new_collapse (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot 1) :
    rowCollapse τ l b p (factorRow τ (growLength l b) (slotEquiv τ k l b p (Sum.inr z)).1)=Sum.inr ⟨b,p⟩ := by
  obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩ := (gramEndpointSlotEquiv 1).surjective z
  fin_cases s
  · exact rowCollapse_new_outgoing τ k l b p e u
  · exact rowCollapse_new_incoming τ k l b p e u

section Kernel
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
  (p : Fin (l b+1)) (P : RawPairing τ k l)

noncomputable def rowLabel (x : PhysicalRow τ (growLength l b)) :
    Quotient (generatedRowSetoid τ k l P) := Quotient.mk _ (rowCollapse τ l b p x)

theorem rowLabel_old (x : PhysicalRow τ l) :
    rowLabel τ k l b p P (rowEquiv τ l b p (Sum.inl x))=Quotient.mk _ x := by
  simp only [rowLabel,rowCollapse_old]

theorem rowSetoid_le_label : generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P) ≤
    Setoid.ker (rowLabel τ k l b p P) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    obtain ⟨x,rfl⟩ := (slotEquiv τ k l b p).surjective z
    cases x with
    | inl z =>
      change Quotient.mk _ (rowCollapse τ l b p (factorRow τ (growLength l b)
        ((rawInsert τ k l b p P).val (slotEquiv τ k l b p (Sum.inl z))).1)) =
        Quotient.mk _ (rowCollapse τ l b p (factorRow τ (growLength l b)
          (slotEquiv τ k l b p (Sum.inl z)).1))
      rw [rawInsert_old,slotRow_old_collapse,slotRow_old_collapse]
      exact Quotient.sound (generatedRowSetoid_mate τ k l P z)
    | inr z =>
      change Quotient.mk _ (rowCollapse τ l b p (factorRow τ (growLength l b)
        ((rawInsert τ k l b p P).val (slotEquiv τ k l b p (Sum.inr z))).1)) =
        Quotient.mk _ (rowCollapse τ l b p (factorRow τ (growLength l b)
          (slotEquiv τ k l b p (Sum.inr z)).1))
      rw [rawInsert_new,slotRow_new_collapse,slotRow_new_collapse]

theorem rowSetoid_old_lift : generatedRowSetoid τ k l P ≤
    Setoid.comap (fun x => rowEquiv τ l b p (Sum.inl x))
      (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)) := by
  have hc:=rowCollapse_kernel_le_inserted τ k l b p P
  have hat (x : PhysicalRow τ (growLength l b)) (c : PhysicalRow τ l)
      (hx : rowCollapse τ l b p x=c) :
      (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).r
        (rowEquiv τ l b p (Sum.inl c)) x :=
    hc ((rowCollapse_old τ l b p c).trans hx.symm)
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have hg:=generatedRowSetoid_mate τ k (growLength l b) (rawInsert τ k l b p P)
      (slotEquiv τ k l b p (Sum.inl z))
    rw [rawInsert_old] at hg
    exact (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).trans
      (hat _ _ (slotRow_old_collapse τ k l b p (P.val z)))
        ((generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).trans hg
          ((generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).symm
            (hat _ _ (slotRow_old_collapse τ k l b p z))))

theorem rowLabel_kernel_le : Setoid.ker (rowLabel τ k l b p P) ≤
    generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P) := by
  intro x y h
  have hc:=rowCollapse_kernel_le_inserted τ k l b p P
  have hx : (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).r
      (rowEquiv τ l b p (Sum.inl (rowCollapse τ l b p x))) x :=
    hc (rowCollapse_old τ l b p _)
  have hy : (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).r
      (rowEquiv τ l b p (Sum.inl (rowCollapse τ l b p y))) y :=
    hc (rowCollapse_old τ l b p _)
  have hr:=rowSetoid_old_lift τ k l b p P (Quotient.exact h)
  exact (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).trans
    ((generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).symm hx)
      ((generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)).trans hr hy)

noncomputable def rowQuotientMap : Quotient (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)) →
    Quotient (generatedRowSetoid τ k l P) :=
  Quotient.lift (rowLabel τ k l b p P) (fun _ _ h => rowSetoid_le_label τ k l b p P h)

noncomputable def rowQuotientEquiv : Quotient (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P)) ≃
    Quotient (generatedRowSetoid τ k l P) := by
  apply Equiv.ofBijective (rowQuotientMap τ k l b p P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => intro h;exact Quotient.sound (rowLabel_kernel_le τ k l b p P h)
  · intro x
    induction x using Quotient.inductionOn with
    | h x => exact ⟨Quotient.mk _ (rowEquiv τ l b p (Sum.inl x)),rowLabel_old τ k l b p P x⟩
end Kernel

theorem rowQuotient_card [Fintype B] (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) :
    Nat.card (Quotient (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p P))) =
      Nat.card (Quotient (generatedRowSetoid τ k l P)) :=
  Nat.card_congr (rowQuotientEquiv τ k l b p P)

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_numeric_erasure` -/

section

/-! # Actual numeric shorter word and generated counts after loop erasure

The genuine endpoint sample join supplies every retained numeric factor.
The original source injections, anchors and outer trace labels remain
literal. The exact generated quotient counts follow from raw rebuild.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeLoop
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (p : Fin (l b+1))
  (next : B → B)
  (S : ∀ c, Fin ((τ c).squares+1) ↪ Fin m)
  (C : ∀ c, Fin ((τ c).interior+4) ↪ Fin d)
  (A : ∀ c, Fin (growLength l b c+1) → Fin m)
  (D : ∀ c, Fin (growLength l b c) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k (growLength l b))
    (productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) i j
      (fun c => pathLabels (A c) (D c))))
  (hanchor : ∀ c, A c (Fin.last (growLength l b c))=S c 0)
  (hs : ∀ u : Fin 2, ∀ x : PhysicalCircle τ (growLength l b),
    (generatedCircleSetoid τ k (growLength l b) next W.val).r x
      (Sum.inr (Sum.inr ⟨b,upperEdge l b p 0,u⟩)) →
        x=Sum.inr (Sum.inr ⟨b,upperEdge l b p 0,u⟩))

include hanchor hs

omit [Fintype B] in
theorem actual_boundary_join : A b (loopPosition l b p 0)=A b (loopPosition l b p 1) := by
  have hr:=free_loop_endpoint_rows_related τ k (growLength l b) next W.val b (upperEdge l b p 0) hs
  have hh:=generatedRowSetoid_le_numeric τ k (growLength l b) S C A D i j W hanchor hr
  change A b (upperEdge l b p 0).castSucc=A b (upperEdge l b p 0).succ at hh
  have h0 : (upperEdge l b p 0).castSucc=loopPosition l b p 0 := by apply Fin.ext;rfl
  have h1 : (upperEdge l b p 0).succ=loopPosition l b p 1 := by apply Fin.ext;rfl
  exact (congrArg (A b) h0).symm.trans (hh.trans (congrArg (A b) h1))

omit [Fintype B] in
theorem retainedWalkRows_anchor (c : B) :
    retainedWalkRows l b p A c (Fin.last (l c))=S c 0 :=
  (retainedPosition_last_label l b p A
    (actual_boundary_join τ k l b p next S C A D i j W hanchor hs) c).trans (hanchor c)

noncomputable def erasedPairing :
    GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l (retainedWalkRows l b p A)) i j
        (fun c => pathLabels (retainedWalkRows l b p A c) (retainedGramCircles l b p D c))) := by
  refine ⟨erasedRaw τ k l b p next W.val hs,?_⟩
  intro z
  have hm:=erasedRaw_mate τ k l b p next W.val hs z
  have hc := (congrArg (fun x : GlobalSlots (productDegree τ k (growLength l b)) =>
    productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) i j
      (fun c => pathLabels (A c) (D c)) x.1) hm).symm.trans
        (W.property (slotEquiv τ k l b p (Sum.inl z)))
  change productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) i j
      (fun c => pathLabels (A c) (D c))
        ((slotEquiv τ k l b p (Sum.inl
          ((erasedRaw τ k l b p next W.val hs).val z))).1) =
    productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) i j
      (fun c => pathLabels (A c) (D c)) ((slotEquiv τ k l b p (Sum.inl z)).1) at hc
  rw [slotEquiv_old_factor,slotEquiv_old_factor] at hc
  have hj:=actual_boundary_join τ k l b p next S C A D i j W hanchor hs
  exact (factorEquiv_old_coordinate τ l b p S C A D i j hj _).symm.trans
    (hc.trans (factorEquiv_old_coordinate τ l b p S C A D i j hj _))

 omit [Fintype B] in
 theorem erasedPairing_raw :
    (erasedPairing τ k l b p next S C A D i j W hanchor hs).val=
      erasedRaw τ k l b p next W.val hs := rfl

noncomputable def erasedNumericLabels (htrace : ∀ c, j c=i (next c))
    (hij : ∀ c, i c≠j c) (hDall : ∀ c e, (D c e).1≠(D c e).2) :
    SameRawNumericLabels τ k l next (erasedRaw τ k l b p next W.val hs) d m where
  sourceRows := S
  sourceCircles := C
  walkRows := retainedWalkRows l b p A
  gramCircles := retainedGramCircles l b p D
  outerLeft := i
  outerRight := j
  anchor := retainedWalkRows_anchor τ k l b p next S C A D i j W hanchor hs
  trace := htrace
  outer_distinct := hij
  gram_distinct := fun c e => hDall c (retainedEdge l b p c e)
  preserving := (erasedPairing τ k l b p next S C A D i j W hanchor hs).property
end Actual

section Counts
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
  (b : B) (p : Fin (l b+1)) (next : B → B) (Q : RawPairing τ k (growLength l b))
  (hs : ∀ u : Fin 2, ∀ x : PhysicalCircle τ (growLength l b),
    (generatedCircleSetoid τ k (growLength l b) next Q).r x
      (Sum.inr (Sum.inr ⟨b,upperEdge l b p 0,u⟩)) →
        x=Sum.inr (Sum.inr ⟨b,upperEdge l b p 0,u⟩))

include hs in
theorem erasedRowQuotient_card :
    Nat.card (Quotient (generatedRowSetoid τ k (growLength l b) Q)) =
      Nat.card (Quotient (generatedRowSetoid τ k l (erasedRaw τ k l b p next Q hs))) := by
  have h:=rowQuotient_card τ k l b p (erasedRaw τ k l b p next Q hs)
  rw [erasedRaw_rebuild τ k l b p next Q hs] at h
  exact h

include hs in
theorem erasedCircleQuotient_card :
    Nat.card (Quotient (generatedCircleSetoid τ k (growLength l b) next Q)) =
      Nat.card (Quotient (generatedCircleSetoid τ k l next (erasedRaw τ k l b p next Q hs)))+2 := by
  have h:=circleQuotient_card τ k l next b p (erasedRaw τ k l b p next Q hs)
  rw [erasedRaw_rebuild τ k l b p next Q hs] at h
  exact h
end Counts

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
