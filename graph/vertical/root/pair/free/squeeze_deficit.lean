import graph.vertical.root.pair.free.squeeze
import graph.vertical.root.pair.generated.label_equiv
import graph.vertical.root.pair.free.loop_numeric_erasure
import graph.vertical.root.pair.free.ear

/-!
# Squeeze deficit

This module collects the following parts, each in its own section:

- `squeeze_circle_kernel`: The interior singleton squeeze preserves every generated circle class
- `squeeze_numeric_chart`: True inherited numeric chronology for the interior singleton squeeze
- `squeeze_numeric_erasure`: Genuine shorter numeric word after an interior singleton squeeze
- `squeeze_rows`: Exact physical-row chart of the interior singleton squeeze
- `squeeze_row_kernel`: Actual generated sample quotient of the singleton squeeze
- `squeeze_deficit`: Exact dimension deficit of the actual interior singleton squeeze
-/

/-! ## `squeeze_circle_kernel` -/

section

/-! # The interior singleton squeeze preserves every generated circle class

The original old mate relation lifts across the actual two new outer
joins. Conversely, the literal collapse preserves all mate and trace
relations, giving an exact quotient equivalence without label assumptions.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze
private theorem localRaw_coordinate (z : GramWickSlot 1) :
    gramFactorCoordinate (gramOneLoopRawPairing.val z).1=gramFactorCoordinate z.1 := by
  obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩ := (gramEndpointSlotEquiv 1).surjective z
  have he:e=0:=Subsingleton.elim _ _
  subst e
  fin_cases s
  · change gramFactorCoordinate (gramOneLoopRawPairing.val (gramOutgoingSlot (0 : Fin 1) u)).1=
      gramFactorCoordinate (gramOutgoingSlot (0 : Fin 1) u).1
    rw [gramOneLoopRawPairing_outgoing,gramIncomingSlot_coordinate,gramOutgoingSlot_coordinate]
  · change gramFactorCoordinate (gramOneLoopRawPairing.val (gramIncomingSlot (0 : Fin 1) u)).1=
      gramFactorCoordinate (gramIncomingSlot (0 : Fin 1) u).1
    rw [gramOneLoopRawPairing_incoming,gramIncomingSlot_coordinate,gramOutgoingSlot_coordinate]

theorem circle_new_join (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (u : Fin 2) :
    (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)).r
      (circleSection τ l b i (Sum.inr (Sum.inr ⟨b,i,π.symm u⟩)))
      (Sum.inr (Sum.inr ⟨b,newSplitEdge l b i,u⟩)) := by
  have h:=generatedCircleSetoid_mate τ k (growLength l b) next
    (rawInsert τ k l b i π P)
    (gramEdgeRightSlot τ k (growLength l b) b (oldSplitEdge l b i) (π.symm u))
  rw [rawInsert_middle_incoming,Equiv.apply_symm_apply,freeOutgoingSlot_circle,gramEdgeRightSlot_circle] at h
  rw [circleSection_gram]
  exact (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)).symm h

theorem circleCollapse_section_related (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (c : PhysicalCircle τ (growLength l b)) :
    (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)).r
      (circleSection τ l b i (circleCollapse τ l b i π c)) c := by
  obtain ⟨c,rfl⟩ := (FreeLoop.circleEquiv τ l b i.succ).surjective c
  cases c with
  | inl c =>
    change (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)).r
      (circleSection τ l b i (circleCollapse τ l b i π (circleSection τ l b i c))) (circleSection τ l b i c)
    rw [circleCollapse_section]
  | inr c =>
    rcases c with ⟨e,u⟩
    have he:e=0:=Subsingleton.elim _ _
    subst e
    rw [FreeLoop.circleEquiv_new]
    change (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)).r
      (circleSection τ l b i (circleCollapse τ l b i π
        (Sum.inr (Sum.inr ⟨b,newSplitEdge l b i,u⟩)))) _
    rw [circleCollapse_new]
    exact circle_new_join τ k l next b i π P u

section Kernel
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
  (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

noncomputable def circleLabel (c : PhysicalCircle τ (growLength l b)) :
    Quotient (generatedCircleSetoid τ k l next P) :=
  Quotient.mk _ (circleCollapse τ l b i π c)

 theorem circleLabel_old (c : PhysicalCircle τ l) :
    circleLabel τ k l next b i π P (circleSection τ l b i c)=Quotient.mk _ c := by
  rw [circleLabel,circleCollapse_section]

 theorem circleSetoid_le_label :
    generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P) ≤
      Setoid.ker (circleLabel τ k l next b i π P) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    obtain ⟨z,rfl⟩ := (slotEquiv τ k l b i π).surjective z
    cases z with
    | inl z =>
      change Quotient.mk _ (circleCollapse τ l b i π (factorCircle τ (growLength l b)
        ((rawInsert τ k l b i π P).val (slotEquiv τ k l b i π (Sum.inl z))).1))=_
      rw [rawInsert_old,slotCircle_old_collapse]
      change Quotient.mk _ (factorCircle τ l (P.val z).1)=
        Quotient.mk _ (circleCollapse τ l b i π (factorCircle τ (growLength l b)
          (slotEquiv τ k l b i π (Sum.inl z)).1))
      rw [slotCircle_old_collapse]
      exact Quotient.sound (generatedCircleSetoid_mate τ k l next P z)
    | inr z =>
      change Quotient.mk _ (circleCollapse τ l b i π (factorCircle τ (growLength l b)
        ((rawInsert τ k l b i π P).val (slotEquiv τ k l b i π (Sum.inr z))).1))=_
      rw [rawInsert_new,slotCircle_new_collapse]
      change Quotient.mk _ (Sum.inr (Sum.inr ⟨b,i,(gramFactorCoordinate (gramOneLoopRawPairing.val z).1).2⟩))=
        Quotient.mk _ (circleCollapse τ l b i π (factorCircle τ (growLength l b)
          (slotEquiv τ k l b i π (Sum.inr z)).1))
      rw [slotCircle_new_collapse,localRaw_coordinate]
  | trace c =>
    change Quotient.mk _ (circleCollapse τ l b i π (Sum.inr (Sum.inl (c,1))))=
      Quotient.mk _ (circleCollapse τ l b i π (Sum.inr (Sum.inl (next c,0))))
    rw [circleCollapse_outer,circleCollapse_outer]
    exact Quotient.sound (generatedCircleSetoid_trace τ k l next P c)

 theorem circleSetoid_old_lift : generatedCircleSetoid τ k l next P ≤
    Setoid.comap (fun c => circleSection τ l b i c)
      (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)) := by
  let G:=generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)
  have hat (z : GlobalSlots (productDegree τ k l)) : G.r
      (circleSection τ l b i (factorCircle τ l z.1))
      (factorCircle τ (growLength l b) (slotEquiv τ k l b i π (Sum.inl z)).1) := by
    have h:=circleCollapse_section_related τ k l next b i π P
      (factorCircle τ (growLength l b) (slotEquiv τ k l b i π (Sum.inl z)).1)
    rw [slotCircle_old_collapse] at h
    exact h
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have h:=generatedCircleSetoid_mate τ k (growLength l b) next
      (rawInsert τ k l b i π P) (slotEquiv τ k l b i π (Sum.inl z))
    rw [rawInsert_old] at h
    exact G.trans (hat (P.val z)) (G.trans h (G.symm (hat z)))
  | trace c =>
    change G.r (circleSection τ l b i (Sum.inr (Sum.inl (c,1))))
      (circleSection τ l b i (Sum.inr (Sum.inl (next c,0))))
    rw [circleSection_outer,circleSection_outer]
    exact generatedCircleSetoid_trace τ k (growLength l b) next (rawInsert τ k l b i π P) c

 theorem circleLabel_kernel_le : Setoid.ker (circleLabel τ k l next b i π P) ≤
    generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P) := by
  intro c d h
  let G:=generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)
  exact G.trans (G.symm (circleCollapse_section_related τ k l next b i π P c))
    (G.trans (circleSetoid_old_lift τ k l next b i π P (Quotient.exact h))
      (circleCollapse_section_related τ k l next b i π P d))

noncomputable def circleQuotientMap :
    Quotient (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)) →
      Quotient (generatedCircleSetoid τ k l next P) :=
  Quotient.lift (circleLabel τ k l next b i π P) (fun _ _ h => circleSetoid_le_label τ k l next b i π P h)

noncomputable def circleQuotientEquiv :
    Quotient (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)) ≃
      Quotient (generatedCircleSetoid τ k l next P) := by
  apply Equiv.ofBijective (circleQuotientMap τ k l next b i π P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => intro h;exact Quotient.sound (circleLabel_kernel_le τ k l next b i π P h)
  · intro x
    induction x using Quotient.inductionOn with
    | h c => exact ⟨Quotient.mk _ (circleSection τ l b i c),circleLabel_old τ k l next b i π P c⟩
end Kernel

 theorem circleQuotient_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    Nat.card (Quotient (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)))=
      Nat.card (Quotient (generatedCircleSetoid τ k l next P)) :=
  Nat.card_congr (circleQuotientEquiv τ k l next b i π P)

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_numeric_chart` -/

section

/-! # True inherited numeric chronology for the interior singleton squeeze

Only the singleton row label is removed. Original source embeddings and
outer labels stay fixed; the retained split-edge port coordinates agree
by the actual middle mates, regardless of circle support sizes.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze

noncomputable def retainedPosition (l : B → ℕ) (b : B) (i : Fin (l b)) (c : B) (a : Fin (l c+1)) :
    Fin (growLength l b c+1) :=
  ⟨if c=b ∧ i.val < a.val then a.val+1 else a.val,by
    by_cases hc:c=b
    · subst c
      simp only [growLength,FreeLoop.growLength,ite_true]
      have h:=a.isLt
      split_ifs <;> omega
    · simp only [growLength,FreeLoop.growLength,hc,false_and,ite_false]
      exact a.isLt⟩

theorem retainedPosition_zero (l : B → ℕ) (b : B) (i : Fin (l b)) (c : B) :
    retainedPosition l b i c 0=0 := by
  apply Fin.ext
  change (if c=b ∧ i.val < 0 then 0+1 else 0)=0
  simp

theorem retainedPosition_last (l : B → ℕ) (b : B) (i : Fin (l b)) (c : B) :
    retainedPosition l b i c (Fin.last (l c))=Fin.last (growLength l b c) := by
  apply Fin.ext
  change (if c=b ∧ i.val < l c then l c+1 else l c)=growLength l b c
  by_cases hc:c=b
  · subst c
    simp only [true_and,ite_eq_left i.isLt,FreeLoop.growLength_same]
  · simp only [hc,false_and,ite_false,FreeLoop.growLength_other l b c hc]

theorem retainedPosition_left (l : B → ℕ) (b : B) (i : Fin (l b)) (c : B) (e : Fin (l c)) :
    retainedPosition l b i c e.castSucc=(retainedEdge l b i c e).castSucc := by
  apply Fin.ext
  change (if c=b ∧ i.val < e.val then e.val+1 else e.val)=
    (if c=b ∧ i.val+1 ≤ e.val then e.val+1 else e.val)
  by_cases hc:c=b <;> simp only [hc,true_and,false_and,ite_false]
  split_ifs <;> omega

theorem retainedPosition_right_other (l : B → ℕ) (b : B) (i : Fin (l b)) (c : B) (e : Fin (l c))
    (he : c=b → e.val ≠ i.val) :
    retainedPosition l b i c e.succ=(retainedEdge l b i c e).succ := by
  apply Fin.ext
  change (if c=b ∧ i.val < e.val+1 then e.val+1+1 else e.val+1)=
    (if c=b ∧ i.val+1 ≤ e.val then e.val+1 else e.val)+1
  by_cases hc:c=b
  · have hne:=he hc
    simp only [hc,true_and]
    split_ifs <;> omega
  · simp only [hc,false_and,ite_false]

theorem retainedPosition_right_selected (l : B → ℕ) (b : B) (i : Fin (l b)) :
    retainedPosition l b i b i.succ=(newSplitEdge l b i).succ := by
  apply Fin.ext
  change (if b=b ∧ i.val < i.val+1 then i.val+1+1 else i.val+1)=(newSplitEdge l b i).val+1
  rw [newSplitEdge_val]
  simp

def portLabel {d : ℕ} (x : Fin d × Fin d) (u : Fin 2) : Fin d := if u=0 then x.1 else x.2

theorem outgoing_numeric {d m : ℕ} (τ : B → FramedShape) (l : B → ℕ)
    (S : ∀ c,Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c,Fin ((τ c).interior+4) ↪ Fin d)
    (A : ∀ c,Fin (l c+1) → Fin m) (D : ∀ c,Fin (l c) → Fin d × Fin d)
    (s t : B → Fin d) (b : B) (e : Fin (l b)) (u : Fin 2) :
    productCoordinate τ l S C (walkOutput l A) s t (fun c => pathLabels (A c) (D c))
      (freeOutgoingSlot τ (fun _ => 0) l b e u).1=(A b e.castSucc,portLabel (D b e) u) := by
  fin_cases u <;> rfl

theorem incoming_numeric {d m : ℕ} (τ : B → FramedShape) (l : B → ℕ)
    (S : ∀ c,Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c,Fin ((τ c).interior+4) ↪ Fin d)
    (A : ∀ c,Fin (l c+1) → Fin m) (D : ∀ c,Fin (l c) → Fin d × Fin d)
    (s t : B → Fin d) (b : B) (e : Fin (l b)) (u : Fin 2) :
    productCoordinate τ l S C (walkOutput l A) s t (fun c => pathLabels (A c) (D c))
      (gramEdgeRightSlot τ (fun _ => 0) l b e u).1=(A b e.succ,portLabel (D b e) u) := by
  fin_cases u <;> rfl

section Actual
variable [Fintype B] {d m : ℕ}
  (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (i : Fin (l b))
  (S : ∀ c,Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c,Fin ((τ c).interior+4) ↪ Fin d)
  (A : ∀ c,Fin (growLength l b c+1) → Fin m) (D : ∀ c,Fin (growLength l b c) → Fin d × Fin d)
  (s t : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k (growLength l b))
    (productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
      (fun c => pathLabels (A c) (D c))))
  (hs : GeneratedFreeSingleton τ k (growLength l b) W.val b (newSplitEdge l b i))
  (hD : (D b (newSplitEdge l b i)).1 ≠ (D b (newSplitEdge l b i)).2)

include hs hD in
omit [Fintype B] in
theorem actual_port_identification (u : Fin 2) :
    portLabel (D b (newSplitEdge l b i)) ((singletonOrientation τ k l b i S C A D s t W hs hD) u)=
      portLabel (D b (oldSplitEdge l b i)) u := by
  have hm:=actual_singleton_new_mates τ k l b i S C A D s t W hs hD (gramIncomingSlot (0 : Fin 1) u)
  rw [gramOneLoopRawPairing_incoming,slotEquiv_new_incoming,slotEquiv_new_outgoing] at hm
  have hc:=congrArg Prod.snd (W.property (gramEdgeRightSlot τ k (growLength l b) b (oldSplitEdge l b i) u))
  rw [hm] at hc
  change (productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
    (fun c => pathLabels (A c) (D c))
      (freeOutgoingSlot τ (fun _ => 0) (growLength l b) b (newSplitEdge l b i)
        ((singletonOrientation τ k l b i S C A D s t W hs hD) u)).1).2 =
    (productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
      (fun c => pathLabels (A c) (D c)) (gramEdgeRightSlot τ (fun _ => 0) (growLength l b) b (oldSplitEdge l b i) u).1).2 at hc
  rw [outgoing_numeric,incoming_numeric] at hc
  exact hc

end Actual
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_numeric_erasure` -/

section

/-! # Genuine shorter numeric word after an interior singleton squeeze

The lower pairing inherits all original source/outer data and the literal
retained walk labels. The one selected edge uses the proved port match.
No injectivity of the free walk or coordinate support bound is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze

noncomputable def erasedWalkRows {m : ℕ} (l : B → ℕ) (b : B) (i : Fin (l b))
    (A : ∀ c,Fin (growLength l b c+1) → Fin m) (c : B) (a : Fin (l c+1)) : Fin m :=
  A c (retainedPosition l b i c a)

noncomputable def erasedGramCircles {d : ℕ} (l : B → ℕ) (b : B) (i : Fin (l b))
    (D : ∀ c,Fin (growLength l b c) → Fin d × Fin d) (c : B) (e : Fin (l c)) : Fin d × Fin d :=
  D c (retainedEdge l b i c e)

private theorem factorOutgoing_numeric {d m : ℕ} (τ : B → FramedShape) (l : B → ℕ)
    (S : ∀ c,Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c,Fin ((τ c).interior+4) ↪ Fin d)
    (A : ∀ c,Fin (l c+1) → Fin m) (D : ∀ c,Fin (l c) → Fin d × Fin d)
    (s t : B → Fin d) (b : B) (e : Fin (l b)) (u : Fin 2) :
    productCoordinate τ l S C (walkOutput l A) s t (fun c => pathLabels (A c) (D c))
      ⟨b,Sum.inr (gramOutgoingSlot e u).1⟩=(A b e.castSucc,portLabel (D b e) u) := by
  fin_cases u <;> rfl

private theorem factorIncoming_numeric {d m : ℕ} (τ : B → FramedShape) (l : B → ℕ)
    (S : ∀ c,Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c,Fin ((τ c).interior+4) ↪ Fin d)
    (A : ∀ c,Fin (l c+1) → Fin m) (D : ∀ c,Fin (l c) → Fin d × Fin d)
    (s t : B → Fin d) (b : B) (e : Fin (l b)) (u : Fin 2) :
    productCoordinate τ l S C (walkOutput l A) s t (fun c => pathLabels (A c) (D c))
      ⟨b,Sum.inr (gramIncomingSlot e u).1⟩=(A b e.succ,portLabel (D b e) u) := by
  fin_cases u <;> rfl

section Coordinates
variable {d m : ℕ} (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
  (S : ∀ c,Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c,Fin ((τ c).interior+4) ↪ Fin d)
  (A : ∀ c,Fin (growLength l b c+1) → Fin m) (D : ∀ c,Fin (growLength l b c) → Fin d × Fin d)
  (s t : B → Fin d) (π : Equiv.Perm (Fin 2))
  (hport : ∀ u,portLabel (D b (newSplitEdge l b i)) (π u)=portLabel (D b (oldSplitEdge l b i)) u)

private theorem retained_outgoing_coordinate (c : B) (e : Fin (l c)) (u : Fin 2) :
    productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
      (fun c => pathLabels (A c) (D c)) (factorEquiv τ l b i π (Sum.inl ⟨c,Sum.inr (gramOutgoingSlot e u).1⟩))=
    productCoordinate τ l S C (walkOutput l (erasedWalkRows l b i A)) s t
      (fun c => pathLabels (erasedWalkRows l b i A c) (erasedGramCircles l b i D c))
      ⟨c,Sum.inr (gramOutgoingSlot e u).1⟩ := by
  by_cases hc:c=b
  · subst c
    rw [factorEquiv_outgoing,factorOutgoing_numeric,factorOutgoing_numeric]
    change (A b (retainedEdge l b i b e).castSucc,portLabel (D b (retainedEdge l b i b e)) u)=
      (A b (retainedPosition l b i b e.castSucc),portLabel (D b (retainedEdge l b i b e)) u)
    rw [retainedPosition_left]
  · rw [factorEquiv_other τ l b i π c hc]
    change productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
      (fun c => pathLabels (A c) (D c)) ⟨c,Sum.inr (gramOutgoingSlot (retainedEdge l b i c e) u).1⟩=_
    rw [factorOutgoing_numeric,factorOutgoing_numeric]
    change (A c (retainedEdge l b i c e).castSucc,portLabel (D c (retainedEdge l b i c e)) u)=
      (A c (retainedPosition l b i c e.castSucc),portLabel (D c (retainedEdge l b i c e)) u)
    rw [retainedPosition_left]

include hport in
private theorem retained_incoming_coordinate (c : B) (e : Fin (l c)) (u : Fin 2) :
    productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
      (fun c => pathLabels (A c) (D c)) (factorEquiv τ l b i π (Sum.inl ⟨c,Sum.inr (gramIncomingSlot e u).1⟩))=
    productCoordinate τ l S C (walkOutput l (erasedWalkRows l b i A)) s t
      (fun c => pathLabels (erasedWalkRows l b i A c) (erasedGramCircles l b i D c))
      ⟨c,Sum.inr (gramIncomingSlot e u).1⟩ := by
  by_cases hc:c=b
  · subst c
    by_cases he:e=i
    · subst e
      rw [factorEquiv_incoming_selected,factorIncoming_numeric,factorIncoming_numeric]
      change (A b (newSplitEdge l b i).succ,portLabel (D b (newSplitEdge l b i)) (π u))=
        (A b (retainedPosition l b i b i.succ),portLabel (D b (oldSplitEdge l b i)) u)
      rw [retainedPosition_right_selected,hport u]
    · rw [factorEquiv_incoming_other τ l b i π e he,factorIncoming_numeric,factorIncoming_numeric]
      change (A b (retainedEdge l b i b e).succ,portLabel (D b (retainedEdge l b i b e)) u)=
        (A b (retainedPosition l b i b e.succ),portLabel (D b (retainedEdge l b i b e)) u)
      rw [retainedPosition_right_other l b i b e (fun _ h => he (Fin.ext h))]
  · rw [factorEquiv_other τ l b i π c hc]
    change productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
      (fun c => pathLabels (A c) (D c)) ⟨c,Sum.inr (gramIncomingSlot (retainedEdge l b i c e) u).1⟩=_
    rw [factorIncoming_numeric,factorIncoming_numeric]
    change (A c (retainedEdge l b i c e).succ,portLabel (D c (retainedEdge l b i c e)) u)=
      (A c (retainedPosition l b i c e.succ),portLabel (D c (retainedEdge l b i c e)) u)
    rw [retainedPosition_right_other l b i c e (fun h => False.elim (hc h))]

include hport in
theorem retainedFactor_coordinate (f : ProductFactor τ l) :
    productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
      (fun c => pathLabels (A c) (D c)) (factorEquiv τ l b i π (Sum.inl f))=
    productCoordinate τ l S C (walkOutput l (erasedWalkRows l b i A)) s t
      (fun c => pathLabels (erasedWalkRows l b i A c) (erasedGramCircles l b i D c)) f := by
  rcases f with ⟨c,f⟩
  cases f with
  | inl f =>
    rw [factorEquiv_source]
    have ho : walkOutput l (erasedWalkRows l b i A)=walkOutput (growLength l b) A := by
      funext c
      change A c (retainedPosition l b i c 0)=A c 0
      rw [retainedPosition_zero]
    change movingRootCoordinate (τ c) (S c) (C c) (walkOutput (growLength l b) A c) (s c) (t c) f=
      movingRootCoordinate (τ c) (S c) (C c) (walkOutput l (erasedWalkRows l b i A) c) (s c) (t c) f
    rw [ho]
  | inr f =>
    obtain ⟨⟨⟨e,a⟩,u⟩,hh⟩:=(gramEndpointSlotEquiv (l c)).surjective (gramFreshFactorSlotEquiv (l c) f)
    have hf : (gramEndpointSlot (e,a) u).1=f:=congrArg Sigma.fst hh
    rw [←hf]
    fin_cases a
    · exact retained_outgoing_coordinate τ l b i S C A D s t π c e u
    · exact retained_incoming_coordinate τ l b i S C A D s t π hport c e u

end Coordinates

section Actual
variable [Fintype B] {d m : ℕ}
  (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (i : Fin (l b))
  (S : ∀ c,Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c,Fin ((τ c).interior+4) ↪ Fin d)
  (A : ∀ c,Fin (growLength l b c+1) → Fin m) (D : ∀ c,Fin (growLength l b c) → Fin d × Fin d)
  (s t : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k (growLength l b))
    (productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
      (fun c => pathLabels (A c) (D c))))
  (hs : GeneratedFreeSingleton τ k (growLength l b) W.val b (newSplitEdge l b i))
  (hD : (D b (newSplitEdge l b i)).1 ≠ (D b (newSplitEdge l b i)).2)

noncomputable def erasedPairing : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l (erasedWalkRows l b i A)) s t
      (fun c => pathLabels (erasedWalkRows l b i A c) (erasedGramCircles l b i D c))) := by
  refine ⟨erasedRaw τ k l b i S C A D s t W hs hD,?_⟩
  intro z
  have hc:=W.property (slotEquiv τ k l b i (singletonOrientation τ k l b i S C A D s t W hs hD) (Sum.inl z))
  rw [erasedRaw_mate] at hc
  dsimp only at hc
  rw [slotEquiv_old_factor,slotEquiv_old_factor] at hc
  rw [retainedFactor_coordinate τ l b i S C A D s t _ (actual_port_identification τ k l b i S C A D s t W hs hD),
    retainedFactor_coordinate τ l b i S C A D s t _ (actual_port_identification τ k l b i S C A D s t W hs hD)] at hc
  exact hc

noncomputable def erasedNumericLabels (next : B → B)
    (hanchor : ∀ c,A c (Fin.last (growLength l b c))=S c 0)
    (htrace : ∀ c,t c=s (next c)) (houter : ∀ c,s c ≠ t c)
    (hgram : ∀ c e,(D c e).1 ≠ (D c e).2) :
    SameRawNumericLabels τ k l next (erasedRaw τ k l b i S C A D s t W hs hD) d m where
  sourceRows := S
  sourceCircles := C
  walkRows := erasedWalkRows l b i A
  gramCircles := erasedGramCircles l b i D
  outerLeft := s
  outerRight := t
  anchor c := by
    change A c (retainedPosition l b i c (Fin.last (l c)))=S c 0
    rw [retainedPosition_last]
    exact hanchor c
  trace := htrace
  outer_distinct := houter
  gram_distinct c e := hgram c (retainedEdge l b i c e)
  preserving := (erasedPairing τ k l b i S C A D s t W hs hD).property

end Actual
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_rows` -/

section

/-! # Exact physical-row chart of the interior singleton squeeze

The upper physical rows are precisely old rows plus the one fresh
singleton occurrence. Every retained factor has its literal old row;
all four new original slots are on the genuine fresh occurrence.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze

private def freshPositionEquiv : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv x := by cases x;rfl
  right_inv x := Subsingleton.elim _ _

noncomputable def rowEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b)) :
    PhysicalRow τ l ⊕ Unit ≃ PhysicalRow τ (growLength l b) :=
  (Equiv.sumCongr (Equiv.refl _) freshPositionEquiv).trans (FreeLoop.rowEquiv τ l b i.castSucc)

theorem rowEquiv_source (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b)) (x : SourceRows τ) :
    rowEquiv τ l b i (Sum.inl (Sum.inl x))=Sum.inl x :=
  FreeLoop.rowEquiv_source τ l b i.castSucc x

theorem rowEquiv_walk (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (c : B) (a : Fin (l c+1)) :
    rowEquiv τ l b i (Sum.inl (Sum.inr ⟨c,a⟩))=Sum.inr ⟨c,retainedPosition l b i c a⟩ := by
  change FreeLoop.rowEquiv τ l b i.castSucc (Sum.inl (Sum.inr ⟨c,a⟩))=_
  rw [FreeLoop.rowEquiv_walk_literal]
  rfl

theorem rowEquiv_fresh (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b)) :
    rowEquiv τ l b i (Sum.inr ())=Sum.inr ⟨b,(newSplitEdge l b i).castSucc⟩ := by
  change FreeLoop.rowEquiv τ l b i.castSucc (Sum.inr (0 : Fin 1))=_
  rw [FreeLoop.rowEquiv_new_literal]
  apply congrArg (fun a : Fin (growLength l b b+1) => (Sum.inr ⟨b,a⟩ : PhysicalRow τ (growLength l b)))
  apply Fin.ext
  change i.val+1=(newSplitEdge l b i).val
  rw [newSplitEdge_val]

private theorem factorRow_outgoing (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    factorRow τ l ⟨b,Sum.inr (gramOutgoingSlot e u).1⟩=Sum.inr ⟨b,e.castSucc⟩ := by
  fin_cases u <;> rfl

private theorem factorRow_incoming (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    factorRow τ l ⟨b,Sum.inr (gramIncomingSlot e u).1⟩=Sum.inr ⟨b,e.succ⟩ := by
  fin_cases u <;> rfl

theorem factorRow_old (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (f : ProductFactor τ l) :
    factorRow τ (growLength l b) (factorEquiv τ l b i π (Sum.inl f))=
      rowEquiv τ l b i (Sum.inl (factorRow τ l f)) := by
  rcases f with ⟨c,f⟩
  cases f with
  | inl f =>
    rw [factorEquiv_source]
    cases f with
    | inl f => exact (rowEquiv_source τ l b i ⟨c,f.1⟩).symm
    | inr u =>
      fin_cases u
      all_goals first
        | change (Sum.inr ⟨c,0⟩ : PhysicalRow τ (growLength l b))=
            rowEquiv τ l b i (Sum.inl (Sum.inr ⟨c,0⟩))
          rw [rowEquiv_walk,retainedPosition_zero]
        | change (Sum.inr ⟨c,Fin.last (growLength l b c)⟩ : PhysicalRow τ (growLength l b))=
            rowEquiv τ l b i (Sum.inl (Sum.inr ⟨c,Fin.last (l c)⟩))
          rw [rowEquiv_walk,retainedPosition_last]
  | inr f =>
    obtain ⟨⟨⟨e,a⟩,u⟩,hh⟩:=(gramEndpointSlotEquiv (l c)).surjective (gramFreshFactorSlotEquiv (l c) f)
    have hf : (gramEndpointSlot (e,a) u).1=f:=congrArg Sigma.fst hh
    rw [←hf]
    fin_cases a
    · change factorRow τ (growLength l b) (factorEquiv τ l b i π (Sum.inl ⟨c,Sum.inr (gramOutgoingSlot e u).1⟩))=
        rowEquiv τ l b i (Sum.inl (factorRow τ l ⟨c,Sum.inr (gramOutgoingSlot e u).1⟩))
      by_cases hc:c=b
      · subst c
        rw [factorEquiv_outgoing,factorRow_outgoing,factorRow_outgoing,rowEquiv_walk,retainedPosition_left]
      · rw [factorEquiv_other τ l b i π c hc]
        change factorRow τ (growLength l b) ⟨c,Sum.inr (gramOutgoingSlot (retainedEdge l b i c e) u).1⟩=
          rowEquiv τ l b i (Sum.inl (factorRow τ l ⟨c,Sum.inr (gramOutgoingSlot e u).1⟩))
        rw [factorRow_outgoing,factorRow_outgoing,rowEquiv_walk,retainedPosition_left]
    · change factorRow τ (growLength l b) (factorEquiv τ l b i π (Sum.inl ⟨c,Sum.inr (gramIncomingSlot e u).1⟩))=
        rowEquiv τ l b i (Sum.inl (factorRow τ l ⟨c,Sum.inr (gramIncomingSlot e u).1⟩))
      by_cases hc:c=b
      · subst c
        by_cases he:e=i
        · subst e
          rw [factorEquiv_incoming_selected,factorRow_incoming,factorRow_incoming,rowEquiv_walk,retainedPosition_right_selected]
        · rw [factorEquiv_incoming_other τ l b i π e he,factorRow_incoming,factorRow_incoming,rowEquiv_walk,
            retainedPosition_right_other l b i b e (fun _ h => he (Fin.ext h))]
      · rw [factorEquiv_other τ l b i π c hc]
        change factorRow τ (growLength l b) ⟨c,Sum.inr (gramIncomingSlot (retainedEdge l b i c e) u).1⟩=
          rowEquiv τ l b i (Sum.inl (factorRow τ l ⟨c,Sum.inr (gramIncomingSlot e u).1⟩))
        rw [factorRow_incoming,factorRow_incoming,rowEquiv_walk,
          retainedPosition_right_other l b i c e (fun h => False.elim (hc h))]

theorem slotRow_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (productDegree τ k l)) :
    factorRow τ (growLength l b) (slotEquiv τ k l b i π (Sum.inl z)).1=
      rowEquiv τ l b i (Sum.inl (factorRow τ l z.1)) := by
  rw [slotEquiv_old_factor,factorRow_old]

theorem slotRow_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    factorRow τ (growLength l b) (slotEquiv τ k l b i π (Sum.inr z)).1=rowEquiv τ l b i (Sum.inr ()) := by
  obtain ⟨⟨⟨e,a⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  fin_cases e
  fin_cases a
  · change factorRow τ (growLength l b) (slotEquiv τ k l b i π (Sum.inr (gramOutgoingSlot 0 u))).1=_
    rw [slotEquiv_new_outgoing,freeOutgoingSlot_row,rowEquiv_fresh]
  · change factorRow τ (growLength l b) (slotEquiv τ k l b i π (Sum.inr (gramIncomingSlot 0 u))).1=_
    rw [slotEquiv_new_incoming,gramEdgeRightSlot_row,rowEquiv_fresh]
    apply congrArg (fun a : Fin (growLength l b b+1) => (Sum.inr ⟨b,a⟩ : PhysicalRow τ (growLength l b)))
    apply Fin.ext
    change (oldSplitEdge l b i).val+1=(newSplitEdge l b i).val
    rw [oldSplitEdge_val,newSplitEdge_val]

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_row_kernel` -/

section

/-! # Actual generated sample quotient of the singleton squeeze

The full upper generated sample quotient is exactly the old quotient
plus its one genuine singleton. This is derived from original mate
relations, including all retained source factors.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze
section Kernel
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
  (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

noncomputable def rowLabel (x : PhysicalRow τ (growLength l b)) :
    Quotient (generatedRowSetoid τ k l P) ⊕ Unit :=
  Sum.map (Quotient.mk _) id ((rowEquiv τ l b i).symm x)

theorem rowLabel_old (x : PhysicalRow τ l) :
    rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inl x))=Sum.inl (Quotient.mk _ x) := by
  simp only [rowLabel,Equiv.symm_apply_apply,Sum.map_inl]

theorem rowLabel_fresh : rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inr ()))=Sum.inr () := by
  simp only [rowLabel,Equiv.symm_apply_apply,Sum.map_inr,id_eq]

theorem rowSetoid_le_label : generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b i π P) ≤
    Setoid.ker (rowLabel τ k l b i P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    obtain ⟨a,rfl⟩:=(slotEquiv τ k l b i π).surjective z
    cases a with
    | inl z =>
      change rowLabel τ k l b i P (factorRow τ (growLength l b)
        ((rawInsert τ k l b i π P).val (slotEquiv τ k l b i π (Sum.inl z))).1)=_
      rw [rawInsert_old,slotRow_old,slotRow_old,rowLabel_old,rowLabel_old]
      exact congrArg Sum.inl (Quotient.sound (generatedRowSetoid_mate τ k l P z))
    | inr z =>
      change rowLabel τ k l b i P (factorRow τ (growLength l b)
        ((rawInsert τ k l b i π P).val (slotEquiv τ k l b i π (Sum.inr z))).1)=_
      rw [rawInsert_new,slotRow_new,slotRow_new]

theorem rowSetoid_old_lift : generatedRowSetoid τ k l P ≤
    Setoid.comap (fun x => rowEquiv τ l b i (Sum.inl x))
      (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b i π P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have hg:=generatedRowSetoid_mate τ k (growLength l b) (rawInsert τ k l b i π P)
      (slotEquiv τ k l b i π (Sum.inl z))
    rw [rawInsert_old,slotRow_old,slotRow_old] at hg
    exact hg

theorem rowLabel_kernel_le : Setoid.ker (rowLabel τ k l b i P) ≤
    generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b i π P) := by
  intro x y h
  obtain ⟨a,rfl⟩:=(rowEquiv τ l b i).surjective x
  obtain ⟨c,rfl⟩:=(rowEquiv τ l b i).surjective y
  cases a with
  | inl a =>
    cases c with
    | inl c =>
      change rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inl a))=
        rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inl c)) at h
      rw [rowLabel_old,rowLabel_old] at h
      exact rowSetoid_old_lift τ k l b i π P (Quotient.exact (Sum.inl.inj h))
    | inr c =>
      cases c
      change rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inl a))=
        rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inr ())) at h
      rw [rowLabel_old,rowLabel_fresh] at h
      cases h
  | inr a =>
    cases a
    cases c with
    | inl c =>
      change rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inr ()))=
        rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inl c)) at h
      rw [rowLabel_old,rowLabel_fresh] at h
      cases h
    | inr c => cases c;exact (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b i π P)).refl _

noncomputable def rowQuotientMap : Quotient (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b i π P)) →
    Quotient (generatedRowSetoid τ k l P) ⊕ Unit :=
  Quotient.lift (rowLabel τ k l b i P) (fun _ _ h => rowSetoid_le_label τ k l b i π P h)

noncomputable def rowQuotientEquiv : Quotient (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b i π P)) ≃
    Quotient (generatedRowSetoid τ k l P) ⊕ Unit := by
  apply Equiv.ofBijective (rowQuotientMap τ k l b i π P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => intro h;exact Quotient.sound (rowLabel_kernel_le τ k l b i π P h)
  · intro x
    cases x with
    | inl x =>
      induction x using Quotient.inductionOn with
      | h x => exact ⟨Quotient.mk _ (rowEquiv τ l b i (Sum.inl x)),rowLabel_old τ k l b i P x⟩
    | inr u => cases u;exact ⟨Quotient.mk _ (rowEquiv τ l b i (Sum.inr ())),rowLabel_fresh τ k l b i P⟩

end Kernel

theorem rowQuotient_card [Fintype B] (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    Nat.card (Quotient (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b i π P)))=
      Nat.card (Quotient (generatedRowSetoid τ k l P))+1 := by
  rw [Nat.card_congr (rowQuotientEquiv τ k l b i π P),Nat.card_sum,show Nat.card Unit=1 from Nat.card_unique]

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_deficit` -/

section

/-! # Exact dimension deficit of the actual interior singleton squeeze

The true original counts change by (E,R,C)=(1,1,0), even when the
identified coordinate classes have arbitrarily large physical support.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeSqueeze

theorem rawInsert_deficit (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    generatedClassDeficit τ k (growLength l b) next (rawInsert τ k l b i π P)=
      generatedClassDeficit τ k l next P := by
  have hr:=rowQuotient_card τ k l b i π P
  have hc:=circleQuotient_card τ k l next b i π P
  change generatedRowCount τ k (growLength l b) (rawInsert τ k l b i π P)=
    generatedRowCount τ k l P+1 at hr
  change generatedCircleCount τ k (growLength l b) next (rawInsert τ k l b i π P)=
    generatedCircleCount τ k l next P at hc
  unfold generatedClassDeficit
  rw [hr,hc,ProtectedFreeEar.loop_edgeCount]
  push_cast
  ring

section Actual
variable {d m : ℕ}
  (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (i : Fin (l b))
  (S : ∀ c,Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c,Fin ((τ c).interior+4) ↪ Fin d)
  (A : ∀ c,Fin (growLength l b c+1) → Fin m) (D : ∀ c,Fin (growLength l b c) → Fin d × Fin d)
  (s t : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k (growLength l b))
    (productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
      (fun c => pathLabels (A c) (D c))))
  (hs : GeneratedFreeSingleton τ k (growLength l b) W.val b (newSplitEdge l b i))
  (hD : (D b (newSplitEdge l b i)).1 ≠ (D b (newSplitEdge l b i)).2)

theorem erasedRaw_deficit (next : B → B) :
    generatedClassDeficit τ k l next (erasedRaw τ k l b i S C A D s t W hs hD)=
      generatedClassDeficit τ k (growLength l b) next W.val := by
  have h:=rawInsert_deficit τ k l next b i (singletonOrientation τ k l b i S C A D s t W hs hD)
    (erasedRaw τ k l b i S C A D s t W hs hD)
  rw [erasedRaw_rebuild τ k l b i S C A D s t W hs hD] at h
  exact h.symm
end Actual
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
