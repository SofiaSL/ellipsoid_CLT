import graph.vertical.root.pair.free.boundary
import graph.vertical.root.pair.free.loop
import graph.stationary.source_singleton_circle_kernel
import graph.vertical.root.pair.free.loop_identification
import graph.vertical.root.pair.generated.continuation_ledger

/-!
# Boundary label coordinates

This module collects the following parts, each in its own section:

- `boundary_circle_transport`: Actual original circle transport at an initial singleton squeeze
- `boundary_circle_kernel`: The initial singleton squeeze preserves every generated circle class
- `boundary_numeric_chart`: The shorter initial-row word has the same original numerical sources
- `boundary_row_kernel`: The actual boundary squeeze adds exactly one generated sample class
- `boundary_forward_geometry`: The literal initial singleton reader recovers its port permutation and shorter original matching jointly. Its intended fresh physical row is genuinely a singleton generated class, with no numerical pr
- `boundary_label_coordinates`: Original coordinate observables of the initial-row singleton. The extra sample class is free; new Gram circle labels are the actual outer pair through its read two-port permutation.
-/

/-! ## `boundary_circle_transport` -/

section

/-! # Actual original circle transport at an initial singleton squeeze

The new first Gram circles join the literal outer circles. This is a
collapse onto the shorter physical diagram, not a new color alphabet.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBoundary

noncomputable def circleCollapse (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (c : PhysicalCircle τ (FreeLoop.growLength l b)) : PhysicalCircle τ l :=
  match (FreeLoop.circleEquiv τ l b 0).symm c with
  | Sum.inl c => c
  | Sum.inr c => Sum.inr (Sum.inl (b,π.symm c.2))

 theorem circleCollapse_old (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (c : PhysicalCircle τ l) :
    circleCollapse τ l b π (FreeLoop.circleEquiv τ l b 0 (Sum.inl c))=c := by
  simp only [circleCollapse,Equiv.symm_apply_apply]

 theorem circleCollapse_new (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (c : GramCoordinateOccurrence 1) :
    circleCollapse τ l b π (FreeLoop.circleEquiv τ l b 0 (Sum.inr c))=
      Sum.inr (Sum.inl (b,π.symm c.2)) := by
  simp only [circleCollapse,Equiv.symm_apply_apply]

 theorem factorCircle_outer (τ : B→ FramedShape) (l : B→ℕ) (b : B) (s : Fin 2) :
    factorCircle τ l (outerFactor τ l b s)=Sum.inr (Sum.inl (b,s)) := by
  fin_cases s <;> rfl

 theorem factorCircle_target (τ : B→ FramedShape) (l : B→ℕ) (b : B) (u : Fin 2) :
    factorCircle τ (FreeLoop.growLength l b) (targetFactor τ l b u)=
      FreeLoop.circleEquiv τ l b 0 (Sum.inr ((0 : Fin 1),u)) := by
  rw [FreeLoop.circleEquiv_new]
  have he : FreeLoop.upperEdge l b 0 0=firstEdge l b := by apply Fin.ext;rfl
  rw [he]
  fin_cases u <;> norm_num [factorCircle,targetFactor]

 theorem circleCollapse_outer (τ : B→ FramedShape) (l : B→ℕ) (b c : B)
    (π : Equiv.Perm (Fin 2)) (s : Fin 2) :
    circleCollapse τ l b π (Sum.inr (Sum.inl (c,s)))=Sum.inr (Sum.inl (c,s)) := by
  have h:=circleCollapse_old τ l b π (Sum.inr (Sum.inl (c,s)))
  rw [FreeLoop.circleEquiv_outer] at h
  exact h

 theorem circleCollapse_factorSwap (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (f : ProductFactor τ (FreeLoop.growLength l b)) :
    circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b) (factorSwap τ l b π f))=
      circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b) f) := by
  by_cases hf : f∈Set.range (fourFactorEmbedding τ l b)
  · obtain ⟨x,rfl⟩:=hf
    cases x with
    | inl s =>
      change circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
        (factorSwap τ l b π (outerFactor τ (FreeLoop.growLength l b) b s)))=
          circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
            (outerFactor τ (FreeLoop.growLength l b) b s))
      rw [factorSwap_outer,factorCircle_target,circleCollapse_new,
        factorCircle_outer,circleCollapse_outer,Equiv.symm_apply_apply]
    | inr u =>
      change circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
        (factorSwap τ l b π (targetFactor τ l b u)))=
          circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b) (targetFactor τ l b u))
      rw [factorSwap_target,factorCircle_outer,circleCollapse_outer,
        factorCircle_target,circleCollapse_new]
  · rw [factorSwap_fixed τ l b π f hf]

 theorem slotCircle_old_collapse (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (productDegree τ k l)) :
    circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
      (slotEquiv τ k l b π (Sum.inl z)).1)=factorCircle τ l z.1 := by
  rw [slotEquiv_old_factor]
  change circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
    (factorSwap τ l b π (FreeLoop.factorEquiv τ l b 0 (Sum.inl z.1))))=_
  rw [circleCollapse_factorSwap,FreeLoop.factorCircle_old,circleCollapse_old]

 theorem slotCircle_new_collapse (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
      (slotEquiv τ k l b π (Sum.inr z)).1)=
        Sum.inr (Sum.inl (b,π.symm (gramFactorCoordinate z.1).2)) := by
  rw [slotEquiv_new_factor]
  change circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
    (factorSwap τ l b π (FreeLoop.factorEquiv τ l b 0 (Sum.inr z.1))))=_
  rw [circleCollapse_factorSwap,FreeLoop.factorCircle_new,circleCollapse_new]

 theorem circle_new_join (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (u : Fin 2) :
    (generatedCircleSetoid τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)).r
      (FreeLoop.circleEquiv τ l b 0 (Sum.inl (Sum.inr (Sum.inl (b,π.symm u)))))
      (FreeLoop.circleEquiv τ l b 0 (Sum.inr ((0 : Fin 1),u))) := by
  have h:=generatedCircleSetoid_mate τ k (FreeLoop.growLength l b) next
    (rawInsert τ k l b π P) (slotEquiv τ k l b π (Sum.inr (gramOutgoingSlot (0 : Fin 1) u)))
  rw [rawInsert_new,gramOneLoopRawPairing_outgoing,slotEquiv_new_incoming,
    slotEquiv_new_outgoing] at h
  rw [FreeLoop.circleEquiv_outer,FreeLoop.circleEquiv_new]
  have hi : (freeIncomingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) (π.symm u)).1=
      outerFactor τ (FreeLoop.growLength l b) b (π.symm u) := by
    simp [freeIncomingSlot,freeRowSlot,freeRowFactor,firstEdge,outerFactor,(π.symm u).isLt]
  rw [hi,factorCircle_outer] at h
  have he : FreeLoop.upperEdge l b 0 0=firstEdge l b := by apply Fin.ext;rfl
  rw [he]
  convert h using 1
  fin_cases u <;> rfl

 theorem circleCollapse_section_related (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (c : PhysicalCircle τ (FreeLoop.growLength l b)) :
    (generatedCircleSetoid τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)).r
      (FreeLoop.circleEquiv τ l b 0 (Sum.inl (circleCollapse τ l b π c))) c := by
  obtain ⟨c,rfl⟩ := (FreeLoop.circleEquiv τ l b 0).surjective c
  cases c with
  | inl c => rw [circleCollapse_old]
  | inr c =>
    rcases c with ⟨e,u⟩
    have he:e=0:=Subsingleton.elim _ _
    subst e
    rw [circleCollapse_new]
    exact circle_new_join τ k l next b π P u

end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_circle_kernel` -/

section

/-! # The initial singleton squeeze preserves every generated circle class

The original old mate relation lifts across the actual two new outer
joins. Conversely, the literal collapse preserves all mate and trace
relations, giving an exact quotient equivalence without label assumptions.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBoundary
section Kernel
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
  (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

noncomputable def circleLabel (c : PhysicalCircle τ (FreeLoop.growLength l b)) :
    Quotient (generatedCircleSetoid τ k l next P) :=
  Quotient.mk _ (circleCollapse τ l b π c)

 theorem circleLabel_old (c : PhysicalCircle τ l) :
    circleLabel τ k l next b π P (FreeLoop.circleEquiv τ l b 0 (Sum.inl c))=Quotient.mk _ c := by
  rw [circleLabel,circleCollapse_old]

 theorem circleSetoid_le_label :
    generatedCircleSetoid τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) ≤
      Setoid.ker (circleLabel τ k l next b π P) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    obtain ⟨z,rfl⟩ := (slotEquiv τ k l b π).surjective z
    cases z with
    | inl z =>
      change Quotient.mk _ (circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
        ((rawInsert τ k l b π P).val (slotEquiv τ k l b π (Sum.inl z))).1))=_
      rw [rawInsert_old,slotCircle_old_collapse]
      change Quotient.mk _ (factorCircle τ l (P.val z).1)=
        Quotient.mk _ (circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
          (slotEquiv τ k l b π (Sum.inl z)).1))
      rw [slotCircle_old_collapse]
      exact Quotient.sound (generatedCircleSetoid_mate τ k l next P z)
    | inr z =>
      change Quotient.mk _ (circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
        ((rawInsert τ k l b π P).val (slotEquiv τ k l b π (Sum.inr z))).1))=_
      rw [rawInsert_new,slotCircle_new_collapse]
      change Quotient.mk _ (Sum.inr (Sum.inl (b,π.symm (gramFactorCoordinate (gramOneLoopRawPairing.val z).1).2)))=
        Quotient.mk _ (circleCollapse τ l b π (factorCircle τ (FreeLoop.growLength l b)
          (slotEquiv τ k l b π (Sum.inr z)).1))
      rw [slotCircle_new_collapse,StationaryGramSource.terminalLocalRaw_coordinate]
  | trace c =>
    change Quotient.mk _ (circleCollapse τ l b π (Sum.inr (Sum.inl (c,1))))=
      Quotient.mk _ (circleCollapse τ l b π (Sum.inr (Sum.inl (next c,0))))
    rw [circleCollapse_outer,circleCollapse_outer]
    exact Quotient.sound (generatedCircleSetoid_trace τ k l next P c)

 theorem circleSetoid_old_lift : generatedCircleSetoid τ k l next P ≤
    Setoid.comap (fun c => FreeLoop.circleEquiv τ l b 0 (Sum.inl c))
      (generatedCircleSetoid τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)) := by
  let G:=generatedCircleSetoid τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)
  have hat (z : GlobalSlots (productDegree τ k l)) : G.r
      (FreeLoop.circleEquiv τ l b 0 (Sum.inl (factorCircle τ l z.1)))
      (factorCircle τ (FreeLoop.growLength l b) (slotEquiv τ k l b π (Sum.inl z)).1) := by
    have h:=circleCollapse_section_related τ k l next b π P
      (factorCircle τ (FreeLoop.growLength l b) (slotEquiv τ k l b π (Sum.inl z)).1)
    rw [slotCircle_old_collapse] at h
    exact h
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have h:=generatedCircleSetoid_mate τ k (FreeLoop.growLength l b) next
      (rawInsert τ k l b π P) (slotEquiv τ k l b π (Sum.inl z))
    rw [rawInsert_old] at h
    exact G.trans (hat (P.val z)) (G.trans h (G.symm (hat z)))
  | trace c =>
    change G.r (FreeLoop.circleEquiv τ l b 0 (Sum.inl (Sum.inr (Sum.inl (c,1)))))
      (FreeLoop.circleEquiv τ l b 0 (Sum.inl (Sum.inr (Sum.inl (next c,0)))))
    rw [FreeLoop.circleEquiv_outer,FreeLoop.circleEquiv_outer]
    exact generatedCircleSetoid_trace τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) c

 theorem circleLabel_kernel_le : Setoid.ker (circleLabel τ k l next b π P) ≤
    generatedCircleSetoid τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) := by
  intro c d h
  let G:=generatedCircleSetoid τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)
  exact G.trans (G.symm (circleCollapse_section_related τ k l next b π P c))
    (G.trans (circleSetoid_old_lift τ k l next b π P (Quotient.exact h))
      (circleCollapse_section_related τ k l next b π P d))

noncomputable def circleQuotientMap :
    Quotient (generatedCircleSetoid τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)) →
      Quotient (generatedCircleSetoid τ k l next P) :=
  Quotient.lift (circleLabel τ k l next b π P) (fun _ _ h => circleSetoid_le_label τ k l next b π P h)

noncomputable def circleQuotientEquiv :
    Quotient (generatedCircleSetoid τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)) ≃
      Quotient (generatedCircleSetoid τ k l next P) := by
  apply Equiv.ofBijective (circleQuotientMap τ k l next b π P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => intro h;exact Quotient.sound (circleLabel_kernel_le τ k l next b π P h)
  · intro x
    induction x using Quotient.inductionOn with
    | h c => exact ⟨Quotient.mk _ (FreeLoop.circleEquiv τ l b 0 (Sum.inl c)),circleLabel_old τ k l next b π P c⟩
end Kernel

 theorem circleQuotient_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    Nat.card (Quotient (generatedCircleSetoid τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)))=
      Nat.card (Quotient (generatedCircleSetoid τ k l next P)) :=
  Nat.card_congr (circleQuotientEquiv τ k l next b π P)

end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_numeric_chart` -/

section

/-! # The shorter initial-row word has the same original numerical sources

Only the first free sample is removed. The original outer coordinate pair
is retained literally, with its first-edge identification proved from the
actual four-slot singleton matching rather than assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeBoundary

noncomputable def retainedWalkRows (l : B→ℕ) (b : B)
    (A : ∀c,Fin (FreeLoop.growLength l b c+1)→ Fin m) (c : B) (q : Fin (l c+1)) : Fin m :=
  A c (retainedPosition l b c q)

omit [Fintype B] in
noncomputable def retainedGramCircles (l : B→ℕ) (b : B)
    (D : ∀c,Fin (FreeLoop.growLength l b c)→ Fin d×Fin d) (c : B) (e : Fin (l c)) : Fin d×Fin d :=
  D c (FreeLoop.retainedEdge l b 0 c e)

 omit [Fintype B] in
 theorem circleSection_gram (τ : B→ FramedShape) (l : B→ℕ) (b c : B)
    (e : Fin (l c)) (u : Fin 2) :
    FreeLoop.circleEquiv τ l b 0 (Sum.inl (Sum.inr (Sum.inr ⟨c,e,u⟩)))=
      Sum.inr (Sum.inr ⟨c,FreeLoop.retainedEdge l b 0 c e,u⟩) := by
  have h:=FreeLoop.factorCircle_old τ l b 0
    (⟨c,Sum.inr (e,⟨u.val,by have h:=u.isLt;omega⟩)⟩ : ProductFactor τ l)
  rw [FreeLoop.factorEquiv_old_literal] at h
  convert h.symm using 1 <;> fin_cases u <;> rfl

 theorem numericRow_old (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (S : ∀c,Fin ((τ c).squares+1)↪Fin m)
    (A : ∀c,Fin (FreeLoop.growLength l b c+1)→ Fin m) (x : PhysicalRow τ l) :
    VerticalRootPairGramWick.rowLabel τ (FreeLoop.growLength l b) S A (rowEquiv τ l b (Sum.inl x))=
      VerticalRootPairGramWick.rowLabel τ l S (retainedWalkRows l b A) x := by
  cases x with
  | inl x => rcases x with ⟨c,a⟩;rw [rowEquiv_source];rfl
  | inr x => rcases x with ⟨c,q⟩;rw [rowEquiv_walk];rfl

 omit [Fintype B] in
 theorem numericCircle_old (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (C : ∀c,Fin ((τ c).interior+4)↪Fin d)
    (D : ∀c,Fin (FreeLoop.growLength l b c)→ Fin d×Fin d) (i j : B→ Fin d)
    (x : PhysicalCircle τ l) :
    VerticalRootPairGramWick.circleLabel τ (FreeLoop.growLength l b) C D i j
      (FreeLoop.circleEquiv τ l b 0 (Sum.inl x))=
      VerticalRootPairGramWick.circleLabel τ l C (retainedGramCircles l b D) i j x := by
  rcases x with ⟨c,a⟩ | (⟨c,u⟩ | ⟨c,e,u⟩)
  · rw [FreeLoop.circleEquiv_source];rfl
  · rw [FreeLoop.circleEquiv_outer];rfl
  · rw [circleSection_gram];rfl

 omit [Fintype B] in
 theorem outerFactor_numeric (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (S : ∀c,Fin ((τ c).squares+1)↪Fin m) (C : ∀c,Fin ((τ c).interior+4)↪Fin d)
    (A : ∀c,Fin (l c+1)→ Fin m) (D : ∀c,Fin (l c)→ Fin d×Fin d)
    (i j : B→ Fin d) (u : Fin 2) :
    productCoordinate τ l S C (walkOutput l A) i j (fun c=>pathLabels (A c) (D c))
      (outerFactor τ l b u)=(A b 0,if u.val=0 then i b else j b) := by
  fin_cases u <;> rfl

 omit [Fintype B] in
 theorem sourceFactor_numeric (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (S : ∀c,Fin ((τ c).squares+1)↪Fin m) (C : ∀c,Fin ((τ c).interior+4)↪Fin d)
    (A : ∀c,Fin (FreeLoop.growLength l b c+1)→ Fin m)
    (D : ∀c,Fin (FreeLoop.growLength l b c)→ Fin d×Fin d)
    (i j : B→ Fin d) (u : Fin 2) :
    productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A)
      i j (fun c=>pathLabels (A c) (D c)) (sourceFactor τ l b u)=
        (A b 0,if u.val=0 then (D b (firstEdge l b)).1 else (D b (firstEdge l b)).2) := by
  fin_cases u <;> rfl

section Actual
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
  (S : ∀c,Fin ((τ c).squares+1)↪Fin m) (C : ∀c,Fin ((τ c).interior+4)↪Fin d)
  (A : ∀c,Fin (FreeLoop.growLength l b c+1)→ Fin m)
  (D : ∀c,Fin (FreeLoop.growLength l b c)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k (FreeLoop.growLength l b))
    (productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A) i j
      (fun c=>pathLabels (A c) (D c))))
  (hs : ∀x : PhysicalRow τ (FreeLoop.growLength l b),
    (generatedRowSetoid τ k (FreeLoop.growLength l b) W.val).r x
      (Sum.inr ⟨b,(firstEdge l b).castSucc⟩)→ x=Sum.inr ⟨b,(firstEdge l b).castSucc⟩)
  (hD : (D b (firstEdge l b)).1≠(D b (firstEdge l b)).2)

 omit [Fintype B] in
 theorem actual_port_identification (u : Fin 2) :
    (if u.val=0 then (D b (firstEdge l b)).1 else (D b (firstEdge l b)).2)=
      (if ((actualOrientation τ k l b S C A D i j W hs hD).symm u).val=0 then i b else j b) := by
  let π:=actualOrientation τ k l b S C A D i j W hs hD
  have hm:=actual_boundary_new_mates τ k l b S C A D i j W hs hD (gramOutgoingSlot (0 : Fin 1) u)
  rw [gramOneLoopRawPairing_outgoing,slotEquiv_new_outgoing,slotEquiv_new_incoming] at hm
  have hc:=congrArg Prod.snd (W.property (freeOutgoingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) u))
  rw [hm] at hc
  have hi : (freeIncomingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) (π.symm u)).1=
      outerFactor τ (FreeLoop.growLength l b) b (π.symm u) := by
    simp [freeIncomingSlot,freeRowSlot,freeRowFactor,firstEdge,outerFactor,(π.symm u).isLt]
  change (productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A)
    i j (fun c=>pathLabels (A c) (D c))
      (freeIncomingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) (π.symm u)).1).2=
    (productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A)
      i j (fun c=>pathLabels (A c) (D c)) (sourceFactor τ l b u)).2 at hc
  rw [hi,outerFactor_numeric,sourceFactor_numeric] at hc
  exact hc.symm

 omit [Fintype B] in
 theorem numericCircle_collapse (x : PhysicalCircle τ (FreeLoop.growLength l b)) :
    VerticalRootPairGramWick.circleLabel τ l C (retainedGramCircles l b D) i j
      (circleCollapse τ l b (actualOrientation τ k l b S C A D i j W hs hD) x)=
        VerticalRootPairGramWick.circleLabel τ (FreeLoop.growLength l b) C D i j x := by
  obtain ⟨x,rfl⟩ := (FreeLoop.circleEquiv τ l b 0).surjective x
  cases x with
  | inl x => rw [circleCollapse_old];exact (numericCircle_old τ l b C D i j x).symm
  | inr x =>
    rcases x with ⟨e,u⟩
    have he:e=0:=Subsingleton.elim _ _
    subst e
    rw [circleCollapse_new,FreeLoop.circleEquiv_new]
    have he : FreeLoop.upperEdge l b 0 0=firstEdge l b := by apply Fin.ext;rfl
    rw [he]
    exact (actual_port_identification τ k l b S C A D i j W hs hD u).symm

 theorem factorEquiv_old_coordinate
    (hanchor : ∀c,A c (Fin.last (FreeLoop.growLength l b c))=S c 0)
    (f : ProductFactor τ l) :
    productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A)
      i j (fun c=>pathLabels (A c) (D c)) (factorEquiv τ l b (actualOrientation τ k l b S C A D i j W hs hD) (Sum.inl f))=
        productCoordinate τ l S C (walkOutput l (retainedWalkRows l b A)) i j
          (fun c=>pathLabels (retainedWalkRows l b A c) (retainedGramCircles l b D c)) f := by
  have ha : ∀c,retainedWalkRows l b A c (Fin.last (l c))=S c 0 := by
    intro c
    exact (congrArg (A c) (retainedPosition_last l b c)).trans (hanchor c)
  apply Prod.ext
  · rw [←rowLabel_factorRow τ (FreeLoop.growLength l b) S C A D i j hanchor,
      factorRow_old,numericRow_old,rowLabel_factorRow τ l S C (retainedWalkRows l b A)
        (retainedGramCircles l b D) i j ha]
  · rw [←circleLabel_factorCircle τ (FreeLoop.growLength l b) S C A D i j]
    have hc:=numericCircle_collapse τ k l b S C A D i j W hs hD
      (factorCircle τ (FreeLoop.growLength l b) (factorEquiv τ l b
        (actualOrientation τ k l b S C A D i j W hs hD) (Sum.inl f)))
    change VerticalRootPairGramWick.circleLabel τ l C (retainedGramCircles l b D) i j
      (circleCollapse τ l b (actualOrientation τ k l b S C A D i j W hs hD)
        (factorCircle τ (FreeLoop.growLength l b) (factorSwap τ l b
          (actualOrientation τ k l b S C A D i j W hs hD) (FreeLoop.factorEquiv τ l b 0 (Sum.inl f)))))=_ at hc
    rw [circleCollapse_factorSwap,FreeLoop.factorCircle_old,circleCollapse_old] at hc
    exact hc.symm.trans (circleLabel_factorCircle τ l S C (retainedWalkRows l b A)
      (retainedGramCircles l b D) i j f)
end Actual
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_row_kernel` -/

section

/-! # The actual boundary squeeze adds exactly one generated sample class

The original slot involution transports every retained mate generator, and
all four added slots lie at the one fresh physical initial row.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeBoundary

section Kernel
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
  (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

noncomputable def rowLabel (x : PhysicalRow τ (FreeLoop.growLength l b)) :
    Quotient (generatedRowSetoid τ k l P) ⊕ Fin 1 :=
  Sum.map (Quotient.mk _) id ((rowEquiv τ l b).symm x)

 theorem rowLabel_old (x : PhysicalRow τ l) :
    rowLabel τ k l b P (rowEquiv τ l b (Sum.inl x))=Sum.inl (Quotient.mk _ x) := by
  simp only [rowLabel,Equiv.symm_apply_apply,Sum.map_inl]

 theorem rowLabel_new (u : Fin 1) :
    rowLabel τ k l b P (rowEquiv τ l b (Sum.inr u))=Sum.inr u := by
  simp only [rowLabel,Equiv.symm_apply_apply,Sum.map_inr,id_eq]

 theorem rowSetoid_le_label :
    generatedRowSetoid τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P) ≤
      Setoid.ker (rowLabel τ k l b P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    obtain ⟨z,rfl⟩ := (slotEquiv τ k l b π).surjective z
    cases z with
    | inl z =>
      change rowLabel τ k l b P (factorRow τ (FreeLoop.growLength l b)
        ((rawInsert τ k l b π P).val (slotEquiv τ k l b π (Sum.inl z))).1)=_
      rw [rawInsert_old,slotEquiv_old_row,slotEquiv_old_row,rowLabel_old,rowLabel_old]
      exact congrArg Sum.inl (Quotient.sound (generatedRowSetoid_mate τ k l P z))
    | inr z =>
      change rowLabel τ k l b P (factorRow τ (FreeLoop.growLength l b)
        ((rawInsert τ k l b π P).val (slotEquiv τ k l b π (Sum.inr z))).1)=_
      rw [rawInsert_new,slotEquiv_new_row,slotEquiv_new_row]

 theorem rowSetoid_old_lift : generatedRowSetoid τ k l P ≤
    Setoid.comap (fun x => rowEquiv τ l b (Sum.inl x))
      (generatedRowSetoid τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have h:=generatedRowSetoid_mate τ k (FreeLoop.growLength l b)
      (rawInsert τ k l b π P) (slotEquiv τ k l b π (Sum.inl z))
    rw [rawInsert_old,slotEquiv_old_row,slotEquiv_old_row] at h
    exact h

 theorem rowLabel_kernel_le : Setoid.ker (rowLabel τ k l b P) ≤
    generatedRowSetoid τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P) := by
  intro x y h
  change rowLabel τ k l b P x=rowLabel τ k l b P y at h
  obtain ⟨x,rfl⟩ := (rowEquiv τ l b).surjective x
  obtain ⟨y,rfl⟩ := (rowEquiv τ l b).surjective y
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [rowLabel_old,rowLabel_old] at h
      exact rowSetoid_old_lift τ k l b π P (Quotient.exact (Sum.inl.inj h))
    | inr y => rw [rowLabel_old,rowLabel_new] at h;cases h
  | inr x =>
    cases y with
    | inl y => rw [rowLabel_new,rowLabel_old] at h;cases h
    | inr y =>
      have hxy : x=y:=Subsingleton.elim _ _
      subst y
      exact (generatedRowSetoid τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P)).refl _

noncomputable def rowQuotientMap :
    Quotient (generatedRowSetoid τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P)) →
      Quotient (generatedRowSetoid τ k l P) ⊕ Fin 1 :=
  Quotient.lift (rowLabel τ k l b P) (fun _ _ h => rowSetoid_le_label τ k l b π P h)

noncomputable def rowQuotientEquiv :
    Quotient (generatedRowSetoid τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P)) ≃
      Quotient (generatedRowSetoid τ k l P) ⊕ Fin 1 := by
  apply Equiv.ofBijective (rowQuotientMap τ k l b π P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => intro h;exact Quotient.sound (rowLabel_kernel_le τ k l b π P h)
  · intro x
    cases x with
    | inl x =>
      induction x using Quotient.inductionOn with
      | h x => exact ⟨Quotient.mk _ (rowEquiv τ l b (Sum.inl x)),rowLabel_old τ k l b P x⟩
    | inr u => exact ⟨Quotient.mk _ (rowEquiv τ l b (Sum.inr u)),rowLabel_new τ k l b P u⟩
end Kernel

 theorem rowQuotient_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    Nat.card (Quotient (generatedRowSetoid τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P)))=
      Nat.card (Quotient (generatedRowSetoid τ k l P))+1 := by
  rw [Nat.card_congr (rowQuotientEquiv τ k l b π P),Nat.card_sum,Nat.card_fin]

end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_forward_geometry` -/

section

/-! The literal initial singleton reader recovers its port permutation
and shorter original matching jointly. Its intended fresh physical row
is genuinely a singleton generated class, with no numerical premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeBoundary

 theorem rawInsert_singleton (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    GeneratedFreeSingleton τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P) b (firstEdge l b) :=by
  intro x hx
  have hr : rowEquiv τ l b (Sum.inr (0 : Fin 1))=
      Sum.inr ⟨b,(firstEdge l b).castSucc⟩:=rowEquiv_new τ l b 0
  rw [←hr] at hx ⊢
  obtain ⟨a,rfl⟩:=(rowEquiv τ l b).surjective x
  cases a with
  | inl a=>
    have he:=rowSetoid_le_label τ k l b π P hx
    change rowLabel τ k l b P (rowEquiv τ l b (.inl a))=
      rowLabel τ k l b P (rowEquiv τ l b (.inr (0 : Fin 1))) at he
    rw [rowLabel_old,rowLabel_new] at he
    cases he
  | inr a=>
    have ha : a=0:=Subsingleton.elim _ _
    subst a
    rfl

 omit [Fintype B] in
 theorem rawInsert_first_outgoing (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) (u : Fin 2) :
    (rawInsert τ k l b π P).val (freeOutgoingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) u)=
      freeIncomingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) (π.symm u) :=by
  rw [←slotEquiv_new_outgoing τ k l b π u,rawInsert_new,
    gramOneLoopRawPairing_outgoing,slotEquiv_new_incoming]

 omit [Fintype B] in
 theorem rawInsert_joint_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) :
    Function.Injective (fun x : Equiv.Perm (Fin 2)×RawPairing τ k l=>rawInsert τ k l b x.1 x.2) :=by
  intro x y he
  have hπ : x.1.symm=y.1.symm:=by
    apply Equiv.ext
    intro u
    have hm:=congrArg (fun Q : RawPairing τ k (FreeLoop.growLength l b)=>
      Q.val (freeOutgoingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) u)) he
    rw [rawInsert_first_outgoing,rawInsert_first_outgoing] at hm
    exact freeIncomingSlot_injective τ k (FreeLoop.growLength l b) b (firstEdge l b) hm
  have hp : x.1=y.1:=by simpa only [Equiv.symm_symm] using congrArg Equiv.symm hπ
  apply Prod.ext hp
  apply rawInsert_injective τ k l b x.1
  simpa only [←hp] using he
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_label_coordinates` -/

section

/-! Original coordinate observables of the initial-row singleton.
The extra sample class is free; new Gram circle labels are the actual
outer pair through its read two-port permutation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeBoundary
section Fixed
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
  (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
 theorem rowQuotient_source (c : B) (a : Fin ((τ c).squares+1)) :
    rowQuotientEquiv τ k l b π P
      (generatedSourceRowClass τ k (FreeLoop.growLength l b) (rawInsert τ k l b π P) c a)=
        Sum.inl (generatedSourceRowClass τ k l P c a) := by
  induction a using Fin.cases with
  | zero =>
    have h:=rowLabel_old τ k l b P (Sum.inr ⟨c,Fin.last (l c)⟩)
    rw [rowEquiv_walk,retainedPosition_last] at h
    exact h
  | succ a =>
    have h:=rowLabel_old τ k l b P (Sum.inl ⟨c,a⟩)
    rw [rowEquiv_source] at h
    exact h


 omit [Fintype B] in
 theorem circleQuotient_source (c : B) (a : Fin ((τ c).interior+4)) :
    circleQuotientEquiv τ k l next b π P
      (generatedSourceCircleClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) c a)=
        generatedSourceCircleClass τ k l next P c a := by
  have hh:=circleLabel_old τ k l next b π P (.inl ⟨c,a⟩)
  rw [FreeLoop.circleEquiv_source] at hh
  exact hh

 omit [Fintype B] in
 theorem circleQuotient_outer (c : B) (u : Fin 2) :
    circleQuotientEquiv τ k l next b π P (Quotient.mk _ (.inr (.inl (c,u))))=
      Quotient.mk _ (.inr (.inl (c,u))) := by
  have hh:=circleLabel_old τ k l next b π P (.inr (.inl (c,u)))
  rw [FreeLoop.circleEquiv_outer] at hh
  exact hh

 omit [Fintype B] in
 theorem circleQuotient_retained (c : B) (e : Fin (l c)) (u : Fin 2) :
    circleQuotientEquiv τ k l next b π P
      (generatedGramClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)
        c (FreeLoop.retainedEdge l b 0 c e) u)=generatedGramClass τ k l next P c e u := by
  have hh:=circleLabel_old τ k l next b π P (.inr (.inr ⟨c,e,u⟩))
  rw [circleSection_gram] at hh
  exact hh

 omit [Fintype B] in
 theorem circleQuotient_new (u : Fin 2) :
    circleQuotientEquiv τ k l next b π P
      (generatedGramClass τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P)
        b (firstEdge l b) u)=Quotient.mk _ (.inr (.inl (b,π.symm u))) := by
  have he : FreeLoop.upperEdge l b 0 0=firstEdge l b:=by apply Fin.ext;rfl
  have hh:=circleCollapse_new τ l b π ((0 : Fin 1),u)
  rw [FreeLoop.circleEquiv_new,he] at hh
  change Quotient.mk _ (circleCollapse τ l b π (.inr (.inr ⟨b,firstEdge l b,u⟩)))=_
  rw [hh]
end Fixed

 omit [Fintype B] in
 theorem gramEdge_old_or_new (l : B→ℕ) (b c : B) (e : Fin (FreeLoop.growLength l b c)) :
    (∃f : Fin (l c),e=FreeLoop.retainedEdge l b 0 c f) ∨
      ∃h : c=b,Fin.cast (congrArg (FreeLoop.growLength l b) h) e=firstEdge l b :=by
  by_cases hc:c=b
  · subst c
    have he : e.val< l b+1:=by simpa only [FreeLoop.growLength_same] using e.isLt
    by_cases h0:e.val=0
    · right
      refine ⟨rfl,?_⟩
      exact Fin.ext h0
    · left
      refine ⟨⟨e.val-1,by omega⟩,?_⟩
      apply Fin.ext
      simp only [FreeLoop.retainedEdge,Fin.val_mk,true_and,
        show (0 : Fin (l b+1)).val≤ e.val-1 from Nat.zero_le _,ite_true]
      omega
  · left
    refine ⟨⟨e.val,by simpa only [FreeLoop.growLength_other l b c hc] using e.isLt⟩,?_⟩
    apply Fin.ext
    simp [FreeLoop.retainedEdge,hc]
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
