import graph.vertical.root.pair.free.bubble
import graph.vertical.root.pair.free.bubble_raw
import graph.vertical.root.pair.generated.label_equiv

/-!
# Bubble row transport

This module collects the following parts, each in its own section:

- `bubble_linear_rows`: Linear sample-position collapse of the two-edge free primitive
- `bubble_numeric_erasure`: The true shorter numeric source word after regular free-leaf erasure
- `bubble_rows`: Exact physical-row occurrence chart of the free-bubble primitive
- `bubble_row_transport`: Actual row transport and the generated boundary join
-/

/-! ## `bubble_linear_rows` -/

section

/-! # Linear sample-position collapse of the two-edge free primitive

The middle position is removed as its own generated class, and the two
neighbor positions are identified. These are exact original linear walk
coordinates, including the initial, terminal and empty lower-walk cases.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
namespace FreeBubble

def linearRowCollapse {n : ℕ} (p : Fin (n+1)) (r : Fin (n+3)) : Fin (n+1) ⊕ Unit :=
  if hr : r.val=p.val+1 then Sum.inr () else
    Sum.inl ⟨if r.val ≤ p.val then r.val else r.val-2,by
      have hp:=p.isLt
      have h:=r.isLt
      split_ifs <;> omega⟩

def linearRowSection {n : ℕ} (p : Fin (n+1)) : Fin (n+1) ⊕ Unit → Fin (n+3)
  | Sum.inl r => ⟨if r.val < p.val then r.val else r.val+2,by
      have h:=r.isLt;split_ifs <;> omega⟩
  | Sum.inr _ => ⟨p.val+1,by have h:=p.isLt;omega⟩

theorem linearRowCollapse_section {n : ℕ} (p : Fin (n+1)) (r : Fin (n+1) ⊕ Unit) :
    linearRowCollapse p (linearRowSection p r) = r := by
  cases r with
  | inl r =>
    by_cases hr : r.val < p.val
    · have hm : r.val ≠ p.val+1 := by omega
      simp only [linearRowSection,ite_eq_left hr,linearRowCollapse,dite_eq_right hm,ite_eq_left (show r.val ≤ p.val by omega)]
    · have hm : r.val+2 ≠ p.val+1 := by omega
      simp only [linearRowSection,ite_eq_right hr,linearRowCollapse,dite_eq_right hm,
        ite_eq_right (show ¬r.val+2 ≤ p.val by omega)]
      apply congrArg Sum.inl
      apply Fin.ext
      change r.val+2-2=r.val
      omega
  | inr u => cases u;simp [linearRowSection,linearRowCollapse]

theorem linearRowCollapse_surjective {n : ℕ} (p : Fin (n+1)) : Function.Surjective (linearRowCollapse p) :=
  fun r => ⟨linearRowSection p r,linearRowCollapse_section p r⟩

/-- The only repeated retained position is the genuine pair of bubble
neighbors. The removed middle position has a singleton fiber. -/
theorem linearRowCollapse_fiber {n : ℕ} (p : Fin (n+1)) (r s : Fin (n+3))
    (h : linearRowCollapse p r = linearRowCollapse p s) :
    r=s ∨ (r.val=p.val ∧ s.val=p.val+2) ∨ (r.val=p.val+2 ∧ s.val=p.val) := by
  by_cases hr : r.val=p.val+1
  · by_cases hs : s.val=p.val+1
    · exact Or.inl (Fin.ext (hr.trans hs.symm))
    · simp only [linearRowCollapse,dite_eq_left hr,dite_eq_right hs] at h
      cases h
  · by_cases hs : s.val=p.val+1
    · simp only [linearRowCollapse,dite_eq_right hr,dite_eq_left hs] at h
      cases h
    · simp only [linearRowCollapse,dite_eq_right hr,dite_eq_right hs] at h
      have hv:=congrArg Fin.val (Sum.inl.inj h)
      change (if r.val ≤ p.val then r.val else r.val-2) =
        (if s.val ≤ p.val then s.val else s.val-2) at hv
      by_cases he : r.val=s.val
      · exact Or.inl (Fin.ext he)
      · right
        by_cases hrs : r.val < s.val
        · left;split_ifs at hv <;> omega
        · right;split_ifs at hv <;> omega

theorem linearRowCollapse_middle_iff {n : ℕ} (p : Fin (n+1)) (r : Fin (n+3)) :
    linearRowCollapse p r = Sum.inr () ↔ r.val=p.val+1 := by
  by_cases hr : r.val=p.val+1 <;> simp [linearRowCollapse,hr]

theorem linearRowCollapse_zero {n : ℕ} (p : Fin (n+1)) :
    linearRowCollapse p (0 : Fin (n+3)) = Sum.inl (0 : Fin (n+1)) := by
  simp [linearRowCollapse]

theorem linearRowCollapse_last {n : ℕ} (p : Fin (n+1)) :
    linearRowCollapse p (Fin.last (n+2)) = Sum.inl (Fin.last n) := by
  have hp:=p.isLt
  have hm : n+2 ≠ p.val+1 := by omega
  have hg : ¬n+2 ≤ p.val := by omega
  simp only [linearRowCollapse,Fin.val_last,dite_eq_right hm,ite_eq_right hg]
  apply congrArg Sum.inl
  apply Fin.ext
  change n+2-2=n
  omega

theorem linearRowCollapse_old_left {n : ℕ} (p : Fin (n+1)) (e : Fin n) :
    linearRowCollapse p (oldEdge p e).castSucc = Sum.inl e.castSucc := by
  by_cases he : e.val < p.val
  · have hm : e.val ≠ p.val+1 := by omega
    simp only [oldEdge,ite_eq_left he,linearRowCollapse,Fin.val_castSucc,dite_eq_right hm,ite_eq_left (show e.val ≤ p.val by omega)]
    exact congrArg Sum.inl (Fin.ext rfl)
  · have hm : e.val+2 ≠ p.val+1 := by omega
    simp only [oldEdge,ite_eq_right he,linearRowCollapse,Fin.val_castSucc,dite_eq_right hm,
      ite_eq_right (show ¬e.val+2 ≤ p.val by omega)]
    apply congrArg Sum.inl
    apply Fin.ext
    change e.val+2-2=e.val
    omega

theorem linearRowCollapse_old_right {n : ℕ} (p : Fin (n+1)) (e : Fin n) :
    linearRowCollapse p (oldEdge p e).succ = Sum.inl e.succ := by
  by_cases he : e.val < p.val
  · have hm : e.val+1 ≠ p.val+1 := by omega
    simp only [oldEdge,ite_eq_left he,linearRowCollapse,Fin.val_succ,dite_eq_right hm,ite_eq_left (show e.val+1 ≤ p.val by omega)]
    exact congrArg Sum.inl (Fin.ext rfl)
  · have hm : e.val+2+1 ≠ p.val+1 := by omega
    simp only [oldEdge,ite_eq_right he,linearRowCollapse,Fin.val_succ,dite_eq_right hm,
      ite_eq_right (show ¬e.val+2+1 ≤ p.val by omega)]
    apply congrArg Sum.inl
    apply Fin.ext
    change e.val+2+1-2=e.val+1
    omega

theorem linearRowCollapse_new_left {n : ℕ} (p : Fin (n+1)) (e : Fin 2) :
    linearRowCollapse p (newEdge p e).castSucc = if e=0 then Sum.inl p else Sum.inr () := by
  fin_cases e
  · simp [newEdge,linearRowCollapse]
  · simp [newEdge,linearRowCollapse]

theorem linearRowCollapse_new_right {n : ℕ} (p : Fin (n+1)) (e : Fin 2) :
    linearRowCollapse p (newEdge p e).succ = if e=0 then Sum.inr () else Sum.inl p := by
  fin_cases e
  · simp [newEdge,linearRowCollapse]
  · have hm : p.val+1+1 ≠ p.val+1 := by omega
    have hg : ¬p.val+1+1 ≤ p.val := by omega
    simp [newEdge,linearRowCollapse,hg,Nat.add_assoc]


end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_numeric_erasure` -/

section

/-! # The true shorter numeric source word after regular free-leaf erasure

The generated neighboring-row identification supplies the literal sample
join. Every retained original factor then has exactly its inherited
numeric coordinate. The shorter matching is therefore a genuine numeric
Wick pairing with the original source injections and trace endpoints.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeBubble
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
  (hs : GeneratedFreeSingleton τ k (growLength l b) W.val b (upperEdge l b p 1))
  (hD : (D b (upperEdge l b p 1)).1≠(D b (upperEdge l b p 1)).2)
  (hcircle : ∀ u : Fin 2, Nat.card {x : PhysicalCircle τ (growLength l b) //
    (generatedCircleSetoid τ k (growLength l b) next W.val).r x
      (Sum.inr (Sum.inr ⟨b,upperEdge l b p 1,u⟩))}=2)

include hanchor hs hD hcircle

 theorem actual_boundary_join : A b (bubblePosition l b p 0)=A b (bubblePosition l b p 2) := by
  have hr:=free_singleton_regular_neighbor_rows_related τ k (growLength l b) next S C A D i j W b
    (upperEdge l b p 1) (upperEdge_second_pos l b p) hs hD hcircle
  have hh:=generatedRowSetoid_le_numeric τ k (growLength l b) S C A D i j W hanchor hr
  change A b (freePrecedingEdge (growLength l b) b (upperEdge l b p 1)
    (upperEdge_second_pos l b p)).castSucc=A b (upperEdge l b p 1).succ at hh
  have h0 : (freePrecedingEdge (growLength l b) b (upperEdge l b p 1)
      (upperEdge_second_pos l b p)).castSucc=bubblePosition l b p 0 := by
    rw [upperEdge_preceding]
    apply Fin.ext
    rfl
  have h2 : (upperEdge l b p 1).succ=bubblePosition l b p 2 := by
    apply Fin.ext
    change p.val+1+1=p.val+2
    omega
  exact Eq.mp (congrArg (fun t => A b t=A b (bubblePosition l b p 2)) h0)
    (hh.trans (congrArg (A b) h2))

 theorem retainedWalkRows_anchor (c : B) :
    retainedWalkRows l b p A c (Fin.last (l c))=S c 0 :=
  (retainedPosition_last_label l b p A
    (actual_boundary_join τ k l b p next S C A D i j W hanchor hs hD hcircle) c).trans (hanchor c)

noncomputable def erasedPairing :
    GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l (retainedWalkRows l b p A)) i j
        (fun c => pathLabels (retainedWalkRows l b p A c) (retainedGramCircles l b p D c))) := by
  refine ⟨erasedRaw τ k l b p next S C A D i j W hs hD hcircle,?_⟩
  intro z
  have hm:=erasedRaw_mate τ k l b p next S C A D i j W hs hD hcircle z
  have hc := (congrArg (fun x : GlobalSlots (productDegree τ k (growLength l b)) =>
    productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) i j
      (fun c => pathLabels (A c) (D c)) x.1) hm).symm.trans
        (W.property (slotEquiv τ k l b p (Sum.inl z)))
  change productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) i j
      (fun c => pathLabels (A c) (D c))
        ((slotEquiv τ k l b p (Sum.inl
          ((erasedRaw τ k l b p next S C A D i j W hs hD hcircle).val z))).1) =
    productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) i j
      (fun c => pathLabels (A c) (D c)) ((slotEquiv τ k l b p (Sum.inl z)).1) at hc
  rw [slotEquiv_old_factor,slotEquiv_old_factor] at hc
  have hj:=actual_boundary_join τ k l b p next S C A D i j W hanchor hs hD hcircle
  exact (factorEquiv_old_coordinate τ l b p S C A D i j hj _).symm.trans
    (hc.trans (factorEquiv_old_coordinate τ l b p S C A D i j hj _))

 theorem erasedPairing_raw :
    (erasedPairing τ k l b p next S C A D i j W hanchor hs hD hcircle).val=
      erasedRaw τ k l b p next S C A D i j W hs hD hcircle := rfl

noncomputable def erasedNumericLabels (htrace : ∀ c, j c=i (next c))
    (hij : ∀ c, i c≠j c) (hDall : ∀ c e, (D c e).1≠(D c e).2) :
    SameRawNumericLabels τ k l next (erasedRaw τ k l b p next S C A D i j W hs hD hcircle) d m where
  sourceRows := S
  sourceCircles := C
  walkRows := retainedWalkRows l b p A
  gramCircles := retainedGramCircles l b p D
  outerLeft := i
  outerRight := j
  anchor := retainedWalkRows_anchor τ k l b p next S C A D i j W hanchor hs hD hcircle
  trace := htrace
  outer_distinct := hij
  gram_distinct := fun c e => hDall c (retainedEdge l b p c e)
  preserving := (erasedPairing τ k l b p next S C A D i j W hanchor hs hD hcircle).property
end Actual
end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_rows` -/

section

/-! # Exact physical-row occurrence chart of the free-bubble primitive

Two new physical positions are inserted. The first is the free singleton;
the second is identified with the retained boundary position. This chart
separates physical occurrence insertion from the generated row quotient.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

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
    Fin (l b+1) ⊕ Fin 2 ≃ Fin (growLength l b b+1) :=
  (edgeEquiv p.succ).trans (finCongr (by rw [growLength_same]))

private noncomputable def otherWalkEquiv (l : B → ℕ) (b : B) (c : {c : B // c ≠ b}) :
    Fin (l c.val+1) ≃ Fin (growLength l b c.val+1) :=
  finCongr (by rw [growLength_other l b c.val c.property])

noncomputable def walkRowEquiv (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    WalkRows l ⊕ Fin 2 ≃ WalkRows (growLength l b) :=
  rowSigmaSplice (fun c => Fin (l c+1)) (fun c => Fin (growLength l b c+1)) b
    (Fin 2) (selectedWalkEquiv l b p) (otherWalkEquiv l b)

noncomputable def rowEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    PhysicalRow τ l ⊕ Fin 2 ≃ PhysicalRow τ (growLength l b) :=
  (Equiv.sumAssoc (SourceRows τ) (WalkRows l) (Fin 2)).trans
    (Equiv.sumCongr (Equiv.refl _) (walkRowEquiv l b p))

theorem rowEquiv_source (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (q : SourceRows τ) : rowEquiv τ l b p (Sum.inl (Sum.inl q)) = Sum.inl q := rfl

theorem rowEquiv_walk_same (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (q : Fin (l b+1)) : rowEquiv τ l b p (Sum.inl (Sum.inr ⟨b,q⟩)) =
      Sum.inr ⟨b,selectedWalkEquiv l b p (Sum.inl q)⟩ := by
  change Sum.inr (walkRowEquiv l b p (Sum.inl ⟨b,q⟩)) = _
  exact congrArg Sum.inr (rowSigmaSplice_same (fun c => Fin (l c+1))
    (fun c => Fin (growLength l b c+1)) b (Fin 2) (selectedWalkEquiv l b p) (otherWalkEquiv l b) q)

theorem rowEquiv_walk_other (τ : B → FramedShape) (l : B → ℕ) (b c : B) (hc : c ≠ b)
    (p : Fin (l b+1)) (q : Fin (l c+1)) : rowEquiv τ l b p (Sum.inl (Sum.inr ⟨c,q⟩)) =
      Sum.inr ⟨c,otherWalkEquiv l b ⟨c,hc⟩ q⟩ := by
  change Sum.inr (walkRowEquiv l b p (Sum.inl ⟨c,q⟩)) = _
  exact congrArg Sum.inr (rowSigmaSplice_other (fun c => Fin (l c+1))
    (fun c => Fin (growLength l b c+1)) b c hc (Fin 2) (selectedWalkEquiv l b p) (otherWalkEquiv l b) q)

theorem rowEquiv_new (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) (j : Fin 2) :
    rowEquiv τ l b p (Sum.inr j) = Sum.inr ⟨b,selectedWalkEquiv l b p (Sum.inr j)⟩ := by
  change Sum.inr (walkRowEquiv l b p (Sum.inr j)) = _
  exact congrArg Sum.inr (rowSigmaSplice_new (fun c => Fin (l c+1))
    (fun c => Fin (growLength l b c+1)) b (Fin 2) (selectedWalkEquiv l b p) (otherWalkEquiv l b) j)

noncomputable def rowCollapse (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (x : PhysicalRow τ (growLength l b)) : PhysicalRow τ l ⊕ Unit :=
  match (rowEquiv τ l b p).symm x with
  | Sum.inl r => Sum.inl r
  | Sum.inr j => if j=0 then Sum.inr () else Sum.inl (Sum.inr ⟨b,p⟩)

theorem rowCollapse_old (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (x : PhysicalRow τ l) : rowCollapse τ l b p (rowEquiv τ l b p (Sum.inl x)) = Sum.inl x := by
  simp only [rowCollapse,Equiv.symm_apply_apply]

theorem rowCollapse_new (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) (j : Fin 2) :
    rowCollapse τ l b p (rowEquiv τ l b p (Sum.inr j)) =
      if j=0 then Sum.inr () else Sum.inl (Sum.inr ⟨b,p⟩) := by
  simp only [rowCollapse,Equiv.symm_apply_apply]

noncomputable def rowSection (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    PhysicalRow τ l ⊕ Unit → PhysicalRow τ (growLength l b)
  | Sum.inl r => rowEquiv τ l b p (Sum.inl r)
  | Sum.inr _ => rowEquiv τ l b p (Sum.inr 0)

theorem rowCollapse_section (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (x : PhysicalRow τ l ⊕ Unit) : rowCollapse τ l b p (rowSection τ l b p x) = x := by
  cases x with
  | inl x => exact rowCollapse_old τ l b p x
  | inr u => cases u;simp [rowSection,rowCollapse_new]

/-- Only the retained boundary row and the second new physical position
must be joined to make every collapse fiber connected. -/
theorem rowCollapse_kernel_le (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (r : Setoid (PhysicalRow τ (growLength l b)))
    (hjoin : r.r (rowEquiv τ l b p (Sum.inl (Sum.inr ⟨b,p⟩))) (rowEquiv τ l b p (Sum.inr 1))) :
    Setoid.ker (rowCollapse τ l b p) ≤ r := by
  intro x y h
  obtain ⟨u,rfl⟩ := (rowEquiv τ l b p).surjective x
  obtain ⟨v,rfl⟩ := (rowEquiv τ l b p).surjective y
  change rowCollapse τ l b p (rowEquiv τ l b p u) = rowCollapse τ l b p (rowEquiv τ l b p v) at h
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      rw [rowCollapse_old,rowCollapse_old] at h
      have he:=Sum.inl.inj h
      subst v
      exact r.refl _
    | inr v =>
      fin_cases v
      · rw [rowCollapse_old,rowCollapse_new] at h;cases h
      · rw [rowCollapse_old,rowCollapse_new] at h
        simp only [] at h
        have he:=Sum.inl.inj h
        subst u
        exact hjoin
  | inr u =>
    cases v with
    | inl v =>
      fin_cases u
      · rw [rowCollapse_new,rowCollapse_old] at h;cases h
      · rw [rowCollapse_new,rowCollapse_old] at h
        simp only [] at h
        have he:=Sum.inl.inj h
        subst v
        exact r.symm hjoin
    | inr v =>
      fin_cases u <;> fin_cases v
      · exact r.refl _
      · rw [rowCollapse_new,rowCollapse_new] at h;cases h
      · rw [rowCollapse_new,rowCollapse_new] at h;cases h
      · exact r.refl _

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_row_transport` -/

section

/-! # Actual row transport and the generated boundary join

The retained chronology commutes with physical-row collapse. The sole
nontrivial collapse fiber is joined by actual new Wick mates. Thus no
sample pushout or protected-core premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

theorem rowEquiv_walk_literal (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (q : Fin (l c+1)) :
    rowEquiv τ l b p (Sum.inl (Sum.inr ⟨c,q⟩)) = Sum.inr ⟨c,retainedPosition l b p c q⟩ := by
  by_cases hc : c=b
  · subst c
    rw [rowEquiv_walk_same]
    apply congrArg (fun r : Fin (growLength l b b+1) =>
      (Sum.inr (⟨b,r⟩ : WalkRows (growLength l b)) : PhysicalRow τ (growLength l b)))
    apply Fin.ext
    change (if q.val < p.val+1 then q.val else q.val+2) =
      (if b=b ∧ p.val < q.val then q.val+2 else q.val)
    simp only [true_and]
    split_ifs <;> omega
  · rw [rowEquiv_walk_other τ l b c hc]
    apply congrArg (fun r : Fin (growLength l b c+1) =>
      (Sum.inr (⟨c,r⟩ : WalkRows (growLength l b)) : PhysicalRow τ (growLength l b)))
    apply Fin.ext
    change q.val = (if c=b ∧ p.val < q.val then q.val+2 else q.val)
    simp only [hc,false_and,ite_false]

theorem rowEquiv_new_literal (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (j : Fin 2) :
    rowEquiv τ l b p (Sum.inr j) = Sum.inr ⟨b,bubblePosition l b p j.succ⟩ := by
  rw [rowEquiv_new]
  apply congrArg (fun r : Fin (growLength l b b+1) =>
    (Sum.inr (⟨b,r⟩ : WalkRows (growLength l b)) : PhysicalRow τ (growLength l b)))
  apply Fin.ext
  change p.val+1+j.val=p.val+(j.val+1)
  omega

theorem rowCollapse_source (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (x : SourceRows τ) :
    rowCollapse τ l b p (Sum.inl x) = Sum.inl (Sum.inl x) := by
  have h:=rowCollapse_old τ l b p (Sum.inl x)
  rw [rowEquiv_source] at h
  exact h

theorem rowCollapse_retained (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (q : Fin (l c+1)) :
    rowCollapse τ l b p (Sum.inr ⟨c,retainedPosition l b p c q⟩) = Sum.inl (Sum.inr ⟨c,q⟩) := by
  have h:=rowCollapse_old τ l b p (Sum.inr ⟨c,q⟩)
  rw [rowEquiv_walk_literal] at h
  exact h

theorem rowCollapse_boundary_zero (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) :
    rowCollapse τ l b p (Sum.inr ⟨b,bubblePosition l b p 0⟩) = Sum.inl (Sum.inr ⟨b,p⟩) := by
  have he : retainedPosition l b p b p = bubblePosition l b p 0 := by
    apply Fin.ext
    change (if b=b ∧ p.val < p.val then p.val+2 else p.val)=p.val+0
    simp
  rw [←he]
  exact rowCollapse_retained τ l b b p p

theorem rowCollapse_boundary_one (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) : rowCollapse τ l b p (Sum.inr ⟨b,bubblePosition l b p 1⟩) = Sum.inr () := by
  have h:=rowCollapse_new τ l b p (0 : Fin 2)
  rw [rowEquiv_new_literal] at h
  simpa using h

theorem rowCollapse_boundary_two (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) :
    rowCollapse τ l b p (Sum.inr ⟨b,bubblePosition l b p 2⟩) = Sum.inl (Sum.inr ⟨b,p⟩) := by
  have h:=rowCollapse_new τ l b p (1 : Fin 2)
  rw [rowEquiv_new_literal] at h
  simpa using h

theorem rowCollapse_walk_zero (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) :
    rowCollapse τ l b p (Sum.inr ⟨c,(0 : Fin (growLength l b c+1))⟩) =
      Sum.inl (Sum.inr ⟨c,(0 : Fin (l c+1))⟩) := by
  have h:=rowCollapse_retained τ l b c p (0 : Fin (l c+1))
  rw [retainedPosition_zero] at h
  exact h

theorem rowCollapse_walk_last (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) :
    rowCollapse τ l b p (Sum.inr ⟨c,Fin.last (growLength l b c)⟩) =
      Sum.inl (Sum.inr ⟨c,Fin.last (l c)⟩) := by
  by_cases hc : c=b
  · subst c
    by_cases hp : p.val=l b
    · have hl : Fin.last (growLength l b b)=bubblePosition l b p 2 := by
        apply Fin.ext
        change growLength l b b=p.val+2
        rw [growLength_same,hp]
      have he : p=Fin.last (l b) := Fin.ext hp
      rw [hl,rowCollapse_boundary_two,he]
    · have he : retainedPosition l b p b (Fin.last (l b))=Fin.last (growLength l b b) := by
        apply Fin.ext
        change (if b=b ∧ p.val < l b then l b+2 else l b)=growLength l b b
        rw [growLength_same]
        have h:=p.isLt
        simp only [true_and]
        split_ifs <;> omega
      rw [←he]
      exact rowCollapse_retained τ l b b p _
  · have he : retainedPosition l b p c (Fin.last (l c))=Fin.last (growLength l b c) := by
      apply Fin.ext
      change (if c=b ∧ p.val < l c then l c+2 else l c)=growLength l b c
      simp [hc]
    rw [←he]
    exact rowCollapse_retained τ l b c p _

theorem rowCollapse_retained_left (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (e : Fin (l c)) :
    rowCollapse τ l b p (Sum.inr ⟨c,(retainedEdge l b p c e).castSucc⟩) =
      Sum.inl (Sum.inr ⟨c,e.castSucc⟩) := by
  by_cases hc : c=b
  · subst c
    by_cases he : e.val=p.val
    · have h2 : (retainedEdge l b p b e).castSucc=bubblePosition l b p 2 := by
        apply Fin.ext
        change (if b=b ∧ p.val ≤ e.val then e.val+2 else e.val)=p.val+2
        simp [he]
      have he' : e.castSucc=p := Fin.ext he
      rw [h2,rowCollapse_boundary_two,he']
    · have ht : (retainedEdge l b p b e).castSucc=retainedPosition l b p b e.castSucc := by
        apply Fin.ext
        change (if b=b ∧ p.val ≤ e.val then e.val+2 else e.val)=
          (if b=b ∧ p.val < e.val then e.val+2 else e.val)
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
      Sum.inl (Sum.inr ⟨c,e.succ⟩) := by
  rw [←retainedPosition_succ]
  exact rowCollapse_retained τ l b c p _

theorem upperEdge_castSucc_position (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin 2) :
    (upperEdge l b p e).castSucc = bubblePosition l b p e.castSucc := by apply Fin.ext;rfl

theorem upperEdge_succ_position (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin 2) :
    (upperEdge l b p e).succ = bubblePosition l b p e.succ := by apply Fin.ext;change p.val+e.val+1=p.val+(e.val+1);omega

theorem rowCollapse_new_outgoing (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (e u : Fin 2) :
    rowCollapse τ l b p (factorRow τ (growLength l b) (slotEquiv τ k l b p
      (Sum.inr (gramOutgoingSlot e u))).1) =
      if e=0 then Sum.inl (Sum.inr ⟨b,p⟩) else Sum.inr () := by
  rw [slotEquiv_new_outgoing,freeOutgoingSlot_row,upperEdge_castSucc_position]
  fin_cases e
  · simpa using rowCollapse_boundary_zero τ l b p
  · simpa using rowCollapse_boundary_one τ l b p

theorem rowCollapse_new_incoming (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (e u : Fin 2) :
    rowCollapse τ l b p (factorRow τ (growLength l b) (slotEquiv τ k l b p
      (Sum.inr (gramIncomingSlot e u))).1) =
      if e=0 then Sum.inr () else Sum.inl (Sum.inr ⟨b,p⟩) := by
  rw [slotEquiv_new_incoming,gramEdgeRightSlot_row,upperEdge_succ_position]
  fin_cases e
  · simpa using rowCollapse_boundary_one τ l b p
  · simpa using rowCollapse_boundary_two τ l b p

theorem raw_boundary_join (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)).r
      (rowEquiv τ l b p (Sum.inl (Sum.inr ⟨b,p⟩))) (rowEquiv τ l b p (Sum.inr 1)) := by
  have hg:=generatedRowSetoid_mate τ k (growLength l b) (rawInsert τ k l b p π P)
    (slotEquiv τ k l b p (Sum.inr (gramIncomingSlot (1 : Fin 2) 0)))
  rw [rawInsert_new,localRaw_other,slotEquiv_new_outgoing,slotEquiv_new_incoming,
    freeOutgoingSlot_row,gramEdgeRightSlot_row,upperEdge_castSucc_position,upperEdge_succ_position] at hg
  rw [rowEquiv_walk_literal,rowEquiv_new_literal]
  have he : retainedPosition l b p b p=bubblePosition l b p 0 := by
    apply Fin.ext
    change (if b=b ∧ p.val < p.val then p.val+2 else p.val)=p.val+0
    simp
  rw [he]
  exact hg

theorem rowCollapse_kernel_le_inserted (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    Setoid.ker (rowCollapse τ l b p) ≤ generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P) :=
  rowCollapse_kernel_le τ l b p _ (raw_boundary_join τ k l b p π P)

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
