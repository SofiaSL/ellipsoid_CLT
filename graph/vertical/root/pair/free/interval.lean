import graph.vertical.root.pair.free.interval_chronology
import graph.vertical.root.pair.free.bubble
import graph.offdiag.gram.fresh.sample_restriction
import graph.offdiag.gram.opened

/-!
# Interval

This module collects the following parts, each in its own section:

- `interval_circles`: Literal physical-circle split of an inserted free bubble
- `interval_circle_transport`: Circle transport of every original factor under free-bubble insertion
- `interval_raw`: Exact raw pairing graft of an arbitrary closed Gram interval
- `interval_circle_kernel`: Exact generated-circle quotient of the actual arbitrary-length primitive
- `interval_opened_rows`: The literal opened sample kernel of an inserted leading interval
- `interval_raw_restriction`: Literal restriction and rebuild at a mate-closed Gram interval
-/

/-! ## `interval_circles` -/

section

/-! # Literal physical-circle split of an inserted free bubble

All stationary source/outer circles stay literal. The new physical
Gram circles are separate occurrences before taking the generated mate
quotient. Numerical labels are not identified with physical occurrences.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {t : ℕ}
namespace FreeInterval

def localCirclesEquiv (τ : B → FramedShape) (l : B → ℕ) :
    (Σ b, FreeBubble.LocalCircle (τ b) (l b)) ≃ PhysicalCircle τ l where
  toFun x := match x with
    | ⟨b,Sum.inl (Sum.inl c)⟩ => Sum.inl ⟨b,c⟩
    | ⟨b,Sum.inl (Sum.inr u)⟩ => Sum.inr (Sum.inl (b,u))
    | ⟨b,Sum.inr (e,u)⟩ => Sum.inr (Sum.inr ⟨b,e,u⟩)
  invFun x := match x with
    | Sum.inl ⟨b,c⟩ => ⟨b,Sum.inl (Sum.inl c)⟩
    | Sum.inr (Sum.inl (b,u)) => ⟨b,Sum.inl (Sum.inr u)⟩
    | Sum.inr (Sum.inr ⟨b,e,u⟩) => ⟨b,Sum.inr (e,u)⟩
  left_inv x := by rcases x with ⟨b,(c | u) | ⟨e,u⟩⟩ <;> rfl
  right_inv x := by rcases x with ⟨b,c⟩ | (⟨b,u⟩ | ⟨b,e,u⟩) <;> rfl

noncomputable def localCircleEquiv (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) :
    FreeBubble.LocalCircle τ n ⊕ GramCoordinateOccurrence t ≃ FreeBubble.LocalCircle τ (n+t) :=
  (Equiv.sumAssoc (Fin (τ.interior+4) ⊕ Fin 2) (Fin n × Fin 2) (Fin t × Fin 2)).trans
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumProdDistrib (Fin n) (Fin t) (Fin 2)).symm.trans
      (Equiv.prodCongr (edgeEquiv (t:=t) p) (Equiv.refl _))))

theorem localCircleEquiv_source (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (c : Fin (τ.interior+4)) :
    localCircleEquiv (t:=t) τ p (Sum.inl (Sum.inl (Sum.inl c))) = Sum.inl (Sum.inl c) := rfl

theorem localCircleEquiv_outer (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (u : Fin 2) :
    localCircleEquiv (t:=t) τ p (Sum.inl (Sum.inl (Sum.inr u))) = Sum.inl (Sum.inr u) := rfl

theorem localCircleEquiv_old (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (e : Fin n) (u : Fin 2) :
    localCircleEquiv (t:=t) τ p (Sum.inl (Sum.inr (e,u))) = Sum.inr (oldEdge (t:=t) p e,u) := rfl

theorem localCircleEquiv_new (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (e : Fin t) (u : Fin 2) :
    localCircleEquiv (t:=t) τ p (Sum.inr (e,u)) = Sum.inr (newEdge (t:=t) p e,u) := rfl

private noncomputable def circleSigmaSelected (α : B → Type*) (b : B) :
    (Σ c, α c) ≃ α b ⊕ (Σ c : {c : B // c ≠ b}, α c.val) where
  toFun x := if h : x.1=b then Sum.inl (h ▸ x.2) else Sum.inr ⟨⟨x.1,h⟩,x.2⟩
  invFun x := match x with | Sum.inl y => ⟨b,y⟩ | Sum.inr y => ⟨y.1.val,y.2⟩
  left_inv x := by rcases x with ⟨c,x⟩;by_cases h:c=b;subst c;simp; simp [h]
  right_inv x := by
    cases x with
    | inl x => simp
    | inr x => rcases x with ⟨⟨c,hc⟩,x⟩;simp [hc]

private theorem circleSigmaSelected_same (α : B → Type*) (b : B) (x : α b) :
    circleSigmaSelected α b ⟨b,x⟩ = Sum.inl x := by simp [circleSigmaSelected]

private theorem circleSigmaSelected_other (α : B → Type*) (b c : B) (hc : c ≠ b) (x : α c) :
    circleSigmaSelected α b ⟨c,x⟩ = Sum.inr ⟨⟨c,hc⟩,x⟩ := by simp [circleSigmaSelected,hc]

private def circleSumMoveRight (α β ν : Type*) : (α ⊕ β) ⊕ ν ≃ (α ⊕ ν) ⊕ β where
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

private noncomputable def circleSigmaSplice (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) :
    (Σ c, α c) ⊕ ν ≃ Σ c, β c :=
  (Equiv.sumCongr (circleSigmaSelected α b) (Equiv.refl _)).trans
    ((circleSumMoveRight _ _ _).trans
      ((Equiv.sumCongr e (Equiv.sigmaCongrRight f)).trans (circleSigmaSelected β b).symm))

private theorem circleSigmaSplice_same (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : α b) :
    circleSigmaSplice α β b ν e f (Sum.inl ⟨b,x⟩) = ⟨b,e (Sum.inl x)⟩ := by
  simp only [circleSigmaSplice,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,circleSigmaSelected_same]
  rfl

private theorem circleSigmaSplice_other (α β : B → Type*) (b c : B) (hc : c ≠ b) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : α c) :
    circleSigmaSplice α β b ν e f (Sum.inl ⟨c,x⟩) = ⟨c,f ⟨c,hc⟩ x⟩ := by
  simp only [circleSigmaSplice,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,circleSigmaSelected_other α b c hc]
  rfl

private theorem circleSigmaSplice_new (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : ν) :
    circleSigmaSplice α β b ν e f (Sum.inr x) = ⟨b,e (Sum.inr x)⟩ := rfl


private noncomputable def selectedCircleEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) :
    FreeBubble.LocalCircle (τ b) (l b) ⊕ GramCoordinateOccurrence t ≃ FreeBubble.LocalCircle (τ b) (growLength l b t b) :=
  (localCircleEquiv (t:=t) (τ b) p).trans (Equiv.cast (by rw [growLength_same]))

private noncomputable def otherCircleEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (c : {c : B // c ≠ b}) : FreeBubble.LocalCircle (τ c.val) (l c.val) ≃
      FreeBubble.LocalCircle (τ c.val) (growLength l b t c.val) :=
  Equiv.cast (by rw [growLength_other l b c.val c.property])

noncomputable def circleEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    PhysicalCircle τ l ⊕ GramCoordinateOccurrence t ≃ PhysicalCircle τ (growLength l b t) :=
  (Equiv.sumCongr (localCirclesEquiv τ l).symm (Equiv.refl _)).trans
    ((circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c))
      (fun c => FreeBubble.LocalCircle (τ c) (growLength l b t c)) b (GramCoordinateOccurrence t)
      (selectedCircleEquiv (t:=t) τ l b p) (otherCircleEquiv (t:=t) τ l b)).trans
        (localCirclesEquiv τ (growLength l b t)))

theorem circleEquiv_same_local (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (x : FreeBubble.LocalCircle (τ b) (l b)) :
    circleEquiv (t:=t) τ l b p (Sum.inl (localCirclesEquiv τ l ⟨b,x⟩)) =
      localCirclesEquiv τ (growLength l b t) ⟨b,
        cast (congrArg (FreeBubble.LocalCircle (τ b)) (growLength_same (t:=t) l b).symm)
          (localCircleEquiv (t:=t) (τ b) p (Sum.inl x))⟩ := by
  simp only [circleEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.symm_apply_apply]
  rw [circleSigmaSplice_same]
  rfl

theorem circleEquiv_other_local (τ : B → FramedShape) (l : B → ℕ) (b c : B) (hc : c ≠ b)
    (p : Fin (l b+1)) (x : FreeBubble.LocalCircle (τ c) (l c)) :
    circleEquiv (t:=t) τ l b p (Sum.inl (localCirclesEquiv τ l ⟨c,x⟩)) =
      localCirclesEquiv τ (growLength l b t) ⟨c,
        cast (congrArg (FreeBubble.LocalCircle (τ c)) (growLength_other (t:=t) l b c hc).symm) x⟩ := by
  simp only [circleEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.symm_apply_apply]
  rw [circleSigmaSplice_other _ _ b c hc]
  rfl

private theorem circleCast_source (τ : FramedShape) {n r : ℕ} (h : n=r) (c : Fin (τ.interior+4)) :
    cast (congrArg (FreeBubble.LocalCircle τ) h) (Sum.inl (Sum.inl c)) = Sum.inl (Sum.inl c) := by cases h;rfl

private theorem circleCast_outer (τ : FramedShape) {n r : ℕ} (h : n=r) (u : Fin 2) :
    cast (congrArg (FreeBubble.LocalCircle τ) h) (Sum.inl (Sum.inr u)) = Sum.inl (Sum.inr u) := by cases h;rfl

private theorem circleCast_gram (τ : FramedShape) {n r : ℕ} (h : n=r) (e : Fin n) (u : Fin 2) :
    cast (congrArg (FreeBubble.LocalCircle τ) h) (Sum.inr (e,u)) = Sum.inr (Fin.cast h e,u) := by cases h;rfl

theorem circleEquiv_source (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (u : Fin ((τ c).interior+4)) :
    circleEquiv (t:=t) τ l b p (Sum.inl (Sum.inl ⟨c,u⟩)) = Sum.inl ⟨c,u⟩ := by
  by_cases hc : c=b
  · subst c
    change localCirclesEquiv τ (growLength l b t)
      (circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c)) (fun c => FreeBubble.LocalCircle (τ c) (growLength l b t c)) b (GramCoordinateOccurrence t) (selectedCircleEquiv (t:=t) τ l b p) (otherCircleEquiv (t:=t) τ l b) (Sum.inl ⟨b,Sum.inl (Sum.inl u)⟩)) = _
    rw [circleSigmaSplice_same]
    change localCirclesEquiv τ (growLength l b t) ⟨b,cast _
      (localCircleEquiv (t:=t) (τ b) p (Sum.inl (Sum.inl (Sum.inl u))))⟩ = _
    rw [localCircleEquiv_source,circleCast_source (τ b) (growLength_same (t:=t) l b).symm]
    rfl
  · change localCirclesEquiv τ (growLength l b t)
      (circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c)) (fun c => FreeBubble.LocalCircle (τ c) (growLength l b t c)) b (GramCoordinateOccurrence t) (selectedCircleEquiv (t:=t) τ l b p) (otherCircleEquiv (t:=t) τ l b) (Sum.inl ⟨c,Sum.inl (Sum.inl u)⟩)) = _
    rw [circleSigmaSplice_other _ _ b c hc]
    change localCirclesEquiv τ (growLength l b t) ⟨c,cast _ (Sum.inl (Sum.inl u))⟩ = _
    rw [circleCast_source (τ c) (growLength_other (t:=t) l b c hc).symm]
    rfl

theorem circleEquiv_outer (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (u : Fin 2) :
    circleEquiv (t:=t) τ l b p (Sum.inl (Sum.inr (Sum.inl (c,u)))) = Sum.inr (Sum.inl (c,u)) := by
  by_cases hc : c=b
  · subst c
    change localCirclesEquiv τ (growLength l b t)
      (circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c)) (fun c => FreeBubble.LocalCircle (τ c) (growLength l b t c)) b (GramCoordinateOccurrence t) (selectedCircleEquiv (t:=t) τ l b p) (otherCircleEquiv (t:=t) τ l b) (Sum.inl ⟨b,Sum.inl (Sum.inr u)⟩)) = _
    rw [circleSigmaSplice_same]
    change localCirclesEquiv τ (growLength l b t) ⟨b,cast _
      (localCircleEquiv (t:=t) (τ b) p (Sum.inl (Sum.inl (Sum.inr u))))⟩ = _
    rw [localCircleEquiv_outer,circleCast_outer (τ b) (growLength_same (t:=t) l b).symm]
    rfl
  · change localCirclesEquiv τ (growLength l b t)
      (circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c)) (fun c => FreeBubble.LocalCircle (τ c) (growLength l b t c)) b (GramCoordinateOccurrence t) (selectedCircleEquiv (t:=t) τ l b p) (otherCircleEquiv (t:=t) τ l b) (Sum.inl ⟨c,Sum.inl (Sum.inr u)⟩)) = _
    rw [circleSigmaSplice_other _ _ b c hc]
    change localCirclesEquiv τ (growLength l b t) ⟨c,cast _ (Sum.inl (Sum.inr u))⟩ = _
    rw [circleCast_outer (τ c) (growLength_other (t:=t) l b c hc).symm]
    rfl

theorem circleEquiv_new (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (e : Fin t) (u : Fin 2) :
    circleEquiv (t:=t) τ l b p (Sum.inr (e,u)) = Sum.inr (Sum.inr ⟨b,upperEdge l b p e,u⟩) := by
  change localCirclesEquiv τ (growLength l b t)
    (circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c)) (fun c => FreeBubble.LocalCircle (τ c) (growLength l b t c)) b (GramCoordinateOccurrence t) (selectedCircleEquiv (t:=t) τ l b p) (otherCircleEquiv (t:=t) τ l b) (Sum.inr (e,u))) = _
  rw [circleSigmaSplice_new]
  change localCirclesEquiv τ (growLength l b t) ⟨b,cast _
    (localCircleEquiv (t:=t) (τ b) p (Sum.inr (e,u)))⟩ = _
  rw [localCircleEquiv_new,circleCast_gram]
  rfl

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_circle_transport` -/

section

/-! # Circle transport of every original factor under free-bubble insertion

The literal physical-circle chart commutes with each original slot map.
This includes all source circles and actual outer trace circles; no
numerical label or generated-kernel compatibility is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {t : ℕ}
namespace FreeInterval

def localFactorCircle (τ : FramedShape) (n : ℕ) : Factor τ n → FreeBubble.LocalCircle τ n
  | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x.2.succ.succ)
  | Sum.inl (Sum.inr u) => if hu : u.val < 2 then Sum.inl (Sum.inr ⟨u.val,hu⟩)
      else Sum.inl (Sum.inl ⟨u.val-2,by have h:=u.isLt;omega⟩)
  | Sum.inr x => Sum.inr (x.1,⟨x.2.val%2,Nat.mod_lt _ (by omega)⟩)

theorem localCirclesEquiv_factor (τ : B → FramedShape) (l : B → ℕ) (f : ProductFactor τ l) :
    localCirclesEquiv τ l ⟨f.1,localFactorCircle (τ f.1) (l f.1) f.2⟩ = factorCircle τ l f := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f =>
    cases f with
    | inl x => rfl
    | inr u => fin_cases u <;> rfl
  | inr x => rcases x with ⟨e,u⟩;fin_cases u <;> rfl

private theorem localFactorCircle_cast (τ : FramedShape) {n r : ℕ} (h : n=r) (f : Factor τ n) :
    localFactorCircle τ r (cast (congrArg (Factor τ) h) f) =
      cast (congrArg (FreeBubble.LocalCircle τ) h) (localFactorCircle τ n f) := by cases h;rfl

private theorem localFactorCircle_insert_old (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (f : Factor τ n) :
    localFactorCircle τ (n+t) (localFactorEquiv (t:=t) τ p (Sum.inl f)) =
      localCircleEquiv (t:=t) τ p (Sum.inl (localFactorCircle τ n f)) := by
  cases f with
  | inl f =>
    cases f with
    | inl x => rfl
    | inr u => fin_cases u <;> rfl
  | inr x => rcases x with ⟨e,u⟩;fin_cases u <;> rfl

theorem factorCircle_old (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (f : ProductFactor τ l) :
    factorCircle τ (growLength l b t) (factorEquiv (t:=t) τ l b p (Sum.inl f)) =
      circleEquiv (t:=t) τ l b p (Sum.inl (factorCircle τ l f)) := by
  rcases f with ⟨c,f⟩
  by_cases hc : c=b
  · subst c
    rw [factorEquiv_same]
    change factorCircle τ (growLength l b t) ⟨b,
      cast (congrArg (Factor (τ b)) (growLength_same (t:=t) l b).symm)
        (localFactorEquiv (t:=t) (τ b) p (Sum.inl f))⟩ = _
    rw [←localCirclesEquiv_factor τ (growLength l b t)
      ⟨b,cast (congrArg (Factor (τ b)) (growLength_same (t:=t) l b).symm)
        (localFactorEquiv (t:=t) (τ b) p (Sum.inl f))⟩]
    rw [←localCirclesEquiv_factor τ l ⟨b,f⟩,circleEquiv_same_local]
    apply congrArg (fun x : FreeBubble.LocalCircle (τ b) (growLength l b t b) =>
      localCirclesEquiv τ (growLength l b t) ⟨b,x⟩)
    exact (localFactorCircle_cast (τ b) (growLength_same (t:=t) l b).symm _).trans
      (congrArg (cast (congrArg (FreeBubble.LocalCircle (τ b)) (growLength_same (t:=t) l b).symm))
        (localFactorCircle_insert_old (t:=t) (τ b) p f))
  · rw [factorEquiv_other τ l b c hc]
    change factorCircle τ (growLength l b t) ⟨c,
      cast (congrArg (Factor (τ c)) (growLength_other (t:=t) l b c hc).symm) f⟩ = _
    rw [←localCirclesEquiv_factor τ (growLength l b t)
      ⟨c,cast (congrArg (Factor (τ c)) (growLength_other (t:=t) l b c hc).symm) f⟩]
    rw [←localCirclesEquiv_factor τ l ⟨c,f⟩,circleEquiv_other_local τ l b c hc]
    exact congrArg (fun x : FreeBubble.LocalCircle (τ c) (growLength l b t c) =>
      localCirclesEquiv τ (growLength l b t) ⟨c,x⟩)
        (localFactorCircle_cast (τ c) (growLength_other (t:=t) l b c hc).symm f)

theorem factorCircle_new (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (f : GramTraceFactor t) :
    factorCircle τ (growLength l b t) (factorEquiv (t:=t) τ l b p (Sum.inr f)) =
      circleEquiv (t:=t) τ l b p (Sum.inr (gramFactorCoordinate f)) := by
  rcases f with ⟨e,u⟩
  rw [factorEquiv_new_literal]
  fin_cases u <;> rw [circleEquiv_new] <;> norm_num [factorCircle,gramFactorCoordinate]

theorem slotCircle_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GlobalSlots (productDegree τ k l)) :
    factorCircle τ (growLength l b t) (slotEquiv (t:=t) τ k l b p (Sum.inl z)).1 =
      circleEquiv (t:=t) τ l b p (Sum.inl (factorCircle τ l z.1)) := by
  rw [slotEquiv_old_factor,factorCircle_old]

theorem slotCircle_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot t) :
    factorCircle τ (growLength l b t) (slotEquiv (t:=t) τ k l b p (Sum.inr z)).1 =
      circleEquiv (t:=t) τ l b p (Sum.inr (gramFactorCoordinate z.1)) := by
  rw [slotEquiv_new_factor,factorCircle_new]

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_raw` -/

section

/-! # Exact raw pairing graft of an arbitrary closed Gram interval

The independent local original matching and complete shorter mixed word
produce a proper original raw matching. Restriction recovers both input
matchings jointly, without a supplied reconstruction or kernel premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {t : ℕ}
namespace FreeInterval

noncomputable def insertedPerm (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l) :
    Equiv.Perm (GlobalSlots (productDegree τ k (growLength l b t))) :=
  (slotEquiv (t:=t) τ k l b p).symm.trans
    ((Equiv.sumCongr P.val Q.val).trans (slotEquiv (t:=t) τ k l b p))

theorem insertedPerm_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    insertedPerm (t:=t) τ k l b p Q P (slotEquiv (t:=t) τ k l b p (Sum.inl z)) =
      slotEquiv (t:=t) τ k l b p (Sum.inl (P.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

theorem insertedPerm_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l)
    (z : GramWickSlot t) :
    insertedPerm (t:=t) τ k l b p Q P (slotEquiv (t:=t) τ k l b p (Sum.inr z)) =
      slotEquiv (t:=t) τ k l b p (Sum.inr (Q.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

/-- The full raw constructor retains the actual original factor colors. -/
noncomputable def rawInsert (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l) :
    RawPairing τ k (growLength l b t) := by
  refine ⟨insertedPerm (t:=t) τ k l b p Q P,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩:=(slotEquiv (t:=t) τ k l b p).surjective z
    cases x with
    | inl z => rw [insertedPerm_old,insertedPerm_old,P.property.1]
    | inr z => rw [insertedPerm_new,insertedPerm_new,Q.property.1]
  · intro z h
    obtain ⟨x,rfl⟩:=(slotEquiv (t:=t) τ k l b p).surjective z
    cases x with
    | inl z =>
      rw [insertedPerm_old] at h
      have he := (slotEquiv_old_factor (t:=t) τ k l b p (P.val z)).symm.trans
        (h.trans (slotEquiv_old_factor (t:=t) τ k l b p z))
      exact P.property.2 z (Sum.inl.inj ((factorEquiv (t:=t) τ l b p).injective he))
    | inr z =>
      rw [insertedPerm_new] at h
      have he := (slotEquiv_new_factor (t:=t) τ k l b p (Q.val z)).symm.trans
        (h.trans (slotEquiv_new_factor (t:=t) τ k l b p z))
      exact Q.property.2 z (Sum.inr.inj ((factorEquiv (t:=t) τ l b p).injective he))

theorem rawInsert_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    (rawInsert (t:=t) τ k l b p Q P).val (slotEquiv (t:=t) τ k l b p (Sum.inl z)) =
      slotEquiv (t:=t) τ k l b p (Sum.inl (P.val z)) := insertedPerm_old (t:=t) τ k l b p Q P z

theorem rawInsert_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l)
    (z : GramWickSlot t) :
    (rawInsert (t:=t) τ k l b p Q P).val (slotEquiv (t:=t) τ k l b p (Sum.inr z)) =
      slotEquiv (t:=t) τ k l b p (Sum.inr (Q.val z)) := insertedPerm_new (t:=t) τ k l b p Q P z

theorem rawInsert_joint_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) :
    Function.Injective (fun x : GramRawPairing t × RawPairing τ k l => rawInsert (t:=t) τ k l b p x.1 x.2) := by
  intro x y h
  have hp : x.2=y.2 := by
    apply Wick.Pairing.ext
    intro z
    have hm:=congrArg (fun R : RawPairing τ k (growLength l b t) =>
      R.val (slotEquiv (t:=t) τ k l b p (Sum.inl z))) h
    rw [rawInsert_old,rawInsert_old] at hm
    exact Sum.inl.inj ((slotEquiv (t:=t) τ k l b p).injective hm)
  have hq : x.1=y.1 := by
    apply Wick.Pairing.ext
    intro z
    have hm:=congrArg (fun R : RawPairing τ k (growLength l b t) =>
      R.val (slotEquiv (t:=t) τ k l b p (Sum.inr z))) h
    rw [rawInsert_new,rawInsert_new] at hm
    exact Sum.inr.inj ((slotEquiv (t:=t) τ k l b p).injective hm)
  exact Prod.ext hq hp

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_circle_kernel` -/

section

/-! # Exact generated-circle quotient of the actual arbitrary-length primitive

The original outer trace joins remain in the retained piece. No mate or
trace generator crosses to the new arbitrary-length coordinate classes. This
proves a genuine disjoint quotient split and exactly the local generated classes.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {t : ℕ}
namespace FreeInterval

section Kernel
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l)

noncomputable def circleLabel (c : PhysicalCircle τ (growLength l b t)) :
    Quotient (generatedCircleSetoid τ k l next P) ⊕ Quotient (gramCoordinateSetoid Q) :=
  match (circleEquiv (t:=t) τ l b p).symm c with
  | Sum.inl c => Sum.inl (Quotient.mk _ c)
  | Sum.inr c => Sum.inr (Quotient.mk _ c)

theorem circleLabel_old (c : PhysicalCircle τ l) :
    circleLabel (t:=t) τ k l next b p Q P (circleEquiv (t:=t) τ l b p (Sum.inl c)) = Sum.inl (Quotient.mk _ c) := by
  simp only [circleLabel,Equiv.symm_apply_apply]

theorem circleLabel_new (c : GramCoordinateOccurrence t) :
    circleLabel (t:=t) τ k l next b p Q P (circleEquiv (t:=t) τ l b p (Sum.inr c)) = Sum.inr (Quotient.mk _ c) := by
  simp only [circleLabel,Equiv.symm_apply_apply]

theorem circleSetoid_le_label :
    generatedCircleSetoid τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P) ≤
      Setoid.ker (circleLabel (t:=t) τ k l next b p Q P) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    obtain ⟨x,rfl⟩ := (slotEquiv (t:=t) τ k l b p).surjective z
    cases x with
    | inl z =>
      change circleLabel (t:=t) τ k l next b p Q P
        (factorCircle τ (growLength l b t) ((rawInsert (t:=t) τ k l b p Q P).val (slotEquiv (t:=t) τ k l b p (Sum.inl z))).1) = _
      rw [rawInsert_old,slotCircle_old,slotCircle_old,circleLabel_old,circleLabel_old]
      exact congrArg Sum.inl (Quotient.sound (generatedCircleSetoid_mate τ k l next P z))
    | inr z =>
      change circleLabel (t:=t) τ k l next b p Q P
        (factorCircle τ (growLength l b t) ((rawInsert (t:=t) τ k l b p Q P).val (slotEquiv (t:=t) τ k l b p (Sum.inr z))).1) = _
      rw [rawInsert_new,slotCircle_new,slotCircle_new,circleLabel_new,circleLabel_new]
      exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate z)))
  | trace c =>
    have h0:=circleLabel_old (t:=t) τ k l next b p Q P (Sum.inr (Sum.inl (c,1)))
    have h1:=circleLabel_old (t:=t) τ k l next b p Q P (Sum.inr (Sum.inl (next c,0)))
    rw [circleEquiv_outer] at h0 h1
    change circleLabel (t:=t) τ k l next b p Q P (Sum.inr (Sum.inl (c,1))) =
      circleLabel (t:=t) τ k l next b p Q P (Sum.inr (Sum.inl (next c,0)))
    rw [h0,h1]
    exact congrArg Sum.inl (Quotient.sound (generatedCircleSetoid_trace τ k l next P c))

theorem circleSetoid_old_lift : generatedCircleSetoid τ k l next P ≤
    Setoid.comap (fun c => circleEquiv (t:=t) τ l b p (Sum.inl c))
      (generatedCircleSetoid τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have hg:=generatedCircleSetoid_mate τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P)
      (slotEquiv (t:=t) τ k l b p (Sum.inl z))
    rw [rawInsert_old,slotCircle_old,slotCircle_old] at hg
    exact hg
  | trace c =>
    change (generatedCircleSetoid τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P)).r
      (circleEquiv (t:=t) τ l b p (Sum.inl (Sum.inr (Sum.inl (c,1)))))
      (circleEquiv (t:=t) τ l b p (Sum.inl (Sum.inr (Sum.inl (next c,0)))))
    rw [circleEquiv_outer,circleEquiv_outer]
    exact generatedCircleSetoid_trace τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P) c

theorem circleSetoid_new_lift : gramCoordinateSetoid Q ≤
    Setoid.comap (fun c => circleEquiv (t:=t) τ l b p (Sum.inr c))
      (generatedCircleSetoid τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have hg:=generatedCircleSetoid_mate τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P)
      (slotEquiv (t:=t) τ k l b p (Sum.inr z))
    rw [rawInsert_new,slotCircle_new,slotCircle_new] at hg
    exact hg

theorem circleLabel_kernel_le : Setoid.ker (circleLabel (t:=t) τ k l next b p Q P) ≤
    generatedCircleSetoid τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P) := by
  intro c d h
  obtain ⟨x,rfl⟩ := (circleEquiv (t:=t) τ l b p).surjective c
  obtain ⟨y,rfl⟩ := (circleEquiv (t:=t) τ l b p).surjective d
  change circleLabel (t:=t) τ k l next b p Q P (circleEquiv (t:=t) τ l b p x) =
    circleLabel (t:=t) τ k l next b p Q P (circleEquiv (t:=t) τ l b p y) at h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [circleLabel_old,circleLabel_old] at h
      exact circleSetoid_old_lift (t:=t) τ k l next b p Q P (Quotient.exact (Sum.inl.inj h))
    | inr y => rw [circleLabel_old,circleLabel_new] at h;cases h
  | inr x =>
    cases y with
    | inl y => rw [circleLabel_new,circleLabel_old] at h;cases h
    | inr y =>
      rw [circleLabel_new,circleLabel_new] at h
      exact circleSetoid_new_lift (t:=t) τ k l next b p Q P (Quotient.exact (Sum.inr.inj h))

noncomputable def circleQuotientMap :
    Quotient (generatedCircleSetoid τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P)) →
      Quotient (generatedCircleSetoid τ k l next P) ⊕ Quotient (gramCoordinateSetoid Q) :=
  Quotient.lift (circleLabel (t:=t) τ k l next b p Q P) (fun _ _ h => circleSetoid_le_label (t:=t) τ k l next b p Q P h)

noncomputable def circleQuotientEquiv :
    Quotient (generatedCircleSetoid τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P)) ≃
      Quotient (generatedCircleSetoid τ k l next P) ⊕ Quotient (gramCoordinateSetoid Q) := by
  apply Equiv.ofBijective (circleQuotientMap (t:=t) τ k l next b p Q P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => intro h;exact Quotient.sound (circleLabel_kernel_le (t:=t) τ k l next b p Q P h)
  · intro x
    cases x with
    | inl x =>
      induction x using Quotient.inductionOn with
      | h c => exact ⟨Quotient.mk _ (circleEquiv (t:=t) τ l b p (Sum.inl c)),circleLabel_old τ k l next b p Q P c⟩
    | inr x =>
      induction x using Quotient.inductionOn with
      | h c => exact ⟨Quotient.mk _ (circleEquiv (t:=t) τ l b p (Sum.inr c)),circleLabel_new τ k l next b p Q P c⟩
end Kernel

theorem circleQuotient_card [Fintype B] (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l) :
    Nat.card (Quotient (generatedCircleSetoid τ k (growLength l b t) next (rawInsert (t:=t) τ k l b p Q P))) =
      Nat.card (Quotient (generatedCircleSetoid τ k l next P)) + Nat.card (Quotient (gramCoordinateSetoid Q)) := by
  rw [Nat.card_congr (circleQuotientEquiv (t:=t) τ k l next b p Q P),Nat.card_sum]

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_opened_rows` -/

section

/-! # The literal opened sample kernel of an inserted leading interval

Incoming and outgoing original factors retain their distinct linear
positions. The actual opened mate generators lift into the mixed word.
For a genuine zero-deficit local word, its proved opened root chain joins
the two interval boundaries; no root-connection premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {t : ℕ}
namespace FreeInterval

noncomputable def intervalRow (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (a : Fin (t+1)) : PhysicalRow τ (growLength l b t) :=
  Sum.inr ⟨b,intervalPosition (t:=t) l b p a⟩

theorem factorRow_new (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : GramTraceFactor t) :
    factorRow τ (growLength l b t) (factorEquiv (t:=t) τ l b p (Sum.inr f))=
      intervalRow τ l b p (gramFactorOpenedSample f) := by
  rcases f with ⟨e,u⟩
  rw [factorEquiv_new_literal]
  fin_cases u
  · apply congrArg Sum.inr
    apply congrArg (fun r : Fin (growLength l b t b+1) => (⟨b,r⟩ : WalkRows (growLength l b t)))
    apply Fin.ext
    rfl
  · apply congrArg Sum.inr
    apply congrArg (fun r : Fin (growLength l b t b+1) => (⟨b,r⟩ : WalkRows (growLength l b t)))
    apply Fin.ext
    rfl
  · apply congrArg Sum.inr
    apply congrArg (fun r : Fin (growLength l b t b+1) => (⟨b,r⟩ : WalkRows (growLength l b t)))
    apply Fin.ext
    change p.val+e.val+1=p.val+(e.val+1)
    omega
  · apply congrArg Sum.inr
    apply congrArg (fun r : Fin (growLength l b t b+1) => (⟨b,r⟩ : WalkRows (growLength l b t)))
    apply Fin.ext
    change p.val+e.val+1=p.val+(e.val+1)
    omega

theorem slotRow_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot t) :
    factorRow τ (growLength l b t) (slotEquiv (t:=t) τ k l b p (Sum.inr z)).1=
      intervalRow τ l b p (gramFactorOpenedSample z.1) := by
  rw [slotEquiv_new_factor,factorRow_new]

theorem openedSampleSetoid_lift (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (Q : GramRawPairing t) (P : RawPairing τ k l) :
    gramOpenedSampleSetoid Q ≤ Setoid.comap (intervalRow τ l b p)
      (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p Q P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have hg:=generatedRowSetoid_mate τ k (growLength l b t) (rawInsert τ k l b p Q P)
      (slotEquiv (t:=t) τ k l b p (Sum.inr z))
    rw [rawInsert_new,slotRow_new,slotRow_new] at hg
    exact hg

theorem leading_boundary_join (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
    (ht : 0< t) (hδ : gramDimensionDeficit g=0) (P : RawPairing τ k l) :
    (generatedRowSetoid τ k (growLength l b t) (rawInsert τ k l b p W.val P)).r
      (intervalRow τ l b p (0 : Fin (t+1))) (intervalRow τ l b p (Fin.last t)) :=
  openedSampleSetoid_lift τ k l b p W.val P
    (gramOpenedSample_root_connected_of_zero_deficit g W ht hδ)

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_raw_restriction` -/

section

/-! # Literal restriction and rebuild at a mate-closed Gram interval

Only closure of the original interval slots is tested. Involution gives
closure of the retained slots. Both restricted original matchings are
constructed, proper original factor colors are inherited, and their
literal interval graft rebuilds the full input matching.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {t : ℕ}
namespace FreeInterval
section Restrict
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
  (b : B) (p : Fin (l b+1)) (Q : RawPairing τ k (growLength l b t))

def IntervalMateClosed : Prop :=
  ∀z : GramWickSlot t,∃w : GramWickSlot t,
    slotEquiv (t:=t) τ k l b p (Sum.inr w)=Q.val (slotEquiv (t:=t) τ k l b p (Sum.inr z))

theorem interval_retained_mate_closed (h : IntervalMateClosed τ k l b p Q)
    (z : GlobalSlots (productDegree τ k l)) :
    ∃w : GlobalSlots (productDegree τ k l),
      slotEquiv (t:=t) τ k l b p (Sum.inl w)=Q.val (slotEquiv (t:=t) τ k l b p (Sum.inl z)) := by
  obtain ⟨w,hw⟩:=(slotEquiv (t:=t) τ k l b p).surjective
    (Q.val (slotEquiv (t:=t) τ k l b p (Sum.inl z)))
  cases w with
  | inl w =>exact ⟨w,hw⟩
  | inr w =>
    obtain ⟨v,hv⟩:=h w
    have he:=congrArg Q.val hw
    rw [Q.property.1] at he
    have hh:=hv.trans he
    have hc:=((slotEquiv (t:=t) τ k l b p).injective hh)
    cases hc

noncomputable def intervalRetainedMate (h : IntervalMateClosed τ k l b p Q)
    (z : GlobalSlots (productDegree τ k l)) : GlobalSlots (productDegree τ k l) :=
  Classical.choose (interval_retained_mate_closed τ k l b p Q h z)

noncomputable def intervalLocalMate (h : IntervalMateClosed τ k l b p Q) (z : GramWickSlot t) : GramWickSlot t :=
  Classical.choose (h z)

theorem intervalRetainedMate_spec (h : IntervalMateClosed τ k l b p Q)
    (z : GlobalSlots (productDegree τ k l)) :
    slotEquiv (t:=t) τ k l b p (Sum.inl (intervalRetainedMate τ k l b p Q h z))=
      Q.val (slotEquiv (t:=t) τ k l b p (Sum.inl z)) :=
  Classical.choose_spec (interval_retained_mate_closed τ k l b p Q h z)

theorem intervalLocalMate_spec (h : IntervalMateClosed τ k l b p Q) (z : GramWickSlot t) :
    slotEquiv (t:=t) τ k l b p (Sum.inr (intervalLocalMate τ k l b p Q h z))=
      Q.val (slotEquiv (t:=t) τ k l b p (Sum.inr z)) := Classical.choose_spec (h z)

theorem intervalRetainedMate_involutive (h : IntervalMateClosed τ k l b p Q) :
    Function.Involutive (intervalRetainedMate τ k l b p Q h) := by
  intro z
  apply Sum.inl.inj
  apply (slotEquiv (t:=t) τ k l b p).injective
  rw [intervalRetainedMate_spec,intervalRetainedMate_spec,Q.property.1]

theorem intervalLocalMate_involutive (h : IntervalMateClosed τ k l b p Q) :
    Function.Involutive (intervalLocalMate τ k l b p Q h) := by
  intro z
  apply Sum.inr.inj
  apply (slotEquiv (t:=t) τ k l b p).injective
  rw [intervalLocalMate_spec,intervalLocalMate_spec,Q.property.1]

noncomputable def intervalRetainedPerm (h : IntervalMateClosed τ k l b p Q) :
    Equiv.Perm (GlobalSlots (productDegree τ k l)) :=
  Equiv.ofBijective (intervalRetainedMate τ k l b p Q h) (intervalRetainedMate_involutive τ k l b p Q h).bijective

noncomputable def intervalLocalPerm (h : IntervalMateClosed τ k l b p Q) : Equiv.Perm (GramWickSlot t) :=
  Equiv.ofBijective (intervalLocalMate τ k l b p Q h) (intervalLocalMate_involutive τ k l b p Q h).bijective

noncomputable def intervalRetainedRaw (h : IntervalMateClosed τ k l b p Q) : RawPairing τ k l := by
  refine ⟨intervalRetainedPerm τ k l b p Q h,intervalRetainedMate_involutive τ k l b p Q h,?_⟩
  intro z hz
  apply Q.property.2 (slotEquiv (t:=t) τ k l b p (Sum.inl z))
  rw [←intervalRetainedMate_spec τ k l b p Q h z]
  dsimp only
  rw [slotEquiv_old_factor,slotEquiv_old_factor]
  exact congrArg (fun f=>factorEquiv (t:=t) τ l b p (Sum.inl f)) hz

noncomputable def intervalLocalRaw (h : IntervalMateClosed τ k l b p Q) : GramRawPairing t := by
  refine ⟨intervalLocalPerm τ k l b p Q h,intervalLocalMate_involutive τ k l b p Q h,?_⟩
  intro z hz
  apply Q.property.2 (slotEquiv (t:=t) τ k l b p (Sum.inr z))
  rw [←intervalLocalMate_spec τ k l b p Q h z]
  dsimp only
  rw [slotEquiv_new_factor,slotEquiv_new_factor]
  exact congrArg (fun f=>factorEquiv (t:=t) τ l b p (Sum.inr f)) hz

theorem intervalRaw_rebuild (h : IntervalMateClosed τ k l b p Q) :
    rawInsert τ k l b p (intervalLocalRaw τ k l b p Q h) (intervalRetainedRaw τ k l b p Q h)=Q := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨a,rfl⟩:=(slotEquiv (t:=t) τ k l b p).surjective z
  cases a with
  | inl z =>rw [rawInsert_old];exact intervalRetainedMate_spec τ k l b p Q h z
  | inr z =>rw [rawInsert_new];exact intervalLocalMate_spec τ k l b p Q h z

end Restrict
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
