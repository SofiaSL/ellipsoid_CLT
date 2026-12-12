import graph.vertical.root.pair.retained.gap_locality

/-! # Deleted-slot row paths and their genuine retained-word composition

These paths use only original mates whose slots were actually removed.
They separate local interval root joins from paths through the retained
source word. Composition uses literal original mate intertwining.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

noncomputable def retainedPositionMap {n r : ℕ} (E : Fin n ↪ Fin r) (a : Fin (n+1)) : Fin (r+1) :=
  if ha : a.val=0 then 0 else (E ⟨a.val-1,by have h:=a.isLt;omega⟩).succ

theorem retainedPositionMap_zero {n r : ℕ} (E : Fin n ↪ Fin r) : retainedPositionMap E 0=0 := by
  simp [retainedPositionMap]

theorem retainedPositionMap_succ {n r : ℕ} (E : Fin n ↪ Fin r) (e : Fin n) :
    retainedPositionMap E e.succ=(E e).succ := by
  have h : e.succ.val ≠ 0:=by simp
  rw [retainedPositionMap,dite_eq_right h]
  apply congrArg Fin.succ
  apply congrArg E
  apply Fin.ext
  simp

theorem retainedPositionMap_comp {n r s : ℕ} (E : Fin r ↪ Fin s) (F : Fin n ↪ Fin r)
    (a : Fin (n+1)) : retainedPositionMap E (retainedPositionMap F a)=retainedPositionMap (F.trans E) a := by
  refine Fin.cases ?_ (fun e => ?_) a
  · rw [retainedPositionMap_zero,retainedPositionMap_zero,retainedPositionMap_zero]
  · rw [retainedPositionMap_succ,retainedPositionMap_succ,retainedPositionMap_succ]
    rfl

noncomputable def retainedRowMap (τ : B → FramedShape) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) : PhysicalRow τ l → PhysicalRow τ r :=
  Sum.map id (fun x => ⟨x.1,retainedPositionMap (E x.1) x.2⟩)

omit [Fintype B] in
theorem retainedRowMap_comp (τ : B → FramedShape) {l r s : B → ℕ}
    (E : ∀ b,Fin (r b) ↪ Fin (s b)) (F : ∀ b,Fin (l b) ↪ Fin (r b)) (a : PhysicalRow τ l) :
    retainedRowMap τ E (retainedRowMap τ F a)=retainedRowMap τ (fun b => (F b).trans (E b)) a := by
  cases a with
  | inl a => rfl
  | inr a =>
    rcases a with ⟨b,a⟩
    change (Sum.inr (Sigma.mk b (retainedPositionMap (E b) (retainedPositionMap (F b) a))) : PhysicalRow τ s)=_
    rw [retainedPositionMap_comp]
    rfl

inductive DeletedRowStep (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (P : RawPairing τ k r) (E : ∀ b,Fin (l b) ↪ Fin (r b)) : PhysicalRow τ r → PhysicalRow τ r → Prop
  | mate (z : GlobalSlots (productDegree τ k r)) (hz : z ∉ Set.range (retainedSlotMap τ k E)) :
      DeletedRowStep τ k P E (factorRow τ r (P.val z).1) (factorRow τ r z.1)

def deletedRowSetoid (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (P : RawPairing τ k r) (E : ∀ b,Fin (l b) ↪ Fin (r b)) : Setoid (PhysicalRow τ r) :=
  Relation.EqvGen.setoid (DeletedRowStep τ k P E)

omit [Fintype B] in
theorem deletedRowSetoid_mate (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (P : RawPairing τ k r) (E : ∀ b,Fin (l b) ↪ Fin (r b))
    (z : GlobalSlots (productDegree τ k r)) (hz : z ∉ Set.range (retainedSlotMap τ k E)) :
    (deletedRowSetoid τ k P E).r (factorRow τ r (P.val z).1) (factorRow τ r z.1) :=
  Relation.EqvGen.rel _ _ (DeletedRowStep.mate z hz)

/-- A retained original factor's physical row is joined to its incoming
chronological representative using only deleted original mates. -/
def DeletedRowRetains (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (P : RawPairing τ k r) (E : ∀ b,Fin (l b) ↪ Fin (r b)) : Prop :=
  ∀ z : GlobalSlots (productDegree τ k l), (deletedRowSetoid τ k P E).r
    (factorRow τ r (retainedSlotMap τ k E z).1) (retainedRowMap τ E (factorRow τ l z.1))

omit [Fintype B] in
theorem deletedRowSetoid_first_le (τ : B → FramedShape) (k : B → Fin 3) {l r s : B → ℕ}
    (P : RawPairing τ k s) (E : ∀ b,Fin (r b) ↪ Fin (s b)) (F : ∀ b,Fin (l b) ↪ Fin (r b)) :
    deletedRowSetoid τ k P E ≤ deletedRowSetoid τ k P (fun b => (F b).trans (E b)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z hz =>
    apply deletedRowSetoid_mate
    rintro ⟨w,hw⟩
    exact hz ⟨retainedSlotMap τ k F w,(retainedSlotMap_comp τ k E F w).trans hw⟩

omit [Fintype B] in
theorem DeletedRowRetains.comp (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r s : B → ℕ} {X : Word τ k next d m s} {U : Word τ k next d m r}
    {E : ∀ b,Fin (r b) ↪ Fin (s b)} {F : ∀ b,Fin (l b) ↪ Fin (r b)}
    (hE : Retains τ k next X U E) (hRowE : DeletedRowRetains τ k X.1 E)
    (hRowF : DeletedRowRetains τ k U.1 F) :
    DeletedRowRetains τ k X.1 (fun b => (F b).trans (E b)) := by
  let R:=deletedRowSetoid τ k X.1 (fun b => (F b).trans (E b))
  have hfirst:=deletedRowSetoid_first_le τ k X.1 E F
  have hlift : deletedRowSetoid τ k U.1 F ≤ Setoid.comap (retainedRowMap τ E) R := by
    apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z hz =>
      have hzn : retainedSlotMap τ k E z ∉ Set.range (retainedSlotMap τ k (fun b => (F b).trans (E b))) := by
        rintro ⟨a,ha⟩
        exact hz ⟨a,(retainedSlotMap τ k E).injective ((retainedSlotMap_comp τ k E F a).trans ha)⟩
      have hg:=deletedRowSetoid_mate τ k X.1 (fun b => (F b).trans (E b)) (retainedSlotMap τ k E z) hzn
      rw [hE z] at hg
      exact R.trans (R.symm (hfirst (hRowE (U.1.val z)))) (R.trans hg (hfirst (hRowE z)))
  intro z
  have h1:=hfirst (hRowE (retainedSlotMap τ k F z))
  have h2:=hlift (hRowF z)
  have h:=R.trans h1 h2
  simpa only [retainedSlotMap_comp,retainedRowMap_comp] using h

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick
