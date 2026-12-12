import graph.vertical.root.pair.joint_free_euler
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.schur.projected_deficit_decomposition
import graph.vertical.root.pair.structural.collision_extension
import graph.vertical.root.pair.fixed.source_walk_no_leading

/-!
# Source carriers

This module collects the following parts, each in its own section:

- `free_deficit`: Exact protected-source and free-Euler deficit decomposition
- `source_carriers`: Literal protected source carriers in the compact two-walk model. The root is the LAST original Gram-walk row, every backbone position is protected, and every fixed source circle (including ghosts) is 
-/

/-! ## `free_deficit` -/

section

/-! # Exact protected-source and free-Euler deficit decomposition

The full original matching retains every generated class. Its deficit is
exactly the original protected-source deficit plus the nonnegative free
Euler excess. Auxiliary lengths occur only inside this proved excess.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
variable {B : Type*} [Fintype B]

noncomputable def generatedFreeRowCount (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : ℕ:=
  Nat.card {R : Quotient (generatedRowSetoid τ k l P) // R∉protectedGeneratedRows τ k l P}

noncomputable def generatedFreeCircleCount (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : ℕ:=
  Nat.card {C : Quotient (generatedCircleSetoid τ k l next P) // C∉protectedGeneratedCircles τ k l next P}

noncomputable def generatedFreeEulerExcess (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : ℕ:=
  2*(∑b : B,l b)-(2*generatedFreeRowCount τ k l P+generatedFreeCircleCount τ k l next P)

noncomputable def generatedProtectedSourceDeficit (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : ℤ:=
  2*(((∑b : B,(τ b).squares : ℕ) : ℤ)+2*(Fintype.card B : ℤ))+1-
    2*((protectedGeneratedRows τ k l P).card : ℤ)-
      ((protectedGeneratedCircles τ k l next P).card : ℤ)

 theorem generatedRowCount_protected_free (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    (protectedGeneratedRows τ k l P).card+generatedFreeRowCount τ k l P=generatedRowCount τ k l P:=
  CompressedLiftGram.SchurSourcePhysical.schur_protected_free_card_identity (protectedGeneratedRows τ k l P)

 theorem generatedCircleCount_protected_free (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) :
    (protectedGeneratedCircles τ k l next P).card+generatedFreeCircleCount τ k l next P=
      generatedCircleCount τ k l next P:=
  CompressedLiftGram.SchurSourcePhysical.schur_protected_free_card_identity (protectedGeneratedCircles τ k l next P)

 theorem generatedClassDeficit_protected_free (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩) :
    generatedClassDeficit τ k l next P=generatedProtectedSourceDeficit τ k l next P+
      (generatedFreeEulerExcess τ k l next P : ℤ):=by
  have hR:=generatedRowCount_protected_free τ k l P
  have hC:=generatedCircleCount_protected_free τ k l next P
  have hf:=generated_joint_free_euler τ k l next P hports
  change 2*generatedFreeRowCount τ k l P+generatedFreeCircleCount τ k l next P≤2*(∑b : B,l b) at hf
  unfold generatedClassDeficit generatedFreeEulerExcess generatedProtectedSourceDeficit
  rw [Nat.cast_sub hf,generatedClassEdgeCount_eq]
  have hRi:=congrArg (fun n : ℕ=>(n : ℤ)) hR
  have hCi:=congrArg (fun n : ℕ=>(n : ℤ)) hC
  push_cast at hRi hCi ⊢
  omega

 theorem generatedClassDeficit_ge_protectedSource (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩) :
    generatedProtectedSourceDeficit τ k l next P≤ generatedClassDeficit τ k l next P:=by
  rw [generatedClassDeficit_protected_free τ k l next P hports]
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

 theorem generatedDimensionPower_protected_free (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩) {d : ℕ} (hd : 0 < d) :
    (d : ℝ)^(1-generatedClassDeficit τ k l next P)=
      (d : ℝ)^(1-generatedProtectedSourceDeficit τ k l next P)*
        (d : ℝ)⁻¹^(generatedFreeEulerExcess τ k l next P):=by
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast hd.ne'
  rw [generatedClassDeficit_protected_free τ k l next P hports]
  have he : 1-(generatedProtectedSourceDeficit τ k l next P+
      (generatedFreeEulerExcess τ k l next P : ℤ))=
      (1-generatedProtectedSourceDeficit τ k l next P)+
        (-(generatedFreeEulerExcess τ k l next P : ℤ)):=by ring
  rw [he,zpow_add₀ hd0,zpow_neg,zpow_natCast,inv_pow]

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `source_carriers` -/

section

/-! Literal protected source carriers in the compact two-walk model.
The root is the LAST original Gram-walk row, every backbone position is
protected, and every fixed source circle (including ghosts) is retained.
These are exact original-index/quotient charts, not primitive stability. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit HorizontalSpaceSupport
variable {B : Type}

abbrev SourceRowMarker (σ : FramedShape) (r : ℕ):=Option (Fin (r+1)⊕Fin σ.squares)
abbrev SourceCircleMarker (σ : FramedShape) (r : ℕ):=Fin (σ.interior+6)⊕(Fin r×Fin 2)

def sourceRowIndexEquiv (σ : FramedShape) (r : ℕ) :
    SourceRowMarker σ r≃Fin ((FramedShape.stem r σ.wrap).squares+1) where
  toFun
    | none=>0
    | some z=>(stemRowSplitEquiv σ r z).succ
  invFun a:=Fin.cases none (fun q=>some ((stemRowSplitEquiv σ r).symm q)) a
  left_inv z:=by
    cases z with
    | none=>rfl
    | some z=>
      change some ((stemRowSplitEquiv σ r).symm (stemRowSplitEquiv σ r z))=some z
      rw [Equiv.symm_apply_apply]
  right_inv a:=by
    refine Fin.cases ?_ (fun q=>?_) a
    · rfl
    · change ((stemRowSplitEquiv σ r) ((stemRowSplitEquiv σ r).symm q)).succ=q.succ
      rw [Equiv.apply_symm_apply]

def sourceRowMarker (σ : B→ FramedShape) (r l : B→ℕ) (b : B) : SourceRowMarker (σ b) (r b)→ Row σ r l
  | none=>.inr ⟨.inl b,Fin.last (l b)⟩
  | some (.inl a)=>.inr ⟨.inr b,a⟩
  | some (.inr q)=>.inl ⟨b,q⟩

def sourceCircleMarker (σ : B→ FramedShape) (r l : B→ℕ) (b : B) :
    SourceCircleMarker (σ b) (r b)→ Circle σ r l
  | .inl c=>.inl ⟨b,c⟩
  | .inr (e,u)=>.inr (.inr ⟨.inr b,e,u⟩)

 theorem sourceRowMarker_actual (σ : B→ FramedShape) (r l : B→ℕ) (b : B)
    (z : SourceRowMarker (σ b) (r b)) :
    rowEquiv σ r l (sourceRowMarker σ r l b z)=
      protectedSourcePhysicalRow (stemFamily σ r) l b (sourceRowIndexEquiv (σ b) (r b) z) := by
  cases z with
  | none=>rfl
  | some z=>cases z <;> rfl

 theorem sourceCircleMarker_actual (σ : B→ FramedShape) (r l : B→ℕ) (b : B)
    (z : SourceCircleMarker (σ b) (r b)) :
    circleEquiv σ r l (sourceCircleMarker σ r l b z)=
      .inl ⟨b,sourceCircleSplitEquiv (σ b) (r b) z⟩ := by
  cases z <;> rfl

theorem injective_congr_charts {A A' C C' : Type*}
    (E : A≃A') (D : C≃C') (f : A→ C) (g : A'→ C') (h : ∀a,D (f a)=g (E a)) :
    Function.Injective f ↔ Function.Injective g := by
  constructor
  · intro hf a a' he
    obtain ⟨z,rfl⟩:=E.surjective a
    obtain ⟨w,rfl⟩:=E.surjective a'
    have hh : f z=f w:=D.injective (by rw [h,h];exact he)
    exact congrArg E (hf hh)
  · intro hg z w he
    apply E.injective
    apply hg
    rw [←h,←h,he]

variable [Fintype B]
variable (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
  (hσ : ∀b,ProperHorizontalShape (σ b))
  (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))

noncomputable def protectedRowQuotientEquiv :
    Quotient (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P)≃
      Quotient (generatedRowSetoid (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P)):=
  Quotient.congr (rowEquiv σ r l) (fun x y=>by rw [rowSetoid_eq_comap σ r κ l hσ P];rfl)

 theorem sourceRowMarker_class (b : B) (z : SourceRowMarker (σ b) (r b)) :
    protectedRowQuotientEquiv σ r κ l hσ P (Quotient.mk _ (sourceRowMarker σ r l b z))=
      generatedSourceRowClass (stemFamily σ r) κ l (rawPairingEquiv σ r κ l hσ P) b
        (sourceRowIndexEquiv (σ b) (r b) z) := by
  change Quotient.mk _ (rowEquiv σ r l (sourceRowMarker σ r l b z))=_
  rw [sourceRowMarker_actual]
  rfl

 theorem sourceRowMarker_injective_iff (b : B) :
    Function.Injective (fun z : SourceRowMarker (σ b) (r b)=>Quotient.mk
      (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P)
        (sourceRowMarker σ r l b z)) ↔
    Function.Injective (generatedSourceRowClass (stemFamily σ r) κ l
      (rawPairingEquiv σ r κ l hσ P) b) :=
  injective_congr_charts (sourceRowIndexEquiv (σ b) (r b))
    (protectedRowQuotientEquiv σ r κ l hσ P) _ _ (sourceRowMarker_class σ r κ l hσ P b)

 theorem sourceCircleMarker_class (next : B→ B) (b : B) (z : SourceCircleMarker (σ b) (r b)) :
    circleQuotientEquiv σ r κ l hσ next P (Quotient.mk _ (sourceCircleMarker σ r l b z))=
      generatedSourceCircleClass (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) b
        (sourceCircleSplitEquiv (σ b) (r b) z) := by
  change Quotient.mk _ (circleEquiv σ r l (sourceCircleMarker σ r l b z))=_
  rw [sourceCircleMarker_actual]
  rfl

 theorem sourceCircleMarker_injective_iff (next : B→ B) (b : B) :
    Function.Injective (fun z : SourceCircleMarker (σ b) (r b)=>Quotient.mk
      (circleSetoid σ r κ l next P) (sourceCircleMarker σ r l b z)) ↔
    Function.Injective (generatedSourceCircleClass (stemFamily σ r) κ l next
      (rawPairingEquiv σ r κ l hσ P) b) :=
  injective_congr_charts (sourceCircleSplitEquiv (σ b) (r b))
    (circleQuotientEquiv σ r κ l hσ next P) _ _ (sourceCircleMarker_class σ r κ l hσ P next b)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
