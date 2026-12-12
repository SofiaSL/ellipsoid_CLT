import graph.finite.forbidden
import graph.vertical.root.pair.source.collision_expansion
import graph.vertical.root.pair.joint_free_euler

/-!
# Collision extension

This module collects the following parts, each in its own section:

- `source_labels`: Structural source admissibility concerns the ORIGINAL physical quotient only, independently of the actual numerical dimensions m,d. Canonical injective quotient colors give a genuine original witness.
- `collision_extension`: Exact extension to a dimension-independent STRUCTURAL raw domain. Raw words with an empty original fiber at the actual m,d are retained with their COMPLETE zero signed collision sum. The arbitrary ori
-/

/-! ## `source_labels` -/

section

/-! Structural source admissibility concerns the ORIGINAL physical
quotient only, independently of the actual numerical dimensions m,d.
Canonical injective quotient colors give a genuine original witness.
A surviving collision code plus an actual pulled-back proper-port label
also gives this structural certificate; no contracted source injections
are imposed. Every isolated physical source-C class remains present. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite FiniteCollision
variable {B : Type} [Fintype B]
noncomputable local instance structuralQuotientFintype {A : Type} [Finite A]
    (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

 def StructurallyAdmissible (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) : Prop:=
  (∀b,Function.Injective (generatedSourceRowClass τ κ l P b)) ∧
  (∀b,Function.Injective (generatedSourceCircleClass τ κ l next P b)) ∧
  (∀b,(Quotient.mk (generatedCircleSetoid τ κ l next P) (.inr (.inl (b,0))))≠
    Quotient.mk _ (.inr (.inl (b,1)))) ∧
  ∀b (e : Fin (l b)),(Quotient.mk (generatedCircleSetoid τ κ l next P) (.inr (.inr ⟨b,e,0⟩)))≠
    Quotient.mk _ (.inr (.inr ⟨b,e,1⟩))

noncomputable def structuralRowPalette (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ κ l) : ℕ:=Nat.card (Quotient (generatedRowSetoid τ κ l P))
noncomputable def structuralCirclePalette (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) : ℕ:=Nat.card (Quotient (generatedCircleSetoid τ κ l next P))

omit [Fintype B] in
noncomputable def canonicalStructuralLabels (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (h : StructurallyAdmissible τ κ l next P) :
    GeneratedClassLabels τ κ l next P
      (structuralCirclePalette τ κ l next P) (structuralRowPalette τ κ l P):=by
  let er : Quotient (generatedRowSetoid τ κ l P)≃Fin (structuralRowPalette τ κ l P):=
    (Fintype.equivFin _).trans (finCongr Nat.card_eq_fintype_card.symm)
  let ec : Quotient (generatedCircleSetoid τ κ l next P)≃Fin (structuralCirclePalette τ κ l next P):=
    (Fintype.equivFin _).trans (finCongr Nat.card_eq_fintype_card.symm)
  exact {
    row:=er
    circle:=ec
    sourceRow_injective:=fun b=>er.injective.comp (h.1 b)
    sourceCircle_injective:=fun b=>ec.injective.comp (h.2.1 b)
    outer_distinct:=fun b he=>h.2.2.1 b (ec.injective he)
    gram_distinct:=fun b e he=>h.2.2.2 b e (ec.injective he) }

 omit [Fintype B] in
 theorem structurallyAdmissible_of_original_labels (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) {d m : ℕ}
    (X : GeneratedClassLabels τ κ l next P d m) : StructurallyAdmissible τ κ l next P := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b a a' he
    exact X.sourceRow_injective b (congrArg X.row he)
  · intro b a a' he
    exact X.sourceCircle_injective b (congrArg X.circle he)
  · intro b he
    exact X.outer_distinct b (congrArg X.circle he)
  · intro b e he
    exact X.gram_distinct b e (congrArg X.circle he)

 theorem structurallyAdmissible_iff_exists_colors (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) :
    StructurallyAdmissible τ κ l next P ↔ ∃d m : ℕ,Nonempty (GeneratedClassLabels τ κ l next P d m) := by
  constructor
  · intro h
    exact ⟨structuralCirclePalette τ κ l next P,structuralRowPalette τ κ l P,
      ⟨canonicalStructuralLabels τ κ l next P h⟩⟩
  · rintro ⟨d,m,⟨X⟩⟩
    exact structurallyAdmissible_of_original_labels τ κ l next P X

noncomputable def canonicalStructuralNumeric (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (h : StructurallyAdmissible τ κ l next P) :
    SameRawNumericLabels τ κ l next P
      (structuralCirclePalette τ κ l next P) (structuralRowPalette τ κ l P):=
  (canonicalStructuralLabels τ κ l next P h).toNumeric

 theorem structurallyAdmissible_of_codes_of_portProper (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (c : RowCodes τ κ l P) (e : CircleCodes τ κ l next P)
    {d : ℕ} (g : Quotient (terminal e)→ Fin d)
    (hp : PortProper τ κ l next P (g∘classMap e)) : StructurallyAdmissible τ κ l next P := by
  have hr:=(rowForbiddenPairs_avoids_iff τ κ l P (id : Quotient (generatedRowSetoid τ κ l P)→_)).mp
    (code_initial_avoids c)
  have hc:=(circleForbiddenPairs_avoids_iff τ κ l next P
    (id : Quotient (generatedCircleSetoid τ κ l next P)→_)).mp (code_initial_avoids e)
  refine ⟨hr,hc,?_,?_⟩
  · intro b he
    exact hp.1 b (congrArg (g∘classMap e) he)
  · intro b a he
    exact hp.2 b a (congrArg (g∘classMap e) he)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end

/-! ## `collision_extension` -/

section

/-! Exact extension to a dimension-independent STRUCTURAL raw domain.
Raw words with an empty original fiber at the actual m,d are retained
with their COMPLETE zero signed collision sum. The arbitrary original
root/output weight is unchanged. This does not assert clean-branch
stability or an independent variable-length stream family. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite FiniteCollision
variable {B : Type} [Fintype B]
noncomputable local instance structuralRawFintype (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) :
    Fintype (RawPairing τ κ l):=Fintype.ofFinite _
noncomputable local instance structuralExtensionQuotientFintype {A : Type} [Finite A]
    (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

abbrev StructuralRaw (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B):={P : RawPairing τ κ l //StructurallyAdmissible τ κ l next P}

 theorem original_raw_sum_eq_structural_collision (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (d m : ℕ)
    (F : ∀P : RawPairing τ κ l,RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑P : RawPairing τ κ l,∑X : GeneratedClassLabels τ κ l next P d m,F P X.row X.circle)=
      ∑P : StructuralRaw τ κ l next,∑c : RowCodes τ κ l P.val,
        sourceCollisionTerm τ κ l next P.val d m (F P.val) c := by
  classical
  let W (P : RawPairing τ κ l):=∑X : GeneratedClassLabels τ κ l next P d m,F P X.row X.circle
  have hzero (P : RawPairing τ κ l) (h : ¬StructurallyAdmissible τ κ l next P) : W P=0:=by
    apply empty_original_fiber_sum τ κ l next P d m
    rintro ⟨X⟩
    exact h (structurallyAdmissible_of_original_labels τ κ l next P X)
  calc
    _=∑P : RawPairing τ κ l,if StructurallyAdmissible τ κ l next P then W P else 0 := by
      apply Finset.sum_congr rfl
      intro P _
      change W P=(if StructurallyAdmissible τ κ l next P then W P else 0)
      by_cases h : StructurallyAdmissible τ κ l next P
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h,hzero P h]
    _=∑P : StructuralRaw τ κ l next,W P.val := by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype
        (Finset.univ.filter (fun P : RawPairing τ κ l=>StructurallyAdmissible τ κ l next P))
        (fun (P : RawPairing τ κ l)=>by simp) W
    _=_ := by
      apply Finset.sum_congr rfl
      intro P _
      exact generated_source_collision_expansion τ κ l next P.val d m (F P.val)

 theorem eligible_collision_sum_eq_structural_collision (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (d m : ℕ)
    (F : ∀P : RawPairing τ κ l,RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑P : EligibleRaw τ κ l next d m,∑c : RowCodes τ κ l P.val,
      sourceCollisionTerm τ κ l next P.val d m (F P.val) c)=
      ∑P : StructuralRaw τ κ l next,∑c : RowCodes τ κ l P.val,
        sourceCollisionTerm τ κ l next P.val d m (F P.val) c := by
  rw [←original_raw_sum_eq_eligible_collision,original_raw_sum_eq_structural_collision]
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end
