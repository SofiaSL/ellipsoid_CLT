import graph.offdiag.schur.source.two_h2_circles
import graph.vertical.initial.source.row_pruning
import graph.finite.forbidden
import graph.vertical.root.pair.generated.label_equiv
import Mathlib.Data.List.OfFn

/-!
# Collision expansion

This module collects the following parts, each in its own section:

- `h2_distinct_rows`: Distinct H₂ source circles have distinct original old rows
- `forbidden_pairs`: Literal forbidden equality lists for the ORIGINAL source labels. Vertices are all generated physical classes, including isolated source-C ghost metadata. Only within-copy injections are forbidden; cro
- `collision_expansion`: Exact signed source-injection restriction on the actual generated PHYSICAL row/circle classes. All isolated ghost metadata remain present. Every output/root weight and every Gram/outer properness rest
-/

/-! ## `h2_distinct_rows` -/

section

/-! # Distinct H₂ source circles have distinct original old rows

Two H₂ columns in one quartic row would exhaust that row. Regular columns
then isolate the row and those two interior circles, contrary to the
actual connected horizontal source and its boundary. The two-source
witness retains genuine row and circle indices.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite InitialRootedWick HorizontalSpaceSupport
open CompressedLiftGram.SchurSourcePhysical

private theorem source_column_sum_h2 {σ : FramedShape} (hσ : ProperHorizontalShape σ)
    (q : Fin σ.squares) (c : Fin (σ.interior+2)) (hc : σ.edge q c=2) :
    (∑r : Fin σ.squares,σ.edge r c)=2 := by
  have hi:=source_index_ge_two_is_interior σ hσ q c (by omega)
  have hr:=horizontal_source_regularColumns hσ c
  rw [ite_eq_right (by omega : ¬c.val<2),ite_eq_left c.isLt] at hr
  have he : σ.column c=∑r : Fin σ.squares,σ.edge r c := by
    unfold FramedShape.column
    apply Finset.sum_congr rfl
    intro r _
    simp [FramedShape.value,r.isLt,c.isLt]
  exact he.symm.trans hr

private theorem source_h2_column_positive_row {σ : FramedShape} (hσ : ProperHorizontalShape σ)
    (q r : Fin σ.squares) (c : Fin (σ.interior+2))
    (hc : σ.edge q c=2) (hr : 0<σ.edge r c) : r=q := by
  by_contra hn
  have hs:=source_column_sum_h2 hσ q c hc
  have hl : (∑a∈({q,r} : Finset (Fin σ.squares)),σ.edge a c)≤∑a : Fin σ.squares,σ.edge a c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  rw [hs] at hl
  simp only [Finset.sum_insert (show q∉({r} : Finset (Fin σ.squares)) by simpa using Ne.symm hn),
    Finset.sum_singleton,hc] at hl
  omega

 theorem source_two_h2_circles_row_eq_forces_circle_eq {σ : FramedShape}
    (hσ : ProperHorizontalShape σ) (q : Fin σ.squares) (c d : Fin (σ.interior+2))
    (hc : σ.edge q c=2) (hd : σ.edge q d=2) : c=d := by
  by_contra hne
  have hqsum : (∑e : Fin (σ.interior+2),σ.edge q e)=4 :=
    degreeFourRows_of_horizontalShape hσ q q.isLt
  have hsupport (e : Fin (σ.interior+2)) (he : 0<σ.edge q e) : e=c ∨ e=d := by
    by_contra hn
    have hnc : e≠c:=fun h=>hn (Or.inl h)
    have hnd : e≠d:=fun h=>hn (Or.inr h)
    have hl : (∑f∈({e,c,d} : Finset (Fin (σ.interior+2))),σ.edge q f)≤
        ∑f : Fin (σ.interior+2),σ.edge q f :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
    have heq : (∑f∈({e,c,d} : Finset (Fin (σ.interior+2))),σ.edge q f)=σ.edge q e+4 := by
      simp [hnc,hnd,hne,hc,hd]
    rw [heq,hqsum] at hl
    omega
  let F : σ.toShape.Vertex→ Prop:=Sum.elim (fun r=>r=q) (fun e=>e=c ∨ e=d)
  have hinc (r : Fin σ.squares) (e : Fin (σ.interior+2)) (h : 0<σ.edge r e) :
      r=q ↔ e=c ∨ e=d := by
    constructor
    · rintro rfl;exact hsupport e h
    · rintro (he|he)
      · exact source_h2_column_positive_row hσ q r c hc (by simpa only [he] using h)
      · exact source_h2_column_positive_row hσ q r d hd (by simpa only [he] using h)
  have hstep (x y : σ.toShape.Vertex) (h : σ.toShape.Adjacent x y) : F x ↔ F y := by
    cases x with
    | inl r=>cases y with
      | inl s=>exact h.elim
      | inr e=>exact hinc r e (Nat.pos_of_ne_zero h)
    | inr e=>cases y with
      | inl r=>exact (hinc r e (Nat.pos_of_ne_zero h)).symm
      | inr f=>exact h.elim
  have hreach (x : σ.toShape.Vertex)
      (hp : Relation.ReflTransGen σ.toShape.Adjacent (Sum.inr σ.toShape.left) x) :
      F (Sum.inr σ.toShape.left) ↔ F x := by
    induction hp with
    | refl=>rfl
    | tail _ h ih=>exact ih.trans (hstep _ _ h)
  have hf:=hreach (Sum.inl q) (horizontal_source_connected hσ (Sum.inl q))
  have hi:=source_index_ge_two_is_interior σ hσ q c (by omega)
  have hj:=source_index_ge_two_is_interior σ hσ q d (by omega)
  have hx : ¬F (Sum.inr σ.toShape.left) := by
    change ¬(σ.toShape.left=c ∨ σ.toShape.left=d)
    rintro (h|h)
    · have hh:=congrArg Fin.val h;change 0=c.val at hh;omega
    · have hh:=congrArg Fin.val h;change 0=d.val at hh;omega
  exact hx (hf.mpr rfl)

 theorem proper_horizontal_exists_two_h2_rows {σ : FramedShape}
    (hσ : ProperHorizontalShape σ) :
    ∃(q r : Fin σ.squares)(c d : Fin (σ.interior+2)),
      q≠r ∧ c≠d ∧ σ.edge q c=2 ∧ σ.edge r d=2 := by
  obtain ⟨q,r,c,d,hne,hc,hd⟩:=proper_horizontal_exists_two_h2_circles hσ
  refine ⟨q,r,c,d,?_,hne,hc,hd⟩
  intro h
  subst r
  exact hne (source_two_h2_circles_row_eq_forces_circle_eq hσ q c d hc hd)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forbidden_pairs` -/

section

/-! Literal forbidden equality lists for the ORIGINAL source labels.
Vertices are all generated physical classes, including isolated source-C
ghost metadata. Only within-copy injections are forbidden; cross-copy
numerical coincidences remain allowed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A E L : Type*} [Fintype E]

noncomputable def indexedEdges (ends : E→ A×A) : List (A×A):=
  List.ofFn (fun i : Fin (Fintype.card E)=>ends ((Fintype.equivFin E).symm i))

 theorem indexedEdges_length (ends : E→ A×A) : (indexedEdges ends).length=Fintype.card E := by
  simp only [indexedEdges,List.length_ofFn]

 theorem avoids_indexedEdges_iff (r : Setoid A) (ends : E→ A×A) (f : Quotient r→ L) :
    Avoids r (indexedEdges ends) f ↔
      ∀i : E,f (Quotient.mk r (ends i).1)≠f (Quotient.mk r (ends i).2) := by
  constructor
  · intro h i
    apply h (ends i)
    apply List.mem_ofFn.mpr
    exact ⟨(Fintype.equivFin E) i,by rw [Equiv.symm_apply_apply]⟩
  · intro h e he
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he
    exact h ((Fintype.equivFin E).symm i)
end EllipsoidFitting.Graph.FiniteCollision

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite FiniteCollision
variable {B L : Type} [Fintype B]

abbrev RowPairIndex (τ : B→ FramedShape):=
  Σb : B,{p : Fin ((τ b).squares+1)×Fin ((τ b).squares+1) //p.1≠p.2}
abbrev CirclePairIndex (τ : B→ FramedShape):=
  Σb : B,{p : Fin ((τ b).interior+4)×Fin ((τ b).interior+4) //p.1≠p.2}

def rowPairEnds (τ : B→ FramedShape) (l : B→ℕ) (z : RowPairIndex τ) :
    PhysicalRow τ l×PhysicalRow τ l:=
  (protectedSourcePhysicalRow τ l z.1 z.2.val.1,protectedSourcePhysicalRow τ l z.1 z.2.val.2)
def circlePairEnds (τ : B→ FramedShape) (l : B→ℕ) (z : CirclePairIndex τ) :
    PhysicalCircle τ l×PhysicalCircle τ l:=
  (.inl ⟨z.1,z.2.val.1⟩,.inl ⟨z.1,z.2.val.2⟩)

noncomputable def rowForbiddenPairs (τ : B→ FramedShape) (l : B→ℕ) :
    List (PhysicalRow τ l×PhysicalRow τ l):=indexedEdges (rowPairEnds τ l)
noncomputable def circleForbiddenPairs (τ : B→ FramedShape) (l : B→ℕ) :
    List (PhysicalCircle τ l×PhysicalCircle τ l):=indexedEdges (circlePairEnds τ l)

 theorem rowForbiddenPairs_avoids_iff (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ κ l) (f : Quotient (generatedRowSetoid τ κ l P)→ L) :
    Avoids (generatedRowSetoid τ κ l P) (rowForbiddenPairs τ l) f ↔
      ∀b,Function.Injective (fun a=>f (generatedSourceRowClass τ κ l P b a)) := by
  rw [rowForbiddenPairs,avoids_indexedEdges_iff]
  constructor
  · intro h b a c he
    by_contra hn
    exact h ⟨b,⟨(a,c),hn⟩⟩ he
  · intro h z he
    exact z.2.property (h z.1 he)

 theorem circleForbiddenPairs_avoids_iff (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (f : Quotient (generatedCircleSetoid τ κ l next P)→ L) :
    Avoids (generatedCircleSetoid τ κ l next P) (circleForbiddenPairs τ l) f ↔
      ∀b,Function.Injective (fun a=>f (generatedSourceCircleClass τ κ l next P b a)) := by
  rw [circleForbiddenPairs,avoids_indexedEdges_iff]
  constructor
  · intro h b a c he
    by_contra hn
    exact h ⟨b,⟨(a,c),hn⟩⟩ he
  · intro h z he
    exact z.2.property (h z.1 he)

 theorem rowForbiddenPairs_length (τ : B→ FramedShape) (l : B→ℕ) :
    (rowForbiddenPairs τ l).length=Nat.card (RowPairIndex τ) := by
  rw [rowForbiddenPairs,indexedEdges_length,Nat.card_eq_fintype_card]

 theorem circleForbiddenPairs_length (τ : B→ FramedShape) (l : B→ℕ) :
    (circleForbiddenPairs τ l).length=Nat.card (CirclePairIndex τ) := by
  rw [circleForbiddenPairs,indexedEdges_length,Nat.card_eq_fintype_card]
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end

/-! ## `collision_expansion` -/

section

/-! Exact signed source-injection restriction on the actual generated
PHYSICAL row/circle classes. All isolated ghost metadata remain present.
Every output/root weight and every Gram/outer properness restriction is
retained under the computed quotient pullbacks. Rank loss is recorded;
no dimension or kernel-norm estimate is asserted here. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite FiniteCollision
variable {B : Type} [Fintype B]

noncomputable local instance sourceCollisionQuotientFintype {A : Type} [Finite A]
    (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

abbrev RowLabels (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ κ l) (m : ℕ):=Quotient (generatedRowSetoid τ κ l P)→ Fin m
abbrev CircleLabels (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (d : ℕ):=
  Quotient (generatedCircleSetoid τ κ l next P)→ Fin d
abbrev LabelPair (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (d m : ℕ):=
  RowLabels τ κ l P m×CircleLabels τ κ l next P d

 def PortProper (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) {d : ℕ} (f : CircleLabels τ κ l next P d) : Prop:=
  (∀b,f (Quotient.mk _ (.inr (.inl (b,0))))≠f (Quotient.mk _ (.inr (.inl (b,1))))) ∧
  ∀b (e : Fin (l b)),f (Quotient.mk _ (.inr (.inr ⟨b,e,0⟩)))≠
    f (Quotient.mk _ (.inr (.inr ⟨b,e,1⟩)))

 def Admissible (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) {d m : ℕ} (Y : LabelPair τ κ l next P d m) : Prop:=
  (∀b,Function.Injective (fun a=>Y.1 (generatedSourceRowClass τ κ l P b a))) ∧
  (∀b,Function.Injective (fun a=>Y.2 (generatedSourceCircleClass τ κ l next P b a))) ∧
  PortProper τ κ l next P Y.2

noncomputable def labelPairsEquiv (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (d m : ℕ) :
    GeneratedClassLabels τ κ l next P d m≃
      {Y : LabelPair τ κ l next P d m //Admissible τ κ l next P Y} where
  toFun X:=⟨(X.row,X.circle),X.sourceRow_injective,X.sourceCircle_injective,X.outer_distinct,X.gram_distinct⟩
  invFun Y:={
    row:=Y.val.1
    circle:=Y.val.2
    sourceRow_injective:=Y.property.1
    sourceCircle_injective:=Y.property.2.1
    outer_distinct:=Y.property.2.2.1
    gram_distinct:=Y.property.2.2.2 }
  left_inv X:=GeneratedClassLabels.ext rfl rfl
  right_inv Y:=by apply Subtype.ext;rfl

 theorem admissible_iff_avoids (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) {d m : ℕ}
    (f : RowLabels τ κ l P m) (g : CircleLabels τ κ l next P d) :
    Admissible τ κ l next P (f,g) ↔
      Avoids (generatedRowSetoid τ κ l P) (rowForbiddenPairs τ l) f ∧
      Avoids (generatedCircleSetoid τ κ l next P) (circleForbiddenPairs τ l) g ∧
      PortProper τ κ l next P g := by
  exact and_congr (rowForbiddenPairs_avoids_iff τ κ l P f).symm
    (and_congr (circleForbiddenPairs_avoids_iff τ κ l next P g).symm Iff.rfl)

 theorem generated_label_sum_eq_restricted (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (d m : ℕ)
    (F : RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑X : GeneratedClassLabels τ κ l next P d m,F X.row X.circle)=
      restrictedSum (generatedRowSetoid τ κ l P) (rowForbiddenPairs τ l) (fun f=>
        restrictedSum (generatedCircleSetoid τ κ l next P) (circleForbiddenPairs τ l)
          (fun g=>if PortProper τ κ l next P g then F f g else 0)) := by
  classical
  calc
    _=∑Y : {Y : LabelPair τ κ l next P d m //Admissible τ κ l next P Y},F Y.val.1 Y.val.2 :=
      (labelPairsEquiv τ κ l next P d m).sum_comp (fun Y=>F Y.val.1 Y.val.2)
    _=∑Y : LabelPair τ κ l next P d m,if Admissible τ κ l next P Y then F Y.1 Y.2 else 0 := by
      symm
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter (Admissible τ κ l next P))
        (fun (Y : LabelPair τ κ l next P d m)=>by simp)
        (fun (Y : LabelPair τ κ l next P d m)=>F Y.1 Y.2)
    _=∑f : RowLabels τ κ l P m,∑g : CircleLabels τ κ l next P d,
        if Admissible τ κ l next P (f,g) then F f g else 0 := by rw [Fintype.sum_prod_type]
    _=_ := by
      unfold restrictedSum
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : Avoids (generatedRowSetoid τ κ l P) (rowForbiddenPairs τ l) f
      · rw [ite_eq_left hf]
        apply Finset.sum_congr rfl
        intro g _
        rw [admissible_iff_avoids]
        by_cases hg : Avoids (generatedCircleSetoid τ κ l next P) (circleForbiddenPairs τ l) g <;>
          by_cases hp : PortProper τ κ l next P g <;> simp [hf,hg,hp]
      · rw [ite_eq_right hf]
        apply Finset.sum_eq_zero
        intro g _
        apply ite_eq_right
        intro h
        exact hf ((rowForbiddenPairs_avoids_iff τ κ l P f).mpr h.1)

abbrev RowCodes (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) (P : RawPairing τ κ l):=
  Code (PhysicalRow τ l) (generatedRowSetoid τ κ l P) (rowForbiddenPairs τ l)
abbrev CircleCodes (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l):=
  Code (PhysicalCircle τ l) (generatedCircleSetoid τ κ l next P) (circleForbiddenPairs τ l)

noncomputable def sourceCollisionTerm (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (d m : ℕ)
    (F : RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) (c : RowCodes τ κ l P) : ℝ:=
  (-1:ℝ)^rank c*∑f : Quotient (terminal c)→ Fin m,
    ∑e : CircleCodes τ κ l next P,(-1:ℝ)^rank e*∑g : Quotient (terminal e)→ Fin d,
      if PortProper τ κ l next P (g∘classMap e) then F (f∘classMap c) (g∘classMap e) else 0

/-- The complete signed actual-label sum, with every original root/output
weight pulled back through both genuine coalescence quotients. -/
 theorem generated_source_collision_expansion (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (d m : ℕ)
    (F : RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑X : GeneratedClassLabels τ κ l next P d m,F X.row X.circle)=
      ∑c : RowCodes τ κ l P,sourceCollisionTerm τ κ l next P d m F c := by
  rw [generated_label_sum_eq_restricted,restrictedSum_eq_signed_codes]
  apply Finset.sum_congr rfl
  intro c _
  unfold signedTerm sourceCollisionTerm
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  exact restrictedSum_eq_signed_codes (generatedCircleSetoid τ κ l next P)
    (circleForbiddenPairs τ l) (fun g=>if PortProper τ κ l next P g then F (f∘classMap c) g else 0)

 theorem row_collision_rank_exact (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ κ l) (c : RowCodes τ κ l P) :
    Nat.card (Quotient (terminal c))+rank c=Nat.card (Quotient (generatedRowSetoid τ κ l P)) :=
  terminal_card_add_rank c

 theorem circle_collision_rank_exact (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (c : CircleCodes τ κ l next P) :
    Nat.card (Quotient (terminal c))+rank c=Nat.card (Quotient (generatedCircleSetoid τ κ l next P)) :=
  terminal_card_add_rank c

 theorem row_collision_code_count (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ κ l) (h : ℕ) :
    Nat.card {c : RowCodes τ κ l P //rank c=h}≤(Nat.card (RowPairIndex τ)).choose h := by
  simpa only [rowForbiddenPairs_length] using
    rank_code_count (generatedRowSetoid τ κ l P) (rowForbiddenPairs τ l) h

 theorem circle_collision_code_count (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) (h : ℕ) :
    Nat.card {c : CircleCodes τ κ l next P //rank c=h}≤(Nat.card (CirclePairIndex τ)).choose h := by
  simpa only [circleForbiddenPairs_length] using
    rank_code_count (generatedCircleSetoid τ κ l next P) (circleForbiddenPairs τ l) h
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end
