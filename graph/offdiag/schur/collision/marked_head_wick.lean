import graph.offdiag.schur.collision.atom_arrays
import graph.partially_centered_hermite_moments
import graph.offdiag.schur.collision.head

/-!
# Marked head wick

This module collects the following parts, each in its own section:

- `mixed_head_marks`
- `marked_head_wick`: Exact partial centering of the four ORIGINAL H1 head colors in the complete collision family. All source/path factors form one unmarked random tail. Internal partial contractions are retained; no fres
-/

/-! ## `mixed_head_marks` -/

section

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Arrays
open InitialWrapHermite
variable {d m : ℕ} {I : Type*} [Fintype I]
variable {τ : I → FramedShape} {p : I → ℝ[X]}

/-- This is the actual complete CollisionFamilyIndex from the checked
constant/divX expansion, not a selected family of numerical labels. -/
abbrev FamilyFactor (x : CollisionFamilyIndex τ p d m) :=
  Σb : I,Factor (τ b) (p b) (x b)

def familyDegree (x : CollisionFamilyIndex τ p d m) : FamilyFactor x → ℕ :=
  fun f=>degree (τ f.1) (p f.1) (x f.1) f.2

def familyCoordinate (x : CollisionFamilyIndex τ p d m) (i j : I → Fin d) :
    FamilyFactor x → Fin m × Fin d :=
  fun f=>coordinate (τ f.1) (p f.1) (x f.1) (i f.1) (j f.1) f.2

abbrev FamilySlot (x : CollisionFamilyIndex τ p d m) :=
  Σf : FamilyFactor x,Fin (familyDegree x f)

def familyColor (x : CollisionFamilyIndex τ p d m) : FamilySlot x → FamilyFactor x := Sigma.fst

/-- All retained source/path colors share the ONE unmarked tail. Only
these four original H1 colors of copy b belong to its marked head group. -/
def familyMark (x : CollisionFamilyIndex τ p d m) : FamilyFactor x → Option I
  | ⟨_,.inl _⟩=>none
  | ⟨b,.inr _⟩=>some b

noncomputable def markedHeads (I : Type*) [Fintype I] : Finset (Option I) :=
  Finset.univ.image Option.some

@[simp] theorem mem_markedHeads_some (b : I) : some b ∈ markedHeads I := by
  simp [markedHeads]

@[simp] theorem none_not_mem_markedHeads : (none : Option I) ∉ markedHeads I := by
  simp [markedHeads]

theorem unmarkedHeads_eq_none : (Finset.univ : Finset (Option I)) \ markedHeads I={none} := by
  ext c
  cases c <;> simp [markedHeads]

omit [Fintype I] in
@[simp] theorem familyMark_retained (x : CollisionFamilyIndex τ p d m)
    (b : I) (f : RetainedFactor (τ b) (p b) (x b)) : familyMark x ⟨b,.inl f⟩=none := rfl

omit [Fintype I] in
@[simp] theorem familyMark_head (x : CollisionFamilyIndex τ p d m)
    (b : I) (u : Fin 4) : familyMark x ⟨b,.inr u⟩=some b := rfl

omit [Fintype I] in
@[simp] theorem familyDegree_head (x : CollisionFamilyIndex τ p d m)
    (b : I) (u : Fin 4) : familyDegree x ⟨b,.inr u⟩=1 := rfl

/-- Literal reassociation of the SAME original slots, without choosing a
cardinality chart or merging colors which share numerical coordinates. -/
def familySlotEquiv (x : CollisionFamilyIndex τ p d m) :
    FamilySlot x ≃ (Σb : I,Slot (τ b) (p b) (x b)) where
  toFun z:=⟨z.1.1,⟨z.1.2,z.2⟩⟩
  invFun z:=⟨⟨z.1,z.2.1⟩,z.2.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem familySlot_card (x : CollisionFamilyIndex τ p d m) :
    Fintype.card (FamilySlot x)=∑b : I,Fintype.card (Slot (τ b) (p b) (x b)) := by
  simpa only [Fintype.card_sigma] using Fintype.card_congr (familySlotEquiv x)

def familyHeadSlot (x : CollisionFamilyIndex τ p d m) (b : I) (u : Fin 4) :
    FamilySlot x := ⟨⟨b,.inr u⟩,(0 : Fin 1)⟩

omit [Fintype I] in
@[simp] theorem familyHeadSlot_color (x : CollisionFamilyIndex τ p d m)
    (b : I) (u : Fin 4) : familyColor x (familyHeadSlot x b u)=⟨b,.inr u⟩ := rfl

omit [Fintype I] in
@[simp] theorem familyHeadSlot_mark (x : CollisionFamilyIndex τ p d m)
    (b : I) (u : Fin 4) : familyMark x (familyColor x (familyHeadSlot x b u))=some b := rfl

omit [Fintype I] in
theorem familyHeadSlot_coordinate (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (b : I) (u : Fin 4) :
    familyCoordinate x i j (familyColor x (familyHeadSlot x b u))=
      headCoordinate (τ b) (p b) (x b) (i b) (j b) u := rfl

/-- The actual marked slot fiber has precisely the four original head
slots, including when they coincide numerically with the random tail. -/
def headSlotFiberEquiv (x : CollisionFamilyIndex τ p d m) (b : I) :
    Fin 4 ≃ {z : FamilySlot x //familyMark x (familyColor x z)=some b} where
  toFun u:=⟨familyHeadSlot x b u,rfl⟩
  invFun := fun z=>match z with
    | ⟨⟨⟨_,.inl _⟩,_⟩,h⟩=>by
        change (none : Option I)=some b at h
        cases h
    | ⟨⟨⟨_,.inr u⟩,_⟩,_⟩=>u
  left_inv _:=rfl
  right_inv z:=by
    rcases z with ⟨⟨⟨c,f⟩,k⟩,h⟩
    cases f with
    | inl f=>
        change (none : Option I)=some b at h
        cases h
    | inr u=>
        have hc : c=b := Option.some.inj h
        subst c
        apply Subtype.ext
        change Fin 1 at k
        change (⟨⟨b,.inr u⟩,(0 : Fin 1)⟩ : FamilySlot x)=⟨⟨b,.inr u⟩,k⟩
        exact congrArg (fun t : Fin 1=>(⟨⟨b,.inr u⟩,t⟩ : FamilySlot x))
          (Subsingleton.elim (0 : Fin 1) k)

private theorem marks86_card_to_natCard (A : Type*) (F : Fintype A) :
    @Fintype.card A F=Nat.card A := by
  let : Fintype A:=F
  exact (Nat.card_eq_fintype_card).symm

/-- The fiber multiplicity is the original factor degree; degree-zero
source colors remain factors even though their slot fiber is empty. -/
theorem familyFiberCount (x : CollisionFamilyIndex τ p d m) (f : FamilyFactor x) :
    Wick.fiberCount (familyColor x) f=familyDegree x f := by
  let E : {z : FamilySlot x //familyColor x z=f} ≃ Fin (familyDegree x f) := {
    toFun := fun z=>Eq.mp (congrArg (fun g : FamilyFactor x=>Fin (familyDegree x g)) z.property) z.val.2
    invFun := fun k=>⟨⟨f,k⟩,rfl⟩
    left_inv := by
      rintro ⟨⟨g,k⟩,h⟩
      change g=f at h
      cases h
      rfl
    right_inv := fun _=>rfl }
  calc
    _=Nat.card {z : FamilySlot x //familyColor x z=f} := by
      unfold Wick.fiberCount
      exact marks86_card_to_natCard _ _
    _=Nat.card (Fin (familyDegree x f)) := Nat.card_congr E
    _=_ := Nat.card_fin _

noncomputable def familyRetainedHermite (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏b,retainedHermite (τ b) (p b) (x b) (i b) (j b) v

noncomputable def familyHermite (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : FamilyFactor x,(sampleHermite d (familyDegree x f)).eval
    (v (familyCoordinate x i j f).1 (familyCoordinate x i j f).2)

theorem familyHermite_eq (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (v : Fin m → Fin d → ℝ) :
    familyHermite x i j v=familyRetainedHermite x i j v*
      (∏b,headHermite (τ b) (p b) (x b) (i b) (j b) v) := by
  unfold familyHermite
  rw [Fintype.prod_sigma]
  change (∏b,hermiteProduct (τ b) (p b) (x b) (i b) (j b) v)=_
  simp_rw [hermiteProduct_eq]
  rw [Finset.prod_mul_distrib]
  rfl

/-- Original group products at their SAME numerical coordinates. -/
theorem hermiteCopyProduct_some (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (b : I) (v : Fin m → Fin d → ℝ) :
    Wick.hermiteCopyProduct (familyColor x) (familyCoordinate x i j) (familyMark x) (some b) v=
      headHermite (τ b) (p b) (x b) (i b) (j b) v := by
  unfold Wick.hermiteCopyProduct
  simp_rw [familyFiberCount]
  rw [Fintype.prod_sigma]
  calc
    _=∏c : I,if c=b then headHermite (τ c) (p c) (x c) (i c) (j c) v else 1 := by
      apply Finset.prod_congr rfl
      intro c _
      rw [Fintype.prod_sum_type]
      by_cases hc : c=b
      · subst c
        simp [familyMark,familyCoordinate,familyDegree,headHermite,coordinate,degree]
      · simp [familyMark,hc]
    _=_ := by simp

theorem hermiteCopyProduct_none (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (v : Fin m → Fin d → ℝ) :
    Wick.hermiteCopyProduct (familyColor x) (familyCoordinate x i j) (familyMark x) none v=
      familyRetainedHermite x i j v := by
  unfold Wick.hermiteCopyProduct
  simp_rw [familyFiberCount]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro b _
  rw [Fintype.prod_sum_type]
  simp [familyMark,familyCoordinate,familyDegree,retainedHermite,coordinate,degree]

noncomputable def groupMean (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) : Option I → ℝ
  | none=>0
  | some b=>headMean (τ b) (p b) (x b) (i b) (j b)

noncomputable def centeredProduct (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  (∏b,(headHermite (τ b) (p b) (x b) (i b) (j b) v-
    headMean (τ b) (p b) (x b) (i b) (j b)))*familyRetainedHermite x i j v

theorem prod_markedHeads (f : Option I → ℝ) :
    (∏c∈markedHeads I,f c)=∏b : I,f (some b) := by
  unfold markedHeads
  exact Finset.prod_image (fun a _ b _ h=>Option.some.inj h)

theorem centeredProduct_eq_groups (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (v : Fin m → Fin d → ℝ) :
    centeredProduct x i j v=
      (∏c∈markedHeads I,
        (Wick.hermiteCopyProduct (familyColor x) (familyCoordinate x i j) (familyMark x) c v-
          groupMean x i j c))*
      (∏c∈(Finset.univ : Finset (Option I)) \ markedHeads I,
        Wick.hermiteCopyProduct (familyColor x) (familyCoordinate x i j) (familyMark x) c v) := by
  rw [prod_markedHeads,unmarkedHeads_eq_none]
  simp only [hermiteCopyProduct_some,hermiteCopyProduct_none,groupMean,
    Finset.prod_singleton,centeredProduct]

def familyValid (x : CollisionFamilyIndex τ p d m) (i j : I → Fin d) : Prop :=
  ∀b,valid (τ b) (p b) (i b) (j b) (x b)

noncomputable def familyCoefficient (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) : ℝ := ∏b,gatedCoefficient (τ b) (p b) (x b) (i b) (j b)

omit [Fintype I] in
theorem familyValid_head_ne (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (h : familyValid x i j) (b : I) :
    firstClose (τ b) (p b) (i b) (x b)  ≠  secondClose (τ b) (p b) (j b) (x b) :=
  valid_head_ne (τ b) (p b) (x b) (i b) (j b) (h b)

theorem familyCoefficient_eq_zero_of_not_valid (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (h : ¬familyValid x i j) : familyCoefficient x i j=0 := by
  change ¬(∀b,valid (τ b) (p b) (i b) (j b) (x b)) at h
  obtain ⟨b,hb⟩:=not_forall.mp h
  unfold familyCoefficient
  exact Finset.prod_eq_zero (Finset.mem_univ b) (by
    exact ite_eq_right hb)

/-- Every original coefficient and gate stays on its SAME atom. This is a
pointwise identity with the full random tail; no Gaussian mean is assumed. -/
theorem prod_collisionAtom_eq (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (v : Fin m → Fin d → ℝ) :
    (∏b,collisionAtom (τ b) (p b) (i b) (j b) (x b) v)=
      familyCoefficient x i j*centeredProduct x i j v := by
  simp_rw [collisionAtom_eq]
  simp only [familyCoefficient,centeredProduct,familyRetainedHermite,Finset.prod_mul_distrib]
  ring

theorem prod_collisionAtom_eq_groups (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (v : Fin m → Fin d → ℝ) :
    (∏b,collisionAtom (τ b) (p b) (i b) (j b) (x b) v)=
      familyCoefficient x i j*
        ((∏c∈markedHeads I,
          (Wick.hermiteCopyProduct (familyColor x) (familyCoordinate x i j) (familyMark x) c v-
            groupMean x i j c))*
        (∏c∈(Finset.univ : Finset (Option I)) \ markedHeads I,
          Wick.hermiteCopyProduct (familyColor x) (familyCoordinate x i j) (familyMark x) c v)) := by
  rw [prod_collisionAtom_eq,centeredProduct_eq_groups]

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Arrays

end

/-! ## `marked_head_wick` -/

section

/-! Exact partial centering of the four ORIGINAL H1 head colors in the
complete collision family. All source/path factors form one unmarked random
tail. Internal partial contractions are retained; no fresh-row premise. -/
open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead
open InitialWrapHermite Arrays WrapTelescope VerticalMPCollision

variable {d m : ℕ} {I : Type*} [Fintype I]
variable {τ : I → FramedShape} {p : I → ℝ[X]}

noncomputable local instance markedHead86PairingFintype
    {α ι : Type*} [Fintype α] (color : α → ι) : Fintype (Wick.Pairing color) :=
  Fintype.ofFinite _

private theorem sum_fintype_irrel {α : Type*} (F G : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α F) f =
      @Finset.sum α ℝ _ (@Finset.univ α G) f := by
  have h : F = G := Subsingleton.elim _ _
  cases h
  rfl

private theorem sum_fintype_congr {α : Type*} (F G : Fintype α)
    (f g : α → ℝ) (h : ∀ a, f a = g a) :
    @Finset.sum α ℝ _ (@Finset.univ α F) f =
      @Finset.sum α ℝ _ (@Finset.univ α G) g := by
  calc
    _ = @Finset.sum α ℝ _ (@Finset.univ α F) g :=
      Finset.sum_congr rfl (fun a _ => h a)
    _ = _ := sum_fintype_irrel F G g

/-- The array's centering is the PROVED actual mean on its genuine gate. -/
theorem integral_arrays_headHermite_eq_headMean (σ : FramedShape) (P : ℝ[X])
    (x : CollisionAtomIndex σ P d m) (i j : Fin d) (hx : Arrays.valid σ P i j x) :
    (∫ v : Fin m → Fin d → ℝ, Arrays.headHermite σ P x i j v ∂gaussianSample d m) =
      Arrays.headMean σ P x i j := by
  simp_rw [Arrays.headHermite_eq_headFour]
  exact integral_headFour_eq_headFourMean σ (Arrays.headData σ P x).1
    (Arrays.headData σ P x).2.2 (Arrays.firstClose σ P i x) (Arrays.secondClose σ P j x)
    (Arrays.valid_head_ne σ P x i j hx)

theorem groupMean_eq_actual_integral (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (hx : Arrays.familyValid x i j)
    (c : Option I) (hc : c ∈ Arrays.markedHeads I) :
    Arrays.groupMean x i j c =
      ∫ v : Fin m → Fin d → ℝ,
        Wick.hermiteCopyProduct (Arrays.familyColor x) (Arrays.familyCoordinate x i j)
          (Arrays.familyMark x) c v ∂gaussianSample d m := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc
  simp only [Arrays.groupMean , Arrays.hermiteCopyProduct_some]
  exact (integral_arrays_headHermite_eq_headMean (τ b) (p b) (x b) (i b) (j b) (hx b)).symm

/-- Only the marked heads are centered; the same full tail remains random. -/
theorem centeredProduct_eq_actual_groups (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (hx : Arrays.familyValid x i j) (v : Fin m → Fin d → ℝ) :
    Arrays.centeredProduct x i j v =
      (∏ c ∈ Arrays.markedHeads I,
        (Wick.hermiteCopyProduct (Arrays.familyColor x) (Arrays.familyCoordinate x i j)
          (Arrays.familyMark x) c v -
        ∫ w : Fin m → Fin d → ℝ,
          Wick.hermiteCopyProduct (Arrays.familyColor x) (Arrays.familyCoordinate x i j)
            (Arrays.familyMark x) c w ∂gaussianSample d m)) *
      (∏ c ∈ (Finset.univ : Finset (Option I)) \ Arrays.markedHeads I,
        Wick.hermiteCopyProduct (Arrays.familyColor x) (Arrays.familyCoordinate x i j)
          (Arrays.familyMark x) c v) := by
  rw [Arrays.centeredProduct_eq_groups]
  apply congrArg (fun z : ℝ => z *
    (∏ c ∈ (Finset.univ : Finset (Option I)) \ Arrays.markedHeads I,
      Wick.hermiteCopyProduct (Arrays.familyColor x) (Arrays.familyCoordinate x i j)
        (Arrays.familyMark x) c v))
  apply Finset.prod_congr rfl
  intro c hc
  rw [groupMean_eq_actual_integral x i j hx c hc]

/-- A direct specialization of the checked partial-centering Wick theorem
on the computed original factor/slot arrays. No pairing or mean callback. -/
theorem integral_centeredProduct_eq_surviving (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (hx : Arrays.familyValid x i j) :
    (∫ v : Fin m → Fin d → ℝ, Arrays.centeredProduct x i j v ∂gaussianSample d m) =
      ∑ P : Wick.Pairing (Arrays.familyColor x),
        if Wick.PreservesPartition
            (fun z => Arrays.familyCoordinate x i j (Arrays.familyColor x z)) P ∧
          Disjoint (Arrays.markedHeads I)
            (Wick.isolatedCopies (fun z => Arrays.familyMark x (Arrays.familyColor x z)) P)
        then (d : ℝ)⁻¹ ^ (Fintype.card (Arrays.FamilySlot x) / 2) else 0 := by
  have heq : Arrays.centeredProduct x i j =
      (fun v : Fin m → Fin d → ℝ =>
        (∏ c ∈ Arrays.markedHeads I,
          (Wick.hermiteCopyProduct (Arrays.familyColor x) (Arrays.familyCoordinate x i j)
            (Arrays.familyMark x) c v -
          ∫ w : Fin m → Fin d → ℝ,
            Wick.hermiteCopyProduct (Arrays.familyColor x) (Arrays.familyCoordinate x i j)
              (Arrays.familyMark x) c w ∂gaussianSample d m)) *
        (∏ c ∈ (Finset.univ : Finset (Option I)) \ Arrays.markedHeads I,
          Wick.hermiteCopyProduct (Arrays.familyColor x) (Arrays.familyCoordinate x i j)
            (Arrays.familyMark x) c v)) :=
    funext (centeredProduct_eq_actual_groups x i j hx)
  rw [heq]
  have h := Wick.integral_partially_centered_hermiteCopyProduct_eq_surviving
    (Arrays.familyColor x) (Arrays.familyCoordinate x i j) (Arrays.familyMark x)
    (Arrays.markedHeads I)
  have hsdiff :
      (letI : DecidableEq (Option I) := Classical.decEq (Option I)
       (Finset.univ : Finset (Option I)) \ Arrays.markedHeads I) =
        (Finset.univ : Finset (Option I)) \ Arrays.markedHeads I := by
    ext c
    simp only [Finset.mem_sdiff]
  rw [hsdiff] at h
  refine Eq.trans h ?_
  refine sum_fintype_congr _ (markedHead86PairingFintype (Arrays.familyColor x)) _
    (fun P : Wick.Pairing (Arrays.familyColor x) =>
      if Wick.PreservesPartition
          (fun z => Arrays.familyCoordinate x i j (Arrays.familyColor x z)) P ∧
        Disjoint (Arrays.markedHeads I)
          (Wick.isolatedCopies (fun z => Arrays.familyMark x (Arrays.familyColor x z)) P)
      then (d : ℝ)⁻¹ ^ (Fintype.card (Arrays.FamilySlot x) / 2) else 0) ?_
  intro P
  split_ifs <;> rfl

/-- The original scalar gates and coefficient signs remain on their own
actual atom. Invalid atoms vanish; no centering claim is made for them. -/
theorem integral_collisionFamily_product_eq_surviving (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ b : I, collisionAtom (τ b) (p b) (i b) (j b) (x b) v) ∂gaussianSample d m) =
      ∑ P : Wick.Pairing (Arrays.familyColor x),
        if Arrays.familyValid x i j ∧
          Wick.PreservesPartition
            (fun z => Arrays.familyCoordinate x i j (Arrays.familyColor x z)) P ∧
          Disjoint (Arrays.markedHeads I)
            (Wick.isolatedCopies (fun z => Arrays.familyMark x (Arrays.familyColor x z)) P)
        then Arrays.familyCoefficient x i j *
          (d : ℝ)⁻¹ ^ (Fintype.card (Arrays.FamilySlot x) / 2) else 0 := by
  simp_rw [Arrays.prod_collisionAtom_eq]
  rw [integral_const_mul]
  by_cases hx : Arrays.familyValid x i j
  · rw [integral_centeredProduct_eq_surviving x i j hx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P hP
    by_cases hp : Wick.PreservesPartition
        (fun z => Arrays.familyCoordinate x i j (Arrays.familyColor x z)) P ∧
        Disjoint (Arrays.markedHeads I)
          (Wick.isolatedCopies (fun z => Arrays.familyMark x (Arrays.familyColor x z)) P) <;>
      simp only [hx, true_and, hp, ite_true, ite_false, mul_zero]
  · rw [Arrays.familyCoefficient_eq_zero_of_not_valid x i j hx, zero_mul]
    simp only [hx, false_and, ite_false, Finset.sum_const_zero]

/-- The COMPLETE propagated compensated response, with the literal constant
and divX cutoffs. All copies remain inside the same Gaussian integral. -/
theorem integral_propagated_compensated_product_eq_marked_head_pairings
    (τ : I → FramedShape) (p : I → ℝ[X]) (i j : I → Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ b : I, aeval (offdiagLiftConstraint v) (p b)
        (compensatedWrapCollision (τ b) v) (i b) (j b)) ∂gaussianSample d m) =
      ∑ x : CollisionFamilyIndex τ p d m,
        ∑ P : Wick.Pairing (Arrays.familyColor x),
          if Arrays.familyValid x i j ∧
            Wick.PreservesPartition
              (fun z => Arrays.familyCoordinate x i j (Arrays.familyColor x z)) P ∧
            Disjoint (Arrays.markedHeads I)
              (Wick.isolatedCopies (fun z => Arrays.familyMark x (Arrays.familyColor x z)) P)
          then Arrays.familyCoefficient x i j *
            (d : ℝ)⁻¹ ^ (Fintype.card (Arrays.FamilySlot x) / 2) else 0 := by
  rw [integral_propagated_compensated_product_eq_collision_family]
  apply Finset.sum_congr rfl
  intro x hx
  exact integral_collisionFamily_product_eq_surviving x i j

/-- Each four-slot marked head has an actual escaping mate. Internal
partial pairings remain allowed, and no condition is placed on the None tail. -/
theorem marked_head_has_escaping_slot (x : CollisionFamilyIndex τ p d m)
    (P : Wick.Pairing (Arrays.familyColor x))
    (h : Disjoint (Arrays.markedHeads I)
      (Wick.isolatedCopies (fun z => Arrays.familyMark x (Arrays.familyColor x z)) P))
    (b : I) : ∃ z : Arrays.FamilySlot x,
      Arrays.familyMark x (Arrays.familyColor x z) = some b ∧
        Arrays.familyMark x (Arrays.familyColor x (P.val z))  ≠  some b := by
  by_contra hn
  have hi : Wick.CopyIsolated (fun z => Arrays.familyMark x (Arrays.familyColor x z)) P
      (some b) := by
    intro z hz
    by_contra hneq
    exact hn ⟨z,hz,hneq⟩
  exact Finset.disjoint_left.mp h (Arrays.mem_markedHeads_some b)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead

end
