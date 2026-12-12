import graph.offdiag.schur.retained.insertion_lift_transfer
import graph.offdiag.schur.polynomial.source_diagonal_scalar_probability
import graph.offdiag.schur.original.root_receiver_alphabet
import graph.trace.overlap
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.offdiag.schur.endpoint.physical
import graph.offdiag.schur.source.ordinary_source_budget
import graph.offdiag.schur.mixed.copy_connectivity
import graph.offdiag.schur.endpoint.pt_count

/-!
# Lift

This module collects the following parts, each in its own section:

- `lift_rectangle_family`: The literal retained lift, not a collision surrogate: two unrestricted Gram paths, one signed dense middle projector, and the SAME original source. Polynomial mode coefficients form their genuine rect
- `lift_component_recoloring`: Actual fixed-P palettes of the strict retained-lift rectangle. All outer arms are one distinguished arm; each original B/source arm has its own address. Components are COMPUTED from the original P mat
- `lift_physical_chart`: A bare SLOT chart, never a color/raw-pairing equivalence to an H2 output surrogate. A keeps its original two output H1 colors. B has its literal scalar-H2 middle factor and original source/inner walk.
-/

/-! ## `lift_rectangle_family` -/

section

/-! The literal retained lift, not a collision surrogate: two unrestricted
Gram paths, one signed dense middle projector, and the SAME original
source. Polynomial mode coefficients form their genuine rectangle. -/
open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift
open GramRankOne InitialWrapHermite ProperRecursion VerticalRootPairGramWick
open SourceEnergy SourceEnergy.Combination SourceSchurBudget
open VerticalRootPairWick.OriginalSourceOpening
variable {d m : ℕ}

abbrev PathData (τ : FramedShape) (r s d m : ℕ) :=
  (Fin (r+1) → Fin m) × (Fin (s+1) → Fin m) ×
    (Fin r → Fin d×Fin d) × Fin d × Fin d × (Fin s → Fin d×Fin d) ×
      (Fin τ.squares ↪ Fin m) × (Fin (τ.interior+2) ↪ Fin d)

abbrev Factor (τ : FramedShape) (r s : ℕ) :=
  Fin 2 ⊕ (GramTraceFactor r ⊕ (Fin 2 ⊕ SchurSourceFactor τ s))

def degree (τ : FramedShape) (r s : ℕ) : Factor τ r s → ℕ :=
  Sum.elim (fun _=>1) (Sum.elim (fun _=>1) (Sum.elim (fun _=>2) (schurSourceDegree τ s)))

def coordinate (τ : FramedShape) {r s : ℕ} (x : PathData τ r s d m)
    (i j : Fin d) : Factor τ r s → Fin m×Fin d :=
  match x with
  | (A,B,D,c,c',E,S,C) =>
    Sum.elim (fun u=>(A 0,if u=0 then i else j))
      (Sum.elim (gramTraceCoordinate (pathLabels A D))
        (Sum.elim (fun u=>if u=0 then (A (Fin.last r),c) else (B 0,c'))
          (schurSourceCoordinate τ S C B E)))

def Valid (τ : FramedShape) {r s : ℕ} (x : PathData τ r s d m) (i j : Fin d) : Prop :=
  match x with
  | (_A,_B,D,_c,_c',E,_S,_C) =>
    i ≠ j ∧ (∀e,(D e).1 ≠ (D e).2) ∧ ∀e,(E e).1 ≠ (E e).2

noncomputable def middleWeight (τ : FramedShape) {r s : ℕ} (x : PathData τ r s d m) : ℝ :=
  match x with | (_,_,_,c,c',_,_,_) => traceFreeDiagonalWeight c c'

noncomputable def hermiteProduct (τ : FramedShape) {r s : ℕ}
    (x : PathData τ r s d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : Factor τ r s,(sampleHermite d (degree τ r s f)).eval (v (coordinate τ x i j f).1 (coordinate τ x i j f).2)

noncomputable def monomial (τ : FramedShape) {r s : ℕ}
    (x : PathData τ r s d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  match x with
  | (A,B,D,c,c',E,S,C) =>
    (v (A 0) i*v (A 0) j)*gramTraceMonomial v (pathLabels A D)*
      (sampleHermite d 2).eval (v (A (Fin.last r)) c)*
      (sampleHermite d 2).eval (v (B 0) c')*
      gramTraceMonomial v (pathLabels B E)*sourceColumnScalar τ v (B (Fin.last s)) S C

theorem hermiteProduct_eq_monomial (τ : FramedShape) {r s : ℕ}
    (x : PathData τ r s d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    hermiteProduct τ x i j v=monomial τ x i j v := by
  rcases x with ⟨A,B,D,c,c',E,S,C⟩
  unfold hermiteProduct
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [degree,coordinate,Sum.elim_inl,Sum.elim_inr,sampleHermite_one,Polynomial.eval_X]
  rw [Fin.prod_univ_two,Fin.prod_univ_two,schurSourceMonomial_factor]
  simp only [ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false]
  unfold monomial sourceColumnScalar gramTraceMonomial
  ring

/-- Both H2 colors contribute TWO actual slots; coinciding labels do
not merge these factors or alter the Gaussian degree normalization. -/
theorem degree_sum (τ : FramedShape) (r s : ℕ) :
    (∑f : Factor τ r s,degree τ r s f)=
      (∑q : Fin τ.squares,∑c : Fin (τ.interior+2),τ.edge q c)+8+4*(r+s) := by
  simp only [Factor,degree,SchurSourceFactor,schurSourceDegree,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Fintype.card_prod,nsmul_eq_mul,Nat.cast_id]
  omega

noncomputable def pathAtom (τ : FramedShape) {r s : ℕ}
    (x : PathData τ r s d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  if Valid τ x i j then middleWeight τ x*hermiteProduct τ x i j v else 0

noncomputable def retainedPower (v : Fin m → Fin d → ℝ) (τ : FramedShape) (r s : ℕ) : Mat d :=
  offdiagLift v ((offdiagGram v)^r*ᵥ
    ((traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*ᵥ
      ((offdiagGram v)^s*ᵥconstraintMap v (τ.toShape.matrix v))))

noncomputable def sourceRetainedLift (v : Fin m → Fin d → ℝ) (τ : FramedShape)
    (p : ℝ[X]) : Mat d :=
  offdiagLift v ((aeval (offdiagGram v) p)*ᵥ(traceFreeDiagonalCoordinates v*ᵥsourceVector v τ p))

private theorem retained91_lift_entry (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (i j : Fin d) :
    offdiagLift v w i j=if i=j then 0 else ∑a : Fin m,(v a i*v a j)*w a := by
  rw [offdiagLift_eq_sum]
  by_cases hij : i=j
  · simp [Matrix.sum_apply,Matrix.smul_apply,offdiagFeature,offdiagProjection_apply,
      SeedAlgebra.seedOffDiag,hij]
  · simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,offdiagFeature,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,ite_eq_right hij,vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring

private theorem retained91_two_walk_sum (G M : Mat m) (f h : Fin m → ℝ) (r s : ℕ) :
    (∑A : Fin (r+1) → Fin m,∑B : Fin (s+1) → Fin m,
      f (A 0)*(∏e : Fin r,G (A e.castSucc) (A e.succ))*M (A (Fin.last r)) (B 0)*
        (∏e : Fin s,G (B e.castSucc) (B e.succ))*h (B (Fin.last s)))=
      ∑a : Fin m,f a*((G^r*ᵥ(M*ᵥ(G^s*ᵥh))) a) := by
  have hi (a : Fin m) := matrix_open_walk_sum G (fun b=>M a b) h s
  calc
    _=∑A : Fin (r+1) → Fin m,f (A 0)*(∏e : Fin r,G (A e.castSucc) (A e.succ))*
        (∑B : Fin (s+1) → Fin m,M (A (Fin.last r)) (B 0)*
          (∏e : Fin s,G (B e.castSucc) (B e.succ))*h (B (Fin.last s))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro B _
      ring
    _=∑A : Fin (r+1) → Fin m,f (A 0)*(∏e : Fin r,G (A e.castSucc) (A e.succ))*
        ((M*ᵥ(G^s*ᵥh)) (A (Fin.last r))) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [hi]
      rfl
    _=_ := matrix_open_walk_sum G f (M*ᵥ(G^s*ᵥh)) r

private theorem retained91_source_dict {A B V : Type*} [AddCommMonoid V]
    {FA GA : Fintype A} {FB GB : Fintype B} (f : A → B → V) (t : V)
    (h : t=∑a∈@Finset.univ A FA,∑b∈@Finset.univ B FB,f a b) :
    t=∑a∈@Finset.univ A GA,∑b∈@Finset.univ B GB,f a b := by
  have ha : FA=GA := Subsingleton.elim _ _
  have hb : FB=GB := Subsingleton.elim _ _
  cases ha
  cases hb
  exact h

private theorem retained91_six_sum_order {A B C D E F : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    (f : A → B → C → D → E → F → ℝ) :
    (∑a,∑b,∑c,∑d,∑e,∑z,f a b c d e z)=
      ∑z,∑d,∑e,∑c,∑a,∑b,f a b c d e z := by
  let e : (A×B×C×D×E×F) ≃ (F×D×E×C×A×B) := {
    toFun := fun ⟨a,b,c,d,e,z⟩=>⟨z,d,e,c,a,b⟩
    invFun := fun ⟨z,d,e,c,a,b⟩=>⟨a,b,c,d,e,z⟩
    left_inv := by rintro ⟨a,b,c,d,e,z⟩; rfl
    right_inv := by rintro ⟨z,d,e,c,a,b⟩; rfl }
  have h := e.symm.sum_comp (fun x : A×B×C×D×E×F=>
    f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
  have hm (z : F) (d : D) (e' : E) (c : C) (a : A) (b : B) :
      e.symm (z,d,e',c,a,b)=(a,b,c,d,e',z) := rfl
  simpa only [Fintype.sum_prod_type,hm] using h.symm

private theorem retained91_constraint_source (τ : FramedShape) (v : Fin m → Fin d → ℝ) (a : Fin m) :
    constraintMap v (τ.toShape.matrix v) a=
      ∑S : Fin τ.squares ↪ Fin m,∑C : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v a S C := by
  have hh := WrapProductBridge.constraint_graph_labeling_sum τ.toShape v a
  have hleft : τ.toShape.left=(0 : Fin (τ.interior+2)) := Fin.ext rfl
  have hright : τ.toShape.right=(1 : Fin (τ.interior+2)) := by
    apply Fin.ext
    change 1=1%(τ.interior+2)
    rw [Nat.mod_eq_of_lt (by omega)]
  simp only [hleft,hright] at hh
  exact retained91_source_dict
    (fun (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)=>
      sourceColumnScalar τ v a S C) _ hh

/-- The genuine dense-middle power word has two independent unrestricted
sample paths. Only the original proper Gram-coordinate pairs are gated. -/
theorem retainedPower_entry_eq_paths (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (τ : FramedShape) (r s : ℕ) (i j : Fin d) :
    retainedPower v τ r s i j=∑x : PathData τ r s d m,pathAtom τ x i j v := by
  rw [retainedPower,retained91_lift_entry]
  by_cases hij : i=j
  · subst j
    simp [pathAtom,Valid,PathData]
  · rw [ite_eq_right hij,←retained91_two_walk_sum]
    have hp (n : ℕ) (A : Fin (n+1) → Fin m) :
        (∏e : Fin n,offdiagGram v (A e.castSucc) (A e.succ))=
          ∑D : Fin n → Fin d×Fin d,
            if ∀e,(D e).1 ≠ (D e).2 then gramTraceMonomial v (pathLabels A D) else 0 :=
      product_offdiagGram_entries v (fun e : Fin n=>(A e.castSucc,A e.succ))
    simp_rw [hp,traceFree_middle_kernel_entry_eq_signed_hermites hd,retained91_constraint_source]
    simp only [PathData,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro B _
    rw [retained91_six_sum_order]
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro c' _
    apply Finset.sum_congr rfl
    intro E _
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro C _
    by_cases hD : ∀e : Fin r,(D e).1 ≠ (D e).2
    · by_cases hE : ∀e : Fin s,(E e).1 ≠ (E e).2
      · have hv : Valid τ (A,B,D,c,c',E,S,C) i j := ⟨hij,hD,hE⟩
        rw [ite_eq_left hD,ite_eq_left hE,pathAtom,ite_eq_left hv,hermiteProduct_eq_monomial]
        dsimp only [middleWeight,monomial]
        ring
      · simp [pathAtom,Valid,hE]
    · simp [pathAtom,Valid,hD]

/-- This is the true polynomial RECTANGLE p[r]*p[s], including its two
constant modes. It is never replaced here by an insertion triangle. -/
theorem sourceRetainedLift_eq_sum_powers (v : Fin m → Fin d → ℝ) (τ : FramedShape) (p : ℝ[X]) :
    sourceRetainedLift v τ p=
      ∑r∈Finset.range (p.natDegree+1),∑s∈Finset.range (p.natDegree+1),
        (p.coeff r*p.coeff s) • retainedPower v τ r s := by
  have hc : traceFreeDiagonalCoordinates v*ᵥsourceVector v τ p=
      (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*ᵥ
        ((aeval (offdiagGram v) p)*ᵥconstraintMap v (τ.toShape.matrix v)) := by
    unfold sourceVector
    exact Matrix.mulVec_mulVec _ _ _
  unfold sourceRetainedLift
  rw [hc]
  simp only [Polynomial.aeval_eq_sum_range,Matrix.sum_mulVec,Matrix.smul_mulVec,
    Matrix.mulVec_sum,Matrix.mulVec_smul,map_sum,map_smul,Finset.smul_sum,smul_smul,retainedPower]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  rw [mul_comm (p.coeff s) (p.coeff r)]

theorem sourceRetainedLift_entry_eq_rectangle_family (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (τ : FramedShape) (p : ℝ[X]) (i j : Fin d) :
    sourceRetainedLift v τ p i j=
      ∑r∈Finset.range (p.natDegree+1),∑s∈Finset.range (p.natDegree+1),
        ∑x : PathData τ r s d m,(p.coeff r*p.coeff s)*pathAtom τ x i j v := by
  rw [sourceRetainedLift_eq_sum_powers]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    retainedPower_entry_eq_paths hd,Finset.mul_sum]

/-- The actual H is expanded ONCE, with its original signed coefficients.
No new source family or coefficient budget is substituted. -/
theorem polynomialSourceRetainedLift_eq_original_source_sum
    (H : FramedCombination) (p : ℝ[X]) (v : Fin m → Fin d → ℝ) :
    polynomialSourceRetainedLift H p v=
      ∑τ : H.support,H τ.val • sourceRetainedLift v τ.val p := by
  unfold polynomialSourceRetainedLift
  rw [combinationVector_eq_original_source_sum]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,map_sum,map_smul,sourceRetainedLift]

/-- Directly consumable by the ACTUAL retained-lift event: complete
finite sums, original H/S/C, two independent polynomial caps, signed
middle projector and distinct H2 colors are all retained literally. -/
theorem polynomialSourceRetainedLift_entry_eq_rectangle_family (hd : d ≠ 0)
    (H : FramedCombination) (p : ℝ[X]) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    polynomialSourceRetainedLift H p v i j=
      ∑τ : H.support,H τ.val*
        (∑r∈Finset.range (p.natDegree+1),∑s∈Finset.range (p.natDegree+1),
          ∑x : PathData τ.val r s d m,(p.coeff r*p.coeff s)*pathAtom τ.val x i j v) := by
  rw [polynomialSourceRetainedLift_eq_original_source_sum]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    sourceRetainedLift_entry_eq_rectangle_family hd]

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift

end

/-! ## `lift_component_recoloring` -/

section

/-! Actual fixed-P palettes of the strict retained-lift rectangle.
All outer arms are one distinguished arm; each original B/source arm
has its own address. Components are COMPUTED from the original P mates.
No physical Euler/connectivity or numerical freshness is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.ComponentPalette
open InitialWrapHermite GramRankOne OriginalEstimatesProof
variable {K d m : ℕ}

abbrev Data (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (d m : ℕ) :=
  ∀b,RetainedLift.PathData (τ b) (r b) (s b) d m
abbrev Factor (τ : Fin K → FramedShape) (r s : Fin K → ℕ) :=
  Σb,RetainedLift.Factor (τ b) (r b) (s b)
def degree (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (f : Factor τ r s) : ℕ :=
  RetainedLift.degree (τ f.1) (r f.1) (s f.1) f.2
abbrev Slot (τ : Fin K → FramedShape) (r s : Fin K → ℕ) := GlobalSlots (degree τ r s)
abbrev RawPairing (τ : Fin K → FramedShape) (r s : Fin K → ℕ) :=
  Wick.Pairing (fun z : Slot τ r s=>z.1)
abbrev Arm (K : ℕ) := Option (Fin K)

def factorArm (τ : Fin K → FramedShape) (r s : Fin K → ℕ) : Factor τ r s → Arm K
  | ⟨_,.inl _⟩ => none
  | ⟨_,.inr (.inl _)⟩ => none
  | ⟨b,.inr (.inr (.inl u))⟩ => if u=0 then none else some b
  | ⟨b,.inr (.inr (.inr _))⟩ => some b

def armSetoid (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) : Setoid (Arm K) :=
  Relation.EqvGen.setoid (fun a b=>∃z : Slot τ r s,
    factorArm τ r s (P.val z).1=a ∧ factorArm τ r s z.1=b)
abbrev Component (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (P : RawPairing τ r s) :=
  Quotient (armSetoid τ r s P)
def armClass (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (a : Arm K) : Component τ r s P := Quotient.mk _ a

theorem armClass_mate (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (z : Slot τ r s) :
    armClass τ r s P (factorArm τ r s (P.val z).1)=armClass τ r s P (factorArm τ r s z.1) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨z,rfl,rfl⟩)

def coordinate (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (y : Data τ r s d m) (i : Fin K → Fin d) (f : Factor τ r s) : Fin m×Fin d :=
  RetainedLift.coordinate (τ f.1) (y f.1) (i f.1) (i (nextIndex f.1)) f.2

structure SameRawLabels (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (d m : ℕ) where
  data : Data τ r s d m
  query : Fin K → Fin d
  valid : ∀b,RetainedLift.Valid (τ b) (data b) (query b) (query (nextIndex b))
  preserving : ∀z : Slot τ r s,coordinate τ r s data query (P.val z).1=coordinate τ r s data query z.1

@[ext] theorem SameRawLabels.ext {τ : Fin K → FramedShape} {r s : Fin K → ℕ}
    {P : RawPairing τ r s} {X Y : SameRawLabels τ r s P d m}
    (hy : X.data=Y.data) (hi : X.query=Y.query) : X=Y := by
  cases X;cases Y;cases hy;cases hi;rfl

noncomputable instance sameRawLabelsFintype {τ : Fin K → FramedShape} {r s : Fin K → ℕ}
    {P : RawPairing τ r s} : Fintype (SameRawLabels τ r s P d m) :=
  Fintype.ofInjective (fun X=>(X.data,X.query))
    (fun _ _ h=>SameRawLabels.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Samples, source S, outer A coordinates and the left middle color
are unchanged. ALL inner B coordinates and the original C embedding
are recolored together; no forbidden coincidence is introduced. -/
noncomputable def recolorPath {τ : FramedShape} {r s : ℕ}
    (π : Equiv.Perm (Fin d)) : RetainedLift.PathData τ r s d m → RetainedLift.PathData τ r s d m
  | (A,B,D,c,c',E,S,C) =>
      (A,B,D,c,π c',(fun e=>(π (E e).1,π (E e).2)),S,C.trans π.toEmbedding)

theorem recolorPath_symm {τ : FramedShape} {r s : ℕ}
    (π : Equiv.Perm (Fin d)) (x : RetainedLift.PathData τ r s d m) :
    recolorPath π.symm (recolorPath π x)=x := by
  rcases x with ⟨A,B,D,c,c',E,S,C⟩
  have hE : (fun e=>(π.symm (π (E e).1),π.symm (π (E e).2)))=E := by
    funext e
    simp only [Equiv.symm_apply_apply,Prod.mk.eta]
  have hC : (C.trans π.toEmbedding).trans π.symm.toEmbedding=C := by
    apply Function.Embedding.ext
    intro a
    exact π.symm_apply_apply (C a)
  simp only [recolorPath,Equiv.symm_apply_apply,hC]

theorem valid_recolorPath_iff {τ : FramedShape} {r s : ℕ}
    (π : Equiv.Perm (Fin d)) (x : RetainedLift.PathData τ r s d m) (i j : Fin d) :
    RetainedLift.Valid τ (recolorPath π x) i j  ↔  RetainedLift.Valid τ x i j := by
  rcases x with ⟨A,B,D,c,c',E,S,C⟩
  simp only [recolorPath,RetainedLift.Valid,π.injective.ne_iff]

noncomputable def recolorData (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P) (π : Equiv.Perm (Fin d))
    (y : Data τ r s d m) : Data τ r s d m :=
  fun b=>if armClass τ r s P (some b)=g then recolorPath π (y b) else y b

/-- The SAME component is used at both ends of every actual P mate.
This is the computed compatibility needed for a genuine palette action. -/
theorem coordinate_recolor (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P)
    (hg : g ≠ armClass τ r s P none) (π : Equiv.Perm (Fin d))
    (y : Data τ r s d m) (i : Fin K → Fin d) (f : Factor τ r s) :
    coordinate τ r s (recolorData τ r s P g π y) i f=
      ((coordinate τ r s y i f).1,
        if armClass τ r s P (factorArm τ r s f)=g then π (coordinate τ r s y i f).2
        else (coordinate τ r s y i f).2) := by
  have hn : armClass τ r s P none ≠ g := hg.symm
  rcases f with ⟨b,f⟩
  rcases hy : y b with ⟨A,B,D,c,c',E,S,C⟩
  by_cases hb : armClass τ r s P (some b)=g
  all_goals
    cases f with
    | inl u => simp [coordinate,recolorData,hb,hy,recolorPath,RetainedLift.coordinate,factorArm,hn]
    | inr f => cases f with
      | inl e => simp [coordinate,recolorData,hb,hy,recolorPath,RetainedLift.coordinate,factorArm,hn]
      | inr f => cases f with
        | inl u => fin_cases u <;>
            simp [coordinate,recolorData,hb,hy,recolorPath,RetainedLift.coordinate,factorArm,hn]
        | inr f =>
            rcases f with (⟨q,t⟩|u)|⟨e,u⟩
            all_goals simp [coordinate,recolorData,hb,hy,recolorPath,RetainedLift.coordinate,
              factorArm,schurSourceCoordinate,gramTraceCoordinate,VerticalRootPairGramWick.pathLabels] <;> split_ifs <;> rfl

noncomputable def recolorLabels (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P) (hg : g ≠ armClass τ r s P none)
    (π : Equiv.Perm (Fin d)) (X : SameRawLabels τ r s P d m) : SameRawLabels τ r s P d m where
  data := recolorData τ r s P g π X.data
  query := X.query
  valid := by
    intro b
    by_cases hb : armClass τ r s P (some b)=g
    · simpa only [recolorData,hb,ite_true] using
        (valid_recolorPath_iff π (X.data b) (X.query b) (X.query (nextIndex b))).mpr (X.valid b)
    · simpa only [recolorData,hb,ite_false] using X.valid b
  preserving := by
    intro z
    rw [coordinate_recolor τ r s P g hg,coordinate_recolor τ r s P g hg,
      armClass_mate,X.preserving z]

noncomputable def recolorEquiv (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P) (hg : g ≠ armClass τ r s P none)
    (π : Equiv.Perm (Fin d)) : Equiv.Perm (SameRawLabels τ r s P d m) where
  toFun := recolorLabels τ r s P g hg π
  invFun := recolorLabels τ r s P g hg π.symm
  left_inv X := by
    refine SameRawLabels.ext (X:=recolorLabels τ r s P g hg π.symm
      (recolorLabels τ r s P g hg π X)) (Y:=X) ?_ rfl
    funext b
    by_cases hb : armClass τ r s P (some b)=g
    · simpa only [recolorLabels,recolorData,hb,ite_true] using recolorPath_symm π (X.data b)
    · simp only [recolorLabels,recolorData,hb,ite_false]
  right_inv X := by
    refine SameRawLabels.ext (X:=recolorLabels τ r s P g hg π
      (recolorLabels τ r s P g hg π.symm X)) (Y:=X) ?_ rfl
    funext b
    by_cases hb : armClass τ r s P (some b)=g
    · simpa only [recolorLabels,recolorData,hb,ite_true,Equiv.symm_symm] using
        recolorPath_symm π.symm (X.data b)
    · simp only [recolorLabels,recolorData,hb,ite_false]

def leftMiddle {τ : Fin K → FramedShape} {r s : Fin K → ℕ} {P : RawPairing τ r s}
    (X : SameRawLabels τ r s P d m) (b : Fin K) : Fin d := (X.data b).2.2.2.1
def rightMiddle {τ : Fin K → FramedShape} {r s : Fin K → ℕ} {P : RawPairing τ r s}
    (X : SameRawLabels τ r s P d m) (b : Fin K) : Fin d := (X.data b).2.2.2.2.1

@[simp] theorem recolorEquiv_query (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P) (hg : g ≠ armClass τ r s P none)
    (π : Equiv.Perm (Fin d)) (X : SameRawLabels τ r s P d m) :
    (recolorEquiv τ r s P g hg π X).query=X.query := rfl

@[simp] theorem recolorEquiv_leftMiddle (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P) (hg : g ≠ armClass τ r s P none)
    (π : Equiv.Perm (Fin d)) (X : SameRawLabels τ r s P d m) (b : Fin K) :
    leftMiddle (recolorEquiv τ r s P g hg π X) b=leftMiddle X b := by
  rcases hy : X.data b with ⟨A,B,D,c,c',E,S,C⟩
  by_cases hb : armClass τ r s P (some b)=g <;>
    simp [leftMiddle,recolorEquiv,recolorLabels,recolorData,hb,hy,recolorPath]

@[simp] theorem recolorEquiv_rightMiddle (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P) (hg : g ≠ armClass τ r s P none)
    (π : Equiv.Perm (Fin d)) (X : SameRawLabels τ r s P d m) (b : Fin K) :
    rightMiddle (recolorEquiv τ r s P g hg π X) b=
      if armClass τ r s P (some b)=g then π (rightMiddle X b) else rightMiddle X b := by
  rcases hy : X.data b with ⟨A,B,D,c,c',E,S,C⟩
  by_cases hb : armClass τ r s P (some b)=g <;>
    simp [rightMiddle,recolorEquiv,recolorLabels,recolorData,hb,hy,recolorPath]

theorem recolor_sum_comp (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : RawPairing τ r s) (g : Component τ r s P) (hg : g ≠ armClass τ r s P none)
    (π : Equiv.Perm (Fin d)) (f : SameRawLabels τ r s P d m → ℝ) :
    (∑X,f (recolorEquiv τ r s P g hg π X))=∑X,f X :=
  Equiv.sum_comp (recolorEquiv τ r s P g hg π) f

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.ComponentPalette

end

/-! ## `lift_physical_chart` -/

section

/-! A bare SLOT chart, never a color/raw-pairing equivalence to an H2
output surrogate. A keeps its original two output H1 colors. B has its
literal scalar-H2 middle factor and original source/inner walk. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingEdges
variable {K : ℕ}

abbrev Slot (τ : Fin K → FramedShape) (r s : Fin K → ℕ) := ComponentPalette.Slot τ r s
abbrev BSlot (τ : Fin K → FramedShape) (s : Fin K → ℕ) :=
  GlobalSlots (SchurSourcePhysical.sectorDegree τ s (fun _=>0))
abbrev Row (τ : Fin K → FramedShape) (r s : Fin K → ℕ) := SchurEndpointPhysical.Row r ⊕ SchurSourcePhysical.Row τ s
abbrev ACircle (r : Fin K → ℕ) := VerticalRootPairGramWick.GramCircles r ⊕ (Fin K ⊕ Fin K)
abbrev Circle (τ : Fin K → FramedShape) (r s : Fin K → ℕ) := ACircle r ⊕ SchurSourcePhysical.Circle τ s

def splitSlotEquiv (τ : Fin K → FramedShape) (r s : Fin K → ℕ) :
    Slot τ r s ≃ SchurEndpointPhysical.Slot r ⊕ BSlot τ s where
  toFun
    | ⟨⟨b,.inl u⟩,_⟩ => .inl (SchurEndpointPhysical.endpointSlot r b 0 u)
    | ⟨⟨b,.inr (.inl e)⟩,v⟩ => .inl ⟨.inl ⟨b,e⟩,v⟩
    | ⟨⟨b,.inr (.inr (.inl u))⟩,v⟩ =>
        if u=0 then .inl (SchurEndpointPhysical.endpointSlot r b 1 v) else .inr ⟨.inr b,v⟩
    | ⟨⟨b,.inr (.inr (.inr f))⟩,v⟩ => .inr ⟨.inl ⟨b,f⟩,v⟩
  invFun
    | .inl ⟨.inl ⟨b,e⟩,v⟩ => ⟨⟨b,.inr (.inl e)⟩,v⟩
    | .inl ⟨.inr (b,t),v⟩ =>
        if t=0 then ⟨⟨b,.inl v⟩,⟨0,by change 0 < 1;omega⟩⟩
        else ⟨⟨b,.inr (.inr (.inl 0))⟩,v⟩
    | .inr ⟨.inr b,v⟩ => ⟨⟨b,.inr (.inr (.inl 1))⟩,v⟩
    | .inr ⟨.inl ⟨b,f⟩,v⟩ => ⟨⟨b,.inr (.inr (.inr f))⟩,v⟩
  left_inv z := by
    rcases z with ⟨⟨b,u|f⟩,v⟩
    · change Fin 1 at v
      have hv : v=0 := Subsingleton.elim _ _
      subst v
      rfl
    · rcases f with e|(u|f)
      · rfl
      · fin_cases u <;> rfl
      · rfl
  right_inv z := by
    rcases z with ⟨f,v⟩|⟨f,v⟩
    · rcases f with ⟨b,e⟩|⟨b,t⟩
      · rfl
      · fin_cases t <;> rfl
    · rcases f with ⟨b,f⟩|b <;> rfl

noncomputable def aCircle (r : Fin K → ℕ) : SchurEndpointPhysical.Slot r → ACircle r
  | ⟨.inl ⟨b,e,u⟩,_⟩ => .inl ⟨b,e,((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).symm u).2⟩
  | ⟨.inr (b,t),v⟩ => if t=0 then .inr (.inr (if v=(0 : Fin 2) then b else nextIndex b)) else .inr (.inl b)

def slotRow (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (z : Slot τ r s) : Row τ r s :=
  Sum.elim (fun a=>.inl (SchurEndpointPhysical.slotRow r a)) (fun b=>.inr (SchurSourcePhysical.factorRow τ s b.1)) (splitSlotEquiv τ r s z)
noncomputable def slotCircle (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (z : Slot τ r s) : Circle τ r s :=
  Sum.elim (fun a=>.inl (aCircle r a)) (fun b=>.inr (SchurSourcePhysical.factorCircle τ s b.1)) (splitSlotEquiv τ r s z)

def rowLabel {d m : ℕ} (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (y : ComponentPalette.Data τ r s d m) : Row τ r s → Fin m
  | .inl ⟨b,q⟩ => (y b).1 q
  | .inr (.inl ⟨b,q⟩) => (y b).2.2.2.2.2.2.1 q
  | .inr (.inr ⟨b,q⟩) => (y b).2.1 q
def circleLabel {d m : ℕ} (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (y : ComponentPalette.Data τ r s d m) (i : Fin K → Fin d) : Circle τ r s → Fin d
  | .inl (.inl ⟨b,e,u⟩) => if u=0 then ((y b).2.2.1 e).1 else ((y b).2.2.1 e).2
  | .inl (.inr (.inl b)) => (y b).2.2.2.1
  | .inl (.inr (.inr b)) => i b
  | .inr (.inl ⟨b,c⟩) => (y b).2.2.2.2.2.2.2 c
  | .inr (.inr (.inl ⟨b,e,u⟩)) => if u=0 then ((y b).2.2.2.2.2.1 e).1 else ((y b).2.2.2.2.2.1 e).2
  | .inr (.inr (.inr b)) => (y b).2.2.2.2.1

-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false in
theorem labels_factor {d m : ℕ} (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (y : ComponentPalette.Data τ r s d m) (i : Fin K → Fin d) (z : Slot τ r s) :
    (rowLabel τ r s y (slotRow τ r s z),circleLabel τ r s y i (slotCircle τ r s z))=
      ComponentPalette.coordinate τ r s y i z.1 := by
  rcases z with ⟨⟨b,f⟩,v⟩
  rcases hy : y b with ⟨A,B,D,c,c',E,S,C⟩
  rcases f with u|⟨e,u⟩|u|(⟨q,t⟩|u)|⟨e,u⟩
  all_goals try
    change Fin 1 at v
    have hv : v=0:=Subsingleton.elim _ _
    subst v
  all_goals try change Fin 2 at v
  all_goals try fin_cases u
  all_goals simp only [slotRow,slotCircle,splitSlotEquiv,rowLabel,circleLabel,aCircle,
    SchurEndpointPhysical.endpointSlot,SchurEndpointPhysical.slotRow,SchurEndpointPhysical.factorRow,
    SchurSourcePhysical.factorRow,SchurSourcePhysical.factorCircle,
    ComponentPalette.coordinate,RetainedLift.coordinate,hy,schurSourceCoordinate,
    gramTraceCoordinate,VerticalRootPairGramWick.pathLabels,finProdFinEquiv,
    Equiv.coe_fn_mk,Equiv.symm_mk,Sum.elim_inl,Sum.elim_inr,Fin.divNat,Fin.modNat,
    ite_true]
  all_goals simp only [Fin.ext_iff]
  all_goals try split_ifs
  all_goals try simp only [hy,Sum.elim_inl,Sum.elim_inr]
  all_goals try split_ifs
  all_goals try simp only [hy]
  all_goals try dsimp only [schurEndpointDegree] at *
  all_goals try simp_all only [false_or,or_true,or_false,not_true_eq_false,not_false_eq_true]
  all_goals first | rfl | (constructor) | contradiction | omega

theorem arm_split_inl (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (a : SchurEndpointPhysical.Slot r) :
    ComponentPalette.factorArm τ r s ((splitSlotEquiv τ r s).symm (.inl a)).1=none := by
  rcases a with ⟨f,v⟩
  rcases f with ⟨b,e⟩|⟨b,t⟩
  · rfl
  · fin_cases t <;> rfl
theorem arm_split_inr (τ : Fin K → FramedShape) (r s : Fin K → ℕ) (b : BSlot τ s) :
    ComponentPalette.factorArm τ r s ((splitSlotEquiv τ r s).symm (.inr b)).1=
      some (SchurSourcePhysical.factorCopy τ s b.1) := by
  rcases b with ⟨⟨b,f⟩|b,v⟩ <;> rfl

noncomputable def rowSetoid (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : ComponentPalette.RawPairing τ r s) : Setoid (Row τ r s) :=
  MatchingFiber.imageSetoid (⟨P.val,P.property.1,fun z h=>P.property.2 z (congrArg Sigma.fst h)⟩)
    (slotRow τ r s)
noncomputable def circleSetoid (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (P : ComponentPalette.RawPairing τ r s) : Setoid (Circle τ r s) :=
  MatchingFiber.imageSetoid (⟨P.val,P.property.1,fun z h=>P.property.2 z (congrArg Sigma.fst h)⟩)
    (slotCircle τ r s)

noncomputable def physicalRowCount (τ : Fin K → FramedShape) (r s : Fin K → ℕ) : ℕ :=
  (∑ b : Fin K, ((τ b).squares+r b+s b+2))

theorem row_card (τ : Fin K → FramedShape) (r s : Fin K → ℕ) :
    Nat.card (Row τ r s)=physicalRowCount τ r s := by
  change Nat.card (SchurEndpointPhysical.Row r ⊕ SchurSourcePhysical.Row τ s)=_
  rw [Nat.card_sum,SchurSourcePhysical.schurPhysicalRow_card τ s]
  simp only [SchurEndpointPhysical.Row,Nat.card_sigma,Nat.card_fin,physicalRowCount,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id,mul_one]
  omega

theorem slot_card (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (Slot τ r s)=4*physicalRowCount τ r s := by
  rw [Nat.card_congr (splitSlotEquiv τ r s),Nat.card_sum,SchurEndpointPhysical.slot_card,
    SchurSourcePhysical.schurOriginalSlots_card τ s hshape]
  simp only [SchurSourcePhysical.schurPhysicalRow_card,physicalRowCount,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

theorem circle_card (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (Circle τ r s)=2*physicalRowCount τ r s := by
  change Nat.card (ACircle r ⊕ SchurSourcePhysical.Circle τ s)=_
  rw [Nat.card_sum,SchurSourcePhysical.schurPhysicalCircle_card τ s hshape]
  simp only [ACircle,VerticalRootPairGramWick.GramCircles,Nat.card_sum,Nat.card_sigma,
    Nat.card_prod,Nat.card_fin,physicalRowCount,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_mul,Nat.cast_id]
  omega

/-- This is the actual cyclic output circle, not an H2 output factor. -/
theorem aCircle_output (r : Fin K → ℕ) (b : Fin K) (u : Fin 2) :
    aCircle r (SchurEndpointPhysical.endpointSlot r b 0 u)=.inr (.inr (if u=0 then b else nextIndex b)) := by
  dsimp only [SchurEndpointPhysical.endpointSlot,aCircle]
  rw [ite_eq_left (rfl : (0 : Fin 2)=0)]
  split_ifs <;> first | rfl | contradiction
theorem aCircle_middle (r : Fin K → ℕ) (b : Fin K) (v : Fin 2) :
    aCircle r (SchurEndpointPhysical.endpointSlot r b 1 v)=.inr (.inl b) := rfl
theorem aCircle_gram (r : Fin K → ℕ) (b : Fin K) (e : Fin (r b)) (u t : Fin 2) :
    aCircle r (SchurEndpointPhysical.gramSlot r b e u t)=.inl ⟨b,e,u⟩ := by fin_cases u <;> fin_cases t <;> rfl

noncomputable def angularMatching (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Wick.Pairing (id : Slot τ r s → _) := by
  let E := splitSlotEquiv τ r s
  let U := Equiv.sumCongr (SchurEndpointPhysical.angularMatching r).val (SchurSourcePhysical.sourceAngularMatching τ s hshape).val
  refine ⟨E.trans (U.trans E.symm),?_,?_⟩
  · intro z
    have hu : U (U (E z))=E z := by
      cases h : E z with
      | inl a => simpa only [U,Equiv.sumCongr_apply,Sum.map_inl] using congrArg Sum.inl ((SchurEndpointPhysical.angularMatching r).property.1 a)
      | inr b => simpa only [U,Equiv.sumCongr_apply,Sum.map_inr] using congrArg Sum.inr ((SchurSourcePhysical.sourceAngularMatching τ s hshape).property.1 b)
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply,hu,Equiv.symm_apply_apply]
  · intro z hz
    change E.symm (U (E z))=z at hz
    have he : U (E z)=E z := by
      have he:=congrArg E hz
      simpa only [Equiv.apply_symm_apply] using he
    cases h : E z with
    | inl a =>
        apply (SchurEndpointPhysical.angularMatching r).property.2 a
        change (SchurEndpointPhysical.angularMatching r).val a=a
        exact Sum.inl.inj (by simpa only [h,U,Equiv.sumCongr_apply,Sum.map_inl] using he)
    | inr b =>
        apply (SchurSourcePhysical.sourceAngularMatching τ s hshape).property.2 b
        change (SchurSourcePhysical.sourceAngularMatching τ s hshape).val b=b
        exact Sum.inr.inj (by simpa only [h,U,Equiv.sumCongr_apply,Sum.map_inr] using he)

theorem angularMatching_inl (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (a : SchurEndpointPhysical.Slot r) :
    (angularMatching τ r s hshape).val ((splitSlotEquiv τ r s).symm (.inl a))=
      (splitSlotEquiv τ r s).symm (.inl ((SchurEndpointPhysical.angularMatching r).val a)) := by
  simp only [angularMatching,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.sumCongr_apply,Sum.map_inl]
theorem angularMatching_inr (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : BSlot τ s) :
    (angularMatching τ r s hshape).val ((splitSlotEquiv τ r s).symm (.inr b))=
      (splitSlotEquiv τ r s).symm (.inr ((SchurSourcePhysical.sourceAngularMatching τ s hshape).val b)) := by
  simp only [angularMatching,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.sumCongr_apply,Sum.map_inr]

theorem angularMatching_row (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ r s) :
    slotRow τ r s ((angularMatching τ r s hshape).val z)=slotRow τ r s z := by
  obtain ⟨a|b,rfl⟩ := (splitSlotEquiv τ r s).symm.surjective z
  · rw [angularMatching_inl]
    simp only [slotRow,Equiv.apply_symm_apply,Sum.elim_inl,SchurEndpointPhysical.angularMatching_row]
  · rw [angularMatching_inr]
    simp only [slotRow,Equiv.apply_symm_apply,Sum.elim_inr,SchurSourcePhysical.sourceAngularMatching_row]

abbrev FaceOwner (τ : Fin K → FramedShape) (r s : Fin K → ℕ) :=
  ((Σb : Fin K,Fin (r b)) ⊕ Fin K) ⊕ (SchurSourcePhysical.AngularFaceOwner τ s ⊕ Unit)

def aFaceOwner (τ : Fin K → FramedShape) (r s : Fin K → ℕ) : SchurEndpointPhysical.Face r → FaceOwner τ r s
  | .inl e => .inl (.inl e)
  | .inr (b,t) => if t=0 then .inr (.inr ()) else .inl (.inr b)

noncomputable def slotOwner (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ r s) : FaceOwner τ r s :=
  Sum.elim (fun a=>aFaceOwner τ r s (SchurEndpointPhysical.slotFace r a))
    (fun b=>.inr (.inl (SchurSourcePhysical.slotAngularFaceOwner τ s hshape b))) (splitSlotEquiv τ r s z)

noncomputable def circleOwner (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Circle τ r s → FaceOwner τ r s
  | .inl (.inl e) => .inl (.inl ⟨e.1,e.2.1⟩)
  | .inl (.inr (.inl b)) => .inl (.inr b)
  | .inl (.inr (.inr _)) => .inr (.inr ())
  | .inr c => .inr (.inl (SchurSourcePhysical.physicalAngularFaceOwner τ s hshape c))

theorem slotOwner_eq_circleOwner (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ r s) :
    slotOwner τ r s hshape z=circleOwner τ r s hshape (slotCircle τ r s z) := by
  obtain ⟨a|b,rfl⟩ := (splitSlotEquiv τ r s).symm.surjective z
  · rcases a with ⟨f,v⟩
    rcases f with ⟨b,e,u⟩|⟨b,t⟩
    · rfl
    · fin_cases t <;> simp [slotOwner,slotCircle,Equiv.apply_symm_apply,aFaceOwner,
        SchurEndpointPhysical.slotFace,aCircle,circleOwner]
  · simp only [slotOwner,slotCircle,Equiv.apply_symm_apply,Sum.elim_inr,circleOwner,
      SchurSourcePhysical.slotAngularFaceOwner]

theorem slotOwner_angular (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : Slot τ r s) :
    slotOwner τ r s hshape ((angularMatching τ r s hshape).val z)=slotOwner τ r s hshape z := by
  obtain ⟨a|b,rfl⟩ := (splitSlotEquiv τ r s).symm.surjective z
  · rw [angularMatching_inl]
    simp only [slotOwner,Equiv.apply_symm_apply,Sum.elim_inl,SchurEndpointPhysical.angularMatching_face]
  · rw [angularMatching_inr]
    simp only [slotOwner,Equiv.apply_symm_apply,Sum.elim_inr,SchurSourcePhysical.sourceAngularMatching_faceOwner]

theorem slotOwner_surjective (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0 < K) :
    Function.Surjective (slotOwner τ r s hshape) := by
  rintro ((⟨b,e⟩|b)|(o|u))
  · exact ⟨(splitSlotEquiv τ r s).symm (.inl (SchurEndpointPhysical.gramSlot r b e 0 0)),rfl⟩
  · exact ⟨(splitSlotEquiv τ r s).symm (.inl (SchurEndpointPhysical.endpointSlot r b 1 0)),rfl⟩
  · obtain ⟨z,hz⟩ := SchurSourcePhysical.slotAngularFaceOwner_surjective τ s hshape o
    refine ⟨(splitSlotEquiv τ r s).symm (.inr z),?_⟩
    simpa only [slotOwner,Equiv.apply_symm_apply,Sum.elim_inr] using congrArg (fun a=>Sum.inr (Sum.inl a)) hz
  · cases u
    exact ⟨(splitSlotEquiv τ r s).symm (.inl (SchurEndpointPhysical.endpointSlot r ⟨0,hK⟩ 0 0)),rfl⟩

theorem faceOwner_card (τ : Fin K → FramedShape) (r s : Fin K → ℕ) :
    Nat.card (FaceOwner τ r s)=physicalRowCount τ r s+K+1 := by
  change Nat.card (((Σb : Fin K,Fin (r b)) ⊕ Fin K) ⊕
    (SchurSourcePhysical.AngularFaceOwner τ s ⊕ Unit))=_
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sum,SchurSourcePhysical.angularFaceOwner_card τ s,
    SchurSourcePhysical.schurPhysicalRow_card τ s]
  simp only [Nat.card_sigma,Nat.card_fin,Nat.card_unique,physicalRowCount,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id]
  omega

/-- Actual physical-circle equality together with the angular matching.
This is the QT relation once the physical two-slot-circle matching is
introduced. No circle is omitted or replaced by a numerical equality. -/
noncomputable def angularPhysicalFaceSetoid (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Setoid (Slot τ r s) :=
  Setoid.ker (slotCircle τ r s) ⊔ matchingSetoid (angularMatching τ r s hshape)

theorem angularPhysicalFaceSetoid_le_owner (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    angularPhysicalFaceSetoid τ r s hshape ≤ Setoid.ker (slotOwner τ r s hshape) := by
  apply sup_le
  · intro z w h
    change slotOwner τ r s hshape z=slotOwner τ r s hshape w
    rw [slotOwner_eq_circleOwner,slotOwner_eq_circleOwner,h]
  · rintro z w (h|h)
    · exact congrArg (slotOwner τ r s hshape) h
    · change z=(angularMatching τ r s hshape).val w at h
      rw [h]
      exact slotOwner_angular τ r s hshape w

noncomputable def faceOwnerMap (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Quotient (angularPhysicalFaceSetoid τ r s hshape) → FaceOwner τ r s :=
  Quotient.lift (slotOwner τ r s hshape) (fun _ _ h=>angularPhysicalFaceSetoid_le_owner τ r s hshape h)

/-- Genuine extra middle-H2 owners: E+K+1, not the old E+1 trace
baseline and not a claim that the P/row/circle network is connected. -/
theorem angular_faces_ge_rows_add_copies_add_one (τ : Fin K → FramedShape) (r s : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hK : 0 < K) :
    physicalRowCount τ r s+K+1 ≤ Nat.card (Quotient (angularPhysicalFaceSetoid τ r s hshape)) := by
  rw [←faceOwner_card]
  apply Nat.card_le_card_of_surjective (faceOwnerMap τ r s hshape)
  intro o
  obtain ⟨z,hz⟩ := slotOwner_surjective τ r s hshape hK o
  exact ⟨Quotient.mk _ z,hz⟩

end EllipsoidFitting.Graph.CompressedLiftGram.RetainedLift.Physical

end
