import graph.offdiag.schur.compensated_head_path_family
import graph.offdiag.graph_terminal_decay
import graph.offdiag.schur.head0_occupied_carrier

/-!
# Head

This module collects the following parts, each in its own section:

- `head_consolidation`
- `head_gaussian_mean`: The exact Gaussian mean of the actual four-H1 head. The two original source boundary coordinates are distinct; numerical coincidences with all other factors remain allowed.
- `head_path_family`
-/

/-! ## `head_consolidation` -/

section

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead
open InitialWrapHermite ProperRecursion WrapProductBridge FreshBoundaryPairContractions VerticalMPCollision
variable {d m : ℕ}

def collisionGate (τ : FramedShape) (a : Fin m)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d) (q r : Fin d) : Prop :=
  a ∈ Set.range S ∨ q ∈ Set.range C ∨ r ∈ Set.range C

noncomputable def headFour (τ : FramedShape) (a : Fin m)
    (C : Fin (τ.interior+2) ↪ Fin d) (q r : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  v a q*v a r*v a (C τ.toShape.left)*v a (C τ.toShape.right)

noncomputable def headFourMean (τ : FramedShape)
    (C : Fin (τ.interior+2) ↪ Fin d) (q r : Fin d) : ℝ :=
  if boundaryPairMatch τ C q r then 1/(d : ℝ)^2 else 0

/-- Only the ORIGINAL embedding is inverted. Coincidences with every
other path or source copy remain allowed. -/
noncomputable def occupiedSampleEquiv (τ : FramedShape) (S : Fin τ.squares ↪ Fin m) :
    Fin τ.squares ≃ {a : Fin m //a ∈ Set.range S} where
  toFun t:=⟨S t,⟨t,rfl⟩⟩
  invFun a:=Classical.choose a.property
  left_inv t:=S.injective (Classical.choose_spec (show S t ∈ Set.range S from ⟨t,rfl⟩))
  right_inv a:=Subtype.ext (Classical.choose_spec a.property)

@[simp] theorem occupiedSampleEquiv_apply (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (t : Fin τ.squares) :
    (occupiedSampleEquiv τ S t).val=S t := rfl

noncomputable def negativeCorrectionTagEquiv (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) :
    Bool×Fin τ.squares ≃ Bool×{a : Fin m //a ∈ Set.range S} :=
  Equiv.prodCongr (Equiv.refl Bool) (occupiedSampleEquiv τ S)

theorem negativeCorrectionTagEquiv_sample (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (o : Bool) (t : Fin τ.squares) :
    (negativeCorrectionTagEquiv τ S (o,t)).2.val=S t := rfl

theorem sum_occupied_constant (τ : FramedShape) (S : Fin τ.squares ↪ Fin m) (z : ℝ) :
    (∑a : Fin m,if a ∈ Set.range S then z else 0)=(τ.squares : ℝ)*z := by
  have hs : (Finset.univ.filter (fun a : Fin m=>a ∈ Set.range S))=Finset.univ.map S := by
    ext a
    simp [Set.mem_range]
  rw [←Finset.sum_filter,hs]
  simp

/-- The used-row scalar is distributed as a real finite sum, including
squares0. No division by the number of original squares occurs. -/
theorem negativeCorrection_eq_tagged_sum (τ : FramedShape) (z : ℝ) :
    -(τ.squares : ℝ)*z=∑_t : Fin τ.squares,-z := by simp

theorem boundary_coordinates_ne (τ : FramedShape)
    (C : Fin (τ.interior+2) ↪ Fin d) : C τ.toShape.left  ≠  C τ.toShape.right := by
  intro h
  have he:=congrArg Fin.val (C.injective h)
  change 0=1%(τ.interior+2) at he
  rw [Nat.mod_eq_of_lt (by omega)] at he
  omega

theorem boundaryPairMatch_has_coordinates (τ : FramedShape)
    (C : Fin (τ.interior+2) ↪ Fin d) (q r : Fin d)
    (h : boundaryPairMatch τ C q r) : q ∈ Set.range C ∧ r ∈ Set.range C := by
  rcases h with h|h
  · exact ⟨⟨τ.toShape.left,h.1⟩,⟨τ.toShape.right,h.2⟩⟩
  · exact ⟨⟨τ.toShape.right,h.2⟩,⟨τ.toShape.left,h.1⟩⟩

theorem boundaryPairMatch_not_diag (τ : FramedShape)
    (C : Fin (τ.interior+2) ↪ Fin d) (q : Fin d) : ¬boundaryPairMatch τ C q q := by
  rintro (h|h)
  · exact boundary_coordinates_ne τ C (h.1.trans h.2.symm)
  · exact boundary_coordinates_ne τ C (h.1.trans h.2.symm)

/-- Exactly one Bool orientation survives on an actual boundary match. -/
theorem sum_sourceEntry_orientations (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (q r : Fin d) (z : ℝ) :
    (∑o : Bool,if sourceEntryValid τ (o,S,C) q r then z else 0)=
      if boundaryPairMatch τ C q r then z else 0 := by
  have hn:=boundary_coordinates_ne τ C
  by_cases hf : C τ.toShape.left=q ∧ C τ.toShape.right=r
  · have hr : ¬(C τ.toShape.left=r ∧ C τ.toShape.right=q) := by
      intro h
      exact hn (hf.1.trans h.2.symm)
    have hqr : q ≠ r := by
      intro h
      exact hn (hf.1.trans (h.trans hf.2.symm))
    simp [sourceEntryValid,boundaryPairMatch,hf,hqr,Ne.symm hqr]
  · by_cases hr : C τ.toShape.left=r ∧ C τ.toShape.right=q
    · have hqr : q ≠ r := by
        intro h
        exact hn (hr.1.trans (h.symm.trans hr.2.symm))
      simp [sourceEntryValid,boundaryPairMatch,hr,hqr,Ne.symm hqr]
    · simp [sourceEntryValid,boundaryPairMatch,hf,hr]

private theorem source_headHermite (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (o : Bool) (q r : Fin d) (v : Fin m → Fin d → ℝ) :
    headHermite τ (.inr (o,S,C)) q r v=τ.toShape.labelingWeight v S C := by
  change (∏f : Fin τ.squares×Fin (τ.interior+2),
    (sampleHermite d (τ.edge f.1 f.2)).eval (v (S f.1) (C f.2)))=
      ∏a : Fin τ.squares,∏b : Fin (τ.interior+2),
        (sampleHermite d (τ.edge a b)).eval (v (S a) (C b))
  exact Fintype.prod_prod_type _

theorem sum_negative_heads (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (q r : Fin d) (v : Fin m → Fin d → ℝ) :
    (∑o : Bool,headAtom τ (.inr (o,S,C)) q r v)=
      -(τ.squares : ℝ)*(τ.toShape.labelingWeight v S C*headFourMean τ C q r) := by
  have he (o : Bool) : headAtom τ (.inr (o,S,C)) q r v=
      if sourceEntryValid τ (o,S,C) q r then
        -((τ.squares : ℝ)/(d : ℝ)^2)*τ.toShape.labelingWeight v S C else 0 := by
    unfold headAtom
    rw [source_headHermite]
    rfl
  simp_rw [he]
  rw [sum_sourceEntry_orientations]
  by_cases hb : boundaryPairMatch τ C q r <;> simp [headFourMean,hb]; ring

theorem headFour_eq_square_of_boundary (τ : FramedShape) (a : Fin m)
    (C : Fin (τ.interior+2) ↪ Fin d) (q r : Fin d)
    (h : boundaryPairMatch τ C q r) (v : Fin m → Fin d → ℝ) :
    headFour τ a C q r v=(v a q)^2*(v a r)^2 := by
  rcases h with h|h
  · simp only [headFour,h.1,h.2]
    ring
  · simp only [headFour,h.1,h.2]
    ring

theorem pairRemainder_eq_headFour_sub (τ : FramedShape) (a : Fin m)
    (C : Fin (τ.interior+2) ↪ Fin d) (q r : Fin d)
    (h : boundaryPairMatch τ C q r) (v : Fin m → Fin d → ℝ) :
    PairLinearization.pairRemainder d (v a q) (v a r)=
      headFour τ a C q r v-headFourMean τ C q r := by
  rw [headFour_eq_square_of_boundary τ a C q r h,headFourMean,ite_eq_left h]
  linarith [PairLinearization.pair_square d (v a q) (v a r)]

/-- The fixed-a positive sectors are combined before the used-row
correction is summed. The original source product stays random. -/
theorem sum_positive_heads (τ : FramedShape) (a : Fin m)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (q r : Fin d) (hqr : q ≠ r) (v : Fin m → Fin d → ℝ) :
    (∑k : Fin 5,headAtom τ (.inl (a,S,C,k)) q r v)=
      (if collisionGate τ a S C q r then
        τ.toShape.labelingWeight v S C*(headFour τ a C q r v-headFourMean τ C q r)
       else 0)+
      (if a ∈ Set.range S then τ.toShape.labelingWeight v S C*headFourMean τ C q r else 0) := by
  have he (k : Fin 5) : headAtom τ (.inl (a,S,C,k)) q r v=
      if Marked τ k a S C q r then coefficient d k*termProduct τ k v a S C q r else 0 := by
    change assignmentTerm τ v (a,S,C,k) q r=_
    unfold assignmentTerm
    by_cases hk : Marked τ k a S C q r
    · rw [ite_eq_left (show ValidAssignment τ (a,S,C,k) q r from ⟨hqr,hk⟩),ite_eq_left hk]
    · rw [ite_eq_right (show ¬ValidAssignment τ (a,S,C,k) q r from fun h=>hk h.2),ite_eq_right hk]
  simp_rw [he]
  rw [sum_marked_terms]
  by_cases ha : a ∈ Set.range S
  · simp [collisionGate,ha,interaction,headFour]
    ring
  · by_cases hb : boundaryPairMatch τ C q r
    · have hc:=boundaryPairMatch_has_coordinates τ C q r hb
      rw [pairRemainder_eq_headFour_sub τ a C q r hb v]
      simp [collisionGate,ha,hb,hc.1,hc.2]
      ring
    · by_cases hc : q ∈ Set.range C ∨ r ∈ Set.range C
      · simp [collisionGate,ha,hb,interaction,headFour,headFourMean]
        ring_nf
      · simp [collisionGate,ha,hb,interaction,headFour,headFourMean]; 
          split_ifs <;> ring

/-- All five actual positive sectors and BOTH negative source orientations
become one centered four-H1 head. No Gaussian expectation is factored. -/
theorem fixedSource_signed_head_sum (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (q r : Fin d) (hqr : q ≠ r) (v : Fin m → Fin d → ℝ) :
    (∑a : Fin m,∑k : Fin 5,headAtom τ (.inl (a,S,C,k)) q r v)+
      (∑o : Bool,headAtom τ (.inr (o,S,C)) q r v)=
      ∑a : Fin m,if collisionGate τ a S C q r then
        τ.toShape.labelingWeight v S C*(headFour τ a C q r v-headFourMean τ C q r)
      else 0 := by
  simp_rw [sum_positive_heads τ _ S C q r hqr v]
  rw [Finset.sum_add_distrib,sum_negative_heads,sum_occupied_constant]
  ring

/-- An arbitrary ACTUAL random tail may multiply the complete signed
identity pointwise. The common tail does not read the varying a or k. -/
theorem fixedSource_signed_head_sum_mul (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (q r : Fin d) (hqr : q ≠ r) (v : Fin m → Fin d → ℝ) (T : ℝ) :
    T*((∑a : Fin m,∑k : Fin 5,headAtom τ (.inl (a,S,C,k)) q r v)+
      (∑o : Bool,headAtom τ (.inr (o,S,C)) q r v))=
      T*(∑a : Fin m,if collisionGate τ a S C q r then
        τ.toShape.labelingWeight v S C*(headFour τ a C q r v-headFourMean τ C q r)
      else 0) := congrArg (fun z : ℝ=>T*z) (fixedSource_signed_head_sum τ S C q r hqr v)

theorem fixedSource_signed_head_sum_all (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (q r : Fin d) (v : Fin m → Fin d → ℝ) :
    (∑a : Fin m,∑k : Fin 5,headAtom τ (.inl (a,S,C,k)) q r v)+
      (∑o : Bool,headAtom τ (.inr (o,S,C)) q r v)=
      if q=r then 0 else ∑a : Fin m,if collisionGate τ a S C q r then
        τ.toShape.labelingWeight v S C*(headFour τ a C q r v-headFourMean τ C q r)
      else 0 := by
  by_cases hqr : q=r
  · subst r
    have hp : (∑a : Fin m,∑k : Fin 5,headAtom τ (.inl (a,S,C,k)) q q v)=0 := by
      simp [headAtom,headValid,ValidAssignment]
    rw [hp,sum_negative_heads]
    simp [headFourMean,boundaryPairMatch_not_diag]
  · simpa only [ite_eq_right hqr] using fixedSource_signed_head_sum τ S C q r hqr v

theorem sum_move_first {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℝ) : (∑a,∑b,∑c,f a b c)=∑b,∑c,∑a,f a b c := by
  calc
    _=∑b,∑a,∑c,f a b c := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm

/-- The actual HeadIndex sum, with no supplied family or sector selector. -/
theorem sum_actual_heads_eq_collision (τ : FramedShape) (q r : Fin d)
    (v : Fin m → Fin d → ℝ) :
    (∑h : HeadIndex τ d m,headAtom τ h q r v)=
      ∑S : Fin τ.squares ↪ Fin m,∑C : Fin (τ.interior+2) ↪ Fin d,
        if q=r then 0 else ∑a : Fin m,if collisionGate τ a S C q r then
          τ.toShape.labelingWeight v S C*(headFour τ a C q r v-headFourMean τ C q r)
        else 0 := by
  simp only [HeadIndex,InitialAssignment,SourceEntryIndex,Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  rw [sum_move_first (fun a S C=>∑k : Fin 5,headAtom τ (.inl (a,S,C,k)) q r v),
    sum_move_first (fun o S C=>headAtom τ (.inr (o,S,C)) q r v)]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C _
  exact fixedSource_signed_head_sum_all τ S C q r v

theorem compensatedWrap_entry_eq_collision_heads (τ : FramedShape)
    (q r : Fin d) (v : Fin m → Fin d → ℝ) :
    compensatedWrapCollision τ v q r=
      ∑S : Fin τ.squares ↪ Fin m,∑C : Fin (τ.interior+2) ↪ Fin d,
        if q=r then 0 else ∑a : Fin m,if collisionGate τ a S C q r then
          τ.toShape.labelingWeight v S C*(headFour τ a C q r v-headFourMean τ C q r)
        else 0 := by
  rw [compensatedWrap_entry_eq_head_atoms,sum_actual_heads_eq_collision]

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead

end

/-! ## `head_gaussian_mean` -/

section

/-! The exact Gaussian mean of the actual four-H1 head. The two original
source boundary coordinates are distinct; numerical coincidences with all
other factors remain allowed. -/
open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead
open InitialWrapHermite FreshBoundaryPairContractions

variable {d m : ℕ}

private theorem head86_pair_support_iff (τ : FramedShape) (a : Fin m)
    (C : Fin (τ.interior + 2) ↪ Fin d) (q r : Fin d) :
    ({(a,q),(a,r)} : Finset (Fin m × Fin d)) =
        {(a,C τ.toShape.left),(a,C τ.toShape.right)}  ↔ 
      boundaryPairMatch τ C q r := by
  rw [← Finset.coe_inj]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.pair_eq_pair_iff,
    Prod.mk.injEq, true_and, boundaryPairMatch]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨h.1.symm,h.2.symm⟩
    · exact Or.inr ⟨h.2.symm,h.1.symm⟩
  · rintro (h | h)
    · exact Or.inl ⟨h.1.symm,h.2.symm⟩
    · exact Or.inr ⟨h.2.symm,h.1.symm⟩

/-- This is the actual mean under the original variance d-inverse sample
law, not an externally supplied centering coefficient. -/
theorem integral_headFour_eq_headFourMean (τ : FramedShape) (a : Fin m)
    (C : Fin (τ.interior + 2) ↪ Fin d) (q r : Fin d) (hqr : q  ≠  r) :
    (∫ v : Fin m → Fin d → ℝ, headFour τ a C q r v ∂gaussianSample d m) =
      headFourMean τ C q r := by
  have hp : (a,q) ≠ (a,r) := by
    intro he
    exact hqr (congrArg Prod.snd he)
  have hc : (a,C τ.toShape.left) ≠ (a,C τ.toShape.right) := by
    intro he
    exact boundary_coordinates_ne τ C (congrArg Prod.snd he)
  have h := integral_pairCoordinateProduct_mul
    (a,q) (a,r) (a,C τ.toShape.left) (a,C τ.toShape.right) hp hc
  have heq : (fun v : Fin m → Fin d → ℝ => headFour τ a C q r v) =
      (fun v => (v a q * v a r) *
        (v a (C τ.toShape.left) * v a (C τ.toShape.right))) := by
    funext v
    unfold headFour
    ring
  rw [heq, h]
  by_cases hb : boundaryPairMatch τ C q r
  · have hs := (head86_pair_support_iff τ a C q r).mpr hb
    simp only [ite_eq_left hs, headFourMean, ite_eq_left hb, div_pow, one_pow]
  · have hs : ¬({(a,q),(a,r)} : Finset (Fin m × Fin d)) =
        {(a,C τ.toShape.left),(a,C τ.toShape.right)} :=
      fun h => hb ((head86_pair_support_iff τ a C q r).mp h)
    simp only [ite_eq_right hs, headFourMean, ite_eq_right hb]

theorem integrable_headFour (τ : FramedShape) (a : Fin m)
    (C : Fin (τ.interior + 2) ↪ Fin d) (q r : Fin d) :
    Integrable (fun v : Fin m → Fin d → ℝ => headFour τ a C q r v)
      (gaussianSample d m) := by
  apply IsPolyFn.integrable
  exact (((IsPolyFn.coord a q).mul (IsPolyFn.coord a r)).mul
    (IsPolyFn.coord a (C τ.toShape.left))).mul
      (IsPolyFn.coord a (C τ.toShape.right))

/-- Centering only the head does not center, factor, or replace any tail. -/
theorem integral_headFour_sub_headFourMean_eq_zero (τ : FramedShape) (a : Fin m)
    (C : Fin (τ.interior + 2) ↪ Fin d) (q r : Fin d) (hqr : q  ≠  r) :
    (∫ v : Fin m → Fin d → ℝ,
      (headFour τ a C q r v - headFourMean τ C q r) ∂gaussianSample d m) = 0 := by
  rw [integral_sub (integrable_headFour τ a C q r) (integrable_const _),
    integral_headFour_eq_headFourMean τ a C q r hqr]
  simp

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead

end

/-! ## `head_path_family` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead
open InitialWrapHermite ProperRecursion VerticalRootPairGramWick VerticalMPCollision WrapTelescope
variable {d m n : ℕ}

/-- This is the actual retained PathData monomial, independent of the
varying head sample/sector. Every path sample may coincide numerically. -/
noncomputable def retainedPathProduct (A : Fin (n+1) → Fin m)
    (D : Fin n → Fin d×Fin d) (q r i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  (v (A 0) i*v (A 0) j)*gramTraceMonomial v (pathLabels A D)*
    (v (A (Fin.last n)) q*v (A (Fin.last n)) r)

/-- A full four-H1 collision head, with its actual original source. -/
noncomputable def collisionHeadTerm (τ : FramedShape)
    (x : Head0Occupied.HeadData τ d m) (q r : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  if q ≠ r ∧ collisionGate τ x.1 x.2.1 x.2.2 q r then
    τ.toShape.labelingWeight v x.2.1 x.2.2*
      (headFour τ x.1 x.2.2 q r v-headFourMean τ x.2.2 q r)
  else 0

abbrev CollisionPathData (τ : FramedShape) (n d m : ℕ) := Head0Occupied.PathData τ n d m

def collisionPathValid (τ : FramedShape) (x : CollisionPathData τ n d m) (i j : Fin d) : Prop :=
  (i ≠ j ∧ ∀e : Fin n,(x.2.1 e).1 ≠ (x.2.1 e).2) ∧
    (x.2.2.1 ≠ x.2.2.2.1 ∧
      collisionGate τ x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1)

noncomputable def collisionPathTerm (τ : FramedShape) (x : CollisionPathData τ n d m)
    (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  if collisionPathValid τ x i j then
    retainedPathProduct x.1 x.2.1 x.2.2.1 x.2.2.2.1 i j v*
      τ.toShape.labelingWeight v x.2.2.2.2.2.1 x.2.2.2.2.2.2*
        (headFour τ x.2.2.2.2.1 x.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1 v-
          headFourMean τ x.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1)
  else 0

theorem sum_actual_heads_eq_collision_terms (τ : FramedShape) (q r : Fin d)
    (v : Fin m → Fin d → ℝ) :
    (∑h : HeadIndex τ d m,headAtom τ h q r v)=
      ∑x : Head0Occupied.HeadData τ d m,collisionHeadTerm τ x q r v := by
  rw [sum_actual_heads_eq_collision]
  by_cases hqr : q=r
  · simp [collisionHeadTerm,hqr]
  · simp only [Head0Occupied.HeadData,Fintype.sum_prod_type,
      collisionHeadTerm,ne_eq,hqr,not_false_eq_true,true_and,ite_false]
    exact (sum_move_first (fun a S C=>
      if collisionGate τ a S C q r then
        τ.toShape.labelingWeight v S C*(headFour τ a C q r v-headFourMean τ C q r)
      else 0)).symm

/-- Literal product-over-original-colors computation; this is a public
fixed-constructor version of the checked PathData factor calculation. -/
theorem actual_pathHermite_factor (τ : FramedShape)
    (A : Fin (n+1) → Fin m) (D : Fin n → Fin d×Fin d) (q r : Fin d)
    (h : HeadIndex τ d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    pathHermite τ (A,D,q,r,h) i j v=
      retainedPathProduct A D q r i j v*headHermite τ h q r v := by
  unfold pathHermite
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [pathDegree,pathCoordinate,Sum.elim_inl,Sum.elim_inr,
    sampleHermite_one,Polynomial.eval_X]
  rw [Fin.prod_univ_four]
  change (v (A 0) i*v (A 0) j*v (A (Fin.last n)) q*v (A (Fin.last n)) r)*
    (gramTraceMonomial v (pathLabels A D)*headHermite τ h q r v)=_
  unfold retainedPathProduct
  ring

private theorem actual_path_head_term (τ : FramedShape)
    (A : Fin (n+1) → Fin m) (D : Fin n → Fin d×Fin d) (q r : Fin d)
    (h : HeadIndex τ d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    (if pathValid τ (A,D,q,r,h) i j then
      headCoefficient τ h*pathHermite τ (A,D,q,r,h) i j v else 0)=
      if i ≠ j ∧ (∀e : Fin n,(D e).1 ≠ (D e).2) then
        retainedPathProduct A D q r i j v*headAtom τ h q r v else 0 := by
  rw [actual_pathHermite_factor]
  by_cases hi : i ≠ j <;> by_cases hD : ∀e : Fin n,(D e).1 ≠ (D e).2 <;>
    by_cases hh : headValid τ q r h <;>
    simp [pathValid,pathPairs,pathFirstClose,pathSecondClose,pathHead,headAtom,hi,hD,hh]; ring

/-- Every original head sector is summed with the SAME actual retained
path product. The four-head centering does not take a path expectation. -/
theorem sum_fixed_path_heads_eq_collision (τ : FramedShape)
    (A : Fin (n+1) → Fin m) (D : Fin n → Fin d×Fin d) (q r i j : Fin d)
    (v : Fin m → Fin d → ℝ) :
    (∑h : HeadIndex τ d m,if pathValid τ (A,D,q,r,h) i j then
      headCoefficient τ h*pathHermite τ (A,D,q,r,h) i j v else 0)=
      ∑x : Head0Occupied.HeadData τ d m,collisionPathTerm τ (A,D,q,r,x) i j v := by
  simp_rw [actual_path_head_term]
  by_cases hg : i ≠ j ∧ (∀e : Fin n,(D e).1 ≠ (D e).2)
  · simp only [ite_eq_left hg]
    rw [←Finset.mul_sum,sum_actual_heads_eq_collision_terms,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hh : q ≠ r ∧ collisionGate τ x.1 x.2.1 x.2.2 q r <;>
      simp [collisionHeadTerm,collisionPathTerm,collisionPathValid,hg,hh]; ring
  · simp [collisionPathTerm,collisionPathValid,hg]

/-- Exact fixed-n reindex of the actual PathData family. No injectivity
of any free path labels, normal receiver or independent source is assumed. -/
theorem sum_actual_paths_eq_collision (τ : FramedShape) (n : ℕ) (i j : Fin d)
    (v : Fin m → Fin d → ℝ) :
    (∑x : PathData τ n d m,if pathValid τ x i j then
      headCoefficient τ (pathHead x)*pathHermite τ x i j v else 0)=
      ∑x : CollisionPathData τ n d m,collisionPathTerm τ x i j v := by
  simp only [PathData,CollisionPathData,Head0Occupied.PathData,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  simpa only [Head0Occupied.HeadData,Fintype.sum_prod_type,pathHead] using
    sum_fixed_path_heads_eq_collision τ A D q r i j v

/-- The original constant-vs-divX cutoff is unchanged. No blanket
unweighted equivalence with a p.natDegree occupied family is asserted. -/
abbrev CollisionAtomIndex (τ : FramedShape) (p : ℝ[X]) (d m : ℕ) :=
  Head0Occupied.HeadData τ d m ⊕
    (Σn : Fin (p.divX.natDegree+1),CollisionPathData τ n.val d m)

noncomputable def collisionAtom (τ : FramedShape) (p : ℝ[X]) (i j : Fin d) :
    CollisionAtomIndex τ p d m → (Fin m → Fin d → ℝ) → ℝ
  | .inl x=>fun v=>p.coeff 0*collisionHeadTerm τ x i j v
  | .inr x=>fun v=>p.divX.coeff x.1.val*collisionPathTerm τ x.2 i j v

private theorem actual_constant_atom (τ : FramedShape) (p : ℝ[X])
    (i j : Fin d) (h : HeadIndex τ d m) (v : Fin m → Fin d → ℝ) :
    atom τ p (.inl h) i j v=p.coeff 0*headAtom τ h i j v := by
  by_cases hv : headValid τ i j h <;>
    simp [atom,atomValid,atomCoefficient,atomHermite,AtomFactor,atomDegree,
      atomCoordinate,headAtom,headHermite,hv]; ring

private theorem actual_nonconstant_atom (τ : FramedShape) (p : ℝ[X])
    (i j : Fin d) (k : Fin (p.divX.natDegree+1)) (x : PathData τ k.val d m)
    (v : Fin m → Fin d → ℝ) :
    atom τ p (.inr ⟨k,x⟩) i j v=p.divX.coeff k.val*
      (if pathValid τ x i j then headCoefficient τ (pathHead x)*pathHermite τ x i j v else 0) := by
  by_cases hv : pathValid τ x i j <;>
    simp [atom,atomValid,atomCoefficient,atomHermite,AtomFactor,atomDegree,
      atomCoordinate,pathHermite,hv]; ring

/-- The whole implemented propagated compensated response, not a chosen
subfamily. Coefficient signs, constant mode and actual divX cap are literal. -/
theorem propagated_compensated_entry_eq_collision_family (τ : FramedShape)
    (p : ℝ[X]) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    aeval (offdiagLiftConstraint v) p (compensatedWrapCollision τ v) i j=
      ∑x : CollisionAtomIndex τ p d m,collisionAtom τ p i j x v := by
  rw [propagated_compensated_entry_eq_atom_family]
  simp only [AtomIndex,CollisionAtomIndex,Fintype.sum_sum_type,Fintype.sum_sigma,
    actual_constant_atom,actual_nonconstant_atom,collisionAtom]
  congr 1
  · have hc:=congrArg (fun z : ℝ=>p.coeff 0*z)
      (sum_actual_heads_eq_collision_terms τ i j v)
    simpa only [HeadIndex,Fintype.sum_sum_type,Finset.mul_sum,mul_add] using hc
  · apply Finset.sum_congr rfl
    intro k _
    rw [←Finset.mul_sum,sum_actual_paths_eq_collision,Finset.mul_sum]

private theorem headFour_isPolyFn (τ : FramedShape) (a : Fin m)
    (C : Fin (τ.interior+2) ↪ Fin d) (q r : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>headFour τ a C q r v) :=
  (((IsPolyFn.coord a q).mul (IsPolyFn.coord a r)).mul
    (IsPolyFn.coord a (C τ.toShape.left))).mul (IsPolyFn.coord a (C τ.toShape.right))

private theorem retainedPathProduct_isPolyFn (A : Fin (n+1) → Fin m)
    (D : Fin n → Fin d×Fin d) (q r i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>retainedPathProduct A D q r i j v) := by
  have hG : IsPolyFn (fun v : Fin m → Fin d → ℝ=>gramTraceMonomial v (pathLabels A D)) := by
    unfold gramTraceMonomial
    apply IsPolyFn.prod
    intro f _
    exact IsPolyFn.coord (gramTraceCoordinate (pathLabels A D) f).1
      (gramTraceCoordinate (pathLabels A D) f).2
  exact (((IsPolyFn.coord (A 0) i).mul (IsPolyFn.coord (A 0) j)).mul hG).mul
    ((IsPolyFn.coord (A (Fin.last n)) q).mul (IsPolyFn.coord (A (Fin.last n)) r))

theorem collisionHeadTerm_isPolyFn (τ : FramedShape) (x : Head0Occupied.HeadData τ d m)
    (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ=>collisionHeadTerm τ x i j v) := by
  unfold collisionHeadTerm
  by_cases h : i ≠ j ∧ collisionGate τ x.1 x.2.1 x.2.2 i j
  · simp only [ite_eq_left h]
    have hc := (headFour_isPolyFn τ x.1 x.2.2 i j).add
      (IsPolyFn.const (-headFourMean τ x.2.2 i j))
    exact (τ.toShape.labelingWeight_isPolyFn x.2.1 x.2.2).mul
      (by simpa only [sub_eq_add_neg] using hc)
  · simpa only [ite_eq_right h] using (IsPolyFn.const (d:=d) (m:=m) 0)

theorem collisionPathTerm_isPolyFn (τ : FramedShape) (x : CollisionPathData τ n d m)
    (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ=>collisionPathTerm τ x i j v) := by
  unfold collisionPathTerm
  by_cases h : collisionPathValid τ x i j
  · simp only [ite_eq_left h]
    have hc := (headFour_isPolyFn τ x.2.2.2.2.1 x.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1).add
      (IsPolyFn.const (-headFourMean τ x.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1))
    exact ((retainedPathProduct_isPolyFn x.1 x.2.1 x.2.2.1 x.2.2.2.1 i j).mul
      (τ.toShape.labelingWeight_isPolyFn x.2.2.2.2.2.1 x.2.2.2.2.2.2)).mul
        (by simpa only [sub_eq_add_neg] using hc)
  · simpa only [ite_eq_right h] using (IsPolyFn.const (d:=d) (m:=m) 0)

theorem collisionAtom_isPolyFn (τ : FramedShape) (p : ℝ[X]) (i j : Fin d)
    (x : CollisionAtomIndex τ p d m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>collisionAtom τ p i j x v) := by
  cases x with
  | inl x=>exact (collisionHeadTerm_isPolyFn τ x i j).smul _
  | inr x=>exact (collisionPathTerm_isPolyFn τ x.2 i j).smul _

section Mixed
variable {I : Type*} [Fintype I]
abbrev CollisionFamilyIndex (τ : I → FramedShape) (p : I → ℝ[X]) (d m : ℕ) :=
  ∀b,CollisionAtomIndex (τ b) (p b) d m

/-- An actual complete finite signed family across arbitrary copies.
No independent Gaussian expectation or numerical-label restriction is used. -/
theorem propagated_compensated_product_eq_collision_family (τ : I → FramedShape)
    (p : I → ℝ[X]) (i j : I → Fin d) (v : Fin m → Fin d → ℝ) :
    (∏b,aeval (offdiagLiftConstraint v) (p b) (compensatedWrapCollision (τ b) v)
      (i b) (j b))=
      ∑x : CollisionFamilyIndex τ p d m,∏b,collisionAtom (τ b) (p b) (i b) (j b) (x b) v := by
  simp_rw [propagated_compensated_entry_eq_collision_family]
  exact Fintype.prod_sum _

/-- All random source and path factors stay in ONE Gaussian integral.
This is signed consolidation only, not a normal-receiver classification. -/
theorem integral_propagated_compensated_product_eq_collision_family (τ : I → FramedShape)
    (p : I → ℝ[X]) (i j : I → Fin d) :
    (∫v : Fin m → Fin d → ℝ,
      (∏b,aeval (offdiagLiftConstraint v) (p b) (compensatedWrapCollision (τ b) v)
        (i b) (j b)) ∂gaussianSample d m)=
      ∑x : CollisionFamilyIndex τ p d m,
        ∫v : Fin m → Fin d → ℝ,
          (∏b,collisionAtom (τ b) (p b) (i b) (j b) (x b) v) ∂gaussianSample d m := by
  simp_rw [propagated_compensated_product_eq_collision_family]
  rw [integral_finsetSum]
  intro x _
  exact (IsPolyFn.prod Finset.univ
    (fun b _=>collisionAtom_isPolyFn (τ b) (p b) (i b) (j b) (x b))).integrable

end Mixed
end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead

end
