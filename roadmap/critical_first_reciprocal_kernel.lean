import roadmap.critical_first_paired_shape_mass
import roadmap.critical_first_stem_matchings

/-! # Two-sided summation of the shapes of a reciprocal pair

Count the masks and incidence isomorphisms in both directions. Their
smaller count can be summed against the four original absolute amplitudes
using the calibrated second cost moment on each side.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ShortCollision
open private Addr Masks from roadmap.critical_first_paired_shape
open private pair_cost_price from roadmap.critical_first_paired_shape_mass

abbrev CopyTrees := Fin 2 → DerivationTree

/-- Source-only shape records for a two-tree copy, before specifying a word. -/
noncomputable def firstCopyShapeCodes (s : CopyTrees) : Finset (Addr s × Masks s) :=
  (Finset.univ : Finset (Fin (Shapes s 0).circles × Fin (Shapes s 1).circles)) ×ˢ
    firstCopyMasksFor (s 0) (s 1)

/-- Both destination trees must be realized by the same source record. -/
noncomputable def firstCopyCompatibleCodes (s t : CopyTrees) :=
  (firstCopyShapeCodes s).filter (fun code =>
    firstShapeCodeRealizes s code true (t 0) ∧ firstShapeCodeRealizes s code false (t 1))

noncomputable def firstTreeAutCount (t : DerivationTree) : ℕ :=
  Fintype.card (BipartiteShape.Iso (Cactus.encode t).toShape (Cactus.encode t).toShape)

/-- Number of compatible source records times the two boundary-preserving
destination automorphism counts. -/
noncomputable def firstDirectedCopyCapacity (s t : CopyTrees) : ℕ :=
  (firstCopyCompatibleCodes s t).card * (firstTreeAutCount (t 0) * firstTreeAutCount (t 1))

/-- A reciprocal pair has the two available orientations. -/
noncomputable def firstReciprocalCapacity (s t : CopyTrees) : ℕ :=
  min (firstDirectedCopyCapacity s t) (firstDirectedCopyCapacity t s)

private noncomputable def normTree (t : DerivationTree) : ℝ :=
  (Real.sqrt 2)^t.leafCount/(Real.sqrt 2)^t.cost

/-- Single-tree amplitude in the half-word bound with the leaf and cost
factor included. -/
noncomputable def firstTreeAmplitude (γ : ℝ) (f : DerivationTree →₀ ℝ) (t : DerivationTree) : ℝ :=
  ((Real.sqrt γ)^t.cost*|f t|)*normTree t

abbrev FirstTreePair (f : DerivationTree →₀ ℝ) := f.support × f.support
abbrev firstCopyTreesOfPair {f : DerivationTree →₀ ℝ} (x : FirstTreePair f) : CopyTrees := ![x.1.val,x.2.val]

private theorem aut_norm (t : DerivationTree) :
    (firstTreeAutCount t:ℝ)*(normTree t)^2 = firstPairedOrbitWeight t := by
  simp only [firstPairedOrbitWeight,firstTreeAutCount,normTree,div_pow,pow_right_comm _ _ 2,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private theorem directed_row {f : DerivationTree →₀ ℝ} (hf : ∀ t ∈ f.support, Cactus.Proper t) (s : CopyTrees) :
    (∑ y : FirstTreePair f, (firstDirectedCopyCapacity s (firstCopyTreesOfPair y):ℝ)*(normTree y.1.val*normTree y.2.val)^2)
      ≤ 468*((s 0).cost:ℝ)^2*((s 1).cost:ℝ)^2 := by
  let Z := firstCopyShapeCodes s
  let a (b : Bool) (code : Z) (y : f.support) :=
    if firstShapeCodeRealizes s code.val b y.val then firstPairedOrbitWeight y.val else 0
  have ha (z : Z) (y : f.support) : 0 ≤ a false z y := by
    dsimp only [a]
    split
    · unfold firstPairedOrbitWeight
      positivity
    · exact le_rfl
  have row (b : Bool) (code : Z) : (∑ y : f.support, a b code y) ≤ 1 := by
    have h := first_code_orbit_mass hf s code.val b
    rw [Finset.sum_filter] at h
    simpa only [a,Finset.sum_coe_sort f.support (fun y => if firstShapeCodeRealizes s code.val b y then firstPairedOrbitWeight y else 0)] using h
  have entry (y : FirstTreePair f) : (firstDirectedCopyCapacity s (firstCopyTreesOfPair y):ℝ)*(normTree y.1.val*normTree y.2.val)^2 =
      ∑ z : Z, a true z y.1*a false z y.2 := by
    change (((Z.filter (fun c => firstShapeCodeRealizes s c true y.1.val ∧ firstShapeCodeRealizes s c false y.2.val)).card
      *(firstTreeAutCount y.1.val*firstTreeAutCount y.2.val):ℕ):ℝ)*_ = _
    simp only [Nat.cast_mul,mul_pow]
    rw [show ∀ C A B X Y : ℝ, C*(A*B)*(X*Y)= C*((A*X)*(B*Y)) from fun _ _ _ _ _ => by ring,
      aut_norm,aut_norm,Finset.sum_coe_sort Z (fun c => (if firstShapeCodeRealizes s c true y.1.val then firstPairedOrbitWeight y.1.val else 0)*
        (if firstShapeCodeRealizes s c false y.2.val then firstPairedOrbitWeight y.2.val else 0))]
    rw [←nsmul_eq_mul,←Finset.sum_const,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp_all
  have hcode : Z.card ≤ (2*(s 0).cost+1)*(2*(s 1).cost+1)*(4+24*((s 0).cost+(s 1).cost)) := by
    have hZ : Z.card = (Finset.univ : Finset (Addr s)).card*(firstCopyMasksFor (s 0) (s 1)).card := Finset.card_product _ _
    rw [hZ,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    change (Cactus.encode (s 0)).toShape.circles*(Cactus.encode (s 1)).toShape.circles*_ ≤ _
    rw [Cactus.encode_circles,Cactus.encode_circles]
    exact Nat.mul_le_mul_left _ (first_copy_masks_for_card _ _)
  calc
    _ = ∑ z : Z, (∑ x : f.support, a true z x)*(∑ y : f.support, a false z y) := by
      simp_rw [entry]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      simp only [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _z : Z, (1:ℝ) := Finset.sum_le_sum fun z _ => (mul_le_mul (row true z) (row false z)
      (Finset.sum_nonneg fun y _ => ha z y) zero_le_one).trans_eq (mul_one _)
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
      exact_mod_cast hcode.trans (pair_cost_price (s 0).cost_pos (s 1).cost_pos)

/-- Sum the original amplitudes of *both* tree pairs against the smaller
of the forward and reverse reconstruction capacities. -/
theorem first_reciprocal_pair_mass {f : DerivationTree →₀ ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) :
    let A := fun x : f.support × f.support => firstTreeAmplitude γ f x.1.val*firstTreeAmplitude γ f x.2.val
    (∑ x, ∑ y, A x*A y*firstReciprocalCapacity (firstCopyTreesOfPair x) (firstCopyTreesOfPair y)) ≤ 468*(FiniteForcing.costMoment γ f)^2 := by
  intro A
  let v (t : f.support) := (Real.sqrt γ)^t.val.cost*|f t.val|
  let b (x : FirstTreePair f) := v x.1*v x.2
  let s (x : FirstTreePair f) := normTree x.1.val*normTree x.2.val
  let F (x y : FirstTreePair f) := b x^2*((firstDirectedCopyCapacity (firstCopyTreesOfPair x) (firstCopyTreesOfPair y):ℝ)*s y^2)
  have ha (x : FirstTreePair f) : A x = b x*s x := by dsimp only [A,firstTreeAmplitude,b,s,v]; ring
  have entry (x y : FirstTreePair f) : 2*(A x*A y*firstReciprocalCapacity (firstCopyTreesOfPair x) (firstCopyTreesOfPair y)) ≤ F x y + F y x := by
    let n := firstReciprocalCapacity (firstCopyTreesOfPair x) (firstCopyTreesOfPair y)
    have hmin : (n:ℝ) ≤ firstDirectedCopyCapacity (firstCopyTreesOfPair x) (firstCopyTreesOfPair y) := by exact_mod_cast min_le_left _ _
    have hrev : (n:ℝ) ≤ firstDirectedCopyCapacity (firstCopyTreesOfPair y) (firstCopyTreesOfPair x) := by exact_mod_cast min_le_right _ _
    have am : 2*((b x*s y)*(b y*s x)) ≤ (b x*s y)^2+(b y*s x)^2 := by nlinarith only [sq_nonneg (b x*s y-b y*s x)]
    have h := mul_le_mul_of_nonneg_right am (Nat.cast_nonneg (α:=ℝ) n)
    have h2 := add_le_add (mul_le_mul_of_nonneg_left hmin (sq_nonneg (b x*s y))) (mul_le_mul_of_nonneg_left hrev (sq_nonneg (b y*s x)))
    rw [ha,ha]
    change 2*(b x*s x*(b y*s y)*(n:ℝ)) ≤ _
    dsimp only [F]
    nlinarith only [h,h2]
  let m (t : f.support) := γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^2
  have hm : ∑ t, m t = FiniteForcing.costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have vb (x : f.support) : (v x)^2 = γ^x.val.cost*(f x.val)^2 := by
    simp only [v,mul_pow,pow_right_comm _ _ 2,Real.sq_sqrt hγ,sq_abs]
  have hb (x : FirstTreePair f) : ∑ y, F x y ≤ 468*m x.1*m x.2 := by
    dsimp only [F]
    rw [←Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (directed_row hf (firstCopyTreesOfPair x)) (sq_nonneg (b x))).trans_eq
    change (v x.1*v x.2)^2*(468*(x.1.val.cost:ℝ)^2*(x.2.val.cost:ℝ)^2) = _
    rw [mul_pow,vb,vb]
    dsimp only [m]; ring
  have sumF : (∑ x, ∑ y, F x y) ≤ 468*(FiniteForcing.costMoment γ f)^2 := by
    apply (Finset.sum_le_sum (s:=Finset.univ) fun x _ => hb x).trans_eq
    rw [Fintype.sum_prod_type]
    simp only [←Finset.mul_sum,←Finset.sum_mul,hm]
    ring
  have hall := Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun y _ => entry x y
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hall
  rw [Finset.sum_comm (f:=fun x y => F y x)] at hall
  linarith only [hall,sumF]

end EllipsoidFitting.Roadmap.ProfileEscape
