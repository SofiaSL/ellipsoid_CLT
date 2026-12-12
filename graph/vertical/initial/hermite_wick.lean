import graph.joint.row
import graph.vertical.mp_collision_recurrence
import graph.horizontal.space_support
import graph.coarse.compression_entropy
import graph.cactus_separator
import graph.trace.overlap
import random_matrix.hermite_wick

/-!
# Hermite wick

This module collects the following parts, each in its own section:

- `forced_packet_count`: Exact matching and anchor reductions in actual row-class packets
- `hermite_terms`: Literal marked Hermite terms of the compensated initial wrap
- `hermite_wick`: Exact numerical-coordinate Wick inputs for initial collision terms
-/

/-! ## `forced_packet_count` -/

section

/-! # Exact matching and anchor reductions in actual row-class packets

The existing Wick fixed-partner equivalence deletes a literal forced edge.
One known normal endpoint also removes one endpoint-address factor. These
are exact restricted ClassPacket counts; no global partition refund or
minimal-configuration count is asserted here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open OriginalEstimatesProof.JointRowPartition Wick

/-- Specialize the existing fixed-partner deletion equivalence, retaining
its exact cardinal consequence for a genuinely prescribed mate. -/
theorem fixedMatePairing_natCard {α : Type*} [Fintype α]
    (a b : α) (hab : a≠b) (n : ℕ) (hcard : Fintype.card α=2*(n+1)) :
    Nat.card {P : Wick.Pairing (id : α → α) // P.val a=b}=
      Wick.unrestrictedPairingCount n := by
  classical
  let c : {c : α // (id : α → α) c≠id a} := ⟨b,hab.symm⟩
  let E : {P : Wick.Pairing (id : α → α) // P.val a=b} ≃
      {P : Wick.Pairing (id : α → α) // Wick.partner a P=c} :=
    Equiv.subtypeEquivRight (fun P => by
      constructor
      · intro h
        exact Subtype.ext h
      · intro h
        exact congrArg Subtype.val h)
  rw [Nat.card_congr (E.trans (Wick.fiberEquiv (id : α → α) a c))]
  apply Wick.pairing_card_of_injective_color n (Wick.Remaining a b) α
  · rw [Wick.card_remaining hab,hcard]
    omega
  · exact Subtype.val_injective

abbrev FixedMateClassPacket {M : ℕ} (N : ℕ) (R : Setoid (Fin M))
    (q : Quotient R) (a b : ClassSlots R q) :=
  {P : ClassPacket N R q // P.2.2.val a=b}

abbrev FixedLeftAnchorClassPacket {M : ℕ} (N : ℕ) (R : Setoid (Fin M))
    (q : Quotient R) (a b : ClassSlots R q) (anchor : Fin N) :=
  {P : ClassPacket N R q // P.1=anchor ∧ P.2.2.val a=b}

abbrev FixedRightAnchorClassPacket {M : ℕ} (N : ℕ) (R : Setoid (Fin M))
    (q : Quotient R) (a b : ClassSlots R q) (anchor : Fin N) :=
  {P : ClassPacket N R q // P.2.1=anchor ∧ P.2.2.val a=b}

private def fixedMateClassPacketEquiv {M : ℕ} (N : ℕ) (R : Setoid (Fin M))
    (q : Quotient R) (a b : ClassSlots R q) :
    FixedMateClassPacket N R q a b ≃
      Fin N × Fin N × {P : Wick.Pairing (id : ClassSlots R q → ClassSlots R q) // P.val a=b} where
  toFun P := (P.val.1,P.val.2.1,⟨P.val.2.2,P.property⟩)
  invFun z := ⟨(z.1,z.2.1,z.2.2.val),z.2.2.property⟩
  left_inv P := by rcases P with ⟨⟨l,r,W⟩,h⟩;rfl
  right_inv z := by rcases z with ⟨l,r,W⟩;rfl

private def fixedLeftAnchorClassPacketEquiv {M : ℕ} (N : ℕ) (R : Setoid (Fin M))
    (q : Quotient R) (a b : ClassSlots R q) (anchor : Fin N) :
    FixedLeftAnchorClassPacket N R q a b anchor ≃
      Fin N × {P : Wick.Pairing (id : ClassSlots R q → ClassSlots R q) // P.val a=b} where
  toFun P := (P.val.2.1,⟨P.val.2.2,P.property.2⟩)
  invFun z := ⟨(anchor,z.1,z.2.val),rfl,z.2.property⟩
  left_inv P := by
    rcases P with ⟨⟨l,r,W⟩,hl,hW⟩
    change l=anchor at hl
    subst l
    rfl
  right_inv z := by rcases z with ⟨r,W⟩;rfl

private def fixedRightAnchorClassPacketEquiv {M : ℕ} (N : ℕ) (R : Setoid (Fin M))
    (q : Quotient R) (a b : ClassSlots R q) (anchor : Fin N) :
    FixedRightAnchorClassPacket N R q a b anchor ≃
      Fin N × {P : Wick.Pairing (id : ClassSlots R q → ClassSlots R q) // P.val a=b} where
  toFun P := (P.val.1,⟨P.val.2.2,P.property.2⟩)
  invFun z := ⟨(z.1,anchor,z.2.val),rfl,z.2.property⟩
  left_inv P := by
    rcases P with ⟨⟨l,r,W⟩,hr,hW⟩
    change r=anchor at hr
    subst r
    rfl
  right_inv z := by rcases z with ⟨l,W⟩;rfl

noncomputable def forcedClassPairingCount {M : ℕ} (R : Setoid (Fin M)) (q : Quotient R) : ℕ :=
  Wick.unrestrictedPairingCount (2*(blockSize (ofSetoid R) (classIndex R q)+2)-1)

theorem classSlots_fixedMate_natCard {M : ℕ} (R : Setoid (Fin M)) (q : Quotient R)
    (a b : ClassSlots R q) (hab : a≠b) :
    Nat.card {P : Wick.Pairing (id : ClassSlots R q → ClassSlots R q) // P.val a=b}=
      forcedClassPairingCount R q := by
  apply fixedMatePairing_natCard a b hab
  rw [card_ClassSlots]
  omega

/-- A literal fixed edge removes exactly one matching-pair factor. -/
theorem classPairingCount_eq_forced {M : ℕ} (R : Setoid (Fin M)) (q : Quotient R) :
    Wick.middleRowPairingCount (blockSize (ofSetoid R) (classIndex R q))=
      (4*blockSize (ofSetoid R) (classIndex R q)+7)*forcedClassPairingCount R q := by
  unfold Wick.middleRowPairingCount forcedClassPairingCount
  have hn : 2*(blockSize (ofSetoid R) (classIndex R q)+2)=
      (2*(blockSize (ofSetoid R) (classIndex R q)+2)-1)+1 := by omega
  rw [hn,Wick.unrestrictedPairingCount_succ]
  congr 1
  omega

theorem fixedMateClassPacket_natCard {M : ℕ} (N : ℕ) (R : Setoid (Fin M))
    (q : Quotient R) (a b : ClassSlots R q) (hab : a≠b) :
    Nat.card (FixedMateClassPacket N R q a b)=N^2*forcedClassPairingCount R q := by
  rw [Nat.card_congr (fixedMateClassPacketEquiv N R q a b)]
  simp only [Nat.card_prod,Nat.card_fin,classSlots_fixedMate_natCard R q a b hab]
  ring

/-- When the old row is the first normal representative, its stored literal
anchor fixes the left endpoint, independently of the matching restriction. -/
theorem fixedLeftAnchorClassPacket_natCard {M : ℕ} (N : ℕ) (R : Setoid (Fin M))
    (q : Quotient R) (a b : ClassSlots R q) (hab : a≠b) (anchor : Fin N) :
    Nat.card (FixedLeftAnchorClassPacket N R q a b anchor)=N*forcedClassPairingCount R q := by
  rw [Nat.card_congr (fixedLeftAnchorClassPacketEquiv N R q a b anchor)]
  simp only [Nat.card_prod,Nat.card_fin,classSlots_fixedMate_natCard R q a b hab]

/-- The right normal endpoint has the same exact one-address count. -/
theorem fixedRightAnchorClassPacket_natCard {M : ℕ} (N : ℕ) (R : Setoid (Fin M))
    (q : Quotient R) (a b : ClassSlots R q) (hab : a≠b) (anchor : Fin N) :
    Nat.card (FixedRightAnchorClassPacket N R q a b anchor)=N*forcedClassPairingCount R q := by
  rw [Nat.card_congr (fixedRightAnchorClassPacketEquiv N R q a b anchor)]
  simp only [Nat.card_prod,Nat.card_fin,classSlots_fixedMate_natCard R q a b hab]

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `hermite_terms` -/

section

/-!
# Literal marked Hermite terms of the compensated initial wrap

The original source labels stay injective.  The five positive sectors are
one repeated sample row, the three higher-Hermite pair terms, and the other
fresh-row coordinate collisions.  No within-block injectivity is asserted
for the new root together with the source: that is precisely the recorded
collision. The deterministic used-row correction is retained separately.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.InitialWrapHermite

open WrapProductBridge SeedFirstWrapContractions FreshBoundaryPairContractions
  VerticalMPCollision HorizontalSpaceSupport

abbrev Factor (τ : FramedShape) :=
  (Fin τ.squares × Fin (τ.interior + 2)) ⊕ Fin 4

/-- Sectors 0 and 4 retain the four new first-Hermite factors. Sectors
1, 2, 3 are respectively h₂h₂, h₂/d, and its reverse orientation. -/
def extraDegree (k : Fin 5) (u : Fin 4) : ℕ :=
  if k = 0 ∨ k = 4 then 1 else
  if k = 1 then if u.val < 2 then 2 else 0 else
  if k = 2 then if u = 0 then 2 else 0 else
  if u = 1 then 2 else 0

def degree (τ : FramedShape) (k : Fin 5) : Factor τ → ℕ :=
  Sum.elim (fun x => τ.edge x.1 x.2) (extraDegree k)

def extraCoordinate {d m : ℕ} (τ : FramedShape) (a : Fin m)
    (c : Fin (τ.interior + 2) ↪ Fin d) (i j : Fin d) : Fin 4 → Fin m × Fin d :=
  ![(a,i),(a,j),(a,c τ.toShape.left),(a,c τ.toShape.right)]

def coordinate {d m : ℕ} (τ : FramedShape) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) : Factor τ → Fin m × Fin d :=
  Sum.elim (fun x => (s x.1,c x.2)) (extraCoordinate τ a c i j)

noncomputable def termProduct {d m : ℕ} (τ : FramedShape) (k : Fin 5)
    (v : Fin m → Fin d → ℝ) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) : ℝ :=
  ∏ x : Factor τ, (sampleHermite d (degree τ k x)).eval
    (v (coordinate τ a s c i j x).1 (coordinate τ a s c i j x).2)

theorem termProduct_factor {d m : ℕ} (τ : FramedShape) (k : Fin 5)
    (v : Fin m → Fin d → ℝ) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) :
    termProduct τ k v a s c i j =
      τ.toShape.labelingWeight v s c *
        ∏ u : Fin 4, (sampleHermite d (extraDegree k u)).eval
          (v (extraCoordinate τ a c i j u).1 (extraCoordinate τ a c i j u).2) := by
  unfold termProduct
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

/-- The marker is literal source-label equality, a retained positive Hermite
factor, or a fresh-row coordinate collision other than the two leading pairs. -/
def Marked {d m : ℕ} (τ : FramedShape) (k : Fin 5) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) : Prop :=
  if k = 0 then a ∈ Set.range s else
  if k = 4 then a ∉ Set.range s ∧ (i ∈ Set.range c ∨ j ∈ Set.range c) ∧
    ¬boundaryPairMatch τ c i j else
  a ∉ Set.range s ∧ boundaryPairMatch τ c i j

noncomputable def coefficient (d : ℕ) (k : Fin 5) : ℝ :=
  if k = 2 ∨ k = 3 then 1 / (d : ℝ) else 1

/-- A fixed source labeling contributes exactly the five positive sectors. -/
theorem sum_marked_terms {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) :
    (∑ k : Fin 5, if Marked τ k a s c i j then
      coefficient d k * termProduct τ k v a s c i j else 0) =
      (if a ∈ Set.range s then interaction τ v a s c i j else 0) +
      (if a ∉ Set.range s ∧ boundaryPairMatch τ c i j then
        PairLinearization.pairRemainder d (v a i) (v a j) *
          τ.toShape.labelingWeight v s c else 0) +
      (if a ∉ Set.range s ∧ (i ∈ Set.range c ∨ j ∈ Set.range c) ∧
          ¬boundaryPairMatch τ c i j then interaction τ v a s c i j else 0) := by
  simp_rw [termProduct_factor]
  by_cases ha : a ∈ Set.range s <;>
    by_cases hp : boundaryPairMatch τ c i j <;>
    by_cases hc : i ∈ Set.range c ∨ j ∈ Set.range c <;>
    norm_num [Fin.sum_univ_succ, Marked, coefficient, extraDegree, extraCoordinate,
      Fin.prod_univ_four, ha, hp, hc, interaction, PairLinearization.pairRemainder] <;> ring

noncomputable def positiveInitialSum {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        ∑ k : Fin 5, if Marked τ k a s c i j then
          coefficient d k * termProduct τ k v a s c i j else 0

private theorem sum_fresh_labels {n m : ℕ} (s : Fin n ↪ Fin m) (F : Fin m → ℝ) :
    (∑ a ∈ (Finset.univ.map s)ᶜ, F a) =
      ∑ a : Fin m, if a ∉ Set.range s then F a else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp [Set.mem_range]

theorem boundaryPairRemainder_apply {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    boundaryPairRemainder τ v i j =
      ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
        ∑ c : Fin (τ.interior + 2) ↪ Fin d,
          if a ∉ Set.range s ∧ boundaryPairMatch τ c i j then
            PairLinearization.pairRemainder d (v a i) (v a j) *
              τ.toShape.labelingWeight v s c else 0 := by
  simp only [boundaryPairRemainder, ite_eq_right hij]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hp : boundaryPairMatch τ c i j
  · simp only [hp, ite_true, and_true]
    rw [Finset.sum_mul, sum_fresh_labels]
  · simp [hp]

/-- Exact finite marked Hermite expansion of the actual compensated matrix. -/
theorem compensatedWrapCollision_eq_marked_terms {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    compensatedWrapCollision τ v = positiveInitialSum τ v -
      ((τ.squares : ℝ) / (d : ℝ) ^ 2) •
        (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [compensatedWrapCollision, positiveInitialSum, repeatedSampleCollision,
      boundaryPairRemainder, otherFreshCoordinateCollision, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, ite_true,
      FramedShape.matrix_diag_eq_zero, add_zero, smul_zero, sub_zero]
  · simp only [compensatedWrapCollision, positiveInitialSum, repeatedSampleCollision,
      otherFreshCoordinateCollision, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.transpose_apply, ite_eq_right hij]
    rw [boundaryPairRemainder_apply τ v i j hij]
    simp_rw [sum_marked_terms]
    simp only [Finset.sum_add_distrib]

/-- All term Hermite degrees obey the actual proper-source bound. -/
theorem degree_le_two_of_horizontalSpace {H : ProperRecursion.FramedCombination}
    (hH : H ∈ horizontalSpace) (τ : FramedShape) (hτ : τ ∈ H.support)
    (k : Fin 5) (x : Factor τ) : degree τ k x ≤ 2 := by
  cases x with
  | inl x => exact OriginalEstimatesProof.horizontalSpace_support_lowIndices hH τ hτ _ _
  | inr u => simp only [degree, Sum.elim_inr, extraDegree]; split_ifs <;> omega

/-- Every actual Fourier factor uses one of the counted source/root sample
labels and one of the counted source/exterior coordinate labels. -/
theorem coordinate_mem_label_sets {d m : ℕ} (τ : FramedShape) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) (x : Factor τ) :
    (coordinate τ a s c i j x).1 ∈ insert a (Finset.univ.map s) ∧
      (coordinate τ a s c i j x).2 ∈ insert i (insert j (Finset.univ.map c)) := by
  have hs (b : Fin τ.squares) : s b ∈ Finset.univ.map s :=
    Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
  have hc (u : Fin (τ.interior + 2)) : c u ∈ Finset.univ.map c :=
    Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
  cases x with
  | inl x =>
    exact ⟨Finset.mem_insert_of_mem (hs x.1),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hc x.2))⟩
  | inr u =>
    fin_cases u <;> simp [coordinate, extraCoordinate] <;>
      exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- The initial terms introduce at most one sample and the two exterior
coordinates, without using an auxiliary vertical cutoff. -/
theorem numeric_address_count_le_original_budget {d m Dv : ℕ}
    (τ : FramedShape) (hτ : τ.toShape.vertexCount ≤ Dv) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior + 2) ↪ Fin d)
    (i j : Fin d) :
    (insert a (Finset.univ.map s)).card +
      (insert i (insert j (Finset.univ.map c))).card ≤ Dv + 7 := by
  have hs := Finset.card_insert_le a (Finset.univ.map s)
  have hi := Finset.card_insert_le i (insert j (Finset.univ.map c))
  have hj := Finset.card_insert_le j (Finset.univ.map c)
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hs hj
  change τ.squares + (τ.interior + 2) ≤ Dv at hτ
  omega

/-- The grammar supplies the actual four slots on every old source row. -/
theorem degreeFourRows_of_horizontalShape {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) : τ.DegreeFourRows := by
  obtain ⟨j, hj, ts, hp, rfl⟩ := hτ
  apply FramedShape.chain_degreeFourRows
  intro σ hσ
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hσ
  exact Cactus.encode_degreeFourRows _

/-- The two h₂/d sectors lose exactly two slots and retain one explicit
inverse-dimension factor. Every sector therefore has the same homogeneous
Gaussian normalization as a single additional sample row. -/
theorem total_degree_with_coefficient_of_rows (τ : FramedShape)
    (hrows : τ.DegreeFourRows) (k : Fin 5) :
    (∑ x : Factor τ, degree τ k x) +
      (if k = 2 ∨ k = 3 then 2 else 0) = 4 * (τ.squares + 1) := by
  have hrow (b : Fin τ.squares) :
      (∑ c : Fin (τ.interior + 2), τ.edge b c) = 4 := hrows b b.isLt
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change ((∑ b : Fin τ.squares, ∑ c : Fin (τ.interior + 2), τ.edge b c) +
    ∑ u : Fin 4, extraDegree k u) + _ = _
  simp_rw [hrow]
  fin_cases k <;> norm_num [extraDegree, Fin.sum_univ_succ] <;> omega

theorem total_degree_with_coefficient (τ : FramedShape)
    (hτ : ProperHorizontalShape τ) (k : Fin 5) :
    (∑ x : Factor τ, degree τ k x) +
      (if k = 2 ∨ k = 3 then 2 else 0) = 4 * (τ.squares + 1) :=
  total_degree_with_coefficient_of_rows τ (degreeFourRows_of_horizontalShape hτ) k

/-- The finite sector choice costs at most five, independently of an
auxiliary vertical cutoff and of the original source vertex count. -/
theorem sum_abs_coefficient_le_five {d : ℕ} (hd : 1 ≤ d) :
    (∑ k : Fin 5, |coefficient d k|) ≤ 5 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hdR
  have hq : 1 / (d : ℝ) ≤ 1 := (div_le_one hdpos).2 hdR
  have hq0 : 0 ≤ 1 / (d : ℝ) := div_nonneg (by norm_num) hdpos.le
  calc
    _ ≤ ∑ _k : Fin 5, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k = 2 ∨ k = 3
      · simpa only [coefficient, hk, ite_true, abs_of_nonneg hq0] using hq
      · simp [coefficient, hk]
    _ = 5 := by norm_num

end EllipsoidFitting.Graph.InitialWrapHermite

end

/-! ## `hermite_wick` -/

section

/-!
# Exact numerical-coordinate Wick inputs for initial collision terms

Every original source factor and every retained root factor has its own
Hermite color.  Pairings are genuine colored involutions on the original
slots; numerical coordinate equality is imposed without assuming any
additional independence or any unproved collision count.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.InitialWrapHermite

/-- Restrict a literal factor's degree to its actual numeric coordinate. -/
def numericDegree {F : Type*} (r : F → ℕ) {d m : ℕ}
    (label : F → Fin m × Fin d) (q : Fin m × Fin d) (x : F) : ℕ :=
  if label x = q then r x else 0

abbrev NumericSlots {F : Type*} (r : F → ℕ) {d m : ℕ}
    (label : F → Fin m × Fin d) (q : Fin m × Fin d) :=
  Σ x : F, Fin (numericDegree r label q x)

abbrev NumericPairing {F : Type*} (r : F → ℕ) {d m : ℕ}
    (label : F → Fin m × Fin d) (q : Fin m × Fin d) :=
  Wick.Pairing (fun x : NumericSlots r label q => x.1)

/-- Exact Wick formula for the actual coordinate array of finite Hermite
factors, allowing all recorded collisions between those coordinates. -/
theorem integral_numeric_hermite_product {F : Type*} [Fintype F]
    {d m : ℕ} (r : F → ℕ) (label : F → Fin m × Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ x : F, (sampleHermite d (r x)).eval (v (label x).1 (label x).2))
        ∂gaussianSample d m) =
    ∏ q : Fin m × Fin d,
      (Nat.card (NumericPairing r label q) : ℝ) *
        (d : ℝ)⁻¹ ^ ((∑ x : F, numericDegree r label q x) / 2) := by
  rw [TraceWords.integral_labeled_product label
    (fun x z => (sampleHermite d (r x)).eval z)]
  apply Finset.prod_congr rfl
  intro q _
  have hprod (x : ℝ) :
      (∏ f : F, if label f = q then (sampleHermite d (r f)).eval x else 1) =
        ∏ f : F, (sampleHermite d (numericDegree r label q f)).eval x := by
    apply Finset.prod_congr rfl
    intro f _
    by_cases hf : label f = q <;> simp [numericDegree, hf]
  simp_rw [hprod]
  exact Wick.hermite_product_wick_expansion_fintype d (numericDegree r label q)

/-- The compensated-wrap summands have concrete original-slot Wick inputs. -/
theorem integral_termProduct {d m : ℕ} (τ : FramedShape) (k : Fin 5)
    (a : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior + 2) ↪ Fin d) (i j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, termProduct τ k v a s c i j ∂gaussianSample d m) =
      ∏ q : Fin m × Fin d,
        (Nat.card (NumericPairing (degree τ k) (coordinate τ a s c i j) q) : ℝ) *
          (d : ℝ)⁻¹ ^
            ((∑ x : Factor τ, numericDegree (degree τ k) (coordinate τ a s c i j) q x) / 2) := by
  exact integral_numeric_hermite_product (degree τ k) (coordinate τ a s c i j)

/-- Arbitrary trace-product copies retain their original factor colors and
sample-coordinate labels; the shared trace endpoints may already coincide. -/
theorem integral_product_termProduct {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (a : B → Fin m)
    (s : ∀ b, Fin (τ b).squares ↪ Fin m)
    (c : ∀ b, Fin ((τ b).interior + 2) ↪ Fin d) (i j : B → Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ b : B, termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b))
        ∂gaussianSample d m) =
      ∏ q : Fin m × Fin d,
        (Nat.card (NumericPairing
          (fun x : Σ b : B, Factor (τ b) => degree (τ x.1) (k x.1) x.2)
          (fun x : Σ b : B, Factor (τ b) =>
            coordinate (τ x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2) q) : ℝ) *
          (d : ℝ)⁻¹ ^
            ((∑ x : Σ b : B, Factor (τ b),
              numericDegree
                (fun y : Σ b : B, Factor (τ b) => degree (τ y.1) (k y.1) y.2)
                (fun y : Σ b : B, Factor (τ b) =>
                  coordinate (τ y.1) (a y.1) (s y.1) (c y.1) (i y.1) (j y.1) y.2) q x) / 2) := by
  have hprod (v : Fin m → Fin d → ℝ) :
      (∏ b : B, termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b)) =
      ∏ x : Σ b : B, Factor (τ b),
        (sampleHermite d (degree (τ x.1) (k x.1) x.2)).eval
          (v (coordinate (τ x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2).1
            (coordinate (τ x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2).2) := by
    exact (Fintype.prod_sigma' (fun b (x : Factor (τ b)) =>
      (sampleHermite d (degree (τ b) (k b) x)).eval
        (v (coordinate (τ b) (a b) (s b) (c b) (i b) (j b) x).1
          (coordinate (τ b) (a b) (s b) (c b) (i b) (j b) x).2))).symm
  simp_rw [hprod]
  exact integral_numeric_hermite_product _ _

/-- A nonzero actual term expectation supplies an actual pairing at every
used coordinate; no pairing-existence hypothesis is passed to the count. -/
theorem numeric_pairing_nonempty_of_integral_ne_zero {F : Type*} [Fintype F]
    {d m : ℕ} (r : F → ℕ) (label : F → Fin m × Fin d)
    (h : (∫ v : Fin m → Fin d → ℝ,
      (∏ x : F, (sampleHermite d (r x)).eval (v (label x).1 (label x).2))
        ∂gaussianSample d m) ≠ 0) (q : Fin m × Fin d) :
    Nonempty (NumericPairing r label q) := by
  rw [integral_numeric_hermite_product] at h
  have hfactor := Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ q)
  have hcard : Nat.card (NumericPairing r label q) ≠ 0 := by
    intro hz
    apply hfactor
    simp [hz]
  exact (Nat.card_ne_zero.mp hcard).1

end EllipsoidFitting.Graph.InitialWrapHermite

end
