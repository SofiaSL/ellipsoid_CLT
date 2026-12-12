import graph.unrestricted_wick_pairing_count
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Row

This module collects the following parts, each in its own section:

- `row_partition_code`: Canonical partitions of a fixed set of middle occurrences
- `row_partition_cover`: Every actual partition has a canonical-growth partition code
- `row_partition_wick_count`: Joint counting of middle-row classes, endpoint anchors and Wick matchings
- `row_wick_packet`: Injective encoding of actual row-fiber Wick packets
-/

/-! ## `row_partition_code` -/

section

/-!
# Canonical partitions of a fixed set of middle occurrences

The next occurrence either starts a new block or joins one existing block.
Block numbers are their birth order.  The actual fibers below partition
`Fin M`; their sizes are the sizes used by the Wick decoration count.
No choice of the ambient support is included in this type.
-/

open scoped BigOperators

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

@[reducible] private def extendedCount (b : ℕ) : Option (Fin b) → ℕ
  | none => b+1
  | some _ => b

private def extendedSize {b : ℕ} (s : Fin b → ℕ) :
    (j : Option (Fin b)) → Fin (extendedCount b j) → ℕ
  | none => Fin.lastCases 1 s
  | some i => fun a => s a + if a = i then 1 else 0

private def extendedBlock {M b : ℕ} (f : Fin M → Fin b) :
    (j : Option (Fin b)) → Fin (M+1) → Fin (extendedCount b j)
  | none => Fin.lastCases (Fin.last b) (fun a => (f a).castSucc)
  | some i => Fin.lastCases i f

private structure Family (M : ℕ) where
  Carrier : Type
  count : Carrier → ℕ
  size : (p : Carrier) → Fin (count p) → ℕ
  block : (p : Carrier) → Fin M → Fin (count p)

@[reducible] private def family : (M : ℕ) → Family M
  | 0 => {
      Carrier := PUnit
      count := fun _ => 0
      size := fun _ => Fin.elim0
      block := fun _ => Fin.elim0 }
  | M+1 => {
      Carrier := Σ p : (family M).Carrier, Option (Fin ((family M).count p))
      count := fun p => extendedCount ((family M).count p.1) p.2
      size := fun p => extendedSize ((family M).size p.1) p.2
      block := fun p => extendedBlock ((family M).block p.1) p.2 }

abbrev Code (M : ℕ) : Type := (family M).Carrier

abbrev blockCount {M : ℕ} (p : Code M) : ℕ := (family M).count p

abbrev blockSize {M : ℕ} (p : Code M) : Fin (blockCount p) → ℕ := (family M).size p

abbrev blockOf {M : ℕ} (p : Code M) : Fin M → Fin (blockCount p) := (family M).block p

def fresh {M : ℕ} (p : Code M) : Code (M+1) := ⟨p, none⟩

def join {M : ℕ} (p : Code M) (i : Fin (blockCount p)) : Code (M+1) := ⟨p, some i⟩

noncomputable instance jointRowPartitionCodeFintype (M : ℕ) : Fintype (Code M) := by
  induction M with
  | zero => change Fintype PUnit; infer_instance
  | succ M ih =>
      change Fintype (Σ p : Code M, Option (Fin (blockCount p)))
      letI := ih
      infer_instance

@[simp] theorem blockCount_fresh {M : ℕ} (p : Code M) :
    blockCount (fresh p) = blockCount p + 1 := rfl

@[simp] theorem blockCount_join {M : ℕ} (p : Code M) (i : Fin (blockCount p)) :
    blockCount (join p i) = blockCount p := rfl

@[simp] theorem blockSize_fresh_castSucc {M : ℕ} (p : Code M) (i : Fin (blockCount p)) :
    blockSize (fresh p) i.castSucc = blockSize p i := by
  change (Fin.lastCases 1 (blockSize p) : Fin (blockCount p+1) → ℕ) i.castSucc = _
  simp

@[simp] theorem blockSize_fresh_last {M : ℕ} (p : Code M) :
    blockSize (fresh p) (Fin.last (blockCount p)) = 1 := by
  change (Fin.lastCases 1 (blockSize p) : Fin (blockCount p+1) → ℕ)
    (Fin.last (blockCount p)) = _
  simp

@[simp] theorem blockSize_join {M : ℕ} (p : Code M) (i a : Fin (blockCount p)) :
    blockSize (join p i) a = blockSize p a + if a = i then 1 else 0 := rfl

@[simp] theorem blockOf_fresh_castSucc {M : ℕ} (p : Code M) (a : Fin M) :
    blockOf (fresh p) a.castSucc = (blockOf p a).castSucc := by
  change (Fin.lastCases (Fin.last (blockCount p))
    (fun a => (blockOf p a).castSucc) : Fin (M+1) → Fin (blockCount p+1)) a.castSucc = _
  simp

@[simp] theorem blockOf_fresh_last {M : ℕ} (p : Code M) :
    blockOf (fresh p) (Fin.last M) = Fin.last (blockCount p) := by
  change (Fin.lastCases (Fin.last (blockCount p))
    (fun a => (blockOf p a).castSucc) : Fin (M+1) → Fin (blockCount p+1)) (Fin.last M) = _
  simp

@[simp] theorem blockOf_join_castSucc {M : ℕ} (p : Code M)
    (i : Fin (blockCount p)) (a : Fin M) :
    blockOf (join p i) a.castSucc = blockOf p a := by
  change (Fin.lastCases i (blockOf p) : Fin (M+1) → Fin (blockCount p)) a.castSucc = _
  simp

@[simp] theorem blockOf_join_last {M : ℕ} (p : Code M) (i : Fin (blockCount p)) :
    blockOf (join p i) (Fin.last M) = i := by
  change (Fin.lastCases i (blockOf p) : Fin (M+1) → Fin (blockCount p)) (Fin.last M) = _
  simp

theorem blockSize_pos (M : ℕ) : ∀ (p : Code M) (i : Fin (blockCount p)),
    0 < blockSize p i := by
  induction M with
  | zero => intro p i; exact Fin.elim0 i
  | succ M ih =>
      rintro ⟨p, j⟩ i
      cases j with
      | none =>
          change 0 < (Fin.lastCases 1 (blockSize p) : Fin (blockCount p+1) → ℕ) i
          refine Fin.lastCases ?_ (fun a => ?_) i
          · simp
          · simpa using ih p a
      | some a =>
          change 0 < blockSize p i + if i = a then 1 else 0
          exact (ih p i).trans_le (Nat.le_add_right _ _)

theorem sum_blockSize (M : ℕ) : ∀ p : Code M, ∑ i, blockSize p i = M := by
  induction M with
  | zero => intro p; rfl
  | succ M ih =>
      rintro ⟨p, j⟩
      cases j with
      | none =>
          change (∑ i : Fin (blockCount p+1), Fin.lastCases 1 (blockSize p) i) = M+1
          rw [Fin.sum_univ_castSucc]
          simp [ih]
      | some a =>
          change (∑ i : Fin (blockCount p), (blockSize p i + if i = a then 1 else 0)) = M+1
          simp only [Finset.sum_add_distrib]
          rw [ih]
          simp

theorem blockOf_surjective (M : ℕ) : ∀ p : Code M, Function.Surjective (blockOf p) := by
  induction M with
  | zero => intro p i; exact Fin.elim0 i
  | succ M ih =>
      rintro ⟨p, j⟩ i
      cases j with
      | none =>
          change ∃ a, blockOf (fresh p) a = i
          refine Fin.lastCases ?_ (fun b => ?_) i
          · exact ⟨Fin.last M, blockOf_fresh_last p⟩
          · obtain ⟨a, ha⟩ := ih p b
            exact ⟨a.castSucc, (blockOf_fresh_castSucc p a).trans (congrArg Fin.castSucc ha)⟩
      | some b =>
          change ∃ a, blockOf (join p b) a = i
          obtain ⟨a, ha⟩ := ih p i
          exact ⟨a.castSucc, (blockOf_join_castSucc p b a).trans ha⟩

theorem fiber_sum_eq_blockSize (M : ℕ) : ∀ (p : Code M) (i : Fin (blockCount p)),
    (∑ a : Fin M, if blockOf p a = i then 1 else 0) = blockSize p i := by
  induction M with
  | zero => intro p i; exact Fin.elim0 i
  | succ M ih =>
      rintro ⟨p, j⟩ i
      cases j with
      | none =>
          let : DecidableEq (Fin (blockCount p+1)) := instDecidableEqFin _
          change (∑ a : Fin (M+1), if
            (Fin.lastCases (Fin.last (blockCount p)) (fun a => (blockOf p a).castSucc) :
              Fin (M+1) → Fin (blockCount p+1)) a = i then 1 else 0) =
            (Fin.lastCases 1 (blockSize p) : Fin (blockCount p+1) → ℕ) i
          refine Fin.lastCases ?_ (fun b => ?_) i
          · rw [Fin.sum_univ_castSucc]
            simp
          · rw [Fin.sum_univ_castSucc]
            simpa [Ne.symm (Fin.castSucc_ne_last b)] using ih p b
      | some b =>
          let : DecidableEq (Fin (blockCount p)) := instDecidableEqFin _
          change (∑ a : Fin (M+1), if
            (Fin.lastCases b (blockOf p) : Fin (M+1) → Fin (blockCount p)) a = i
            then 1 else 0) = blockSize p i + if i = b then 1 else 0
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last, ih]
          by_cases hbi : b = i
          · subst i
            simp
          · simp [hbi, Ne.symm hbi]

/-- The fibers are literal disjoint nonempty subsets of the fixed middle
occurrence set, and their cardinalities are the decoration parameters. -/
theorem card_fiber {M : ℕ} (p : Code M) (i : Fin (blockCount p)) :
    Fintype.card {a : Fin M // blockOf p a = i} = blockSize p i := by
  classical
  rw [Fintype.card_subtype]
  simpa only [Finset.sum_boole, Nat.cast_id] using fiber_sum_eq_blockSize M p i

def relation {M : ℕ} (p : Code M) : Setoid (Fin M) := Setoid.ker (blockOf p)

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end

/-! ## `row_partition_cover` -/

section

/-!
# Every actual partition has a canonical-growth partition code

This coverage theorem connects the finite recursive partition type to
arbitrary equivalence relations on the fixed middle-occurrence set.  It
does not choose or count that ambient set.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

private theorem rowLabelEqCongr {T : Type*} {a a' b b' : T}
    (ha : a = a') (hb : b = b') : (a = b ↔ a' = b') :=
  ⟨fun h => ha.symm.trans (h.trans hb), fun h => ha.trans (h.trans hb.symm)⟩

theorem exists_relation (M : ℕ) : ∀ R : Setoid (Fin M), ∃ p : Code M, relation p = R := by
  induction M with
  | zero =>
      intro R
      refine ⟨PUnit.unit, ?_⟩
      apply Setoid.ext
      intro a
      exact Fin.elim0 a
  | succ M ih =>
      intro R
      let Rold : Setoid (Fin M) := Setoid.comap Fin.castSucc R
      obtain ⟨p, hp⟩ := ih Rold
      have hold (a b : Fin M) :
          blockOf p a = blockOf p b ↔ R a.castSucc b.castSucc := by
        change (relation p) a b ↔ Rold a b
        rw [hp]
      by_cases hex : ∃ a : Fin M, R a.castSucc (Fin.last M)
      · obtain ⟨a, ha⟩ := hex
        refine ⟨join p (blockOf p a), ?_⟩
        apply Setoid.ext
        intro x y
        change blockOf (join p (blockOf p a)) x =
          blockOf (join p (blockOf p a)) y ↔ R x y
        refine Fin.lastCases ?_ (fun b => ?_) x
        · refine Fin.lastCases ?_ (fun c => ?_) y
          · constructor
            · intro _
              exact R.refl _
            · intro _
              rfl
          · apply (rowLabelEqCongr
              (blockOf_join_last (M := M) p (blockOf p a))
              (blockOf_join_castSucc (M := M) p (blockOf p a) c)).trans
            constructor
            · intro h
              exact R.trans (R.symm ha) ((hold a c).mp h)
            · intro h
              exact (hold a c).mpr (R.trans ha h)
        · refine Fin.lastCases ?_ (fun c => ?_) y
          · apply (rowLabelEqCongr
              (blockOf_join_castSucc (M := M) p (blockOf p a) b)
              (blockOf_join_last (M := M) p (blockOf p a))).trans
            constructor
            · intro h
              exact R.trans ((hold b a).mp h) ha
            · intro h
              exact (hold b a).mpr (R.trans h (R.symm ha))
          · exact (rowLabelEqCongr
              (blockOf_join_castSucc (M := M) p (blockOf p a) b)
              (blockOf_join_castSucc (M := M) p (blockOf p a) c)).trans (hold b c)
      · have hlast (a : Fin M) : ¬ R a.castSucc (Fin.last M) := fun h => hex ⟨a,h⟩
        refine ⟨fresh p, ?_⟩
        apply Setoid.ext
        intro x y
        change blockOf (fresh p) x = blockOf (fresh p) y ↔ R x y
        refine Fin.lastCases ?_ (fun b => ?_) x
        · refine Fin.lastCases ?_ (fun c => ?_) y
          · constructor
            · intro _
              exact R.refl _
            · intro _
              rfl
          · have hne : ¬ R (Fin.last M) c.castSucc := fun h => hlast c (R.symm h)
            have hfin := Ne.symm (Fin.castSucc_ne_last (blockOf p c))
            exact (rowLabelEqCongr (blockOf_fresh_last (M := M) p)
              (blockOf_fresh_castSucc (M := M) p c)).trans (iff_of_false hfin hne)
        · refine Fin.lastCases ?_ (fun c => ?_) y
          · exact (rowLabelEqCongr (blockOf_fresh_castSucc (M := M) p b)
              (blockOf_fresh_last (M := M) p)).trans
                (iff_of_false (Fin.castSucc_ne_last _) (hlast b))
          · exact (rowLabelEqCongr (blockOf_fresh_castSucc (M := M) p b)
              (blockOf_fresh_castSucc (M := M) p c)).trans
                (Fin.castSucc_inj.trans (hold b c))

/-- A deterministic choice of the growth code loses no actual partition:
its relation recovers the original setoid exactly. -/
noncomputable def ofSetoid {M : ℕ} (R : Setoid (Fin M)) : Code M :=
  Classical.choose (exists_relation M R)

@[simp] theorem relation_ofSetoid {M : ℕ} (R : Setoid (Fin M)) :
    relation (ofSetoid R) = R := Classical.choose_spec (exists_relation M R)

theorem ofSetoid_injective (M : ℕ) : Function.Injective (@ofSetoid M) := by
  intro R S h
  simpa only [relation_ofSetoid] using congrArg relation h

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end

/-! ## `row_partition_wick_count` -/

section

/-!
# Joint counting of middle-row classes, endpoint anchors and Wick matchings

For a fixed set of `M` middle occurrences, each partition block receives
two endpoint addresses from `Fin N` and a genuine unrestricted matching on
four slots for every row, including the two endpoint rows.  Partition and
matching entropy are counted together.  Ambient support selection, circle
identifications and regular-row covariance payloads are not part of this
type or of the bound below.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

open Wick

def extensionFactor (s : ℕ) : ℕ := (4*s+11)*(4*s+9)

def weight {M : ℕ} (N : ℕ) (p : Code M) : ℕ :=
  ∏ i : Fin (blockCount p), N^2 * middleRowPairingCount (blockSize p i)

noncomputable def mass (M N : ℕ) : ℕ := ∑ p : Code M, weight N p

theorem weight_fresh {M N : ℕ} (p : Code M) :
    weight N (fresh p) = weight N p * (N^2*10395) := by
  unfold weight
  change (∏ i : Fin (blockCount p+1), N^2 * middleRowPairingCount
    ((Fin.lastCases 1 (blockSize p) : Fin (blockCount p+1) → ℕ) i)) = _
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last,
    middleRowPairingCount_one]

theorem weight_join {M N : ℕ} (p : Code M) (j : Fin (blockCount p)) :
    weight N (join p j) = weight N p * extensionFactor (blockSize p j) := by
  classical
  have heq (i : Fin (blockCount p)) :
      N^2 * middleRowPairingCount (blockSize (join p j) i) =
        (if i = j then extensionFactor (blockSize p j) else 1) *
          (N^2 * middleRowPairingCount (blockSize p i)) := by
    rw [blockSize_join]
    by_cases hij : i = j
    · subst i
      simp only [ite_true, middleRowPairingCount_succ, extensionFactor]
      ring
    · simp only [hij, ite_false, Nat.add_zero, one_mul]
  change (∏ i : Fin (blockCount p),
    N^2 * middleRowPairingCount (blockSize (join p j) i)) = _
  simp_rw [heq]
  rw [Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin (blockCount p),
      if i = j then extensionFactor (blockSize p j) else 1) =
        extensionFactor (blockSize p j) := by simp
  rw [hprod]
  exact Nat.mul_comm _ _

@[simp] theorem mass_zero (N : ℕ) : mass 0 N = 1 := by
  change (∑ _p : PUnit, (∏ _i : Fin 0, N^2 * middleRowPairingCount (Fin.elim0 _i))) = 1
  simp

/-- Exact reindexing by the block containing the newly added occurrence.
The ratios are exact cardinal ratios of complete matching sets.  No
deletion algorithm for an individual legal colored matching is assumed. -/
theorem mass_succ (M N : ℕ) :
    mass (M+1) N = ∑ p : Code M,
      weight N p * (N^2*10395 + ∑ j : Fin (blockCount p), extensionFactor (blockSize p j)) := by
  change (∑ p : (Σ q : Code M, Option (Fin (blockCount q))), weight (M := M+1) N p) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_option]
  change weight N (fresh p) + (∑ j, weight N (join p j)) = _
  simp_rw [weight_fresh, weight_join]
  rw [← Finset.mul_sum]
  ring

private theorem extensionFactor_le (s : ℕ) (hs : 1 ≤ s) :
    extensionFactor s ≤ 195*s^2 := by
  unfold extensionFactor
  have hsq : s ≤ s*s := Nat.le_mul_self s
  nlinarith

theorem sum_extensionFactor_le {M : ℕ} (p : Code M) :
    (∑ j : Fin (blockCount p), extensionFactor (blockSize p j)) ≤ 195*M^2 := by
  have hsq : (∑ j : Fin (blockCount p), (blockSize p j)^2) ≤ M^2 := by
    simpa only [sum_blockSize] using
      (Finset.sum_sq_le_sq_sum_of_nonneg
        (s := Finset.univ) (f := blockSize p) (fun _ _ => Nat.zero_le _))
  calc
    _ ≤ ∑ j : Fin (blockCount p), 195*(blockSize p j)^2 :=
      Finset.sum_le_sum (fun j _ => extensionFactor_le _ (blockSize_pos M p j))
    _ = 195*(∑ j : Fin (blockCount p), (blockSize p j)^2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 195*M^2 := Nat.mul_le_mul_left _ hsq

theorem mass_succ_le {M N : ℕ} (hMN : M ≤ N) :
    mass (M+1) N ≤ (10590*N^2)*mass M N := by
  have hsq : M^2 ≤ N^2 := Nat.pow_le_pow_left hMN 2
  rw [mass_succ, mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  calc
    _ ≤ weight N p * (N^2*10395 + 195*M^2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_extensionFactor_le p) _)
    _ ≤ weight N p * (10590*N^2) := by
      apply Nat.mul_le_mul_left
      nlinarith
    _ = _ := Nat.mul_comm _ _

theorem mass_le (M N : ℕ) (hMN : M ≤ N) :
    mass M N ≤ (10590*N^2)^M := by
  induction M with
  | zero => simp
  | succ M ih =>
      have hMN' : M ≤ N := by omega
      calc
        _ ≤ (10590*N^2)*mass M N := mass_succ_le hMN'
        _ ≤ (10590*N^2)*(10590*N^2)^M := Nat.mul_le_mul_left _ (ih hMN')
        _ = _ := (pow_succ' _ _).symm

/-- Literal endpoint addresses and unrestricted original-slot Wick data
for one exceptional row class. -/
def BlockDecoration (N s : ℕ) : Type :=
  Fin N × Fin N × Wick.Pairing (fun a : Fin (4*(s+2)) => a)

instance jointRowBlockDecorationFinite (N s : ℕ) : Finite (BlockDecoration N s) := by
  unfold BlockDecoration
  infer_instance

def DecoratedCode (M N : ℕ) : Type :=
  Σ p : Code M, ∀ j : Fin (blockCount p), BlockDecoration N (blockSize p j)

instance jointRowDecoratedCodeFinite (M N : ℕ) : Finite (DecoratedCode M N) := by
  unfold DecoratedCode
  infer_instance

theorem card_BlockDecoration (N s : ℕ) :
    Nat.card (BlockDecoration N s) = N^2 * middleRowPairingCount s := by
  simp only [BlockDecoration, Nat.card_prod, Nat.card_fin, card_middleRowPairing]
  ring

/-- The weighted sum is exactly the cardinality of the actual finite
decorated-partition type, rather than a stipulated entropy function. -/
theorem card_DecoratedCode (M N : ℕ) : Nat.card (DecoratedCode M N) = mass M N := by
  rw [DecoratedCode, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl (fun j _ => card_BlockDecoration N (blockSize p j))

theorem card_DecoratedCode_le (M N : ℕ) (hMN : M ≤ N) :
    Nat.card (DecoratedCode M N) ≤ (10590*N^2)^M := by
  rw [card_DecoratedCode]
  exact mass_le M N hMN

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end

/-! ## `row_wick_packet` -/

section

/-!
# Injective encoding of actual row-fiber Wick packets

Here the partition is an arbitrary actual setoid on the fixed middle
occurrences.  A class carries its two endpoint references and an actual
involution of its middle/endpoint row slots.  The canonical partition code
retains all these data injectively.  Circle identifications and regular-row
mates are deliberately absent from this packet.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

def unrestrictedRolePairingEquiv {A B : Type*} (e : A ≃ B) :
    Wick.Pairing (fun a : A => a) ≃ Wick.Pairing (fun b : B => b) where
  toFun P := ⟨e.symm.trans (P.val.trans e),
    fun b => by simp only [Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply, P.property.1],
    fun b h => P.property.2 (e.symm b) (e.injective (by
      simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using h))⟩
  invFun P := ⟨e.trans (P.val.trans e.symm),
    fun a => by simp only [Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply, P.property.1],
    fun a h => P.property.2 (e a) (e.symm.injective (by
      simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using h))⟩
  left_inv P := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    simp only [Equiv.trans_apply , Equiv.symm_apply_apply]
  right_inv P := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply ]

noncomputable local instance jointPacketQuotientFintype {M : ℕ} (R : Setoid (Fin M)) :
    Fintype (Quotient R) := Fintype.ofFinite _

noncomputable def classIndex {M : ℕ} (R : Setoid (Fin M)) :
    Quotient R ≃ Fin (blockCount (ofSetoid R)) := by
  let p := ofSetoid R
  let e : Quotient R ≃ Quotient (relation p) := Quotient.congrRight (fun a b =>
    Iff.of_eq (congrArg (fun S : Setoid (Fin M) => S a b) (relation_ofSetoid R).symm))
  exact e.trans (Setoid.quotientKerEquivOfSurjective
    (f := blockOf p) (blockOf_surjective M p))

@[simp] theorem classIndex_mk {M : ℕ} (R : Setoid (Fin M)) (a : Fin M) :
    classIndex R (Quotient.mk R a) = blockOf (ofSetoid R) a := rfl

abbrev MiddleFiber {M : ℕ} (R : Setoid (Fin M)) (q : Quotient R) :=
  {a : Fin M // Quotient.mk R a = q}

theorem card_middleFiber {M : ℕ} (R : Setoid (Fin M)) (q : Quotient R) :
    Fintype.card (MiddleFiber R q) = blockSize (ofSetoid R) (classIndex R q) := by
  let e : MiddleFiber R q ≃
      {a : Fin M // blockOf (ofSetoid R) a = classIndex R q} :=
    Equiv.subtypeEquivRight (fun a => by
      have he : classIndex R (Quotient.mk R a) = classIndex R q ↔
          Quotient.mk R a = q := (classIndex R).injective.eq_iff
      simpa only [classIndex_mk] using
        he.symm)
  exact (Fintype.card_congr e).trans (card_fiber _ _)

/-- Original row roles in a class: its known middle occurrences and two
distinguished endpoint rows, with the four original slots per row. -/
abbrev ClassSlots {M : ℕ} (R : Setoid (Fin M)) (q : Quotient R) :=
  (MiddleFiber R q ⊕ Fin 2) × Fin 4

theorem card_ClassSlots {M : ℕ} (R : Setoid (Fin M)) (q : Quotient R) :
    Fintype.card (ClassSlots R q) =
      4*(blockSize (ofSetoid R) (classIndex R q)+2) := by
  simp only [ClassSlots, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, card_middleFiber]
  ring

noncomputable def classSlotNumbering {M : ℕ} (R : Setoid (Fin M)) (q : Quotient R) :
    ClassSlots R q ≃ Fin (4*(blockSize (ofSetoid R) (classIndex R q)+2)) :=
  (Fintype.equivFin _).trans (finCongr (card_ClassSlots R q))

abbrev ClassPacket {M : ℕ} (N : ℕ) (R : Setoid (Fin M)) (q : Quotient R) : Type :=
  Fin N × Fin N × Wick.Pairing (fun a : ClassSlots R q => a)

def ActualPacket (M N : ℕ) : Type :=
  Σ R : Setoid (Fin M), ∀ q : Quotient R, ClassPacket N R q

noncomputable def packetDecorationEquiv {M N : ℕ} (R : Setoid (Fin M)) :
    (∀ q : Quotient R, ClassPacket N R q) ≃
      (∀ j : Fin (blockCount (ofSetoid R)),
        BlockDecoration N (blockSize (ofSetoid R) j)) :=
  Equiv.piCongr (classIndex R) (fun q =>
    Equiv.prodCongr (Equiv.refl (Fin N))
      (Equiv.prodCongr (Equiv.refl (Fin N))
        (unrestrictedRolePairingEquiv (classSlotNumbering R q))))

noncomputable def encodeActualPacket {M N : ℕ} (P : ActualPacket M N) : DecoratedCode M N :=
  ⟨ofSetoid P.1, packetDecorationEquiv P.1 P.2⟩

/-- The block fibers, both endpoint references, and every original-role
slot mate are recovered.  No whole overlap-pattern recovery is asserted. -/
theorem encodeActualPacket_injective (M N : ℕ) :
    Function.Injective (@encodeActualPacket M N) := by
  rintro ⟨R, a⟩ ⟨S, b⟩ h
  have hRS : R = S := ofSetoid_injective M (congrArg Sigma.fst h)
  subst S
  have hab : packetDecorationEquiv R a = packetDecorationEquiv R b :=
    eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (fun c => (⟨R,c⟩ : ActualPacket M N))
    ((packetDecorationEquiv R).injective hab)

instance jointActualPacketFinite (M N : ℕ) : Finite (ActualPacket M N) :=
  Finite.of_injective encodeActualPacket (encodeActualPacket_injective M N)

theorem card_ActualPacket_le (M N : ℕ) (hMN : M ≤ N) :
    Nat.card (ActualPacket M N) ≤ (10590*N^2)^M :=
  (Nat.card_le_card_of_injective (@encodeActualPacket M N) (encodeActualPacket_injective M N)).trans
    (card_DecoratedCode_le M N hMN)

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

end
