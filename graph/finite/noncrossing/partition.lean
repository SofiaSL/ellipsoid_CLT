import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Partition

This module collects the following parts, each in its own section:

- `partition`: A literal minimum/size code for finite noncrossing partitions
- `partition_code_mass`: Exact mass and prefix constraints of the minimum/size code
-/

/-! ## `partition` -/

section

/-! # A literal minimum/size code for finite noncrossing partitions

The cell at the minimum of a block stores its size; every other cell is
zero. At a nonminimum position the owner is the latest minimum of an active
block, where activity is computed from that code and the earlier owners.
An earlier closing block below a later active minimum would cross its
future member. Thus the actual code is injective without recording an ear
index, a block permutation, or a recursive choice of deletion positions.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing

def Noncrossing {k : ℕ} (r : Setoid (Fin k)) : Prop :=
  ∀ a b c d : Fin k,a < b → b < c → c < d → r.r a c → r.r b d → r.r a b

noncomputable def block {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => r.r i j)

theorem mem_block {k : ℕ} (r : Setoid (Fin k)) (i j : Fin k) :
    j∈block r i ↔ r.r i j := by
  simp only [block,Finset.mem_filter,Finset.mem_univ,true_and]

theorem block_nonempty {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) : (block r i).Nonempty :=
  ⟨i,(mem_block r i i).mpr (r.refl i)⟩

noncomputable def owner {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) : Fin k :=
  (block r i).min' (block_nonempty r i)

theorem owner_rel {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) : r.r (owner r i) i :=
  r.symm ((mem_block r i _).mp (Finset.min'_mem _ _))

theorem owner_le_of_rel {k : ℕ} (r : Setoid (Fin k)) (i j : Fin k)
    (h : r.r i j) : owner r i ≤ j :=
  Finset.min'_le _ _ ((mem_block r i j).mpr h)

theorem owner_le {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) : owner r i ≤ i :=
  owner_le_of_rel r i i (r.refl i)

theorem owner_eq_of_rel {k : ℕ} (r : Setoid (Fin k)) {i j : Fin k}
    (h : r.r i j) : owner r i=owner r j := by
  apply le_antisymm
  · exact owner_le_of_rel r i _ (r.trans h (r.symm (owner_rel r j)))
  · exact owner_le_of_rel r j _ (r.trans (r.symm h) (r.symm (owner_rel r i)))

theorem rel_iff_owner_eq {k : ℕ} (r : Setoid (Fin k)) (i j : Fin k) :
    r.r i j ↔ owner r i=owner r j := by
  constructor
  · exact owner_eq_of_rel r
  · intro h
    exact r.trans (r.symm (owner_rel r i)) (h.symm ▸ owner_rel r j)

theorem owner_idempotent {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) :
    owner r (owner r i)=owner r i := owner_eq_of_rel r (owner_rel r i)

theorem block_eq_of_rel {k : ℕ} (r : Setoid (Fin k)) {i j : Fin k}
    (h : r.r i j) : block r i=block r j := by
  apply Finset.ext
  intro a
  rw [mem_block,mem_block]
  exact ⟨fun hi => r.trans (r.symm h) hi,fun hj => r.trans h hj⟩

noncomputable def minimumSizeCode {k : ℕ} (r : Setoid (Fin k)) : Fin k → ℕ :=
  fun i => if owner r i=i then (block r i).card else 0

theorem minimumSizeCode_pos_iff {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) :
    0 < minimumSizeCode r i ↔ owner r i=i := by
  have hc : 0 < (block r i).card := Finset.card_pos.mpr (block_nonempty r i)
  by_cases hi : owner r i=i <;> simp only [minimumSizeCode,hi,ite_true,ite_false,hc,Nat.lt_irrefl]

theorem minimumSizeCode_owner {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) :
    minimumSizeCode r (owner r i)=(block r i).card := by
  simp only [minimumSizeCode,owner_idempotent,ite_true,block_eq_of_rel r (owner_rel r i)]

theorem minimumSizeCode_le {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) :
    minimumSizeCode r i ≤ k := by
  have hc := Finset.card_le_univ (block r i)
  simp only [Fintype.card_fin] at hc
  unfold minimumSizeCode
  split_ifs <;> omega

noncomputable def prefixOwners {k : ℕ} (r : Setoid (Fin k)) (i b : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => j < i ∧ owner r j=b)

def Active {k : ℕ} (r : Setoid (Fin k)) (i b : Fin k) : Prop :=
  b < i ∧ (prefixOwners r i b).card < minimumSizeCode r b

theorem prefixOwners_eq_block_filter {k : ℕ} (r : Setoid (Fin k)) (i b : Fin k)
    (hb : owner r b=b) : prefixOwners r i b=(block r b).filter (fun j => j < i) := by
  apply Finset.ext
  intro j
  simp only [prefixOwners,Finset.mem_filter,Finset.mem_univ,true_and,mem_block]
  constructor
  · rintro ⟨hj,h⟩
    exact ⟨(rel_iff_owner_eq r b j).mpr (hb.trans h.symm),hj⟩
  · rintro ⟨h,hj⟩
    exact ⟨hj,((rel_iff_owner_eq r b j).mp h).symm.trans hb⟩

/-- The actual owner is active until the position is consumed. -/
theorem owner_active_of_lt {k : ℕ} (r : Setoid (Fin k)) (i : Fin k)
    (hi : owner r i < i) : Active r i (owner r i) := by
  refine ⟨hi,?_⟩
  rw [prefixOwners_eq_block_filter r i _ (owner_idempotent r i),minimumSizeCode_owner]
  have hsub : (block r (owner r i)).filter (fun j => j < i) ⊆
      (block r (owner r i)).erase i := by
    intro j hj
    obtain ⟨hjb,hji⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨ne_of_lt hji,hjb⟩
  have hcard := Finset.card_le_card hsub
  have hmem : i∈block r (owner r i) := (mem_block r _ _).mpr (owner_rel r i)
  rw [Finset.card_erase_of_mem hmem] at hcard
  have heq := block_eq_of_rel r (owner_rel r i)
  rw [heq] at hcard
  rw [heq]
  have hc : 0 < (block r i).card := Finset.card_pos.mpr (block_nonempty r i)
  omega

/-- Activity is witnessed by a not-yet-consumed actual member of the block. -/
theorem active_future_member {k : ℕ} (r : Setoid (Fin k)) (i b : Fin k)
    (hb : Active r i b) : ∃ j : Fin k,i ≤ j ∧ r.r b j := by
  have hp : 0 < minimumSizeCode r b := lt_of_le_of_lt (Nat.zero_le _) hb.2
  have hm := (minimumSizeCode_pos_iff r b).mp hp
  have hs := hb.2
  rw [prefixOwners_eq_block_filter r i b hm] at hs
  simp only [minimumSizeCode,hm,ite_true] at hs
  obtain ⟨j,hj,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  have hji : ¬j < i := by
    intro h
    exact hn (Finset.mem_filter.mpr ⟨hj,h⟩)
  exact ⟨j,le_of_not_gt hji,(mem_block r b j).mp hj⟩

/-- Noncrossing forces the actual owner to be the latest active minimum.
This is the concrete stack rule needed to read the code. -/
theorem active_le_owner {k : ℕ} (r : Setoid (Fin k)) (hNC : Noncrossing r)
    (i b : Fin k) (hb : Active r i b) : b ≤ owner r i := by
  by_contra hn
  have hcb : owner r i < b := lt_of_not_ge hn
  obtain ⟨j,hij,hbj⟩ := active_future_member r i b hb
  have hp : 0 < minimumSizeCode r b := lt_of_le_of_lt (Nat.zero_le _) hb.2
  have hm := (minimumSizeCode_pos_iff r b).mp hp
  have hij' : i < j := by
    by_contra h
    have heq : j=i := le_antisymm (le_of_not_gt h) hij
    have hbi : r.r b i := heq ▸ hbj
    have ho := owner_eq_of_rel r hbi
    rw [hm] at ho
    exact (ne_of_lt hcb) ho.symm
  have hcross := hNC (owner r i) b i j hcb hb.1 hij' (owner_rel r i) hbj
  have ho := owner_eq_of_rel r hcross
  rw [owner_idempotent,hm] at ho
  exact (ne_of_lt hcb) ho

/-- The prefix state is literally common whenever all earlier owners are
common; no block names or arbitrary deletion order are stored. -/
theorem prefixOwners_eq_of_prefix {k : ℕ} (r s : Setoid (Fin k)) (i : Fin k)
    (hprefix : ∀ j : Fin k,j < i → owner r j=owner s j) (b : Fin k) :
    prefixOwners r i b=prefixOwners s i b := by
  apply Finset.ext
  intro j
  simp only [prefixOwners,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hj : j < i
  · rw [hprefix j hj]
  · simp only [hj,false_and]

/-- The literal minimum/size vector uniquely determines a noncrossing
partition, including the empty ground set. -/
theorem minimumSizeCode_injective {k : ℕ} (r s : Setoid (Fin k))
    (hr : Noncrossing r) (hs : Noncrossing s)
    (hcode : minimumSizeCode r=minimumSizeCode s) : r=s := by
  have howner : ∀ n : ℕ,∀ i : Fin k,i.val=n → owner r i=owner s i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      have hprefix : ∀ j : Fin k,j < i → owner r j=owner s j := by
        intro j hj
        exact ih j.val (by change j.val < i.val at hj;omega) j rfl
      have hactive (b : Fin k) : Active r i b ↔ Active s i b := by
        unfold Active
        rw [prefixOwners_eq_of_prefix r s i hprefix b,congrFun hcode b]
      by_cases hm : owner r i=i
      · have hp := (minimumSizeCode_pos_iff r i).mpr hm
        rw [congrFun hcode i] at hp
        exact hm.trans ((minimumSizeCode_pos_iff s i).mp hp).symm
      · have hm' : owner s i≠i := by
          intro h
          have hp := (minimumSizeCode_pos_iff s i).mpr h
          rw [←congrFun hcode i] at hp
          exact hm ((minimumSizeCode_pos_iff r i).mp hp)
        have hri : owner r i < i := lt_of_le_of_ne (owner_le r i) hm
        have hsi : owner s i < i := lt_of_le_of_ne (owner_le s i) hm'
        apply le_antisymm
        · exact active_le_owner s hs i _ ((hactive _).mp (owner_active_of_lt r i hri))
        · exact active_le_owner r hr i _ ((hactive _).mpr (owner_active_of_lt s i hsi))
  apply Setoid.ext
  intro i j
  rw [rel_iff_owner_eq,rel_iff_owner_eq,howner i.val i rfl,howner j.val j rfl]

end EllipsoidFitting.Graph.FiniteNoncrossing

end

/-! ## `partition_code_mass` -/

section

/-! # Exact mass and prefix constraints of the minimum/size code

These statements hold for every finite setoid. The code's positive cells
are exactly its block minima, their number is the actual quotient-cardinal,
and the sizes sum to the original ground-set size. A lower closed prefix
has at least enough allocated size to cover every position it consumes.
No surjectivity onto an abstract path alphabet is claimed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing

noncomputable def minimumSupport {k : ℕ} (r : Setoid (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => owner r i=i)

theorem mem_minimumSupport {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) :
    i∈minimumSupport r ↔ owner r i=i := by
  simp only [minimumSupport,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def minimumSupportQuotientEquiv {k : ℕ} (r : Setoid (Fin k)) :
    minimumSupport r ≃ Quotient r where
  toFun i := Quotient.mk r i.val
  invFun C := Quotient.lift
    (fun i => (⟨owner r i,(mem_minimumSupport r _).mpr (owner_idempotent r i)⟩ : minimumSupport r))
    (by intro i j hij;apply Subtype.ext;exact owner_eq_of_rel r hij) C
  left_inv i := Subtype.ext ((mem_minimumSupport r i.val).mp i.property)
  right_inv C := by
    induction C using Quotient.inductionOn with
    | h i => exact Quotient.sound (owner_rel r i)

theorem minimumSizeCode_positive_card {k : ℕ} (r : Setoid (Fin k)) :
    (Finset.univ.filter (fun i => 0 < minimumSizeCode r i)).card=Nat.card (Quotient r) := by
  have he : Finset.univ.filter (fun i => 0 < minimumSizeCode r i)=minimumSupport r := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,minimumSizeCode_pos_iff,mem_minimumSupport]
  rw [he]
  have hh := Nat.card_congr (minimumSupportQuotientEquiv r)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hh

theorem ownerFiber_eq_block {k : ℕ} (r : Setoid (Fin k)) (b : Fin k)
    (hb : owner r b=b) :
    Finset.univ.filter (fun j => owner r j=b)=block r b := by
  apply Finset.ext
  intro j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_block]
  constructor
  · intro h
    exact (rel_iff_owner_eq r b j).mpr (hb.trans h.symm)
  · intro h
    exact ((rel_iff_owner_eq r b j).mp h).symm.trans hb

/-- All actual class sizes are stored once, at their literal minima. -/
theorem sum_minimumSizeCode {k : ℕ} (r : Setoid (Fin k)) :
    (∑ i : Fin k,minimumSizeCode r i)=k := by
  have hmaps : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).MapsTo (owner r) (minimumSupport r) := by
    intro i _
    exact (mem_minimumSupport r _).mpr (owner_idempotent r i)
  have hh := Finset.card_eq_sum_card_fiberwise (f := owner r)
    (s := (Finset.univ : Finset (Fin k))) (t := minimumSupport r) hmaps
  have hsum : (∑ b∈minimumSupport r,(block r b).card)=k := by
    calc
      _=∑ b∈minimumSupport r,(Finset.univ.filter (fun j => owner r j=b)).card := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [ownerFiber_eq_block r b ((mem_minimumSupport r b).mp hb)]
      _=k := by simpa only [Finset.card_univ,Fintype.card_fin] using hh.symm
  unfold minimumSizeCode
  rw [←Finset.sum_filter]
  exact hsum

/-- Every member of a lower closed set belongs to a block whose minimum
lies in that set. The stored full sizes cover the consumed members. -/
theorem minimumSizeCode_lower_closed {k : ℕ} (r : Setoid (Fin k))
    (I : Finset (Fin k))
    (hI : ∀ i∈I,∀ j : Fin k,j ≤ i → j∈I) :
    I.card ≤ ∑ i∈I,minimumSizeCode r i := by
  let M := I.filter (fun b => owner r b=b)
  have hmaps : (I : Set (Fin k)).MapsTo (owner r) M := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨hI i hi _ (owner_le r i),owner_idempotent r i⟩
  have hh := Finset.card_eq_sum_card_fiberwise (f := owner r) (s := I) (t := M) hmaps
  calc
    _=∑ b∈M,(I.filter (fun j => owner r j=b)).card := hh
    _ ≤ ∑ b∈M,(block r b).card := by
      apply Finset.sum_le_sum
      intro b hb
      apply Finset.card_le_card
      intro j hj
      have hbmin := (Finset.mem_filter.mp hb).2
      have howner := (Finset.mem_filter.mp hj).2
      exact (mem_block r b j).mpr ((rel_iff_owner_eq r b j).mpr (hbmin.trans howner.symm))
    _=∑ i∈I,minimumSizeCode r i := by
      unfold minimumSizeCode
      rw [←Finset.sum_filter]

/-- The actual vector satisfies the prefix-capacity condition used by a
stack reader; no abstract path validity premise is inserted. -/
theorem minimumSizeCode_prefix {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) :
    i.val ≤ ∑ b∈Finset.Iio i,minimumSizeCode r b := by
  have hh := minimumSizeCode_lower_closed r (Finset.Iio i) (by
    intro a ha b hba
    exact Finset.mem_Iio.mpr (lt_of_le_of_lt hba (Finset.mem_Iio.mp ha)))
  simpa only [Fin.card_Iio] using hh

end EllipsoidFitting.Graph.FiniteNoncrossing

end
