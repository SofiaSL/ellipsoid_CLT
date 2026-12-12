import roadmap.critical_first_minimum_structure

/-! # Branching columns in traces of four and six copies

Each partition into three consecutive nonempty arcs meets a unique column
class on all three arcs. On six copies, a support without three consecutive
vertices crosses at least twice as many of the two-copy cuts as of the
one-copy cuts. Summing over classes contradicts the exact cut counts.
-/

open scoped BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape

private abbrev V (q : ℕ) := Fin (2*q)
private def hits {q : ℕ} (S : Finset (V q)) (i : V q) (k : ℕ) : Bool :=
  letI : NeZero (2*q) := ⟨by have := i.isLt; omega⟩
  let A := arcCopies i 1
  let B := arcCopies (1+i) k
  decide ((S ∩ A).Nonempty ∧ (S ∩ B).Nonempty ∧ (S ∩ (A ∪ B)ᶜ).Nonempty)

private def neighbors {q : ℕ} (i : V q) : Finset (V q) :=
  letI : NeZero (2*q) := ⟨by have := i.isLt; omega⟩
  {i-1,i,i+1}

private def cutCount {q : ℕ} (S : Finset (V q)) (k : ℕ) :=
  (Finset.univ.filter fun i => hits S i k).card

private theorem sparse_support {q : ℕ} (size : q=2 ∨ q=3) :
    ∀ S : Finset (V q), (∀ i, ¬neighbors i ⊆ S) → 2*cutCount S 1 ≤ cutCount S 2 := by
  rcases size with rfl | rfl <;> decide

private theorem common_gap {q : ℕ} (size : q=2 ∨ q=3) :
    ∀ (S : Finset (V q)) (i : V q), i ∈ S → 2 < S.card →
    ∃ j : Fin (2*q-2), hits S i (j.val+1) ∧ hits (neighbors i) i (j.val+1) := by
  rcases size with rfl | rfl <;> decide

private theorem hits_mono {q : ℕ} {S T : Finset (V q)} (h : S ⊆ T)
    (i : V q) (k : ℕ) (hs : hits S i k) : hits T i k := by
  simp only [hits,decide_eq_true_eq] at *
  exact ⟨hs.1.mono (Finset.inter_subset_inter_right h), hs.2.1.mono (Finset.inter_subset_inter_right h),
    hs.2.2.mono (Finset.inter_subset_inter_right h)⟩

open scoped Classical

private theorem touches_iff_inter {q : ℕ} {α : Type*} (r : Setoid α) (copy : α → V q)
    (x : Quotient r) (A : Finset (V q)) :
    classTouches r copy x A ↔ ((classCopies r copy x) ∩ A).Nonempty := by
  constructor
  · rintro ⟨a,ha,hc⟩
    exact ⟨copy a,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,rfl⟩,hc⟩⟩
  · rintro ⟨j,hj⟩
    obtain ⟨hc,hm⟩ := Finset.mem_inter.mp hj
    obtain ⟨a,ha,rfl⟩ := (Finset.mem_filter.mp hc).2
    exact ⟨a,ha,hm⟩

variable {q : ℕ} [NeZero q] {f : DerivationTree →₀ ℝ} (w : Fin (2*q*(0+2)) → f.support)
  (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
  (hp : p ∈ minimumNativePatterns (q:=q) (n:=0) _)
private noncomputable abbrev supportAt (x : Quotient p.circle) := classCopies p.circle (fun a => copyOf a.1) x

include hp in
private theorem hit_card (i : V q) (k : ℕ) (hk : 0 < k) (hs : 1+k < 2*q) :
    (Finset.univ.filter (fun x : Quotient p.circle => hits (supportAt w p x) i k)).card = 1 := by
  have hi : (⟨1,by omega⟩ : V q) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2*q)])
  have h := (native_minimum_three_arcs w p hp i 1 k (by decide) hk hs).2
  rw [hi] at h
  convert h using 2
  ext x
  simp only [hits,decide_eq_true_eq,Finset.mem_filter,Finset.mem_univ,true_and,threeArcClasses,touches_iff_inter]

include hp in
private theorem sum_hits (k : ℕ) (hk : 0 < k) (hs : 1+k < 2*q) :
    (∑ x : Quotient p.circle, cutCount (supportAt w p x) k) = 2*q := by
  simp only [cutCount,Finset.card_filter]
  rw [Finset.sum_comm]
  have each (i : V q) : (∑ x : Quotient p.circle, if hits (supportAt w p x) i k then 1 else 0) = 1 := by
    rw [←Finset.card_filter]
    exact hit_card w p hp i k hk hs
  simp [each]

include hp in
/-- In a native minimum of four or six copies some copy is incident to at
most one branching column. The distinguished column contains that copy
and both of its cyclic neighbors. -/
theorem small_minimum_single_branch (size : q=2 ∨ q=3) :
    ∃ (i : V q) (x : Quotient p.circle), i ∈ supportAt w p x ∧
      ∀ y, i ∈ supportAt w p y → 2 < (supportAt w p y).card → y=x := by
  have hsize : 4 ≤ 2*q := by omega
  obtain ⟨x,i,hx⟩ : ∃ (x : Quotient p.circle) (i : V q), neighbors i ⊆ supportAt w p x := by
    by_contra! hn
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun (x : Quotient p.circle) _ => sparse_support size _ (hn x))
    rw [←Finset.mul_sum,sum_hits w p hp 1 (by decide) (by omega),sum_hits w p hp 2 (by decide) (by omega)] at hh
    omega
  refine ⟨i,x,hx (by simp [neighbors]),?_⟩
  intro y hy hcard
  obtain ⟨j,hy',hx'⟩ := common_gap size _ i hy hcard
  have hn := hit_card w p hp i (j.val+1) (by omega) (by omega)
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hn
  have mem (t : Quotient p.circle) (ht : hits (supportAt w p t) i (j.val+1)) : t=z := by
    have hm : t ∈ Finset.univ.filter (fun z : Quotient p.circle => hits (supportAt w p z) i (j.val+1)) := Finset.mem_filter.mpr ⟨Finset.mem_univ t,ht⟩
    exact Finset.mem_singleton.mp (hz ▸ hm)
  exact (mem _ hy').trans (mem _ (hits_mono hx i _ hx')).symm

end EllipsoidFitting.Roadmap.ShortCollision

