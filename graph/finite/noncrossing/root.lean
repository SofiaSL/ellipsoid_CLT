import graph.finite.noncrossing.partition
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Sum

/-!
# Root

This module collects the following parts, each in its own section:

- `root_gaps`: Actual root-block gaps of a finite noncrossing partition
- `root_layout`: Literal sorted root members and all intervening gaps
- `root_quotients`: Exact quotient-class decomposition into the root block and its gaps
-/

/-! ## `root_gaps` -/

section

/-! # Actual root-block gaps of a finite noncrossing partition

A nonroot block cannot leave an interval whose endpoints are in the root
block. The largest root member preceding a position is consequently common
on each nonroot class. These are canonical literal boundaries, with no ear
selection or class permutation. Restricting to an increasing gap embedding
retains noncrossing.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing

/-- A class different from the endpoints' block is confined between those
two related endpoints. Both potential exits contradict actual noncrossing. -/
theorem nonroot_block_confined {k : ℕ} (r : Setoid (Fin k)) (hNC : Noncrossing r)
    (a b x y : Fin k) (_hab : a < b) (hrab : r.r a b)
    (hax : a < x) (hxb : x < b) (hn : ¬r.r a x) (hxy : r.r x y) :
    a < y ∧ y < b := by
  constructor
  · by_contra h
    have hya : y ≤ a := le_of_not_gt h
    by_cases he : y=a
    · subst y
      exact hn (r.symm hxy)
    · have hya' : y < a := lt_of_le_of_ne hya he
      have hc := hNC y a x b hya' hax hxb (r.symm hxy) hrab
      exact hn (r.trans (r.symm hc) (r.symm hxy))
  · by_contra h
    have hby : b ≤ y := le_of_not_gt h
    by_cases he : y=b
    · subst y
      exact hn (r.trans hrab (r.symm hxy))
    · have hby' : b < y := lt_of_le_of_ne hby (fun h => he h.symm)
      exact hn (hNC a x b y hax hxb hby' hrab hxy)

def rootIndex {k : ℕ} (hk : 0 < k) : Fin k := ⟨0,hk⟩

theorem rootIndex_le {k : ℕ} (hk : 0 < k) (x : Fin k) : rootIndex hk ≤ x := by
  change (0 : ℕ) ≤ x.val
  exact Nat.zero_le _

noncomputable def rootPrecedingMembers {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) (x : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun b => r.r (rootIndex hk) b ∧ b ≤ x)

theorem mem_rootPrecedingMembers {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) (x b : Fin k) :
    b∈rootPrecedingMembers r hk x ↔ r.r (rootIndex hk) b ∧ b ≤ x := by
  simp only [rootPrecedingMembers,Finset.mem_filter,Finset.mem_univ,true_and]

theorem rootPrecedingMembers_nonempty {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) (x : Fin k) : (rootPrecedingMembers r hk x).Nonempty :=
  ⟨rootIndex hk,(mem_rootPrecedingMembers r hk x _).mpr ⟨r.refl _,rootIndex_le hk x⟩⟩

/-- The boundary is computed from the original root block and literal order. -/
noncomputable def rootBoundary {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) (x : Fin k) : Fin k :=
  (rootPrecedingMembers r hk x).max' (rootPrecedingMembers_nonempty r hk x)

theorem rootBoundary_mem {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) (x : Fin k) :
    rootBoundary r hk x∈rootPrecedingMembers r hk x := Finset.max'_mem _ _

theorem rootBoundary_rel {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) (x : Fin k) :
    r.r (rootIndex hk) (rootBoundary r hk x) :=
  ((mem_rootPrecedingMembers r hk x _).mp (rootBoundary_mem r hk x)).1

theorem rootBoundary_le {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) (x : Fin k) :
    rootBoundary r hk x ≤ x :=
  ((mem_rootPrecedingMembers r hk x _).mp (rootBoundary_mem r hk x)).2

theorem le_rootBoundary_of_root_le {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (x b : Fin k) (hb : r.r (rootIndex hk) b) (hbx : b ≤ x) :
    b ≤ rootBoundary r hk x :=
  Finset.le_max' _ _ ((mem_rootPrecedingMembers r hk x b).mpr ⟨hb,hbx⟩)

theorem rootBoundary_eq_self_of_root {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (x : Fin k) (hx : r.r (rootIndex hk) x) : rootBoundary r hk x=x :=
  le_antisymm (rootBoundary_le r hk x) (le_rootBoundary_of_root_le r hk x x hx le_rfl)

theorem rootBoundary_lt_of_nonroot {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (x : Fin k) (hx : ¬r.r (rootIndex hk) x) : rootBoundary r hk x < x := by
  apply lt_of_le_of_ne (rootBoundary_le r hk x)
  intro h
  exact hx (h ▸ rootBoundary_rel r hk x)

/-- A root member at or before a related nonroot position is already at or
before the original position. Otherwise the two actual blocks cross. -/
theorem root_member_le_of_related_nonroot {k : ℕ}
    (r : Setoid (Fin k)) (hNC : Noncrossing r) (hk : 0 < k)
    (x y b : Fin k) (hx : ¬r.r (rootIndex hk) x) (hxy : r.r x y)
    (hb : r.r (rootIndex hk) b) (hby : b ≤ y) : b ≤ x := by
  by_contra hn
  have hxb : x < b := lt_of_not_ge hn
  have hx0 : x.val≠0 := by
    intro h
    have he : x=rootIndex hk := Fin.ext h
    subst x
    exact hx (r.refl _)
  have h0x : rootIndex hk < x := by
    change (0 : ℕ) < x.val
    omega
  by_cases he : b=y
  · rw [he] at hb
    exact hx (r.trans hb (r.symm hxy))
  · have hby' : b < y := lt_of_le_of_ne hby he
    exact hx (hNC (rootIndex hk) x b y h0x hxb hby' hb hxy)

/-- An actual nonroot equivalence class has a single canonical preceding
root boundary. This includes the terminal gap after the last root member. -/
theorem rootBoundary_eq_of_related_nonroot {k : ℕ}
    (r : Setoid (Fin k)) (hNC : Noncrossing r) (hk : 0 < k)
    (x y : Fin k) (hx : ¬r.r (rootIndex hk) x) (hxy : r.r x y) :
    rootBoundary r hk x=rootBoundary r hk y := by
  have hy : ¬r.r (rootIndex hk) y := fun h => hx (r.trans h (r.symm hxy))
  apply le_antisymm
  · apply le_rootBoundary_of_root_le r hk y _ (rootBoundary_rel r hk x)
    exact root_member_le_of_related_nonroot r hNC hk y x _ hy (r.symm hxy)
      (rootBoundary_rel r hk x) (rootBoundary_le r hk x)
  · apply le_rootBoundary_of_root_le r hk x _ (rootBoundary_rel r hk y)
    exact root_member_le_of_related_nonroot r hNC hk x y _ hx hxy
      (rootBoundary_rel r hk y) (rootBoundary_le r hk y)

noncomputable def rootGap {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (b : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun x => ¬r.r (rootIndex hk) x ∧ rootBoundary r hk x=b)

theorem mem_rootGap {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) (b x : Fin k) :
    x∈rootGap r hk b ↔ ¬r.r (rootIndex hk) x ∧ rootBoundary r hk x=b := by
  simp only [rootGap,Finset.mem_filter,Finset.mem_univ,true_and]

theorem rootGap_closed {k : ℕ} (r : Setoid (Fin k)) (hNC : Noncrossing r)
    (hk : 0 < k) (b x y : Fin k) (hx : x∈rootGap r hk b) (hxy : r.r x y) :
    y∈rootGap r hk b := by
  obtain ⟨hx,hb⟩ := (mem_rootGap r hk b x).mp hx
  refine (mem_rootGap r hk b y).mpr ⟨fun hy => hx (r.trans hy (r.symm hxy)),?_⟩
  exact (rootBoundary_eq_of_related_nonroot r hNC hk x y hx hxy).symm.trans hb

theorem rootGap_boundary_root {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (b x : Fin k) (hx : x∈rootGap r hk b) : r.r (rootIndex hk) b := by
  have hb := ((mem_rootGap r hk b x).mp hx).2
  rw [←hb]
  exact rootBoundary_rel r hk x

theorem rootGap_after_boundary {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (b x : Fin k) (hx : x∈rootGap r hk b) : b < x := by
  obtain ⟨hn,hb⟩ := (mem_rootGap r hk b x).mp hx
  rw [←hb]
  exact rootBoundary_lt_of_nonroot r hk x hn

/-- Every strictly increasing literal gap embedding retains noncrossing. -/
theorem noncrossing_comap {k n : ℕ} (r : Setoid (Fin k)) (hNC : Noncrossing r)
    (e : Fin n → Fin k) (he : StrictMono e) : Noncrossing (Setoid.comap e r) := by
  intro a b c d hab hbc hcd hac hbd
  exact hNC (e a) (e b) (e c) (e d) (he hab) (he hbc) (he hcd) hac hbd

theorem noncrossing_orderEmbedding {k n : ℕ} (r : Setoid (Fin k)) (hNC : Noncrossing r)
    (e : Fin n ↪o Fin k) : Noncrossing (Setoid.comap e r) :=
  noncrossing_comap r hNC e e.strictMono

end EllipsoidFitting.Graph.FiniteNoncrossing

end

/-! ## `root_layout` -/

section

/-! # Literal sorted root members and all intervening gaps

Root members are enumerated in increasing physical order. A gap begins
one position after its member and ends at the next member, or at k for the
terminal gap. The resulting embeddings partition all actual nonroot
positions. Their lengths therefore sum exactly to k minus root-block size.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing

noncomputable def rootMembers {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) : Finset (Fin k) :=
  block r (rootIndex hk)

noncomputable def rootMemberCount {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) : ℕ :=
  (rootMembers r hk).card

theorem mem_rootMembers {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) (b : Fin k) :
    b∈rootMembers r hk ↔ r.r (rootIndex hk) b := mem_block r _ b

theorem rootMemberCount_pos {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    0 < rootMemberCount r hk := Finset.card_pos.mpr (block_nonempty r _)

noncomputable def rootMemberEquiv {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    Fin (rootMemberCount r hk) ≃ rootMembers r hk :=
  ((rootMembers r hk).orderIsoOfFin rfl).toEquiv

noncomputable def rootMember {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    Fin (rootMemberCount r hk) ↪o Fin k := (rootMembers r hk).orderEmbOfFin rfl

theorem rootMember_rel {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) : r.r (rootIndex hk) (rootMember r hk i) :=
  (mem_rootMembers r hk _).mp (Finset.orderEmbOfFin_mem _ rfl i)

theorem rootMember_zero {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    rootMember r hk ⟨0,rootMemberCount_pos r hk⟩=rootIndex hk := by
  let j := (rootMemberEquiv r hk).symm ⟨rootIndex hk,(mem_rootMembers r hk _).mpr (r.refl _)⟩
  have he : rootMember r hk j=rootIndex hk :=
    congrArg Subtype.val ((rootMemberEquiv r hk).apply_symm_apply
      ⟨rootIndex hk,(mem_rootMembers r hk _).mpr (r.refl _)⟩)
  apply le_antisymm
  · calc
      _ ≤ rootMember r hk j := (rootMember r hk).monotone (by
        change (0 : ℕ) ≤ j.val
        exact Nat.zero_le _)
      _=rootIndex hk := he
  · exact rootIndex_le hk _

noncomputable def rootGapEnd {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) : ℕ :=
  if h : i.val+1 < rootMemberCount r hk then
    (rootMember r hk ⟨i.val+1,h⟩).val else k

noncomputable def rootGapLength {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) : ℕ :=
  rootGapEnd r hk i-((rootMember r hk i).val+1)

theorem rootGapEnd_le {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) : rootGapEnd r hk i ≤ k := by
  unfold rootGapEnd
  split_ifs with h
  · exact Nat.le_of_lt (rootMember r hk ⟨i.val+1,h⟩).isLt
  · exact le_rfl

theorem rootGap_start_le_end {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) :
    (rootMember r hk i).val+1 ≤ rootGapEnd r hk i := by
  unfold rootGapEnd
  split_ifs with h
  · have hi : i < (⟨i.val+1,h⟩ : Fin (rootMemberCount r hk)) := by
      change i.val < i.val+1
      omega
    have hm := (rootMember r hk).strictMono hi
    change (rootMember r hk i).val < (rootMember r hk ⟨i.val+1,h⟩).val at hm
    omega
  · exact Nat.succ_le_of_lt (rootMember r hk i).isLt

/-- No actual root member below the next sorted boundary can be later
than the current sorted member. -/
theorem rootMember_le_of_lt_gapEnd {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) (b : Fin k) (hb : r.r (rootIndex hk) b)
    (hupper : b.val < rootGapEnd r hk i) : b ≤ rootMember r hk i := by
  let j := (rootMemberEquiv r hk).symm ⟨b,(mem_rootMembers r hk b).mpr hb⟩
  have he : rootMember r hk j=b :=
    congrArg Subtype.val ((rootMemberEquiv r hk).apply_symm_apply ⟨b,(mem_rootMembers r hk b).mpr hb⟩)
  by_cases hji : j ≤ i
  · rw [←he]
    exact (rootMember r hk).monotone hji
  · have hij : i < j := lt_of_not_ge hji
    have hnext : i.val+1 < rootMemberCount r hk := by
      have hj := j.isLt
      change i.val < j.val at hij
      omega
    have hstep : (⟨i.val+1,hnext⟩ : Fin (rootMemberCount r hk)) ≤ j := by
      change i.val+1 ≤ j.val
      change i.val < j.val at hij
      omega
    have hle := (rootMember r hk).monotone hstep
    rw [rootGapEnd,dite_eq_left hnext,←he] at hupper
    change (rootMember r hk ⟨i.val+1,hnext⟩).val ≤ (rootMember r hk j).val at hle
    omega

/-- The canonical boundary gap is exactly its literal open interval. -/
theorem mem_rootGap_iff_bounds {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) (x : Fin k) :
    x∈rootGap r hk (rootMember r hk i) ↔
      (rootMember r hk i).val < x.val ∧ x.val < rootGapEnd r hk i := by
  constructor
  · intro hx
    have hlo := rootGap_after_boundary r hk _ x hx
    have hb := ((mem_rootGap r hk _ x).mp hx).2
    refine ⟨hlo,?_⟩
    by_cases hnext : i.val+1 < rootMemberCount r hk
    · rw [rootGapEnd,dite_eq_left hnext]
      by_contra hn
      have hle : rootMember r hk ⟨i.val+1,hnext⟩ ≤ x := le_of_not_gt hn
      have hm := le_rootBoundary_of_root_le r hk x _ (rootMember_rel r hk _) hle
      rw [hb] at hm
      have hi : i < (⟨i.val+1,hnext⟩ : Fin (rootMemberCount r hk)) := by
        change i.val < i.val+1
        omega
      exact (not_le_of_gt ((rootMember r hk).strictMono hi)) hm
    · rw [rootGapEnd,dite_eq_right hnext]
      exact x.isLt
  · rintro ⟨hlo,hup⟩
    have hn : ¬r.r (rootIndex hk) x := by
      intro hx
      have he := rootMember_le_of_lt_gapEnd r hk i x hx hup
      change x.val ≤ (rootMember r hk i).val at he
      omega
    refine (mem_rootGap r hk _ x).mpr ⟨hn,?_⟩
    apply le_antisymm
    · apply rootMember_le_of_lt_gapEnd r hk i _ (rootBoundary_rel r hk x)
      have hb := rootBoundary_le r hk x
      change (rootBoundary r hk x).val ≤ x.val at hb
      omega
    · exact le_rootBoundary_of_root_le r hk x _ (rootMember_rel r hk i) (le_of_lt hlo)

/-- Gap addresses are ordinary literal offsets from their sorted member. -/
noncomputable def rootGapEmbedding {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) : Fin (rootGapLength r hk i) ↪o Fin k := by
  let f : Fin (rootGapLength r hk i) → Fin k := fun j =>
    ⟨(rootMember r hk i).val+1+j.val,by
      have hs := rootGap_start_le_end r hk i
      have he := rootGapEnd_le r hk i
      have hj := j.isLt
      unfold rootGapLength at hj
      omega⟩
  exact OrderEmbedding.ofStrictMono f (by
    intro a b hab
    change (rootMember r hk i).val+1+a.val < (rootMember r hk i).val+1+b.val
    change a.val < b.val at hab
    omega)

theorem rootGapEmbedding_val {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) (j : Fin (rootGapLength r hk i)) :
    (rootGapEmbedding r hk i j).val=(rootMember r hk i).val+1+j.val := rfl

theorem rootGapEmbedding_mem {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) (j : Fin (rootGapLength r hk i)) :
    rootGapEmbedding r hk i j∈rootGap r hk (rootMember r hk i) := by
  apply (mem_rootGap_iff_bounds r hk i _).mpr
  rw [rootGapEmbedding_val]
  have hs := rootGap_start_le_end r hk i
  have hj := j.isLt
  unfold rootGapLength at hj
  omega

noncomputable def rootGapPositionEquiv {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) :
    Fin (rootGapLength r hk i) ≃ rootGap r hk (rootMember r hk i) where
  toFun j := ⟨rootGapEmbedding r hk i j,rootGapEmbedding_mem r hk i j⟩
  invFun x := ⟨x.val.val-((rootMember r hk i).val+1),by
    have hx := (mem_rootGap_iff_bounds r hk i x.val).mp x.property
    unfold rootGapLength
    omega⟩
  left_inv j := by
    apply Fin.ext
    change ((rootMember r hk i).val+1+j.val)-((rootMember r hk i).val+1)=j.val
    omega
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change (rootMember r hk i).val+1+(x.val.val-((rootMember r hk i).val+1))=x.val.val
    have hx := (mem_rootGap_iff_bounds r hk i x.val).mp x.property
    omega

/-- The original nonroot positions are covered once by their actual gap. -/
noncomputable def rootGapSumEquiv {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    (Σ i : Fin (rootMemberCount r hk),rootGap r hk (rootMember r hk i)) ≃
      {x : Fin k // ¬r.r (rootIndex hk) x} := by
  let f : (Σ i : Fin (rootMemberCount r hk),rootGap r hk (rootMember r hk i)) →
      {x : Fin k // ¬r.r (rootIndex hk) x} :=
    fun x => ⟨x.2.val,((mem_rootGap r hk _ x.2.val).mp x.2.property).1⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hxy : x.val=y.val := congrArg Subtype.val h
    have hi := ((mem_rootGap r hk _ x.val).mp x.property).2
    have hj := ((mem_rootGap r hk _ y.val).mp y.property).2
    have hij : i=j := (rootMember r hk).injective
      (hi.symm.trans ((congrArg (rootBoundary r hk) hxy).trans hj))
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hxy)
  · intro x
    let i := (rootMemberEquiv r hk).symm
      ⟨rootBoundary r hk x.val,(mem_rootMembers r hk _).mpr (rootBoundary_rel r hk x.val)⟩
    have hi : rootMember r hk i=rootBoundary r hk x.val :=
      congrArg Subtype.val ((rootMemberEquiv r hk).apply_symm_apply
        ⟨rootBoundary r hk x.val,(mem_rootMembers r hk _).mpr (rootBoundary_rel r hk x.val)⟩)
    have hx : x.val∈rootGap r hk (rootMember r hk i) :=
      (mem_rootGap r hk _ x.val).mpr ⟨x.property,hi.symm⟩
    exact ⟨⟨i,⟨x.val,hx⟩⟩,Subtype.ext rfl⟩

noncomputable def nonrootPositionsEquiv {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    {x : Fin k // ¬r.r (rootIndex hk) x} ≃
      Σ i : Fin (rootMemberCount r hk),Fin (rootGapLength r hk i) :=
  (rootGapSumEquiv r hk).symm.trans
    (Equiv.sigmaCongrRight (fun i => (rootGapPositionEquiv r hk i).symm))

noncomputable def rootClassPositionEquiv {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    Fin (rootMemberCount r hk) ≃ {x : Fin k // r.r (rootIndex hk) x} :=
  (rootMemberEquiv r hk).trans (Equiv.subtypeEquivRight (mem_rootMembers r hk))

/-- Root members and all literal gap positions are a disjoint cover. -/
noncomputable def rootLayoutEquiv {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    (Fin (rootMemberCount r hk) ⊕
      (Σ i : Fin (rootMemberCount r hk),Fin (rootGapLength r hk i))) ≃ Fin k :=
  (Equiv.sumCongr (rootClassPositionEquiv r hk) (nonrootPositionsEquiv r hk).symm).trans
    (Equiv.sumCompl (fun x : Fin k => r.r (rootIndex hk) x))

theorem rootLayoutEquiv_inl {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) :
    rootLayoutEquiv r hk (Sum.inl i)=rootMember r hk i := rfl

theorem rootLayoutEquiv_inr {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) (j : Fin (rootGapLength r hk i)) :
    rootLayoutEquiv r hk (Sum.inr ⟨i,j⟩)=rootGapEmbedding r hk i j := rfl

theorem sum_rootGapLength {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    (∑ i : Fin (rootMemberCount r hk),rootGapLength r hk i)=k-rootMemberCount r hk := by
  have hh := Nat.card_congr (rootLayoutEquiv r hk)
  simp only [Nat.card_sum,Nat.card_fin,Nat.card_sigma] at hh
  omega

/-- The actual relation on each literal gap is a finite noncrossing
partition whenever the original actual relation is noncrossing. -/
noncomputable def rootGapSetoid {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) : Setoid (Fin (rootGapLength r hk i)) :=
  Setoid.comap (rootGapEmbedding r hk i) r

theorem rootGapSetoid_noncrossing {k : ℕ} (r : Setoid (Fin k)) (hNC : Noncrossing r)
    (hk : 0 < k) (i : Fin (rootMemberCount r hk)) : Noncrossing (rootGapSetoid r hk i) :=
  noncrossing_orderEmbedding r hNC (rootGapEmbedding r hk i)

end EllipsoidFitting.Graph.FiniteNoncrossing

end

/-! ## `root_quotients` -/

section

/-! # Exact quotient-class decomposition into the root block and its gaps

Actual gap embeddings preserve and reflect the restricted relation. Their
images contain whole original nonroot classes, and different gaps have
different canonical root boundaries. Thus the original class set is
exactly one root class plus the disjoint sum of all actual gap class sets.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing

/-- Actual restricted classes map to their original class. -/
noncomputable def rootGapQuotientMap {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) : Quotient (rootGapSetoid r hk i) → Quotient r :=
  Quotient.lift (fun j => Quotient.mk r (rootGapEmbedding r hk i j))
    (by intro a b hab;exact Quotient.sound hab)

theorem rootGapQuotientMap_mk {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) (j : Fin (rootGapLength r hk i)) :
    rootGapQuotientMap r hk i (Quotient.mk (rootGapSetoid r hk i) j)=
      Quotient.mk r (rootGapEmbedding r hk i j) := rfl

noncomputable def rootGapQuotientSumMap {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    (Σ i : Fin (rootMemberCount r hk),Quotient (rootGapSetoid r hk i)) → Quotient r :=
  fun C => rootGapQuotientMap r hk C.1 C.2

theorem rootGapQuotientSumMap_injective {k : ℕ}
    (r : Setoid (Fin k)) (hNC : Noncrossing r) (hk : 0 < k) :
    Function.Injective (rootGapQuotientSumMap r hk) := by
  rintro ⟨i,A⟩ ⟨j,B⟩ h
  revert h
  induction A using Quotient.inductionOn with
  | h a =>
    induction B using Quotient.inductionOn with
    | h b =>
      intro h
      have hr : r.r (rootGapEmbedding r hk i a) (rootGapEmbedding r hk j b) := Quotient.exact h
      have hgap := rootGap_closed r hNC hk _ _ _ (rootGapEmbedding_mem r hk i a) hr
      have hi := ((mem_rootGap r hk _ _).mp hgap).2
      have hj := ((mem_rootGap r hk _ _).mp (rootGapEmbedding_mem r hk j b)).2
      have hij : i=j := (rootMember r hk).injective (hi.symm.trans hj)
      subst j
      have he : Quotient.mk (rootGapSetoid r hk i) a=
          Quotient.mk (rootGapSetoid r hk i) b := Quotient.sound hr
      exact congrArg (Sigma.mk i) he

theorem rootGapQuotientMap_ne_root {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k)
    (i : Fin (rootMemberCount r hk)) (C : Quotient (rootGapSetoid r hk i)) :
    rootGapQuotientMap r hk i C≠Quotient.mk r (rootIndex hk) := by
  induction C using Quotient.inductionOn with
  | h j =>
    intro h
    have hr := r.symm (Quotient.exact h)
    exact ((mem_rootGap r hk _ _).mp (rootGapEmbedding_mem r hk i j)).1 hr

noncomputable def rootClassSumMap {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    (Unit ⊕ (Σ i : Fin (rootMemberCount r hk),Quotient (rootGapSetoid r hk i))) → Quotient r
  | Sum.inl _ => Quotient.mk r (rootIndex hk)
  | Sum.inr C => rootGapQuotientSumMap r hk C

theorem rootClassSumMap_injective {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0 < k) : Function.Injective (rootClassSumMap r hk) := by
  intro A B h
  cases A with
  | inl a =>
    cases B with
    | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
    | inr b => exact False.elim (rootGapQuotientMap_ne_root r hk b.1 b.2 h.symm)
  | inr a =>
    cases B with
    | inl b => exact False.elim (rootGapQuotientMap_ne_root r hk a.1 a.2 h)
    | inr b => exact congrArg Sum.inr (rootGapQuotientSumMap_injective r hNC hk h)

theorem rootClassSumMap_surjective {k : ℕ} (r : Setoid (Fin k)) (hk : 0 < k) :
    Function.Surjective (rootClassSumMap r hk) := by
  intro C
  induction C using Quotient.inductionOn with
  | h x =>
    by_cases hx : r.r (rootIndex hk) x
    · exact ⟨Sum.inl (),Quotient.sound hx⟩
    · obtain ⟨⟨i,y⟩,hy⟩ := (rootGapSumEquiv r hk).surjective ⟨x,hx⟩
      let j := (rootGapPositionEquiv r hk i).symm y
      have he : rootGapEmbedding r hk i j=x :=
        (congrArg Subtype.val ((rootGapPositionEquiv r hk i).apply_symm_apply y)).trans
          (congrArg Subtype.val hy)
      exact ⟨Sum.inr ⟨i,Quotient.mk (rootGapSetoid r hk i) j⟩,congrArg (Quotient.mk r) he⟩

/-- This is an actual equivalence of original classes, rather than only a
cardinality inequality for a proposed root-gap encoding. -/
noncomputable def rootClassEquiv {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0 < k) :
    (Unit ⊕ (Σ i : Fin (rootMemberCount r hk),Quotient (rootGapSetoid r hk i))) ≃ Quotient r :=
  Equiv.ofBijective (rootClassSumMap r hk)
    ⟨rootClassSumMap_injective r hNC hk,rootClassSumMap_surjective r hk⟩

/-- The root block contributes one actual class, also when some or all
literal gaps are empty. The theorem assumes k>0 and makes no convention
change to the genuinely empty partition. -/
theorem root_quotient_card_eq_one_add_gaps {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0 < k) :
    Nat.card (Quotient r)=1+
      ∑ i : Fin (rootMemberCount r hk),Nat.card (Quotient (rootGapSetoid r hk i)) := by
  have hh := Nat.card_congr (rootClassEquiv r hNC hk)
  simpa only [Nat.card_sum,Nat.card_sigma,Nat.card_unique] using hh.symm

end EllipsoidFitting.Graph.FiniteNoncrossing

end
