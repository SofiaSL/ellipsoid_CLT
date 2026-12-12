import roadmap.critical_first_root_rows_window

/-! # Charging exceptional interior columns in matched pairs

Choose one endpoint of each exceptional matched column pair. Both endpoints
then belong to a bounded pool on which classes can be glued arbitrarily.
This permits twice as many exceptional interior positions at fixed cost.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision ProperRecursion

open private PairMaps Source Target Exceptions prescribed agreesOutside boundaryPool pairMaps_card pool_fiber_card
  from roadmap.critical_first_relabeled_columns
open private cuts_card from roadmap.critical_first_ordered_columns

private abbrev Pos := Fin 16
private abbrev Trees := Pos → DerivationTree
private abbrev Cols (ts : Trees) := CircleOccurrence (Shapes ts)
private abbrev Indices {ts : Trees} (P : PairMaps ts) :=
  Σ i : Fin 8, Fin (Shapes ts (Source P.1 i)).circles

private def src {ts : Trees} (P : PairMaps ts) (a : Indices P) : Cols ts :=
  ⟨Source P.1 a.1,a.2⟩
private def dst {ts : Trees} (P : PairMaps ts) (a : Indices P) : Cols ts :=
  ⟨Target P.1 a.1,(P.2 a.1).circle a.2⟩

private theorem src_inj {ts : Trees} (P : PairMaps ts) : Function.Injective (src P) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  have ij := P.1.injective (congrArg Sigma.fst h)
  have : i=j := Fin.ext (congrArg (@Fin.val 16) ij)
  subst j
  exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

private theorem dst_inj {ts : Trees} (P : PairMaps ts) : Function.Injective (dst P) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  have ij := P.1.injective (congrArg Sigma.fst h)
  have hn := congrArg Fin.val ij
  change 8+i.val=8+j.val at hn
  have : i=j := Fin.ext (by omega)
  subst j
  have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact congrArg _ ((P.2 i).circle.injective he)

private theorem sides_ne {ts : Trees} (P : PairMaps ts) (i j : Indices P) : src P i ≠ dst P j := by
  intro h
  have he := congrArg Fin.val (P.1.injective (congrArg Sigma.fst h))
  change i.1.val=8+j.1.val at he
  have := i.1.isLt
  omega

private theorem sides_cover {ts : Trees} (P : PairMaps ts) (a : Cols ts) :
    ∃ i : Indices P, a = src P i ∨ a = dst P i := by
  obtain ⟨k,c⟩ := a
  obtain ⟨k,rfl⟩ := P.1.surjective k
  induction k using Fin.addCases with
  | left i => exact ⟨⟨i,c⟩,Or.inl rfl⟩
  | right i => exact ⟨⟨i,(P.2 i).circle.symm c⟩, Or.inr (congrArg (Sigma.mk (Target P.1 i)) ((P.2 i).circle.apply_symm_apply c).symm)⟩

private theorem src_dst {ts : Trees} (P : PairMaps ts) (i : Indices P) (a : Cols ts) :
    prescribed P (src P i) a ↔ a=src P i ∨ a=dst P i := by
  constructor
  · rintro (he | ⟨j,c,⟨he,ha⟩ | ⟨he,_⟩⟩)
    · exact .inl he.symm
    · have h := src_inj P (show src P i = src P ⟨j,c⟩ from he)
      exact .inr (ha.trans (congrArg (dst P) h).symm)
    · exact ((sides_ne P i ⟨j,c⟩) he).elim
  · rintro (rfl | rfl)
    · exact .inl rfl
    · exact .inr ⟨i.1,i.2,.inl ⟨rfl,rfl⟩⟩

private theorem dst_src {ts : Trees} (P : PairMaps ts) (i : Indices P) (a : Cols ts) :
    prescribed P (dst P i) a ↔ a=src P i ∨ a=dst P i := by
  constructor
  · rintro (he | ⟨j,c,⟨he,_⟩ | ⟨he,ha⟩⟩)
    · exact .inr he.symm
    · exact ((sides_ne P ⟨j,c⟩ i) he.symm).elim
    · have h := dst_inj P (show dst P i = dst P ⟨j,c⟩ from he)
      exact .inl (ha.trans (congrArg (src P) h).symm)
  · rintro (rfl | rfl)
    · exact .inr ⟨i.1,i.2,.inr ⟨rfl,rfl⟩⟩
    · exact .inl rfl

private def Boundary {ts : Trees} (a : Cols ts) : Prop :=
  a.2=(Shapes ts a.1).left ∨ a.2=(Shapes ts a.1).right

private theorem mem_pool {ts : Trees} (a : Cols ts) (E : Finset (Cols ts)) :
    a ∈ boundaryPool ts E ↔ a ∈ E ∨ Boundary a := by
  obtain ⟨j,c⟩ := a
  simp only [boundaryPool,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  apply or_congr_right
  constructor
  · rintro ⟨⟨i,b⟩,h⟩
    have he := congrArg Sigma.fst h
    change i=j at he
    subst i
    have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    cases b
    · exact Or.inr he.symm
    · exact Or.inl he.symm
  · rintro (h | h)
    · exact ⟨⟨j,true⟩,congrArg (Sigma.mk j) h.symm⟩
    · exact ⟨⟨j,false⟩,congrArg (Sigma.mk j) h.symm⟩

private theorem boundary_pair {ts : Trees} (P : PairMaps ts) (i : Indices P) :
    Boundary (dst P i) ↔ Boundary (src P i) := by
  dsimp only [Boundary,src,dst]
  rw [←(P.2 i.1).left,←(P.2 i.1).right]
  simp only [Equiv.apply_eq_iff_eq]

private def pairPool {ts : Trees} (P : PairMaps ts) (A : Finset (Indices P)) : Finset (Cols ts) :=
  A.image (src P) ∪ A.image (dst P)

private theorem pairPool_card {ts : Trees} (P : PairMaps ts) (A : Finset (Indices P)) :
    (pairPool P A).card = 2*A.card := by
  have dis : Disjoint (A.image (src P)) (A.image (dst P)) := by
    apply Finset.disjoint_left.mpr
    intro _ h h'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h'
    exact sides_ne P i j he.symm
  rw [pairPool,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (src_inj _),
    Finset.card_image_of_injective _ (dst_inj _),two_mul]

private theorem paired_core {ts : Trees} (P : PairMaps ts) (r : ℕ) (s : Setoid (Cols ts))
    (E : Exceptions ts (2*r+1)) (h : agreesOutside P (boundaryPool ts E.val) s) :
    ∃ A : BoundedExceptionalSubset (Indices P) r, agreesOutside P (boundaryPool ts (pairPool P A.val)) s := by
  let A : Finset (Indices P) := Finset.univ.filter fun i => src P i ∈ E.val ∧ dst P i ∈ E.val
  have sub : pairPool P A ⊆ E.val := by
    intro a ha
    rcases Finset.mem_union.mp ha with hs | hd
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_filter.mp hi).2.1
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_filter.mp hi).2.2
  have hA := (Finset.card_le_card sub).trans E.property
  rw [pairPool_card] at hA
  refine ⟨⟨A,by omega⟩,?_⟩
  let U := boundaryPool ts E.val
  let T := boundaryPool ts (pairPool P A)
  have rows (a : Cols ts) (ha : a ∉ T) : ∀ b, s.r a b ↔ prescribed P a b := by
    intro b
    by_cases hu : a ∈ U
    · have hne : ¬Boundary a := fun hb => ha ((mem_pool a _).mpr (.inr hb))
      have he : a ∈ E.val := ((mem_pool a _).mp hu).resolve_right hne
      obtain ⟨i,rfl | rfl⟩ := sides_cover P a
      · have hv : dst P i ∉ U := by
          intro h'
          have hd := ((mem_pool _ _).mp h').resolve_right (fun hd => hne ((boundary_pair P i).mp hd))
          have hi : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hd⟩
          exact ha ((mem_pool _ _).mpr (.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))))
        have eq := fun c => (h (dst P i) c (.inl hv)).trans (dst_src P i c)
        have rel := (eq (src P i)).mpr (Or.inl rfl)
        exact (show s.r (src P i) b ↔ s.r (dst P i) b from ⟨s.trans rel,s.trans (s.symm rel)⟩).trans
          ((eq b).trans (src_dst P i b).symm)
      · have hv : src P i ∉ U := by
          intro h'
          have hs := ((mem_pool _ _).mp h').resolve_right (fun hs => hne ((boundary_pair P i).mpr hs))
          have hi : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,he⟩
          exact ha ((mem_pool _ _).mpr (.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))))
        have eq := fun c => (h (src P i) c (.inl hv)).trans (src_dst P i c)
        have rel := (eq (dst P i)).mpr (Or.inr rfl)
        exact (show s.r (dst P i) b ↔ s.r (src P i) b from ⟨s.trans rel,s.trans (s.symm rel)⟩).trans
          ((eq b).trans (dst_src P i b).symm)
    · exact h a b (.inl hu)
  have flip (a b : Cols ts) : prescribed P a b ↔ prescribed P b a := by
    unfold prescribed
    simp only
    constructor <;> rintro (he | ⟨i,c,⟨hx,hy⟩ | ⟨hx,hy⟩⟩)
    all_goals first | exact .inl he.symm | exact .inr ⟨i,c,.inl ⟨hy,hx⟩⟩ | exact .inr ⟨i,c,.inr ⟨hy,hx⟩⟩
  intro a b hh
  rcases hh with ha | hb
  · exact rows a ha b
  · exact (show s.r a b ↔ s.r b a from ⟨s.symm,s.symm⟩).trans ((rows b hb a).trans (flip b a))

/-- Naming one endpoint per exceptional pair suffices, even when a supplied
list of exceptional occurrences need not be closed under taking mates. -/
theorem first_paired_interior_double_count (r : ℕ) :
    ∃ K : ℕ, ∀ ts (C : Finset (Setoid (Cols ts))),
      (∀ s ∈ C, FirstPairedInteriorColumnRelation (2*r+1) s) →
      C.card ≤ K*(1+∑ i, (ts i).cost)^r*firstMatchingBudget ts := by
  let H := (32+2*r)^(32+2*r)
  refine ⟨H*17^r,?_⟩
  intro ts C hC
  let G (a : Σ P : PairMaps ts, BoundedExceptionalSubset (Indices P) r) :=
    C.filter (fun s => agreesOutside a.1 (boundaryPool ts (pairPool a.1 a.2.val)) s)
  have sub : C ⊆ Finset.univ.biUnion G := by
    intro s hs
    obtain ⟨P,E,h⟩ := hC _ hs
    obtain ⟨A,hA⟩ := paired_core P r s E h
    exact Finset.mem_biUnion.mpr ⟨⟨P,A⟩,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hs,hA⟩⟩
  have count (P : PairMaps ts) :
      Fintype.card (BoundedExceptionalSubset (Indices P) r) ≤ 17^r*(1+∑ i, (ts i).cost)^r := by
    let enc (A : BoundedExceptionalSubset (Indices P) r) : Exceptions ts r :=
      ⟨A.val.image (src P),Finset.card_image_le.trans A.property⟩
    have inj : Function.Injective enc := by
      intro A B he
      exact Subtype.ext (Finset.image_injective (src_inj P) (congrArg Subtype.val he))
    exact (Fintype.card_le_of_injective enc inj).trans (cuts_card ts r)
  have fiber (a) : (G a).card ≤ H := by
    have hc : (pairPool a.1 a.2.val).card ≤ 2*r := (pairPool_card ..).le.trans (Nat.mul_le_mul_left 2 a.2.property)
    exact pool_fiber_card a.1 (⟨_,hc⟩ : Exceptions ts (2*r)) _ fun _ h => (Finset.mem_filter.mp h).2
  apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans _)
  calc _ ≤ ∑ _a : (Σ P : PairMaps ts, BoundedExceptionalSubset (Indices P) r), H := Finset.sum_le_sum fun a _ => fiber a
       _ = (∑ P : PairMaps ts, Fintype.card (BoundedExceptionalSubset (Indices P) r))*H := by simp
       _ ≤ (Fintype.card (PairMaps ts)*(17^r*(1+∑ i, (ts i).cost)^r))*H :=
         Nat.mul_le_mul_right H ((Finset.sum_le_sum (fun P _ => count P)).trans_eq (by simp))
       _ = _ := by rw [pairMaps_card]; ring

/-- The ordered families use r cut addresses. For exact interior matches, up
to 2r+1 arbitrary exceptional occurrences can be glued at the same cost. -/
def FirstPairedColumnSector (r : ℕ) {ts : Trees} (s : Setoid (Cols ts)) : Prop :=
  FirstPaidMatchingColumnRelation r s ∨ FirstPairedInteriorColumnRelation (2*r+1) s

open private union_count paid_union_count from roadmap.critical_first_relabeled_columns

theorem first_paired_column_sector_count (r : ℕ) :
    ∃ K : ℕ, ∀ ts (C : Finset (Setoid (Cols ts))),
      (∀ s ∈ C, FirstPairedColumnSector r s) →
      C.card ≤ K*(1+∑ i,(ts i).cost)^r*(firstMatchingBudget ts+firstStemMatchingBudget ts) := by
  obtain ⟨A,ha⟩ := paid_union_count r
  obtain ⟨B,hb⟩ := first_paired_interior_double_count r
  refine ⟨A+B,?_⟩
  intro ts C hC
  let P := @FirstPaidMatchingColumnRelation r ts
  let Q := @FirstPairedInteriorColumnRelation (2*r+1) ts
  have ha' := ha ts (C.filter P) fun _ h => (Finset.mem_filter.mp h).2
  have hb' := hb ts (C.filter Q) fun _ h => (Finset.mem_filter.mp h).2
  apply ((union_count C P Q hC).trans (Nat.add_le_add ha' (hb'.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ (firstStemMatchingBudget ts)))))).trans
  simp only [Nat.add_mul,le_refl]

end EllipsoidFitting.Roadmap.ProfileEscape

