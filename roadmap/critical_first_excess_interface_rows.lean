import roadmap.critical_first_excess_copy_interface
import roadmap.critical_first_root_partners

/-! # Nonroot row extensions with at most one loose copy

In a weight-two copy, any row class repeated in both trees and also
present elsewhere is represented by the two roots. Packing only the
remaining nonroot rows charges free addresses to copies beyond the first
two of a class and to shared rows of the one exceptional interface. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof ActualMixedCollision CorePhysical HorizontalJoin ProfileEscape
open private exists_sample_for_sector from roadmap.critical_remainder_first_centering
open private pack nonrootMiddle from roadmap.critical_first_excess_root_rows
open private copy_eq_iff copy_trees_ne from roadmap.critical_first_copy_columns
open private shared_of_three from roadmap.critical_first_root_partners
open private expand expand_self expand_step mate_neighbor from roadmap.critical_first_exceptional_rows
open private expand_mono branch_rows_at_deficit from roadmap.critical_first_excess_circle_count
open private count_square_addresses from roadmap.critical_first_circle_count
open private wick_localized_row_record_count from roadmap.critical_first_row_count

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Row := SquareOccurrence (T w)
variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)
private noncomputable abbrev S (x : Quotient p.square) := squareClassOccurrenceSet p x
private noncomputable abbrev roots := rootRowSupport (ts w) Finset.univ
private noncomputable abbrev N (x : Quotient p.square) := S w p x \ roots w
private noncomputable abbrev D (x : Quotient p.square) := classCopies p.square (fun a => copyOf (q:=4) a.1) x
/-- Externally shared rows with a nonroot representative in this copy. -/
noncomputable def firstNonrootSharedRows {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) (e : Fin 8) :=
  (firstExternalSharedClasses p.square e).filter fun x => ∃ a ∈ squareClassOccurrenceSet p x \ rootRowSupport ts Finset.univ,
    copyOf (q:=4) a.1=e

private noncomputable abbrev charge (e : Fin 8) (x : Quotient p.square) : ℕ :=
  if x ∈ firstNonrootSharedRows p e then 1 else 0

include W in
private theorem nonroot_seeds (x : Quotient p.square) :
    ∃ E : Finset (Row w), 2*E.card ≤ (N w p x).card ∧
      S w p x ⊆ firstExceptionalRowPool (ts w) p.circle E := by
  let mate := squareMate (ts w) W
  have keep {a : Row w} (h : a ∈ S w p x) : mate a ∈ S w p x := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(squareMate_class (ts w) W a).trans (Finset.mem_filter.mp h).2⟩
  obtain ⟨E,_,he,pack'⟩ := pack mate (squareMate_ne (ts w) W) (N w p x)
  refine ⟨E,he,?_⟩
  let V := expand p.circle (roots w ∪ E)
  have step {Q : Finset (Row w)} {a : Row w} (h : a∈Q) : mate a ∈ expand p.circle Q := by
    obtain ⟨_,hc,hc'⟩ := mate_neighbor W a
    exact expand_step _ h hc hc'
  have back {Q : Finset (Row w)} {a : Row w} (h : mate a ∈ Q) : a ∈ expand p.circle Q := by
    obtain ⟨_,hc,hc'⟩ := mate_neighbor W a
    exact expand_step _ h hc' hc
  have root {a : Row w} (ha : a ∈ roots w) : a ∈ V := expand_self _ _ (Finset.mem_union_left _ ha)
  have src {a : Row w} (ha : a ∈ E) : a ∈ V := expand_self _ _ (Finset.mem_union_right _ ha)
  have dst {a : Row w} (ha : a ∈ E.image mate) : a ∈ V := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact step (Finset.mem_union_right _ hb)
  intro a ha
  by_cases h : a ∈ roots w
  · exact expand_self _ _ (root h)
  by_cases m : mate a ∈ roots w
  · exact back (root m)
  rcases pack' a (Finset.mem_sdiff.mpr ⟨ha,h⟩) (Finset.mem_sdiff.mpr ⟨keep ha,m⟩) with h|h|h|h
  · exact expand_self _ _ (src h)
  · exact expand_self _ _ (dst h)
  · exact back (src h)
  · exact back (dst h)

private theorem copy_mem {x : Quotient p.square} {a : Row w} (ha : a ∈ S w p x) :
    copyOf (q:=4) a.1 ∈ D w p x := by
  simp only [D,classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨a,(Finset.mem_filter.mp ha).2,rfl⟩

private theorem same_tree {x : Quotient p.square} {a b : Row w} (ha : a ∈ S w p x) (hb : b ∈ S w p x)
    (hk : a.1=b.1) : a=b := by
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := b
  change i=j at hk
  subst j
  exact congrArg (Sigma.mk i) (p.square_injective i _ _ (Quotient.exact ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)))

private theorem outside (x : exceptionalSquares p) (e : Fin 8) :
    ∃ a ∈ S w p x.val, copyOf (q:=4) a.1 ≠ e := by
  by_contra! no
  let blocks := appearanceBlocks p.square Sigma.fst x.val
  have large : 2< blocks.card := (Finset.mem_filter.mp x.property).2
  have sub : blocks ⊆ {copyFirstTree e,copySecondTree e} := by
    intro k hk
    obtain ⟨a,rfl,ha⟩ := (Finset.mem_filter.mp hk).2
    have hb := no a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using (copy_eq_iff a.1 e).mp hb
  have small := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  simp only [Finset.card_singleton] at small
  omega

include W in
/-- A nonroot representative of an exceptional class can share its copy
with another representative only at a loose external row interface. -/
private theorem nonroot_collision (x : exceptionalSquares p) {a b : Row w}
    (ha : a∈N w p x.val) (hb : b ∈ S w p x.val) (hc : copyOf (q:=4) b.1=copyOf (q:=4) a.1) (ne : a≠b) :
    firstCopyExternalWeight p (copyOf (q:=4) a.1) ≠ 2 ∧ x.val ∈ firstExternalSharedClasses p.square (copyOf (q:=4) a.1) := by
  let e := copyOf (q:=4) a.1
  obtain ⟨am,nr⟩ := Finset.mem_sdiff.mp ha
  have diff : b.1≠a.1 := fun h => ne (same_tree w p am hb h.symm)
  obtain ⟨c,cm,away⟩ := outside w p x e
  have h := shared_of_three w p (Finset.mem_filter.mp am).2 (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp cm).2 hc diff away
  refine ⟨?_,h⟩
  intro tight
  obtain ⟨root1,root2⟩ := first_tight_external_roots w p W tight h
  apply nr
  apply (mem_rootRowSupport_iff ..).mpr ⟨Finset.mem_univ _,?_⟩
  have named := (Finset.mem_filter.mp am).2
  have heroot : Quotient.mk p.square (⟨a.1,encodedRootRow (ts w) a.1⟩ : Row w) = x.val := by
    have endpt := (copy_eq_iff a.1 e).mp rfl
    cases endpt with
    | inl eq => exact (congrArg (fun k => Quotient.mk p.square (⟨k,encodedRootRow (ts w) k⟩ : Row w)) eq).trans root1
    | inr eq => exact (congrArg (fun k => Quotient.mk p.square (⟨k,encodedRootRow (ts w) k⟩ : Row w)) eq).trans root2
  exact p.square_injective _ _ _ (Quotient.exact (named.trans heroot.symm))

include W in
private theorem class_seeds_by_copy (x : exceptionalSquares p) :
    ∃ E : Finset (Row w), E.card ≤ (D w p x.val).card-2 + (Finset.univ.filter (fun v => x.val ∈ firstNonrootSharedRows p v)).card ∧
      S w p x.val ⊆ firstExceptionalRowPool (ts w) p.circle E := by
  obtain ⟨E,he,cover⟩ := nonroot_seeds w p W x.val
  refine ⟨E,?_,cover⟩
  let c := fun a : Row w => copyOf (q:=4) a.1
  let S := S w p x.val
  let N := N w p x.val
  let D := D w p x.val
  have sub : N ⊆ S := Finset.sdiff_subset
  have mem (a : Row w) (h : a∈S) : c a∈D := copy_mem w p h
  let B := Finset.univ.filter (fun v => x.val ∈ firstNonrootSharedRows p v)
  have identify {a b : Row w} (ha : a∈N) (hb : b∈S) (eq : c a=c b) (ne : a≠b) :
      c a ∈ B := by
    have h := nonroot_collision w p W x ha hb eq.symm ne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨h.2,a,ha,rfl⟩⟩
  have basic {H : Finset (Row w)} (subH : H ⊆ N) (inj : Set.InjOn c H) : H.card ≤ D.card :=
    (Finset.card_image_of_injOn inj).symm.le.trans (Finset.card_le_card (Finset.image_subset_iff.mpr fun i hi => mem i (sub (subH hi))))
  change E.card ≤ D.card-2+B.card
  by_cases loose : 0< B.card
  · let left (a : Row w) := c a ∈ B ∧ a.1=copyFirstTree (c a)
    let L := N.filter left
    let H := N.filter (fun a => ¬ left a)
    have each : L.card ≤ B.card := by
      apply Finset.card_le_card_of_injOn c (fun a ha => (Finset.mem_filter.mp ha).2.1)
      intro a ha b hb eq
      exact same_tree w p (sub (Finset.mem_filter.mp ha).1) (sub (Finset.mem_filter.mp hb).1)
        ((Finset.mem_filter.mp ha).2.2.trans ((congrArg copyFirstTree eq).trans (Finset.mem_filter.mp hb).2.2.symm))
    have good : Set.InjOn c H := by
      intro a ha b hb h
      by_contra n
      have bad := identify (Finset.mem_filter.mp ha).1 (sub (Finset.mem_filter.mp hb).1) h n
      have ea := ((copy_eq_iff a.1 (c a)).mp rfl).resolve_left (fun eq => (Finset.mem_filter.mp ha).2 ⟨bad,eq⟩)
      have eb := ((copy_eq_iff b.1 (c b)).mp rfl).resolve_left (fun eq => (Finset.mem_filter.mp hb).2 ⟨h ▸ bad,eq⟩)
      exact n (same_tree w p (sub (Finset.mem_filter.mp ha).1) (sub (Finset.mem_filter.mp hb).1)
        (ea.trans ((congrArg copySecondTree h).trans eb.symm)))
    have hh : H.card ≤ D.card := basic (Finset.filter_subset _ _) good
    have card : L.card+H.card=N.card := Finset.card_filter_add_card_filter_not ..
    change 2*E.card ≤ N.card at he
    omega
  · have unique {a b : Row w} (ha : a∈N) (hb : b∈S) (eq : c a=c b) : a=b :=
      Classical.byContradiction fun hn => loose (Finset.card_pos.mpr ⟨_,identify ha hb eq hn⟩)
    have inj : Set.InjOn c N := fun a ha b hb eq => unique ha (sub hb) eq
    have le := basic Finset.Subset.rfl inj
    have large : 2< S.card := (squareClassOccurrenceSet_card p x.val).symm ▸ (Finset.mem_filter.mp x.property).2
    change 2*E.card ≤ N.card at he
    by_cases few : D.card≤2
    · have ne : ¬ S ⊆ N := fun h => (not_lt_of_ge ((Finset.card_le_card h).trans (le.trans few))) large
      obtain ⟨b,bS,bN⟩ := Finset.not_subset.mp ne
      have out : c b ∉ N.image c := by
        rintro hc
        obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hc
        exact bN (unique ha bS eq ▸ ha)
      have subD : insert (c b) (N.image c) ⊆ D :=
        Finset.insert_subset (mem b bS) (Finset.image_subset_iff.mpr fun a ha => mem a (sub ha))
      have small := Finset.card_le_card subD
      rw [Finset.card_insert_of_notMem out,Finset.card_image_of_injOn inj] at small
      omega
    · omega


/-- Each exceptional row address costs a third copy of its class or a shared
row with a nonroot representative in one copy. -/
theorem first_interface_row_addresses (W : OverlapWickWitness p)
    (sector : recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p)
    :
    ∃ E : Finset (Row w), (E.card : ℤ) ≤ 2*(dimensionDeficit (ts w) p-4)+∑ e : Fin 8, ((firstNonrootSharedRows p e).card : ℤ) ∧
      exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool (ts w) p.circle E := by
  let A (x : exceptionalSquares p) := (class_seeds_by_copy w p W x).choose
  let E := Finset.univ.biUnion A
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun x (_ : x ∈ Finset.univ) => (class_seeds_by_copy w p W x).choose_spec.1)
  change ∑ x, (A x).card ≤ _ at total
  rw [Finset.sum_add_distrib] at total
  have sumCopies : (∑ x : exceptionalSquares p, ((D w p x.val).card-2)) ≤ ∑ x : Quotient p.square, ((D w p x).card-2) := by
    rw [Finset.sum_coe_sort (exceptionalSquares p) (fun x => (D w p x).card-2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have sumCharge : (∑ x : exceptionalSquares p, (Finset.univ.filter (fun v => x.val ∈ firstNonrootSharedRows p v)).card) ≤
      ∑ e : Fin 8,(firstNonrootSharedRows p e).card := by
    have count (x : exceptionalSquares p) : (Finset.univ.filter (fun v => x.val ∈ firstNonrootSharedRows p v)).card = ∑ e, charge w p e x.val := by
      simp only [charge,Finset.sum_boole,Nat.cast_id]
    simp_rw [count]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e _
    rw [Finset.sum_coe_sort (exceptionalSquares p) (charge w p e)]
    simp only [charge,Finset.sum_boole,Nat.cast_id]
    exact Finset.card_le_card (fun i h => (Finset.mem_filter.mp h).2)
  have he : E.card ≤ _ := (Finset.card_biUnion_le (s:=Finset.univ) (t:=A)).trans (total.trans (Nat.add_le_add sumCopies sumCharge))
  have hb := (first_native_copy_excess_budget w p sector W).1
  change (((∑ x, ((D w p x).card-2)) : ℕ) : ℤ) ≤ 2*(dimensionDeficit (ts w) p-4) at hb
  refine ⟨E,?_,?_⟩
  · rw [←Nat.cast_sum]
    omega
  intro a ha
  let x : exceptionalSquares p := ⟨Quotient.mk p.square a,(Finset.mem_filter.mp ha).2⟩
  have mem : a∈S w p x.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have inc : A x ⊆ E := Finset.subset_biUnion_of_mem A (Finset.mem_univ x)
  exact expand_mono p.circle (expand_mono p.circle (Finset.union_subset_union (by exact Finset.Subset.rfl) inc))
    ((class_seeds_by_copy w p W x).choose_spec.2 mem)


/-- A shared row represented by both roots cannot have a nonroot occurrence
in either of these two trees, by within-tree row injectivity. -/
private theorem root_not_nonroot {e : Fin 8} {x : Quotient p.square}
    (first : Quotient.mk p.square (⟨copyFirstTree e,encodedRootRow (ts w) (copyFirstTree e)⟩ : Row w)=x)
    (second : Quotient.mk p.square (⟨copySecondTree e,encodedRootRow (ts w) (copySecondTree e)⟩ : Row w)=x) :
    x ∉ firstNonrootSharedRows p e := by
  intro shared
  obtain ⟨a,ha,loc⟩ := (Finset.mem_filter.mp shared).2
  obtain ⟨am,nr⟩ := Finset.mem_sdiff.mp ha
  apply nr
  apply (mem_rootRowSupport_iff ..).mpr ⟨Finset.mem_univ _,?_⟩
  let root := fun k => Quotient.mk p.square (⟨k,encodedRootRow (ts w) k⟩ : Row w)
  have rh : root a.1 = x := by
    rcases (copy_eq_iff a.1 e).mp loc with h|h
    · exact (congrArg root h).trans first
    · exact (congrArg root h).trans second
  exact p.square_injective _ _ _ (Quotient.exact ((Finset.mem_filter.mp am).2.trans rh.symm))

/-- If a weight-three copy has a nonroot shared row, its unique externally
shared column is the seam or both outer boundary columns. Thus each of these
copies names its external column using boundary labels alone. -/
theorem first_three_interface_column_boundary (W : OverlapWickWitness p) {e : Fin 8}
    (three : firstCopyExternalWeight p e = 3) (shared : (firstNonrootSharedRows p e).Nonempty) :
    ∀ y ∈ firstExternalSharedClasses p.circle e,
      y = Quotient.mk p.circle ⟨copyFirstTree e,(T w (copyFirstTree e)).right⟩ ∨
        y = Quotient.mk p.circle ⟨copyFirstTree e,(T w (copyFirstTree e)).left⟩ ∧
        y = Quotient.mk p.circle ⟨copySecondTree e,(T w (copySecondTree e)).right⟩ := by
  intro y hy
  obtain ⟨x,hx⟩ := shared
  let A := copyFirstTree e
  let B := copySecondTree e
  let row (i : Pos) := Quotient.mk p.square (⟨i,encodedRootRow (ts w) i⟩ : Row w)
  let a := criticalLeftBoundarySlot (ts w) A
  let b := criticalRightBoundarySlot (ts w) B
  let seam := criticalRightBoundarySlot (ts w) A
  have hx' := (Finset.mem_filter.mp hx).1
  have pos := Finset.card_pos.mpr ⟨_,hx'⟩
  change 2*(firstExternalSharedClasses p.square e).card+(firstExternalSharedClasses p.circle e).card = 3 at three
  have oneC : (firstExternalSharedClasses p.circle e).card ≤ 1 := by omega
  have oneR : (firstExternalSharedClasses p.square e).card ≤ 1 := by omega
  have unique {z} (hz : z ∈ firstExternalSharedClasses p.circle e) := Finset.card_le_one.mp oneC _ hy _ hz
  by_cases h : y = Quotient.mk p.circle (slotCircle (ts w) seam)
  · exact .inl h
  apply Or.inr
  have hm := first_seam_mates_of_confined_column w p W e (fun hz => h (unique hz))
  have hs := W.mate_square_class seam
  change W.mate seam = criticalLeftBoundarySlot (ts w) B at hm
  rw [hm] at hs
  change row B=row A at hs
  have blocked : row A ∉ firstExternalSharedClasses p.square e := by
    intro inside
    have eq := Finset.card_le_one.mp oneR _ inside _ hx'
    exact root_not_nonroot w p eq (hs.trans eq) hx
  have outer := first_boundary_mates_of_confined_column w p W e
  constructor
  · by_contra hn
    have leave := outer.1 (fun hz => hn (unique hz))
    exact blocked (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨_,rfl⟩,⟨_,hs⟩,_,W.mate_square_class a,leave⟩)
  · by_contra hn
    have leave := outer.2 (fun hz => hn (unique hz))
    exact blocked (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨_,rfl⟩,⟨_,hs⟩,_,(W.mate_square_class b).trans hs,leave⟩)

/-- A weight-two copy has no nonroot shared row. -/
theorem first_nonroot_shared_rows_tight (W : OverlapWickWitness p) {e : Fin 8} (tight : firstCopyExternalWeight p e=2) :
    (firstNonrootSharedRows p e).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hf,hs⟩ := first_tight_external_roots w p W tight (Finset.mem_filter.mp hx).1
  exact root_not_nonroot w p hf hs hx

/-- Even a weight-four copy has at most one nonroot shared row. If it
has two shared rows then it has no shared columns, forcing one row to be
the common root. -/
theorem first_nonroot_shared_rows_le_one (W : OverlapWickWitness p) {e : Fin 8}
    (small : firstCopyExternalWeight p e≤4) : (firstNonrootSharedRows p e).card≤1 := by
  let R := firstExternalSharedClasses p.square e
  let S := firstNonrootSharedRows p e
  have sub : S ⊆ R := Finset.filter_subset ..
  have le := Finset.card_le_card sub
  by_cases few : R.card≤1
  · exact le.trans few
  change 2*R.card + (firstExternalSharedClasses p.circle e).card ≤ 4 at small
  have none : firstExternalSharedClasses p.circle e=∅ := Finset.card_eq_zero.mp (by omega)
  let x := Quotient.mk p.square (⟨copyFirstTree e,encodedRootRow (ts w) (copyFirstTree e)⟩ : Row w)
  obtain ⟨hx,hs⟩ := first_shared_roots_of_no_external_column w p W none
  have notMem : x∉S := root_not_nonroot w p rfl hs
  have card := Finset.card_le_card (Finset.insert_subset (show x∈R from hx) sub)
  rw [Finset.card_insert_of_notMem notMem] at card
  change S.card≤1
  omega


/-- With only one loose copy, that copy pays all the nonroot shared row charges. -/
theorem first_one_loose_row_addresses (W : OverlapWickWitness p)
    (sector : recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p)
    (e : Fin 8) (tight : ∀ v ≠ e, firstCopyExternalWeight p v=2) :
    ∃ E : Finset (Row w), (E.card : ℤ) ≤ 2*(dimensionDeficit (ts w) p-4)+(firstNonrootSharedRows p e).card ∧
      exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool (ts w) p.circle E := by
  obtain ⟨E,he,sub⟩ := first_interface_row_addresses w p W sector
  rw [Finset.sum_eq_single e (fun v _ h => by rw [first_nonroot_shared_rows_tight w p W (tight v h)]; rfl)
    (by simp)] at he
  exact ⟨E,he,sub⟩

private theorem row_pool_extensions (z b : ℕ) :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support) (F : Finset (TraceOverlapPattern (T w))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (ts w) p ≤ z ∧
        ∃ E : Finset (Row w), E.card ≤ b ∧ exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool (ts w) p.circle E) →
      F.card ≤ K*(1+∑ i, (w i).val.cost)^b*(F.image TraceOverlapPattern.circle).card := by
  let D := 129^2*(16+b)
  refine ⟨2^(D*D)*16^(3*(z+7)),?_⟩
  intro f w F hF
  apply count_square_addresses w F b _ (fun p E => exceptionalSquareOccurrences p ⊆ firstExceptionalRowPool (ts w) p.circle E.val)
  · intro p hp
    obtain ⟨E,he,sub⟩ := (hF _ hp).2.2
    exact ⟨⟨E,he⟩,sub⟩
  · intro r hr E
    obtain ⟨p₀,h₀,rfl⟩ := Finset.mem_image.mp hr
    have hc := (firstExceptionalRowPool_card (ts w) p₀ E.val).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left E.property 16))
    have hbr := branch_rows_at_deficit p₀ (hF p₀ h₀).1.some z (hF p₀ h₀).2.1
    apply le_trans _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hc hc))
      (Nat.pow_le_pow_right (by decide : 0 < 16) hbr))
    apply wick_localized_row_record_count w _ p₀.circle (firstExceptionalRowPool (ts w) p₀.circle E.val)
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨h₁,h₂,h₃⟩ := hp
    exact ⟨(hF _ h₁).1,h₂,h₂ ▸ h₃⟩

/-- For a family with at most one loose copy per pattern, the free row
address budget gives the exponent for all extensions of each column relation. -/
theorem first_one_loose_row_extensions (z b : ℕ) :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support) (F : Finset (TraceOverlapPattern (T w))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (ts w) p ≤ z ∧
        recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p ∧
        ∃ e : Fin 8, (∀ v ≠ e, firstCopyExternalWeight p v=2) ∧
          2*(dimensionDeficit (ts w) p-4)+(firstNonrootSharedRows p e).card ≤ (b:ℤ)) →
      F.card ≤ K*(1+∑ i, (w i).val.cost)^b*(F.image TraceOverlapPattern.circle).card := by
  obtain ⟨K,hK⟩ := row_pool_extensions z b
  refine ⟨K,fun w F h => hK w F (fun p hp => ?_)⟩
  obtain ⟨W,hz,sector,e,tight,bound⟩ := h p hp
  obtain ⟨E,he,sub⟩ := first_one_loose_row_addresses w p W.some sector e tight
  exact ⟨W,hz,E,by omega,sub⟩

/-- At deficit five, all tight interfaces give at most two powers of
tree size per fixed column relation. -/
theorem first_deficit_five_tight_row_extensions :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support) (F : Finset (TraceOverlapPattern (T w))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (ts w) p=5 ∧
        recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p ∧
        ∀ e, firstCopyExternalWeight p e=2) →
      F.card ≤ K*(1+∑ i, (w i).val.cost)^2*(F.image TraceOverlapPattern.circle).card := by
  obtain ⟨K,hK⟩ := first_one_loose_row_extensions 5 2
  refine ⟨K,fun w F hF => hK w F (fun p hp => ?_)⟩
  obtain ⟨W,hz,sector,tight⟩ := hF _ hp
  refine ⟨W,by omega,sector,0,fun v _ => tight v,?_⟩
  rw [hz,first_nonroot_shared_rows_tight w p W.some (tight 0)]
  decide

/-- At deficit five even one exceptional interface costs at most three
powers per column relation, allowing every pattern with a weight-four copy. -/
theorem first_deficit_five_one_loose_row_extensions :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support) (F : Finset (TraceOverlapPattern (T w))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (ts w) p=5 ∧
        recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p ∧
        ∃ e, ∀ v ≠ e, firstCopyExternalWeight p v=2) →
      F.card ≤ K*(1+∑ i, (w i).val.cost)^3*(F.image TraceOverlapPattern.circle).card := by
  obtain ⟨K,hK⟩ := first_one_loose_row_extensions 5 3
  refine ⟨K,fun w F hF => hK w F (fun p hp => ?_)⟩
  obtain ⟨W,hz,sector,e,tight⟩ := hF _ hp
  refine ⟨W,by omega,sector,e,tight,?_⟩
  let v : Fin 8 := if e=0 then 1 else 0
  have ne : e≠v := by dsimp only [v]; split_ifs <;> omega
  have hi := first_native_two_external_interfaces w p sector W.some e v ne
  rw [tight v ne.symm] at hi
  change dimensionDeficit (ts w) p=5 at hz
  rw [hz] at hi
  have bound := first_nonroot_shared_rows_le_one w p W.some (e:=e) (by omega)
  omega

/-- At the first positive deficit, the number of row addresses is at most
four if at most two copies have a nonroot shared row, or if at least three
middle row occurrences are off the roots. The latter condition permits
arbitrary numbers of loose interfaces. -/
theorem first_deficit_five_four_row_extensions :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support) (F : Finset (TraceOverlapPattern (T w))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (ts w) p=5 ∧
        recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p ∧
        ((Finset.univ.filter (fun e => (firstNonrootSharedRows p e).Nonempty)).card ≤ 2 ∨ 3 ≤ (nonrootMiddle p).card)) →
      F.card ≤ K*(1+∑ i, (w i).val.cost)^4*(F.image TraceOverlapPattern.circle).card := by
  obtain ⟨K,hK⟩ := row_pool_extensions 5 4
  refine ⟨K,?_⟩
  intro f w F h
  apply hK w F
  intro p hp
  obtain ⟨W,hz,sector,case⟩ := h p hp
  change dimensionDeficit (ts w) p=5 at hz
  refine ⟨W,hz.le,?_⟩
  rcases case with few|many
  · obtain ⟨E,he,sub⟩ := first_interface_row_addresses w p W.some sector
    have count (e : Fin 8) : (firstNonrootSharedRows p e).card ≤ if (firstNonrootSharedRows p e).Nonempty then 1 else 0 := by
      split_ifs with some
      · let v : Fin 8 := if e=0 then 1 else 0
        have ne : e≠v := by dsimp only [v]; split_ifs <;> omega
        have hi := first_native_two_external_interfaces w p sector W.some e v ne
        have lo := (first_native_external_interface_arc w p sector W.some v 1 (by decide) (by decide)).1
        rw [hz] at hi
        exact first_nonroot_shared_rows_le_one w p W.some (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp some,Finset.card_empty]
    have lim := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => count e)
    simp only [Finset.sum_boole,Nat.cast_id] at lim
    have size := lim.trans few
    rw [hz,←Nat.cast_sum] at he
    exact ⟨E,by omega,sub⟩
  · obtain ⟨E,he,sub⟩ := first_wick_nonroot_pair_addresses p W.some
    have hb := first_excess_root_row_budget p W.some
    obtain ⟨d,m,hd,physical⟩ := exists_sample_for_sector (fun _ : Fin (2*4) => false)
      (⟨w,p,W.some⟩ : SupportedOriginalWickInput f (2*4*(0+2))) ⟨sector,by simp [uniformBlockMarks]⟩
    have lower := twice_order_le_survivor_middleStepCount hd _ _ physical
    change 8 ≤ middleStepCount p at lower
    rw [hz] at hb
    norm_num at hb
    exact ⟨E,by omega,sub⟩

end EllipsoidFitting.Roadmap.ShortCollision
