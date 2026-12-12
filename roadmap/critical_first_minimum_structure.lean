import roadmap.critical_arc_identity
import roadmap.critical_saturated_leaf_pairs

/-! # Three-arc overlaps of the minimum first-collision moment

Subtracting the identity for an arc from the identities for its two adjacent
pieces counts classes meeting the two pieces and their complement. The result
forces exactly one common circle and excludes every three-arc square. At
order eight six circle addresses cover all the branching classes, and the full
choice of these addresses costs at most a constant times d^(13/25) on the
seven-fourths schedules. Every square separator forces a row identification
within its own pair of trees.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape

section Classes
variable {α I : Type*} [Fintype I] [DecidableEq I] (r : Setoid α) [Fintype (Quotient r)]
  (copy : α → I)

/-- A class meets a set of copies when one representative is in the set. -/
def classTouches (x : Quotient r) (A : Finset I) : Prop :=
  ∃ a, Quotient.mk r a = x ∧ copy a ∈ A

/-- Classes seen in both given sets of copies and also outside their union. -/
noncomputable def threeArcClasses (A B : Finset I) : Finset (Quotient r) :=
  Finset.univ.filter fun x => classTouches r copy x A ∧ classTouches r copy x B ∧
    classTouches r copy x (A ∪ B)ᶜ

private noncomputable def meetCount (A : Finset I) : ℕ :=
  (Finset.univ.filter fun x => classTouches r copy x A).card

private noncomputable def insideCount (A : Finset I) : ℕ :=
  (Finset.univ.filter fun x : Quotient r => ∀ a, Quotient.mk r a = x → copy a ∈ A).card

private theorem class_arc_count (A B : Finset I) (hab : Disjoint A B) :
    meetCount r copy A + insideCount r copy A + (meetCount r copy B + insideCount r copy B) =
      meetCount r copy (A ∪ B) + insideCount r copy (A ∪ B) + (threeArcClasses r copy A B).card := by
  unfold meetCount insideCount
  simp only [Finset.card_filter,threeArcClasses,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  let C := (A ∪ B)ᶜ
  have hunion : classTouches r copy x (A ∪ B) ↔ classTouches r copy x A ∨ classTouches r copy x B := by
    simp only [classTouches,Finset.mem_union,and_or_left,exists_or]
  have hIA : (∀ a, Quotient.mk r a = x → copy a ∈ A) ↔
      ¬classTouches r copy x B ∧ ¬classTouches r copy x C := by
    simp only [classTouches,C,Finset.mem_compl,Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun ⟨a,ha,hb⟩ => Finset.disjoint_left.mp hab (h a ha) hb,
        fun ⟨a,ha,hc⟩ => hc (Or.inl (h a ha))⟩
    · rintro ⟨hb,hc⟩ a ha
      by_contra h
      exact hc ⟨a,ha,fun hh => hh.elim h (fun hB => hb ⟨a,ha,hB⟩)⟩
  have hIB : (∀ a, Quotient.mk r a = x → copy a ∈ B) ↔
      ¬classTouches r copy x A ∧ ¬classTouches r copy x C := by
    simp only [classTouches,C,Finset.mem_compl,Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun ⟨a,ha,hb⟩ => Finset.disjoint_left.mp hab hb (h a ha),
        fun ⟨a,ha,hc⟩ => hc (Or.inr (h a ha))⟩
    · rintro ⟨ha,hc⟩ a hx
      by_contra h
      exact hc ⟨a,hx,fun hh => hh.elim (fun hA => ha ⟨a,hx,hA⟩) h⟩
  have hIU : (∀ a, Quotient.mk r a = x → copy a ∈ A ∪ B) ↔ ¬classTouches r copy x C := by
    simp only [classTouches,C,Finset.mem_compl,not_exists,not_and,not_not]
  have hsome : classTouches r copy x A ∨ classTouches r copy x B ∨ classTouches r copy x C := by
    obtain ⟨a,ha⟩ := Quotient.exists_rep x
    by_cases hA : copy a ∈ A
    · exact Or.inl ⟨a,ha,hA⟩
    by_cases hB : copy a ∈ B
    · exact Or.inr (Or.inl ⟨a,ha,hB⟩)
    exact Or.inr (Or.inr ⟨a,ha,by simp [C,hA,hB]⟩)
  rw [hIA,hIB,hIU,hunion]
  by_cases ha : classTouches r copy x A <;> by_cases hb : classTouches r copy x B <;>
    by_cases hc : classTouches r copy x C <;> simp_all [C]

private theorem compare_filter_card {β : Type*} (P : β → Prop) (F G : Fintype β)
    (u v : DecidablePred P) :
    (@Finset.filter β P u (@Finset.univ β F)).card = (@Finset.filter β P v (@Finset.univ β G)).card := by
  cases Subsingleton.elim F G
  cases Subsingleton.elim u v
  rfl

end Classes

private theorem nativeMinimum_live {q : ℕ} {f : DerivationTree →₀ ℝ}
    (w : Fin (2*q*(0+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=q) (n:=0) _) :
    ∃ (d m : ℕ) (W : OverlapWickWitness p), 0 < d ∧
      signedCollisionTerm d m (fun _ : Fin (2*q) => false) (⟨w,p,W⟩ : SupportedOriginalWickInput f _) ≠ 0 := by
  obtain ⟨_,_,hsec,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  let X : SupportedOriginalWickInput f (2*q*(0+2)) := ⟨w,p,W⟩
  let d := Nat.card (Quotient p.circle)+1
  let m := Nat.card (Quotient p.square)
  have hpos : 0 < actualWickLabelFactor X.trees d m X.pattern := by
    unfold actualWickLabelFactor
    have hs : 0 < m.descFactorial (Nat.card (Quotient X.pattern.square)) := Nat.descFactorial_pos.mpr le_rfl
    have hc : 0 < d.descFactorial (Nat.card (Quotient X.pattern.circle)) := Nat.descFactorial_pos.mpr (Nat.le_succ _)
    have hd : 0 < (d:ℝ) := by dsimp only [d]; positivity
    positivity
  have hterm : signedCollisionTerm d m (fun _ : Fin (2*q) => false) X ≠ 0 := by
    unfold signedCollisionTerm
    rw [ite_eq_left ⟨hsec, by simp [uniformBlockMarks]⟩]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Finsupp.mem_support_iff.mp (w i).property) hpos.ne'
  exact ⟨d,m,W,Nat.succ_pos _,hterm⟩

/-- Each native minimum pattern has a unique middle tree in every copy. -/
theorem native_minimum_unique_middle_block {q : ℕ} {f : DerivationTree →₀ ℝ}
    (w : Fin (2*q*(0+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=q) (n:=0) _) (c : Fin (2*q)) :
    ∃! i, copyOf i = c ∧ MiddleBlockStep p i := by
  obtain ⟨d,m,W,hd,hterm⟩ := nativeMinimum_live w p hp
  exact (minimum_survivor_geometry hd _ (⟨w,p,W⟩ : SupportedOriginalWickInput f _) hterm
    (Finset.mem_filter.mp hp).2.1).2.2.1 c

/-- The arc identity for a native minimum pattern, independently of the
number of physical sample rows and columns available to label it. -/
theorem native_minimum_arc_identity {q : ℕ} {f : DerivationTree →₀ ℝ}
    (w : Fin (2*q*(0+2)) → f.support)
    (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=q) (n:=0) _) (s : Fin (2*q)) (a : ℕ)
    (ha : 0 < a) (hu : a < 2*q) :
    2 * meetSquares p (arcCopies s a) + 2 * insideSquares p (arcCopies s a) +
      meetCircles p (arcCopies s a) + insideCircles p (arcCopies s a) + a =
    4 * (∑ i ∈ Finset.univ.filter (fun i => copyOf i ∈ arcCopies s a), (w i).val.cost) + 1 := by
  obtain ⟨d,m,W,hd,hterm⟩ := nativeMinimum_live w p hp
  exact minimum_arc_identity hd _ (⟨w,p,W⟩ : SupportedOriginalWickInput f _) hterm
    (Finset.mem_filter.mp hp).2.1 s a ha hu

private theorem arcs_add {N : ℕ} (s : Fin N) (a b : ℕ) (hu : a+b < N) :
    let start := (⟨a,by omega⟩ : Fin N)+s
    let K := fun (u : Fin N) (n : ℕ) => (Finset.univ.filter fun i : Fin N => i.val < n).image (·+u)
    Disjoint (K s a) (K start b) ∧ K s a ∪ K start b = K s (a+b) := by
  let u : Fin N := ⟨a,by omega⟩
  have hval (i : Fin N) (hi : i.val < b) : (i+u).val = i.val+a := by
    rw [Fin.val_add, Nat.mod_eq_of_lt (by change i.val+a < N; omega)]
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hA hB
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hB
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    change j+(u+s)=i+s at he
    rw [←add_assoc] at he
    have hv := congrArg Fin.val (add_right_cancel he)
    rw [hval j hj'] at hv
    omega
  · ext x
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := (Finset.mem_filter.mp hi).2; omega⟩,rfl⟩
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have hj' := (Finset.mem_filter.mp hj).2
        exact Finset.mem_image.mpr ⟨j+u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hval j hj']; omega⟩,add_assoc ..⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      have hi' := (Finset.mem_filter.mp hi).2
      by_cases he : i.val < a
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩)
      · let j : Fin N := ⟨i.val-a,by omega⟩
        have hj : j.val < b := by dsimp [j]; omega
        have hji : j+u=i := Fin.ext ((hval j hj).trans (by dsimp [j]; omega))
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,(add_assoc ..).symm.trans (congrArg (·+s) hji)⟩)


section Arcs
variable {q : ℕ} {f : DerivationTree →₀ ℝ} (w : Fin (2*q*(0+2)) → f.support)
  (p : TraceOverlapPattern (Shapes (fun i => (w i).val))) (hp : p ∈ minimumNativePatterns (q:=q) (n:=0) _)
include hp

/-- For a partition into three nonempty cyclic arcs, no row class meets all
three arcs and exactly one column class does. -/
theorem native_minimum_three_arcs (s : Fin (2*q)) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hu : a+b < 2*q) :
    let A := arcCopies s a
    let B := arcCopies ((⟨a,by omega⟩ : Fin (2*q))+s) b
    (threeArcClasses p.square (fun x => copyOf x.1) A B).card = 0 ∧
    (threeArcClasses p.circle (fun x => copyOf x.1) A B).card = 1 := by
  let t := (⟨a,by omega⟩ : Fin (2*q))+s
  let A := arcCopies s a
  let B := arcCopies t b
  let U := arcCopies s (a+b)
  obtain ⟨hd,he⟩ : Disjoint A B ∧ A ∪ B = U := arcs_add s a b hu
  let K := fun (I : Finset (Fin (2*q))) =>
    Finset.univ.filter fun i : Fin (2*q*(0+2)) => copyOf i ∈ I
  have hc : (∑ i ∈ K U, (w i).val.cost) = (∑ i ∈ K A, (w i).val.cost) + ∑ i ∈ K B, (w i).val.cost := by
    have hK : K U = K A ∪ K B := by ext i; simp [K,←he]
    rw [hK,Finset.sum_union]
    exact Finset.disjoint_left.mpr fun i h1 h2 => Finset.disjoint_left.mp hd
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hs := class_arc_count p.square (fun x => copyOf x.1) A B hd
  have hl := class_arc_count p.circle (fun x => copyOf x.1) A B hd
  have hmeetSquares (V : Finset (Fin (2*q))) :
      meetCount p.square (fun i => copyOf i.1) V = meetSquares p V := by
    unfold meetCount meetSquares
    apply compare_filter_card
  have hinsideSquares (V : Finset (Fin (2*q))) :
      insideCount p.square (fun i => copyOf i.1) V = insideSquares p V := by
    unfold insideCount insideSquares
    apply compare_filter_card
  have hmeetCircles (V : Finset (Fin (2*q))) :
      meetCount p.circle (fun i => copyOf i.1) V = meetCircles p V := by
    unfold meetCount meetCircles
    apply compare_filter_card
  have hinsideCircles (V : Finset (Fin (2*q))) :
      insideCount p.circle (fun i => copyOf i.1) V = insideCircles p V := by
    unfold insideCount insideCircles
    apply compare_filter_card
  simp only [hmeetSquares,hinsideSquares] at hs
  simp only [hmeetCircles,hinsideCircles] at hl
  rw [he] at hs hl
  let F := fun (I : Finset (Fin (2*q))) =>
    2*meetSquares p I + 2*insideSquares p I + meetCircles p I + insideCircles p I
  have hA : F A + a = 4*(∑ i ∈ K A, (w i).val.cost)+1 := native_minimum_arc_identity w p hp s a ha (by omega)
  have hB : F B + b = 4*(∑ i ∈ K B, (w i).val.cost)+1 := native_minimum_arc_identity w p hp t b hb (by omega)
  have hU : F U + (a+b) = 4*(∑ i ∈ K U, (w i).val.cost)+1 := native_minimum_arc_identity w p hp s (a+b) (by omega) hu
  dsimp only [F] at hA hB hU
  change (threeArcClasses p.square (fun x => copyOf x.1) A B).card = 0 ∧
    (threeArcClasses p.circle (fun x => copyOf x.1) A B).card = 1
  omega

/-- The classes having an occurrence at a copy and occurrences on each side
of that copy in the linear order. -/
noncomputable def middleCopyClasses {α : Type*} (r : Setoid α) [Fintype (Quotient r)]
    (copy : α → Fin (2*q)) (j : Fin (2*q)) : Finset (Quotient r) :=
  Finset.univ.filter fun x =>
    (∃ a, Quotient.mk r a = x ∧ copy a < j) ∧
    (∃ a, Quotient.mk r a = x ∧ copy a = j) ∧
      ∃ a, Quotient.mk r a = x ∧ j < copy a

omit hp in
private theorem middle_eq_three {α : Type*} (r : Setoid α) [Fintype (Quotient r)]
    (copy : α → Fin (2*q)) (j : Fin (2*q)) :
    middleCopyClasses r copy j = threeArcClasses r copy
      (Finset.univ.filter (· < j)) {j} := by
  ext x
  simp only [middleCopyClasses,threeArcClasses,Finset.mem_filter,Finset.mem_univ,true_and,classTouches,
    Finset.mem_singleton,Finset.mem_compl,Finset.mem_union,←le_iff_lt_or_eq,not_le]

/-- Every interior copy has precisely one circle occurring on both sides;
no square has occurrences on both sides of a copy where it occurs. -/
theorem native_minimum_middle_copies (j : Fin (2*q)) :
    (middleCopyClasses p.square (fun x => copyOf x.1) j).card = 0 ∧
    (middleCopyClasses p.circle (fun x => copyOf x.1) j).card =
      if 0 < j.val ∧ j.val+1 < 2*q then 1 else 0 := by
  by_cases hj : 0 < j.val ∧ j.val+1 < 2*q
  · rw [ite_eq_left hj,middle_eq_three,middle_eq_three]
    let : NeZero (2*q) := ⟨by omega⟩
    have h := native_minimum_three_arcs w p hp 0 j.val 1 hj.1 (by decide) hj.2
    have hA : arcCopies (0 : Fin (2*q)) j.val = Finset.univ.filter (· < j) := by
      ext i; simp only [arcCopies,add_zero,Finset.image_id',Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def]
    have hB : arcCopies j 1 = {j} := by
      ext i; simpa [arcCopies,Fin.val_eq_zero_iff,←sub_eq_add_neg] using (sub_eq_zero : i-j=0 ↔ i=j)
    simpa only [hA,add_zero,hB] using h
  · rw [ite_eq_right hj]
    have hz {α : Type} (r : Setoid α) [Fintype (Quotient r)] (copy : α → Fin (2*q)) :
        (middleCopyClasses r copy j).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨⟨a,_,ha⟩,_,⟨b,_,hb⟩⟩ := (Finset.mem_filter.mp hx).2
      have ha' := Fin.lt_def.mp ha
      have hb' := Fin.lt_def.mp hb
      have h := (copy b).isLt
      omega
    exact ⟨hz _ _,hz _ _⟩

end Arcs

section Incidences

/-- Distinct copies containing representatives of a single quotient class. -/
noncomputable def classCopies {q : ℕ} {α : Type*} (r : Setoid α) (copy : α → Fin (2*q))
    (x : Quotient r) : Finset (Fin (2*q)) :=
  Finset.univ.filter fun j => ∃ a, Quotient.mk r a = x ∧ copy a = j

private theorem finite_middle_card {N : ℕ} (S : Finset (Fin N)) (hn : S.Nonempty) :
    (Finset.univ.filter fun j : Fin N => (∃ i ∈ S, i < j) ∧ j ∈ S ∧ ∃ k ∈ S, j < k).card =
      S.card - 2 := by
  let lo := S.min' hn
  let hi := S.max' hn
  have hlo : lo ∈ S := S.min'_mem hn
  have hhi : hi ∈ S := S.max'_mem hn
  have hset : (Finset.univ.filter fun j : Fin N => (∃ i ∈ S, i < j) ∧ j ∈ S ∧ ∃ k ∈ S, j < k) =
      (S.erase lo).erase hi := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    constructor
    · rintro ⟨⟨i,hi',hl⟩,hj,⟨k,hk,hu⟩⟩
      exact ⟨(hu.trans_le (S.le_max' _ hk)).ne,((S.min'_le _ hi').trans_lt hl).ne',hj⟩
    · rintro ⟨h1,h0,hj⟩
      exact ⟨⟨lo,hlo,lt_of_le_of_ne (S.min'_le _ hj) h0.symm⟩,hj,
        ⟨hi,hhi,lt_of_le_of_ne (S.le_max' _ hj) h1⟩⟩
  rw [hset]
  by_cases he : hi = lo
  · have hh : S = {lo} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hlo,fun i hi' => ?_⟩
      exact le_antisymm (he ▸ S.le_max' _ hi') (S.min'_le _ hi')
    simp [hh,he]
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he,hhi⟩),Finset.card_erase_of_mem hlo]
    omega

private theorem class_copy_excess {q : ℕ} {α : Type*} (r : Setoid α) [Fintype (Quotient r)]
    (copy : α → Fin (2*q)) :
    (∑ x : Quotient r, ((classCopies r copy x).card-2)) =
      ∑ j, (middleCopyClasses r copy j).card := by
  simp only [middleCopyClasses,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let S := classCopies r copy x
  have hmem (j : Fin (2*q)) : j ∈ S ↔ ∃ a, Quotient.mk r a=x ∧ copy a=j := by
    simp [S,classCopies]
  have hn : S.Nonempty := by
    obtain ⟨a,ha⟩ := Quotient.exists_rep x
    exact ⟨copy a,(hmem _).mpr ⟨a,ha,rfl⟩⟩
  rw [←finite_middle_card S hn,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  apply if_congr _ rfl rfl
  simp_rw [hmem]
  constructor
  · rintro ⟨⟨i,⟨a,ha,rfl⟩,hl⟩,hj,⟨k,⟨b,hb,rfl⟩,hu⟩⟩
    exact ⟨⟨a,ha,hl⟩,hj,⟨b,hb,hu⟩⟩
  · rintro ⟨⟨a,ha,hl⟩,hj,⟨b,hb,hu⟩⟩
    exact ⟨⟨copy a,⟨a,ha,rfl⟩,hl⟩,hj,⟨copy b,⟨b,hb,rfl⟩,hu⟩⟩

/-- At order eight every row class occurs in at most two copies. Across all
circle classes there are exactly six copy occurrences beyond the first two
per class. In particular at most six circle classes span three or more copies. -/
theorem first_minimum_copy_budget {f : DerivationTree →₀ ℝ}
    (w : Fin (2*4*(0+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    (∀ x : Quotient p.square, (classCopies p.square (fun a => copyOf a.1) x).card ≤ 2) ∧
    (∑ x : Quotient p.circle, ((classCopies p.circle (fun a => copyOf a.1) x).card - 2)) = 6 ∧
    (Finset.univ.filter fun x : Quotient p.circle =>
      2 < (classCopies p.circle (fun a => copyOf a.1) x).card).card ≤ 6 := by
  let Rs := fun x : Quotient p.square => (classCopies p.square (fun a => copyOf a.1) x).card
  let Cs := fun x : Quotient p.circle => (classCopies p.circle (fun a => copyOf a.1) x).card
  have hs : (∑ x, (Rs x-2)) = 0 := by
    rw [show (∑ x, (Rs x-2)) = _ from class_copy_excess p.square (fun a => copyOf a.1)]
    exact Finset.sum_eq_zero fun j _ => (native_minimum_middle_copies w p hp j).1
  have hc : (∑ x, (Cs x-2)) = 6 := by
    rw [show (∑ x, (Cs x-2)) = _ from class_copy_excess p.circle (fun a => copyOf a.1)]
    calc _ = ∑ j : Fin 8, if 0 < j.val ∧ j.val+1 < 8 then 1 else 0 :=
          Finset.sum_congr rfl fun j _ => (native_minimum_middle_copies w p hp j).2
         _ = 6 := by decide
  refine ⟨fun x => ?_,hc,?_⟩
  · have h := (Finset.single_le_sum (fun (j : Quotient p.square) _ => Nat.zero_le (Rs j-2)) (Finset.mem_univ x)).trans_eq hs
    exact Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp h)
  · rw [Finset.card_filter,←hc]
    apply Finset.sum_le_sum
    intro x _
    change (if 2 < Cs x then 1 else 0) ≤ Cs x-2
    split <;> omega

end Incidences

section Separators

/-- At the first location a square separator forces a row collision within
its own pair of trees. In particular that pair cannot be row-disjoint. -/
theorem minimum_square_separator_local {q : ℕ} {f : DerivationTree →₀ ℝ}
    (w : Fin (2*q*(0+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=q) (n:=0) _) (i : Fin (2*q*(0+2)))
    (hi : i ∈ squareSeparatorBlocks p) :
    ∃ a : SquareOccurrence (Shapes (fun i => (w i).val)), a.1 ≠ i ∧ copyOf a.1 = copyOf i ∧
      p.square.r a ⟨i,encodedRootRow (fun t => (w t).val) i⟩ := by
  let b : SquareOccurrence (Shapes (fun i => (w i).val)) := ⟨i,encodedRootRow (fun t => (w t).val) i⟩
  let x := Quotient.mk p.square b
  obtain ⟨_,_,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨hS,hC⟩ := (Finset.mem_filter.mp hi).2
  have hM := S_root_middle_of_no_middle_circles (fun t => (w t).val) 1 p
    (overlapMoment_ne_zero_of_witness _ (by decide) p W) i hS hC
  change firstAppearance p.square Sigma.fst x < i ∧ i < lastAppearance p.square Sigma.fst x at hM
  obtain ⟨a,ha,hal⟩ := (firstAppearance_lt_iff p.square x i.val).mp hM.1
  have hl := Finset.max'_mem (appearanceBlocks p.square Sigma.fst x) (appearanceBlocks_nonempty p.square Sigma.fst x)
  obtain ⟨c,hc,hcx⟩ := (Finset.mem_filter.mp hl).2
  change c.1 = lastAppearance p.square Sigma.fst x at hc
  have hcu := Fin.lt_def.mp (hM.2.trans_eq hc.symm)
  by_cases e1 : copyOf a.1 = copyOf i
  · exact ⟨a,(Fin.lt_def.mpr hal).ne,e1,Quotient.exact ha⟩
  by_cases e2 : copyOf c.1 = copyOf i
  · exact ⟨c,(Fin.lt_def.mpr hcu).ne',e2,Quotient.exact hcx⟩
  have hmono : Monotone (copyOf (q:=q)) := by
    intro k l hkl
    by_contra! h
    have h1 := (block_lt_iff_copy_lt l (copyOf k).val).mpr h
    have h2 := (block_lt_iff_copy_lt k (copyOf k).val).not.mpr (lt_irrefl _)
    exact h2 ((Fin.le_def.mp hkl).trans_lt h1)
  have hmid : x ∈ middleCopyClasses p.square (fun a => copyOf a.1) (copyOf i) :=
    by
      simp only [middleCopyClasses,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨⟨a,ha,lt_of_le_of_ne (hmono (Fin.lt_def.mpr hal).le) e1⟩,
        ⟨b,rfl,rfl⟩,⟨c,hcx,lt_of_le_of_ne (hmono (Fin.lt_def.mpr hcu).le) (Ne.symm e2)⟩⟩
  have hz := (native_minimum_middle_copies w p hp (copyOf i)).1
  exact (Finset.notMem_empty x ((Finset.card_eq_zero.mp hz) ▸ hmid)).elim

/-- With disjoint rows within every copy there are no square separators.
The label weight in this stratum depends only on total tree cost. -/
theorem minimum_row_disjoint_label {q d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (w : Fin (2*q*(0+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=q) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    squareSeparatorBlocks p = ∅ ∧
      actualWickLabelFactor (fun i => (w i).val) d m p =
        minimumFiberLabel d m q (∑ i, (w i).val.cost,0) := by
  have hempty : squareSeparatorBlocks p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨a,hne,hcopy,hr⟩ := minimum_square_separator_local w p hp i hi
    exact hne (hrow _ _ hr hcopy)
  refine ⟨hempty,?_⟩
  obtain ⟨hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨ha,hb⟩ := minimum_class_counts (fun i => (w i).val) p (overlapMoment_ne_zero_of_witness _ hd p W) hm hz
  simp only [hempty,Finset.card_empty] at ha hb
  unfold actualWickLabelFactor minimumFiberLabel
  rw [ha,hb]
  rfl

end Separators

section Addresses

open Filter Topology

private theorem middle_class_copies_iff {q : ℕ} {α : Type*} (r : Setoid α) [Fintype (Quotient r)]
    (copy : α → Fin (2*q)) (x : Quotient r) (j : Fin (2*q)) :
    x ∈ middleCopyClasses r copy j ↔
      (∃ i ∈ classCopies r copy x, i < j) ∧ j ∈ classCopies r copy x ∧ ∃ k ∈ classCopies r copy x, j < k := by
  simp only [middleCopyClasses,classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨a,ha,hl⟩,hj,⟨b,hb,hu⟩⟩
    exact ⟨⟨copy a,⟨a,ha,rfl⟩,hl⟩,hj,⟨copy b,⟨b,hb,rfl⟩,hu⟩⟩
  · rintro ⟨⟨i,⟨a,ha,rfl⟩,hl⟩,hj,⟨k,⟨b,hb,rfl⟩,hu⟩⟩
    exact ⟨⟨a,ha,hl⟩,hj,⟨b,hb,hu⟩⟩

/-- All circle classes spanning at least three copies are named by one
address from each interior copy. The address for a copy names its unique
circle present also on each side of that copy. -/
theorem first_minimum_branch_addresses {f : DerivationTree →₀ ℝ}
    (w : Fin (2*4*(0+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    ∃ A : Fin 6 → CircleOccurrence (Shapes (fun i => (w i).val)),
      (∀ j, (copyOf (A j).1).val = j.val+1) ∧
      (∀ j, Quotient.mk p.circle (A j) ∈ middleCopyClasses p.circle (fun a => copyOf a.1) (copyOf (A j).1)) ∧
      ∀ x : Quotient p.circle, 2 < (classCopies p.circle (fun a => copyOf a.1) x).card →
        ∃ j, Quotient.mk p.circle (A j) = x := by
  let t := fun j : Fin 6 => (⟨j.val+1,by omega⟩ : Fin 8)
  let middle := middleCopyClasses p.circle (fun a => copyOf a.1)
  have one (j : Fin 6) : (middle (t j)).card = 1 := by
    apply (native_minimum_middle_copies w p hp (t j)).2.trans
    exact ite_eq_left ⟨by dsimp [t]; omega,by dsimp [t]; omega⟩
  have existsA (j : Fin 6) : ∃ a : CircleOccurrence (Shapes (fun i => (w i).val)),
      copyOf a.1 = t j ∧ Quotient.mk p.circle a ∈ middle (t j) := by
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (one j)
    have hxin : x ∈ middle (t j) := hx ▸ Finset.mem_singleton_self x
    have hset := (middle_class_copies_iff p.circle (fun a => copyOf a.1) x (t j)).mp hxin
    have hrep := hset.2.1
    simp only [classCopies,Finset.mem_filter,Finset.mem_univ,true_and] at hrep
    obtain ⟨a,hax,hat⟩ := hrep
    exact ⟨a,hat,hax ▸ hxin⟩
  choose A hcopy hM using existsA
  refine ⟨A,fun j => congrArg Fin.val (hcopy j),fun j => hcopy j ▸ hM j,?_⟩
  intro x hx
  let S := classCopies p.circle (fun a => copyOf a.1) x
  have hS : S.Nonempty := Finset.card_pos.mp (by omega : 0 < (classCopies p.circle (fun a => copyOf a.1) x).card)
  have hpos := (finite_middle_card S hS).ge
  obtain ⟨j,hj⟩ := Finset.card_pos.mp ((Nat.sub_pos_of_lt hx).trans_le hpos)
  have hjx := (middle_class_copies_iff p.circle (fun a => copyOf a.1) x j).mpr (Finset.mem_filter.mp hj).2
  obtain ⟨⟨u,_,hul⟩,_,⟨v,_,huv⟩⟩ := (Finset.mem_filter.mp hj).2
  let j' : Fin 6 := ⟨j.val-1,by have := Fin.lt_def.mp huv; have := v.isLt; omega⟩
  have he : t j'=j := Fin.ext (by dsimp [t,j']; have := Fin.lt_def.mp hul; omega)
  have hz := hM j'
  rw [he] at hz
  exact ⟨j',(Finset.card_le_one.mp ((he ▸ one j').le)) _ hz _ hjx⟩

private theorem first_address_tuples {T : ℕ} (ts : Fin (2*4*(0+2)) → DerivationTree)
    (hc : ∀ i, (ts i).cost ≤ T) :
    Nat.card (Fin 6 → CircleOccurrence (Shapes ts)) ≤ (16*(2*T+1))^6 := by
  have hbound : Nat.card (CircleOccurrence (Shapes ts)) ≤ 16*(2*T+1) := by
    change Nat.card ((i : Fin (2*4*(0+2))) × Fin (Shapes ts i).circles) ≤ _
    rw [Nat.card_sigma]
    calc _ ≤ ∑ _ : Fin (2*4*(0+2)), (2*T+1) := Finset.sum_le_sum fun i _ => by
              rw [Nat.card_fin]
              change (Cactus.encode (ts i)).toShape.circles ≤ _
              rw [Cactus.encode_circles]
              have := hc i
              omega
         _ = _ := by simp
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.pow_le_pow_left hbound 6

/-- On every seven-fourths schedule the full choice of six circle addresses
has at most a constant times d^(13/25) possibilities per supported word. -/
theorem calibrated_first_branch_address_count {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlo : 6/25 ≤ ε) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ C : ℝ, ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ ts : Fin (2*4*(0+2)) → DerivationTree, (∀ i, ts i ∈ f.support) →
        (Nat.card (Fin 6 → CircleOccurrence (Shapes ts)):ℝ) ≤ C*(d:ℝ)^(13/25:ℝ) := by
  refine ⟨(16*(4*(witnessCutoff+1)+1))^6,?_⟩
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hd f ts hts
  let T := (witness hε hu).size d
  have hn := first_address_tuples ts (T:=T) (fun i => hd.2.2.2.2.1 (ts i) (hts i))
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd.1
  have hκ := Real.one_le_rpow hd1 (exponent_pos hu).le
  have hw := (witnessCutoff_pos).le
  have hT := (witness_size_le hε hu d).trans <| mul_le_mul_of_nonneg_left (degree_bounds hu hd.1).2 (by linarith)
  have hbase : 16*(2*(T:ℝ)+1) ≤ (16*(4*(witnessCutoff+1)+1))*(d:ℝ)^(exponent ε) := by
    dsimp only [T]
    linarith only [hT,hκ]
  have hh := (pow_le_pow_left₀ (by positivity) hbase 6)
  rw [mul_pow (16*(4*(witnessCutoff+1)+1)) ((d:ℝ)^(exponent ε)),←Real.rpow_mul_natCast (Nat.cast_nonneg d)] at hh
  apply (le_trans (by exact_mod_cast hn : (Nat.card (Fin 6 → CircleOccurrence (Shapes ts)):ℝ) ≤ (16*(2*(T:ℝ)+1))^6) hh).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by unfold exponent; push_cast; linarith)) (by positivity)

end Addresses

section Completions

open Filter Topology

/-- The prescribed address at each interior copy names a circle crossing
that copy. Together the six prescribed addresses cover every circle that
visits at least three copies. -/
def realizesBranchAddresses (ts : Fin (2*4*(0+2)) → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (A : Fin 6 → CircleOccurrence (Shapes ts)) : Prop :=
  (∀ j, (copyOf (A j).1).val = j.val+1) ∧
  (∀ j, Quotient.mk p.circle (A j) ∈ middleCopyClasses p.circle (fun a => copyOf a.1) (copyOf (A j).1)) ∧
  ∀ x : Quotient p.circle, 2 < (classCopies p.circle (fun a => copyOf a.1) x).card →
    ∃ j, Quotient.mk p.circle (A j) = x

/-- Maximum number of unpaid native patterns compatible with one prescribed
list of the six circle addresses. -/
noncomputable def firstUnpaidPatternCompletions (d : ℕ) (ts : Fin (2*4*(0+2)) → DerivationTree) : ℕ :=
  Finset.univ.sup fun A : Fin 6 → CircleOccurrence (Shapes ts) =>
    ((firstUnpaidBarePatterns d ts).filter fun p => realizesBranchAddresses ts p A).card

theorem first_unpaid_patterns_le_completions {f : DerivationTree →₀ ℝ}
    (w : Fin (2*4*(0+2)) → f.support) (d : ℕ) :
    let ts := fun i => (w i).val
    (firstUnpaidBarePatterns d ts).card ≤
      Nat.card (Fin 6 → CircleOccurrence (Shapes ts)) * firstUnpaidPatternCompletions d ts := by
  let ts := fun i => (w i).val
  let V := firstUnpaidBarePatterns d ts
  let K := fun A : Fin 6 → CircleOccurrence (Shapes ts) => V.filter fun p => realizesBranchAddresses ts p A
  have hsub : V ⊆ Finset.univ.biUnion K := by
    intro p hp
    obtain ⟨A,h1,h2,h3⟩ := first_minimum_branch_addresses w p (Finset.mem_filter.mp hp).1
    exact Finset.mem_biUnion.mpr ⟨A,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,h1,h2,h3⟩⟩
  apply (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans _)
  calc _ ≤ ∑ _ : Fin 6 → CircleOccurrence (Shapes ts), firstUnpaidPatternCompletions d ts :=
              Finset.sum_le_sum fun A hA => Finset.le_sup hA
       _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]; rfl

/-- The same absolute coefficient and symmetry weights as the minimum count,
with the count of patterns replaced by the worst branching-address fiber. -/
noncomputable def firstUnpaidMinimumCompletions (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Fin (2*4*(0+2)) → f.support,
    let ts := fun i => (w i).val
    if activationCopiesFit ε d (some T) ts then
      |∏ i, f (ts i)| * firstUnpaidPatternCompletions d ts /
        ((∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2))
    else 0

/-- The six prescribed addresses cost at most d^(13/25) in the actual
weighted count, uniformly in the cutoff and on every supported restriction. -/
theorem calibrated_first_minimum_count_of_completions {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlo : 6/25 ≤ ε) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T,
        firstUnpaidMinimumCount ε d T f ≤ C*(d:ℝ)^(13/25:ℝ)*firstUnpaidMinimumCompletions ε d T f := by
  obtain ⟨C,hC⟩ := calibrated_first_branch_address_count hε hu hlo fam
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [hC] with d hC f₀ f hf T
  let M := (max C 0)*(d:ℝ)^(13/25:ℝ)
  unfold firstUnpaidMinimumCount firstUnpaidMinimumCompletions
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  let ts := fun i => (w i).val
  let W := |∏ i, f (ts i)|
  let D := (∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2)
  by_cases hfit : activationCopiesFit ε d (some T) ts
  · simp only [show activationCopiesFit ε d (some T) (fun i => (w i).val) from hfit,ite_true]
    change W*(firstUnpaidBarePatterns d ts).card/D ≤ M*(W*firstUnpaidPatternCompletions d ts/D)
    have hA := (hC ts (fun i => hf (w i).property)).trans <| mul_le_mul_of_nonneg_right
      (le_max_left C 0) (by positivity)
    have hN : ((firstUnpaidBarePatterns d ts).card:ℝ) ≤
        (Nat.card (Fin 6 → CircleOccurrence (Shapes ts)):ℝ) * firstUnpaidPatternCompletions d ts := by
      exact_mod_cast first_unpaid_patterns_le_completions w d
    have hh := hN.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
    calc _ ≤ W*(M*firstUnpaidPatternCompletions d ts)/D :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) (by dsimp [D]; positivity)
         _ = _ := by ring
  · simp only [show ¬activationCopiesFit ε d (some T) (fun i => (w i).val) from hfit,ite_false,mul_zero,le_refl]

end Completions





end EllipsoidFitting.Roadmap.ShortCollision


