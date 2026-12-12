import roadmap.critical_first_external_row
import roadmap.critical_first_root_interiors
import roadmap.critical_first_confined_rows

/-! # Cross-copy matching of exceptional square classes

A row class represented outside an internally shared root has exactly two
copy labels. Its externally paired slots occur equally often on both copies.
A single row occurrence on one side contributes exactly four such slots.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open private copy_eq_iff copy_trees_ne from roadmap.critical_first_copy_columns

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Row := SquareOccurrence (T w)
private abbrev Slot := FourierSlotOccurrence (T w)
variable (p : TraceOverlapPattern (T w))
private noncomputable abbrev valAt (s : Slot w) := Quotient.mk p.square (slotSquare (ts w) s)
private noncomputable abbrev copies (x : Quotient p.square) := classCopies p.square (fun a => copyOf a.1) x

/-- Slots of a specified row class whose mates leave the indicated copy. -/
noncomputable def firstCopyClassExports (W : OverlapWickWitness p) (e : Fin 8) (x : Quotient p.square) :=
  Finset.univ.filter fun s : Slot w => valAt w p s = x ∧ copyOf s.1.1 = e ∧ copyOf (W.mate s).1.1 ≠ e

private theorem mem_copies (a : Row w) {x : Quotient p.square} (h : Quotient.mk p.square a = x) :
    copyOf a.1 ∈ copies w p x := by
  simp only [copies,classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨a,h,rfl⟩

/-- The unique other copy of an externally shared class, with its precise support. -/
theorem first_external_shared_partner (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e : Fin 8} {x : Quotient p.square} (hx : x ∈ firstExternalSharedClasses p.square e) :
    ∃ v : Fin 8, v ≠ e ∧ copies w p x = {e,v} := by
  obtain ⟨⟨a,ha⟩,_,b,hb,hne⟩ := (Finset.mem_filter.mp hx).2
  have hA := mem_copies w p (⟨copyFirstTree e,a⟩ : Row w) ha
  change copyOf (copyFirstTree e) ∈ _ at hA
  rw [(copy_eq_iff _ _).mpr (Or.inl rfl)] at hA
  have hB := mem_copies w p b hb
  refine ⟨copyOf b.1,hne,Finset.Subset.antisymm ?_ ?_⟩
  · intro i hi
    by_contra hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    have := Finset.two_lt_card_iff.mpr ⟨_,_,_,hi,hA,hB,hn.1,hn.2,Ne.symm hne⟩
    exact (Nat.not_lt_of_ge ((first_minimum_copy_budget w p hp).1 x)) this
  · exact Finset.insert_subset hA (Finset.singleton_subset_iff.mpr hB)

private theorem export_to {W : OverlapWickWitness p} {e v : Fin 8} {x : Quotient p.square}
    (h : copies w p x = {e,v}) {s : Slot w} (hs : s ∈ firstCopyClassExports w p W e x) :
    W.mate s ∈ firstCopyClassExports w p W v x := by
  obtain ⟨hv,he,hne⟩ := (Finset.mem_filter.mp hs).2
  have hm := (W.mate_square_class s).trans hv
  have hmem := mem_copies w p (slotSquare (ts w) (W.mate s)) hm
  rw [h] at hmem
  have hh : copyOf (W.mate s).1.1 = v := Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left hne)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hm,hh,?_⟩
  rw [W.mate_involutive,he]
  exact fun eq => hne (hh.trans eq.symm)

/-- The original mate involution balances the exported slots of the two copies. -/
theorem first_copy_class_exports_balance (W : OverlapWickWitness p) {e v : Fin 8} {x : Quotient p.square}
    (h : copies w p x = {e,v}) :
    (firstCopyClassExports w p W e x).card = (firstCopyClassExports w p W v x).card := by
  have bound {i j : Fin 8} (he : copies w p x = {i,j}) :
      (firstCopyClassExports w p W i x).card ≤ (firstCopyClassExports w p W j x).card := by
    apply Finset.card_le_card_of_injOn W.mate
    · exact fun _ hs => export_to w p he hs
    · exact W.mate_involutive.injective.injOn
  exact Nat.le_antisymm (bound h) (bound (h.trans (Finset.pair_comm _ _)))

/-- When only one row of a copy belongs to the class, all four of its
slots go outside, independently of which other copy contains their mates. -/
theorem first_single_row_four_exports (W : OverlapWickWitness p) (v : Fin 8) (b : Row w)
    {x : Quotient p.square} (hb : Quotient.mk p.square b = x) (hc : copyOf b.1 = v)
    (only : ∀ a : Row w, Quotient.mk p.square a = x → copyOf a.1 = v → a=b) :
    (firstCopyClassExports w p W v x).card = 4 := by
  have eqn : firstCopyClassExports w p W v x = Finset.univ.filter fun s : Slot w => slotSquare (ts w) s = b := by
    ext s
    simp only [firstCopyClassExports,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact fun h => only _ h.1 h.2.1
    · intro h
      have cls : valAt w p s = x := (congrArg _ h).trans hb
      have block : s.1.1 = b.1 := congrArg Sigma.fst h
      refine ⟨cls,block ▸ hc,?_⟩
      intro hh
      have eqb := only (slotSquare (ts w) (W.mate s)) ((W.mate_square_class _).trans cls) hh
      exact W.mate_block_ne _ ((congrArg Sigma.fst eqb).trans block.symm)
  rw [eqn,first_row_slot_card]

/-- Any other copy exporting a count different from four represents the
same class in both of its trees. -/
theorem first_partner_shared_of_exports_ne_four (W : OverlapWickWitness p) {e v : Fin 8}
    {x : Quotient p.square} (h : copies w p x = {e,v}) (hne : v ≠ e)
    (count : (firstCopyClassExports w p W e x).card ≠ 4) :
    x ∈ firstExternalSharedClasses p.square v := by
  have get (i : Fin 8) (hi : i ∈ copies w p x) : ∃ b : Row w, Quotient.mk p.square b=x ∧ copyOf b.1=i := by
    simpa only [copies,classCopies,Finset.mem_filter,Finset.mem_univ,true_and] using hi
  obtain ⟨b,hb,hv⟩ := get v (by simp [h])
  obtain ⟨a,ha,he⟩ := get e (by simp [h])
  have dup : ∃ c : Row w, Quotient.mk p.square c=x ∧ copyOf c.1=v ∧ c.1 ≠ b.1 := by
    by_contra! no
    apply count
    apply (first_copy_class_exports_balance w p W h).trans
    apply first_single_row_four_exports w p W v b hb hv
    intro c hc hv'
    have hcb := no c hc hv'
    rcases c with ⟨i,c⟩
    rcases b with ⟨j,b⟩
    change i = j at hcb
    subst j
    exact congrArg (Sigma.mk i) (p.square_injective i c b (Quotient.exact (hc.trans hb.symm)))
  obtain ⟨c,hc,cv,cb⟩ := dup
  have rep (z : Row w) (k : Pos) (hz : z.1=k) (hx : Quotient.mk p.square z=x) :
      ∃ r, Quotient.mk p.square (⟨k,r⟩ : Row w)=x := by
    rcases z with ⟨j,r⟩
    subst k
    exact ⟨r,hx⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_,?_,a,ha,he.trans_ne (Ne.symm hne)⟩
  · rcases (copy_eq_iff b.1 v).mp hv with h1 | h1
    · exact rep b _ h1 hb
    · rcases (copy_eq_iff c.1 v).mp cv with h2 | h2
      · exact rep c _ h2 hc
      · exact False.elim (cb (h2.trans h1.symm))
  · rcases (copy_eq_iff b.1 v).mp hv with h1 | h1
    · rcases (copy_eq_iff c.1 v).mp cv with h2 | h2
      · exact False.elim (cb (h2.trans h1.symm))
      · exact rep c _ h2 hc
    · exact rep b _ h1 hb


private theorem shared_of_three {a b c : Row w} {x : Quotient p.square}
    (ha : Quotient.mk p.square a=x) (hb : Quotient.mk p.square b=x) (hc : Quotient.mk p.square c=x)
    (same : copyOf b.1=copyOf a.1) (diff : b.1 ≠ a.1) (outside : copyOf c.1 ≠ copyOf a.1) :
    x ∈ firstExternalSharedClasses p.square (copyOf a.1) := by
  let e := copyOf a.1
  have rep (z : Row w) (k : Pos) (h : z.1=k) (hz : Quotient.mk p.square z=x) :
      ∃ r, Quotient.mk p.square (⟨k,r⟩ : Row w)=x := by
    rcases z with ⟨j,r⟩
    subst k
    exact ⟨r,hz⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_,?_,_,hc,outside⟩
  · rcases (copy_eq_iff a.1 e).mp rfl with h | h
    · exact rep a _ h ha
    · rcases (copy_eq_iff b.1 e).mp same with k | k
      · exact rep b _ k hb
      · exact False.elim (diff (k.trans h.symm))
  · rcases (copy_eq_iff a.1 e).mp rfl with h | h
    · rcases (copy_eq_iff b.1 e).mp same with k | k
      · exact False.elim (diff (k.trans h.symm))
      · exact rep b _ k hb
    · exact rep a _ h ha

private theorem third_copy_ne : ∀ a b c : Pos, b ≠ a → c ≠ b → c ≠ a → copyOf b=copyOf a → copyOf c ≠ copyOf a := by decide

/-- Every exceptional row class is shared inside one copy and also occurs
in a second copy. -/
theorem first_exceptional_has_external_shared (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {x : Quotient p.square} (hx : x ∈ exceptionalSquares p) : ∃ e, x ∈ firstExternalSharedClasses p.square e := by
  let F := appearanceBlocks p.square Sigma.fst x
  have hF : 2 < F.card := (Finset.mem_filter.mp hx).2
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp hF
  obtain ⟨a,rfl,ha⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨b,rfl,hb⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨c,rfl,hc⟩ := (Finset.mem_filter.mp hk).2
  by_cases same : copyOf b.1 = copyOf a.1
  · exact ⟨_,shared_of_three w p ha hb hc same (Ne.symm ij) (third_copy_ne a.1 b.1 c.1 (Ne.symm ij) (Ne.symm jk) (Ne.symm ik) same)⟩
  by_cases ac : copyOf c.1 = copyOf a.1
  · exact ⟨_,shared_of_three w p ha hc hb ac (Ne.symm ik) same⟩
  by_cases bc : copyOf c.1 = copyOf b.1
  · exact ⟨_,shared_of_three w p hb hc ha bc (Ne.symm jk) (Ne.symm same)⟩
  have three : 2 < (copies w p x).card := Finset.two_lt_card_iff.mpr
    ⟨_,_,_,mem_copies w p a ha,mem_copies w p b hb,mem_copies w p c hc,Ne.symm same,Ne.symm ac,Ne.symm bc⟩
  exact False.elim ((Nat.not_lt_of_ge ((first_minimum_copy_budget w p hp).1 x)) three)

private theorem root_name (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) {e : Fin 8} {x : Quotient p.square}
    (hx : x ∈ firstExternalSharedClasses p.square e) (j : Pos) (he : copyOf j=e) :
    Quotient.mk p.square (⟨j,encodedRootRow (ts w) j⟩ : Row w)=x := by
  obtain ⟨a,b⟩ := first_external_shared_roots w p hp e x hx
  rcases (copy_eq_iff j e).mp he with rfl|rfl
  · exact a
  · exact b

private theorem root_iff_name (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) {e : Fin 8} {x : Quotient p.square}
    (hx : x ∈ firstExternalSharedClasses p.square e) (a : Row w) (he : copyOf a.1=e) :
    Quotient.mk p.square a=x ↔ a.2=encodedRootRow (ts w) a.1 := by
  rcases a with ⟨j,s⟩
  have eqn := root_name w p hp hx j he
  constructor
  · exact fun h => p.square_injective j _ _ (Quotient.exact (h.trans eqn.symm))
  · intro h
    change s = encodedRootRow (ts w) j at h
    rw [h]
    exact eqn


private theorem exports_eq_roots (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) {e : Fin 8} {x : Quotient p.square}
    (hx : x ∈ firstExternalSharedClasses p.square e) (W : OverlapWickWitness p) :
    firstCopyClassExports w p W e x = firstExternalRootSlots w p W e := by
  ext s
  simp only [firstCopyClassExports,firstExternalRootSlots,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,equ,ext⟩
    exact ⟨equ,(root_iff_name w p hp hx (slotSquare (ts w) s) equ).mp h,ext⟩
  · rintro ⟨equ,h,ext⟩
    exact ⟨(root_iff_name w p hp hx (slotSquare (ts w) s) equ).mpr h,equ,ext⟩

/-- A copy sharing a row externally has a unique partner copy. Both
trees in each copy contain the class, at their roots. The partner
has the same number (two or six) of exported root slots. -/
theorem first_shared_root_partner (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (W : OverlapWickWitness p)
    {e : Fin 8} {x : Quotient p.square} (hx : x ∈ firstExternalSharedClasses p.square e) :
    ∃ v : Fin 8, v ≠ e ∧ copies w p x = {e,v} ∧ x ∈ firstExternalSharedClasses p.square v ∧
      (firstExternalRootSlots w p W e).card = (firstExternalRootSlots w p W v).card := by
  obtain ⟨v,ne,hv⟩ := first_external_shared_partner w p hp hx
  have count := first_external_root_slots_card_two_or_six w p hp e ⟨_,hx⟩ W
  have notfour : (firstCopyClassExports w p W e x).card ≠ 4 := by
    rw [exports_eq_roots w p hp hx W]
    omega
  have hxv := first_partner_shared_of_exports_ne_four w p W hv ne notfour
  exact ⟨v,ne,hv,hxv,by rw [←exports_eq_roots w p hp hx W,←exports_eq_roots w p hp hxv W,
    first_copy_class_exports_balance w p W hv]⟩

/-- Every occurrence of an externally shared row class is an original root. -/
theorem first_external_class_all_roots (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e : Fin 8) (x : Quotient p.square) (hx : x ∈ firstExternalSharedClasses p.square e)
    (a : Row w) (ha : Quotient.mk p.square a=x) : a.2 = encodedRootRow (ts w) a.1 := by
  obtain ⟨W⟩ := (Finset.mem_filter.mp hp).2.2.2.2
  obtain ⟨v,_,h,hv,_⟩ := first_shared_root_partner w p hp W hx
  have mem := mem_copies w p a ha
  rw [h,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with he|he
  · exact (root_iff_name w p hp hx a he).mp ha
  · exact (root_iff_name w p hp hv a he).mp ha

/-- A square class occurring in at least three trees consists entirely
of original roots. Every nonroot row therefore has its Wick partner
in a single tree. -/
theorem first_exceptional_square_occurrences_are_roots (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    exceptionalSquareOccurrences p ⊆ rootRowSupport (ts w) Finset.univ := by
  intro a ha
  obtain ⟨e,hx⟩ := first_exceptional_has_external_shared w p hp (Finset.mem_filter.mp ha).2
  exact (mem_rootRowSupport_iff _ _ _).mpr ⟨Finset.mem_univ _,first_external_class_all_roots w p hp e _ hx a rfl⟩

/-- A shared root class has exactly four tree occurrences, two in each
of its two partner copies. -/
theorem first_exceptional_square_four_blocks (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {x : Quotient p.square} (hx : x ∈ exceptionalSquares p) :
    (appearanceBlocks p.square Sigma.fst x).card = 4 := by
  obtain ⟨e,he⟩ := first_exceptional_has_external_shared w p hp hx
  obtain ⟨W⟩ := (Finset.mem_filter.mp hp).2.2.2.2
  obtain ⟨v,ne,h,hv,_⟩ := first_shared_root_partner w p hp W he
  have eqn : appearanceBlocks p.square Sigma.fst x =
      Finset.univ.filter fun i : Pos => copyOf i = e ∨ copyOf i = v := by
    ext i
    simp only [appearanceBlocks,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,rfl,ha⟩
      have hi := mem_copies w p a ha
      simpa only [h,Finset.mem_insert,Finset.mem_singleton] using hi
    · intro hi
      refine ⟨⟨i,encodedRootRow (ts w) i⟩,rfl,?_⟩
      rcases hi with h|h
      · exact root_name w p hp he i h
      · exact root_name w p hp hv i h
  rw [eqn]
  exact (show ∀ e v : Fin 8, v ≠ e → (Finset.univ.filter fun i : Pos => copyOf (q:=4) i=e ∨ copyOf (q:=4) i=v).card=4 by decide) e v ne

end EllipsoidFitting.Roadmap.ShortCollision
