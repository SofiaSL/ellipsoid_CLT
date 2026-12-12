import roadmap.critical_first_pair_gluing

/-! # The literal six-copy trace left after peeling a reciprocal ear

Delete both copies in their original cyclic order and restrict the row
and column relations. The resulting twelve-tree word closes under the
trace boundary and its pattern has dimension deficit three. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private inside pair_has_exit cross_separation from roadmap.critical_first_pair_gluing
open private copy_classes_in_partner from roadmap.critical_first_copy_peeling
open private count_pair_meet copy_two_slots_per_class copy_eq_iff copy_trees_ne from roadmap.critical_first_copy_columns
open private copySlots copySlots_card from roadmap.critical_first_regular_ears

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Remaining := Fin (2*3*(0+2))

/-- Original position of a tree of the six-copy word, skipping the two
deleted copies in increasing order. -/
def firstRemainingPosition (e v : Fin 8) (j : Remaining) : Pos :=
  let i := j.val/2
  let a := if i < min e.val v.val then i else i+1
  let b := if a < max e.val v.val then a else a+1
  ⟨2*b+j.val%2,by
    have hj : j.val < 12 := j.isLt
    dsimp only [b,a,i]; split <;> split <;> omega⟩

private theorem remaining_bounds : ∀ (e v : Fin 8), v ≠ e →
    Function.Injective (firstRemainingPosition e v) ∧
    (∀ k : Pos, (∃ j, firstRemainingPosition e v j = k) ↔ ¬inside e v k) ∧
    (∀ j : Remaining, let k := firstRemainingPosition e v j
      let l := firstRemainingPosition e v (nextIndex j)
      nextIndex k = l ∨ (inside e v (nextIndex k) ∧ ∃ s, inside e v s ∧ nextIndex s = l)) := by
  unfold inside Function.Injective
  decide

variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun k => (w k).val
private abbrev T := Shapes (ts w)
private abbrev Pat := TraceOverlapPattern (T w)

private abbrev liftOcc {a : Pos → ℕ} (e v : Fin 8)
    (x : Σ j : Remaining, Fin (a (firstRemainingPosition e v j))) : (Σ k, Fin (a k)) :=
  ⟨firstRemainingPosition e v x.1,x.2⟩

/-- The original pattern restricted to the surviving twelve positions.
All newly adjacent trace endpoints use the same crossing column class. -/
def firstSixCopyPattern (p : Pat w) (e v : Fin 8) (h : FirstSeparatedEar w p e v) :
    TraceOverlapPattern (Shapes (ts w ∘ firstRemainingPosition e v)) where
  square := Setoid.comap (liftOcc (a:=fun i => (T w i).squares) e v) p.square
  circle := Setoid.comap (liftOcc (a:=fun i => (T w i).circles) e v) p.circle
  square_injective _ _ _ hh := p.square_injective _ _ _ hh
  circle_injective _ _ _ hh := p.circle_injective _ _ _ hh
  trace_boundary j := by
    let i := firstRemainingPosition e v j
    let k := firstRemainingPosition e v (nextIndex j)
    change p.circle.r ⟨i,(T w i).right⟩ ⟨k,(T w k).left⟩
    obtain ⟨_,outside,seams⟩ := remaining_bounds e v h.2.2.1
    have left_eq {a b : Pos} (eq : a=b) :
        (⟨a,(T w a).left⟩ : CircleOccurrence (T w)) = ⟨b,(T w b).left⟩ := congrArg (fun t : Pos => (⟨t,(T w t).left⟩ : CircleOccurrence (T w))) eq
    rcases seams j with he | ⟨ha,s,hs,he⟩
    · have hh := p.trace_boundary i
      change nextIndex i = k at he
      exact left_eq he ▸ hh
    · have houti := (outside i).mp ⟨j,rfl⟩
      have houtk := (outside k).mp ⟨nextIndex j,rfl⟩
      obtain ⟨g,hg,hg'⟩ := pair_has_exit e v
      obtain ⟨_,pin⟩ := cross_separation w h g hg hg'
      have h1 := (pin _ _ ha houti).mp (p.circle.symm (p.trace_boundary i))
      have h2 := (pin _ _ hs ((he.symm : k = nextIndex s) ▸ houtk)).mp (p.trace_boundary s)
      exact p.circle.trans (p.circle.symm h1.2) (left_eq he ▸ h2.2)

private noncomputable def hits {α : Type} (r : Setoid α) [Fintype (Quotient r)]
    (block : α → Pos) (J : Pos → Prop) :=
  Finset.univ.filter fun x => ∃ a, Quotient.mk r a = x ∧ J (block a)

private theorem mem_hits {α : Type} {r : Setoid α} [Fintype (Quotient r)] {block : α → Pos} {J : Pos → Prop}
    {x : Quotient r} : x ∈ hits r block J ↔ ∃ a, Quotient.mk r a = x ∧ J (block a) := by
  simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem remainder_classes {a : Pos → ℕ} (r : Setoid (Σ i, Fin (a i))) [Fintype (Quotient r)]
    (e v : Fin 8) (hv : v ≠ e) :
    Nat.card (Quotient (Setoid.comap (liftOcc (a:=a) e v) r)) =
      (hits r Sigma.fst (fun k => ¬inside e v k)).card := by
  let U := hits r Sigma.fst (fun k => ¬inside e v k)
  let E := Setoid.comapQuotientEquiv (liftOcc (a:=a) e v) r
  have hr : Set.range ((@Quotient.mk'' _ r) ∘ liftOcc (a:=a) e v) = (U : Set (Quotient r)) := by
    ext x
    constructor
    · rintro ⟨⟨i,s⟩,rfl⟩
      exact mem_hits.mpr ⟨_,rfl,((remaining_bounds e v hv).2.1 _).mp ⟨i,rfl⟩⟩
    · intro h
      obtain ⟨⟨k,s⟩,hx,hk⟩ := mem_hits.mp h
      obtain ⟨j,rfl⟩ := ((remaining_bounds e v hv).2.1 k).mpr hk
      exact ⟨⟨j,s⟩,hx⟩
  exact (Nat.card_congr (E.trans (Set.equivOfEq hr))).trans (Nat.card_eq_finsetCard U)

private theorem class_cover {α : Type} (r : Setoid α) [Fintype (Quotient r)] (block : α → Pos)
    (e v : Fin 8) (both : ∀ x, v ∈ classCopies r (fun a => copyOf (block a)) x →
      e ∈ classCopies r (fun a => copyOf (block a)) x) :
    hits r block (fun k => copyOf k = e) ∪ hits r block (fun k => ¬inside e v k) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨a,ha⟩ := Quotient.exists_rep x
  rw [Finset.mem_union]
  by_cases hi : inside e v (block a)
  · left
    rcases hi with he|hv
    · exact mem_hits.mpr ⟨a,ha,he⟩
    · exact mem_hits.mpr ((Finset.mem_filter.mp (both x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,hv⟩))).2)
  · right; exact mem_hits.mpr ⟨a,ha,hi⟩

private theorem cost_split (e v : Fin 8) (hv : v ≠ e) :
    (∑ i, (ts w i).cost) = (∑ j, (ts w (firstRemainingPosition e v j)).cost) +
      firstCopyCost (ts w) e + firstCopyCost (ts w) v := by
  let g (i : Pos) := (ts w i).cost
  let J := fun i : Pos => ¬inside e v i
  have he : (Finset.univ.image (firstRemainingPosition e v)) = Finset.univ.filter J := by
    ext k
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
    exact (remaining_bounds e v hv).2.1 k
  have hh : ∑ j, g (firstRemainingPosition e v j) = ∑ i, if J i then g i else 0 := by
    rw [←Finset.sum_filter,←he,Finset.sum_image (remaining_bounds e v hv).1.injOn]
  change (∑ i, g i) = (∑ j, g (firstRemainingPosition e v j)) + _ + _
  rw [hh]
  unfold firstCopyCost
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [J,inside,g]
  by_cases he : copyOf k = e <;> by_cases h' : copyOf k = v <;> simp_all

private theorem copy_class_counts {p : Pat w} {e v : Fin 8} (h : FirstSeparatedEar w p e v) :
    (hits p.square Sigma.fst (fun k => copyOf k = e)).card = firstCopyCost (ts w) e ∧
    (hits p.circle Sigma.fst (fun k => copyOf k = e)).card = 2*firstCopyCost (ts w) e := by
  obtain ⟨hp,_,hv,W,send,_⟩ := h
  have hex (a : FourierSlotOccurrence (T w)) (ha : copyOf a.1.1 = e) : copyOf (W.mate a).1.1 ≠ e :=
    fun hb => hv ((send a ha).symm.trans hb)
  have hs := (first_minimum_external_copy_columns w p hp W e hex).1
  have hr := count_pair_meet p.square p.square_injective e
  change meetSquares p {e} + (firstCopyRowPairs p e).card = _ at hr
  rw [hs,Finset.card_empty,add_zero] at hr
  have row := hr.trans (congrArg₂ (·+·) (Cactus.encode_squares _) (Cactus.encode_squares _))
  have blocks : Finset.univ.filter (fun k : Pos => copyOf k = e) = {copyFirstTree e,copySecondTree e} := by
    ext k
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using copy_eq_iff k e
  have cost : firstCopyCost (ts w) e = (ts w (copyFirstTree e)).cost + (ts w (copySecondTree e)).cost := by
    rw [firstCopyCost,←Finset.sum_filter,blocks,Finset.sum_pair (copy_trees_ne e)]
  have col := copy_two_slots_per_class w p hp W e hex
  rw [copySlots_card] at col
  change 4*firstCopyCost (ts w) e = 2*(firstCopyColumns w p e).card at col
  have hh : (firstCopyColumns w p e).card = 2*firstCopyCost (ts w) e := by omega
  constructor
  · simpa only [meetSquares, hits, Finset.mem_singleton] using row.trans cost.symm
  · simpa only [firstCopyColumns, hits, Finset.mem_singleton] using hh

/-- Removing a separated reciprocal pair of single-copy cost c removes
cost 2c, c row classes and 2c−1 column classes. -/
theorem first_six_copy_class_counts {p : Pat w} {e v : Fin 8} (h : FirstSeparatedEar w p e v) :
    let rem := firstSixCopyPattern w p e v h
    let c := firstCopyCost (ts w) e
    (∑ i, (ts w i).cost) = (∑ j, (ts w (firstRemainingPosition e v j)).cost) + 2*c ∧
    Nat.card (Quotient p.square) = Nat.card (Quotient rem.square) + c ∧
    Nat.card (Quotient p.circle) + 1 = Nat.card (Quotient rem.circle) + 2*c := by
  classical
  have hv := h.2.2.1
  obtain ⟨W,send,back,_⟩ := h.2.2.2
  have hcounts := copy_class_counts w h
  have hcost := le_antisymm (first_copy_destination_cost w p W e v send).1 (first_copy_destination_cost w p W v e back).1
  change firstCopyCost (ts w) e = firstCopyCost (ts w) v at hcost
  refine ⟨?_,?_,?_⟩
  · rw [cost_split w e v hv,←hcost]; omega
  all_goals
    obtain ⟨k,hk,hk'⟩ := pair_has_exit e v
    obtain ⟨hs,hc⟩ := cross_separation w h k hk hk'
    obtain ⟨brows,bcols⟩ := copy_classes_in_partner w p W v e back
  · let A := hits p.square Sigma.fst (fun t => copyOf t = e)
    let B := hits p.square Sigma.fst (fun t => ¬ inside e v t)
    have union : A ∪ B = Finset.univ := class_cover p.square Sigma.fst e v brows
    have bound : A ∩ B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨a,ha,he⟩ := mem_hits.mp (Finset.mem_inter.mp hy).1
      obtain ⟨b,hb,ho⟩ := mem_hits.mp (Finset.mem_inter.mp hy).2
      exact hs a b (.inl he) ho (Quotient.exact (ha.trans hb.symm))
    have total := Finset.card_union_add_card_inter A B
    rw [union,bound,Finset.card_univ,Finset.card_empty,add_zero,←Nat.card_eq_fintype_card] at total
    have rem : Nat.card (Quotient (firstSixCopyPattern w p e v h).square) = B.card :=
      remainder_classes p.square e v hv
    rw [rem,total]; exact Nat.add_comm _ _ |>.trans (congrArg (_+·) hcounts.1)
  · let A := hits p.circle Sigma.fst (fun t => copyOf t = e)
    let B := hits p.circle Sigma.fst (fun t => ¬ inside e v t)
    let a : CircleOccurrence (T w) := ⟨k,(T w k).right⟩
    let b : CircleOccurrence (T w) := ⟨nextIndex k,(T w (nextIndex k)).left⟩
    let y := Quotient.mk p.circle a
    have seam : Quotient.mk p.circle b = y := (Quotient.sound (p.trace_boundary k)).symm
    have union : A ∪ B = Finset.univ := class_cover p.circle Sigma.fst e v bcols
    have bound : A ∩ B = {y} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · apply Finset.mem_inter.mpr
        refine ⟨?_,mem_hits.mpr ⟨b,seam,hk'⟩⟩
        rcases hk with he|hve
        · exact mem_hits.mpr ⟨a,rfl,he⟩
        · have hvy : v ∈ classCopies p.circle (fun u => copyOf u.1) y := by
            simpa only [classCopies,Finset.mem_filter,Finset.mem_univ,true_and] using
              (show ∃ z : CircleOccurrence (T w), Quotient.mk p.circle z = y ∧ copyOf z.1 = v from ⟨a,rfl,hve⟩)
          have hey := bcols y hvy
          simpa only [A,hits,classCopies,Finset.mem_filter,Finset.mem_univ,true_and] using hey
      · intro z hz
        obtain ⟨a',ha,he⟩ := mem_hits.mp (Finset.mem_inter.mp hz).1
        obtain ⟨b',hb,ho⟩ := mem_hits.mp (Finset.mem_inter.mp hz).2
        exact ha.symm.trans (Quotient.sound (((hc a' b' (.inl he) ho).mp (Quotient.exact (ha.trans hb.symm))).1))
    have total := Finset.card_union_add_card_inter A B
    rw [union,bound,Finset.card_univ,Finset.card_singleton,←Nat.card_eq_fintype_card] at total
    have rem : Nat.card (Quotient (firstSixCopyPattern w p e v h).circle) = B.card :=
      remainder_classes p.circle e v hv
    rw [rem,total]; exact Nat.add_comm _ _ |>.trans (congrArg (_+·) hcounts.2)

/-- A separated ear of a minimum eight-copy pattern leaves a six-copy
trace with dimension deficit exactly three. -/
theorem first_six_copy_deficit {p : Pat w} {e v : Fin 8} (h : FirstSeparatedEar w p e v) :
    dimensionDeficit (ts w ∘ firstRemainingPosition e v) (firstSixCopyPattern w p e v h) = 3 := by
  obtain ⟨cost,row,col⟩ := first_six_copy_class_counts w h
  have hd : dimensionDeficit (ts w) p = 4 := (Finset.mem_filter.mp h.1).2.1
  unfold dimensionDeficit at hd ⊢
  change 2 * ((∑ j : Remaining, (ts w (firstRemainingPosition e v j)).cost : ℕ) : ℤ) - _ + 1 = 3
  rw [cost,row] at hd
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hd
  omega

private abbrev SixSlots (e v : Fin 8) := FourierSlotOccurrence (Shapes (ts w ∘ firstRemainingPosition e v))
private abbrev AllSlots := FourierSlotOccurrence (T w)

private def liftSlot (e v : Fin 8) (a : SixSlots w e v) : AllSlots w :=
  ⟨⟨firstRemainingPosition e v a.1.1,a.1.2⟩,a.2⟩

private theorem liftSlot_injective (e v : Fin 8) (hv : v ≠ e) : Function.Injective (liftSlot w e v) := by
  rintro ⟨⟨i,sc⟩,x⟩ ⟨⟨j,sc'⟩,y⟩ eq
  have ij := (remaining_bounds e v hv).1 (congrArg (fun a : AllSlots w => a.1.1) eq)
  cases ij
  have hsc : sc = sc' :=
    Prod.ext (Fin.ext (congrArg (fun a : AllSlots w => a.1.2.1.val) eq))
      (Fin.ext (congrArg (fun a : AllSlots w => a.1.2.2.val) eq))
  cases hsc
  have hxy : x=y := Fin.ext (congrArg (fun a : AllSlots w => a.2.val) eq)
  cases hxy
  rfl

/-- Restriction of the given Wick matching to the remaining Fourier slots.
The lifted mate of every surviving slot is its original mate. -/
theorem first_six_copy_wick_restriction {p : Pat w} {e v : Fin 8} (h : FirstSeparatedEar w p e v)
    (W : OverlapWickWitness p)
    (send : ∀ a : AllSlots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : AllSlots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) :
    ∃ V : OverlapWickWitness (firstSixCopyPattern w p e v h), ∀ a,
      liftSlot w e v (V.mate a) = W.mate (liftSlot w e v a) := by
  let L := liftSlot w e v
  let q := firstSixCopyPattern w p e v h
  have hv := h.2.2.1
  have exists_lift (a : AllSlots w) (ho : ¬inside e v a.1.1) : ∃ b, L b = a := by
    rcases a with ⟨⟨k,sc⟩,n⟩
    obtain ⟨j,rfl⟩ := ((remaining_bounds e v hv).2.1 k).mpr ho
    exact ⟨⟨⟨j,sc⟩,n⟩,rfl⟩
  have closed (a : SixSlots w e v) : ∃ b, L b = W.mate (L a) := by
    apply exists_lift
    have ho := ((remaining_bounds e v hv).2.1 _).mp ⟨a.1.1,rfl⟩
    intro hi
    rcases hi with he | hve
    · have eq := send _ he
      rw [W.mate_involutive] at eq
      exact ho (Or.inr eq)
    · have eq := back _ hve
      rw [W.mate_involutive] at eq
      exact ho (Or.inl eq)
  let m (a : SixSlots w e v) := (closed a).choose
  have hm (a) : L (m a) = W.mate (L a) := (closed a).choose_spec
  have inv (a) : m (m a) = a := by
    apply liftSlot_injective w e v hv
    change L (m (m a)) = L a
    rw [hm,hm,W.mate_involutive]
  let M : Equiv.Perm (SixSlots w e v) := ⟨m,m,inv,inv⟩
  let P : Wick.Pairing (fun a : SixSlots w e v => a.1) := ⟨M,inv,by
    intro a eq
    have eq' : (W.mate (L a)).1.1 = (L a).1.1 := by
      rw [←hm]
      exact congrArg (fun b => firstRemainingPosition e v b.1) eq
    exact W.mate_block_ne _ eq'⟩
  have pres : Wick.PreservesPartition (fun a : SixSlots w e v => overlapCoordinateOf q a.1) P := by
    intro a
    apply Prod.ext
    · apply Quotient.sound
      change p.square.r (slotSquare (ts w) (L (m a))) (slotSquare (ts w) (L a))
      rw [hm]
      exact Quotient.exact (W.mate_square_class _)
    · apply Quotient.sound
      change p.circle.r (slotCircle (ts w) (L (m a))) (slotCircle (ts w) (L a))
      rw [hm]
      exact Quotient.exact (W.mate_circle_class _)
  let V := (overlapWickGlobalPairingEquiv q).symm ⟨P,pres⟩
  refine ⟨V,fun a => ?_⟩
  have V_inv := (overlapWickGlobalPairingEquiv q).apply_symm_apply ⟨P,pres⟩
  have eq := congrArg (fun Q : {P' : Wick.Pairing (fun a : SixSlots w e v => a.1) //
      Wick.PreservesPartition (fun a => overlapCoordinateOf q a.1) P'} => Q.val.val a) V_inv
  change ((overlapWickGlobalPairingEquiv q V).val).val a = m a at eq
  rw [overlapWickGlobalPairingEquiv_mate] at eq
  exact (congrArg L eq).trans (hm a)

/-- The surviving deficit-three trace carries an actual Wick witness. -/
theorem first_six_copy_wick {p : Pat w} {e v : Fin 8} (h : FirstSeparatedEar w p e v) :
    Nonempty (OverlapWickWitness (firstSixCopyPattern w p e v h)) := by
  obtain ⟨W,send,back,_⟩ := h.2.2.2
  obtain ⟨V,_⟩ := first_six_copy_wick_restriction w h W send back
  exact ⟨V⟩

private theorem preserves_copy : ∀ e v : Fin 8, ∀ i : Fin 6, ∃ k : Fin 8,
    firstRemainingPosition e v (finProdFinEquiv (i,(0:Fin 2))) = finProdFinEquiv (k,(0:Fin 2)) ∧
    firstRemainingPosition e v (finProdFinEquiv (i,(1:Fin 2))) = finProdFinEquiv (k,(1:Fin 2)) := by decide

/-- The six surviving copies retain their original coordinate collision sector. -/
theorem first_six_copy_sector {p : Pat w} {e v : Fin 8} (h : FirstSeparatedEar w p e v) :
    recoveredPatternSector (ts w ∘ firstRemainingPosition e v) (fun _ => false) (alternatingFlip 3)
      (firstSixCopyPattern w p e v h) := by
  have old := (recoveredPatternSector_iff_trace _ _ _ _).mp (Finset.mem_filter.mp h.1).2.2.2.1
  apply (recoveredPatternSector_iff_trace _ _ _ _).mpr
  intro i
  simp only [Bool.false_eq_true,ite_false]
  let I (a : Fin 2) := firstRemainingPosition e v (finProdFinEquiv (i,a))
  change PairNonfresh p (I 0) (I 1) ∧ ¬PairBacktracks p (I 0) (I 1)
  obtain ⟨k,h₀,h₁⟩ := preserves_copy e v i
  change I 0 = _ at h₀
  change I 1 = _ at h₁
  rw [h₀,h₁]
  simpa only [Bool.false_eq_true,ite_false] using old k

/-- Peeling a separated reciprocal ear maps the original eight-copy minimum
stratum into the literal six-copy minimum stratum. Its surviving copies have
six middle blocks, an uncentered collision at each copy and a legal witness. -/
theorem first_six_copy_minimum {p : Pat w} {e v : Fin 8} (h : FirstSeparatedEar w p e v) :
    firstSixCopyPattern w p e v h ∈ minimumNativePatterns (q:=3) (n:=0) (ts w ∘ firstRemainingPosition e v) := by
  let q := firstSixCopyPattern w p e v h
  let u : Remaining → f.support := w ∘ firstRemainingPosition e v
  obtain ⟨V⟩ := first_six_copy_wick w h
  have hd := first_six_copy_deficit w h
  have hs := first_six_copy_sector w h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,?_,hs,⟨V⟩⟩
  let X : SupportedOriginalWickInput f (2*3*(0+2)) := ⟨u,q,V⟩
  let d := Nat.card (Quotient q.circle)+1
  let m := Nat.card (Quotient q.square)
  have pos : 0 < actualWickLabelFactor X.trees d m X.pattern := by
    unfold actualWickLabelFactor
    have hm : 0 < m.descFactorial (Nat.card (Quotient X.pattern.square)) := Nat.descFactorial_pos.mpr le_rfl
    have hc : 0 < d.descFactorial (Nat.card (Quotient X.pattern.circle)) := Nat.descFactorial_pos.mpr (Nat.le_succ _)
    have hd' : 0 < (d:ℝ) := by dsimp only [d]; positivity
    positivity
  have live : signedCollisionTerm d m (fun _ : Fin (2*3) => false) X ≠ 0 := by
    unfold signedCollisionTerm
    rw [ite_eq_left ⟨hs, by simp [uniformBlockMarks]⟩]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Finsupp.mem_support_iff.mp (u i).property) pos.ne'
  exact (minimum_survivor_geometry (q:=3) (n:=0) (Nat.succ_pos _) _ X live hd).2.1

private theorem preserves_copy_eq : ∀ e v : Fin 8, ∀ i j : Remaining, copyOf i = copyOf j →
    copyOf (firstRemainingPosition e v i) = copyOf (firstRemainingPosition e v j) := by decide

/-- Every surviving copy remains row-disjoint. -/
theorem first_six_copy_rows {p : Pat w} {e v : Fin 8} (h : FirstSeparatedEar w p e v) :
    ∀ a b, (firstSixCopyPattern w p e v h).square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1 := by
  intro a b hr hc
  exact (remaining_bounds e v h.2.2.1).1 (h.2.1 _ _ hr (preserves_copy_eq e v _ _ hc))

end EllipsoidFitting.Roadmap.ShortCollision
