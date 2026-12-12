import roadmap.critical_first_pair_gluing

/-! # Exterior columns of four reciprocal pairs

The trace seam walk visits all four pairs. Its intersections already cost
three column identifications. At minimum the exact circle-incidence budget
permits only those three, even if a given exterior column visits several pairs. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape

private theorem connected_union_card {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (B : ι → Finset α) (l : List ι) (hc : l.IsChain (fun i j => (B i ∩ B j).Nonempty)) :
    (l.toFinset.biUnion B).card + l.toFinset.card ≤ (∑ j ∈ l.toFinset, (B j).card) + 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases l with
    | nil => simp
    | cons j l =>
      let s := (j :: l).toFinset
      have h := ih hc.tail
      change (s.biUnion B).card + s.card ≤ (∑ j ∈ s, (B j).card) + 1 at h
      rw [List.toFinset_cons]
      change ((insert i s).biUnion B).card + (insert i s).card ≤ (∑ j ∈ insert i s, (B j).card) + 1
      by_cases hi : i ∈ s
      · simpa only [Finset.insert_eq_of_mem hi] using h
      · obtain ⟨x,hx⟩ := (List.isChain_cons_cons.mp hc).1
        have hpos : 0 < (B i ∩ s.biUnion B).card := Finset.card_pos.mpr
          ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
            Finset.mem_biUnion.mpr ⟨j, by simp [s], (Finset.mem_inter.mp hx).2⟩⟩⟩
        have hn := Finset.card_union_add_card_inter (B i) (s.biUnion B)
        rw [Finset.biUnion_insert,Finset.card_insert_of_notMem hi,Finset.sum_insert hi]
        omega

private abbrev Pos := Fin (2*4*(0+2))
private abbrev C {k} (τ : Fin k → BipartiteShape) := CircleOccurrence τ

/-- Column classes represented among the trees assigned to one pair. -/
noncomputable def firstPairColumnClasses {k : ℕ} {τ : Fin k → BipartiteShape}
    (r : Setoid (C τ)) [Fintype (Quotient r)] (group : Fin k → Fin 4) (j : Fin 4) :=
  Finset.univ.filter (fun x : Quotient r => ∃ a : C τ, Quotient.mk r a = x ∧ group a.1 = j)

private theorem trace_union_card {k : ℕ} {τ : Fin k → BipartiteShape}
    (r : Setoid (C τ)) [Fintype (Quotient r)] (group : Fin k → Fin 4) (onto : Function.Surjective group)
    (seam : ∀ i, r.r ⟨i,(τ i).right⟩ ⟨nextIndex i,(τ (nextIndex i)).left⟩) :
    Fintype.card (Quotient r) + 3 ≤ ∑ j, (firstPairColumnClasses r group j).card := by
  let B := firstPairColumnClasses r group
  have hc : (List.ofFn group).IsChain (fun i j => (B i ∩ B j).Nonempty) := by
    apply List.isChain_ofFn.mpr
    intro n hn
    let i : Fin k := ⟨n,by omega⟩
    let j : Fin k := ⟨n+1,hn⟩
    have he : nextIndex i = j := Fin.ext (Nat.mod_eq_of_lt hn)
    have hh := seam i
    rw [show (⟨nextIndex i,(τ (nextIndex i)).left⟩ : C τ) =
      ⟨j,(τ j).left⟩ from congrArg (fun t => (⟨t,(τ t).left⟩ : C τ)) he] at hh
    exact ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,⟨_,rfl,rfl⟩⟩,
      Finset.mem_filter.mpr ⟨by simp,⟨_,(Quotient.sound hh).symm,rfl⟩⟩⟩⟩
  have h := connected_union_card B _ hc
  have hfull : (List.ofFn group).toFinset = Finset.univ := by
    ext j
    simpa only [List.mem_toFinset,List.mem_ofFn,Finset.mem_univ,iff_true] using onto j
  rw [hfull] at h
  have hall : Finset.univ.biUnion B = Finset.univ := by
    ext x
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    exact iff_of_true (Finset.mem_biUnion.mpr ⟨_,by simp,Finset.mem_filter.mpr ⟨by simp,⟨a,rfl,rfl⟩⟩⟩) (by simp)
  rw [hall,Finset.card_univ,Finset.card_univ,Fintype.card_fin] at h
  change Fintype.card (Quotient r)+3 ≤ ∑ j, (B j).card
  omega

private noncomputable def refineMap {α : Type*} {r s : Setoid α} (h : r ≤ s) : Quotient r → Quotient s :=
  Quotient.map id (fun _ _ hxy => h hxy)

private theorem refineMap_onto {α : Type*} {r s : Setoid α} (h : r ≤ s) : Function.Surjective (refineMap h) := by
  intro x
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  exact ⟨Quotient.mk r a,rfl⟩

private theorem local_count_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    {r s : Setoid (C τ)} [Fintype (Quotient r)] [Fintype (Quotient s)] (h : r ≤ s)
    (group : Fin k → Fin 4) (agree : ∀ a b : C τ, group a.1 = group b.1 → s.r a b → r.r a b) (j : Fin 4) :
    (firstPairColumnClasses r group j).card = (firstPairColumnClasses s group j).card := by
  apply Finset.card_nbij (refineMap h)
  · intro x hx
    obtain ⟨a,rfl,ha⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨by simp,⟨a,rfl,ha⟩⟩
  · intro x hx y hy hh
    obtain ⟨a,rfl,ha⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨b,rfl,hb⟩ := (Finset.mem_filter.mp hy).2
    exact Quotient.sound (agree a b (ha.trans hb.symm) (Quotient.exact hh))
  · intro x hx
    obtain ⟨a,rfl,ha⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨Quotient.mk r a,Finset.mem_filter.mpr ⟨by simp,⟨a,rfl,ha⟩⟩,rfl⟩

/-- Any trace-compatible refinement preserving the four local restrictions
coincides with the given column relation when the exterior deficit is three. -/
theorem first_four_pair_refinement_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (r : Setoid (C τ)) (group : Fin k → Fin 4) (onto : Function.Surjective group)
    (h : r ≤ p.circle) (agree : ∀ a b : C τ, group a.1 = group b.1 → p.circle.r a b → r.r a b)
    (seam : ∀ i, r.r ⟨i,(τ i).right⟩ ⟨nextIndex i,(τ (nextIndex i)).left⟩)
    (budget : (∑ j, (firstPairColumnClasses p.circle group j).card) ≤ Fintype.card (Quotient p.circle) + 3) :
    r = p.circle := by
  let : Fintype (Quotient r) := Fintype.ofFinite _
  have hb := trace_union_card r group onto seam
  simp_rw [local_count_eq h group agree] at hb
  have hs := refineMap_onto h
  have hc := Fintype.card_le_of_surjective _ hs
  have hi := ((Fintype.bijective_iff_surjective_and_card (refineMap h)).mpr
    ⟨hs,by omega⟩).1
  exact le_antisymm h (fun _ _ hh => Quotient.exact (hi (Quotient.sound hh)))

/-- Number the four pairs and distinguish the two copies of each pair. -/
abbrev FirstFourPairLayout := (Fin 4 × Bool) ≃ Fin 8

def firstFourPairGroup (layout : FirstFourPairLayout) (i : Pos) := (layout.symm (copyOf i)).1

def firstOtherPairedCopy (layout : FirstFourPairLayout) (e : Fin 8) :=
  layout ((layout.symm e).1, !(layout.symm e).2)

private theorem group_onto (layout : FirstFourPairLayout) : Function.Surjective (firstFourPairGroup layout) := by
  intro j
  exact ⟨copyFirstTree (layout (j,false)),by simp [firstFourPairGroup,copyFirstTree,copyOf]⟩

private abbrev T {f : DerivationTree →₀ ℝ} (w : Pos → f.support) := Shapes (fun i => (w i).val)
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support) (p : TraceOverlapPattern (T w))

/-- All Wick slots go to the opposite member of the specified pair. -/
def FirstFourPairMatched (layout : FirstFourPairLayout) (W : OverlapWickWitness p) : Prop :=
  ∀ a : FourierSlotOccurrence (T w),
    copyOf (W.mate a).1.1 = firstOtherPairedCopy layout (copyOf a.1.1)

private theorem column_copy_mem (layout : FirstFourPairLayout) (W : OverlapWickWitness p)
    (paired : FirstFourPairMatched w p layout W) (x : Quotient p.circle) (e : Fin 8) :
    e ∈ classCopies p.circle (fun a => copyOf a.1) x ↔
      x ∈ firstPairColumnClasses p.circle (firstFourPairGroup layout) (layout.symm e).1 := by
  simp only [classCopies,firstPairColumnClasses,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,hc⟩
    exact ⟨a,ha,congrArg (fun i => (layout.symm i).1) hc⟩
  · rintro ⟨a,ha,hg⟩
    by_cases same : copyOf a.1 = e
    · exact ⟨a,ha,same⟩
    have other : firstOtherPairedCopy layout (copyOf a.1) = e := by
      apply layout.symm.injective
      simp only [firstOtherPairedCopy,Equiv.symm_apply_apply]
      apply Prod.ext
      · exact hg
      change (!(layout.symm (copyOf a.1)).2) = (layout.symm e).2
      have different : (layout.symm (copyOf a.1)).2 ≠ (layout.symm e).2 :=
        fun h => same (layout.symm.injective (Prod.ext hg h))
      cases h₁ : (layout.symm (copyOf a.1)).2 <;> cases h₂ : (layout.symm e).2 <;> simp_all
    obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated (w a.1).val a.2
    let z : FourierSlotOccurrence (T w) := ⟨⟨a.1,s,a.2⟩,⟨0,Nat.pos_of_ne_zero hs⟩⟩
    exact ⟨slotCircle (fun i => (w i).val) (W.mate z),(W.mate_circle_class z).trans ha,(paired z).trans other⟩

/-- At minimum, the four local restrictions collectively have exactly
three more column classes than the full diagram. -/
theorem first_four_pair_column_excess
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (layout : FirstFourPairLayout)
    (W : OverlapWickWitness p) (paired : FirstFourPairMatched w p layout W) :
    (∑ j, (firstPairColumnClasses p.circle (firstFourPairGroup layout) j).card) =
      Fintype.card (Quotient p.circle) + 3 := by
  let B := firstPairColumnClasses p.circle (firstFourPairGroup layout)
  let G (x : Quotient p.circle) := Finset.univ.filter (fun j => x ∈ B j)
  let S (x : Quotient p.circle) := classCopies p.circle (fun a => copyOf a.1) x
  have hcard (x : Quotient p.circle) : (S x).card = 2*(G x).card := by
    have he : S x = ((G x) ×ˢ (Finset.univ : Finset Bool)).map layout.toEmbedding := by
      ext e
      rw [Finset.mem_map_equiv,Finset.mem_product]
      simpa only [G,Finset.mem_filter,Finset.mem_univ,true_and,and_true] using column_copy_mem w p layout W paired x e
    rw [he,Finset.card_map,Finset.card_product]
    simp [Nat.mul_comm]
  have hpos (x : Quotient p.circle) : 0 < (G x).card := by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep x
    exact Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨by simp,Finset.mem_filter.mpr ⟨by simp,⟨a,rfl,rfl⟩⟩⟩⟩
  have hg (x : Quotient p.circle) : (S x).card - 2 + 2 = 2*(G x).card := by
    rw [hcard]
    have := hpos x
    omega
  have he := (first_minimum_copy_budget w p hp).2.1
  change ∑ x, ((S x).card - 2) = 6 at he
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => hg x)
  rw [Finset.sum_add_distrib,he,Finset.sum_const,Finset.card_univ, nsmul_eq_mul,←Finset.mul_sum] at hs
  have swap : (∑ x, (G x).card) = ∑ j, (B j).card := by
    simp only [G,Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [←Finset.card_filter]
    simp
  rw [swap,Nat.cast_id] at hs
  change (∑ j, (B j).card) = _
  omega

/-- Join the four local column relations and the trace seams on the original
column occurrence type. Each generating identification is specified by a pair
restriction or by a known pair of successive tree boundaries. -/
abbrev firstPairTraceClosure {k : ℕ} {τ : Fin k → BipartiteShape} (s : Setoid (C τ)) (group : Fin k → Fin 4) :=
  Relation.EqvGen.setoid (fun a b : C τ =>
    (group a.1 = group b.1 ∧ s.r a b) ∨
      ∃ i, a = ⟨i,(τ i).right⟩ ∧ b = ⟨nextIndex i,(τ (nextIndex i)).left⟩)

/-- For a minimum with four reciprocal pairs, the four restrictions and
the trace seams generate the entire column relation. -/
theorem first_four_pair_column_gluing
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (layout : FirstFourPairLayout)
    (W : OverlapWickWitness p) (paired : FirstFourPairMatched w p layout W) :
    firstPairTraceClosure p.circle (firstFourPairGroup layout) = p.circle := by
  apply first_four_pair_refinement_eq p _ _ (group_onto layout)
  · apply Setoid.eqvGen_le
    rintro a b (⟨_,h⟩ | ⟨i,rfl,rfl⟩)
    · exact h
    · exact p.trace_boundary i
  · exact fun a b hg h => Relation.EqvGen.rel a b (Or.inl ⟨hg,h⟩)
  · exact fun i => Relation.EqvGen.rel _ _ (Or.inr ⟨i,rfl,rfl⟩)
  · exact (first_four_pair_column_excess w p hp layout W paired).le

private theorem rows_local (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (disj : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (layout : FirstFourPairLayout) (W : OverlapWickWitness p) (paired : FirstFourPairMatched w p layout W)
    (a b : SquareOccurrence (T w)) (hab : p.square.r a b) :
    firstFourPairGroup layout a.1 = firstFourPairGroup layout b.1 := by
  by_cases he : a = b
  · rw [he]
  obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated (w a.1).val a.2
  let z : FourierSlotOccurrence (T w) := ⟨⟨a.1,a.2,c⟩,⟨0,Nat.pos_of_ne_zero hc⟩⟩
  let a' := slotSquare (fun i => (w i).val) (W.mate z)
  have hn : a' ≠ a := fun h => W.mate_block_ne z (congrArg (fun y : SquareOccurrence (T w) => y.1) h)
  have hr : p.square.r a a' := Quotient.exact (W.mate_square_class z).symm
  have h := (first_minimum_row_partner w p hp disj a).unique ⟨Ne.symm he,hab⟩ ⟨hn,hr⟩
  rw [h]
  change (layout.symm (copyOf a.1)).1 = (layout.symm (copyOf (W.mate z).1.1)).1
  rw [paired z]
  simp [firstOtherPairedCopy,z]

/-- Among row-disjoint minimum patterns with the specified reciprocal pairs,
the four restricted patterns determine both global setoids uniquely. -/
theorem first_four_pair_gluing_unique {q : TraceOverlapPattern (T w)}
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (hq : q ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (dp : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (dq : ∀ a b, q.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (layout : FirstFourPairLayout) (Wp : OverlapWickWitness p) (Wq : OverlapWickWitness q)
    (mp : FirstFourPairMatched w p layout Wp) (mq : FirstFourPairMatched w q layout Wq)
    (localEq : ∀ j, firstPatternRestriction p (fun i => firstFourPairGroup layout i = j) =
      firstPatternRestriction q (fun i => firstFourPairGroup layout i = j)) : p = q := by
  let group := firstFourPairGroup layout
  have cols (a b : C (T w)) (hg : group a.1 = group b.1) : p.circle.r a b ↔ q.circle.r a b :=
    Setoid.ext_iff.mp (congrArg Prod.snd (localEq (group b.1))) ⟨a,hg⟩ ⟨b,rfl⟩
  have rows (a b : SquareOccurrence (T w)) (hg : group a.1 = group b.1) : p.square.r a b ↔ q.square.r a b :=
    Setoid.ext_iff.mp (congrArg Prod.fst (localEq (group b.1))) ⟨a,hg⟩ ⟨b,rfl⟩
  have sq : p.square = q.square := Setoid.ext fun a b =>
    ⟨fun h => (rows a b (rows_local w p hp dp layout Wp mp a b h)).mp h,
     fun h => (rows a b (rows_local w q hq dq layout Wq mq a b h)).mpr h⟩
  have col : p.circle = q.circle := by
    rw [←first_four_pair_column_gluing w p hp layout Wp mp,←first_four_pair_column_gluing w q hq layout Wq mq]
    unfold firstPairTraceClosure
    congr 1
    funext a b
    exact propext (or_congr (and_congr_right fun hg => cols a b hg) Iff.rfl)
  cases p
  cases q
  congr

end EllipsoidFitting.Roadmap.ShortCollision
