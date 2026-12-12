import roadmap.critical_first_excess_root_rows
import roadmap.critical_first_minimum_structure

/-! # Arc weights at positive excess

In any rotation of a live first-collision pattern, each copy has at least
one middle step. The weighted middle occurrences and endpoint corrections
of its two trees therefore contribute three plus a nonnegative surplus.
These surpluses sum to twice the excess. Their prefix sums give the exact
error in the saturated identity for every proper arc. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private exists_sample_for_sector from roadmap.critical_remainder_first_centering
open private boundary_index_sum from roadmap.critical_first_copy_orientation

private abbrev Pos := Fin (2*4*(0+2))
private abbrev atBlock (e : Fin 8) (i : Fin 2) : Pos := finProdFinEquiv (e,i)
private abbrev treePrefix (a : ℕ) := Finset.univ.filter fun i : Pos => i.val < 2*a
private abbrev copiesPrefix (a : ℕ) := Finset.univ.filter fun i : Fin 8 => i.val < a

/-- Endpoint-weighted class count of a set of eight-copy trace positions. -/
noncomputable def firstArcClassWeight {T : Pos → BipartiteShape} (p : TraceOverlapPattern T) (I : Finset (Fin 8)) :=
  2*meetSquares p I + 2*insideSquares p I + meetCircles p I + insideCircles p I

/-- Total cost of the trees belonging to a set of copies. -/
def firstArcTreeCost (ts : Pos → DerivationTree) (I : Finset (Fin 8)) :=
  ∑ i ∈ Finset.univ.filter (fun i : Pos => copyOf i ∈ I), (ts i).cost

private noncomputable abbrev weight {T : Pos → BipartiteShape} (p : TraceOverlapPattern T) (i : Pos) :=
  2*(middleSquares p i).card + (middleCircles p i).card
private noncomputable abbrev corrected {T : Pos → BipartiteShape} (p : TraceOverlapPattern T) (i : Pos) :=
  weight p i + (if i.val=0 then 1 else 0) + (if i.val+1=16 then 1 else 0)

private theorem prefix_sum (U : Pos → ℕ) (a : ℕ) :
    ∑ i ∈ treePrefix a, U i = ∑ e ∈ copiesPrefix a, (U (atBlock e 0)+U (atBlock e 1)) := by
  simp only [Finset.sum_filter]
  rw [←finProdFinEquiv.sum_comp (fun i : Pos => if i.val < 2*a then U i else 0),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.sum_univ_two]
  have h (i : Fin 2) : (atBlock e i).val < 2*a ↔ e.val< a := by
    change i.val+2*e.val<2*a ↔ _
    have := i.isLt
    omega
  simp only [h]
  split_ifs <;> simp_all

private theorem prefix_partition {k : ℕ} {n : Fin k → ℕ} (r : Setoid (Σ i, Fin (n i)))
    (inj : ∀ i b c, r.r ⟨i,b⟩ ⟨i,c⟩ → b=c) (rep : ∀ a : Σ i, Fin (n i), ∃ b, b.1≠a.1 ∧ r.r a b)
    (M : (i : Fin k) → Finset (Fin (n i)))
    (hM : ∀ i b, b ∈ M i ↔ firstAppearance r Sigma.fst (Quotient.mk r ⟨i,b⟩) < i ∧
        i < lastAppearance r Sigma.fst (Quotient.mk r ⟨i,b⟩)) (m : ℕ) :
    let S := Finset.univ.filter fun i : Fin k => i.val < m
    (∑ i ∈ S,n i) =
      (Finset.univ.filter fun x : Quotient r => (firstAppearance r Sigma.fst x).val < m).card +
      (Finset.univ.filter fun x : Quotient r => (lastAppearance r Sigma.fst x).val < m).card +
      ∑ i ∈ S, (M i).card := by
  intro S
  have mem (i : Fin k) : i ∈ S ↔ i.val < m := by simp [S]
  simp only [←mem]
  rw [←sum_first_classes,←sum_last_classes,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←first_occurrences_card r inj,←last_occurrences_card r inj]
  convert block_occurrence_split r rep i using 2
  apply congrArg Finset.card
  ext b
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hM i b

private theorem prefix_identity (ts : Pos → DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment 1 p ≠ 0) (a : ℕ) (ha : 0< a) (hu : a<8) :
    2*(Finset.univ.filter fun x : Quotient p.square => (firstAppearance _ Sigma.fst x).val < 2*a).card +
      2*(Finset.univ.filter fun x : Quotient p.square => (lastAppearance _ Sigma.fst x).val < 2*a).card +
      (Finset.univ.filter fun x : Quotient p.circle => (firstAppearance _ Sigma.fst x).val < 2*a).card +
      (Finset.univ.filter fun x : Quotient p.circle => (lastAppearance _ Sigma.fst x).val < 2*a).card +
      ∑ i ∈ treePrefix a, corrected p i = 4*(∑ i ∈ treePrefix a, (ts i).cost)+2*a+1 := by
  obtain ⟨rs,rc⟩ := encoded_occurrences_repeat ts 1 p hp
  have hs := prefix_partition p.square p.square_injective (fun ⟨k,r⟩ => by
    obtain ⟨j,h,s,e⟩ := rs k r; exact ⟨⟨j,s⟩,h,e⟩) (middleSquares p) (fun i b => by simp only [middleSquares,Finset.mem_filter,Finset.mem_univ,true_and]; rfl) (2*a)
  have hc := prefix_partition p.circle p.circle_injective (fun ⟨k,r⟩ => by
    obtain ⟨j,h,s,e⟩ := rc k r; exact ⟨⟨j,s⟩,h,e⟩) (middleCircles p) (fun i b => by simp only [middleCircles,Finset.mem_filter,Finset.mem_univ,true_and]; rfl) (2*a)
  change (∑ i ∈ treePrefix a,(Cactus.encode (ts i)).squares) = _ + _ + ∑ i ∈ treePrefix a,(middleSquares p i).card at hs
  change (∑ i ∈ treePrefix a,(Cactus.encode (ts i)).toShape.circles) = _ + _ + ∑ i ∈ treePrefix a,(middleCircles p i).card at hc
  simp only [Cactus.encode_squares] at hs
  have size : (treePrefix a).card = 2*a := by rw [Fin.card_filter_val_lt]; omega
  simp only [Cactus.encode_circles,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,size,nsmul_eq_mul,mul_one,Nat.cast_id] at hc
  have zero : (∑ i ∈ treePrefix a, (if i.val=0 then 1 else 0 : ℕ)) = 1 := by
    rw [Finset.sum_boole,Nat.cast_id]
    have he : (treePrefix a).filter (fun i => i.val=0) = {0} := by
      ext i; simp only [treePrefix,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero]; omega
    rw [he,Finset.card_singleton]
  have last : (∑ i ∈ treePrefix a, (if i.val+1=16 then 1 else 0 : ℕ)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    exact ite_eq_right (by omega)
  simp only [corrected,weight,Finset.sum_add_distrib,←Finset.mul_sum,zero,last]
  omega

variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
variable (p : TraceOverlapPattern (T w))

private theorem rotated_middle (s : Fin 8)
    (sector : recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p)
    (W : OverlapWickWitness p) :
    let r := p.rotate (atBlock s 0)
    overlapMoment 1 r ≠ 0 ∧ ∀ e : Fin 8, ∃ i, copyOf (q:=4) i=e ∧ MiddleBlockStep r i := by
  let r := p.rotate (atBlock s 0)
  have hp : overlapMoment 1 r ≠ 0 := by
    dsimp [r,TraceOverlapPattern.rotate]
    rw [overlapMoment_reindex]
    exact overlapMoment_ne_zero_of_witness _ (by decide) p W
  obtain ⟨V⟩ := nonempty_overlapWickWitness_of_moment_ne_zero 1 _ hp
  let X : SupportedOriginalWickInput f (2*4*(0+2)) := ⟨fun i => w (shiftPerm s i),r,V⟩
  have hsector : recoveredPatternSector X.trees (fun _ : Fin 8 => false) (alternatingFlip 4) X.pattern := by
    apply (recoveredPatternSector_iff_trace ..).mpr
    intro e
    change PairNonfresh r _ _ ∧ ¬ PairBacktracks r _ _
    change PairNonfresh p (shiftPerm s (atBlock e 0)) (shiftPerm s (atBlock e 1)) ∧
      ¬ PairBacktracks p (shiftPerm s (atBlock e 0)) (shiftPerm s (atBlock e 1))
    rw [copy_shift,copy_shift]
    exact (recoveredPatternSector_iff_trace ..).mp sector (e+s)
  obtain ⟨d,m,hd,ht⟩ := exists_sample_for_sector (fun _ : Fin (2*4) => false) X ⟨hsector,by simp [uniformBlockMarks]⟩
  exact ⟨hp,survivor_copy_middle hd _ X ht⟩

/-- The prefix surpluses of one rotated order measure all of its arc errors.
Their total is exactly twice the dimension deficit above four. -/
theorem first_native_arc_surpluses (s : Fin 8)
    (sector : recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p) (W : OverlapWickWitness p) :
    ∃ δ : Fin 8 → ℕ, ((∑ e, δ e : ℕ) : ℤ) = 2*(dimensionDeficit (ts w) p-4) ∧
      ∀ a : ℕ, 0< a → a<8 →
        firstArcClassWeight p (arcCopies (q:=4) s a)+a + (∑ e ∈ copiesPrefix a, δ e) =
          4*firstArcTreeCost (ts w) (arcCopies (q:=4) s a)+1 := by
  let r := p.rotate (atBlock s 0)
  let u := fun i => (w (shiftPerm s i)).val
  obtain ⟨moment,middle⟩ := rotated_middle w p s sector W
  let delta := fun e : Fin 8 => corrected r (atBlock e 0)+corrected r (atBlock e 1)-3
  have localEq (e : Fin 8) : corrected r (atBlock e 0)+corrected r (atBlock e 1) = 3+delta e := by
    have weight0 := block_baseline_le_weight u r moment (atBlock e 0)
    have weight1 := block_baseline_le_weight u r moment (atBlock e 1)
    obtain ⟨j,hj,hm⟩ := middle e
    have hi : j=atBlock e 0 ∨ j=atBlock e 1 :=
      (show ∀ e : Fin 8, ∀ j : Pos, copyOf j=e → j=atBlock e 0 ∨ j=atBlock e 1 by decide) e j hj
    change 1+(if MiddleBlockStep r (atBlock e 0) then 1 else 0) ≤ corrected r (atBlock e 0) at weight0
    change 1+(if MiddleBlockStep r (atBlock e 1) then 1 else 0) ≤ corrected r (atBlock e 1) at weight1
    change MiddleBlockStep r j at hm
    dsimp only [delta]
    rcases hi with rfl|rfl
    all_goals simp only [hm,ite_true] at weight0 weight1
    all_goals omega
  have sum (a : ℕ) (ha : a ≤ 8) : (∑ i ∈ treePrefix a, corrected r i) = 3*a+∑ e ∈ copiesPrefix a, delta e := by
    rw [prefix_sum]
    simp_rw [localEq]
    rw [Finset.sum_add_distrib,Finset.sum_const,Fin.card_filter_val_lt, Nat.min_eq_right ha,nsmul_eq_mul,mul_comm,Nat.cast_id]
  have budget := sum 8 (by decide)
  have pu : treePrefix 8 = Finset.univ := by decide
  have cu : copiesPrefix 8 = Finset.univ := by decide
  rw [pu,cu] at budget
  obtain ⟨z0,z1⟩ := boundary_index_sum (by decide : 0 < 16)
  simp only [corrected,Finset.sum_add_distrib,z0,z1] at budget
  have he := weightedMiddleTotal_eq_deficit u 1 r moment
  change ((∑ i, weight r i : ℕ) : ℤ) = 16-2+2*dimensionDeficit u r at he
  have de : dimensionDeficit u r = dimensionDeficit (ts w) p := dimensionDeficit_reindex (ts w) p _ (finCycle_nextIndex _)
  simp only [weight,Finset.sum_add_distrib] at he
  refine ⟨delta,by rw [de] at he; omega,?_⟩
  intro a ha hu
  have h := prefix_identity u r moment a ha hu
  have cost : (∑ i ∈ treePrefix a, (u i).cost) = firstArcTreeCost (ts w) (arcCopies (q:=4) s a) := by
    apply Finset.sum_equiv (shiftPerm s)
    · intro i; simpa only [treePrefix,Finset.mem_filter,Finset.mem_univ,true_and] using rotated_block_mem_arc s a i
    · intro i _; rfl
  change _ + (∑ i ∈ treePrefix a, corrected r i) = _ at h
  have e₁ : (Finset.univ.filter fun x : Quotient r.square => (firstAppearance _ Sigma.fst x).val < 2*a).card =
      meetSquares p (arcCopies s a) := rotated_meet_squares p s a
  have e₂ : (Finset.univ.filter fun x : Quotient r.square => (lastAppearance _ Sigma.fst x).val < 2*a).card =
      insideSquares p (arcCopies s a) := rotated_inside_squares p s a
  have e₃ : (Finset.univ.filter fun x : Quotient r.circle => (firstAppearance _ Sigma.fst x).val < 2*a).card =
      meetCircles p (arcCopies s a) := rotated_meet_circles p s a
  have e₄ : (Finset.univ.filter fun x : Quotient r.circle => (lastAppearance _ Sigma.fst x).val < 2*a).card =
      insideCircles p (arcCopies s a) := rotated_inside_circles p s a
  rw [e₁,e₂,e₃,e₄,sum a hu.le,cost] at h
  unfold firstArcClassWeight
  omega

open private arcs_add class_arc_count meetCount insideCount compare_filter_card
  middle_eq_three class_copy_excess from roadmap.critical_first_minimum_structure

private noncomputable abbrev R (j : Fin 8) := (middleCopyClasses p.square (fun x => copyOf (q:=4) x.1) j).card
private noncomputable abbrev C (j : Fin 8) := (middleCopyClasses p.circle (fun x => copyOf (q:=4) x.1) j).card

private theorem arc_weight_union {A B : Finset (Fin 8)} (dis : Disjoint A B) :
    firstArcClassWeight p A+firstArcClassWeight p B =
      firstArcClassWeight p (A ∪ B)+
        2*(threeArcClasses p.square (fun x => copyOf (q:=4) x.1) A B).card +
          (threeArcClasses p.circle (fun x => copyOf (q:=4) x.1) A B).card := by
  have hs := class_arc_count p.square (fun x => copyOf (q:=4) x.1) A B dis
  have hl := class_arc_count p.circle (fun x => copyOf (q:=4) x.1) A B dis
  have ms (I : Finset (Fin 8)) : meetCount p.square (fun x => copyOf (q:=4) x.1) I = meetSquares p I := by
    unfold meetCount meetSquares; apply compare_filter_card
  have ins (I : Finset (Fin 8)) : insideCount p.square (fun x => copyOf (q:=4) x.1) I = insideSquares p I := by
    unfold insideCount insideSquares; apply compare_filter_card
  have mc (I : Finset (Fin 8)) : meetCount p.circle (fun x => copyOf (q:=4) x.1) I = meetCircles p I := by
    unfold meetCount meetCircles; apply compare_filter_card
  have inc (I : Finset (Fin 8)) : insideCount p.circle (fun x => copyOf (q:=4) x.1) I = insideCircles p I := by
    unfold insideCount insideCircles; apply compare_filter_card
  simp only [ms,ins] at hs
  simp only [mc,inc] at hl
  unfold firstArcClassWeight
  omega

private theorem cost_union {A B : Finset (Fin 8)} (dis : Disjoint A B) :
    firstArcTreeCost (ts w) (A ∪ B) = firstArcTreeCost (ts w) A + firstArcTreeCost (ts w) B := by
  let K := fun (I : Finset (Fin 8)) => Finset.univ.filter (fun i : Pos => copyOf (q:=4) i ∈ I)
  have he : K (A ∪ B) = K A ∪ K B := by ext; simp [K]
  change (∑ i ∈ K (A ∪ B), ((w i).val).cost) = _ + _
  have hd : Disjoint (K A) (K B) := Finset.disjoint_left.mpr fun i hA hB => Finset.disjoint_left.mp dis
    (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
  rw [he,Finset.sum_union hd]
  rfl

/-- Three nonempty consecutive arcs can have total common class weight at
most one plus twice the dimension excess. This permits at most three at deficit five. -/
theorem first_native_three_arc_excess
    (sector : recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p) (W : OverlapWickWitness p)
    (s : Fin 8) (a b : ℕ) (ha : 0< a) (hb : 0< b) (hu : a+b<8) :
    let A := arcCopies (q:=4) s a
    let B := arcCopies (q:=4) ((⟨a,by omega⟩ : Fin 8)+s) b
    ((2*(threeArcClasses p.square (fun x => copyOf (q:=4) x.1) A B).card +
      (threeArcClasses p.circle (fun x => copyOf (q:=4) x.1) A B).card : ℕ) : ℤ) ≤
        1+2*(dimensionDeficit (ts w) p-4) := by
  intro A B
  let t := (⟨a,by omega⟩ : Fin 8)+s
  obtain ⟨dis,union⟩ : Disjoint A B ∧ A∪B=arcCopies (q:=4) s (a+b) := arcs_add s a b hu
  have parts := arc_weight_union w p dis
  have cost := cost_union w dis
  rw [union] at parts cost
  obtain ⟨δ,total,pref⟩ := first_native_arc_surpluses w p s sector W
  obtain ⟨δ',_,pref'⟩ := first_native_arc_surpluses w p t sector W
  have fa : firstArcClassWeight p A +a+∑ i ∈ copiesPrefix a,δ i = 4*firstArcTreeCost (ts w) A+1 := pref a ha (by omega)
  have fb : firstArcClassWeight p B +b+∑ i ∈ copiesPrefix b,δ' i = 4*firstArcTreeCost (ts w) B+1 := pref' b hb (by omega)
  have fu := pref (a+b) (by omega) hu
  rw [cost] at fu
  have up : (∑ i ∈ copiesPrefix (a+b),δ i) ≤ ∑ i,δ i :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  omega

private theorem middle_point
    (sector : recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p) (W : OverlapWickWitness p)
    (δ : Fin 8 → ℕ) (pref : ∀ a : ℕ, 0< a → a<8 →
        firstArcClassWeight p (arcCopies (q:=4) 0 a)+a + (∑ e ∈ copiesPrefix a, δ e) =
          4*firstArcTreeCost (ts w) (arcCopies (q:=4) 0 a)+1) (j : Fin 8) :
    2*R w p j+C w p j ≤ (if 0< j.val ∧ j.val+1<8 then 1 else 0)+δ j := by
  by_cases hj : 0< j.val ∧ j.val+1<8
  · let A := arcCopies (q:=4) 0 j.val
    let B := arcCopies (q:=4) j 1
    have setA : A = Finset.univ.filter (· < j) := by
      ext i; simp only [A,arcCopies,add_zero,Finset.image_id',Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def]
    have setB : B={j} := by
      ext i; simpa [B,arcCopies,Fin.val_eq_zero_iff,←sub_eq_add_neg] using (sub_eq_zero : i-j=0 ↔ i=j)
    obtain ⟨dis,union⟩ : Disjoint A B ∧ A∪B=arcCopies (q:=4) 0 (j.val+1) := by
      have geo : Disjoint A (arcCopies (q:=4) (j+0) 1) ∧ A∪arcCopies (q:=4) (j+0) 1=arcCopies (q:=4) 0 (j.val+1) :=
        arcs_add (0 : Fin 8) j.val 1 hj.2
      simpa only [add_zero] using geo
    have parts := arc_weight_union w p dis
    have cost := cost_union w dis
    have midsq : (threeArcClasses p.square (fun x => copyOf (q:=4) x.1) A B).card = R w p j := by
      rw [setA,setB,←middle_eq_three]
    have midci : (threeArcClasses p.circle (fun x => copyOf (q:=4) x.1) A B).card = C w p j := by
      rw [setA,setB,←middle_eq_three]
    rw [midsq,midci,union] at parts
    rw [union] at cost
    obtain ⟨δ',_,pref'⟩ := first_native_arc_surpluses w p j sector W
    have fa : firstArcClassWeight p A +j.val+∑ i ∈ copiesPrefix j.val, δ i = 4*firstArcTreeCost (ts w) A+1 :=
      pref _ hj.1 j.isLt
    have fb : firstArcClassWeight p B +1+∑ i ∈ copiesPrefix 1,δ' i = 4*firstArcTreeCost (ts w) B+1 :=
      pref' 1 (by decide) (by decide)
    have fu := pref (j.val+1) (by omega) hj.2
    have split : copiesPrefix (j.val+1) = insert j (copiesPrefix j.val) := by
      ext i; simp only [copiesPrefix,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]; omega
    have absent : j ∉ copiesPrefix j.val := by simp [copiesPrefix]
    rw [split,Finset.sum_insert absent,cost] at fu
    rw [ite_eq_left hj]
    omega
  · have empty {α : Type} (r : Setoid α) [Fintype (Quotient r)] (copy : α → Fin 8) :
        (middleCopyClasses (q:=4) r copy j).card = 0 := by
      apply Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
      intro x hx
      obtain ⟨⟨a,_,ha⟩,_,⟨b,_,hb⟩⟩ := (Finset.mem_filter.mp hx).2
      have ha' := Fin.lt_def.mp ha
      have hb' := Fin.lt_def.mp hb
      have h := (copy b).isLt
      omega
    change 2*(middleCopyClasses ..).card+(middleCopyClasses ..).card ≤ _
    rw [empty,empty]
    omega

/-- Only twice the excess is available for appearances of a row in a
third or later copy. The weighted row/column budget across copies is six
plus twice the excess. At deficit five these budgets are two and eight. -/
theorem first_native_copy_excess_budget
    (sector : recoveredPatternSector (ts w) (fun _ : Fin 8 => false) (alternatingFlip 4) p) (W : OverlapWickWitness p) :
    let SR := ∑ x : Quotient p.square, ((classCopies p.square (fun a => copyOf (q:=4) a.1) x).card-2)
    let CC := ∑ x : Quotient p.circle, ((classCopies p.circle (fun a => copyOf (q:=4) a.1) x).card-2)
    (SR:ℤ) ≤ 2*(dimensionDeficit (ts w) p-4) ∧ (2*SR+CC:ℤ) ≤ 6+2*(dimensionDeficit (ts w) p-4) := by
  dsimp only
  rw [class_copy_excess,class_copy_excess]
  obtain ⟨δ,total,pref⟩ := first_native_arc_surpluses w p 0 sector W
  have bounds := middle_point w p sector W δ pref
  let B (j : Fin 8) : ℕ := if 0< j.val ∧ j.val+1<8 then 1 else 0
  have ones : ∑ j, B j = 6 := by decide
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => bounds j)
  change ∑ j, (2*R w p j+C w p j) ≤ ∑ j,(B j+δ j) at h
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,ones] at h
  have single (j : Fin 8) : R w p j ≤ δ j := by
    have := bounds j
    split_ifs at this <;> omega
  have sum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => single j)
  change (↑(∑ j, R w p j) : ℤ) ≤ _ ∧ 2*(↑(∑ j,R w p j):ℤ)+(↑(∑ j,C w p j):ℤ) ≤ _
  omega


/-- The classes spanning at least three distinct copies. -/
noncomputable def firstCrossingClasses {α : Type*} (r : Setoid α) [Fintype (Quotient r)] (copy : α → Fin 8) :=
  Finset.univ.filter fun x : Quotient r => 2 < (classCopies (q:=4) r copy x).card

private theorem crossing_count {α : Type*} (r : Setoid α) [Fintype (Quotient r)] (copy : α → Fin 8) :
    (firstCrossingClasses r copy).card ≤ ∑ x, ((classCopies (q:=4) r copy x).card-2) := by
  rw [firstCrossingClasses,Finset.card_filter]
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> omega

open private finite_middle_card middle_class_copies_iff from roadmap.critical_first_minimum_structure

private theorem crossing_addresses {α : Type*} [DecidableEq α] (r : Setoid α) [Fintype (Quotient r)]
    (copy : α → Fin 8) :
    ∃ A : Finset α, A.card = (firstCrossingClasses r copy).card ∧
      A.image (Quotient.mk r) = firstCrossingClasses r copy ∧
        ∀ a ∈ A, Quotient.mk r a ∈ middleCopyClasses (q:=4) r copy (copy a) := by
  let H := firstCrossingClasses r copy
  have rep (x : H) : ∃ a : α, Quotient.mk r a=x.val ∧ x.val ∈ middleCopyClasses (q:=4) r copy (copy a) := by
    let S := classCopies (q:=4) r copy x.val
    have large : 2< S.card := (Finset.mem_filter.mp x.property).2
    have count := finite_middle_card S (Finset.card_pos.mp (by omega))
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (count.symm ▸ Nat.sub_pos_of_lt large)
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj
    have mid := (middle_class_copies_iff (q:=4) r copy x.val j).mpr hj
    obtain ⟨a,ha,he⟩ := (Finset.mem_filter.mp mid).2.2.1
    exact ⟨a,ha,he ▸ mid⟩
  choose addr key marked using rep
  let A := Finset.univ.image addr
  have inj : Function.Injective addr := fun x y h => Subtype.ext ((key x).symm.trans ((congrArg (Quotient.mk r) h).trans (key y)))
  refine ⟨A,by simp [A,H,Finset.card_image_of_injective _ inj],?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
      rw [key]; exact t.property
    · intro hx
      let t : H := ⟨x,hx⟩
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,key t⟩
  · intro a ha
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    rw [key]
    exact marked t

/-- An actual selected positive-excess pattern has bounded sets of original
row and column addresses naming exactly its classes that visit three or
more copies. Every address lies in a copy between two further visits to
its class. The weighted budget at deficit five is eight. -/
theorem first_unpaid_excess_branch_addresses {ε : ℝ} {d T : ℕ}
    (hp : p ∈ firstUnpaidExcessPatterns ε d T w) :
    ∃ (A : Finset (SquareOccurrence (Shapes (ts w)))) (B : Finset (CircleOccurrence (Shapes (ts w)))),
      A.image (Quotient.mk p.square) = firstCrossingClasses p.square (fun a => copyOf (q:=4) a.1) ∧
      B.image (Quotient.mk p.circle) = firstCrossingClasses p.circle (fun a => copyOf (q:=4) a.1) ∧
      (∀ a ∈ A, Quotient.mk p.square a ∈ middleCopyClasses p.square (fun z => copyOf (q:=4) z.1) (copyOf a.1)) ∧
      (∀ b ∈ B, Quotient.mk p.circle b ∈ middleCopyClasses p.circle (fun z => copyOf (q:=4) z.1) (copyOf b.1)) ∧
      (A.card : ℤ) ≤ 2*(dimensionDeficit (ts w) p-4) ∧ (2*A.card+B.card : ℤ) ≤ 6+2*(dimensionDeficit (ts w) p-4) := by
  simp only [firstUnpaidExcessPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  obtain ⟨sector,W,_⟩ := hp
  obtain ⟨A,ca,ra,ma⟩ := crossing_addresses p.square (fun a => copyOf (q:=4) a.1)
  obtain ⟨B,cb,rb,mb⟩ := crossing_addresses p.circle (fun b => copyOf (q:=4) b.1)
  refine ⟨A,B,ra,rb,ma,mb,?_⟩
  obtain ⟨hr,hc⟩ := first_native_copy_excess_budget w p sector W
  have sa := crossing_count p.square (fun a => copyOf (q:=4) a.1)
  have sb := crossing_count p.circle (fun b => copyOf (q:=4) b.1)
  omega

end EllipsoidFitting.Roadmap.ShortCollision
