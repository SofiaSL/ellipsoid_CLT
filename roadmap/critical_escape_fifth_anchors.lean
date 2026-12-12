import roadmap.critical_escape_paired_fibers

/-! # Exceptional head–tail boundary columns at deficit five

The two exterior columns of a one-tree head share a root square. When all
rows are regular the same partner therefore occupies both columns. Two
adjacent heads whose head–tail joins are both regular force a single
column containing both heads and their two tails. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins
open private traceJoin traceJoin_neighbors successor_last_copy from roadmap.critical_escape_boundary_incidence
open private group_at from graph.polynomial.horizontal.chain_factorials
open private slot_groups from graph.polynomial.horizontal.chain_pairs
open private row_regular_of_no_pins from roadmap.critical_escape_paired_fibers

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C flip : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

private abbrev leftClass (p : TraceOverlapPattern (Shapes ts)) (k : Fin (4*(n+2))) : Quotient p.circle :=
  Quotient.mk p.circle ⟨k,(Shapes ts k).left⟩

/-- The original trace class where the single head meets the first oriented
tail factor, as seen from the head. -/
noncomputable def tailInnerJoin (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (i : Fin 4) :
    Quotient p.circle :=
  if flip i then leftClass p (finProdFinEquiv (i,Fin.last (n+1)))
  else traceJoin p (finProdFinEquiv (i,(0 : Fin (n+2))))

/-- The head–tail trace join is an exceptional native column of this tail. -/
def TailJoinPinned (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (i : Fin 4) : Prop :=
  3 ≤ (nativeColGroups flip (tailInnerJoin p flip i)).card

theorem tailInnerJoin_groups (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (i : Fin 4) :
    (i,true) ∈ nativeColGroups flip (tailInnerJoin p flip i) ∧
    (i,false) ∈ nativeColGroups flip (tailInnerJoin p flip i) := by
  cases hi : flip i with
  | false =>
    let j : Fin (n+2) := 0
    have h := traceJoin_neighbors p flip (finProdFinEquiv (i,j))
    rw [successor_in_copy i j (by dsimp [j]; omega),group_at,group_at] at h
    simpa [tailInnerJoin,hi,j] using h
  | true =>
    let j : Fin (n+2) := ⟨n,by omega⟩
    let k := finProdFinEquiv (i,j)
    have hn : nextIndex k = finProdFinEquiv (i,Fin.last (n+1)) := successor_in_copy i j (by dsimp [j]; omega)
    have h := traceJoin_neighbors p flip k
    have he : traceJoin p k = leftClass p (nextIndex k) := Quotient.sound (p.trace_boundary k)
    rw [he,hn] at h
    dsimp only [k] at h
    rw [group_at,group_at] at h
    simpa [tailInnerJoin,hi,j] using h.symm

private theorem head_boundary_partner (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (hr : (tripleGroupClasses (nativeRowGroups (p:=p) flip)).card = 0) (k : Fin (4*(n+2))) :
    ∃ v, v ≠ horizontalChainGroup flip k ∧ v ∈ nativeColGroups flip (leftClass p k) ∧
      v ∈ nativeColGroups flip (traceJoin p k) := by
  let T := (Cactus.encode (ts k)).toShape
  obtain ⟨r,hl⟩ := Cactus.encode_circle_not_isolated (ts k) T.left
  have he : T.index r T.left = T.index r T.right := Cactus.encode_boundarySymmetric (ts k) r.val
  have hr' : T.index r T.right ≠ 0 := he ▸ hl
  let a : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,r,T.left⟩,⟨0,Nat.pos_of_ne_zero hl⟩⟩
  let b : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,r,T.right⟩,⟨0,Nat.pos_of_ne_zero hr'⟩⟩
  let s := chainRow (p:=p) a
  let u := horizontalChainGroup flip k
  let v := chainSlotGroup flip (W.mate a)
  have eqr : chainVertexGroups flip (.inl s : ChainVertex p) = {u,v} :=
    chainSlot_regular_groups h W a _ (Or.inl rfl) (row_regular_of_no_pins hr s)
  have hb := (slot_groups (p:=p) (flip:=flip) (W.mate b)).1
  rw [show chainRow (W.mate b) = s from W.mate_square_class b,eqr,Finset.mem_insert,Finset.mem_singleton] at hb
  have hother : chainSlotGroup flip (W.mate b)=v := hb.resolve_left (recoveredPatternSector_mate_group_ne h W b)
  have hal := (slot_groups (p:=p) (flip:=flip) (W.mate a)).2
  have hbr := (slot_groups (p:=p) (flip:=flip) (W.mate b)).2
  rw [show chainColumn (W.mate a) = chainColumn a from W.mate_circle_class a] at hal
  rw [show chainColumn (W.mate b) = chainColumn b from W.mate_circle_class b,hother] at hbr
  exact ⟨v,recoveredPatternSector_mate_group_ne h W a,hal,hbr⟩

private theorem regular_partner {G : Finset ProfileGroup} {u v t : ProfileGroup}
    (hreg : G.card ≤ 2) (hu : u ∈ G) (ht : t ∈ G) (hut : u ≠ t) (hv : v ∈ G) (hvu : v ≠ u) : v=t := by
  have he : ({u,t} : Finset ProfileGroup) = G := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr ht)) (by simpa [hut] using hreg)
  rw [←he,Finset.mem_insert,Finset.mem_singleton] at hv
  exact hv.resolve_left hvu

/-- If both head–tail joins are regular, the intervening head–head join
contains all four groups of the adjacent copies. -/
theorem quartet_of_unpinned_tail_joins (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (hr : (tripleGroupClasses (nativeRowGroups (p:=p) flip)).card = 0) (i j : Fin 4)
    (hn : nextIndex i=j) (hi : flip i=true) (hj : flip j=false)
    (hpi : ¬TailJoinPinned p flip i) (hpj : ¬TailJoinPinned p flip j) :
    ({(i,true),(j,true),(i,false),(j,false)} : Finset ProfileGroup) ⊆
      nativeColGroups flip (traceJoin p (finProdFinEquiv (i,Fin.last (n+1)))) := by
  let a := finProdFinEquiv (i,Fin.last (n+1))
  let b := finProdFinEquiv (j,(0 : Fin (n+2)))
  have hab : nextIndex a=b := (successor_last_copy n i).trans (congrArg (fun k => finProdFinEquiv (k,(0 : Fin (n+2)))) hn)
  have hab' : traceJoin p a = leftClass p b := hab ▸ Quotient.sound (p.trace_boundary a)
  have hga : horizontalChainGroup flip a=(i,true) := by simp [a,group_at,hi]
  have hgb : horizontalChainGroup flip b=(j,true) := by simp [b,group_at,hj]
  obtain ⟨v,hv,hal,har⟩ := head_boundary_partner h W hr a
  obtain ⟨w,hw,hbl,hbr⟩ := head_boundary_partner h W hr b
  have hmsi := tailInnerJoin_groups p flip i
  have hmsj := tailInnerJoin_groups p flip j
  have hei : tailInnerJoin p flip i = leftClass p a := by simp [a,tailInnerJoin,hi]
  have hej : tailInnerJoin p flip j = traceJoin p b := by simp [b,tailInnerJoin,hj]
  have hvi : v=(i,false) := regular_partner (Nat.le_of_lt_succ (Nat.lt_of_not_ge hpi))
    hmsi.1 hmsi.2 (by simp) (hei ▸ hal) (hga ▸ hv)
  have hwj : w=(j,false) := regular_partner (Nat.le_of_lt_succ (Nat.lt_of_not_ge hpj))
    hmsj.1 hmsj.2 (by simp) (hej ▸ hbr) (hgb ▸ hw)
  have hh := traceJoin_neighbors p flip a
  rw [hab,hga,hgb] at hh
  rw [hvi] at har
  rw [←hab',hwj] at hbl
  exact Finset.insert_subset hh.1 (Finset.insert_subset hh.2
    (Finset.insert_subset har (Finset.singleton_subset_iff.mpr hbl)))

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision
  OriginalEstimatesProof.CorePhysical HorizontalPins
open private incidence_sum from roadmap.critical_profile_placement_mass

private theorem two_quartets_cost_two {c : ℕ} (G : Fin c → Finset ProfileGroup) (a b : Fin c)
    (ha : ({(1,true),(2,true),(1,false),(2,false)} : Finset ProfileGroup) ⊆ G a)
    (hb : ({(3,true),(0,true),(3,false),(0,false)} : Finset ProfileGroup) ⊆ G b) :
    2 ≤ ∑j,((G j).card-3) := by
  let A : Finset ProfileGroup := {(1,true),(2,true),(1,false),(2,false)}
  let B : Finset ProfileGroup := {(3,true),(0,true),(3,false),(0,false)}
  change A ⊆ G a at ha
  change B ⊆ G b at hb
  by_cases he : a=b
  · subst b
    have h := Finset.card_le_card (Finset.union_subset ha hb)
    rw [show (A∪B).card=8 by decide] at h
    exact (show 2 ≤ (G a).card-3 by omega).trans
      (Finset.single_le_sum (f:=fun j => (G j).card-3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  · have h4a := Finset.card_le_card ha
    have h4b := Finset.card_le_card hb
    rw [show A.card=4 by decide] at h4a
    rw [show B.card=4 by decide] at h4b
    calc
      _ ≤ ((G a).card-3)+((G b).card-3) := by omega
      _ = ∑j∈({a,b} : Finset (Fin c)),((G j).card-3) := (Finset.sum_pair (f:=fun j => (G j).card-3) he).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- At the top of each deficit at least one tail has an exceptional boundary
column. The largest column inventory forces this property on two distinct tails. -/
theorem high_deficit_tail_anchors {d m n z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = z)
    (hi : 6*z+10 < profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2))) :
    (∃ i, TailJoinPinned X.pattern (alternatingFlip 2) i) ∧
    ((tripleGroupClasses (nativeColGroups (p:=X.pattern) (alternatingFlip 2))).card=2*z+6 →
      ∃ i j, i ≠ j ∧ TailJoinPinned X.pattern (alternatingFlip 2) i ∧ TailJoinPinned X.pattern (alternatingFlip 2) j) := by
  let p := X.pattern
  let flip := alternatingFlip 2
  let G := nativeColGroups (p:=p) flip
  let M := nativePinMembership (p:=p) flip
  let c := (tripleGroupClasses G).card
  have hsect : recoveredPatternSector X.trees C flip p := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,show ¬ recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern from h])
  obtain ⟨hr,hc,_⟩ := live_upper_paired_inventory (z:=z) C X hlive hz hi
  change c=2*z+5 ∨ c=2*z+6 at hc
  have hrow (u) : rowCount M u=0 := by
    have h := Fintype.card_subtype_le (fun i => u ∈ M.rows i)
    simp only [Fintype.card_fin] at h
    exact Nat.le_zero.mp (h.trans_eq hr)
  have hs := (native_inventory_bounds hsect X.witness z hz).1
  change 2*(∑u,rowCount M u)+(∑u,colCount M u) = _ at hs
  have hsr : 4*(tripleGroupClasses (nativeRowGroups (p:=p) flip)).card = 0 :=
    (congrArg (4*·) hr).trans (Nat.mul_zero 4)
  rw [hsr] at hs
  simp only [hrow, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_add] at hs
  change (∑u,colCount M u) = 2*c+2*z+6 at hs
  have hcol : (∑i,(M.cols i).card) = ∑u,colCount M u := by
    simpa only [colCount,PinMembership.Cols,←Nat.card_eq_fintype_card] using incidence_sum M.cols
  have ht (i) : 3 ≤ (M.cols i).card := (numberedClasses_range G _).mp ⟨i,rfl⟩
  have hsum := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun i _ => Nat.sub_add_cancel (ht i))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,hcol,hs] at hsum
  let E := ∑ j : Fin c,((M.cols j).card-3)
  change E+c*3 = 2*c+2*z+6 at hsum
  let T := TailJoinPinned p flip
  have quad (i j : Fin 4) (hij : i≠j) (hn : nextIndex i=j) (hi : flip i=true) (hj : flip j=false) (hni : ¬T i) (hnj : ¬T j) :
      ∃ a : Fin c, ({(i,true),(j,true),(i,false),(j,false)} : Finset ProfileGroup) ⊆ M.cols a := by
    obtain hsub := quartet_of_unpinned_tail_joins hsect X.witness hr i j hn hi hj hni hnj
    have hfour := Finset.card_le_card hsub
    rw [show ({(i,true),(j,true),(i,false),(j,false)} : Finset ProfileGroup).card=4 by simp [hij]] at hfour
    obtain ⟨a,ha⟩ := (numberedClasses_range G _).mpr (Nat.le_trans (by decide : 3 ≤ 4) hfour)
    exact ⟨a,by change _ ⊆ G (numberedClasses G a); rwa [ha]⟩
  have pair1 := quad 1 2 (by decide) (by decide) (by decide) (by decide)
  have pair2 := quad 3 0 (by decide) (by decide) (by decide) (by decide)
  change (∃ i,T i) ∧ (c=2*z+6 → ∃ i j,i ≠ j ∧ T i ∧ T j)
  constructor
  · by_contra! hn
    obtain ⟨a,ha⟩ := pair1 (hn _) (hn _)
    obtain ⟨b,hb⟩ := pair2 (hn _) (hn _)
    have hex : 2 ≤ E := two_quartets_cost_two M.cols a b ha hb
    omega
  · intro h16
    have hbound (i : Fin c) : (M.cols i).card ≤ 3 := by
      have hu : (M.cols i).card-3 ≤ E :=
        Finset.single_le_sum (f:=fun j => (M.cols j).card-3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have h1 : T 1 ∨ T 2 := by
      by_contra! hn
      obtain ⟨a,ha⟩ := pair1 hn.1 hn.2
      have h4 := Finset.card_le_card ha
      exact (by decide : ¬ 4 ≤ 3) ((show 4 ≤ (M.cols a).card from h4).trans (hbound a))
    have h2 : T 3 ∨ T 0 := by
      by_contra! hn
      obtain ⟨a,ha⟩ := pair2 hn.1 hn.2
      have h4 := Finset.card_le_card ha
      exact (by decide : ¬ 4 ≤ 3) ((show 4 ≤ (M.cols a).card from h4).trans (hbound a))
    rcases h1 with ha|ha <;> rcases h2 with hb|hb <;> exact ⟨_,_,by decide,ha,hb⟩

/-- At high fifth deficit there is always an exceptional column pinned at an
actual tail boundary. With sixteen columns at least two distinct tails have
such a boundary pin. -/
theorem high_fifth_tail_anchors {d m n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = 5)
    (hi : 40 < profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2))) :
    (∃ i, TailJoinPinned X.pattern (alternatingFlip 2) i) ∧
    ((tripleGroupClasses (nativeColGroups (p:=X.pattern) (alternatingFlip 2))).card=16 →
      ∃ i j, i ≠ j ∧ TailJoinPinned X.pattern (alternatingFlip 2) i ∧ TailJoinPinned X.pattern (alternatingFlip 2) j) := by
  exact high_deficit_tail_anchors (z:=5) C X hlive (by simpa using hz) hi

/-- Charging one power to each tail with a pinned head–tail join yields a
uniform effective incidence budget of `6z+10`. In particular the fifth
deficit is within the forty-power summability cutoff. -/
theorem live_incidence_bound_with_tail_anchors {d m n z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = z) :
    profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤
      6*z+10 + (Finset.univ.filter (TailJoinPinned X.pattern (alternatingFlip 2))).card := by
  let E := profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
  let T := TailJoinPinned X.pattern (alternatingFlip 2)
  let A := Finset.univ.filter T
  change E ≤ 6*z+10+A.card
  by_cases he : 6*z+10 < E
  · obtain ⟨⟨i,hi⟩,htwo⟩ := high_deficit_tail_anchors C X hlive hz he
    have h1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hlarge : E ≤ 6*z+12 := live_paired_effective_incidences_le C X hlive hz
    by_cases ht : E=6*z+12
    · have hmax := (live_top_paired_inventory C X hlive hz ht).2.1
      obtain ⟨j,k,hjk,hj,hk⟩ := htwo hmax
      have hsub : ({j,k} : Finset (Fin 4)) ⊆ A :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hjk] at hc
      omega
    · omega
  · omega

end EllipsoidFitting.Roadmap.ProfileEscape
