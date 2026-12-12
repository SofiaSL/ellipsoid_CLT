import roadmap.critical_boundary_neighbor_pin
import roadmap.critical_escape_join_table

/-! # A prescribed neighbor at the inner boundary of each tail

The two boundary slots of a head share a square. If its inner join and that
square each have only two groups, the Wick mates in its own tail meet both
boundary columns. The opposite column is shared with the next head and hence
is exceptional. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision CorePhysical HorizontalPins
open private leftClass regular_partner from roadmap.critical_escape_fifth_anchors
open private traceJoin traceJoin_neighbors successor_last_copy from roadmap.critical_escape_boundary_incidence
open private group_at from graph.polynomial.horizontal.chain_factorials
open private slot_groups from graph.polynomial.horizontal.chain_pairs

variable {n d m : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
variable {p : TraceOverlapPattern (Shapes ts)} {C : Fin 4 → Bool}

private theorem same_root_slots (k : Fin (4*(n+2))) :
    ∃ a b : FourierSlotOccurrence (Shapes ts),
      chainSlotGroup (alternatingFlip 2) a = horizontalChainGroup (alternatingFlip 2) k ∧
      chainSlotGroup (alternatingFlip 2) b = horizontalChainGroup (alternatingFlip 2) k ∧
      chainRow (p:=p) b = chainRow a ∧ chainColumn a = leftClass p k ∧ chainColumn b = traceJoin p k := by
  let T := (Cactus.encode (ts k)).toShape
  obtain ⟨r,hl⟩ := Cactus.encode_circle_not_isolated (ts k) T.left
  have he : T.index r T.left = T.index r T.right := Cactus.encode_boundarySymmetric (ts k) r.val
  let a : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,r,T.left⟩,⟨0,Nat.pos_of_ne_zero hl⟩⟩
  let b : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,r,T.right⟩,⟨0,Nat.pos_of_ne_zero (he ▸ hl)⟩⟩
  exact ⟨a,b,rfl,rfl,rfl,rfl,rfl⟩

private theorem head_boundary_slots (i : Fin 4) :
    ∃ (a b : FourierSlotOccurrence (Shapes ts)) (j : Fin 4),
      chainSlotGroup (alternatingFlip 2) a = (i,true) ∧ chainSlotGroup (alternatingFlip 2) b = (i,true) ∧
      chainRow (p:=p) b = chainRow a ∧ chainColumn a = tailInnerJoin p (alternatingFlip 2) i ∧ i ≠ j ∧
      (j,true) ∈ nativeColGroups (alternatingFlip 2) (chainColumn (p:=p) b) := by
  cases hi : alternatingFlip 2 i with
  | false =>
    let j := i - 1
    have step : ∀ i : Fin 4, alternatingFlip 2 i = false →
        alternatingFlip 2 (i-1) = true ∧ nextIndex (i-1) = i ∧ i ≠ i-1 := by decide
    obtain ⟨hj,hn,hij⟩ := step i hi
    let k := finProdFinEquiv (i,(0 : Fin (n+2)))
    let k' := finProdFinEquiv (j,Fin.last (n+1))
    have hnk : nextIndex k' = k := (successor_last_copy n j).trans
      (congrArg (fun v => finProdFinEquiv (v,(0 : Fin (n+2)))) hn)
    have hjoin : traceJoin p k' = leftClass p k := hnk ▸ Quotient.sound (p.trace_boundary k')
    have hh := (traceJoin_neighbors p (alternatingFlip 2) k').1
    have hg : horizontalChainGroup (alternatingFlip 2) k = (i,true) := by simp [k,group_at,hi]
    have hg' : horizontalChainGroup (alternatingFlip 2) k' = (j,true) := by simp [k',group_at,j,hj]
    obtain ⟨a,b,ha,hb,hr,hca,hcb⟩ := same_root_slots (p:=p) k
    exact ⟨b,a,j,hb.trans hg,ha.trans hg,hr.symm,by simpa [tailInnerJoin,hi,k] using hcb,
      hij,by simpa only [hg',hjoin,←hca] using hh⟩
  | true =>
    let j := nextIndex i
    have step : ∀ i : Fin 4, alternatingFlip 2 i = true →
        alternatingFlip 2 (nextIndex i) = false ∧ i ≠ nextIndex i := by decide
    obtain ⟨hj,hij⟩ := step i hi
    let k := finProdFinEquiv (i,Fin.last (n+1))
    have hh := (traceJoin_neighbors p (alternatingFlip 2) k).2
    have hg : horizontalChainGroup (alternatingFlip 2) k = (i,true) := by simp [k,group_at,hi]
    have hg' : horizontalChainGroup (alternatingFlip 2) (nextIndex k) = (j,true) := by
      simp [k,successor_last_copy,group_at,j,hj]
    obtain ⟨a,b,ha,hb,hr,hca,hcb⟩ := same_root_slots (p:=p) k
    exact ⟨a,b,j,ha.trans hg,hb.trans hg,hr,by simpa [tailInnerJoin,hi,k] using hca,
      hij,by simpa only [hg',←hcb] using hh⟩

private theorem slot_physical_pos {flip : Fin 4 → Bool} (h : recoveredPatternSector ts C flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (a : FourierSlotOccurrence (Shapes ts)) :
    0 < (physicalTable h (chainSlotGroup flip a) rs cs (rs (chainRow a)) (cs (chainColumn a))).val := by
  rw [physicalTable_on,chainTableDegree,Nat.card_congr (chainTableSlotEquiv ..)]
  apply Nat.card_pos_iff.mpr
  exact ⟨⟨⟨a,rfl,rfl,rfl⟩⟩,inferInstance⟩

variable {f : DerivationTree →₀ ℝ}

/-- At the head end of each tail a prescribed physical label occurs at the
boundary square or at a column incident to it. -/
theorem physical_tail_boundary_neighbor {a b : ℕ} (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (Shapes (fun k => (w k).val))}
    (h : recoveredPatternSector (fun k => (w k).val) C (alternatingFlip 2) p)
    (W : OverlapWickWitness p) (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (i : Fin 4) (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (hP : Finset.univ.map P = nativeRowPins (alternatingFlip 2) rs (i,false))
    (hQ : Finset.univ.map Q = nativeColPins (alternatingFlip 2) cs (i,false)) :
    HasBoundaryNeighborPin P Q (physicalTable h (i,false) rs cs) := by
  let flip := alternatingFlip 2
  let e := tailInnerJoin p flip i
  let F := physicalTable h (i,false) rs cs
  have he : isExteriorColumn F (cs e) := physical_tail_join_unit w h rs cs i
  have hem := tailInnerJoin_groups p flip i
  have colPin (t : Quotient p.circle) (ht : (i,false) ∈ nativeColGroups flip t)
      (hex : 3 ≤ (nativeColGroups flip t).card) : ∃ k, Q k = cs t := by
    have hm : cs t ∈ nativeColPins flip cs (i,false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [physicalColGroups_on]; exact ⟨ht,hex⟩⟩
    rw [←hQ] at hm
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hm
    exact ⟨k,hk⟩
  by_cases hreg : 3 ≤ (nativeColGroups flip e).card
  · obtain ⟨k,hk⟩ := colPin e hem.2 hreg
    have hpos : ∃ r, 0 < (F r (cs e)).val := by
      dsimp [isExteriorColumn] at he
      by_contra! hn
      simp [show ∀ r, (F r (cs e)).val = 0 from fun r => Nat.eq_zero_of_le_zero (hn r)] at he
    obtain ⟨r,hr⟩ := hpos
    exact ⟨cs e,r,he,hr,Or.inr ⟨k,hk ▸ hr⟩⟩
  obtain ⟨x,y,j,hx,hy,hrow,hxcol,hij,hj⟩ := head_boundary_slots (p:=p) i
  let s := chainRow (p:=p) x
  let t := chainColumn (p:=p) y
  have mateRow (v) : chainRow (p:=p) (W.mate v) = chainRow v := W.mate_square_class v
  have mateCol (v) : chainColumn (p:=p) (W.mate v) = chainColumn v := W.mate_circle_class v
  have mateGroup {v} (hv : chainSlotGroup flip v = (i,true)) : chainSlotGroup flip (W.mate v) ≠ (i,true) :=
    fun hh => recoveredPatternSector_mate_group_ne h W v (hh.trans hv.symm)
  have hmxcol := (slot_groups (p:=p) (flip:=flip) (W.mate x)).2
  rw [mateCol,hxcol] at hmxcol
  have hmx : chainSlotGroup flip (W.mate x) = (i,false) :=
    regular_partner (by omega : (nativeColGroups flip e).card ≤ 2) hem.1 hem.2 (by simp) hmxcol (mateGroup hx)
  change chainSlotGroup (alternatingFlip 2) (W.mate x) = (i,false) at hmx
  have hxe : 0 < (F (rs s) (cs e)).val := by
    simpa only [hmx,mateRow,mateCol,hxcol] using slot_physical_pos h rs cs (W.mate x)
  refine ⟨cs e,rs s,he,hxe,?_⟩
  have hxs := (slot_groups (p:=p) (flip:=flip) (W.mate x)).1
  change chainSlotGroup flip (W.mate x) = (i,false) at hmx
  rw [mateRow,hmx] at hxs
  by_cases hrs : 3 ≤ (nativeRowGroups flip s).card
  · have hm : rs s ∈ nativeRowPins flip rs (i,false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [physicalRowGroups_on]; exact ⟨hxs,hrs⟩⟩
    rw [←hP] at hm
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hm
    exact Or.inl ⟨k,hk⟩
  have hys := (slot_groups (p:=p) (flip:=flip) (W.mate y)).1
  have hhs := (slot_groups (p:=p) (flip:=flip) x).1
  rw [hx] at hhs
  rw [mateRow,hrow] at hys
  have hmy : chainSlotGroup flip (W.mate y) = (i,false) :=
    regular_partner (by omega : (nativeRowGroups flip s).card ≤ 2) hhs hxs (by simp) hys (mateGroup hy)
  have hyt := (slot_groups (p:=p) (flip:=flip) (W.mate y)).2
  have hht := (slot_groups (p:=p) (flip:=flip) y).2
  rw [mateCol,hmy] at hyt
  rw [hy] at hht
  have htriple : ({(i,true),(i,false),(j,true)} : Finset ProfileGroup) ⊆ nativeColGroups flip t :=
    Finset.insert_subset hht (Finset.insert_subset hyt (Finset.singleton_subset_iff.mpr hj))
  obtain ⟨k,hk⟩ := colPin t hyt (by simpa [hij] using Finset.card_le_card htriple)
  refine Or.inr ⟨k,?_⟩
  rw [hk]
  change chainSlotGroup (alternatingFlip 2) (W.mate y) = (i,false) at hmy
  simpa only [hmy,mateRow,mateCol,hrow] using slot_physical_pos h rs cs (W.mate y)

/-- One sorted profile places an exceptional pin next to the inner boundary in
every tail simultaneously. -/
theorem sorted_cover_with_tail_boundary_neighbors {N S : ℕ}
    (l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m)
    (W : OverlapWickWitness l.2.val.pattern) (z : ℕ)
    (hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern = z)
    (hs : ∀ t ∈ f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1 ≤ N) :
    ∃ Q : SortedSharedProfile z m d,
      (∀u, rowCount Q.2.2.1 u = rowCount (nativePinMembership (p:=l.2.val.pattern) (alternatingFlip 2)) u ∧
        colCount Q.2.2.1 u = colCount (nativePinMembership (p:=l.2.val.pattern) (alternatingFlip 2)) u) ∧
      TriplePins Q.2.2.1 ∧ ProfileFits N Q.toProfile (recoveredSectorTables l) ∧
      ∀ i, HasBoundaryNeighborPin (Q.2.2.1.rowPin Q.2.2.2.1.1.placement (i,false))
        (Q.2.2.1.colPin Q.2.2.2.1.2.placement (i,false)) (recoveredSectorTables l (i,false)) := by
  obtain ⟨w,⟨L,h⟩⟩ := l
  obtain ⟨⟨p,rs,cs⟩,hl⟩ := (traceClassLabelingEquiv _ d m).surjective L
  change p.ofClassLabels rs cs=L at hl
  subst L
  change recoveredPatternSector _ C (alternatingFlip 2) (p.ofClassLabels rs cs).pattern at h
  change OverlapWickWitness (p.ofClassLabels rs cs).pattern at W
  change dimensionDeficit _ (p.ofClassLabels rs cs).pattern=_ at hz
  rw [TraceOverlapPattern.ofClassLabels_pattern] at h W hz
  obtain ⟨Q,hcnt,hP,hQ,ht,hfit⟩ := native_class_sorted_shared_cover_both_pins w h W rs cs z hz hs hN
  refine ⟨Q,?_,ht,?_,?_⟩
  · change ∀u, rowCount Q.2.2.1 u = rowCount (nativePinMembership (p:=(p.ofClassLabels rs cs).pattern) (alternatingFlip 2)) u ∧
        colCount Q.2.2.1 u = colCount (nativePinMembership (p:=(p.ofClassLabels rs cs).pattern) (alternatingFlip 2)) u
    rwa [TraceOverlapPattern.ofClassLabels_pattern]
  · change ProfileFits N Q.toProfile (recoveredSectorTables (sectorFromClassLabels w h rs cs))
    rwa [recoveredSectorTables_eq_physical]
  · intro i
    change HasBoundaryNeighborPin _ _ (recoveredSectorTables (sectorFromClassLabels w h rs cs) (i,false))
    rw [recoveredSectorTables_eq_physical]
    exact physical_tail_boundary_neighbor w h W rs cs i _ _ (hP _) (hQ _)

end EllipsoidFitting.Graph.OriginalEstimatesProof
