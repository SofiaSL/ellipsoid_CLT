import roadmap.critical_escape_join_table

/-! # The second exterior column of a recovered tail

The outer end of one oriented tail coincides with the outer end of its
neighbor across a tail–tail trace join. The common quotient label has Fourier
degree one in both tails. Within each tail this label is distinct from the
head–tail join, by injectivity of the assembled word's circle labeling. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision CorePhysical HorizontalPins
  _root_.EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments BipartiteShape FramedShape
open private placed_column_total regular_column_total from roadmap.critical_boundary_columns
open private successor_last_copy from roadmap.critical_escape_boundary_incidence
open private orientedCircleEquiv_block orientedCircleEquiv_val sigma_fin_eq from graph.recovered

variable {n d m : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}

private noncomputable abbrev orientedTailRight {ts : Fin (4*(n+2)) → DerivationTree}
    (flip : Fin 4 → Bool) (i : Fin 4) : HorizontalCopyCircle ts flip i :=
  ⟨(Fin.last n).succ,(horizontalTailShapes ts flip i (Fin.last n)).toShape.right⟩

/-- The quotient circle at the outer end of the assembled tail. -/
noncomputable def tailOuterJoin {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (i : Fin 4) : Quotient p.circle :=
  Quotient.mk p.circle (horizontalCopyCircleEquiv ts flip ⟨i,orientedTailRight flip i⟩)

theorem tailOuterJoin_mem {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (i : Fin 4) :
    (i,false) ∈ nativeColGroups flip (tailOuterJoin p flip i) := by
  apply (mem_vertexGroups ..).mpr
  refine ⟨_,rfl,?_⟩
  rw [horizontalCopyCircle_group]
  simp

private theorem outer_chronological {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) (i : Fin 4) :
    tailOuterJoin p flip i = if flip i then
      Quotient.mk p.circle ⟨finProdFinEquiv (i,(0 : Fin (n+2))), (Shapes ts _).left⟩
    else Quotient.mk p.circle ⟨finProdFinEquiv (i,Fin.last (n+1)),(Shapes ts _).right⟩ := by
  let a := orientedTailRight (ts:=ts) flip i
  have hb : (horizontalCopyCircleEquiv ts flip ⟨i,a⟩).1 =
      finProdFinEquiv (i,if flip i then 0 else Fin.last (n+1)) := by
    change finProdFinEquiv (i,((orientedCircleEquiv _ (flip i)) a).1) = _
    rw [orientedCircleEquiv_block]
    cases hi : flip i <;> simp [a,Fin.succ_last]
  have hv : (horizontalCopyCircleEquiv ts flip ⟨i,a⟩).2.val = if flip i then 0 else 1 := by
    change ((recoveredFactorIso ts flip i _).circle ((orientedCircleEquiv _ (flip i)) a).2).val = _
    rw [recoveredFactorIso_circle_val,orientedCircleEquiv_val]
    cases hi : flip i <;> rfl
  cases hi : flip i <;> simp only [hi,Bool.false_eq_true,ite_false,ite_true] at hb hv ⊢ <;>
    exact congrArg (Quotient.mk p.circle) (sigma_fin_eq hb hv)

/-- Consecutive forward and reversed copies use the very same outer tail column. -/
theorem tailOuterJoin_next {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin 4) (hi : flip i = false)
    (hj : flip (nextIndex i) = true) :
    tailOuterJoin p flip i = tailOuterJoin p flip (nextIndex i) := by
  rw [outer_chronological,outer_chronological,hi,hj]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  let k := finProdFinEquiv (i,Fin.last (n+1))
  exact (Quotient.sound (p.trace_boundary k)).trans
    (congrArg (Quotient.mk p.circle) (sigma_fin_eq (successor_last_copy n i) rfl))

private theorem labeled_outer_join_value (l : HorizontalLabeledSector (n:=n) f C flip d m) (i : Fin 4) :
    let z := (labeledSectorGroups l i).2
    z.2.2 (wordShape z.1).right = l.2.val.circle
      (horizontalCopyCircleEquiv (fun a => (l.1 a).val) flip ⟨i,orientedTailRight flip i⟩) := by
  let ts := fun a => (l.1 a).val
  let P := recoveredGroupPair l.2 i
  let a := orientedTailRight (ts:=ts) flip i
  have h := nativeLabels_circle_value ts (horizontalSourceShape ts flip) (horizontalTailShapes ts flip)
    flip (recoveredFactorIso ts flip) i l.2.val a
  rw [←recoveredGroupPair_original] at h
  exact (chainCircleLabels_last n (horizontalTailShapes ts flip i) P.rightCircle).symm.trans h

/-- In class labels, the outer endpoint is a second degree-one Fourier column. -/
theorem physical_tail_outer_join (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (Shapes (fun a => (w a).val))}
    (h : recoveredPatternSector (fun a => (w a).val) C flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) (i : Fin 4) :
    tailInnerJoin p flip i ≠ tailOuterJoin p flip i ∧
    (∑ r, ((physicalTable h (i,false) rs cs) r (cs (tailOuterJoin p flip i))).val) = 1 := by
  let l := sectorFromClassLabels w h rs cs
  let z := (labeledSectorGroups l i).2
  let A := chain (List.ofFn (fun j => Cactus.encode (z.1 j).val))
  have hleft := labeled_tail_join_value l i
  have hright := labeled_outer_join_value l i
  change z.2.2 A.toShape.right = cs (tailOuterJoin p flip i) at hright
  have hl : z.2.2 A.toShape.left = cs (tailInnerJoin p flip i) := by
    rw [inner_join_eq_oriented_head]
    exact hleft
  constructor
  · intro he
    exact A.boundary_distinct (z.2.2.injective (hl.trans ((congrArg cs he).trans hright.symm)))
  · have hreg : A.RegularColumns := chain_regularColumns (by
      intro he
      have := congrArg List.length he
      simp at this) (by intro v hv; obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hv; exact Cactus.encode_regularColumns _)
    have H : (∑r, ((recoveredSectorTables l (i,false)) r (z.2.2 A.toShape.right)).val) = 1 :=
      (placed_column_total A.toShape (TerminalChain.word_fourier_geometry (Nat.succ_pos n) z.1).1
        z.2.1 z.2.2 A.toShape.right).trans ((regular_column_total A hreg A.toShape.right).trans (by rfl))
    rw [hright] at H
    change (∑ r, ((recoveredSectorTables (sectorFromClassLabels w h rs cs) _) r _).val) = 1 at H
    rwa [recoveredSectorTables_eq_physical] at H

/-- At least one of the two outermost columns of the tail belongs to three native groups. -/
def TailEndpointPinned {ts : Fin (4*(n+2)) → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (flip : Fin 4 → Bool) (i : Fin 4) : Prop :=
  TailJoinPinned p flip i ∨ 3 ≤ (nativeColGroups flip (tailOuterJoin p flip i)).card

/-- An exceptional join shared by adjacent tails provides an endpoint pin in each. -/
theorem shared_outer_join_pins {ts : Fin (4*(n+2)) → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (i : Fin 4) (hi : flip i = false) (hj : flip (nextIndex i) = true)
    (hp : 3 ≤ (nativeColGroups flip (tailOuterJoin p flip i)).card) :
    TailEndpointPinned p flip i ∧ TailEndpointPinned p flip (nextIndex i) :=
  ⟨Or.inr hp,Or.inr ((tailOuterJoin_next p i hi hj) ▸ hp)⟩

/-- Number of exceptional endpoint columns, with both ends of a tail counted. -/
noncomputable def tailEndpointCount {ts : Fin (4*(n+2)) → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (flip : Fin 4 → Bool) (i : Fin 4) : ℕ :=
  (if TailJoinPinned p flip i then 1 else 0) + (if 3 ≤ (nativeColGroups flip (tailOuterJoin p flip i)).card then 1 else 0)

/-- Sorting preserves each exceptional boundary as a separate unit-degree pin.
When both endpoints of a tail are exceptional, the two pins are distinct. -/
theorem sorted_cover_with_tail_endpoint_count {N S : ℕ} (l : HorizontalLabeledSector (n:=n) f C flip d m)
    (W : OverlapWickWitness l.2.val.pattern) (z : ℕ)
    (hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern = z)
    (hs : ∀ t ∈ f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1 ≤ N) :
    ∃ Q : SortedSharedProfile z m d, (∀u, rowCount Q.2.2.1 u = rowCount (nativePinMembership (p:=l.2.val.pattern) flip) u ∧
      colCount Q.2.2.1 u = colCount (nativePinMembership (p:=l.2.val.pattern) flip) u) ∧ TriplePins Q.2.2.1 ∧
      ProfileFits N Q.toProfile (recoveredSectorTables l) ∧
      ∀ i, tailEndpointCount l.2.val.pattern flip i ≤
        (Finset.univ.filter (fun k =>
          (∑ r, ((recoveredSectorTables l (i,false)) r ((Q.2.2.1.colPin Q.2.2.2.1.2.placement (i,false)) k)).val)=1)).card := by
  obtain ⟨w,⟨L,h⟩⟩ := l
  obtain ⟨⟨p,rs,cs⟩,hl⟩ := (traceClassLabelingEquiv _ d m).surjective L
  change p.ofClassLabels rs cs=L at hl
  subst L
  change recoveredPatternSector _ C flip (p.ofClassLabels rs cs).pattern at h
  change OverlapWickWitness (p.ofClassLabels rs cs).pattern at W
  change dimensionDeficit _ (p.ofClassLabels rs cs).pattern=_ at hz
  rw [TraceOverlapPattern.ofClassLabels_pattern] at h W hz
  obtain ⟨Q,hcnt,hpin,ht,hfit⟩ := native_class_sorted_shared_cover_pins w h W rs cs z hz hs hN
  refine ⟨Q,?_,ht,?_,?_⟩
  · change ∀u, rowCount Q.2.2.1 u = rowCount (nativePinMembership (p:=(p.ofClassLabels rs cs).pattern) flip) u ∧
        colCount Q.2.2.1 u = colCount (nativePinMembership (p:=(p.ofClassLabels rs cs).pattern) flip) u
    rwa [TraceOverlapPattern.ofClassLabels_pattern]
  · change ProfileFits N Q.toProfile (recoveredSectorTables (sectorFromClassLabels w h rs cs))
    rwa [recoveredSectorTables_eq_physical]
  · intro i
    let pc := Q.2.2.1.colPin Q.2.2.2.1.2.placement (i,false)
    let U := Finset.univ.filter fun k => (∑r, ((physicalTable h (i,false) rs cs) r (pc k)).val) = 1
    change tailEndpointCount (p.ofClassLabels rs cs).pattern flip i ≤
      (Finset.univ.filter (fun k => (∑r, ((recoveredSectorTables (sectorFromClassLabels w h rs cs) (i,false)) r (pc k)).val)=1)).card
    rw [TraceOverlapPattern.ofClassLabels_pattern, recoveredSectorTables_eq_physical]
    change tailEndpointCount p flip i ≤ U.card
    have locate (t : Quotient p.circle) (hm : (i,false) ∈ nativeColGroups flip t)
        (he : 3 ≤ (nativeColGroups flip t).card)
        (hu : (∑r,((physicalTable h (i,false) rs cs) r (cs t)).val)=1) :
        ∃k∈U, pc k = cs t := by
      have hmem : cs t ∈ nativeColPins flip cs (i,false) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [physicalColGroups_on]
        exact ⟨hm,he⟩
      rw [←hpin (i,false)] at hmem
      obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hmem
      change pc k = cs t at hk
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.symm ▸ hu⟩,hk⟩
    have ho := physical_tail_outer_join w h rs cs i
    by_cases h₁ : TailJoinPinned p flip i
    · obtain ⟨k,hk,hl⟩ := locate _ (tailInnerJoin_groups p flip i).2 h₁ (physical_tail_join_unit w h rs cs i)
      by_cases h₂ : 3 ≤ (nativeColGroups flip (tailOuterJoin p flip i)).card
      · obtain ⟨j,hj,hr⟩ := locate _ (tailOuterJoin_mem p flip i) h₂ ho.2
        have hkj : k ≠ j := fun he => ho.1 (cs.injective (hl.symm.trans ((congrArg pc he).trans hr)))
        have hcard : 1 < U.card := Finset.one_lt_card.mpr ⟨k,hk,j,hj,hkj⟩
        simp only [tailEndpointCount,ite_eq_left h₁,ite_eq_left h₂]
        omega
      · have hcard : 0 < U.card := Finset.card_pos.mpr ⟨k,hk⟩
        simp only [tailEndpointCount,ite_eq_left h₁,ite_eq_right h₂]
        omega
    · by_cases h₂ : 3 ≤ (nativeColGroups flip (tailOuterJoin p flip i)).card
      · obtain ⟨j,hj,_⟩ := locate _ (tailOuterJoin_mem p flip i) h₂ ho.2
        have hcard : 0 < U.card := Finset.card_pos.mpr ⟨j,hj⟩
        simp only [tailEndpointCount,ite_eq_right h₁,ite_eq_left h₂]
        omega
      · simp [tailEndpointCount,h₁,h₂]

/-- The sorted profile simultaneously retains a prescribed unit column in every tail
whose inner or outer endpoint is exceptional. -/
theorem sorted_cover_with_tail_endpoints {N S : ℕ} (l : HorizontalLabeledSector (n:=n) f C flip d m)
    (W : OverlapWickWitness l.2.val.pattern) (z : ℕ)
    (hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern = z)
    (hs : ∀ t ∈ f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1 ≤ N) :
    ∃ Q : SortedSharedProfile z m d, (∀u, rowCount Q.2.2.1 u = rowCount (nativePinMembership (p:=l.2.val.pattern) flip) u ∧
      colCount Q.2.2.1 u = colCount (nativePinMembership (p:=l.2.val.pattern) flip) u) ∧ TriplePins Q.2.2.1 ∧
      ProfileFits N Q.toProfile (recoveredSectorTables l) ∧
      ∀ i, TailEndpointPinned l.2.val.pattern flip i →
        ∃ k, (∑ r, ((recoveredSectorTables l (i,false)) r ((Q.2.2.1.colPin Q.2.2.2.1.2.placement (i,false)) k)).val) = 1 := by
  obtain ⟨Q,hcnt,ht,hfit,he⟩ := sorted_cover_with_tail_endpoint_count l W z hz hs hN
  refine ⟨Q,hcnt,ht,hfit,?_⟩
  intro i hi
  have hpos : 0 < tailEndpointCount l.2.val.pattern flip i := by
    rcases hi with hi | hi <;> unfold tailEndpointCount <;> simp [hi]
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (hpos.trans_le (he i))
  exact ⟨k,(Finset.mem_filter.mp hk).2⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof
