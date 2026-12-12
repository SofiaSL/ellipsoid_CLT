import graph.offdiag.schur.endpoint.decoder_address_bound
import graph.offdiag.schur.endpoint.finite_recovery
import graph.offdiag.schur.endpoint.reduced_terminal_bound
import graph.multi.walk.clean.open_writer_boundary
import graph.finite.exceptional_count
import graph.mp.weighted_binomial_bound
import graph.vertical.root.pair.rank_metadata_dimension_room

/-!
# Terminal

This module collects the following parts, each in its own section:

- `terminal_normalized_count`
- `terminal_layer_sum`
- `terminal_pool_mass`: Scalar absorption of the ACTUAL endpoint count. The pool has the same terminal size and deficit as the raw layer; it is never frozen at an ancestor's resource.
- `terminal_weighted_finite_mass`
- `terminal_dimension_room`: Actual endpoint finite-surplus dimension room. The source surplus cap is finite and depends only on the original auxiliary degree.
-/

/-! ## `terminal_normalized_count` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {j d m N : ℕ} {l : Fin j → ℕ}

theorem endpointNoUnits_length_le_own_deficit
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hrows : physicalNoSingletonRows l P)
    (hn : MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P))
    (E : CleanRunLabels (endpointSourceDegree j) (endpointSourceAttachment j) l
      (multiWalkRawEquiv l P) N)
    (hz : ∀i,(endpointCleanState P E hrows).units i=0) :
    ((∑b,l b : ℕ) : ℤ) ≤
      12*endpointSectorTraceDeficit P S+9*(j : ℤ)+200*endpointPairSlack l P := by
  have ht := no_units_total_le_dirty_row_charge (endpointCleanState P E hrows) hz
  have hk : quotientContinuationCost
      (MultiWalkSource.rowSetoid (endpointSourceDegree j) (endpointSourceAttachment j)
        (endpointCleanState P E hrows).length (endpointCleanState P E hrows).raw)=
      quotientContinuationCost (rowSetoid P) := multiWalkRow_continuationCost_eq l P
  rw [hk] at ht
  have htZ : ((∑b,l b : ℕ) : ℤ) ≤
      2*(Nat.card (MultiWalkSource.DirtyEdge (endpointSourceDegree j) l
        (multiWalkRawEquiv l P)) : ℤ)+(j : ℤ)+
        3*(quotientContinuationCost (rowSetoid P) : ℤ) := by
    simp only [endpointCleanState,Fintype.card_fin] at ht
    exact_mod_cast ht
  have hd := endpointDirtyEdges_card_le_continuation_singletons_slack P S X
  have hs := endpointSingletonCircleClasses_card_le_twenty_slack_of_noLeading P S X hn
  have hl := endpointContinuation_le_deficit_singletons P S hrows
  omega

theorem endpointNoUnits_size_le_half_order_surplus
    (hj : 0 < j) (P : SchurEndpointRawPairing l) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hc : EverySchurEndpointGroupCrosses P)
    (hrows : physicalNoSingletonRows l P)
    (hn : MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P))
    (E : CleanRunLabels (endpointSourceDegree j) (endpointSourceAttachment j) l
      (multiWalkRawEquiv l P) N)
    (hz : ∀i,(endpointCleanState P E hrows).units i=0)
    (q u : ℕ) (hjq : j=2*q)
    (hΔ : endpointSectorTraceDeficit P S=(q : ℤ)+(u : ℤ)) :
    (∑b,l b)+j ≤16*j+412*u := by
  have ht := endpointNoUnits_length_le_own_deficit P S X hrows hn E hz
  have hc0 := endpointSectorTraceDeficit_twice_ge_blocks_add_pairSlack hj l P
    X.samples X.gram X.root X.preserving X.gram_distinct hc S
  have hjZ : (j : ℤ)=2*(q : ℤ) := by exact_mod_cast hjq
  push_cast at ht
  have hgoal : (((∑b,l b)+j : ℕ) : ℤ) ≤16*(j : ℤ)+412*(u : ℤ) := by
    push_cast
    omega
  exact_mod_cast hgoal

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {j N : ℕ}

/-- These are the literal original endpoint selectors, pulled back through
the checked original-color raw Equiv. No terminal-preservation hypothesis
is part of this definition. -/
def endpointWalkReducedPredicate (l : Fin j → ℕ) (S : Finset (Fin j))
    (d m q u : ℕ) (P : MultiWalkSource.RawPairing (endpointSourceDegree j) l) : Prop :=
  let Q := (multiWalkRawEquiv l).symm P
  Nonempty (NumericSectorLabels Q S d m) ∧
    MultiWalkSource.NoSingletonRows (endpointSourceDegree j)
      (endpointSourceAttachment j) l P ∧
    EverySchurEndpointGroupCrosses Q ∧
    MultiWalkSource.AllNoLeading (endpointSourceDegree j) l P ∧
    endpointSectorTraceDeficit Q S = (q : ℤ)+(u : ℤ)

abbrev EndpointCenteredReducedWalkLayer (l : Fin j → ℕ) (S : Finset (Fin j))
    (d m q u : ℕ) :=
  {P : MultiWalkSource.RawPairing (endpointSourceDegree j) l //
    endpointWalkReducedPredicate l S d m q u P}

noncomputable def endpointCenteredReducedWalkLayerEquiv
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u : ℕ) :
    EndpointCenteredReducedLayer l S d m q u ≃
      EndpointCenteredReducedWalkLayer l S d m q u :=
  Equiv.subtypeEquiv (multiWalkRawEquiv l) (by
    intro P
    change (Nonempty (NumericSectorLabels P S d m) ∧
      physicalNoSingletonRows l P ∧ EverySchurEndpointGroupCrosses P ∧
      MultiWalkSource.AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P) ∧
      endpointSectorTraceDeficit P S=(q : ℤ)+(u : ℤ)) ↔ _
    dsimp only [endpointWalkReducedPredicate]
    rw [Equiv.symm_apply_apply]
    constructor
    · rintro ⟨hn,hr,hc,hl,hd⟩
      exact ⟨hn,(multiWalk_noSingletonRows_iff l P).mpr hr,hc,hl,hd⟩
    · rintro ⟨hn,hr,hc,hl,hd⟩
      exact ⟨hn,(multiWalk_noSingletonRows_iff l P).mp hr,hc,hl,hd⟩)

abbrev EndpointFixedTerminalLayer (l : Fin j → ℕ) (S : Finset (Fin j))
    (d m q u N : ℕ) :=
  {T : {X : RawCleanUnitState (endpointSourceDegree j) (endpointSourceAttachment j) N //
      X.length=l} //
    (∀i,T.val.units i=0) ∧
      endpointWalkReducedPredicate l S d m q u (fixedLengthRaw l T)}

instance endpointFixedTerminalLayerFinite (l : Fin j → ℕ) (S : Finset (Fin j))
    (d m q u N : ℕ) : Finite (EndpointFixedTerminalLayer l S d m q u N) :=
  Finite.of_injective Subtype.val Subtype.val_injective

noncomputable local instance endpointTerminalWalkLayerFintype
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u : ℕ) :
    Fintype (EndpointCenteredReducedWalkLayer l S d m q u) := Fintype.ofFinite _

noncomputable local instance endpointTerminalWalkLabelsFintype
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u N : ℕ)
    (P : EndpointCenteredReducedWalkLayer l S d m q u) :
    Fintype (CleanRunLabels (endpointSourceDegree j) (endpointSourceAttachment j) l P.val N) :=
  Fintype.ofFinite _

/-- The raw object is the same original raw word read from the fixed
length State; the label is the SAME complete clean-run label. -/
noncomputable def endpointFixedTerminalCode
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u N : ℕ)
    (T : EndpointFixedTerminalLayer l S d m q u N) :
    ΣP : EndpointCenteredReducedWalkLayer l S d m q u,
      CleanRunLabels (endpointSourceDegree j) (endpointSourceAttachment j) l P.val N :=
  ⟨⟨fixedLengthRaw l T.val,T.property.2⟩,(fixedLengthDataEquiv l T.val).2.val⟩

private noncomputable def endpointFixedDataOfCode
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u N : ℕ)
    (C : ΣP : EndpointCenteredReducedWalkLayer l S d m q u,
      CleanRunLabels (endpointSourceDegree j) (endpointSourceAttachment j) l P.val N) :
    ΣP : MultiWalkSource.RawPairing (endpointSourceDegree j) l,
      {_E : CleanRunLabels (endpointSourceDegree j) (endpointSourceAttachment j) l P N //
        MultiWalkSource.NoSingletonRows (endpointSourceDegree j)
          (endpointSourceAttachment j) l P} :=
  ⟨C.1.val,C.2,C.1.property.2.1⟩

theorem endpointFixedTerminalCode_injective
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u N : ℕ) :
    Function.Injective (endpointFixedTerminalCode l S d m q u N) := by
  intro T U h
  apply Subtype.ext
  apply (fixedLengthDataEquiv l).injective
  have hh := congrArg (endpointFixedDataOfCode l S d m q u N) h
  exact hh

/-- At most ALL2^N*N! oriented labelings of each genuine original raw
word. No chosen orientation subfamily replaces the actual label fiber. -/
theorem endpointFixedTerminalLayer_card_le
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u N : ℕ) :
    Nat.card (EndpointFixedTerminalLayer l S d m q u N) ≤
      Nat.card (EndpointCenteredReducedLayer l S d m q u)*(2^N*N.factorial) := by
  have hi := Nat.card_le_card_of_injective (endpointFixedTerminalCode l S d m q u N)
    (endpointFixedTerminalCode_injective l S d m q u N)
  apply hi.trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑_P : EndpointCenteredReducedWalkLayer l S d m q u,2^N*N.factorial := by
      apply Finset.sum_le_sum
      intro P hP
      rw [cleanRunLabels_card_at]
      split_ifs <;> omega
    _ = Nat.card (EndpointCenteredReducedWalkLayer l S d m q u)*(2^N*N.factorial) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
        Nat.cast_id]
    _ = _ := by rw [←Nat.card_congr (endpointCenteredReducedWalkLayerEquiv l S d m q u)]

/-- The actual codec denominator is canceled ONCE. Terminality only
restricts the family; no assumption about universal terminal gate stability
is used in this normalized fixed-length bound. -/
theorem endpointFixedTerminalLayer_normalized_card_le_raw
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u N : ℕ) :
    (Nat.card (EndpointFixedTerminalLayer l S d m q u N) : ℝ)/
      (((2^N*N.factorial : ℕ) : ℝ)) ≤
        (Nat.card (EndpointCenteredReducedLayer l S d m q u) : ℝ) := by
  have hp : (0 : ℝ)<(((2^N*N.factorial : ℕ) : ℝ)) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by norm_num : 0<(2 : ℕ)) N) (Nat.factorial_pos N)
  apply (div_le_iff₀ hp).mpr
  exact_mod_cast endpointFixedTerminalLayer_card_le l S d m q u N

/-- The actual bounded raw recovery count now applies directly. No hseed,
source-count estimate, or terminal-normalization oracle occurs. -/
theorem endpointFixedTerminalLayer_normalized_card_le
    (l : Fin j → ℕ) (S : Finset (Fin j)) (d m q u N : ℕ)
    (hj : 0 < j) (hjq : j=2*q) :
    (Nat.card (EndpointFixedTerminalLayer l S d m q u N) : ℝ)/
      (((2^N*N.factorial : ℕ) : ℝ)) ≤
        (2^(399*((∑b,l b)+j))*(32*j)^j*
          (4*((∑b,l b)+j))^(j+322*u) : ℕ) := by
  apply (endpointFixedTerminalLayer_normalized_card_le_raw l S d m q u N).trans
  exact_mod_cast endpointCenteredReducedLayer_card_le l S d m q u hj hjq

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end

/-! ## `terminal_layer_sum` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open InitialWrapHermite MultiWalkSource BoundedProfile
open MultiWalkSource.RawCleanUnitState
variable {j N : ℕ}

abbrev EndpointTerminalLayer (S : Finset (Fin j)) (d m q u N : ℕ) :=
  {X : RawCleanUnitState (endpointSourceDegree j) (endpointSourceAttachment j) N //
    (∀i,X.units i=0) ∧ endpointWalkReducedPredicate X.length S d m q u X.raw}

/-- The zero-unit hypothesis is intrinsic terminality. Numerical support,
centering, NoLeading and delta are the SAME State's own original gates. -/
theorem endpointTerminalLayer_size_le
    (S : Finset (Fin j)) (d m q u N : ℕ) (hj : 0 < j) (hjq : j=2*q)
    (T : EndpointTerminalLayer S d m q u N) :
    (∑b,T.val.length b)+j ≤16*j+412*u := by
  let L := T.val.length
  let P := (multiWalkRawEquiv L).symm T.val.raw
  have hp : multiWalkRawEquiv L P=T.val.raw := (multiWalkRawEquiv L).apply_symm_apply _
  have hg := T.property.2
  change Nonempty (NumericSectorLabels P S d m) ∧
    MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j) L T.val.raw ∧
    EverySchurEndpointGroupCrosses P ∧
    MultiWalkSource.AllNoLeading (endpointSourceDegree j) L T.val.raw ∧
      endpointSectorTraceDeficit P S=(q : ℤ)+(u : ℤ) at hg
  let X := Classical.choice hg.1
  have hr : physicalNoSingletonRows L P := by
    apply (multiWalk_noSingletonRows_iff L P).mp
    rw [hp]
    exact hg.2.1
  have hn : MultiWalkSource.AllNoLeading (endpointSourceDegree j) L (multiWalkRawEquiv L P) := by
    rw [hp]
    exact hg.2.2.2.1
  let E := cleanRunLabelsRawEqEquiv (endpointSourceDegree j) (endpointSourceAttachment j)
    L hp.symm N T.val.labels
  have hz : ∀i,(endpointCleanState P E hr).units i=0 := by
    intro i
    change cleanRunUnits (endpointSourceDegree j) (endpointSourceAttachment j)
      L (multiWalkRawEquiv L P) E i=0
    exact (cleanRunUnits_rawEq (endpointSourceDegree j) (endpointSourceAttachment j)
      L hp.symm T.val.labels i).trans (T.property.1 i)
  exact endpointNoUnits_size_le_half_order_surplus hj P S X hg.2.2.1 hr hn E hz
    q u hjq hg.2.2.2.2

theorem endpointTerminalLayer_index_le
    (S : Finset (Fin j)) (d m q u N : ℕ) (hj : 0 < j) (hjq : j=2*q)
    (T : EndpointTerminalLayer S d m q u N) : N ≤16*j+412*u := by
  have hsize := endpointTerminalLayer_size_le S d m q u N hj hjq T
  have hn := cleanRunLabels_count (endpointSourceDegree j) (endpointSourceAttachment j)
    T.val.length T.val.raw T.val.labels
  have hc := twice_cleanRunCount_le_original_length (endpointSourceDegree j)
    (endpointSourceAttachment j) T.val.length T.val.raw
  omega

private noncomputable def endpointTerminalAtLength
    (S : Finset (Fin j)) (d m q u N : ℕ)
    (T : EndpointTerminalLayer S d m q u N) (L : Fin j → ℕ) (hL : T.val.length=L) :
    EndpointFixedTerminalLayer L S d m q u N := by
  rcases T with ⟨X,hX⟩
  cases X with
  | mk k P E hrows =>
    change k=L at hL
    cases hL
    exact ⟨⟨⟨L,P,E,hrows⟩,rfl⟩,hX⟩

private noncomputable def endpointFixedTerminalForgetLength
    (L : Fin j → ℕ) (S : Finset (Fin j)) (d m q u N : ℕ)
    (T : EndpointFixedTerminalLayer L S d m q u N) :
    EndpointTerminalLayer S d m q u N := by
  rcases T with ⟨⟨X,hL⟩,hX⟩
  cases X with
  | mk k P E hrows =>
    change k=L at hL
    cases hL
    exact ⟨⟨L,P,E,hrows⟩,hX⟩

/-- Actual terminal length decomposition, with its OWN proved size cap. -/
noncomputable def endpointTerminalLengthEquiv
    (S : Finset (Fin j)) (d m q u N : ℕ) (hj : 0 < j) (hjq : j=2*q) :
    EndpointTerminalLayer S d m q u N ≃
      ΣL : BoundedNatProfile (Fin j) (16*j+412*u-j),
        EndpointFixedTerminalLayer L.val S d m q u N where
  toFun T := ⟨⟨T.val.length,by
      have h := endpointTerminalLayer_size_le S d m q u N hj hjq T
      omega⟩,endpointTerminalAtLength S d m q u N T T.val.length rfl⟩
  invFun T := endpointFixedTerminalForgetLength T.1.val S d m q u N T.2
  left_inv T := by
    rcases T with ⟨X,hX⟩
    cases X with
    | mk k P E hrows => rfl
  right_inv T := by
    rcases T with ⟨⟨L,hbound⟩,⟨⟨X,hL⟩,hX⟩⟩
    cases X with
    | mk k P E hrows =>
      change k=L at hL
      cases hL
      rfl

theorem endpointTerminalLayer_finite
    (S : Finset (Fin j)) (d m q u N : ℕ) (hj : 0 < j) (hjq : j=2*q) :
    Finite (EndpointTerminalLayer S d m q u N) :=
  Finite.of_injective (endpointTerminalLengthEquiv S d m q u N hj hjq)
    (endpointTerminalLengthEquiv S d m q u N hj hjq).injective

private noncomputable instance endpointTerminalBoundedLengthsFintype (B : ℕ) :
    Fintype (BoundedNatProfile (Fin j) B) := Fintype.ofFinite _

private theorem endpointTerminalLengthProfile_card_le (B : ℕ) (hB : j ≤ B) :
    Nat.card (BoundedNatProfile (Fin j) (B-j)) ≤2^B := by
  apply (boundedNatProfile_card_le_choose (Fin j) (B-j)).trans
  have h := Nat.choose_le_two_pow (Fintype.card (Fin j)+(B-j)) (B-j)
  simpa only [Fintype.card_fin,Nat.add_sub_of_le hB] using h

private theorem endpointRawCount_mono_size (L : Fin j → ℕ) (B u : ℕ)
    (hL : (∑b,L b)+j ≤ B) :
    2^(399*((∑b,L b)+j))*(32*j)^j*(4*((∑b,L b)+j))^(j+322*u) ≤
      2^(399*B)*(32*j)^j*(4*B)^(j+322*u) := by
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 399 hL)))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hL) _)

/-- Actual complete fixed-N terminal count, with all length occurrences.
The normalization remains1/(2^N*N!), with no extra orientation charge. -/
theorem endpointTerminalLayer_normalized_card_le
    (S : Finset (Fin j)) (d m q u N : ℕ) (hj : 0 < j) (hjq : j=2*q) :
    (Nat.card (EndpointTerminalLayer S d m q u N) : ℝ)/
      (((2^N*N.factorial : ℕ) : ℝ)) ≤
        (2^(400*(16*j+412*u))*(32*j)^j*(4*(16*j+412*u))^(j+322*u) : ℕ) := by
  let B := 16*j+412*u
  let C := 2^(399*B)*(32*j)^j*(4*B)^(j+322*u)
  have hB : j ≤ B := by dsimp [B];omega
  have hc : Nat.card (EndpointTerminalLayer S d m q u N)=
      ∑L : BoundedNatProfile (Fin j) (B-j),
        Nat.card (EndpointFixedTerminalLayer L.val S d m q u N) := by
    rw [Nat.card_congr (endpointTerminalLengthEquiv S d m q u N hj hjq),Nat.card_sigma]
  have hr : (Nat.card (EndpointTerminalLayer S d m q u N) : ℝ)=
      ∑L : BoundedNatProfile (Fin j) (B-j),
        (Nat.card (EndpointFixedTerminalLayer L.val S d m q u N) : ℝ) := by exact_mod_cast hc
  rw [hr,Finset.sum_div]
  have hm : (∑L : BoundedNatProfile (Fin j) (B-j),
      (Nat.card (EndpointFixedTerminalLayer L.val S d m q u N) : ℝ)/
        (((2^N*N.factorial : ℕ) : ℝ))) ≤
      ∑_L : BoundedNatProfile (Fin j) (B-j),(C : ℝ) := by
    apply Finset.sum_le_sum
    intro L hL
    have hsize : (∑b,L.val b)+j ≤ B := by have hh:=L.property;omega
    apply (endpointFixedTerminalLayer_normalized_card_le L.val S d m q u N hj hjq).trans
    exact_mod_cast endpointRawCount_mono_size L.val B u hsize
  apply hm.trans
  have hcard := endpointTerminalLengthProfile_card_le (j:=j) B hB
  have hnat : Nat.card (BoundedNatProfile (Fin j) (B-j))*C ≤
      2^(400*B)*(32*j)^j*(4*B)^(j+322*u) := by
    calc
      _ ≤ 2^B*C := Nat.mul_le_mul_right _ hcard
      _ = _ := by
        dsimp [C]
        have hpow : (2 : ℕ)^B*2^(399*B)=2^(400*B) := by rw [←pow_add];congr 1;omega
        calc
          _ = (2^B*2^(399*B))*(32*j)^j*(4*B)^(j+322*u) := by ring
          _ = _ := by rw [hpow]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    Nat.cast_mul] using (show ((Nat.card (BoundedNatProfile (Fin j) (B-j))*C : ℕ) : ℝ) ≤
      (2^(400*B)*(32*j)^j*(4*B)^(j+322*u) : ℕ) by exact_mod_cast hnat)

private theorem endpointTerminal_succ_le_two_pow (B : ℕ) : B+1 ≤2^B := by
  induction B with
  | zero => norm_num
  | succ B ih => rw [pow_succ];omega

/-- All original sectors and every live run index are actual finite
carriers. This spends only a constant-to-size factor, preserving the
quadratic baseline j scale of the genuine raw count. -/
theorem endpointTerminalLayers_normalized_sum_le
    (d m q u : ℕ) (hj : 0 < j) (hjq : j=2*q) :
    (∑S : Finset (Fin j),∑n : Fin (16*j+412*u+1),
      (Nat.card (EndpointTerminalLayer S d m q u n.val) : ℝ)/
        (((2^n.val*n.val.factorial : ℕ) : ℝ))) ≤
      (2^(402*(16*j+412*u))*(32*j)^j*(4*(16*j+412*u))^(j+322*u) : ℕ) := by
  let B := 16*j+412*u
  let C := 2^(400*B)*(32*j)^j*(4*B)^(j+322*u)
  have hB : j ≤ B := by dsimp [B];omega
  have hs : (∑S : Finset (Fin j),∑n : Fin (B+1),
      (Nat.card (EndpointTerminalLayer S d m q u n.val) : ℝ)/
        (((2^n.val*n.val.factorial : ℕ) : ℝ))) ≤
      ∑_S : Finset (Fin j),∑_n : Fin (B+1),(C : ℝ) := by
    apply Finset.sum_le_sum
    intro S hS
    apply Finset.sum_le_sum
    intro n hn
    exact endpointTerminalLayer_normalized_card_le S d m q u n.val hj hjq
  apply hs.trans
  have hnat : 2^j*(B+1)*C ≤ 2^(402*B)*(32*j)^j*(4*B)^(j+322*u) := by
    calc
      _ ≤ 2^B*2^B*C := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hB) (endpointTerminal_succ_le_two_pow B))
      _ = _ := by
        dsimp [C]
        have hpow : (2 : ℕ)^B*2^B*2^(400*B)=2^(402*B) := by
          rw [←pow_add,←pow_add];congr 1;omega
        calc
          _ = (2^B*2^B*2^(400*B))*(32*j)^j*(4*B)^(j+322*u) := by ring
          _ = _ := by rw [hpow]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_finset,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc] using
      (show ((2^j*(B+1)*C : ℕ) : ℝ) ≤
        (2^(402*B)*(32*j)^j*(4*B)^(j+322*u) : ℕ) by exact_mod_cast hnat)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end

/-! ## `terminal_pool_mass` -/

section

/-! Scalar absorption of the ACTUAL endpoint count. The pool has the
same terminal size and deficit as the raw layer; it is never frozen at
an ancestor's resource. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open MPForcedRecurrence

noncomputable def endpointTerminalPool (j u : ℕ) : ℝ := (64*j+1648*u : ℕ)

private theorem endpoint_exp_twenty_six_le : Real.exp 26 ≤ (2 : ℝ)^40 := by
  have hl : (26 : ℝ) ≤ 40*Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc
    _ ≤ Real.exp (40*Real.log 2) := Real.exp_le_exp.mpr hl
    _ = _ := by
      rw [show (40 : ℝ)*Real.log 2=(40 : ℕ)*Real.log 2 by norm_num,
        Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ)<2)]

/-- The baseline j addresses cost a fixed constant per actual excess.
There is no additional j-power per excess. -/
theorem endpointTerminalPool_baseline_power_le (j u : ℕ) (hj : 0< j) :
    (endpointTerminalPool j u)^j ≤
      (endpointTerminalPool j 0)^j*(2 : ℝ)^(40*u) := by
  let V := endpointTerminalPool j 0
  let x : ℝ := 1648*(u : ℝ)/V
  have hV : 0< V := by dsimp [V,endpointTerminalPool]; positivity
  have hx : 0≤ x := by dsimp [x]; positivity
  have hpool : endpointTerminalPool j u=V*(1+x) := by
    have hform : endpointTerminalPool j u=V+1648*(u : ℝ) := by
      dsimp [V,endpointTerminalPool]
      push_cast
      ring
    rw [hform]
    change V+1648*(u : ℝ)=V*(1+1648*(u : ℝ)/V)
    field_simp [hV.ne']
  have hc : 1648*(j : ℝ)≤26*V := by
    dsimp [V,endpointTerminalPool]
    push_cast
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ)≤(j : ℝ))]
  have hscale : (j : ℝ)*x ≤ 26*(u : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg u)
    dsimp [x]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hV).mpr
    nlinarith only [hh]
  have he : (1+x)^j≤ Real.exp (26*(u : ℝ)) := by
    calc
      _ ≤ (Real.exp x)^j := pow_le_pow_left₀ (by linarith)
        (by simpa only [add_comm] using Real.add_one_le_exp x) _
      _ = Real.exp ((j : ℝ)*x) := (Real.exp_nat_mul x j).symm
      _ ≤ _ := Real.exp_le_exp.mpr hscale
  have hp : Real.exp (26*(u : ℝ))≤(2 : ℝ)^(40*u) := by
    calc
      _ = (Real.exp 26)^u := by
        rw [show (26 : ℝ)*(u : ℝ)=(u : ℝ)*26 by ring,Real.exp_nat_mul]
      _ ≤ ((2 : ℝ)^40)^u :=
        pow_le_pow_left₀ (Real.exp_nonneg _) endpoint_exp_twenty_six_le u
      _ = _ := (pow_mul _ _ _).symm
  rw [hpool,mul_pow]
  exact mul_le_mul_of_nonneg_left (he.trans hp) (pow_nonneg hV.le _)

/-- Arithmetic form of the terminal count. M permits the fixed number
of genuine sector/length factors to be included before this absorption. -/
theorem endpointTerminal_alphabet_pool_bound (M j N u : ℕ) (hj : 0< j)
    (hsize : N≤16*j+412*u) :
    (2 : ℝ)^(M*N)*(32*(j : ℝ))^j*(4*(N : ℝ))^(j+322*u) ≤
      ((2 : ℝ)^(16*M+11)*(j : ℝ)^2)^j *
        ((2 : ℝ)^(412*M+40)*(endpointTerminalPool j u)^322)^u := by
  have he : M*N≤16*M*j+412*M*u := by
    nlinarith only [Nat.mul_le_mul_left M hsize]
  have hk : 4*(N : ℝ)≤ endpointTerminalPool j u := by
    unfold endpointTerminalPool
    exact_mod_cast (show 4*N≤64*j+1648*u by omega)
  have hp (v : ℕ) : 0≤ endpointTerminalPool j v := by unfold endpointTerminalPool; positivity
  have hb := endpointTerminalPool_baseline_power_le j u hj
  have hbase : (2 : ℝ)^(16*M*j)*(32*(j : ℝ))^j*(endpointTerminalPool j 0)^j =
      ((2 : ℝ)^(16*M+11)*(j : ℝ)^2)^j := by
    have h0 : endpointTerminalPool j 0=64*(j : ℝ) := by simp [endpointTerminalPool]
    rw [h0,pow_mul,←mul_pow,←mul_pow]
    congr 1
    rw [pow_add,show (2 : ℝ)^11=32*64 by norm_num]
    ring
  calc
    _ ≤ (2 : ℝ)^(16*M*j+412*M*u)*(32*(j : ℝ))^j*
        (endpointTerminalPool j u)^(j+322*u) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) he) (by positivity)
      · exact pow_le_pow_left₀ (by positivity) hk _
      · positivity
      · positivity
    _ = (2 : ℝ)^(16*M*j+412*M*u)*(32*(j : ℝ))^j*
        ((endpointTerminalPool j u)^j*(endpointTerminalPool j u)^(322*u)) := by
      rw [pow_add (endpointTerminalPool j u)]
    _ ≤ (2 : ℝ)^(16*M*j+412*M*u)*(32*(j : ℝ))^j*
        (((endpointTerminalPool j 0)^j*(2 : ℝ)^(40*u))*(endpointTerminalPool j u)^(322*u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (pow_nonneg (hp u) _))
        (by positivity)
    _ = ((2 : ℝ)^(16*M*j)*(32*(j : ℝ))^j*(endpointTerminalPool j 0)^j)*
        (((2 : ℝ)^(412*M*u)*(2 : ℝ)^(40*u))*(endpointTerminalPool j u)^(322*u)) := by
      rw [pow_add]
      ring
    _ = _ := by
      rw [hbase,←pow_add,show 412*M*u+40*u=(412*M+40)*u by ring,
        pow_mul,pow_mul,←mul_pow]

/-- This is the real numerical-support layer from the finite original-P
encoder, with only an explicit terminal size condition added. -/
theorem endpointCenteredReducedLayer_card_le_pool {j : ℕ} (l : Fin j→ℕ)
    (S : Finset (Fin j)) (d m q u : ℕ) (hj : 0< j) (hjq : j=2*q)
    (hsize : (∑b,l b)+j≤16*j+412*u) :
    (Nat.card (EndpointCenteredReducedLayer l S d m q u) : ℝ) ≤
      ((2 : ℝ)^6395*(j : ℝ)^2)^j *
        ((2 : ℝ)^164428*(endpointTerminalPool j u)^322)^u := by
  have hc := endpointCenteredReducedLayer_card_le l S d m q u hj hjq
  have hcR : (Nat.card (EndpointCenteredReducedLayer l S d m q u) : ℝ) ≤
      (2 : ℝ)^(399*((∑b,l b)+j))*(32*(j : ℝ))^j*
        (4*(((∑b,l b)+j : ℕ) : ℝ))^(j+322*u) := by exact_mod_cast hc
  have hpool := endpointTerminal_alphabet_pool_bound 399 j ((∑b,l b)+j) u hj hsize
  exact hcR.trans (by simpa using hpool)

/-- The complete finite surplus sum is geometric after bounding the
pool on its actual finite domain. No infinite growing-pool estimate is used. -/
theorem endpointTerminalPool_finite_mass_le_two (M j E : ℕ) (hj : 0< j)
    {d : ℝ} (hd : 0< d)
    (hsmall : (2 : ℝ)^(412*M+40)*(endpointTerminalPool j E)^322/d≤1/2) :
    (∑u : Fin (E+1),(2 : ℝ)^(412*M*u.val)*
      (endpointTerminalPool j u.val)^(j+322*u.val)/d^u.val) ≤
      2*(endpointTerminalPool j 0)^j := by
  let r : ℝ := (2 : ℝ)^(412*M+40)*(endpointTerminalPool j E)^322/d
  have hp (v : ℕ) : 0≤ endpointTerminalPool j v := by unfold endpointTerminalPool; positivity
  have hr : 0≤ r := by dsimp [r]; positivity
  have hpoint (u : Fin (E+1)) :
      (2 : ℝ)^(412*M*u.val)*(endpointTerminalPool j u.val)^(j+322*u.val)/d^u.val ≤
      (endpointTerminalPool j 0)^j*r^u.val := by
    have hu : u.val≤ E := Nat.le_of_lt_succ u.isLt
    have hpool : endpointTerminalPool j u.val≤ endpointTerminalPool j E := by
      unfold endpointTerminalPool
      exact_mod_cast (show 64*j+1648*u.val≤64*j+1648*E by omega)
    have hb := endpointTerminalPool_baseline_power_le j u.val hj
    have hp0 := hp 0
    have hpu := hp u.val
    calc
      _ = (2 : ℝ)^(412*M*u.val)*(endpointTerminalPool j u.val)^j*
          (endpointTerminalPool j u.val)^(322*u.val)/d^u.val := by rw [pow_add]; ring
      _ ≤ (2 : ℝ)^(412*M*u.val)*
          ((endpointTerminalPool j 0)^j*(2 : ℝ)^(40*u.val))*
          (endpointTerminalPool j E)^(322*u.val)/d^u.val := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hd.le _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
          (pow_le_pow_left₀ (hp u.val) hpool _) (by positivity) (by positivity)
      _ = _ := by
        dsimp [r]
        have heq : (412*M+40)*u.val=412*M*u.val+40*u.val := by ring
        rw [div_pow,mul_pow,←pow_mul,←pow_mul,heq,pow_add]
        ring
  have hgeom : (∑u : Fin (E+1),r^u.val)≤2 := by
    rw [Fin.sum_univ_eq_sum_range]
    have hr2 : r ≤ 1/2 := hsmall
    clear_value r
    clear hsmall
    have hg := finite_geometric_mass_le hr (lt_of_le_of_lt hr2 (by norm_num))
      (Finset.range (E+1))
    have hi := inv_anti₀ (by norm_num : (0 : ℝ)<1/2)
      (show (1/2 : ℝ)≤1-r by linarith)
    norm_num at hi
    exact hg.trans hi
  calc
    _ ≤ ∑u : Fin (E+1),(endpointTerminalPool j 0)^j*r^u.val :=
      Finset.sum_le_sum (fun u _ => hpoint u)
    _ = (endpointTerminalPool j 0)^j*(∑u : Fin (E+1),r^u.val) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (endpointTerminalPool j 0)^j*2 :=
      mul_le_mul_of_nonneg_left hgeom (pow_nonneg (hp 0) _)
    _ = _ := by ring

/-- The full alphabet count, summed over its actual finite surplus range.
This retains the baseline quadratic j scale after all constant-to-size
sector/length enumeration factors have been included in M. -/
theorem endpointTerminal_alphabet_finite_mass_le_two (M j E : ℕ) (hj : 0< j)
    {d : ℝ} (hd : 0< d)
    (hsmall : (2 : ℝ)^(412*M+40)*(endpointTerminalPool j E)^322/d≤1/2) :
    (∑u : Fin (E+1),(2 : ℝ)^(M*(16*j+412*u.val))*(32*(j : ℝ))^j*
      (4*(((16*j+412*u.val : ℕ) : ℝ)))^(j+322*u.val)/d^u.val) ≤
      2*((2 : ℝ)^(16*M+11)*(j : ℝ)^2)^j := by
  let C : ℝ := (2 : ℝ)^(16*M*j)*(32*(j : ℝ))^j
  have hpoint (u : Fin (E+1)) :
      (2 : ℝ)^(M*(16*j+412*u.val))*(32*(j : ℝ))^j*
        (4*(((16*j+412*u.val : ℕ) : ℝ)))^(j+322*u.val)/d^u.val =
      C*((2 : ℝ)^(412*M*u.val)*(endpointTerminalPool j u.val)^(j+322*u.val)/d^u.val) := by
    have he : M*(16*j+412*u.val)=16*M*j+412*M*u.val := by ring
    have hp : 4*(((16*j+412*u.val : ℕ) : ℝ))=endpointTerminalPool j u.val := by
      unfold endpointTerminalPool
      push_cast
      ring
    rw [he,hp,pow_add]
    dsimp [C]
    ring
  have hbase : C*(endpointTerminalPool j 0)^j=
      ((2 : ℝ)^(16*M+11)*(j : ℝ)^2)^j := by
    have h0 : endpointTerminalPool j 0=64*(j : ℝ) := by simp [endpointTerminalPool]
    dsimp [C]
    rw [h0,pow_mul,←mul_pow,←mul_pow]
    congr 1
    rw [pow_add,show (2 : ℝ)^11=32*64 by norm_num]
    ring
  calc
    _ = C*(∑u : Fin (E+1),(2 : ℝ)^(412*M*u.val)*
        (endpointTerminalPool j u.val)^(j+322*u.val)/d^u.val) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => hpoint u)
    _ ≤ C*(2*(endpointTerminalPool j 0)^j) :=
      mul_le_mul_of_nonneg_left (endpointTerminalPool_finite_mass_le_two M j E hj hd hsmall)
        (by dsimp [C]; positivity)
    _ = 2*(C*(endpointTerminalPool j 0)^j) := by ring
    _ = _ := by rw [hbase]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end

/-! ## `terminal_weighted_finite_mass` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
variable {j : ℕ}

/-- Count the actual terminal layers with an explicit per-size analytic
weight. The numerical signed root-response kernel must be bounded by that
weight separately; no such analytic claim is an assumption of this count. -/
theorem endpointTerminal_weighted_finite_mass_le_two
    (A d m q E : ℕ) (hj : 0 < j) (hjq : j=2*q) (hd : 0 < (d : ℝ))
    (hsmall : (2 : ℝ)^(412*(402+A)+40)*
      (endpointTerminalPool j E)^322/(d : ℝ) ≤ 1/2) :
    (∑u : Fin (E+1),
      (2 : ℝ)^(A*(16*j+412*u.val))*
        (∑S : Finset (Fin j),∑n : Fin (16*j+412*u.val+1),
          (Nat.card (EndpointTerminalLayer S d m q u.val n.val) : ℝ)/
            (((2^n.val*n.val.factorial : ℕ) : ℝ)))/(d : ℝ)^u.val) ≤
      2*((2 : ℝ)^(16*(402+A)+11)*(j : ℝ)^2)^j := by
  have hpoint (u : Fin (E+1)) :
      (2 : ℝ)^(A*(16*j+412*u.val))*
        (∑S : Finset (Fin j),∑n : Fin (16*j+412*u.val+1),
          (Nat.card (EndpointTerminalLayer S d m q u.val n.val) : ℝ)/
            (((2^n.val*n.val.factorial : ℕ) : ℝ)))/(d : ℝ)^u.val ≤
      (2 : ℝ)^((402+A)*(16*j+412*u.val))*(32*(j : ℝ))^j*
        (4*(((16*j+412*u.val : ℕ) : ℝ)))^(j+322*u.val)/(d : ℝ)^u.val := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hd.le _)
    have hc := endpointTerminalLayers_normalized_sum_le d m q u.val hj hjq
    have hcR : (∑S : Finset (Fin j),∑n : Fin (16*j+412*u.val+1),
        (Nat.card (EndpointTerminalLayer S d m q u.val n.val) : ℝ)/
          (((2^n.val*n.val.factorial : ℕ) : ℝ))) ≤
        (2 : ℝ)^(402*(16*j+412*u.val))*(32*(j : ℝ))^j*
          (4*(((16*j+412*u.val : ℕ) : ℝ)))^(j+322*u.val) := by
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hc
    have hp : (2 : ℝ)^(A*(16*j+412*u.val))*2^(402*(16*j+412*u.val))=
        2^((402+A)*(16*j+412*u.val)) := by
      rw [←pow_add]
      congr 1
      ring
    calc
      _ ≤ (2 : ℝ)^(A*(16*j+412*u.val))*
          (2^(402*(16*j+412*u.val))*(32*(j : ℝ))^j*
            (4*(((16*j+412*u.val : ℕ) : ℝ)))^(j+322*u.val)) :=
        mul_le_mul_of_nonneg_left hcR (pow_nonneg (by norm_num) _)
      _ = (2^(A*(16*j+412*u.val))*2^(402*(16*j+412*u.val)))*
          (32*(j : ℝ))^j*(4*(((16*j+412*u.val : ℕ) : ℝ)))^(j+322*u.val) := by ring
      _ = _ := by rw [hp]
  calc
    _ ≤ ∑u : Fin (E+1),(2 : ℝ)^((402+A)*(16*j+412*u.val))*(32*(j : ℝ))^j*
        (4*(((16*j+412*u.val : ℕ) : ℝ)))^(j+322*u.val)/(d : ℝ)^u.val :=
      Finset.sum_le_sum (fun u _ => hpoint u)
    _ ≤ _ := endpointTerminal_alphabet_finite_mass_le_two (402+A) j E hj hd hsmall

/-- The proposed actual protected-root analytic envelope costs2^(17B).
This corollary only sums that explicit envelope over the actual count. -/
theorem endpointTerminal_root_weighted_finite_mass_le_two
    (d m q E : ℕ) (hj : 0 < j) (hjq : j=2*q) (hd : 0 < (d : ℝ))
    (hsmall : (2 : ℝ)^172668*(endpointTerminalPool j E)^322/(d : ℝ) ≤ 1/2) :
    (∑u : Fin (E+1),
      (2 : ℝ)^(17*(16*j+412*u.val))*
        (∑S : Finset (Fin j),∑n : Fin (16*j+412*u.val+1),
          (Nat.card (EndpointTerminalLayer S d m q u.val n.val) : ℝ)/
            (((2^n.val*n.val.factorial : ℕ) : ℝ)))/(d : ℝ)^u.val) ≤
      2*((2 : ℝ)^6715*(j : ℝ)^2)^j := by
  have hrow : 412*(402+17)+40=172668 := by decide
  have hbase : 16*(402+17)+11=6715 := by decide
  have hh := endpointTerminal_weighted_finite_mass_le_two 17 d m q E hj hjq hd
    (by simpa only [hrow] using hsmall)
  simpa only [hbase] using hh

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end

/-! ## `terminal_dimension_room` -/

section

/-! Actual endpoint finite-surplus dimension room. The source surplus
cap is finite and depends only on the original auxiliary degree. -/
open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder
open EllipsoidFitting.Quantitative MPInverse

noncomputable def endpointTerminalLogConstant (C0 : ℝ) : ℝ :=13312+13184*C0

theorem endpointTerminalPool_le_log_power {L C0 : ℝ} (hL : 1≤ L) (_hC0 : 0≤ C0)
    {q M E : ℕ} (hq : (q : ℝ)≤ L^3) (hM : (M : ℝ)≤ C0*L)
    (hE : E≤8*q*(M+1)) :
    endpointTerminalPool (2*q) E≤ endpointTerminalLogConstant C0*L^4 := by
  have hL0 : 0≤ L := by linarith
  have hq4 : (q : ℝ)≤ L^4 := hq.trans (pow_le_pow_right₀ hL (by omega))
  have hqM := mul_le_mul hq hM (Nat.cast_nonneg M) (pow_nonneg hL0 3)
  have hqMlog : (q : ℝ)*(M : ℝ)≤ C0*L^4 := by
    calc
      _ ≤ L^3*(C0*L) := hqM
      _ = _ := by ring
  have hEr : (E : ℝ)≤8*(q : ℝ)*((M : ℝ)+1) := by exact_mod_cast hE
  unfold endpointTerminalPool endpointTerminalLogConstant
  push_cast
  nlinarith only [hEr,hq4,hqMlog]

/-- Uniform smallness on every genuine finite original surplus cap.
No size assertion about an unrestricted or nonterminal raw family occurs. -/
theorem eventually_endpointTerminalPool_ratio_small (A : ℕ) (ε κ : ℝ) (hκ : 0≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv E : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)≤ Real.log (d : ℝ) →
      E≤8*sharpenedTraceOrder ε d*(mpLongInverseCap κ d N+1) →
      (2 : ℝ)^(412*A+40)*(endpointTerminalPool (2*sharpenedTraceOrder ε d) E)^322/
        (d : ℝ)≤1/2 := by
  let C0 : ℝ :=κ+2
  let C : ℝ :=endpointTerminalLogConstant C0
  have hs := (((Real.isLittleO_pow_log_id_atTop (n:=1288)).const_mul_left
    (2*(2 : ℝ)^(412*A+40)*C^322)).comp_tendsto tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop,1≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hq := (sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one
  filter_upwards [hs,hl,hq,eventually_ge_atTop (1 : ℕ)] with d hs hl hq hd N Dv E hbudget hE
  have hdR : (0 : ℝ)≤ d :=Nat.cast_nonneg d
  have hdpos : (0 : ℝ)< d :=by exact_mod_cast (show 0< d by omega)
  have hlog0 : 0≤ Real.log (d : ℝ) :=by linarith
  have hdim : 2*(2 : ℝ)^(412*A+40)*C^322*Real.log (d : ℝ)^1288≤(d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hdR] using hs)
  have hqb : (sharpenedTraceOrder ε d : ℝ)≤ Real.log (d : ℝ)^3 :=by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hlog0 3),one_mul] using hq
  have hMlog :=mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hpool :=endpointTerminalPool_le_log_power (C0:=C0) hl
    (by dsimp only [C0];linarith) hqb hMlog hE
  have hp0 : 0≤ endpointTerminalPool (2*sharpenedTraceOrder ε d) E :=by
    unfold endpointTerminalPool
    positivity
  have hpow :=pow_le_pow_left₀ hp0 hpool 322
  have hpaid : 2*(2 : ℝ)^(412*A+40)*(endpointTerminalPool (2*sharpenedTraceOrder ε d) E)^322≤ d :=by
    calc
      _ ≤ (2*(2 : ℝ)^(412*A+40))*(C*Real.log (d : ℝ)^4)^322 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2*(2 : ℝ)^(412*A+40)*C^322*Real.log (d : ℝ)^1288 :=by ring
      _ ≤ d :=hdim
  apply (div_le_iff₀ hdpos).mpr
  nlinarith only [hpaid]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointRowDecoder

end
