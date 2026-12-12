import graph.offdiag.gram.two.trace_flat_physical_matchings
import graph.offdiag.schur.endpoint.decoder_address_bound
import graph.offdiag.gram.two.trace_native_crossing_count
import graph.offdiag.gram.two.trace_flat_dirty_resource
import graph.multi.walk.clean.full_signed_family
import graph.wick.matching_edge_chart

/-!
# Trace flat terminal alphabet bound

This module collects the following parts, each in its own section:

- `trace_flat_singleton_circles`
- `trace_flat_terminal_resource`
- `trace_flat_terminal_normalized_count`
- `trace_flat_terminal_alphabet_bound`
-/

/-! ## `trace_flat_singleton_circles` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof MatchingEdges MatchingFiber
open StationaryGramSource.LeadingInterval
variable {d m : ℕ}

private theorem two_eq_or_rev (u v : Fin 2) : u=v ∨ u=v.rev := by
  fin_cases u <;> fin_cases v <;> decide

/-- A physical circle has exactly two original slots, including a
protected source circle. Singleton support forces their literal pairing. -/
theorem nativeSingletonCircle_selfMate (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (c : NativeCircle l)
    (h1 : (quotientPhysicalSupport (fullCircleSetoid l P) (Quotient.mk _ c)).card=1)
    (t : Fin 2) :
    P.val (nativeCircleSlotEquiv l (c,t))=nativeCircleSlotEquiv l (c,t.rev) := by
  let z := nativeCircleSlotEquiv l (c,t)
  have hc : nativeSlotCircle l (P.val z)=c := by
    apply (quotientPhysicalSupport_card_one_iff (fullCircleSetoid l P) c).mp h1
    have h := fullCircleSetoid_mate l P z
    change (fullCircleSetoid l P).r (nativeSlotCircle l (P.val z)) (nativeSlotCircle l z) at h
    simpa only [z,nativeCircleSlotEquiv_circle] using h
  obtain ⟨⟨a,v⟩,hv⟩ := (nativeCircleSlotEquiv l).surjective (P.val z)
  have ha : a=c := by
    rw [←hv,nativeCircleSlotEquiv_circle] at hc
    exact hc
  subst a
  have hvt : v  ≠  t := by
    intro h
    subst v
    exact (nativeRawSlotMatching l P).property.2 z hv.symm
  have hvr : v=t.rev := by
    rcases two_eq_or_rev v t with h|h
    · exact False.elim (hvt h)
    · exact h
  exact hv.symm.trans (congrArg (fun s => nativeCircleSlotEquiv l (c,s)) hvr)

theorem nativeNoLeading_no_path_loop (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (hn : MultiWalkSource.AllNoLeading sourceDegree l P) (a : MultiWalkSource.Edge l) :
    ¬∀u t : Fin 2,P.val (MultiWalkSource.gramSlot sourceDegree l a u t)=
      MultiWalkSource.gramSlot sourceDegree l a u t.rev := by
  intro hm
  have h := MultiWalkSource.singleEdge_intrinsicLeading_of_selfmates sourceDegree l P a hm
  exact hn a.1 (singleEdgeSite a.2) h

/-- A singleton path circle cannot hide in a four-slot PT component:
commutation fills its other port and produces the actual forbidden loop. -/
theorem nativeSingletonPathCircle_slot_mem_largePairSlots
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m)
    (hn : MultiWalkSource.AllNoLeading sourceDegree l P)
    (a : MultiWalkSource.Edge l) (u : Fin 2)
    (h1 : (quotientPhysicalSupport (fullCircleSetoid l P)
      (Quotient.mk _ (.inr ⟨a.1,(a.2,u)⟩))).card=1) :
    MultiWalkSource.gramSlot sourceDegree l a u 0 ∈
      largePairSlots (nativeRawSlotMatching l P) (nativeAngularMatching l) := by
  by_contra hlarge
  have hm : P.val (MultiWalkSource.gramSlot sourceDegree l a u 0)=
      MultiWalkSource.gramSlot sourceDegree l a u 1 := by
    have h := nativeSingletonCircle_selfMate l P (.inr ⟨a.1,(a.2,u)⟩) h1 0
    change P.val (MultiWalkSource.gramSlot sourceDegree l a u 0)=
      MultiWalkSource.gramSlot sourceDegree l a u (0 : Fin 2).rev at h
    simpa only [show (0 : Fin 2).rev=1 by decide] using h
  have hc := pairMatchings_commute_of_not_mem_largePairSlots
    (nativeRawSlotMatching l P) (nativeAngularMatching l) (nativeRaw_ne_angular l P L)
    (MultiWalkSource.gramSlot sourceDegree l a u 0) hlarge
  change P.val ((nativeAngularMatching l).val (MultiWalkSource.gramSlot sourceDegree l a u 0))=
    (nativeAngularMatching l).val (P.val (MultiWalkSource.gramSlot sourceDegree l a u 0)) at hc
  rw [nativeAngularMatching_gramSlot,hm,nativeAngularMatching_gramSlot] at hc
  have hfirst (v : Fin 2) : P.val (MultiWalkSource.gramSlot sourceDegree l a v 0)=
      MultiWalkSource.gramSlot sourceDegree l a v 1 := by
    rcases two_eq_or_rev v u with h|h
    · subst v
      exact hm
    · rw [h]
      exact hc
  apply nativeNoLeading_no_path_loop l P hn a
  intro v t
  fin_cases t
  · change P.val (MultiWalkSource.gramSlot sourceDegree l a v 0)=
      MultiWalkSource.gramSlot sourceDegree l a v 1
    exact hfirst v
  · change P.val (MultiWalkSource.gramSlot sourceDegree l a v 1)=
      MultiWalkSource.gramSlot sourceDegree l a v 0
    have hh := congrArg P.val (hfirst v)
    rw [P.property.1] at hh
    exact hh.symm

abbrev NativeSingletonCircleClass (l : Fin 2  →  ℕ) (P : NativeRaw l) :=
  {q // q ∈ quotientSingletonClasses (fullCircleSetoid l P)}

private def singletonCircleFaultUnderlying (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    SourceCircle ⊕ {z // z ∈ largePairSlots (nativeRawSlotMatching l P) (nativeAngularMatching l)}  →  NativeCircle l
  | .inl c => .inl c
  | .inr z => nativeSlotCircle l z.val

private theorem singletonCircleFaultWitness
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m)
    (hn : MultiWalkSource.AllNoLeading sourceDegree l P)
    (q : NativeSingletonCircleClass l P) :
    ∃ z : SourceCircle ⊕ {z // z ∈ largePairSlots (nativeRawSlotMatching l P) (nativeAngularMatching l)},
      Quotient.mk (fullCircleSetoid l P) (singletonCircleFaultUnderlying l P z)=q.val := by
  have hs : (quotientPhysicalSupport (fullCircleSetoid l P) q.val).card=1 :=
    (Finset.mem_filter.mp q.property).2
  cases hc : q.val.out with
  | inl c =>
    refine ⟨Sum.inl c,?_⟩
    change Quotient.mk (fullCircleSetoid l P) (.inl c)=q.val
    rw [←hc]
    exact Quotient.out_eq q.val
  | inr c =>
    rcases c with ⟨b,e,u⟩
    have h1 : (quotientPhysicalSupport (fullCircleSetoid l P)
        (Quotient.mk _ (.inr ⟨b,(e,u)⟩))).card=1 := by
      rw [←hc,Quotient.out_eq]
      exact hs
    refine ⟨Sum.inr ⟨MultiWalkSource.gramSlot sourceDegree l ⟨b,e⟩ u 0,
      nativeSingletonPathCircle_slot_mem_largePairSlots l P L hn ⟨b,e⟩ u h1⟩,?_⟩
    change Quotient.mk (fullCircleSetoid l P)
      (nativeSlotCircle l (MultiWalkSource.gramSlot sourceDegree l ⟨b,e⟩ u 0))=q.val
    have hcircle : nativeSlotCircle l (MultiWalkSource.gramSlot sourceDegree l ⟨b,e⟩ u 0)=
        (.inr ⟨b,(e,u)⟩ : NativeCircle l) := by
      fin_cases u <;> rfl
    rw [hcircle,←hc]
    exact Quotient.out_eq q.val

private noncomputable def singletonCircleFaultCode
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m)
    (hn : MultiWalkSource.AllNoLeading sourceDegree l P)
    (q : NativeSingletonCircleClass l P) :
    SourceCircle ⊕ {z // z ∈ largePairSlots (nativeRawSlotMatching l P) (nativeAngularMatching l)} :=
  Classical.choose (singletonCircleFaultWitness l P L hn q)

private theorem singletonCircleFaultCode_class
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m)
    (hn : MultiWalkSource.AllNoLeading sourceDegree l P)
    (q : NativeSingletonCircleClass l P) :
    Quotient.mk (fullCircleSetoid l P)
      (singletonCircleFaultUnderlying l P (singletonCircleFaultCode l P L hn q))=q.val :=
  Classical.choose_spec (singletonCircleFaultWitness l P L hn q)

/-- Actual singleton classes are encoded either by one of the four
protected circles or by their own literal original large PT slot. -/
theorem nativeSingletonCircleClasses_card_le_four_add_largePairSlots
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m)
    (hn : MultiWalkSource.AllNoLeading sourceDegree l P) :
    (quotientSingletonClasses (fullCircleSetoid l P)).card  ≤ 
      4+(largePairSlots (nativeRawSlotMatching l P) (nativeAngularMatching l)).card := by
  have hi : Function.Injective (singletonCircleFaultCode l P L hn) := by
    intro q r h
    apply Subtype.ext
    exact (singletonCircleFaultCode_class l P L hn q).symm.trans
      ((congrArg (fun x => Quotient.mk (fullCircleSetoid l P)
        (singletonCircleFaultUnderlying l P x)) h).trans
          (singletonCircleFaultCode_class l P L hn r))
  have h := Nat.card_le_card_of_injective (singletonCircleFaultCode l P L hn) hi
  simpa only [NativeSingletonCircleClass,Nat.card_sum,SourceCircle,Nat.card_prod,Nat.card_fin,
    Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe] using h

theorem nativeSingletonCircleClasses_card_le_four_add_twenty_slack
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m)
    (hn : MultiWalkSource.AllNoLeading sourceDegree l P) :
    ((quotientSingletonClasses (fullCircleSetoid l P)).card : ℤ)  ≤ 
      4+20*nativePairSlack l P := by
  have h := nativeSingletonCircleClasses_card_le_four_add_largePairSlots l P L hn
  have hL := nativeLargePairSlots_card_le_twenty_slack l P L
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_flat_terminal_resource` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof
open MultiWalkSource.RawCleanUnitState
variable {d m N : ℕ}

noncomputable def nativeCleanState (l : Fin 2  →  ℕ) (P : NativeRaw l)
    (E : MultiWalkSource.CleanRunLabels sourceDegree sourceAttachment l P N)
    (hrows : MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P) :
    MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N where
  length := l
  raw := P
  labels := E
  rows := hrows

/-- Full native raw charge: protected-circle4 cancels the exact ledger4.
There is no free source-size, walk length or framed-shape term. -/
theorem native_cleanStream_terminal_size_le_deficit_slack
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m)
    (hrows : MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P)
    (hn : MultiWalkSource.AllNoLeading sourceDegree l P)
    (E : MultiWalkSource.CleanRunLabels sourceDegree sourceAttachment l P N) :
    ((∑b,(cleanStreamEquiv (nativeCleanState l P E hrows)).1.val.length b : ℕ) : ℤ)  ≤ 
      12*nativeDimensionDeficit l P+26+200*nativePairSlack l P := by
  have ht := cleanStreamEquiv_terminal_size_le_original_charge (nativeCleanState l P E hrows)
  have htZ : ((∑b,(cleanStreamEquiv (nativeCleanState l P E hrows)).1.val.length b : ℕ) : ℤ)  ≤ 
      2*(Nat.card (MultiWalkSource.DirtyEdge sourceDegree l P) : ℤ)+2+
        3*(quotientContinuationCost (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P) : ℤ) := by
    simp only [nativeCleanState,Fintype.card_fin] at ht
    exact_mod_cast ht
  have hd := nativeDirtyEdges_card_le_continuation_singletons_slack l P L
  have hs := nativeSingletonCircleClasses_card_le_four_add_twenty_slack l P L hn
  have hl := nativeContinuation_ledger_noSingletonRows l P hrows
  have hr : 0  ≤  (quotientContinuationCost
      (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P) : ℤ) := by exact_mod_cast Nat.zero_le _
  omega

/-- The whole-component estimate is the true two-cyclic-copy bound2;
no unsupported cross-copy half-order gain is inserted. -/
theorem native_cleanStream_terminal_size_le_deficit
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m)
    (hrows : MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P)
    (hn : MultiWalkSource.AllNoLeading sourceDegree l P)
    (E : MultiWalkSource.CleanRunLabels sourceDegree sourceAttachment l P N) :
    ((∑b,(cleanStreamEquiv (nativeCleanState l P E hrows)).1.val.length b : ℕ) : ℤ)  ≤ 
      212*nativeDimensionDeficit l P+426 := by
  have ht := native_cleanStream_terminal_size_le_deficit_slack l P L hrows hn E
  have he := nativePairSlack_le_deficit_add_two l P
  omega

/-- Actual proper crossing fibers admit a deficit-only total terminal
edge budget. The TWO original protected edges remain in this total. -/
theorem native_cleanStream_terminal_total_le_six_forty_deficit
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (L : ProperNumericLabels l P d m)
    (hrows : MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P)
    (hn : MultiWalkSource.AllNoLeading sourceDegree l P)
    (E : MultiWalkSource.CleanRunLabels sourceDegree sourceAttachment l P N)
    (hcross : ∃z : NativeSlots l,nativeFactorCopy l z.1=0 ∧ nativeFactorCopy l (P.val z).1=1) :
    ((2+∑b,(cleanStreamEquiv (nativeCleanState l P E hrows)).1.val.length b : ℕ) : ℤ)  ≤ 
      640*nativeDimensionDeficit l P := by
  obtain ⟨z,hz,hm⟩ := hcross
  have hpos := nativeDimensionDeficit_ge_one_of_numeric_crossing l (fun b => Fin.last (l b)) P L z hz hm
  have ht := native_cleanStream_terminal_size_le_deficit l P L hrows hn E
  simp only [Nat.cast_add,Nat.cast_ofNat]
  omega

/-- The OWN raw resource of any genuine terminal State. This direct
no-units estimate avoids asserting an external canonical classification
or applying the size cap to arbitrary nonterminal raw layer members. -/
theorem native_terminal_total_le_six_forty_deficit
    (X : MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N)
    (hz : ∀i,X.units i=0)
    (L : ProperNumericLabels X.length X.raw d m)
    (hn : MultiWalkSource.AllNoLeading sourceDegree X.length X.raw)
    (hcross : ∃z : NativeSlots X.length,nativeFactorCopy X.length z.1=0 ∧
      nativeFactorCopy X.length (X.raw.val z).1=1) :
    ((2+∑b,X.length b : ℕ) : ℤ)  ≤  640*nativeDimensionDeficit X.length X.raw := by
  have ht := no_units_total_le_dirty_row_charge X hz
  have htZ : ((∑b,X.length b : ℕ) : ℤ)  ≤ 
      2*(Nat.card (MultiWalkSource.DirtyEdge sourceDegree X.length X.raw) : ℤ)+2+
        3*(quotientContinuationCost
          (MultiWalkSource.rowSetoid sourceDegree sourceAttachment X.length X.raw) : ℤ) := by
    simp only [Fintype.card_fin] at ht
    exact_mod_cast ht
  have hd := nativeDirtyEdges_card_le_continuation_singletons_slack X.length X.raw L
  have hs := nativeSingletonCircleClasses_card_le_four_add_twenty_slack X.length X.raw L hn
  have hl := nativeContinuation_ledger_noSingletonRows X.length X.raw X.rows
  have hr : 0  ≤  (quotientContinuationCost
      (MultiWalkSource.rowSetoid sourceDegree sourceAttachment X.length X.raw) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  have he := nativePairSlack_le_deficit_add_two X.length X.raw
  obtain ⟨z,hz0,hz1⟩ := hcross
  have hpos := nativeDimensionDeficit_ge_one_of_numeric_crossing X.length
    (fun b => Fin.last (X.length b)) X.raw L z hz0 hz1
  simp only [Nat.cast_add,Nat.cast_ofNat]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_flat_terminal_normalized_count` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof
open MultiWalkSource.RawCleanUnitState
variable {d m δ N B : ℕ}

noncomputable def nativeTerminalGate (δ d m : ℕ)
    (X : MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N) : Prop :=
  (∀i,X.units i=0) ∧ Nonempty (ProperNumericLabels X.length X.raw d m) ∧
    MultiWalkSource.AllNoLeading sourceDegree X.length X.raw ∧
    (∃z : NativeSlots X.length,nativeFactorCopy X.length z.1=0 ∧
      nativeFactorCopy X.length (X.raw.val z).1=1) ∧
    nativeDimensionDeficit X.length X.raw=(δ : ℤ)

abbrev NativeTerminalLayer (δ N d m : ℕ) :=
  {X : MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N // nativeTerminalGate δ d m X}

theorem nativeTerminalLayer_own_size (T : NativeTerminalLayer δ N d m) :
    2+∑b,T.val.length b  ≤  640*δ := by
  rcases T.property with ⟨hz,⟨L⟩,hn,hcross,hδ⟩
  have h := native_terminal_total_le_six_forty_deficit T.val hz L hn hcross
  rw [hδ] at h
  exact_mod_cast h

theorem nativeTerminalLayer_positive_deficit (T : NativeTerminalLayer δ N d m) : 0 < δ := by
  have h := nativeTerminalLayer_own_size T
  omega

theorem nativeTerminalLayer_twice_run_bound (T : NativeTerminalLayer δ N d m) :
    2*N  ≤  ∑b,T.val.length b := by
  have hN := MultiWalkSource.cleanRunLabels_count sourceDegree sourceAttachment
    T.val.length T.val.raw T.val.labels
  have h := MultiWalkSource.twice_cleanRunCount_le_original_length
    sourceDegree sourceAttachment T.val.length T.val.raw
  rw [←hN] at h
  exact h

theorem nativeTerminalLayer_run_bound (T : NativeTerminalLayer δ N d m) : N  ≤  640*δ := by
  have hs := nativeTerminalLayer_own_size T
  have hr := nativeTerminalLayer_twice_run_bound T
  omega

theorem nativeTerminalLayer_isEmpty_of_large_run (hN : 640*δ < N) :
    IsEmpty (NativeTerminalLayer δ N d m) :=
  ⟨fun T => (not_le_of_gt hN) (nativeTerminalLayer_run_bound T)⟩

theorem nativeTerminalLayer_zero_isEmpty : IsEmpty (NativeTerminalLayer 0 N d m) :=
  ⟨fun T => Nat.not_lt_zero _ (nativeTerminalLayer_positive_deficit T)⟩

abbrev NativeTerminalLengthBox (B : ℕ) :=
  {l : Fin 2  →  ℕ // l 0+l 1+2  ≤  B}

private def nativeLengthBoxCode (l : NativeTerminalLengthBox B) : Fin 2  →  Fin (B+1) :=
  fun b => ⟨l.val b,by
    have h:=l.property
    fin_cases b
    · change l.val 0 < B+1
      omega
    · change l.val 1 < B+1
      omega⟩
private theorem nativeLengthBoxCode_injective : Function.Injective (nativeLengthBoxCode (B:=B)) := by
  intro l k h
  apply Subtype.ext
  funext b
  exact congrArg Fin.val (congrFun h b)

instance nativeTerminalLengthBoxFinite (B : ℕ) : Finite (NativeTerminalLengthBox B) :=
  Finite.of_injective nativeLengthBoxCode nativeLengthBoxCode_injective

noncomputable local instance nativeTerminalLengthBoxFintype (B : ℕ) : Fintype (NativeTerminalLengthBox B) :=
  Fintype.ofFinite _

theorem nativeTerminalLengthBox_card_le (B : ℕ) :
    Nat.card (NativeTerminalLengthBox B)  ≤  (B+1)^2 := by
  have h := Nat.card_le_card_of_injective (nativeLengthBoxCode (B:=B)) nativeLengthBoxCode_injective
  simpa only [Nat.card_fun,Nat.card_fin] using h

private noncomputable def nativeTerminalLengthDataCode (T : NativeTerminalLayer δ N d m) :
    Σl : NativeTerminalLengthBox (640*δ),
      {X : MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N // X.length=l.val} :=
  ⟨⟨T.val.length,by
      have h:=nativeTerminalLayer_own_size T
      simpa only [Fin.sum_univ_two,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h⟩,
    ⟨T.val,rfl⟩⟩

private def nativeTerminalStateOfCode
    (C : Σl : NativeTerminalLengthBox (640*δ),
      {X : MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N // X.length=l.val}) :
    MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N := C.2.val

private theorem nativeTerminalLengthDataCode_injective :
    Function.Injective (nativeTerminalLengthDataCode (δ:=δ) (N:=N) (d:=d) (m:=m)) := by
  intro T U h
  apply Subtype.ext
  exact congrArg nativeTerminalStateOfCode h

instance nativeTerminalLayerFinite (δ N d m : ℕ) : Finite (NativeTerminalLayer δ N d m) :=
  Finite.of_injective nativeTerminalLengthDataCode nativeTerminalLengthDataCode_injective

abbrev NativeTerminalFamily (δ d m : ℕ) := ΣN : ℕ,NativeTerminalLayer δ N d m

noncomputable def nativeTerminalFamilyBoundedEquiv :
    NativeTerminalFamily δ d m ≃ Σn : Fin (640*δ+1),NativeTerminalLayer δ n.val d m where
  toFun T := ⟨⟨T.1,by have h:=nativeTerminalLayer_run_bound T.2; omega⟩,T.2⟩
  invFun T := ⟨T.1.val,T.2⟩
  left_inv T := rfl
  right_inv T := by rcases T with ⟨⟨N,hN⟩,T⟩; rfl

instance nativeTerminalFamilyFinite (δ d m : ℕ) : Finite (NativeTerminalFamily δ d m) :=
  Finite.of_equiv _ nativeTerminalFamilyBoundedEquiv.symm

abbrev NativeFixedTerminalLayer (l : Fin 2  →  ℕ) (δ N d m : ℕ) :=
  {T : NativeTerminalLayer δ N d m // T.val.length=l}

private def nativeFixedTerminalForget (l : Fin 2  →  ℕ)
    (T : NativeFixedTerminalLayer l δ N d m) :
    {X : MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N // X.length=l} :=
  ⟨T.val.val,T.property⟩

private theorem nativeFixedTerminalForget_injective (l : Fin 2  →  ℕ) :
    Function.Injective (nativeFixedTerminalForget (δ:=δ) (N:=N) (d:=d) (m:=m) l) := by
  intro T U h
  apply Subtype.ext
  apply Subtype.ext
  have hh := congrArg (fun V :
    {X : MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N // X.length=l} => V.val) h
  exact hh

noncomputable local instance nativeCountRawFintype (l : Fin 2  →  ℕ) : Fintype (NativeRaw l) := Fintype.ofFinite _
noncomputable local instance nativeCountFixedStateFintype (l : Fin 2  →  ℕ) (N : ℕ) :
    Fintype {X : MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N // X.length=l} := Fintype.ofFinite _
noncomputable local instance nativeCountFixedTerminalFintype (l : Fin 2  →  ℕ) (δ N d m : ℕ) :
    Fintype (NativeFixedTerminalLayer l δ N d m) := Fintype.ofFinite _

/-- The actual terminal restriction injects into the SAME all-label State
fiber. The exact all-label multiplicity is used, not estimated twice. -/
theorem nativeFixedTerminal_normalized_card_le_slice (l : Fin 2  →  ℕ) (δ N d m : ℕ) :
    (Nat.card (NativeFixedTerminalLayer l δ N d m) : ℝ)/((2^N*N.factorial : ℕ) : ℝ)  ≤ 
      ∑P : NativeRaw l,if MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P ∧
        MultiWalkSource.cleanRunCount sourceDegree sourceAttachment l P=N then (1 : ℝ) else 0 := by
  have hp : (0 : ℝ) < ((2^N*N.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) N) (Nat.factorial_pos N)
  have hi := Nat.card_le_card_of_injective (nativeFixedTerminalForget (δ:=δ) (N:=N) (d:=d) (m:=m) l)
    (nativeFixedTerminalForget_injective l)
  have hc : (Nat.card (NativeFixedTerminalLayer l δ N d m) : ℝ)  ≤ 
      (Nat.card {X : MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N // X.length=l} : ℝ) := by
    exact_mod_cast hi
  have hs := sum_fixedLengthRaw_labels (r:=sourceDegree) (α:=sourceAttachment) (N:=N) l
    (fun _ => (1 : ℝ))
  have hcard : (Nat.card {X : MultiWalkSource.RawCleanUnitState sourceDegree sourceAttachment N // X.length=l} : ℝ)=
      ((2^N*N.factorial : ℕ) : ℝ)*
      ∑P : NativeRaw l,if MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P ∧
        MultiWalkSource.cleanRunCount sourceDegree sourceAttachment l P=N then (1 : ℝ) else 0 := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,←Nat.card_eq_fintype_card] using hs
  rw [hcard] at hc
  apply (div_le_iff₀ hp).mpr
  simpa only [mul_comm] using hc

/-- Summing ALL run indices costs no additional factor: every raw word
has labels at exactly its computed cleanRunCount. -/
theorem nativeFixedTerminal_sum_normalized_card_le_raw (l : Fin 2  →  ℕ) (δ d m B : ℕ) :
    (∑n : Fin (B+1),(Nat.card (NativeFixedTerminalLayer l δ n.val d m) : ℝ)/
      ((2^n.val*n.val.factorial : ℕ) : ℝ))  ≤  (Nat.card (NativeRaw l) : ℝ) := by
  calc
    _  ≤  ∑n : Fin (B+1),∑P : NativeRaw l,
        if MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P ∧
          MultiWalkSource.cleanRunCount sourceDegree sourceAttachment l P=n.val then (1 : ℝ) else 0 :=
      Finset.sum_le_sum (fun n _ => nativeFixedTerminal_normalized_card_le_slice l δ n.val d m)
    _ = ∑P : NativeRaw l,∑n : Fin (B+1),
        if MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P ∧
          MultiWalkSource.cleanRunCount sourceDegree sourceAttachment l P=n.val then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _  ≤  ∑_P : NativeRaw l,(1 : ℝ) := by
      apply Finset.sum_le_sum
      intro P _
      by_cases hr : MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P
      · by_cases hB : MultiWalkSource.cleanRunCount sourceDegree sourceAttachment l P  ≤  B
        · let n0 : Fin (B+1) := ⟨MultiWalkSource.cleanRunCount sourceDegree sourceAttachment l P,by omega⟩
          have he (n : Fin (B+1)) : MultiWalkSource.cleanRunCount sourceDegree sourceAttachment l P=n.val  ↔  n=n0 := by
            constructor
            · intro h; exact Fin.ext h.symm
            · intro h; subst n; rfl
          simp only [hr,true_and]
          simp_rw [he]
          simp
        · have hz : (∑n : Fin (B+1),if MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P ∧
              MultiWalkSource.cleanRunCount sourceDegree sourceAttachment l P=n.val then (1 : ℝ) else 0)=0 := by
            apply Finset.sum_eq_zero
            intro n _
            rw [ite_eq_right (by intro h; have hn:=n.isLt; omega)]
          rw [hz]
          norm_num
      · simp only [hr,false_and,ite_false,Finset.sum_const_zero]
        norm_num
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,←Nat.card_eq_fintype_card]

noncomputable def nativeTerminalLengthEquiv (δ N d m : ℕ) :
    NativeTerminalLayer δ N d m ≃
      Σl : NativeTerminalLengthBox (640*δ),NativeFixedTerminalLayer l.val δ N d m where
  toFun T := ⟨⟨T.val.length,by
      have h:=nativeTerminalLayer_own_size T
      simpa only [Fin.sum_univ_two,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h⟩,⟨T,rfl⟩⟩
  invFun T := T.2.val
  left_inv T := rfl
  right_inv T := by rcases T with ⟨⟨l,hl⟩,T,hT⟩; cases hT; rfl

/-- Literal finite actual terminal family, all run indices and profiles,
with the unique normalization canceled before the raw alphabet bound. -/
theorem nativeTerminal_sum_normalized_card_le_raw_profiles (δ d m : ℕ) :
    (∑n : Fin (640*δ+1),(Nat.card (NativeTerminalLayer δ n.val d m) : ℝ)/
      ((2^n.val*n.val.factorial : ℕ) : ℝ))  ≤ 
      ∑l : NativeTerminalLengthBox (640*δ),(Nat.card (NativeRaw l.val) : ℝ) := by
  have hc (n : Fin (640*δ+1)) :
      (Nat.card (NativeTerminalLayer δ n.val d m) : ℝ)=
        ∑l : NativeTerminalLengthBox (640*δ),(Nat.card (NativeFixedTerminalLayer l.val δ n.val d m) : ℝ) := by
    rw [Nat.card_congr (nativeTerminalLengthEquiv δ n.val d m),Nat.card_sigma,Nat.cast_sum]
  simp_rw [hc,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro l _
  exact nativeFixedTerminal_sum_normalized_card_le_raw l.val δ d m (640*δ)

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end

/-! ## `trace_flat_terminal_alphabet_bound` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite OriginalEstimatesProof

noncomputable local instance nativeAlphabetLengthBoxFintype (B : ℕ) :
    Fintype (NativeTerminalLengthBox B) := Fintype.ofFinite _

/-- The actual colored Wick involution spends one address per paired
slot, with no numerical-label or source-injection hypothesis. -/
theorem nativeRaw_card_le_lengthBox (B : ℕ) (l : NativeTerminalLengthBox B) :
    Nat.card (NativeRaw l.val)  ≤  (4*B)^(2*B) := by
  have hl := l.property
  have hB : 2  ≤  B := by omega
  have hs : Fintype.card (NativeSlots l.val)=
      4*((l.val 0+1)+(l.val 1+1)) := by
    rw [←Nat.card_eq_fintype_card,nativeSlot_card]
  have hc : Fintype.card (NativeSlots l.val)  ≤  4*B := by rw [hs]; omega
  have hp := Wick.pairing_card_le_cap_pow_half
    (fun z : NativeSlots l.val => z.1) (4*B) hc
  calc
    Nat.card (NativeRaw l.val)  ≤  (4*B)^(Fintype.card (NativeSlots l.val)/2) := hp
    _  ≤  (4*B)^(2*B) := by
      apply Nat.pow_le_pow_right (by omega : 0 < 4*B)
      rw [hs]
      omega

/-- Two actual path lengths contribute only the literal finite profile
box; no independent source or clean-label multiplicity is added. -/
theorem nativeRaw_lengthBox_card_sum_le (B : ℕ) :
    (∑l : NativeTerminalLengthBox B,(Nat.card (NativeRaw l.val) : ℝ))  ≤ 
      (((B+1)^2*(4*B)^(2*B) : ℕ) : ℝ) := by
  have hc : (Nat.card (NativeTerminalLengthBox B) : ℝ)  ≤  ((B+1)^2 : ℕ) := by
    exact_mod_cast nativeTerminalLengthBox_card_le B
  calc
    _  ≤  ∑_l : NativeTerminalLengthBox B,(((4*B)^(2*B) : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro l _
      exact_mod_cast nativeRaw_card_le_lengthBox B l
    _ = (Nat.card (NativeTerminalLengthBox B) : ℝ)*(((4*B)^(2*B) : ℕ) : ℝ) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
    _  ≤  (((B+1)^2 : ℕ) : ℝ)*(((4*B)^(2*B) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = _ := by rw [Nat.cast_mul]

private theorem nativeTerminalAlphabet_arithmetic (δ : ℕ) (hδ : 0 < δ) :
    ((640*δ+1)^2*(4*(640*δ))^(2*(640*δ)))  ≤  (2560*δ)^(1282*δ) := by
  have hbase : 0 < 2560*δ := by omega
  have h0 : 640*δ+1  ≤  2560*δ := by omega
  have h1 : (640*δ+1)^2  ≤  (2560*δ)^(2*δ) :=
    (Nat.pow_le_pow_left h0 2).trans (Nat.pow_le_pow_right hbase (by omega))
  calc
    _  ≤  (2560*δ)^(2*δ)*(2560*δ)^(1280*δ) := by
      have he : 4*(640*δ)=2560*δ := by omega
      have hp : 2*(640*δ)=1280*δ := by omega
      rw [he,hp]
      exact Nat.mul_le_mul_right _ h1
    _ = _ := by rw [←pow_add]; congr 1; omega

/-- A completely explicit alphabet for the actual gated terminal family,
all run indices and all lengths, after its sole all-label normalization. -/
theorem nativeTerminal_sum_normalized_card_le_alphabet
    (δ d m : ℕ) (hδ : 0 < δ) :
    (∑n : Fin (640*δ+1),(Nat.card (NativeTerminalLayer δ n.val d m) : ℝ)/
      ((2^n.val*n.val.factorial : ℕ) : ℝ))  ≤ 
      ((2560*δ)^(1282*δ) : ℕ) := by
  calc
    _  ≤  ∑l : NativeTerminalLengthBox (640*δ),(Nat.card (NativeRaw l.val) : ℝ) :=
      nativeTerminal_sum_normalized_card_le_raw_profiles δ d m
    _  ≤  (((640*δ+1)^2*(4*(640*δ))^(2*(640*δ)) : ℕ) : ℝ) :=
      nativeRaw_lengthBox_card_sum_le (640*δ)
    _  ≤  _ := by exact_mod_cast nativeTerminalAlphabet_arithmetic δ hδ

/-- The OWN generated deficit is bounded by the actual total edge
count. This uses no numerical, row-domain or NoLeading premise. -/
theorem nativeDimensionDeficit_le_twice_total_add_two
    (l : Fin 2  →  ℕ) (P : NativeRaw l) :
    nativeDimensionDeficit l P  ≤  2*((2+∑b,l b : ℕ) : ℤ)+2 := by
  have hR : (0 : ℤ)  ≤ 
      (Nat.card (Quotient (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P)) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  have hC : (0 : ℤ)  ≤  (Nat.card (Quotient (fullCircleSetoid l P)) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  unfold nativeDimensionDeficit
  rw [Fin.sum_univ_two]
  push_cast
  omega

/-- A literal derivative-index box permits the safe horizon4M+7,
including degree-zero bookkeeping. No nonzero coefficient is assumed. -/
theorem nativeDimensionDeficit_le_four_mul_cap_add_six
    (l : Fin 2  →  ℕ) (P : NativeRaw l) (M : ℕ)
    (hcap : 2+∑b,l b  ≤  2*(M+1)) :
    nativeDimensionDeficit l P  ≤  ((4*M+6 : ℕ) : ℤ) := by
  have h := nativeDimensionDeficit_le_twice_total_add_two l P
  have hs : ((2+∑b,l b : ℕ) : ℤ)  ≤  ((2*(M+1) : ℕ) : ℤ) := by
    exact_mod_cast hcap
  push_cast at h hs ⊢
  omega

/-- The horizon is imposed only on the SAME actual terminal member
whose physical length remains in the original finite box. -/
theorem nativeTerminalLayer_deficit_le_four_mul_cap_add_six
    {δ N d m : ℕ} (T : NativeTerminalLayer δ N d m) (M : ℕ)
    (hcap : 2+∑b,T.val.length b  ≤  2*(M+1)) :
    δ  ≤  4*M+6 := by
  have h := nativeDimensionDeficit_le_four_mul_cap_add_six T.val.length T.val.raw M hcap
  have hδ : nativeDimensionDeficit T.val.length T.val.raw=(δ : ℤ) := T.property.2.2.2.2
  rw [hδ] at h
  exact_mod_cast h

/-- Out-of-horizon terms are genuinely empty finite terminal fibers;
there is no assertion about arbitrary ungated or unbounded raw layers. -/
theorem nativeTerminalLayer_capped_isEmpty_of_large_deficit
    {δ N d m : ℕ} (M : ℕ) (hδ : 4*M+6 < δ) :
    IsEmpty {T : NativeTerminalLayer δ N d m //2+∑b,T.val.length b  ≤  2*(M+1)} :=
  ⟨fun T => (not_le_of_gt hδ)
    (nativeTerminalLayer_deficit_le_four_mul_cap_add_six T.val M T.property)⟩

/-- At deficit zero the actual terminal family is empty. This includes
run index zero; it is not encoded by an artificial zero-to-zero power. -/
theorem nativeTerminal_zero_normalized_card (d m : ℕ) :
    (∑n : Fin (640*0+1),(Nat.card (NativeTerminalLayer 0 n.val d m) : ℝ)/
      ((2^n.val*n.val.factorial : ℕ) : ℝ))=0 := by
  apply Finset.sum_eq_zero
  intro n _
  let : IsEmpty (NativeTerminalLayer 0 n.val d m) := nativeTerminalLayer_zero_isEmpty
  rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end
