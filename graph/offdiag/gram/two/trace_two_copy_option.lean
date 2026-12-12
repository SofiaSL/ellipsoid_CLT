import graph.offdiag.gram.two.trace_terminal_proper_numeric
import graph.offdiag.gram.two.trace_two_copy_native_forests
import graph.offdiag.gram.two.trace_one_held_root_kernel

/-!
# Trace two copy option

This module collects the following parts, each in its own section:

- `trace_two_copy_option_family`: INERT77 proof progress. Actual original row-domain and both-copy swap/selected-chart transport used by the simultaneous family. Every body currently present is complete. The full two-reader Sigma Equi
- `trace_two_copy_option_signed_mass`: INERT77, UNCOMPILED. Exact actual two-copy singleton numerical family mass, after BOTH genuine readers. All labels occur once in the same final actual word. K(A) is arbitrary and signed; the complete 
-/

/-! ## `trace_two_copy_option_family` -/

section

/-! INERT77 proof progress. Actual original row-domain and both-copy
swap/selected-chart transport used by the simultaneous family. Every
body currently present is complete. The full two-reader Sigma Equiv and exact original crossing-count
transport are included. Normalizer and double signed binomial
evaluation are in the companion actual numerical mass candidate. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath.SingletonJoin
open InitialWrapHermite OriginalEstimatesProof
variable {k ell n d m : ℕ} {u v : Fin 4}

def OriginalPhysicalSingleton (P : Raw k ell) (a : Fin k⊕Fin ell) : Prop :=
  ∀b,(originalRowSetoid P).r b a → b=a

def copyReducedRows0 (P : Raw k ell) : Prop :=
  ∀a : Fin k,¬OriginalPhysicalSingleton P (.inl a)

def copyReducedRows1 (P : Raw k ell) : Prop :=
  ∀a : Fin ell,¬OriginalPhysicalSingleton P (.inr a)

abbrev AnchoredNumericWordAt (N R : ℕ) (e : Fin (N+1)) (f : Fin (R+1))
    (u v : Fin 4) (d m : ℕ) :=
  {W : ActualNumericWord (N+1) (R+1) d m //
    W.1.val (.inl ⟨(e,u),0⟩)=.inr ⟨(f,v),0⟩ ∧
      CyclicNoLeading (Nat.zero_lt_succ N) W.1 ∧
      CyclicNoLeading (Nat.zero_lt_succ R) (rawSwap W.1)}

/-- This records the final ACTUAL domain. The two row predicates are
conclusions of the two readers, not extra premises on the initial word. -/
abbrev ReducedAnchoredNumericWord (N R d m : ℕ) (u v : Fin 4) :=
  {W : AnchoredNumericWordAt N R (Fin.last N) (Fin.last R) u v d m //
    copyReducedRows0 W.val.1 ∧copyReducedRows1 W.val.1}

theorem originalPhysicalSingleton_chart_iff (e : Fin (n+1)) (P : NativeRaw n ell)
    (a : NativeRow n ell) :
    OriginalPhysicalSingleton (rawEquiv e P) (rowChart e a) ↔ 
      StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell) P a := by
  constructor
  · intro h b hb
    apply (rowChart e).injective
    exact h (rowChart e b) ((originalRowSetoid_chart_iff e P b a).mp hb)
  · intro h b hb
    obtain ⟨b,rfl⟩:=(rowChart e).surjective b
    exact congrArg (rowChart e) (h b ((originalRowSetoid_chart_iff e P b a).mpr hb))

theorem copyReducedRows0_chart_iff (e : Fin (n+1)) (P : NativeRaw n ell) :
    copyReducedRows0 (rawEquiv e P) ↔ 
      ∀a : Fin (n+1),¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
        (retainedAttachment ell) P (.inr a) := by
  constructor
  · intro h a ha
    have hh:=(originalPhysicalSingleton_chart_iff e P (.inr a)).mpr ha
    exact h (rotation e a) (by simpa only [rowChart_path] using hh)
  · intro h a ha
    have hh : OriginalPhysicalSingleton (rawEquiv e P) (rowChart e (.inr ((rotation e).symm a))) := by
      simpa only [rowChart_path,Equiv.apply_symm_apply] using ha
    exact h _ ((originalPhysicalSingleton_chart_iff e P _).mp hh)

theorem copyReducedRows1_chart_iff (e : Fin (n+1)) (W : OneHeldWord n ell d m) :
    copyReducedRows1 (rawEquiv e W.1) ↔ OneHeldOtherRowsReduced W := by
  exact forall_congr' (fun a=>not_congr (by
    simpa only [rowChart_copy1] using originalPhysicalSingleton_chart_iff e W.1 (.inl a)))

private theorem originalSlotRow_swap (z : Slots k ell) :
    originalFactorRow (color (Sum.swap z))=Sum.swap (originalFactorRow (color z)) := by
  cases z <;> rfl

private theorem originalRowSwap_forward_le (P : Raw k ell) :
    originalRowSetoid (rawSwap P) ≤ Setoid.comap Sum.swap (originalRowSetoid P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    change (originalRowSetoid P).r
      (Sum.swap (originalFactorRow (color ((rawSwap P).val z))))
      (Sum.swap (originalFactorRow (color z)))
    simpa only [rawSwap_apply,originalSlotRow_swap,Sum.swap_swap] using
      originalRowSetoid_mate P (Sum.swap z)

theorem originalRowSetoid_swap_iff (P : Raw k ell) (a b : Fin k⊕Fin ell) :
    (originalRowSetoid (rawSwap P)).r (Sum.swap a) (Sum.swap b) ↔ (originalRowSetoid P).r a b := by
  constructor
  · intro h
    have hh:=originalRowSwap_forward_le P h
    change (originalRowSetoid P).r (Sum.swap (Sum.swap a)) (Sum.swap (Sum.swap b)) at hh
    simpa only [Sum.swap_swap] using hh
  · intro h
    have hh : (originalRowSetoid (rawSwap (rawSwap P))).r a b := by
      rw [rawSwap_swap]
      exact h
    have ht:=originalRowSwap_forward_le (rawSwap P) hh
    change (originalRowSetoid (rawSwap P)).r (Sum.swap a) (Sum.swap b) at ht
    exact ht

theorem originalPhysicalSingleton_swap_iff (P : Raw k ell) (a : Fin k⊕Fin ell) :
    OriginalPhysicalSingleton (rawSwap P) (Sum.swap a) ↔ OriginalPhysicalSingleton P a := by
  constructor
  · intro h b hb
    have hh:=h (Sum.swap b) ((originalRowSetoid_swap_iff P b a).mpr hb)
    exact (Equiv.sumComm _ _).injective hh
  · intro h b hb
    have hh:=h (Sum.swap b) ((originalRowSetoid_swap_iff P (Sum.swap b) a).mp
      (by simpa only [Sum.swap_swap] using hb))
    have he:=congrArg Sum.swap hh
    simpa only [Sum.swap_swap] using he

theorem copyReducedRows0_swap_iff (P : Raw k ell) :
    copyReducedRows0 (rawSwap P) ↔ copyReducedRows1 P :=
  forall_congr' (fun a=>not_congr (originalPhysicalSingleton_swap_iff P (.inr a)))

theorem copyReducedRows1_swap_iff (P : Raw k ell) :
    copyReducedRows1 (rawSwap P) ↔ copyReducedRows0 P :=
  forall_congr' (fun a=>not_congr (originalPhysicalSingleton_swap_iff P (.inl a)))

/-- Every original physical selected row is DERIVED reduced, all16
ports included, before the other-copy reader starts. -/
theorem reducedWordAt_original_copy0 (e : Fin (n+1)) (u : Fin 4)
    (X : ReducedWordAt u n ell d m) (z : GramWickSlot ell) (ha : heldAnchor X.val u z) :
    copyReducedRows0 (rawEquiv e X.val.1) :=
  (copyReducedRows0_chart_iff e X.val.1).mpr (reducedWordAt_selected_rows u X z ha)


private theorem otherLength_pos (z : GramWickSlot ell) : 0 < ell := by
  have h:=z.1.1.isLt
  omega

/-- Actual original selector on the SAME numerical word. The selected
anchor edge may be zero, last, or any actual original edge. -/
def ActualPassGate (keepOther : Bool) (e : Fin (n+1)) (u : Fin 4)
    (z : GramWickSlot ell) (W : ActualNumericWord (n+1) ell d m) : Prop :=
  W.1.val (.inl ⟨(e,u),0⟩)=.inr z ∧
    CyclicNoLeading (Nat.zero_lt_succ n) W.1 ∧
    CyclicNoLeading (otherLength_pos z) (rawSwap W.1) ∧
    (keepOther=true → copyReducedRows1 W.1)

theorem chart_anchor_iff (e : Fin (n+1)) (W : OneHeldWord n ell d m)
    (u : Fin 4) (z : GramWickSlot ell) :
    heldAnchor W u z ↔ (oneHeldActualWordEquiv e W).1.val (.inl ⟨(e,u),0⟩)=.inr z := by
  rcases z with ⟨f,v⟩
  have hv : v=(0 : Fin 1) := Subsingleton.elim _ _
  subst v
  change SourceAnchor W.1 u f ↔ (rawEquiv e W.1).val (.inl ⟨(e,u),0⟩)=.inr ⟨f,0⟩
  exact sourceAnchor_iff_original e W.1 u f

private theorem nativeNoLeading_chart_iff (e : Fin (n+1)) (W : OneHeldWord n ell d m)
    (u : Fin 4) (z : GramWickSlot ell) (ha : heldAnchor W u z) :
    OneHeldNoLeading W ↔ CyclicNoLeading (Nat.zero_lt_succ n) (oneHeldActualWordEquiv e W).1 := by
  let L : NumericLabels (rawEquiv e W.1) d m:=(oneHeldActualWordEquiv e W).2
  have hm : (rawEquiv e W.1).val (.inl ⟨(e,u),0⟩)=.inr z :=
    (chart_anchor_iff e W u z).mp ha
  have hz : Crossing (rawEquiv e W.1) (.inl ⟨(e,u),0⟩) := by
    change copy ((rawEquiv e W.1).val (.inl ⟨(e,u),0⟩)) ≠ (0 : Fin 2)
    intro hzero
    have hc : (1 : Fin 2)=0 := (congrArg copy hm).symm.trans hzero
    exact (by decide : (1 : Fin 2)≠0) hc
  exact (cyclicNoLeading_iff_actualProper e W.1 L u hz).symm

private theorem otherNoLeading_chart_iff (e : Fin (n+1)) (W : OneHeldWord n ell d m)
    (z : GramWickSlot ell) :
    OneHeldOtherCyclicNoLeading (otherLength_pos z) W ↔ 
      CyclicNoLeading (otherLength_pos z) (rawSwap (oneHeldActualWordEquiv e W).1) :=
  nativeChartChange_other_cyclicNoLeading_iff e (Fin.last n) W.1 (otherLength_pos z)

theorem passGate_chart_iff (keepOther : Bool) (e : Fin (n+1))
    (W : OneHeldWord n ell d m) (u : Fin 4) (z : GramWickSlot ell) :
    PassGate keepOther u z W ↔ ActualPassGate keepOther e u z (oneHeldActualWordEquiv e W) := by
  constructor
  · rintro ⟨⟨ha,hn,ho⟩,hr⟩
    exact ⟨(chart_anchor_iff e W u z).mp ha,(nativeNoLeading_chart_iff e W u z ha).mp hn,
      (otherNoLeading_chart_iff e W z).mp ho,
      fun hk=>(copyReducedRows1_chart_iff e W).mpr (hr hk)⟩
  · rintro ⟨ha,hn,ho,hr⟩
    have ha':=(chart_anchor_iff e W u z).mpr ha
    exact ⟨⟨ha',(nativeNoLeading_chart_iff e W u z ha').mpr hn,
      (otherNoLeading_chart_iff e W z).mpr ho⟩,
      fun hk=>(copyReducedRows1_chart_iff e W).mp (hr hk)⟩

/-- Complete ACTUAL original numerical family, no restricted image or
numerical-source independence assumption. -/
noncomputable def nativeActualPassWordEquiv (keepOther : Bool) (e : Fin (n+1))
    (u : Fin 4) (z : GramWickSlot ell) :
    {W : OneHeldWord n ell d m //PassGate keepOther u z W}≃
      {W : ActualNumericWord (n+1) ell d m //ActualPassGate keepOther e u z W} :=
  (oneHeldActualWordEquiv e).subtypeEquiv (fun W=>passGate_chart_iff keepOther e W u z)

/-- The complete two-pointing input is literally the first-pass selector,
with no previously reduced row requirement. -/
noncomputable def anchoredFirstPassEquiv (N R : ℕ) (e : Fin (N+1)) (f : Fin (R+1))
    (u v : Fin 4) :
    AnchoredNumericWordAt N R e f u v d m≃
      {W : ActualNumericWord (N+1) (R+1) d m //ActualPassGate false e u ⟨(f,v),0⟩ W} :=
  Equiv.subtypeEquivRight (fun W=>by
    constructor
    · rintro ⟨ha,hn,ho⟩
      exact ⟨ha,hn,ho,by intro h;cases h⟩
    · rintro ⟨ha,hn,ho,_⟩
      exact ⟨ha,hn,ho⟩)

/-- Exact vector payload for a selected original copy. It will be
iterated once more after true original numeric/raw swap. -/
abbrev GatedOrientedVector (keepOther : Bool) (u : Fin 4) (N : ℕ)
    (z : GramWickSlot ell) :=
  {X : OrientedVectorFamily (ell:=ell) (d:=d) (m:=m) u N //PassGate keepOther u z X.2.val}

noncomputable def gatedOrientedVectorWordEquiv (keepOther : Bool) (u : Fin 4)
    (N : ℕ) (z : GramWickSlot ell) :
    GatedOrientedVector (ell:=ell) (d:=d) (m:=m) keepOther u N z≃
      {W : OneHeldWord N ell d m //PassGate keepOther u z W} :=
  (orientedVectorWordEquiv u N).subtypeEquiv (fun X=>
    (orientedVectorWordEquiv_pass_gate_iff keepOther u N X z).symm)

noncomputable def firstPointedOptionEquiv (N R : ℕ) (e : Fin (N+1)) (f : Fin (R+1))
    (u v : Fin 4) :
    GatedOrientedVector (ell:=R+1) (d:=d) (m:=m) false u N ⟨(f,v),0⟩≃
      AnchoredNumericWordAt N R e f u v d m :=
  (gatedOrientedVectorWordEquiv false u N ⟨(f,v),0⟩).trans
    ((nativeActualPassWordEquiv false e u ⟨(f,v),0⟩).trans
      (anchoredFirstPassEquiv N R e f u v).symm)


private theorem reducedAt_of_selected_rows (u : Fin 4) (W : OneHeldWord n ell d m)
    (h : ∀q : Fin (n+1),¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
      (retainedAttachment ell) W.1 (.inr q)) : ReducedAt u W := by
  change ∀q : Fin n,¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
    (retainedAttachment ell) (alignWord u W).1 (.inr q.succ)
  intro q
  by_cases hu : u.val < 2
  · intro hs
    apply h (Fin.rev q.succ)
    apply (oneHeldLeftReflection_physicalSingleton_iff W (.inr (Fin.rev q.succ))).mp
    simpa only [alignWord,ite_eq_left hu,Sum.map_inr,Fin.rev_rev] using hs
  · simpa only [alignWord,ite_eq_right hu,Equiv.refl_apply] using h q.succ

private def reducedGateFlatten (keepOther : Bool) (u : Fin 4) (z : GramWickSlot ell) :
    {X : ReducedWordAt u n ell d m //PassGate keepOther u z X.val}≃
      {W : OneHeldWord n ell d m //PassGate keepOther u z W ∧ReducedAt u W} where
  toFun X:=⟨X.val.val,X.property,X.val.property⟩
  invFun X:=⟨⟨X.val,X.property.2⟩,X.property.1⟩
  left_inv X:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv X:=by apply Subtype.ext;rfl

/-- This is an EQUIVALENCE onto the FULL actual reduced original-copy
family, not an injection into a supplied admissible terminal record. -/
noncomputable def reducedNativeActualPassEquiv (keepOther : Bool) (e : Fin (n+1))
    (u : Fin 4) (z : GramWickSlot ell) :
    {X : ReducedWordAt u n ell d m //PassGate keepOther u z X.val}≃
      {W : ActualNumericWord (n+1) ell d m //ActualPassGate keepOther e u z W ∧copyReducedRows0 W.1} :=
  (reducedGateFlatten keepOther u z).trans
    ((oneHeldActualWordEquiv e).subtypeEquiv (fun W=>by
      constructor
      · rintro ⟨hg,hr⟩
        exact ⟨(passGate_chart_iff keepOther e W u z).mp hg,
          reducedWordAt_original_copy0 e u ⟨W,hr⟩ z hg.1.1⟩
      · rintro ⟨hg,hr⟩
        exact ⟨(passGate_chart_iff keepOther e W u z).mpr hg,
          reducedAt_of_selected_rows u W ((copyReducedRows0_chart_iff e W.1).mp hr)⟩))

private theorem swapped_anchor_iff (P : Raw k ell) (a : GramWickSlot k) (b : GramWickSlot ell) :
    (rawSwap P).val (.inl b)=.inr a ↔ P.val (.inl a)=.inr b := by
  constructor
  · intro h
    have hh:=congrArg Sum.swap h
    simp only [rawSwap_apply,Sum.swap_swap] at hh
    have hi:=congrArg P.val hh
    rw [P.property.1] at hi
    exact hi.symm
  · intro h
    have hh : P.val (.inr b)=.inl a := by rw [←h,P.property.1]
    rw [rawSwap_apply,Sum.swap_inl,hh]
    rfl

private theorem actualSwap_raw (W : ActualNumericWord k ell d m) :
    (actualNumericWordSwapEquiv W).1=rawSwap W.1 := rfl

/-- After the first reader, the SECOND input keeps EXACTLY the first
copy's complete reduced physical-row predicate. Both held legs remain
literal original H1 factors under this full numerical swap. -/
noncomputable def firstReducedSecondPassEquiv (N R : ℕ) (f : Fin (R+1)) (u v : Fin 4) :
    {W : ActualNumericWord (N+1) (R+1) d m //
      ActualPassGate false (Fin.last N) u ⟨(f,v),0⟩ W ∧copyReducedRows0 W.1}≃
    {W : ActualNumericWord (R+1) (N+1) d m //
      ActualPassGate true f v ⟨(Fin.last N,u),0⟩ W} :=
  actualNumericWordSwapEquiv.subtypeEquiv (fun W=>by
    constructor
    · rintro ⟨⟨ha,hn,ho,_⟩,hr⟩
      refine ⟨(swapped_anchor_iff W.1 _ _).mpr ha,ho,?_,?_⟩
      · simpa only [actualSwap_raw,rawSwap_swap] using hn
      · intro _
        exact (copyReducedRows1_swap_iff W.1).mpr hr
    · rintro ⟨ha,hn,ho,hr⟩
      refine ⟨⟨(swapped_anchor_iff W.1 _ _).mp ha,?_,hn,?_⟩,?_⟩
      · simpa only [actualSwap_raw,rawSwap_swap] using ho
      · intro h;cases h
      · exact (copyReducedRows1_swap_iff W.1).mp (hr rfl))

private def finalReducedFlatten (N R : ℕ) (u v : Fin 4) :
    {W : ActualNumericWord (N+1) (R+1) d m //
      (W.1.val (.inl ⟨(Fin.last N,u),0⟩)=.inr ⟨(Fin.last R,v),0⟩ ∧
        CyclicNoLeading (Nat.zero_lt_succ N) W.1 ∧
        CyclicNoLeading (Nat.zero_lt_succ R) (rawSwap W.1)) ∧
      copyReducedRows0 W.1 ∧copyReducedRows1 W.1}≃ReducedAnchoredNumericWord N R d m u v where
  toFun W:=⟨⟨W.val,W.property.1⟩,W.property.2⟩
  invFun W:=⟨W.val.val,W.val.property,W.property⟩
  left_inv W:=by apply Subtype.ext;rfl
  right_inv W:=by apply Subtype.ext;apply Subtype.ext;rfl

/-- Once the second selected rows are reduced, BOTH original copies
are reduced on the actual final word. This is a complete final domain. -/
noncomputable def secondReducedFinalWordEquiv (N R : ℕ) (u v : Fin 4) :
    {W : ActualNumericWord (R+1) (N+1) d m //
      ActualPassGate true (Fin.last R) v ⟨(Fin.last N,u),0⟩ W ∧copyReducedRows0 W.1}≃
      ReducedAnchoredNumericWord N R d m u v := by
  let E:=actualNumericWordSwapEquiv (k:=R+1) (ell:=N+1) (d:=d) (m:=m)
  refine (E.subtypeEquiv (fun W=>?_)).trans (finalReducedFlatten N R u v)
  · constructor
    · rintro ⟨⟨ha,hn,ho,hr⟩,hs⟩
      refine ⟨⟨(swapped_anchor_iff W.1 _ _).mpr ha,ho,?_⟩,?_,?_⟩
      · simpa only [E,actualSwap_raw,rawSwap_swap] using hn
      · exact (copyReducedRows0_swap_iff W.1).mpr (hr rfl)
      · exact (copyReducedRows1_swap_iff W.1).mpr hs
    · rintro ⟨⟨ha,hn,ho⟩,h0,h1⟩
      refine ⟨⟨(swapped_anchor_iff W.1 _ _).mp ha,?_,hn,?_⟩,?_⟩
      · simpa only [E,actualSwap_raw,rawSwap_swap] using ho
      · intro _
        exact (copyReducedRows0_swap_iff W.1).mp h0
      · exact (copyReducedRows1_swap_iff W.1).mp h1


abbrev ReducedPayload (keepOther : Bool) (u : Fin 4) (N : ℕ) (z : GramWickSlot ell) :=
  {W : ReducedWordAt u N ell d m //PassGate keepOther u z W.val}

private def gatedVectorFlatten (keepOther : Bool) (u : Fin 4) (N : ℕ) (z : GramWickSlot ell) :
    GatedOrientedVector (ell:=ell) (d:=d) (m:=m) keepOther u N z≃
      Σf : Fin N → OneHeldProfileToken m,
        ReducedPayload (ell:=ell) (d:=d) (m:=m) keepOther u (oneHeldProfileBase 0 (List.ofFn f)) z where
  toFun X:=⟨X.val.1,⟨X.val.2,X.property⟩⟩
  invFun X:=⟨⟨X.1,X.2.val⟩,X.2.property⟩
  left_inv X:=by apply Subtype.ext;cases X;rfl
  right_inv X:=by cases X;rfl

/-- The intermediate word is the REAL first reduced word. It is swapped
with all original labels, then parsed once in the other original copy. -/
noncomputable def firstResidualSecondVectorEquiv (N R : ℕ) (f : Fin (R+1)) (u v : Fin 4) :
    ReducedPayload (ell:=R+1) (d:=d) (m:=m) false u N ⟨(f,v),0⟩≃
      GatedOrientedVector (ell:=N+1) (d:=d) (m:=m) true v R ⟨(Fin.last N,u),0⟩ :=
  (reducedNativeActualPassEquiv false (Fin.last N) u ⟨(f,v),0⟩).trans
    ((firstReducedSecondPassEquiv N R f u v).trans
      ((nativeActualPassWordEquiv true f v ⟨(Fin.last N,u),0⟩).symm.trans
        (gatedOrientedVectorWordEquiv true v R ⟨(Fin.last N,u),0⟩).symm))

noncomputable def secondPayloadFinalEquiv (N R : ℕ) (u v : Fin 4) :
    ReducedPayload (ell:=N+1) (d:=d) (m:=m) true v R ⟨(Fin.last N,u),0⟩≃
      ReducedAnchoredNumericWord N R d m u v :=
  (reducedNativeActualPassEquiv true (Fin.last R) v ⟨(Fin.last N,u),0⟩).trans
    (secondReducedFinalWordEquiv N R u v)

/-- Actual complete TWO-copy token family. The final numerical word is
stored ONCE; the two profiles do not independently choose old labels. -/
abbrev TwoCopyOptionFamily (N R d m : ℕ) (u v : Fin 4) :=
  Σf0 : Fin N → OneHeldProfileToken m,
    Σf1 : Fin R → OneHeldProfileToken m,
      ReducedAnchoredNumericWord (oneHeldProfileBase 0 (List.ofFn f0))
        (oneHeldProfileBase 0 (List.ofFn f1)) d m u v

noncomputable def twoReaderPayloadEquiv (N R : ℕ) (f : Fin (R+1)) (u v : Fin 4) :
    GatedOrientedVector (ell:=R+1) (d:=d) (m:=m) false u N ⟨(f,v),0⟩≃
      TwoCopyOptionFamily N R d m u v :=
  (gatedVectorFlatten false u N ⟨(f,v),0⟩).trans
    (Equiv.sigmaCongr (Equiv.refl _) (fun f0=>
      (firstResidualSecondVectorEquiv (oneHeldProfileBase 0 (List.ofFn f0)) R f u v).trans
        ((gatedVectorFlatten true v R ⟨(Fin.last (oneHeldProfileBase 0 (List.ofFn f0)),u),0⟩).trans
          (Equiv.sigmaCongr (Equiv.refl _) (fun f1=>
            secondPayloadFinalEquiv (oneHeldProfileBase 0 (List.ofFn f0))
              (oneHeldProfileBase 0 (List.ofFn f1)) u v)))))

/-- FULL fixed-original-length numerical family for ALL sixteen actual
held-leg pairs. The output row/NoLeading/anchor conditions were DERIVED
through the two true readers, never assumed for the original word. -/
noncomputable def twoCopyOptionEquiv (N R : ℕ) (e : Fin (N+1)) (f : Fin (R+1)) (u v : Fin 4) :
    TwoCopyOptionFamily N R d m u v≃AnchoredNumericWordAt N R e f u v d m :=
  (twoReaderPayloadEquiv N R f u v).symm.trans (firstPointedOptionEquiv N R e f u v)

noncomputable local instance anchoredNumericalEnumeration (N R : ℕ)
    (e : Fin (N+1)) (f : Fin (R+1)) (u v : Fin 4) :
    Fintype (AnchoredNumericWordAt N R e f u v d m) := Fintype.ofFinite _
noncomputable local instance reducedAnchoredEnumeration (N R : ℕ) (u v : Fin 4) :
    Fintype (ReducedAnchoredNumericWord N R d m u v) := Fintype.ofFinite _

/-- Arbitrary signed kernel is retained under the actual COMPLETE
original family Equiv. The terminal A/normalizer simplification is a
separate exact algebraic step, never an image discard. -/
theorem sum_twoCopyOptionFamily_exact (N R : ℕ) (e : Fin (N+1)) (f : Fin (R+1))
    (u v : Fin 4) (F : AnchoredNumericWordAt N R e f u v d m → ℝ) :
    (∑X : TwoCopyOptionFamily N R d m u v,F (twoCopyOptionEquiv N R e f u v X))=
      ∑W : AnchoredNumericWordAt N R e f u v d m,F W :=
  (twoCopyOptionEquiv N R e f u v).sum_comp F


noncomputable def originalWordCount (W : ActualNumericWord k ell d m) : ℕ :=leftCrossingCount W.1
noncomputable def finalWordCount (W : ReducedAnchoredNumericWord k ell d m u v) : ℕ :=
  leftCrossingCount W.val.val.1

private theorem inverseCount {A B : Type*} (E : A≃B) (c : A → ℕ) (d : B → ℕ)
    (h : ∀a,d (E a)=c a) (b : B) : c (E.symm b)=d b := by
  simpa only [Equiv.apply_symm_apply] using (h (E.symm b)).symm

private theorem actualChart_count (e : Fin (n+1)) (W : OneHeldWord n ell d m) :
    originalWordCount (oneHeldActualWordEquiv e W)=oneHeldCrossingCount W := by
  change leftCrossingCount (rawEquiv e W.1)=leftCrossingCount (rawEquiv (Fin.last n) W.1)
  rw [leftCrossingCount_eq_nativeRight,leftCrossingCount_eq_nativeRight]

private theorem gatedVector_count (keepOther : Bool) (u : Fin 4) (N : ℕ)
    (z : GramWickSlot ell) (X : GatedOrientedVector (ell:=ell) (d:=d) (m:=m) keepOther u N z) :
    oneHeldCrossingCount (gatedOrientedVectorWordEquiv keepOther u N z X).val=
      oneHeldCrossingCount X.val.2.val :=
  orientedVectorWordEquiv_crossingCount u N X.val

private theorem actualPass_count (keepOther : Bool) (e : Fin (n+1)) (u : Fin 4)
    (z : GramWickSlot ell) (X : {W : OneHeldWord n ell d m //PassGate keepOther u z W}) :
    originalWordCount (nativeActualPassWordEquiv keepOther e u z X).val=oneHeldCrossingCount X.val :=
  actualChart_count e X.val

private theorem reducedActualPass_count (keepOther : Bool) (e : Fin (n+1)) (u : Fin 4)
    (z : GramWickSlot ell) (X : ReducedPayload (ell:=ell) (d:=d) (m:=m) keepOther u n z) :
    originalWordCount (reducedNativeActualPassEquiv keepOther e u z X).val=
      oneHeldCrossingCount X.val.val :=
  actualChart_count e X.val.val

private theorem firstSecondPass_count (N R : ℕ) (f : Fin (R+1)) (u v : Fin 4)
    (X : {W : ActualNumericWord (N+1) (R+1) d m //
      ActualPassGate false (Fin.last N) u ⟨(f,v),0⟩ W ∧copyReducedRows0 W.1}) :
    originalWordCount (firstReducedSecondPassEquiv N R f u v X).val=originalWordCount X.val := by
  change leftCrossingCount (rawSwap X.val.1)=leftCrossingCount X.val.1
  exact rawSwap_leftCrossingCount X.val.1

private theorem secondFinal_count (N R : ℕ) (u v : Fin 4)
    (X : {W : ActualNumericWord (R+1) (N+1) d m //
      ActualPassGate true (Fin.last R) v ⟨(Fin.last N,u),0⟩ W ∧copyReducedRows0 W.1}) :
    finalWordCount (secondReducedFinalWordEquiv N R u v X)=originalWordCount X.val := by
  change leftCrossingCount (rawSwap X.val.1)=leftCrossingCount X.val.1
  exact rawSwap_leftCrossingCount X.val.1

private theorem secondPayloadFinal_count (N R : ℕ) (u v : Fin 4)
    (X : ReducedPayload (ell:=N+1) (d:=d) (m:=m) true v R ⟨(Fin.last N,u),0⟩) :
    finalWordCount (secondPayloadFinalEquiv N R u v X)=oneHeldCrossingCount X.val.val :=
  (secondFinal_count N R u v _).trans (reducedActualPass_count true (Fin.last R) v _ X)

private theorem firstResidualSecondVector_count (N R : ℕ) (f : Fin (R+1)) (u v : Fin 4)
    (X : ReducedPayload (ell:=R+1) (d:=d) (m:=m) false u N ⟨(f,v),0⟩) :
    oneHeldCrossingCount (firstResidualSecondVectorEquiv N R f u v X).val.2.val=
      oneHeldCrossingCount X.val.val := by
  let A:=reducedNativeActualPassEquiv false (Fin.last N) u ⟨(f,v),0⟩ X
  let B:=firstReducedSecondPassEquiv N R f u v A
  let C:=(nativeActualPassWordEquiv true f v ⟨(Fin.last N,u),0⟩).symm B
  have hG:=inverseCount (gatedOrientedVectorWordEquiv true v R ⟨(Fin.last N,u),0⟩)
    (fun V=>oneHeldCrossingCount V.val.2.val) (fun W=>oneHeldCrossingCount W.val)
    (gatedVector_count true v R _) C
  have hA:=inverseCount (nativeActualPassWordEquiv true f v ⟨(Fin.last N,u),0⟩)
    (fun W=>oneHeldCrossingCount W.val) (fun W=>originalWordCount W.val)
    (actualPass_count true f v _) B
  exact hG.trans (hA.trans ((firstSecondPass_count N R f u v A).trans
    (reducedActualPass_count false (Fin.last N) u _ X)))

private theorem twoReaderPayload_count (N R : ℕ) (f : Fin (R+1)) (u v : Fin 4)
    (X : GatedOrientedVector (ell:=R+1) (d:=d) (m:=m) false u N ⟨(f,v),0⟩) :
    finalWordCount (twoReaderPayloadEquiv N R f u v X).2.2=oneHeldCrossingCount X.val.2.val := by
  rcases X with ⟨⟨f0,W0⟩,h0⟩
  let k:=oneHeldProfileBase 0 (List.ofFn f0)
  let Y0 : ReducedPayload (ell:=R+1) (d:=d) (m:=m) false u k ⟨(f,v),0⟩:=⟨W0,h0⟩
  let X1:=firstResidualSecondVectorEquiv k R f u v Y0
  let l:=oneHeldProfileBase 0 (List.ofFn X1.val.1)
  let Y1 : ReducedPayload (ell:=k+1) (d:=d) (m:=m) true v l ⟨(Fin.last k,u),0⟩:=
    ⟨X1.val.2,X1.property⟩
  change finalWordCount (secondPayloadFinalEquiv k l u v Y1)=oneHeldCrossingCount W0.val
  exact (secondPayloadFinal_count k l u v Y1).trans
    (firstResidualSecondVector_count k R f u v Y0)

private theorem firstPointedOption_count (N R : ℕ) (e : Fin (N+1)) (f : Fin (R+1)) (u v : Fin 4)
    (X : GatedOrientedVector (ell:=R+1) (d:=d) (m:=m) false u N ⟨(f,v),0⟩) :
    originalWordCount (firstPointedOptionEquiv N R e f u v X).val=oneHeldCrossingCount X.val.2.val :=
  (actualPass_count false e u _ _).trans (gatedVector_count false u N _ X)

/-- EXACT original A throughout the complete two-reader family. In
particular the reciprocal weight is the final actual crossing count,
not an assumed skeleton resource or changed canonical rank. -/
theorem twoCopyOptionEquiv_crossingCount (N R : ℕ) (e : Fin (N+1)) (f : Fin (R+1))
    (u v : Fin 4) (X : TwoCopyOptionFamily N R d m u v) :
    originalWordCount (twoCopyOptionEquiv N R e f u v X).val=finalWordCount X.2.2 := by
  let Y:=(twoReaderPayloadEquiv N R f u v).symm X
  have h1:=firstPointedOption_count N R e f u v Y
  have h2:=twoReaderPayload_count N R f u v Y
  dsimp only [Y] at h2
  rw [Equiv.apply_symm_apply] at h2
  exact h1.trans h2.symm

/-- The literal retained cross mate survives both readers, even when
both residual paths have zero edges. No Nat subtraction is split at A=0. -/
theorem finalWordCount_pos (W : ReducedAnchoredNumericWord k ell d m u v) :
    0 < finalWordCount W := by
  apply (leftCrossingCount_pos_iff W.val.val.1).mpr
  refine ⟨⟨⟨(Fin.last k,u),0⟩,?_⟩⟩
  apply (mem_leftCrossingSlots W.val.val.1 _).mpr
  rw [W.val.property.1]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath.SingletonJoin

end

/-! ## `trace_two_copy_option_signed_mass` -/

section

/-! INERT77, UNCOMPILED. Exact actual two-copy singleton numerical
family mass, after BOTH genuine readers. All labels occur once in the
same final actual word. K(A) is arbitrary and signed; the complete
held/both-NoLeading/full-row predicates stay in the actual types.
No absolute values or polynomial/image majorants are used. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath.SingletonJoin
open InitialWrapHermite OriginalEstimatesProof
variable {d m : ℕ}

noncomputable local instance actualTwoCopyNumericEnumeration (k ell : ℕ) :
    Fintype (ActualNumericWord k ell d m) := Fintype.ofFinite _

noncomputable local instance actualTwoCopyWordEnumeration (N R : ℕ)
    (e : Fin (N+1)) (f : Fin (R+1)) (u v : Fin 4) :
    Fintype (AnchoredNumericWordAt N R e f u v d m) := Fintype.ofFinite _
noncomputable local instance actualTwoCopyReducedEnumeration (N R : ℕ) (u v : Fin 4) :
    Fintype (ReducedAnchoredNumericWord N R d m u v) := Fintype.ofFinite _

/-- Both protected original edges are counted ONCE here. The exterior
normalized-trace covariance factor 4*d^-4 is separate from this mass. -/
noncomputable def twoCopyGaussianNormalizer (N R d : ℕ) : ℝ :=
  (d : ℝ)⁻¹^(2*(N+R+2))

noncomputable def anchoredTwoCopyGaussianMass (N R : ℕ)
    (e : Fin (N+1)) (f : Fin (R+1)) (u v : Fin 4) (K : ℕ → ℝ) : ℝ :=
  twoCopyGaussianNormalizer N R d*
    ∑W : AnchoredNumericWordAt N R e f u v d m,K (originalWordCount W.val)

noncomputable def reducedTwoCopyGaussianMass (N R : ℕ) (u v : Fin 4) (K : ℕ → ℝ) : ℝ :=
  twoCopyGaussianNormalizer N R d*
    ∑W : ReducedAnchoredNumericWord N R d m u v,K (finalWordCount W)

private theorem twoOptionWordWeight_const (a : ℝ) {N : ℕ}
    (f : Fin N → OneHeldProfileToken m) :
    FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>a) f=
      a^(N-FiniteOptionWord.noneCount f) := by
  induction N with
  | zero=>simp [FiniteOptionWord.wordWeight,FiniteOptionWord.noneCount]
  | succ N ih=>
    have hc : FiniteOptionWord.noneCount f=FiniteOptionWord.noneDegree (f 0)+
      FiniteOptionWord.noneCount (fun i=>f i.succ) := Fin.sum_univ_succ _
    rw [FiniteOptionWord.wordWeight,Fin.prod_univ_succ]
    change FiniteOptionWord.tokenWeight (fun _ : OneHeldToken m=>a) (f 0)*
      FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>a) (fun i=>f i.succ)=_
    rw [ih,hc]
    have hn:=oneHeldFiniteNoneCount_le (fun i=>f i.succ)
    cases hf : f 0 with
    | none=>simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,one_mul];congr 1;omega
    | some t=>
      simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,Nat.zero_add]
      rw [show N+1-FiniteOptionWord.noneCount (fun i=>f i.succ)=
        N-FiniteOptionWord.noneCount (fun i=>f i.succ)+1 by omega,pow_succ]
      ring

/-- Polynomial in d^-1, so this identity includes d=0. -/
theorem twoCopyGaussianNormalizer_split {N R : ℕ}
    (f0 : Fin N → OneHeldProfileToken m) (f1 : Fin R → OneHeldProfileToken m) :
    twoCopyGaussianNormalizer N R d=
      FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>(d : ℝ)⁻¹^2) f0*
        FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>(d : ℝ)⁻¹^2) f1*
          twoCopyGaussianNormalizer (FiniteOptionWord.noneCount f0)
            (FiniteOptionWord.noneCount f1) d := by
  rw [twoOptionWordWeight_const,twoOptionWordWeight_const]
  unfold twoCopyGaussianNormalizer
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
  congr 1
  have h0:=oneHeldFiniteNoneCount_le f0
  have h1:=oneHeldFiniteNoneCount_le f1
  omega

/-- The exact complete original family, not a selected image. Its
normalization is split only after the actual two-reader Equiv. -/
theorem anchoredTwoCopyGaussianMass_vector (N R : ℕ)
    (e : Fin (N+1)) (f : Fin (R+1)) (u v : Fin 4) (K : ℕ → ℝ) :
    anchoredTwoCopyGaussianMass (d:=d) (m:=m) N R e f u v K=
      ∑f0 : Fin N → OneHeldProfileToken m,∑f1 : Fin R → OneHeldProfileToken m,
        FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>(d : ℝ)⁻¹^2) f0*
          FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>(d : ℝ)⁻¹^2) f1*
            reducedTwoCopyGaussianMass (d:=d) (m:=m)
              (FiniteOptionWord.noneCount f0) (FiniteOptionWord.noneCount f1) u v K := by
  have he:=(twoCopyOptionEquiv (d:=d) (m:=m) N R e f u v).sum_comp
    (fun W=>K (originalWordCount W.val))
  unfold anchoredTwoCopyGaussianMass
  rw [←he,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f0 _
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f1 _
  have ht :
      (∑W : ReducedAnchoredNumericWord (oneHeldProfileBase 0 (List.ofFn f0))
        (oneHeldProfileBase 0 (List.ofFn f1)) d m u v,
        K (originalWordCount (twoCopyOptionEquiv N R e f u v ⟨f0,f1,W⟩).val))=
      ∑W : ReducedAnchoredNumericWord (oneHeldProfileBase 0 (List.ofFn f0))
        (oneHeldProfileBase 0 (List.ofFn f1)) d m u v,K (finalWordCount W) := by
    apply Finset.sum_congr rfl
    intro W _
    rw [twoCopyOptionEquiv_crossingCount]
  rw [ht,oneHeldBase_ofFn,oneHeldBase_ofFn]
  unfold reducedTwoCopyGaussianMass
  rw [twoCopyGaussianNormalizer_split (d:=d) f0 f1]
  ring

private theorem twoOptionWeightedVectors_group (w : OneHeldToken m → ℝ)
    (N R : ℕ) (H : ℕ → ℕ → ℝ) :
    (∑f0 : Fin N → OneHeldProfileToken m,∑f1 : Fin R → OneHeldProfileToken m,
      FiniteOptionWord.wordWeight w f0*FiniteOptionWord.wordWeight w f1*
        H (FiniteOptionWord.noneCount f0) (FiniteOptionWord.noneCount f1))=
    ∑k : Fin (N+1),∑l : Fin (R+1),
      (N.choose k.val : ℝ)*(R.choose l.val : ℝ)*
        (∑a : OneHeldToken m,w a)^(N-k.val+R-l.val)*H k.val l.val := by
  have hinner (f0 : Fin N → OneHeldProfileToken m) :
      (∑f1 : Fin R → OneHeldProfileToken m,
        FiniteOptionWord.wordWeight w f0*FiniteOptionWord.wordWeight w f1*
          H (FiniteOptionWord.noneCount f0) (FiniteOptionWord.noneCount f1))=
      FiniteOptionWord.wordWeight w f0*
        ∑l : Fin (R+1),(R.choose l.val : ℝ)*(∑a : OneHeldToken m,w a)^(R-l.val)*
          H (FiniteOptionWord.noneCount f0) l.val := by
    rw [←passWeightedWord_group w R (H (FiniteOptionWord.noneCount f0)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f1 _
    ring
  simp_rw [hinner]
  rw [passWeightedWord_group w N
    (fun k=>∑l : Fin (R+1),(R.choose l.val : ℝ)*(∑a : OneHeldToken m,w a)^(R-l.val)*H k l.val)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hk : k.val  ≤  N := Nat.le_of_lt_succ k.isLt
  have hl : l.val  ≤  R := Nat.le_of_lt_succ l.isLt
  rw [show N-k.val+R-l.val=(N-k.val)+(R-l.val) by omega,pow_add]
  ring

/-- EXACT full two-copy actual numerical binomial transform. Both
zero residual paths remain. The original crossing weight K is arbitrary
and signed, and the final domain has BOTH actual copies reduced. -/
theorem anchoredTwoCopyGaussianMass_binomial (N R : ℕ)
    (e : Fin (N+1)) (f : Fin (R+1)) (u v : Fin 4) (K : ℕ → ℝ)
    {γ : ℝ} (hcal : 2*(m : ℝ)/(d : ℝ)^2=γ) :
    anchoredTwoCopyGaussianMass (d:=d) (m:=m) N R e f u v K=
      ∑k : Fin (N+1),∑l : Fin (R+1),
        (N.choose k.val : ℝ)*(R.choose l.val : ℝ)*γ^(N-k.val+R-l.val)*
          reducedTwoCopyGaussianMass (d:=d) (m:=m) k.val l.val u v K := by
  rw [anchoredTwoCopyGaussianMass_vector N R e f u v K]
  have hs : (∑a : OneHeldToken m,(d : ℝ)⁻¹^2)=γ := by
    rw [Finset.sum_const,Finset.card_univ,oneHeldToken_card,nsmul_eq_mul]
    rw [←hcal]
    push_cast
    rw [div_eq_mul_inv,inv_pow]
  have hg:=twoOptionWeightedVectors_group (m:=m)
    (fun _ : OneHeldToken m=>(d : ℝ)⁻¹^2) N R
    (fun k l=>reducedTwoCopyGaussianMass (d:=d) (m:=m) k l u v K)
  rwa [hs] at hg

private noncomputable def doubleLeadingAnchoredEquiv (N R : ℕ) (u v : Fin 4) :
    DoubleLeadingResidual N R d m u v≃
      AnchoredNumericWordAt N R (Fin.last N) (Fin.last R) u v d m where
  toFun X:=⟨X.val.val,X.val.property,X.property.1,X.property.2⟩
  invFun X:=⟨⟨X.val,X.property.1⟩,X.property.2⟩
  left_inv X:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv X:=by apply Subtype.ext;rfl

private theorem twoCopy_sum_fintype_eq {X : Type*} {FX GX : Fintype X} (f : X→ℝ) :
    (∑x∈@Finset.univ X FX,f x)=(∑x∈@Finset.univ X GX,f x) := by
  have h : FX=GX := Subsingleton.elim _ _
  cases h
  rfl

/-- The two leading and two singleton readers share the SAME actual
proper numerical word and literal held mate. This is only a repacking. -/
theorem doubleLeadingReciprocalMass_eq_anchoredTwoCopy (N R : ℕ) (u v : Fin 4) :
    doubleLeadingReciprocalMass N R d m u v=
      anchoredTwoCopyGaussianMass (d:=d) (m:=m) N R (Fin.last N) (Fin.last R) u v
        (fun A=>(A : ℝ)⁻¹) := by
  have hs:=(doubleLeadingAnchoredEquiv (d:=d) (m:=m) N R u v).sum_comp
    (fun W=>(originalWordCount W.val : ℝ)⁻¹)
  unfold doubleLeadingReciprocalMass anchoredTwoCopyGaussianMass twoCopyGaussianNormalizer
  rw [←hs]
  apply congrArg (fun x : ℝ=>(d : ℝ)⁻¹^(2*(N+R+2))*x)
  exact twoCopy_sum_fintype_eq (fun Y : DoubleLeadingResidual N R d m u v=>
    (leftCrossingCount Y.val.val.1 : ℝ)⁻¹)

/-- Finite Fubini uses only the two true triangle supports. It is applied
below to the actual signed reduced numerical mass, not a response oracle. -/
private theorem twoActualForestSingleton_convolution (N R : ℕ) (H : ℕ → ℕ → ℝ) :
    (∑q : Fin (N+1),∑r : Fin (R+1),
      PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1))*
      PowerSeries.coeff (R-r.val) ((gramLocalTreeWeightSeries d m)^(r.val+1))*
      (∑k : Fin (q.val+1),∑l : Fin (r.val+1),
        (q.val.choose k.val : ℝ)*(r.val.choose l.val : ℝ)*
          (2*(m : ℝ)*(d : ℝ)⁻¹^2)^(q.val-k.val+r.val-l.val)*H k.val l.val))=
    ∑k : Fin (N+1),∑l : Fin (R+1),H k.val l.val*
      PowerSeries.coeff (N-k.val) ((gramIndependentGapWeightSeries d m)^(k.val+1))*
      PowerSeries.coeff (R-l.val) ((gramIndependentGapWeightSeries d m)^(l.val+1)) := by
  let γ : ℝ:=2*(m : ℝ)*(d : ℝ)⁻¹^2
  have hsplit (q : Fin (N+1)) (r : Fin (R+1)) (k : Fin (q.val+1)) (l : Fin (r.val+1)) :
      γ^(q.val-k.val+r.val-l.val)=γ^(q.val-k.val)*γ^(r.val-l.val) := by
    have hl : l.val  ≤  r.val := Nat.le_of_lt_succ l.isLt
    rw [show q.val-k.val+r.val-l.val=(q.val-k.val)+(r.val-l.val) by omega,pow_add]
  change (∑q : Fin (N+1),∑r : Fin (R+1),
    PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1))*
    PowerSeries.coeff (R-r.val) ((gramLocalTreeWeightSeries d m)^(r.val+1))*
    (∑k : Fin (q.val+1),∑l : Fin (r.val+1),
      (q.val.choose k.val : ℝ)*(r.val.choose l.val : ℝ)*
        γ^(q.val-k.val+r.val-l.val)*H k.val l.val))=_
  simp_rw [hsplit]
  have hf (q : Fin (N+1)) :
      (∑r : Fin (R+1),
        PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1))*
        PowerSeries.coeff (R-r.val) ((gramLocalTreeWeightSeries d m)^(r.val+1))*
        (∑k : Fin (q.val+1),∑l : Fin (r.val+1),
          (q.val.choose k.val : ℝ)*(r.val.choose l.val : ℝ)*
            (γ^(q.val-k.val)*γ^(r.val-l.val))*H k.val l.val))=
      (∑k : Fin (q.val+1),(q.val.choose k.val : ℝ)*γ^(q.val-k.val)*
        (∑r : Fin (R+1),(∑l : Fin (r.val+1),
          (r.val.choose l.val : ℝ)*γ^(r.val-l.val)*H k.val l.val)*
            PowerSeries.coeff (R-r.val) ((gramLocalTreeWeightSeries d m)^(r.val+1))))*
        PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)) := by
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro r _
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [hf]
  have hi (k : ℕ) :
      (∑r : Fin (R+1),(∑l : Fin (r.val+1),
        (r.val.choose l.val : ℝ)*γ^(r.val-l.val)*H k l.val)*
          PowerSeries.coeff (R-r.val) ((gramLocalTreeWeightSeries d m)^(r.val+1)))=
      ∑l : Fin (R+1),H k l.val*
        PowerSeries.coeff (R-l.val) ((gramIndependentGapWeightSeries d m)^(l.val+1)) :=
    singletonForest_binomial_convolution d m R (H k)
  simp_rw [hi]
  dsimp only [γ]
  rw [singletonForest_binomial_convolution d m N
    (fun k=>∑l : Fin (R+1),H k l.val*
      PowerSeries.coeff (R-l.val) ((gramIndependentGapWeightSeries d m)^(l.val+1)))]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- COMPLETE actual two-trace H1 leading+singleton family, with the
same reciprocal A throughout. All numerical sums and both length
triangles are performed BEFORE any absolute value. The zero residual
paths contribute responseSeries d m 0=G, and neither is discarded. -/
theorem pointedReciprocalMass_eq_reduced_root_response (N R : ℕ) (u v : Fin 4) :
    (d : ℝ)⁻¹^(2*(N+R+2))*
      (∑X : PointedNumericWord N R d m u v,(leftCrossingCount X.val.1 : ℝ)⁻¹)=
      ∑k : Fin (N+1),∑l : Fin (R+1),
        PowerSeries.coeff N (OneHeldRoot.responseSeries d m k.val)*
        PowerSeries.coeff R (OneHeldRoot.responseSeries d m l.val)*
          reducedTwoCopyGaussianMass (d:=d) (m:=m) k.val l.val u v (fun A=>(A : ℝ)⁻¹) := by
  have hcal : 2*(m : ℝ)/(d : ℝ)^2=2*(m : ℝ)*(d : ℝ)⁻¹^2 := by
    rw [div_eq_mul_inv,inv_pow]
  rw [pointedReciprocalMass_eq_two_tree_convolution]
  simp_rw [doubleLeadingReciprocalMass_eq_anchoredTwoCopy,
    anchoredTwoCopyGaussianMass_binomial (d:=d) (m:=m) _ _ _ _ _ _ _ hcal]
  rw [twoActualForestSingleton_convolution (d:=d) (m:=m) N R
    (fun k l=>reducedTwoCopyGaussianMass (d:=d) (m:=m) k l u v (fun A=>(A : ℝ)⁻¹))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have hk : k.val  ≤  N := Nat.le_of_lt_succ k.isLt
  have hl : l.val  ≤  R := Nat.le_of_lt_succ l.isLt
  rw [OneHeldRoot.responseSeries_eq_shift,OneHeldRoot.responseSeries_eq_shift,
    PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow_mul',ite_eq_left hk,ite_eq_left hl]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath.SingletonJoin

end
