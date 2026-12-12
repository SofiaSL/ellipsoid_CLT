import graph.offdiag.gram.two.trace_selected_reflection
import graph.offdiag.gram.two.trace_last_held_option_codec
import graph.offdiag.gram.two.trace_other_copy_singleton_transport

/-!
# Trace two copy native forests

This module collects the following parts, each in its own section:

- `trace_oriented_option_family`: INERT77, UNCOMPILED. Complete actual one-copy Option family for EVERY original Fin4 held leg. The second-pass selector is the concrete previously reduced opposite physical-row predicate, not a supplie
- `trace_two_copy_native_forests`
-/

/-! ## `trace_oriented_option_family` -/

section

/-! INERT77, UNCOMPILED. Complete actual one-copy Option family for
EVERY original Fin4 held leg. The second-pass selector is the concrete
previously reduced opposite physical-row predicate, not a supplied
invariance callback. Composition with the other copy remains a separate
actual finite Sigma construction. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath.SingletonJoin
open InitialWrapHermite OriginalEstimatesProof
variable {n ell d m : ℕ}

noncomputable def alignWord (u : Fin 4) : OneHeldWord n ell d m≃OneHeldWord n ell d m :=
  if u.val < 2 then oneHeldLeftReflectionEquiv else Equiv.refl _

def alignedLeg (u : Fin 4) : Fin 4 :=
  if u.val < 2 then gramReflectionFactorFlip u else u

theorem alignedLeg_ge_two (u : Fin 4) : 2  ≤  (alignedLeg u).val := by
  by_cases hu : u.val < 2
  · simpa only [alignedLeg,ite_eq_left hu] using factorFlip_lastHeld_is_firstHeld u hu
  · simpa only [alignedLeg,ite_eq_right hu] using Nat.le_of_not_gt hu

theorem alignWord_anchor_iff (u : Fin 4) (z : GramWickSlot ell) (W : OneHeldWord n ell d m) :
    heldAnchor (alignWord u W) (alignedLeg u) z ↔ heldAnchor W u z := by
  by_cases hu : u.val < 2
  · simp only [alignWord,alignedLeg,ite_eq_left hu]
    exact oneHeldLeftReflection_held_mate_iff W u z
  · simp only [alignWord,alignedLeg,ite_eq_right hu,Equiv.refl_apply]

theorem alignWord_full_gate_iff (u : Fin 4) (z : GramWickSlot ell) (W : OneHeldWord n ell d m) :
    OneHeldFullGate (alignedLeg u) z (alignWord u W) ↔ OneHeldFullGate u z W := by
  by_cases hu : u.val < 2
  · simpa only [alignWord,alignedLeg,ite_eq_left hu] using oneHeldLeftReflection_full_gate_iff W u z
  · simp only [alignWord,alignedLeg,ite_eq_right hu,Equiv.refl_apply]

theorem alignWord_other_rows_iff (u : Fin 4) (W : OneHeldWord n ell d m) :
    OneHeldOtherRowsReduced (alignWord u W) ↔ OneHeldOtherRowsReduced W := by
  by_cases hu : u.val < 2
  · simp only [alignWord,ite_eq_left hu]
    exact forall_congr' (fun r=>not_congr (by
      simpa only [Sum.map_inl,id_eq] using oneHeldLeftReflection_physicalSingleton_iff W (.inl r)))
  · simp only [alignWord,ite_eq_right hu,Equiv.refl_apply]

theorem alignWord_crossingCount (u : Fin 4) (W : OneHeldWord n ell d m) :
    oneHeldCrossingCount (alignWord u W)=oneHeldCrossingCount W := by
  by_cases hu : u.val < 2
  · simpa only [alignWord,ite_eq_left hu,oneHeldCrossingCount] using oneHeldLeftReflection_crossingCount W
  · simp only [alignWord,ite_eq_right hu,Equiv.refl_apply]

/-- First pass has flag=false. Second pass has flag=true and preserves
exactly the FIRST returned copy's actual physical-row reduction. -/
def PassGate (keepOther : Bool) (u : Fin 4) (z : GramWickSlot ell) (W : OneHeldWord n ell d m) : Prop :=
  OneHeldFullGate u z W ∧(keepOther=true → OneHeldOtherRowsReduced W)

theorem alignWord_pass_gate_iff (keepOther : Bool) (u : Fin 4) (z : GramWickSlot ell)
    (W : OneHeldWord n ell d m) :
    PassGate keepOther (alignedLeg u) z (alignWord u W) ↔ PassGate keepOther u z W :=
  and_congr (alignWord_full_gate_iff u z W)
    (imp_congr_right (fun _=>alignWord_other_rows_iff u W))

/-- This is a literal actual first/last physical-row predicate. -/
def ReducedAt (u : Fin 4) (W : OneHeldWord n ell d m) : Prop :=
  OneHeldNoLaterSingleton (alignWord u W)

abbrev ReducedWordAt (u : Fin 4) (n ell d m : ℕ) :=
  {W : OneHeldWord n ell d m //ReducedAt u W}

theorem reducedAt_physical_iff (u : Fin 4) (W : OneHeldWord n ell d m) :
    ReducedAt u W ↔ if u.val < 2 then LastHeldNoEarlierSingleton W else OneHeldNoLaterSingleton W := by
  by_cases hu : u.val < 2
  · simpa only [ReducedAt,alignWord,ite_eq_left hu] using oneHeldLeftReflection_noLater_iff W
  · simp only [ReducedAt,alignWord,ite_eq_right hu,Equiv.refl_apply]

noncomputable def alignedReducedEquiv (u : Fin 4) :
    ReducedWordAt u n ell d m≃ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) n :=
  (alignWord u).subtypeEquiv (fun _=>Iff.rfl)

abbrev OrientedVectorFamily (u : Fin 4) (N : ℕ) :=
  Σf : Fin N → OneHeldProfileToken m,
    ReducedWordAt u (oneHeldProfileBase 0 (List.ofFn f)) ell d m

noncomputable def alignedVectorEquiv (u : Fin 4) (N : ℕ) :
    OrientedVectorFamily (ell:=ell) (d:=d) (m:=m) u N≃
      OneHeldVectorFamily (ell:=ell) (d:=d) (m:=m) N :=
  Equiv.sigmaCongr (Equiv.refl _) (fun _=>alignedReducedEquiv u)

/-- FULL numerical word family, every orientation and arbitrary label
coalescences included. Its inverse is the actual chronological reader. -/
noncomputable def orientedVectorWordEquiv (u : Fin 4) (N : ℕ) :
    OrientedVectorFamily (ell:=ell) (d:=d) (m:=m) u N≃OneHeldWord N ell d m :=
  (alignedVectorEquiv u N).trans ((oneHeldIndependentVectorEquiv N).trans (alignWord u).symm)

private theorem vectorWord_other_rows_iff (N : ℕ)
    (X : OneHeldVectorFamily (ell:=ell) (d:=d) (m:=m) N) :
    OneHeldOtherRowsReduced (oneHeldIndependentVectorEquiv N X) ↔ OneHeldOtherRowsReduced X.2.val := by
  let Y:=oneHeldVectorProfileAtEquiv N X
  have hL : oneHeldProfileLength 0 Y.val.1=N :=
    (oneHeldProfileLength_eq 0 Y.val.1).trans (by simpa only [Nat.zero_add] using Y.property)
  have heq : oneHeldIndependentVectorEquiv N X =
      (hL ▸ oneHeldProfileWriter 0 Y.val.1 Y.val.2) := by
    rfl
  rw [heq]
  have hcast {a b : ℕ} (h : a=b) (W : OneHeldWord a ell d m) :
      OneHeldOtherRowsReduced (h ▸ W) ↔ OneHeldOtherRowsReduced W := by
    cases h
    rfl
  exact (hcast hL _).trans (oneHeldProfileWriter_other_rows_iff 0 Y.val.1 Y.val.2)

private theorem firstVector_pass_gate_iff (keepOther : Bool) (N : ℕ)
    (X : OneHeldVectorFamily (ell:=ell) (d:=d) (m:=m) N)
    (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    PassGate keepOther u z (oneHeldIndependentVectorEquiv N X) ↔ PassGate keepOther u z X.2.val :=
  and_congr (oneHeldIndependentVectorEquiv_gate N X u hu z)
    (imp_congr_right (fun _=>vectorWord_other_rows_iff N X))

theorem orientedVectorWordEquiv_pass_gate_iff (keepOther : Bool) (u : Fin 4) (N : ℕ)
    (X : OrientedVectorFamily (ell:=ell) (d:=d) (m:=m) u N) (z : GramWickSlot ell) :
    PassGate keepOther u z (orientedVectorWordEquiv u N X) ↔ PassGate keepOther u z X.2.val := by
  let Y:=oneHeldIndependentVectorEquiv N (alignedVectorEquiv u N X)
  have hi:=alignWord_pass_gate_iff keepOther u z ((alignWord u).symm Y)
  rw [Equiv.apply_symm_apply] at hi
  exact hi.symm.trans ((firstVector_pass_gate_iff keepOther N (alignedVectorEquiv u N X)
    (alignedLeg u) (alignedLeg_ge_two u) z).trans (alignWord_pass_gate_iff keepOther u z X.2.val))

theorem orientedVectorWordEquiv_crossingCount (u : Fin 4) (N : ℕ)
    (X : OrientedVectorFamily (ell:=ell) (d:=d) (m:=m) u N) :
    oneHeldCrossingCount (orientedVectorWordEquiv u N X)=oneHeldCrossingCount X.2.val := by
  let Y:=oneHeldIndependentVectorEquiv N (alignedVectorEquiv u N X)
  have hi:=alignWord_crossingCount u ((alignWord u).symm Y)
  rw [Equiv.apply_symm_apply] at hi
  exact hi.symm.trans ((oneHeldIndependentVectorEquiv_crossingCount N (alignedVectorEquiv u N X)).trans
    (alignWord_crossingCount u X.2.val))

/-- The held row is genuinely externally mated; every other row comes
from the actual chosen first/last reduction. No hrows input is assumed. -/
theorem reducedWordAt_selected_rows (u : Fin 4) (X : ReducedWordAt u n ell d m)
    (z : GramWickSlot ell) (ha : heldAnchor X.val u z) (q : Fin (n+1)) :
    ¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell) X.val.1 (.inr q) := by
  have hA:= (alignWord_anchor_iff u z X.val).mpr ha
  have hs : ∀q : Fin (n+1),¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
      (retainedAttachment ell) (alignWord u X.val).1 (.inr q) :=
    reducedOneHeld_selected_rows (alignedReducedEquiv u X) (alignedLeg u)
      (alignedLeg_ge_two u) z hA
  by_cases hu : u.val < 2
  · intro hq
    have hR:=(oneHeldLeftReflection_physicalSingleton_iff X.val (.inr q)).mpr hq
    exact hs (Fin.rev q) (by simpa only [alignWord,ite_eq_left hu,Sum.map_inr] using hR)
  · simpa only [alignWord,ite_eq_right hu,Equiv.refl_apply] using hs q

noncomputable local instance orientedWordEnumeration (N : ℕ) :
    Fintype (OneHeldWord N ell d m) := Fintype.ofFinite _
noncomputable local instance orientedReducedEnumeration (u : Fin 4) (N : ℕ) :
    Fintype (ReducedWordAt u N ell d m) := Fintype.ofFinite _

noncomputable def passSignedMass (keepOther : Bool) (u : Fin 4) (z : GramWickSlot ell)
    (K : ℕ → ℝ) (N : ℕ) : ℝ :=
  oneHeldGaussianNormalizer (ell:=ell) (d:=d) N*
    ∑W : OneHeldWord N ell d m,if PassGate keepOther u z W then K (oneHeldCrossingCount W) else 0

noncomputable def reducedPassSignedMass (keepOther : Bool) (u : Fin 4) (z : GramWickSlot ell)
    (K : ℕ → ℝ) (N : ℕ) : ℝ :=
  oneHeldGaussianNormalizer (ell:=ell) (d:=d) N*
    ∑W : ReducedWordAt u N ell d m,
      if PassGate keepOther u z W.val then K (oneHeldCrossingCount W.val) else 0

private theorem passWordWeight_const (a : ℝ) {N : ℕ} (f : Fin N → OneHeldProfileToken m) :
    FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>a) f=a^(N-FiniteOptionWord.noneCount f) := by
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

/-- ALL Fin4 held legs and BOTH actual pass selectors. Full numerical
sums precede scalar regrouping; K(A) is arbitrary and may be signed. -/
theorem passSignedMass_vector (keepOther : Bool) (N : ℕ) (u : Fin 4)
    (z : GramWickSlot ell) (K : ℕ → ℝ) :
    passSignedMass (d:=d) (m:=m) keepOther u z K N=
      ∑f : Fin N → OneHeldProfileToken m,
        FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>(d : ℝ)⁻¹^2) f*
          reducedPassSignedMass (d:=d) (m:=m) keepOther u z K (FiniteOptionWord.noneCount f) := by
  have he:=(orientedVectorWordEquiv (ell:=ell) (d:=d) (m:=m) u N).sum_comp
    (fun W=>if PassGate keepOther u z W then K (oneHeldCrossingCount W) else 0)
  unfold passSignedMass
  rw [←he,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have ht :
      (∑W : ReducedWordAt u (oneHeldProfileBase 0 (List.ofFn f)) ell d m,
        if PassGate keepOther u z (orientedVectorWordEquiv u N ⟨f,W⟩) then
          K (oneHeldCrossingCount (orientedVectorWordEquiv u N ⟨f,W⟩)) else 0)=
      ∑W : ReducedWordAt u (oneHeldProfileBase 0 (List.ofFn f)) ell d m,
        if PassGate keepOther u z W.val then K (oneHeldCrossingCount W.val) else 0 := by
    apply Finset.sum_congr rfl
    intro W _
    rw [orientedVectorWordEquiv_crossingCount]
    by_cases h : PassGate keepOther u z W.val
    · rw [ite_eq_left ((orientedVectorWordEquiv_pass_gate_iff keepOther u N ⟨f,W⟩ z).mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun h'=>h ((orientedVectorWordEquiv_pass_gate_iff keepOther u N ⟨f,W⟩ z).mp h')),ite_eq_right h]
  rw [ht,oneHeldBase_ofFn,passWordWeight_const]
  have hn:=oneHeld_full_gaussian_normalizer (FiniteOptionWord.noneCount f)
    (N-FiniteOptionWord.noneCount f) ell d
  have hN : FiniteOptionWord.noneCount f+(N-FiniteOptionWord.noneCount f)=N := by
    have h:=oneHeldFiniteNoneCount_le f
    omega
  rw [hN] at hn
  unfold reducedPassSignedMass oneHeldGaussianNormalizer
  rw [hn]
  ring

theorem passWeightedWord_group (w : OneHeldToken m → ℝ) (N : ℕ) (H : ℕ → ℝ) :
    (∑f : Fin N → OneHeldProfileToken m,FiniteOptionWord.wordWeight w f*H (FiniteOptionWord.noneCount f))=
      ∑k : Fin (N+1),(N.choose k.val : ℝ)*(∑a : OneHeldToken m,w a)^(N-k.val)*H k.val := by
  have hsplit (f : Fin N → OneHeldProfileToken m) :
      FiniteOptionWord.wordWeight w f*H (FiniteOptionWord.noneCount f)=
        ∑k : Fin (N+1),if FiniteOptionWord.noneCount f=k.val then
          FiniteOptionWord.wordWeight w f*H k.val else 0 := by
    let a : Fin (N+1):=⟨FiniteOptionWord.noneCount f,by have h:=oneHeldFiniteNoneCount_le f;omega⟩
    rw [Finset.sum_eq_single a]
    · simp [a]
    · intro k _ hka;rw [ite_eq_right (by intro he;exact hka (Fin.ext he.symm))]
    · intro ha;exact False.elim (ha (Finset.mem_univ a))
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hs:=FiniteOptionWord.signed_word_coefficient w N k.val
  rw [←hs,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> simp_all

/-- Exact first-pass and second-pass binomial laws in one actual family.
Second pass keeps the previously reduced OPPOSITE physical rows. -/
theorem passSignedMass_binomial (keepOther : Bool) (N : ℕ) (u : Fin 4)
    (z : GramWickSlot ell) (K : ℕ → ℝ) {γ : ℝ} (hcal : 2*(m : ℝ)/(d : ℝ)^2=γ) :
    passSignedMass (d:=d) (m:=m) keepOther u z K N=
      ∑k : Fin (N+1),(N.choose k.val : ℝ)*γ^(N-k.val)*
        reducedPassSignedMass (d:=d) (m:=m) keepOther u z K k.val := by
  rw [passSignedMass_vector keepOther N u z K]
  have hs : (∑a : OneHeldToken m,(d : ℝ)⁻¹^2)=γ := by
    rw [Finset.sum_const,Finset.card_univ,oneHeldToken_card,nsmul_eq_mul]
    rw [←hcal]
    push_cast
    rw [div_eq_mul_inv,inv_pow]
  have hg:=passWeightedWord_group (m:=m) (fun _ : OneHeldToken m=>(d : ℝ)⁻¹^2) N
    (fun k=>reducedPassSignedMass (d:=d) (m:=m) keepOther u z K k)
  rwa [hs] at hg

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath.SingletonJoin

end

/-! ## `trace_two_copy_native_forests` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray IndependentLeadingGapLabels)
variable {n ell d m : ℕ}

/-- Original mate involution, not a free pointing action. -/
theorem rawSwap_anchor_iff (P : Raw (n+1) (ell+1)) (u v : Fin 4) :
    P.val (.inl ⟨(Fin.last n,u),0⟩)=.inr ⟨(Fin.last ell,v),0⟩  ↔ 
      (rawSwap P).val (.inl ⟨(Fin.last ell,v),0⟩)=.inr ⟨(Fin.last n,u),0⟩ := by
  constructor
  · intro h
    have hm : P.val (.inr ⟨(Fin.last ell,v),0⟩)=.inl ⟨(Fin.last n,u),0⟩ :=
      (congrArg P.val h).symm.trans (P.property.1 _)
    change Sum.swap (P.val (.inr ⟨(Fin.last ell,v),0⟩))=.inr ⟨(Fin.last n,u),0⟩
    exact congrArg (Sum.swap : Slots (n+1) (ell+1) → Slots (ell+1) (n+1)) hm
  · intro h
    have ht:=congrArg (Sum.swap : Slots (ell+1) (n+1) → Slots (n+1) (ell+1)) h
    simp only [rawSwap_apply,Sum.swap_inl,Sum.swap_inr,Sum.swap_swap] at ht
    have hi:=congrArg P.val ht
    rw [P.property.1] at hi
    exact hi.symm

namespace ProtectedPath

abbrev PointedNumericWord (n ell d m : ℕ) (u v : Fin 4) :=
  {X : ActualNumericWord (n+1) (ell+1) d m //
    X.1.val (.inl ⟨(Fin.last n,u),0⟩)=.inr ⟨(Fin.last ell,v),0⟩}

abbrev PointedLeadingResidual (n ell d m : ℕ) (u v : Fin 4) :=
  {X : PointedNumericWord n ell d m u v //
    CyclicNoLeading (Nat.zero_lt_succ n) X.val.1}

abbrev AnchoredRawResidual (n ell : ℕ) (u : Fin 4) (f : GramTraceFactor ell) :=
  {P : ProperRaw (retainedDegree ell) (retainedFactorCircle ell) ⊥ n //
    NoLeading (retainedDegree ell) (retainedFactorCircle ell) ⊥ P.val P.property ∧
      SourceAnchor P.val u f}

abbrev AnchoredResidualNumeric (n ell d m : ℕ) (u : Fin 4) (f : GramTraceFactor ell) :=
  ΣP : AnchoredRawResidual n ell u f,
    NumericLabels (rawEquiv (Fin.last n) P.val.val) d m

private noncomputable def anchoredResidualRepack (n ell d m : ℕ)
    (u : Fin 4) (f : GramTraceFactor ell) :
    AnchoredResidualNumeric n ell d m u f ≃
      {X : ProperNativeWordAt (ell:=ell) (Fin.last n) d m //
        NoLeading (retainedDegree ell) (retainedFactorCircle ell) ⊥ X.1.val X.1.property ∧
          SourceAnchor X.1.val u f} where
  toFun X:=⟨⟨X.1.val,X.2⟩,X.1.property⟩
  invFun X:=⟨⟨X.val.1,X.property⟩,X.val.2⟩
  left_inv X:=by rcases X with ⟨⟨P,h⟩,L⟩;rfl
  right_inv X:=by rcases X with ⟨⟨P,L⟩,h⟩;rfl

/-- Genuine same-numerical-word equivalence, using the actual crossing
mate to identify all cyclic leading arcs with the protected path sites. -/
noncomputable def selectedAnchoredResidualEquiv (n ell d m : ℕ) (u v : Fin 4) :
    AnchoredResidualNumeric n (ell+1) d m u (Fin.last ell,v) ≃
      PointedLeadingResidual n ell d m u v := by
  let E := (actualNativeWordEquiv (d:=d) (m:=m) (ell:=ell+1) (Fin.last n)).symm
  let F : AnchoredResidualNumeric n (ell+1) d m u (Fin.last ell,v) ≃
      {X : ActualNumericWord (n+1) (ell+1) d m //
        X.1.val (.inl ⟨(Fin.last n,u),0⟩)=.inr ⟨(Fin.last ell,v),0⟩ ∧
          CyclicNoLeading (Nat.zero_lt_succ n) X.1} :=
    (anchoredResidualRepack n (ell+1) d m u (Fin.last ell,v)).trans
    (E.subtypeEquiv (fun X=>by
      change (NoLeading (retainedDegree (ell+1)) (retainedFactorCircle (ell+1)) ⊥
        X.1.val X.1.property ∧ SourceAnchor X.1.val u (Fin.last ell,v))  ↔ 
        ((rawEquiv (Fin.last n) X.1.val).val (.inl ⟨(Fin.last n,u),0⟩)=
          .inr ⟨(Fin.last ell,v),0⟩ ∧
          CyclicNoLeading (Nat.zero_lt_succ n) (rawEquiv (Fin.last n) X.1.val))
      have ha:=sourceAnchor_iff_original (Fin.last n) X.1.val u (Fin.last ell,v)
      have hcross (h : SourceAnchor X.1.val u (Fin.last ell,v)) :
          Crossing (rawEquiv (Fin.last n) X.1.val) (.inl ⟨(Fin.last n,u),0⟩) := by
        change copy ((rawEquiv (Fin.last n) X.1.val).val (.inl ⟨(Fin.last n,u),0⟩)) ≠ 0
        rw [ha.mp h]
        change (1 : Fin 2) ≠ 0
        decide
      constructor
      · rintro ⟨hn,hm⟩
        exact ⟨ha.mp hm,(cyclicNoLeading_iff_actualProper (Fin.last n) X.1.val X.2 u (hcross hm)).mpr hn⟩
      · rintro ⟨hm,hn⟩
        have ha':=ha.mpr hm
        exact ⟨(cyclicNoLeading_iff_actualProper (Fin.last n) X.1.val X.2 u (hcross ha')).mp hn,ha'⟩))
  exact F.trans {
    toFun:=fun X=>⟨⟨X.val,X.property.1⟩,X.property.2⟩
    invFun:=fun X=>⟨X.val.val,X.val.property,X.property⟩
    left_inv:=by rintro ⟨X,h1,h2⟩;rfl
    right_inv:=by rintro ⟨⟨X,h1⟩,h2⟩;rfl }

@[simp] theorem selectedAnchoredResidualEquiv_val (n ell d m : ℕ) (u v : Fin 4)
    (X : AnchoredResidualNumeric n (ell+1) d m u (Fin.last ell,v)) :
    (selectedAnchoredResidualEquiv n ell d m u v X).val.val=
      (⟨rawEquiv (Fin.last n) X.1.val.val,X.2⟩ : ActualNumericWord (n+1) (ell+1) d m) := by
  rcases X with ⟨⟨⟨P,hp⟩,hn,ha⟩,L⟩
  rfl

abbrev ParsedAnchoredNativeFamily (N ell d m : ℕ) (u v : Fin 4) :=
  Σq : Fin (N+1),ΣA : IndependentLeadingGapArray (q.val+1) (N-q.val),
    IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A ×
      PointedLeadingResidual q.val ell d m u v

noncomputable def anchoredNativeMetadataEquiv (N ell d m : ℕ) (u v : Fin 4) :
    AnchoredNativeH1ForestWord N (ell+1) d m u (Fin.last ell,v) ≃
      ParsedAnchoredNativeFamily N ell d m u v where
  toFun X:=⟨X.val.1.1,X.val.1.2.1,X.val.2.2,
    selectedAnchoredResidualEquiv _ ell d m u v
      ⟨⟨X.val.1.2.2.val,X.val.1.2.2.property,X.property⟩,X.val.2.1⟩⟩
  invFun X:=
    let Y := (selectedAnchoredResidualEquiv X.1.val ell d m u v).symm X.2.2.2
    ⟨⟨⟨X.1,X.2.1,⟨Y.1.val,Y.1.property.1⟩⟩,Y.2,X.2.2.1⟩,Y.1.property.2⟩
  left_inv X:=by
    rcases X with ⟨⟨⟨q,A,⟨P,hn⟩⟩,L,G⟩,ha⟩
    exact congrArg
      (fun Y : AnchoredResidualNumeric q.val (ell+1) d m u (Fin.last ell,v)=>
        (⟨⟨⟨q,A,⟨Y.1.val,Y.1.property.1⟩⟩,Y.2,G⟩,Y.1.property.2⟩ :
          AnchoredNativeH1ForestWord N (ell+1) d m u (Fin.last ell,v)))
      ((selectedAnchoredResidualEquiv q.val ell d m u v).symm_apply_apply
        ⟨⟨P,hn,ha⟩,L⟩)
  right_inv X:=by
    rcases X with ⟨q,A,G,Y⟩
    exact congrArg (fun Z=>(⟨q,A,G,Z⟩ : ParsedAnchoredNativeFamily N ell d m u v))
      ((selectedAnchoredResidualEquiv q.val ell d m u v).apply_symm_apply Y)

noncomputable def localAnchoredNativeWordEquiv (N ell d m : ℕ) (u v : Fin 4) :
    ParsedAnchoredNativeFamily N ell d m u v ≃ PointedNumericWord N ell d m u v :=
  (anchoredNativeMetadataEquiv N ell d m u v).symm.trans
    (anchoredNativeH1ForestWordEquiv N u (Fin.last ell,v))

/-- Local residual identity contains no duplicated choice of old labels. -/
theorem anchoredNativeMetadataEquiv_residual (N ell d m : ℕ) (u v : Fin 4)
    (X : ParsedAnchoredNativeFamily N ell d m u v) :
    let Z:=(anchoredNativeMetadataEquiv N ell d m u v).symm X
    (⟨rawEquiv (Fin.last Z.val.1.1.val) Z.val.1.2.2.val.val,Z.val.2.1⟩ :
      ActualNumericWord (Z.val.1.1.val+1) (ell+1) d m)=X.2.2.2.val.val := by
  rcases X with ⟨q,A,G,Y⟩
  let W:=(selectedAnchoredResidualEquiv q.val ell d m u v).symm Y
  have hval:=selectedAnchoredResidualEquiv_val q.val ell d m u v W
  have hY:=congrArg (fun Z : PointedLeadingResidual q.val ell d m u v=>Z.val.val)
    ((selectedAnchoredResidualEquiv q.val ell d m u v).apply_symm_apply Y)
  exact hval.symm.trans hY

/- Other-copy NoLeading is read on the SAME actual residual. -/
theorem localAnchoredNativeWordEquiv_other_noLeading_iff (N ell d m : ℕ) (u v : Fin 4)
    (X : ParsedAnchoredNativeFamily N ell d m u v) :
    CyclicNoLeading (Nat.zero_lt_succ ell)
      (rawSwap (localAnchoredNativeWordEquiv N ell d m u v X).val.1)  ↔ 
      CyclicNoLeading (Nat.zero_lt_succ ell) (rawSwap X.2.2.2.val.val.1) := by
  let Z:=(anchoredNativeMetadataEquiv N ell d m u v).symm X
  have htop : (localAnchoredNativeWordEquiv N ell d m u v X).val.1=
      rawEquiv (Fin.last N)
        (nativeRawForestDecode (retainedDegree (ell+1)) (retainedFactorCircle (ell+1)) ⊥ Z.val.1).val := by
    change (factoredNativeH1ForestWordEquiv (ell:=ell+1) (d:=d) (m:=m) N Z.val).1=_
    exact factoredNativeH1ForestWordEquiv_raw (ell:=ell+1) (d:=d) (m:=m) N Z.val
  have h:=nativeForest_other_cyclic_noLeading_iff N Z.val.1 (Nat.zero_lt_succ ell)
  have hr:=anchoredNativeMetadataEquiv_residual N ell d m u v X
  have heq:=congrArg (fun Y : ActualNumericWord (Z.val.1.1.val+1) (ell+1) d m=>Y.1) hr
  change rawEquiv (Fin.last Z.val.1.1.val) Z.val.1.2.2.val.val=X.2.2.2.val.val.1 at heq
  rw [heq] at h
  rw [htop]
  exact h

theorem localAnchoredNativeWordEquiv_crossingCount (N ell d m : ℕ) (u v : Fin 4)
    (X : ParsedAnchoredNativeFamily N ell d m u v) :
    leftCrossingCount (localAnchoredNativeWordEquiv N ell d m u v X).val.1=
      leftCrossingCount X.2.2.2.val.val.1 := by
  let Z:=(anchoredNativeMetadataEquiv N ell d m u v).symm X
  have htop : (localAnchoredNativeWordEquiv N ell d m u v X).val.1=
      rawEquiv (Fin.last N)
        (nativeRawForestDecode (retainedDegree (ell+1)) (retainedFactorCircle (ell+1)) ⊥ Z.val.1).val := by
    change (factoredNativeH1ForestWordEquiv (ell:=ell+1) (d:=d) (m:=m) N Z.val).1=_
    exact factoredNativeH1ForestWordEquiv_raw (ell:=ell+1) (d:=d) (m:=m) N Z.val
  have h:=factoredNativeH1ForestWordEquiv_crossingCount N Z.val
  have hr:=anchoredNativeMetadataEquiv_residual N ell d m u v X
  have heq:=congrArg (fun Y : ActualNumericWord (Z.val.1.1.val+1) (ell+1) d m=>Y.1) hr
  change rawEquiv (Fin.last Z.val.1.1.val) Z.val.1.2.2.val.val=X.2.2.2.val.val.1 at heq
  rw [factoredNativeH1ForestWordEquiv_raw,heq] at h
  rw [htop]
  exact h

end ProtectedPath
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray IndependentLeadingGapLabels)
variable {n ell d m : ℕ}

def OtherCyclicNoLeading {u v : Fin 4} (X : PointedNumericWord n ell d m u v) : Prop :=
  CyclicNoLeading (Nat.zero_lt_succ ell) (rawSwap X.val.1)

noncomputable def pointedWordSwapEquiv (n ell d m : ℕ) (u v : Fin 4) :
    PointedNumericWord n ell d m u v≃PointedNumericWord ell n d m v u :=
  (actualNumericWordSwapEquiv (k:=n+1) (ell:=ell+1) (d:=d) (m:=m)).subtypeEquiv
    (fun X=>rawSwap_anchor_iff X.1 u v)

@[simp] theorem pointedWordSwapEquiv_raw (n ell d m : ℕ) (u v : Fin 4)
    (X : PointedNumericWord n ell d m u v) :
    (pointedWordSwapEquiv n ell d m u v X).val.1=rawSwap X.val.1 := rfl

theorem pointedWordSwapEquiv_count (n ell d m : ℕ) (u v : Fin 4)
    (X : PointedNumericWord n ell d m u v) :
    leftCrossingCount (pointedWordSwapEquiv n ell d m u v X).val.1=
      leftCrossingCount X.val.1 := rawSwap_leftCrossingCount _

/-- The first selected NoLeading gate becomes the second decoder's
OTHER-copy gate; the literal row/slot rotation is not inferred. -/
noncomputable def pointedLeadingResidualSwapEquiv (n ell d m : ℕ) (u v : Fin 4) :
    PointedLeadingResidual n ell d m u v≃
      {X : PointedNumericWord ell n d m v u //OtherCyclicNoLeading X} :=
  (pointedWordSwapEquiv n ell d m u v).subtypeEquiv (fun X=>by
    change CyclicNoLeading (Nat.zero_lt_succ n) X.val.1 ↔ 
      CyclicNoLeading (Nat.zero_lt_succ n) (rawSwap (rawSwap X.val.1))
    rw [rawSwap_swap])

abbrev DoubleLeadingResidual (n ell d m : ℕ) (u v : Fin 4) :=
  {X : PointedNumericWord n ell d m u v //
    CyclicNoLeading (Nat.zero_lt_succ n) X.val.1 ∧ OtherCyclicNoLeading X}

noncomputable def doubleLeadingResidualSwapEquiv (n ell d m : ℕ) (u v : Fin 4) :
    DoubleLeadingResidual n ell d m u v≃DoubleLeadingResidual ell n d m v u :=
  (pointedWordSwapEquiv n ell d m u v).subtypeEquiv (fun X=>by
    change (CyclicNoLeading (Nat.zero_lt_succ n) X.val.1 ∧
      CyclicNoLeading (Nat.zero_lt_succ ell) (rawSwap X.val.1)) ↔ 
      (CyclicNoLeading (Nat.zero_lt_succ ell) (rawSwap X.val.1) ∧
        CyclicNoLeading (Nat.zero_lt_succ n) (rawSwap (rawSwap X.val.1)))
    rw [rawSwap_swap]
    exact and_comm)

abbrev OtherRestrictedParsedFamily (N ell d m : ℕ) (u v : Fin 4) :=
  Σq : Fin (N+1),ΣA : IndependentLeadingGapArray (q.val+1) (N-q.val),
    IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A ×
      DoubleLeadingResidual q.val ell d m u v

private noncomputable def otherParsedGateRepack (N ell d m : ℕ) (u v : Fin 4) :
    OtherRestrictedParsedFamily N ell d m u v≃
      {Z : ParsedAnchoredNativeFamily N ell d m u v //OtherCyclicNoLeading Z.2.2.2.val} where
  toFun X:=⟨⟨X.1,X.2.1,X.2.2.1,⟨X.2.2.2.val,X.2.2.2.property.1⟩⟩,X.2.2.2.property.2⟩
  invFun X:=⟨X.val.1,X.val.2.1,X.val.2.2.1,
    ⟨X.val.2.2.2.val,X.val.2.2.2.property,X.property⟩⟩
  left_inv X:=by rcases X with ⟨q,A,G,⟨Y,h1,h2⟩⟩;rfl
  right_inv X:=by rcases X with ⟨⟨q,A,G,⟨Y,h1⟩⟩,h2⟩;rfl

/-- Other-copy transport is proved from computed old slots before
restricting the complete actual second numerical decoder. -/
noncomputable def otherRestrictedParsedWordEquiv (N ell d m : ℕ) (u v : Fin 4) :
    OtherRestrictedParsedFamily N ell d m u v≃
      {X : PointedNumericWord N ell d m u v //OtherCyclicNoLeading X} :=
  (otherParsedGateRepack N ell d m u v).trans
    ((localAnchoredNativeWordEquiv N ell d m u v).subtypeEquiv
      (fun X=>(localAnchoredNativeWordEquiv_other_noLeading_iff N ell d m u v X).symm))

theorem otherRestrictedParsedWordEquiv_count (N ell d m : ℕ) (u v : Fin 4)
    (X : OtherRestrictedParsedFamily N ell d m u v) :
    leftCrossingCount (otherRestrictedParsedWordEquiv N ell d m u v X).val.val.1=
      leftCrossingCount X.2.2.2.val.val.1 := by
  rcases X with ⟨q,A,G,⟨Y,h1,h2⟩⟩
  exact localAnchoredNativeWordEquiv_crossingCount N ell d m u v ⟨q,A,G,⟨Y,h1⟩⟩

abbrev InnerSecondForest (q R d m : ℕ) (u v : Fin 4) :=
  Σr : Fin (R+1),ΣA : IndependentLeadingGapArray (r.val+1) (R-r.val),
    IndependentLeadingGapLabels d m (r.val+1) (R-r.val) A ×
      DoubleLeadingResidual q r.val d m u v

noncomputable def innerSecondForestEquiv (q R d m : ℕ) (u v : Fin 4) :
    InnerSecondForest q R d m u v≃PointedLeadingResidual q R d m u v :=
  (Equiv.sigmaCongrRight (fun (r : Fin (R+1))=>
    Equiv.sigmaCongrRight (fun (_A : IndependentLeadingGapArray (r.val+1) (R-r.val))=>
      Equiv.prodCongr (Equiv.refl _) (doubleLeadingResidualSwapEquiv q r.val d m u v)))).trans
      ((otherRestrictedParsedWordEquiv R q d m v u).trans
        (pointedLeadingResidualSwapEquiv q R d m u v).symm)

theorem innerSecondForestEquiv_count (q R d m : ℕ) (u v : Fin 4)
    (X : InnerSecondForest q R d m u v) :
    leftCrossingCount (innerSecondForestEquiv q R d m u v X).val.val.1=
      leftCrossingCount X.2.2.2.val.val.1 := by
  let Y : OtherRestrictedParsedFamily R q d m v u :=
    ⟨X.1,X.2.1,X.2.2.1,doubleLeadingResidualSwapEquiv q X.1.val d m u v X.2.2.2⟩
  let Z:=otherRestrictedParsedWordEquiv R q d m v u Y
  let E:=pointedLeadingResidualSwapEquiv q R d m u v
  have hswap:=pointedWordSwapEquiv_count q R d m u v (E.symm Z).val
  have hZ:=congrArg (fun W : {W : PointedNumericWord R q d m v u //OtherCyclicNoLeading W}=>
    leftCrossingCount W.val.val.1) (E.apply_symm_apply Z)
  have hfirst : leftCrossingCount (E.symm Z).val.val.1=leftCrossingCount Z.val.val.1 :=
    hswap.symm.trans hZ
  have hlocal:=otherRestrictedParsedWordEquiv_count R q d m v u Y
  have hlast:=pointedWordSwapEquiv_count q X.1.val d m u v X.2.2.2.val
  exact hfirst.trans (hlocal.trans hlast)

abbrev TwoCopyNativeFamily (N R d m : ℕ) (u v : Fin 4) :=
  Σq : Fin (N+1),ΣA : IndependentLeadingGapArray (q.val+1) (N-q.val),
    IndependentLeadingGapLabels d m (q.val+1) (N-q.val) A ×
      InnerSecondForest q.val R d m u v

/-- Both full leading families are composed; no retained numerical label
is chosen twice. Both cyclic NoLeading gates are genuine output facts. -/
noncomputable def twoCopyNativeWordEquiv (N R d m : ℕ) (u v : Fin 4) :
    TwoCopyNativeFamily N R d m u v≃PointedNumericWord N R d m u v :=
  (Equiv.sigmaCongrRight (fun (q : Fin (N+1))=>
    Equiv.sigmaCongrRight (fun (_A : IndependentLeadingGapArray (q.val+1) (N-q.val))=>
      Equiv.prodCongr (Equiv.refl _) (innerSecondForestEquiv q.val R d m u v)))).trans
      (localAnchoredNativeWordEquiv N R d m u v)

theorem twoCopyNativeWordEquiv_count (N R d m : ℕ) (u v : Fin 4)
    (X : TwoCopyNativeFamily N R d m u v) :
    leftCrossingCount (twoCopyNativeWordEquiv N R d m u v X).val.1=
      leftCrossingCount X.2.2.2.2.2.2.val.val.1 := by
  let Z : ParsedAnchoredNativeFamily N R d m u v :=
    ⟨X.1,X.2.1,X.2.2.1,innerSecondForestEquiv X.1.val R d m u v X.2.2.2⟩
  exact (localAnchoredNativeWordEquiv_crossingCount N R d m u v Z).trans
    (innerSecondForestEquiv_count X.1.val R d m u v X.2.2.2)

abbrev WholeLeadingLabels (g total d m : ℕ) :=
  ΣA : IndependentLeadingGapArray g total,IndependentLeadingGapLabels d m g total A

abbrev GroupedTwoCopyNativeFamily (N R d m : ℕ) (u v : Fin 4) :=
  Σq : Fin (N+1),Σr : Fin (R+1),WholeLeadingLabels (q.val+1) (N-q.val) d m ×
    (WholeLeadingLabels (r.val+1) (R-r.val) d m × DoubleLeadingResidual q.val r.val d m u v)

private noncomputable def groupedTwoCopyRepack (N R d m : ℕ) (u v : Fin 4) :
    GroupedTwoCopyNativeFamily N R d m u v≃TwoCopyNativeFamily N R d m u v where
  toFun X:=⟨X.1,X.2.2.1.1,X.2.2.1.2,X.2.1,X.2.2.2.1.1,X.2.2.2.1.2,X.2.2.2.2⟩
  invFun X:=⟨X.1,X.2.2.2.1,⟨X.2.1,X.2.2.1⟩,
    ⟨X.2.2.2.2.1,X.2.2.2.2.2.1⟩,X.2.2.2.2.2.2⟩
  left_inv X:=by rcases X with ⟨q,r,⟨A,G⟩,⟨B,H⟩,Y⟩;rfl
  right_inv X:=by rcases X with ⟨q,A,G,r,B,H,Y⟩;rfl

noncomputable def groupedTwoCopyNativeWordEquiv (N R d m : ℕ) (u v : Fin 4) :
    GroupedTwoCopyNativeFamily N R d m u v≃PointedNumericWord N R d m u v :=
  (groupedTwoCopyRepack N R d m u v).trans (twoCopyNativeWordEquiv N R d m u v)

theorem groupedTwoCopyNativeWordEquiv_count (N R d m : ℕ) (u v : Fin 4)
    (X : GroupedTwoCopyNativeFamily N R d m u v) :
    leftCrossingCount (groupedTwoCopyNativeWordEquiv N R d m u v X).val.1=
      leftCrossingCount X.2.2.2.2.val.val.1 := by
  exact twoCopyNativeWordEquiv_count N R d m u v (groupedTwoCopyRepack N R d m u v X)

noncomputable local instance twoNativeWordFintype (k ell d m : ℕ) :
    Fintype (ActualNumericWord k ell d m) := Fintype.ofFinite _
noncomputable local instance twoNativeWholeLeadingFintype (g total d m : ℕ) :
    Fintype (WholeLeadingLabels g total d m) := Fintype.ofFinite _
noncomputable local instance twoNativeDoubleLeadingFintype (q r d m : ℕ) (u v : Fin 4) :
    Fintype (DoubleLeadingResidual q r d m u v) := Fintype.ofFinite _
noncomputable local instance groupedTwoNativeFintype (N R d m : ℕ) (u v : Fin 4) :
    Fintype (GroupedTwoCopyNativeFamily N R d m u v) := by
  unfold GroupedTwoCopyNativeFamily
  infer_instance

/-- ALL original signed numerical weights are reindexed exactly. -/
theorem sum_pointed_original_eq_twoCopyNative (N R d m : ℕ) (u v : Fin 4)
    (F : PointedNumericWord N R d m u v → ℝ) :
    (∑X,F X)=∑Z : GroupedTwoCopyNativeFamily N R d m u v,
      F (groupedTwoCopyNativeWordEquiv N R d m u v Z) :=
  ((groupedTwoCopyNativeWordEquiv N R d m u v).sum_comp F).symm

theorem wholeLeadingLabels_normalized_card (g total d m : ℕ) :
    (Nat.card (WholeLeadingLabels g total d m) : ℝ)*(d : ℝ)⁻¹^(2*total)=
      PowerSeries.coeff total ((gramLocalTreeWeightSeries d m)^g) := by
  rw [WholeLeadingLabels,Nat.card_sigma,Nat.cast_sum,Finset.sum_mul]
  exact VerticalRootPairGramWick.FreeInterval.independentLeadingGapLabels_normalized_sum d m g total

noncomputable def doubleLeadingReciprocalMass (q r d m : ℕ) (u v : Fin 4) : ℝ :=
  (d : ℝ)⁻¹^(2*(q+r+2))*
    ∑Y : DoubleLeadingResidual q r d m u v,(leftCrossingCount Y.val.val.1 : ℝ)⁻¹

/-- The complete simultaneous product T^(q+1)*T^(r+1), with BOTH original
protected edges in the Wick normalization and actual reciprocalA INSIDE
the reduced numerical family. Every numerical coincidence is retained. -/
theorem pointedReciprocalMass_eq_two_tree_convolution (N R d m : ℕ) (u v : Fin 4) :
    (d : ℝ)⁻¹^(2*(N+R+2))*
      (∑X : PointedNumericWord N R d m u v,(leftCrossingCount X.val.1 : ℝ)⁻¹)=
      ∑q : Fin (N+1),∑r : Fin (R+1),
        PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1))*
        PowerSeries.coeff (R-r.val) ((gramLocalTreeWeightSeries d m)^(r.val+1))*
        doubleLeadingReciprocalMass q.val r.val d m u v := by
  rw [sum_pointed_original_eq_twoCopyNative N R d m u v]
  simp_rw [groupedTwoCopyNativeWordEquiv_count]
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  let A:=WholeLeadingLabels (q.val+1) (N-q.val) d m
  let B:=WholeLeadingLabels (r.val+1) (R-r.val) d m
  have hsum :
      (∑Z : A×(B×DoubleLeadingResidual q.val r.val d m u v),
        (leftCrossingCount Z.2.2.val.val.1 : ℝ)⁻¹)=
        (Nat.card A : ℝ)*(Nat.card B : ℝ)*
          ∑Y : DoubleLeadingResidual q.val r.val d m u v,(leftCrossingCount Y.val.val.1 : ℝ)⁻¹ := by
    simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Nat.card_eq_fintype_card]
    ring
  have hN : 2*(N+R+2)=2*(N-q.val)+2*(R-r.val)+2*(q.val+r.val+2) := by
    have hq:=q.isLt
    have hr:=r.isLt
    omega
  rw [hsum,hN,pow_add,pow_add]
  calc
    _=((Nat.card A : ℝ)*(d : ℝ)⁻¹^(2*(N-q.val)))*
      ((Nat.card B : ℝ)*(d : ℝ)⁻¹^(2*(R-r.val)))*
      ((d : ℝ)⁻¹^(2*(q.val+r.val+2))*
        ∑Y : DoubleLeadingResidual q.val r.val d m u v,(leftCrossingCount Y.val.val.1 : ℝ)⁻¹) := by ring
    _=_ := by
      rw [wholeLeadingLabels_normalized_card,wholeLeadingLabels_normalized_card]
      rfl

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end
