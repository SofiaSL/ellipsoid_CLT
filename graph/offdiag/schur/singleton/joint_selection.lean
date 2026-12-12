import graph.offdiag.schur.singleton.forest_signed_sum
import graph.offdiag.schur.singleton.other
import graph.offdiag.schur.native.forest_other_selection
import graph.offdiag.schur.actual.forest_iterate

/-!
# Joint selection

This module collects the following parts, each in its own section:

- `selection_signed_sum`: Exact signed singleton summation preserves every already processed copy. The selector is the actual original raw NoLeading predicate, and its invariance follows from literal other-copy slot/mate trans
- `joint_selection`: The actual scalar strip selector retains NoLeading in every copy and true non-singleton free rows in each already processed copy. Every Option token is summed with its original sign and arbitrary samp
-/

/-! ## `selection_signed_sum` -/

section

/-! Exact signed singleton summation preserves every already processed
copy. The selector is the actual original raw NoLeading predicate, and
its invariance follows from literal other-copy slot/mate transport. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

section Selection
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)
  (S : Finset I) (hb : b ∉ S)

noncomputable def singletonWordSelection {n : ℕ} (X : ProperChartWord τ l s b n d m) : ℝ :=
  actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n X.1)

include hb in
 omit [Fintype I] in
 theorem singletonProfileWriter_selection (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) :
    singletonWordSelection τ l s b S (singletonProfileWriter τ l s b i xs X)=
      singletonWordSelection τ l s b S X.val := by
  have he : ActualNoLeadingOn τ (setLength l b (singletonProfileLength i xs)) s S
      (rawPairingEquiv τ l s b (singletonProfileLength i xs) (singletonProfileWriter τ l s b i xs X).1) ↔
      ActualNoLeadingOn τ (setLength l b (singletonProfileBase i xs)) s S
        (rawPairingEquiv τ l s b (singletonProfileBase i xs) X.val.1) := by
    constructor
    · intro h c hc
      have hcb : c≠b := by intro hh;subst c;exact hb hc
      exact (singletonProfileWriter_other_noLeadingRaw_iff τ l s b i xs X c hcb).mp (h c hc)
    · intro h c hc
      have hcb : c≠b := by intro hh;subst c;exact hb hc
      exact (singletonProfileWriter_other_noLeadingRaw_iff τ l s b i xs X c hcb).mpr (h c hc)
  unfold singletonWordSelection actualNoLeadingIndicator
  rw [propext he]

include hb in
 omit [Fintype I] in
 theorem singletonNoLeadingAtEquiv_selection (N : ℕ)
    (X : NoLeadingSingletonProfilesAt τ l s b (d:=d) (m:=m) N) :
    singletonWordSelection τ l s b S (singletonNoLeadingAtEquiv τ l s b N X).val=
      singletonWordSelection τ l s b S X.val.val.2.val := by
  have hf:=singletonSigmaFiberValue (NoLeadingProperChartWord τ l s b (d:=d) (m:=m))
    (fun n X=>singletonWordSelection τ l s b S X.val) N (singletonNoLeadingIndexEquiv τ l s b N X)
  change singletonWordSelection τ l s b S (singletonNoLeadingAtEquiv τ l s b N X).val=
    singletonWordSelection τ l s b S (singletonProfileWriter τ l s b 0 X.val.val.1 X.val.val.2) at hf
  exact hf.trans (singletonProfileWriter_selection τ l s b S hb 0 X.val.val.1 X.val.val.2)

include hb in
 omit [Fintype I] in
 theorem singletonIndependentVectorEquiv_selection (N : ℕ)
    (X : SingletonVectorFamily τ l s b (d:=d) (m:=m) N) :
    singletonWordSelection τ l s b S (singletonIndependentVectorEquiv τ l s b N X).val=
      singletonWordSelection τ l s b S X.2.val.val :=
  singletonNoLeadingAtEquiv_selection τ l s b S hb N (singletonVectorProfileAtEquiv τ l s b N X)

noncomputable local instance singletonSelectedRawFintype (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) := by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

noncomputable local instance singletonSelectedUpperFintype (n : ℕ) :
    Fintype (NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n) := Fintype.ofFinite _
noncomputable local instance singletonSelectedReducedFintype (n : ℕ) :
    Fintype (NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n) := by
  let f : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n → NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n :=
    fun X=>⟨X.val.val,X.property⟩
  have hf : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Z : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n => Z.val) h
  letI : Finite (NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n) := Finite.of_injective f hf
  exact Fintype.ofFinite _

variable (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
noncomputable def singletonSelectedNoLeadingSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n,
    singletonWordSelection τ l s b S X.val*properChartSignedWeight τ l s b kind X.val
noncomputable def singletonSelectedReducedSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n,
    singletonWordSelection τ l s b S X.val.val*properChartSignedWeight τ l s b kind X.val.val

include hb in
 theorem singletonSelectedSigned_vector_reindex (N : ℕ) :
    singletonSelectedNoLeadingSignedMass (m:=m) τ l s b S kind N=
      ∑f : Fin N → SingletonProfileToken m,(d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f))*
        singletonSelectedReducedSignedMass (m:=m) τ l s b S kind (FiniteOptionWord.noneCount f) := by
  let E:=singletonIndependentVectorEquiv τ l s b (d:=d) (m:=m) N
  have he:=E.sum_comp (fun X=>singletonWordSelection τ l s b S X.val*properChartSignedWeight τ l s b kind X.val)
  change (∑X : SingletonVectorFamily τ l s b (d:=d) (m:=m) N,
    singletonWordSelection τ l s b S (E X).val*properChartSignedWeight τ l s b kind (E X).val)=
      singletonSelectedNoLeadingSignedMass (m:=m) τ l s b S kind N at he
  rw [←he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f hf
  have hp (X : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase 0 (List.ofFn f))) :
      singletonWordSelection τ l s b S (E ⟨f,X⟩).val*properChartSignedWeight τ l s b kind (E ⟨f,X⟩).val=
        (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f))*
          (singletonWordSelection τ l s b S X.val.val*properChartSignedWeight τ l s b kind X.val.val) := by
    rw [singletonIndependentVectorEquiv_selection τ l s b S hb,
      singletonIndependentVectorEquiv_signed_weight]
    ring
  simp_rw [hp]
  rw [←Finset.mul_sum]
  change _*singletonSelectedReducedSignedMass (m:=m) τ l s b S kind (singletonProfileBase 0 (List.ofFn f))=_
  rw [singletonProfileBase_ofFn]

include hb in
 theorem singletonSelectedNoLeadingSignedMass_binomial (N : ℕ) :
    singletonSelectedNoLeadingSignedMass (m:=m) τ l s b S kind N=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(N-n.val)*
        singletonSelectedReducedSignedMass (m:=m) τ l s b S kind n.val := by
  rw [singletonSelectedSigned_vector_reindex τ l s b S hb kind N]
  have hs:=singletonWeightedWord_group (fun _ : SingletonToken m=>(d : ℝ)⁻¹^2) N
    (singletonSelectedReducedSignedMass (m:=m) τ l s b S kind)
  have hweight (f : Fin N → SingletonProfileToken m) :
      FiniteOptionWord.wordWeight (fun _ : SingletonToken m=>(d : ℝ)⁻¹^2) f=
        (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f)) := by
    rw [singletonWordWeight_const,←pow_mul]
  simp_rw [hweight] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro n hn
  have hc : (∑a : SingletonToken m,(d : ℝ)⁻¹^2)=2*(m : ℝ)*(d : ℝ)⁻¹^2 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,singletonToken_card,Nat.cast_mul,Nat.cast_ofNat]
  rw [hc]

 theorem singletonSelectedNoLeadingSignedMass_eq_native (n : ℕ) :
    singletonSelectedNoLeadingSignedMass (m:=m) τ l s b S kind n=
      ∑P : SingletonNativeNoLeadingRaw τ l s b n,
        actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n P.val.val)*
          nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val.val kind := by
  let E:=singletonNativeNoLeadingWordEquiv τ l s b (d:=d) (m:=m) n
  have he:=E.sum_comp (fun X=>singletonWordSelection τ l s b S X.val*properChartSignedWeight τ l s b kind X.val)
  change (∑Z,singletonWordSelection τ l s b S (E Z).val*properChartSignedWeight τ l s b kind (E Z).val)=
    singletonSelectedNoLeadingSignedMass (m:=m) τ l s b S kind n at he
  rw [←he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P hP
  rw [nativeSignedRootMass_physical_normalization]
  change (∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val) d m,
    actualNoLeadingIndicator τ (setLength l b n) s S (rawPairingEquiv τ l s b n P.val.val)*
      ((∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
        (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b n)))))=_
  rw [←Finset.mul_sum,←Finset.sum_mul]

end Selection
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `joint_selection` -/

section

/-! The actual scalar strip selector retains NoLeading in every copy
and true non-singleton free rows in each already processed copy. Every
Option token is summed with its original sign and arbitrary sample label. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

 def ActualNoLaterSingletonOn (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (R : Finset I) (P : RawPairing τ l s) : Prop :=
  ∀c ∈ R,ActualCopyNoLaterSingleton τ l s P c

omit [Fintype I] in
noncomputable def actualNoLaterSingletonIndicator (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (R : Finset I) (P : RawPairing τ l s) : ℝ := if ActualNoLaterSingletonOn τ l s R P then 1 else 0

 omit [Fintype I] in
 theorem actualNoLaterSingletonOn_insert (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (R : Finset I) (P : RawPairing τ l s) :
    ActualNoLaterSingletonOn τ l s (insert b R) P ↔
      ActualCopyNoLaterSingleton τ l s P b ∧ ActualNoLaterSingletonOn τ l s R P := by
  constructor
  · intro h
    exact ⟨h b (Finset.mem_insert_self b R),fun c hc=>h c (Finset.mem_insert_of_mem hc)⟩
  · rintro ⟨hb,hR⟩ c hc
    rcases Finset.mem_insert.mp hc with hcb|hc
    · subst c;exact hb
    · exact hR c hc

 omit [Fintype I] in
 theorem actualNoLaterSingletonIndicator_insert (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (R : Finset I) (P : RawPairing τ l s) :
    actualNoLaterSingletonIndicator τ l s (insert b R) P=
      if ActualCopyNoLaterSingleton τ l s P b then actualNoLaterSingletonIndicator τ l s R P else 0 := by
  unfold actualNoLaterSingletonIndicator
  rw [actualNoLaterSingletonOn_insert]
  split_ifs <;> simp_all

section Joint
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I) (R : Finset I) (hb : b ∉ R)

noncomputable def singletonJointSelection {n : ℕ} (X : ProperChartWord τ l s b n d m) : ℝ :=
  singletonWordSelection τ l s b (Finset.univ.erase b) X*
    actualNoLaterSingletonIndicator τ (setLength l b n) s R (rawPairingEquiv τ l s b n X.1)

include hb in
 theorem singletonProfileWriter_jointSelection (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) :
    singletonJointSelection τ l s b R (singletonProfileWriter τ l s b i xs X)=
      singletonJointSelection τ l s b R X.val := by
  have he : ActualNoLaterSingletonOn τ (setLength l b (singletonProfileLength i xs)) s R
      (rawPairingEquiv τ l s b (singletonProfileLength i xs) (singletonProfileWriter τ l s b i xs X).1) ↔
      ActualNoLaterSingletonOn τ (setLength l b (singletonProfileBase i xs)) s R
        (rawPairingEquiv τ l s b (singletonProfileBase i xs) X.val.1) := by
    constructor
    · intro h c hc
      have hcb : c≠b := by intro hh;subst c;exact hb hc
      exact (singletonProfileWriter_other_rows_iff τ l s b i xs X c hcb).mp (h c hc)
    · intro h c hc
      have hcb : c≠b := by intro hh;subst c;exact hb hc
      exact (singletonProfileWriter_other_rows_iff τ l s b i xs X c hcb).mpr (h c hc)
  unfold singletonJointSelection
  rw [singletonProfileWriter_selection τ l s b (Finset.univ.erase b) (by simp)]
  unfold actualNoLaterSingletonIndicator
  rw [propext he]

include hb in
 theorem singletonNoLeadingAtEquiv_jointSelection (N : ℕ)
    (X : NoLeadingSingletonProfilesAt τ l s b (d:=d) (m:=m) N) :
    singletonJointSelection τ l s b R (singletonNoLeadingAtEquiv τ l s b N X).val=
      singletonJointSelection τ l s b R X.val.val.2.val := by
  have hf:=singletonSigmaFiberValue (NoLeadingProperChartWord τ l s b (d:=d) (m:=m))
    (fun n X=>singletonJointSelection τ l s b R X.val) N (singletonNoLeadingIndexEquiv τ l s b N X)
  change singletonJointSelection τ l s b R (singletonNoLeadingAtEquiv τ l s b N X).val=
    singletonJointSelection τ l s b R (singletonProfileWriter τ l s b 0 X.val.val.1 X.val.val.2) at hf
  exact hf.trans (singletonProfileWriter_jointSelection τ l s b R hb 0 X.val.val.1 X.val.val.2)

include hb in
 theorem singletonIndependentVectorEquiv_jointSelection (N : ℕ)
    (X : SingletonVectorFamily τ l s b (d:=d) (m:=m) N) :
    singletonJointSelection τ l s b R (singletonIndependentVectorEquiv τ l s b N X).val=
      singletonJointSelection τ l s b R X.2.val.val :=
  singletonNoLeadingAtEquiv_jointSelection τ l s b R hb N (singletonVectorProfileAtEquiv τ l s b N X)

noncomputable local instance singletonJointRawFintype (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) := by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

noncomputable local instance singletonJointUpperFintype (n : ℕ) :
    Fintype (NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n) := Fintype.ofFinite _
noncomputable local instance singletonJointReducedFintype (n : ℕ) :
    Fintype (NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n) := by
  let f : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n → NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n :=
    fun X=>⟨X.val.val,X.property⟩
  have hf : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Z : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n => Z.val) h
  letI : Finite (NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n) := Finite.of_injective f hf
  exact Fintype.ofFinite _

variable (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
noncomputable def singletonJointNoLeadingSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n,
    singletonJointSelection τ l s b R X.val*properChartSignedWeight τ l s b kind X.val
noncomputable def singletonJointReducedSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n,
    singletonJointSelection τ l s b R X.val.val*properChartSignedWeight τ l s b kind X.val.val

include hb in
 theorem singletonJointSigned_vector_reindex (N : ℕ) :
    singletonJointNoLeadingSignedMass (m:=m) τ l s b R kind N=
      ∑f : Fin N → SingletonProfileToken m,(d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f))*
        singletonJointReducedSignedMass (m:=m) τ l s b R kind (FiniteOptionWord.noneCount f) := by
  let E:=singletonIndependentVectorEquiv τ l s b (d:=d) (m:=m) N
  have he:=E.sum_comp (fun X=>singletonJointSelection τ l s b R X.val*properChartSignedWeight τ l s b kind X.val)
  change (∑X : SingletonVectorFamily τ l s b (d:=d) (m:=m) N,
    singletonJointSelection τ l s b R (E X).val*properChartSignedWeight τ l s b kind (E X).val)=
      singletonJointNoLeadingSignedMass (m:=m) τ l s b R kind N at he
  rw [←he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f hf
  have hp (X : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase 0 (List.ofFn f))) :
      singletonJointSelection τ l s b R (E ⟨f,X⟩).val*properChartSignedWeight τ l s b kind (E ⟨f,X⟩).val=
        (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f))*
          (singletonJointSelection τ l s b R X.val.val*properChartSignedWeight τ l s b kind X.val.val) := by
    rw [singletonIndependentVectorEquiv_jointSelection τ l s b R hb,
      singletonIndependentVectorEquiv_signed_weight]
    ring
  simp_rw [hp]
  rw [←Finset.mul_sum]
  change _*singletonJointReducedSignedMass (m:=m) τ l s b R kind (singletonProfileBase 0 (List.ofFn f))=_
  rw [singletonProfileBase_ofFn]

include hb in
 theorem singletonJointNoLeadingSignedMass_binomial (N : ℕ) :
    singletonJointNoLeadingSignedMass (m:=m) τ l s b R kind N=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(N-n.val)*
        singletonJointReducedSignedMass (m:=m) τ l s b R kind n.val := by
  rw [singletonJointSigned_vector_reindex τ l s b R hb kind N]
  have hs:=singletonWeightedWord_group (fun _ : SingletonToken m=>(d : ℝ)⁻¹^2) N
    (singletonJointReducedSignedMass (m:=m) τ l s b R kind)
  have hweight (f : Fin N → SingletonProfileToken m) :
      FiniteOptionWord.wordWeight (fun _ : SingletonToken m=>(d : ℝ)⁻¹^2) f=
        (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f)) := by
    rw [singletonWordWeight_const,←pow_mul]
  simp_rw [hweight] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro n hn
  have hc : (∑a : SingletonToken m,(d : ℝ)⁻¹^2)=2*(m : ℝ)*(d : ℝ)⁻¹^2 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,singletonToken_card,Nat.cast_mul,Nat.cast_ofNat]
  rw [hc]

end Joint
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
