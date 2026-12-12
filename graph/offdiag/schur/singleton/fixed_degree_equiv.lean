import graph.offdiag.schur.singleton.profile
import graph.stationary.source_singleton_no_leading

/-!
# Fixed degree equiv

This module collects the following parts, each in its own section:

- `profile_metadata`: The complete actual strip codec preserves the same NoLeading raw base, its true dimension deficit and every signed output coordinate. The fresh sample labels remain arbitrary, including coincidences.
- `no_leading_strip_equiv`: A complete independent singleton-strip family on the same genuine NoLeading residual. The equivalence recovers the whole proper raw word, all numerical labels, orientations and true reduced physical r
- `profile_signed_weight`: Pointwise signed weight of the complete genuine strip codec. All output coordinates and their signs are retained. Each independent token contributes exactly d inverse squared; no absolute values occur
- `fixed_degree_equiv`: Exact fixed-original-length restriction of the complete strip codec, together with its signed pointwise weight. The restriction uses only the proved literal length law and actual family inverses.
-/

/-! ## `profile_metadata` -/

section

/-! The complete actual strip codec preserves the same NoLeading raw
base, its true dimension deficit and every signed output coordinate.
The fresh sample labels remain arbitrary, including coincidences. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}
section Metadata
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

 omit [Fintype I] in
 theorem properChartWord_gramProper {n : ℕ} (X : ProperChartWord τ l s b n d m) :
    StationaryGramSource.LeadingInterval.GramProper (retainedDegree τ l s b)
      (retainedFactorCircle τ l b) ⊥ X.1 :=
  StationaryGramSource.LeadingInterval.gramProper_of_label_distinct _ _ _ X.1 X.2.val.2
    X.2.property.selectedGram_distinct

def ProperChartNoLeading {n : ℕ} (X : ProperChartWord τ l s b n d m) : Prop :=
  StationaryGramSource.LeadingInterval.NoLeading (retainedDegree τ l s b)
    (retainedFactorCircle τ l b) ⊥ X.1 (properChartWord_gramProper τ l s b X)

noncomputable def properChartDeficit {n : ℕ} (X : ProperChartWord τ l s b n d m) : ℤ :=
  mixedRawDimensionDeficit τ (setLength l b n) s (rawPairingEquiv τ l s b n X.1)

noncomputable def properChartOutput {n : ℕ} (X : ProperChartWord τ l s b n d m) (c : I) : Fin d :=
  X.2.val.2 (Quotient.mk _ (.inl (.inr (.inr c))))

 omit [Fintype I] in
 theorem unifiedSingletonWord_noLeading_iff {n : ℕ} (i : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    ProperChartNoLeading τ l s b (unifiedSingletonWord τ l s b i X) ↔ ProperChartNoLeading τ l s b X.2.1 := by
  by_cases hi : i.val < n
  · rw [unifiedSingletonWord_internal τ l s b i hi X]
    exact StationaryGramSource.LeadingInterval.singletonRawInsert_noLeading_iff
      (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ (⟨i.val,hi⟩ : Fin n) X.1 X.2.1.1
      (properChartWord_gramProper τ l s b X.2.1)
      (properChartWord_gramProper τ l s b (singletonPrimitiveWord τ l s b (⟨i.val,hi⟩ : Fin n) X))
  · rw [unifiedSingletonWord_terminal τ l s b i hi X]
    exact StationaryGramSource.LeadingInterval.terminalRawInsert_noLeading_iff
      (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ (rightBoundaryEmbedding τ l b)
      (rightBoundaryFactor_degree τ l s b) X.1 X.2.1.1
      (properChartWord_gramProper τ l s b X.2.1)
      (properChartWord_gramProper τ l s b (terminalSingletonPrimitiveWord τ l s b X))

 theorem unifiedSingletonWord_deficit {n : ℕ} (i : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    properChartDeficit τ l s b (unifiedSingletonWord τ l s b i X)=properChartDeficit τ l s b X.2.1 := by
  by_cases hi : i.val < n
  · rw [unifiedSingletonWord_internal τ l s b i hi X]
    exact singletonGraftRaw_deficit τ l s b (⟨i.val,hi⟩ : Fin n) X.1 X.2.1.1
  · rw [unifiedSingletonWord_terminal τ l s b i hi X]
    exact terminalSingletonGraftRaw_deficit τ l s b X.1 X.2.1.1

 omit [Fintype I] in
 theorem unifiedSingletonWord_output {n : ℕ} (i : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) (c : I) :
    properChartOutput τ l s b (unifiedSingletonWord τ l s b i X) c=properChartOutput τ l s b X.2.1 c := by
  by_cases hi : i.val < n
  · rw [unifiedSingletonWord_internal τ l s b i hi X]
    change (StationaryGramSource.singletonLabelsMerge _ _ _ _ (⟨i.val,hi⟩ : Fin n) X.1 X.2.1.1
      (X.2.1.2.val,X.2.2)).2 (Quotient.mk _ (.inl (.inr (.inr c))))=_
    rw [StationaryGramSource.singletonLabelsMerge_circle_at]
    rfl
  · rw [unifiedSingletonWord_terminal τ l s b i hi X]
    change (StationaryGramSource.terminalLabelsMerge _ _ _ _ (rightBoundaryEmbedding τ l b)
      (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b)
      (rightBoundaryAttachment_exhaustive τ l b) X.1 X.2.1.1 (X.2.1.2.val,X.2.2)).2
        (Quotient.mk _ (.inl (.inr (.inr c))))=_
    change X.2.1.2.val.2 (Quotient.mk _ (StationaryGramSource.terminalCircleCollapse
      (retainedFactorCircle τ l b) (rightBoundaryEmbedding τ l b) X.1 (.inl (.inr (.inr c)))))=_
    rw [StationaryGramSource.terminalCircleCollapse_source]
    rfl

 omit [Fintype I] in
 theorem singletonProfileWriter_noLeading_iff (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) :
    ProperChartNoLeading τ l s b (singletonProfileWriter τ l s b i xs X) ↔ ProperChartNoLeading τ l s b X.val := by
  induction xs generalizing i with
  | nil => rfl
  | cons t xs ih =>
    cases t with
    | none => exact ih (i+1) X
    | some t =>
      exact (unifiedSingletonWord_noLeading_iff τ l s b _ _).trans (ih i X)

 theorem singletonProfileWriter_deficit (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) :
    properChartDeficit τ l s b (singletonProfileWriter τ l s b i xs X)=properChartDeficit τ l s b X.val := by
  induction xs generalizing i with
  | nil => rfl
  | cons t xs ih =>
    cases t with
    | none => exact ih (i+1) X
    | some t => exact (unifiedSingletonWord_deficit τ l s b _ _).trans (ih i X)

 omit [Fintype I] in
 theorem singletonProfileWriter_output (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) (c : I) :
    properChartOutput τ l s b (singletonProfileWriter τ l s b i xs X) c=properChartOutput τ l s b X.val c := by
  induction xs generalizing i with
  | nil => rfl
  | cons t xs ih =>
    cases t with
    | none => exact ih (i+1) X
    | some t => exact (unifiedSingletonWord_output τ l s b _ _ c).trans (ih i X)
end Metadata
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `no_leading_strip_equiv` -/

section

/-! A complete independent singleton-strip family on the same genuine
NoLeading residual. The equivalence recovers the whole proper raw word,
all numerical labels, orientations and true reduced physical rows. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}
section Full
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

abbrev NoLeadingSingletonProfileFamily :=
  {X : SingletonProfileFamily τ l s b 0 (d:=d) (m:=m) // ProperChartNoLeading τ l s b X.2.val}

abbrev NoLeadingProperChartFamily :=
  {Y : (Σn : ℕ,ProperChartWord τ l s b n d m) // ProperChartNoLeading τ l s b Y.2}

noncomputable def singletonNoLeadingCompleteStripEquiv :
    NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m) ≃ NoLeadingProperChartFamily τ l s b (d:=d) (m:=m) :=
  Equiv.subtypeEquiv (singletonCompleteStripEquiv τ l s b)
    (fun X => (singletonProfileWriter_noLeading_iff τ l s b 0 X.1 X.2).symm)

 omit [Fintype I] in
 theorem singletonNoLeadingCompleteStripEquiv_index
    (X : NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m)) :
    (singletonNoLeadingCompleteStripEquiv τ l s b X).val.1=X.val.1.length :=
  singletonCompleteStripEquiv_index τ l s b X.val

 theorem singletonNoLeadingCompleteStripEquiv_deficit
    (X : NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m)) :
    properChartDeficit τ l s b (singletonNoLeadingCompleteStripEquiv τ l s b X).val.2=
      properChartDeficit τ l s b X.val.2.val :=
  singletonProfileWriter_deficit τ l s b 0 X.val.1 X.val.2

 omit [Fintype I] in
 theorem singletonNoLeadingCompleteStripEquiv_output
    (X : NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m)) (c : I) :
    properChartOutput τ l s b (singletonNoLeadingCompleteStripEquiv τ l s b X).val.2 c=
      properChartOutput τ l s b X.val.2.val c :=
  singletonProfileWriter_output τ l s b 0 X.val.1 X.val.2 c

 omit [Fintype I] in
 theorem singletonNoLeadingCompleteStripEquiv_reduced
    (X : NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m)) :
    NoLaterSingleton τ l s b X.val.2.val := X.val.2.property

 omit [Fintype I] in
 theorem singletonNoLeadingCompleteStripEquiv_left_inverse
    (X : NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m)) :
    (singletonNoLeadingCompleteStripEquiv τ l s b).symm (singletonNoLeadingCompleteStripEquiv τ l s b X)=X :=
  (singletonNoLeadingCompleteStripEquiv τ l s b).symm_apply_apply X

 omit [Fintype I] in
 theorem singletonNoLeadingCompleteStripEquiv_right_inverse
    (X : NoLeadingProperChartFamily τ l s b (d:=d) (m:=m)) :
    singletonNoLeadingCompleteStripEquiv τ l s b ((singletonNoLeadingCompleteStripEquiv τ l s b).symm X)=X :=
  (singletonNoLeadingCompleteStripEquiv τ l s b).apply_symm_apply X
end Full
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `profile_signed_weight` -/

section

/-! Pointwise signed weight of the complete genuine strip codec.
All output coordinates and their signs are retained. Each independent
token contributes exactly d inverse squared; no absolute values occur. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

def singletonProfileRetainedCount : List (SingletonProfileToken m) → ℕ
  | [] => 0
  | none::xs => singletonProfileRetainedCount xs+1
  | some _::xs => singletonProfileRetainedCount xs

def singletonProfileInsertedCount : List (SingletonProfileToken m) → ℕ
  | [] => 0
  | none::xs => singletonProfileInsertedCount xs
  | some _::xs => singletonProfileInsertedCount xs+1

 theorem singletonProfileBase_eq_retained (i : ℕ) (xs : List (SingletonProfileToken m)) :
    singletonProfileBase i xs=i+singletonProfileRetainedCount xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons t xs ih => cases t with
    | none => rw [singletonProfileBase,singletonProfileRetainedCount,ih];omega
    | some t => exact ih i

 theorem singletonProfile_counts (xs : List (SingletonProfileToken m)) :
    singletonProfileRetainedCount xs+singletonProfileInsertedCount xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons t xs ih => cases t with
    | none => simp only [singletonProfileRetainedCount,singletonProfileInsertedCount,List.length_cons];omega
    | some t => simp only [singletonProfileRetainedCount,singletonProfileInsertedCount,List.length_cons];omega

section Weight
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)
  (kind : I → VerticalDiagonalMixedRootWick.RootKind d)

noncomputable def properChartSignedWeight {n : ℕ} (X : ProperChartWord τ l s b n d m) : ℝ :=
  (∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (properChartOutput τ l s b X c))*
    (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b n)))

private theorem properChartRow_card (n : ℕ) :
    Nat.card (Row τ (setLength l b n))=Nat.card (RetainedRow τ l b)+(n+1) := by
  rw [←Nat.card_congr (rowEquiv τ l b n),Nat.card_sum,Nat.card_fin]

 theorem unifiedSingletonWord_signed_weight {n : ℕ} (i : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    properChartSignedWeight τ l s b kind (unifiedSingletonWord τ l s b i X)=
      (d : ℝ)⁻¹^2*properChartSignedWeight τ l s b kind X.2.1 := by
  unfold properChartSignedWeight
  simp_rw [unifiedSingletonWord_output τ l s b i X]
  rw [properChartRow_card τ l b (n+1),properChartRow_card τ l b n]
  rw [show 2*(Nat.card (RetainedRow τ l b)+(n+1+1))=2+2*(Nat.card (RetainedRow τ l b)+(n+1)) by omega,pow_add]
  ring

 theorem singletonProfileWriter_signed_weight (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)) :
    properChartSignedWeight τ l s b kind (singletonProfileWriter τ l s b i xs X)=
      (d : ℝ)⁻¹^(2*singletonProfileInsertedCount xs)*properChartSignedWeight τ l s b kind X.val := by
  induction xs generalizing i with
  | nil =>
    simp only [singletonProfileWriter,singletonProfileInsertedCount,Nat.mul_zero,pow_zero,one_mul]
    rfl
  | cons t xs ih => cases t with
    | none => exact ih (i+1) X
    | some t =>
      change properChartSignedWeight τ l s b kind (unifiedSingletonWord τ l s b _ _)=_
      rw [unifiedSingletonWord_signed_weight]
      change (d : ℝ)⁻¹^2*properChartSignedWeight τ l s b kind (singletonProfileWriter τ l s b i xs X)=
        (d : ℝ)⁻¹^(2*(singletonProfileInsertedCount xs+1))*properChartSignedWeight τ l s b kind X.val
      rw [ih i X,Nat.mul_add,pow_add]
      norm_num
      ring_nf
      rfl

 theorem singletonNoLeadingCompleteStripEquiv_signed_weight
    (X : NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m)) :
    properChartSignedWeight τ l s b kind (singletonNoLeadingCompleteStripEquiv τ l s b X).val.2=
      (d : ℝ)⁻¹^(2*singletonProfileInsertedCount X.val.1)*properChartSignedWeight τ l s b kind X.val.2.val :=
  singletonProfileWriter_signed_weight τ l s b kind 0 X.val.1 X.val.2

 theorem singletonToken_card : Fintype.card (SingletonToken m)=2*m := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  norm_num
end Weight
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `fixed_degree_equiv` -/

section

/-! Exact fixed-original-length restriction of the complete strip
codec, together with its signed pointwise weight. The restriction uses
only the proved literal length law and actual family inverses. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable def singletonSigmaFiberEquiv (F : ℕ → Type) (N : ℕ) :
    {X : (Σn,F n) // X.1=N} ≃ F N where
  toFun X := X.property ▸ X.val.2
  invFun X := ⟨⟨N,X⟩,rfl⟩
  left_inv X := by rcases X with ⟨⟨n,X⟩,h⟩;dsimp only at h;subst n;rfl
  right_inv X := rfl

theorem singletonSigmaFiberValue (F : ℕ → Type) (f : ∀n,F n → ℝ) (N : ℕ)
    (X : {X : (Σn,F n) // X.1=N}) :
    f N (singletonSigmaFiberEquiv F N X)=f X.val.1 X.val.2 := by
  rcases X with ⟨⟨n,X⟩,h⟩
  dsimp only at h
  subst n
  rfl

section Fixed
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

abbrev NoLeadingProperChartWord (n : ℕ) :=
  {X : ProperChartWord τ l s b n d m // ProperChartNoLeading τ l s b X}

abbrev NoLeadingSingletonProfilesAt (N : ℕ) :=
  {X : NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m) // X.val.1.length=N}

noncomputable def noLeadingProperChartSigmaEquiv :
    NoLeadingProperChartFamily τ l s b (d:=d) (m:=m) ≃ (Σn,NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n) where
  toFun X := ⟨X.val.1,⟨X.val.2,X.property⟩⟩
  invFun X := ⟨⟨X.1,X.2.val⟩,X.2.property⟩
  left_inv X := by rcases X with ⟨⟨n,X⟩,h⟩;rfl
  right_inv X := by rcases X with ⟨n,X,h⟩;rfl

noncomputable def singletonNoLeadingTotalEquiv :
    NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m) ≃
      (Σn,NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n) :=
  (singletonNoLeadingCompleteStripEquiv τ l s b).trans (noLeadingProperChartSigmaEquiv τ l s b)

 omit [Fintype I] in
 theorem singletonNoLeadingTotalEquiv_index (X : NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m)) :
    (singletonNoLeadingTotalEquiv τ l s b X).1=X.val.1.length :=
  singletonNoLeadingCompleteStripEquiv_index τ l s b X

noncomputable def singletonNoLeadingIndexEquiv (N : ℕ) :
    NoLeadingSingletonProfilesAt τ l s b (d:=d) (m:=m) N ≃
      {Y : (Σn,NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n) // Y.1=N} :=
  Equiv.subtypeEquiv (singletonNoLeadingTotalEquiv τ l s b)
    (fun X => by rw [singletonNoLeadingTotalEquiv_index])

noncomputable def singletonNoLeadingAtEquiv (N : ℕ) :
    NoLeadingSingletonProfilesAt τ l s b (d:=d) (m:=m) N ≃
      NoLeadingProperChartWord τ l s b (d:=d) (m:=m) N :=
  (singletonNoLeadingIndexEquiv τ l s b N).trans
    (singletonSigmaFiberEquiv (NoLeadingProperChartWord τ l s b (d:=d) (m:=m)) N)

 theorem singletonNoLeadingAtEquiv_signed_weight (kind : I → VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ)
    (X : NoLeadingSingletonProfilesAt τ l s b (d:=d) (m:=m) N) :
    properChartSignedWeight τ l s b kind (singletonNoLeadingAtEquiv τ l s b N X).val=
      (d : ℝ)⁻¹^(2*singletonProfileInsertedCount X.val.val.1)*
        properChartSignedWeight τ l s b kind X.val.val.2.val := by
  have hf := singletonSigmaFiberValue (NoLeadingProperChartWord τ l s b (d:=d) (m:=m))
    (fun n X=>properChartSignedWeight τ l s b kind X.val) N (singletonNoLeadingIndexEquiv τ l s b N X)
  change properChartSignedWeight τ l s b kind (singletonNoLeadingAtEquiv τ l s b N X).val=
    properChartSignedWeight τ l s b kind (singletonNoLeadingCompleteStripEquiv τ l s b X.val).val.2 at hf
  exact hf.trans (singletonNoLeadingCompleteStripEquiv_signed_weight τ l s b kind X.val)
end Fixed
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
