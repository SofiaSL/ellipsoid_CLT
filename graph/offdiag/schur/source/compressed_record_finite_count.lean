import graph.offdiag.schur.source.exceptional_rows_bound
import graph.finite.exceptional_count

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges OriginalEstimatesProof
variable {I : Type} [Fintype I] {d m : ℕ}

abbrev ExceptionalSlots (τ : I  →  FramedShape) (l : I  →  ℕ) (E : Finset (Row τ l)) :=
  {z : OriginalSlot τ l //factorRow τ l z.1∈E}

/-- This is the literal quartic row chart, including source rows and
output rows. It counts actual input slots, not possible mate values. -/
noncomputable def exceptionalSlotsEquiv (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (E : Finset (Row τ l)) :
    E × RootPorts ≃ ExceptionalSlots τ l E :=
  Equiv.ofBijective (fun a =>
    ⟨angularGlobalSlotEquiv τ l hshape ⟨a.1.val,a.2⟩,by
      rw [angularGlobalSlotEquiv_row]
      exact a.1.property⟩) ⟨by
    intro a b h
    have hz := congrArg (fun z : ExceptionalSlots τ l E=>z.val) h
    change angularGlobalSlotEquiv τ l hshape ⟨a.1.val,a.2⟩=
      angularGlobalSlotEquiv τ l hshape ⟨b.1.val,b.2⟩ at hz
    have hh := (angularGlobalSlotEquiv τ l hshape).injective hz
    apply Prod.ext
    · exact Subtype.ext (congrArg Sigma.fst hh)
    · exact congrArg (fun z : (Σ_ : Row τ l,RootPorts)=>z.2) hh,by
    intro z
    obtain ⟨⟨r,p⟩,hp⟩ := (angularGlobalSlotEquiv τ l hshape).surjective z.val
    have hr : r∈E := by
      have hh := congrArg (fun z : OriginalSlot τ l=>factorRow τ l z.1) hp
      rw [angularGlobalSlotEquiv_row] at hh
      rw [hh]
      exact z.property
    exact ⟨(⟨r,hr⟩,p),Subtype.ext hp⟩⟩

omit [Fintype I] in
theorem exceptionalSlots_card (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (E : Finset (Row τ l)) :
    Nat.card (ExceptionalSlots τ l E)=4*E.card := by
  rw [←Nat.card_congr (exceptionalSlotsEquiv τ l hshape E),Nat.card_prod]
  have he : Nat.card E=E.card := by simp
  have hp : Nat.card RootPorts=4 := by
    simp only [RootPorts,Nat.card_prod,Nat.card_fin]
  rw [he,hp]
  omega

/-- Options outside E are forced to none. On E exactly one ACTUAL slot
is stored. The count below therefore has exponent 4|E|, not all slots. -/
abbrev SupportedMate (τ : I  →  FramedShape) (l : I  →  ℕ) (E : Finset (Row τ l)) :=
  {f : OriginalSlot τ l  →  Option (OriginalSlot τ l) //
    (∀z,factorRow τ l z.1∉E  →  f z=none) ∧
      ∀z,factorRow τ l z.1∈E  →  ∃w,f z=some w}

noncomputable def supportedMateRestriction (τ : I  →  FramedShape) (l : I  →  ℕ)
    (E : Finset (Row τ l)) (f : SupportedMate τ l E) :
    ExceptionalSlots τ l E  →  OriginalSlot τ l :=
  fun z=>Classical.choose (f.property.2 z.val z.property)

omit [Fintype I] in
theorem supportedMateRestriction_injective (τ : I  →  FramedShape) (l : I  →  ℕ)
    (E : Finset (Row τ l)) : Function.Injective (supportedMateRestriction τ l E) := by
  intro f g h
  apply Subtype.ext
  funext z
  by_cases hz : factorRow τ l z.1∈E
  · let a : ExceptionalSlots τ l E := ⟨z,hz⟩
    have hf : f.val z=some (supportedMateRestriction τ l E f a) :=
      Classical.choose_spec (f.property.2 z hz)
    have hg : g.val z=some (supportedMateRestriction τ l E g a) :=
      Classical.choose_spec (g.property.2 z hz)
    exact hf.trans ((congrArg some (congrFun h a)).trans hg.symm)
  · exact (f.property.1 z hz).trans (g.property.1 z hz).symm

noncomputable local instance sourceCountSupportedMateFinite (τ : I → FramedShape)
    (l : I → ℕ) (E : Finset (Row τ l)) : Finite (SupportedMate τ l E) :=
  Finite.of_injective (supportedMateRestriction τ l E) (supportedMateRestriction_injective τ l E)

theorem supportedMate_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (E : Finset (Row τ l)) :
    Nat.card (SupportedMate τ l E)  ≤  (Nat.card (OriginalSlot τ l))^(4*E.card) := by
  have hi := Nat.card_le_card_of_injective (supportedMateRestriction τ l E)
    (supportedMateRestriction_injective τ l E)
  simpa only [Nat.card_fun,exceptionalSlots_card τ l hshape E] using hi

abbrev BoundedCompressedCode (τ : I  →  FramedShape) (l : I  →  ℕ) (B : ℕ) :=
  ΣE : BoundedExceptionalSubset (Row τ l) B,
    SupportedMate τ l E.val × (I  →  Option (NormalRootRecordCode τ))

noncomputable local instance sourceCountBoundedCompressedCodeFinite
    (τ : I → FramedShape) (l : I → ℕ) (B : ℕ) : Finite (BoundedCompressedCode τ l B) := by
  let : ∀E : BoundedExceptionalSubset (Row τ l) B,
      Finite (SupportedMate τ l E.val × (I → Option (NormalRootRecordCode τ))) :=
    fun E=>inferInstance
  infer_instance

noncomputable def decodeBoundedCompressedCode (τ : I  →  FramedShape) (l : I  →  ℕ) (B : ℕ)
    (c : BoundedCompressedCode τ l B) : ExceptionalRootRecordCode τ l :=
  (c.1.val,(c.2.1.val,c.2.2))

noncomputable def compressedRecordPool (τ : I  →  FramedShape) (l : I  →  ℕ) (B : ℕ) : ℕ :=
  (Nat.card (Row τ l)+1)^B * (Nat.card (OriginalSlot τ l)+1)^(4*B) *
    (1+(4*(∑b : I,(τ b).squares)+2*Nat.card I)*256)^(Nat.card I)

theorem normalRootOptionChoices_card (τ : I  →  FramedShape) :
    Nat.card (I  →  Option (NormalRootRecordCode τ))=
      (1+(4*(∑b : I,(τ b).squares)+2*Nat.card I)*256)^(Nat.card I) := by
  have ho : Nat.card (Option (NormalRootRecordCode τ))=
      Nat.card (NormalRootRecordCode τ)+1 := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_option]
  rw [Nat.card_fun,ho,normalRootRecordCode_card]
  exact congrArg (fun n : ℕ=>n^(Nat.card I)) (Nat.add_comm _ _)

/-- A genuine finite carrier count, including B=0 and empty slot types.
The +1 in the common base only handles those degenerate cases; supported
mate values themselves are actual slots, never optional free choices. -/
theorem boundedCompressedCode_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (B : ℕ) :
    Nat.card (BoundedCompressedCode τ l B)  ≤  compressedRecordPool τ l B := by
  let : Fintype (BoundedExceptionalSubset (Row τ l) B) := Fintype.ofFinite _
  let : ∀E : BoundedExceptionalSubset (Row τ l) B,
      Finite (SupportedMate τ l E.val × (I → Option (NormalRootRecordCode τ))) :=
    fun E=>inferInstance
  let K := Nat.card (OriginalSlot τ l)+1
  let C := (1+(4*(∑b : I,(τ b).squares)+2*Nat.card I)*256)^(Nat.card I)
  have hK : 0 < K := by dsimp [K];omega
  have hf (E : BoundedExceptionalSubset (Row τ l) B) :
      Nat.card (SupportedMate τ l E.val)  ≤  K^(4*B) := by
    calc
      _ ≤ (Nat.card (OriginalSlot τ l))^(4*E.val.card) := supportedMate_card_le τ l hshape E.val
      _ ≤ K^(4*E.val.card) := Nat.pow_le_pow_left (by dsimp [K];omega) _
      _ ≤ K^(4*B) := Nat.pow_le_pow_right hK (Nat.mul_le_mul_left 4 E.property)
  have hE : Nat.card (BoundedExceptionalSubset (Row τ l) B)  ≤ 
      (Nat.card (Row τ l)+1)^B := by
    simpa only [Nat.card_eq_fintype_card] using
      (card_boundedExceptionalSubset_le (α:=Row τ l) B)
  calc
    _=∑E : BoundedExceptionalSubset (Row τ l) B,
        Nat.card (SupportedMate τ l E.val)*C := by
      rw [Nat.card_sigma]
      simp only [Nat.card_prod,normalRootOptionChoices_card,C]
    _ ≤ ∑_E : BoundedExceptionalSubset (Row τ l) B,K^(4*B)*C :=
      Finset.sum_le_sum (fun E _=>Nat.mul_le_mul_right _ (hf E))
    _=Nat.card (BoundedExceptionalSubset (Row τ l) B)*(K^(4*B)*C) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.cast_id]
    _ ≤ (Nat.card (Row τ l)+1)^B*(K^(4*B)*C) := Nat.mul_le_mul_right _ hE
    _=compressedRecordPool τ l B := by dsimp [compressedRecordPool,K,C];ring

/-- The original numerical/reduced domain, restricted only by its OWN
centered component surplus. No terminal-size condition is imposed here. -/
abbrev CenteredReducedRaw (τ : I  →  FramedShape) (l : I  →  ℕ) (q u d m : ℕ) :=
  {P : OccupiedActualReducedRaw τ l d m //
    ¬HasSingleRootConstraintComponent τ l (fun _=>0) P.val ∧ recordSurplus τ l P.val q=u}

noncomputable abbrev CenteredCompressedRange (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ) :=
  Set.range (fun P : CenteredReducedRaw τ l q u d m=>compressedBadRecord τ l hshape P.val)

noncomputable def centeredRangeRepresentative (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (ρ : CenteredCompressedRange τ l hshape q u d m) : CenteredReducedRaw τ l q u d m :=
  Classical.choose ρ.property

/-- The finite encoder is built from the computed record itself. -/
noncomputable def centeredRangeFiniteCode (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (hcopies : Fintype.card I=2*q) (ρ : CenteredCompressedRange τ l hshape q u d m) :
    BoundedCompressedCode τ l (386*u) := by
  let P := centeredRangeRepresentative τ l hshape q u d m ρ
  refine ⟨⟨nonrootExceptionalRows τ l hshape P.val.val,?_⟩,
    ⟨exceptionalMate τ l hshape P.val.val,?_,?_⟩,optionalNormalRootCode τ l hshape P.val⟩
  · simpa only [P.property.2] using
      nonrootExceptionalRows_card_le_surplus τ l hshape P.val q hcopies P.property.1
  · intro z hz
    simp only [exceptionalMate,ite_eq_right hz]
  · intro z hz
    exact ⟨P.val.val.val z,by simp only [exceptionalMate,ite_eq_left hz]⟩

theorem decode_centeredRangeFiniteCode (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (hcopies : Fintype.card I=2*q) (ρ : CenteredCompressedRange τ l hshape q u d m) :
    decodeBoundedCompressedCode τ l (386*u)
      (centeredRangeFiniteCode τ l hshape q u d m hcopies ρ)=ρ.val := by
  change compressedBadRecord τ l hshape
    (centeredRangeRepresentative τ l hshape q u d m ρ).val=ρ.val
  exact Classical.choose_spec ρ.property

theorem centeredRangeFiniteCode_injective (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (hcopies : Fintype.card I=2*q) :
    Function.Injective (centeredRangeFiniteCode τ l hshape q u d m hcopies) := by
  intro ρ σ h
  apply Subtype.ext
  exact (decode_centeredRangeFiniteCode τ l hshape q u d m hcopies ρ).symm.trans
    ((congrArg (decodeBoundedCompressedCode τ l (386*u)) h).trans
      (decode_centeredRangeFiniteCode τ l hshape q u d m hcopies σ))

/-- ACTUAL finite range bound at B=386u. The E-bound is derived from the
SAME occupied centered raw, not assumed as a family-count hypothesis. -/
theorem centeredCompressedRange_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (hcopies : Fintype.card I=2*q) :
    Nat.card (CenteredCompressedRange τ l hshape q u d m)  ≤  compressedRecordPool τ l (386*u) :=
  (Nat.card_le_card_of_injective _
    (centeredRangeFiniteCode_injective τ l hshape q u d m hcopies)).trans
      (boundedCompressedCode_card_le τ l hshape (386*u))

noncomputable abbrev CenteredComputedRange (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ) :=
  Set.range (fun P : CenteredReducedRaw τ l q u d m=>computedBadRecord τ l hshape P.val.val)

noncomputable local instance sourceCountCenteredRangeFintype (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ) :
    Fintype (CenteredComputedRange τ l hshape q u d m) := Fintype.ofFinite _

noncomputable def centeredComputedRepresentative (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (ρ : CenteredComputedRange τ l hshape q u d m) : CenteredReducedRaw τ l q u d m :=
  Classical.choose ρ.property

noncomputable def centeredComputedToCompressed (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (ρ : CenteredComputedRange τ l hshape q u d m) :
    CenteredCompressedRange τ l hshape q u d m :=
  ⟨compressedBadRecord τ l hshape (centeredComputedRepresentative τ l hshape q u d m ρ).val,
    ⟨centeredComputedRepresentative τ l hshape q u d m ρ,rfl⟩⟩

theorem centeredComputedToCompressed_injective (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ) :
    Function.Injective (centeredComputedToCompressed τ l hshape q u d m) := by
  intro ρ σ h
  apply Subtype.ext
  have hm := computedBadRecord_eq_of_compressedBadRecord_eq τ l hshape
    (centeredComputedRepresentative τ l hshape q u d m ρ).val
    (centeredComputedRepresentative τ l hshape q u d m σ).val (congrArg Subtype.val h)
  exact (Classical.choose_spec ρ.property).symm.trans (hm.trans (Classical.choose_spec σ.property))

abbrev CenteredComputedFiber (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (ρ : CenteredComputedRange τ l hshape q u d m) :=
  {P : CenteredReducedRaw τ l q u d m //computedBadRecord τ l hshape P.val.val=ρ.val}

private noncomputable def centeredRangeToFullRange (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (ρ : CenteredComputedRange τ l hshape q u d m) : ComputedBadRecordRange τ l hshape d m :=
  ⟨ρ.val,⟨(centeredComputedRepresentative τ l hshape q u d m ρ).val,
    Classical.choose_spec ρ.property⟩⟩

private noncomputable def centeredFiberToFullFiber (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (ρ : CenteredComputedRange τ l hshape q u d m) :
    CenteredComputedFiber τ l hshape q u d m ρ  → 
      ComputedBadRecordFiber τ l hshape d m (centeredRangeToFullRange τ l hshape q u d m ρ) :=
  fun P=>⟨P.val.val,P.property⟩

private theorem centeredFiberToFullFiber_injective (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (ρ : CenteredComputedRange τ l hshape q u d m) :
    Function.Injective (centeredFiberToFullFiber τ l hshape q u d m ρ) := by
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun Z : ComputedBadRecordFiber τ l hshape d m
    (centeredRangeToFullRange τ l hshape q u d m ρ)=>Z.val) h

/-- Exact ACTUAL fixed-profile, fixed-record completion factor. It is
retained publicly for physical/aspect funding before any length sum. -/
theorem centeredComputedFiber_card_le_actual_completion
    (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (ρ : CenteredComputedRange τ l hshape q u d m) :
    Nat.card (CenteredComputedFiber τ l hshape q u d m ρ)  ≤ 
      2^((Fintype.card (Row τ l)-ρ.val.1.card)/2) := by
  exact (Nat.card_le_card_of_injective _
    (centeredFiberToFullFiber_injective τ l hshape q u d m ρ)).trans
      (computedBadRecordFiber_card_le τ l hshape d m
        (centeredRangeToFullRange τ l hshape q u d m ρ))

private theorem centeredComputedFiber_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (ρ : CenteredComputedRange τ l hshape q u d m) :
    Nat.card (CenteredComputedFiber τ l hshape q u d m ρ)  ≤  2^(Nat.card (Row τ l)/2) := by
  apply (centeredComputedFiber_card_le_actual_completion τ l hshape q u d m ρ).trans
  apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
  rw [Nat.card_eq_fintype_card]
  omega

private noncomputable def centeredRecordEquiv (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ) :
    CenteredReducedRaw τ l q u d m ≃
      Σρ : CenteredComputedRange τ l hshape q u d m,CenteredComputedFiber τ l hshape q u d m ρ where
  toFun P := ⟨⟨computedBadRecord τ l hshape P.val.val,⟨P,rfl⟩⟩,⟨P,rfl⟩⟩
  invFun Z := Z.2.val
  left_inv _ := rfl
  right_inv Z := by rcases Z with ⟨⟨ρ,hρ⟩,⟨P,hP⟩⟩;cases hP;rfl

/-- Exact profile/record ledger, before replacing the actual completion
factor by a larger profile-only factor. No analytic weight is discarded. -/
theorem centeredReducedRaw_card_le_sum_actual_completions
    (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ) :
    Nat.card (CenteredReducedRaw τ l q u d m)  ≤ 
      ∑ρ : CenteredComputedRange τ l hshape q u d m,
        2^((Fintype.card (Row τ l)-ρ.val.1.card)/2) := by
  rw [Nat.card_congr (centeredRecordEquiv τ l hshape q u d m),Nat.card_sigma]
  exact Finset.sum_le_sum (fun ρ _=>
    centeredComputedFiber_card_le_actual_completion τ l hshape q u d m ρ)

/-- Complete actual fixed-profile raw count: the computed range and the
paired-cover completion factor are each charged once. -/
theorem centeredReducedRaw_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (hcopies : Fintype.card I=2*q) :
    Nat.card (CenteredReducedRaw τ l q u d m)  ≤ 
      compressedRecordPool τ l (386*u)*2^(Nat.card (Row τ l)/2) := by
  have hr : Nat.card (CenteredComputedRange τ l hshape q u d m)  ≤ 
      compressedRecordPool τ l (386*u) :=
    (Nat.card_le_card_of_injective _
      (centeredComputedToCompressed_injective τ l hshape q u d m)).trans
        (centeredCompressedRange_card_le τ l hshape q u d m hcopies)
  calc
    _=∑ρ : CenteredComputedRange τ l hshape q u d m,
        Nat.card (CenteredComputedFiber τ l hshape q u d m ρ) := by
      rw [Nat.card_congr (centeredRecordEquiv τ l hshape q u d m),Nat.card_sigma]
    _ ≤ ∑_ρ : CenteredComputedRange τ l hshape q u d m,2^(Nat.card (Row τ l)/2) :=
      Finset.sum_le_sum (fun ρ _=>centeredComputedFiber_card_le τ l hshape q u d m ρ)
    _=Nat.card (CenteredComputedRange τ l hshape q u d m)*2^(Nat.card (Row τ l)/2) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ hr

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
