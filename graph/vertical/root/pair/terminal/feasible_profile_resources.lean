import graph.vertical.root.pair.terminal.profile_sum
import graph.multi.walk.clean.open_writer_boundary

/-!
# Feasible profile resources

This module collects the following parts, each in its own section:

- `normalized_count`: The complete oriented terminal labels contribute at most exactly2^N*N!, which cancels the genuine codec normalization. The final bound is an EXPLICIT finite length/profile sum of original decoder alph
- `choose_profile`: Keep the literal weak-composition coefficient and unordered anchored row factorial in the actual finite profile sum.
- `feasible_profile_resources`: Actual canonical raw profiles fund every seed-envelope mask. The mask inside the envelope need not be the original actual mask. Its noncubic e is bounded separately, while M and joint addresses use th
-/

/-! ## `normalized_count` -/

section

/-! The complete oriented terminal labels contribute at most
exactly2^N*N!, which cancels the genuine codec normalization. The final
bound is an EXPLICIT finite length/profile sum of original decoder alphabets. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport
open MultiWalkSource.RawCleanUnitState
variable {q N : ℕ}
variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (L : Fin (2*q)⊕Fin (2*q)→ℕ) (h : ℕ)

noncomputable local instance normalizedRawLayerFintype : Fintype (RawLayerAt σ κ L h):=Fintype.ofFinite _
noncomputable local instance normalizedBoundedLengthsFintype (b : ℕ) :
    Fintype (BoundedLengths (q:=q) b):=Fintype.ofFinite _
noncomputable local instance normalizedRunLabelsFintype (P : RawLayerAt σ κ L h) :
    Fintype (CleanRunLabels (retainedDegree σ κ) (retainedAttachment σ) L P.val N):=Fintype.ofFinite _

abbrev FixedTerminalLayer:={T : TerminalLayer σ κ h N //T.val.length=L}

private noncomputable def fixedTerminalState (T : FixedTerminalLayer σ κ L h (N:=N)) :
    {X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N //X.length=L}:=
  ⟨T.val.val,T.property⟩

private theorem fixedTerminalState_injective :
    Function.Injective (fixedTerminalState σ κ L h (N:=N)) := by
  intro T U he
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun a : {X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N //
    X.length=L}=>a.val) he

instance fixedTerminalLayerFinite : Finite (FixedTerminalLayer σ κ L h (N:=N)):=
  Finite.of_injective (fixedTerminalState σ κ L h) (fixedTerminalState_injective σ κ L h)

noncomputable def fixedTerminalRaw (T : FixedTerminalLayer σ κ L h (N:=N)) : RawLayerAt σ κ L h := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk l P E hrows=>
    change l=L at hL
    cases hL
    exact ⟨P,hrows,hX.2.1.1,hX.2.1.2,hX.2.2⟩

noncomputable def fixedTerminalLabels (T : FixedTerminalLayer σ κ L h (N:=N)) :
    CleanRunLabels (retainedDegree σ κ) (retainedAttachment σ) L
      (fixedTerminalRaw σ κ L h T).val N := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk l P E hrows=>
    change l=L at hL
    cases hL
    exact E

noncomputable def fixedTerminalCode (T : FixedTerminalLayer σ κ L h (N:=N)) :
    ΣP : RawLayerAt σ κ L h,CleanRunLabels (retainedDegree σ κ) (retainedAttachment σ) L P.val N:=
  ⟨fixedTerminalRaw σ κ L h T,fixedTerminalLabels σ κ L h T⟩

noncomputable def rawStateOfLayerLabels
    (C : ΣP : RawLayerAt σ κ L h,CleanRunLabels (retainedDegree σ κ) (retainedAttachment σ) L P.val N) :
    RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N where
  length:=L
  raw:=C.1.val
  labels:=C.2
  rows:=C.1.property.1

theorem fixedTerminalCode_rebuild (T : FixedTerminalLayer σ κ L h (N:=N)) :
    rawStateOfLayerLabels σ κ L h (fixedTerminalCode σ κ L h T)=T.val.val := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk l P E hrows=>
    change l=L at hL
    cases hL
    rfl

theorem fixedTerminalCode_injective :
    Function.Injective (fixedTerminalCode σ κ L h (N:=N)) := by
  intro T U he
  apply Subtype.ext
  apply Subtype.ext
  exact (fixedTerminalCode_rebuild σ κ L h T).symm.trans
    ((congrArg (rawStateOfLayerLabels σ κ L h) he).trans (fixedTerminalCode_rebuild σ κ L h U))

theorem fixedTerminalLayer_card_le :
    Nat.card (FixedTerminalLayer σ κ L h (N:=N)) ≤ 
      Nat.card (RawLayerAt σ κ L h)*(2^N*N.factorial) := by
  have hi:=Nat.card_le_card_of_injective (fixedTerminalCode σ κ L h (N:=N))
    (fixedTerminalCode_injective σ κ L h)
  apply hi.trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑P : RawLayerAt σ κ L h,2^N*N.factorial := by
      apply Finset.sum_le_sum
      intro P hP
      rw [cleanRunLabels_card_at]
      split_ifs <;> omega
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.cast_id]

theorem fixedTerminalLayer_normalized_card_le_profile_sum
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0< q) :
    (Nat.card (FixedTerminalLayer σ κ L h (N:=N)) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ)) ≤ 
      ∑v : actualProfiles σ κ L hσ h hq,
        (profileNumerator σ κ L hσ h v.val : ℝ)/(v.val.added.factorial : ℝ) := by
  have hpos : (0 : ℝ)<(((2^N*N.factorial : ℕ) : ℝ)) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by norm_num : 0<(2 : ℕ)) N) (Nat.factorial_pos N)
  have hc : (Nat.card (FixedTerminalLayer σ κ L h (N:=N)) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ)) ≤ 
      (Nat.card (RawLayerAt σ κ L h) : ℝ) := by
    apply (div_le_iff₀ hpos).mpr
    exact_mod_cast fixedTerminalLayer_card_le σ κ L h (N:=N)
  exact hc.trans (rawLayer_card_le_profile_sum σ κ L hσ h hq)

noncomputable def terminalLayerLengthEquiv
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0< q) :
    TerminalLayer σ κ h N≃
      Σl : BoundedLengths (q:=q) (lengthBudget σ h),FixedTerminalLayer σ κ l.val h (N:=N) where
  toFun T:=⟨⟨T.val.length,terminalLayer_length_le σ κ hσ h hq T⟩,⟨T,rfl⟩⟩
  invFun T:=T.2.val
  left_inv T:=rfl
  right_inv T:=by
    rcases T with ⟨⟨l,hl⟩,T,hT⟩
    cases hT
    rfl

/-- Complete terminal labels have been normalized exactly once. Every
length and profile index below is a literal finite carrier, with each
mask filtered by its COMPUTED noncubic bound, rather than an aggregate oracle. -/
theorem terminalLayer_normalized_card_le_profile_sum
    (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0< q) :
    (Nat.card (TerminalLayer σ κ h N) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ)) ≤ 
      ∑l : BoundedLengths (q:=q) (lengthBudget σ h),
        ∑v : actualProfiles σ κ l.val hσ h hq,
          (profileNumerator σ κ l.val hσ h v.val : ℝ)/(v.val.added.factorial : ℝ) := by
  let : Finite (TerminalLayer σ κ h N):=terminalLayer_finite σ κ hσ h hq
  let : Fintype (BoundedLengths (q:=q) (lengthBudget σ h)):=Fintype.ofFinite _
  have hc : Nat.card (TerminalLayer σ κ h N)=
      ∑l : BoundedLengths (q:=q) (lengthBudget σ h),Nat.card (FixedTerminalLayer σ κ l.val h (N:=N)) := by
    rw [Nat.card_congr (terminalLayerLengthEquiv σ κ h hσ hq),Nat.card_sigma]
  have hr : (Nat.card (TerminalLayer σ κ h N) : ℝ)=
      ∑l : BoundedLengths (q:=q) (lengthBudget σ h),
        (Nat.card (FixedTerminalLayer σ κ l.val h (N:=N)) : ℝ) := by exact_mod_cast hc
  rw [hr,Finset.sum_div]
  apply Finset.sum_le_sum
  intro l hl
  exact fixedTerminalLayer_normalized_card_le_profile_sum σ κ l.val h hσ hq

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end

/-! ## `choose_profile` -/

section

/-! Keep the literal weak-composition coefficient and unordered anchored
row factorial in the actual finite profile sum. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedAlternating.Profile.Filtered
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges RootPairAngular
variable {n : ℕ}
noncomputable local instance exactChooseGoodSeedFintype (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3)
    (l : Fin n→ℕ) (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ) :
    Fintype (GoodSeed τ k l G s M κA E):=Fintype.ofFinite _

theorem goodFamily_card_mul_factorial_le_choose (τ : Fin n→ FramedShape) (k : Fin n→ Fin 3)
    (l : Fin n→ℕ) (G : ∀b,SourceGeometry (τ b)) (s M κA E : ℕ)
    (hn : 0< n) (r c a : ℕ) :
    Nat.card (GoodFamily τ k l G s M κA E hn r c a)*M.factorial ≤
      seedEnvelope τ k l G s M κA E*
        Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a-1).choose a := by
  have hc : Nat.card (GoodFamily τ k l G s M κA E hn r c a) ≤
      Nat.card (GoodSeed τ k l G s M κA E)*
        Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a-1).choose a := by
    rw [Nat.card_sigma]
    calc
      _≤∑C : GoodSeed τ k l G s M κA E,
        Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a-1).choose a := by
          apply Finset.sum_le_sum
          intro C hC
          exact fiber_card_le τ k l G s M κA C.val hn r c a
      _=_:=by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          Nat.card_eq_fintype_card,Nat.cast_id,Nat.mul_assoc]
  have hs:=goodSeed_card_mul_factorial_le τ k l G hn s M κA E
  calc
    _≤(Nat.card (GoodSeed τ k l G s M κA E)*
      Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a-1).choose a)*M.factorial :=
        Nat.mul_le_mul_right _ hc
    _=(Nat.card (GoodSeed τ k l G s M κA E)*M.factorial)*
      Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a-1).choose a:=by ac_rfl
    _≤_:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs))
end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedAlternating.Profile.Filtered

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
open RootPairTrace MatchingEdges RootPairAngular
open RootPairTrace.MaskedAlternating.Profile
variable {q N : ℕ}
noncomputable local instance chooseRawLayerFintype (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (L : Fin (2*q)⊕Fin (2*q)→ℕ) (h : ℕ) : Fintype (RawLayerAt σ κ L h):=Fintype.ofFinite _
noncomputable local instance chooseBoundedLengthsFintype (b : ℕ) :
    Fintype (BoundedLengths (q:=q) b):=Fintype.ofFinite _
variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ)

noncomputable def chooseProfileNumerator (v : Index) : ℕ:=
  Filtered.seedEnvelope (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) v.mask v.added v.anchored (22*h)*
    Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L)))^v.addresses*
    2^v.rows*(v.rows+v.circles+v.addresses-1).choose v.addresses

theorem profileFiber_card_mul_factorial_le_choose (hq : 0< q) (v : Index) :
    Nat.card (ProfileFiber σ κ L hσ h hq v)*v.added.factorial ≤
      chooseProfileNumerator σ κ L hσ h v := by
  have hi:=Nat.card_le_card_of_injective (profileFamilyCode σ κ L hσ h hq v)
    (profileFamilyCode_injective σ κ L hσ h hq v)
  exact (Nat.mul_le_mul_right _ hi).trans
    (Filtered.goodFamily_card_mul_factorial_le_choose
      (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (stemFamilySourceGeometry σ (sourceProfile L) hσ) v.mask v.added v.anchored (22*h)
      (by omega : 0<2*q) v.rows v.circles v.addresses)

theorem rawLayer_card_le_choose_profile_sum (hq : 0< q) :
    (Nat.card (RawLayerAt σ κ L h) : ℝ) ≤
      ∑v : actualProfiles σ κ L hσ h hq,
        (chooseProfileNumerator σ κ L hσ h v.val : ℝ)/(v.val.added.factorial : ℝ) := by
  have he : Nat.card (RawLayerAt σ κ L h)=
      ∑v : actualProfiles σ κ L hσ h hq,Nat.card (ProfileFiber σ κ L hσ h hq v.val) := by
    rw [Nat.card_congr (actualProfileEquiv σ κ L hσ h hq),Nat.card_sigma]
  calc
    _=∑v : actualProfiles σ κ L hσ h hq,(Nat.card (ProfileFiber σ κ L hσ h hq v.val) : ℝ) := by
      exact_mod_cast he
    _≤_:=by
      apply Finset.sum_le_sum
      intro v hv
      apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos v.val.added :
        (0 : ℝ)<(v.val.added.factorial : ℝ))).mpr
      exact_mod_cast profileFiber_card_mul_factorial_le_choose σ κ L hσ h hq v.val

theorem fixedTerminalLayer_normalized_card_le_choose_profile_sum (hq : 0< q) :
    (Nat.card (FixedTerminalLayer σ κ L h (N:=N)) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ)) ≤
      ∑v : actualProfiles σ κ L hσ h hq,
        (chooseProfileNumerator σ κ L hσ h v.val : ℝ)/(v.val.added.factorial : ℝ) := by
  have hp : (0 : ℝ)<(((2^N*N.factorial : ℕ) : ℝ)) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by norm_num : 0<(2 : ℕ)) N) (Nat.factorial_pos N)
  have hc : (Nat.card (FixedTerminalLayer σ κ L h (N:=N)) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ)) ≤
      (Nat.card (RawLayerAt σ κ L h) : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast fixedTerminalLayer_card_le σ κ L h (N:=N)
  exact hc.trans (rawLayer_card_le_choose_profile_sum σ κ L hσ h hq)

theorem terminalLayer_normalized_card_le_choose_profile_sum (hq : 0< q) :
    (Nat.card (TerminalLayer σ κ h N) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ)) ≤
      ∑l : BoundedLengths (q:=q) (lengthBudget σ h),
        ∑v : actualProfiles σ κ l.val hσ h hq,
          (chooseProfileNumerator σ κ l.val hσ h v.val : ℝ)/(v.val.added.factorial : ℝ) := by
  let : Finite (TerminalLayer σ κ h N):=terminalLayer_finite σ κ hσ h hq
  have hc : Nat.card (TerminalLayer σ κ h N)=
      ∑l : BoundedLengths (q:=q) (lengthBudget σ h),Nat.card (FixedTerminalLayer σ κ l.val h (N:=N)) := by
    rw [Nat.card_congr (terminalLayerLengthEquiv σ κ h hσ hq),Nat.card_sigma]
  have hr : (Nat.card (TerminalLayer σ κ h N) : ℝ)=
      ∑l : BoundedLengths (q:=q) (lengthBudget σ h),
        (Nat.card (FixedTerminalLayer σ κ l.val h (N:=N)) : ℝ) := by exact_mod_cast hc
  rw [hr,Finset.sum_div]
  apply Finset.sum_le_sum
  intro l hl
  exact fixedTerminalLayer_normalized_card_le_choose_profile_sum σ κ l.val hσ h hq
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end

/-! ## `feasible_profile_resources` -/

section

/-! Actual canonical raw profiles fund every seed-envelope mask.
The mask inside the envelope need not be the original actual mask. Its
noncubic e is bounded separately, while M and joint addresses use the
uniform ACTUAL profile consequences. Nat subtraction remains explicit. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
open MultiWalkSource.RawCleanUnitState
open RootPairTrace MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
open RootPairTrace.MaskedAlternating.Profile
variable {q : ℕ}
variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ)

noncomputable def layerCanonicalState (P : RawLayerAt σ κ L h) :
    RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ)
      (cleanRunCount (retainedDegree σ κ) (retainedAttachment σ) L P.val) where
  length:=L
  raw:=P.val
  labels:=cleanCanonicalRunLabels (retainedDegree σ κ) (retainedAttachment σ) L P.val
  rows:=P.property.1

noncomputable def layerRowCost (P : RawLayerAt σ κ L h) : ℕ:=
  quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P.val)
noncomputable def layerCircleCost (P : RawLayerAt σ κ L h) : ℕ:=
  quotientContinuationCost (circleSetoidAt σ κ L nextIndex P.val)
noncomputable def layerExceptionCount (P : RawLayerAt σ κ L h) : ℕ:=
  Filtered.maskExceptionCount (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ)
    (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
    (layerSeed σ κ L hσ h P).1

include hσ in
theorem layer_joint_cost_le (hq : 0< q) (P : RawLayerAt σ κ L h) :
    2*layerRowCost σ κ L h P+layerCircleCost σ κ L h P ≤ 2*q+22*h := by
  have hc:=originalState_joint_continuation_le_excess σ κ hσ
    (layerCanonicalState σ κ L h P) P.property.2.1 P.property.2.2.1 hq
  have hd:=P.property.2.2.2
  rw [classDeficitAt_eq_originalProfileRaw σ κ L hσ P.val nextIndex] at hd
  change 2*(layerRowCost σ κ L h P : ℤ)+(layerCircleCost σ κ L h P : ℤ) ≤
    22*(generatedClassDeficit (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      nextIndex (originalProfileRaw σ κ L hσ P.val)-(q : ℤ))+2*(q : ℤ)-2 at hc
  have hi : ((2*layerRowCost σ κ L h P+layerCircleCost σ κ L h P : ℕ) : ℤ) ≤
      ((2*q+22*h : ℕ) : ℤ) := by
    push_cast
    omega
  exact_mod_cast hi

theorem layer_added_le_anchor_exceptions (P : RawLayerAt σ κ L h) :
    layerAdded σ κ L hσ h P ≤ layerAnchor σ κ L hσ h P+3*layerExceptionCount σ κ L hσ h P := by
  let V:=layerPattern σ κ L hσ h P
  have hm:=MaskedSeed.actual_addedRows_le_anchored_cost
    (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ) V.raw V.noCommon V.rows
  change layerAdded σ κ L hσ h P ≤
    layerAnchor σ κ L hσ h P+3*layerExceptionCount σ κ L hσ h P at hm
  exact hm

theorem layer_joint_address_le (hq : 0< q) (P : RawLayerAt σ κ L h) :
    layerAnchor σ κ L hσ h P+layerAdded σ κ L hσ h P+layerAddresses σ κ L hσ h hq P ≤
      2*layerRowCost σ κ L h P+layerCircleCost σ κ L h P+3*layerExceptionCount σ κ L hσ h P := by
  have hj:=joint_anchored_profile_resource (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ)
    (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
    (by omega : 0<2*q) (layerPattern σ κ L hσ h P)
  have hr:=originalProfileRaw_rowCost σ κ L hσ P.val
  have hc:=originalProfileRaw_circleCost σ κ L hσ P.val
  change layerAnchor σ κ L hσ h P+layerAdded σ κ L hσ h P+layerAddresses σ κ L hσ h hq P ≤
    2*generatedRowContinuationCost (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (originalProfileRaw σ κ L hσ P.val)+
    generatedCircleContinuationCost (stemFamily σ (sourceProfile L)) κ (gramProfile L) nextIndex
      (originalProfileRaw σ κ L hσ P.val)+3*layerExceptionCount σ κ L hσ h P at hj
  change generatedRowContinuationCost (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (originalProfileRaw σ κ L hσ P.val)=layerRowCost σ κ L h P at hr
  change generatedCircleContinuationCost (stemFamily σ (sourceProfile L)) κ (gramProfile L) nextIndex
    (originalProfileRaw σ κ L hσ P.val)=layerCircleCost σ κ L h P at hc
  rw [hr,hc] at hj
  exact hj

theorem actualProfiles_added_le (hq : 0< q) (v : Index)
    (hv : v∈actualProfiles σ κ L hσ h hq) : v.added ≤ v.anchored+66*h := by
  obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hv
  have hm:=layer_added_le_anchor_exceptions σ κ L hσ h P
  have he:=layerSeed_noncubic_le σ κ L hσ h hq P
  change layerExceptionCount σ κ L hσ h P ≤ 22*h at he
  change layerAdded σ κ L hσ h P ≤ layerAnchor σ κ L hσ h P+66*h
  omega

theorem actualProfiles_joint_address_le (hq : 0< q) (v : Index)
    (hv : v∈actualProfiles σ κ L hσ h hq) : v.anchored+v.added+v.addresses ≤ 2*q+88*h := by
  obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hv
  have hj:=layer_joint_address_le σ κ L hσ h hq P
  have hc:=layer_joint_cost_le σ κ L hσ h hq P
  have he:=layerSeed_noncubic_le σ κ L hσ h hq P
  change layerExceptionCount σ κ L hσ h P ≤ 22*h at he
  change layerAnchor σ κ L hσ h P+layerAdded σ κ L hσ h P+
    layerAddresses σ κ L hσ h hq P ≤ 2*q+88*h
  omega

/-- Generic envelope masks have their own e. No identification with the
actual mask is made in this clipping calculation. -/
theorem clipped_address_exponent_le {q h s M kA e K a : ℕ}
    (hs : s ≤ 20*h) (he : e ≤ 22*h) (hK : K ≤ 2*q+s)
    (hM : M ≤ kA+66*h) (hj : kA+M+a ≤ 2*q+88*h) :
    2*s+2*M+a+(K/2+kA-M+4*e) ≤ 3*q+292*h := by
  by_cases hsub : M ≤ K/2+kA
  · omega
  · omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end
