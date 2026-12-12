import graph.offdiag.gram.actual.labeled_strip_family
import graph.offdiag.gram.numeric.strip_state
import graph.numeric

/-!
# Native input

This module collects the following parts, each in its own section:

- `native_input_equiv`: Exact native input presentation of every genuine numeric all-core word
- `native_input_metadata`: Literal word and finite weight of the native input bridge
-/

/-! ## `native_input_equiv` -/

section

/-! # Exact native input presentation of every genuine numeric all-core word

The variable positive numeric carrier is fixed uniquely by the actual
rooted tag set. Repacking its genuine word at a fixed original index
retains the complete raw pairing, root and every label. No terminal,
shortness, strip decoder or family reconstruction premise is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramActualAllCoreLastState (δ n : ℕ) :=
  {X : GramActualTaggedLastRootConfiguration n //
    (∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v) ∧
      (gramDimensionDeficit X.1.1).toNat=δ}

abbrev GramNumericAllCoreAtIndex (δ n N : ℕ) (r : Fin N) :=
  {X : GramNumericStripState N r // X.index=n ∧ X.deficit.toNat=δ}

abbrev GramActualAllCoreLastNumericLabels (δ n N : ℕ) (r : Fin N) :=
  ΣS : GramActualAllCoreLastState δ n,
    NumericRootedLabels (GramIntrinsicTaggedCorePort S.val.1.1) r S.val.2.val

abbrev GramNumericAllCoreInput (δ n : ℕ) :=
  ΣL : ℕ,GramNumericAllCoreAtIndex δ n (L+1) (0 : Fin (L+1))

noncomputable def gramActualLabeledAllCoreStateEquiv (δ n : ℕ) :
    GramActualLabeledAllCoreConfiguration δ n ≃
      (ΣS : GramActualAllCoreLastState δ n,
        RootFixedFiniteLabels (GramIntrinsicTaggedCorePort S.val.1.1) S.val.2.val) where
  toFun X:=⟨⟨X.val.1,X.property⟩,X.val.2⟩
  invFun X:=⟨⟨X.1.val,X.2⟩,X.1.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

noncomputable def gramNumericAllCoreAtIndexToLabels {δ n N : ℕ} {r : Fin N}
    (X : GramNumericAllCoreAtIndex δ n N r) : GramActualAllCoreLastNumericLabels δ n N r := by
  rcases X with ⟨⟨⟨j,W⟩,hf⟩,hp⟩
  have hj : j=n:=hp.1
  have hd:=hp.2
  subst j
  exact ⟨⟨gramNumericActiveLastState r W,hf,hd⟩,⟨W.val.2,rfl⟩⟩

noncomputable def gramNumericAllCoreAtIndexOfLabels {δ n N : ℕ} {r : Fin N}
    (Y : GramActualAllCoreLastNumericLabels δ n N r) : GramNumericAllCoreAtIndex δ n N r := by
  let W:=gramNumericLastStateWithLabels r Y.1.val Y.2.val Y.2.property
  let X : GramNumericStripState N r:=⟨⟨n,W⟩,Y.1.property.1⟩
  exact ⟨X,rfl,Y.1.property.2⟩

noncomputable def gramNumericAllCoreAtIndexLabelsEquiv (δ n N : ℕ) (r : Fin N) :
    GramNumericAllCoreAtIndex δ n N r ≃ GramActualAllCoreLastNumericLabels δ n N r where
  toFun:=gramNumericAllCoreAtIndexToLabels
  invFun:=gramNumericAllCoreAtIndexOfLabels
  left_inv:=by
    rintro ⟨⟨⟨j,⟨⟨A,e⟩,hr⟩⟩,hf⟩,hj,hd⟩
    change j=n at hj
    subst j
    rfl
  right_inv:=by
    rintro ⟨⟨⟨A,⟨z,hz⟩⟩,hf,hd⟩,⟨e,he⟩⟩
    change Fin N≃GramIntrinsicTaggedCorePort A.1 at e
    change e r=z at he
    subst z
    simp only [gramNumericAllCoreAtIndexToLabels,gramNumericAllCoreAtIndexOfLabels,
      gramNumericActiveLastState,gramNumericLastStateWithLabels]

noncomputable def gramNumericAllCoreInputLabelSwap (δ n : ℕ) :
    (ΣL : ℕ,GramActualAllCoreLastNumericLabels δ n (L+1) (0 : Fin (L+1))) ≃
      (ΣS : GramActualAllCoreLastState δ n,
        ΣL : ℕ,NumericRootedLabels (GramIntrinsicTaggedCorePort S.val.1.1)
          (0 : Fin (L+1)) S.val.2.val) where
  toFun X:=⟨X.2.1,X.1,X.2.2⟩
  invFun X:=⟨X.2.1,X.1,X.2.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

noncomputable def gramNumericAllCoreInputNativeEquiv (δ n : ℕ) :
    GramNumericAllCoreInput δ n ≃ GramActualLabeledAllCoreConfiguration δ n :=
  (((Equiv.sigmaCongrRight (fun L=>gramNumericAllCoreAtIndexLabelsEquiv δ n (L+1)
    (0 : Fin (L+1)))).trans (gramNumericAllCoreInputLabelSwap δ n)).trans
      (Equiv.sigmaCongrRight (fun S=>numericSuccRootedLabelsEquiv S.val.2.val))).trans
        (gramActualLabeledAllCoreStateEquiv δ n).symm

/-- Every native all-core input is exactly a genuine numeric state with
its actual positive label carrier and original index. -/
noncomputable def gramActualLabeledAllCoreNumericEquiv (δ n : ℕ) :
    GramActualLabeledAllCoreConfiguration δ n ≃
      (ΣL : ℕ,{X : GramNumericStripState (L+1) (0 : Fin (L+1)) //
        X.index=n ∧ X.deficit.toNat=δ}) :=
  (gramNumericAllCoreInputNativeEquiv δ n).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_input_metadata` -/

section

/-! # Literal word and finite weight of the native input bridge

The unique-cardinality repacking changes only label presentation. Its
full actual raw pairing is unchanged across the original-index equality,
and its finite color weight is exactly preserved. Finiteness comes from
the proved native input equivalence, without a carrier cutoff.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable instance gramNumericAllCoreInputFintype (δ n : ℕ) :
    Fintype (GramNumericAllCoreInput δ n) :=
  Fintype.ofEquiv (GramActualLabeledAllCoreConfiguration δ n)
    (gramActualLabeledAllCoreNumericEquiv δ n)

 theorem gramNumericAllCoreInputNativeEquiv_card (δ n : ℕ) :
    Nat.card (GramNumericAllCoreInput δ n)=Nat.card (GramActualLabeledAllCoreConfiguration δ n) :=
  Nat.card_congr (gramNumericAllCoreInputNativeEquiv δ n)

 theorem gramNumericAllCoreInputNativeEquiv_weight {δ n : ℕ}
    (X : GramNumericAllCoreInput δ n) (d m : ℕ) :
    gramMinimalColorWeight (gramNumericAllCoreInputNativeEquiv δ n X).val.1.1 d m=
      gramMinimalColorWeight X.2.val.word.val.1 d m := by
  rcases X with ⟨L,⟨⟨⟨j,W⟩,hf⟩,hj,hd⟩⟩
  change j=n at hj
  subst j
  rfl

 theorem gramNumericAllCoreInputNativeEquiv_raw_heq {δ n : ℕ}
    (X : GramNumericAllCoreInput δ n) :
    HEq (gramMinimalConfigurationRaw (gramNumericAllCoreInputNativeEquiv δ n X).val.1.1)
      (gramMinimalConfigurationRaw X.2.val.word.val.1) := by
  rcases X with ⟨L,⟨⟨⟨j,W⟩,hf⟩,hj,hd⟩⟩
  change j=n at hj
  subst j
  rfl

 theorem gramNumericAllCoreInputNativeEquiv_deficit {δ n : ℕ}
    (X : GramNumericAllCoreInput δ n) :
    gramDimensionDeficit (gramNumericAllCoreInputNativeEquiv δ n X).val.1.1.1=X.2.val.deficit := by
  rcases X with ⟨L,⟨⟨⟨j,W⟩,hf⟩,hj,hd⟩⟩
  change j=n at hj
  subst j
  rfl

 theorem gramActualLabeledAllCoreNumericEquiv_index {δ n : ℕ}
    (X : GramActualLabeledAllCoreConfiguration δ n) :
    (gramActualLabeledAllCoreNumericEquiv δ n X).2.val.index=n :=
  (gramActualLabeledAllCoreNumericEquiv δ n X).2.property.1

 theorem gramActualLabeledAllCoreNumericEquiv_length {δ n : ℕ}
    (X : GramActualLabeledAllCoreConfiguration δ n) :
    (gramActualLabeledAllCoreNumericEquiv δ n X).2.val.index+1=n+1 :=
  congrArg (fun j : ℕ=>j+1) (gramActualLabeledAllCoreNumericEquiv_index X)

 theorem gramActualLabeledAllCoreNumericEquiv_weight {δ n : ℕ}
    (X : GramActualLabeledAllCoreConfiguration δ n) (d m : ℕ) :
    gramMinimalColorWeight (gramActualLabeledAllCoreNumericEquiv δ n X).2.val.word.val.1 d m=
      gramMinimalColorWeight X.val.1.1 d m := by
  have h:=gramNumericAllCoreInputNativeEquiv_weight
    (gramActualLabeledAllCoreNumericEquiv δ n X) d m
  change gramMinimalColorWeight
      (gramNumericAllCoreInputNativeEquiv δ n
        ((gramNumericAllCoreInputNativeEquiv δ n).symm X)).val.1.1 d m=_ at h
  rw [(gramNumericAllCoreInputNativeEquiv δ n).apply_symm_apply X] at h
  exact h.symm

 theorem gramActualLabeledAllCoreNumericEquiv_raw_heq {δ n : ℕ}
    (X : GramActualLabeledAllCoreConfiguration δ n) :
    HEq (gramMinimalConfigurationRaw (gramActualLabeledAllCoreNumericEquiv δ n X).2.val.word.val.1)
      (gramMinimalConfigurationRaw X.val.1.1) := by
  have h:=gramNumericAllCoreInputNativeEquiv_raw_heq
    (gramActualLabeledAllCoreNumericEquiv δ n X)
  change HEq (gramMinimalConfigurationRaw
      (gramNumericAllCoreInputNativeEquiv δ n
        ((gramNumericAllCoreInputNativeEquiv δ n).symm X)).val.1.1) _ at h
  rw [(gramNumericAllCoreInputNativeEquiv δ n).apply_symm_apply X] at h
  exact h.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
