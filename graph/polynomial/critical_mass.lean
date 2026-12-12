import graph.reference.oriented_marked_aggregation
import graph.vertical.tail_variance
import graph.proper.orbit_deficit_allocation

/-!
# Critical mass

This module collects the following parts, each in its own section:

- `critical_mass`: Marked collision mass for ordered proper-tree coefficients
- `critical_mass_unpaired`: The marked collision estimate at an observed unpaired cost
-/

/-! ## `critical_mass` -/

section

/-! # Marked collision mass for ordered proper-tree coefficients

The covariance row sum bounds a complete clean packet by the ordered squared
mass. For the unmatched word, Cauchy–Schwarz uses the number of ordered proper
forests of the given total cost. Both estimates apply to the coefficient list
used by the retained witness, including repeated isomorphism classes. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion NonnegativeMoments CostConstrainedWords ProperOrbitCoefficientMass
  VerticalTailVariance MinimalMarkedWick

private theorem sum_supportedCleanPairWeight_le_ordered (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∑ P : SupportedCleanPairPayload f, supportedCleanPairWeight f γ P) ≤
      orderedMass γ f := by
  classical
  calc
    _ = ∑ t : f.support, ∑ u : f.support,
        |f t.val| * |f u.val| * cleanPayloadMass γ t.val u.val := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro u _
      change (∑ _P : CleanBlockMatePayload (Cactus.encode t.val).toShape
        (Cactus.encode u.val).toShape, |f t.val| * |f u.val| * (γ / 2) ^ t.val.cost) = _
      unfold cleanPayloadMass
      rw [Finset.mul_sum]
    _ = ∑ t : f.support, ∑ u : f.support,
        |f t.val| * |f u.val| * Cactus.leadingCovariance γ t.val u.val := by
      simp only [cleanPayloadMass_eq_leadingCovariance]
    _ = ∑ t : f.support, ∑ u ∈ f.support,
        |f t.val| * |f u| * Cactus.leadingCovariance γ t.val u := by
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_coe_sort f.support
        (fun u => |f t.val| * |f u| * Cactus.leadingCovariance γ t.val u)
    _ = ∑ t ∈ f.support, ∑ u ∈ f.support,
        |f t| * |f u| * Cactus.leadingCovariance γ t u :=
      Finset.sum_coe_sort f.support
        (fun t => ∑ u ∈ f.support, |f t| * |f u| * Cactus.leadingCovariance γ t u)
    _ = leadingVariance γ (NonnegativeMoments.absolute f) := by
      simp only [leadingVariance, absolute_support, absolute_apply]
    _ ≤ _ := by
      simpa only [orderedMass, absolute_support, absolute_apply, sq_abs] using
        leadingVariance_le (absolute f) (by simpa only [absolute_support] using hf) hγ

private theorem sharpCleanCodeMass_le_ordered (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    {γ : ℝ} (hγ : 0 ≤ γ) (p u R : ℕ) (M : Type*) [Fintype M] :
    sharpCleanCodeMass f γ p u R M ≤
      (Nat.card M : ℝ) * (orderedMass γ f ^ p *
        ∑ w ∈ supportedWordsWithinCost f u R, discountedWord γ f w) := by
  have hterm (z : Fin p → SupportedCleanPairPayload f) (w : Fin u → f.support) :
      (∑ _meta : M,
        ∑ _primary : Fin ((∑ i, ((w i).val).cost)/2) → Fin 2,
          cleanPayloadWordWeight f γ p z * discountedWord (γ/2) f w) ≤
        (Nat.card M : ℝ) * (cleanPayloadWordWeight f γ p z * discountedWord γ f w) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_pow,Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_left (primary_discountedWord_le_joint hγ w)
      (cleanPayloadWordWeight_nonneg f hγ p z)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (Fintype.card M))
    convert hh using 1; ring
  unfold sharpCleanCodeMass
  calc
    _ ≤ ∑ z : Fin p → SupportedCleanPairPayload f,
        ∑ w ∈ supportedWordsWithinCost f u R,
          (Nat.card M : ℝ) * (cleanPayloadWordWeight f γ p z * discountedWord γ f w) := by
      apply Finset.sum_le_sum
      intro z _
      exact Finset.sum_le_sum (fun w _ => hterm z w)
    _ = (Nat.card M : ℝ) *
        ((∑ z : Fin p → SupportedCleanPairPayload f, cleanPayloadWordWeight f γ p z) *
          ∑ w ∈ supportedWordsWithinCost f u R, discountedWord γ f w) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
    _ ≤ _ := by
      have hs : (∑ z : Fin p → SupportedCleanPairPayload f, cleanPayloadWordWeight f γ p z) =
          (∑ P : SupportedCleanPairPayload f, supportedCleanPairWeight f γ P)^p := by
        rw [Fintype.sum_pow]
        rfl
      rw [hs]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun w _ => discountedWord_nonneg _ w))
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun P _ => supportedCleanPairWeight_nonneg f hγ P))
        (sum_supportedCleanPairWeight_le_ordered f hf hγ) p

private theorem discounted_sum_le_ordered (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) {γ : ℝ} (hγ : 0 ≤ γ)
    (hV : orderedMass γ f ≤ 1) (u R : ℕ) :
    (∑ w ∈ supportedWordsWithinCost f u R, discountedWord γ f w) ≤
      Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R := by
  let A := supportedWordsWithinCost f u R
  have hm : 0 ≤ orderedMass γ f := Finset.sum_nonneg (fun _ _ => by positivity)
  have hs (w : Fin u → f.support) :
      discountedWord γ f w ^ 2 = ∏ i, γ ^ (w i).val.cost * (f (w i).val)^2 := by
    simp only [discountedWord, ←Finset.prod_pow, mul_pow, sq_abs, Real.sq_sqrt (pow_nonneg hγ _)]
    exact Finset.prod_congr rfl (fun _ _ => mul_comm _ _)
  have hsq : ∑ w ∈ A, discountedWord γ f w ^ 2 ≤ 1 := by
    calc
      _ ≤ ∑ w : Fin u → f.support, discountedWord γ f w ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = (orderedMass γ f)^u := by
        simp_rw [hs]
        rw [←Fintype.sum_pow (fun t : f.support => γ^t.val.cost * (f t.val)^2)]
        congr 1
        exact Finset.sum_coe_sort f.support (fun t => γ ^ t.cost * (f t)^2)
      _ ≤ 1 := pow_le_one₀ hm hV
  have hc : (A.card:ℝ) ≤ (R+1 : ℝ)*4^R := by
    exact_mod_cast ProperCostWordCode.supported_proper_words_card_le f hf u R
  have hsum : (∑ w ∈ A, discountedWord γ f w)^2 ≤ A.card * ∑ w ∈ A, discountedWord γ f w ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hprod := (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg A.card)).trans_eq (mul_one _)
  have hbudget := hsum.trans (hprod.trans hc)
  have hr : (Real.sqrt (R+1:ℝ)*(2:ℝ)^R)^2 = (R+1:ℝ)*4^R := by
    rw [mul_pow,Real.sq_sqrt (by positivity),←pow_mul, Nat.mul_comm R 2,pow_mul]
    norm_num
  have hnon : 0 ≤ Real.sqrt (R+1:ℝ)*(2:ℝ)^R := by positivity
  nlinarith only [hbudget, hr, hnon]

private theorem sharpCleanCodeMass_le_ordered_one (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) {γ : ℝ} (hγ : 0 ≤ γ)
    (hV : orderedMass γ f ≤ 1) (p u R : ℕ) (M : Type*) [Fintype M] :
    sharpCleanCodeMass f γ p u R M ≤
      (Nat.card M : ℝ)*Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R := by
  have hm : 0 ≤ orderedMass γ f := Finset.sum_nonneg (fun _ _ => by positivity)
  apply (sharpCleanCodeMass_le_ordered f hf hγ p u R M).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans _ (discounted_sum_le_ordered f hf hγ hV u R)
  exact mul_le_of_le_one_left (Finset.sum_nonneg (fun w _ => discountedWord_nonneg _ w))
    (pow_le_one₀ hm hV)

theorem sharpAllCleanCodeMass_le_ordered
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t) {γ : ℝ} (hγ : 0 ≤ γ)
    (hV : orderedMass γ f ≤ 1) (k R : ℕ) (M : Type*) [Fintype M] :
    sharpAllCleanCodeMass f γ k R M ≤
      ((k/2+1 : ℕ) : ℝ)*(Nat.card M : ℝ)*Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R := by
  unfold sharpAllCleanCodeMass
  calc
    _ ≤ ∑ _p : Fin (k/2+1),
        (Nat.card M : ℝ)*Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R := by
      apply Finset.sum_le_sum
      intro p _
      exact sharpCleanCodeMass_le_ordered_one f hf hγ hV p.val (k-2*p.val) R M
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]
      ring

/-- At every deficit above the compulsory loss, the actual oriented marked
mass is bounded using only the ordered squared mass on proper trees. -/
theorem orientedReferenceLiteralMarkedSurvivor_mass_le_ordered
    {f : DerivationTree →₀ ℝ} {q n d m δ Dv T B : ℕ} {flip : Fin (2*q) → Bool}
    (hd : 0 < d) (hf : ∀ t ∈ f.support, Cactus.Proper t) (hq : 0 < q) (hqδ : q ≤ δ)
    (hT : T ≤ Dv) (hB : B ≤ n+2)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : orderedMass γ f ≤ 1)
    (marks : (Fin (2*q) → LiteralIntervalMarkCode B Dv) →
      ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
        WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks,
        supportedOriginalWickWeight d m X.val) ≤
      (d : ℝ)*referenceMarkedMassConstant^δ*((Dv : ℝ)+1)^(55*δ)*
        ((n:ℝ)+3)^(23*δ)*((q:ℝ)+1)^(4*q+10*(δ-q)+6)*
          (2:ℝ)^(28*T*δ)/(d:ℝ)^δ := by
  have hactual := orientedReferenceMarkedSurvivor_mass_le_alphabets_of_code (flip := flip)
    hd hq hqδ hT hvertex hcost fallback hcal hγ hγ1
    (fun k cap Z _ => sharpAllCleanCodeMass_le_ordered f hf (by linarith) hV k cap Z) marks
  have hcard : Fintype.card (Fin (2*q) → LiteralIntervalMarkCode B Dv) = (2*B*Dv^2)^(2*q) := by
    rw [←Nat.card_eq_fintype_card]
    exact literalIntervalMarkFamilies_card (2*q) B Dv
  rw [hcard] at hactual
  have hnum : 0 ≤ referenceMarkedNumericMass (n+2) q d δ Dv T := by
    dsimp only [referenceMarkedNumericMass,referenceStratumConstant,referenceMetadataConstant]
    positivity
  apply (hactual.trans (mul_le_mul_of_nonneg_right (reference_marked_outer_all q n δ B Dv hq hqδ hB) hnum)).trans_eq
  dsimp only [referenceMarkedNumericMass, referenceMarkedMassConstant]
  push_cast
  rw [show 55*δ=4*δ+51*δ by omega,show 23*δ=10*δ+13*δ by omega,
    show 10*(δ-q)=2*(δ-q)+8*(δ-q) by omega]
  simp only [mul_pow,pow_add,div_eq_mul_inv]
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `critical_mass_unpaired` -/

section

/-! # The marked collision estimate at an observed unpaired cost

A bound on the unmatched word restricts only the ordinary part of the
reference encoder. The clean pairs still range over the full support. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick CostConstrainedWords ProperOrbitCoefficientMass VerticalTailVariance

private abbrev CostAlphabet (f : DerivationTree →₀ ℝ) (k cap : ℕ) (A : Type) :=
  Σ p : Fin (k/2+1), SharpCleanAlphabet f p.val (k-2*p.val) cap A

private def setCap {f : DerivationTree →₀ ℝ} {k s t : ℕ} {A : Type}
    (z : CostAlphabet f k s A)
    (h : ∑ i, ((z.2.2.1.val i).val).cost ≤ t) : CostAlphabet f k t A :=
  ⟨z.1, z.2.1, ⟨z.2.2.1.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, z.2.2.2⟩

private theorem same_of_setCap_eq {f : DerivationTree →₀ ℝ} {k s t : ℕ} {A : Type}
    (x y : CostAlphabet f k s A)
    (hx : ∑ i, ((x.2.2.1.val i).val).cost ≤ t)
    (hy : ∑ i, ((y.2.2.1.val i).val).cost ≤ t)
    (he : setCap x hx = setCap y hy) : x=y := by
  let B := {z : CostAlphabet f k t A // ∑ i, ((z.2.2.1.val i).val).cost ≤ s}
  let back (z : B) := setCap z.val z.property
  have hX : ∑ i, ((x.2.2.1.val i).val).cost ≤ s := (Finset.mem_filter.mp x.2.2.1.property).2
  have hY : ∑ i, ((y.2.2.1.val i).val).cost ≤ s := (Finset.mem_filter.mp y.2.2.1.property).2
  exact congrArg back (Subtype.ext (a1 := (⟨setCap x hx,hX⟩ : B)) (a2 := ⟨setCap y hy,hY⟩) he)

set_option maxHeartbeats 1200000 in
/-- In one actual minimal stratum, the retained tree-size cap contributes only
to the metadata alphabet when the ordinary coefficient word costs at most `U`. -/
theorem markedMinimal_mass_le_unpaired_cost
    {f : DerivationTree →₀ ℝ} {k d δ Dv T M R U : ℕ} {word : Fin k → Bool × Bool}
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    (∑ X : {X : ActualReferenceMinimalArityInput f k d δ M R word marks // X.val.referenceOrdinaryCost ≤ U},
      idealReferenceInputWeight γ X.val.val) ≤
      ((d:ℝ)*8^δ/(d:ℝ)^δ) * sharpAllCleanCodeMass f γ k U
        (ActualReferenceGlobalMetadata k Dv δ M R word × (Fin (56*δ) → Fin 3)) := by
  classical
  let A := ActualReferenceGlobalMetadata k Dv δ M R word × (Fin (56*δ) → Fin 3)
  let S := {X : ActualReferenceMinimalArityInput f k d δ M R word marks // X.val.referenceOrdinaryCost ≤ U}
  let e := encodeActualReferenceGlobalMinimal (d:=d) (δ:=δ) (M:=M) (R:=R)
    (word:=word) (marks:=marks) hvertex hcost fallback
  let enc (X : S) : CostAlphabet f k U A := setCap (e X.val) X.property
  let w (z : CostAlphabet f k U A) := sharpCleanAlphabetWeight f γ z.2
  let c := (d:ℝ)*8^δ/(d:ℝ)^δ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hE : Function.Injective enc := by
    intro X Y he
    apply Subtype.ext
    apply encodeActualReferenceGlobalMinimal_injective hvertex hcost fallback
    exact same_of_setCap_eq (e X.val) (e Y.val) X.property Y.property he
  have hw (X : S) : idealReferenceInputWeight γ X.val.val ≤ c*w (enc X) :=
    idealReferenceInputWeight_le_reference_stream_code hcost hγ hγ1 X.val.val
      (X.val.val.localMiddleMetadata hvertex,
        X.val.val.referenceJointMetadata hvertex fallback X.val.middleEnumeration X.val.referenceEnumeration)
  have hn : ∀ z : CostAlphabet f k U A, 0 ≤ w z := fun z =>
    sharpCleanAlphabetWeight_nonneg f (by linarith : 0 ≤ γ) z.2
  calc
    _ ≤ ∑ X : S, c*w (enc X) := Finset.sum_le_sum (fun X _ => hw X)
    _ = ∑ z ∈ Finset.univ.image enc, c*w z := by
      rw [Finset.sum_image]
      exact fun x _ y _ h => hE h
    _ ≤ ∑ z : CostAlphabet f k U A, c*w z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => mul_nonneg hc (hn z))
    _ = _ := by
      rw [←Finset.mul_sum]
      congr 1
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl (fun p _ => sum_sharpCleanAlphabetWeight_eq_mass f γ p.val _ U A)

/-- The ordinary word is read from the minimally marked pattern before quotient extension. -/
noncomputable def markedExtensionUnpairedCost
    {f : DerivationTree →₀ ℝ} {k d δ0 e M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d) {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    (X : ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks) :=
  (encodeActualMarkedOriginalExtension hd X).1.val.referenceOrdinaryCost

set_option maxHeartbeats 1200000 in
private theorem markedExtension_mass_le_unpaired_cost
    {f : DerivationTree →₀ ℝ} {k d m δ0 e Dv T M R U : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d) (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    (∑ X : {X : ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks //
        markedExtensionUnpairedCost hd X ≤ U}, supportedOriginalWickWeight d m X.val.val) ≤
      (((max 2 (k*Dv) : ℕ) : ℝ)^(3*e)*((8:ℝ)/(d:ℝ))^e) *
      (((d:ℝ)*8^δ0/(d:ℝ)^δ0) * sharpAllCleanCodeMass f γ k U
        (ActualReferenceGlobalMetadata k Dv δ0 M R word × (Fin (56*δ0) → Fin 3))) := by
  classical
  let S := {X : ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks //
    markedExtensionUnpairedCost hd X ≤ U}
  let A := {X : ActualReferenceMinimalArityInput f k d δ0 M R word marks // X.val.referenceOrdinaryCost ≤ U}
  let B := fun X : A => ExactWickExtensions X.val.val.pattern X.val.val.witness e
  let Z := (X : A) × B X
  let enc (X : S) : Z := ⟨⟨(encodeActualMarkedOriginalExtension hd X.val).1,X.property⟩,
    (encodeActualMarkedOriginalExtension hd X.val).2⟩
  let forget (z : Z) : ActualReferenceMinimalWithExtension f k d δ0 e M R word marks := ⟨z.1.val,z.2⟩
  let w (z : Z) := supportedOriginalWickWeight d m (forgetActualReferenceMinimalExtension (forget z))
  have hinj : Function.Injective enc := fun X Y h =>
    Subtype.ext (encodeActualMarkedOriginalExtension_injective hd (congrArg forget h))
  let c := ((max 2 (k*Dv) : ℕ) : ℝ)^(3*e)*((8:ℝ)/d)^e
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hpoint (X : A) : (∑ P : B X, w ⟨X,P⟩) ≤ c*idealReferenceInputWeight γ X.val.val := by
    let Y := X.val.val
    have hb := sum_actualWickExtensions_le_ideal (e:=e) Y.trees hd Y.pattern Y.witness
      Y.deficit_eq f hcal hγ hγ1
    have hpool := occurrencePool_le_supported_vertex_pool Y.trees (fun i => hvertex _ (Y.1 i).property)
    have hp : ((max 2 (occurrencePool (Shapes Y.trees)) : ℕ) : ℝ)^(3*e) ≤
        ((max 2 (k*Dv) : ℕ) : ℝ)^(3*e) := by
      exact_mod_cast Nat.pow_le_pow_left (max_le_max_left 2 hpool) (3*e)
    have hw : 0 ≤ idealWickCoefficientWeight Y.trees d δ0 γ f Y.pattern := by
      unfold idealWickCoefficientWeight
      exact div_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
        (Nat.cast_nonneg _)) (pow_nonneg (by linarith) _)) (by positivity)
    apply hb.trans
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hw) (show 0 ≤ ((8:ℝ)/d)^e by positivity) using 1
    dsimp [c, idealReferenceInputWeight, idealWickCoefficientWeight, Y]
    ring
  calc
    _ = ∑ X : S, w (enc X) := rfl
    _ = ∑ z ∈ Finset.univ.image enc, w z := by
      rw [Finset.sum_image]
      exact fun x _ y _ h => hinj h
    _ ≤ ∑ z : Z, w z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (actualWickLabelFactor_nonneg _ _ _ _))
    _ = ∑ X : A, ∑ P : B X, w ⟨X,P⟩ := by rw [Fintype.sum_sigma]
    _ ≤ ∑ X : A, c*idealReferenceInputWeight γ X.val.val := Finset.sum_le_sum (fun X _ => hpoint X)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (markedMinimal_mass_le_unpaired_cost hvertex hcost fallback hγ hγ1 marks) hc

/-- Cost of the ordinary word in the minimal quotient selected by the marked encoder. -/
noncomputable def markedSurvivorUnpairedCost {f : DerivationTree →₀ ℝ} {q n d δ : ℕ}
    {flip : Fin (2*q) → Bool} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks) : ℕ :=
  markedExtensionUnpairedCost hd (encodeOrientedReferenceMarkedSurvivor hd X).2

theorem markedSurvivorUnpairedCost_le {f : DerivationTree →₀ ℝ} {q n d δ T : ℕ}
    {flip : Fin (2*q) → Bool} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) : markedSurvivorUnpairedCost hd X ≤ 28*T*δ := by
  let Z := encodeOrientedReferenceMarkedSurvivor hd X
  let Y := encodeActualMarkedOriginalExtension hd Z.2
  have hz : Z.1.deficit ≤ δ := Nat.le_of_lt_succ Z.1.2.1.val.isLt
  change Y.1.val.referenceOrdinaryCost ≤ _
  exact (Y.1.val.referenceOrdinaryCost_le_costCap hcost).trans
    ((Nat.min_le_left _ _).trans (Nat.mul_le_mul_left _ hz))

private theorem exact_zero_extension_pattern {k e : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {W : OverlapWickWitness p} (he : e=0)
    (X : ExactWickExtensions p W e) : X.val.1 = p := by
  subst e
  have hcard : Fintype.card (ExactWickExtensions p W 0) ≤ 1 := by
    simpa only [←Nat.card_eq_fintype_card, Nat.mul_zero, pow_zero] using exactWickExtensions_card_le_pool p W 0
  let Y : ExactWickExtensions p W 0 := ⟨⟨p,W⟩, le_rfl, le_rfl, by simp [weightedClassLoss], rfl⟩
  exact congrArg (fun Z : ExactWickExtensions p W 0 => Z.val.1) ((Fintype.card_le_one_iff_subsingleton.mp hcard).elim X Y)

set_option maxHeartbeats 1500000 in
/-- At the compulsory deficit the selected marks leave the original partition
intact, so the cutoff counts the unpaired tree costs of the original diagram. -/
theorem markedSurvivorUnpairedCost_at_minimum {f : DerivationTree →₀ ℝ} {q n d : ℕ}
    {flip : Fin (2*q) → Bool} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (X : OrientedReferenceMarkedSurvivorInput f q n d q (flip := flip) marks) :
    markedSurvivorUnpairedCost hd X =
      ∑ i ∈ cleanUnpairedPositions X.val.trees d X.val.pattern X.property.nonzero, (X.val.trees i).cost := by
  let Z := encodeOrientedReferenceMarkedSurvivor hd X
  let Y := encodeActualMarkedOriginalExtension hd Z.2
  have he : q-Z.1.deficit=0 := Nat.sub_eq_zero_of_le Z.1.2.1.property
  have hp := exact_zero_extension_pattern he Y.2
  change X.val.pattern=Y.1.val.pattern at hp
  change Y.1.val.referenceOrdinaryCost = _
  rw [ActualReferenceCoreInput.referenceOrdinaryCost_eq, actualReferenceLastTreeRun_trees_cost]
  generalize_proofs h1 h2
  change (∑ i ∈ cleanUnpairedPositions X.val.trees d Y.1.val.pattern h1, (X.val.trees i).cost) = _
  congr 1
  congr 1
  exact hp.symm

private noncomputable def stratumBound (j q d δ Dv U : ℕ) : ℝ :=
  (d:ℝ)*referenceStratumConstant^δ*((Dv:ℝ)+1)^(51*δ)*((j:ℝ)+1)^(13*δ)*
    ((q:ℝ)+1)^(4*q+8*(δ-q)+2)*(2:ℝ)^U/(d:ℝ)^δ

set_option maxHeartbeats 1000000 in
private theorem bounded_stratum {f : DerivationTree →₀ ℝ} {k j q d m δ0 δ Dv T M R U : ℕ}
    {word : Fin k → Bool × Bool} (hd : 0 < d)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hq : 0 < q) (hq0 : q ≤ δ0) (h0δ : δ0 ≤ δ)
    (hk : k ≤ j*(2*q)) (hT : T ≤ Dv) (hU : U ≤ 28*T*δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : orderedMass γ f ≤ 1) (hM : M ≤ 2*δ0) (hR : R ≤ 8*δ0)
    (hdegree : 2*M+R ≤ 4*q+8*(δ0-q))
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    (∑ X : {X : ActualMarkedOriginalExtensionInput f k d δ0 (δ-δ0) M R word marks //
        markedExtensionUnpairedCost hd X ≤ U}, supportedOriginalWickWeight d m X.val.val) ≤
      stratumBound j q d δ Dv U := by
  classical
  let S := {X : ActualMarkedOriginalExtensionInput f k d δ0 (δ-δ0) M R word marks //
    markedExtensionUnpairedCost hd X ≤ U}
  by_cases hs : Nonempty S
  · let Y := (encodeActualMarkedOriginalExtension hd (Classical.choice hs).val).1
    have hMN : M ≤ k*Dv := by
      rw [←Y.property.middleCard]
      exact Y.val.middle_count_le_pool hvertex
    have hS : (referenceMiddleBlocks word).card ≤ 2*δ0 := Y.val.middle_block_count_le
    let A := ActualReferenceGlobalMetadata k Dv δ0 M R word × (Fin (56*δ0) → Fin 3)
    have hmeta : (Nat.card A:ℝ) ≤ referenceGlobalMetadataBound k Dv δ0 M R := by
      exact_mod_cast actualReferenceGlobalMetadata_with_secondary_card_le k Dv δ0 M R word hMN hS
    have hm := (sharpAllCleanCodeMass_le_ordered f hf (by linarith) hV k U A).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmeta (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) (by positivity))
    exact ((markedExtension_mass_le_unpaired_cost hd hvertex hcost fallback hcal hγ hγ1 marks).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity))).trans
      (reference_stratum_unpaired_numeric hd hq hq0 h0δ hk hT hU (le_refl U) hM hR hdegree)
  · let : IsEmpty S := not_nonempty_iff.mp hs
    change (∑ X : S, _) ≤ _
    rw [Finset.sum_of_isEmpty]
    unfold stratumBound referenceStratumConstant referenceMetadataConstant
    positivity

set_option maxHeartbeats 1400000 in
/-- Large individual trees may occur in the paired part without an exponential
cost. The only exponential factor is now the cutoff on the unpaired word
of the selected minimal marked quotient. -/
theorem orientedReferenceLiteralMarkedSurvivor_mass_le_unpaired_cost
    {f : DerivationTree →₀ ℝ} {q n d m δ Dv T B U : ℕ} {flip : Fin (2*q) → Bool}
    (hd : 0 < d) (hf : ∀ t ∈ f.support, Cactus.Proper t) (hq : 0 < q) (hqδ : q ≤ δ)
    (hT : T ≤ Dv) (hB : B ≤ n+2) (hU : U ≤ 28*T*δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : orderedMass γ f ≤ 1)
    (marks : (Fin (2*q) → LiteralIntervalMarkCode B Dv) →
      ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
        WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : {X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks //
        markedSurvivorUnpairedCost hd X ≤ U}, supportedOriginalWickWeight d m X.val.val) ≤
      (d:ℝ)*referenceMarkedMassConstant^δ*((Dv:ℝ)+1)^(55*δ)*
        ((n:ℝ)+3)^(23*δ)*((q:ℝ)+1)^(4*q+10*(δ-q)+6)*(2:ℝ)^U/(d:ℝ)^δ := by
  classical
  let A := Fin (2*q) → LiteralIntervalMarkCode B Dv
  let I := OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A
  let F (i : I) := {X : ActualMarkedOriginalExtensionInput f (2*q*(n+2)) d i.deficit
      (δ-i.deficit) i.middle i.reference i.word (marks i.1) // markedExtensionUnpairedCost hd X ≤ U}
  let S := {X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks //
    markedSurvivorUnpairedCost hd X ≤ U}
  let enc (X : S) : (i : I) × F i :=
    ⟨(encodeOrientedReferenceMarkedSurvivor hd X.val).1,
      (encodeOrientedReferenceMarkedSurvivor hd X.val).2, X.property⟩
  let forget (z : (i : I) × F i) : OrientedReferenceStratifiedOriginalInput f q n d δ (flip := flip) marks :=
    ⟨z.1,z.2.val⟩
  have hinj : Function.Injective enc := fun X Y h =>
    Subtype.ext (encodeOrientedReferenceMarkedSurvivor_injective hd (congrArg forget h))
  let w (z : (i : I) × F i) := supportedOriginalWickWeight d m z.2.val.val
  let b := stratumBound (n+2) q d δ Dv U
  have hb : 0 ≤ b := by dsimp [b,stratumBound,referenceStratumConstant,referenceMetadataConstant]; positivity
  have hp (i : I) : ∑ X : F i, w ⟨i,X⟩ ≤ b :=
    bounded_stratum hd hf hq i.2.1.property (Nat.le_of_lt_succ i.2.1.val.isLt)
      (by rw [Nat.mul_comm (2*q) (n+2)]) hT hU hvertex hcost fallback hcal hγ hγ1 hV
      (Nat.le_of_lt_succ i.2.2.1.val.1.isLt) (Nat.le_of_lt_succ i.2.2.1.val.2.isLt)
      i.2.2.1.property (marks i.1)
  have hcard : Fintype.card A = (2*B*Dv^2)^(2*q) := by
    rw [←Nat.card_eq_fintype_card]
    exact literalIntervalMarkFamilies_card (2*q) B Dv
  have hc : (Fintype.card I : ℝ) ≤ (referenceMarkedAlphabetBound ((2*B*Dv^2)^(2*q)) q n δ : ℝ) := by
    rw [←hcard]
    exact_mod_cast orientedReferenceMarkedStratumIndex_card_le q n δ (flip := flip) A hq hqδ
  calc
    _ = ∑ X : S, w (enc X) := rfl
    _ = ∑ z ∈ Finset.univ.image enc, w z := by
      rw [Finset.sum_image]
      exact fun x _ y _ hh => hinj hh
    _ ≤ ∑ z : (i : I) × F i, w z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (actualWickLabelFactor_nonneg _ _ _ _))
    _ = ∑ i : I, ∑ X : F i, w ⟨i,X⟩ := by rw [Fintype.sum_sigma]
    _ ≤ ∑ _i : I, b := Finset.sum_le_sum (fun i _ => hp i)
    _ = (Fintype.card I : ℝ)*b := by simp
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (hc.trans (reference_marked_outer_all q n δ B Dv hq hqδ hB)) hb).trans_eq
      dsimp only [b,stratumBound,referenceMarkedMassConstant]
      push_cast
      rw [show 55*δ=4*δ+51*δ by omega,show 23*δ=10*δ+13*δ by omega,
        show 10*(δ-q)=2*(δ-q)+8*(δ-q) by omega]
      simp only [mul_pow,pow_add,div_eq_mul_inv]
      ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
