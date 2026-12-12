import graph.vertical.initial.minimal.moment_reduction
import graph.vertical.initial.literal.padded_compression_code
import graph.vertical.initial.endpoint.recovered_alphabet

/-!
# Observable endpoint constraints

This module collects the following parts, each in its own section:

- `excess_series`: Finite excess counts sum with an absolute geometric factor
- `count_mass_transfer`: Actual minimal slice counts transfer to rooted mass and norm moments
- `observable_endpoint_constraints`: Endpoint refunds indexed only by observed finite metadata
-/

/-! ## `excess_series` -/

section

/-! # Finite excess counts sum with an absolute geometric factor

Cumulative finite slice counts retain their fixed prefactor. Extra deficit
pays the growth ratio geometrically; no cutoff or additional excess stratum
factor is charged. The application uses the actual literal minimal slices.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open HorizontalSpaceSupport CompletedTrace

/-- A fixed prefactor in cumulative rank counts survives geometric summation
once, rather than once for every possible rank. -/
theorem finite_rank_power_mass_le_two_mul {α : Type*}
    (s : Finset α) (rank : α → ℕ) {B Q x : ℝ}
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hx : 0 ≤ x) (hsmall : Q*x ≤ 1/2)
    (hcount : ∀ e : ℕ, ((s.filter (fun a => rank a ≤ e)).card : ℝ) ≤ B*Q^e) :
    (∑ a ∈ s, x^(rank a)) ≤ 2*B := by
  let N : ℕ := s.sup rank+1
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := Finset.range N) (g := rank)
    (fun a ha => Finset.mem_range.mpr (by
      have hh : rank a ≤ s.sup rank := Finset.le_sup ha
      dsimp only [N]
      omega)) (fun a => x^(rank a))
  have hfiber (e : ℕ) :
      (∑ a ∈ s.filter (fun a => rank a=e), x^(rank a))=
        ((s.filter (fun a => rank a=e)).card : ℝ)*x^e := by
    calc
      _ = ∑ _a ∈ s.filter (fun a => rank a=e), x^e := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard (e : ℕ) : ((s.filter (fun a => rank a=e)).card : ℝ) ≤ B*Q^e := by
    have hsub : s.filter (fun a => rank a=e) ⊆ s.filter (fun a => rank a ≤ e) := by
      intro a ha
      have hh := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hh.1, hh.2.le⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount e)
  calc
    _ = ∑ e ∈ Finset.range N, ∑ a ∈ s.filter (fun a => rank a=e), x^(rank a) := hpart.symm
    _ ≤ ∑ e ∈ Finset.range N, B*(Q*x)^e := by
      apply Finset.sum_le_sum
      intro e _
      rw [hfiber, mul_pow, ←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcard e) (pow_nonneg hx e)
    _ = B*∑ e ∈ Finset.range N, (Q*x)^e := (Finset.mul_sum _ _ _).symm
    _ ≤ B*∑ e ∈ Finset.range N, (1/2 : ℝ)^e := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply Finset.sum_le_sum
      intro e _
      exact pow_le_pow_left₀ (mul_nonneg hQ hx) hsmall e
    _ ≤ B*((1 : ℝ)/(1-1/2)) :=
      mul_le_mul_of_nonneg_left (by
        simpa only [Nat.Ico_zero_eq_range, pow_zero] using
          (geom_sum_Ico_le_of_lt_one (m := 0) (n := N)
            (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))) hB
    _ = 2*B := by norm_num; ring

/-- Any actual weights in [0,1] can be retained in the finite mass without
changing the cumulative-count estimate. -/
theorem finite_rank_weighted_power_mass_le_two_mul {α : Type*}
    (s : Finset α) (rank : α → ℕ) (weight : α → ℝ) {B Q x : ℝ}
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hx : 0 ≤ x) (hsmall : Q*x ≤ 1/2)
    (hweight : ∀ a ∈ s, 0 ≤ weight a ∧ weight a ≤ 1)
    (hcount : ∀ e : ℕ, ((s.filter (fun a => rank a ≤ e)).card : ℝ) ≤ B*Q^e) :
    (∑ a ∈ s, weight a*x^(rank a)) ≤ 2*B := by
  apply (Finset.sum_le_sum (fun a ha =>
    (mul_le_mul_of_nonneg_right (hweight a ha).2 (pow_nonneg hx (rank a))).trans_eq
      (one_mul (x^(rank a))))).trans
  exact finite_rank_power_mass_le_two_mul s rank hB hQ hx hsmall hcount

/-- This is a transfer from the actual finite minimal-configuration slice
cardinality, rather than an assumed weighted diagram estimate. -/
theorem literalMinimalExcessMass_le_two_mul_of_slice_count {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5)
    (ρ : ℝ) (d : ℕ) {B Q : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hsmall : Q*(d : ℝ)⁻¹ ≤ 1/2)
    (hcount : ∀ e : ℕ, (Nat.card (LiteralCompressionExcessSlice τ k e) : ℝ) ≤ B*Q^e) :
    literalMinimalExcessMass τ k ρ d ≤ 2*B := by
  unfold literalMinimalExcessMass
  apply finite_rank_weighted_power_mass_le_two_mul Finset.univ
    (fun C : LiteralMinimalConfiguration τ k => (dimensionDeficit C.2.1-(q : ℤ)).toNat)
    (fun C => ρ^Nat.card (Quotient C.2.1.square)) hB hQ
    (inv_nonneg.mpr (Nat.cast_nonneg d)) hsmall
  · intro C _
    exact ⟨pow_nonneg hρ _, pow_le_one₀ hρ hρ1⟩
  · intro e
    simpa only [LiteralCompressionExcessSlice, Nat.card_eq_fintype_card,
      Fintype.card_subtype] using hcount e

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `count_mass_transfer` -/

section

/-! # Actual minimal slice counts transfer to rooted mass and norm moments

The actual original sector word remains fixed in each slice estimate. Its
finite five-letter alphabet is summed explicitly. Quotient extensions and
extra deficit each cost only their proved absolute factor two. The original
coefficient support is paid exactly once per source copy.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite HorizontalSpaceSupport HorizontalMPEvolution ProperRecursion Quantitative
open CompletedTrace

/-- Fixed-sector slice counts sum over the actual original sector alphabet.
There is no extra excess-cutoff multiplicity in this estimate. -/
theorem sum_literalMinimalExcessMass_le_of_slice_count {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (ρ : ℝ) (d : ℕ) {B Q : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hsmall : Q*(d : ℝ)⁻¹ ≤ 1/2)
    (hcount : ∀ (k : Fin (2*q) → Fin 5) (e : ℕ),
      (Nat.card (LiteralCompressionExcessSlice τ k e) : ℝ) ≤ B*Q^e) :
    (∑ k : Fin (2*q) → Fin 5, literalMinimalExcessMass τ k ρ d) ≤
      (5 : ℝ)^(2*q)*(2*B) := by
  calc
    _ ≤ ∑ _k : Fin (2*q) → Fin 5, 2*B := by
      apply Finset.sum_le_sum
      intro k _
      exact literalMinimalExcessMass_le_two_mul_of_slice_count τ k ρ d
        hρ hρ1 hB hQ hsmall (hcount k)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- A finite cumulative count of actual literal minimal configurations
controls the full rooted Gaussian diagram mass, retaining d^(1-q). -/
theorem rootedGammaDiagramMass_le_of_minimal_slice_count {q d : ℕ}
    (τ : Fin (2*q) → FramedShape) (γ : ℝ) (hq : 0< q) (hd : 0< d)
    (hshape : ∀ b, ProperHorizontalShape (τ b))
    (hγ : 1/8 ≤ γ/2) (hγ1 : γ/2 ≤ 1)
    (hsize : 16*(max 2 (occurrencePool τ))^3 ≤ d) {B Q : ℝ}
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hsmall : Q*(d : ℝ)⁻¹ ≤ 1/2)
    (hcount : ∀ (k : Fin (2*q) → Fin 5) (e : ℕ),
      (Nat.card (LiteralCompressionExcessSlice τ k e) : ℝ) ≤ B*Q^e) :
    rootedGammaDiagramMass τ γ d ≤
      4*(d : ℝ)^(1-(q : ℤ))*(5 : ℝ)^(2*q)*B := by
  have hρ : 0 ≤ γ/2 := by linarith
  have hs := sum_literalMinimalExcessMass_le_of_slice_count τ (γ/2) d
    hρ hγ1 hB hQ hsmall hcount
  calc
    _ ≤ 2*(d : ℝ)^(1-(q : ℤ))*
        ∑ k : Fin (2*q) → Fin 5, literalMinimalExcessMass τ k (γ/2) d :=
      rootedGammaDiagramMass_le_twice_minimal_excess τ γ hq hd hshape hγ hsize
    _ ≤ (2*(d : ℝ)^(1-(q : ℤ)))*((5 : ℝ)^(2*q)*(2*B)) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num)
        (zpow_nonneg (Nat.cast_nonneg d) _))
    _ = _ := by ring

/-- The normalized actual trace count uses the same bound, with the literal
sample/coordinate calibration retained. -/
theorem initialTraceMass_le_of_minimal_slice_count {q d m : ℕ}
    (τ : Fin (2*q) → FramedShape) (γ : ℝ) (hq : 0< q) (hd : 0< d)
    (hshape : ∀ b, ProperHorizontalShape (τ b))
    (hγ : 1/8 ≤ γ/2) (hγ1 : γ/2 ≤ 1)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsize : 16*(max 2 (occurrencePool τ))^3 ≤ d) {B Q : ℝ}
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hsmall : Q*(d : ℝ)⁻¹ ≤ 1/2)
    (hcount : ∀ (k : Fin (2*q) → Fin 5) (e : ℕ),
      (Nat.card (LiteralCompressionExcessSlice τ k e) : ℝ) ≤ B*Q^e) :
    initialTraceMass τ (fun _ => false) d m ≤
      4*(d : ℝ)^(1-(q : ℤ))*(5 : ℝ)^(2*q)*B :=
  (initialTraceMass_le_rootedGammaDiagramMass τ hd γ hcal).trans
    (rootedGammaDiagramMass_le_of_minimal_slice_count τ γ hq hd hshape hγ hγ1
      hsize hB hQ hsmall hcount)

/-- Expanding all original source words pays their original coefficient
L1 exactly once per copy. -/
theorem sum_absolute_original_words_eq_L1_power (H : FramedCombination) (k : ℕ) :
    (∑ word : Fin k → H.support, ∏ b, |H (word b).val|)=
      (finiteCoefficientL1 H)^k := by
  calc
    _ = ∏ _b : Fin k, ∑ τ : H.support, |H τ.val| :=
      (Fintype.prod_sum (fun (_b : Fin k) (τ : H.support) => |H τ.val|)).symm
    _ = _ := by
      rw [show (∑ τ : H.support, |H τ.val|)=finiteCoefficientL1 H from
        Finset.sum_coe_sort H.support (fun τ => |H τ|)]
      simp

/-- This exact uniform-word transfer is a norm moment for the actual
positive initial-collision matrix. Numerical source-layout and final noise
absorption can be supplied separately by proved slice-count bounds. -/
theorem integral_horizontalPositiveInitialCollision_norm_even_le_of_minimal_slice_count
    {d m q : ℕ} (H : FramedCombination) (hH : H∈horizontalSpace)
    (hq : 0< q) (hd : 0< d) (γ : ℝ)
    (hγ : 1/8 ≤ γ/2) (hγ1 : γ/2 ≤ 1)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsize : ∀ word : Fin (2*q) → H.support,
      16*(max 2 (occurrencePool (fun b => (word b).val)))^3 ≤ d)
    {B Q : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hsmall : Q*(d : ℝ)⁻¹ ≤ 1/2)
    (hcount : ∀ (word : Fin (2*q) → H.support) (k : Fin (2*q) → Fin 5) (e : ℕ),
      (Nat.card (LiteralCompressionExcessSlice (fun b => (word b).val) k e) : ℝ) ≤ B*Q^e) :
    (∫ v : Fin m → Fin d → ℝ, ‖horizontalPositiveInitialCollision H v‖^(2*q)
      ∂gaussianSample d m) ≤
      4*(d : ℝ)^(1-(q : ℤ))*(5 : ℝ)^(2*q)*B*(finiteCoefficientL1 H)^(2*q) := by
  apply (integral_horizontalPositiveInitialCollision_norm_even_le_rootedGammaDiagramMass
    H hH hq hd γ hcal).trans
  calc
    _ ≤ ∑ word : Fin (2*q) → H.support, (∏ b, |H (word b).val|)*
        (4*(d : ℝ)^(1-(q : ℤ))*(5 : ℝ)^(2*q)*B) := by
      apply Finset.sum_le_sum
      intro word _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun b _ => abs_nonneg _))
      exact rootedGammaDiagramMass_le_of_minimal_slice_count _ γ hq hd
        (fun b => horizontalSpace_support hH _ (word b).property) hγ hγ1
        (hsize word) hB hQ hsmall (hcount word)
    _ = _ := by
      rw [←Finset.sum_mul, sum_absolute_original_words_eq_L1_power]
      ring

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `observable_endpoint_constraints` -/

section

/-! # Endpoint refunds indexed only by observed finite metadata

The selected copies and sides are read from the three-state refund record.
Their root-token indices are obtained from the stored role support, and
literal original marks supply every prescribed endpoint address. No rooted
pattern, token selector, or anchor address is a code-domain index.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootedRolePacket
open OriginalEstimatesProof.JointRowPartition

noncomputable def observableEndpointEnumeration {K : ℕ} (f : EndpointRefundMetadata K) :
    Fin f.selectedCount ≃ f.selectedCopies :=
  (Fintype.equivFinOfCardEq (by simp [EndpointRefundMetadata.selectedCount])).symm

def EndpointSupportValid {K : ℕ} (τ : Fin K → FramedShape)
    (f : EndpointRefundMetadata K) (X : Finset (RowOccurrence τ)) : Prop :=
  ∀ b∈f.selectedCopies,Sum.inr b∈X

noncomputable def observableEndpointToken {K : ℕ} (τ : Fin K → FramedShape)
    (f : EndpointRefundMetadata K) (X : Finset (RowOccurrence τ))
    (hX : EndpointSupportValid τ f X) : Fin f.selectedCount ↪ Fin X.card where
  toFun i := (canonicalRoleEnumeration τ X).symm
    ⟨Sum.inr (observableEndpointEnumeration f i).val,
      hX _ (observableEndpointEnumeration f i).property⟩
  inj' := by
    intro i j h
    apply (observableEndpointEnumeration f).injective
    apply Subtype.ext
    have he := congrArg (fun a : Fin X.card => (canonicalRoleEnumeration τ X a).val) h
    simp only [Equiv.apply_symm_apply] at he
    exact Sum.inr.inj he

@[simp] theorem observableEndpointToken_row {K : ℕ} (τ : Fin K → FramedShape)
    (f : EndpointRefundMetadata K) (X : Finset (RowOccurrence τ))
    (hX : EndpointSupportValid τ f X) (i : Fin f.selectedCount) :
    (canonicalRoleEnumeration τ X (observableEndpointToken τ f X hX i)).val=
      Sum.inr (observableEndpointEnumeration f i).val := by
  change ((canonicalRoleEnumeration τ X) ((canonicalRoleEnumeration τ X).symm _)).val=_
  rw [Equiv.apply_symm_apply]

noncomputable def observableEndpointSide {K : ℕ} (f : EndpointRefundMetadata K)
    (i : Fin f.selectedCount) : Fin 2 :=
  match f (observableEndpointEnumeration f i).val with
  | some side => side
  | none => 0

noncomputable def observableEndpointAnchor {K : ℕ} (τ : Fin K → FramedShape)
    (z : ∀ b,LiteralMark (τ b)) (f : EndpointRefundMetadata K) :
    Fin f.selectedCount ↪ Fin (Fintype.card (RowOccurrence τ)) where
  toFun i := canonicalRowAddress τ
    (literalEndpointAnchor τ z (observableEndpointEnumeration f i).val)
  inj' := by
    intro i j h
    apply (observableEndpointEnumeration f).injective
    apply Subtype.ext
    exact literalEndpointAnchor_injective τ z ((canonicalRowAddress τ).injective h)

/-- Actual selected roots already belong to the actual role support. -/
theorem actualEndpointSupportValid {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    EndpointSupportValid τ (endpointRefundMetadata p k W hK hshape hm)
      (rootedRowRoleSupport p) := by
  intro b hb
  rw [endpointRefundMetadata_selectedCopies] at hb
  exact endpointSingletonRoot_mem_support p k W hK hshape hm ⟨b,hb⟩

/-- The actual endpoint constraint uses exactly the observed token, side,
and literal-anchor maps. The metadata do not supply an additional address. -/
theorem actualRolePacket_observable_endpoint_constraints
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p)
    (f : EndpointRefundMetadata K) (hf : f=endpointRefundMetadata p k W hK hshape hm)
    (X : Finset (RowOccurrence τ)) (hX : rootedRowRoleSupport p=X)
    (hvalid : EndpointSupportValid τ f X) :
    let P := actualRolePacket p hshape (rowFirst_lt_rowLast p k W hshape hm)
      (canonicalRoleEnumeration τ X) hX (canonicalRowAddress τ)
      (allRootsPairing p k hm W)
    ∀ i,classPacketEndpoints P.2
      (markedEndpointPosition (observableEndpointToken τ f X hvalid)
        (observableEndpointSide f) P.1 i)=observableEndpointAnchor τ z f i := by
  subst f
  subst X
  let f := endpointRefundMetadata p k W hK hshape hm
  have hs : f.selectedCopies=endpointSingletonCopies p :=
    endpointRefundMetadata_selectedCopies p k W hK hshape hm
  let d : Fin f.selectedCount ≃ endpointSingletonCopies p :=
    (observableEndpointEnumeration f).trans
      (Equiv.subtypeEquivRight (fun b => by rw [hs]))
  have htoken : observableEndpointToken τ f (rootedRowRoleSupport p) hvalid=
      endpointSingletonTokenIndex p k W hK hshape hm
        (canonicalRoleEnumeration τ (rootedRowRoleSupport p)) d := by
    apply DFunLike.ext
    intro i
    apply (canonicalRoleEnumeration τ (rootedRowRoleSupport p)).injective
    apply Subtype.ext
    rw [observableEndpointToken_row,endpointSingletonTokenIndex_row]
    rfl
  have hside : observableEndpointSide f=
      fun i => endpointSingletonSide p k W hK hshape hm (d i) := by
    funext i
    change (match endpointRefundMetadata p k W hK hshape hm (d i).val with
      | some side => side | none => 0)=_
    rw [endpointRefundMetadata_selected]
  have hanchor : observableEndpointAnchor τ z f=
      endpointSingletonAnchorAddress p k W hK hshape hm d (canonicalRowAddress τ).toEmbedding := by
    apply DFunLike.ext
    intro i
    exact (endpointSingletonAnchorAddress_from_literal p k W hK hshape hm z hk hM d
      (canonicalRowAddress τ).toEmbedding i).symm
  intro P i
  change classPacketEndpoints P.2
    (markedEndpointPosition (observableEndpointToken τ f (rootedRowRoleSupport p) hvalid)
      (observableEndpointSide f) P.1 i)=observableEndpointAnchor τ z f i
  rw [htoken,hside,hanchor]
  exact actualRolePacket_endpointSingleton_constraints p k W hK hshape hm
    (canonicalRoleEnumeration τ (rootedRowRoleSupport p)) d
    (canonicalRowAddress τ).toEmbedding i

/-- Every original minimal configuration satisfies the common support
predicate; configurations with invalid finite metadata therefore have empty fibers. -/
theorem literalCompressionEndpointSupportValid {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k) :
    EndpointSupportValid τ (literalCompressionRefundMetadata τ k hK hshape C)
      (literalCompressionCode τ k hK hshape C).2.rows.support :=
  actualEndpointSupportValid C.2.1 k C.2.2.val hK hshape C.2.2.property.1

/-- The packet already stored by the actual minimal-core code inhabits
its endpoint-restricted alphabet indexed solely by z, f and X. -/
theorem literalCompressionPacket_endpoint_constraints {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : LiteralMinimalConfiguration τ k)
    (hvalid : EndpointSupportValid τ (literalCompressionRefundMetadata τ k hK hshape C)
      (literalCompressionCode τ k hK hshape C).2.rows.support) :
    let code := literalCompressionCode τ k hK hshape C
    let f := literalCompressionRefundMetadata τ k hK hshape C
    ∀ i,classPacketEndpoints code.2.rows.packet.2
      (markedEndpointPosition (observableEndpointToken τ f code.2.rows.support hvalid)
        (observableEndpointSide f) code.2.rows.packet.1 i)=
      observableEndpointAnchor τ C.1 f i :=
  actualRolePacket_observable_endpoint_constraints C.2.1 k C.2.2.val hK hshape
    C.2.2.property.1 C.1 C.2.2.property.2.1 (literalMinimalConfiguration_marks_realized C)
    (literalCompressionRefundMetadata τ k hK hshape C) rfl
    (rootedRowRoleSupport C.2.1) rfl hvalid

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
