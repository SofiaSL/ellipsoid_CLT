import graph.vertical.initial.recovered_row_alphabet
import graph.vertical.initial.endpoint.refund_count
import graph.pointed_label_gluing

/-! # Refunded packet-decoded row alphabets with one bounded target tape

The normal row domain is recovered from the packet, including for arbitrary
packets. Restricting distinct literal endpoint anchors refunds one address
power per anchor before the dependent normal-row cells are counted. There
is no independent normal-row selector or anchor family in this alphabet.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton RootedRolePacket
open OriginalEstimatesProof.JointRowPartition

section
variable {K t : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b, ProperHorizontalShape (τ b))
    (X : Finset (RowOccurrence τ))
    (token : Fin t ↪ Fin X.card) (side : Fin t → Fin 2)
    (anchor : Fin t ↪ Fin (Fintype.card (RowOccurrence τ)))

abbrev EndpointRecoveredRowAlphabet :=
  Σ P : EndpointRestrictedActualPacket token side anchor,
    packetDecodedNormalRows τ hshape X P.val → ExplorationRowCell

noncomputable instance endpointRecoveredRowAlphabetFintype :
    Fintype (EndpointRecoveredRowAlphabet τ hshape X token side anchor) :=
  Fintype.ofFinite _

/-- Endpoint refunds survive counting the packet-dependent normal-row
cells, without paying for a separate selector of the normal domain. -/
theorem endpointRecoveredRowAlphabet_card_le :
    Nat.card (EndpointRecoveredRowAlphabet τ hshape X token side anchor) ≤
      10590^X.card * (Fintype.card (RowOccurrence τ))^(2*X.card-t) *
        17010^(Fintype.card (RowOccurrence τ)-X.card) := by
  let : Fintype (EndpointRestrictedActualPacket token side anchor) := Fintype.ofFinite _
  have hf (P : EndpointRestrictedActualPacket token side anchor) :
      Nat.card (packetDecodedNormalRows τ hshape X P.val → ExplorationRowCell) ≤
        17010^(Fintype.card (RowOccurrence τ)-X.card) := by
    rw [Nat.card_fun, explorationRowCell_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide : 0<17010)
      (packetDecodedNormalRows_card_le τ hshape X P.val)
  calc
    _ = ∑ P : EndpointRestrictedActualPacket token side anchor,
        Nat.card (packetDecodedNormalRows τ hshape X P.val → ExplorationRowCell) :=
      Nat.card_sigma
    _ ≤ ∑ _P : EndpointRestrictedActualPacket token side anchor,
        17010^(Fintype.card (RowOccurrence τ)-X.card) :=
      Finset.sum_le_sum (fun P _ => hf P)
    _ = Nat.card (EndpointRestrictedActualPacket token side anchor) *
        17010^(Fintype.card (RowOccurrence τ)-X.card) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card, Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _
      (endpointRestrictedActualPacket_card_le token side anchor (Finset.card_le_univ X))

/-- One fixed padded tape shares the same ambient address bound as the
packet endpoints. Padding costs only a factor two per tape cell. -/
theorem endpointRecoveredRowAlphabet_tape_card_le {A : Type*} [Finite A]
    (L U : ℕ) (hU : 1 ≤ U)
    (hA : Nat.card A ≤ U) (hH : Fintype.card (RowOccurrence τ) ≤ U) :
    Nat.card (EndpointRecoveredRowAlphabet τ hshape X token side anchor ×
      BoundedTargetTape.Tape A L) ≤
      (10590^X.card * 17010^(Fintype.card (RowOccurrence τ)-X.card)) *
        2^L * U^(2*X.card-t+L) := by
  have hrow : Nat.card (EndpointRecoveredRowAlphabet τ hshape X token side anchor) ≤
      10590^X.card * U^(2*X.card-t) *
        17010^(Fintype.card (RowOccurrence τ)-X.card) :=
    (endpointRecoveredRowAlphabet_card_le τ hshape X token side anchor).trans
      (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH (2*X.card-t))))
  rw [Nat.card_prod]
  calc
    _ ≤ (10590^X.card * U^(2*X.card-t) *
        17010^(Fintype.card (RowOccurrence τ)-X.card)) * (2^L * U^L) :=
      Nat.mul_le_mul hrow (BoundedTargetTape.tape_card_le_two_pow_mul L U hU hA)
    _ = _ := by rw [pow_add]; ac_rfl

/-- Any subsequently proved shared address budget can be applied directly,
without introducing a stratum for the actual tape length. -/
theorem endpointRecoveredRowAlphabet_tape_card_le_of_degree {A : Type*} [Finite A]
    (L U D : ℕ) (hU : 1 ≤ U)
    (hA : Nat.card A ≤ U) (hH : Fintype.card (RowOccurrence τ) ≤ U)
    (hdegree : 2*X.card-t+L ≤ D) :
    Nat.card (EndpointRecoveredRowAlphabet τ hshape X token side anchor ×
      BoundedTargetTape.Tape A L) ≤
      (10590^X.card * 17010^(Fintype.card (RowOccurrence τ)-X.card)) *
        2^L * U^D :=
  (endpointRecoveredRowAlphabet_tape_card_le τ hshape X token side anchor L U hU hA hH).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0< U) hdegree))

end
end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
