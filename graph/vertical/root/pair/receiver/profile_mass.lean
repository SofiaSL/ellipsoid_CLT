import graph.vertical.root.pair.rooted.receiver
import graph.rooted.ladder

/-! # Full genuine receiver alphabets summed over every bounded length profile

Each actual entering original mate anchors its true receiver ladder. Its
complete alphabet has the proved gamma^N mass. Independent length sums
therefore cost a fixed scalar moment per run, with no auxiliary cap or
receiver-length factor. This does not assume a global source-word encoding.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite RootedStemPayload

 theorem rootedReceiverLadderPayloadMass_nonneg {B : Type*} [Fintype B]
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (N : ℕ) (hN : 2≤ N)
    (entry : GlobalSlots (productDegree (stemFamily σ r) k l)) {ρ : ℝ} (hρ : 0≤ρ) :
    0≤ rootedReceiverLadderPayloadMass σ r k l N hN entry ρ:=by
  unfold rootedReceiverLadderPayloadMass
  positivity

 theorem rootedReceiverLadderPayloadMass_add_two_le {B : Type*} [Fintype B]
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (N : ℕ)
    (entry : GlobalSlots (productDegree (stemFamily σ r) k l)) {ρ : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ≤1) :
    rootedReceiverLadderPayloadMass σ r k l (N+2) (by omega) entry ρ≤ρ^N:=by
  apply (rootedReceiverLadderPayloadMass_le σ r k l (N+2) (by omega) entry hρ).trans
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hρ hρ1) (pow_nonneg hρ N)).trans_eq (mul_one _)

 theorem rootedReceiverLengthProfile_weighted_mass_le {B I : Type*} [Fintype B] [Fintype I]
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (N a : I→ℕ)
    (entry : I→ GlobalSlots (productDegree (stemFamily σ r) k l)) {ρ : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑p : ∀i,Fin (N i),∏i,
      (((p i).val+1 : ℝ)^(a i)*
        rootedReceiverLadderPayloadMass σ r k l ((p i).val+2) (by omega) (entry i) ρ))≤
      ∏i,((a i).factorial : ℝ)*4^(a i+1):=by
  apply (show (∑p : ∀i,Fin (N i),∏i,
      (((p i).val+1 : ℝ)^(a i)*
        rootedReceiverLadderPayloadMass σ r k l ((p i).val+2) (by omega) (entry i) ρ))≤
      ∑p : ∀i,Fin (N i),∏i,((p i).val+1 : ℝ)^(a i)*ρ^(p i).val from ?_).trans
    (geometric_length_profile_sum_le N a hρ hρ1)
  apply Finset.sum_le_sum
  intro p _
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (pow_nonneg (by positivity) _)
      (rootedReceiverLadderPayloadMass_nonneg σ r k l _ _ (entry i) hρ)
  · intro i _
    exact mul_le_mul_of_nonneg_left
      (rootedReceiverLadderPayloadMass_add_two_le σ r k l (p i).val (entry i) hρ (by linarith))
        (pow_nonneg (by positivity) _)

 theorem rootedReceiverLengthProfile_mass_le {B I : Type*} [Fintype B] [Fintype I]
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ) (N : I→ℕ)
    (entry : I→ GlobalSlots (productDegree (stemFamily σ r) k l)) {ρ : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑p : ∀i,Fin (N i),∏i,
      rootedReceiverLadderPayloadMass σ r k l ((p i).val+2) (by omega) (entry i) ρ)≤
      4^(Fintype.card I):=by
  have h:=rootedReceiverLengthProfile_weighted_mass_le σ r k l N (fun _=>0) entry hρ hρ1
  simpa only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,zero_add,Finset.prod_const,
    Finset.card_univ,pow_one] using h

end EllipsoidFitting.Graph.VerticalRootPairGramWick
