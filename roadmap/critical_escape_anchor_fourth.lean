import roadmap.critical_escape_anchor_cover
import roadmap.critical_escape_paid_strata

/-! # Absolute physical fourth moments with exterior tail pins

A cover by sorted profiles carrying actual exterior columns bounds the
entire native Wick stratum at a fixed deficit. Paying for the head moments
and these tail pins leaves at most `6z+10` effective incidences. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance
open private word_deficit_le_native from roadmap.critical_escape_marked_cover
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

private theorem volume_stratum_le_sector_cover {d m n N z : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    {Y : ℝ} (hcover : ∀ C : Fin 4 → Bool,
      (∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
        if (everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z) ∧ NativeSectorLive l
        then sectorWeight l else 0) ≤ Y) :
    volumeStratumFourth z d m n N f ≤ 16*16^(12*z+36)*Y := by
  let P (w : Fin (4*(n+2)) → f.support) (t : ℕ) :=
    everyGroupVolume N (alternatingFlip 2) (fun a => (w a).val) ∧ t=z
  have hper (C : Fin 4 → Bool) : (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if everyGroupVolume N (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z
      then |collisionFourthTerm d m C X| else 0) ≤ 16^(12*z+36)*Y := by
    have h := word_deficit_le_native (d:=d) (m:=m) hd C P
    apply le_trans (le_of_eq ?_) (h.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (hcover C) (by positivity : 0 ≤ (16:ℝ)^(12*z+36)))))
    · apply Finset.sum_congr (univ_eq _ _)
      intro X _
      split_ifs <;> rfl
    · rw [Finset.mul_sum]
      apply Finset.sum_congr (univ_eq _ _)
      intro l _
      dsimp only [P]
      by_cases hkeep : (everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z) ∧ NativeSectorLive l
      · rw [ite_eq_left hkeep,ite_eq_left hkeep]
        change 16^(12*nativeSectorDeficit l+36)*sectorWeight l = _
        rw [hkeep.1.2]
      · simp only [ite_eq_right hkeep, mul_zero]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun C _ => hper C)).trans_eq
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin 4 → Bool)=16 by decide, nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat]
  ring

private theorem volume_fourth_divide_dimension {z d : ℕ} (hz : 2 ≤ z) (hd : 0 < d)
    {X B : ℝ} (h : (d:ℝ)^(z+3)*X ≤ (d:ℝ)^4*B) :
    X ≤ B/(d:ℝ)^(z-1) := by
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hd) _)).mpr
  apply le_of_mul_le_mul_left (a:=(d:ℝ)^4) _ (pow_pos (Nat.cast_pos.mpr hd) _)
  exact (show (d:ℝ)^4*(X*(d:ℝ)^(z-1))=(d:ℝ)^(z+3)*X by
    rw [show z+3=4+(z-1) by omega, pow_add]; ring).trans_le h

/-- Absolute bound for every localized native Wick term in the stratum.
The actual exterior pins of the tails and the cubic moments of the heads
leave at most `6*z+10` half-powers of the volume. -/
theorem volume_stratum_fourth_with_tail_anchors {d m n N S z : ℕ} {M₃ : ℝ}
    (hd : 0 < d) (hN : 1 ≤ N) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hz2 : 2 ≤ z) (hz6 : z ≤ 6) (hSN : S ≤ N) (hM₀ : 0 ≤ M₃)
    (hM : (∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) :
    volumeStratumFourth z d m n N f ≤
      anchorProfileConstant*(1+M₃)^4*(Real.sqrt (N:ℝ))^(6*z+10)/(d:ℝ)^(z-1) := by
  have hraw := volume_stratum_le_sector_cover hd f (fun C => anchor_sector_cover (z:=z) (n:=n) (N:=N) (m:=m) hd f hs C)
  have hprice := sorted_anchor_volume_sum (n:=n) (k:=6*z+10) hz6 hd hN hm hmN hdN hγ hcal f hf hs hSN hv hM₀ hM
  apply volume_fourth_divide_dimension hz2 hd
  exact ((mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ (d:ℝ)^(z+3))).trans hprice).trans_eq (by ring)

end EllipsoidFitting.Roadmap.ProfileEscape
