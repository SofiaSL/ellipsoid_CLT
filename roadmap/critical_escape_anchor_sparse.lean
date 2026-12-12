import roadmap.critical_escape_anchor_fourth
import roadmap.critical_escape_multi_anchor_cover

/-! # Absolute mass below a prescribed tail-anchor budget

Filtering the native overlap by its measured tail-anchor exponent preserves
the fixed-profile bound with that exponent in the realized-volume power. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics
open private volume_fourth_divide_dimension from roadmap.critical_escape_anchor_fourth

/-- Absolute physical Wick mass at one deficit, with both the observed
group volume and the incidence count after tail anchoring bounded above. -/
noncomputable def anchoredSparseVolumeFourth (z k d m n N : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if everyGroupVolume N (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z ∧
      multiTailAnchorExponent X.pattern (alternatingFlip 2) ≤ k then |collisionFourthTerm d m C X| else 0

/-- The portion of the localized stratum whose actual effective exponent is
at most `k` pays at most `k` half-powers of the volume. -/
theorem sparse_anchor_stratum_fourth {d m n N S z k : ℕ} {M₃ : ℝ}
    (hd : 0 < d) (hN : 1 ≤ N) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hz2 : 2 ≤ z) (hz6 : z ≤ 6) (hSN : S ≤ N) (hM₀ : 0 ≤ M₃)
    (hM : (∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) :
    anchoredSparseVolumeFourth z k d m n N f ≤
      multiProfileConstant*(1+M₃)^4*(Real.sqrt (N:ℝ))^k/(d:ℝ)^(z-1) := by
  let flip := alternatingFlip 2
  let P (w : Fin (4*(n+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun a => (w a).val))) :=
    everyGroupVolume N flip (fun a => (w a).val) ∧ (dimensionDeficit (fun a => (w a).val) p).toNat=z ∧
      multiTailAnchorExponent p flip ≤ k
  let Y := ∑A : Fin 4 → Fin 3, ∑Q : SortedSharedProfile z m d, sortedMultiVolumeMass A k N f n Q
  have hper (C : Fin 4 → Bool) :
      (∑ X : SupportedOriginalWickInput f (4*(n+2)), if P X.1 X.pattern then |collisionFourthTerm d m C X| else 0) ≤
        16^(12*z+36)*Y := by
    have h := collisionFourthTerm_pattern_sum_abs_le_native_sector (m:=m) hd C P
    apply le_trans (le_of_eq ?_) (h.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (multi_anchor_sector_cover_of_budget (n:=n) (z:=z) (k:=k) (N:=N) hd f hs C)
        (by positivity : 0 ≤ (16:ℝ)^(12*z+36)))))
    · apply Finset.sum_congr (univ_eq _ _)
      intro X _
      split_ifs <;> rfl
    · rw [Finset.mul_sum]
      apply Finset.sum_congr (univ_eq _ _)
      intro l _
      split_ifs with h h' h'
      · change 16^(12*nativeSectorDeficit l+36)*sectorWeight l = _
        rw [show nativeSectorDeficit l=z from h.1.2.1]
      · exact (h' h).elim
      · exact (h h').elim
      · rw [mul_zero]
  have hall := Finset.sum_le_sum (s:=Finset.univ) fun C _ => hper C
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card (Fin 4 → Bool)=16 by decide,nsmul_eq_mul] at hall
  norm_num only [Nat.cast_ofNat] at hall
  have hraw : anchoredSparseVolumeFourth z k d m n N f ≤ 16*16^(12*z+36)*Y :=
    hall.trans_eq (by ring)
  have hprice := sorted_multi_volume_sum (n:=n) (k:=k) hz6 hd hN hm hmN hdN hγ hcal f hf hs hSN hv hM₀ hM
  apply volume_fourth_divide_dimension hz2 hd
  exact ((mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ (d:ℝ)^(z+3))).trans hprice).trans_eq (by ring)

end EllipsoidFitting.Roadmap.ProfileEscape
