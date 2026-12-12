import roadmap.critical_escape_anchor_fourth
import roadmap.critical_escape_neighbor_placement
import roadmap.critical_escape_anchor_sparse

/-! # Absolute quartics with all four tail boundary neighborhoods priced -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics
open private volume_fourth_divide_dimension from roadmap.critical_escape_anchor_fourth

/-- Absolute physical Wick mass at one deficit, with both the observed
group volume and the incidence count after the four boundary-neighbor discounts bounded above. -/
noncomputable def neighborSparseVolumeFourth (z k d m n N : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if everyGroupVolume N (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z ∧
      tailNeighborExponent X.pattern (alternatingFlip 2) ≤ k then |collisionFourthTerm d m C X| else 0

/-- The portion of the localized stratum whose actual effective exponent is
at most `k` pays at most `k` half-powers of the volume. -/
theorem sparse_neighbor_stratum_fourth {d m n N S z k : ℕ} {M₃ : ℝ}
    (hd : 0 < d) (hN : 1 ≤ N) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hz2 : 2 ≤ z) (hz6 : z ≤ 6) (hSN : S ≤ N) (hM₀ : 0 ≤ M₃)
    (hM : (∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) :
    neighborSparseVolumeFourth z k d m n N f ≤
      multiProfileConstant*(1+M₃)^4*(Real.sqrt (N:ℝ))^k/(d:ℝ)^(z-1) := by
  let flip := alternatingFlip 2
  let P (w : Fin (4*(n+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun a => (w a).val))) :=
    everyGroupVolume N flip (fun a => (w a).val) ∧ (dimensionDeficit (fun a => (w a).val) p).toNat=z ∧
      tailNeighborExponent p flip ≤ k
  let Y := ∑Q : SortedSharedProfile z m d, sortedNeighborVolumeMass k N f n Q
  have hper (C : Fin 4 → Bool) :
      (∑ X : SupportedOriginalWickInput f (4*(n+2)), if P X.1 X.pattern then |collisionFourthTerm d m C X| else 0) ≤
        16^(12*z+36)*Y := by
    have h := collisionFourthTerm_pattern_sum_abs_le_native_sector (m:=m) hd C P
    apply le_trans (le_of_eq ?_) (h.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (neighbor_sector_cover_of_budget (n:=n) (z:=z) (k:=k) (N:=N) hd f hs C)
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
  have hraw : neighborSparseVolumeFourth z k d m n N f ≤ 16*16^(12*z+36)*Y :=
    hall.trans_eq (by ring)
  have hprice := sorted_neighbor_volume_sum (n:=n) (k:=k) hz6 hd hN hm hmN hdN hγ hcal f hf hs hSN hv hM₀ hM
  apply volume_fourth_divide_dimension hz2 hd
  exact ((mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ (d:ℝ)^(z+3))).trans hprice).trans_eq (by ring)

/-- The stronger of the available physical budgets. The first counts the exceptional
endpoints of each tail and the second saves a compulsory label near each inner boundary. -/
noncomputable def bestTailExponent {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) : ℕ :=
  min (multiTailAnchorExponent p (alternatingFlip 2)) (tailNeighborExponent p (alternatingFlip 2))

/-- Absolute physical mass satisfying either tail budget. -/
noncomputable def bestSparseVolumeFourth (z k d m n N : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if everyGroupVolume N (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z ∧
      bestTailExponent X.pattern ≤ k then |collisionFourthTerm d m C X| else 0

private theorem union_weight (V E N : Prop) [Decidable V] [Decidable E] [Decidable N] (x : ℝ) :
    (if V ∧ (E ∨ N) then |x| else 0) ≤
      (if V ∧ E then |x| else 0) + (if V ∧ N then |x| else 0) := by
  by_cases hv : V <;> by_cases he : E <;> by_cases hn : N <;> simp [hv,he,hn]

theorem bestSparseVolumeFourth_le (z k d m n N : ℕ) (f : DerivationTree →₀ ℝ) :
    bestSparseVolumeFourth z k d m n N f ≤ anchoredSparseVolumeFourth z k d m n N f +
      neighborSparseVolumeFourth z k d m n N f := by
  unfold bestSparseVolumeFourth anchoredSparseVolumeFourth neighborSparseVolumeFourth bestTailExponent
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  simp only [min_le_iff,←and_assoc]
  apply union_weight

/-- All surviving deficit-two sectors have best budget at most twenty. -/
theorem live_bestTailExponent_le {d m n z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = z) : bestTailExponent X.pattern ≤ 6*z+8 := by
  apply (min_le_right ..).trans
  unfold tailNeighborExponent
  have h := live_paired_effective_incidences_le C X hlive hz
  omega

end EllipsoidFitting.Roadmap.ProfileEscape
