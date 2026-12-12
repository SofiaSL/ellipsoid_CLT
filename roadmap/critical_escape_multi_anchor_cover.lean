import roadmap.critical_escape_anchor_cover
import roadmap.critical_escape_multi_anchor_placement

/-! # Covering native quartics with both tail endpoints priced

The sorted table of a live tail has a distinct unit-degree pin for every exceptional
endpoint. Choosing a quota of zero, one, or two for each of the four tails retains
all of these savings in the absolute Wick sum. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins HorizontalChainMoments

open private univ_eq from graph.polynomial.horizontal.profile_asymptotics
open private sectorVolume_iff shrink_profile_volume from roadmap.critical_escape_late_cost

private theorem multi_power_sum {r c : ℕ} (A : Fin 4 → Fin 3) (M : PinMembership r c)
    (hp : ∀ i, (A i).val ≤ colCount M (i,false)) :
    (∑u,multiPinPower A u (rowCount M u+colCount M u)) + (∑i,(A i).val) = profileIncidencesWithHeads 3 M := by
  have hsum : (∑u,endpointQuota A u) = ∑i,(A i).val := by
    rw [Fintype.sum_prod_type]
    simp [endpointQuota,add_comm]
  rw [←hsum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i,b⟩ _
  apply Nat.sub_add_cancel
  cases b
  · change (A i).val ≤ rowCount M (i,false) + colCount M (i,false)
    exact (hp i).trans (Nat.le_add_left ..)
  · exact Nat.zero_le _

/-- Only profiles whose observed tail-anchor exponent fits the specified
budget are needed to cover the corresponding physical sectors. -/
theorem multi_anchor_sector_cover_of_budget {n d m S N z k : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀t ∈ f.support, t.cost ≤ S) (C : Fin 4 → Bool) :
    (∑l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if (everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧
        multiTailAnchorExponent l.2.val.pattern (alternatingFlip 2) ≤ k) ∧
        NativeSectorLive l then sectorWeight l else 0) ≤
      ∑A : (Fin 4 → Fin 3), ∑Q : SortedSharedProfile z m d, sortedMultiVolumeMass A k N f n Q := by
  let flip := alternatingFlip 2
  let L := HorizontalLabeledSector (n:=n) f C flip d m
  let Good (l : L) := (everyGroupVolume N flip (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧
    multiTailAnchorExponent l.2.val.pattern flip ≤ k) ∧ NativeSectorLive l
  let B := (Fin 4 → Fin 3) × SortedSharedProfile z m d
  let FitsQ (b : B) (F : ProfileGroup → FourierIndex d m) :=
    let M := b.2.2.2.1
    (∑u,multiPinPower b.1 u (rowCount M u+colCount M u)) ≤ k ∧ TriplePins M ∧
      ProfileFits N b.2.toProfile F ∧ multiProfileFits b.1 M b.2.2.2.2.1.2.placement F
  let Cover (b : B) (l : L) := FitsQ b (recoveredSectorTables l) ∧ sectorAcceptsMask (groupVolumeMask N) l
  apply le_trans (le_of_eq ?_) ((sum_le_cover Good Cover sectorWeight sectorWeight_nonneg ?_).trans ?_)
  · apply Finset.sum_congr (univ_eq _ _)
    intro l _
    split_ifs <;> rfl
  · intro l hl
    let p := l.2.val.pattern
    let M := nativePinMembership (p:=p) flip
    let A (i : Fin 4) : Fin 3 := ⟨tailEndpointCount p flip i, by unfold tailEndpointCount; split_ifs <;> decide⟩
    obtain ⟨W,hw⟩ := hl.2.witness
    let X : SupportedOriginalWickInput f (4*(n+2)) := ⟨l.1,p,W⟩
    have hdef := collisionFourthTerm_deficit hd C X hw
    have hz : dimensionDeficit X.trees p = z := by
      have he := hl.1.2.1
      change (dimensionDeficit X.trees p).toNat=z at he
      change 2 ≤ dimensionDeficit X.trees p at hdef
      omega
    have he := hl.1.2.2
    change profileIncidencesWithHeads 3 M - ∑i,(A i).val ≤ k at he
    obtain ⟨Q,hcnt,htr,hfit,hpin⟩ := sorted_cover_with_tail_endpoint_count l W z hz hs le_rfl
    have hvol := (sectorVolume_iff l).mp hl.1.1
    have hcnt' (i : Fin 4) : (A i).val ≤ colCount M (i,false) := by
      rw [←(hcnt (i,false)).2]
      exact (hpin i).trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
        (by simp only [Finset.card_univ,Fintype.card_fin]))
    have hpow := multi_power_sum A M hcnt'
    refine ⟨(A,Q),⟨?_,htr,shrink_profile_volume l Q hfit hvol,?_⟩,hvol⟩
    · change (∑u,multiPinPower A u (rowCount Q.2.2.1 u + colCount Q.2.2.1 u)) ≤ _
      simp only [fun u => (hcnt u).1,fun u => (hcnt u).2]
      change (∑u,multiPinPower A u (rowCount M u + colCount M u)) ≤ _
      omega
    · rintro ⟨i,b⟩
      cases b
      · apply (hpin i).trans_eq
        congr 1
        ext k
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,isExteriorColumn]
      · exact Nat.zero_le _
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro A _
    apply Finset.sum_le_sum
    intro Q _
    rw [sorted_multi_volume_eq_tables]
    have h := masked_sector_mass_by_tables (n:=n) f C flip (groupVolumeMask N) (FitsQ (A,Q))
    apply le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · apply Finset.sum_congr (univ_eq _ _)
      intro l _
      dsimp only [Cover]
      split_ifs <;> rfl
    · apply Finset.sum_congr (univ_eq _ _)
      intro F _
      dsimp only [FitsQ]
      split_ifs <;> rfl

end EllipsoidFitting.Roadmap.ProfileEscape
