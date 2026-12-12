import roadmap.critical_escape_neighbor_geometry
import roadmap.critical_escape_anchor_cover

/-! # Pricing profiles with a prescribed label near the boundary of every tail -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments HorizontalPins VerticalTailVariance
open private groupConstant placementConstant placement_of_volume_powers from roadmap.critical_escape_sparse_volume
open private anchorKernel anchored_group_square nested_ite from roadmap.critical_escape_anchor_placement
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

private def neighborTest {r c d m : ℕ} (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d)
    (u : ProfileGroup) (F : FourierIndex d m) : Prop :=
  u.2 = false → HasBoundaryNeighborPin (M.rowPin rs u) (M.colPin cs u) F

private noncomputable def neighborKernel {r c d m : ℕ} (M : PinMembership r c)
    (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (K : ProfileGroup → FourierIndex d m → ℝ)
    (u : ProfileGroup) (F : FourierIndex d m) : ℝ := if neighborTest M rs cs u F then K u F else 0

/-- Sorted physical profile mass with actual volume, head and tail pricing, and
the boundary-neighbor requirement imposed on every tail. -/
noncomputable def sortedNeighborVolumeMass {z m d : ℕ} (k N : ℕ)
    (f : DerivationTree →₀ ℝ) (n : ℕ) (Q : SortedSharedProfile z m d) : ℝ :=
  let M := Q.2.2.1
  let rs := Q.2.2.2.1.1.placement
  let cs := Q.2.2.2.1.2.placement
  let T := Q.2.2.2.2.val
  if Valid M N z ∧ TriplePins M ∧ (∑u,anchoredPinPower Finset.univ u (rowCount M u+colCount M u)) ≤ k then
    profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T) (fun u => 1+4*rowCount M u+2*colCount M u)
      (neighborKernel M rs cs (maskedGroupKernel f n (groupVolumeMask N)))
  else 0


/-- Table-sum form of the sorted mass, with a joint test on its actual tables. -/
private theorem sorted_neighbor_volume_eq_tables {z m d : ℕ} (k N : ℕ)
    (f : DerivationTree →₀ ℝ) (n : ℕ) (Q : SortedSharedProfile z m d) :
    let M := Q.2.2.1
    sortedNeighborVolumeMass k N f n Q =
      ∑ F : ProfileGroup → FourierIndex d m,
        if ((∑u,anchoredPinPower Finset.univ u (rowCount M u+colCount M u)) ≤ k ∧ TriplePins M ∧
            ProfileFits N Q.toProfile F ∧ (∀u,neighborTest M Q.2.2.2.1.1.placement Q.2.2.2.1.2.placement u (F u)))
        then ∏u,maskedGroupKernel f n (groupVolumeMask N) u (F u) else 0 := by
  intro M
  unfold sortedNeighborVolumeMass
  by_cases h : Valid M N z ∧ TriplePins M ∧ (∑u,anchoredPinPower Finset.univ u (rowCount M u+colCount M u)) ≤ k
  · rw [ite_eq_left h,profileMass]
    apply Finset.sum_congr (univ_eq _ _)
    intro F _
    simp only [ProfileFits,SortedSharedProfile.toProfile,show Valid Q.2.2.1 N z from h.1,
      show TriplePins M from h.2.1,h.2.2,true_and,neighborKernel,Fintype.prod_ite_zero]
    simp only [nested_ite,M]
    split <;> rename_i hp <;> split <;> rename_i hq
    · rfl
    · exact (hq ⟨hp.1,hp.2⟩).elim
    · exact (hp ⟨hq.1,hq.2⟩).elim
    · rfl
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro F _
    refine ite_eq_right (fun ht => h ⟨ht.2.2.1.1,ht.2.1,ht.1⟩)

open private sectorVolume_iff shrink_profile_volume from roadmap.critical_escape_late_cost

/-- Effective count after charging the three head moments and one localized exceptional
label in each of the four complete tails. -/
noncomputable def tailNeighborExponent {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) : ℕ :=
  profileIncidencesWithHeads 3 (nativePinMembership (p:=p) flip) - 4

/-- Only profiles whose observed tail-anchor exponent fits the specified
budget are needed to cover the corresponding physical sectors. -/
theorem neighbor_sector_cover_of_budget {n d m S N z k : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀t ∈ f.support, t.cost ≤ S) (C : Fin 4 → Bool) :
    (∑l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if (everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧
        tailNeighborExponent l.2.val.pattern (alternatingFlip 2) ≤ k) ∧
        NativeSectorLive l then sectorWeight l else 0) ≤
      ∑Q : SortedSharedProfile z m d, sortedNeighborVolumeMass k N f n Q := by
  let flip := alternatingFlip 2
  let L := HorizontalLabeledSector (n:=n) f C flip d m
  let Good (l : L) := (everyGroupVolume N flip (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧
    tailNeighborExponent l.2.val.pattern flip ≤ k) ∧ NativeSectorLive l
  let B := SortedSharedProfile z m d
  let FitsQ (b : B) (F : ProfileGroup → FourierIndex d m) :=
    let M := b.2.2.1
    (∑u,anchoredPinPower Finset.univ u (rowCount M u+colCount M u)) ≤ k ∧ TriplePins M ∧
      ProfileFits N b.toProfile F ∧ ∀u,neighborTest M b.2.2.2.1.1.placement b.2.2.2.1.2.placement u (F u)
  let Cover (b : B) (l : L) := FitsQ b (recoveredSectorTables l) ∧ sectorAcceptsMask (groupVolumeMask N) l
  apply le_trans (le_of_eq ?_) ((sum_le_cover Good Cover sectorWeight sectorWeight_nonneg ?_).trans ?_)
  · apply Finset.sum_congr (univ_eq _ _)
    intro l _
    split_ifs <;> rfl
  · intro l hl
    let p := l.2.val.pattern
    let M := nativePinMembership (p:=p) flip
    obtain ⟨W,hw⟩ := hl.2.witness
    let X : SupportedOriginalWickInput f (4*(n+2)) := ⟨l.1,p,W⟩
    have hdef := collisionFourthTerm_deficit hd C X hw
    have hz : dimensionDeficit X.trees p = z := by
      have he := hl.1.2.1
      change (dimensionDeficit X.trees p).toNat=z at he
      change 2 ≤ dimensionDeficit X.trees p at hdef
      omega
    have he := hl.1.2.2
    change profileIncidencesWithHeads 3 M - 4 ≤ k at he
    obtain ⟨Q,hcnt,htr,hfit,hpin⟩ := sorted_cover_with_tail_boundary_neighbors l W z hz hs le_rfl
    have hvol := (sectorVolume_iff l).mp hl.1.1
    have hpow := anchor_power_sum Finset.univ M (fun i _ => native_group_has_pin l.2.property W (i,false))
    simp only [Finset.card_univ,Fintype.card_fin] at hpow
    refine ⟨Q,⟨?_,htr,shrink_profile_volume l Q hfit hvol,?_⟩,hvol⟩
    · simp only [fun u => (hcnt u).1,fun u => (hcnt u).2]
      change (∑u,anchoredPinPower Finset.univ u (rowCount M u + colCount M u)) ≤ _
      omega
    · rintro ⟨i,b⟩ hb
      cases hb
      exact hpin i
  · apply Finset.sum_le_sum
    intro Q _
    rw [sorted_neighbor_volume_eq_tables]
    have h := masked_sector_mass_by_tables (n:=n) f C flip (groupVolumeMask N) (FitsQ Q)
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
