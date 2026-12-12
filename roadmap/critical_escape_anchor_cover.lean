import roadmap.critical_escape_outer_join
import roadmap.critical_escape_anchor_placement

/-! # Covering the native fourth trace by its pinned tail endpoints

For each physical diagram, choose precisely the tails with an exceptional inner or
outer endpoint. The sorted profile keeps these columns and
their degree-one Fourier condition. Summing over the sixteen possible sets
of tails covers every surviving term at the improved incidence budget. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins HorizontalChainMoments

open private univ_eq from graph.polynomial.horizontal.profile_asymptotics
open private sectorVolume_iff shrink_profile_volume from roadmap.critical_escape_late_cost

/-- The exponent left after the cubic head moments and one saving per
tail with an exceptional physical column at either endpoint. -/
noncomputable def tailAnchorExponent {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) : ℕ :=
  profileIncidencesWithHeads 3 (nativePinMembership (p:=p) flip) -
    (Finset.univ.filter (TailEndpointPinned p flip)).card

theorem live_tailAnchorExponent_le {d m n z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = z) :
    tailAnchorExponent X.pattern (alternatingFlip 2) ≤ 6*z+10 := by
  have h := live_incidence_bound_with_tail_anchors C X hlive hz
  have hle := Finset.card_le_card (show Finset.univ.filter (TailJoinPinned X.pattern (alternatingFlip 2)) ⊆
    Finset.univ.filter (TailEndpointPinned X.pattern (alternatingFlip 2)) from
      fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (Finset.mem_filter.mp hi).2⟩)
  unfold tailAnchorExponent
  omega

/-- If both tail–tail joins are exceptional, all four tails save a placement.
At deficit two the resulting incidence ceiling is twenty. -/
theorem live_tailAnchorExponent_le_of_outer_joins {d m n z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = z)
    (h₀ : 3 ≤ (nativeColGroups (alternatingFlip 2) (tailOuterJoin X.pattern (alternatingFlip 2) 0)).card)
    (h₂ : 3 ≤ (nativeColGroups (alternatingFlip 2) (tailOuterJoin X.pattern (alternatingFlip 2) 2)).card) :
    tailAnchorExponent X.pattern (alternatingFlip 2) ≤ 6*z+8 := by
  have h01 := shared_outer_join_pins (flip:=alternatingFlip 2) X.pattern 0 (by decide) (by decide) h₀
  have h23 := shared_outer_join_pins (flip:=alternatingFlip 2) X.pattern 2 (by decide) (by decide) h₂
  have hall (i : Fin 4) : TailEndpointPinned X.pattern (alternatingFlip 2) i := by
    fin_cases i
    · exact h01.1
    · exact h01.2
    · exact h23.1
    · exact h23.2
  have hmax := live_paired_effective_incidences_le C X hlive hz
  simp only [tailAnchorExponent,Finset.filter_true_of_mem (fun i _ => hall i),Finset.card_univ,Fintype.card_fin]
  omega

/-- The power after paying for every exceptional tail endpoint. The two
endpoints of a given tail have distinct physical columns on a live diagram. -/
noncomputable def multiTailAnchorExponent {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) : ℕ :=
  profileIncidencesWithHeads 3 (nativePinMembership (p:=p) flip) - ∑ i, tailEndpointCount p flip i

/-- The second saving is exact for each tail with two exceptional endpoints. -/
theorem multiTailAnchorExponent_eq {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin 4 → Bool) :
    multiTailAnchorExponent p flip = tailAnchorExponent p flip -
      (Finset.univ.filter (fun i => TailJoinPinned p flip i ∧
        3 ≤ (nativeColGroups flip (tailOuterJoin p flip i)).card)).card := by
  have h (i : Fin 4) : tailEndpointCount p flip i =
      (if TailEndpointPinned p flip i then 1 else 0) +
      (if TailJoinPinned p flip i ∧ 3 ≤ (nativeColGroups flip (tailOuterJoin p flip i)).card then 1 else 0) := by
    by_cases hi : TailJoinPinned p flip i <;> by_cases ho : 3 ≤ (nativeColGroups flip (tailOuterJoin p flip i)).card <;>
      simp [tailEndpointCount,TailEndpointPinned,hi,ho]
  simp only [multiTailAnchorExponent,tailAnchorExponent,h,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,Nat.sub_sub]

theorem live_multiTailAnchorExponent_le {d m n z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = z) :
    multiTailAnchorExponent X.pattern (alternatingFlip 2) ≤ 6*z+10 := by
  rw [multiTailAnchorExponent_eq]
  exact (Nat.sub_le ..).trans (live_tailAnchorExponent_le C X hlive hz)

/-- Only profiles whose observed tail-anchor exponent fits the specified
budget are needed to cover the corresponding physical sectors. -/
theorem anchor_sector_cover_of_budget {n d m S N z k : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀t ∈ f.support, t.cost ≤ S) (C : Fin 4 → Bool) :
    (∑l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if (everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧
        tailAnchorExponent l.2.val.pattern (alternatingFlip 2) ≤ k) ∧
        NativeSectorLive l then sectorWeight l else 0) ≤
      ∑A : Finset (Fin 4), ∑Q : SortedSharedProfile z m d, sortedAnchorVolumeMass A k N f n Q := by
  let flip := alternatingFlip 2
  let L := HorizontalLabeledSector (n:=n) f C flip d m
  let Good (l : L) := (everyGroupVolume N flip (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧
    tailAnchorExponent l.2.val.pattern flip ≤ k) ∧ NativeSectorLive l
  let B := Finset (Fin 4) × SortedSharedProfile z m d
  let FitsQ (b : B) (F : ProfileGroup → FourierIndex d m) :=
    let M := b.2.2.2.1
    (∑u,anchoredPinPower b.1 u (rowCount M u+colCount M u)) ≤ k ∧ TriplePins M ∧
      ProfileFits N b.2.toProfile F ∧ anchorProfileFits b.1 M b.2.2.2.2.1.2.placement F
  let Cover (b : B) (l : L) := FitsQ b (recoveredSectorTables l) ∧ sectorAcceptsMask (groupVolumeMask N) l
  apply le_trans (le_of_eq ?_) ((sum_le_cover Good Cover sectorWeight sectorWeight_nonneg ?_).trans ?_)
  · apply Finset.sum_congr (univ_eq _ _)
    intro l _
    split_ifs <;> rfl
  · intro l hl
    let p := l.2.val.pattern
    let M := nativePinMembership (p:=p) flip
    let A := Finset.univ.filter (TailEndpointPinned p flip)
    obtain ⟨W,hw⟩ := hl.2.witness
    let X : SupportedOriginalWickInput f (4*(n+2)) := ⟨l.1,p,W⟩
    have hdef := collisionFourthTerm_deficit hd C X hw
    have hz : dimensionDeficit X.trees p = z := by
      have he := hl.1.2.1
      change (dimensionDeficit X.trees p).toNat=z at he
      change 2 ≤ dimensionDeficit X.trees p at hdef
      omega
    have he := hl.1.2.2
    change profileIncidencesWithHeads 3 M - A.card ≤ k at he
    obtain ⟨Q,hcnt,htr,hfit,hpin⟩ := sorted_cover_with_tail_endpoints l W z hz hs le_rfl
    have hvol := (sectorVolume_iff l).mp hl.1.1
    have hpow := anchor_power_sum A M (fun i _ => native_group_has_pin l.2.property W (i,false))
    refine ⟨(A,Q),⟨?_,htr,shrink_profile_volume l Q hfit hvol,?_⟩,hvol⟩
    · change (∑u,anchoredPinPower A u (rowCount Q.2.2.1 u + colCount Q.2.2.1 u)) ≤ _
      simp only [fun u => (hcnt u).1,fun u => (hcnt u).2]
      change (∑u,anchoredPinPower A u (rowCount M u + colCount M u)) ≤ _
      omega
    · rintro ⟨i,b⟩ ⟨hb,hi⟩
      change b=false at hb
      subst b
      exact hpin i (Finset.mem_filter.mp hi).2
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro A _
    apply Finset.sum_le_sum
    intro Q _
    rw [sorted_anchor_volume_eq_tables]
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

/-- At the geometric incidence ceiling the cover includes every surviving
sector of the given localized deficit. -/
theorem anchor_sector_cover {n d m S N z : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀t ∈ f.support, t.cost ≤ S) (C : Fin 4 → Bool) :
    (∑l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if (everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z) ∧
        NativeSectorLive l then sectorWeight l else 0) ≤
      ∑A : Finset (Fin 4), ∑Q : SortedSharedProfile z m d, sortedAnchorVolumeMass A (6*z+10) N f n Q := by
  apply le_trans (le_of_eq ?_) (anchor_sector_cover_of_budget (k:=6*z+10) hd f hs C)
  apply Finset.sum_congr (univ_eq _ _)
  intro l _
  by_cases H : (everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z) ∧ NativeSectorLive l
  · obtain ⟨W,hw⟩ := H.2.witness
    let X : SupportedOriginalWickInput f (4*(n+2)) := ⟨l.1,l.2.val.pattern,W⟩
    have hd' := collisionFourthTerm_deficit hd C X hw
    have hz := H.1.2
    change (dimensionDeficit X.trees X.pattern).toNat=z at hz
    have hE := live_tailAnchorExponent_le C X hw (z:=z) (by omega)
    exact (ite_eq_left H).trans (ite_eq_left ⟨⟨H.1.1,H.1.2,hE⟩,H.2⟩).symm
  · exact (ite_eq_right H).trans (ite_eq_right (fun h => H ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩)).symm

end EllipsoidFitting.Roadmap.ProfileEscape
