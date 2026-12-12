import roadmap.critical_escape_fifth_inventory
import roadmap.critical_escape_four_deficits

/-! # Two explicit signed sums at deficit five

On each marked copy the suffix must fit. The fifteen-column contribution
has one quadruple column and effective count 41. The sixteen-column
contribution has only triple columns and effective count 41 or 42. The
two sums retain the original Wick coefficients. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

/-- The signed fifth contribution for one of the two possible column counts. -/
noncomputable def fifthColumnFourth (columns T : ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    let flip := alternatingFlip 2
    let M := nativePinMembership (p:=X.pattern) flip
    if (dimensionDeficit X.trees X.pattern).toNat = 5 ∧
      (everySuffixFits ε d flip X.trees ∧ EveryCopyLong T flip X.trees) ∧
      FifthColumnInventory M ∧ (tripleGroupClasses (nativeColGroups (p:=X.pattern) flip)).card = columns
    then collisionFourthTerm d m C X else 0

/-- Exact decomposition of the fifth signed estimate on the original words. -/
theorem head_dense_fifth_eq_column_sums (T : ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) :
    headDenseStratum 5 40 T ε d m n f =
      fifthColumnFourth 15 T ε d m n f + fifthColumnFourth 16 T ε d m n f := by
  unfold headDenseStratum fifthColumnFourth
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  let flip := alternatingFlip 2
  let M := nativePinMembership (p:=X.pattern) flip
  let D := (dimensionDeficit X.trees X.pattern).toNat
  let V := everySuffixFits ε d flip X.trees ∧ EveryCopyLong T flip X.trees
  let E := profileIncidencesWithHeads 3 M
  let c := (tripleGroupClasses (nativeColGroups (p:=X.pattern) flip)).card
  let v := collisionFourthTerm d m C X
  change (if D=5 ∧ V ∧ 40< E then v else 0) =
    (if D=5 ∧ V ∧ FifthColumnInventory M ∧ c=15 then v else 0) +
    (if D=5 ∧ V ∧ FifthColumnInventory M ∧ c=16 then v else 0)
  by_cases hz : D=5
  · by_cases hf : V
    · by_cases hv : v=0
      · simp [hv]
      have hclass := live_fifth_column_inventory C X hv (show dimensionDeficit X.trees X.pattern=5 by dsimp [D] at hz; omega)
      by_cases he : 40< E
      · have hI : FifthColumnInventory M := hclass he
        rcases hI.2 with h | h
        · have hc : c=15 := h.1
          simp [hz,hf,he,hI,hc]
        · have hc : c=16 := h.1
          simp [hz,hf,he,hI,hc]
      · have hI : ¬ FifthColumnInventory M := by
          rintro ⟨_,h | h⟩
          · have hE : E=41 := h.2.1
            omega
          · have hE : E=41 ∨ E=42 := h.2.2
            omega
        simp [hz,hf,he,hI]
    · simp [hf]
  · simp [hz]

/-- The fifteen-column sector fits the absolute estimate with just 41 effective
incidences. The uniform fifth-deficit bound would allow 42. -/
theorem fifth_fifteen_le_sparse {ε : ℝ} {d m n S : ℕ} (T : ℕ) (f : DerivationTree →₀ ℝ)
    (hcut : ∀ t ∈ f.support, t.cost ≤ S) (hn : n+2 < levels ε d) :
    |fifthColumnFourth 15 T ε d m n f| ≤
      sparseVolumeFourthWithHeads 3 5 41 d m (n+1) (suffixVolumeCap ε d S) f := by
  unfold fifthColumnFourth sparseVolumeFourthWithHeads
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro C _
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro X _
  dsimp only
  split_ifs with h h' h'
  · rfl
  · obtain ⟨hz,hm,hI,hc⟩ := h
    have hv := everySuffixFits_volume hcut hn (alternatingFlip 2) X.1 hm.1
    have he : profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) = 41 := by
      rcases hI.2 with h15 | h16
      · exact h15.2.1
      · omega
    exact (h' ⟨hv,hz,he.le⟩).elim
  · simp
  · simp

open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- On all schedules with degree exponent below `8/49`, the fourth roots
of the marked fifteen-column fifth contribution sum to zero in the limit. -/
theorem calibrated_fifth_fifteen_fourth_roots {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < 8/49) (T : ℕ → ℕ) :
    Tendsto (fun d : ℕ => ∑s ∈ Finset.Ico 2 (levels ε d),
      |fifthColumnFourth 15 (T d) ε d (m d) (s-2) (retainedWith ε c (witness hε hu).size d)|^(1/4:ℝ))
      atTop (𝓝 0) := by
  obtain ⟨p,hp,hp'⟩ := exists_between hκ
  have hb := calibrated_head_sparse_volume_fourth (z:=5) (k:=41) (by decide) (by decide) hε hu fam hp
    (by linarith : p<1) (by norm_num; linarith)
  apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg fun s _ =>
    Real.rpow_nonneg (abs_nonneg _) _) _ (escape_length_decay hε hu hp)
  filter_upwards [hb,calibrated_profile_inputs hε hu fam] with d hd ⟨_,_,_,_,hcut,_,_⟩
  apply Finset.sum_le_sum
  intro s hs
  obtain ⟨hs2,hsJ⟩ := Finset.mem_Ico.mp hs
  have hl := fifth_fifteen_le_sparse (m:=m d) (T d) _ hcut (by omega : s-2+2 < levels ε d)
  apply (Real.rpow_le_rpow (abs_nonneg _) (hl.trans (hd _)) (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq
  rw [←Real.rpow_mul (Nat.cast_nonneg d)]
  congr 1; ring

end EllipsoidFitting.Roadmap.ProfileEscape
