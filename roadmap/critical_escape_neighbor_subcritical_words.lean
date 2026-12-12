import roadmap.critical_escape_neighbor_scale
import roadmap.critical_escape_quarter_pattern_sum

/-! # The absolute signed-word estimate below the one-fourteenth degree threshold

Each pattern contributes its exact physical labeling factor and Wick multiplicity.
A test on the tree word and its pattern may select any part of the realized-volume
deficit-two sector. The same bound holds uniformly for every such choice. -/

open Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- The explicit signed tree-word sum over a specified collection of minimum-deficit
overlap patterns. The physical labeling and pairing factors are both nonnegative. -/
noncomputable def selectedMinimumWordSum {n : ℕ} (d m : ℕ) (f : DerivationTree →₀ ℝ)
    (P : ∀ w : Fin (4*(n+2)) → f.support, TraceOverlapPattern (Shapes (fun i => (w i).val)) → Prop) : ℝ :=
  ∑ w : Fin (4*(n+2)) → f.support, (∏i, f (w i).val) *
    ∑ p : TraceOverlapPattern (Shapes (fun i => (w i).val)),
      if P w p ∧ recoveredPatternSector (fun i => (w i).val) (fun _ => false) (alternatingFlip 2) p ∧
        HasPairedDegrees p then actualWickLabelFactor (fun i => (w i).val) d m p * (2:ℝ)^doubleDegreeCells p
      else 0

theorem selectedMinimumWordSum_abs_le {d m n N : ℕ} (hd : 0< d) (f : DerivationTree →₀ ℝ)
    (P : ∀ w : Fin (4*(n+2)) → f.support, TraceOverlapPattern (Shapes (fun i => (w i).val)) → Prop)
    (hP : ∀ w p, P w p → everyGroupVolume N (alternatingFlip 2) (fun i => (w i).val) ∧
        (dimensionDeficit (fun i => (w i).val) p).toNat=2) :
    |selectedMinimumWordSum d m f P| ≤ volumeStratumFourth 2 d m n N f := by
  have h := uncentered_minimum_fourth_eq_pattern_sum (m:=m) hd f P (fun w p h => (hP w p h).2)
  have he : selectedMinimumWordSum d m f P = ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if P X.1 X.pattern then collisionFourthTerm d m (fun _ => false) X else 0 := by
    rw [h]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp only [mul_assoc,mul_zero]
  rw [he,volumeStratumFourth]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (Finset.single_le_sum (f:=fun C : Fin 4 → Bool =>
    ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if everyGroupVolume N (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=2
    then |collisionFourthTerm d m C X| else 0)
    (fun _ _ => Finset.sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl) (Finset.mem_univ (fun _ => false)))
  apply Finset.sum_le_sum
  intro X _
  by_cases hp : P X.1 X.pattern
  · rw [ite_eq_left hp,ite_eq_left (hP _ _ hp)]
  · rw [ite_eq_right hp,abs_zero]
    exact ite_nonneg (abs_nonneg _) le_rfl

/-- At every degree exponent strictly below one fourteenth the entire signed
minimum-deficit sum satisfies a summable fourth-root bound uniformly in the
location and in the selection of its tree words and overlap patterns. -/
theorem calibrated_subcritical_signed_minimum_words {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hκ : exponent ε < 1/14) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    let f := retainedWith ε c S
    let N (d : ℕ) := suffixVolumeCap ε d (S d)
    Tendsto (fun d : ℕ => ∑ _s∈Finset.Ico 2 (levels ε d), (d:ℝ)^(-(1/14:ℝ))) atTop (𝓝 0) ∧
    ∀ᶠ d : ℕ in atTop, ∀ n, ∀ P : ∀ w : Fin (4*(n+2)) → (f d).support,
      TraceOverlapPattern (Shapes (fun i => (w i).val)) → Prop,
      (∀ w p, P w p → everyGroupVolume (N d) (alternatingFlip 2) (fun i => (w i).val) ∧
        (dimensionDeficit (fun i => (w i).val) p).toNat=2) →
      |selectedMinimumWordSum d (m d) (f d) P| ≤ ((d:ℝ)^(-(1/14:ℝ)))^4 := by
  intro S f N
  refine ⟨escape_length_decay hε hu hκ,?_⟩
  have H := calibrated_volume_stratum_fourth_with_boundary_neighbors (by decide : 2≤2) (by decide)
    hε hu fam hκ (by norm_num)
  filter_upwards [H,eventually_gt_atTop (0:ℕ)] with d H hd n P hP
  apply (selectedMinimumWordSum_abs_le hd (f d) P hP).trans ((H n).trans_eq ?_)
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
  congr 1
  norm_num

end EllipsoidFitting.Roadmap.ProfileEscape
