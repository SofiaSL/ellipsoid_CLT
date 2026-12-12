import proof.initial.pair
import proof.vertical.long_single_created
import proof.rooted.branch
import proof.beta.insertion_transport

/-!
# Pair created receiver algebra

This module collects the following parts, each in its own section:

- `pair_beta_rooted_geometry`: Root and parity data for the actual beta family.
- `pair_beta_receiver`: The rooted receiver estimate for the actual signed beta family.
- `pair_created_receiver_algebra`: The type-A receiver after the actual insertion
-/

/-! ## `pair_beta_rooted_geometry` -/

section

/-! Root and parity data for the actual beta family. -/

open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof JacobiKernel

/-- Transport the literal rooted-boundary and nonordinary-row hypotheses used
by `rootTerm_mass_le`; the new root is the inverse image of the actual root. -/
theorem rooted_data_of_iso {σ τ : BipartiteShape} (e : Iso σ τ) (t : Fin τ.squares)
    (hL : τ.index t τ.left = 1) (hR : τ.index t τ.right = 1)
    (hu : ∀ u, u ≠ t → τ.index u τ.left = 0 ∧ τ.index u τ.right = 0)
    (hinner : (∑ w, τ.index t w) ≠ 4 ∨ ∃ w, 1 < τ.index t w) :
    σ.index (e.square.symm t) σ.left = 1 ∧
      σ.index (e.square.symm t) σ.right = 1 ∧
      (∀ u, u ≠ e.square.symm t → σ.index u σ.left = 0 ∧ σ.index u σ.right = 0) ∧
      ((∑ w, σ.index (e.square.symm t) w) ≠ 4 ∨
        ∃ w, 1 < σ.index (e.square.symm t) w) := by
  have heL (u : Fin σ.squares) : τ.index (e.square u) τ.left = σ.index u σ.left := by
    rw [← e.left, e.edge]
  have heR (u : Fin σ.squares) : τ.index (e.square u) τ.right = σ.index u σ.right := by
    rw [← e.right, e.edge]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [← heL, Equiv.apply_symm_apply] using hL
  · simpa only [← heR, Equiv.apply_symm_apply] using hR
  · intro u hut
    have hne : e.square u ≠ t := by
      intro h
      apply hut
      exact e.square.injective (h.trans (e.square.apply_symm_apply t).symm)
    simpa only [heL, heR] using hu (e.square u) hne
  · rcases hinner with hsum | ⟨w, hw⟩
    · left
      have he : (∑ w, σ.index (e.square.symm t) w) = ∑ w, τ.index t w := by
        apply Fintype.sum_equiv e.circle
        intro w
        simpa only [Equiv.apply_symm_apply] using (e.edge (e.square.symm t) w).symm
      rwa [he]
    · right
      refine ⟨e.circle.symm w, ?_⟩
      have he := e.edge (e.square.symm t) (e.circle.symm w)
      have he' : τ.index t w = σ.index (e.square.symm t) (e.circle.symm w) := by
        simpa only [Equiv.apply_symm_apply] using he
      exact he' ▸ hw

noncomputable def initialBetaFrameRoot (τ : FramedShape) (j : ℕ) :
    Fin (initialBetaFrame τ j).toShape.squares :=
  (initialBetaFrameIso τ j).square.symm
    (0 : Fin ((zLead (FramedShape.stem j τ).toShape).squares + 1))

theorem initialBetaFrame_root_data (τ : FramedShape) (j : ℕ) :
    (initialBetaFrame τ j).toShape.index (initialBetaFrameRoot τ j)
      (initialBetaFrame τ j).toShape.left = 1 ∧
    (initialBetaFrame τ j).toShape.index (initialBetaFrameRoot τ j)
      (initialBetaFrame τ j).toShape.right = 1 ∧
    (∀ u, u ≠ initialBetaFrameRoot τ j →
      (initialBetaFrame τ j).toShape.index u (initialBetaFrame τ j).toShape.left = 0 ∧
      (initialBetaFrame τ j).toShape.index u (initialBetaFrame τ j).toShape.right = 0) ∧
    ((∑ w, (initialBetaFrame τ j).toShape.index (initialBetaFrameRoot τ j) w) ≠ 4 ∨
      ∃ w, 1 < (initialBetaFrame τ j).toShape.index (initialBetaFrameRoot τ j) w) := by
  obtain ⟨hL, hR, hu, _, hi⟩ := betaRaw_root_data (zLead (FramedShape.stem j τ).toShape)
  exact rooted_data_of_iso (initialBetaFrameIso τ j)
    (0 : Fin ((zLead (FramedShape.stem j τ).toShape).squares + 1)) hL hR hu (Or.inr hi)

/-- Beta has the same even-row / boundary-column parity invariant as the
horizontal source. This survives every later wrap and pattern surgery. -/
theorem initialBetaFrame_boundaryParity {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j : ℕ) :
    EvenRows (initialBetaFrame τ j).toShape ∧
      BoundaryColumns (initialBetaFrame τ j).toShape
        (initialBetaFrame τ j).toShape.left (initialBetaFrame τ j).toShape.right := by
  obtain ⟨hr, hc⟩ := GeometricWord.ProperHorizontalShape.boundaryParity hτ
  obtain ⟨hbr, hbc⟩ := initialBetaStem_boundaryParity τ hr hc j
  exact ⟨EvenRows.of_iso (initialBetaFrameIso τ j) hbr,
    BoundaryColumns.of_iso (initialBetaFrameIso τ j) hbc⟩

theorem initialBetaFrame_all_pattern_admissible {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (j k : ℕ)
    (π : Pattern (FramedShape.stem k (initialBetaFrame τ j)).toShape)
    (b : Fin 4 → Bool) (hv : TermValid _ π b)
    (hnd : (decorated _ π).shape.left ≠ (decorated _ π).shape.right) :
    GeometricWord.Admissible (termShape (FramedShape.stem k (initialBetaFrame τ j)).toShape π b) := by
  obtain ⟨hr, hc⟩ := initialBetaFrame_boundaryParity hτ j
  obtain ⟨hrk, hck⟩ := boundaryParity_stem (initialBetaFrame τ j) hr hc k
  exact admissible_termShape_of_boundaryParity _ hrk hck π b hv hnd

noncomputable def initialBetaFamilyRoot (H : FramedCombination) (T : ℕ)
    (p : InitialBetaIndex H T) : Fin (initialBetaFamilyFrame H T p).toShape.squares :=
  initialBetaFrameRoot p.2.val p.1.val

/-- All rooted-mass geometry for each member of the signed beta family. -/
theorem initialBetaFamily_root_data (H : FramedCombination) (T : ℕ) (p : InitialBetaIndex H T) :
    (initialBetaFamilyFrame H T p).toShape.index (initialBetaFamilyRoot H T p)
      (initialBetaFamilyFrame H T p).toShape.left = 1 ∧
    (initialBetaFamilyFrame H T p).toShape.index (initialBetaFamilyRoot H T p)
      (initialBetaFamilyFrame H T p).toShape.right = 1 ∧
    (∀ u, u ≠ initialBetaFamilyRoot H T p →
      (initialBetaFamilyFrame H T p).toShape.index u (initialBetaFamilyFrame H T p).toShape.left = 0 ∧
      (initialBetaFamilyFrame H T p).toShape.index u (initialBetaFamilyFrame H T p).toShape.right = 0) ∧
    ((∑ w, (initialBetaFamilyFrame H T p).toShape.index (initialBetaFamilyRoot H T p) w) ≠ 4 ∨
      ∃ w, 1 < (initialBetaFamilyFrame H T p).toShape.index (initialBetaFamilyRoot H T p) w) :=
  initialBetaFrame_root_data p.2.val p.1.val

theorem initialBetaFamily_all_pattern_admissible (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (T : ℕ) (p : InitialBetaIndex H T) (k : ℕ)
    (π : Pattern (FramedShape.stem k (initialBetaFamilyFrame H T p)).toShape)
    (b : Fin 4 → Bool) (hv : TermValid _ π b)
    (hnd : (decorated _ π).shape.left ≠ (decorated _ π).shape.right) :
    GeometricWord.Admissible
      (termShape (FramedShape.stem k (initialBetaFamilyFrame H T p)).toShape π b) :=
  initialBetaFrame_all_pattern_admissible (hH p.2.val p.2.property) p.1.val k π b hv hnd

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_beta_receiver` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof JacobiKernel
  VerticalLongFiniteCoefficients Quantitative

variable {d m : ℕ}

/-! The rooted receiver estimate for the actual signed beta family. -/

theorem eventually_initialBetaReceiver_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (Dv T K : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → (Dv : ℝ) ≤ Real.log (d : ℝ) →
      (T : ℝ) ≤ κ * Real.log (d : ℝ) → 8 * Real.log (d : ℝ) ≤ K → (K : ℝ) ≤ κ * Real.log (d : ℝ) →
      gaussianSample d m {v |
        RemainingScaffold.OffdiagWindowGood γ v ∧
        ¬QFBound (offdiagReceiver v (initialBetaFamilySequence H T d v 0))
          (2101 * ((K : ℝ) + 3)^2 * ((A * 16^Dv * (Dv + T + 3 : ℝ)^3) *
            (d : ℝ)^(-15 / 32 : ℝ)))} ≤
        ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ)^(-5 : ℝ)) +
          ENNReal.ofReal ((d : ℝ)^(-4 : ℝ)) := by
  let F : ℝ := (initialBetaBranchConstant : ℝ)
  have hF : 0 ≤ F := Nat.cast_nonneg _
  filter_upwards [eventually_rootedFamily_receiver_failure_le 4 2 15
    (1 + 3 * κ) 5 2 F κ hF, eventually_ge_atTop (1 : ℕ)]
    with d htail hd m γ hcal hγ hγ1 H Dv T K A hH hA hDv hT hK8 hK
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hγ0 : 0 < γ := by linarith only [hγ]
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    apply le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro v ⟨_, hbad⟩
    apply hbad
    have hRzero : offdiagReceiver v (0 : Mat d) = 0 := by
      obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
      rw [← hR]
      exact R.map_zero
    rw [hHz, initialBetaFamilySequence_zero_source, hRzero, hAz]
    simp only [zero_mul, mul_zero]
    exact QFBound.zero le_rfl
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  have hm (p : InitialBetaIndex H T) := initialBetaFrame_metadata (hp p.2.val p.2.property) p.1.val
  have hdeg (p : InitialBetaIndex H T) :
      ∀ x, activeDegree (initialBetaFamilyFrame H T p).toShape x ≤ 4 := (hm p).2.1
  have hfactor (p : InitialBetaIndex H T) :
      ((initialBetaFamilyWeights H hp T p).factor : ℝ) ≤ F * initialBetaFamilyFactor H T p := by
    have hn := initialBetaFrameWeights_factor_le (hp p.2.val p.2.property) p.1.val
    simpa only [F, initialBetaFamilyFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (show ((initialBetaFamilyWeights H hp T p).factor : ℝ) ≤
        ((initialBetaBranchConstant * 12^p.2.val.toShape.vertexCount : ℕ) : ℝ) by
        exact_mod_cast hn)
  have hsize (p : InitialBetaIndex H T) :
      (((initialBetaFamilyFrame H T p).squares +
        ((initialBetaFamilyFrame H T p).interior + 2) : ℕ) : ℝ) ≤
        (1 + 3 * κ) * Real.log (d : ℝ) + 5 := by
    have hs : (initialBetaFamilyFrame H T p).toShape.squares +
        (initialBetaFamilyFrame H T p).toShape.circles ≤ Dv + 3 * T + 5 := by
      unfold initialBetaFamilyFrame
      rw [(hm p).2.2.2]
      have hτ := hH.2.1 p.2.val p.2.property
      have hj := p.1.isLt
      omega
    have hsR : (((initialBetaFamilyFrame H T p).squares +
        ((initialBetaFamilyFrame H T p).interior + 2) : ℕ) : ℝ) ≤
        (Dv : ℝ) + 3 * T + 5 := by exact_mod_cast hs
    nlinarith only [hsR, hDv, hT]
  have hroot := initialBetaFamily_root_data H T
  refine (htail m γ hcal hγ hγ1 K hK8 hK
    (initialBetaFamilyFrame H T) (initialBetaFamilyTraversal H hp T)
    (initialBetaFamilyWeights H hp T)
    (initialBetaFamilyCoefficient H T d) (initialBetaFamilyFactor H T)
    (initialBetaFamilyRoot H T)
    (A * 16^Dv * (Dv + T + 3 : ℝ)^3) (by positivity)
    (fun p => (hm p).1) (fun p => (hroot p).1) (fun p => (hroot p).2.1)
    (fun p => (hroot p).2.2.1) (fun p => (hroot p).2.2.2)
    (initialBetaFamily_all_pattern_admissible H hp T) hdeg (fun p => (hm p).2.2.1) hsize hfactor
    (fun p => initialBetaFrameTraversal_roots_card_le (hp p.2.val p.2.property) p.1.val)
    (fun p => by dsimp [initialBetaFamilyFactor]; positivity)
    (by simpa only [neg_div] using
      initialBetaFamily_mass_le H Dv T A hH hA hd1 hγ0 (by linarith only [hγ1] : γ ≤ 1))).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Transfer the beta receiver to the original noise-plus-tail radius and
allocate any fixed share of the inverse-square failure budget. -/
theorem eventually_initialBetaReceiver_original_radius_failure_le (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (N Dv q T K : ℕ) (A RH : ℝ),
        HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH → 1 ≤ q →
        (Dv : ℝ) ≤ Real.log d → T ≤ K →
        8 * Real.log d ≤ K → (K : ℝ) ≤ 21 * Real.log d →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ¬QFBound (offdiagReceiver v (initialBetaFamilySequence H T d v 0))
            ((2101 * 220003^5) *
              (rawGraphNoise d q N Dv A + (1 + RH) * tailEnvelope (1 / 2 : ℝ) N))} ≤
          ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_initialBetaReceiver_failure_le 21,
    eventually_initialPair_graph_failure_le 1 b (by norm_num) hb,
    eventually_ge_atTop (1 : ℕ)]
    with d hBeta hFailure hd m γ hcal hγ0 hγ1 H N Dv q T K A RH
      hH hA hRH hq hDv hTK hK8 hK
  have hTK' : (T : ℝ) ≤ K := by exact_mod_cast hTK
  have hRadius :
      2101 * ((K : ℝ) + 3)^2 *
        ((A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (d : ℝ)^(-15 / 32 : ℝ)) ≤
      (2101 * 220003^5) *
        (rawGraphNoise d q N Dv A + (1 + RH) * tailEnvelope (1 / 2 : ℝ) N) := by
    refine le_trans ?_ (initialPair_polylog_radius_le
      (N := N) (q := q) (K := K) (p := 5) hd hA (by norm_num) hRH hq hDv hK (by norm_num))
    calc
      _ ≤ 2101 * (Dv + K + 3 : ℝ)^2 *
          ((A * 16^Dv * (Dv + K + 3 : ℝ)^3) * (d : ℝ)^(-15 / 32 : ℝ)) := by
        have hDv0 : (0 : ℝ) ≤ Dv := Nat.cast_nonneg _
        gcongr
        linarith
      _ = _ := by ring
  have hBeta' := hBeta m γ hcal hγ0 hγ1 H Dv T K A hH hA hDv (hTK'.trans hK) hK8 hK
  refine (measure_mono ?_).trans (hBeta'.trans ?_)
  · rintro v ⟨hMP, hBad⟩
    exact ⟨hMP, fun hGood => hBad (hGood.mono hRadius)⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hNonneg : 0 ≤ (d : ℝ)^(-5 : ℝ) := by positivity
    have hBound := hFailure K hK
    rw [one_mul] at hBound
    linarith only [hNonneg, hBound]

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_created_receiver_algebra` -/

section

/-!
# The type-A receiver after the actual insertion

The insertion annihilates the full kernel-projection bracket in the type-A
identity. Its remaining static is the weighted created-family series already
covered by the pilot; every other term contains an actual forcing or endpoint.
-/

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel WrapTelescope

variable {d m : ℕ}

/-- The exact type-A identity after insertion and the outer receiver. It
retains every forcing and both endpoints, including at cap zero. -/
theorem inverseInsertionReceiver_eq_typeA
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    {γ : ℝ} (hγ : γ ≠ 1) (Y : ℕ → Mat d) (K : ℕ) :
    inverseInsertionReceiver v (Y 0) =
      -offdiagReceiver v (traceFreeInsertion v (weightedSeries Y K)) +
      (1 - γ) • inverseInsertionReceiver v
        (offdiagReceiver v (offdiagLiftConstraint v (alternatingSeries Y K))) +
      inverseInsertionReceiver v (seedForcing v γ Y) +
      (∑ k ∈ Finset.range K, (((k : ℝ) + 2) * (-1 : ℝ)^(k + 1)) •
        inverseInsertionReceiver v (mpForcing v γ Y k)) +
      (-1 : ℝ)^K • (((K : ℝ) + 1) • inverseInsertionReceiver v (Y (K + 1)) +
        (((K : ℝ) + 2) * γ) • inverseInsertionReceiver v (Y K)) := by
  have hIP (X : Mat d) :
      traceFreeInsertion v (offdiagReceiver v (offdiagLiftConstraint v X)) =
        traceFreeInsertion v X := by
    rw [← offdiagInverseProjection_eq_offdiagReceiver v hG,
      traceFreeInsertion_offdiagInverseProjection v hG]
  have h := congrArg (traceFreeInsertionLinearMap v)
    (offdiagReceiver_eq_typeA v hG hγ Y K)
  simp only [map_add, map_sub, map_smul, map_sum,
    traceFreeInsertionLinearMap_apply, traceFreeInsertion_offdiagInverseProjection v hG,
    hIP, sub_self, smul_zero, Finset.sum_const_zero , zero_sub ,
    add_zero] at h
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  have hr := congrArg R h
  simp only [map_add, map_neg, map_smul, map_sum] at hr
  simpa only [hR, inverseInsertionReceiver] using hr

/-- The deepest receiver's source is exactly the seed forcing, the signed
MP forcings and the two actual endpoints. This is the form used by the
Frobenius-to-quadratic-form estimates. -/
theorem inverseInsertionReceiver_receiver_alternating_lift
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (Y : ℕ → Mat d) (K : ℕ) :
    inverseInsertionReceiver v
      (offdiagReceiver v (offdiagLiftConstraint v (alternatingSeries Y K))) =
      inverseInsertionReceiver v (offdiagReceiver v (seedForcing v γ Y)) +
      (∑ k ∈ Finset.range K, (-1 : ℝ)^(k + 1) •
        inverseInsertionReceiver v (offdiagReceiver v (mpForcing v γ Y k))) +
      (-1 : ℝ)^K •
        (inverseInsertionReceiver v (offdiagReceiver v (Y (K + 1))) +
          γ • inverseInsertionReceiver v (offdiagReceiver v (Y K))) := by
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  rw [offdiagLiftConstraint_alternatingSeries v γ Y K]
  simp only [seriesTail, ← hR, ← inverseInsertionReceiverLinearMap_apply,
    map_add, map_sum, map_smul]

end EllipsoidFitting.Graph.BetaInsertion

end
