import proof.rooted.weighted_insertion
import proof.initial.pair_lambda_remainder_events
import proof.rooted.branch

/-! A nested insertion receiver bound for an arbitrary rooted family with
first-order mass and degree-six minimum on its supported boundary rows. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  OriginalEstimatesProof CompressedLiftGram JacobiKernel

theorem eventually_rooted_insertion_receiver_failure_le
    (Δ I r : ℕ) (A B M F κ : ℝ) (hM : 0 ≤ M) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ)^2 = γ / 2 →
      1 / 4 ≤ γ → γ ≤ 3 / 4 → ∀ K : ℕ, 8 * Real.log d ≤ K → (K : ℝ) ≤ κ * Real.log d →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (U : ∀ i, Traversal (τ i).toShape)
        (W : ∀ i, BranchWeights (U i)) (c f : ι → ℝ) (t : ∀ i, Fin (τ i).toShape.squares)
        (S : ℝ), 0 < S →
        (∀ i, GeometricWord.Admissible (τ i).toShape) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.left = 1) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.right = 1) →
        (∀ i u, u ≠ t i → (τ i).toShape.index u (τ i).toShape.left = 0 ∧
          (τ i).toShape.index u (τ i).toShape.right = 0) →
        (∀ i, (∑ w, (τ i).toShape.index (t i) w) ≠ 4 ∨
          ∃ w, 1 < (τ i).toShape.index (t i) w) →
        (∀ i (k : ℕ) (π : Pattern (FramedShape.stem k (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          GeometricWord.Admissible (termShape (FramedShape.stem k (τ i)).toShape π b)) →
        (∀ i (u : Fin (τ i).toShape.squares) (w : Fin (τ i).toShape.circles),
          (∀ j, j ≠ (τ i).toShape.left → j ≠ (τ i).toShape.right → j ≠ w →
            (τ i).toShape.index u j = 0) →
          Odd ((τ i).toShape.index u (τ i).toShape.left) →
          Odd ((τ i).toShape.index u (τ i).toShape.right) →
          6 ≤ ∑ j, (τ i).toShape.index u j) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) →
        (∀ i s w, (τ i).toShape.index s w ≤ I) →
        (∀ i, ((τ i).toShape.vertexCount : ℝ) ≤ A * Real.log d + B) →
        (∀ i, ((W i).factor : ℝ) ≤ F * f i) →
        (∀ i, (U i).roots.card ≤ r) → (∀ i, 0 ≤ f i) →
        (∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤
          S * (M * (d : ℝ)^(-1 / 2 : ℝ))) →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
          ¬QFBound (inverseInsertionReceiver v (offdiagReceiver v (familyWrap v τ c 0)))
            (66000000000 * ((K : ℝ) + 3)^2 * (S * (d : ℝ)^(-15 / 32 : ℝ)))} ≤
          ENNReal.ofReal (((K : ℝ) + 7) * (d : ℝ)^(-5 : ℝ)) := by
  let D : ℕ := max (Δ + 1) 4 + 4
  let L : ℝ := (D.factorial : ℝ)^7
  let F' := F * L
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hF' : 0 ≤ F' := mul_nonneg hF hL
  filter_upwards [eventually_rooted_weightedInsertion_failure_le Δ I r A B M F κ hM hF,
    eventually_familyWrap_mpResidual_frob_failure_le Δ I r A B M F' hF',
    eventually_familyWrap_mpForcing_frob_failure_le Δ I r A B M F' κ hF',
    eventually_familyWrap_frob_failure_le Δ I r A B M F' κ hF'] with d hI hRoot hForce hTail
  intro m γ hcal hγ hγ1 K hK8 hK ι _ τ U W c f t S hS hAdm hL1 hR1 hOther hInner
    hTerms hRow hDeg hIdx hSize hFactor hRoots hf hMass
  have hRpow : (Δ + 4).factorial ^ 5 ≤ D.factorial ^ 7 :=
    (Nat.pow_le_pow_left (Nat.factorial_le (by dsimp [D]; omega)) 5).trans
      (Nat.pow_le_pow_right (Nat.factorial_pos _) (by decide))
  have hTpow : (max (Δ + 1) 4).factorial ^ 2 ≤ D.factorial ^ 7 :=
    (Nat.pow_le_pow_left (Nat.factorial_le (by dsimp [D]; omega)) 2).trans
      (Nat.pow_le_pow_right (Nat.factorial_pos _) (by decide))
  have hFactor' (i : ι) (n : ℕ) (hn : n ≤ (W i).factor * D.factorial ^ 7) :
      (n : ℝ) ≤ F' * f i := by
    have hn' : (n : ℝ) ≤ ((W i).factor : ℝ) * L := by dsimp [L]; exact_mod_cast hn
    exact hn'.trans (by simpa only [F', mul_right_comm F] using
      mul_le_mul_of_nonneg_right (hFactor i) hL)
  have hRoot' := hRoot m γ hcal hγ hγ1 τ U (fun i j => (W i).rootTerm (hDeg i) j)
    c f t S hS hAdm hL1 hR1 hOther hInner (fun i => hTerms i 0)
    hDeg hIdx hSize (fun i j => hFactor' i _ (((W i).factor_rootTerm_le (hDeg i) j).trans
      (Nat.mul_le_mul_left _ hRpow))) hRoots hf hMass
  have hForce' (k : ℕ) (hk : k < K) := hForce m γ hcal hγ hγ1 K hK k hk τ U
    (fun i j => (W i).wrapTerm (hDeg i) k j) c f S hS hAdm (fun i => hTerms i (k+1))
    hDeg hIdx hSize (fun i j => hFactor' i _ ((W i).factor_wrapTerm_le (hDeg i) k j)) hRoots hf hMass
  have hTail' (k : ℕ) (hLower : 8 * Real.log d ≤ k) (hUpper : (k : ℝ) ≤ κ * Real.log d + 1) :=
    hTail m γ hcal hγ hγ1 k hLower hUpper τ U (fun i b => (W i).orientedStem (hDeg i) k b)
      c f S hS hAdm hDeg hIdx hSize
      (fun i j => hFactor' i _ (((W i).factor_orientedStem_le (hDeg i) k j).trans
        (Nat.mul_le_mul_left _ hTpow))) hRoots hf hMass
  have hI' := hI m γ hcal hγ hγ1 K hK τ U W c f S hS hAdm hRow hDeg hIdx hSize hFactor hRoots hf hMass
  have hbound := measure_typeMP_inverseInsertionReceiver_failure_le hγ hγ1
    (show 0 ≤ S * (d : ℝ)^(-15 / 32 : ℝ) by positivity)
    (show 0 ≤ 3 * (d : ℝ)^(-5 : ℝ) by positivity) (show 0 ≤ (d : ℝ)^(-5 : ℝ) by positivity)
    (fun v => familyWrap v τ c) (fun v => familyWrap_offDiag v τ c)
    hI' hForce' (hTail' K hK8 (by linarith only [hK]))
    (hTail' (K+1) (by push_cast; linarith only [hK8]) (by push_cast; linarith only [hK]))
  refine hbound.trans ((add_le_add_left hRoot' _).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (d : ℝ)^(-5 : ℝ)) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

end EllipsoidFitting.Graph.BetaInsertion
