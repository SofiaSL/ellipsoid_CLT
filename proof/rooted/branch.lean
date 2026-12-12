import proof.geometric.word_branch_events
import proof.geometric.word_family_kernel

/-!
# Branch

This module collects the following parts, each in its own section:

- `branch_weights`: Branch weights of the rooted residual terms
- `branch_events`: Source-uniform events for rooted families
-/

/-! ## `branch_weights` -/

section

/-!
# Branch weights of the rooted residual terms

Let `τ` be a framed shape with a root `t`: both boundary circles are `h₁`-leaves of the square
`t` and meet no other square. The MP residual `F₀ = P Y₀ − Y₁ − (1 + γ) Y₀` of its framed wrap
sequence is the combination of the shapes `rootTermShape τ j`, `j : RootTerm τ`, with the
coefficients `rootTermCoeff τ t d m γ j` (`mpResidual_framedWrap_eq`), and each term carries the
traversal `rootTermTraversal τ T j` built from a traversal `T` of `τ`.

Branch weights `W` of `T` transport to these traversals at the fixed local cost `(Δ + 4)!⁵`, where
`Δ` bounds the active degrees of `τ` (`BranchWeights.factor_rootTerm_le`), exactly as for the seed
forcing (`BranchWeights.freeTerm`). Together with the unweighted mass `rootTerm_mass_le` this is the
input of the rooted residual event of `rooted_branch_events`.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted

open PatternExpansion

/-- Branch weights for the terms of the rooted residual `F₀`: `W.term` on the pattern terms of
`P M(τ)`, and `W` itself on the coefficient-defect term `M(τ)`. -/
noncomputable def BranchWeights.rootTerm {τ : FramedShape} {T : Traversal τ.toShape}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀ x, activeDegree τ.toShape x ≤ Δ) :
    ∀ j, BranchWeights (rootTermTraversal τ T j)
  | .inl j => W.term hdeg j.1 j.2
  | .inr _ => W

/-- Every term of the rooted residual `F₀` costs at most `(Δ + 4)!⁵` on top of the branch factor
of `W`, where `Δ` bounds the active degrees of `τ`. -/
theorem BranchWeights.factor_rootTerm_le {τ : FramedShape} {T : Traversal τ.toShape}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀ x, activeDegree τ.toShape x ≤ Δ) (j : RootTerm τ) :
    (W.rootTerm hdeg j).factor ≤ W.factor * (Δ + 4).factorial ^ 5 := by
  match j with
  | .inl j => exact W.factor_term_le hdeg j.1 j.2
  | .inr _ => exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos _) _)

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end

/-! ## `branch_events` -/

section

/-!
# Source-uniform events for rooted families

A *rooted family* is a weighted family `familyWrap v τ c` of framed wrap sequences whose members
`τ i` have a root `t i`: both boundary circles are `h₁`-leaves of `t i` and meet no other square,
and the root row is not four `h₁` edges (no inner pair). Its first member is `Y₀ = Σ_i c_i M(τ_i)`.
For such a family the type-(b) identity `offdiagReceiver_eq_typeB` writes the receiver
`𝓡 Y₀ = A G⁻² L Y₀` as the alternating series `Z_K`, plus receivers of the MP residuals `F₀`,
`E_{k+1}` (`k < K`) and of the series tail, plus `(1 − γ)⁻¹`-weighted kernel parts `(1 − Π)` of
these residuals and of the tails `Y_K`, `Y_{K+1}`; all are controlled by the Frobenius norms of
`F₀`, `E_{k+1}`, `Y_K` and `Y_{K+1}` (`qfBound_typeB`).

With branch weights, a first-order base mass `Σ_i |c_i| w(τ_i) f_i ≤ S M d^{-1/2}` and the
q = 128 trace events of `geometric_word_family_kernel_events`, eventually in `d` and uniformly in
the family and the scale `S`:

* `eventually_familyWrap_mpResidual_frob_failure_le`: `‖F₀‖_F ≤ S d^{-15/32}`, except with
  probability `d^{-5}` (the rooted residual is second order by `rootTerm_mass_le`);
* `eventually_rootedFamily_residual_failure_le`: on the MP window,
  `𝓡 Y₀ − Z_K` has quadratic-form radius `2100 (K+3)² S d^{-15/32}`, except with probability
  `(K+3) d^{-5}`, for `8 log d ≤ K ≤ κ log d`;
* `eventually_rootedFamily_receiver_failure_le`: on the MP window, `𝓡 Y₀` has radius
  `2101 (K+3)² S d^{-15/32}`, except with probability `(K+3) d^{-5} + d^{-4}`.

The last two take branch weights on the base traversals only; the weights of the residual, forcing
and oriented-stem terms are built from them (`BranchWeights.rootTerm`, `BranchWeights.wrapTerm`,
`BranchWeights.orientedStem`).
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted

open OriginalEstimatesProof PatternExpansion JacobiKernel CompressedLiftGram

/-- The receiver sibling of `measure_typeB_kernel_failure_le`: on the MP window, if the residuals
`F₀`, `E_{k+1}` (`k < K`) and the tails `Y_K`, `Y_{K+1}` have Frobenius norm `≤ ρ` outside events
of probability `b`, then `𝓡 Y₀ − Z_K` has quadratic-form radius `2100 (K+3)² ρ` outside probability
`(K+3) b`. -/
private theorem measure_typeB_receiver_failure_le {d m K : ℕ} {γ ρ b : ℝ}
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4) (hρ : 0 ≤ ρ) (hb : 0 ≤ b)
    (Y : (Fin m → Fin d → ℝ) → ℕ → Mat d)
    (hsymm : ∀ v k, (Y v k).IsSymm) (hoff : ∀ v k, offdiagProjection d (Y v k) = Y v k)
    (hC : gaussianSample d m {v | ¬frobInner (mpResidual v γ (Y v) 0)
      (mpResidual v γ (Y v) 0) ≤ ρ ^ 2} ≤ ENNReal.ofReal b)
    (hE : ∀ k < K, gaussianSample d m {v | ¬frobInner (mpForcing v γ (Y v) k)
      (mpForcing v γ (Y v) k) ≤ ρ ^ 2} ≤ ENNReal.ofReal b)
    (hT0 : gaussianSample d m {v | ¬frobInner (Y v K) (Y v K) ≤ ρ ^ 2} ≤ ENNReal.ofReal b)
    (hT1 : gaussianSample d m {v | ¬frobInner (Y v (K + 1)) (Y v (K + 1)) ≤ ρ ^ 2} ≤
      ENNReal.ofReal b) :
    gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
      ¬QFBound (offdiagReceiver v (Y v 0) - alternatingSeries (Y v) K)
        (2100 * ((K : ℝ) + 3) ^ 2 * ρ)} ≤ ENNReal.ofReal (((K : ℝ) + 3) * b) := by
  have h := measure_le_of_events (gaussianSample d m)
    (S := {v | RemainingScaffold.OffdiagWindowGood γ v ∧
      ¬QFBound (offdiagReceiver v (Y v 0) - alternatingSeries (Y v) K)
        (2100 * ((K : ℝ) + 3) ^ 2 * ρ)})
    (Z := ∅) (a := 0)
    (F := fun k => {v | ¬frobInner (mpForcing v γ (Y v) k)
      (mpForcing v γ (Y v) k) ≤ ρ ^ 2}) (by norm_num) hb ?_ (by simp) hC hE hT0 hT1
  · simpa using h
  rintro v ⟨hW, hbad⟩ _ hCv hEv hT0v hT1v
  exact hbad (qfBound_typeB v hγ hγ1 hW (Y v) (hsymm v) (hoff v) K hρ
    (not_not.mp hCv) (fun k hk => not_not.mp (hEv k hk))
    (not_not.mp hT0v) (not_not.mp hT1v)).2

/-- **The rooted residual event.** For a rooted family with branch weights on the residual
terms and first-order base mass `Σ_i |c_i| w(τ_i) f_i ≤ S M d^{-1/2}`, the MP residual
`F₀ = P Y₀ − Y₁ − (1+γ) Y₀` of `familyWrap v τ c` has Frobenius norm at most `S d^{-15/32}`,
except with probability `d^{-5}`, eventually in `d` and uniformly in the family and `S`. -/
theorem eventually_familyWrap_mpResidual_frob_failure_le (Δ I r : ℕ) (A B M F : ℝ)
    (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (W : ∀ i (j : RootTerm (τ i)), BranchWeights (rootTermTraversal (τ i) (T i) j))
        (c f : ι → ℝ) (t : ∀ i, Fin (τ i).toShape.squares) (S : ℝ), 0 < S →
        (∀ i, Admissible (τ i).toShape) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.left = 1) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.right = 1) →
        (∀ i u, u ≠ t i → (τ i).toShape.index u (τ i).toShape.left = 0 ∧
          (τ i).toShape.index u (τ i).toShape.right = 0) →
        (∀ i, (∑ w, (τ i).toShape.index (t i) w) ≠ 4 ∨ ∃ w, 1 < (τ i).toShape.index (t i) w) →
        (∀ i (π : Pattern (τ i).toShape) (b : Fin 4 → Bool), TermValid _ π b →
          (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (τ i).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s w, (τ i).toShape.index s w ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i j, ((W i j).factor : ℝ) ≤ F * f i) → (∀ i, (T i).roots.card ≤ r) →
        (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) →
        gaussianSample d m {v | ¬frobInner (mpResidual v γ (familyWrap v τ c) 0)
            (mpResidual v γ (familyWrap v τ c) 0) ≤ (S * (d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨Cr, hCr0, hCr⟩ := rootTerm_mass_le I
  filter_upwards [eventually_sigma_combination_frob_failure_le (Δ + 4) (I + 4) (r + 8) A
    (B + 3) A B Cr M F hCr0.le hF] with d hd
  intro m γ hcal hγ hγ1 ι _ τ T W c f t S hS hadm hL hR hu hinner hterm hdeg hidx hsize hfactor
    hroots hf hmass
  have hγ0 : 0 ≤ γ := by linarith
  refine hd m γ hcal hγ hγ1 (α := fun i => RootTerm (τ i)) (fun j => rootTermShape (τ j.1) j.2)
    (fun j => rootTermTraversal (τ j.1) (T j.1) j.2) (fun j => W j.1 j.2)
    (fun j => rootTermCoeff (τ j.1) (t j.1) d m γ j.2)
    c (fun i => shapeWeight d γ (τ i).toShape)
    (fun i => (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ)) f S hS
    (fun v => mpResidual_familyWrap v γ τ c 0)
    (fun i v => mpResidual_framedWrap_eq v (τ i) (t i) (hL i) (hR i) (hu i) γ)
    (fun v => mpResidual_isSymm v γ (familyWrap_isSymm v τ c) 0) ?_ ?_ ?_ ?_ ?_ ?_
    (fun i => Nat.cast_nonneg _) hsize
    (fun i hCd => hCr (τ i) (t i) _ (hadm i) (hL i) (hR i) (hu i) (hinner i) (hidx i) le_rfl
      hcal hγ hγ1 hCd)
    (fun i => shapeWeight_nonneg d hγ0 _) hf hmass
  · intro j hj
    exact rootTermShape_admissible (τ j.1) (t j.1) (hadm j.1) (hterm j.1) j.2 hj
  · rintro ⟨i, (p | _)⟩ x
    · exact termShape_activeDegree_le _ (hdeg i) p.1 p.2 x
    · exact (hdeg i x).trans (by omega)
  · rintro ⟨i, (p | _)⟩ s w
    · exact termShape_index_le _ (hidx i) p.1 p.2 s w
    · exact (hidx i s w).trans (by omega)
  · rintro ⟨i, (p | _)⟩
    · exact termShape_size_le_of_le (τ i).toShape (hsize i) p.1 p.2
    · exact (hsize i).trans (by linarith)
  · intro j
    exact hfactor j.1 j.2
  · intro j
    exact (rootTermTraversal_roots_card_le (τ j.1) (T j.1) j.2).trans
      (Nat.add_le_add_right (hroots j.1) 8)

/-- **The rooted receiver residual.** For a rooted family with branch weights on its base
traversals, every stem pattern term admissible, and first-order base mass
`Σ_i |c_i| w(τ_i) f_i ≤ S M d^{-1/2}`: on the MP window, `𝓡 Y₀ − Z_K` has quadratic-form
radius `2100 (K+3)² S d^{-15/32}`, except with probability `(K+3) d^{-5}`, eventually in `d` and
uniformly in the family, `S` and `8 log d ≤ K ≤ κ log d`. -/
theorem eventually_rootedFamily_residual_failure_le (Δ I r : ℕ) (A B M F κ : ℝ) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, 8 * Real.log d ≤ K → (K : ℝ) ≤ κ * Real.log d →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (W : ∀ i, BranchWeights (T i)) (c f : ι → ℝ) (t : ∀ i, Fin (τ i).toShape.squares)
        (S : ℝ), 0 < S →
        (∀ i, Admissible (τ i).toShape) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.left = 1) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.right = 1) →
        (∀ i u, u ≠ t i → (τ i).toShape.index u (τ i).toShape.left = 0 ∧
          (τ i).toShape.index u (τ i).toShape.right = 0) →
        (∀ i, (∑ w, (τ i).toShape.index (t i) w) ≠ 4 ∨ ∃ w, 1 < (τ i).toShape.index (t i) w) →
        (∀ i (k : ℕ) (π : Pattern (FramedShape.stem k (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (FramedShape.stem k (τ i)).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s w, (τ i).toShape.index s w ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, ((W i).factor : ℝ) ≤ F * f i) → (∀ i, (T i).roots.card ≤ r) →
        (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ¬QFBound (offdiagReceiver v (familyWrap v τ c 0) -
              alternatingSeries (familyWrap v τ c) K)
            (2100 * ((K : ℝ) + 3) ^ 2 * (S * (d : ℝ) ^ (-15 / 32 : ℝ)))} ≤
          ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ)) := by
  let D : ℕ := max (Δ + 1) 4 + 4
  let L : ℝ := (D.factorial : ℝ) ^ 7
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hFL : 0 ≤ F * L := mul_nonneg hF hL
  filter_upwards [eventually_familyWrap_mpResidual_frob_failure_le Δ I r A B M (F * L) hFL,
    eventually_familyWrap_mpForcing_frob_failure_le Δ I r A B M (F * L) κ hFL,
    eventually_familyWrap_frob_failure_le Δ I r A B M (F * L) κ hFL] with d hRes hForc hTail
  intro m γ hcal hγ hγ1 K hK8 hK ι _ τ T W c f t S hS hadm hL1 hR1 hu hinner hstem hdeg hidx
    hsize hbase hroots hf hmass
  have hfacRoot : (Δ + 4).factorial ^ 5 ≤ D.factorial ^ 7 := by
    have hfac : (Δ + 4).factorial ≤ D.factorial := Nat.factorial_le (by dsimp [D]; omega)
    exact (Nat.pow_le_pow_left hfac 5).trans (Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega))
  have hfacStem : (max (Δ + 1) 4).factorial ^ 2 ≤ D.factorial ^ 7 := by
    have hfac : (max (Δ + 1) 4).factorial ≤ D.factorial := Nat.factorial_le (by dsimp [D]; omega)
    exact (Nat.pow_le_pow_left hfac 2).trans (Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega))
  have hfactor (i : ι) (n : ℕ) (hn : n ≤ (W i).factor * D.factorial ^ 7) :
      (n : ℝ) ≤ F * L * f i := by
    have hn' : (n : ℝ) ≤ ((W i).factor : ℝ) * L := by
      dsimp [L]
      exact_mod_cast hn
    calc (n : ℝ) ≤ ((W i).factor : ℝ) * L := hn'
      _ ≤ (F * f i) * L := mul_le_mul_of_nonneg_right (hbase i) hL
      _ = F * L * f i := by ring
  have hρ : 0 ≤ S * (d : ℝ) ^ (-15 / 32 : ℝ) := by positivity
  have hb : (0 : ℝ) ≤ (d : ℝ) ^ (-5 : ℝ) := by positivity
  refine measure_typeB_receiver_failure_le (K := K) hγ hγ1 hρ hb
    (fun v => familyWrap v τ c) (fun v => familyWrap_isSymm v τ c)
    (fun v => familyWrap_offDiag v τ c) ?_ ?_ ?_ ?_
  · refine hRes m γ hcal hγ hγ1 τ T (fun i j => (W i).rootTerm (hdeg i) j) c f t S hS hadm hL1 hR1
      hu hinner (fun i => hstem i 0) hdeg hidx hsize ?_ hroots hf hmass
    intro i j
    exact hfactor i _ (((W i).factor_rootTerm_le (hdeg i) j).trans
      (Nat.mul_le_mul_left _ hfacRoot))
  · intro k hk
    refine hForc m γ hcal hγ hγ1 K hK k hk τ T (fun i j => (W i).wrapTerm (hdeg i) k j) c f S hS
      hadm (fun i => hstem i (k + 1)) hdeg hidx hsize ?_ hroots hf hmass
    intro i j
    exact hfactor i _ ((W i).factor_wrapTerm_le (hdeg i) k j)
  · refine hTail m γ hcal hγ hγ1 K hK8 (by linarith) τ T
      (fun i b => (W i).orientedStem (hdeg i) K b) c f S hS hadm hdeg hidx hsize ?_ hroots hf hmass
    intro i b
    exact hfactor i _ (((W i).factor_orientedStem_le (hdeg i) K b).trans
      (Nat.mul_le_mul_left _ hfacStem))
  · refine hTail m γ hcal hγ hγ1 (K + 1) (by push_cast; linarith) (by push_cast; linarith) τ T
      (fun i b => (W i).orientedStem (hdeg i) (K + 1) b) c f S hS hadm hdeg hidx hsize ?_ hroots hf
      hmass
    intro i b
    exact hfactor i _ (((W i).factor_orientedStem_le (hdeg i) (K + 1) b).trans
      (Nat.mul_le_mul_left _ hfacStem))

/-- **The rooted receiver event.** Under the hypotheses of
`eventually_rootedFamily_residual_failure_le`, on the MP window the receiver `𝓡 Y₀` of the first
member of the family has quadratic-form radius `2101 (K+3)² S d^{-15/32}`, except with
probability `(K+3) d^{-5} + d^{-4}`; the extra `d^{-4}` pays the static `Z_K`. -/
theorem eventually_rootedFamily_receiver_failure_le (Δ I r : ℕ) (A B M F κ : ℝ) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, 8 * Real.log d ≤ K → (K : ℝ) ≤ κ * Real.log d →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (W : ∀ i, BranchWeights (T i)) (c f : ι → ℝ) (t : ∀ i, Fin (τ i).toShape.squares)
        (S : ℝ), 0 < S →
        (∀ i, Admissible (τ i).toShape) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.left = 1) →
        (∀ i, (τ i).toShape.index (t i) (τ i).toShape.right = 1) →
        (∀ i u, u ≠ t i → (τ i).toShape.index u (τ i).toShape.left = 0 ∧
          (τ i).toShape.index u (τ i).toShape.right = 0) →
        (∀ i, (∑ w, (τ i).toShape.index (t i) w) ≠ 4 ∨ ∃ w, 1 < (τ i).toShape.index (t i) w) →
        (∀ i (k : ℕ) (π : Pattern (FramedShape.stem k (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (FramedShape.stem k (τ i)).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s w, (τ i).toShape.index s w ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, ((W i).factor : ℝ) ≤ F * f i) → (∀ i, (T i).roots.card ≤ r) →
        (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ¬QFBound (offdiagReceiver v (familyWrap v τ c 0))
            (2101 * ((K : ℝ) + 3) ^ 2 * (S * (d : ℝ) ^ (-15 / 32 : ℝ)))} ≤
          ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ) + (d : ℝ) ^ (-4 : ℝ)) := by
  let D : ℕ := max (Δ + 1) 4 + 4
  let L : ℝ := (D.factorial : ℝ) ^ 7
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hFL : 0 ≤ F * L := mul_nonneg hF hL
  filter_upwards [eventually_rootedFamily_residual_failure_le Δ I r A B M F κ hF,
    eventually_familyWrap_series_qf_failure_le Δ I r A B M (F * L) κ hFL] with d hRes hSer
  intro m γ hcal hγ hγ1 K hK8 hK ι _ τ T W c f t S hS hadm hL1 hR1 hu hinner hstem hdeg hidx
    hsize hbase hroots hf hmass
  have hfacStem : (max (Δ + 1) 4).factorial ^ 2 ≤ D.factorial ^ 7 := by
    have hfac : (max (Δ + 1) 4).factorial ≤ D.factorial := Nat.factorial_le (by dsimp [D]; omega)
    exact (Nat.pow_le_pow_left hfac 2).trans (Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega))
  have hstatic := hSer m γ hcal hγ hγ1 K hK (fun k => (-1 : ℝ) ^ k)
    (fun k _ => by rw [abs_pow, abs_neg, abs_one, one_pow]; linarith [Nat.cast_nonneg (α := ℝ) K])
    τ T (fun i k b => (W i).orientedStem (hdeg i) k b) c f S hS hadm hdeg hidx hsize ?_ hroots hf
    hmass
  swap
  · intro i k b
    have hn : ((W i).orientedStem (hdeg i) k b).factor ≤ (W i).factor * D.factorial ^ 7 :=
      ((W i).factor_orientedStem_le (hdeg i) k b).trans (Nat.mul_le_mul_left _ hfacStem)
    have hn' : (((W i).orientedStem (hdeg i) k b).factor : ℝ) ≤ ((W i).factor : ℝ) * L := by
      dsimp [L]
      exact_mod_cast hn
    calc _ ≤ ((W i).factor : ℝ) * L := hn'
      _ ≤ (F * f i) * L := mul_le_mul_of_nonneg_right (hbase i) hL
      _ = F * L * f i := by ring
  have hres := hRes m γ hcal hγ hγ1 K hK8 hK τ T W c f t S hS hadm hL1 hR1 hu hinner hstem hdeg
    hidx hsize hbase hroots hf hmass
  set ρ : ℝ := S * (d : ℝ) ^ (-15 / 32 : ℝ) with hρdef
  have hsub : {v : Fin m → Fin d → ℝ | RemainingScaffold.OffdiagWindowGood γ v ∧
        ¬QFBound (offdiagReceiver v (familyWrap v τ c 0)) (2101 * ((K : ℝ) + 3) ^ 2 * ρ)} ⊆
      {v : Fin m → Fin d → ℝ | RemainingScaffold.OffdiagWindowGood γ v ∧
          ¬QFBound (offdiagReceiver v (familyWrap v τ c 0) - alternatingSeries (familyWrap v τ c) K)
            (2100 * ((K : ℝ) + 3) ^ 2 * ρ)} ∪
      {v : Fin m → Fin d → ℝ | ¬QFBound (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • familyWrap v τ c k) ρ} := by
    rintro v ⟨hW, hbad⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnot
    refine hbad ?_
    have h1 := hnot.1 hW
    have h2 := hnot.2
    have h3 := h1.sub h2.neg
    have h4 : offdiagReceiver v (familyWrap v τ c 0) =
        (offdiagReceiver v (familyWrap v τ c 0) - alternatingSeries (familyWrap v τ c) K) -
          (-(∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k • familyWrap v τ c k)) := by
      simp [alternatingSeries]
    rw [h4]
    refine h3.mono ?_
    have hK3 : (1 : ℝ) ≤ ((K : ℝ) + 3) ^ 2 := by
      have : (1 : ℝ) ≤ (K : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) K]
      exact one_le_pow₀ this
    have hρ : 0 ≤ ρ := by positivity
    nlinarith
  have hsum : ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ) + (d : ℝ) ^ (-4 : ℝ)) =
      ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ)) + ENNReal.ofReal ((d : ℝ) ^ (-4 : ℝ)) :=
    ENNReal.ofReal_add (by positivity) (by positivity)
  rw [hsum]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hres hstatic))

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end
