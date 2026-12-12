import proof.geometric.word_combination
import proof.framed_family
import proof.geometric.word_branch
import proof.family_events

/-!
# Word branch events

This module collects the following parts, each in its own section:

- `word_branch_combination`
- `word_branch_mass`
- `word_family_weight`
- `word_uniform_loss`: Uniform word-loss estimates
- `word_trace_events`
- `word_branch_events`
-/

/-! ## `word_branch_combination` -/

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted
open OriginalEstimatesProof
/-- **GW for combinations.** Only the shapes with a nonzero coefficient need to be admissible. -/
theorem integral_trace_combination_pow_le {J : Type*} [Fintype J] {d m : ℕ}
    (σ : J → BipartiteShape) (T : ∀ j, Traversal (σ j))
    (W : ∀j,BranchWeights (T j)) (c : J → ℝ) (q : ℕ) (hq : 1 ≤ q)
    (hadm : ∀ j, c j ≠ 0 → Admissible (σ j)) {Δ I nmax r : ℕ}
    (hdeg : ∀ j x, activeDegree (σ j) x ≤ Δ) (hidx : ∀ j s t, (σ j).index s t ≤ I)
    (hsize : ∀ j, (σ j).squares + (σ j).circles ≤ nmax) (hroots : ∀ j, (T j).roots.card ≤ r)
    {γ : ℝ} (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (hd : 0 < d) (hQ : wordLoss (2 * q) (2 * q * nmax) Δ I ≤ Real.sqrt d / 2) :
    (∫ v : Fin m → Fin d → ℝ, ((∑ j, c j • (σ j).matrix v) ^ (2 * q)).trace
        ∂gaussianSample d m) ≤
      4 * rootedWordLoss (2 * q) (2 * q * nmax) Δ I r ^ (2 * q) * (d : ℝ) *
        (∑ j, |c j| * ((d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) *
          geometricWeight γ (σ j) (T j) (W j))) ^ (2 * q) := by
  have hk2 : 2 ≤ 2 * q := by omega
  have hγ0 : 0 ≤ γ := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hx0 : ∀ j, 0 ≤ (d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) *
      geometricWeight γ (σ j) (T j) (W j) := fun j =>
    mul_nonneg (Real.rpow_nonneg hd0 _) (geometricWeight_nonneg hγ0 (σ j) (T j) (W j))
  -- the bound on one word
  have hword : ∀ w : Fin (2 * q) → J,
      (∏ t, c (w t)) * (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m) ≤
      (∏ t, |c (w t)|) * (4 * rootedWordLoss (2 * q) (2 * q * nmax) Δ I r ^ (2 * q) * (d : ℝ) *
        ∏ t, ((d : ℝ) ^ ((twiceExponent (σ (w t)) : ℝ) / 2) *
          geometricWeight γ (σ (w t)) (T (w t)) (W (w t)))) := by
    intro w
    have hprod0 : 0 ≤ ∏ t, ((d : ℝ) ^ ((twiceExponent (σ (w t)) : ℝ) / 2) *
        geometricWeight γ (σ (w t)) (T (w t)) (W (w t))) :=
      Finset.prod_nonneg (fun t _ => hx0 (w t))
    -- a word with a zero coefficient contributes `0`
    by_cases hzero : ∃ t, c (w t) = 0
    · obtain ⟨t₀, ht₀⟩ := hzero
      rw [Finset.prod_eq_zero (f := fun t => c (w t)) (Finset.mem_univ t₀) ht₀, zero_mul]
      exact mul_nonneg (Finset.prod_nonneg (fun t _ => abs_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (pow_nonneg (rootedWordLoss_nonneg _ _ _ _ _) _)) hd0) hprod0)
    push Not at hzero
    have hE0 := HorizontalChainMoments.integral_graphProduct_trace_nonneg (d := d) (m := m)
      (fun t => σ (w t))
    have hcard : Fintype.card (Occ (fun t => σ (w t))) ≤ 2 * q * nmax := by
      rw [card_occ]
      calc ∑ t, ((σ (w t)).squares + (σ (w t)).circles) ≤ ∑ _t : Fin (2 * q), nmax :=
            Finset.sum_le_sum (fun t _ => hsize (w t))
        _ = 2 * q * nmax := by simp
    have hmono := wordLoss_mono (k := 2 * q) (Δ := Δ) (I := I) hcard
    have hmonoR := rootedWordLoss_mono (k := 2 * q) (Δ := Δ) (I := I) (r := r) hcard
    -- GW for the word, with at most `r` roots per block
    have hGW : (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m) ≤
        4 * rootedWordLoss (2 * q) (Fintype.card (Occ (fun t => σ (w t)))) Δ I r ^ (2 * q) *
          (d : ℝ) * ∏ t, ((d : ℝ) ^ ((twiceExponent (σ (w t)) : ℝ) / 2) *
            geometricWeight γ (σ (w t)) (T (w t)) (W (w t))) := by
      have h := integral_word_trace_le_geometric (d := d) (m := m) (fun t => σ (w t))
        (fun t => T (w t)) (fun t => W (w t)) hk2 (fun t => hadm (w t) (hzero t)) (fun t y => hdeg (w t) y)
        (fun t s e => hidx (w t) s e) hcal hγ hγ1 hd (hmono.trans hQ)
      have hN : 1 ≤ Fintype.card (Occ (fun t => σ (w t))) := by
        have : Nonempty (Occ (fun t => σ (w t))) := ⟨⟨⟨0, by omega⟩, .inr (σ (w _)).left⟩⟩
        exact Fintype.card_pos
      set n := Fintype.card (Occ (fun t => σ (w t)))
      have hb : (1 : ℝ) ≤ (4 * (n : ℝ) + 1) * n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hN
        nlinarith
      have hR : rootCount (fun t => T (w t)) ≤ r * (2 * q) := by
        unfold rootCount
        calc ∑ t, (T (w t)).roots.card ≤ ∑ _t : Fin (2 * q), r :=
              Finset.sum_le_sum (fun t _ => hroots (w t))
          _ = r * (2 * q) := by simp [mul_comm]
      have hRF : ((4 * (n : ℝ) + 1) * n) ^ rootCount (fun t => T (w t)) ≤
          (((4 * (n : ℝ) + 1) * n) ^ r) ^ (2 * q) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hb hR
      refine h.trans ?_
      unfold rootedWordLoss
      have hA : 0 ≤ 4 * wordLoss (2 * q) n Δ I ^ (2 * q) :=
        mul_nonneg (by norm_num) (pow_nonneg (wordLoss_nonneg _ _ _ _) _)
      set P := ∏ t, ((d : ℝ) ^ ((twiceExponent (σ (w t)) : ℝ) / 2) *
        geometricWeight γ (σ (w t)) (T (w t)) (W (w t)))
      calc 4 * wordLoss (2 * q) n Δ I ^ (2 * q) *
            ((4 * (n : ℝ) + 1) * n) ^ rootCount (fun t => T (w t)) * (d : ℝ) * P
          ≤ 4 * wordLoss (2 * q) n Δ I ^ (2 * q) * (((4 * (n : ℝ) + 1) * n) ^ r) ^ (2 * q) *
              (d : ℝ) * P := by
            apply mul_le_mul_of_nonneg_right _ hprod0
            apply mul_le_mul_of_nonneg_right _ hd0
            exact mul_le_mul_of_nonneg_left hRF hA
        _ = 4 * (wordLoss (2 * q) n Δ I * ((4 * (n : ℝ) + 1) * n) ^ r) ^ (2 * q) * (d : ℝ) * P := by
            ring
    have hpow := pow_le_pow_left₀ (rootedWordLoss_nonneg _ _ _ _ _) hmonoR (2 * q)
    have hE : (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m) ≤
        4 * rootedWordLoss (2 * q) (2 * q * nmax) Δ I r ^ (2 * q) * (d : ℝ) *
          ∏ t, ((d : ℝ) ^ ((twiceExponent (σ (w t)) : ℝ) / 2) *
            geometricWeight γ (σ (w t)) (T (w t)) (W (w t))) := by
      refine hGW.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) hd0) hprod0
    calc (∏ t, c (w t)) * (∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m)
        ≤ |∏ t, c (w t)| * (∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hE0
      _ = (∏ t, |c (w t)|) * (∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun t => (σ (w t)).matrix v)).prod.trace ∂gaussianSample d m) := by
          rw [Finset.abs_prod]
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (Finset.prod_nonneg (fun t _ => abs_nonneg _))
  -- expand the trace moment into word moments
  rw [HorizontalChainMoments.integral_finite_sum_trace_pow_eq_words c (fun j v => (σ j).matrix v)
    (fun j => (σ j).matrix_isPolyFn) (2 * q)]
  refine (Finset.sum_le_sum fun w _ => hword w).trans (le_of_eq ?_)
  rw [Fintype.sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [Finset.prod_mul_distrib]
  ring


end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end

/-! ## `word_branch_mass` -/

section

open Matrix MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted
open OriginalEstimatesProof PatternExpansion

/-- The complete dimension and branching weight of a shape. -/
noncomputable def geometricMass (d : ℕ) (γ : ℝ) (σ : BipartiteShape)
    (T : Traversal σ) (W : BranchWeights T) : ℝ :=
  (d : ℝ) ^ ((twiceExponent σ : ℝ) / 2) * geometricWeight γ σ T W

theorem geometricMass_eq_shapeWeight_mul_factor (d : ℕ) (γ : ℝ) (σ : BipartiteShape)
    (T : Traversal σ) (W : BranchWeights T) :
    geometricMass d γ σ T W = shapeWeight d γ σ * W.factor := by
  unfold geometricMass geometricWeight shapeWeight
  ring

theorem geometricMass_nonneg (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (σ : BipartiteShape)
    (T : Traversal σ) (W : BranchWeights T) : 0 ≤ geometricMass d γ σ T W :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (geometricWeight_nonneg hγ σ T W)

/-- A uniform bound on the branching factor converts an existing traversal-free
mass estimate without changing its coefficients or taking further absolute values. -/
theorem sum_geometricMass_le_of_factor_le {J : Type*} [Fintype J] {d : ℕ} {γ F Q : ℝ}
    (hγ : 0 ≤ γ) (σ : J → BipartiteShape) (T : ∀ j, Traversal (σ j))
    (W : ∀ j, BranchWeights (T j)) (a : J → ℝ) (hF : 0 ≤ F)
    (hfactor : ∀ j, ((W j).factor : ℝ) ≤ F)
    (hmass : ∑ j, |a j| * shapeWeight d γ (σ j) ≤ Q) :
    ∑ j, |a j| * geometricMass d γ (σ j) (T j) (W j) ≤ F * Q := by
  simp_rw [geometricMass_eq_shapeWeight_mul_factor]
  calc
    _ ≤ ∑ j, |a j| * (shapeWeight d γ (σ j) * F) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hfactor j) (shapeWeight_nonneg d hγ _)) (abs_nonneg _)
    _ = F * ∑ j, |a j| * shapeWeight d γ (σ j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ F * Q := mul_le_mul_of_nonneg_left hmass hF

/-- Local pattern or wrap expansions inherit a source's branching mass with only
the factor for the vertices actually changed by the expansion. -/
theorem sum_geometricMass_le_of_source_factor {J : Type*} [Fintype J] {d : ℕ} {γ C F : ℝ}
    (hγ : 0 ≤ γ) (τ : BipartiteShape) (U : Traversal τ) (V : BranchWeights U)
    (σ : J → BipartiteShape) (T : ∀ j, Traversal (σ j)) (W : ∀ j, BranchWeights (T j))
    (a : J → ℝ) (hF : 0 ≤ F) (hfactor : ∀ j, ((W j).factor : ℝ) ≤ F * V.factor)
    (hmass : ∑ j, |a j| * shapeWeight d γ (σ j) ≤ C * shapeWeight d γ τ) :
    ∑ j, |a j| * geometricMass d γ (σ j) (T j) (W j) ≤
      (F * C) * geometricMass d γ τ U V := by
  have h := sum_geometricMass_le_of_factor_le hγ σ T W a
    (mul_nonneg hF (Nat.cast_nonneg _)) hfactor hmass
  rw [geometricMass_eq_shapeWeight_mul_factor]
  convert h using 1
  ring

/-- Weighted mass estimates of the individual source expansions sum with the
original coefficient mass, without a union bound over source shapes. -/
theorem sum_sigma_geometricMass_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {d : ℕ} {γ Q R : ℝ}
    (σ : Sigma α → BipartiteShape) (T : ∀ j, Traversal (σ j))
    (W : ∀ j, BranchWeights (T j)) (a : Sigma α → ℝ) (c w : ι → ℝ)
    (hQ : 0 ≤ Q)
    (hlocal : ∀ i, ∑ j : α i, |a ⟨i, j⟩| * geometricMass d γ (σ ⟨i, j⟩) (T ⟨i, j⟩)
      (W ⟨i, j⟩) ≤ Q * w i)
    (hmass : ∑ i, |c i| * w i ≤ R) :
    ∑ j, |c j.1 * a j| * geometricMass d γ (σ j) (T j) (W j) ≤ Q * R := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ i, |c i| * ∑ j : α i, |a ⟨i, j⟩| * geometricMass d γ (σ ⟨i, j⟩)
        (T ⟨i, j⟩) (W ⟨i, j⟩) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul, mul_assoc]
    _ ≤ ∑ i, |c i| * (Q * w i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlocal i) (abs_nonneg _)
    _ = Q * ∑ i, |c i| * w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ Q * R := mul_le_mul_of_nonneg_left hmass hQ

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end

/-! ## `word_family_weight` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted
open PatternExpansion

noncomputable def BranchWeights.freeTerm {τ : FramedShape} {T : Traversal τ.toShape}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀x,activeDegree τ.toShape x≤Δ) :
    ∀j,BranchWeights (freeTermTraversal τ T j)
  | .inl j => W.term hdeg j.1 j.2
  | .inr true => W
  | .inr false => W.transpose

theorem BranchWeights.factor_freeTerm_le {τ : FramedShape} {T : Traversal τ.toShape}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀x,activeDegree τ.toShape x≤Δ) (j : FreeTerm τ) :
    (W.freeTerm hdeg j).factor≤ W.factor*(Δ+4).factorial^5 := by
  match j with
  | .inl j => exact W.factor_term_le hdeg j.1 j.2
  | .inr true => exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos _) _)
  | .inr false => exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos _) _)

noncomputable def BranchWeights.wrapTerm {τ : FramedShape} {T : Traversal τ.toShape}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀x,activeDegree τ.toShape x≤Δ) (k : ℕ) :
    ∀j,BranchWeights (wrapTermTraversal τ T k j)
  | .inl j => (W.stem hdeg (k+1)).term
      (FramedShape.activeDegree_stem_le (k+1) τ hdeg) j.1 j.2
  | .inr none => W.stem hdeg (k+1)
  | .inr (some true) => W.stem hdeg k
  | .inr (some false) => (W.stem hdeg k).transpose

theorem BranchWeights.factor_wrapTerm_le {τ : FramedShape} {T : Traversal τ.toShape}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀x,activeDegree τ.toShape x≤Δ) (k : ℕ)
    (j : WrapTerm τ k) :
    (W.wrapTerm hdeg k j).factor≤ W.factor*(max (Δ+1) 4+4).factorial^7 := by
  let D:=max (Δ+1) 4
  have hfac : D.factorial≤(D+4).factorial := Nat.factorial_le (by omega)
  have h2 : D.factorial^2≤(D+4).factorial^2 := Nat.pow_le_pow_left hfac 2
  have h7 : D.factorial^2≤(D+4).factorial^7 :=
    h2.trans (Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega))
  have hs (n : ℕ) : (W.stem hdeg n).factor≤ W.factor*(D+4).factorial^7 :=
    (W.factor_stem_le hdeg n).trans (Nat.mul_le_mul_left _ h7)
  match j with
  | .inl j =>
    apply ((W.stem hdeg (k+1)).factor_term_le
      (FramedShape.activeDegree_stem_le (k+1) τ hdeg) j.1 j.2).trans
    calc (W.stem hdeg (k+1)).factor*(D+4).factorial^5
        ≤ (W.factor*D.factorial^2)*(D+4).factorial^5 :=
          Nat.mul_le_mul_right _ (W.factor_stem_le hdeg (k+1))
      _ ≤ (W.factor*(D+4).factorial^2)*(D+4).factorial^5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ = _ := by rw [mul_assoc,← pow_add]
  | .inr none => exact hs (k+1)
  | .inr (some true) => exact hs k
  | .inr (some false) => exact hs k

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end

/-! ## `word_uniform_loss` -/

section

/-!
# Uniform word-loss estimates

At a fixed trace order and logarithmic shape size, the word-counting losses are
subpolynomial in the dimension. The threshold is independent of the source family.
-/
open Matrix MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof PatternExpansion JacobiKernel CompressedLiftGram

theorem eventually_wordLoss_le_and_rootedWordLoss_le_geometricMass (Δ I r q p : ℕ) (hq : 1 ≤ q)
    (A B C : ℝ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧
      wordLoss (2 * q) (2 * q * max 1 ⌊A * Real.log d + B⌋₊) Δ I ≤ Real.sqrt d / 2 ∧
      4 * rootedWordLoss (2 * q) (2 * q * max 1 ⌊A * Real.log d + B⌋₊) Δ I r ^ (2 * q) *
        (|C| * (Real.log d + 1) ^ p) ^ (2 * q) ≤
          (d : ℝ) ^ g := by
  obtain ⟨C1, hC10, hC1⟩ := rootedWordLoss_le_poly (2 * q) Δ I r
  obtain ⟨C0, hC00, hC0'⟩ := rootedWordLoss_le_poly (2 * q) Δ I 0
  have hC0 : ∀ n : ℕ, 1 ≤ n → wordLoss (2 * q) n Δ I ≤ C0 * (n : ℝ) ^ (4 * Δ + 2) :=
    fun n hn => by simpa [rootedWordLoss] using hC0' n hn
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 4 * Δ + 2 + 2 * r := ⟨_, rfl⟩
  rw [← hD] at hC1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * q * D + 2 * q * p := ⟨_, rfl⟩
  have hDN : 4 * Δ + 2 + 1 ≤ N + 1 := by
    have h : D ≤ 2 * q * D := Nat.le_mul_of_pos_left D (by omega)
    omega
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min g (1 / 2) / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos (lt_min hg (by norm_num)) (by positivity)
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = 1 + |A| / ε + |B| := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 1 / ε + 1 := ⟨_, rfl⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
    eventually_const_le_rpow (2 * C0 * (2 * (q : ℝ) * K1) ^ (4 * Δ + 2)) hε0,
    eventually_const_le_rpow (4 * C1 ^ (2 * q) * (2 * (q : ℝ) * K1) ^ (2 * q * D) *
      (|C|) ^ (2 * q) * K2 ^ (2 * q * p)) hε0]
    with d hd1 hd2 hd3
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (d : ℝ) ^ ε := ⟨_, rfl⟩
  rw [← hy] at hd2 hd3
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact Real.one_le_rpow hx1 hε0.le
  have hy0 : 0 ≤ y := by linarith
  have hyN : y ^ (N + 1) = (d : ℝ) ^ (min g (1 / 2)) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, hε]
    congr 1
    push_cast
    exact div_mul_cancel₀ _ (by positivity)
  have hyg : y ^ (N + 1) ≤ (d : ℝ) ^ g := by
    rw [hyN]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (min_le_left _ _)
  have hys : y ^ (N + 1) ≤ Real.sqrt d := by
    rw [hyN, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (min_le_right _ _)
  -- the logarithm is below `y / ε`
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hlog : Real.log d ≤ y / ε := by
    rw [hy]
    exact Real.log_le_rpow_div hx0.le hε0
  have hlog1 : Real.log d + 1 ≤ K2 * y := by
    rw [hK2]
    calc Real.log d + 1 ≤ y / ε + y := by linarith
      _ = (1 / ε + 1) * y := by ring
  -- the size bound is below `K1 y`
  have hnmax : ((max 1 ⌊A * Real.log d + B⌋₊ : ℕ) : ℝ) ≤ K1 * y := by
    have hfl : ((⌊A * Real.log d + B⌋₊ : ℕ) : ℝ) ≤ |A| * Real.log d + |B| := by
      rcases le_or_gt 0 (A * Real.log d + B) with h | h
      · refine (Nat.floor_le h).trans ?_
        have h1 : A * Real.log d ≤ |A| * Real.log d :=
          mul_le_mul_of_nonneg_right (le_abs_self A) hlog0
        have h2 := le_abs_self B
        linarith
      · rw [Nat.floor_of_nonpos h.le, Nat.cast_zero]
        exact add_nonneg (mul_nonneg (abs_nonneg A) hlog0) (abs_nonneg B)
    have h1 : ((max 1 ⌊A * Real.log d + B⌋₊ : ℕ) : ℝ) ≤ 1 + |A| * Real.log d + |B| := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (by linarith)
    have h2 : |A| * Real.log d ≤ |A| / ε * y := by
      calc |A| * Real.log d ≤ |A| * (y / ε) := mul_le_mul_of_nonneg_left hlog (abs_nonneg A)
        _ = |A| / ε * y := by ring
    have h3 : |B| ≤ |B| * y := le_mul_of_one_le_right (abs_nonneg B) hy1
    rw [hK1]
    calc ((max 1 ⌊A * Real.log d + B⌋₊ : ℕ) : ℝ) ≤ 1 + |A| * Real.log d + |B| := h1
      _ ≤ y + |A| / ε * y + |B| * y := by linarith
      _ = (1 + |A| / ε + |B|) * y := by ring
  set n := 2 * q * max 1 ⌊A * Real.log d + B⌋₊ with hn
  have hn1 : 1 ≤ n := by
    calc 1 = 1 * 1 := rfl
      _ ≤ 2 * q * max 1 ⌊A * Real.log d + B⌋₊ := Nat.mul_le_mul (by omega) (le_max_left _ _)
  have hnK : (n : ℝ) ≤ 2 * (q : ℝ) * K1 * y := by
    have h1 : (n : ℝ) = 2 * (q : ℝ) * ((max 1 ⌊A * Real.log d + B⌋₊ : ℕ) : ℝ) := by
      rw [hn, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [h1, mul_assoc (2 * (q : ℝ)) K1 y]
    exact mul_le_mul_of_nonneg_left hnmax (by positivity)
  refine ⟨hd1, ?_, ?_⟩
  · -- the word loss
    have h1 : wordLoss (2 * q) n Δ I ≤ C0 * (2 * (q : ℝ) * K1 * y) ^ (4 * Δ + 2) :=
      (hC0 n hn1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnK _) hC00)
    have h2 : 2 * (C0 * (2 * (q : ℝ) * K1 * y) ^ (4 * Δ + 2)) ≤ y ^ (N + 1) := by
      calc 2 * (C0 * (2 * (q : ℝ) * K1 * y) ^ (4 * Δ + 2))
          = (2 * C0 * (2 * (q : ℝ) * K1) ^ (4 * Δ + 2)) * y ^ (4 * Δ + 2) := by ring
        _ ≤ y * y ^ (4 * Δ + 2) := mul_le_mul_of_nonneg_right hd2 (pow_nonneg hy0 _)
        _ = y ^ (4 * Δ + 2 + 1) := by ring
        _ ≤ y ^ (N + 1) := pow_le_pow_right₀ hy1 hDN
    linarith
  · -- the rooted loss and the polylogarithmic mass factor
    have hR0 := rootedWordLoss_nonneg (2 * q) n Δ I r
    have hR : rootedWordLoss (2 * q) n Δ I r ≤ C1 * (2 * (q : ℝ) * K1 * y) ^ D :=
      (hC1 n hn1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnK _) hC10)
    have hP0 : 0 ≤ |C| :=
      abs_nonneg C
    have hL0 : 0 ≤ |C| * (Real.log d + 1) ^ p :=
      mul_nonneg hP0 (pow_nonneg (by linarith) _)
    have hL : |C| * (Real.log d + 1) ^ p ≤
        |C| * (K2 * y) ^ p :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlog1 p) hP0
    calc 4 * rootedWordLoss (2 * q) n Δ I r ^ (2 * q) *
          (|C| * (Real.log d + 1) ^ p) ^ (2 * q)
        ≤ 4 * (C1 * (2 * (q : ℝ) * K1 * y) ^ D) ^ (2 * q) *
          (|C| * (K2 * y) ^ p) ^ (2 * q) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hR _) (by norm_num))
            (pow_le_pow_left₀ hL0 hL _) (pow_nonneg hL0 _)
            (mul_nonneg (by norm_num) (pow_nonneg (hR0.trans hR) _))
      _ = (4 * C1 ^ (2 * q) * (2 * (q : ℝ) * K1) ^ (2 * q * D) *
            (|C|) ^ (2 * q) * K2 ^ (2 * q * p)) * y ^ N := by
          rw [hN]
          ring
      _ ≤ y * y ^ N := mul_le_mul_of_nonneg_right hd3 (pow_nonneg hy0 _)
      _ = y ^ (N + 1) := by ring
      _ ≤ (d : ℝ) ^ g := hyg

end EllipsoidFitting.Graph.GeometricWord

end

/-! ## `word_trace_events` -/

section

open Matrix MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof PatternExpansion JacobiKernel CompressedLiftGram

/-- A family-dependent positive scale cancels between the moment mass and the radius. -/
theorem markov_bound_le_rpow_scaled {x Q M P S a c b g : ℝ} {q k : ℕ}
    (hx : 1 ≤ x) (hS : 0 < S) (hM0 : 0 ≤ M)
    (hM : M ≤ S * (P * x ^ (-a))) (hQP : 4 * Q ^ (2 * q) * P ^ (2 * q) ≤ x ^ g)
    (hg : g = 2 * (q : ℝ) * (a - c) - k - 1 - b) :
    x ^ k * (4 * Q ^ (2 * q) * x * M ^ (2 * q)) / (S * x ^ (-c)) ^ (2 * q) ≤
      x ^ (-b) := by
  have hnorm : M / S ≤ P * x ^ (-a) := (div_le_iff₀ hS).mpr (by linarith)
  have h := markov_bound_le_rpow hx (div_nonneg hM0 hS.le) hnorm hQP hg
  convert h using 1
  simp only [mul_pow , div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- The probability argument depends only on a geometric trace bound. This interface
also accepts sharper traversal weights than the exceptional-count weight. -/
theorem eventually_qf_failure_le_of_geometric_trace_bound (Δ I r q p : ℕ)
    (hq : 1 ≤ q) (A B C a c b : ℝ) (hb : b < 2 * (q : ℝ) * (a - c) - 1) :
    ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧
      wordLoss (2 * q) (2 * q * max 1 ⌊A * Real.log d + B⌋₊) Δ I ≤ Real.sqrt d / 2 ∧
      ∀ (m : ℕ) (X : (Fin m → Fin d → ℝ) → Mat d) (M S : ℝ), 0 < S → 0 ≤ M →
        (∀ v, (X v).IsSymm) → (∀ i j, IsPolyFn (fun v => X v i j)) →
        (∫ v, ((X v) ^ (2 * q)).trace ∂gaussianSample d m) ≤
          4 * rootedWordLoss (2 * q) (2 * q * max 1 ⌊A * Real.log d + B⌋₊) Δ I r ^ (2 * q) *
            (d : ℝ) * M ^ (2 * q) →
        M ≤ S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a)) →
        gaussianSample d m {v | ¬QFBound (X v) (S * (d : ℝ) ^ (-c))} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-b)) := by
  filter_upwards [eventually_wordLoss_le_and_rootedWordLoss_le_geometricMass Δ I r q p hq A B C
    (g := 2 * (q : ℝ) * (a - c) - 1 - b) (by linarith)] with d hd
  obtain ⟨hd1, hQ, hcore⟩ := hd
  refine ⟨hd1, hQ, ?_⟩
  intro m X M S hS hM0 hsymm hpoly htrace hmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hρ : (0 : ℝ) < S * (d : ℝ) ^ (-c) := mul_pos hS (Real.rpow_pos_of_pos hx0 _)
  refine (measure_not_qfBound_le_trace_moment X hsymm hpoly q (by omega) hρ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (div_le_div_of_nonneg_right htrace (pow_pos hρ _).le).trans ?_
  have h := markov_bound_le_rpow_scaled (k := 0) (c := c) (b := b) hx1 hS hM0
    (hmass.trans (by gcongr; exact le_abs_self C)) hcore
    (by simp only [Nat.cast_zero, sub_zero])
  rwa [pow_zero, one_mul] at h

/-- The analogous interface for Frobenius events, with its additional dimensional loss. -/
theorem eventually_frob_failure_le_of_geometric_trace_bound (Δ I r q p : ℕ)
    (hq : 1 ≤ q) (A B C a c b : ℝ) (hb : b < (q : ℝ) * (2 * (a - c) - 1)) :
    ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧
      wordLoss (2 * q) (2 * q * max 1 ⌊A * Real.log d + B⌋₊) Δ I ≤ Real.sqrt d / 2 ∧
      ∀ (m : ℕ) (X : (Fin m → Fin d → ℝ) → Mat d) (M S : ℝ), 0 < S → 0 ≤ M →
        (∀ v, (X v).IsSymm) → (∀ i j, IsPolyFn (fun v => X v i j)) →
        (∫ v, ((X v) ^ (2 * q)).trace ∂gaussianSample d m) ≤
          4 * rootedWordLoss (2 * q) (2 * q * max 1 ⌊A * Real.log d + B⌋₊) Δ I r ^ (2 * q) *
            (d : ℝ) * M ^ (2 * q) →
        M ≤ S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a)) →
        gaussianSample d m {v | ¬frobInner (X v) (X v) ≤ (S * (d : ℝ) ^ (-c)) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-b)) := by
  filter_upwards [eventually_wordLoss_le_and_rootedWordLoss_le_geometricMass Δ I r q p hq A B C
    (g := (q : ℝ) * (2 * (a - c) - 1) - b) (by linarith)] with d hd
  obtain ⟨hd1, hQ, hcore⟩ := hd
  refine ⟨hd1, hQ, ?_⟩
  intro m X M S hS hM0 hsymm hpoly htrace hmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hρ : (0 : ℝ) < S * (d : ℝ) ^ (-c) := mul_pos hS (Real.rpow_pos_of_pos hx0 _)
  refine (measure_not_frob_le_trace_moment X hsymm hpoly q (by omega) hρ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left htrace (pow_nonneg (Nat.cast_nonneg _) _)) (pow_pos hρ _).le).trans ?_
  exact markov_bound_le_rpow_scaled hx1 hS hM0
    (hmass.trans (by gcongr; exact le_abs_self C)) hcore
    (by rw [Nat.cast_sub hq, Nat.cast_one]; ring)

end EllipsoidFitting.Graph.GeometricWord

end

/-! ## `word_branch_events` -/

section

open Matrix MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted
open OriginalEstimatesProof PatternExpansion JacobiKernel CompressedLiftGram

/-- Weighted branching costs enter the mass without any uniform exception-count bound.
The source-dependent positive scale is quantified after the dimension threshold. -/
theorem eventually_combination_qf_failure_le_scaled (Δ I r q p : ℕ) (hq : 1 ≤ q) (A B C a c b : ℝ)
    (hb : b < 2 * (q : ℝ) * (a - c) - 1) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ {J : Type} [Fintype J] (σ : J → BipartiteShape)
        (T : ∀ j, Traversal (σ j)) (W : ∀ j, BranchWeights (T j)) (w : J → ℝ) (S : ℝ), 0 < S →
        (∀ v : Fin m → Fin d → ℝ, (∑ j, w j • (σ j).matrix v).IsSymm) →
        (∀ j, w j ≠ 0 → Admissible (σ j)) → (∀ j x, activeDegree (σ j) x ≤ Δ) →
        (∀ j s t, (σ j).index s t ≤ I) →
        (∀ j, (((σ j).squares + (σ j).circles : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ j, (T j).roots.card ≤ r) →
        ∑ j, |w j| * ((d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) *
          geometricWeight γ (σ j) (T j) (W j)) ≤ S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a)) →
        gaussianSample d m {v | ¬QFBound (∑ j, w j • (σ j).matrix v) (S * (d : ℝ) ^ (-c))} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-b)) := by
  filter_upwards [eventually_qf_failure_le_of_geometric_trace_bound Δ I r q p hq A B C a c b hb]
    with d hd
  intro m γ hcal hγ hγ1 J _ σ T W w S hS hsymm hadm hdeg hidx hsize hroots hmass
  have hsize' : ∀ j, (σ j).squares + (σ j).circles ≤ max 1 ⌊A * Real.log d + B⌋₊ :=
    fun j => le_max_of_le_right (Nat.le_floor (hsize j))
  refine hd.2.2 m (fun v => ∑ j, w j • (σ j).matrix v) _ S hS ?_ hsymm
    (combination_entry_isPolyFn σ w) ?_ hmass
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
        (geometricWeight_nonneg (by linarith) (σ j) (T j) (W j)))
  · exact integral_trace_combination_pow_le σ T W w q hq hadm hdeg hidx hsize' hroots
      hcal hγ (by linarith) (by have := hd.1; omega) hd.2.1

/-- Weighted branching costs enter the mass without any uniform exception-count bound.
The source-dependent positive scale is quantified after the dimension threshold. -/
theorem eventually_combination_frob_failure_le_scaled (Δ I r q p : ℕ) (hq : 1 ≤ q) (A B C a c b : ℝ)
    (hb : b < (q : ℝ) * (2 * (a - c) - 1)) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ {J : Type} [Fintype J] (σ : J → BipartiteShape)
        (T : ∀ j, Traversal (σ j)) (W : ∀ j, BranchWeights (T j)) (w : J → ℝ) (S : ℝ), 0 < S →
        (∀ v : Fin m → Fin d → ℝ, (∑ j, w j • (σ j).matrix v).IsSymm) →
        (∀ j, w j ≠ 0 → Admissible (σ j)) → (∀ j x, activeDegree (σ j) x ≤ Δ) →
        (∀ j s t, (σ j).index s t ≤ I) →
        (∀ j, (((σ j).squares + (σ j).circles : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ j, (T j).roots.card ≤ r) →
        ∑ j, |w j| * ((d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) *
          geometricWeight γ (σ j) (T j) (W j)) ≤ S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-a)) →
        gaussianSample d m {v | ¬frobInner (∑ j, w j • (σ j).matrix v) (∑ j, w j • (σ j).matrix v) ≤ (S * (d : ℝ) ^ (-c)) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-b)) := by
  filter_upwards [eventually_frob_failure_le_of_geometric_trace_bound Δ I r q p hq A B C a c b hb]
    with d hd
  intro m γ hcal hγ hγ1 J _ σ T W w S hS hsymm hadm hdeg hidx hsize hroots hmass
  have hsize' : ∀ j, (σ j).squares + (σ j).circles ≤ max 1 ⌊A * Real.log d + B⌋₊ :=
    fun j => le_max_of_le_right (Nat.le_floor (hsize j))
  refine hd.2.2 m (fun v => ∑ j, w j • (σ j).matrix v) _ S hS ?_ hsymm
    (combination_entry_isPolyFn σ w) ?_ hmass
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
        (geometricWeight_nonneg (by linarith) (σ j) (T j) (W j)))
  · exact integral_trace_combination_pow_le σ T W w q hq hadm hdeg hidx hsize' hroots
      hcal hγ (by linarith) (by have := hd.1; omega) hd.2.1

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end
