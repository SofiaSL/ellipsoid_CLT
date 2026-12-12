import proof.family_events
import proof.geometric.word_branch_events
import proof.jacobi_kernel_events

/-!
# Word family kernel

This module collects the following parts, each in its own section:

- `word_family_kernel_events`
- `word_family_kernel_bound`
-/

/-! ## `word_family_kernel_events` -/

section

open Matrix MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted
open OriginalEstimatesProof PatternExpansion JacobiKernel CompressedLiftGram

theorem eventually_sigma_combination_frob_failure_le (Δ I r : ℕ) (A B A₀ B₀ C M F : ℝ)
    (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Fintype (α i)]
        {X : (Fin m → Fin d → ℝ) → Mat d} {Xi : ι → (Fin m → Fin d → ℝ) → Mat d}
        (σ : Sigma α → BipartiteShape) (T : ∀ j, Traversal (σ j))
        (W : ∀ j, BranchWeights (T j)) (a : Sigma α → ℝ)
        (c w n f : ι → ℝ) (S : ℝ), 0 < S →
        (∀ v, X v = ∑ i, c i • Xi i v) →
        (∀ i v, Xi i v = ∑ j : α i, a ⟨i, j⟩ • (σ ⟨i, j⟩).matrix v) → (∀ v, (X v).IsSymm) →
        (∀ j, a j ≠ 0 → Admissible (σ j)) → (∀ j x, activeDegree (σ j) x ≤ Δ) →
        (∀ j s t, (σ j).index s t ≤ I) →
        (∀ j, (((σ j).squares + (σ j).circles : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ j, ((W j).factor : ℝ) ≤ F * f j.1) → (∀ j, (T j).roots.card ≤ r) →
        (∀ i, 0 ≤ n i) → (∀ i, n i ≤ A₀ * Real.log d + B₀) →
        (∀ i, C * (n i + 1) ≤ d → ∑ j : α i, |a ⟨i, j⟩| * shapeWeight d γ (σ ⟨i, j⟩) ≤
          C * (n i + 1) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ) * w i) →
        (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (w i * f i) ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) →
        gaussianSample d m {v | ¬frobInner (X v) (X v) ≤ (S * (d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |A₀| + |B₀| + 1 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  filter_upwards [eventually_combination_frob_failure_le_scaled Δ I r 128 3 (by norm_num) A B
      (F * C * L ^ 3 * M) 1 (15 / 32) 5 (by norm_num), eventually_mul_log_add_one_le (C * L),
    Filter.eventually_ge_atTop 1] with d hL1 hdC hd1
  intro m γ hcal hγ hγ1 ι _ α _ X Xi σ T W a c w n f S hS hX hXi hsymm hadm hdeg hidx hsize hfactor hroots
    hn0 hn hrel hw hf hmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hcomb : ∀ v, X v = ∑ j, (c j.1 * a j) • (σ j).matrix v := fun v => by
    rw [hX v, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hXi i v, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul]
  simp only [hcomb]
  rw [show (-15 / 32 : ℝ) = -(15 / 32) by norm_num]
  refine hL1 m γ hcal hγ hγ1 σ T W (fun j => c j.1 * a j) S hS (fun v => by rw [← hcomb v]; exact hsymm v)
    (fun j hj => hadm j (right_ne_zero_of_mul hj)) hdeg hidx hsize hroots ?_
  have hnL : ∀ i, n i + 1 ≤ L * (Real.log d + 1) := by
    intro i
    have h1 : A₀ * Real.log d ≤ |A₀| * Real.log d :=
      mul_le_mul_of_nonneg_right (le_abs_self A₀) hlog0
    have h2 : 0 ≤ |A₀| := abs_nonneg A₀
    have h3 : 0 ≤ |B₀| * Real.log d := mul_nonneg (abs_nonneg B₀) hlog0
    rw [hL]
    nlinarith [hn i, le_abs_self B₀]
  have hr0 : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hlL : 0 ≤ L * (Real.log d + 1) := mul_nonneg hL0 (by linarith)
  have hQ0 : 0 ≤ C * (L * (Real.log d + 1)) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg hC (pow_nonneg hlL 3)) hr0
  have hper : ∀ i, ∑ j : α i, |a ⟨i, j⟩| * shapeWeight d γ (σ ⟨i, j⟩) ≤
      (C * (L * (Real.log d + 1)) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ)) * w i := by
    intro i
    have hCd : C * (n i + 1) ≤ d :=
      calc C * (n i + 1) ≤ C * (L * (Real.log d + 1)) := mul_le_mul_of_nonneg_left (hnL i) hC
        _ = C * L * (Real.log d + 1) := by ring
        _ ≤ d := hdC
    have hp : (n i + 1) ^ 3 ≤ (L * (Real.log d + 1)) ^ 3 :=
      pow_le_pow_left₀ (by linarith [hn0 i]) (hnL i) 3
    exact (hrel i hCd).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) hr0) (hw i))
  have hper' : ∀ i, ∑ j : α i, |a ⟨i, j⟩| * geometricMass d γ (σ ⟨i, j⟩)
      (T ⟨i, j⟩) (W ⟨i, j⟩) ≤
      (F * (C * (L * (Real.log d + 1)) ^ 3 * (d : ℝ) ^ (-1 / 2 : ℝ))) * (w i * f i) := by
    intro i
    have h := sum_geometricMass_le_of_factor_le (by linarith : 0 ≤ γ)
      (fun j : α i => σ ⟨i, j⟩) (fun j => T ⟨i, j⟩) (fun j => W ⟨i, j⟩)
      (fun j => a ⟨i, j⟩) (mul_nonneg hF (hf i)) (fun j => hfactor ⟨i, j⟩) (hper i)
    convert h using 1
    ring
  have hsum := sum_sigma_geometricMass_le σ T W a c (fun i => w i * f i)
    (mul_nonneg hF hQ0) hper' hmass
  refine hsum.trans_eq ?_
  have hd12 : (d : ℝ) ^ (-1 / 2 : ℝ) * (d : ℝ) ^ (-1 / 2 : ℝ) = (d : ℝ) ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hx0]
    norm_num
  rw [← hd12]
  ring

theorem eventually_familyWrap_seedForcing_frob_failure_le (Δ I r : ℕ) (A B M F : ℝ) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (W : ∀ i (j : FreeTerm (τ i)), BranchWeights (freeTermTraversal (τ i) (T i) j))
        (c f : ι → ℝ) (S : ℝ), 0 < S →
        (∀ i, Admissible (τ i).toShape) →
        (∀ i t, (τ i).toShape.index t (τ i).toShape.left = 1 →
          (τ i).toShape.index t (τ i).toShape.right = 1 →
          ∃ u, u ≠ t ∧ ((τ i).toShape.index u (τ i).toShape.left ≠ 0 ∨
            (τ i).toShape.index u (τ i).toShape.right ≠ 0)) →
        (∀ i (π : Pattern (τ i).toShape) (b : Fin 4 → Bool), TermValid _ π b →
          (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (τ i).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i j, ((W i j).factor : ℝ) ≤ F * f i) → (∀ i, (T i).roots.card ≤ r) →
        (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) →
        gaussianSample d m {v | ¬frobInner (seedForcing v γ (familyWrap v τ c))
            (seedForcing v γ (familyWrap v τ c)) ≤ (S * (d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨Cf, hCf0, hCf⟩ := freeTerm_mass_le I
  filter_upwards [eventually_sigma_combination_frob_failure_le (Δ + 4) (I + 4) (r + 8) A
    (B + 3) A B Cf M F hCf0.le hF] with d hd
  intro m γ hcal hγ hγ1 ι _ τ T W c f S hS hadm hroot hterm hdeg hidx hsize hfactor hroots hf hmass
  have hγ0 : 0 ≤ γ := by linarith
  refine hd m γ hcal hγ hγ1 (α := fun i => FreeTerm (τ i)) (fun j => freeTermShape (τ j.1) j.2)
    (fun j => freeTermTraversal (τ j.1) (T j.1) j.2) (fun j => W j.1 j.2) (fun j => freeTermCoeff (τ j.1) d m γ j.2)
    c (fun i => shapeWeight d γ (τ i).toShape)
    (fun i => (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ)) f S hS
    (fun v => seedForcing_familyWrap v γ τ c) (fun i v => seedForcing_framedWrap_eq v (τ i) γ)
    (fun v => seedForcing_isSymm v γ (familyWrap_isSymm v τ c)) ?_ ?_ ?_ ?_ ?_ ?_
    (fun i => Nat.cast_nonneg _) hsize
    (fun i hCd => hCf (τ i) _ (hadm i) (hroot i) (hidx i) le_rfl hcal hγ hγ1 hCd)
    (fun i => shapeWeight_nonneg d hγ0 _) hf hmass
  · intro j hj
    exact freeTermShape_admissible (τ j.1) (hadm j.1) (hterm j.1) j.2 hj
  · rintro ⟨i, (p | _ | _)⟩ x
    · exact termShape_activeDegree_le _ (hdeg i) p.1 p.2 x
    · exact ((activeDegree_transpose (τ i).toShape x).trans_le (hdeg i x)).trans (by omega)
    · exact (hdeg i x).trans (by omega)
  · rintro ⟨i, (p | _ | _)⟩ s t
    · exact termShape_index_le _ (hidx i) p.1 p.2 s t
    · exact (hidx i s t).trans (by omega)
    · exact (hidx i s t).trans (by omega)
  · rintro ⟨i, (p | _ | _)⟩
    · exact termShape_size_le_of_le (τ i).toShape (hsize i) p.1 p.2
    · exact (hsize i).trans (by linarith)
    · exact (hsize i).trans (by linarith)
  · intro j
    exact hfactor j.1 j.2
  · intro j
    exact (freeTermTraversal_roots_card_le (τ j.1) (T j.1) j.2).trans
      (Nat.add_le_add_right (hroots j.1) 8)

theorem eventually_familyWrap_mpForcing_frob_failure_le (Δ I r : ℕ) (A B M F κ : ℝ) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, (K : ℝ) ≤ κ * Real.log d → ∀ k < K,
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (W : ∀ i (j : WrapTerm (τ i) k), BranchWeights (wrapTermTraversal (τ i) (T i) k j))
        (c f : ι → ℝ) (S : ℝ), 0 < S →
        (∀ i, Admissible (τ i).toShape) →
        (∀ i (π : Pattern (FramedShape.stem (k + 1) (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (FramedShape.stem (k + 1) (τ i)).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i j, ((W i j).factor : ℝ) ≤ F * f i) → (∀ i, (T i).roots.card ≤ r) →
        (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) →
        gaussianSample d m {v | ¬frobInner (mpForcing v γ (familyWrap v τ c) k)
            (mpForcing v γ (familyWrap v τ c) k) ≤ (S * (d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2} ≤
          ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨Cw, hCw0, hCw⟩ := wrapTerm_mass_le I
  filter_upwards [eventually_sigma_combination_frob_failure_le (max (Δ + 1) 4 + 4) (max I 1 + 4)
    (r + 8) (A + 3 * κ) (B + 3) (A + κ) B Cw M F hCw0.le hF] with d hd
  intro m γ hcal hγ hγ1 K hK k hkK ι _ τ T W c f S hS hadm hstem hdeg hidx hsize hfactor hroots hf hmass
  have hγ0 : 0 < γ := by linarith
  have hk : (k : ℝ) + 1 ≤ κ * Real.log d := by
    have h : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hkK
    push_cast at h
    linarith
  have hn : ∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) + k ≤
      (A + κ) * Real.log d + B := fun i => by linarith [hsize i]
  refine hd m γ hcal hγ hγ1 (α := fun i => WrapTerm (τ i) k)
    (fun j => wrapTermShape (τ j.1) k j.2) (fun j => wrapTermTraversal (τ j.1) (T j.1) k j.2) (fun j => W j.1 j.2)
    (fun j => wrapTermCoeff (τ j.1) d m γ k j.2) c (fun i => shapeWeight d γ (τ i).toShape)
    (fun i => (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) + k) f S hS
    (fun v => mpForcing_familyWrap v γ τ c k) (fun i v => mpForcing_framedWrap_eq v (τ i) γ k)
    (fun v => mpForcing_isSymm v γ (familyWrap_isSymm v τ c) k) ?_ ?_ ?_ ?_ ?_ ?_
    (fun i => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hn ?_
    (fun i => shapeWeight_nonneg d hγ0.le _) hf hmass
  · intro j hj
    exact wrapTermShape_admissible (τ j.1) (hadm j.1) k (hstem j.1) j.2 hj
  · rintro ⟨i, (p | _ | _ | _)⟩ x
    · exact termShape_activeDegree_le _ (FramedShape.activeDegree_stem_le (k + 1) (τ i) (hdeg i))
        p.1 p.2 x
    · exact (FramedShape.activeDegree_stem_le (k + 1) (τ i) (hdeg i) x).trans (by omega)
    · exact ((activeDegree_transpose (FramedShape.stem k (τ i)).toShape x).trans_le
        (FramedShape.activeDegree_stem_le k (τ i) (hdeg i) x)).trans (by omega)
    · exact (FramedShape.activeDegree_stem_le k (τ i) (hdeg i) x).trans (by omega)
  · rintro ⟨i, (p | _ | _ | _)⟩ s t
    · exact termShape_index_le _ (FramedShape.index_stem_le (k + 1) (τ i) (hidx i)) p.1 p.2 s t
    · exact (FramedShape.index_stem_le (k + 1) (τ i) (hidx i) s t).trans (by omega)
    · exact (FramedShape.index_stem_le k (τ i) (hidx i) s t).trans (by omega)
    · exact (FramedShape.index_stem_le k (τ i) (hidx i) s t).trans (by omega)
  · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ κ * Real.log d + 1 := by
      push_cast
      linarith
    have hk0 : (k : ℝ) ≤ κ * Real.log d + 1 := by linarith
    rintro ⟨i, (p | _ | _ | _)⟩
    · have hst : (((FramedShape.stem (k + 1) (τ i)).toShape.squares +
          (FramedShape.stem (k + 1) (τ i)).toShape.circles : ℕ) : ℝ) ≤
          (A + 3 * κ) * Real.log d + B := by
        have h := hsize i
        rw [stem_squares_add_circles]
        push_cast at h ⊢
        linarith
      exact termShape_size_le_of_le _ hst p.1 p.2
    · exact stem_size_le (τ i) hk1 (hsize i)
    · exact stem_size_le (τ i) hk0 (hsize i)
    · exact stem_size_le (τ i) hk0 (hsize i)
  · intro j
    exact hfactor j.1 j.2
  · intro j
    exact (wrapTermTraversal_roots_card_le (τ j.1) (T j.1) k j.2).trans
      (Nat.add_le_add_right (hroots j.1) 8)
  · intro i hCd
    have hg1 : γ ^ ((k : ℝ) / 2) ≤ 1 := Real.rpow_le_one hγ0.le (by linarith) (by positivity)
    have h0 : 0 ≤ Cw * ((((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) + k + 1) ^ 3 :=
      mul_nonneg hCw0.le (pow_nonneg (by positivity) 3)
    exact (hCw (τ i) k _ (hadm i) (hidx i) le_rfl hcal hγ hγ1 hCd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h0 hg1)
        (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (shapeWeight_nonneg d hγ0.le _))

/-- Compatibility name for the shared oriented stem. -/
def orientedStem (τ : FramedShape) (k : ℕ) : Bool → BipartiteShape :=
  GeometricWord.orientedStem τ k

/-- Their traversals: the stem traversal of `T`, transposed for the second orientation. -/
noncomputable def orientedStemTraversal (τ : FramedShape) (T : Traversal τ.toShape)
    (k : ℕ) : ∀ b : Bool, Traversal (orientedStem τ k b) :=
  GeometricWord.orientedStemTraversal τ T k

private theorem sum_geometricMass_le_weightedCoefficients {ι J : Type*} [Fintype J]
    {d : ℕ} {γ F : ℝ} (hγ : 0 ≤ γ)
    (σ : J → BipartiteShape) (T : ∀ j, Traversal (σ j)) (W : ∀ j, BranchWeights (T j))
    (π : J → ι) (c : J → ℝ) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hfactor : ∀ j, ((W j).factor : ℝ) ≤ F * f (π j)) :
    ∑ j, |c j| * geometricMass d γ (σ j) (T j) (W j) ≤
      F * ∑ j, |c j * f (π j)| * shapeWeight d γ (σ j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [geometricMass_eq_shapeWeight_mul_factor, abs_mul, abs_of_nonneg (hf _)]
  have h := mul_le_mul_of_nonneg_left (hfactor j)
    (mul_nonneg (abs_nonneg (c j)) (shapeWeight_nonneg d hγ (σ j)))
  convert h using 1 <;> ring

theorem eventually_familyWrap_frob_failure_le (Δ I r : ℕ) (A B M F κ : ℝ) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ k : ℕ, 8 * Real.log d ≤ k → (k : ℝ) ≤ κ * Real.log d + 1 →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (W : ∀ i b, BranchWeights (orientedStemTraversal (τ i) (T i) k b))
        (c f : ι → ℝ) (S : ℝ), 0 < S →
        (∀ i, Admissible (τ i).toShape) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i b, ((W i b).factor : ℝ) ≤ F * f i) → (∀ i, (T i).roots.card ≤ r) →
        (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) →
        gaussianSample d m {v | ¬frobInner (familyWrap v τ c k) (familyWrap v τ c k) ≤
            (S * (d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2} ≤ ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) := by
  have hL1 := eventually_combination_frob_failure_le_scaled (max (Δ + 1) 4) (max I 1) r 128 0
    (by norm_num) (A + 3 * κ) (B + 3) (F * M) 1 (15 / 32) 5 (by norm_num)
  filter_upwards [hL1, Filter.eventually_ge_atTop 1] with d hL1 hd1
  intro m γ hcal hγ hγ1 k hk8 hk ι _ τ T W c f S hS hadm hdeg hidx hsize hfactor hroots hf hmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hγ0 : 0 < γ := by linarith
  have hcomb := fun v : Fin m → Fin d → ℝ => familyWrap_eq_sum_orientedStem v τ c k
  simp only [hcomb]
  rw [show (-15 / 32 : ℝ) = -(15 / 32) by norm_num]
  refine hL1 m γ hcal hγ hγ1 (J := ι × Bool)
    (fun j : ι × Bool => orientedStem (τ j.1) k j.2)
    (fun j : ι × Bool => orientedStemTraversal (τ j.1) (T j.1) k j.2)
    (fun j => W j.1 j.2) (fun j : ι × Bool => c j.1 / 2) S hS ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v
    convert familyWrap_isSymm v τ c k using 2
    exact (hcomb v).symm
  · intro j _
    exact orientedStem_admissible (τ j.1) (hadm j.1) k j.2
  · intro j x
    exact orientedStem_activeDegree_le (τ j.1) k (hdeg j.1) j.2 x
  · intro j s t
    exact orientedStem_index_le (τ j.1) k (hidx j.1) j.2 s t
  · intro j
    exact orientedStem_size_le (τ j.1) hk (hsize j.1) j.2
  · intro j
    exact (orientedStemTraversal_roots_card_le (τ j.1) (T j.1) k j.2).trans (hroots j.1)
  · have h1 := sum_geometricMass_le_weightedCoefficients (d := d) hγ0.le
      (fun j : ι × Bool => orientedStem (τ j.1) k j.2)
      (fun j => orientedStemTraversal (τ j.1) (T j.1) k j.2) (fun j => W j.1 j.2)
      Prod.fst (fun j => c j.1 / 2) f hf (fun j => hfactor j.1 j.2)
    have heq : (∑ j : ι × Bool, |c j.1 / 2 * f j.1| * shapeWeight d γ
        (orientedStem (τ j.1) k j.2)) =
        γ ^ ((k : ℝ) / 2) * ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) := by
      have h := sum_shapeWeight_orientedStem_eq (d := d) hγ0 τ (fun i => c i * f i) k
      convert h using 1
      · apply Finset.sum_congr rfl
        intro j _
        congr 2
        ring
      · congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (hf i)]
        ring
    rw [heq] at h1
    have hX0 : 0 ≤ ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
        (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (hf i))
    have hg := rpow_half_le_of_eight_mul_log_le hγ0.le hγ1 hx0 hk8
    have hr0 : 0 ≤ (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hd12 : (d : ℝ) ^ (-1 / 2 : ℝ) * (d : ℝ) ^ (-1 / 2 : ℝ) = (d : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hx0]
      norm_num
    refine h1.trans ?_
    calc F * (γ ^ ((k : ℝ) / 2) * ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i))
        ≤ F * ((d : ℝ) ^ (-1 / 2 : ℝ) * (S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hg hX0).trans
            (mul_le_mul_of_nonneg_left hmass hr0)) hF
      _ = S * (F * M * (Real.log d + 1) ^ 0 * (d : ℝ) ^ (-(1 : ℝ))) := by
        rw [pow_zero, ← hd12]
        ring

theorem eventually_familyWrap_series_qf_failure_le (Δ I r : ℕ) (A B M F κ : ℝ) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, (K : ℝ) ≤ κ * Real.log d → ∀ β : ℕ → ℝ,
      (∀ k ≤ K, |β k| ≤ (K : ℝ) + 5) →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (W : ∀ i (k : ℕ) b, BranchWeights (orientedStemTraversal (τ i) (T i) k b))
        (c f : ι → ℝ) (S : ℝ), 0 < S →
        (∀ i, Admissible (τ i).toShape) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i k b, ((W i k b).factor : ℝ) ≤ F * f i) → (∀ i, (T i).roots.card ≤ r) →
        (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) →
        gaussianSample d m {v | ¬QFBound (∑ k ∈ Finset.range (K + 1), β k • familyWrap v τ c k)
            (S * (d : ℝ) ^ (-15 / 32 : ℝ))} ≤ ENNReal.ofReal ((d : ℝ) ^ (-4 : ℝ)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |κ| + 5 := ⟨_, rfl⟩
  have hL1 := eventually_combination_qf_failure_le_scaled (max (Δ + 1) 4) (max I 1) r 128 2
    (by norm_num) (A + 3 * κ) (B + 3) (F * L ^ 2 * M) (1 / 2) (15 / 32) 4 (by norm_num)
  filter_upwards [hL1, Filter.eventually_ge_atTop 1] with d hL1 hd1
  intro m γ hcal hγ hγ1 K hK β hβ ι _ τ T W c f S hS hadm hdeg hidx hsize hfactor hroots hf hmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hγ0 : 0 < γ := by linarith
  have hcomb := fun v : Fin m → Fin d → ℝ => sum_smul_familyWrap_eq_sum_orientedStem v τ c β K
  simp only [hcomb]
  rw [show (-15 / 32 : ℝ) = -(15 / 32) by norm_num]
  refine hL1 m γ hcal hγ hγ1 (J := ι × (Fin (K + 1) × Bool))
    (fun j : ι × (Fin (K + 1) × Bool) => orientedStem (τ j.1) j.2.1 j.2.2)
    (fun j : ι × (Fin (K + 1) × Bool) => orientedStemTraversal (τ j.1) (T j.1) j.2.1 j.2.2)
    (fun j => W j.1 j.2.1 j.2.2)
    (fun j : ι × (Fin (K + 1) × Bool) => c j.1 * (β j.2.1 / 2)) S hS ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v
    have hS : IsSymm (∑ k ∈ Finset.range (K + 1), β k • familyWrap v τ c k) := by
      show (∑ k ∈ Finset.range (K + 1), β k • familyWrap v τ c k)ᵀ =
        ∑ k ∈ Finset.range (K + 1), β k • familyWrap v τ c k
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_smul, (familyWrap_isSymm v τ c k).eq]
    convert hS using 2
    exact (hcomb v).symm
  · intro j _
    exact orientedStem_admissible (τ j.1) (hadm j.1) j.2.1 j.2.2
  · intro j x
    exact orientedStem_activeDegree_le (τ j.1) j.2.1 (hdeg j.1) j.2.2 x
  · intro j s t
    exact orientedStem_index_le (τ j.1) j.2.1 (hidx j.1) j.2.2 s t
  · intro j
    have hk : ((j.2.1 : ℕ) : ℝ) ≤ κ * Real.log d + 1 := by
      have : ((j.2.1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.2.1.isLt
      linarith
    exact orientedStem_size_le (τ j.1) hk (hsize j.1) j.2.2
  · intro j
    exact (orientedStemTraversal_roots_card_le (τ j.1) (T j.1) j.2.1 j.2.2).trans (hroots j.1)
  · have h1 := sum_geometricMass_le_weightedCoefficients (d := d) hγ0.le
      (fun j : ι × (Fin (K + 1) × Bool) => orientedStem (τ j.1) j.2.1 j.2.2)
      (fun j => orientedStemTraversal (τ j.1) (T j.1) j.2.1 j.2.2) (fun j => W j.1 j.2.1 j.2.2)
      Prod.fst (fun j => c j.1 * (β j.2.1 / 2)) f hf (fun j => hfactor j.1 j.2.1 j.2.2)
    have hseries : (∑ j : ι × (Fin (K + 1) × Bool), |c j.1 * (β j.2.1 / 2) * f j.1| *
        shapeWeight d γ (orientedStem (τ j.1) j.2.1 j.2.2)) ≤
        ((K : ℝ) + 1) * ((K : ℝ) + 5) * ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) := by
      have h := sum_shapeWeight_orientedStem_series_le (d := d) hγ0 (by linarith)
        τ (fun i => c i * f i) β K hβ
      convert h using 1
      · apply Finset.sum_congr rfl
        intro j _
        congr 2
        ring
      · congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (hf i)]
        ring
    have hX0 : 0 ≤ ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
        (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (hf i))
    have hMX : 0 ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) := hX0.trans hmass
    have hKL : (K : ℝ) + 5 ≤ L * (Real.log d + 1) := by
      have h2 : κ * Real.log d ≤ |κ| * Real.log d :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) hlog0
      have h3 : 0 ≤ |κ| := abs_nonneg κ
      rw [hL]
      nlinarith
    have h2 : ((K : ℝ) + 1) * ((K : ℝ) + 5) ≤ L ^ 2 * (Real.log d + 1) ^ 2 := by
      have h3 : ((K : ℝ) + 5) ^ 2 ≤ (L * (Real.log d + 1)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hKL 2
      rw [mul_pow] at h3
      linarith
    have hr : (d : ℝ) ^ (-(1 / 2 : ℝ)) = (d : ℝ) ^ (-1 / 2 : ℝ) := by rw [neg_div]
    rw [hr]
    refine (h1.trans (mul_le_mul_of_nonneg_left hseries hF)).trans ?_
    calc F * (((K : ℝ) + 1) * ((K : ℝ) + 5) *
        ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i))
        ≤ F * (((K : ℝ) + 1) * ((K : ℝ) + 5) * (S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by positivity)) hF
      _ ≤ F * (L ^ 2 * (Real.log d + 1) ^ 2 * (S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hMX) hF
      _ = S * (F * L ^ 2 * M * (Real.log d + 1) ^ 2 * (d : ℝ) ^ (-1 / 2 : ℝ)) := by ring


/-- Uniform kernel estimate for an arbitrary non-rooted family. Branching costs
remain in the source mass and only a fixed local expansion factor is required.
All source shapes, their coefficients and the scale `S` vary after the dimension threshold. -/
theorem eventually_freeFamily_kernel_failure_le (Δ I r : ℕ) (A B M F κ : ℝ) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, 8 * Real.log d ≤ K → (K : ℝ) ≤ κ * Real.log d →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (WF : ∀ i (j : FreeTerm (τ i)), BranchWeights (freeTermTraversal (τ i) (T i) j))
        (WW : ∀ i k (j : WrapTerm (τ i) k), BranchWeights (wrapTermTraversal (τ i) (T i) k j))
        (WO : ∀ i (k : ℕ) b, BranchWeights (orientedStemTraversal (τ i) (T i) k b))
        (c f : ι → ℝ) (S : ℝ), 0 < S →
        (∀ i, Admissible (τ i).toShape) →
        (∀ i t, (τ i).toShape.index t (τ i).toShape.left = 1 →
          (τ i).toShape.index t (τ i).toShape.right = 1 →
          ∃ u, u ≠ t ∧ ((τ i).toShape.index u (τ i).toShape.left ≠ 0 ∨
            (τ i).toShape.index u (τ i).toShape.right ≠ 0)) →
        (∀ i (π : Pattern (τ i).toShape) (b : Fin 4 → Bool), TermValid _ π b →
          (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (τ i).toShape π b)) →
        (∀ i (k : ℕ) (π : Pattern (FramedShape.stem (k + 1) (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (FramedShape.stem (k + 1) (τ i)).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i j, ((WF i j).factor : ℝ) ≤ F * f i) →
        (∀ i k j, ((WW i k j).factor : ℝ) ≤ F * f i) →
        (∀ i k b, ((WO i k b).factor : ℝ) ≤ F * f i) → (∀ i, (T i).roots.card ≤ r) →
        (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ¬QFBound (familyWrap v τ c 0 - offdiagInverseProjection v (familyWrap v τ c 0))
            (2101 * ((K : ℝ) + 3) ^ 2 * (S * (d : ℝ) ^ (-15 / 32 : ℝ)))} ≤
          ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ) + (d : ℝ) ^ (-4 : ℝ)) := by
  filter_upwards [eventually_familyWrap_seedForcing_frob_failure_le Δ I r A B M F hF,
    eventually_familyWrap_mpForcing_frob_failure_le Δ I r A B M F κ hF,
    eventually_familyWrap_frob_failure_le Δ I r A B M F κ hF,
    eventually_familyWrap_series_qf_failure_le Δ I r A B M F κ hF] with d hC hE hT hZ
  intro m γ hcal hγ hγ1 K hK8 hK ι _ τ T WF WW WO c f S hscale hadm hroot hterm hstem
    hdeg hidx hsize hWF hWW hWO hroots hf hmass
  have hseries : gaussianSample d m {v | ¬QFBound (alternatingSeries (familyWrap v τ c) K)
      (S * (d : ℝ) ^ (-15 / 32 : ℝ))} ≤ ENNReal.ofReal ((d : ℝ) ^ (-4 : ℝ)) :=
    hZ m γ hcal hγ hγ1 K hK (fun k => (-1 : ℝ) ^ k)
      (fun k _ => by rw [abs_neg_one_pow]; linarith)
      τ T WO c f S hscale hadm hdeg hidx hsize hWO hroots hf hmass
  exact measure_typeA_kernel_failure_le hγ hγ1 (by positivity) (by positivity) (by positivity)
    (fun v => familyWrap v τ c) (fun v => familyWrap_isSymm v τ c)
    (fun v => familyWrap_offDiag v τ c) hseries
    (hC m γ hcal hγ hγ1 τ T WF c f S hscale hadm hroot hterm hdeg hidx hsize hWF hroots hf hmass)
    (fun k hk => hE m γ hcal hγ hγ1 K hK k hk τ T (fun i => WW i k) c f S hscale hadm
      (fun i => hstem i k) hdeg hidx hsize (fun i => hWW i k) hroots hf hmass)
    (hT m γ hcal hγ hγ1 K hK8 (by linarith) τ T (fun i => WO i K) c f S hscale
      hadm hdeg hidx hsize (fun i => hWO i K) hroots hf hmass)
    (hT m γ hcal hγ hγ1 (K + 1) (by push_cast; linarith) (by push_cast; linarith)
      τ T (fun i => WO i (K + 1)) c f S hscale hadm hdeg hidx hsize
      (fun i => hWO i (K + 1)) hroots hf hmass)

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end

/-! ## `word_family_kernel_bound` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted

/-- Both orientations use the same uniformly controlled stem branching weights. -/
noncomputable def BranchWeights.orientedStem {τ : FramedShape} {T : Traversal τ.toShape}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀ x, activeDegree τ.toShape x ≤ Δ) (k : ℕ) :
    ∀ b, BranchWeights (orientedStemTraversal τ T k b)
  | false => (W.stem hdeg k).transpose
  | true => W.stem hdeg k

theorem BranchWeights.factor_orientedStem_le {τ : FramedShape} {T : Traversal τ.toShape}
    (W : BranchWeights T) {Δ : ℕ} (hdeg : ∀ x, activeDegree τ.toShape x ≤ Δ) (k : ℕ) (b : Bool) :
    (W.orientedStem hdeg k b).factor ≤ W.factor * (max (Δ + 1) 4).factorial ^ 2 := by
  cases b
  · exact ((W.stem hdeg k).factor_transpose).trans_le (W.factor_stem_le hdeg k)
  · exact W.factor_stem_le hdeg k

open Matrix MeasureTheory Filter
open OriginalEstimatesProof PatternExpansion JacobiKernel CompressedLiftGram

/-- A practical family interface: all local branching weights are constructed from
the source weights, and their costs are absorbed into one fixed constant. -/
theorem eventually_freeFamily_kernel_failure_le_of_base_weights (Δ I r : ℕ) (A B M F κ : ℝ) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ K : ℕ, 8 * Real.log d ≤ K → (K : ℝ) ≤ κ * Real.log d →
      ∀ {ι : Type} [Fintype ι] (τ : ι → FramedShape) (T : ∀ i, Traversal (τ i).toShape)
        (W : ∀ i, BranchWeights (T i))
        (c f : ι → ℝ) (S : ℝ), 0 < S →
        (∀ i, Admissible (τ i).toShape) →
        (∀ i t, (τ i).toShape.index t (τ i).toShape.left = 1 →
          (τ i).toShape.index t (τ i).toShape.right = 1 →
          ∃ u, u ≠ t ∧ ((τ i).toShape.index u (τ i).toShape.left ≠ 0 ∨
            (τ i).toShape.index u (τ i).toShape.right ≠ 0)) →
        (∀ i (π : Pattern (τ i).toShape) (b : Fin 4 → Bool), TermValid _ π b →
          (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (τ i).toShape π b)) →
        (∀ i (k : ℕ) (π : Pattern (FramedShape.stem (k + 1) (τ i)).toShape) (b : Fin 4 → Bool),
          TermValid _ π b → (decorated _ π).shape.left ≠ (decorated _ π).shape.right →
          Admissible (termShape (FramedShape.stem (k + 1) (τ i)).toShape π b)) →
        (∀ i x, activeDegree (τ i).toShape x ≤ Δ) → (∀ i s t, (τ i).toShape.index s t ≤ I) →
        (∀ i, (((τ i).squares + ((τ i).interior + 2) : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, ((W i).factor : ℝ) ≤ F * f i) → (∀ i, (T i).roots.card ≤ r) →
        (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (shapeWeight d γ (τ i).toShape * f i) ≤ S * (M * (d : ℝ) ^ (-1 / 2 : ℝ)) →
        gaussianSample d m {v | RemainingScaffold.OffdiagWindowGood γ v ∧
          ¬QFBound (familyWrap v τ c 0 - offdiagInverseProjection v (familyWrap v τ c 0))
            (2101 * ((K : ℝ) + 3) ^ 2 * (S * (d : ℝ) ^ (-15 / 32 : ℝ)))} ≤
          ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ) + (d : ℝ) ^ (-4 : ℝ)) := by
  let D : ℕ := max (Δ + 1) 4 + 4
  let L : ℝ := (D.factorial : ℝ) ^ 7
  have hL : 0 ≤ L := by dsimp [L]; positivity
  filter_upwards [eventually_freeFamily_kernel_failure_le Δ I r A B M (F * L) κ
    (mul_nonneg hF hL)] with d hd
  intro m γ hcal hγ hγ1 K hK8 hK ι _ τ T W c f S hscale hadm hroot hterm hstem
    hdeg hidx hsize hbase hroots hf hmass
  have hfacFree : (Δ + 4).factorial ^ 5 ≤ D.factorial ^ 7 := by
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
  refine hd m γ hcal hγ hγ1 K hK8 hK τ T
    (fun i => (W i).freeTerm (hdeg i)) (fun i k => (W i).wrapTerm (hdeg i) k)
    (fun i k b => (W i).orientedStem (hdeg i) k b)
    c f S hscale hadm hroot hterm hstem hdeg hidx hsize ?_ ?_ ?_ hroots hf hmass
  · intro i j
    exact hfactor i _ ((W i).factor_freeTerm_le (hdeg i) j |>.trans
      (Nat.mul_le_mul_left _ hfacFree))
  · intro i k j
    exact hfactor i _ ((W i).factor_wrapTerm_le (hdeg i) k j)
  · intro i k b
    exact hfactor i _ ((W i).factor_orientedStem_le (hdeg i) k b |>.trans
      (Nat.mul_le_mul_left _ hfacStem))

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end
