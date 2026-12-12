import Mathlib
import tighter.exact_lighttail_smallball
import tighter.exact_lighttail_offdiag

/-!
# Per-block small-ball bound (KS Lemma 3.14 with (60), Gaussian data) (worker A03)

Fresh Gaussian columns `G = (g₁,…,g_q)`, `gⱼ ∼ 𝒩(0, I_N)` i.i.d.; the block is `W G + B` with
`W : p × N` and a fixed shift `B : p × q`. If `E : m × p` has orthonormal rows (`E Eᵀ = 1`) with
`(E W)(E W)ᵀ ⪰ s I_m`, then

`P(‖W G + B‖_* ≤ R) ≤ Ncov · (√(e γ²/(s m)))^(m q)`,

given a `‖·‖_{1,2}`-net of the nuclear ball `{‖A‖_* ≤ R}` with `Ncov` points at scale `γ`
(KS Lemma 3.10, stated as the named hypothesis `LtNuclearCovering`).
-/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {p q N m : ℕ}

/-- The `j`-th column. -/
def ltCol (A : Matrix (Fin p) (Fin q) ℝ) (j : Fin q) : Fin p → ℝ := fun a => A a j

/-- **Named hypothesis (KS Lemma 3.10).** The nuclear ball `{A : ‖A‖_* ≤ R}` (dual form
`RectNucLe`) has a net of at most `Ncov` points at `‖·‖_{1,2}`-scale `γ` (max column norm). -/
def LtNuclearCovering (p q : ℕ) (R γ : ℝ) (Ncov : ℕ) : Prop :=
  ∃ net : Finset (Matrix (Fin p) (Fin q) ℝ), net.card ≤ Ncov ∧
    ∀ A : Matrix (Fin p) (Fin q) ℝ, RectNucLe A R → ∃ A0 ∈ net,
      ∀ j, (ltCol (A - A0) j) ⬝ᵥ (ltCol (A - A0) j) ≤ γ ^ 2

/-- The block `W G` with columns `W gⱼ`. -/
def ltBlock (W : Matrix (Fin p) (Fin N) ℝ) (G : Fin q → Fin N → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun a j => (W *ᵥ G j) a

theorem lt_norm_proj_le (E : Matrix (Fin m) (Fin p) ℝ) (hE : E * Eᵀ = 1) (v : Fin p → ℝ) :
    (E *ᵥ v) ⬝ᵥ (E *ᵥ v) ≤ v ⬝ᵥ v := by
  set u := Eᵀ *ᵥ (E *ᵥ v)
  have h1' : u ⬝ᵥ v = (E *ᵥ v) ⬝ᵥ (E *ᵥ v) := by
    simp only [u]; rw [lt_transpose_mulVec_dot, transpose_transpose]
  have h2 : u ⬝ᵥ u = (E *ᵥ v) ⬝ᵥ (E *ᵥ v) := by
    simp only [u]
    rw [lt_dot_mulVec_mulVec, transpose_transpose, hE, one_mulVec]
  have hnn : 0 ≤ (v - u) ⬝ᵥ (v - u) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have expand : (v - u) ⬝ᵥ (v - u) = v ⬝ᵥ v - 2 * (u ⬝ᵥ v) + u ⬝ᵥ u := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v u]; ring
  rw [expand, h1', h2] at hnn
  linarith

/-- **Per-block bound.** -/
theorem lt_block_bound (W : Matrix (Fin p) (Fin N) ℝ) (E : Matrix (Fin m) (Fin p) ℝ)
    (hE : E * Eᵀ = 1) {s : ℝ} (hs : 0 < s) (hLB : LoewnerLB ((E * W) * (E * W)ᵀ) s)
    (B : Matrix (Fin p) (Fin q) ℝ) {R γ : ℝ} (hγ : 0 < γ) {Ncov : ℕ}
    (hcov : LtNuclearCovering p q R γ Ncov) :
    (Measure.pi fun _ : Fin q => stdGaussianPi N) {G | RectNucLe (ltBlock W G + B) R} ≤
      Ncov * ENNReal.ofReal (((Real.sqrt (Real.exp 1 * γ ^ 2 / (s * m))) ^ m) ^ q) := by
  obtain ⟨net, hcard, hnet⟩ := hcov
  set ρ := (Real.sqrt (Real.exp 1 * γ ^ 2 / (s * m))) ^ m
  have hsub : {G : Fin q → Fin N → ℝ | RectNucLe (ltBlock W G + B) R} ⊆
      ⋃ A0 ∈ net, Set.univ.pi fun j => {g : Fin N → ℝ |
        ((E * W) *ᵥ g - E *ᵥ ltCol (A0 - B) j) ⬝ᵥ ((E * W) *ᵥ g - E *ᵥ ltCol (A0 - B) j) ≤
          γ ^ 2} := by
    intro G hG
    obtain ⟨A0, hA0, hcol⟩ := hnet _ hG
    refine Set.mem_biUnion hA0 (fun j _ => ?_)
    have h := hcol j
    have e : ltCol (ltBlock W G + B - A0) j = W *ᵥ G j - ltCol (A0 - B) j := by
      funext a; simp [ltCol, ltBlock]; ring
    rw [e] at h
    have hp := lt_norm_proj_le E hE (W *ᵥ G j - ltCol (A0 - B) j)
    rw [mulVec_sub, mulVec_mulVec] at hp
    exact hp.trans h
  have hpiece : ∀ A0 ∈ net, (Measure.pi fun _ : Fin q => stdGaussianPi N)
      (Set.univ.pi fun j => {g : Fin N → ℝ |
        ((E * W) *ᵥ g - E *ᵥ ltCol (A0 - B) j) ⬝ᵥ ((E * W) *ᵥ g - E *ᵥ ltCol (A0 - B) j) ≤
          γ ^ 2}) ≤ ENNReal.ofReal (ρ ^ q) := by
    intro A0 _
    rw [Measure.pi_pi]
    have hρ : 0 ≤ ρ := by positivity
    rw [ENNReal.ofReal_pow hρ]
    calc ∏ j : Fin q, stdGaussianPi N {g : Fin N → ℝ |
          ((E * W) *ᵥ g - E *ᵥ ltCol (A0 - B) j) ⬝ᵥ ((E * W) *ᵥ g - E *ᵥ ltCol (A0 - B) j) ≤
            γ ^ 2}
        ≤ ∏ _j : Fin q, ENNReal.ofReal ρ :=
          Finset.prod_le_prod' fun j _ => lt_smallBall (E * W) _ hs hγ hLB
      _ = ENNReal.ofReal ρ ^ q := by simp
  calc (Measure.pi fun _ : Fin q => stdGaussianPi N) {G | RectNucLe (ltBlock W G + B) R}
      ≤ ∑ A0 ∈ net, (Measure.pi fun _ : Fin q => stdGaussianPi N)
          (Set.univ.pi fun j => {g : Fin N → ℝ |
            ((E * W) *ᵥ g - E *ᵥ ltCol (A0 - B) j) ⬝ᵥ ((E * W) *ᵥ g - E *ᵥ ltCol (A0 - B) j) ≤
              γ ^ 2}) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _A0 ∈ net, ENNReal.ofReal (ρ ^ q) := Finset.sum_le_sum hpiece
    _ = net.card * ENNReal.ofReal (ρ ^ q) := by simp
    _ ≤ Ncov * ENNReal.ofReal (ρ ^ q) := by
        gcongr

end EllipsoidFitting.TighterWindow
