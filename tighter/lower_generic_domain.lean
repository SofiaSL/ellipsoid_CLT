import Mathlib
import tighter.comparison_variance
import tighter.features_gaussian
import tighter.lower_final2

/-!
# KS (26) and the integrability side conditions on a general domain (worker A03)

Generalizes A06's `variance_barrierPhi_std_le`, `memLp_barrierPhi_std` and A02/A06's
`integrable_barrierPhi_featG` from `(R_d°, -log det)` to any domain `D` and barrier `B` with

* `1 ∈ D`, every `θ ∈ D` symmetric (`IsHermitian`),
* `B` continuous on `D`, `B ≥ 0` on `D`, `B 1 = 0`.

(Convexity is not needed for these three statements.) Instantiated for A06's spectral box
`boxDomain d m M` with `boxBarrier m M`; this discharges `LowerKSVarianceInput` and
`LowerBoxIntegrability` of `tighter/lower_final2.lean`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {d n : ℕ}

/-- `Φ_W(D, B; β, γ)` of the actual sample. -/
noncomputable def phiGen (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ) (x : Fin n → Fin d → ℝ) : ℝ :=
  barrierPhi D frobPair frobRidge B (fun j => quadFeature (x j)) β γ

/-- The leave-one-out value. -/
noncomputable def looValueGen (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ) (i : Fin n)
    (x : Fin n → Fin d → ℝ) : ℝ :=
  looValue D frobPair frobRidge B (fun j => quadFeature (x j)) i β γ

section Gen

variable (D : Set (SqMat d)) (B : SqMat d → ℝ)

theorem measurable_phiGen (hD1 : (1 : SqMat d) ∈ D) (hBc : ContinuousOn B D)
    (hB0 : ∀ θ ∈ D, 0 ≤ B θ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Measurable (phiGen (n := n) D B β γ) := by
  have hne0 : Nonempty (D × ℝ) := ⟨(⟨1, hD1⟩, 0)⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (D × ℝ)
  have : Nonempty S := by
    obtain ⟨s, hs⟩ := hSd.nonempty
    exact ⟨⟨s, hs⟩⟩
  have hcount : Countable S := hSc.to_subtype
  have hB : Continuous fun p : D × ℝ => B (p.1 : SqMat d) :=
    (continuousOn_iff_continuous_domRestrict.1 hBc).comp continuous_fst
  have hθ : Continuous fun p : D × ℝ => (p.1 : SqMat d) := continuous_subtype_val.comp continuous_fst
  have hpar : ∀ g : Fin n → Fin d → ℝ, Continuous fun p : D × ℝ =>
      objF frobPair frobRidge (fun i => quadFeature (g i)) β p.1 p.2 + γ * B p.1 := by
    intro g
    have hs : Continuous fun p : D × ℝ =>
        ∑ i, (p.2 - frobPair (quadFeature (g i)) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ =>
        (continuous_snd.sub ((continuous_frobPair_right _).comp hθ)).pow 2
    show Continuous fun p : D × ℝ =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - frobPair (quadFeature (g i)) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * B (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add (continuous_const.mul
      ((continuous_frobRidge.comp hθ).add (continuous_snd.pow 2)))).add (continuous_const.mul hB)
  have hsam : ∀ p : D × ℝ, Continuous fun g : Fin n → Fin d → ℝ =>
      objF frobPair frobRidge (fun i => quadFeature (g i)) β p.1 p.2 + γ * B p.1 := by
    intro p
    have hs : Continuous fun g : Fin n → Fin d → ℝ =>
        ∑ i, (p.2 - frobPair (quadFeature (g i)) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ => (continuous_const.sub ((continuous_frobPair_left _).comp
        (continuous_quadFeature.comp (continuous_apply i)))).pow 2
    show Continuous fun g : Fin n → Fin d → ℝ =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - frobPair (quadFeature (g i)) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * B (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add continuous_const).add continuous_const
  have heq : phiGen (n := n) D B β γ = fun g => ⨅ s : S,
      (objF frobPair frobRidge (fun i => quadFeature (g i)) β s.1.1 s.1.2 + γ * B s.1.1) := by
    funext g
    exact iInf_eq_iInf_dense (hpar g) (bddBelow_barrier hβ hγ frobRidge_nonneg hB0) hSd
  rw [heq]
  exact Measurable.iInf fun s => (hsam s.1).measurable

theorem phiGen_nonneg (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ θ ∈ D, 0 ≤ B θ) {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (x : Fin n → Fin d → ℝ) : 0 ≤ phiGen D B β γ x := by
  have : Nonempty (D × ℝ) := ⟨(⟨1, hD1⟩, 0)⟩
  unfold phiGen barrierPhi
  exact le_ciInf fun p => add_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)
    (mul_nonneg hγ (hB0 _ p.1.2))

theorem phiGen_le_anchor (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ θ ∈ D, 0 ≤ B θ) (hB1 : B 1 = 0)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin n → Fin d → ℝ) :
    phiGen D B β γ x ≤ objF frobPair frobRidge (fun i => quadFeature (x i)) β 1 0 := by
  have h1 := barrierPhi_le (pair := frobPair) (Z := fun i => quadFeature (x i)) hβ hγ
    frobRidge_nonneg hB0 hD1 0
  rw [hB1, mul_zero, add_zero] at h1
  exact h1

theorem memLp_phiGen (hd : 0 < d) (hD1 : (1 : SqMat d) ∈ D) (hBc : ContinuousOn B D)
    (hB0 : ∀ θ ∈ D, 0 ≤ B θ) (hB1 : B 1 = 0) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    MemLp (phiGen (n := n) D B β γ) 2 (stdGaussianSample d n) := by
  refine (memLp_objF_anchor (n := n) hd β).mono
    (measurable_phiGen D B hD1 hBc hB0 hβ hγ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (phiGen_nonneg D B hD1 hB0 hβ hγ g),
    abs_of_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)]
  exact phiGen_le_anchor D B hD1 hB0 hB1 hβ hγ g

/-! ### Leave-one-out values -/

theorem bddBelow_looValueGen (hB0 : ∀ θ ∈ D, 0 ≤ B θ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (i : Fin n) (x : Fin n → Fin d → ℝ) :
    BddBelow (Set.range fun p : D × ℝ =>
      looF frobPair frobRidge (fun j => quadFeature (x j)) i β p.1 p.2 + γ * B (p.1 : SqMat d)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact add_nonneg (looF_nonneg _ _ _ hβ frobRidge_nonneg _ _) (mul_nonneg hγ (hB0 _ p.1.2))

theorem looValueGen_nonneg (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ θ ∈ D, 0 ≤ B θ) {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : Fin n) (x : Fin n → Fin d → ℝ) :
    0 ≤ looValueGen D B β γ i x := by
  have : Nonempty (D × ℝ) := ⟨(⟨1, hD1⟩, 0)⟩
  unfold looValueGen looValue
  exact le_ciInf fun p => add_nonneg (looF_nonneg _ _ _ hβ frobRidge_nonneg _ _)
    (mul_nonneg hγ (hB0 _ p.1.2))

theorem looValueGen_le_anchor (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ θ ∈ D, 0 ≤ B θ) (hB1 : B 1 = 0)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : Fin n) (x : Fin n → Fin d → ℝ) :
    looValueGen D B β γ i x ≤ looF frobPair frobRidge (fun j => quadFeature (x j)) i β 1 0 := by
  have := ciInf_le (bddBelow_looValueGen D B hB0 hβ hγ i x) (⟨1, hD1⟩, 0)
  simp only [hB1, mul_zero, add_zero] at this
  exact this

theorem looValueGen_update (β γ : ℝ) (i : Fin n) (x : Fin n → Fin d → ℝ) (y : Fin d → ℝ) :
    looValueGen D B β γ i (Function.update x i y) = looValueGen D B β γ i x := by
  unfold looValueGen looValue looF
  congr 1; funext p; congr 3
  apply sum_congr rfl; intro j hj
  simp only [Function.update_of_ne (ne_of_mem_erase hj)]

theorem measurable_looValueGen (hD1 : (1 : SqMat d) ∈ D) (hBc : ContinuousOn B D)
    (hB0 : ∀ θ ∈ D, 0 ≤ B θ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : Fin n) :
    Measurable (looValueGen D B β γ i) := by
  have hne0 : Nonempty (D × ℝ) := ⟨(⟨1, hD1⟩, 0)⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (D × ℝ)
  have : Nonempty S := by
    obtain ⟨s, hs⟩ := hSd.nonempty
    exact ⟨⟨s, hs⟩⟩
  have hcount : Countable S := hSc.to_subtype
  have hB : Continuous fun p : D × ℝ => B (p.1 : SqMat d) :=
    (continuousOn_iff_continuous_domRestrict.1 hBc).comp continuous_fst
  have hθ : Continuous fun p : D × ℝ => (p.1 : SqMat d) := continuous_subtype_val.comp continuous_fst
  have hpar : ∀ x : Fin n → Fin d → ℝ, Continuous fun p : D × ℝ =>
      looF frobPair frobRidge (fun j => quadFeature (x j)) i β p.1 p.2 + γ * B p.1 := by
    intro x
    have hs : Continuous fun p : D × ℝ =>
        ∑ j ∈ univ.erase i, (p.2 - frobPair (quadFeature (x j)) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun j _ =>
        (continuous_snd.sub ((continuous_frobPair_right _).comp hθ)).pow 2
    show Continuous fun p : D × ℝ =>
      (1 / (2 * (n : ℝ))) * ∑ j ∈ univ.erase i,
        (p.2 - frobPair (quadFeature (x j)) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * B (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add (continuous_const.mul
      ((continuous_frobRidge.comp hθ).add (continuous_snd.pow 2)))).add (continuous_const.mul hB)
  have hsam : ∀ p : D × ℝ, Continuous fun x : Fin n → Fin d → ℝ =>
      looF frobPair frobRidge (fun j => quadFeature (x j)) i β p.1 p.2 + γ * B p.1 := by
    intro p
    have hs : Continuous fun x : Fin n → Fin d → ℝ =>
        ∑ j ∈ univ.erase i, (p.2 - frobPair (quadFeature (x j)) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun j _ => (continuous_const.sub ((continuous_frobPair_left _).comp
        (continuous_quadFeature.comp (continuous_apply j)))).pow 2
    show Continuous fun x : Fin n → Fin d → ℝ =>
      (1 / (2 * (n : ℝ))) * ∑ j ∈ univ.erase i,
        (p.2 - frobPair (quadFeature (x j)) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * B (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add continuous_const).add continuous_const
  have heq : looValueGen D B β γ i = fun x => ⨅ s : S,
      (looF frobPair frobRidge (fun j => quadFeature (x j)) i β s.1.1 s.1.2 + γ * B s.1.1) := by
    funext x
    exact iInf_eq_iInf_dense (hpar x) (bddBelow_looValueGen D B hB0 hβ hγ i x) hSd
  rw [heq]
  exact Measurable.iInf fun s => (hsam s.1).measurable

theorem memLp_looValueGen (hd : 0 < d) (hD1 : (1 : SqMat d) ∈ D) (hBc : ContinuousOn B D)
    (hB0 : ∀ θ ∈ D, 0 ≤ B θ) (hB1 : B 1 = 0) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : Fin n) :
    MemLp (looValueGen D B β γ i) 2 (stdGaussianSample d n) := by
  refine (memLp_objF_anchor (n := n) hd β).mono
    (measurable_looValueGen D B hD1 hBc hB0 hβ hγ i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (looValueGen_nonneg D B hD1 hB0 hβ hγ i x),
    abs_of_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)]
  exact (looValueGen_le_anchor D B hD1 hB0 hB1 hβ hγ i x).trans (looF_le_objF _ i 1 0)

/-! ### KS (26) on a general domain -/

theorem integral_insertion_sq_le_gen (hd : 0 < d) (hD1 : (1 : SqMat d) ∈ D)
    (hDH : ∀ θ ∈ D, θ.IsHermitian) (hB0 : ∀ θ ∈ D, 0 ≤ B θ) (hB1 : B 1 = 0) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (i : Fin n)
    (x : Fin n → Fin d → ℝ) :
    ∫ y, (phiGen D B β γ (Function.update x i y) - looValueGen D B β γ i x) ^ 2 ∂stdGaussianPoint d ≤
      60 / (n : ℝ) ^ 2 * (looF frobPair frobRidge (fun j => quadFeature (x j)) i β 1 0 / β) ^ 2 := by
  have hne : Nonempty (D × ℝ) := ⟨(⟨1, hD1⟩, 0)⟩
  set L := looF frobPair frobRidge (fun j => quadFeature (x j)) i β 1 0
  set m := looValueGen D B β γ i x
  have hL : 0 ≤ L := looF_nonneg _ _ _ hβ.le frobRidge_nonneg _ _
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this
  -- insertion identity
  have hΔ : ∀ y, phiGen D B β γ (Function.update x i y) - m =
      insertionCost (D) frobPair frobRidge B
        (fun j => quadFeature (x j)) i β γ (quadFeature y) := by
    intro y; unfold phiGen insertionCost; rw [features_update]; rfl
  apply le_of_forall_small_mul (c := 2 + 60 / (n : ℝ) ^ 2 * (2 * L + 1) / β ^ 2)
  intro η hη0 hη1
  -- a near-minimizer of the leave-one-out problem
  have hlt : m < m + η := by linarith
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (show (⨅ p : D × ℝ,
      looF frobPair frobRidge (fun j => quadFeature (x j)) i β p.1 p.2 +
        γ * B (p.1 : SqMat d)) < m + η from hlt)
  obtain ⟨⟨θ, hθ⟩, b⟩ := p
  simp only at hp
  set gap := looF frobPair frobRidge (fun j => quadFeature (x j)) i β θ b +
    γ * B θ - m
  have hgap0 : 0 ≤ gap := by
    have := ciInf_le (bddBelow_looValueGen D B hB0 hβ.le hγ i x) (⟨θ, hθ⟩, b)
    simp only [gap]; unfold m looValueGen looValue; linarith
  have hgap1 : gap < η := by simp only [gap]; linarith
  -- size of the competitor
  have hsize : β * (frobRidge θ + b ^ 2) ≤ L + η := by
    have h1 : β * (frobRidge θ + b ^ 2) ≤ looF frobPair frobRidge (fun j => quadFeature (x j)) i β θ b := by
      unfold looF
      have : 0 ≤ ∑ j ∈ univ.erase i, (b - frobPair (quadFeature (x j)) θ) ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      have : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
      nlinarith
    have h2 : 0 ≤ γ * B θ := mul_nonneg hγ (hB0 θ hθ)
    have h3 := looValueGen_le_anchor D B hD1 hB0 hB1 hβ.le hγ i x
    simp only [gap] at hgap1
    linarith
  have hs0 : 0 ≤ frobRidge θ + b ^ 2 := add_nonneg (frobRidge_nonneg θ) (sq_nonneg b)
  have hsz : frobRidge θ + b ^ 2 ≤ (L + η) / β := by rw [le_div_iff₀ hβ]; linarith
  -- pointwise bound on Δ²
  have hpt : ∀ y, (phiGen D B β γ (Function.update x i y) - m) ^ 2 ≤
      2 * gap ^ 2 + 2 * ((b - frobPair (quadFeature y) θ) ^ 4 / (4 * (n : ℝ) ^ 2)) := by
    intro y
    rw [hΔ]
    have l0 := insertionCost_nonneg ⟨1, hD1⟩ frobPair
      (fun j => quadFeature (x j)) i hβ.le hγ frobRidge_nonneg
      hB0 (quadFeature y)
    have l1 := insertionCost_le frobPair (fun j => quadFeature (x j)) i hβ.le hγ frobRidge_nonneg
      hB0 (quadFeature y) hθ b
    have e : (b - frobPair (quadFeature y) θ) ^ 4 / (4 * (n : ℝ) ^ 2) =
        ((b - frobPair (quadFeature y) θ) ^ 2 / (2 * n)) ^ 2 := by field_simp; ring
    have l1' : insertionCost (D) frobPair frobRidge B
        (fun j => quadFeature (x j)) i β γ (quadFeature y) ≤
          gap + (b - frobPair (quadFeature y) θ) ^ 2 / (2 * n) := l1
    rw [e]
    have hr0 : 0 ≤ (b - frobPair (quadFeature y) θ) ^ 2 / (2 * n) := by positivity
    nlinarith [sq_nonneg (gap - (b - frobPair (quadFeature y) θ) ^ 2 / (2 * n))]
  have hI4 := integrable_frobPair_quadFeature_pow (hDH θ hθ) (j := 4) (by norm_num)
  have hresI : Integrable (fun y : Fin d → ℝ => (b - frobPair (quadFeature y) θ) ^ 4)
      (stdGaussianPoint d) := by
    have e : (fun y : Fin d → ℝ => (b - frobPair (quadFeature y) θ) ^ 4) = fun y =>
        ∑ j ∈ range 5, (frobPair (quadFeature y) θ) ^ j * (-1) ^ j * b ^ (4 - j) * (Nat.choose 4 j) := by
      funext y
      rw [show b - frobPair (quadFeature y) θ = -(frobPair (quadFeature y) θ) + b by ring, add_pow]
      apply sum_congr rfl; intro j _; rw [neg_pow]; ring
    rw [e]
    refine integrable_finsetSum _ fun j hj => ?_
    have hj4 : j ≤ 4 := Nat.lt_succ_iff.1 (mem_range.1 hj)
    exact ((((integrable_frobPair_quadFeature_pow (hDH θ hθ) hj4).mul_const _).mul_const _).mul_const _)
  have hbig : Integrable (fun y : Fin d → ℝ =>
      2 * gap ^ 2 + 2 * ((b - frobPair (quadFeature y) θ) ^ 4 / (4 * (n : ℝ) ^ 2)))
      (stdGaussianPoint d) :=
    (integrable_const _).add ((hresI.div_const _).const_mul 2)
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _) hbig
    (Filter.Eventually.of_forall hpt)
  rw [integral_add (integrable_const _) ((hresI.div_const _).const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_div] at hmono
  have hr4 := integral_resid_fourth_le hd (hDH θ hθ) b
  have hr4' : ∫ y, (b - frobPair (quadFeature y) θ) ^ 4 ∂stdGaussianPoint d ≤
      120 * ((L + η) / β) ^ 2 :=
    hr4.trans (by gcongr)
  have hq : 2 * ((∫ y, (b - frobPair (quadFeature y) θ) ^ 4 ∂stdGaussianPoint d) /
      (4 * (n : ℝ) ^ 2)) ≤ 60 / (n : ℝ) ^ 2 * ((L + η) / β) ^ 2 := by
    have e1 : 2 * ((∫ y, (b - frobPair (quadFeature y) θ) ^ 4 ∂stdGaussianPoint d) /
        (4 * (n : ℝ) ^ 2)) = (∫ y, (b - frobPair (quadFeature y) θ) ^ 4 ∂stdGaussianPoint d) /
        (2 * (n : ℝ) ^ 2) := by ring
    rw [e1]
    calc (∫ y, (b - frobPair (quadFeature y) θ) ^ 4 ∂stdGaussianPoint d) / (2 * (n : ℝ) ^ 2)
        ≤ 120 * ((L + η) / β) ^ 2 / (2 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hr4' (by positivity)
      _ = 60 / (n : ℝ) ^ 2 * ((L + η) / β) ^ 2 := by ring
  have hexp : 60 / (n : ℝ) ^ 2 * ((L + η) / β) ^ 2 =
      60 / (n : ℝ) ^ 2 * (L / β) ^ 2 + η * (60 / (n : ℝ) ^ 2 * (2 * L + η) / β ^ 2) := by
    field_simp; ring
  have hη2 : 2 * gap ^ 2 ≤ η * 2 := by nlinarith
  have hc : η * (60 / (n : ℝ) ^ 2 * (2 * L + η) / β ^ 2) ≤ η * (60 / (n : ℝ) ^ 2 * (2 * L + 1) / β ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hη0.le
    gcongr
  nlinarith

/-- `E Δᵢ² ≤ 60 E F(I,0)² / (n² β²)`. -/
theorem integral_insertion_sq_le_anchor_gen (hd : 0 < d) (hD1 : (1 : SqMat d) ∈ D)
    (hDH : ∀ θ ∈ D, θ.IsHermitian) (hBc : ContinuousOn B D) (hB0 : ∀ θ ∈ D, 0 ≤ B θ) (hB1 : B 1 = 0) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ)
    (i : Fin n) :
    ∫ x, (phiGen D B β γ x - looValueGen D B β γ i x) ^ 2 ∂stdGaussianSample d n ≤
      60 / ((n : ℝ) ^ 2 * β ^ 2) *
        ∫ x, (objF frobPair frobRidge (fun j => quadFeature (x j)) β 1 0) ^ 2 ∂stdGaussianSample d n := by
  have hΦ := memLp_phiGen (n := n) D B hd hD1 hBc hB0 hB1 hβ.le hγ
  have hM := memLp_looValueGen (n := n) D B hd hD1 hBc hB0 hB1 hβ.le hγ i
  have hdiff : Integrable (fun x => (phiGen D B β γ x - looValueGen D B β γ i x) ^ 2)
      (stdGaussianSample d n) := (hΦ.sub hM).integrable_sq
  have hA := (memLp_objF_anchor (n := n) hd β).integrable_sq
  have key := integral_pi_update (fun _ : Fin n => stdGaussianPoint d) i hdiff
  rw [show stdGaussianSample d n = Measure.pi fun _ : Fin n => stdGaussianPoint d from rfl, key]
  simp_rw [looValueGen_update]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => integral_nonneg fun y =>
    sq_nonneg _) (hA.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  refine (integral_insertion_sq_le_gen D B hd hD1 hDH hB0 hB1 hβ hγ i x).trans ?_
  have hL0 : 0 ≤ looF frobPair frobRidge (fun j => quadFeature (x j)) i β 1 0 :=
    looF_nonneg _ _ _ hβ.le frobRidge_nonneg _ _
  have hLA := looF_le_objF (fun j => quadFeature (x j)) i (β := β) 1 0
  have : (looF frobPair frobRidge (fun j => quadFeature (x j)) i β 1 0) ^ 2 ≤
      (objF frobPair frobRidge (fun j => quadFeature (x j)) β 1 0) ^ 2 :=
    pow_le_pow_left₀ hL0 hLA 2
  calc 60 / (n : ℝ) ^ 2 * (looF frobPair frobRidge (fun j => quadFeature (x j)) i β 1 0 / β) ^ 2
      = 60 / ((n : ℝ) ^ 2 * β ^ 2) *
          (looF frobPair frobRidge (fun j => quadFeature (x j)) i β 1 0) ^ 2 := by
        rw [div_pow]; ring
    _ ≤ 60 / ((n : ℝ) ^ 2 * β ^ 2) *
          (objF frobPair frobRidge (fun j => quadFeature (x j)) β 1 0) ^ 2 :=
        mul_le_mul_of_nonneg_left this (by positivity)

theorem variance_phiGen_le (hd : 0 < d) (hn : 0 < n) (hD1 : (1 : SqMat d) ∈ D)
    (hDH : ∀ θ ∈ D, θ.IsHermitian) (hBc : ContinuousOn B D) (hB0 : ∀ θ ∈ D, 0 ≤ B θ) (hB1 : B 1 = 0) {β γ : ℝ} (hβ : 0 < β)
    (hγ : 0 ≤ γ) :
    KSVarianceW (stdGaussianSample d n) (D) B β γ
      (fun g i => quadFeature (g i)) (60 * (30 + 8 * β ^ 2) / (n * β ^ 2)) := by
  unfold KSVarianceW
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΦ := memLp_phiGen (n := n) D B hd hD1 hBc hB0 hB1 hβ.le hγ
  have hES := efronStein_pi (fun _ : Fin n => stdGaussianPoint d) (f := phiGen D B β γ)
    (measurable_phiGen D B hD1 hBc hB0 hβ.le hγ) hΦ.integrable_sq
    (fun i => looValueGen D B β γ i) (fun i => measurable_looValueGen D B hD1 hBc hB0 hβ.le hγ i)
    (fun i => (memLp_looValueGen D B hd hD1 hBc hB0 hB1 hβ.le hγ i).integrable_sq)
    (fun i x y => looValueGen_update D B β γ i x y)
  have hEA := integral_objF_anchor_sq_le (n := n) hd hn β
  refine hES.trans ?_
  calc ∑ i, ∫ x, (phiGen D B β γ x - looValueGen D B β γ i x) ^ 2 ∂(Measure.pi fun _ : Fin n => stdGaussianPoint d)
      ≤ ∑ _i : Fin n, 60 / ((n : ℝ) ^ 2 * β ^ 2) * (30 + 8 * β ^ 2) := by
        apply sum_le_sum; intro i _
        refine (integral_insertion_sq_le_anchor_gen D B hd hD1 hDH hBc hB0 hB1 hβ hγ i).trans ?_
        gcongr
    _ = 60 * (30 + 8 * β ^ 2) / (n * β ^ 2) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end Gen

/-! ### The Gaussian side on a general domain -/

section GenG

variable (D : Set (SqMat d)) (B : SqMat d → ℝ)

theorem measurable_phiGGen (hD1 : (1 : SqMat d) ∈ D) (hBc : ContinuousOn B D)
    (hB0 : ∀ θ ∈ D, 0 ≤ B θ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Measurable fun X : Fin n → MatE d => barrierPhi D frobPair frobRidge B (featG X) β γ := by
  have hne0 : Nonempty (D × ℝ) := ⟨(⟨1, hD1⟩, 0)⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (D × ℝ)
  have : Nonempty S := by
    obtain ⟨s, hs⟩ := hSd.nonempty
    exact ⟨⟨s, hs⟩⟩
  have hcount : Countable S := hSc.to_subtype
  have hB : Continuous fun p : D × ℝ => B (p.1 : SqMat d) :=
    (continuousOn_iff_continuous_domRestrict.1 hBc).comp continuous_fst
  have hθ : Continuous fun p : D × ℝ => (p.1 : SqMat d) := continuous_subtype_val.comp continuous_fst
  have hpar : ∀ X : Fin n → MatE d, Continuous fun p : D × ℝ =>
      objF frobPair frobRidge (featG X) β p.1 p.2 + γ * B p.1 := by
    intro X
    have hs : Continuous fun p : D × ℝ => ∑ i, (p.2 - frobPair (featG X i) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ =>
        (continuous_snd.sub ((continuous_frobPair_right _).comp hθ)).pow 2
    show Continuous fun p : D × ℝ =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - frobPair (featG X i) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * B (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add (continuous_const.mul
      ((continuous_frobRidge.comp hθ).add (continuous_snd.pow 2)))).add (continuous_const.mul hB)
  have hsam : ∀ p : D × ℝ, Continuous fun X : Fin n → MatE d =>
      objF frobPair frobRidge (featG X) β p.1 p.2 + γ * B p.1 := by
    intro p
    have hs : Continuous fun X : Fin n → MatE d =>
        ∑ i, (p.2 - frobPair (featG X i) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ => (continuous_const.sub ((continuous_frobPair_left _).comp
        (continuous_gaussRow.comp (continuous_apply i)))).pow 2
    show Continuous fun X : Fin n → MatE d =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - frobPair (featG X i) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * B (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add continuous_const).add continuous_const
  have heq : (fun X : Fin n → MatE d => barrierPhi D frobPair frobRidge B (featG X) β γ) =
      fun X => ⨅ s : S, (objF frobPair frobRidge (featG X) β s.1.1 s.1.2 + γ * B s.1.1) := by
    funext X
    exact iInf_eq_iInf_dense (hpar X) (bddBelow_barrier hβ hγ frobRidge_nonneg hB0) hSd
  rw [heq]
  exact Measurable.iInf fun s => (hsam s.1).measurable

theorem integrable_phiGGen (hd : 0 < d) (hD1 : (1 : SqMat d) ∈ D) (hBc : ContinuousOn B D)
    (hB0 : ∀ θ ∈ D, 0 ≤ B θ) (hB1 : B 1 = 0) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Integrable (fun X : Fin n → MatE d => barrierPhi D frobPair frobRidge B (featG X) β γ)
      (designMeasure (MatE d) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : (fun X : Fin 0 → MatE d => barrierPhi D frobPair frobRidge B (featG X) β γ) =
        fun _ => barrierPhi D frobPair frobRidge B (featG (fun i : Fin 0 => i.elim0)) β γ := by
      funext X; congr 2; funext i; exact i.elim0
    rw [hc]; exact integrable_const _
  obtain ⟨hFi, -, -, -⟩ := anchor_moments (n := n) hd hn β
  refine hFi.mono' (measurable_phiGGen D B hD1 hBc hB0 hβ hγ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => ?_)
  have h0 : 0 ≤ barrierPhi D frobPair frobRidge B (featG X) β γ := by
    have : Nonempty (D × ℝ) := ⟨(⟨1, hD1⟩, 0)⟩
    unfold barrierPhi
    exact le_ciInf fun p => add_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)
      (mul_nonneg hγ (hB0 _ p.1.2))
  have h1 := barrierPhi_le (pair := frobPair) (Z := featG X) hβ hγ frobRidge_nonneg hB0 hD1 0
  rw [hB1, mul_zero, add_zero] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

end GenG

/-! ### Instantiation: the spectral box -/

theorem continuousOn_boxBarrier {m M : ℝ} :
    ContinuousOn (boxBarrier m M : SqMat d → ℝ) (boxDomain d m M) := by
  intro R hR
  apply ContinuousAt.continuousWithinAt
  unfold boxBarrier
  obtain ⟨-, hlo, hhi, -⟩ := hR
  have h1 : Continuous fun R : SqMat d => (R - m • (1 : SqMat d)).det :=
    (continuous_id.sub continuous_const).matrix_det
  have h2 : Continuous fun R : SqMat d => (M • (1 : SqMat d) - R).det :=
    (continuous_const.sub continuous_id).matrix_det
  exact (((h1.continuousAt.log hlo.det_pos.ne').neg).sub
    (h2.continuousAt.log hhi.det_pos.ne')).add continuousAt_const

/-- **`LowerKSVarianceInput` holds** with `Cv = 2280` (any `n0`). -/
theorem lowerKSVarianceInput_holds (n0 : ℝ) : LowerKSVarianceInput 2280 n0 := by
  intro d n β γ f hd hn hβ hβ1 hγ _ hf hf1
  have ha : f / 98 < 1 := by linarith
  have hb : 1 < 2450 / f := by rw [lt_div_iff₀ hf]; linarith
  have h := variance_phiGen_le (n := n) (boxDomain d (f / 98) (2450 / f)) (boxBarrier (f / 98) (2450 / f))
    (by omega) (by omega) (one_mem_boxDomain ha hb) (fun θ hθ => hθ.1) continuousOn_boxBarrier
    (fun θ hθ => boxBarrier_nonneg ha hb hθ) (boxBarrier_one ha hb) hβ hγ.le
  unfold KSVarianceW at h ⊢
  refine h.trans ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : β ^ 2 ≤ 1 := by nlinarith
  have h3 : 60 * (30 + 8 * β ^ 2) ≤ 2280 := by nlinarith
  have h4 : (0 : ℝ) ≤ β ^ 2 * n := by positivity
  have h5 := mul_le_mul_of_nonneg_right h3 h4
  calc 60 * (30 + 8 * β ^ 2) * (β ^ 2 * n) ≤ 2280 * (β ^ 2 * n) := h5
    _ = 2280 * (n * β ^ 2) := by ring

/-- **`LowerBoxIntegrability` holds.** -/
theorem lowerBoxIntegrability_holds : LowerBoxIntegrability := by
  intro d n β γ f hd hβ hγ hf hf1
  have ha : f / 98 < 1 := by linarith
  have hb : 1 < 2450 / f := by rw [lt_div_iff₀ hf]; linarith
  have hD1 := one_mem_boxDomain (d := d) ha hb
  have hB0 : ∀ θ ∈ boxDomain d (f / 98) (2450 / f), 0 ≤ boxBarrier (f / 98) (2450 / f) θ :=
    fun θ hθ => boxBarrier_nonneg ha hb hθ
  exact ⟨memLp_phiGen (n := n) _ _ (by omega) hD1 continuousOn_boxBarrier hB0 (boxBarrier_one ha hb)
      hβ.le hγ.le,
    integrable_phiGGen (n := n) _ _ (by omega) hD1 continuousOn_boxBarrier hB0 (boxBarrier_one ha hb)
      hβ.le hγ.le⟩

end EllipsoidFitting.TighterWindow
