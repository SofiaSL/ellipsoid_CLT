import Mathlib
import tighter.efron_stein
import tighter.comparison_anchor
import tighter.features_regularity

/-!
# KS (26), actual side: the variance of the barrier objective via Efron–Stein

For `g ∼ stdGaussianSample d n`, `Wᵢ = (gᵢgᵢᵀ - I)/√d`, `D = R_d°`, `B = -log det`, `β > 0`,
`γ ≥ 0`:

`Var Φ_W(D, B; β, γ) ≤ 60 (30 + 8β²) / (n β²)`   (`variance_barrierPhi_std_le`).

Proof (formalized): Efron–Stein (A05, `efronStein_pi`) with the leave-one-out values `m⁽ⁱ⁾`
(which do not depend on row `i`); `0 ≤ Φ - m⁽ⁱ⁾ = Δᵢ ≤ gap(p) + (b - ⟨Wᵢ, θ⟩)²/2n` for every
competitor `p = (θ, b)` (KS (36)); for a near-minimizer of the leave-one-out problem
`β (frobRidge θ + b²) ≤ m⁽ⁱ⁾ + η ≤ F⁽ⁱ⁾(I, 0) + η`; integrating out row `i` with the (F1) bound
`E (b - ⟨W, θ⟩)⁴ ≤ 120 (frobRidge θ + b²)²` gives `E Δᵢ² ≤ 60 E F(I,0)² / (n²β²)`, and
`E F(I,0)² ≤ 30 + 8β²`. This discharges `KSVarianceW`; corollary `fit_prob_le_decoupled_std'`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {d n : ℕ}

/-- Leave-one-out integrand. -/
noncomputable def looIntegrand (β γ : ℝ) (i : Fin n) (x : Fin n → Fin d → ℝ)
    (p : traceDomain d × ℝ) : ℝ :=
  looF frobPair frobRidge (fun j => quadFeature (x j)) i β p.1 p.2 + γ * logDetBarrier (p.1 : SqMat d)

/-- The leave-one-out value `m⁽ⁱ⁾` of the actual model. -/
noncomputable def looValueStd (β γ : ℝ) (i : Fin n) (x : Fin n → Fin d → ℝ) : ℝ :=
  looValue (traceDomain d) frobPair frobRidge logDetBarrier (fun j => quadFeature (x j)) i β γ

/-- The barrier value `Φ` of the actual model. -/
noncomputable def phiStd (β γ : ℝ) (x : Fin n → Fin d → ℝ) : ℝ :=
  barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (fun j => quadFeature (x j)) β γ

theorem continuous_looIntegrand_param (β γ : ℝ) (i : Fin n) (x : Fin n → Fin d → ℝ) :
    Continuous (looIntegrand β γ i x) := by
  have hB : Continuous fun p : traceDomain d × ℝ => logDetBarrier (p.1 : SqMat d) :=
    (continuousOn_iff_continuous_domRestrict.1 continuousOn_logDetBarrier).comp continuous_fst
  have hθ : Continuous fun p : traceDomain d × ℝ => (p.1 : SqMat d) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous fun p : traceDomain d × ℝ =>
      ∑ j ∈ univ.erase i, (p.2 - frobPair (quadFeature (x j)) (p.1 : SqMat d)) ^ 2 :=
    continuous_finsetSum _ fun j _ =>
      (continuous_snd.sub ((continuous_frobPair_right _).comp hθ)).pow 2
  have hr : Continuous fun p : traceDomain d × ℝ => frobRidge (p.1 : SqMat d) :=
    continuous_frobRidge.comp hθ
  show Continuous fun p : traceDomain d × ℝ =>
    (1 / (2 * (n : ℝ))) * ∑ j ∈ univ.erase i,
      (p.2 - frobPair (quadFeature (x j)) (p.1 : SqMat d)) ^ 2 +
      β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * logDetBarrier (p.1 : SqMat d)
  exact ((continuous_const.mul hs).add (continuous_const.mul (hr.add (continuous_snd.pow 2)))).add
    (continuous_const.mul hB)

theorem continuous_looIntegrand_sample (β γ : ℝ) (i : Fin n) (p : traceDomain d × ℝ) :
    Continuous fun x : Fin n → Fin d → ℝ => looIntegrand β γ i x p := by
  have hs : Continuous fun x : Fin n → Fin d → ℝ =>
      ∑ j ∈ univ.erase i, (p.2 - frobPair (quadFeature (x j)) (p.1 : SqMat d)) ^ 2 :=
    continuous_finsetSum _ fun j _ => (continuous_const.sub ((continuous_frobPair_left _).comp
      (continuous_quadFeature.comp (continuous_apply j)))).pow 2
  show Continuous fun x : Fin n → Fin d → ℝ =>
    (1 / (2 * (n : ℝ))) * ∑ j ∈ univ.erase i,
      (p.2 - frobPair (quadFeature (x j)) (p.1 : SqMat d)) ^ 2 +
      β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * logDetBarrier (p.1 : SqMat d)
  exact ((continuous_const.mul hs).add continuous_const).add continuous_const

theorem measurable_looValueStd {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : Fin n) :
    Measurable (looValueStd (d := d) β γ i) := by
  have hne0 : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (traceDomain d × ℝ)
  have : Nonempty S := by
    obtain ⟨s, hs⟩ := hSd.nonempty
    exact ⟨⟨s, hs⟩⟩
  have hcount : Countable S := hSc.to_subtype
  have heq : looValueStd (d := d) β γ i = fun x => ⨅ s : S, looIntegrand β γ i x s := by
    funext x
    refine iInf_eq_iInf_dense (continuous_looIntegrand_param β γ i x) ?_ hSd
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact add_nonneg (looF_nonneg _ _ _ hβ frobRidge_nonneg _ _)
      (mul_nonneg hγ (logDetBarrier_nonneg p.1.2))
  rw [heq]
  exact Measurable.iInf fun s => (continuous_looIntegrand_sample β γ i s.1).measurable

theorem looValueStd_update (β γ : ℝ) (i : Fin n) (x : Fin n → Fin d → ℝ) (y : Fin d → ℝ) :
    looValueStd β γ i (Function.update x i y) = looValueStd β γ i x := by
  unfold looValueStd looValue looF
  congr 1; funext p; congr 3
  apply sum_congr rfl; intro j hj
  simp only [Function.update_of_ne (ne_of_mem_erase hj)]

theorem features_update (x : Fin n → Fin d → ℝ) (i : Fin n) (y : Fin d → ℝ) :
    (fun j => quadFeature (Function.update x i y j)) =
      Function.update (fun j => quadFeature (x j)) i (quadFeature y) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem looF_le_objF (Z : Fin n → SqMat d) (i : Fin n) {β : ℝ} (θ : SqMat d) (b : ℝ) :
    looF frobPair frobRidge Z i β θ b ≤ objF frobPair frobRidge Z β θ b := by
  unfold looF objF
  have : ∑ j ∈ univ.erase i, (b - frobPair (Z j) θ) ^ 2 ≤ ∑ j, (b - frobPair (Z j) θ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _
  have hc : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hc]

theorem looValueStd_nonneg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : Fin n)
    (x : Fin n → Fin d → ℝ) : 0 ≤ looValueStd β γ i x := by
  have : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  unfold looValueStd looValue
  exact le_ciInf fun p => add_nonneg (looF_nonneg _ _ _ hβ frobRidge_nonneg _ _)
    (mul_nonneg hγ (logDetBarrier_nonneg p.1.2))

theorem bddBelow_looValue {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : Fin n)
    (x : Fin n → Fin d → ℝ) :
    BddBelow (Set.range fun p : traceDomain d × ℝ =>
      looF frobPair frobRidge (fun j => quadFeature (x j)) i β p.1 p.2 +
        γ * logDetBarrier (p.1 : SqMat d)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact add_nonneg (looF_nonneg _ _ _ hβ frobRidge_nonneg _ _)
    (mul_nonneg hγ (logDetBarrier_nonneg p.1.2))

theorem looValueStd_le_anchor {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : Fin n)
    (x : Fin n → Fin d → ℝ) :
    looValueStd β γ i x ≤ looF frobPair frobRidge (fun j => quadFeature (x j)) i β 1 0 := by
  have := ciInf_le (bddBelow_looValue hβ hγ i x) (⟨1, one_mem_traceDomain⟩, 0)
  simp only [logDetBarrier_one, mul_zero, add_zero] at this
  exact this

theorem phiStd_nonneg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin n → Fin d → ℝ) :
    0 ≤ phiStd β γ x := by
  have : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  unfold phiStd barrierPhi
  exact le_ciInf fun p => add_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)
    (mul_nonneg hγ (logDetBarrier_nonneg p.1.2))

/-- `m⁽ⁱ⁾ ∈ L²`. -/
theorem memLp_looValueStd (hd : 0 < d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : Fin n) :
    MemLp (looValueStd (d := d) β γ i) 2 (stdGaussianSample d n) := by
  refine (memLp_objF_anchor (n := n) hd β).mono
    (measurable_looValueStd hβ hγ i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (looValueStd_nonneg hβ hγ i x),
    abs_of_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)]
  exact (looValueStd_le_anchor hβ hγ i x).trans (looF_le_objF _ i 1 0)

/-! ### The row-`i` integral of `Δᵢ²` -/

/-- Pointwise in the other rows: `∫ Δᵢ(y)² dy ≤ (60/n²) (F⁽ⁱ⁾(I,0)/β)²`. -/
theorem integral_insertion_sq_le (hd : 0 < d) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (i : Fin n)
    (x : Fin n → Fin d → ℝ) :
    ∫ y, (phiStd β γ (Function.update x i y) - looValueStd β γ i x) ^ 2 ∂stdGaussianPoint d ≤
      60 / (n : ℝ) ^ 2 * (looF frobPair frobRidge (fun j => quadFeature (x j)) i β 1 0 / β) ^ 2 := by
  have hne : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  set L := looF frobPair frobRidge (fun j => quadFeature (x j)) i β 1 0
  set m := looValueStd β γ i x
  have hL : 0 ≤ L := looF_nonneg _ _ _ hβ.le frobRidge_nonneg _ _
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this
  -- insertion identity
  have hΔ : ∀ y, phiStd β γ (Function.update x i y) - m =
      insertionCost (traceDomain d) frobPair frobRidge logDetBarrier
        (fun j => quadFeature (x j)) i β γ (quadFeature y) := by
    intro y; unfold phiStd insertionCost; rw [features_update]; rfl
  apply le_of_forall_small_mul (c := 2 + 60 / (n : ℝ) ^ 2 * (2 * L + 1) / β ^ 2)
  intro η hη0 hη1
  -- a near-minimizer of the leave-one-out problem
  have hlt : m < m + η := by linarith
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (show (⨅ p : traceDomain d × ℝ,
      looF frobPair frobRidge (fun j => quadFeature (x j)) i β p.1 p.2 +
        γ * logDetBarrier (p.1 : SqMat d)) < m + η from hlt)
  obtain ⟨⟨θ, hθ⟩, b⟩ := p
  simp only at hp
  set gap := looF frobPair frobRidge (fun j => quadFeature (x j)) i β θ b +
    γ * logDetBarrier θ - m
  have hgap0 : 0 ≤ gap := by
    have := ciInf_le (bddBelow_looValue hβ.le hγ i x) (⟨θ, hθ⟩, b)
    simp only [gap]; unfold m looValueStd looValue; linarith
  have hgap1 : gap < η := by simp only [gap]; linarith
  -- size of the competitor
  have hsize : β * (frobRidge θ + b ^ 2) ≤ L + η := by
    have h1 : β * (frobRidge θ + b ^ 2) ≤ looF frobPair frobRidge (fun j => quadFeature (x j)) i β θ b := by
      unfold looF
      have : 0 ≤ ∑ j ∈ univ.erase i, (b - frobPair (quadFeature (x j)) θ) ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      have : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
      nlinarith
    have h2 : 0 ≤ γ * logDetBarrier θ := mul_nonneg hγ (logDetBarrier_nonneg hθ)
    have h3 := looValueStd_le_anchor hβ.le hγ i x
    simp only [gap] at hgap1
    linarith
  have hs0 : 0 ≤ frobRidge θ + b ^ 2 := add_nonneg (frobRidge_nonneg θ) (sq_nonneg b)
  have hsz : frobRidge θ + b ^ 2 ≤ (L + η) / β := by rw [le_div_iff₀ hβ]; linarith
  -- pointwise bound on Δ²
  have hpt : ∀ y, (phiStd β γ (Function.update x i y) - m) ^ 2 ≤
      2 * gap ^ 2 + 2 * ((b - frobPair (quadFeature y) θ) ^ 4 / (4 * (n : ℝ) ^ 2)) := by
    intro y
    rw [hΔ]
    have l0 := insertionCost_nonneg ⟨1, one_mem_traceDomain⟩ frobPair
      (fun j => quadFeature (x j)) i hβ.le hγ frobRidge_nonneg
      (fun R hR => logDetBarrier_nonneg hR) (quadFeature y)
    have l1 := insertionCost_le frobPair (fun j => quadFeature (x j)) i hβ.le hγ frobRidge_nonneg
      (fun R hR => logDetBarrier_nonneg hR) (quadFeature y) hθ b
    have e : (b - frobPair (quadFeature y) θ) ^ 4 / (4 * (n : ℝ) ^ 2) =
        ((b - frobPair (quadFeature y) θ) ^ 2 / (2 * n)) ^ 2 := by field_simp; ring
    have l1' : insertionCost (traceDomain d) frobPair frobRidge logDetBarrier
        (fun j => quadFeature (x j)) i β γ (quadFeature y) ≤
          gap + (b - frobPair (quadFeature y) θ) ^ 2 / (2 * n) := l1
    rw [e]
    have hr0 : 0 ≤ (b - frobPair (quadFeature y) θ) ^ 2 / (2 * n) := by positivity
    nlinarith [sq_nonneg (gap - (b - frobPair (quadFeature y) θ) ^ 2 / (2 * n))]
  have hI4 := integrable_frobPair_quadFeature_pow hθ.1.1 (j := 4) (by norm_num)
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
    exact ((((integrable_frobPair_quadFeature_pow hθ.1.1 hj4).mul_const _).mul_const _).mul_const _)
  have hbig : Integrable (fun y : Fin d → ℝ =>
      2 * gap ^ 2 + 2 * ((b - frobPair (quadFeature y) θ) ^ 4 / (4 * (n : ℝ) ^ 2)))
      (stdGaussianPoint d) :=
    (integrable_const _).add ((hresI.div_const _).const_mul 2)
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _) hbig
    (Filter.Eventually.of_forall hpt)
  rw [integral_add (integrable_const _) ((hresI.div_const _).const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_div] at hmono
  have hr4 := integral_resid_fourth_le hd hθ.1.1 b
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
theorem integral_insertion_sq_le_anchor (hd : 0 < d) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ)
    (i : Fin n) :
    ∫ x, (phiStd β γ x - looValueStd β γ i x) ^ 2 ∂stdGaussianSample d n ≤
      60 / ((n : ℝ) ^ 2 * β ^ 2) *
        ∫ x, (objF frobPair frobRidge (fun j => quadFeature (x j)) β 1 0) ^ 2 ∂stdGaussianSample d n := by
  have hΦ := memLp_barrierPhi_std (n := n) hd hβ.le hγ
  have hM := memLp_looValueStd (n := n) hd hβ.le hγ i
  have hdiff : Integrable (fun x => (phiStd β γ x - looValueStd β γ i x) ^ 2)
      (stdGaussianSample d n) := (hΦ.sub hM).integrable_sq
  have hA := (memLp_objF_anchor (n := n) hd β).integrable_sq
  have key := integral_pi_update (fun _ : Fin n => stdGaussianPoint d) i hdiff
  rw [show stdGaussianSample d n = Measure.pi fun _ : Fin n => stdGaussianPoint d from rfl, key]
  simp_rw [looValueStd_update]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => integral_nonneg fun y =>
    sq_nonneg _) (hA.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  refine (integral_insertion_sq_le hd hβ hγ i x).trans ?_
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

/-! ### The anchor second moment -/

theorem integral_chiSq_sub_fourth (d : ℕ) :
    ∫ g, (chiSq d g - d) ^ 4 ∂stdGaussianPi d ≤ 60 * (d : ℝ) ^ 2 := by
  have h := weighted_chisq_fourth (d := d) (fun _ => 1)
  have e : ∀ g : Fin d → ℝ, ∑ k, (1 : ℝ) * (g k ^ 2 - 1) = chiSq d g - d := by
    intro g; simp [chiSq, sum_sub_distrib]
  simp only [e, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact h

/-- `E F_W(I, 0; β)² ≤ 30 + 8β²`. -/
theorem integral_objF_anchor_sq_le (hd : 0 < d) (hn : 0 < n) (β : ℝ) :
    ∫ x, (objF frobPair frobRidge (fun j => quadFeature (x j)) β 1 0) ^ 2 ∂stdGaussianSample d n ≤
      30 + 8 * β ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Y : Fin n → (Fin n → Fin d → ℝ) → ℝ := fun i x => (chiSq d (x i) - d) ^ 2 / d
  have hpt : ∀ x : Fin n → Fin d → ℝ,
      (objF frobPair frobRidge (fun j => quadFeature (x j)) β 1 0) ^ 2 ≤
        (1 / (2 * n)) * ∑ i, Y i x ^ 2 + 8 * β ^ 2 := by
    intro x
    rw [objF_anchor_eq hd]
    have hcs : (∑ i, Y i x) ^ 2 ≤ n * ∑ i, Y i x ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => Y i x)
      simpa using this
    have e : (1 / (2 * (n : ℝ)) * ∑ i, Y i x + 2 * β) ^ 2 ≤
        2 * (1 / (2 * (n : ℝ)) * ∑ i, Y i x) ^ 2 + 2 * (2 * β) ^ 2 := by
      nlinarith [sq_nonneg (1 / (2 * (n : ℝ)) * ∑ i, Y i x - 2 * β)]
    have e2 : 2 * (1 / (2 * (n : ℝ)) * ∑ i, Y i x) ^ 2 ≤ 1 / (2 * n) * ∑ i, Y i x ^ 2 := by
      rw [mul_pow, div_pow]
      have : 2 * (1 ^ 2 / (2 * (n : ℝ)) ^ 2 * (∑ i, Y i x) ^ 2) =
          (∑ i, Y i x) ^ 2 / (2 * n ^ 2) := by field_simp
      rw [this, div_le_iff₀ (by positivity)]
      have : (1 / (2 * (n : ℝ)) * ∑ i, Y i x ^ 2) * (2 * n ^ 2) = n * ∑ i, Y i x ^ 2 := by
        field_simp
      linarith
    show (1 / (2 * (n : ℝ)) * ∑ i, (chiSq d (x i) - d) ^ 2 / d + 2 * β) ^ 2 ≤ _
    nlinarith
  have hYi : ∀ i, Integrable (fun x => Y i x ^ 2) (stdGaussianSample d n) := by
    intro i
    have : (fun x : Fin n → Fin d → ℝ => Y i x ^ 2) = fun x => (chiSq d (x i) - d) ^ 4 / (d : ℝ) ^ 2 := by
      funext x; simp only [Y]; ring
    rw [this]; exact (integrable_chiSq_comp i 4).div_const _
  have hbig : Integrable (fun x => (1 / (2 * (n : ℝ))) * ∑ i, Y i x ^ 2 + 8 * β ^ 2)
      (stdGaussianSample d n) :=
    ((integrable_finsetSum _ fun i _ => hYi i).const_mul _).add (integrable_const _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hbig
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_add ((integrable_finsetSum _ fun i _ => hYi i).const_mul _) (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun i _ => hYi i]
  have hEi : ∀ i, ∫ x, Y i x ^ 2 ∂stdGaussianSample d n ≤ 60 := by
    intro i
    have hm : AEStronglyMeasurable (fun x : Fin d → ℝ => (chiSq d x - d) ^ 4 / (d : ℝ) ^ 2)
        (stdGaussianPi d) := ((integrable_chiSq_sub_pow d 4).div_const _).1
    have : (fun x : Fin n → Fin d → ℝ => Y i x ^ 2) =
        fun x => (fun z : Fin d → ℝ => (chiSq d z - d) ^ 4 / (d : ℝ) ^ 2) (x i) := by
      funext x; simp only [Y]; ring
    rw [this, integral_comp_eval_std i _ hm, integral_div]
    rw [div_le_iff₀ (by positivity)]
    linarith [integral_chiSq_sub_fourth d]
  have hs : ∑ i, ∫ x, Y i x ^ 2 ∂stdGaussianSample d n ≤ n * 60 := by
    calc ∑ i, ∫ x, Y i x ^ 2 ∂stdGaussianSample d n ≤ ∑ _i : Fin n, (60 : ℝ) :=
          sum_le_sum fun i _ => hEi i
      _ = n * 60 := by simp
  have : 1 / (2 * (n : ℝ)) * ∑ i, ∫ x, Y i x ^ 2 ∂stdGaussianSample d n ≤ 30 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  linarith

/-! ### KS (26) for the actual features -/

/-- **KS (26), actual side**: `Var Φ_W(R_d°, B₊; β, γ) ≤ 60 (30 + 8β²)/(n β²)`. -/
theorem variance_barrierPhi_std_le (hd : 0 < d) (hn : 0 < n) {β γ : ℝ} (hβ : 0 < β)
    (hγ : 0 ≤ γ) :
    KSVarianceW (stdGaussianSample d n) (traceDomain d) logDetBarrier β γ
      (fun g i => quadFeature (g i)) (60 * (30 + 8 * β ^ 2) / (n * β ^ 2)) := by
  unfold KSVarianceW
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΦ := memLp_barrierPhi_std (n := n) hd hβ.le hγ
  have hES := efronStein_pi (fun _ : Fin n => stdGaussianPoint d) (f := phiStd (d := d) β γ)
    (measurable_barrierPhi_std β γ hβ.le hγ) hΦ.integrable_sq
    (fun i => looValueStd β γ i) (fun i => measurable_looValueStd hβ.le hγ i)
    (fun i => (memLp_looValueStd hd hβ.le hγ i).integrable_sq)
    (fun i x y => looValueStd_update β γ i x y)
  have hEA := integral_objF_anchor_sq_le (n := n) hd hn β
  refine hES.trans ?_
  calc ∑ i, ∫ x, (phiStd β γ x - looValueStd β γ i x) ^ 2 ∂(Measure.pi fun _ : Fin n => stdGaussianPoint d)
      ≤ ∑ _i : Fin n, 60 / ((n : ℝ) ^ 2 * β ^ 2) * (30 + 8 * β ^ 2) := by
        apply sum_le_sum; intro i _
        refine (integral_insertion_sq_le_anchor hd hβ hγ i).trans ?_
        gcongr
    _ = 60 * (30 + 8 * β ^ 2) / (n * β ^ 2) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Corollary: the decoupled UNSAT assembly on the actual model with `KSVarianceW` discharged
(`V = 60 (30 + 8β²)/(n β²)`). Remaining named hypotheses: `KSMeanBound`, `KSRidgeSmallBall`. -/
theorem fit_prob_le_decoupled_std' (hd : 0 < d) {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') (hn : 0 < n) {β γ ε h h' c T A : ℝ} {p_sb : ℝ≥0∞}
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε < 1) (hh : 0 < h) (hh' : 0 < h')
    (hc : 0 < c) (hT : 0 < T) (G : Ω' → Fin n → SqMat d)
    (hmean : KSMeanBound (stdGaussianSample d n) ν (traceDomain d) logDetBarrier β γ
      (fun g i => quadFeature (g i)) G A)
    (hsb : KSRidgeSmallBall (stdGaussianSample d n) (psdTraceSet d)
      (fun g i => quadFeature (g i)) c T p_sb)
    (hgap : A + β * T + h' + γ * (d * Real.log (1 / ε)) + h <
      ∫ ω, barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (G ω) β γ ∂ν) :
    stdGaussianSample d n {g | HasEllipsoidFit g} ≤
      p_sb + ENNReal.ofReal (ε * (1 + 2 * β) / h') +
        ENNReal.ofReal (60 * (30 + 8 * β ^ 2) / (n * β ^ 2) / h ^ 2) :=
  fit_prob_le_decoupled_std hd ν hn hβ.le hγ hε0 hε1 hh hh' hc hT G hmean
    (variance_barrierPhi_std_le hd hn hβ hγ) hsb hgap

end EllipsoidFitting.TighterWindow
