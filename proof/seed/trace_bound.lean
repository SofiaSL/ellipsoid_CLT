import proof.seed.diagonal_correction
import graph.h2.row
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The trace of the seed, `|Tr calR| ≤ C d^(1/8)`

By `trace_calR_polar`, `Tr calR · (d + ⟨1, w⟩) = d ⟨w, ε⟩`, where `w = T₀⁻¹ 1` depends only on
the row directions and `ε_a = 1 - 1/|v_a|²` only on the row norms. Gaussian rows have direction
independent of norm (`indepFun_unitRows_sqNorms`). So, given the directions, `⟨w, η⟩` with
`η_a = |v_a|² - 1` is a weighted sum of independent centered variables, and its fourth moment is
`O(|w|⁴ / d²)`. On the trace-free window and a row-norm gate, `|w|² ≤ 160000 s` and
`⟨1, w⟩ ≥ s/16`, and `ε` differs from `η` by `O(η²)`. Markov's inequality then gives
`|Tr calR| ≤ C d^(1/8)` except with probability `O(d^(-5/2))`.
-/

open Matrix MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof Quantitative CompressedLiftGram GramRankOne MPInverse

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-! ## Directions and squared norms of Gaussian rows -/

/-- The unit direction of a vector; the zero vector stays zero. -/
noncomputable def unitDir {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

/-- The squared row norms of a sample. -/
noncomputable def sqNorms {d s : ℕ} (v : Fin s → Fin d → ℝ) : Fin s → ℝ :=
  fun a => v a ⬝ᵥ v a

theorem unitRows_eq_unitDir {d s : ℕ} (v : Fin s → Fin d → ℝ) :
    unitRows v = fun a => unitDir (v a) :=
  rfl

/-- Tonelli for a product of one-variable functions on `Fin n → ℝ`. -/
theorem lintegral_pi_prod_eq_prod_lintegral {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi μ)
        = ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
            ∂((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          congr 1
          ext p
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]
      _ = (∫⁻ x, f 0 x ∂(μ 0)) *
            ∫⁻ y, ∏ i : Fin n, f i.succ (y i) ∂(Measure.pi fun i : Fin n => μ i.succ) := by
          have hg : Measurable (fun y : Fin n → ℝ => ∏ i : Fin n, f i.succ (y i)) :=
            Finset.measurable_prod _ fun (i : Fin n) _ => (hf i.succ).comp (measurable_pi_apply i)
          exact lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable
      _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
          rw [ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

/-- A Gaussian row has the product of the one-dimensional Gaussian densities as its density. -/
theorem gaussianPoint_eq_withDensity_prod {d : ℕ} (hd : 0 < d) :
    gaussianPoint d = (volume : Measure (Fin d → ℝ)).withDensity
      (fun x => ∏ i, gaussianPDF 0 (d : NNReal)⁻¹ (x i)) := by
  have hv : ((d : NNReal)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hd.ne')
  unfold gaussianPoint
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    lintegral_pi_prod_eq_prod_lintegral _ _ (fun _ => measurable_gaussianPDF _ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply _ hv]

/-- The product of the Gaussian densities is a function of the squared norm. -/
theorem prod_gaussianPDF_eq_radial {d : ℕ} (v : NNReal) (x : Fin d → ℝ) :
    ∏ i, gaussianPDF 0 v (x i) =
      ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹ ^ d * Real.exp (-(x ⬝ᵥ x) / (2 * v))) := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  congr 2
  rw [dotProduct, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem ofLp_dotProduct_self_eq_norm_sq {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    WithLp.ofLp z ⬝ᵥ WithLp.ofLp z = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- Polar coordinates on `Fin d → ℝ`: Lebesgue measure is the image of the surface measure on
the Euclidean unit sphere times `r^(d-1) dr` under `(u, r) ↦ r u`. -/
theorem lintegral_gaussianPoint_eq_polar {d : ℕ} (hd : 0 < d) (ψ : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ x, ψ x = ∫⁻ p, ψ (WithLp.ofLp ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))))
      ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simpa using hd
    exact Module.nontrivial_of_finrank_pos this
  calc ∫⁻ x, ψ x = ∫⁻ y, ψ (WithLp.ofLp y) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        ((PiLp.volume_preserving_ofLp (Fin d)).lintegral_comp_emb
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding ψ).symm
    _ = ∫⁻ y in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))), ψ (WithLp.ofLp y)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ y : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))), ψ (WithLp.ofLp y.1)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val) :=
        (lintegral_subtype_comap (measurableSet_singleton 0).compl _).symm
    _ = ∫⁻ y : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ) =>
            ψ (WithLp.ofLp ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d)))))
            (homeomorphUnitSphereProd _ y)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val) := by
        refine lintegral_congr fun y => ?_
        have hy : ‖(y : EuclideanSpace ℝ (Fin d))‖ ≠ 0 := norm_ne_zero_iff.mpr y.2
        simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
          smul_smul, mul_inv_cancel₀ hy, one_smul]
    _ = _ := by
        convert (Measure.measurePreserving_homeomorphUnitSphereProd
          (volume : Measure (EuclideanSpace ℝ (Fin d)))).lintegral_comp_emb
          (Homeomorph.measurableEmbedding _)
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ) =>
            ψ (WithLp.ofLp ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))))) using 2

theorem measurable_unitDir {d : ℕ} : Measurable (fun x : Fin d → ℝ => unitDir x) := by
  have h1 : Measurable (fun x : Fin d → ℝ => x ⬝ᵥ x) :=
    (continuous_id.dotProduct continuous_id).measurable
  exact (h1.sqrt.inv).smul measurable_id

/-- **Polar independence of one Gaussian row.** Its direction is independent of its squared
norm. -/
theorem indepFun_unitDir_sqNorm {d : ℕ} (hd : 0 < d) :
    IndepFun (fun x : Fin d → ℝ => unitDir x) (fun x : Fin d → ℝ => x ⬝ᵥ x)
      (gaussianPoint d) := by
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  set ρ := Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)
  set G : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((√(2 * Real.pi * ((d : NNReal)⁻¹ : NNReal)))⁻¹ ^ d *
      Real.exp (-t / (2 * ((d : NNReal)⁻¹ : NNReal))))
  have hG : Measurable G := by
    refine Measurable.ennreal_ofReal ?_
    fun_prop
  have hdens : gaussianPoint d = volume.withDensity (fun x : Fin d → ℝ => G (x ⬝ᵥ x)) := by
    rw [gaussianPoint_eq_withDensity_prod hd]
    congr 1
    funext x
    exact prod_gaussianPDF_eq_radial _ x
  have hsq : Measurable (fun x : Fin d → ℝ => x ⬝ᵥ x) :=
    (continuous_id.dotProduct continuous_id).measurable
  have hdir : Measurable (fun x : Fin d → ℝ => unitDir x) := measurable_unitDir
  -- In polar coordinates the density factorizes, so the joint law of the pair is a product.
  have key : ∀ s t, MeasurableSet s → MeasurableSet t →
      gaussianPoint d ((fun x : Fin d → ℝ => unitDir x) ⁻¹' s ∩
          (fun x : Fin d → ℝ => x ⬝ᵥ x) ⁻¹' t) =
        (∫⁻ u, s.indicator 1 (WithLp.ofLp (u : EuclideanSpace ℝ (Fin d))) ∂σ) *
          ∫⁻ r, t.indicator G ((r : ℝ) ^ 2) ∂ρ := by
    intro s t hs ht
    have hS := (hdir hs).inter (hsq ht)
    rw [hdens, withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_gaussianPoint_eq_polar hd]
    have h1 : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        s.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (WithLp.ofLp (u : EuclideanSpace ℝ (Fin d)))) :=
      (measurable_one.indicator hs).comp
        ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp measurable_subtype_coe)
    have h2 : Measurable (fun r : Set.Ioi (0 : ℝ) => t.indicator G ((r : ℝ) ^ 2)) :=
      (hG.indicator ht).comp (measurable_subtype_coe.pow_const 2)
    rw [← lintegral_prod_mul h1.aemeasurable h2.aemeasurable]
    refine lintegral_congr fun p => ?_
    obtain ⟨⟨u, hu⟩, ⟨r, hr⟩⟩ := p
    have hr0 : 0 < r := hr
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have e1 : WithLp.ofLp (r • u) ⬝ᵥ WithLp.ofLp (r • u) = r ^ 2 := by
      rw [ofLp_dotProduct_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hu1, mul_one]
    have e2 : unitDir (WithLp.ofLp (r • u)) = WithLp.ofLp u := by
      rw [unitDir, e1, Real.sqrt_sq hr0.le, WithLp.ofLp_smul, smul_smul,
        inv_mul_cancel₀ hr0.ne', one_smul]
    simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, e1, e2, Pi.one_apply]
    split_ifs <;> simp_all
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 := key s t hs ht
  have h2 := key s Set.univ hs MeasurableSet.univ
  have h3 := key Set.univ t MeasurableSet.univ ht
  have h4 := key Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter] at h2 h3 h4
  have : IsProbabilityMeasure (gaussianPoint d) := by unfold gaussianPoint; infer_instance
  rw [measure_univ] at h4
  rw [h1, h2, h3]
  calc _ = (∫⁻ u, s.indicator 1 (WithLp.ofLp (u : EuclideanSpace ℝ (Fin d))) ∂σ) *
          (∫⁻ r, t.indicator G ((r : ℝ) ^ 2) ∂ρ) * 1 := (mul_one _).symm
    _ = _ := by rw [h4]; ring

/-- **Polar independence of a Gaussian sample.** All row directions are jointly independent of
all squared row norms. -/
theorem indepFun_unitRows_sqNorms {d s : ℕ} (hd : 0 < d) :
    IndepFun (fun v : Fin s → Fin d → ℝ => unitRows v) (fun v => sqNorms v)
      (gaussianSample d s) := by
  have hrow := indepFun_unitDir_sqNorm hd
  have hdir : Measurable (fun x : Fin d → ℝ => unitDir x) := measurable_unitDir
  have hsq : Measurable (fun x : Fin d → ℝ => x ⬝ᵥ x) :=
    (continuous_id.dotProduct continuous_id).measurable
  have hΦ : Measurable (fun x : Fin d → ℝ => (unitDir x, x ⬝ᵥ x)) := hdir.prodMk hsq
  have : IsProbabilityMeasure (gaussianPoint d) := by unfold gaussianPoint; infer_instance
  have : IsProbabilityMeasure (gaussianSample d s) := by unfold gaussianSample; infer_instance
  -- The law of one row's (direction, squared norm) is the product of its marginals.
  have hjoint : (gaussianPoint d).map (fun x : Fin d → ℝ => (unitDir x, x ⬝ᵥ x)) =
      ((gaussianPoint d).map (fun x : Fin d → ℝ => unitDir x)).prod
        ((gaussianPoint d).map (fun x : Fin d → ℝ => x ⬝ᵥ x)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hdir.aemeasurable hsq.aemeasurable).mp hrow
  have hX : Measurable (fun v : Fin s → Fin d → ℝ => unitRows v) :=
    Measurable.of_eval fun a => hdir.comp (measurable_pi_apply a)
  have hY : Measurable (fun v : Fin s → Fin d → ℝ => sqNorms v) :=
    Measurable.of_eval fun a => hsq.comp (measurable_pi_apply a)
  have hXY : Measurable (fun v : Fin s → Fin d → ℝ => fun a => (unitDir (v a), v a ⬝ᵥ v a)) :=
    Measurable.of_eval fun a => hΦ.comp (measurable_pi_apply a)
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  have hmX : (gaussianSample d s).map (fun v => unitRows v) =
      Measure.pi (fun _ : Fin s => (gaussianPoint d).map (fun x : Fin d → ℝ => unitDir x)) := by
    unfold gaussianSample
    exact Measure.pi_map_pi (fun _ => hdir.aemeasurable)
  have hmY : (gaussianSample d s).map (fun v => sqNorms v) =
      Measure.pi (fun _ : Fin s => (gaussianPoint d).map (fun x : Fin d → ℝ => x ⬝ᵥ x)) := by
    unfold gaussianSample sqNorms
    exact Measure.pi_map_pi (f := fun _ (x : Fin d → ℝ) => x ⬝ᵥ x) (fun _ => hsq.aemeasurable)
  -- The joint law of all rows is a product over rows, regrouped into directions and norms.
  have hcomp : (fun v : Fin s → Fin d → ℝ => (unitRows v, sqNorms v)) =
      (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin s)) ∘
        (fun v a => (unitDir (v a), v a ⬝ᵥ v a)) := rfl
  rw [hmX, hmY, hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) hXY]
  unfold gaussianSample
  rw [Measure.pi_map_pi (fun _ => hΦ.aemeasurable), hjoint]
  exact (measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin s) _ _).map_eq

/-- For independent `X` and `Y`, the probability that `X ∈ A` and `(X, Y) ∈ S` is at most the
largest section probability over `A`. -/
theorem measure_le_of_indepFun_section {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ)
    {A : Set α} (hA : MeasurableSet A) {S : Set (α × β)} (hS : MeasurableSet S) {c : ℝ≥0∞}
    (hc : ∀ x ∈ A, μ {ω | (x, Y ω) ∈ S} ≤ c) :
    μ {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ S} ≤ c := by
  have hmap : μ.map (fun ω => (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  have hT : MeasurableSet ((A ×ˢ (Set.univ : Set β)) ∩ S) :=
    (hA.prod MeasurableSet.univ).inter hS
  have hset : {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ S} =
      (fun ω => (X ω, Y ω)) ⁻¹' ((A ×ˢ (Set.univ : Set β)) ∩ S) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ, and_true]
  have hsec : ∀ x, (μ.map Y) (Prod.mk x ⁻¹' ((A ×ˢ (Set.univ : Set β)) ∩ S)) ≤ c := by
    intro x
    by_cases hx : x ∈ A
    · have hpre : Prod.mk x ⁻¹' ((A ×ˢ (Set.univ : Set β)) ∩ S) = Prod.mk x ⁻¹' S := by
        ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
          hx, true_and]
      rw [hpre, Measure.map_apply hY (measurable_prodMk_left (x := x) hS)]
      exact hc x hx
    · have hpre : Prod.mk x ⁻¹' ((A ×ˢ (Set.univ : Set β)) ∩ S) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
          hx, false_and, Set.mem_empty_iff_false]
      rw [hpre, measure_empty]
      exact zero_le
  calc μ {ω | X ω ∈ A ∧ (X ω, Y ω) ∈ S}
      = μ.map (fun ω => (X ω, Y ω)) ((A ×ˢ (Set.univ : Set β)) ∩ S) := by
        rw [Measure.map_apply (hX.prodMk hY) hT, hset]
    _ = ((μ.map X).prod (μ.map Y)) ((A ×ˢ (Set.univ : Set β)) ∩ S) := by rw [hmap]
    _ = ∫⁻ x, (μ.map Y) (Prod.mk x ⁻¹' ((A ×ˢ (Set.univ : Set β)) ∩ S)) ∂(μ.map X) :=
        Measure.prod_apply hT
    _ ≤ ∫⁻ _, c ∂(μ.map X) := lintegral_mono fun x => hsec x
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

/-! ## Fourth moment of a weighted sum of row fluctuations -/

/-! ## Fourth moment of a weighted sum of row fluctuations -/

/-- Binomial expansion of a moment of the sum of two independent variables with all moments. -/
theorem integral_add_pow_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S Y : Ω → ℝ} (hSY : IndepFun S Y μ)
    (hSi : ∀ k : ℕ, Integrable (fun ω => S ω ^ k) μ)
    (hYi : ∀ k : ℕ, Integrable (fun ω => Y ω ^ k) μ) (n : ℕ) :
    ∫ ω, (S ω + Y ω) ^ n ∂μ =
      ∑ k ∈ Finset.range (n + 1),
        (∫ ω, S ω ^ k ∂μ) * (∫ ω, Y ω ^ (n - k) ∂μ) * (n.choose k : ℝ) := by
  have hφ : ∀ k : ℕ, Measurable fun x : ℝ => x ^ k := fun k => (continuous_pow k).measurable
  have hP : ∀ k l : ℕ, ∫ ω, S ω ^ k * Y ω ^ l ∂μ = (∫ ω, S ω ^ k ∂μ) * (∫ ω, Y ω ^ l ∂μ) :=
    fun k l => (hSY.comp (hφ k) (hφ l)).integral_fun_mul_eq_mul_integral
      (hSi k).aestronglyMeasurable (hYi l).aestronglyMeasurable
  have hI : ∀ k l : ℕ, Integrable (fun ω => S ω ^ k * Y ω ^ l) μ :=
    fun k l => (hSY.comp (hφ k) (hφ l)).integrable_mul (hSi k) (hYi l)
  simp_rw [add_pow]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, hP]
  · intro k _
    exact (hI k (n - k)).mul_const _

/-- The first, second and fourth moments of a sum of independent centered variables, by induction
on the index set: `E[(S + Y)⁴] = E S⁴ + 6 E S² E Y² + E Y⁴`. -/
theorem integral_finset_sum_moments_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ι → Ω → ℝ} (hind : iIndepFun f μ)
    (hmeas : ∀ i, Measurable (f i))
    (hint : ∀ (T : Finset ι) (k : ℕ), Integrable (fun ω => (∑ i ∈ T, f i ω) ^ k) μ)
    (hint1 : ∀ (i : ι) (k : ℕ), Integrable (fun ω => f i ω ^ k) μ)
    {c₂ c₄ : ℝ} (hc₂ : 0 ≤ c₂) (hc : 3 * c₂ ^ 2 ≤ c₄) {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (h1 : ∀ i, ∫ ω, f i ω ∂μ = 0) (h2 : ∀ i, ∫ ω, f i ω ^ 2 ∂μ ≤ c₂ * σ i)
    (h4 : ∀ i, ∫ ω, f i ω ^ 4 ∂μ ≤ c₄ * σ i ^ 2) (T : Finset ι) :
    ∫ ω, (∑ i ∈ T, f i ω) ∂μ = 0 ∧
    ∫ ω, (∑ i ∈ T, f i ω) ^ 2 ∂μ ≤ c₂ * ∑ i ∈ T, σ i ∧
    ∫ ω, (∑ i ∈ T, f i ω) ^ 4 ∂μ ≤ c₄ * (∑ i ∈ T, σ i) ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    obtain ⟨ih1, ih2, ih4⟩ := ih
    have hYS : IndepFun (f b) (fun ω => ∑ i ∈ T, f i ω) μ := by
      have h := hind.indepFun_finsetSum_of_notMem hmeas hb
      have heq : (∑ i ∈ T, f i) = fun ω => ∑ i ∈ T, f i ω := by
        funext ω
        exact Finset.sum_apply ω T f
      rw [heq] at h
      exact h.symm
    have hY2 : 0 ≤ ∫ ω, f b ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hS2 : 0 ≤ ∫ ω, (∑ i ∈ T, f i ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hsum : 0 ≤ ∑ i ∈ T, σ i := Finset.sum_nonneg fun i _ => hσ i
    have e1 : ∫ ω, (f b ω + ∑ i ∈ T, f i ω) ∂μ = 0 := by
      rw [integral_add (hint1 b 1 |>.congr (ae_of_all _ fun ω => pow_one _))
        (hint T 1 |>.congr (ae_of_all _ fun ω => pow_one _)), h1 b, ih1, add_zero]
    have e2 : ∫ ω, (f b ω + ∑ i ∈ T, f i ω) ^ 2 ∂μ =
        ∫ ω, f b ω ^ 2 ∂μ + ∫ ω, (∑ i ∈ T, f i ω) ^ 2 ∂μ := by
      rw [integral_add_pow_of_indepFun hYS (hint1 b) (hint T) 2]
      simp [Finset.sum_range_succ, h1 b, ih1]
      ring
    have e4 : ∫ ω, (f b ω + ∑ i ∈ T, f i ω) ^ 4 ∂μ =
        ∫ ω, f b ω ^ 4 ∂μ + 6 * (∫ ω, f b ω ^ 2 ∂μ) * (∫ ω, (∑ i ∈ T, f i ω) ^ 2 ∂μ) +
          ∫ ω, (∑ i ∈ T, f i ω) ^ 4 ∂μ := by
      rw [integral_add_pow_of_indepFun hYS (hint1 b) (hint T) 4]
      simp [Finset.sum_range_succ, h1 b, ih1, Nat.choose]
      ring
    simp only [Finset.sum_insert hb]
    refine ⟨e1, ?_, ?_⟩
    · rw [e2]
      have := h2 b
      nlinarith
    · rw [e4]
      have hb2 := h2 b
      have hb4 := h4 b
      have hσb := hσ b
      have hprod : (∫ ω, f b ω ^ 2 ∂μ) * (∫ ω, (∑ i ∈ T, f i ω) ^ 2 ∂μ) ≤
          (c₂ * σ b) * (c₂ * ∑ i ∈ T, σ i) :=
        mul_le_mul hb2 ih2 hS2 (mul_nonneg hc₂ hσb)
      have hcross : 6 * c₂ ^ 2 * (σ b * ∑ i ∈ T, σ i) ≤ 2 * c₄ * (σ b * ∑ i ∈ T, σ i) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hσb hsum)
      nlinarith

/-- The squared norm of a Gaussian row is centered at one. -/
theorem integral_rowNorm_sub_one {d s : ℕ} (hd : 0 < d) (a : Fin s) :
    ∫ v, (v a ⬝ᵥ v a - 1) ∂gaussianSample d s = 0 := by
  have he : ∀ v : Fin s → Fin d → ℝ,
      v a ⬝ᵥ v a - 1 = ∑ c : Fin d, centeredSquareCoordinate v (a, c) :=
    fun v => (H2RowNorm.fluctuation_eq_norm_sub_one hd v a).symm
  simp_rw [he]
  rw [integral_finsetSum]
  · simp [integral_centeredSquareCoordinate]
  · intro c _
    exact (centeredSquareCoordinate_isPolyFn (a, c)).integrable

/-- The second moment of a row fluctuation is at most `16 / d`. -/
theorem integral_rowNorm_sub_one_sq_le {d s : ℕ} (hd : 0 < d) (a : Fin s) :
    ∫ v, (v a ⬝ᵥ v a - 1) ^ 2 ∂gaussianSample d s ≤ 16 / (d : ℝ) := by
  have h := H2RowNorm.integral_fluctuation_even_le_sharp (d := d) (m := s) 1 hd a
  have hfl : (fun v : Fin s → Fin d → ℝ => H2RowNorm.fluctuation v a ^ (2 * 1)) =
      fun v => (v a ⬝ᵥ v a - 1) ^ 2 := by
    funext v
    simp [H2RowNorm.fluctuation_eq_norm_sub_one hd]
  rw [hfl] at h
  refine h.trans (le_of_eq ?_)
  norm_num [div_eq_mul_inv]

/-- The fourth moment of a row fluctuation is at most `4096 / d²`. -/
theorem integral_rowNorm_sub_one_four_le {d s : ℕ} (hd : 0 < d) (a : Fin s) :
    ∫ v, (v a ⬝ᵥ v a - 1) ^ 4 ∂gaussianSample d s ≤ 4096 / (d : ℝ) ^ 2 := by
  have h := H2RowNorm.integral_fluctuation_even_le_sharp (d := d) (m := s) 2 hd a
  have hfl : (fun v : Fin s → Fin d → ℝ => H2RowNorm.fluctuation v a ^ (2 * 2)) =
      fun v => (v a ⬝ᵥ v a - 1) ^ 4 := by
    funext v
    simp [H2RowNorm.fluctuation_eq_norm_sub_one hd]
  rw [hfl] at h
  refine h.trans (le_of_eq ?_)
  norm_num [div_eq_mul_inv]

/-- The weighted sum of the independent centered row fluctuations `|v_a|² - 1` has fourth moment
`O(|w|⁴ / d²)`. -/
theorem integral_weighted_fluctuation_fourth_le {d s : ℕ} (hd : 0 < d) (w : Fin s → ℝ) :
    ∫ v, (∑ a, w a * (v a ⬝ᵥ v a - 1)) ^ 4 ∂gaussianSample d s ≤
      5000 * (∑ a, w a ^ 2) ^ 2 / (d : ℝ) ^ 2 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hX : ∀ a : Fin s, Measurable fun x : Fin d → ℝ => w a * (x ⬝ᵥ x - 1) := fun a =>
    (by fun_prop : Continuous fun x : Fin d → ℝ => w a * (x ⬝ᵥ x - 1)).measurable
  have hind : iIndepFun (fun a (v : Fin s → Fin d → ℝ) => w a * (v a ⬝ᵥ v a - 1))
      (gaussianSample d s) :=
    iIndepFun_pi (X := fun a (x : Fin d → ℝ) => w a * (x ⬝ᵥ x - 1)) fun a => (hX a).aemeasurable
  have hmeas : ∀ a : Fin s, Measurable fun v : Fin s → Fin d → ℝ => w a * (v a ⬝ᵥ v a - 1) :=
    fun a => (hX a).comp (measurable_pi_apply a)
  have hpoly : ∀ a : Fin s, IsPolyFn fun v : Fin s → Fin d → ℝ => w a * (v a ⬝ᵥ v a - 1) :=
    fun a => by
      have h := (H2RowNorm.fluctuation_isPolyFn (d := d) a).smul (w a)
      simpa only [H2RowNorm.fluctuation_eq_norm_sub_one hd] using h
  have h1 : ∀ a : Fin s, ∫ v, w a * (v a ⬝ᵥ v a - 1) ∂gaussianSample d s = 0 := fun a => by
    rw [integral_const_mul, integral_rowNorm_sub_one hd a, mul_zero]
  have h2 : ∀ a : Fin s, ∫ v, (w a * (v a ⬝ᵥ v a - 1)) ^ 2 ∂gaussianSample d s ≤
      16 / d * w a ^ 2 := fun a => by
    simp_rw [mul_pow]
    rw [integral_const_mul, mul_comm (16 / (d : ℝ))]
    exact mul_le_mul_of_nonneg_left (integral_rowNorm_sub_one_sq_le hd a) (sq_nonneg _)
  have h4 : ∀ a : Fin s, ∫ v, (w a * (v a ⬝ᵥ v a - 1)) ^ 4 ∂gaussianSample d s ≤
      4096 / (d : ℝ) ^ 2 * (w a ^ 2) ^ 2 := fun a => by
    simp_rw [mul_pow]
    rw [integral_const_mul, ← pow_mul, mul_comm (4096 / (d : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (integral_rowNorm_sub_one_four_le hd a) (by positivity)
  have hc : 3 * (16 / (d : ℝ)) ^ 2 ≤ 4096 / (d : ℝ) ^ 2 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have key := integral_finset_sum_moments_le
    (f := fun a (v : Fin s → Fin d → ℝ) => w a * (v a ⬝ᵥ v a - 1)) hind hmeas
    (fun T k => ((IsPolyFn.sum T fun a _ => hpoly a).pow k).integrable)
    (fun a k => ((hpoly a).pow k).integrable) (by positivity) hc (σ := fun a => w a ^ 2)
    (fun a => sq_nonneg _) h1 h2 h4 Finset.univ
  have hW : 0 ≤ (∑ a, w a ^ 2) ^ 2 := sq_nonneg _
  calc ∫ v, (∑ a, w a * (v a ⬝ᵥ v a - 1)) ^ 4 ∂gaussianSample d s
      ≤ 4096 / (d : ℝ) ^ 2 * (∑ a, w a ^ 2) ^ 2 := key.2.2
    _ = 4096 * (∑ a, w a ^ 2) ^ 2 / (d : ℝ) ^ 2 := by ring
    _ ≤ 5000 * (∑ a, w a ^ 2) ^ 2 / (d : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hW) (by positivity)

/-- Every row norm is within `d^(-15/32)` of one, except with probability `d^(-2)/64`. -/
theorem eventually_rowNorm_gate_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, s ≤ d ^ 2 →
      gaussianSample d s {v | ∃ a, (d : ℝ) ^ (-15 / 32 : ℝ) < |v a ⬝ᵥ v a - 1|} ≤
        (1 / 64 : ℝ≥0∞) * smallFailure d := by
  -- the constant of the `160`-th moment bound
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((4 * 80 : ℕ) : ℝ) ^ (2 * 80) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  filter_upwards [eventually_ge_atTop (⌈64 * C⌉₊ + 1)] with d hd s hs
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdC : 64 * C ≤ d := by
    have h1 := Nat.le_ceil (64 * C)
    have h2 : ((⌈64 * C⌉₊ : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.le_succ _).trans hd
    linarith
  have ht : 0 < (d : ℝ) ^ (-15 / 32 : ℝ) := Real.rpow_pos_of_pos hdR _
  have hexp : (-15 / 32 : ℝ) * ((2 * 80 : ℕ) : ℝ) = -((75 : ℕ) : ℝ) := by norm_num
  have ht160 : ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ (2 * 80) = ((d : ℝ) ^ 75)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdR.le, hexp, Real.rpow_neg hdR.le,
      Real.rpow_natCast]
  -- the per-row tail bound
  have hrow : ∀ a : Fin s,
      gaussianSample d s {v | (d : ℝ) ^ (-15 / 32 : ℝ) < |v a ⬝ᵥ v a - 1|} ≤
        ENNReal.ofReal (C / (d : ℝ) ^ 5) := by
    intro a
    have h := H2RowNorm.fluctuation_tail_le (m := s) 80 hd0 a ht
    have hset : {v : Fin s → Fin d → ℝ | (d : ℝ) ^ (-15 / 32 : ℝ) <
        |H2RowNorm.fluctuation v a|} = {v | (d : ℝ) ^ (-15 / 32 : ℝ) < |v a ⬝ᵥ v a - 1|} := by
      simp only [H2RowNorm.fluctuation_eq_norm_sub_one hd0]
    rw [hset] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [ht160, ← hC]
    field_simp
  have hunion : {v : Fin s → Fin d → ℝ | ∃ a, (d : ℝ) ^ (-15 / 32 : ℝ) < |v a ⬝ᵥ v a - 1|} =
      ⋃ a : Fin s, {v | (d : ℝ) ^ (-15 / 32 : ℝ) < |v a ⬝ᵥ v a - 1|} := by
    ext v
    simp
  have hreal : (s : ℝ) * (C / (d : ℝ) ^ 5) ≤ 1 / 64 * (d : ℝ) ^ (-2 : ℝ) := by
    have hs' : (s : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hs
    have hneg : (d : ℝ) ^ (-2 : ℝ) = ((d : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hdR.le, Real.rpow_natCast]
    rw [hneg]
    calc (s : ℝ) * (C / (d : ℝ) ^ 5) ≤ (d : ℝ) ^ 2 * (C / (d : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = C / (d : ℝ) ^ 3 := by field_simp
      _ ≤ ((d : ℝ) / 64) / (d : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 64 * ((d : ℝ) ^ 2)⁻¹ := by field_simp
  rw [hunion]
  calc gaussianSample d s (⋃ a : Fin s, {v | (d : ℝ) ^ (-15 / 32 : ℝ) < |v a ⬝ᵥ v a - 1|})
      ≤ ∑ a : Fin s, gaussianSample d s {v | (d : ℝ) ^ (-15 / 32 : ℝ) < |v a ⬝ᵥ v a - 1|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Fin s, ENNReal.ofReal (C / (d : ℝ) ^ 5) :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = ENNReal.ofReal ((s : ℝ) * (C / (d : ℝ) ^ 5)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (1 / 64 * (d : ℝ) ^ (-2 : ℝ)) := ENNReal.ofReal_le_ofReal hreal
    _ = (1 / 64 : ℝ≥0∞) * smallFailure d := by
        rw [smallFailure, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-! ## Deterministic bounds on the gates -/

/-- The angular weight `T₀⁻¹ 1` of the unit rows. -/
noncomputable def angularWeight {d s : ℕ} (v : Fin s → Fin d → ℝ) : Fin s → ℝ :=
  (traceFreeGram (unitRows v))⁻¹ *ᵥ fun _ => 1

/-- The trace-free Gram matrix is a continuous (polynomial) function of the sample. -/
private theorem traceDet_continuous_traceFreeGram {d s : ℕ} :
    Continuous fun θ : Fin s → Fin d → ℝ => traceFreeGram θ := by
  have he : (fun θ : Fin s → Fin d → ℝ => eta θ) = fun θ i => θ i ⬝ᵥ θ i - 1 := by
    funext θ i
    simp only [eta, Pi.sub_apply, Pi.one_apply, constraintMap_apply, Matrix.one_mulVec]
  have heta : Continuous fun θ : Fin s → Fin d → ℝ => eta θ := by
    rw [he]
    fun_prop
  have hcg : Continuous fun θ : Fin s → Fin d → ℝ => centeredGram θ := by
    unfold centeredGram frobInner
    fun_prop
  unfold traceFreeGram
  fun_prop

theorem measurable_traceFreeGram_inv_mulVec_one {d s : ℕ} :
    Measurable fun θ : Fin s → Fin d → ℝ => (traceFreeGram θ)⁻¹ *ᵥ (fun _ => (1 : ℝ)) := by
  have hc := traceDet_continuous_traceFreeGram (d := d) (s := s)
  have hentry : ∀ i j : Fin s,
      Measurable fun θ : Fin s → Fin d → ℝ => (traceFreeGram θ)⁻¹ i j := by
    intro i j
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using
      hc.matrix_det.measurable.fun_inv.fun_mul
        (hc.matrix_adjugate.measurable.eval_matrix (i := i) (j := j))
  refine Measurable.of_eval fun i => ?_
  have hrow : (fun θ : Fin s → Fin d → ℝ => ((traceFreeGram θ)⁻¹ *ᵥ (fun _ => (1 : ℝ))) i) =
      fun θ => ∑ j, (traceFreeGram θ)⁻¹ i j := by
    funext θ
    simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [hrow]
  exact Finset.measurable_sum _ fun j _ => hentry i j

/-- On the trace-free window and the row-norm gate, the angular weight has `|w|² ≤ 160000 s`
and `⟨1, w⟩ ≥ s/16`. -/
theorem angularWeight_bounds {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hB : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) :
    (∑ a, angularWeight v a ^ 2) ≤ 160000 * s ∧ (s : ℝ) / 16 ≤ ∑ a, angularWeight v a := by
  obtain ⟨r, hr⟩ : ∃ r : Fin s → ℝ, r = fun a => v a ⬝ᵥ v a := ⟨_, rfl⟩
  have hra : ∀ a, r a = v a ⬝ᵥ v a := fun a => by rw [hr]
  have hrlo : ∀ a, (1 / 2 : ℝ) ≤ r a := fun a => by
    rw [hra]
    linarith [(abs_le.mp (hη a)).1]
  have hrhi : ∀ a, r a ≤ 3 / 2 := fun a => by
    rw [hra]
    linarith [(abs_le.mp (hη a)).2]
  have hrne : ∀ a, r a ≠ 0 := fun a => (by linarith [hrlo a] : (0 : ℝ) < r a).ne'
  have hv : ∀ a, v a ⬝ᵥ v a ≠ 0 := fun a => by rw [← hra]; exact hrne a
  -- the factorization `B = D T₀ D` and the inverse `T₀⁻¹ = D B⁻¹ D`
  have hfac : traceFreeGram v =
      Matrix.diagonal r * traceFreeGram (unitRows v) * Matrix.diagonal r := by
    rw [hr]
    exact traceFreeGram_eq_radial_mul_angular hd v hv
  have hDD : Matrix.diagonal r * Matrix.diagonal (fun a => (r a)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert (Matrix.diagonal_one : (Matrix.diagonal fun _ => (1 : ℝ) : Mat s) = 1) using 2
    funext a
    exact mul_inv_cancel₀ (hrne a)
  have hDD' : Matrix.diagonal (fun a => (r a)⁻¹) * Matrix.diagonal r = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert (Matrix.diagonal_one : (Matrix.diagonal fun _ => (1 : ℝ) : Mat s) = 1) using 2
    funext a
    exact inv_mul_cancel₀ (hrne a)
  have hDinv : (Matrix.diagonal r)⁻¹ = Matrix.diagonal (fun a => (r a)⁻¹) :=
    Matrix.inv_eq_right_inv hDD
  have hBinv : (traceFreeGram v)⁻¹ = Matrix.diagonal (fun a => (r a)⁻¹) *
      ((traceFreeGram (unitRows v))⁻¹ * Matrix.diagonal (fun a => (r a)⁻¹)) := by
    rw [hfac, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDinv]
  have hT0inv : (traceFreeGram (unitRows v))⁻¹ =
      Matrix.diagonal r * (traceFreeGram v)⁻¹ * Matrix.diagonal r := by
    rw [hBinv]
    calc (traceFreeGram (unitRows v))⁻¹
        = (Matrix.diagonal r * Matrix.diagonal (fun a => (r a)⁻¹)) *
            (traceFreeGram (unitRows v))⁻¹ *
            (Matrix.diagonal (fun a => (r a)⁻¹) * Matrix.diagonal r) := by
          rw [hDD, hDD', Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.diagonal r * (Matrix.diagonal (fun a => (r a)⁻¹) *
            ((traceFreeGram (unitRows v))⁻¹ * Matrix.diagonal (fun a => (r a)⁻¹))) *
            Matrix.diagonal r := by
          simp only [Matrix.mul_assoc]
  -- the angular weight is `D B⁻¹ r`
  have hw : angularWeight v = Matrix.diagonal r *ᵥ ((traceFreeGram v)⁻¹ *ᵥ r) := by
    have h1 : Matrix.diagonal r *ᵥ (fun _ => (1 : ℝ)) = r := by
      funext a
      rw [Matrix.mulVec_diagonal, mul_one]
    show (traceFreeGram (unitRows v))⁻¹ *ᵥ (fun _ => (1 : ℝ)) = _
    rw [hT0inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  have hwa : ∀ a, angularWeight v a = r a * ((traceFreeGram v)⁻¹ *ᵥ r) a := fun a => by
    rw [hw, Matrix.mulVec_diagonal]
  -- the energy of the radii
  have hrr : r ⬝ᵥ r = ∑ a, r a * r a := rfl
  have hrr_lo : (s : ℝ) / 4 ≤ r ⬝ᵥ r := by
    have hh : ∑ _a : Fin s, (1 / 4 : ℝ) ≤ ∑ a, r a * r a :=
      Finset.sum_le_sum fun a _ => by nlinarith [hrlo a]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    rw [hrr]
    linarith
  have hrr_hi : r ⬝ᵥ r ≤ 9 / 4 * s := by
    have hh : ∑ a, r a * r a ≤ ∑ _a : Fin s, (9 / 4 : ℝ) :=
      Finset.sum_le_sum fun a _ => by nlinarith [hrlo a, hrhi a]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    rw [hrr]
    linarith
  have hrr0 : 0 ≤ r ⬝ᵥ r := by
    rw [hrr]
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg (r a)
  constructor
  · -- `|w|² ≤ (9/4) |B⁻¹ r|² ≤ (9/4) ‖B⁻¹‖² |r|²`
    have hnorm : ‖(traceFreeGram v)⁻¹‖ ≤ 100 := norm_inverse_le_of_mp_window hz hz1 hB
    have hn2 : ‖(traceFreeGram v)⁻¹‖ ^ 2 ≤ 10000 := by
      nlinarith [norm_nonneg (traceFreeGram v)⁻¹]
    have hq : ((traceFreeGram v)⁻¹ *ᵥ r) ⬝ᵥ ((traceFreeGram v)⁻¹ *ᵥ r) ≤
        10000 * (9 / 4 * s) :=
      (dotProduct_mulVec_self_le_l2_opNorm (traceFreeGram v)⁻¹ r).trans
        (mul_le_mul hn2 hrr_hi hrr0 (by norm_num))
    have hw2 : ∑ a, angularWeight v a ^ 2 ≤
        9 / 4 * (((traceFreeGram v)⁻¹ *ᵥ r) ⬝ᵥ ((traceFreeGram v)⁻¹ *ᵥ r)) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 : r a ^ 2 ≤ 9 / 4 := by nlinarith [hrlo a, hrhi a]
      rw [hwa]
      calc (r a * ((traceFreeGram v)⁻¹ *ᵥ r) a) ^ 2
          = r a ^ 2 * (((traceFreeGram v)⁻¹ *ᵥ r) a * ((traceFreeGram v)⁻¹ *ᵥ r) a) := by
            ring
        _ ≤ 9 / 4 * (((traceFreeGram v)⁻¹ *ᵥ r) a * ((traceFreeGram v)⁻¹ *ᵥ r) a) :=
            mul_le_mul_of_nonneg_right h1 (mul_self_nonneg _)
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  · -- `⟨1, w⟩ = r ⬝ B⁻¹ r ≥ |r|²/4 ≥ s/16`
    have hsum : ∑ a, angularWeight v a = r ⬝ᵥ ((traceFreeGram v)⁻¹ *ᵥ r) := by
      simp only [hwa, dotProduct]
    have hlow := (inverse_loewnerLB_of_mp_window hz hz1 hB).2 r
    rw [hsum]
    linarith

/-- For a squared norm `r ≥ 1/2`, the radial deviation `1 - 1/r` differs from the fluctuation
`r - 1` by at most `2 (r - 1)²`. -/
private theorem traceDet_radial_sub_fluct_le {r : ℝ} (hr : 1 / 2 ≤ r) :
    |(1 - r⁻¹) - (r - 1)| ≤ 2 * (r - 1) ^ 2 := by
  have hpos : 0 < r := by linarith
  have heq : (1 - r⁻¹) - (r - 1) = -((r - 1) ^ 2 / r) := by
    rw [div_eq_mul_inv]
    linear_combination (r - 2) * mul_inv_cancel₀ hpos.ne'
  rw [heq, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le), div_le_iff₀ hpos]
  nlinarith [mul_nonneg (sq_nonneg (r - 1)) (by linarith : (0 : ℝ) ≤ 2 * r - 1)]

/-- On the trace-free window and the row-norm gate, the trace of `calR` is controlled by the
weighted sum of the row fluctuations and a quadratic remainder. -/
theorem trace_calR_le_of_gates {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hB : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) (hs : 0 < s) :
    |(calR v).trace| ≤ 16 * d / s * (|∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
      2 * Real.sqrt (∑ a, angularWeight v a ^ 2) * Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4)) := by
  have hrlo : ∀ a, (1 / 2 : ℝ) ≤ v a ⬝ᵥ v a := fun a => by
    linarith [(abs_le.mp (hη a)).1]
  have hv : ∀ a, v a ⬝ᵥ v a ≠ 0 := fun a => (by linarith [hrlo a] : (0 : ℝ) < v a ⬝ᵥ v a).ne'
  have hpol : (calR v).trace * ((d : ℝ) + (fun _ => (1 : ℝ)) ⬝ᵥ angularWeight v) =
      (d : ℝ) * (angularWeight v ⬝ᵥ radialDeviation v) :=
    trace_calR_polar hd v hz hz1 hB hv
  have hsum := (angularWeight_bounds hd v hz hz1 hB hη).2
  have hone : (fun _ => (1 : ℝ)) ⬝ᵥ angularWeight v = ∑ a, angularWeight v a := by
    simp only [dotProduct, one_mul]
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hs16 : (0 : ℝ) < (s : ℝ) / 16 := by positivity
  -- `|Tr| (d + ⟨1, w⟩) = d |⟨w, ε⟩|` with `d + ⟨1, w⟩ ≥ s/16`
  have hden : (s : ℝ) / 16 ≤ (d : ℝ) + (fun _ => (1 : ℝ)) ⬝ᵥ angularWeight v := by
    rw [hone]
    linarith
  have habs : |(calR v).trace| * ((d : ℝ) + (fun _ => (1 : ℝ)) ⬝ᵥ angularWeight v) =
      (d : ℝ) * |angularWeight v ⬝ᵥ radialDeviation v| := by
    rw [← abs_of_pos (hs16.trans_le hden), ← abs_mul, hpol, abs_mul, abs_of_pos hdR]
  have hkey : |(calR v).trace| * ((s : ℝ) / 16) ≤
      (d : ℝ) * |angularWeight v ⬝ᵥ radialDeviation v| := by
    rw [← habs]
    exact mul_le_mul_of_nonneg_left hden (abs_nonneg _)
  have htr : |(calR v).trace| ≤ 16 * d / s * |angularWeight v ⬝ᵥ radialDeviation v| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsR]
    linarith
  -- `|⟨w, ε⟩| ≤ |⟨w, η⟩| + 2 |w| (∑ η⁴)^(1/2)`
  have hdev : ∀ a, |radialDeviation v a - (v a ⬝ᵥ v a - 1)| ≤ 2 * (v a ⬝ᵥ v a - 1) ^ 2 :=
    fun a => traceDet_radial_sub_fluct_le (hrlo a)
  have hsplit : angularWeight v ⬝ᵥ radialDeviation v =
      ∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1) +
        ∑ a, angularWeight v a * (radialDeviation v a - (v a ⬝ᵥ v a - 1)) := by
    rw [← Finset.sum_add_distrib]
    show ∑ a, angularWeight v a * radialDeviation v a = _
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have h4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
  have hrem : |∑ a, angularWeight v a * (radialDeviation v a - (v a ⬝ᵥ v a - 1))| ≤
      2 * (Real.sqrt (∑ a, angularWeight v a ^ 2) *
        Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4)) := by
    calc |∑ a, angularWeight v a * (radialDeviation v a - (v a ⬝ᵥ v a - 1))|
        ≤ ∑ a, |angularWeight v a * (radialDeviation v a - (v a ⬝ᵥ v a - 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, 2 * (|angularWeight v a| * (v a ⬝ᵥ v a - 1) ^ 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul]
          calc |angularWeight v a| * |radialDeviation v a - (v a ⬝ᵥ v a - 1)|
              ≤ |angularWeight v a| * (2 * (v a ⬝ᵥ v a - 1) ^ 2) :=
                mul_le_mul_of_nonneg_left (hdev a) (abs_nonneg _)
            _ = 2 * (|angularWeight v a| * (v a ⬝ᵥ v a - 1) ^ 2) := by ring
      _ = 2 * ∑ a, |angularWeight v a| * (v a ⬝ᵥ v a - 1) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 2 * (Real.sqrt (∑ a, |angularWeight v a| ^ 2) *
            Real.sqrt (∑ a, ((v a ⬝ᵥ v a - 1) ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.sum_mul_le_sqrt_mul_sqrt _ (fun a => |angularWeight v a|)
              (fun a => (v a ⬝ᵥ v a - 1) ^ 2)) (by norm_num)
      _ = 2 * (Real.sqrt (∑ a, angularWeight v a ^ 2) *
            Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4)) := by
          simp only [sq_abs, h4]
  have hE : |angularWeight v ⬝ᵥ radialDeviation v| ≤
      |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
        2 * Real.sqrt (∑ a, angularWeight v a ^ 2) *
          Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4) := by
    rw [hsplit]
    have htri := abs_add_le (∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1))
      (∑ a, angularWeight v a * (radialDeviation v a - (v a ⬝ᵥ v a - 1)))
    linarith
  calc |(calR v).trace| ≤ 16 * d / s * |angularWeight v ⬝ᵥ radialDeviation v| := htr
    _ ≤ 16 * d / s * (|∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
          2 * Real.sqrt (∑ a, angularWeight v a ^ 2) *
            Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)

/-! ## The trace bound -/

/-! ## The trace bound -/

/-- The squared norm of one row is measurable. -/
private theorem measurable_row_sqNorm {d s : ℕ} (a : Fin s) :
    Measurable fun v : Fin s → Fin d → ℝ => v a ⬝ᵥ v a := by
  unfold dotProduct
  exact Finset.measurable_sum _ (fun i _ =>
    ((measurable_pi_apply i).comp (measurable_pi_apply a)).fun_mul
      ((measurable_pi_apply i).comp (measurable_pi_apply a)))

theorem measurable_sqNorms {d s : ℕ} :
    Measurable fun v : Fin s → Fin d → ℝ => sqNorms v :=
  Measurable.of_eval (fun a => measurable_row_sqNorm a)

theorem measurable_unitRows {d s : ℕ} :
    Measurable fun v : Fin s → Fin d → ℝ => unitRows v := by
  refine Measurable.of_eval (fun a => Measurable.of_eval (fun i => ?_))
  simp only [unitRows, Pi.smul_apply, smul_eq_mul]
  exact (measurable_row_sqNorm a).sqrt.fun_inv.fun_mul
    ((measurable_pi_apply i).comp (measurable_pi_apply a))

/-- Markov's inequality on the fourth moment of a weighted sum of row fluctuations. -/
private theorem weighted_fluctuation_tail_le {d s : ℕ} (hd : 0 < d) (w : Fin s → ℝ) {t : ℝ}
    (ht : 0 < t) :
    gaussianSample d s {v | t < |∑ a, w a * (v a ⬝ᵥ v a - 1)|} ≤
      ENNReal.ofReal (5000 * (∑ a, w a ^ 2) ^ 2 / (d : ℝ) ^ 2 / t ^ 4) := by
  have hT : 0 < t ^ 4 := pow_pos ht 4
  have hfun : (fun v : Fin s → Fin d → ℝ => (∑ a, w a * (v a ⬝ᵥ v a - 1)) ^ 4) =
      fun v => (∑ a, w a * H2RowNorm.fluctuation v a) ^ 4 := by
    funext v
    simp only [H2RowNorm.fluctuation_eq_norm_sub_one hd]
  have hpoly : IsPolyFn (fun v : Fin s → Fin d → ℝ => (∑ a, w a * (v a ⬝ᵥ v a - 1)) ^ 4) := by
    rw [hfun]
    exact (IsPolyFn.sum Finset.univ (fun a _ =>
      (H2RowNorm.fluctuation_isPolyFn a).smul (w a))).pow 4
  have hi := hpoly.integrable.div_const (t ^ 4)
  have hn : 0 ≤ᵐ[gaussianSample d s]
      (fun v => (∑ a, w a * (v a ⬝ᵥ v a - 1)) ^ 4 / t ^ 4) :=
    Filter.Eventually.of_forall (fun v => div_nonneg (by positivity) hT.le)
  calc _ ≤ ENNReal.ofReal (∫ v, (∑ a, w a * (v a ⬝ᵥ v a - 1)) ^ 4 / t ^ 4
        ∂gaussianSample d s) :=
      hi.measure_le_integral hn (fun v hv => by
        have hv' : t < |∑ a, w a * (v a ⬝ᵥ v a - 1)| := hv
        rw [le_div_iff₀ hT, one_mul,
          ← (by decide : Even 4).pow_abs (∑ a, w a * (v a ⬝ᵥ v a - 1))]
        exact pow_le_pow_left₀ ht.le hv'.le 4)
    _ ≤ _ := by
      rw [integral_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (integral_weighted_fluctuation_fourth_le hd w) hT.le)

/-- On the trace-free window and the row-norm gate, a trace above `25600 d^(1/8)` forces the
weighted row fluctuation above `800 d^(1/8) s / d`. -/
private theorem weighted_fluctuation_large_of_trace {d s : ℕ} (hd : 1 ≤ d)
    (v : Fin s → Fin d → ℝ) {z : ℝ} (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hB : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ (d : ℝ) ^ (-15 / 32 : ℝ))
    (hhalf : (d : ℝ) ^ (-15 / 32 : ℝ) ≤ 1 / 2) (hs : 0 < s)
    (htr : 25600 * (d : ℝ) ^ (1 / 8 : ℝ) < |(calR v).trace|) :
    (∑ a, angularWeight v a ^ 2) ≤ 160000 * s ∧
      800 * (d : ℝ) ^ (1 / 8 : ℝ) * s / d < |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| := by
  have hd0 : d ≠ 0 := by omega
  have hη2 : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2 := fun a => (hη a).trans hhalf
  have hW := (angularWeight_bounds hd0 v hz hz1 hB hη2).1
  refine ⟨hW, ?_⟩
  have hT := trace_calR_le_of_gates hd0 v hz hz1 hB hη2 hs
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have he0 : 0 ≤ (d : ℝ) ^ (-15 / 32 : ℝ) := Real.rpow_nonneg hdpos.le _
  have hW0 : 0 ≤ ∑ a, angularWeight v a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hQ0 : 0 ≤ ∑ a, (v a ⬝ᵥ v a - 1) ^ 4 := Finset.sum_nonneg (fun a _ => by positivity)
  have hQ : ∑ a, (v a ⬝ᵥ v a - 1) ^ 4 ≤ s * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 4 := by
    calc ∑ a, (v a ⬝ᵥ v a - 1) ^ 4 ≤ ∑ _a : Fin s, ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 4 :=
          Finset.sum_le_sum (fun a _ => by
            rw [← (by decide : Even 4).pow_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hη a) 4)
      _ = s * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hP : Real.sqrt (∑ a, angularWeight v a ^ 2) * Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4) ≤
      400 * s * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2 := by
    rw [← Real.sqrt_mul hW0]
    calc Real.sqrt ((∑ a, angularWeight v a ^ 2) * ∑ a, (v a ⬝ᵥ v a - 1) ^ 4)
        ≤ Real.sqrt ((400 * s * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2) ^ 2) := by
          apply Real.sqrt_le_sqrt
          calc (∑ a, angularWeight v a ^ 2) * ∑ a, (v a ⬝ᵥ v a - 1) ^ 4
              ≤ (160000 * s) * (s * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 4) :=
                mul_le_mul hW hQ hQ0 (by positivity)
            _ = (400 * s * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2) ^ 2 := by ring
      _ = 400 * s * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2 := Real.sqrt_sq (by positivity)
  have he2 : (d : ℝ) * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2 ≤ (d : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (d : ℝ) * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2 = (d : ℝ) ^ (1 / 16 : ℝ) := by
      calc (d : ℝ) * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2
          = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ ((-15 / 32 : ℝ) * (2 : ℕ)) := by
            rw [Real.rpow_one, Real.rpow_mul_natCast hdpos.le]
        _ = (d : ℝ) ^ (1 + (-15 / 32 : ℝ) * (2 : ℕ)) := by rw [Real.rpow_add hdpos]
        _ = (d : ℝ) ^ (1 / 16 : ℝ) := by norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hdR (by norm_num)
  have h1 : |(calR v).trace| ≤ 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
      12800 * (d : ℝ) ^ (1 / 8 : ℝ) := by
    calc |(calR v).trace|
        ≤ 16 * d / s * (|∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
          2 * Real.sqrt (∑ a, angularWeight v a ^ 2) *
            Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4)) := hT
      _ = 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
          32 * d / s * (Real.sqrt (∑ a, angularWeight v a ^ 2) *
            Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4)) := by ring
      _ ≤ 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
          32 * d / s * (400 * s * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2) := by
          gcongr
      _ = 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
          12800 * ((d : ℝ) * ((d : ℝ) ^ (-15 / 32 : ℝ)) ^ 2) := by
          field_simp
          ring
      _ ≤ 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
          12800 * (d : ℝ) ^ (1 / 8 : ℝ) := by
          gcongr
  have h2 : 12800 * (d : ℝ) ^ (1 / 8 : ℝ) * s <
      16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| * s :=
    mul_lt_mul_of_pos_right (by linarith) hsR
  have h3 : 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| * s =
      16 * d * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| := by
    field_simp
  rw [div_lt_iff₀ hdpos]
  linarith

/-- The arithmetic of the section bound: for `t = 800 d^(1/8) s / d`, `s ≥ d²/8`,
`W ≤ 160000 s` and `d ≥ 1280000²`, the Markov bound `5000 W² / (d² t⁴)` is at most
`d^(-2) / 64`. -/
private theorem section_bound_arith {d s : ℝ} (hd : 1638400000000 ≤ d) (hs : d ^ 2 / 8 ≤ s)
    {W : ℝ} (hW0 : 0 ≤ W) (hW : W ≤ 160000 * s) :
    5000 * W ^ 2 / d ^ 2 / (800 * d ^ (1 / 8 : ℝ) * s / d) ^ 4 ≤ d ^ (-2 : ℝ) / 64 := by
  have hdpos : 0 < d := by linarith
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hrpos : 0 < d ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hdpos _
  have hr4 : (1280000 : ℝ) ≤ (d ^ (1 / 8 : ℝ)) ^ 4 := by
    have h1 : (d ^ (1 / 8 : ℝ)) ^ 4 = Real.sqrt d := by
      rw [← Real.rpow_mul_natCast hdpos.le, Real.sqrt_eq_rpow]
      norm_num
    rw [h1, show (1280000 : ℝ) = Real.sqrt (1280000 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hd4 : d ^ 4 ≤ 64 * s ^ 2 := by
    have h8 : d ^ 2 ≤ 8 * s := by linarith
    calc d ^ 4 = (d ^ 2) ^ 2 := by ring
      _ ≤ (8 * s) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
      _ = 64 * s ^ 2 := by ring
  have hW2 : W ^ 2 ≤ (160000 * s) ^ 2 := pow_le_pow_left₀ hW0 hW 2
  have key : 320000 * W ^ 2 * d ^ 4 ≤ (800 * d ^ (1 / 8 : ℝ) * s) ^ 4 := by
    calc 320000 * W ^ 2 * d ^ 4 ≤ 320000 * (160000 * s) ^ 2 * (64 * s ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hW2 (by norm_num)) hd4 (by positivity)
            (by positivity)
      _ = 800 ^ 4 * 1280000 * s ^ 4 := by ring
      _ ≤ 800 ^ 4 * (d ^ (1 / 8 : ℝ)) ^ 4 * s ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr4 (by norm_num))
            (by positivity)
      _ = (800 * d ^ (1 / 8 : ℝ) * s) ^ 4 := by ring
  have hL : 5000 * W ^ 2 / d ^ 2 / (800 * d ^ (1 / 8 : ℝ) * s / d) ^ 4 =
      5000 * W ^ 2 * d ^ 2 / (800 * d ^ (1 / 8 : ℝ) * s) ^ 4 := by
    rw [div_pow]
    field_simp
  have hR : d ^ (-2 : ℝ) / 64 = 1 / (64 * d ^ 2) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hdpos.le, Real.rpow_two]
    field_simp
  rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 5000 * W ^ 2 * d ^ 2 * (64 * d ^ 2) = 320000 * W ^ 2 * d ^ 4 := by ring
    _ ≤ (800 * d ^ (1 / 8 : ℝ) * s) ^ 4 := key
    _ = 1 * (800 * d ^ (1 / 8 : ℝ) * s) ^ 4 := by ring

/-- **The seed trace bound.** On the seed and off-diagonal windows, `|Tr calR| ≤ C d^(1/8)`
except with probability `d^(-2)/32`. -/
theorem eventually_trace_calR_bound (h : AdmissibleFamily ε a m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        C * (d : ℝ) ^ (1 / 8 : ℝ) < |(calR v).trace|} ≤ (1 / 32 : ℝ≥0∞) * smallFailure d := by
  refine ⟨25600, by norm_num, ?_⟩
  filter_upwards [h.calibrated, h.aspect_range, eventually_rowNorm_gate_failure_le,
    eventually_ge_atTop (1638400000000 : ℕ)] with d hcal hwindow hgate hd
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hdR : (1638400000000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  -- calibration: `d²/8 ≤ m d ≤ d²`
  have hcal' : 2 * ((m d : ℝ) / (d : ℝ) ^ 2) = γ d := by
    rw [hcal, aspect]
    ring
  have hsl : (d : ℝ) ^ 2 / 8 ≤ m d := by
    have h1 : (1 : ℝ) / 8 ≤ (m d : ℝ) / (d : ℝ) ^ 2 := by linarith [hwindow.1]
    rw [le_div_iff₀ hd2] at h1
    linarith
  have hsu : (m d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : (m d : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 8 := by linarith [hwindow.2]
    rw [div_le_iff₀ hd2] at h1
    linarith
  have hsN : m d ≤ d ^ 2 := by exact_mod_cast hsu
  have hsR : (0 : ℝ) < m d := lt_of_lt_of_le (by positivity) hsl
  have hspos : 0 < m d := by exact_mod_cast hsR
  -- the row-norm gate radius is at most `1/2`
  have h2le : (2 : ℝ) ≤ (d : ℝ) ^ (15 / 32 : ℝ) := by
    have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by rw [h16]; linarith) (by norm_num)
      _ ≤ (d : ℝ) ^ (15 / 32 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hhalf : (d : ℝ) ^ (-15 / 32 : ℝ) ≤ 1 / 2 := by
    rw [show (-15 / 32 : ℝ) = -(15 / 32) by norm_num, Real.rpow_neg hdpos.le, one_div]
    exact inv_anti₀ (by norm_num) h2le
  -- the events
  let t : ℝ := 800 * (d : ℝ) ^ (1 / 8 : ℝ) * (m d : ℝ) / d
  have ht : 0 < t :=
    div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hdpos _)) hsR) hdpos
  let F : (Fin (m d) → Fin d → ℝ) → Fin (m d) → ℝ := fun θ =>
    (traceFreeGram θ)⁻¹ *ᵥ fun _ => 1
  have hF : Measurable F := measurable_traceFreeGram_inv_mulVec_one
  let A : Set (Fin (m d) → Fin d → ℝ) := {θ | ∑ a, F θ a ^ 2 ≤ 160000 * (m d : ℝ)}
  let S : Set ((Fin (m d) → Fin d → ℝ) × (Fin (m d) → ℝ)) :=
    {p | t < |∑ a, F p.1 a * (p.2 a - 1)|}
  let G : Set (Fin (m d) → Fin d → ℝ) :=
    {v | ∃ a, (d : ℝ) ^ (-15 / 32 : ℝ) < |v a ⬝ᵥ v a - 1|}
  let E : Set (Fin (m d) → Fin d → ℝ) := {v | unitRows v ∈ A ∧ (unitRows v, sqNorms v) ∈ S}
  have hA : MeasurableSet A :=
    measurableSet_le (Finset.measurable_sum _ (fun a _ =>
      ((measurable_pi_apply a).comp hF).pow_const 2)) measurable_const
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ (fun a _ =>
      ((measurable_pi_apply a).comp (hF.comp measurable_fst)).mul
        (((measurable_pi_apply a).comp measurable_snd).sub measurable_const))).abs
  -- off the gate, a large trace lands in `E`
  have hsub : {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧
      OffdiagWindowGood (γ d) v ∧ 25600 * (d : ℝ) ^ (1 / 8 : ℝ) < |(calR v).trace|} ⊆
      G ∪ E := by
    rintro v ⟨hg, -, htr⟩
    by_cases hG : v ∈ G
    · exact Or.inl hG
    · right
      have hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ (d : ℝ) ^ (-15 / 32 : ℝ) := by
        intro a
        by_contra hlt
        exact hG ⟨a, not_le.mp hlt⟩
      obtain ⟨h1, h2⟩ := weighted_fluctuation_large_of_trace hd1 v hwindow.1 hwindow.2 hg.1 hη
        hhalf hspos htr
      exact ⟨h1, h2⟩
  have hGμ : gaussianSample d (m d) G ≤ (1 / 64 : ℝ≥0∞) * smallFailure d := hgate (m d) hsN
  -- the section bound, by independence of directions and norms
  have hEμ : gaussianSample d (m d) E ≤ ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 64) := by
    refine measure_le_of_indepFun_section measurable_unitRows measurable_sqNorms
      (indepFun_unitRows_sqNorms (by omega)) hA hS ?_
    intro θ hθ
    have hW : ∑ a, F θ a ^ 2 ≤ 160000 * (m d : ℝ) := hθ
    have hW0 : 0 ≤ ∑ a, F θ a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
    change gaussianSample d (m d) {v | t < |∑ a, F θ a * (v a ⬝ᵥ v a - 1)|} ≤ _
    exact (weighted_fluctuation_tail_le (by omega) (F θ) ht).trans
      (ENNReal.ofReal_le_ofReal (section_bound_arith hdR hsl hW0 hW))
  have hfail : (1 / 64 : ℝ≥0∞) * smallFailure d + ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 64) =
      (1 / 32 : ℝ≥0∞) * smallFailure d := by
    have h64 : (1 / 64 : ℝ≥0∞) = ENNReal.ofReal (1 / 64 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have h32 : (1 / 32 : ℝ≥0∞) = ENNReal.ofReal (1 / 32 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    unfold smallFailure
    rw [h64, h32, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        25600 * (d : ℝ) ^ (1 / 8 : ℝ) < |(calR v).trace|}
      ≤ gaussianSample d (m d) (G ∪ E) := measure_mono hsub
    _ ≤ gaussianSample d (m d) G + gaussianSample d (m d) E := measure_union_le _ _
    _ ≤ (1 / 64 : ℝ≥0∞) * smallFailure d + ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 64) :=
        add_le_add hGμ hEμ
    _ = (1 / 32 : ℝ≥0∞) * smallFailure d := hfail

/-- **The seed diagonal correction from the two inverse-lift estimates.** The trace bound is
proved above and costs `1/32` of the small failure. -/
theorem diagonal_correction_of_lift_estimates (h : AdmissibleFamily ε a m γ) (f2 f3 : ℝ≥0∞)
    (hone : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (1 : Mat d)) (C * (d : ℝ) ^ (6 / 7 : ℝ))} ≤
          f2 * smallFailure d)
    (hfree : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (calRTraceFreeDiagonal v))
          (C * (d : ℝ) ^ (-1 / 180 : ℝ))} ≤ f3 * smallFailure d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (diagonalPart (calR v)))
          (C * (d : ℝ) ^ (-1 / 180 : ℝ))} ≤ (1 / 32 + f2 + f3) * smallFailure d :=
  diagonal_correction_of_estimates (1 / 32) f2 f3 (eventually_trace_calR_bound h) hone hfree

end EllipsoidFitting.Graph.RemainingScaffold
