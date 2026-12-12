import Mathlib
import tighter.small_ball_symmetrization
import tighter.small_ball_opnorm
import tighter.model_bridge

/-!
# Discharging `SmallBallDeviation` and `KSRidgeSmallBall`

For the standard Gaussian sample `P = (stdGaussianPi d)^{⊗n}`, `0 < a`, `0 < T`:

`SmallBallDeviation P (psdTraceSet d) id a T (ofReal (devRate n d (d/√T) / a))`

with `devRate n d τ = (2/n)(√n + τ · 200 (√(nd) + d)/√d)` (`smallBallDeviation_std`).
The proof has these steps:
1. homogeneity, normalizing to `Tr R ≤ τ = d/√T` and `|b| ≤ 1`;
2. continuity of the population `L¹` value and a countable dense subset;
3. finite families: symmetrization, then contraction (`contraction_abs_linear`), then the
   covariance operator-norm bound `exists_qfBound_signedCov`;
4. Markov's inequality and a monotone union.

The repository-model version and the final `KSRidgeSmallBall` are `smallBallDeviation_wArr` and
`ksRidgeSmallBall_wArr`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {d n : ℕ}

/-- The deviation rate `(2/n)(√n + τ · 200 (√(nd) + d)/√d)`. -/
noncomputable def devRate (n d : ℕ) (τ : ℝ) : ℝ :=
  (2 / (n : ℝ)) * (Real.sqrt n + τ * (200 * (Real.sqrt ((n : ℝ) * d) + d)) / Real.sqrt d)

/-! ### The feature family -/

/-- `F κ g = |Option.elim κ 0 (b k − ⟨W(g), R k⟩)|`. -/
noncomputable def featFam {N : ℕ} (R : Fin N → SqMat d) (b : Fin N → ℝ) (κ : Option (Fin N))
    (g : Fin d → ℝ) : ℝ :=
  |Option.elim κ 0 (fun k => b k - frobPair (quadFeature g) (R k))|

theorem continuous_frobPair_quadFeature (R : SqMat d) :
    Continuous fun g : Fin d → ℝ => frobPair (quadFeature g) R := by
  have h : (fun g : Fin d → ℝ => frobPair (quadFeature g) R) =
      fun g => (Real.sqrt d)⁻¹ * (g ⬝ᵥ (R *ᵥ g) - R.trace) := by
    funext g; exact frobPair_quadFeature g R
  rw [h]
  exact continuous_const.mul ((continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id)).sub continuous_const)

theorem measurable_featFam {N : ℕ} (R : Fin N → SqMat d) (b : Fin N → ℝ) (κ : Option (Fin N)) :
    Measurable (featFam R b κ) := by
  rcases κ with _ | k
  · exact (measurable_const : Measurable fun _ : Fin d → ℝ => |(0 : ℝ)|)
  · exact (continuous_abs.comp (continuous_const.sub
      (continuous_frobPair_quadFeature (R k)))).measurable

theorem integrable_featFam {N : ℕ} (R : Fin N → SqMat d) (b : Fin N → ℝ) (κ : Option (Fin N)) :
    Integrable (featFam R b κ) (stdGaussianPi d) := by
  rcases κ with _ | k
  · exact (integrable_const (|(0 : ℝ)|) : Integrable (fun _ : Fin d → ℝ => |(0 : ℝ)|) (stdGaussianPi d))
  · exact (((memLp_const (b k)).sub (memLp_frobPair_quadFeature (R k))).integrable
      (by norm_num)).abs

/-! ### The finite-family bound -/

theorem integral_symL_le {N : ℕ} (hd : 0 < d) (hn : 0 < n) (R : Fin N → SqMat d)
    (b : Fin N → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hR : ∀ k, (R k).PosSemidef)
    (hRt : ∀ k, (R k).trace ≤ τ) (hb : ∀ k, |b k| ≤ 1) :
    ∫ G, symL (stdGaussianPi d) (featFam R b) G ∂(Measure.pi fun _ : Fin n => stdGaussianPi d) ≤
      devRate n d τ := by
  set P := Measure.pi fun _ : Fin n => stdGaussianPi d
  have hsym := symmetrization (μ := stdGaussianPi d) (n := n) (featFam R b)
    (measurable_featFam R b) (integrable_featFam R b)
  -- operator-norm bounds
  have hop : ∀ ε : Fin n → Bool, ∃ r : (Fin n → Fin d → ℝ) → ℝ, Measurable r ∧ (∀ G, 0 ≤ r G) ∧
      (∀ G, QFBound (∑ i, sgn (ε i) • (Matrix.vecMulVec (G i) (G i) - 1)) (r G)) ∧
      Integrable r P ∧ ∫ G, r G ∂P ≤ 200 * (Real.sqrt ((n : ℝ) * d) + d) := fun ε =>
    exists_qfBound_signedCov d n (fun i => sgn (ε i)) (fun i => by rw [abs_sgn])
  choose r hrm hr0 hrQ hri hrint using hop
  have hpt : ∀ G : Fin n → Fin d → ℝ, ∑ ε : Fin n → Bool, symA (featFam R b) ε G ≤
      ∑ ε : Fin n → Bool, (1 / (n : ℝ)) * (|∑ i, sgn (ε i)| + τ * r ε G / Real.sqrt d) := by
    intro G
    have h := contraction_abs_linear (d := d) G R b hτ hR hRt hb (fun ε => r ε G)
      (fun ε => hr0 ε G) (fun ε => hrQ ε G)
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun ε _ => ?_
    unfold symA featFam
    congr 1; funext κ
    rw [zero_add]
  have hAi : ∀ ε, Integrable (symA (featFam R b) ε) P := fun ε =>
    integrable_symA (featFam R b) (measurable_featFam R b) (integrable_featFam R b) ε
  have hRi : ∀ ε : Fin n → Bool, Integrable (fun G => (1 / (n : ℝ)) *
      (|∑ i, sgn (ε i)| + τ * r ε G / Real.sqrt d)) P := fun ε =>
    ((integrable_const _).add (((hri ε).const_mul τ).div_const _)).const_mul _
  have hsum : ∑ ε : Fin n → Bool, ∫ G, symA (featFam R b) ε G ∂P ≤
      ∑ ε : Fin n → Bool, (1 / (n : ℝ)) * (|∑ i, sgn (ε i)| +
        τ * (200 * (Real.sqrt ((n : ℝ) * d) + d)) / Real.sqrt d) := by
    rw [← integral_finsetSum _ fun ε _ => hAi ε]
    calc ∫ G, ∑ ε : Fin n → Bool, symA (featFam R b) ε G ∂P
        ≤ ∫ G, ∑ ε : Fin n → Bool, (1 / (n : ℝ)) * (|∑ i, sgn (ε i)| + τ * r ε G / Real.sqrt d) ∂P :=
          integral_mono (integrable_finsetSum _ fun ε _ => hAi ε)
            (integrable_finsetSum _ fun ε _ => hRi ε) hpt
      _ = ∑ ε : Fin n → Bool, (1 / (n : ℝ)) * (|∑ i, sgn (ε i)| +
            τ * (∫ G, r ε G ∂P) / Real.sqrt d) := by
          rw [integral_finsetSum _ fun ε _ => hRi ε]
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [integral_const_mul, integral_add (integrable_const _)
            (((hri ε).const_mul τ).div_const _), integral_div, integral_const_mul]
          simp
      _ ≤ _ := by
          refine Finset.sum_le_sum fun ε _ => ?_
          have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
          have := hrint ε
          have hn' : 0 ≤ 1 / (n : ℝ) := by positivity
          gcongr
  have hsgn := sum_abs_sum_sgn_le n
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  calc ∫ G, symL (stdGaussianPi d) (featFam R b) G ∂P
      ≤ (2 / 2 ^ n) * ∑ ε : Fin n → Bool, ∫ G, symA (featFam R b) ε G ∂P := hsym
    _ ≤ (2 / 2 ^ n) * ∑ ε : Fin n → Bool, (1 / (n : ℝ)) * (|∑ i, sgn (ε i)| +
        τ * (200 * (Real.sqrt ((n : ℝ) * d) + d)) / Real.sqrt d) := by gcongr
    _ = (2 / 2 ^ n) * (1 / (n : ℝ)) * (∑ ε : Fin n → Bool, |∑ i, sgn (ε i)| +
        2 ^ n * (τ * (200 * (Real.sqrt ((n : ℝ) * d) + d)) / Real.sqrt d)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (2 / 2 ^ n) * (1 / (n : ℝ)) * (2 ^ n * Real.sqrt n +
        2 ^ n * (τ * (200 * (Real.sqrt ((n : ℝ) * d) + d)) / Real.sqrt d)) := by gcongr
    _ = devRate n d τ := by
        unfold devRate; field_simp

/-! ### Continuity of the population `L¹` value -/

theorem sq_integral_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, |X ω| ∂μ) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂μ := by
  set c := ∫ ω, |X ω| ∂μ
  have h1 : Integrable (fun ω => |X ω|) μ := (hX.integrable (by norm_num)).abs
  have h2 : Integrable (fun ω => X ω ^ 2) μ := hX.integrable_sq
  have hnn : 0 ≤ ∫ ω, (|X ω| - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have e : (fun ω => (|X ω| - c) ^ 2) = fun ω => X ω ^ 2 - 2 * c * |X ω| + c ^ 2 := by
    funext ω; rw [sub_sq, sq_abs]; ring
  rw [e, integral_add (f := fun ω => X ω ^ 2 - 2 * c * |X ω|) (g := fun _ => c ^ 2)
    (h2.sub (h1.const_mul _)) (integrable_const _),
    integral_sub (f := fun ω => X ω ^ 2) (g := fun ω => 2 * c * |X ω|) h2 (h1.const_mul _),
    integral_const_mul] at hnn
  simp only [integral_const, probReal_univ, one_smul] at hnn
  nlinarith

theorem abs_popL1_sub_le (hd : 0 < d) {R R' : SqMat d} (hRR : (R - R').IsHermitian) (b b' : ℝ) :
    |popL1 R b - popL1 R' b'| ≤ |b - b'| + Real.sqrt (frobRidge (R - R')) := by
  have hX := memLp_frobPair_quadFeature (d := d) R
  have hX' := memLp_frobPair_quadFeature (d := d) R'
  have hY : Integrable (fun g => |b - frobPair (quadFeature g) R|) (stdGaussianPi d) :=
    (((memLp_const b).sub hX).integrable (by norm_num)).abs
  have hY' : Integrable (fun g => |b' - frobPair (quadFeature g) R'|) (stdGaussianPi d) :=
    (((memLp_const b').sub hX').integrable (by norm_num)).abs
  have hD := memLp_frobPair_quadFeature (d := d) (R - R')
  have hDi : Integrable (fun g => |frobPair (quadFeature g) (R - R')|) (stdGaussianPi d) :=
    (hD.integrable (by norm_num)).abs
  unfold popL1
  rw [← integral_sub hY hY']
  calc |∫ g, (|b - frobPair (quadFeature g) R| - |b' - frobPair (quadFeature g) R'|)
        ∂stdGaussianPi d|
      ≤ ∫ g, (|b - b'| + |frobPair (quadFeature g) (R - R')|) ∂stdGaussianPi d := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((integrable_const _).add hDi)
          (Eventually.of_forall fun g => ?_)
        rw [Real.norm_eq_abs, map_sub]
        calc |(|b - frobPair (quadFeature g) R| - |b' - frobPair (quadFeature g) R'|)|
            ≤ |(b - frobPair (quadFeature g) R) - (b' - frobPair (quadFeature g) R')| :=
              abs_abs_sub_abs_le_abs_sub _ _
          _ = |(b - b') - (frobPair (quadFeature g) R - frobPair (quadFeature g) R')| := by
              ring_nf
          _ ≤ _ := abs_sub _ _
    _ = |b - b'| + ∫ g, |frobPair (quadFeature g) (R - R')| ∂stdGaussianPi d := by
        rw [integral_add (integrable_const _) hDi]; simp
    _ ≤ |b - b'| + Real.sqrt (frobRidge (R - R')) := by
        gcongr
        have h2 := sq_integral_abs_le (hD.mono_exponent (by norm_num))
        rw [(actual_feature_moments hd hRR).2] at h2
        exact Real.le_sqrt_of_sq_le h2

theorem continuous_frobRidge : Continuous (frobRidge (d := d)) := by
  unfold frobRidge; fun_prop

/-- `p ↦ popL1 p.1 p.2` is continuous on `{p | p.1 Hermitian}`. -/
theorem continuousOn_popL1 (hd : 0 < d) :
    ContinuousOn (fun p : SqMat d × ℝ => popL1 p.1 p.2) {p | p.1.IsHermitian} := by
  intro p0 hp0
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun p : SqMat d × ℝ => |p.2 - p0.2| + Real.sqrt (frobRidge (p.1 - p0.1)))
      (𝓝[{p | p.1.IsHermitian}] p0) (𝓝 0) := by
    have hc : Continuous fun p : SqMat d × ℝ => |p.2 - p0.2| + Real.sqrt (frobRidge (p.1 - p0.1)) :=
      ((continuous_snd.sub continuous_const).abs).add
        (continuous_frobRidge.comp (continuous_fst.sub continuous_const)).sqrt
    have := (hc.tendsto p0).mono_left (nhdsWithin_le_nhds (s := {p : SqMat d × ℝ | p.1.IsHermitian}))
    have h0 : |p0.2 - p0.2| + Real.sqrt (frobRidge (p0.1 - p0.1)) = 0 := by
      simp [frobRidge]
    rwa [h0] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [Real.norm_eq_abs]
  exact abs_popL1_sub_le hd (hp.sub hp0) p.2 p0.2

/-! ### Homogeneity -/

theorem popL1_smul {c : ℝ} (hc : 0 ≤ c) (R : SqMat d) (b : ℝ) :
    popL1 (c • R) (c * b) = c * popL1 R b := by
  unfold popL1
  rw [← integral_const_mul]
  congr 1; funext g
  rw [map_smul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hc]

/-! ### The main deviation theorem -/

/-- The normalized parameter set `{(R, b) | R ⪰ 0, Tr R ≤ τ, |b| ≤ 1}`. -/
def normSet (d : ℕ) (τ : ℝ) : Set (SqMat d × ℝ) :=
  {p | p.1.PosSemidef ∧ p.1.trace ≤ τ ∧ |p.2| ≤ 1}

/-- Empirical deviation `D(p, G) = popL1 p − (1/n) ∑ |p₂ − ⟨W(Gᵢ), p₁⟩|`. -/
noncomputable def devFun (p : SqMat d × ℝ) (G : Fin n → Fin d → ℝ) : ℝ :=
  popL1 p.1 p.2 - (1 / (n : ℝ)) * ∑ i, |p.2 - frobPair (quadFeature (G i)) p.1|

theorem continuousOn_devFun (hd : 0 < d) (G : Fin n → Fin d → ℝ) :
    ContinuousOn (fun p : SqMat d × ℝ => devFun p G) {p | p.1.IsHermitian} := by
  have h1 : Continuous fun p : SqMat d × ℝ => ∑ i, |p.2 - frobPair (quadFeature (G i)) p.1| :=
    continuous_finsetSum Finset.univ fun i _ =>
      (continuous_snd.sub (((frobPair (quadFeature (G i))).continuous_of_finiteDimensional).comp
        continuous_fst)).abs
  have h2 : Continuous fun p : SqMat d × ℝ =>
      (1 / (n : ℝ)) * ∑ i, |p.2 - frobPair (quadFeature (G i)) p.1| :=
    continuous_const.mul h1
  exact (continuousOn_popL1 hd).sub h2.continuousOn

theorem devFun_eq (hn : 0 < n) (p : SqMat d × ℝ) (G : Fin n → Fin d → ℝ) :
    devFun p G = (1 / (n : ℝ)) * ∑ i, (popL1 p.1 p.2 - |p.2 - frobPair (quadFeature (G i)) p.1|) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold devFun
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

set_option maxHeartbeats 1000000 in
theorem smallBallDeviation_std (hd : 0 < d) (hn : 0 < n) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    SmallBallDeviation (Measure.pi fun _ : Fin n => stdGaussianPi d) (psdTraceSet d)
      (fun G => G) a T (ENNReal.ofReal (devRate n d (d / Real.sqrt T) / a)) := by
  set P := Measure.pi fun _ : Fin n => stdGaussianPi d
  set τ := (d : ℝ) / Real.sqrt T with hτdef
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hτ : 0 ≤ τ := by positivity
  set U := normSet d τ
  have : SecondCountableTopology (SqMat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hUH : U ⊆ {p | p.1.IsHermitian} := fun p hp => hp.1.isHermitian
  -- a countable dense subset
  obtain ⟨U0, hU0c, hU0d⟩ := TopologicalSpace.exists_countable_dense (α := U)
  have hUne : Nonempty U := ⟨⟨(0, 0), PosSemidef.zero, by simp [hτ], by simp⟩⟩
  have hU0ne : U0.Nonempty := hU0d.nonempty
  obtain ⟨e, he⟩ := hU0c.exists_eq_range hU0ne
  -- finite families and their bad events
  let Rf : (N : ℕ) → Fin (N + 1) → SqMat d := fun N k => (e k).1.1
  let bf : (N : ℕ) → Fin (N + 1) → ℝ := fun N k => (e k).1.2
  let B : ℕ → Set (Fin n → Fin d → ℝ) := fun N => {G | ∃ k ≤ N, a < devFun (e k).1 G}
  have hBmono : Monotone B := fun N M hNM G ⟨k, hk, h⟩ => ⟨k, hk.trans hNM, h⟩
  have hBle : ∀ N, P (B N) ≤ ENNReal.ofReal (devRate n d τ / a) := by
    intro N
    have hsub : B N ⊆ {G | a ≤ symL (stdGaussianPi d) (featFam (Rf N) (bf N)) G} := by
      rintro G ⟨k, hk, hlt⟩
      simp only [Set.mem_ofPred_eq]
      refine le_trans hlt.le (le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove
        (some ⟨k, Nat.lt_succ_of_le hk⟩)))
      rw [devFun_eq hn]
      rfl
    have hint := integrable_symL (μ := stdGaussianPi d) (n := n) (featFam (Rf N) (bf N))
      (measurable_featFam _ _) (integrable_featFam _ _)
    have hnn : 0 ≤ᵐ[P] symL (stdGaussianPi d) (featFam (Rf N) (bf N)) :=
      Eventually.of_forall fun G => by
        refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove none)
        simp [featFam, Option.elim]
    have hmk := mul_meas_ge_le_integral_of_nonneg hnn hint a
    have hbound := integral_symL_le hd hn (Rf N) (bf N) hτ (fun k => (e k).2.1)
      (fun k => (e k).2.2.1) (fun k => (e k).2.2.2)
    refine (measure_mono hsub).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ ha, mul_comm]
    exact hmk.trans hbound
  -- the bad event is contained in the union
  have hcover : {G : Fin n → Fin d → ℝ | ¬ ∀ R ∈ psdTraceSet d, ∀ b, T ≤ frobRidge R + b ^ 2 →
      popL1 R b - a * Real.sqrt (frobRidge R + b ^ 2) ≤
        (1 / n) * ∑ i, |b - frobPair (quadFeature (G i)) R|} ⊆ ⋃ N, B N := by
    intro G hG
    simp only [Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at hG
    obtain ⟨R, hR, b, hT', hlt⟩ := hG
    set s := Real.sqrt (frobRidge R + b ^ 2)
    have hs : Real.sqrt T ≤ s := Real.sqrt_le_sqrt hT'
    have hs0 : 0 < s := lt_of_lt_of_le hsT hs
    have hsinv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
    have hpU : ((s⁻¹ • R, s⁻¹ * b) : SqMat d × ℝ) ∈ U := by
      refine ⟨hR.1.smul hsinv, ?_, ?_⟩
      · simp only [trace_smul, smul_eq_mul, hR.2]
        rw [hτdef, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) hsT hs
      · rw [abs_mul, abs_of_nonneg hsinv, inv_mul_le_iff₀ hs0, mul_one]
        have hb2 : b ^ 2 ≤ frobRidge R + b ^ 2 := by linarith [frobRidge_nonneg R]
        calc |b| = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
          _ ≤ s := Real.sqrt_le_sqrt hb2
    have hD : a < devFun ((s⁻¹ • R, s⁻¹ * b) : SqMat d × ℝ) G := by
      unfold devFun
      simp only
      rw [popL1_smul hsinv]
      have hemp : ∀ i, |s⁻¹ * b - frobPair (quadFeature (G i)) (s⁻¹ • R)| =
          s⁻¹ * |b - frobPair (quadFeature (G i)) R| := by
        intro i
        rw [map_smul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hsinv]
      simp only [hemp, ← Finset.mul_sum]
      have : a * s < popL1 R b - (1 / n) * ∑ i, |b - frobPair (quadFeature (G i)) R| := by
        linarith
      have h2 : a < s⁻¹ * (popL1 R b - (1 / n) * ∑ i, |b - frobPair (quadFeature (G i)) R|) := by
        rw [lt_inv_mul_iff₀ hs0]; linarith
      linarith [show s⁻¹ * (popL1 R b - (1 / n) * ∑ i, |b - frobPair (quadFeature (G i)) R|) =
        s⁻¹ * popL1 R b - 1 / n * (s⁻¹ * ∑ i, |b - frobPair (quadFeature (G i)) R|) by ring]
    -- density
    have hopen : IsOpen {u : U | a < devFun u.1 G} := by
      have hc : Continuous fun u : U => devFun u.1 G :=
        ((continuousOn_devFun hd G).mono hUH).domRestrict
      exact isOpen_lt continuous_const hc
    obtain ⟨u, hu0, hu⟩ := hU0d.exists_mem_open hopen ⟨⟨_, hpU⟩, hD⟩
    rw [he] at hu0
    obtain ⟨k, rfl⟩ := hu0
    exact Set.mem_iUnion.mpr ⟨k, k, le_rfl, hu⟩
  calc P _ ≤ P (⋃ N, B N) := measure_mono hcover
    _ = ⨆ N, P (B N) := hBmono.measure_iUnion
    _ ≤ _ := iSup_le hBle

/-! ### Transfer to the repository model and the final small-ball theorem -/

theorem map_sqrt_smul_gaussianSample (hd : 0 < d) (n : ℕ) :
    (gaussianSample d n).map (sampleSmul (Real.sqrt d)) =
      Measure.pi fun _ : Fin n => stdGaussianPi d := by
  have hs : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hd)
  rw [gaussianSample_eq_map_smul, Measure.map_map (measurable_sampleSmul _)
    (measurable_sampleSmul _)]
  have : sampleSmul (d := d) (m := n) (Real.sqrt d) ∘ sampleSmul (Real.sqrt d)⁻¹ = id := by
    funext v; funext i; simp [sampleSmul, smul_smul, mul_inv_cancel₀ hs]
  rw [this, Measure.map_id]
  rfl

/-- The deviation event for the repository sample `gᵢ = √d vᵢ`. -/
theorem smallBallDeviation_wArr (hd : 0 < d) (hn : 0 < n) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    SmallBallDeviation (gaussianSample d n) (psdTraceSet d) (fun v i => Real.sqrt d • v i) a T
      (ENNReal.ofReal (devRate n d (d / Real.sqrt T) / a)) := by
  -- the bad event is the preimage of the standard bad event
  have hstd := smallBallDeviation_std (d := d) hd hn ha hT
  unfold SmallBallDeviation at hstd ⊢
  set Bstd := {G : Fin n → Fin d → ℝ | ¬ ∀ R ∈ psdTraceSet d, ∀ b, T ≤ frobRidge R + b ^ 2 →
      popL1 R b - a * Real.sqrt (frobRidge R + b ^ 2) ≤
        (1 / n) * ∑ i, |b - frobPair (quadFeature (G i)) R|}
  have hpre : {v : Fin n → Fin d → ℝ | ¬ ∀ R ∈ psdTraceSet d, ∀ b, T ≤ frobRidge R + b ^ 2 →
      popL1 R b - a * Real.sqrt (frobRidge R + b ^ 2) ≤
        (1 / n) * ∑ i, |b - frobPair (quadFeature (Real.sqrt d • v i)) R|} =
      sampleSmul (Real.sqrt d) ⁻¹' Bstd := rfl
  rw [hpre]
  -- outer measures: use a measurable superset of `Bstd` with the same bound
  obtain ⟨S, hBS, hSm, hSeq⟩ := exists_measurable_superset (Measure.pi fun _ : Fin n => stdGaussianPi d) Bstd
  calc gaussianSample d n (sampleSmul (Real.sqrt d) ⁻¹' Bstd)
      ≤ gaussianSample d n (sampleSmul (Real.sqrt d) ⁻¹' S) := measure_mono fun v hv => hBS hv
    _ = (Measure.pi fun _ : Fin n => stdGaussianPi d) S := by
        rw [← Measure.map_apply (measurable_sampleSmul _) hSm, map_sqrt_smul_gaussianSample hd]
    _ = (Measure.pi fun _ : Fin n => stdGaussianPi d) Bstd := hSeq
    _ ≤ _ := hstd

/-- **`KSRidgeSmallBall` for the repository sample, unconditionally.** For `d, n > 0` and any
threshold `T > 0`, with `c = 1/3840` and failure bound `devRate n d (d/√T) · 4√240`. -/
theorem ksRidgeSmallBall_wArr (hd : 0 < d) (hn : 0 < n) {T : ℝ} (hT : 0 < T) :
    KSRidgeSmallBall (gaussianSample d n) (psdTraceSet d)
      (fun v i => quadFeature (Real.sqrt d • v i)) (1 / 3840) T
      (ENNReal.ofReal (devRate n d (d / Real.sqrt T) / (1 / (4 * Real.sqrt 240)))) :=
  ksRidgeSmallBall_wArr_of_deviation hd hn
    (smallBallDeviation_wArr hd hn (by positivity) hT)

/-! ### The rate -/

/-- For `d²/5 ≤ n`: `devRate n d (d/√T) ≤ 2/√n + 400(√5 + 5)/√T`. -/
theorem devRate_le (hd : 0 < d) (hn : (d : ℝ) ^ 2 / 5 ≤ n) {T : ℝ} (hT : 0 < T) :
    devRate n d (d / Real.sqrt T) ≤ 2 / Real.sqrt n + 400 * (Real.sqrt 5 + 5) / Real.sqrt T := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hnn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hdd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (by linarith)
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs5 : 0 < Real.sqrt 5 := by positivity
  -- d ≤ √5 √n
  have hdn : (d : ℝ) ≤ Real.sqrt 5 * Real.sqrt n := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  unfold devRate
  rw [Real.sqrt_mul hn0.le]
  set sn := Real.sqrt n
  set sd := Real.sqrt d
  have e : 2 / (n : ℝ) * (sn + d / Real.sqrt T * (200 * (sn * sd + d)) / sd) =
      2 / sn + 400 * (d / (sn * Real.sqrt T)) + 400 * (d * sd / (n * Real.sqrt T)) := by
    rw [show (n : ℝ) = sn * sn from hnn.symm, show (d : ℝ) = sd * sd from hdd.symm]
    field_simp
    ring
  rw [e]
  have t1 : d / (Real.sqrt n * Real.sqrt T) ≤ Real.sqrt 5 / Real.sqrt T := by
    rw [div_le_div_iff₀ (by positivity) hsT]
    nlinarith
  have t2 : d * Real.sqrt d / (n * Real.sqrt T) ≤ 5 / Real.sqrt T := by
    rw [div_le_div_iff₀ (by positivity) hsT]
    have h1 : d * Real.sqrt d ≤ (d : ℝ) ^ 2 := by
      have : Real.sqrt d ≤ d := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
      nlinarith
    nlinarith
  have : 400 * (Real.sqrt 5 + 5) / Real.sqrt T =
      400 * (Real.sqrt 5 / Real.sqrt T) + 400 * (5 / Real.sqrt T) := by ring
  rw [this]
  linarith

end EllipsoidFitting.TighterWindow
