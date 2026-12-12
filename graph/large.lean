import graph.small_coefficient_word_budget
import graph.fixed.deficit
import graph.coarse.chebyshev_norm_moment
import graph.semicircle.window
import graph.norm.fixed_word
import graph.norm.weighted_tail
import graph.semicircle.recurrence

/-!
# Large

This module collects the following parts, each in its own section:

- `noise_budget_scale`: The large-noise regime pays an arbitrarily small coefficient-budget fraction
- `noise_coarse_radius`: Actual coarse Chebyshev radius fits the large target noise
- `noise_prefix_trace`: Uniform actual coarse polynomial moments at large graph noise
- `noise_horizontal_chain_moment`: Actual injective horizontal-chain norm moments in the large-noise regime
-/

/-! ## `noise_budget_scale` -/

section

/-! # The large-noise regime pays an arbitrarily small coefficient-budget fraction -/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

/-- A fractional coefficient budget and every subpower arity exponential
fit the target noise once that noise is at least d^(1/1000). -/
theorem large_noise_fractional_budget_scale {d B Z E : ℝ} {D : ℕ}
    (hd : 1 ≤ d) (hB : 1 ≤ B)
    (hlower : d^(-1/2 : ℝ)*B^(3*D) ≤ Z)
    (hlarge : d^(1/1000 : ℝ) ≤ Z) (harity : Real.exp (10000*E) ≤ d) :
    B^(D/1000)*Real.exp E ≤ Z := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hL : 0 ≤ Real.log d := Real.log_nonneg hd
  have hLB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hZ : 0 < Z := (Real.rpow_pos_of_pos hd0 _).trans_le hlarge
  have hl := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos hd0 _) (pow_pos hB0 _)) hlower
  rw [Real.log_mul (Real.rpow_pos_of_pos hd0 _).ne' (pow_ne_zero _ hB0.ne'),
    Real.log_rpow hd0,Real.log_pow] at hl
  push_cast at hl
  have hz := Real.log_le_log (Real.rpow_pos_of_pos hd0 _) hlarge
  rw [Real.log_rpow hd0] at hz
  have he := Real.log_le_log (Real.exp_pos _) harity
  rw [Real.log_exp] at he
  have hdiv : (1000 : ℝ)*(D/1000 : ℕ) ≤ D := by
    exact_mod_cast (show 1000*(D/1000) ≤ D by omega)
  have hbudget := mul_le_mul_of_nonneg_right hdiv hLB
  have hlog : (D/1000 : ℕ)*Real.log B+E ≤ Real.log Z := by
    nlinarith only [hl,hz,he,hbudget,hL]
  apply (Real.log_le_log_iff (mul_pos (pow_pos hB0 _) (Real.exp_pos _)) hZ).mp
  rw [Real.log_mul (pow_ne_zero _ hB0.ne') (Real.exp_ne_zero _),Real.log_pow,Real.log_exp]
  exact hlog

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `noise_coarse_radius` -/

section

/-! # Actual coarse Chebyshev radius fits the large target noise -/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion NonnegativeMoments

/-- The coarse prefix uses only an arity exponential and a fixed small
fraction of the original coefficient budget. -/
theorem coarse_chebyshev_radius_le_fractional {f : DerivationTree →₀ ℝ}
    (hf : Separated f) {γ : ℝ} (hγ : 1/4 ≤ γ) (hvar : leadingVariance γ f=1)
    {D : ℕ} (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    {A : ℝ} (hA : finiteCoefficientL1 f ≤ A) (j : ℕ) :
    (2 : ℝ)^j*max 1 ((4*finiteCoefficientL1 f)^j) ≤
      (max 1 A)^(D/1000)*Real.exp (90000*((j : ℝ)+1)^2) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hs : 0 ≤ ((j : ℝ)+1)^2 := sq_nonneg _
  have hB : 1 ≤ (max 1 A)^(D/1000) := one_le_pow₀ (le_max_left _ _)
  have hB0 : 0 ≤ (max 1 A)^(D/1000) := zero_le_one.trans hB
  have hcoeff := NormalizedCoefficients.l1_pow_le_fractional_budget_mul_exp hf hγ hvar hsize hA
    1000 (by norm_num) j
  norm_num only [Nat.cast_ofNat] at hcoeff
  have htwo : (2 : ℝ)^j ≤ Real.exp (j : ℝ) := by
    calc
      _ ≤ (Real.exp 1)^j := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) j
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hfour : (4 : ℝ)^j ≤ Real.exp (4*(j : ℝ)) := by
    calc
      _ ≤ (Real.exp 4)^j := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (4 : ℝ)]) j
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsmall : 1 ≤ (max 1 A)^(D/1000)*Real.exp (85004*((j : ℝ)+1)^2) :=
    one_le_mul_of_one_le_of_one_le hB (Real.one_le_exp (by positivity))
  have hpow : (4*finiteCoefficientL1 f)^j ≤
      (max 1 A)^(D/1000)*Real.exp (85004*((j : ℝ)+1)^2) := by
    rw [mul_pow]
    calc
      _ ≤ Real.exp (4*(j : ℝ))*
          ((max 1 A)^(D/1000)*Real.exp (85000*((j : ℝ)+1)^2)) :=
        mul_le_mul hfour hcoeff (pow_nonneg (finiteCoefficientL1_nonneg _) j) (Real.exp_nonneg _)
      _ = (max 1 A)^(D/1000)*Real.exp (4*(j : ℝ)+85000*((j : ℝ)+1)^2) := by
        rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hB0
  calc
    _ ≤ Real.exp (j : ℝ)*
        ((max 1 A)^(D/1000)*Real.exp (85004*((j : ℝ)+1)^2)) :=
      mul_le_mul htwo (max_le hsmall hpow) (le_trans zero_le_one (le_max_left _ _)) (Real.exp_nonneg _)
    _ = (max 1 A)^(D/1000)*Real.exp ((j : ℝ)+85004*((j : ℝ)+1)^2) := by
      rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hB0

theorem coefficientMomentFactor_ge_budget {q D : ℕ} (hq : 1 ≤ q) (hD : 1 ≤ D) (A : ℝ) :
    (max 1 A)^(3*D) ≤ coefficientMomentFactor (max 1 A) q D := by
  have hbase : 0 ≤ max 1 A := zero_le_one.trans (le_max_left _ _)
  have hpow : (max 1 A)^(3*D) ≤ (3*max 1 A)^(3*D) :=
    pow_le_pow_left₀ hbase (by nlinarith) _
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hqd : (1 : ℝ) ≤ (q : ℝ)*D := one_le_mul_of_one_le_of_one_le hqR hDR
  unfold coefficientMomentFactor
  exact hpow.trans (le_mul_of_one_le_right (pow_nonneg (by positivity) _)
    (one_le_pow₀ hqd))

/-- The actual coefficient factor, rather than a size assumption on A,
controls the coarse radius throughout the large-noise regime. -/
theorem coarse_chebyshev_radius_le_large_noise {d A : ℝ} {q D j : ℕ}
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hD : 1 ≤ D)
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hvar : leadingVariance γ f=1)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (hA : finiteCoefficientL1 f ≤ A)
    (hlarge : d^(1/1000 : ℝ) ≤ d^(-1/2 : ℝ)*coefficientMomentFactor (max 1 A) q D)
    (harity : Real.exp (10000*(90000*((j : ℝ)+1)^2)) ≤ d) :
    (2 : ℝ)^j*max 1 ((4*finiteCoefficientL1 f)^j) ≤
      d^(-1/2 : ℝ)*coefficientMomentFactor (max 1 A) q D := by
  apply (coarse_chebyshev_radius_le_fractional hf hγ hvar hsize hA j).trans
  exact large_noise_fractional_budget_scale hd (le_max_left _ _)
    (mul_le_mul_of_nonneg_left (coefficientMomentFactor_ge_budget hq hD A)
      (Real.rpow_nonneg (zero_le_one.trans hd) _)) hlarge harity

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `noise_prefix_trace` -/

section

/-! # Uniform actual coarse polynomial moments at large graph noise -/

open Filter Topology Asymptotics MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion CorePhysical

/-- The coarse Chebyshev moment fits the target noise throughout its large
regime, with all arity and metadata premises discharged uniformly. -/
theorem eventually_large_noise_chebyshev_norm_moment_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in atTop, ∀ (m D j : ℕ) (γ A : ℝ)
      (f : DerivationTree →₀ ℝ),
      1 ≤ D → 0 < j →
      j ≤ W.cap d → (D : ℝ) ≤ Real.log (d : ℝ) →
      (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      leadingVariance γ f=1 →
      (∀ t ∈ f.support, Cactus.Proper t) →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) →
      finiteCoefficientL1 f ≤ A →
      (d : ℝ)^(1/1000 : ℝ) ≤
        (d : ℝ)^(-1/2 : ℝ)*coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) D →
      (∫ v, ‖aeval (evaluate v f) (varianceChebyshev 1 j)‖^(2*sharpenedTraceOrder ε d)
        ∂gaussianSample d m) ≤
      ((d : ℝ)+1)*((d : ℝ)^(-1/2 : ℝ)*
        coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) D)^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [W.large_noise,eventually_fixedWordCoreBase_norm_cost_small_at_window ε W,
    eventually_sharpenedTraceOrder ε] with d harity hmeta ho
  intro m D j γ A f hDpos hj hjcap hD hcal hγ hγ1 hvar hproper hsize hA hlarge
  have hcost : ∀ t ∈ f.support, t.cost ≤ D := by
    intro t ht
    have hs := hsize t ht
    rw [Cactus.encode_vertexCount] at hs
    omega
  obtain ⟨g,hsep,hsub,hL,hV,htrace⟩ := integral_evaluate_trace_even_le_coarse f ho.1 ho.2.1 hj
    hproper hcost hcal (by linarith : 0 ≤ γ) (by linarith : γ ≤ 1)
    (hmeta j D hjcap hD)
  have hb := integral_chebyshev_norm_even_le_coarse_radius f (finiteCoefficientL1_nonneg g)
    ho.2.1 hj htrace
  have hrad := coarse_chebyshev_radius_le_large_noise
    (by exact_mod_cast (by omega : 1 ≤ d)) ho.2.1 hDpos g hsep hγ ((hV γ).trans hvar)
    (fun t ht => hsize t (hsub ht)) (hL.trans hA) hlarge (harity j hjcap)
  exact hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))) hrad _)
    (by positivity))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `noise_horizontal_chain_moment` -/

section

/-! # Actual injective horizontal-chain norm moments in the large-noise regime

Signed coefficients are collected before comparison with absolute graphword
moments. The actual chain remains a symmetric polynomial matrix, so its even
norm moment is bounded by its actual trace moment. A single ordinary base
moment of the same total original-factor order then supplies the coarse bound.
-/

open Filter Topology Asymptotics MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion CorePhysical IsomorphismReduction EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments

private theorem horizontal_chain_eq_weighted_one {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) :
    evaluateFramed v (properHorizontalChain f s) = weightedHorizontalWord f (fun _ => 1) s v := by
  rw [evaluateFramed_chain_eq_wordSum]
  simp only [weightedHorizontalWord,one_smul]

/-- Actual chain traces use precisely the collected absolute base-word
moment; there is no independent L1 payment per original chain factor. -/
theorem abs_integral_horizontal_chain_trace_pow_le_base {d m j k : ℕ}
    (f : DerivationTree →₀ ℝ) (hj : 0 < j) :
    |∫ v : Fin m → Fin d → ℝ, (evaluateFramed v (properHorizontalChain f j)^k).trace
      ∂gaussianSample d m| ≤
      ∫ v : Fin m → Fin d → ℝ,
        (evaluate v (NonnegativeMoments.absolute (collect f))^(j*k)).trace ∂gaussianSample d m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hrepr (v : Fin m → Fin d → ℝ) :
      evaluateFramed v (properHorizontalChain f (n+1)) =
        weightedHorizontalWord (collect f) (fun _ => 1) (n+1) v :=
    (collect_horizontal f d m v (n+1)).symm.trans (horizontal_chain_eq_weighted_one (collect f) (n+1) v)
  simp_rw [hrepr]
  simpa only [one_pow,one_mul] using
    abs_integral_weightedHorizontalWord_trace_pow_le (n := n) (k := k) (collect f)
      (fun _ => 1) (B := (1 : ℝ)) (by norm_num) (by intro tail; norm_num)

/-- The genuine fixed-word estimate gives an actual horizontal-chain norm
moment, uniformly for all signed proper expansions after collection. -/
theorem integral_horizontal_chain_norm_even_le_coarse {d m q j D : ℕ}
    (f : DerivationTree →₀ ℝ) (hd : 0 < d) (hq : 0 < q) (hj : 0 < j)
    (hproper : ∀ t ∈ f.support, Cactus.Proper t)
    (hcost : ∀ t ∈ f.support, t.cost ≤ D)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsmall : (fixedWordCoreBase ((j*(2*q))*D) : ℝ)/d ≤ 1/2) :
    (∫ v : Fin m → Fin d → ℝ,
      ‖evaluateFramed v (properHorizontalChain f j)‖^(2*q) ∂gaussianSample d m) ≤
        (d : ℝ)*(4*finiteCoefficientL1 (collect f))^(j*(2*q)) := by
  have hTrace : Integrable (fun v : Fin m → Fin d → ℝ =>
      (evaluateFramed v (properHorizontalChain f j)^(2*q)).trace) (gaussianSample d m) :=
    (IsPolyFn.trace_pow (evaluateFramed_isPolyFn _) (2*q)).integrable
  have hNorm : (∫ v : Fin m → Fin d → ℝ,
      ‖evaluateFramed v (properHorizontalChain f j)‖^(2*q) ∂gaussianSample d m) ≤
      ∫ v : Fin m → Fin d → ℝ,
        (evaluateFramed v (properHorizontalChain f j)^(2*q)).trace ∂gaussianSample d m :=
    integral_mono_of_nonneg (Eventually.of_forall (fun v => pow_nonneg (norm_nonneg _) _))
      hTrace (Eventually.of_forall (fun v => norm_even_le_symmetric_trace
        (evaluateFramed_horizontal_isSymm f j v) hq))
  let g := NonnegativeMoments.absolute (collect f)
  have hsub : g.support ⊆ f.support := by
    simpa only [g,NonnegativeMoments.absolute_support] using collect_support f
  have hbase := integral_nonnegative_evaluate_trace_pow_le_fixed_words g hd
    (Nat.mul_pos hj (Nat.mul_pos (by decide) hq)) (NonnegativeMoments.absolute_nonneg _)
    (fun t ht => hproper t (hsub ht)) (fun t ht => hcost t (hsub ht)) hcal hγ hγ1 hsmall
  calc
    _ ≤ |∫ v : Fin m → Fin d → ℝ,
        (evaluateFramed v (properHorizontalChain f j)^(2*q)).trace ∂gaussianSample d m| :=
      hNorm.trans (le_abs_self _)
    _ ≤ ∫ v : Fin m → Fin d → ℝ,
        (evaluate v g^(j*(2*q))).trace ∂gaussianSample d m := abs_integral_horizontal_chain_trace_pow_le_base f hj
    _ ≤ _ := by simpa only [g,NonnegativeMoments.absolute_l1] using hbase

/-- The actual chain has the same sufficient large-noise moment bound as
the actual Chebyshev prefix. Every size certificate is discharged at the
prescribed trace order and original arity window. -/
theorem eventually_large_noise_horizontal_chain_norm_moment_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in atTop, ∀ (m D j : ℕ) (γ A : ℝ)
      (f : DerivationTree →₀ ℝ),
      1 ≤ D → 0 < j → j ≤ W.cap d →
      (D : ℝ) ≤ Real.log (d : ℝ) →
      (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 3/4 → leadingVariance γ f=1 →
      (∀ t ∈ f.support, Cactus.Proper t) →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) →
      finiteCoefficientL1 f ≤ A →
      (d : ℝ)^(1/1000 : ℝ) ≤ (d : ℝ)^(-1/2 : ℝ)*
        coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) D →
      (∫ v, ‖evaluateFramed v (properHorizontalChain f j)‖^(2*sharpenedTraceOrder ε d)
        ∂gaussianSample d m) ≤
      ((d : ℝ)+1)*((d : ℝ)^(-1/2 : ℝ)*
        coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) D)^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [W.large_noise,
    eventually_fixedWordCoreBase_norm_cost_small_at_window ε W,eventually_sharpenedTraceOrder ε]
    with d harity hmeta ho
  intro m D j γ A f hDpos hj hjcap hD hcal hγ hγ1 hvar hproper hsize hA hlarge
  have hcost : ∀ t ∈ f.support, t.cost ≤ D := by
    intro t ht
    have hs := hsize t ht
    rw [Cactus.encode_vertexCount] at hs
    omega
  have hmoment := integral_horizontal_chain_norm_even_le_coarse f ho.1 ho.2.1 hj hproper hcost
    hcal (by linarith : 0 ≤ γ) (by linarith : γ ≤ 1) (hmeta j D hjcap hD)
  let g := collect f
  have hsep : NonnegativeMoments.Separated g := collect_reduced f
  have hV : leadingVariance γ g=1 := (collect_variance γ f).trans hvar
  have hL : finiteCoefficientL1 g ≤ A := (finiteCoefficientL1_mapDomain_le _ f).trans hA
  have hrad := coarse_chebyshev_radius_le_large_noise
    (by exact_mod_cast (by omega : 1 ≤ d)) ho.2.1 hDpos g hsep hγ hV
    (fun t ht => hsize t (collect_support f ht)) hL hlarge (harity j hjcap)
  have hbase : (4*finiteCoefficientL1 g)^j ≤ (d : ℝ)^(-1/2 : ℝ)*
      coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) D := by
    apply (le_max_right 1 ((4*finiteCoefficientL1 g)^j)).trans
    apply le_trans _ hrad
    exact le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _))
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hX0 : 0 ≤ (4*finiteCoefficientL1 g)^j :=
    pow_nonneg (mul_nonneg (by norm_num) (finiteCoefficientL1_nonneg g)) j
  have hζ0 := hX0.trans hbase
  apply hmoment.trans
  calc
    _ = (d : ℝ)*((4*finiteCoefficientL1 g)^j)^(2*sharpenedTraceOrder ε d) := by rw [←pow_mul]
    _ ≤ (d : ℝ)*((d : ℝ)^(-1/2 : ℝ)*
        coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) D)^(2*sharpenedTraceOrder ε d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hbase _) (Nat.cast_nonneg d)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) ≤ (d : ℝ)+1) (pow_nonneg hζ0 _)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
