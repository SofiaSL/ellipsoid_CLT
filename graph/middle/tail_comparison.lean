import graph.original.estimates_budgets
import graph.semicircle.convolution_moment_transfer
import graph.labeling_isomorphism
import graph.centered.collision_analytic_transfer
import graph.large
import graph.semicircle.window
import graph.semicircle.recurrence
import graph.actual.local_middle_support
import graph.norm.correction
import graph.doubled
import graph.prefix
import graph.actual.collision
import graph.vertical.initial.raw_budget
import graph.horizontal.scaling
import graph.middle.tail_envelope
import graph.offdiag.gram.tight_window
import graph.horizontal.stem_variance
import graph.middle.tail_moments

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MiddleTailSourceVariance
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  HorizontalStemExpansion CompressedLiftGram VerticalMPCollision WrapTelescope
  InitialRootedWick HorizontalSourceMoments CompletedTrace
  OriginalEstimatesProof.CorePhysical InitialWrapHermite

theorem eventually_source_Markov_ratio32 (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, (d : ℝ) / 4 ^ (2 * sharpenedTraceOrder ε d) ≤
      1 / (32 * (d : ℝ) ^ 2) := by
  filter_upwards [eventually_sharpenedTraceOrder ε, eventually_ge_atTop (32 : ℕ)]
    with d ho hd
  have hd32 : (32 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hq : 3 * Real.log (d : ℝ) ≤ (sharpenedTraceOrder ε d : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left ho.2.2.2.1
      (Nat.cast_nonneg (sharpenedTraceOrder ε d))
    nlinarith [ho.2.2.2.2, Real.log_nonneg (show (1 : ℝ) ≤ d by linarith)]
  have hb := dimension_add_one_le_two_pow (by omega : 2 ≤ d) hq
  have hpow : (d : ℝ) ^ 4 ≤ (4 : ℝ) ^ (2 * sharpenedTraceOrder ε d) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg d)
      (by linarith : (d : ℝ) ≤ 2 ^ sharpenedTraceOrder ε d) 4
    apply hh.trans_eq
    rw [← pow_mul, show sharpenedTraceOrder ε d * 4 =
      2 * (2 * sharpenedTraceOrder ε d) by omega, pow_mul]
    norm_num
  have hdim : 32 * (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
    have hh := mul_le_mul_of_nonneg_right hd32 (pow_nonneg hd0.le 3)
    nlinarith
  apply (div_le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) _)
    (by positivity : (0 : ℝ) < 32 * (d : ℝ) ^ 2)).mpr
  nlinarith

theorem coefficientMomentFactor_mono_le {D V : ℕ} (hDV : D ≤ V)
    {A B q : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hB : 1 ≤ B) (hq : 0 ≤ q) :
    coefficientMomentFactor A q D ≤ coefficientMomentFactor B q V := by
  have hbase : 1 ≤ 3 * B := by linarith
  have hp : (3 * A) ^ (3 * D) ≤ (3 * B) ^ (3 * V) := by
    exact (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * A)
      (by linarith : 3 * A ≤ 3 * B) _).trans
      (pow_le_pow_right₀ hbase (Nat.mul_le_mul_left 3 hDV))
  have hqD : q * (D : ℝ) ≤ q * V := by gcongr
  unfold coefficientMomentFactor
  exact mul_le_mul hp (pow_le_pow_left₀ (by positivity) hqD 2)
    (sq_nonneg _) (pow_nonneg (by positivity) _)

end EllipsoidFitting.Graph.MiddleTailSourceVariance

open Matrix MeasureTheory Filter Topology
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MiddleFiniteProbability
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalStemExpansion IsomorphismReduction MiddleMomentTools MiddleEnvelope
  NormalizedCoefficients

noncomputable def comparisonConstant (Cs : ℝ) : ℝ :=
  4*(4096*Cs+2*headEnvelopeConstant+2048*Real.exp 340*Cs)

theorem comparisonConstant_pos {Cs : ℝ} (hCs : 1 ≤ Cs) :
    0 < comparisonConstant Cs := by
  unfold comparisonConstant
  have hc : 0 < Cs := lt_of_lt_of_le zero_lt_one hCs
  have hh := headEnvelopeConstant_pos
  positivity

end EllipsoidFitting.Graph.MiddleFiniteProbability

open Matrix MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MiddleTailSourceVariance
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalStemExpansion
  MiddleMomentTools MiddleEnvelope MiddleFiniteProbability

end EllipsoidFitting.Graph.MiddleTailSourceVariance

set_option maxRecDepth 4096

open Matrix MeasureTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CleanSeedMiddle
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalStemExpansion
  IsomorphismReduction VerticalRawEvaluation MiddleMomentTools

noncomputable def seedBase : DerivationTree →₀ ℝ:=Finsupp.single (.node 0 []) 1

noncomputable def seedDifference (γ : ℝ) (N T : ℕ) : DerivationTree →₀ ℝ:=
  stemCombination seedBase (Finset.range (T+1)) (rawTailCoefficient γ N T)

theorem seedDifference_evaluate {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    {N T : ℕ} (hNT : N≤ T) :
    evaluate v (seedDifference γ N T)=rawSeedLeading v γ N-rawSeedLeading v γ T := by
  have hterm (n : ℕ) : evaluate v
      (Finsupp.mapDomain (addRootStem n) seedBase)=(Cactus.encode (.node n [])).toShape.matrix v := by
    simp only [seedBase,Finsupp.mapDomain_single,addRootStem,Nat.add_zero,
      evaluate_derivation_single,one_smul]
  change evaluate v (∑n∈Finset.range (T+1),rawTailCoefficient γ N T n •
    Finsupp.mapDomain (addRootStem n) seedBase)=_
  rw [map_sum]
  simp only [map_sub,map_smul,hterm,rawTailCoefficient,mul_smul,sub_smul,Finset.sum_sub_distrib]
  have he (n : ℕ) : (-1 : ℝ)^n • (Cactus.encode (.node n [])).toShape.matrix v=seedLevel v n := by
    simp only [Cactus.encode,List.map_nil,FramedShape.terminal,seedLevel]
  simp_rw [he]
  have hN : (∑n∈Finset.range (T+1),rawPathCutMultiplier γ N n • seedLevel v n)=
      rawSeedLeading v γ N := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n hnT hnN
    have hlo : N< n := by simp only [Finset.mem_range] at hnN;omega
    have hz (k : Kind) : ¬n+k.deleted≤ N := by omega
    simp only [rawPathCutMultiplier,ite_eq_right (hz _),Finset.sum_const_zero,zero_smul]
  rw [hN]
  rfl

theorem seedDifference_proper (γ : ℝ) (N T : ℕ) :
    ∀t∈(seedDifference γ N T).support,Cactus.Proper t := by
  apply stemCombination_support_proper
  intro t ht
  have ht' : t=.node 0 [] := by simpa [seedBase] using ht
  subst t
  exact Cactus.Proper.leaf 0

theorem seedDifference_cost (γ : ℝ) (N T : ℕ) :
    ∀t∈(seedDifference γ N T).support,t.cost≤ T+1 := by
  intro t ht
  obtain ⟨n,hn,u,hu,rfl⟩:=stemCombination_support seedBase _ _ t ht
  have hu' : u=.node 0 [] := by simpa [seedBase] using hu
  subst u
  rw [addRootStem_cost]
  have hnT:=Finset.mem_range.mp hn
  simp only [DerivationTree.cost_node,List.map_nil,List.sum_nil,Nat.add_zero]
  omega

theorem seedDifference_weighted_mass {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤3/4)
    {N T : ℕ} (hNT : N≤ T) :
    (∑t∈(seedDifference γ N T).support,|seedDifference γ N T t| * (7/8 : ℝ)^t.cost)≤
      2048*(7/8 : ℝ)^N := by
  have hb:=weightedMass_stemCombination_le_l1 (by norm_num : (0 : ℝ)≤7/8)
    (by norm_num : (7/8 : ℝ)≤1) seedBase (Finset.range (T+1)) (rawTailCoefficient γ N T)
  have hsum:=rawTailCoefficient_weighted_sum_le hγ hγ1
    (by norm_num : (0 : ℝ)≤7/8) (by norm_num : (7/8 : ℝ)<1) hNT
    (Finset.range (T+1)) Finset.Subset.rfl
  have hpad : (7/8 : ℝ)^(N-2)≤4*(7/8 : ℝ)^N := by
    by_cases hN : 2≤ N
    · have he : (7/8 : ℝ)^N=(7/8 : ℝ)^(N-2)*(7/8 : ℝ)^2 := by
        rw [←pow_add,Nat.sub_add_cancel hN]
      rw [he]
      nlinarith only [pow_nonneg (by norm_num : (0 : ℝ)≤7/8) (N-2)]
    · have hh : N=0 ∨ N=1 := by omega
      rcases hh with rfl|rfl <;> norm_num
  have hL : finiteCoefficientL1 seedBase=1 := by
    simp only [seedBase,finiteCoefficientL1_single,abs_one]
  rw [hL,one_mul] at hb
  calc
    _≤∑n∈Finset.range (T+1),|rawTailCoefficient γ N T n| * (7/8 : ℝ)^n := hb
    _≤512*(7/8 : ℝ)^(N-2) := hsum.trans_eq (by ring)
    _≤_ := by nlinarith only [hpad]

theorem seed_middle_bounds_clean {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) (κ : ℝ) (hκ : 0<κ) :
    SeedMiddleBounds ε m γ κ 32768 (63/64) := by
  filter_upwards [eventually_geometric_metadata ε κ hκ.le,h.calibrated,h.aspect_range,
    eventually_sharpenedTraceOrder ε,HorizontalSourceMoments.eventually_sharpened_source_Markov_ratio ε]
    with d hmeta hcal hwindow ho hratio N hbudget
  let T:=MPInverse.mpLongInverseCap κ d N
  let f:=seedDifference (γ d) N T
  let q:=sharpenedTraceOrder ε d
  have hNT : N≤ T := le_max_left _ _
  have hγ : 0≤γ d := by linarith only [hwindow.1]
  have hsmall : (2*(OriginalEstimatesProof.CorePhysical.fixedWordCoreBase
      ((2*q)*(T+1)) : ℝ))/d≤1/2 := by
    simpa only [Nat.zero_add,T,q,MPInverse.mpLongInverseCap,MPInverse.mpLongInverseCap] using hmeta N 0 hbudget
  have hmom:=geometric_proper_trace_moment (m:=m d) (by omega : 0<2*q) ho.1 f
    (seedDifference_proper _ _ _) (seedDifference_cost _ _ _)
    (by rw [hcal,aspect];ring) hγ hwindow.2 hsmall
  have hmom' : (∫v : Fin (m d) → Fin d → ℝ,(evaluate v f^(2*q)).trace ∂gaussianSample d (m d))≤
      (d : ℝ)*(8192*(7/8 : ℝ)^N)^(2*q) := by
    apply ((le_abs_self _).trans hmom).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by positivity)
    have hh:=seedDifference_weighted_mass hγ hwindow.2 hNT
    nlinarith only [hh]
  have hp:=trace_moment_failure_le ho.2.1 f (by positivity : (0 : ℝ)≤8192*(7/8 : ℝ)^N) hmom'
  have hrad : 4*(8192*(7/8 : ℝ)^N)≤32768*(rawGraphNoise d q N 0 1+tailEnvelope (63/64) N) := by
    have hgeom : (7/8 : ℝ)^N≤ tailEnvelope (63/64) N := by
      calc
        _≤(63/64 : ℝ)^N := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤7/8) (by norm_num) N
        _≤(N+1 : ℝ)*(63/64 : ℝ)^N :=
          le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))
        _=_ := rfl
    have hn : 0≤ rawGraphNoise d q N 0 1 := by
      unfold rawGraphNoise coefficientMomentFactor rawCoefficientBudget
      positivity
    nlinarith only [hgeom,hn]
  have hs : {v : Fin (m d) → Fin d → ℝ | ¬QFBound
      (rawSeedLeading v (γ d) N-rawSeedLeading v (γ d) T)
      (32768*(rawGraphNoise d q N 0 1+tailEnvelope (63/64) N))}⊆
      {v | ¬QFBound (evaluate v f) (4*(8192*(7/8 : ℝ)^N))} := by
    intro v hv hg
    apply hv
    rw [←seedDifference_evaluate v (γ d) hNT]
    exact hg.mono hrad
  apply (measure_mono hs).trans (hp.trans _)
  apply ENNReal.ofReal_le_ofReal
  have hratio':=(hratio.trans (show 1/(8*(d : ℝ)^2)≤(d : ℝ)^(-2 : ℝ) from ?_))
  · exact hratio'
  · rw [show (-2 : ℝ)=-(2 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_two]
    have hd : (0 : ℝ)< d := by exact_mod_cast ho.1
    apply (div_le_iff₀ (by positivity : (0 : ℝ)<8*(d : ℝ)^2)).mpr
    field_simp [hd.ne']
    norm_num

end EllipsoidFitting.Graph.CleanSeedMiddle

open Matrix MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CleanMiddleComparison
open Quantitative ProperRecursion OriginalEstimatesProof MiddleTailSourceVariance CleanSeedMiddle

end EllipsoidFitting.Graph.CleanMiddleComparison
