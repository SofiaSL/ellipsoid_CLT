import graph.geometric_proper_trace
import graph.sharp.variance_one_deficit_tail
import graph.terminal.metadata_smallness
import graph.horizontal.source
import graph.product_gaussian_polynomial_ibp

open MeasureTheory Matrix Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MiddleMomentTools
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical

theorem trace_moment_failure_le {d m q : ℕ} (hq : 0< q)
    (f : DerivationTree →₀ ℝ) {B : ℝ} (hB : 0≤ B)
    (hmom : (∫v : Fin m → Fin d → ℝ,(evaluate v f^(2*q)).trace ∂gaussianSample d m)≤
      (d : ℝ)*B^(2*q)) :
    gaussianSample d m {v | ¬QFBound (evaluate v f) (4*B)}≤
      ENNReal.ofReal ((d : ℝ)/4^(2*q)) := by
  apply HorizontalSourceMoments.qfBound_failure_le_quarter_moment_radius
    (fun v=>evaluate v f) (evaluate_isPolyFn f) (evaluate_isSymm f) (by omega) hB
  exact (integral_mono_of_nonneg (Eventually.of_forall (fun _=>by positivity))
    (evaluate_trace_pow_integrable f (2*q)) (Eventually.of_forall (fun v=>
      norm_even_le_symmetric_trace (evaluate_isSymm f v) hq))).trans hmom

theorem geometric_proper_trace_moment {d m k D : ℕ} (hk : 0< k) (hd : 0< d)
    (f : DerivationTree →₀ ℝ) (hproper : ∀t∈f.support,Cactus.Proper t)
    (hcost : ∀t∈f.support,t.cost≤ D)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0≤γ) (hγ1 : γ≤3/4)
    (hsmall : (2*(fixedWordCoreBase (k*D) : ℝ))/d≤1/2) :
    |∫v : Fin m → Fin d → ℝ,(evaluate v f^k).trace ∂gaussianSample d m|≤
      (d : ℝ)*(4*(∑t∈f.support,|f t| * (7/8 : ℝ)^t.cost))^k := by
  apply WeightedProperMoment.weighted_combination_trace_moment f hk
  intro ts ht
  exact integral_fixed_proper_word_trace_le_geometric ts hk hd
    (fun i=>hproper _ (ht i))
    ((Finset.sum_le_sum (fun i _=>hcost _ (ht i))).trans_eq (by simp))
    hcal hγ hγ1 hsmall

theorem eventually_terminal_metadata_multiple (ε : ℝ) {C : ℝ} (hC : 1≤ C) :
    ∀ᶠ d : ℕ in atTop,∀V W : ℕ,(V : ℝ)≤ Real.log (d : ℝ) →
      (W : ℝ)≤ C*V → (4*(terminalMetadataBase (2*sharpenedTraceOrder ε d) W : ℝ))^100≤ d := by
  let B : ℝ:=(680*(5^241*3^96) : ℝ)*C^1000
  have hc:=K2ScalarEnvelope.eventually_polynomial_metadata_certificate ε
    (B:=B) (by dsimp [B];positivity) 1000
  filter_upwards [hc] with d hd V W hV hW
  apply le_trans ?_ (hd V hV)
  have hpool : ((2*sharpenedTraceOrder ε d+1 : ℕ) : ℝ)*(W+1 : ℝ)≤
      C*(((2*sharpenedTraceOrder ε d+1 : ℕ) : ℝ)*(V+1 : ℝ)) := by
    have h:=mul_le_mul_of_nonneg_left (show (W+1 : ℝ)≤ C*(V+1 : ℝ) by
      nlinarith only [hW,hC])
      (Nat.cast_nonneg (2*sharpenedTraceOrder ε d+1) : (0 : ℝ)≤_)
    nlinarith only [h]
  apply pow_le_pow_left₀ (by positivity)
  simp only [terminalMetadataBase,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]
  push_cast at hpool
  calc
    _≤4*((680*(5^241*3^96) : ℝ)*
        (C*((2*(sharpenedTraceOrder ε d : ℝ)+1)*(V+1 : ℝ)))^1000) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hpool 1000) (by positivity)) (by norm_num)
    _=_ := by
      rw [mul_pow C _ 1000]
      dsimp only [B]
      simp only [mul_assoc]

theorem eventually_geometric_metadata (ε κ : ℝ) (hκ : 0≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)≤ Real.log (d : ℝ) →
      (2*(fixedWordCoreBase ((2*sharpenedTraceOrder ε d)*
        (Dv+MPInverse.mpLongInverseCap κ d N+1)) : ℝ))/d≤1/2 := by
  let C : ℝ:=2*(500*(2*(κ+4)+1))^300
  have hs:=(((Real.isLittleO_pow_log_id_atTop (n:=1200)).const_mul_left
    (4*C)).comp_tendsto tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop,1≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hq:=(sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one
  filter_upwards [hs,hl,hq,eventually_ge_atTop (1 : ℕ)] with d hs hl hq hd N Dv hbudget
  have hdpos : (0 : ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have hlog0 : 0≤ Real.log (d : ℝ) := by linarith only [hl]
  have hdim : 4*C*Real.log (d : ℝ)^1200≤(d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,
        abs_of_nonneg hdpos.le] using hs)
  have hqb : (sharpenedTraceOrder ε d : ℝ)≤ Real.log (d : ℝ)^3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hlog0 3),one_mul] using hq
  have hcap:=MPInverse.mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hDv : (Dv : ℝ)≤ Real.log (d : ℝ) := by
    push_cast at hbudget
    nlinarith only [hbudget,Nat.cast_nonneg (α:=ℝ) N]
  have hcap1 : ((Dv+MPInverse.mpLongInverseCap κ d N+1 : ℕ) : ℝ)≤
      (κ+4)*Real.log (d : ℝ) := by
    push_cast
    nlinarith only [hDv,hcap,hl]
  have hmul:=mul_le_mul hqb hcap1 (Nat.cast_nonneg _) (pow_nonneg hlog0 3)
  have hR : (((2*sharpenedTraceOrder ε d)*(Dv+MPInverse.mpLongInverseCap κ d N+1)+1 : ℕ) : ℝ)≤
      (2*(κ+4)+1)*Real.log (d : ℝ)^4 := by
    have hfour:=one_le_pow₀ hl (n:=4)
    push_cast at hmul ⊢
    nlinarith only [hmul,hfour]
  push_cast at hR
  have hbase : (fixedWordCoreBase ((2*sharpenedTraceOrder ε d)*
      (Dv+MPInverse.mpLongInverseCap κ d N+1)) : ℝ)≤ C*Real.log (d : ℝ)^1200 := by
    unfold fixedWordCoreBase
    push_cast
    calc
      _≤2*(500*((2*(κ+4)+1)*Real.log (d : ℝ)^4))^300 := by gcongr
      _=_ := by
        rw [show 500*((2*(κ+4)+1)*Real.log (d : ℝ)^4)=
          (500*(2*(κ+4)+1))*Real.log (d : ℝ)^4 by ring,mul_pow,←pow_mul]
        simp only [C,show 4*300=1200 by decide,mul_assoc]
  apply (div_le_iff₀ hdpos).mpr
  calc
    _≤2*(C*Real.log (d : ℝ)^1200) := mul_le_mul_of_nonneg_left hbase (by norm_num)
    _=(1/2 : ℝ)*(4*C*Real.log (d : ℝ)^1200) := by
      simp only [←mul_assoc,show (1/2 : ℝ)*4=2 by norm_num]
    _≤_ := mul_le_mul_of_nonneg_left hdim (by norm_num)

end EllipsoidFitting.Graph.MiddleMomentTools
