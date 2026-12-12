import graph.offdiag.gram.actual.local_strip_detector
import graph.offdiag.gram.marked.tagged_trace_kernel

/-! # Fixed-deficit scalar envelope over the actual tagged short family

Each original finite-label core weight multiplies a COMPLETE local
resolvent functional. Absolute values are taken only after its signed
detector has been evaluated. This finite scalar aggregate is defined
explicitly; no identity with a full marked graph family is assumed.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

noncomputable def gramTaggedShortCoreStripDetector (n δ d m : ℕ) (γ : ℝ)
    (c b s t : GramActualTaggedShortCoreScheme δ → ℕ) : ℝ :=
  ∑ S : GramActualTaggedShortCoreScheme δ,gramMinimalColorWeight S.1.2.val d m*
    mpSeriesRootFunctional ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)
      (gramActualLocalStripWeightSeries d m γ (c S) (b S) (s S) (t S))

/-- The original tagged short-core finite family supplies its true mass
budget. Only the fixed local complexity is required in this scalar sum. -/
theorem gramTaggedShortCoreStripDetector_abs_le (n δ d m : ℕ)
    (hd : 2000 ≤ d) (hm : 0 < m) (hδ : 1 ≤ δ) (hδn : δ ≤ 4*n+4)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (c b s t : GramActualTaggedShortCoreScheme δ → ℕ)
    (hR : ∀S,c S+b S+s S+t S ≤ 70*δ) :
    |gramTaggedShortCoreStripDetector n δ d m γ c b s t| ≤
      2048*((n+1 : ℕ) : ℝ)^5*(gramFiniteFeatureScale d*γ)^(n+1)*
        ((d : ℝ)^(2-(δ : ℤ))*(2048*((n+1 : ℕ) : ℝ))^(184*δ)) := by
  let K : ℝ:=8*((n+1 : ℕ) : ℝ)*((4*n+4 : ℕ) : ℝ)^4*(gramFiniteFeatureScale d*γ)^(n+1)
  let A : ℝ:=64*((2*n+3 : ℕ) : ℝ)
  let R : GramActualTaggedShortCoreScheme δ → ℕ:=fun S=>c S+b S+s S+t S
  have ha : 0 < gramFiniteFeatureScale d := (finite_mp_scale_parameters hd hγ0 hγ1).1
  have hγ : 0 < γ := by linarith
  have hK : 0 ≤ K := by dsimp only [K];positivity
  have hρ : (m : ℝ)/(d : ℝ)^2 ≤ 1 := by linarith
  have hw (S : GramActualTaggedShortCoreScheme δ) : 0 ≤ gramMinimalColorWeight S.1.2.val d m := by
    unfold gramMinimalColorWeight
    positivity
  have hp (S : GramActualTaggedShortCoreScheme δ) :
      |gramMinimalColorWeight S.1.2.val d m*
        mpSeriesRootFunctional ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)
          (gramActualLocalStripWeightSeries d m γ (c S) (b S) (s S) (t S))| ≤
        K*(gramMinimalColorWeight S.1.2.val d m*A^(R S)) := by
    have h:=gramActualLocalStrip_detector_abs_le hd hm hcal hγ0 hγ1 n (c S) (b S) (s S) (t S)
    rw [abs_mul,abs_of_nonneg (hw S)]
    exact (mul_le_mul_of_nonneg_left h (hw S)).trans_eq (by dsimp only [K,A,R];ring)
  have hmass:=gramActualTaggedShortCore_complexity_mass_le n δ d m hδ hδn (by omega) hρ R hR
  calc
    _ ≤ ∑ S : GramActualTaggedShortCoreScheme δ,
        |gramMinimalColorWeight S.1.2.val d m*
          mpSeriesRootFunctional ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)
            (gramActualLocalStripWeightSeries d m γ (c S) (b S) (s S) (t S))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S : GramActualTaggedShortCoreScheme δ,K*(gramMinimalColorWeight S.1.2.val d m*A^(R S)) :=
      Finset.sum_le_sum (fun S _=>hp S)
    _=K*(∑ S : GramActualTaggedShortCoreScheme δ,gramMinimalColorWeight S.1.2.val d m*A^(R S)) := by
      rw [Finset.mul_sum]
    _ ≤ K*((d : ℝ)^(2-(δ : ℤ))*(2048*((n+1 : ℕ) : ℝ))^(184*δ)) :=
      mul_le_mul_of_nonneg_left hmass hK
    _=_ := by dsimp only [K];push_cast;ring

/-- Actual base length at most 56δ and at most 14δ enabled strip
factors imply the required scalar complexity, without another selector. -/
theorem gramTaggedShortCoreStripDetector_abs_le_of_base_counts (n δ d m : ℕ)
    (hd : 2000 ≤ d) (hm : 0 < m) (hδ : 1 ≤ δ) (hδn : δ ≤ 4*n+4)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (c b s t : GramActualTaggedShortCoreScheme δ → ℕ)
    (hbase : ∀S,c S+b S=S.1.1.val) (hstrips : ∀S,s S+t S ≤ 14*δ) :
    |gramTaggedShortCoreStripDetector n δ d m γ c b s t| ≤
      2048*((n+1 : ℕ) : ℝ)^5*(gramFiniteFeatureScale d*γ)^(n+1)*
        ((d : ℝ)^(2-(δ : ℤ))*(2048*((n+1 : ℕ) : ℝ))^(184*δ)) := by
  apply gramTaggedShortCoreStripDetector_abs_le n δ d m hd hm hδ hδn hcal hγ0 hγ1 c b s t
  intro S
  have hq:=S.1.1.isLt
  have hc:=hbase S
  have hs:=hstrips S
  omega

end EllipsoidFitting.Graph.CompressedLiftGram
