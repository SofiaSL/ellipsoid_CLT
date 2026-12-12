import graph.offdiag.schur.whole.inverse_strip_bound
import graph.offdiag.gram.actual.mp_window
import graph.offdiag.gram.independent.marked_detector_ratio

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

/-- Exact finite tagged-core envelope. Its parameter is the actual deficit,
not the degree of the tested inverse polynomial. -/
def gramInverseMarkedDeficitEnvelope (δ : ℕ) : ℕ :=
  (4*31^4)*((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ))*24^(70*δ)

/-- A fixed alphabet, large but independent of inverse degree, dimensions,
and deficit. The polynomial deficit cost remains δ^(112δ). -/
def gramInverseMarkedAlphabet : ℕ :=
  (4*31^4)*3192*4*228^112*24^70

/-- Actual complete orientation streams are summed with their signs FIRST.
The source and extension counts are read from the genuine short core. -/
theorem gramActualIndependentStripDetector_inverse_abs_le {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) {d m : ℕ}
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (N : ℕ) :
    |∑' u,mpSeriesRootFunctional (mpInversePolynomial γ N)
      (gramActualIndependentStripKernel S d m γ u)|  ≤ 
      (4*(31 : ℝ)^4)*24^(70*δ) := by
  rw [gramActualIndependentStripDetector_tsum]
  have hsource := S.core.source_counts
  have hpos := S.length_pos
  have hlength : S.core.1.val  ≤  56*δ := Nat.le_of_lt_succ S.core.1.isLt
  have hext := S.core.extension_counts_le
  have hell : 1  ≤  S.core.cleanSources+S.core.dirtySources := by omega
  have hcomplex : S.core.cleanSources+S.core.dirtySources+
      S.core.cleanExtensions+S.core.dirtyExtensions  ≤  70*δ := by omega
  have hb := gramActualLocalStrip_inverse_abs_le hd hm hcal hγ0 hγ1 N
    S.core.cleanSources S.core.dirtySources
    S.core.cleanExtensions S.core.dirtyExtensions hell
  apply hb.trans
  have h17 : (17 : ℝ)^S.core.cleanExtensions  ≤  24^S.core.cleanExtensions :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (2 : ℝ)^S.core.dirtyExtensions  ≤  24^S.core.dirtyExtensions :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hprod : (24 : ℝ)^(S.core.cleanSources+S.core.dirtySources)*
      17^S.core.cleanExtensions*2^S.core.dirtyExtensions  ≤ 
      24^(S.core.cleanSources+S.core.dirtySources)*
        24^S.core.cleanExtensions*24^S.core.dirtyExtensions := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left h17 (by positivity)) h2
      (by positivity) (by positivity)
  calc
    _ = (4*(31 : ℝ)^4)*
        (24^(S.core.cleanSources+S.core.dirtySources)*
          17^S.core.cleanExtensions*2^S.core.dirtyExtensions) := by ring
    _  ≤  (4*(31 : ℝ)^4)*
        (24^(S.core.cleanSources+S.core.dirtySources)*
          24^S.core.cleanExtensions*24^S.core.dirtyExtensions) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (4*(31 : ℝ)^4)*
        24^(S.core.cleanSources+S.core.dirtySources+
          S.core.cleanExtensions+S.core.dirtyExtensions) := by
      rw [←pow_add,←pow_add]
    _  ≤  _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hcomplex) (by positivity)

/-- Exact per-deficit marked family bound with the proved finite root-fixed
label average. No independent labels or multiplicity estimate is supplied. -/
theorem gramActualIndependentLabeledStripMoment_inverse_abs_le_exact
    (δ d m : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (N : ℕ) :
    |gramActualIndependentLabeledStripMoment δ d m γ (mpInversePolynomial γ N)|  ≤ 
      (d : ℝ)^(2-(δ : ℤ))*(gramInverseMarkedDeficitEnvelope δ : ℝ) := by
  let W : ℝ := (d : ℝ)^(2-(δ : ℤ))
  let B : ℝ := (4*(31 : ℝ)^4)*24^(70*δ)
  have hW : 0  ≤  W := zpow_nonneg (Nat.cast_nonneg d) _
  have hB : 0  ≤  B := by dsimp only [B];positivity
  have hρ : (m : ℝ)/(d : ℝ)^2  ≤  1 := by linarith
  have hp (S : GramActualLabeledShortCoreScheme δ) :
      |(gramMinimalColorWeight S.core.2.val d m*
        ∑' u,mpSeriesRootFunctional (mpInversePolynomial γ N)
          (gramActualIndependentStripKernel S d m γ u))/
            (Nat.card (GramIntrinsicTaggedCorePort S.pattern) : ℝ)|  ≤  W*B := by
    have hbase := gramActualShortCoreScheme_weight_le (by omega : 0 < d) hρ S.core
    have hw : 0  ≤  gramMinimalColorWeight S.core.2.val d m := by
      unfold gramMinimalColorWeight
      positivity
    have hdet := gramActualIndependentStripDetector_inverse_abs_le
      S hd hm hcal hγ0 hγ1 N
    have hN : 1  ≤  Nat.card (GramIntrinsicTaggedCorePort S.pattern) := by
      have hpos : 0 < Nat.card (GramIntrinsicTaggedCorePort S.pattern) :=
        Nat.card_pos_iff.mpr ⟨⟨S.root⟩,inferInstance⟩
      omega
    rw [abs_div,abs_mul,abs_of_nonneg hw,abs_of_nonneg
      (show (0 : ℝ)  ≤  (Nat.card (GramIntrinsicTaggedCorePort S.pattern) : ℝ)
        from Nat.cast_nonneg _)]
    apply (div_le_self (mul_nonneg hw (abs_nonneg _))
      (by exact_mod_cast hN)).trans
    exact mul_le_mul hbase hdet (abs_nonneg _) hW
  have hsum := gramActualLabeledShortCoreScheme_abs_sum_le
    (fun S => (gramMinimalColorWeight S.core.2.val d m*
      ∑' u,mpSeriesRootFunctional (mpInversePolynomial γ N)
        (gramActualIndependentStripKernel S d m γ u))/
          (Nat.card (GramIntrinsicTaggedCorePort S.pattern) : ℝ))
    (mul_nonneg hW hB) hp
  have hc : (Nat.card (GramActualTaggedShortCoreScheme δ) : ℝ)  ≤ 
      (((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ) := by
    exact_mod_cast gramActualTaggedShortCoreScheme_card_le δ
  calc
    _  ≤  (Nat.card (GramActualTaggedShortCoreScheme δ) : ℝ)*(W*B) := hsum
    _  ≤  ((((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ))*(W*B) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hW hB)
    _ = _ := by
      dsimp only [W,B,gramInverseMarkedDeficitEnvelope]
      push_cast
      ring

/-- A fixed-alphabet form suited to the shifted deficit geometric sum.
Only δ itself is used: the first positive-deficit term has no cutoff loss. -/
theorem gramInverseMarkedDeficitEnvelope_le (δ : ℕ) (hδ : 1  ≤  δ) :
    gramInverseMarkedDeficitEnvelope δ  ≤ 
      gramInverseMarkedAlphabet^δ*δ^(112*δ) := by
  have h1 : 56*δ+1  ≤  57*δ := by omega
  have h2 : 4*(56*δ+1)  ≤  228*δ := by omega
  have hpref : (56*δ)*(56*δ+1)  ≤  3192*δ^2 := by nlinarith
  have htwo : δ  ≤  2^δ := δ.lt_two_pow_self.le
  have hsq : δ^2  ≤  4^δ := by
    calc
      δ^2  ≤  (2^δ)^2 := Nat.pow_le_pow_left htwo _
      _ = 4^δ := by
        rw [←pow_mul,Nat.mul_comm δ 2,pow_mul]
        norm_num
  have hC0 : 4*31^4  ≤  (4*31^4)^δ := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 4*31^4) hδ
  have h3192 : 3192  ≤  3192^δ := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3192) hδ
  have hlarge : (4*(56*δ+1))^(112*δ)  ≤  (228*δ)^(112*δ) :=
    Nat.pow_le_pow_left h2 _
  calc
    gramInverseMarkedDeficitEnvelope δ  ≤ 
        (4*31^4)*(3192*δ^2)*(228*δ)^(112*δ)*24^(70*δ) := by
      have hh := Nat.mul_le_mul_right (24^(70*δ))
        (Nat.mul_le_mul_left (4*31^4) (Nat.mul_le_mul hpref hlarge))
      simpa only [gramInverseMarkedDeficitEnvelope,Nat.mul_assoc] using hh
    _  ≤  (4*31^4)^δ*(3192^δ*4^δ)*(228*δ)^(112*δ)*24^(70*δ) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul hC0 (Nat.mul_le_mul h3192 hsq)))
    _ = gramInverseMarkedAlphabet^δ*δ^(112*δ) := by
      unfold gramInverseMarkedAlphabet
      simp only [mul_pow,pow_mul]
      ring

/-- Genuine marked inverse moment in the exact scalar summation format.
All unbounded streams were completely signed-resummed before this bound. -/
theorem gramActualIndependentLabeledStripMoment_inverse_abs_le
    (δ d m : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (N : ℕ) (hδ : 1  ≤  δ) :
    |gramActualIndependentLabeledStripMoment δ d m γ (mpInversePolynomial γ N)|  ≤ 
      (d : ℝ)^(2-(δ : ℤ))*(gramInverseMarkedAlphabet : ℝ)^δ*
        (δ : ℝ)^(112*δ) := by
  have hb := gramActualIndependentLabeledStripMoment_inverse_abs_le_exact
    δ d m hd hm hcal hγ0 hγ1 N
  have hs : (gramInverseMarkedDeficitEnvelope δ : ℝ)  ≤ 
      (gramInverseMarkedAlphabet : ℝ)^δ*(δ : ℝ)^(112*δ) := by
    exact_mod_cast gramInverseMarkedDeficitEnvelope_le δ hδ
  exact hb.trans (by
    calc
      _  ≤  (d : ℝ)^(2-(δ : ℤ))*
          ((gramInverseMarkedAlphabet : ℝ)^δ*(δ : ℝ)^(112*δ)) :=
        mul_le_mul_of_nonneg_left hs (zpow_nonneg (Nat.cast_nonneg d) _)
      _ = _ := by ring)

/-- The literal original per-deficit word family, not only the strip model. -/
theorem gramActualLabeledDefectPolynomialMoment_inverse_abs_le
    (δ d m : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (N : ℕ) (hδ : 1  ≤  δ) :
    |gramActualLabeledDefectPolynomialMoment δ d m (mpInversePolynomial γ N)|  ≤ 
      (d : ℝ)^(2-(δ : ℤ))*(gramInverseMarkedAlphabet : ℝ)^δ*
        (δ : ℝ)^(112*δ) := by
  rw [gramActualLabeledDefectPolynomialMoment_eq_independent
    δ d m (by omega : 1 < d) hcal]
  exact gramActualIndependentLabeledStripMoment_inverse_abs_le
    δ d m hd hm hcal hγ0 hγ1 N hδ

/-- Finite complete-deficit input to the scalar shifted-deficit sum.
D may be the actual full support cutoff 2*degree+3 from the exact family
leaf; there is no restriction δ ≤ a supplied degree budget here. -/
theorem gramActualIndependentPositiveStripMoment_inverse_abs_le
    (D d m : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ)
    (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) (N : ℕ) :
    |gramActualIndependentPositiveStripMoment D d m γ (mpInversePolynomial γ N)|  ≤ 
      ∑ δ ∈ Finset.range D,if δ = 0 then 0 else
        (d : ℝ)^(2-(δ : ℤ))*(gramInverseMarkedAlphabet : ℝ)^δ*
          (δ : ℝ)^(112*δ) := by
  unfold gramActualIndependentPositiveStripMoment
  calc
    _  ≤  ∑ δ ∈ Finset.range D,|if δ = 0 then 0 else
        gramActualIndependentLabeledStripMoment δ d m γ (mpInversePolynomial γ N)| :=
      Finset.abs_sum_le_sum_abs _ _
    _  ≤  _ := by
      apply Finset.sum_le_sum
      intro δ _
      by_cases hz : δ = 0
      · simp only [hz,ite_true,abs_zero,le_refl]
      · rw [ite_eq_right hz,ite_eq_right hz]
        exact gramActualIndependentLabeledStripMoment_inverse_abs_le
          δ d m hd hm hcal hγ0 hγ1 N (by omega)

end EllipsoidFitting.Graph.CompressedLiftGram
