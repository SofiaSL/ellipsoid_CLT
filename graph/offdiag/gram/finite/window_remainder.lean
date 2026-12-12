import graph.finite.mp.logarithmic_ratio
import graph.offdiag.gram.window.moment_reduction
import graph.offdiag.gram.clean.coordinate_labels
import graph.offdiag.gram.exact_finite_trace_split
import graph.offdiag.gram.wick.label_count

/-!
# Window remainder

This module collects the following parts, each in its own section:

- `window_moment`: Exact finite-baseline Wick numerator for actual two-sided confinement
- `color_weight`: Exact finite-color factors for the same positive-defect minimum
- `detector_split`: The actual tuned detector numerator has an exact finite baseline
- `window_remainder`: Actual window failure reduced to its signed finite-defect remainder
-/

/-! ## `window_moment` -/

section

/-! # Exact finite-baseline Wick numerator for actual two-sided confinement

The detector uses the true finite matching scale. The Markov numerator
is the genuine signed square Wick sum of the actual original Gram matrix.
No random moment estimate or spectral confinement is assumed.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse OriginalEstimatesProof

noncomputable def offdiagGramFiniteOrthogonalSquareWickMoment
    (d m : ℕ) (a γ : ℝ) (n : ℕ) : ℝ :=
  ∑ j∈Finset.range (((finiteMPOrthogonal a γ n)^2).natDegree+1),
    ((finiteMPOrthogonal a γ n)^2).coeff j*offdiagGramTraceWickMoment j d m

theorem integral_offdiagGram_finite_orthogonal_square_trace_eq {d m : ℕ}
    (a γ : ℝ) (n : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,((aeval (offdiagGram v) (finiteMPOrthogonal a γ n))^2).trace
      ∂gaussianSample d m)=offdiagGramFiniteOrthogonalSquareWickMoment d m a γ n := by
  simp_rw [←map_pow]
  exact integral_offdiagGram_polynomial_trace_eq _

/-- The original window has a genuine signed finite-baseline moment
reduction. All parameter rescaling precedes the probability estimate. -/
theorem offdiagGram_window_failure_le_finite_orthogonal_Wick_moment {d m : ℕ}
    {a γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hdef : 1-a ≤ 1/2000)
    (hγ : 1/4 ≤ γ) (n : ℕ) :
    gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))} ≤
      ENNReal.ofReal (offdiagGramFiniteOrthogonalSquareWickMoment d m a γ n/
        (finiteMPDetectorThreshold a γ n)^2) := by
  let p := finiteMPOrthogonal a γ n
  let B := finiteMPDetectorThreshold a γ n
  have hB : 0 < B := finiteMPDetectorThreshold_pos ha (by linarith) n
  have hden : 0 < B^2 := sq_pos_of_pos hB
  let M := fun v : Fin m → Fin d → ℝ => aeval (offdiagGram v) p
  have hpoly (i j : Fin m) : IsPolyFn (fun v => M v i j) := offdiagGram_polynomial_isPolyFn p i j
  have hnorm := integrable_polynomial_matrix_norm_pow M hpoly 2
  have htrace := (IsPolyFn.trace_pow hpoly 2).integrable
  have hpoint (v : Fin m → Fin d → ℝ) : ‖M v‖^2 ≤ ((M v)^2).trace := by
    simpa only [show 2*1=2 by decide] using
      norm_even_le_symmetric_trace (offdiagGram_polynomial_isSymm v p) (show 0 < 1 by decide)
  have hsub (v : Fin m → Fin d → ℝ)
      (hv : ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))) : 1 ≤ ‖M v‖^2/B^2 := by
    apply (le_div_iff₀ hden).mpr
    simpa only [one_mul] using pow_le_pow_left₀ hB.le
      (finiteMPOrthogonal_norm_lower_of_window_failure (offdiagGram_isSymm v)
        ha ha1 hdef hγ n hv) 2
  calc
    _ ≤ ENNReal.ofReal (∫ v,‖M v‖^2/B^2 ∂gaussianSample d m) :=
      (hnorm.div_const _).measure_le_integral
        (Filter.Eventually.of_forall (fun v => div_nonneg (sq_nonneg _) hden.le)) hsub
    _ ≤ ENNReal.ofReal ((∫ v,((M v)^2).trace ∂gaussianSample d m)/B^2) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_div]
      exact div_le_div_of_nonneg_right (integral_mono hnorm htrace hpoint) hden.le
    _=_ := by rw [integral_offdiagGram_finite_orthogonal_square_trace_eq]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `color_weight` -/

section

/-! # Exact finite-color factors for the same positive-defect minimum

Clean paired coordinate classes contribute the true finite feature scale.
The remaining proper colors are kept as one density of their actual dirty
conflict graph, with all allowed color coincidences retained.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramDirtyCoordinateDensity {k : ℕ} (p : GramWickPattern k)
    (d : ℕ) : ℝ :=
  (Nat.card (GramDirtyCoordinateClassLabels p d) : ℝ)/
    (d : ℝ)^(gramDirtyCoordinateClasses p).card

theorem gramDirtyCoordinateDensity_nonneg {k : ℕ} (p : GramWickPattern k) (d : ℕ) :
    0 ≤ gramDirtyCoordinateDensity p d := by
  unfold gramDirtyCoordinateDensity
  positivity

theorem gramDirtyCoordinateDensity_le_one {k d : ℕ} (p : GramWickPattern k)
    (hd : 0 < d) : gramDirtyCoordinateDensity p d ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_one (pow_pos hdR _)).mpr
  exact_mod_cast gramDirtyCoordinateClassLabels_card_le (d := d) p

/-- This identity keeps the clean finite-label factor and the true dirty
color density separate. No absolute value is applied to a polynomial sum. -/
theorem gramMinimalColorWeight_eq_clean_scale_dirty_density {k d m : ℕ}
    (C : GramMinimalConfiguration k) (hd : 0 < d) :
    gramMinimalColorWeight C d m=
      (((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient C.1.sample)*
        (d : ℝ)^(2-gramDimensionDeficit C.1))*
        (gramFiniteFeatureScale d)^(gramCleanAnchorEdges C.1).card*
          gramDirtyCoordinateDensity C.1 d := by
  let p := C.1
  have hdne : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hD := gramCoordinateClasses_clean_dirty_card p
  have hpair : (d : ℝ)*((d : ℝ)-1)=(d : ℝ)^2*gramFiniteFeatureScale d := by
    unfold gramFiniteFeatureScale
    field_simp [hdne]
  have hcolors : (Nat.card (GramCoordinateClassLabels p d) : ℝ)=
      ((d : ℝ)*((d : ℝ)-1))^(gramCleanAnchorEdges p).card*
        (Nat.card (GramDirtyCoordinateClassLabels p d) : ℝ) := by
    rw [gramCoordinateClassLabels_card_clean_dirty p C.2.val,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_descFactorial_two]
  change (m : ℝ)^Nat.card (Quotient p.sample)*
      (Nat.card (GramCoordinateClassLabels p d) : ℝ)*(d : ℝ)⁻¹^(2*k)=_
  rw [hcolors]
  calc
    _=((m : ℝ)^Nat.card (Quotient p.sample)*
        (d : ℝ)^Nat.card (Quotient p.coordinate)*(d : ℝ)⁻¹^(2*k))*
          (gramFiniteFeatureScale d)^(gramCleanAnchorEdges p).card*
            gramDirtyCoordinateDensity p d := by
      unfold gramDirtyCoordinateDensity
      rw [←hD,pow_add,hpair,mul_pow,pow_mul]
      field_simp [hdne]
      ring
    _=_ := by rw [gram_normalized_class_powers_identity p hd]

/-- The actual two kinds of non-tree anchors partition the discovery
complement, with the root sample counted once. -/
theorem gramCleanDirtyAnchor_balance {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) :
    Nat.card (Quotient p.sample)+(gramCleanAnchorEdges p).card+
      (gramDirtyAnchorEdges p).card=k+1 := by
  have hsub : gramCleanAnchorEdges p⊆Finset.univ\gramDiscoveryTreeEdges p := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e,((mem_gramCleanAnchorEdges p e).mp he).1⟩
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  change (gramDirtyAnchorEdges p).card+(gramCleanAnchorEdges p).card=_ at h1
  have h2 := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (gramDiscoveryTreeEdges p))
  simp only [Finset.card_univ,Fintype.card_fin] at h2
  have h3 := gramDiscoveryTree_card p hk
  omega

/-- The entire dimension deficit lies in the true dirty coordinate graph.
The clean pairs have no hidden dimension cost. -/
theorem gramDirtyCoordinateClasses_deficit_balance {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDirtyCoordinateClasses p).card+(gramDimensionDeficit p).toNat=
      2*(gramDirtyAnchorEdges p).card := by
  have h1 := gramCleanDirtyAnchor_balance p hk
  have h2 := gramCoordinateClasses_clean_dirty_card p
  have h3 := gram_dimension_deficit_nonneg p W hk
  unfold gramDimensionDeficit at *
  omega

/-- The variable clean length is absorbed into the exact finite MP scale.
Only a factor indexed by the actual dirty anchors remains outside it. -/
theorem gramMinimalColorWeight_eq_finite_scale_defect_density {k d m : ℕ}
    (C : GramMinimalConfiguration k) (hk : 0 < k) (hd : 1 < d) :
    let a := gramFiniteFeatureScale d
    let ρ := (m : ℝ)/(d : ℝ)^2
    gramMinimalColorWeight C d m=
      ((m : ℝ)*a^k*(ρ/a)^(Nat.card (Quotient C.1.sample)-1))*
        (d : ℝ)^(-gramDimensionDeficit C.1)*
          (a⁻¹)^(gramDirtyAnchorEdges C.1).card*gramDirtyCoordinateDensity C.1 d := by
  dsimp only
  let a := gramFiniteFeatureScale d
  let ρ := (m : ℝ)/(d : ℝ)^2
  let s := Nat.card (Quotient C.1.sample)-1
  let b := (gramCleanAnchorEdges C.1).card
  let r := (gramDirtyAnchorEdges C.1).card
  have hdne : (d : ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
  have ha : a≠0 := by
    dsimp only [a]
    rw [gramFiniteFeatureScale_eq_pair_scale hd]
    have hh : (1 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hbal := gramCleanDirtyAnchor_balance C.1 hk
  have hdisc := gramDiscoveryTree_card C.1 hk
  have hpos : 0 < Nat.card (Quotient C.1.sample) := by omega
  have hs : Nat.card (Quotient C.1.sample)=s+1 := by dsimp only [s];omega
  have hbs : b+r+s=k := by dsimp only [b,r,s];omega
  have hpow : a^k=a^b*a^r*a^s := by rw [←pow_add,←pow_add,hbs]
  have hrho : ρ*(d : ℝ)^2=(m : ℝ) := by
    dsimp only [ρ]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hdne)
  rw [gramMinimalColorWeight_eq_clean_scale_dirty_density C (by omega : 0 < d),hs,pow_succ,
    sub_eq_add_neg,zpow_add₀ hdne]
  norm_num only [zpow_ofNat] 
  change (ρ^s*ρ*((d : ℝ)^2*(d : ℝ)^(-gramDimensionDeficit C.1))*a^b)*
    gramDirtyCoordinateDensity C.1 d=
      (((m : ℝ)*a^k*(ρ/a)^s)*(d : ℝ)^(-gramDimensionDeficit C.1)*
        (a⁻¹)^r)*gramDirtyCoordinateDensity C.1 d
  rw [hpow,div_pow,inv_pow]
  calc
    _=(((ρ*(d : ℝ)^2)*a^b*ρ^s)*(d : ℝ)^(-gramDimensionDeficit C.1))*
      gramDirtyCoordinateDensity C.1 d := by ring
    _=_ := by
      rw [hrho,div_eq_mul_inv]
      have hcs : a^s*(a^s)⁻¹=1 := mul_inv_cancel₀ (pow_ne_zero s ha)
      have hcr : a^r*(a^r)⁻¹=1 := mul_inv_cancel₀ (pow_ne_zero r ha)
      calc
        _=((((m : ℝ)*a^b*ρ^s)*(d : ℝ)^(-gramDimensionDeficit C.1))*
          gramDirtyCoordinateDensity C.1 d)*(a^s*(a^s)⁻¹)*(a^r*(a^r)⁻¹) := by
            rw [hcs,hcr,mul_one,mul_one]
        _=_ := by ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `detector_split` -/

section

/-! # The actual tuned detector numerator has an exact finite baseline

Only the genuine signed positive-defect remainder remains after the
finite-label MP cancellation. All degree coefficients retain their signs.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

theorem gramFiniteFeatureScale_pos {d : ℕ} (hd : 1 < d) :
    0 < gramFiniteFeatureScale d := by
  have hdR : (1 : ℝ) < d := by exact_mod_cast hd
  have hd1 : 0 < (d : ℝ)-1 := sub_pos.mpr hdR
  rw [gramFiniteFeatureScale_eq_pair_scale hd]
  positivity

/-- The detector is evaluated at its actual finite feature scale and
aspect. No perturbation of the polynomial coefficients is taken. -/
theorem gramFiniteLeadingDetectorMoment_eq {d m : ℕ} (hd : 1 < d) (n : ℕ) :
    let a := gramFiniteFeatureScale d
    let γ := 2*((m : ℝ)/(d : ℝ)^2)
    gramFiniteLeadingPolynomialMoment d m ((finiteMPOrthogonal a γ n)^2)=
      (m : ℝ)*(a*γ)^n*∑ j∈Finset.range (n+1),(γ/a)^j := by
  dsimp only
  rw [gramFiniteLeadingPolynomialMoment_eq_functional hd,Polynomial.pow_comp]
  change (m : ℝ)*mpMomentFunctional
    ((2*((m : ℝ)/(d : ℝ)^2))/gramFiniteFeatureScale d)
      (((finiteMPOrthogonal (gramFiniteFeatureScale d)
        (2*((m : ℝ)/(d : ℝ)^2)) n).comp
          (C (gramFiniteFeatureScale d)*X))^2)=_
  rw [finiteMPOrthogonal_square_functional (ne_of_gt (gramFiniteFeatureScale_pos hd))]
  ring

/-- This is the true finite Wick numerator of the tuned square. The only
unestimated term is an explicit signed sum of actual positive-defect
minimum-plus-label configurations. -/
theorem offdiagGramFiniteDetectorMoment_eq_leading_add_defect {d m : ℕ}
    (hd : 1 < d) (n : ℕ) :
    let a := gramFiniteFeatureScale d
    let γ := 2*((m : ℝ)/(d : ℝ)^2)
    let p := finiteMPOrthogonal a γ n
    (∑ j∈Finset.range ((p^2).natDegree+1),(p^2).coeff j*offdiagGramTraceWickMoment j d m)=
      (m : ℝ)*(a*γ)^n*(∑ j∈Finset.range (n+1),(γ/a)^j)+
        gramFinitePositiveDefectPolynomialMoment d m (p^2) := by
  dsimp only
  rw [offdiagGramPolynomialWickMoment_eq_finite_leading_add_defect,
    gramFiniteLeadingDetectorMoment_eq hd]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `window_remainder` -/

section

/-! # Actual window failure reduced to its signed finite-defect remainder

The exact finite feature variance cancels before any estimate is made.
The remaining real term is the genuine signed minimum-plus-label Wick
remainder of the same tuned square polynomial.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse OriginalEstimatesProof

/-- The leading square has a uniformly bounded geometric mass at the
actual finite feature aspect. -/
theorem gramFiniteLeadingDetectorMoment_le {d m : ℕ} (hd : 2000 ≤ d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (n : ℕ) :
    gramFiniteLeadingPolynomialMoment d m
      ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ n)^2) ≤
        5*(m : ℝ)*(gramFiniteFeatureScale d*γ)^n := by
  have hp := finite_mp_scale_parameters hd hγ0 hγ1
  change 0 < gramFiniteFeatureScale d ∧ _ at hp
  rw [gramFiniteLeadingPolynomialMoment_eq_functional (by omega : 1 < d),pow_comp]
  unfold gramFiniteFeatureAspect
  rw [hcal]
  change (m : ℝ)*mpMomentFunctional (γ/gramFiniteFeatureScale d)
    (((finiteMPOrthogonal (gramFiniteFeatureScale d) γ n).comp
      (C (gramFiniteFeatureScale d)*X))^2) ≤ _
  have hh := mul_le_mul_of_nonneg_left
      (finiteMPOrthogonal_square_functional_le hp.1 (by linarith) hp.2.2.2.2 n)
      (Nat.cast_nonneg m)
  nlinarith only [hh]

/-- A direct quantitative reduction for the original two-sided window.
The only unbounded term is an explicit signed sum of actual positive
minimum-defect configurations; no moment estimate is a premise. -/
theorem offdiagGram_window_failure_le_actual_signed_remainder {d m : ℕ}
    (hd : 2000 ≤ d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (n : ℕ) :
    let a := gramFiniteFeatureScale d
    let p := finiteMPOrthogonal a γ n
    gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))} ≤
      ENNReal.ofReal ((5*(m : ℝ)+
        gramFinitePositiveDefectPolynomialMoment d m (p^2)/(a*γ)^n)/
          (1001/1000 : ℝ)^(2*n)) := by
  dsimp only
  let a := gramFiniteFeatureScale d
  let p := finiteMPOrthogonal a γ n
  let R := gramFinitePositiveDefectPolynomialMoment d m (p^2)
  have hp := finite_mp_scale_parameters hd hγ0 hγ1
  change 0 < a ∧ a ≤ 1 ∧ 1-a ≤ 1/2000 ∧ 1/4 ≤ γ/a ∧ γ/a ≤ 4/5 at hp
  have hnorm : 0 < (a*γ)^n := pow_pos (mul_pos hp.1 (by linarith)) n
  have hden : 0 < (1001/1000 : ℝ)^(2*n) := pow_pos (by norm_num) _
  have hsplit : offdiagGramFiniteOrthogonalSquareWickMoment d m a γ n=
      gramFiniteLeadingPolynomialMoment d m (p^2)+R := by
    exact offdiagGramPolynomialWickMoment_eq_finite_leading_add_defect d m (p^2)
  have hlead : gramFiniteLeadingPolynomialMoment d m (p^2) ≤ 5*(m : ℝ)*(a*γ)^n :=
    gramFiniteLeadingDetectorMoment_le hd hcal hγ0 hγ1 n
  apply (offdiagGram_window_failure_le_finite_orthogonal_Wick_moment
    hp.1 hp.2.1 hp.2.2.1 hγ0 n).trans
  apply ENNReal.ofReal_le_ofReal
  rw [hsplit,finiteMPDetectorThreshold_sq hp.1 (by linarith)]
  change (gramFiniteLeadingPolynomialMoment d m (p^2)+R)/((a*γ)^n*
    (1001/1000 : ℝ)^(2*n)) ≤ (5*(m : ℝ)+R/(a*γ)^n)/_
  calc
    _ ≤ (5*(m : ℝ)*(a*γ)^n+R)/((a*γ)^n*(1001/1000 : ℝ)^(2*n)) :=
      div_le_div_of_nonneg_right (add_le_add hlead (le_refl R)) (mul_nonneg hnorm.le hden.le)
    _ = _ := by field_simp [ne_of_gt hnorm,ne_of_gt hden]

end EllipsoidFitting.Graph.CompressedLiftGram

end
