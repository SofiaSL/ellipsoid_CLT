import proof.polynomial.vertical.derivative
import proof.vertical.long_single_defect_response
import graph.polynomial.vertical.recurrent_normal

/-!
# Double

This module collects the following parts, each in its own section:

- `energy`: The centered double-coordinate collision on a retained source
- `source`: The signed source and stem in the double-hit response
- `probability`: Probability of a centered double-coordinate collision across all depths
-/

/-! ## `energy` -/

section

/-! # The centered double-coordinate collision on a retained source -/

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.DoubleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  UsedBoundaryMoments RemainingScaffold.VerticalLong.DoubleHit
variable {d m : ℕ}

/-- The fourth and second Hermite branches both gain four inverse powers
of the dimension in squared energy before the fresh sample label is counted. -/
theorem centered_field_energy (hd : 0< d) (D : ℕ) (hD : 1≤ D) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀ a b, K a b ∈ chaosSubmodule d D) :
    fieldEnergy (fun ij : Fin d × Fin d => centeredFieldPolynomial K ij.1 ij.2) ≤
      ((m:ℝ)*doubleHitMomentNumerator D/(d:ℝ)^4) *
        fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
  let E := expectation d m (∑ r : Fin m, ∑ a : Fin d, ∑ b : Fin d,
    ∑ u : Fin d, ∑ v : Fin d, nativeDoubleCoefficient K r a b u v^2)
  have hh := offdiag_creation_energy D (nativeDoubleCoefficient K) (nativeDoubleCoefficient_mem D hD K hK)
    (contactBranch K) (fun k => by
      simpa only [Nat.cast_one,one_pow,mul_one,pow_one] using contactBranch_moment_le D hD K hK 1 k)
    (fun ij => fourthFieldPolynomial K ij.1 ij.2) (fun ij => secondFieldPolynomial K ij.1 ij.2)
    (fun ij => fourthFieldPolynomial_eq_masked K ij.1 ij.2) (fun ij => secondFieldPolynomial_eq_branches K ij.1 ij.2)
  change fieldEnergy (fun ij : Fin d × Fin d => centeredFieldPolynomial K ij.1 ij.2) ≤
    ((2:ℝ)^40*(D+4:ℝ)^4/(d:ℝ)^4)*E at hh
  have hcoeff := double_coefficient_energy hd D hD (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (fun ij => hK ij.1 ij.2)
  rw [show fieldEnergy (doubleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)) = E
      from congrArg (expectation d m) (nativeDoubleCoefficient_energy K).symm] at hcoeff
  exact hh.trans ((mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ (2:ℝ)^40*(D+4:ℝ)^4/(d:ℝ)^4)).trans_eq
    (by dsimp only [doubleHitMomentNumerator]; ring))

end EllipsoidFitting.Graph.DoubleHitMoments

end

/-! ## `source` -/

section

/-! # The signed source and stem in the double-hit response -/

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport
  HomogeneousSourceSlices VerticalLongNormalOccupied FreshBoundaryCovariance
  UsedBoundaryMoments GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP
  DoubleHitMoments VerticalTailVariance VerticalLongFiniteCoefficients
  VerticalRepeatedRowSplit HorizontalSourceMoments

private theorem weighted_slice_level {d m : ℕ} (v : Fin m → Fin d → ℝ) (H : FramedCombination)
    (w : FramedShape → ℝ) (n : ℕ) (p : Option ℕ) :
    evaluateFramed v (sourceMap (framedSquareSlice (weightedSourceCombination w H) n) p) =
      weightedLevel v p (fun τ => (if τ.squares=n then 1 else 0)*w τ) H := by
  rw [source_slice_level]
  simp only [weightedSourceCombination,map_sum]
  unfold weightedLevel
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,smul_smul]
  apply Finset.sum_congr rfl
  intro τ _
  change (Finsupp.single τ (_ : ℝ)).sum (fun x q => (q*(if x.squares=n then 1 else 0)) • (frameOf p x).toShape.matrix v) = _
  rw [Finsupp.sum_single_index (by simp)]
  congr 1
  ring

/-- Squared Frobenius energy of a polynomial-degree double collision at a
fixed vertical depth. Unit-bounded weights include the finite root coefficient. -/
theorem double_source_energy {d m D S T : ℕ} (hd : 0< d) (hm' : m ≤ d^2) {γ B : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support, Cactus.Proper t)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hm : orderedMass γ f ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B) (p : Option ℕ) (hp : sourceDepthCost p ≤ T+1)
    (w : FramedShape → ℝ) (hw : ∀ τ, |w τ| ≤ 1) :
    let H := weightedSourceCombination w (properHorizontalPolynomial b D f)
    let V := 3*(D*S)+1
    let W := V+T+3
    let response := fun v : Fin m → Fin d → ℝ => centeredSourceLinear v p H
    (∫ v, frobInner (response v) (response v) ∂gaussianSample d m) ≤
      (V+1:ℝ)^2*(2:ℝ)^145*(W:ℝ)^14*(D+1:ℝ)^2*B^2/d := by
  intro H V W response
  let μ := gaussianSample d m
  let U := (2:ℝ)^144*(W:ℝ)^14/(d:ℝ)^2
  let F := 2*(D+1:ℝ)^2*B^2*d
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hg : ∀ τ∈H.support, ProperHorizontalShape τ := fun τ hτ =>
    horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf) τ
      (weightedSourceCombination_support _ _ hτ)
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares ≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ (weightedSourceCombination_support _ _ hτ)
    change τ.squares+(τ.interior+2) ≤ V at h
    omega
  let E (n : ℕ) (v : Fin m → Fin d → ℝ) := centeredSourceLinear v p (framedSquareSlice H n)
  have hi (n : ℕ) : Integrable (fun v => frobInner (E n v) (E n v)) μ := by
    simpa only [pow_one] using frob_pow_integrable _ (centeredSourceLinear_entry_isPolyFn (framedSquareSlice H n) p) 1
  have hbound (n : ℕ) (hn : n ∈ Finset.range (V+1)) :
      (∫ v, frobInner (E n v) (E n v) ∂μ) ≤ U*F := by
    by_cases hz : n=0
    · subst n
      simp only [E,framedSquareSlice_zero_of_horizontal_support H hg,map_zero,frobInner_eq_sum,
        Matrix.zero_apply,zero_mul,Finset.sum_const_zero,integral_zero]
      dsimp only [U,F]; positivity
    let G := framedSquareSlice H n
    let s := 4*(n+sourceDepthCost p)
    let K := framedPolynomial d m (sourceMap G p)
    have hg' := fun τ hτ => hg τ (framedSquareSlice_support_subset H n hτ)
    have hx := centered_field_energy hd s (by dsimp only [s]; omega) K
      (sourceMap_squareSlice_chaos H hg n p)
    have hmom : (∫ v, frobInner (E n v) (E n v) ∂μ) ≤
        ((m:ℝ)*doubleHitMomentNumerator s/(d:ℝ)^4)*
        ∫ v, frobInner (evaluateFramed v (sourceMap G p)) (evaluateFramed v (sourceMap G p)) ∂μ := by
      have toIntegral (P : Fin d × Fin d → SamplePoly d m) :
          fieldEnergy P = ∫ v : Fin m → Fin d → ℝ, ∑ i, ∑ j,
            MvPolynomial.eval (fun rc => v rc.1 rc.2) (P (i,j))^2 ∂gaussianSample d m := by
        change (∫ v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun rc => v rc.1 rc.2)
          (hilbertEnergyPolynomial P) ∂gaussianSample d m) = _
        simp only [hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type]
      rw [toIntegral,toIntegral] at hx
      simpa only [E,μ,K,G,←centeredSourceLinear_eq_eval (framedSquareSlice H n) p
        (sourceMap_degreeFourRows G hg' p) (sourceMap_regularColumns G hg' p),framedPolynomial_eval,
        frobInner_eq_sum,pow_two] using hx
    have hcoef : (m:ℝ)*doubleHitMomentNumerator s/(d:ℝ)^4 ≤ U := by
      have hD : (s+4:ℝ) ≤ 4*(W:ℝ) := by
        exact_mod_cast (show s+4≤4*W by have := Finset.mem_range.mp hn; dsimp only [s,W]; omega)
      have h := doubleHit_source_constant_le (D:=s) (by exact_mod_cast (show 1≤ W by dsimp [W]; omega)) hD
      have hpos : 0 ≤ doubleHitMomentNumerator s := by
        dsimp [doubleHitMomentNumerator,freshRowMomentConstant,columnOccupancyMomentConstant]; positivity
      change 4*(doubleHitMomentNumerator s+1) ≤ _ at h
      have hcoeff : doubleHitMomentNumerator s ≤ (2:ℝ)^144*(W:ℝ)^14 := by linarith only [h,hpos]
      have hmd : (m:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hm'
      dsimp only [U]
      calc
        _ ≤ ((d:ℝ)^2*((2:ℝ)^144*(W:ℝ)^14))/(d:ℝ)^4 := by gcongr
        _ = _ := by field_simp
    have hsrc : (∫ v, frobInner (evaluateFramed v (sourceMap G p)) (evaluateFramed v (sourceMap G p)) ∂μ) ≤ F := by
      dsimp only [G,H]
      simp_rw [weighted_slice_level]
      simpa only [one_pow,mul_one] using weighted_level_energy (D:=D) hd hγ hu hcal f hf hm b hb p
        (fun τ => (if τ.squares=n then 1 else 0)*w τ) (by norm_num : (0:ℝ)≤1)
        (fun j _ a => by split <;> simp [hw])
    exact hmom.trans (mul_le_mul hcoef hsrc (integral_nonneg fun _ => frobInner_self_nonneg _) (by dsimp [U]; positivity))
  have htop := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => frobInner_self_nonneg (response v)))
    ((integrable_finsetSum (Finset.range (V+1)) (fun n _ => hi n)).const_mul ((V+1:ℕ):ℝ))
    (Filter.Eventually.of_forall (fun v => by
      dsimp only [response]
      rw [centeredSourceLinear_sum_slices H V hV v p]
      simpa only [Finset.card_range,E] using frob_sum_le_card (Finset.range (V+1)) (fun n => E n v)))
  apply htop.trans
  simp only [integral_const_mul,integral_finsetSum _ (fun n _ => hi n)]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  dsimp only [U,F]
  field_simp

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end

/-! ## `probability` -/

section

/-! # Probability of a centered double-coordinate collision across all depths -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit
open Quantitative ProperRecursion OriginalEstimatesProof FreshBoundaryCovariance
  VerticalTailVariance HorizontalSourceMoments VerticalRepeatedRowSplit VerticalLongNormalOccupied
  MPInsertion.GaussianIBP VerticalLongFiniteCoefficients CompressedLiftGram

private theorem root_weight_abs (d : ℕ) (p : Option ℕ) (τ : FramedShape) :
    |rootBoundaryWeight d p τ| ≤ 1 := by
  let σ := sourceShape p τ
  change |rootPairCoefficient σ d| ≤ 1
  rw [abs_of_nonneg (rootPairCoefficient_nonneg σ d)]
  by_cases h : σ.interior+3 ≤ d
  · exact rootPairCoefficient_le_one σ h
  · simp [rootPairCoefficient,Nat.sub_eq_zero_of_le (show d ≤ σ.interior+2 by omega)]

private theorem frob_neg_self {d : ℕ} (A : Mat d) : frobInner (-A) (-A) = frobInner A A := by
  simp only [frobInner_eq_sum,Matrix.neg_apply,neg_mul_neg]

/-- Aggregate squared Frobenius energy of all unpropagated double collisions. -/
theorem centered_component_total_energy {d m D S T : ℕ} (hd : 0 < d) (hm' : m ≤ d^2) {γ B : ℝ}
    (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hs : ∀ t ∈ f.support, t.cost ≤ S) (hm : orderedMass γ f ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := V+T+3
    (∫ v, ∑j : Fin (T+1), frobInner (centeredComponent H v T j) (centeredComponent H v T j) ∂gaussianSample d m) ≤
      (T+1:ℝ)*(4*((V+1:ℝ)^2*2^145*(W:ℝ)^14*(D+1:ℝ)^2*B^2/d)) := by
  intro H V W
  let E (j : Fin (T+1)) (v : Fin m → Fin d → ℝ) :=
    frobInner (centeredComponent H v T j) (centeredComponent H v T j)
  let A := fun v => ∑ j, E j v
  let M : ℝ := (V+1:ℝ)^2*2^145*(W:ℝ)^14*(D+1:ℝ)^2*B^2/d
  let μ := gaussianSample d m
  have hE (j : Fin (T+1)) : Integrable (E j) μ := by
    simpa only [E,pow_one] using frob_pow_integrable _ (centeredComponent_isPolyFn H T j) 1
  have hSrc (p : Option ℕ) (hp : sourceDepthCost p ≤ T+1) (w : FramedShape → ℝ) (hw : ∀ τ, |w τ| ≤ 1) :=
    double_source_energy (D:=D) hd hm' (by linarith only [hγ]) (by linarith only [hu]) hcal f hf hs hm b hb p hp w hw
  have hone : weightedSourceCombination (fun _ => 1) H=H := by
    ext τ
    simp only [weightedSourceCombination_apply,one_mul]
  have hUnweighted (p : Option ℕ) (hp : sourceDepthCost p ≤ T+1) :
      (∫ v, frobInner (centeredSourceLinear v p H) (centeredSourceLinear v p H) ∂μ) ≤ M := by
    rw [←hone]
    exact hSrc p hp (fun _ => 1) (by intro τ; norm_num)
  change ∫ v, A v ∂μ ≤ (T+1:ℝ)*(4*M)
  exact (by
    dsimp only [A]
    rw [integral_finsetSum _ (fun j _ => hE j)]
    calc
      _ ≤ ∑ _ : Fin (T+1), 4*M := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j.val=0
        · simp only [E,centeredComponent,hj,ite_true,centeredInitial_eq,frob_neg_self]
          apply (hUnweighted none (by simp [sourceDepthCost])).trans
          have hM' : 0 ≤ M := by dsimp [M]; positivity
          linarith
        · let n := j.val-1
          let p := boundarySourceDepth n
          let G := rootBoundaryWeightedSource H d p
          have ha : sourceDepthCost (some n) ≤ T+1 := by dsimp [sourceDepthCost,n]; omega
          have hp : sourceDepthCost p ≤ T+1 := by
            have hn : n < T := by dsimp [n]; omega
            have he (j : ℕ) : sourceDepthCost (boundarySourceDepth j) ≤ j+1 := by
              cases j <;> simp [boundarySourceDepth,sourceDepthCost]
            exact (he n).trans (by omega)
          have hh := hSrc p hp (rootBoundaryWeight d p) (root_weight_abs d p)
          have integr (Z : FramedCombination) (q : Option ℕ) : Integrable
              (fun v => frobInner (centeredSourceLinear v q Z) (centeredSourceLinear v q Z)) μ := by
            simpa only [pow_one] using frob_pow_integrable _ (centeredSourceLinear_entry_isPolyFn Z q) 1
          simp only [E,centeredComponent,hj,ite_false,centeredForcing_eq,frob_neg_self]
          apply (integral_mono_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _)
            (((integr G p).add (integr H (some n))).const_mul 2)
            (.of_forall fun _ => frob_two_add_le _ _)).trans
          simp only [Pi.add_apply]
          rw [integral_const_mul, integral_add (integr G p) (integr H (some n))]
          have h1 : (∫ v, frobInner (centeredSourceLinear v p G) (centeredSourceLinear v p G) ∂μ) ≤ M := hh
          linarith only [h1,hUnweighted (some n) ha]
      _ = _ := by simp)

/-- A finite-dimensional tail bound from ordered squared coefficient mass.
The event retains the shared sample in every occurrence of the primitive. -/
theorem double_response_mass_failure {d m D S T : ℕ} (hd : 0 < d) (hm' : m ≤ d^2) {γ B r : ℝ}
    (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hs : ∀ t ∈ f.support, t.cost ≤ S) (hm : orderedMass γ f ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B) (hr : 0 < r) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := V+T+3
    gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧ ¬QFBound (doubleCounterterm H v γ T) r} ≤
      ENNReal.ofReal (4*(2:ℝ)^145*primitiveFrobConstant^2*(T+1:ℝ)^5*(V+1:ℝ)^2*
        (W:ℝ)^14*(D+1:ℝ)^2*B^2/d/r^2) := by
  intro H V W
  let E (j : Fin (T+1)) (v : Fin m → Fin d → ℝ) :=
    frobInner (centeredComponent H v T j) (centeredComponent H v T j)
  let A := fun v => ∑ j, E j v
  let M : ℝ := (V+1:ℝ)^2*2^145*(W:ℝ)^14*(D+1:ℝ)^2*B^2/d
  let R : ℝ := primitiveFrobConstant^2*(T+1:ℝ)^4
  let μ := gaussianSample d m
  have hE (j : Fin (T+1)) : Integrable (E j) μ := by
    simpa only [E,pow_one] using frob_pow_integrable _ (centeredComponent_isPolyFn H T j) 1
  have hI : Integrable A μ := integrable_finsetSum _ (fun j _ => hE j)
  have hM : ∫ v, A v ∂μ ≤ (T+1:ℝ)*(4*M) :=
    centered_component_total_energy hd hm' hγ hu hcal f hf hs hm b hb
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply (((hI.const_mul R).div_const (r^2)).measure_le_integral
    (.of_forall fun v => div_nonneg (mul_nonneg hR (Finset.sum_nonneg fun _ _ => frobInner_self_nonneg _)) (sq_nonneg r))
    (fun v hv => ?_)).trans
  · rw [integral_div,integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hR) (sq_nonneg r)).trans_eq
      (by dsimp only [R,M]; ring)
  · apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [one_mul]
    apply le_trans _ (doubleCounterterm_frob_le_components H v hγ hu hv.1 T)
    exact le_of_lt (lt_of_not_ge (fun he => hv.2 (QFBound_of_frobInner_self_le
      (doubleCounterterm_isSymm H v γ T) hr.le he)))

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end
