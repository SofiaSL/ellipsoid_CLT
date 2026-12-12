import graph.polynomial.finite_forcing
import graph.vertical.normal.occupied_eventual

/-! # The normal occupied-row forcing at polynomial tree degree

The signed row divergence has a dimension-squared gain at second moment.
Homogeneous square slices of a vertically stemmed child word are bounded
with the same ordered squared mass as the full word. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HomogeneousSourceSlices
  HorizontalSpaceSupport HorizontalSourceMoments MPInsertion.GaussianIBP
  VerticalTailVariance VerticalLongFiniteCoefficients CompressedLiftGram

/-- Selecting the source square degree before adding a vertical stem is
a unit-bounded multiplier on each original word in the evaluation. -/
theorem source_slice_level {d m : ℕ} (v : Fin m → Fin d → ℝ) (H : FramedCombination)
    (n : ℕ) (p : Option ℕ) :
    evaluateFramed v (sourceMap (framedSquareSlice H n) p) =
      weightedLevel v p (fun τ => if τ.squares=n then 1 else 0) H := by
  rw [framedSquareSlice_eq_weightedSourceCombination]
  unfold sourceMap evaluateFramed
  rw [Finsupp.linearCombination_mapDomain]
  simp only [weightedSourceCombination,map_sum,
    weightedLevel,Finsupp.linearCombination_apply,Finsupp.sum,smul_smul]
  apply Finset.sum_congr rfl
  intro τ _
  change (Finsupp.single τ (_ : ℝ)).sum (fun t q => q • (sourceShape p t).toShape.matrix v) = _
  rw [Finsupp.sum_single_index (by simp)]
  cases p <;> simp [frameOf,sourceShape,mul_comm]

/-- Second moment of each Gaussian homogeneous slice, including all original
signed coefficients and all available vertical depths. -/
theorem source_slice_energy {d m D : ℕ} (hd : 0< d) {γ B : ℝ}
    (hγ : 0 ≤ γ) (hu : γ ≤ 1) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B)
    (n : ℕ) (p : Option ℕ) :
    let H := properHorizontalPolynomial b D f
    let X := fun v : Fin m → Fin d → ℝ => evaluateFramed v (sourceMap (framedSquareSlice H n) p)
    (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) ≤ 2*(D+1:ℝ)^2*B^2*d := by
  dsimp only
  simp_rw [source_slice_level]
  simpa only [one_pow,mul_one] using
    weighted_level_energy (D:=D) hd hγ hu hcal f hf hm b hb p
      (fun τ => if τ.squares=n then (1:ℝ) else 0) (by norm_num : (0:ℝ) ≤ 1)
      (by intro j hj a; split <;> norm_num)

/-- The full signed normal vector at one depth, after summing the source
square slices, has a polynomial size factor and an inverse dimension. -/
theorem normal_source_energy {d m D S T : ℕ} (hd : 0< d) {γ B : ℝ}
    (hγ : 0 ≤ γ) (hu : γ ≤ 1) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hs : ∀ t ∈ f.support, t.cost ≤ S) (hm : orderedMass γ f ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B) (p : Option ℕ) (hp : sourceDepthCost p ≤ T+1) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := 4*(V+T+1)+3
    (∫ v, normalSourceLinear v p H ⬝ᵥ normalSourceLinear v p H ∂gaussianSample d m) ≤
      (V+1:ℝ)^2*256*(W:ℝ)^4*(D+1:ℝ)^2*B^2/d := by
  intro H V W
  let μ := gaussianSample d m
  let W' : ℝ := 128*(W:ℝ)^4/(d:ℝ)^2
  let F : ℝ := 2*(D+1:ℝ)^2*B^2*d
  let E (n : ℕ) (v : Fin m → Fin d → ℝ) :=
    normalSourceLinear v p (framedSquareSlice H n) ⬝ᵥ normalSourceLinear v p (framedSquareSlice H n)
  have hH := properHorizontalPolynomial_mem_horizontalSpace b D f hf
  have hV (τ : FramedShape) (hτ : τ ∈ H.support) : τ.squares ≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares + (τ.interior+2) ≤ V at h
    omega
  have he (n : ℕ) : Integrable (E n) μ := by
    simpa only [E,normalSourceLinear_map,pow_one] using
      integrable_signedNormalOccupied_energy_pow (d:=d) (m:=m) (sourceMap (framedSquareSlice H n) p) 1
  have hbound (n : ℕ) (hn : n ∈ Finset.range (V+1)) : ∫ v, E n v ∂μ ≤ W'*F := by
    have hd' : (0:ℝ)< d := by exact_mod_cast hd
    have hcoef : 4 * (n + sourceDepthCost p : ℕ) + 3 ≤ W := by
      have := Finset.mem_range.mp hn
      dsimp only [W]
      omega
    have hc : (128 * (4*(n+sourceDepthCost p : ℕ)+3:ℝ)^4/(d:ℝ)^2) ≤ W' := by
      dsimp only [W']
      gcongr
      exact_mod_cast hcoef
    have hN := sourceMap_normal_moment_le (m:=m) H (horizontalSpace_support hH) n p hd 1
    simp only [Nat.cast_one,one_pow,mul_one,pow_one] at hN
    exact hN.trans (mul_le_mul hc (source_slice_energy (D:=D) hd hγ hu hcal f hf hm b hb n p)
      (integral_nonneg (fun _ => frobInner_self_nonneg _)) (by dsimp only [W']; positivity))
  have htop := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v : Fin m → Fin d → ℝ =>
    vector_energy_nonneg (normalSourceLinear v p H)))
    ((integrable_finsetSum (Finset.range (V+1)) (fun n _ => he n)).const_mul ((V+1:ℕ):ℝ))
    (Filter.Eventually.of_forall (fun v => by
      dsimp only
      rw [normalSourceLinear_sum_slices H V hV v p]
      simpa only [Finset.card_range,E] using vector_sum_energy_le (Finset.range (V+1))
        (fun n => normalSourceLinear v p (framedSquareSlice H n))))
  apply htop.trans
  simp only [integral_const_mul,integral_finsetSum _ (fun n _ => he n)]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  dsimp only [W',F]
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

/-- Probability bound for the complete normal occupied response, including
the initial source and every subsequent stem, on the spectral event. -/
theorem normal_response_mass_failure {d m D S T : ℕ} (hd : 0< d) {γ B r : ℝ}
    (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hs : ∀ t ∈ f.support, t.cost ≤ S) (hm : orderedMass γ f ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ j, |b j| ≤ B) (hr : 0< r) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    let W := 4*(V+T+1)+3
    gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧ ¬QFBound (normalOccupiedRawResponse H v γ T) r} ≤
      ENNReal.ofReal (1024*primitiveFrobConstant^2*(T+1:ℝ)^5*(V+1:ℝ)^2*
        (W:ℝ)^4*(D+1:ℝ)^2*B^2/d/r^2) := by
  intro H V W
  let E (j : Fin (T+1)) (v : Fin m → Fin d → ℝ) :=
    normalComponent H v T j ⬝ᵥ normalComponent H v T j
  let A := fun v => ∑ j, E j v
  let M : ℝ := (V+1:ℝ)^2*256*(W:ℝ)^4*(D+1:ℝ)^2*B^2/d
  let R : ℝ := 4*primitiveFrobConstant^2*(T+1:ℝ)^4
  let μ := gaussianSample d m
  have hE (j : Fin (T+1)) : Integrable (E j) μ := by
    simpa only [E,pow_one] using normalComponent_energy_pow_integrable (m:=m) H T j 1
  have hI : Integrable A μ := integrable_finsetSum _ (fun j _ => hE j)
  have hM : ∫ v, A v ∂μ ≤ (T+1:ℝ)*M := by
    dsimp only [A]
    rw [integral_finsetSum _ (fun j _ => hE j)]
    calc
      _ ≤ ∑ _ : Fin (T+1), M := by
        apply Finset.sum_le_sum
        intro j _
        have hh (p : Option ℕ) (hp : sourceDepthCost p ≤ T+1) :=
          normal_source_energy (D:=D) hd (by linarith only [hγ]) (by linarith only [hu]) hcal
            f hf hs hm b hb p hp
        by_cases hj : j.val=0
        · simpa only [E,normalComponent,hj,ite_true,normalSourceLinear_none] using hh none (by simp [sourceDepthCost])
        · simpa only [E,normalComponent,hj,ite_false,normalSourceLinear_some] using hh (some (j.val-1))
            (by dsimp only [sourceDepthCost]; omega)
      _ = _ := by simp
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  apply (((hI.const_mul R).div_const (r^2)).measure_le_integral
    (.of_forall fun v => div_nonneg (mul_nonneg hR (Finset.sum_nonneg fun _ _ => vector_energy_nonneg _)) (sq_nonneg r))
    (fun v hv => ?_)).trans
  · rw [integral_div,integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hR) (sq_nonneg r)).trans_eq
      (by dsimp only [R,M]; ring)
  · have hresp := normalOccupiedRawResponse_frob_le_component_sum H v hγ hu hv.1 T
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [one_mul]
    apply le_trans _ hresp
    exact le_of_lt (lt_of_not_ge (fun he => hv.2 (QFBound_of_frobInner_self_le
      (normalOccupiedRawResponse_isSymm H v γ T) hr.le he)))

end EllipsoidFitting.Graph.VerticalLongNormalOccupied
