import proof.polynomial.vertical.diagonal_response
import graph.polynomial.vertical.recurrent_normal
import proof.polynomial.vertical.recurrent.radial
import proof.polynomial.vertical.recurrent.prefix_bounds

/-!
# Prefix probability

This module collects the following parts, each in its own section:

- `normal`: The occupied normal forcing at the calibrated polynomial degree
- `radial_witness`: All calibrated radial inverse terms at the polynomial degree
- `prefix_probability`: The finite newest-root prefix errors at polynomial degree
-/

/-! ## `normal` -/

section

/-! # The occupied normal forcing at the calibrated polynomial degree -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied CompressedLiftGram VerticalRawEvaluation
  MPInverse WrapTelescope MPForcedRecurrence

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The full initial and recurrent occupied normal response has operator
radius inverse fourth power of the degree at the actual logarithmic depth. -/
theorem normal_forcing_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (normalOccupiedRawResponse (horizontalSource c d) v (aspect d (m d)) (T d))
      (finiteForcingRadius d)}) atTop (𝓝 0) := by
  let C := 45*(polynomialSizeCutoff+1)+12
  let P := 1024*primitiveFrobConstant^2*2^5*C^2*(4*C)^4*15^2*5^2
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hlim (p : ℕ) (hp : p+3< polynomialRoot) :
      Tendsto (fun d => (K d:ℝ)^p/(d:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (polynomialDegree.pow_div_dimension p (t:=1) (by rw [polynomialExponent, ← div_eq_mul_one_div, div_lt_one (by norm_num [polynomialRoot])]; exact_mod_cast hp)).trans_tendsto
        (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hrate := (hlim 27 (by decide)).const_mul (1+P)
  simp only [mul_zero] at hrate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_offdiagGram_window_failure_le,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    ha.aspect_range,hc,hv,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with d hgate hcap hg hc hv hk hd
  let k : ℝ := K d
  let N := T d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let W := 3*D*S+1+3*(N+2)
  let γ := aspect d (m d)
  let μ := gaussianSample d (m d)
  let H := horizontalSource c d
  let f := retained (c d) (K d) D S
  let G := fun v : Fin (m d) → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1 : Mat (m d)))
    (2*Real.sqrt γ*(1001/1000 : ℝ))
  let F := fun v : Fin (m d) → Fin d → ℝ => QFBound (normalOccupiedRawResponse H v γ N)
    (finiteForcingRadius d)
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by unfold γ aspect; ring
  have hk' : 1 ≤ k := by dsimp [k];exact_mod_cast hk
  have hkp : 0 < k := zero_lt_one.trans_le hk'
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := zero_lt_one.trans_le hd1
  have hD : (D:ℝ)+1 ≤ 15*k := by dsimp [D,k];push_cast;linarith
  have hN : (N:ℝ) ≤ k := by dsimp only [N,k];exact_mod_cast hcap.2.2
  have hS := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (S:ℝ) ≤ polynomialSizeCutoff*k+1 at hS
  have hS' : (S:ℝ) ≤ (polynomialSizeCutoff+1)*k := by linarith
  have hD' : (D:ℝ) ≤ 15*k := by linarith
  have hW : (W:ℝ)+1 ≤ C*k^2 := by
    dsimp only [W,C]
    push_cast
    nlinarith only [mul_le_mul hD' hS' (Nat.cast_nonneg _) (by positivity),
      hN, hk', one_le_pow₀ hk' (n:=2),mul_nonneg (sub_nonneg.mpr hk') hkp.le]
  let V := 3*(D*S)+1
  let W' := 4*(V+N+1)+3
  have hV : (V:ℝ)+1 ≤ C*k^2 := by
    apply le_trans _ hW
    exact_mod_cast (show V+1 ≤ W+1 by dsimp only [V,W]; simp only [Nat.mul_assoc]; omega)
  have hW' : (W':ℝ) ≤ (4*C)*k^2 := by
    have h : W' ≤ 4*(W+1) := by dsimp only [W',V,W]; simp only [Nat.mul_assoc]; omega
    have h' : (W':ℝ) ≤ 4*((W:ℝ)+1) := by exact_mod_cast h
    linarith only [h',hW]
  have hR : 0 < finiteForcingRadius d := by change 0 < 1/k^4; positivity
  have hM := hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hM
  have hG : μ {v | ¬G v} ≤ ENNReal.ofReal (1/(4*(d:ℝ)^2)) :=
    hgate (m d) γ hcal hg.1 hg.2
  have hF : μ {v | G v ∧ ¬F v} ≤ ENNReal.ofReal (P*(k^27/d)) := by
    apply (normal_response_mass_failure hd hg.1 hg.2 (by linarith only [hcal])
      f (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hM
      _ (activationCoefficients_abs_le _) hR).trans
    apply ENNReal.ofReal_le_ofReal
    have hN' : (N:ℝ)+1 ≤ 2*k := by linarith
    change 1024*primitiveFrobConstant^2*(N+1:ℝ)^5*(V+1:ℝ)^2*(W':ℝ)^4*(D+1:ℝ)^2*5^2/d/(1/k^4)^2 ≤ _
    calc
      _ = 1024*primitiveFrobConstant^2*(N+1:ℝ)^5*(V+1:ℝ)^2*(W':ℝ)^4*(D+1:ℝ)^2*5^2*k^8/d := by field_simp
      _ ≤ 1024*primitiveFrobConstant^2*(2*k)^5*(C*k^2)^2*((4*C)*k^2)^4*(15*k)^2*5^2*k^8/d := by gcongr
      _ = _ := by dsimp [P]; ring
  have hsub : {v | ¬F v} ⊆ {v | ¬G v} ∪ {v | G v ∧ ¬F v} := fun v h => by
    by_cases hh : G v
    · exact Or.inr ⟨hh,h⟩
    · exact Or.inl hh
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add hG hF).trans ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by dsimp [P]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hk27 := one_le_pow₀ hk' (n:=27)
  change 1/(4*(d:ℝ)^2)+P*(k^27/d) ≤ (1+P)*(k^27/d)
  field_simp
  nlinarith only [one_le_mul_of_one_le_of_one_le hk27 hd1]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `radial_witness` -/

section

/-! # All calibrated radial inverse terms at the polynomial degree -/

open Matrix Filter Topology MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion VerticalTailVariance OriginalEstimatesProof
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied RadialGaussianStein
  RemainingScaffold.FreshQuadraticGate RemainingScaffold.RadialCoefficientTransfer
  CompressedLiftGram MPInsertion.GaussianIBP

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- Simultaneous inverse radial error, summed in operator norm over all
depths at the full MP cutoff. The choice of depths may depend on dimension. -/
theorem radial_inverse_forcing_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (t : (d : ℕ) → Fin (T d+1) → Option ℕ)
    (ht : ∀d j,sourceDepthCost (t d j) ≤ T d+1) :
    Tendsto (fun d => gaussianSample d (m d) {v |
      finiteForcingRadius d < ∑j : Fin (T d+1), ‖∑r : Fin (m d),
        (sqRadius (v r)-1) • initialFreshInverseRootCoefficient (sourceMap (horizontalSource c d) (t d j)) v r‖})
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := exists_root_radial_source_rate
  let Q := 15*(polynomialSizeCutoff+1)+3
  let P := 2+16*15*5*Q
  let B := 2*C*P^2+40^10
  have hQ : 0< Q := by norm_num [Q,polynomialSizeCutoff]
  have hP : 0< P := by dsimp [P]; positivity
  have hB : 0< B := by dsimp [B]; positivity
  have hlim := (polynomialDegree.pow_div_dimension 12 (t:=1/8) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hrate := hlim.const_mul (1+2*B)
  simp only [mul_zero] at hrate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_offdiagGram_window_failure_le,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    ha.aspect_range,hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with d hgate hcap hg hc hv hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  let X := fun (v : Fin (m d) → Fin d → ℝ) (j : Fin (T d+1)) =>
    ∑r,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient (sourceMap (horizontalSource c d) (t d j)) v r
  let μ := gaussianSample d (m d)
  let G := fun v : Fin (m d) → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1 : Mat (m d)))
    (2*Real.sqrt γ*(1001/1000:ℝ))
  let a := 1/(2*k^5)
  let u := (d:ℝ)^(1/8:ℝ)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ)< d := zero_lt_one.trans_le hd1
  have hu : 0< u := by dsimp [u]; positivity
  have hu2 : u ≤ (d:ℝ)^2 := by simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/8:ℝ) ≤ 2)
  have hu3 : u ≤ (d:ℝ)^3 := by simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/8:ℝ) ≤ 3)
  have hk1 : 1≤ k := by dsimp only [k]; exact_mod_cast hk
  have hk0 : 0< k := zero_lt_one.trans_le hk1
  have ha0 : 0< a := by dsimp [a]; positivity
  have hT : (T d:ℝ)≤ k := by dsimp only [k]; exact_mod_cast hcap.2.2
  have hT1 : (T d:ℝ)+1≤2*k := by linarith
  have hD : (D:ℝ)+1≤15*k := by dsimp [D,k]; push_cast; linarith
  have hS := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (S:ℝ) ≤ polynomialSizeCutoff*k+1 at hS
  have hS' : (S:ℝ)≤(polynomialSizeCutoff+1)*k := by linarith
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by unfold γ aspect; ring
  have hm : m d ≤ d^2 := by
    have hh : (m d:ℝ)/(d:ℝ)^2 ≤ 1 := by linarith only [hcal,hg.2]
    exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp hh
  have hm' := hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hm'
  have hEach (j : Fin (T d+1)) :
      μ {v | G v ∧ a<‖X v j‖} ≤ ENNReal.ofReal (B*k^11/u) := by
    let N := D*S+sourceDepthCost (t d j)
    let A := 2+16*((D:ℝ)+1)*5*((N:ℝ)+1)
    have ht' : (sourceDepthCost (t d j):ℝ)≤(T d:ℝ)+1 := by exact_mod_cast ht d j
    have hN : (N:ℝ)+1≤ Q*k^2 := by
      dsimp only [N,Q]; push_cast
      nlinarith only [mul_le_mul (show (D:ℝ)≤15*k by linarith) hS' (Nat.cast_nonneg _) (by positivity),
        ht',hT,hk1,one_le_pow₀ hk1 (n:=2),mul_nonneg (sub_nonneg.mpr hk1) hk0.le]
    have hA : A≤ P*k^3 := by
      dsimp only [A,P]
      have hh := mul_le_mul hD hN (by positivity : 0≤(N:ℝ)+1) (by positivity : 0≤15*k)
      nlinarith only [hh,one_le_pow₀ hk1 (n:=3)]
    apply (h d (m d) D S hd γ 5 a hg.1 hg.2 (by linarith only [hcal]) hm ha0 f
      (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hm' _ (activationCoefficients_abs_le _) (t d j)).trans
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change C*A^2/(u*a)+(40:ℝ)^10/(d:ℝ)^3 ≤ B*k^11/u
    have h1 : C*A^2/(u*a) ≤ 2*C*P^2*k^11/u := calc
      _ = 2*C*A^2*k^5/u := by dsimp only [a]; field_simp
      _ ≤ 2*C*(P*k^3)^2*k^5/u := by gcongr
      _ = _ := by ring
    have h2 : (40:ℝ)^10/(d:ℝ)^3 ≤ 40^10*k^11/u := calc
      _ ≤ (40:ℝ)^10/u := div_le_div_of_nonneg_left (by positivity) hu hu3
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk1)
    exact (add_le_add h1 h2).trans_eq (by dsimp [B]; ring)
  have hh := measure_iUnion_le (μ:=μ) (fun j : Fin (T d+1) => {v | G v ∧ a<‖X v j‖})
  rw [tsum_fintype] at hh
  have hU := hh.trans (Finset.sum_le_sum (fun j _ => hEach j))
  have hG := hgate (m d) γ hcal hg.1 hg.2
  have hsub : {v | finiteForcingRadius d < ∑j,‖X v j‖} ⊆ {v | ¬G v} ∪
      ⋃j,{v | G v ∧ a<‖X v j‖} := by
    intro v hv
    by_cases hg : G v
    · apply Or.inr
      by_contra hn
      have he (j) : ‖X v j‖≤ a := by
        by_contra! hgt
        exact hn (Set.mem_iUnion.mpr ⟨j,hg,hgt⟩)
      change finiteForcingRadius d < ∑j,‖X v j‖ at hv
      apply (not_lt_of_ge (b:=finiteForcingRadius d) ?_) hv
      calc
        _ ≤ ∑_ : Fin (T d+1),a := Finset.sum_le_sum (fun j _ => he j)
        _ = ((T d:ℝ)+1)*a := by simp
        _ ≤ 2*k*a := mul_le_mul_of_nonneg_right hT1 ha0.le
        _ = _ := by change 2*k*(1/(2*k^5))=1/k^4; field_simp
    · exact Or.inl hg
  apply (((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add hG hU)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have hfirst : 1/(4*(d:ℝ)^2) ≤ k^12/u := by
    apply (div_le_div₀ (by positivity) (one_le_pow₀ hk1) hu (by linarith only [hu2,sq_nonneg (d:ℝ)]))
  have hl := mul_le_mul_of_nonneg_right hT1 (by positivity : 0≤ B*k^11/u)
  exact (add_le_add hfirst hl).trans_eq (by ring)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `prefix_probability` -/

section

/-! # The finite newest-root prefix errors at polynomial degree -/

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSourceMoments
  VerticalLongFiniteCoefficients CompressedLiftGram MPInverse HorizontalMPEvolution
  MPInsertion.GaussianIBP RemainingScaffold.InitialInsertion RemainingScaffold.InitialUsedColumn
  RemainingScaffold.FreshQuadraticGate VerticalTailVariance HorizontalSpaceSupport
  RadialGaussianStein

noncomputable def rootPrefixErrors {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : ℝ :=
  ∑r : Fin (L+1), let U := aeval (offdiagGram v) (rawPrimitivePrefixPolynomial γ (L-r.val))
    let S := sourceMap H (newestRootDepth r.val)
    ‖offdiagLift v ((U-(offdiagGram v)⁻¹)*ᵥrootRadialCoordinates S v)‖ +
      ‖offdiagLift v (U*ᵥinitialUsedColumnCoordinates S v)‖

theorem root_response_norm_le {d m : ℕ} (hd : d≠0) (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    ‖rootSingleCombinedRawResponse H v γ (L+1)‖ ≤
      (∑r : Fin (L+1),‖∑i,(sqRadius (v i)-1) •
        initialFreshInverseRootCoefficient (sourceMap H (newestRootDepth r.val)) v i‖)+rootPrefixErrors H v γ L := by
  rw [root_response_eq_prefix]
  apply (norm_sum_le _ _).trans
  unfold rootPrefixErrors
  rw [←Finset.sum_add_distrib]
  rw [←Fin.sum_univ_eq_sum_range _ (L+1)]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul,root_prefix_eq_inverse_add_errors hd]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (norm_add_le _ _) le_rfl).trans_eq (add_assoc _ _ _)

theorem root_prefix_errors_failure {d n D S : ℕ} (hd : 0< d) {γ B δ : ℝ}
    (hg : 1/4≤γ) (hu : γ≤3/4) (hcal : ((n+1:ℕ):ℝ)/(d:ℝ)^2 ≤ γ/2) (hm' : n+1≤ d^2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (L : ℕ) (hδ : 0<δ) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1+L
    gaussianSample d (n+1) {v | QFBound (offdiagGram v-(1+γ) • (1:Mat (n+1)))
      (2*Real.sqrt γ*(1001/1000:ℝ)) ∧ (∀i,sqRadius (v i)∈Set.Icc (1/2:ℝ) 2) ∧ δ< rootPrefixErrors H v γ L} ≤
      ENNReal.ofReal ((2:ℝ)^136*100000^2*(L+1:ℝ)^8*(D+1:ℝ)^2*B^2*
        ((d:ℝ)^3*(15/16:ℝ)^(2*L)+(V+2:ℝ)^12/d)/δ^2) := by
  intro H V
  let μ := gaussianSample d (n+1)
  let ρ : ℝ := 15/16
  let C := 16*(100000:ℝ)^2*(L+1:ℝ)^6
  let G := fun j : Fin (L+1) => sourceMap H (newestRootDepth j.val)
  let E := fun (j : Fin (L+1)) (v : Fin (n+1) → Fin d → ℝ) => ∑i,(initialUsedColumnCoordinates (G j) v i)^2
  let Y := fun j (v : Fin (n+1) → Fin d → ℝ) => (ρ^(L-j.val))^2*deletedRadialEnergy (G j) v + E j v
  let M := (n+1:ℝ)*(8*(D+1:ℝ)^2*B^2*d)*ρ^(2*L) +
    (V+1:ℝ)^2*(2:ℝ)^131*(V+2:ℝ)^10*(D+1:ℝ)^2*B^2/d
  have hρ : 0≤ρ := by norm_num [ρ]
  have hC : 0≤ C := by dsimp [C]; positivity
  have hγ : 0≤γ := by linarith
  have hcn : (n:ℝ)/(d:ℝ)^2≤γ/2 := (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.le_succ n : (n:ℝ)≤((n+1:ℕ):ℝ)) (sq_nonneg _)).trans hcal
  have hZ (j : Fin (L+1)) := deleted_radial_energy (D:=D) hd hγ hcn f hf hm b hb j.val
  have hi (j : Fin (L+1)) : Integrable (E j) μ := used_source_integrable H
    (horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace _ _ _ hf)) _
  have hy (j : Fin (L+1)) : Integrable (Y j) μ := ((hZ j).1.const_mul _).add (hi j)
  have hyn (j) (v) : 0≤ Y j v := by
    apply add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => frobInner_self_nonneg _))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hM (j : Fin (L+1)) : (∫v,Y j v ∂μ) ≤ M := by
    have hj : j.val≤ L := by omega
    have hc : (ρ^(L-j.val))^2*γ^j.val ≤ ρ^(2*L) := calc
      _ ≤ (ρ^(L-j.val))^2*(ρ^2)^j.val :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ (by dsimp [ρ]; linarith) _) (sq_nonneg _)
      _ = _ := by rw [←pow_mul,←pow_mul,←pow_add]; congr 1; omega
    have hu' := used_source_energy (D:=D) hd hγ (by linarith) hcal hm' f hf hs hm b hb (newestRootDepth j.val)
    simp only [newestRootDepth_cost] at hu'
    dsimp only [Y]
    rw [integral_add ((hZ j).1.const_mul _) (hi j),integral_const_mul]
    apply add_le_add
    · apply (mul_le_mul_of_nonneg_left (hZ j).2 (sq_nonneg _)).trans
      nlinarith only [mul_le_mul_of_nonneg_right hc (show 0≤(n+1:ℝ)*(8*(D+1:ℝ)^2*B^2*d) by positivity)]
    · apply hu'.trans
      have hdim : (3*(D*S)+1+j.val : ℕ)≤ V := Nat.add_le_add_left hj _
      gcongr
  have hdim1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hn : (n+1:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm'
  let W := fun v : Fin (n+1) → Fin d → ℝ => (2*(L+1:ℝ)*C)*∑j,Y j v
  have hW : Integrable W μ := (integrable_finsetSum _ fun j _ => hy j).const_mul _
  have hiW : (∫v,W v ∂μ) ≤ 2*(L+1:ℝ)^2*C*M := by
    dsimp only [W]
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => hy j)]
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hM j)) (by positivity)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  apply ((hW.div_const (δ^2)).measure_le_integral (.of_forall (fun v => div_nonneg
    (mul_nonneg (by positivity : 0≤2*(L+1:ℝ)*C) (Finset.sum_nonneg fun j _ => hyn j v)) (sq_nonneg δ)))
    (fun v hv => ?_)).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right (hiW.trans ?_) (sq_nonneg δ)
    have hv1 : (V+1:ℝ)≤ V+2 := by linarith
    have hup : (V+1:ℝ)^2*(V+2:ℝ)^10 ≤ (V+2:ℝ)^12 := calc
      _ ≤ (V+2:ℝ)^2*(V+2:ℝ)^10 := by gcongr
      _ = _ := by ring
    have hnum : M ≤ (2:ℝ)^131*(D+1:ℝ)^2*B^2*((d:ℝ)^3*ρ^(2*L)+(V+2:ℝ)^12/d) := by
      dsimp only [M]
      rw [mul_add]
      apply add_le_add
      · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)).trans
        nlinarith only [show 0 ≤ (d:ℝ)^3*ρ^(2*L)*(D+1:ℝ)^2*B^2 by positivity]
      · calc
          _ = ((2:ℝ)^131*(D+1:ℝ)^2*B^2)*((V+1:ℝ)^2*(V+2:ℝ)^10)/d := by ring
          _ ≤ ((2:ℝ)^131*(D+1:ℝ)^2*B^2)*(V+2:ℝ)^12/d := by gcongr
          _ = _ := by ring
    apply (mul_le_mul_of_nonneg_left hnum (by positivity : 0≤2*(L+1:ℝ)^2*C)).trans
    dsimp only [C,ρ]
    nlinarith only [show 0≤100000^2*(L+1:ℝ)^8*(D+1:ℝ)^2*B^2*
      ((d:ℝ)^3*(15/16:ℝ)^(2*L)+(V+2:ℝ)^12/d) by positivity]
  · apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
    rw [one_mul]
    have hpow := pow_le_pow_left₀ hδ.le hv.2.2.le 2
    apply hpow.trans
    let U := fun j : Fin (L+1) => aeval (offdiagGram v) (rawPrimitivePrefixPolynomial γ (L-j.val))
    let F := fun j => ‖offdiagLift v ((U j-(offdiagGram v)⁻¹)*ᵥrootRadialCoordinates (G j) v)‖
    let A := fun j => ‖offdiagLift v (U j*ᵥinitialUsedColumnCoordinates (G j) v)‖
    have hh (j) : (F j+A j)^2 ≤ 2*C*Y j v := by
      have hj : (L-j.val:ℕ)≤ L := Nat.sub_le _ _
      have hj' : (((L-j.val:ℕ):ℝ)+1)≤(L:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hj
      have hz := root_radial_coordinates_sq_annulus (G j) v hv.2.1
      have hP := root_prefix_error_norm hg hu hv.1 (L-j.val)
      have hP' := root_prefix_norm hg hu hv.1 (L-j.val)
      have he : (F j)^2 ≤ C*((ρ^(L-j.val))^2*deletedRadialEnergy (G j) v) := by
        apply (root_lift_norm_sq v hg hu hv.1 _ _).trans
        apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP 2) (by norm_num))
          hz (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
        calc
          _ ≤ 4*(100000*((L:ℝ)+1)^3*ρ^(L-j.val))^2*(4*deletedRadialEnergy (G j) v) := by
            have hZ' : 0≤ deletedRadialEnergy (G j) v := Finset.sum_nonneg fun i _ => frobInner_self_nonneg _
            gcongr
          _ = _ := by dsimp only [C]; ring
      have hused : (A j)^2 ≤ C*E j v := by
        apply (root_lift_norm_sq v hg hu hv.1 _ _).trans
        have hN : ‖U j‖ ≤ 20000*(L+1:ℝ)^2 := hP'.trans (by gcongr)
        have hC' : 4*(20000*(L+1:ℝ)^2)^2 ≤ C := by
          have hp := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) L] : 1≤(L+1:ℝ)) (by decide : 4≤6)
          dsimp [C]
          nlinarith only [hp,pow_nonneg (by positivity : 0≤(L+1:ℝ)) 6]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN 2)
          (by norm_num)).trans hC') (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [Y]
      nlinarith only [he,hused,sq_nonneg (F j-A j)]
    change (∑j,(F j+A j))^2 ≤ _
    apply (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j => F j+A j)).trans
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hh j)) (Nat.cast_nonneg _)).trans_eq
    simp only [←Finset.mul_sum,Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,W]
    ring

theorem root_prefix_errors_failure_pos {d m D S : ℕ} (hd : 0< d) (hmpos : 0 < m) {γ B δ : ℝ}
    (hg : 1/4≤γ) (hu : γ≤3/4) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hm' : m≤ d^2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (L : ℕ) (hδ : 0<δ) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1+L
    gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1:Mat m))
      (2*Real.sqrt γ*(1001/1000:ℝ)) ∧ (∀i,sqRadius (v i)∈Set.Icc (1/2:ℝ) 2) ∧ δ< rootPrefixErrors H v γ L} ≤
      ENNReal.ofReal ((2:ℝ)^136*100000^2*(L+1:ℝ)^8*(D+1:ℝ)^2*B^2*
        ((d:ℝ)^3*(15/16:ℝ)^(2*L)+(V+2:ℝ)^12/d)/δ^2) := by
  cases m with
  | zero => omega
  | succ n => exact root_prefix_errors_failure hd hg hu hcal hm' f hf hs hm b hb L hδ

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
