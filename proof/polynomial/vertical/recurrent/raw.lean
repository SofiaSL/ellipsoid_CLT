import proof.polynomial.vertical.recurrent.prefix_probability
import proof.polynomial.vertical.projected.hessian_energy
import proof.polynomial.vertical.projected.split
import proof.polynomial.vertical.feedback

/-!
# Raw

This module collects the following parts, each in its own section:

- `raw_energy`: Raw newest-root forcing before MP propagation
- `raw`: Uniform Hilbert–Schmidt gate for every raw newest-root input
-/

/-! ## `raw_energy` -/

section

/-! # Raw newest-root forcing before MP propagation -/
open Filter Topology Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalSourceMoments
  VerticalLongFiniteCoefficients CompressedLiftGram MPInverse HorizontalMPEvolution
  MPInsertion.GaussianIBP RemainingScaffold.InitialInsertion RemainingScaffold.InitialUsedColumn
  RemainingScaffold.FreshQuadraticGate VerticalTailVariance HorizontalSpaceSupport
  RadialGaussianStein RemainingScaffold.RadialCoefficientTransfer RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m n : ℕ}

noncomputable def rootCoefficientEnergy (H : FramedCombination) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑r,(actualFreshCoefficient (initialRootWeightedSource d H) v r)^2

private theorem rooted_symm (H : FramedCombination) (hH : H∈horizontalSpace)
    (t : Option ℕ) (v : Fin m → Fin d → ℝ) :
    (evaluateFramed v (initialRootWeightedSource d (sourceMap H t))).IsSymm := by
  rw [show initialRootWeightedSource d (sourceMap H t)=weightedSourceCombination (initialRootExclusionWeight d) (sourceMap H t) from rfl,
    evaluate_weightedSourceCombination]
  cases t with
  | none =>
    rw [sourceMap_none]
    exact weightedHorizontalEvaluation_isSymm v _ (initialRootExclusionWeight_transposeIso d) H hH
  | some n =>
    unfold weightedHorizontalEvaluation sourceMap
    rw [Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,sourceShape,Function.comp_def]
    change (∑τ∈H.support,H τ • (initialRootExclusionWeight d (FramedShape.stem n τ.wrap) •
      (FramedShape.stem n τ.wrap).toShape.matrix v)).IsSymm
    show (∑τ∈H.support,_)ᵀ=_
    rw [Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [Matrix.transpose_smul]
    rw [(BipartiteShape.matrix_isSymm _ ((FramedShape.stem n τ.wrap).transposeIso
      (FramedShape.stem_boundarySymmetric n (FramedShape.wrap_boundarySymmetric τ))) v).eq]

private theorem actual_coefficient_poly (P : FramedCombination) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => actualFreshCoefficient P v r) := by
  apply IsPolyFn.sum
  intro τ _
  exact (VerticalRootPairWick.OriginalSourceOpening.rootPairFreshSampleWeight_isPolyFn τ r).smul _

/-- The fresh quadratic coefficient has aggregate squared energy O(d), even
though the deleted matrix fields have aggregate squared Frobenius energy O(d³). -/
theorem newest_root_coefficient_energy {D : ℕ} (hd : 0< d) (hn : n+1≤ d^2) {γ B : ℝ} (hg : 0≤γ)
    (hu : γ≤1) (hcal : (n:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (j : ℕ) :
    let H := sourceMap (properHorizontalPolynomial b D f) (newestRootDepth j)
    Integrable (rootCoefficientEnergy (d:=d) (m:=n+1) H) (gaussianSample d (n+1)) ∧
    (∫v,rootCoefficientEnergy H v ∂gaussianSample d (n+1)) ≤ 16*(D+1:ℝ)^2*B^2*d := by
  intro H
  let P := initialRootWeightedSource d H
  let Y := fun t : Fin n → Fin d → ℝ => evaluateFramed t P
  let μ := gaussianSample d (n+1)
  have hpoly (r : Fin (n+1)) := (actual_coefficient_poly (d:=d) P r).pow 2
  refine ⟨integrable_finsetSum _ (fun r _ => (hpoly r).integrable),?_⟩
  have hi := (frob_pow_integrable _ (evaluateFramed_isPolyFn (d:=d) (m:=n) P) 1)
  simp only [pow_one] at hi
  have he (r : Fin (n+1)) : (∫v,(actualFreshCoefficient P v r)^2 ∂μ)=
      (2/(d:ℝ)^2)*(∫v,frobInner (Y (deleteRow r v)) (Y (deleteRow r v)) ∂μ) := by
    have hz (v : Fin (n+1) → Fin d → ℝ) : actualFreshCoefficient P v r=freshQuadratic Y r v :=
      signedRootPairFresh_eq_deleted_quadratic _ v r
    have hm := gaussianSample_select_measurePreserving (d:=d) r.succAboveEmb
    have hmap := integral_map (μ:=μ) hm.measurable.aemeasurable (by rw [hm.map_eq];exact hi.aestronglyMeasurable)
    rw [hm.map_eq] at hmap
    change (∫t,frobInner (Y t) (Y t) ∂gaussianSample d n)=∫v,frobInner (Y (deleteRow r v)) (Y (deleteRow r v)) ∂μ at hmap
    rw [←hmap]
    simp_rw [hz]
    apply deleted_quadratic_energy Y (evaluateFramed_measurable _) (rooted_symm _ (properHorizontalPolynomial_mem_horizontalSpace b D f hf) _)
    · intro t
      simp [Y,Matrix.trace, Matrix.diag,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,FramedShape.matrix_diag_eq_zero]
    · simpa only [←hz] using (hpoly r).integrable
  have h := deleted_radial_energy (D:=D) hd hg hcal f hf hm b hb j
  have hI (r : Fin (n+1)) : Integrable (fun v => frobInner (Y (deleteRow r v)) (Y (deleteRow r v))) μ :=
    (gaussianSample_select_measurePreserving (d:=d) r.succAboveEmb).integrable_comp_of_integrable hi
  change (∫v,∑r,(actualFreshCoefficient P v r)^2 ∂μ)≤_
  rw [integral_finsetSum _ (fun r _ => (hpoly r).integrable)]
  rw [Finset.sum_congr rfl (fun r _ => he r)]
  rw [←Finset.mul_sum,←integral_finsetSum _ (fun r _ => hI r)]
  apply (mul_le_mul_of_nonneg_left h.2 (by positivity : (0:ℝ)≤2/(d:ℝ)^2)).trans
  have hm' : (n+1:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hn
  have hγ : γ^j≤1 := pow_le_one₀ hg hu
  calc
    _ ≤ (2/(d:ℝ)^2)*((d:ℝ)^2*(8*(D+1:ℝ)^2*B^2*d*1)) := by gcongr
    _ = _ := by field_simp;ring

theorem newest_root_coefficient_energy_all {D : ℕ} (hd : 0< d) (hn : m≤ d^2) {γ B : ℝ} (hg : 0≤γ)
    (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hm : orderedMass γ f≤1) (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (j : ℕ) :
    let H := sourceMap (properHorizontalPolynomial b D f) (newestRootDepth j)
    Integrable (rootCoefficientEnergy (d:=d) (m:=m) H) (gaussianSample d m) ∧
    (∫v,rootCoefficientEnergy H v ∂gaussianSample d m) ≤ 16*(D+1:ℝ)^2*B^2*d := by
  cases m with
  | zero =>
    simp only [rootCoefficientEnergy,Finset.univ_eq_empty,Finset.sum_empty,integral_zero]
    exact ⟨integrable_const _,by positivity⟩
  | succ n => exact newest_root_coefficient_energy hd hn hg hu ((div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_succ n) (sq_nonneg _)).trans hcal) f hf hm b hb j

/-- A deterministic bound on the original MP window with an explicit maximum
row-radius fluctuation, applicable at each forcing index separately. -/
theorem newest_root_frob_on_window (hd : d≠0) (H : FramedCombination) (v : Fin m → Fin d → ℝ) (j : ℕ) {γ t : ℝ}
    (hg : 1/4≤γ) (hu : γ≤3/4) (hw : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (hr : ∀r,|sqRadius (v r)-1|≤ t) :
    let S := sourceMap H (newestRootDepth j)
    let X := rootSingleCombinedForcing H v j
    frobInner X X ≤ 8*(t^2*rootCoefficientEnergy S v+∑r,(initialUsedColumnCoordinates S v r)^2) := by
  intro S X₀
  dsimp only [X₀]
  rw [root_forcing_depth,rootSingleCombinedInitial_eq_offdiagLift,root_coordinates_eq_sub hd]
  have hn (A : Mat d) : frobInner (-A) (-A)=frobInner A A := by simp only [frobInner_eq_sum,Matrix.neg_apply,neg_mul_neg]
  rw [hn]
  apply (offdiagLift_frob_le_of_mp_window v hg hu hw _).trans
  change 4*(∑r : Fin m,(rootRadialCoordinates S v r-initialUsedColumnCoordinates S v r)*(rootRadialCoordinates S v r-initialUsedColumnCoordinates S v r))≤_
  have h (r : Fin m) : (rootRadialCoordinates S v r-initialUsedColumnCoordinates S v r)^2 ≤
      2*(t^2*(actualFreshCoefficient (initialRootWeightedSource d S) v r)^2+(initialUsedColumnCoordinates S v r)^2) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hr r) 2
    rw [sq_abs] at hs
    let a := actualFreshCoefficient (initialRootWeightedSource d S) v r
    let b := initialUsedColumnCoordinates S v r
    change ((sqRadius (v r)-1)*a-b)^2 ≤ 2*(t^2*a^2+b^2)
    nlinarith only [sq_nonneg ((sqRadius (v r)-1)*a+b),mul_le_mul_of_nonneg_right hs (sq_nonneg a)]
  simp only [←pow_two]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => h r)) (by norm_num : (0:ℝ)≤4)).trans_eq
  simp only [rootCoefficientEnergy,←Finset.mul_sum,Finset.sum_add_distrib]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `raw` -/

section

/-! # Uniform Hilbert–Schmidt gate for every raw newest-root input -/
open Filter Topology Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  RemainingScaffold.FreshQuadraticGate RemainingScaffold.InitialUsedColumn RemainingScaffold.InitialInsertion MPInsertion.GaussianIBP
  CompressedLiftGram VerticalTailVariance RadialGaussianStein
local notation "K" => polynomialDegree
local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private theorem cube_dimension {d : ℕ} (_hd : 0< d) :
    ((d:ℝ)^(1/3:ℝ))^3=d := by
  rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem tight_radius_good {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀r,|sqRadius (v r)-1|≤((d:ℝ)^(1/3:ℝ))⁻¹) := by
  let C := (48:ℝ)^24
  have hr := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp tendsto_natCast_atTop_atTop).const_mul C
  simp only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,mul_zero] at hr
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr)
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd
  let u := (d:ℝ)^(1/3:ℝ)
  have hu : 0< u := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have hd' : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hu3 : u^3=d := cube_dimension hd
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=aspect d (m d) := by unfold aspect;ring
  have hmd : (m d:ℝ)≤(d:ℝ)^2 := (div_le_one (sq_pos_of_pos hd')).mp (by linarith only [hcal,hg.2])
  let μ := gaussianSample d (m d)
  have hrow (r : Fin (m d)) : μ {v | u⁻¹ < |sqRadius (v r)-1| }≤ ENNReal.ofReal (C/(d:ℝ)^4) := by
    have h := H2RowNorm.fluctuation_tail_le (d:=d) (m:=m d) 12 hd r (inv_pos.mpr hu)
    simpa only [H2RowNorm.fluctuation_eq_norm_sub_one hd,←sqRadius_eq_dot] using h.trans_eq (by
      congr 1
      change (48:ℝ)^24*(d:ℝ)⁻¹^12/(u⁻¹)^24=C/(d:ℝ)^4
      rw [inv_pow,inv_pow,div_inv_eq_mul,show u^24=(d:ℝ)^8 by rw [←hu3,←pow_mul]]
      dsimp only [C]
      field_simp)
  apply (measure_mono (t:=⋃r : Fin (m d),{v : Fin (m d) → Fin d → ℝ | u⁻¹ < |sqRadius (v r)-1| }) ?_).trans
  · apply (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun r _ => hrow r)).trans ?_)
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by dsimp [C];positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hmd (by dsimp [C];positivity)).trans_eq
    field_simp
  intro v hv
  change ¬∀r,|sqRadius (v r)-1|≤ u⁻¹ at hv
  simpa only [Set.mem_iUnion,Set.mem_ofPred_eq,not_forall,not_le] using hv

noncomputable def rawRootEnergy {m : ℕ} (c : ℕ → ℕ → ℝ) (d : ℕ) (v : Fin m → Fin d → ℝ) := ∑j : Fin (Horizon d+1),
    let P := sourceMap (horizontalSource c d) (newestRootDepth j.val)
    8*((((d:ℝ)^(1/3:ℝ))⁻¹)^2*rootCoefficientEnergy P v+∑r,(initialUsedColumnCoordinates P v r)^2)

/-- Uniform raw root-coordinate energy at every physical forcing depth. -/
theorem raw_root_coordinate_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => rawRootEnergy c d v≤(d:ℝ)^(1/3:ℝ)*(K d:ℝ)^8) := by
  let C := 45*(polynomialSizeCutoff+1)+10
  let U := C^2*(2:ℝ)^131*C^10*15^2*5^2
  let A := 16*(16*15^2*5^2+1:ℝ)
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  let E := fun (d : ℕ) (v : Fin (m d) → Fin d → ℝ) => rawRootEnergy c d v
  change GaussianSampleGood (fun d v => E d v≤_)
  have hl := (polynomialDegree.pow_div_dimension 26 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [Real.rpow_one] at hl
  have huu := (hl.const_mul U).eventually_le_const (by simp : U*0<1)
  have hkcast : Tendsto (fun d : ℕ => (K d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp polynomialDegree.tendsto_degree
  have hbase := (tendsto_inv_atTop_zero.comp hkcast).const_mul A
  simp only [Function.comp_def,mul_zero] at hbase
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hbase)
  filter_upwards [huu,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),ha.aspect_range,hc,hv,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hur hcap hg h1 hvar hk hd
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let N := Horizon d
  let k : ℝ := K d
  let u := (d:ℝ)^(1/3:ℝ)
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  let G (j : Fin (N+1)) := sourceMap (horizontalSource c d) (newestRootDepth j.val)
  let z (j : Fin (N+1)) (v : Fin (m d) → Fin d → ℝ) := ∑r,(initialUsedColumnCoordinates (G j) v r)^2
  let μ := gaussianSample d (m d)
  have hd' : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hu1 : 1≤ u := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have hu : 0< u := zero_lt_one.trans_le hu1
  have hu3 : u^3=d := cube_dimension hd
  have hγ : 0≤γ := by dsimp [γ,aspect];positivity
  have hγ' : γ≤1 := by linarith only [hg.2]
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect];ring
  have hm' : m d≤ d^2 := by exact_mod_cast (div_le_one (sq_pos_of_pos hd')).mp (show (m d:ℝ)/(d:ℝ)^2≤1 by linarith only [hcal,hγ'])
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hG := HorizontalSpaceSupport.horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace (activationCoefficients (K d)) D f
    (retained_support_proper _ _ _ _ h1))
  have hi (j : Fin (N+1)) := newest_root_coefficient_energy_all hd hm' hγ hγ' hcal.le f (retained_support_proper _ _ _ _ h1)
    hvar (activationCoefficients (K d)) (activationCoefficients_abs_le _) j.val (D:=D)
  have hz (j : Fin (N+1)) : Integrable (z j) μ := used_source_integrable _ hG _
  have ⟨hD,hN,_,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (N:ℝ)+1≤2*k at hN
  change (V+N+2:ℝ)≤ C*k^2 at hW
  have hZ (j : Fin (N+1)) : (∫v,z j v ∂μ)≤1 := by
    have hj := used_source_energy (D:=D) hd hγ hγ' hcal.le hm' f (retained_support_proper _ _ _ _ h1)
      (retained_support_cost _ _ _ _) hvar (activationCoefficients (K d)) (activationCoefficients_abs_le _) (newestRootDepth j.val)
    apply hj.trans
    simp only [newestRootDepth_cost,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one]
    have hW' (a : ℝ) (hh : a≤2) : 3*((D:ℝ)*(S:ℝ))+1+j.val+a≤ C*k^2 := by
      dsimp only [V] at hW
      push_cast at hW
      linarith only [hh,hW,(by exact_mod_cast (show j.val≤ N by omega) : (j.val:ℝ)≤ N)]
    apply le_trans _ hur
    change _≤ U*(k^26/d)
    calc
      _ ≤ (C*k^2)^2*(2:ℝ)^131*(C*k^2)^10*(15*k)^2*5^2/d := by gcongr <;> apply hW' <;> norm_num
      _ = _ := by dsimp only [U];ring
  let Z (j : Fin (N+1)) (v : Fin (m d) → Fin d → ℝ) := 8*((u⁻¹)^2*rootCoefficientEnergy (G j) v+z j v)
  have hZi (j : Fin (N+1)) : Integrable (Z j) μ := (((hi j).1.const_mul _).add (hz j)).const_mul _
  have hstep (j : Fin (N+1)) : (∫v,Z j v ∂μ)≤ 8*(16*15^2*5^2+1:ℝ)*u*k^2 := by
    change (∫v,8*((u⁻¹)^2*rootCoefficientEnergy (G j) v+z j v) ∂μ)≤_
    have hqi : Integrable (rootCoefficientEnergy (d:=d) (m:=m d) (G j)) μ := (hi j).1
    rw [integral_const_mul,integral_add (hqi.const_mul ((u⁻¹)^2)) (hz j),integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hi j).2 (sq_nonneg _)) (hZ j)) (by norm_num : (0:ℝ)≤8)).trans
    change 8*((u⁻¹)^2*(16*(D+1:ℝ)^2*5^2*d)+1)≤_
    rw [←hu3]
    have he : (u⁻¹)^2*(16*(D+1:ℝ)^2*5^2*u^3)=u*16*(D+1:ℝ)^2*5^2 := by field_simp
    rw [he]
    nlinarith only [one_le_mul_of_one_le_of_one_le hu1 (one_le_pow₀ hk1 (n:=2)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD 2) hu.le]
  have hI : Integrable (E d) μ := integrable_finsetSum _ (fun j _ => hZi j)
  have hE : (∫v,E d v ∂μ)≤ A*u*k^3 := by
    change (∫v,∑j : Fin (N+1),Z j v ∂μ)≤_
    rw [integral_finsetSum _ (fun j _ => hZi j)]
    apply (Finset.sum_le_sum (fun j _ => hstep j)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq
    dsimp only [A];ring
  apply ((hI.div_const (u*k^8)).measure_le_integral (.of_forall (fun v => div_nonneg
    (Finset.sum_nonneg fun j _ => by dsimp only [rootCoefficientEnergy];positivity) (by positivity)))
    (fun v hv => (one_le_div (by positivity)).mpr (le_of_not_ge (show ¬E d v≤ u*k^8 from hv)))).trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hE (by positivity)).trans
  change A*u*k^3/(u*k^8)≤ A*k⁻¹
  have hA : 0≤ A := by dsimp [A];norm_num
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity : 0< u*k^8) (by positivity : 0< k)]
  have hp := pow_le_pow_right₀ hk1 (by decide : 4≤8)
  nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hA hu.le)]

private theorem one_term_le_prefix {f : ℕ → ℝ} (hf : ∀i,0≤ f i) {j L : ℕ} (hj : j≤ L) :
    f j≤∑i : Fin (L+1),f i.val :=
  Finset.single_le_sum (f:=fun i : Fin (L+1) => f i.val) (fun i _ => hf i.val) (Finset.mem_univ ⟨j,by omega⟩)

/-- With high probability every actual unpropagated newest-root forcing matrix
in the original finite prefix has squared Frobenius norm at most d⅓ K⁸. -/
theorem raw_root_forcing_frob_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀j≤ Horizon d,
      frobInner (rootSingleCombinedForcing (horizontalSource c d) v j) (rootSingleCombinedForcing (horizontalSource c d) v j)≤
        (d:ℝ)^(1/3:ℝ)*(K d:ℝ)^8) := by
  have hwindow : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => feedbackWindow (aspect d (m d)) v) :=
    (feedback_source_gates c ha hc hv).mono (.of_forall fun _ _ h => h.1)
  apply ((hwindow.and (tight_radius_good ha)).and (raw_root_coordinate_good c ha hc hv)).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd
  intro v h j hj
  let t := ((d:ℝ)^(1/3:ℝ))⁻¹
  let G (i : ℕ) := sourceMap (horizontalSource c d) (newestRootDepth i)
  let g (i : ℕ) := 8*(t^2*rootCoefficientEnergy (G i) v+
    ∑r,(initialUsedColumnCoordinates (G i) v r)^2)
  have hr : ∀i,|sqRadius (v i)-1|≤ t := h.1.2
  have hw : feedbackWindow (aspect d (m d)) v := h.1.1
  have hb : frobInner (rootSingleCombinedForcing (horizontalSource c d) v j)
      (rootSingleCombinedForcing (horizontalSource c d) v j)≤ g j :=
    newest_root_frob_on_window (Nat.ne_of_gt hd) (horizontalSource c d) v j hg.1 hg.2 hw hr
  have hgn (i : ℕ) : 0≤ g i :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hs : g j≤ rawRootEnergy c d v := one_term_le_prefix hgn hj
  have he : rawRootEnergy c d v≤(d:ℝ)^(1/3:ℝ)*(K d:ℝ)^8 := h.2
  exact le_trans hb (le_trans hs he)

end EllipsoidFitting.Quantitative.polynomialWitness

end
