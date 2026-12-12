import proof.polynomial.vertical.propagated_constraints
import proof.polynomial.vertical.derivative.leading
import proof.polynomial.vertical.projected.tail
import proof.polynomial.vertical.canonical_lift
import proof.polynomial.vertical.secondary.symm
import proof.polynomial.vertical.projected.split

/-!
# Leading

This module collects the following parts, each in its own section:

- `constraints`: Coupled leading terms in the polynomial vertical estimate
- `stem`: Positive-depth leading derivative stems on the polynomial witness scale
- `stem_probability`: All positive-depth leading derivative stems on one original-sample event
-/

/-! ## `constraints` -/

section

/-! # Coupled leading terms in the polynomial vertical estimate -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  RemainingScaffold.VerticalLong.SingleHitDefect MPInsertion.GaussianIBP CompressedLiftGram
  PolynomialDiagonal ProjectedIdentityRotation

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The derivative is reduced to its leading graph. Every observation used in
the inverse image of the fresh collision is omitted from the source measured
by that observation. The two Schur terms use the original sample. -/
noncomputable def verticalLeadingConstraintRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let a := (1-γ)⁻¹
  let p := verticalDiagonalPolynomial (d:=d) γ
  let t := trialWeights v γ p (directSourceWeight H p v)
  verticalTraceFreePart (leadingDerivativeReceiver H v + a • offdiagLift v t -
    a • (coordinateInverse v (signedDeletedCoordinates H (T d)) + restoredTrialDiagonal v γ H +
      propagatedCreationMean H v p • projPerp v (1 : Mat d)))

theorem propagated_sub_leading {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    verticalPropagatedConstraintRemainder v γ H - verticalLeadingConstraintRemainder v γ H =
      verticalTraceFreePart ((derivativeInverseReceiver H v-leadingDerivativeReceiver H v) -
        (1-γ)⁻¹ • (constraintImage v (signedCreatedField H v (T d)) -
          coordinateInverse v (signedDeletedCoordinates H (T d)))) := by
  unfold verticalPropagatedConstraintRemainder verticalLeadingConstraintRemainder
  rw [←verticalTraceFreePart_sub]
  congr 1
  simp only [derivativeInverseReceiver,constraintImage_apply,Matrix.mulVec_sub,Matrix.mulVec_smul,
    map_add,map_sub,map_smul]
  module

theorem propagated_sub_leading_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalPropagatedConstraintRemainder v (aspect d (m d)) (horizontalSource c d) -
        verticalLeadingConstraintRemainder v (aspect d (m d)) (horizontalSource c d)) (44*finiteForcingRadius d)) := by
  have hD : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
    (derivativeInverseReceiver (horizontalSource c d) v-leadingDerivativeReceiver (horizontalSource c d) v)
    (2*finiteForcingRadius d)) := derivative_leading_probability c ha hc hv
  have hE : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
    (constraintImage v (signedCreatedField (horizontalSource c d) v (T d))-
      coordinateInverse v (signedDeletedCoordinates (horizontalSource c d) (T d))) (5*finiteForcingRadius d)) :=
    created_image_deleted_probability c ha hc hv
  apply (hD.and hE).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd v h
  rw [propagated_sub_leading]
  let γ := aspect d (m d)
  have hp : 0<1-γ := by dsimp only [γ]; linarith only [hg.2]
  have hab : |(1-γ)⁻¹|≤4 := by
    rw [abs_of_pos (inv_pos.mpr hp)]
    apply (inv_le_comm₀ hp (by norm_num : (0:ℝ)<4)).mpr
    dsimp only [γ]; linarith only [hg.2]
  have hr : 0≤5*finiteForcingRadius d := by unfold finiteForcingRadius; positivity
  apply (verticalTraceFreePart_qf hd (h.1.sub (h.2.smul ((1-γ)⁻¹)))).mono
  linarith only [mul_le_mul_of_nonneg_right hab hr]

noncomputable def verticalComparisonOfLeadingConstraints {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (verticalLeadingConstraintRemainder v (aspect d (m d)) (horizontalSource c d)) (r d))) :
    VerticalComparison m c := by
  apply verticalComparisonOfPropagatedConstraints c ha hc hv (fun d => 44*finiteForcingRadius d+r d)
    ((finiteForcingRadius_small.const_mul_left 44).add hs)
  apply ((propagated_sub_leading_probability c ha hc hv).and hr).mono
  exact .of_forall fun _ _ h => by simpa only [sub_add_cancel] using h.1.add h.2

/-- The concrete remaining estimate at the fitting sample. -/
theorem positive_of_leading_constraints (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (polynomialWitness.sampleMinus d) → Fin d → ℝ) =>
      QFBound (verticalLeadingConstraintRemainder v (polynomialWitness.aspectMinus d)
        (horizontalSource polynomialWitness.primalCoefficients d)) (r d)))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, m d ≤ d^2/4-polynomialWindowConstant * d ^ (2 - polynomialWindowExponent)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) :=
  positive_of_vertical_estimate (verticalComparisonOfLeadingConstraints _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_primal_variance.mono fun _ h => h.2) r hs hr) m hm

/-- The concrete remaining estimate at the refutation sample. -/
theorem negative_of_leading_constraints (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
      QFBound (verticalLeadingConstraintRemainder v (polynomialWitness.aspectPlus d)
        (horizontalSource polynomialWitness.dualCoefficients d)) (r d)))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, d^2/4+polynomialWindowConstant * d ^ (2 - polynomialWindowExponent) ≤ m d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  negative_of_vertical_estimate (verticalComparisonOfLeadingConstraints _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2) r hs hr) m hm

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `stem` -/

section

/-! # Positive-depth leading derivative stems on the polynomial witness scale -/
open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.DerivativeFourier.Canonical
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport ProperRecursion
  HorizontalMPEvolution InitialRootedWick.SourcePins Quantitative OriginalEstimatesProof Secondary
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.RadialCoefficientTransfer

variable {d m : ℕ}

private noncomputable def stemLinear (v : Fin m → Fin d → ℝ) (n : ℕ) : FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => ∑p : RscLeadRoot τ.toShape,
    termCoeff τ.toShape d m (rscLeadPattern _ p).1 (rscLeadPattern _ p).2 •
      framedWrap v (rscLeadShape τ.toShape p).toFramed n)

private theorem stem_linear (H : FramedCombination) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    rscLeadSequence H v n=stemLinear v n H := by
  simp only [rscLeadSequence,familyWrap,Fintype.sum_sigma,stemLinear,Finsupp.linearCombination_apply,Finsupp.sum]
  rw [←Finset.sum_coe_sort H.support]
  simp only [Finset.smul_sum,smul_smul,rscLeadCoefficient,rscLeadFrame]

theorem stem_integrable (H : FramedCombination) (n : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => ‖rscLeadSequence H v n‖^2) (gaussianSample d m) := by
  apply integrable_polynomial_matrix_norm_pow
  cases n with
  | zero => exact rawLead_family_poly H
  | succ n =>
    intro i j
    simp only [rscLeadSequence,familyWrap,framedWrap,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun u _ => ((FramedShape.stem (n+1) (rscLeadFrame H u)).toShape.matrix_isPolyFn i j).smul _)

private theorem polynomial_operator_energy {d m D : ℕ} {B U : ℝ}
    (F : (Fin m→ Fin d→ℝ)→ FramedCombination →ₗ[ℝ] Mat d) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B)
    (f : DerivationTree →₀ ℝ) (hU : 0≤ U)
    (hI' : ∀j,Integrable (fun v => ‖F v (properHorizontalChain f j)‖^2) (gaussianSample d m))
    (hM' : ∀j,2≤ j → j≤ D → (∫v,‖F v (properHorizontalChain f j)‖^2 ∂gaussianSample d m)≤ U) :
    let H := properHorizontalPolynomial b D f
    (∫v,‖F v H‖^2 ∂gaussianSample d m)≤(D+1:ℝ)^2*B^2*U := by
  intro H
  let μ := gaussianSample d m
  let E := fun j (v : Fin m → Fin d → ℝ) =>
    ‖F v (properHorizontalChain f j)‖^2
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2≤ j.val)
  have hI (j : ℕ) : Integrable (E j) μ := hI' j
  have hM (j : Fin (D+1)) (hj : j ∈ s) : ∫ v,E j.val v ∂μ ≤ U :=
    hM' j.val (Finset.mem_filter.mp hj).2 (by omega)
  have hcard : (s.card:ℝ) ≤ D+1 := by
    exact_mod_cast (by simpa [s] using
      (Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin (D+1))))) : s.card ≤ D+1)
  let bound := fun v : Fin m → Fin d → ℝ => (s.card:ℝ)*∑ j ∈ s, b j.val ^2 * E j.val v
  have hI' : Integrable bound μ := (integrable_finsetSum s (fun j _ => (hI j.val).const_mul _)).const_mul _
  have hlin (v : Fin m → Fin d → ℝ) : F v H = ∑ j ∈ s,b j.val • F v (properHorizontalChain f j.val) := by
    simp only [H,properHorizontalPolynomial,map_sum,map_smul,s]
  apply (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hI' (.of_forall fun v => ?_)).trans
  · dsimp only [bound]
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => (hI j.val).const_mul _)]
    simp_rw [integral_const_mul]
    have hsum : (∑ j ∈ s, b j.val^2 * ∫ v,E j.val v ∂μ) ≤ s.card*(B^2*U) := by
      refine (Finset.sum_le_sum (fun j hj => mul_le_mul
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb j.val) 2)
        (hM j hj) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))).trans_eq ?_
      simp
    calc _ ≤ (s.card:ℝ)*(s.card*(B^2*U)) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ (D+1:ℝ)*((D+1)*(B^2*U)) := by gcongr
      _ = _ := by ring
  · change ‖F v H‖^2≤ bound v
    rw [hlin]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2).trans
    have h := sq_sum_le_card_mul_sum_sq (s:=s) (f:=fun j => ‖b j.val • F v (properHorizontalChain f j.val)‖)
    simpa only [bound,E,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] using h


private theorem stem_interior (n : ℕ) (τ : FramedShape) : (FramedShape.stem n τ).interior=τ.interior+2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FramedShape.stem n τ).interior+2=τ.interior+2*(n+1)
    omega

theorem leading_stem_energy {D S : ℕ} (hd : 0< d) (hm : m≤ d^2) (j : ℕ) (hu : 2*(m:ℝ)/(d:ℝ)^2≤1)
    (b : ℕ→ℝ) {B : ℝ} (hb : ∀j,|b j|≤ B) (f : DerivationTree→₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S) {U : ℝ}
    (hraw : ∀l,2≤ l → l≤ D → (∑k : Fin 4→ Fin 5,∑x : InitialRootedWick.SourcePins.Raw f l d m,rawTerm k x) ≤ U) :
    let H := properHorizontalPolynomial b D f
    let N := 3*(D*S)+6+2*j
    (∫v,‖rscLeadSequence H v (j+1)‖^2 ∂gaussianSample d m)≤
      (D+1:ℝ)^2*B^2*(Real.sqrt (2^45/(d:ℝ))*((32*(N+1:ℝ)^3)^2*Real.sqrt ((d:ℝ)*U))) := by
  intro H N
  simp_rw [stem_linear]
  apply polynomial_operator_energy (fun v => stemLinear v (j+1)) b hb f (by positivity)
    (fun l => by simp_rw [←stem_linear];exact stem_integrable _ _)
  intro l hl hD
  let H := properHorizontalChain f l
  have hp := horizontalSpace_support (properHorizontalChain_mem_horizontalSpace f l hf hl)
  have hv (i : RscLeadIndex H) : (rscLeadFrame H i).toShape.vertexCount≤3*(D*S)+6 := by
    have h₁ := (rscLeadFrame_metadata H hp i).2.2.2
    have h₂ := properHorizontalChain_support_vertexCount f S hs l (by omega) i.1.val i.1.property
    have h₃ := Nat.mul_le_mul_right S hD
    omega
  have hh (i : RscLeadIndex H) : (rscLeadFrame H i).squares+((rscLeadFrame H i).interior+2)≤3*(D*S)+6 := hv i
  have hr (i : RscLeadIndex H) : (FramedShape.stem j (rscLeadFrame H i)).squares≤ N := by
    rw [FramedShape.stem_squares];dsimp only [N];have h:=hh i;omega
  have hc (i : RscLeadIndex H) : (FramedShape.stem j (rscLeadFrame H i)).interior+2≤ N := by
    rw [stem_interior];dsimp only [N];have h:=hh i;omega
  simp_rw [←stem_linear]
  apply (stem_operator_energy hd hm (rscLeadFrame H) (rscLeadCoefficient H d m) j N hr hc).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => frobInner_self_nonneg _)
    (pow_le_one₀ (by positivity : 0≤2*(m:ℝ)/(d:ℝ)^2) hu)).trans (absolute_frob_sqrt_of_budget hl hf (hraw l hl hD))

end EllipsoidFitting.Graph.DerivativeFourier.Canonical

end

/-! ## `stem_probability` -/

section

/-! # All positive-depth leading derivative stems on one original-sample event -/
open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  DerivativeFourier.Canonical InitialSourceDerivative RemainingScaffold.RadialCoefficientTransfer
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private theorem derivative_energy_price {x : ℝ} (hx : 0< x) :
    Real.sqrt (2^45/x)*Real.sqrt (x*(5^4*2*x^(-(1/3):ℝ)))≤2^30/x^(1/6:ℝ) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),div_pow,
    ←Real.rpow_mul_natCast hx.le,Real.rpow_neg hx.le]
  norm_num
  field_simp
  nlinarith only [Real.rpow_pos_of_pos hx (1/3)]

theorem leading_stems_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀j≤ T d+2,‖rscLeadSequence (horizontalSource c d) v (j+1)‖≤1/(K d:ℝ)^5) := by
  let C : ℝ := 45*(polynomialSizeCutoff+1)+10
  let A : ℝ := 15^2*5^2*32^2*(4*C)^6*2^30
  have hlim := (polynomialDegree.pow_div_dimension 25 (t:=1/6) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have he := ENNReal.tendsto_ofReal (hlim.const_mul (4*A))
  simp only [mul_zero,ENNReal.ofReal_zero] at he
  apply feedback_good_of_rate he
  filter_upwards [ha.aspect_range,hc,retained_raw_arity_budget c ha hc hv,feedback_dimensions ha,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    eventually_ge_atTop (1:ℕ)] with d hg hc hraw hm hk hcap hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let L := T d
  let V := 3*(D*S)+1
  let H := horizontalSource c d
  let f := retained (c d) (K d) D S
  let μ := gaussianSample d (m d)
  let E (j : Fin (L+3)) (v : Fin (m d) → Fin d → ℝ) := ‖rscLeadSequence H v (j.val+1)‖^2
  let R := 1/k^5
  have hk1 : 1≤ k := by dsimp [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hR : 0< R := by dsimp [R];positivity
  obtain ⟨hD,hL,hV,hW,_,hW'⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (L:ℝ)+1≤2*k at hL
  change (V+L+4:ℝ)≤ C*k^2 at hW'
  have hi (j : Fin (L+3)) : Integrable (E j) μ := stem_integrable H _
  have hE (j : Fin (L+3)) : (∫v,E j v ∂μ) ≤ A*k^14/(d:ℝ)^(1/6:ℝ) := by
    let N := 3*(D*S)+6+2*j.val
    have hn : (N+1:ℝ)≤4*C*k^2 := by
      have h : N+1≤4*(V+L+4) := by dsimp only [N,V];have := j.isLt;omega
      have hh : (N:ℝ)+1≤4*(V+L+4:ℝ) := by exact_mod_cast h
      linarith only [hh,hW']
    have hγ : 2*(m d:ℝ)/(d:ℝ)^2≤1 := hg.2.trans (by norm_num)
    have h := leading_stem_energy (D:=D) (S:=S) hd hm.2.1 j.val hγ
      (activationCoefficients (K d)) (activationCoefficients_abs_le _) f (retained_support_proper _ _ _ _ hc)
      (retained_support_cost _ _ _ _) hraw
    apply h.trans
    change (D+1:ℝ)^2*5^2*(Real.sqrt (2^45/(d:ℝ))*((32*(N+1:ℝ)^3)^2*Real.sqrt ((d:ℝ)*(5^4*2*(d:ℝ)^(-(1/3):ℝ))))) ≤ _
    calc _ = (D+1:ℝ)^2*5^2*(32*(N+1:ℝ)^3)^2*
              (Real.sqrt (2^45/(d:ℝ))*Real.sqrt ((d:ℝ)*(5^4*2*(d:ℝ)^(-(1/3):ℝ)))) := by ring
         _ ≤ (15*k)^2*5^2*(32*(4*C*k^2)^3)^2*(2^30/(d:ℝ)^(1/6:ℝ)) := by
              gcongr
              exact derivative_energy_price hd0
         _ = _ := by dsimp only [A];ring
  let U (v : Fin (m d) → Fin d → ℝ) := ∑j : Fin (L+3),E j v
  have hI : Integrable U μ := integrable_finsetSum _ (fun j _ => hi j)
  have hsum : (∫v,U v ∂μ)≤4*k*(A*k^14/(d:ℝ)^(1/6:ℝ)) := by
    rw [show (∫v,U v ∂μ)=_ from integral_finsetSum _ (fun j _ => hi j)]
    apply (Finset.sum_le_sum (fun j _ => hE j)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk1,hL]) (by dsimp only [A,C];positivity)
  apply ((hI.div_const (R^2)).measure_le_integral (.of_forall fun v =>
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg R)) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hsum (sq_nonneg _)).trans_eq
    change 4*k*(A*k^14/(d:ℝ)^(1/6:ℝ))/(1/k^5)^2=4*A*(k^25/(d:ℝ)^(1/6:ℝ))
    field_simp
  · intro v hv
    apply (one_le_div (sq_pos_of_pos hR)).mpr
    by_contra! h
    apply hv
    intro j hj
    let i : Fin (L+3) := ⟨j,by change j≤ L+2 at hj;omega⟩
    apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
    exact (Finset.single_le_sum (f:=fun j => E j v) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h.le

end EllipsoidFitting.Quantitative.polynomialWitness

end
