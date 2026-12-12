import graph.polynomial.vertical.centered_pair_energy
import proof.polynomial.vertical.column.centered
import proof.polynomial.vertical.column.pin_modes

/-!
# Hessian energy

This module collects the following parts, each in its own section:

- `bias_switch`: A common inverse receiver for every conditional source-pin mean
- `hessian_energy`: Two differentiated physical columns of the actual horizontal measurement
-/

/-! ## `bias_switch` -/

section

/-! # A common inverse receiver for every conditional source-pin mean -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport
  GaussianLinearHilbertMoment CompressedLiftGram CompressedLiftGram.PolynomialDiagonal MPInverse RadialGaussianStein
local notation "K" => polynomialDegree

noncomputable def commonInversePinMean {m d : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  let Z := erasePhysicalPair v i i
  let C := pinCoefficientMatrix H Z i
  (2*(d:ℝ)⁻¹^2)*∑r,((offdiagGram v)⁻¹ *ᵥ fun s => C s r) r

private theorem receiver_test_good {M : ℕ → ℕ}
    (C : (d : ℕ) → Fin d → (Fin (M d) → Fin d → ℝ) → Mat (M d))
    (hC : ∀d i s r,Measurable (fun Z => C d i Z s r)) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let Z := erasePhysicalPair v i i
      let T := receiverTensor Z (offdiagGram Z)⁻¹ (C d i Z)
      hilbertEnergy T (fun r => v r i)≤(d:ℝ)^(-(3/4):ℝ)*(1+coefficientEnergy T)) := by
  have hl := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul ((16:ℝ)^8)
  apply feedback_good_of_rate (by simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hl)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  let T := fun (i : Fin d) (Z : Fin (M d) → Fin d → ℝ) => receiverTensor Z (offdiagGram Z)⁻¹ (C d i Z)
  have hT (i r j) : Measurable (fun Z => T i Z r j) :=
    tensor_measurable _ _ _ (fun _ _ => by fun_prop) RadialRowDecoupling.measurable_split_offdiagGram_inv_entry (hC d i) _ _
  simpa only [div_eq_mul_inv] using simultaneous_erased_linear_test_failure hd T hT

private theorem trace_switch_rate : ∀ᶠ d : ℕ in atTop,
    (2*(d:ℝ)⁻¹^2)*(2*(300*(d:ℝ)^(5/8:ℝ))*(1000*(d:ℝ)^(9/8:ℝ)*(K d:ℝ)^7))≤(d:ℝ)^(-(1/8):ℝ) := by
  have hl := (polynomialDegree.pow_div_dimension 7 (t:=1/8) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  filter_upwards [hl.eventually_le_const (by norm_num : (0:ℝ)<1/1200000),eventually_ge_atTop (1:ℕ)] with d h hd
  have hx : (0:ℝ)< d := Nat.cast_pos.mpr hd
  change (K d:ℝ)^7/(d:ℝ)^(1/8:ℝ)≤1/1200000 at h
  rw [div_eq_mul_inv] at h
  have h2 : (d:ℝ)⁻¹^2=(d:ℝ)^(-2:ℝ) := by rw [Real.rpow_neg hx.le,Real.rpow_two,inv_pow]
  have he : ((d:ℝ)⁻¹^2*(d:ℝ)^(5/8:ℝ)*(d:ℝ)^(9/8:ℝ))*(d:ℝ)^(1/8:ℝ)=((d:ℝ)^(1/8:ℝ))⁻¹ := by
    rw [h2,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_neg hx.le];norm_num
  rw [Real.rpow_neg hx.le,←one_div ((d:ℝ)^(1/8:ℝ)),le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
  nlinarith only [h,congrArg (fun t : ℝ => t*(K d:ℝ)^7) he]

private theorem test_sqrt_bound {d : ℕ} (hd : 1≤ d) (n : ℕ) (s : ℝ) (h : -(3/4:ℝ)+(n:ℝ)=2*s)
    {T B u : ℝ} (ht : T≤(d:ℝ)^(-(3/4):ℝ)*(B^2*((d:ℝ)^n*u^2))) (hB : 0≤ B) (hu : 0≤ u) :
    Real.sqrt T≤ B*(d:ℝ)^s*u := by
  have hx : (0:ℝ)< d := Nat.cast_pos.mpr hd
  apply Real.sqrt_le_iff.mpr ⟨by positivity,ht.trans_eq ?_⟩
  have he : (d:ℝ)^(-(3/4):ℝ)*(d:ℝ)^n=((d:ℝ)^s)^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_add hx,h,←Real.rpow_mul_natCast hx.le]
    congr 1;ring
  linear_combination B^2*u^2*he

theorem horizontal_common_inverse_pin_bias_good {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hdel : DeletedColumnWindow M)
    (hc : ∀ᶠ d in atTop,c d 1=0) (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let H := horizontalSource c d
      let Z := erasePhysicalPair v i i
      |commonInversePinMean H v i-deletedConditionalPinMean H Z i|≤(d:ℝ)^(-(1/8):ℝ)) := by
  let C := fun (d : ℕ) (i : Fin d) (Z : Fin (M d) → Fin d → ℝ) => pinCoefficientMatrix (horizontalSource c d) Z i
  have hC := receiver_test_good C (fun d i => measurable_pinCoefficientMatrix _ i)
  have hI := receiver_test_good (M:=M) (fun _ _ _ => 1) (fun _ _ _ _ => measurable_const)
  apply (((hI.and hC).and (horizontal_conditional_energy_good c ha hc hv)).and
    ((hdel.and (tight_radius_good ha)).and (feedback_source_gates c ha hc hv))).mono
  filter_upwards [eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    ha.aspect_range,feedback_dimensions ha,hc,trace_switch_rate] with d hd hk hg hm h1 hrate v ev i
  let H := horizontalSource c d
  let Z := erasePhysicalPair v i i
  let A := (offdiagGram Z)⁻¹
  let Q := C d i Z
  let x := fun r => v r i
  have hdz : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hA : ‖A‖≤200 := (ev.2.1.1 i).2.1
  have hZ : rowEnergiesWithin Z 2 := by
    intro r
    calc
      _ ≤ sqRadius (v r) := by
        apply Finset.sum_le_sum;intro j _
        by_cases hj : j=i <;> simp [Z,erasePhysicalPair,hj,sq_nonneg]
      _ ≤ 2 := by
        have hh := (abs_le.mp (ev.2.1.2 r)).2
        have hz : 1≤(d:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
        linarith only [hh,inv_le_one_of_one_le₀ hz]
  have hT (R : Mat (M d)) : coefficientEnergy (receiverTensor Z A R)≤80000*receiverMass R := by
    apply (receiverTensor_energy Z A R hZ).trans
    have hR : 0≤ receiverMass R := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hR
    have hsq := pow_le_pow_left₀ (norm_nonneg A) hA 2
    linarith only [hsq]
  have hI' : 1+coefficientEnergy (receiverTensor Z A 1)≤300^2*((d:ℝ)^2*1^2) := by
    have hle := hT 1
    rw [receiverMass_one] at hle
    have hm' : (M d:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm.2.1
    have hlow : 1≤(d:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hd)
    linarith only [hle,hm',hlow]
  have hJ := (ev.1.1.1 i).trans (mul_le_mul_of_nonneg_left hI' (by positivity))
  have hsI : Real.sqrt (hilbertEnergy (receiverTensor Z A 1) x)≤300*(d:ℝ)^(5/8:ℝ) := by
    simpa only [mul_one] using test_sqrt_bound hd 2 (5/8) (by norm_num) hJ (by norm_num) (by norm_num)
  have hreg : ∀τ∈H.support,τ.RegularColumns := fun τ hτ => InitialRootedWick.horizontal_source_regularColumns
    (horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)) τ hτ)
  let : Nonempty (Fin (M d)) := ⟨⟨0,hm.2.2⟩⟩
  have hE := ev.1.2 i (1:Mat (M d))
  simp only [one_mulVec,norm_one,one_pow,mul_one] at hE
  have hQ := (coefficient_energy_of_restored_mean H hreg Z i).trans hE
  change 2*(d:ℝ)⁻¹^2*receiverMass Q≤10*((d:ℝ)*(K d:ℝ)^14) at hQ
  have hQ' : receiverMass Q≤5*((d:ℝ)^3*(K d:ℝ)^14) := by
    have hh := mul_le_mul_of_nonneg_left hQ (sq_nonneg (d:ℝ))
    have he : (d:ℝ)^2*((2*(d:ℝ)⁻¹^2)*receiverMass Q)=2*receiverMass Q := by field_simp
    rw [he] at hh
    linarith only [hh]
  have hU : 1+coefficientEnergy (receiverTensor Z A Q)≤1000^2*((d:ℝ)^3*((K d:ℝ)^7)^2) := by
    have hk' : (1:ℝ)≤ K d := by exact_mod_cast hk
    have hlow : 1≤(d:ℝ)^3*(K d:ℝ)^14 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hd)) (one_le_pow₀ hk')
    linarith only [hT Q,hQ',hlow]
  have hJ' := (ev.1.1.2 i).trans (mul_le_mul_of_nonneg_left hU (by positivity))
  have hsC : Real.sqrt (hilbertEnergy (receiverTensor Z A Q) x)≤1000*(d:ℝ)^(9/8:ℝ)*(K d:ℝ)^7 :=
    test_sqrt_bound hd 3 (9/8) (by norm_num) hJ' (by norm_num) (by positivity)
  have htr := trace_update_bound (offdiagGram v) (offdiagGram Z) Z x Q
    (isUnit_det_of_mp_window hg.1 hg.2 ev.2.2.1) (ev.2.1.1 i).1 (offdiagGram_posSemidef Z)
    (offdiagGram_isSymm v) (offdiagGram_eq_singleColumn_update v i)
  have he : deletedConditionalPinMean H Z i=(2*(d:ℝ)⁻¹^2)*∑r,(A *ᵥ (fun s => Q s r)) r := by
    unfold deletedConditionalPinMean deletedConditionalWeight
    congr 1
    apply Finset.sum_congr rfl;intro r _
    rw [←Pi.sub_apply,←mulVec_sub]
    rfl
  change |commonInversePinMean H v i-deletedConditionalPinMean H Z i|≤_
  rw [he,show commonInversePinMean H v i=(2*(d:ℝ)⁻¹^2)*∑r,((offdiagGram v)⁻¹ *ᵥ fun s => Q s r) r by rfl,←mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0≤2*(d:ℝ)⁻¹^2)]
  apply (mul_le_mul_of_nonneg_left htr (by positivity)).trans (le_trans _ hrate)
  gcongr

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `hessian_energy` -/

section

/-! # Two differentiated physical columns of the actual horizontal measurement -/
open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP DoubleHitMoments VerticalLongFiniteCoefficients
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.InitialUsedColumn HomogeneousSourceSlices HorizontalSpaceSupport
  VerticalTailVariance FreshBoundaryCovariance
variable {d m : ℕ}

theorem measured_input_hessian_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1)
    (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (p : Option ℕ) (hp : sourceDepthCost p≤ T+1) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    fieldEnergy (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap H p)))) ≤
      (V+1:ℝ)^2*(32768*(d:ℝ)^3*(4*(V+T+2:ℝ))^4*(D+1:ℝ)^2*B^2) := by
  intro H V
  let M := 32768*(d:ℝ)^3*(4*(V+T+2:ℝ))^4*(D+1:ℝ)^2*B^2
  let A := fun X : FramedCombination => gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap X p)))
  have hH := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hsli (n : Fin (V+1)) : fieldEnergy (A (framedSquareSlice H n.val))≤ M := by
    let X := framedSquareSlice H n.val
    let Y := sourceMap X p
    let K := framedPolynomial d m Y
    let N := 4*(n.val+sourceDepthCost p)
    have hsrc : fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) ≤ 2*(D+1:ℝ)^2*B^2*d := by
      have he := weighted_level_energy (D:=D) hd hg hu hcal f hf hm b hb p
        (fun τ => if τ.squares=n.val then (1:ℝ) else 0) (by norm_num : (0:ℝ)≤1)
        (by intro i hi a;split <;> norm_num)
      change (∫v : Fin m → Fin d → ℝ,MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)) ∂gaussianSample d m) ≤ _
      simpa only [K,X,Y,hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type,framedPolynomial_eval,
        frobInner_eq_sum,pow_two,map_mul,source_slice_level,one_mul,mul_one] using he
    have hr := sourceMap_degreeFourRows X (fun τ hτ => hH τ (framedSquareSlice_support_subset H n.val hτ)) p
    have hh := (measured_input_slice_derivatives hd hm' Y hr N (sourceMap_squareSlice_chaos H hH n.val p)).2.2.1
    apply hh.trans ((mul_le_mul_of_nonneg_left hsrc (by positivity)).trans ?_)
    have hn : (N+3:ℝ)≤4*(V+T+2:ℝ) := by
      exact_mod_cast (show N+3≤4*(V+T+2) by dsimp only [N];omega)
    calc _ ≤ (16384*(d:ℝ)^2*(4*(V+T+2:ℝ))^4)*(2*(D+1:ℝ)^2*B^2*d) := by gcongr
         _ = M := by dsimp only [M];ring
  have hsum : A H=fun x => ∑n : Fin (V+1),A (framedSquareSlice H n.val) x := by
    funext x
    have h := sum_framedSquareSlice H V hV
    rw [Fin.sum_univ_eq_sum_range (fun n => A (framedSquareSlice H n) x)]
    rw [←h] at ⊢
    conv_rhs => rw [h]
    simp only [A,gradientFamily,measuredInputRow,sourceMap,Finsupp.mapDomain_finsetSum,framedPolynomial,map_sum]
  change fieldEnergy (A H)≤_
  rw [hsum]
  apply (fieldEnergy_sum (fun n : Fin (V+1) => A (framedSquareSlice H n))).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => hsli n)) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,M]
  ring

theorem measured_input_third_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1)
    (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (p : Option ℕ) (hp : sourceDepthCost p≤ T+1) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    fieldEnergy (gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap H p))))) ≤
      (V+1:ℝ)^2*(131072*(d:ℝ)^4*(4*(V+T+2:ℝ))^5*(D+1:ℝ)^2*B^2) := by
  intro H V
  let M := 131072*(d:ℝ)^4*(4*(V+T+2:ℝ))^5*(D+1:ℝ)^2*B^2
  let A := fun X : FramedCombination => gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap X p))))
  have hH := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hsli (n : Fin (V+1)) : fieldEnergy (A (framedSquareSlice H n.val))≤ M := by
    let X := framedSquareSlice H n.val
    let Y := sourceMap X p
    let K := framedPolynomial d m Y
    let N := 4*(n.val+sourceDepthCost p)
    have hsrc : fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) ≤ 2*(D+1:ℝ)^2*B^2*d := by
      have he := weighted_level_energy (D:=D) hd hg hu hcal f hf hm b hb p
        (fun τ => if τ.squares=n.val then (1:ℝ) else 0) (by norm_num : (0:ℝ)≤1)
        (by intro i hi a;split <;> norm_num)
      change (∫v : Fin m → Fin d → ℝ,MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)) ∂gaussianSample d m) ≤ _
      simpa only [K,X,Y,hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type,framedPolynomial_eval,
        frobInner_eq_sum,pow_two,map_mul,source_slice_level,one_mul,mul_one] using he
    have hr := sourceMap_degreeFourRows X (fun τ hτ => hH τ (framedSquareSlice_support_subset H n.val hτ)) p
    have hh := (measured_input_slice_derivatives hd hm' Y hr N (sourceMap_squareSlice_chaos H hH n.val p)).2.2.2
    apply hh.trans ((mul_le_mul_of_nonneg_left hsrc (by positivity)).trans ?_)
    have hn : (N+3:ℝ)≤4*(V+T+2:ℝ) := by
      exact_mod_cast (show N+3≤4*(V+T+2) by dsimp only [N];omega)
    calc _ ≤ (65536*(d:ℝ)^3*(4*(V+T+2:ℝ))^5)*(2*(D+1:ℝ)^2*B^2*d) := by gcongr
         _ = M := by dsimp only [M];ring
  have hsum : A H=fun x => ∑n : Fin (V+1),A (framedSquareSlice H n.val) x := by
    funext x
    have h := sum_framedSquareSlice H V hV
    rw [Fin.sum_univ_eq_sum_range (fun n => A (framedSquareSlice H n) x)]
    rw [←h] at ⊢
    conv_rhs => rw [h]
    simp only [A,gradientFamily,measuredInputRow,sourceMap,Finsupp.mapDomain_finsetSum,framedPolynomial,map_sum]
  change fieldEnergy (A H)≤_
  rw [hsum]
  apply (fieldEnergy_sum (fun n : Fin (V+1) => A (framedSquareSlice H n))).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => hsli n)) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,M]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

open Filter Topology
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof
  DoubleHitMoments HorizontalSpaceSupport GaussianPolynomialEnergy VerticalLongNormalOccupied VerticalLongFiniteCoefficients
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal RemainingScaffold.VerticalLong.SingleHitDefect
  RemainingScaffold.InitialUsedColumn
local notation "K" => polynomialDegree

theorem horizontal_measured_hessian_energy {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃ A : ℝ,0≤ A ∧ ∀ᶠ d in atTop,
      fieldEnergy (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=M d) (horizontalSource c d))))≤
        A*(d:ℝ)^3*(K d:ℝ)^14 := by
  let C := 45*(polynomialSizeCutoff+1)+10
  let A := (C:ℝ)^2*32768*(4*C)^4*15^2*5^2
  refine ⟨A,by norm_num [A,C,polynomialSizeCutoff],?_⟩
  filter_upwards [ha.aspect_range,feedback_dimensions ha,hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d hg hm h1 hvar hk hd
  let γ := aspect d (M d)
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let f := retained (c d) (K d) D S
  let H := horizontalSource c d
  let μ := gaussianSample d (M d)
  let k : ℝ := K d
  have hd0 : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hk0 : 0< k := Nat.cast_pos.mpr hk
  have hcal : (M d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp only [γ,aspect];apply le_of_eq;ring
  obtain ⟨hD,_,hV,hW,_,_⟩ := coordinate_witness_dimensions hk (Nat.zero_le (K d))
  change (D:ℝ)+1≤15*k at hD
  change (V:ℝ)+1≤ C*k^2 at hV
  simp only [Nat.cast_zero] at hW
  change (V:ℝ)+0+2≤ C*k^2 at hW
  have hC : 0≤ C := nonneg_of_mul_nonneg_left ((by positivity : 0≤(V:ℝ)+1).trans hV) (pow_pos hk0 2)
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hE := measured_input_hessian_energy (D:=D) hd hm.2.1 (le_trans (by norm_num) hg.1) (hg.2.trans (by norm_num))
    hcal f (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hvar (activationCoefficients (K d)) (activationCoefficients_abs_le _)
    none (T:=0) (by decide)
  change fieldEnergy (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=M d) (sourceMap H none))))≤_ at hE
  rw [sourceMap_none] at hE
  simp only [Nat.cast_zero] at hE
  apply hE.trans
  change (V+1:ℝ)^2*(32768*(d:ℝ)^3*(4*(V+0+2:ℝ))^4*(D+1:ℝ)^2*5^2)≤ A*(d:ℝ)^3*k^14
  calc
    _ ≤ (C*k^2)^2*(32768*(d:ℝ)^3*(4*(C*k^2))^4*(15*k)^2*5^2) := by gcongr
    _ = _ := by dsimp only [A];ring

theorem horizontal_measured_third_energy {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃ A : ℝ,0≤ A ∧ ∀ᶠ d in atTop,
      fieldEnergy (gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=M d) (horizontalSource c d)))))≤
        A*(d:ℝ)^4*(K d:ℝ)^16 := by
  let C := 45*(polynomialSizeCutoff+1)+10
  let A := (C:ℝ)^2*131072*(4*C)^5*15^2*5^2
  refine ⟨A,by norm_num [A,C,polynomialSizeCutoff],?_⟩
  filter_upwards [ha.aspect_range,feedback_dimensions ha,hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d hg hm h1 hvar hk hd
  let γ := aspect d (M d)
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let f := retained (c d) (K d) D S
  let H := horizontalSource c d
  let μ := gaussianSample d (M d)
  let k : ℝ := K d
  have hd0 : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hk0 : 0< k := Nat.cast_pos.mpr hk
  have hcal : (M d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp only [γ,aspect];apply le_of_eq;ring
  obtain ⟨hD,_,hV,hW,_,_⟩ := coordinate_witness_dimensions hk (Nat.zero_le (K d))
  change (D:ℝ)+1≤15*k at hD
  change (V:ℝ)+1≤ C*k^2 at hV
  simp only [Nat.cast_zero] at hW
  change (V:ℝ)+0+2≤ C*k^2 at hW
  have hC : 0≤ C := nonneg_of_mul_nonneg_left ((by positivity : 0≤(V:ℝ)+1).trans hV) (pow_pos hk0 2)
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hE := measured_input_third_energy (D:=D) hd hm.2.1 (le_trans (by norm_num) hg.1) (hg.2.trans (by norm_num))
    hcal f (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hvar (activationCoefficients (K d)) (activationCoefficients_abs_le _)
    none (T:=0) (by decide)
  change fieldEnergy (gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=M d) (sourceMap H none)))))≤_ at hE
  rw [sourceMap_none] at hE
  simp only [Nat.cast_zero] at hE
  apply hE.trans
  change (V+1:ℝ)^2*(131072*(d:ℝ)^4*(4*(V+0+2:ℝ))^5*(D+1:ℝ)^2*5^2)≤ A*(d:ℝ)^4*k^16
  calc
    _ ≤ (C*k^2)^2*(131072*(d:ℝ)^4*(4*(C*k^2))^5*(15*k)^2*5^2) := by gcongr
    _ = _ := by dsimp only [A];ring

end EllipsoidFitting.Quantitative.polynomialWitness

end
