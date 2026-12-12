import proof.polynomial.vertical.secondary.polynomial

/-!
# Symm

This module collects the following parts, each in its own section:

- `probability`: The actual first Jacobi residual at either calibrated polynomial sample
- `symm`: Frobenius contraction of the symmetric part of a framed family
-/

/-! ## `probability` -/

section

/-! # The actual first Jacobi residual at either calibrated polynomial sample -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph InitialSourceDerivative ProperRecursion OriginalEstimatesProof
  DerivativeFourier.Secondary RemainingScaffold.RadialCoefficientTransfer

local notation "K" => polynomialDegree

theorem secondary_price {d N : ℕ} (hd : 1≤(d:ℝ)) (hN : 1≤(N:ℝ))
    (hp : (N:ℝ)^6≤8^6*((d:ℝ)^(1/12:ℝ))) :
    let L := 2*(64^2*256*10^4*(N:ℝ)^6/d)+2*(13*(N:ℝ)/d)^2
    L*(1+(d:ℝ)*(5^4*2*(d:ℝ)^(-(1/3):ℝ))) ≤
      ((2*64^2*256*10^4+338)*8^6*1251:ℝ)/(d:ℝ)^(1/4:ℝ) := by
  let C : ℝ := 2*64^2*256*10^4+338
  have hd0 := zero_lt_one.trans_le hd
  have hsq : (13*(N:ℝ)/d)^2≤169*(N:ℝ)^6/d := by
    rw [div_pow,mul_pow]
    calc _ ≤ 169*(N:ℝ)^6/(d:ℝ)^2 := by
                norm_num
                gcongr
                norm_num
              _ ≤ _ := by
                apply div_le_div_of_nonneg_left (by positivity) hd0
                exact le_self_pow₀ hd (by decide : 2≠0)
  have hL : 2*(64^2*256*10^4*(N:ℝ)^6/d)+2*(13*(N:ℝ)/d)^2≤ C*(N:ℝ)^6/d := by
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ)≤2))).trans_eq
    dsimp only [C]
    ring
  have he : (d:ℝ)*(d:ℝ)^(-(1/3):ℝ)=(d:ℝ)^(2/3:ℝ) := by
    nth_rw 1 [←Real.rpow_one (d:ℝ)]
    rw [←Real.rpow_add hd0]
    norm_num
  have h1 : 1≤(d:ℝ)^(2/3:ℝ) := Real.one_le_rpow hd (by norm_num)
  have hR : 1+(d:ℝ)*(5^4*2*(d:ℝ)^(-(1/3):ℝ))≤1251*(d:ℝ)^(2/3:ℝ) := by
    linarith only [he,h1]
  have hEq : (d:ℝ)^(1/12:ℝ)*(d:ℝ)^(2/3:ℝ)*(d:ℝ)^(1/4:ℝ)=d := by
    rw [←Real.rpow_add hd0,←Real.rpow_add hd0]
    norm_num
  apply (mul_le_mul hL hR (by positivity) (by dsimp only [C];positivity)).trans
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (by dsimp only [C];norm_num)) hd0.le) (by positivity : 0≤1251*(d:ℝ)^(2/3:ℝ))).trans_eq
  change C*(8^6*(d:ℝ)^(1/12:ℝ))/d*(1251*(d:ℝ)^(2/3:ℝ))=C*8^6*1251/(d:ℝ)^(1/4:ℝ)
  field_simp
  dsimp only [C]
  nlinarith only [hEq]

theorem leading_root_residual_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) {α : ℝ} (hα : 0<α) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      let Y := JacobiKernel.mpResidual v (aspect d (m d)) (rscLeadSequence (horizontalSource c d) v) 0
      frobInner Y Y≤(α*finiteForcingRadius d)^2) := by
  let A : ℝ := (2*64^2*256*10^4+338)*8^6*1251
  let C : ℝ := 15^2*5^2*A/α^2
  have hlim := (polynomialDegree.pow_div_dimension 10 (t:=1/4) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have he := ENNReal.tendsto_ofReal (hlim.const_mul C)
  simp only [mul_zero,ENNReal.ofReal_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _=>zero_le)
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha.aspect_range,hc,retained_raw_arity_budget c ha hc hv,horizontalProfileVolume_bound,
    hlarge.eventually_ge_atTop 2400,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1]
    with d hg hc hraw hvol hl hd hk
  let k : ℝ := K d
  let γ := aspect d (m d)
  let V := horizontalProfileVolume d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let N := 2*V+6
  let H := horizontalSource c d
  let μ := gaussianSample d (m d)
  let E := fun (v : Fin (m d)→ Fin d→ℝ) => frobInner (residualLinear v γ H) (residualLinear v γ H)
  let r := α*finiteForcingRadius d
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hk1 : 1≤ k := by dsimp [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  have hr : 0< r := by change 0<α*(1/k^4);positivity
  have hV : 1≤ V := by dsimp [V,horizontalProfileVolume];omega
  have hNreal : (N:ℝ)≤8*(d:ℝ)^(1/100:ℝ) := (show (N:ℝ)≤8*V by exact_mod_cast (by dsimp [N];omega : N≤8*V)).trans
    (mul_le_mul_of_nonneg_left hvol (by norm_num))
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (by dsimp [N];omega : 1≤ N)
  have hl' : 300*(N:ℝ)≤ d := by
    have hb := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/100:ℝ)≤1/2)
    have he : (d:ℝ)^(1/2:ℝ)*(d:ℝ)^(1/2:ℝ)=d := by rw [←Real.rpow_add hd0];norm_num
    change 2400≤(d:ℝ)^(1/2:ℝ) at hl
    linarith only [hNreal,hb,he,mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hd0.le (1/2))]
  have hsize : 3*(D*S)+6≤ N := by
    have h := Nat.mul_le_mul_left S (Nat.le_succ_of_le (polynomialEscapeLength_ge K d))
    change 3*(D*S)+6≤2*(2*S*(polynomialEscapeLength K d+1)+1)+6
    rw [Nat.mul_comm D S,Nat.mul_assoc 2 S]
    change S*D≤ S*(polynomialEscapeLength K d+1) at h
    omega
  have hm : m d≤ d^2 := by
    have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
    exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
  have hcal : (m d:ℝ)=γ/2*(d:ℝ)^2 := by dsimp [γ,aspect];field_simp
  have hM := polynomial_residual_energy hd hm hg.1 hcal hl' (activationCoefficients (K d))
    (activationCoefficients_abs_le _) (retained (c d) (K d) D S) (retained_support_proper _ _ _ _ hc)
    (retained_support_cost _ _ _ _) hsize (by positivity) hraw
  have hp : (N:ℝ)^6 ≤ 8^6*(d:ℝ)^(1/12:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hNreal 6).trans
    rw [mul_pow,←Real.rpow_mul_natCast hd0.le]
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) (by norm_num)
  have hD : (D:ℝ)+1≤15*k := by dsimp [D,k];push_cast;change 12*k+2+1≤_;linarith only [hk1]
  have hM' : (∫v,E v ∂μ)≤(15*k)^2*5^2*(A/(d:ℝ)^(1/4:ℝ)) :=
    hM.trans (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 2) (by norm_num))
      (secondary_price hd1 hN1 hp) (by positivity) (by positivity))
  have hbad := ((residual_integrable (d:=d) (m:=m d) H γ).div_const (r^2)).measure_le_integral
    (.of_forall fun _=>div_nonneg (frobInner_self_nonneg _) (sq_nonneg r))
    (s:={v | r^2< E v}) (fun v h=>(le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa using h.le))
  apply le_trans (b:=μ {v | r^2< E v}) ?_ (hbad.trans (ENNReal.ofReal_le_ofReal ?_))
  · apply measure_mono
    intro v h
    change r^2< E v
    dsimp only [E]
    simp_rw [←residual_linear]
    exact lt_of_not_ge h
  · rw [integral_div]
    apply (div_le_div_of_nonneg_right hM' (sq_nonneg r)).trans_eq
    change (15*k)^2*5^2*(A/(d:ℝ)^(1/4:ℝ))/(α*(1/k^4))^2=C*(k^10/(d:ℝ)^(1/4:ℝ))
    dsimp only [C]
    field_simp

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `symm` -/

section

/-! # Frobenius contraction of the symmetric part of a framed family -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
variable {d m : ℕ}

noncomputable def matrixSymmetricPart : Mat d →ₗ[ℝ] Mat d where
  toFun A := (1/2:ℝ) • (A + Aᵀ)
  map_add' A B := by ext i j; simp [Matrix.transpose_apply]; ring
  map_smul' a A := by ext i j; simp [Matrix.transpose_apply]; ring

theorem symmetricPart_frob_le (A : Mat d) :
    frobInner (matrixSymmetricPart A) (matrixSymmetricPart A) ≤ frobInner A A := by
  have h : ∑ i, ∑ j, A j i * A j i = ∑ i, ∑ j, A i j * A i j := Finset.sum_comm
  simp only [matrixSymmetricPart,LinearMap.coe_mk,AddHom.coe_mk,frobInner_eq_sum,Matrix.smul_apply,
    Matrix.add_apply,Matrix.transpose_apply,smul_eq_mul]
  calc
    _ ≤ (1/2:ℝ)*(∑i,∑j,A i j*A i j)+(1/2:ℝ)*(∑i,∑j,A j i*A j i) := by
      simp only [Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by nlinarith only [sq_nonneg (A i j-A j i)]
    _ = _ := by rw [h];ring

theorem symmetricPart_poly (X : (Fin m→ Fin d→ℝ)→ Mat d)
    (hp : ∀i j, IsPolyFn (fun v=>X v i j)) (i j : Fin d) :
    IsPolyFn (fun v=> matrixSymmetricPart (X v) i j) :=
  ((hp i j).add (hp j i)).smul _

theorem symmetricPart_integral_le (X : (Fin m→ Fin d→ℝ)→ Mat d)
    (hp : ∀i j, IsPolyFn (fun v=>X v i j)) :
    (∫v,frobInner (matrixSymmetricPart (X v)) (matrixSymmetricPart (X v)) ∂gaussianSample d m) ≤
      ∫v,frobInner (X v) (X v) ∂gaussianSample d m :=
  integral_mono_of_nonneg (.of_forall fun _=>frobInner_self_nonneg _) (integrable_frob hp)
    (.of_forall fun v=>symmetricPart_frob_le (X v))

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end
