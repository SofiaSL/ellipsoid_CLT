import proof.polynomial.vertical.secondary.free
import proof.polynomial.vertical.secondary.symm
import proof.polynomial.vertical.leading

/-! # Simultaneous Frobenius bounds for every rooted residual and both logarithmic tails -/
open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof DerivativeFourier.Secondary
  RemainingScaffold.RadialCoefficientTransfer InitialSourceDerivative
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

theorem tail_price {d s : ℕ} {γ : ℝ} (hd : 1≤ d) (hg : 0≤γ) (hu : γ≤3/4) (hs : T d ≤ s) :
    γ^s≤1/(d:ℝ) := by
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hl := (Nat.le_ceil (1280*Real.log (d:ℝ))).trans (Nat.cast_le.mpr hs)
  have hh : Real.log (3/4:ℝ)≤ -(1/4) := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)]
  apply (pow_le_pow_left₀ hg hu s).trans
  rw [one_div,←Real.rpow_neg_one,←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3/4),
    Real.rpow_def_of_pos hd0]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) s),hl,Real.log_nonneg hd1]

abbrev ResidualIndex (L : ℕ) := Option (Fin L) ⊕ Bool
noncomputable def residualTest {d m : ℕ} (H : FramedCombination) (γ : ℝ) (L : ℕ)
    (v : Fin m→ Fin d→ℝ) : ResidualIndex L → Mat d
  | .inl none => residualLinear v γ H
  | .inl (some j) => laterLinear v γ j H
  | .inr false => stemLinear v L H
  | .inr true => stemLinear v (L+1) H

set_option maxHeartbeats 2500000 in
theorem leading_residuals_and_tails_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => ∀i : ResidualIndex (T d),
      let F := residualTest (horizontalSource c d) (aspect d (m d)) (T d) v i
      frobInner F F≤(1/(K d:ℝ)^6)^2) := by
  let A : ℝ := (2*64^2*256*10^4+338)*8^6*1251
  let C := 4*15^2*5^2*(4*A)
  have hlim := (polynomialDegree.pow_div_dimension 15 (t:=1/4) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have he := ENNReal.tendsto_ofReal (hlim.const_mul C)
  simp only [mul_zero,ENNReal.ofReal_zero] at he
  apply feedback_good_of_rate he
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha.aspect_range,hc,retained_raw_arity_budget c ha hc hv,horizontalProfileVolume_bound,
    hlarge.eventually_ge_atTop 2400,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num)] with d hg hc hraw hvol hl hd hk hcap
  let k : ℝ := K d
  let γ := aspect d (m d)
  let V := horizontalProfileVolume d
  let L := T d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let N := 8*V
  let H := horizontalSource c d
  let f := retained (c d) (K d) D S
  let μ := gaussianSample d (m d)
  let E (i : ResidualIndex L) (v : Fin (m d)→ Fin d→ℝ) := frobInner (residualTest H γ L v i) (residualTest H γ L v i)
  let R := 1/k^6
  let P := 2*(64^2*256*10^4*(N:ℝ)^6/(d:ℝ))+2*(13*(N:ℝ)/(d:ℝ))^2
  let U := 5^4*2*(d:ℝ)^(-(1/3):ℝ)
  let F := (D+1:ℝ)^2*5^2
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hk1 : 1≤ k := by dsimp [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  have hR : 0< R := by dsimp [R];positivity
  have hV : 1≤ V := by dsimp [V,horizontalProfileVolume];omega
  have hNreal : (N:ℝ)≤8*(d:ℝ)^(1/100:ℝ) := by dsimp [N];push_cast;gcongr
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (by dsimp [N];omega : 1≤ N)
  have hl' : 300*(N:ℝ)≤ d := by
    have hb := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/100:ℝ)≤1/2)
    have hh : (d:ℝ)^(1/2:ℝ)*(d:ℝ)^(1/2:ℝ)=d := by rw [←Real.rpow_add hd0];norm_num
    change 2400≤(d:ℝ)^(1/2:ℝ) at hl
    linarith only [hNreal,hb,hh,mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hd0.le (1/2))]
  have hsize : 3*(D*S)+2*L+10≤ N := by
    have h₁ := Nat.mul_le_mul_left S (Nat.le_succ_of_le (polynomialEscapeLength_ge K d))
    have h₀ : 0< S := by
      apply Nat.ceil_pos.mpr
      change 0< polynomialSizeCutoff*(K d:ℝ)
      have : 0< polynomialSizeCutoff := by norm_num [polynomialSizeCutoff]
      positivity
    have h₂ := Nat.le_mul_of_pos_left D h₀
    change S*D≤ S*(polynomialEscapeLength K d+1) at h₁
    change 3*(D*S)+2*L+10 ≤ 8*(2*S*(polynomialEscapeLength K d+1)+1)
    rw [Nat.mul_assoc 2 S,Nat.mul_comm D S]
    have h₃ : L≤ K d := hcap.2.2
    dsimp only [D] at h₁ h₂ ⊢
    omega
  have hm : m d≤ d^2 := by
    have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
    exact_mod_cast (show (m d:ℝ)≤(d:ℝ)^2 by linarith only [hu,sq_nonneg (d:ℝ)])
  have hcal : (m d:ℝ)=γ/2*(d:ℝ)^2 := by dsimp [γ,aspect];field_simp
  have hp : (N:ℝ)^6 ≤ 8^6*(d:ℝ)^(1/12:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hNreal 6).trans
    rw [mul_pow,←Real.rpow_mul_natCast hd0.le]
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) (by norm_num)
  have hD : (D:ℝ)+1≤15*k := by dsimp [D,k];push_cast;change 12*k+2+1≤_;linarith only [hk1]
  have hγ : 0≤γ := by change 0≤ aspect _ _;unfold aspect;positivity
  have hP : 1/(d:ℝ)≤ P := by
    have hN' := one_le_pow₀ hN1 (n:=6)
    have hb : 1≤64^2*256*10^4*(N:ℝ)^6 := hN'.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    apply (div_le_div_of_nonneg_right hb hd0.le).trans
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤2)).trans (le_add_of_nonneg_right (by positivity))
  have h0P : 0≤ P := (by positivity : (0:ℝ)≤1/(d:ℝ)).trans hP
  have hP' : 2*(64^2*256*10^4*(N:ℝ)^6/(d:ℝ))+4*(13*(N:ℝ)/(d:ℝ))^2+4*(8*(N:ℝ)/(d:ℝ))^2≤4*P := by
    have hh : (8*(N:ℝ)/(d:ℝ))^2≤(13*(N:ℝ)/(d:ℝ))^2 := by gcongr;norm_num
    dsimp only [P]
    linarith only [hh,(by positivity : 0≤64^2*256*10^4*(N:ℝ)^6/(d:ℝ))]
  have hf := retained_support_proper (c d) (K d) D S hc
  have hcost := retained_support_cost (c d) (K d) D S
  have hut : 0≤1+(d:ℝ)*U := by dsimp [U];positivity
  have hi (i : ResidualIndex L) : Integrable (E i) μ := by
    rcases i with (_|j)|(_|_)
    · exact residual_integrable H γ
    · exact later_integrable H γ j.val
    · exact stem_integrable H L
    · exact stem_integrable H (L+1)
  have hF : 0≤ F := by dsimp [F];positivity
  have hE (i : ResidualIndex L) : (∫v,E i v ∂μ)≤ F*((4*P)*(1+(d:ℝ)*U)) := by
    rcases i with (_|j)|t
    · apply (polynomial_residual_energy (D:=D) (S:=S) (N:=N) hd hm hg.1 hcal hl' (activationCoefficients (K d)) (activationCoefficients_abs_le (K d)) f hf hcost (by omega) (by positivity) hraw).trans
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [h0P] : P≤4*P) hut) hF
    · have h := polynomial_later_energy (D:=D) (S:=S) (N:=N) hd hm hg.1 (hg.2.trans (by norm_num)) hcal hl' (activationCoefficients (K d)) (activationCoefficients_abs_le (K d)) f hf hcost j.val
          (by have := j.isLt;omega) (by positivity) hraw
      exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP' hut) hF)
    · have h (s : ℕ) (hs : L ≤ s) :
          (∫v,frobInner (stemLinear v s H) (stemLinear v s H) ∂μ)≤ F*((4*P)*(1+(d:ℝ)*U)) := by
        have hm' := polynomial_stem_energy (D:=D) hd (rfl : γ=2*(m d:ℝ)/(d:ℝ)^2) (activationCoefficients (K d)) (activationCoefficients_abs_le (K d)) f hf s (by positivity) hraw
        exact hm'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((tail_price hd hγ hg.2 hs).trans
          (hP.trans (by linarith only [h0P]))) hut) hF)
      cases t
      · exact h L le_rfl
      · exact h _ (Nat.le_succ L)
  have hM (i : ResidualIndex L) : (∫v,E i v ∂μ)≤(15*k)^2*5^2*(4*A/(d:ℝ)^(1/4:ℝ)) := by
    have hh := secondary_price hd1 hN1 hp
    calc _ ≤ F*((4*P)*(1+(d:ℝ)*U)) := hE i
         _ = F*(4*(P*(1+(d:ℝ)*U))) := by ring
         _ ≤ (15*k)^2*5^2*(4*(A/(d:ℝ)^(1/4:ℝ))) := mul_le_mul
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD _) (by norm_num))
                (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity) (by positivity)
         _ = _ := by ring
  let Z (v : Fin (m d)→ Fin d→ℝ) := ∑i : ResidualIndex L,E i v
  have hI : Integrable Z μ := integrable_finsetSum _ (fun i _ => hi i)
  have hsum : (∫v,Z v ∂μ)≤4*k*((15*k)^2*5^2*(4*A/(d:ℝ)^(1/4:ℝ))) := by
    rw [show (∫v,Z v ∂μ)=_ from integral_finsetSum _ (fun i _ => hi i)]
    apply (Finset.sum_le_sum (fun i _=>hM i)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_option,Fintype.card_bool,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_right _ (by dsimp only [A];positivity)
    have hh : (L:ℝ)≤ k := Nat.cast_le.mpr (show L≤ K d from hcap.2.2)
    change (L+1+2:ℝ)≤4*k
    linarith only [hh,hk1]
  apply ((hI.div_const (R^2)).measure_le_integral (.of_forall fun v =>
    div_nonneg (Finset.sum_nonneg fun _ _=>frobInner_self_nonneg _) (sq_nonneg R)) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hsum (sq_nonneg _)).trans_eq
    change 4*k*((15*k)^2*5^2*(4*A/(d:ℝ)^(1/4:ℝ)))/(1/k^6)^2=C*(k^15/(d:ℝ)^(1/4:ℝ))
    dsimp only [C]
    field_simp
  · intro v h
    apply (one_le_div (sq_pos_of_pos hR)).mpr
    by_contra! hh
    apply h
    intro i
    exact (Finset.single_le_sum (f:=fun i=>E i v) (fun _ _=>frobInner_self_nonneg _) (Finset.mem_univ i)).trans hh.le

end EllipsoidFitting.Quantitative.polynomialWitness
