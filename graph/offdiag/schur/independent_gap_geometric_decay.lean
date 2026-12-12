import graph.mp.graph_gamma_window_envelope
import graph.offdiag.schur.coupled.source

/-! Genuine geometric ordinary-response bounds for the literal raw MP
primitive. The below-response polynomial prefix is annihilated exactly;
only then is the actual graph tail estimated by MP Bessel. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse MPForcedRecurrence HorizontalMPEvolution

noncomputable def gramIndependentGapGeometricConstant : ℝ := 4*(24576 : ℝ)^2*256^4

private theorem geometric_scale_bounds {d : ℕ} (hd : 2000 ≤ d)
    {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) :
    0 < gramFiniteFeatureScale d ∧ 1999/2000 ≤ gramFiniteFeatureScale d ∧
      gramFiniteFeatureScale d ≤ 1 ∧ 0 < gramFiniteFeatureScale d*γ ∧
        gramFiniteFeatureScale d*γ ≤ 3/4 := by
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,ha1,hdef,_,_⟩
  rw [←gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1 < d)] at ha ha1 hdef
  refine ⟨ha,by linarith,ha1,mul_pos ha (by linarith),?_⟩
  exact (mul_le_mul_of_nonneg_right ha1 (by linarith : 0 ≤ γ)).trans (by simpa only [one_mul] using hγ1)

/-- The aspect-dependent graph tail and singleton MP Bessel preserve a
factor gamma^q. The upper polynomial cutoff L does not occur in the bound. -/
theorem gramIndependentGap_raw_primitive_gamma_decay {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (L q : ℕ) :
    (gramFiniteFeatureScale d*γ)^q*(mpSeriesCoefficientFunctional
      (rawMPPrimitivePolynomial γ L)
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q))^2 ≤ 
      (4*(24576 : ℝ)^2)*(q+1 : ℝ)^2*(γ*(17/16 : ℝ)^2)^q := by
  have hh:=gramIndependentGapWeightSeries_window_bessel (B:=24576*(q+1 : ℝ)*
      (Real.sqrt γ*(17/16 : ℝ))^q) hd hm hcal hγ hγ1
    (rawMPPrimitiveTail γ L q) {q}
    (fun x hx=>rawMPPrimitiveTail_gamma_window_eval_bound hγ hγ1 hx L q)
  simp only [Finset.sum_singleton] at hh
  rw [←rawMPPrimitiveTail_independent_gap_response γ L q] at hh
  have hp : ((Real.sqrt γ*(17/16 : ℝ))^q)^2=(γ*(17/16 : ℝ)^2)^q := by
    rw [←pow_mul,Nat.mul_comm q 2,pow_mul,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ γ)]
  calc
    _ ≤ 4*(24576*(q+1 : ℝ)*(Real.sqrt γ*(17/16 : ℝ))^q)^2:=hh
    _=_:=by rw [mul_pow,mul_pow,hp];ring

/-- A genuinely larger response weight than the physical clean weight
still has geometric pointwise decay, uniformly in the primitive cutoff. -/
theorem gramIndependentGap_raw_primitive_hatted_pointwise {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (L q : ℕ) :
    (7/8 : ℝ)^q*(mpSeriesCoefficientFunctional
      (rawMPPrimitivePolynomial γ L)
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q))^2 ≤ 
      (4*(24576 : ℝ)^2)*(q+1 : ℝ)^2*(127/128 : ℝ)^q := by
  obtain ⟨ha,ha0,ha1,hW,hW1⟩:=geometric_scale_bounds hd hγ hγ1
  let a:=gramFiniteFeatureScale d
  let W:=a*γ
  let z:=mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ L)
    (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q)
  have hγ0 : 0 < γ:=by linarith
  have hr0 : 0 ≤ (7/8 : ℝ)/W:=div_nonneg (by norm_num) hW.le
  have hrate : (7/8 : ℝ)*(17/16 : ℝ)^2/a ≤ 127/128 := by
    apply (div_le_iff₀ ha).mpr
    nlinarith only [ha0]
  have hid : ((7/8 : ℝ)/W)*(γ*(17/16 : ℝ)^2)=(7/8 : ℝ)*(17/16 : ℝ)^2/a := by
    dsimp only [W]
    field_simp [ha.ne',hγ0.ne']
  have ht:=gramIndependentGap_raw_primitive_gamma_decay hd hm hcal hγ hγ1 L q
  change W^q*z^2 ≤ (4*(24576 : ℝ)^2)*(q+1 : ℝ)^2*(γ*(17/16 : ℝ)^2)^q at ht
  calc
    (7/8 : ℝ)^q*z^2=((7/8 : ℝ)/W)^q*(W^q*z^2) := by
      rw [←mul_assoc,←mul_pow,div_mul_cancel₀ _ hW.ne']
    _ ≤ ((7/8 : ℝ)/W)^q*((4*(24576 : ℝ)^2)*(q+1 : ℝ)^2*(γ*(17/16 : ℝ)^2)^q) :=
      mul_le_mul_of_nonneg_left ht (pow_nonneg hr0 q)
    _=((4*(24576 : ℝ)^2)*(q+1 : ℝ)^2)*
        ((7/8 : ℝ)*(17/16 : ℝ)^2/a)^q := by
      calc
        _=((4*(24576 : ℝ)^2)*(q+1 : ℝ)^2)*
            (((7/8 : ℝ)/W)^q*(γ*(17/16 : ℝ)^2)^q) := by ring
        _=((4*(24576 : ℝ)^2)*(q+1 : ℝ)^2)*
            (((7/8 : ℝ)/W)*(γ*(17/16 : ℝ)^2))^q :=
          congrArg (fun y : ℝ=>((4*(24576 : ℝ)^2)*(q+1 : ℝ)^2)*y)
            (mul_pow ((7/8 : ℝ)/W) (γ*(17/16 : ℝ)^2) q).symm
        _=_:=congrArg (fun y : ℝ=>((4*(24576 : ℝ)^2)*(q+1 : ℝ)^2)*y^q) hid
    _ ≤ ((4*(24576 : ℝ)^2)*(q+1 : ℝ)^2)*(127/128 : ℝ)^q :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hrate q) (by positivity)

private theorem finite_hatted_damped_square_le (S : Finset ℕ) :
    (∑q∈S,(q+1 : ℝ)^2*(127/128 : ℝ)^q) ≤ 256^4 := by
  have ht (q : ℕ) : (q+1 : ℝ)^2*(127/128 : ℝ)^q ≤ 
      ((q+1 : ℝ)*(255/256 : ℝ)^q)^2 := by
    have hp:=pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 127/128)
      (by norm_num : (127/128 : ℝ) ≤ (255/256 : ℝ)^2) q
    rw [mul_pow,←pow_mul,Nat.mul_comm q 2,pow_mul]
    exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)
  have hs : (∑q∈S,(q+1 : ℝ)*(255/256 : ℝ)^q) ≤ 65536 := by
    have hh:=finite_damped_kernel_le (by norm_num : (0 : ℝ) ≤ 255/256)
      (by norm_num : (255/256 : ℝ) < 1) S
    norm_num at hh
    exact hh
  calc
    _ ≤ ∑q∈S,((q+1 : ℝ)*(255/256 : ℝ)^q)^2 := Finset.sum_le_sum (fun q _=>ht q)
    _ ≤ (∑q∈S,(q+1 : ℝ)*(255/256 : ℝ)^q)^2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun q _=>mul_nonneg (by positivity) (by positivity))
    _ ≤ (65536 : ℝ)^2 := pow_le_pow_left₀ (Finset.sum_nonneg (fun q _=>by positivity)) hs 2
    _=256^4 := by norm_num

/-- Uniform finite Bessel mass at the HATTED weight7/8, which exceeds
all physical clean weights W < =3/4. The summation set is arbitrary. -/
theorem gramIndependentGap_raw_primitive_hatted_bessel {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (L : ℕ) (S : Finset ℕ) :
    (∑q∈S,(7/8 : ℝ)^q*(mpSeriesCoefficientFunctional
      (rawMPPrimitivePolynomial γ L)
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q))^2) ≤ 
      gramIndependentGapGeometricConstant := by
  calc
    _ ≤ ∑q∈S,(4*(24576 : ℝ)^2)*(q+1 : ℝ)^2*(127/128 : ℝ)^q :=
      Finset.sum_le_sum (fun q _=>gramIndependentGap_raw_primitive_hatted_pointwise
        hd hm hcal hγ hγ1 L q)
    _=(4*(24576 : ℝ)^2)*(∑q∈S,(q+1 : ℝ)^2*(127/128 : ℝ)^q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ ≤ (4*(24576 : ℝ)^2)*256^4 :=
      mul_le_mul_of_nonneg_left (finite_hatted_damped_square_le S) (by positivity)
    _=_:=rfl

/-- A true geometric pointwise response bound at the ORIGINAL physical
weight. It is independent of both the raw cutoff and the response index. -/
theorem gramIndependentGap_raw_primitive_geometric_pointwise {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (L q : ℕ) :
    (gramFiniteFeatureScale d*γ)^q*(mpSeriesCoefficientFunctional
      (rawMPPrimitivePolynomial γ L)
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q))^2 ≤ 
      gramIndependentGapGeometricConstant*(6/7 : ℝ)^q := by
  have hh:=gramIndependentGap_raw_primitive_hatted_bessel hd hm hcal hγ hγ1 L {q}
  simp only [Finset.sum_singleton] at hh
  obtain ⟨ha,ha0,ha1,hW,hW1⟩:=geometric_scale_bounds hd hγ hγ1
  let W:=gramFiniteFeatureScale d*γ
  let z:=mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ L)
    (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q)
  have hr : W/(7/8 : ℝ) ≤ 6/7 := by dsimp only [W];linarith
  calc
    W^q*z^2=(W/(7/8 : ℝ))^q*((7/8 : ℝ)^q*z^2) := by
      rw [←mul_assoc,←mul_pow,div_mul_cancel₀ _ (by norm_num : (7/8 : ℝ)≠0)]
    _ ≤ (W/(7/8 : ℝ))^q*gramIndependentGapGeometricConstant :=
      mul_le_mul_of_nonneg_left hh (pow_nonneg (div_nonneg hW.le (by norm_num)) q)
    _ ≤ (6/7 : ℝ)^q*gramIndependentGapGeometricConstant :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg hW.le (by norm_num)) hr q)
        (by unfold gramIndependentGapGeometricConstant;positivity)
    _=_:=by ring

end EllipsoidFitting.Graph.CompressedLiftGram
