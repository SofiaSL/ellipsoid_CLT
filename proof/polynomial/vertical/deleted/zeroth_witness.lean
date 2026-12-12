import proof.polynomial.vertical.deleted.zeroth_energy
import proof.polynomial.vertical.propagated_constraints
import proof.polynomial.vertical.recurrent.raw
import graph.gaussian.coordinate_even_tail

/-!
# Zeroth witness

This module collects the following parts, each in its own section:

- `probability`: Simultaneous control of the coordinates entering the remaining inverse
- `self_gram`: Diagonal entries of the actual off-diagonal Gram on the full row sample
- `zeroth_witness`: Calibrated energy for the first outer Jacobi term of the deleted vector
-/

/-! ## `probability` -/

section

/-! # Simultaneous control of the coordinates entering the remaining inverse -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.FreshQuadraticGate
  VerticalTailVariance CompressedLiftGram

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def centeredDeletedWeight {d m : ℕ} (H : FramedCombination) (L : ℕ)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :=
  v r ⬝ᵥ (signedCenteredMatrix H L (fun i => v (otherRows m r i)) *ᵥ v r)

theorem deleted_weight_split {d m : ℕ} (H : FramedCombination) (hH : H∈horizontalSpace)
    (L : ℕ) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    v r ⬝ᵥ (signedCreatedField H (fun i => v (otherRows m r i)) L *ᵥ v r) =
      MvPolynomial.eval (fun x => v x.1 x.2) (signedDeletedCoordinates H L r)+2*centeredDeletedWeight H L v r := by
  cases m with
  | zero => exact Fin.elim0 r
  | succ n =>
    rw [signed_deleted_eval]
    let w := Fin.removeNth r v
    have he := congrArg (evalPolyMatrix (fun x => w x.1 x.2)) (signed_created_eq_exclusive_add_centered H hH L)
    change signedCreatedField H w L = _ at he
    change v r ⬝ᵥ (signedCreatedField H w L *ᵥ v r) = _
    rw [he]
    simp only [map_add,map_smul,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    rfl

private theorem centered_deleted_integrable {d m : ℕ} (H : FramedCombination) (L : ℕ) :
    Integrable (fun v => ∑r,(centeredDeletedWeight H L v r)^2) (gaussianSample d m) := by
  apply integrable_finsetSum
  intro r _
  cases m with
  | zero => exact Fin.elim0 r
  | succ n => exact ((fresh_centered_isPolyFn (d:=d) H L r).pow 2).integrable

private theorem centered_deleted_energy {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃ A : ℝ,0≤ A ∧ ∀ᶠ d in atTop,(∫v,∑r,(centeredDeletedWeight (horizontalSource c d) (T d) v r)^2
      ∂gaussianSample d (m d)) ≤ A*(K d:ℝ)^36/d := by
  let C := 45*(polynomialSizeCutoff+1)+10
  let A := 2*(2*C)^2*(2:ℝ)^145*C^14*15^2*5^2
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hA : 0≤ A := by dsimp only [A];positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [ha.aspect_range,hc,hv,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hg h1 hvar hcap hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let L := T d
  let W := (V+L+2:ℝ)
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hD,hL,hV,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (L:ℝ)+1≤2*k at hL
  change (V:ℝ)+1≤ C*k^2 at hV
  change W≤ C*k^2 at hW
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by unfold γ aspect; ring
  have hm : m d≤ d^2 := by
    exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp (show (m d:ℝ)/(d:ℝ)^2≤1 by linarith only [hcal,hg.2])
  have hγ : 0≤γ := by unfold γ aspect; positivity
  have hu : γ≤1 := hg.2.trans (by norm_num)
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hf : ∀t∈f.support,Cactus.Proper t := retained_support_proper _ _ _ _ h1
  have hH := properHorizontalPolynomial_mem_horizontalSpace (activationCoefficients (K d)) D f hf
  have he : (∫v,∑r,(centeredDeletedWeight (horizontalSource c d) L v r)^2 ∂gaussianSample d (m d)) ≤
      2*((L+1:ℝ)*(V+1:ℝ))^2*((2:ℝ)^145*W^14*(D+1:ℝ)^2*5^2/d) := by
    generalize hmn : m d=M at hcal hm ⊢
    cases M with
    | zero => simp; positivity
    | succ n =>
      have hn : (n:ℝ)/(d:ℝ)^2≤γ/2 := by
        rw [←hcal]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast Nat.le_succ n
      apply (deleted_centered_measurement_energy hd hm _ hH L).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (signed_centered_matrix_energy (L:=L) (D:=D) hd (Nat.le_trans (Nat.le_succ n) hm) hγ hu hn
          f hf (retained_support_cost _ _ _ _) hvar _ (activationCoefficients_abs_le _)) (by norm_num)
  apply he.trans
  have hW0 : 0≤ W := by dsimp [W]; positivity
  calc
    _ ≤ 2*((2*k)*(C*k^2))^2*((2:ℝ)^145*(C*k^2)^14*(15*k)^2*5^2/d) := by gcongr
    _ = A*k^36/d := by dsimp only [A];ring

theorem centered_deleted_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀r,
      |centeredDeletedWeight (horizontalSource c d) (T d) v r|≤ finiteForcingRadius d) := by
  obtain ⟨A,hA,hE⟩ := centered_deleted_energy c ha hc hv
  have hlim := (polynomialDegree.pow_div_dimension 44 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [Real.rpow_one] at hlim
  have hrate := hlim.const_mul A
  rw [mul_zero] at hrate
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate) (.of_forall fun _ => zero_le)
  filter_upwards [hE,polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d he hk
  let z := centeredDeletedWeight (d:=d) (m:=m d) (horizontalSource c d) (T d)
  let ρ := finiteForcingRadius d
  have hk0 : 0<(K d:ℝ) := by exact_mod_cast (by omega : 0< K d)
  have hρ : 0<ρ := by change 0<1/(K d:ℝ)^4; positivity
  have hi := centered_deleted_integrable (d:=d) (m:=m d) (horizontalSource c d) (T d)
  apply ((hi.div_const (ρ^2)).measure_le_integral
    (.of_forall fun v => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg ρ)) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right he (sq_nonneg ρ)).trans_eq
    change _ / (1/(K d:ℝ)^4)^2 = _
    field_simp
  · intro v h
    change ¬∀r,|z v r|≤ρ at h
    push Not at h
    obtain ⟨r,hr⟩ := h
    apply (one_le_div (sq_pos_of_pos hρ)).mpr
    have hs := pow_le_pow_left₀ hρ.le hr.le 2
    rw [sq_abs] at hs
    exact hs.trans (Finset.single_le_sum (fun r _ => sq_nonneg (z v r)) (Finset.mem_univ r))

def DeletedCoordinateEstimate (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀r,
    |MvPolynomial.eval (fun x => v x.1 x.2) (signedDeletedCoordinates (horizontalSource c d) (T d) r)|≤
      3*finiteForcingRadius d)

theorem deleted_coordinates_of_measurements {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (h : DeletedMeasurementEstimate m c) : DeletedCoordinateEstimate m c := by
  have hM : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀r,
    |v r ⬝ᵥ (signedCreatedField (horizontalSource c d) (fun i => v (otherRows (m d) r i)) (T d) *ᵥ v r)|≤
      finiteForcingRadius d) := by simpa only [GaussianSampleGood,DeletedMeasurementEstimate,not_forall,not_le] using h
  apply (hM.and (centered_deleted_probability c ha hc hv)).mono
  filter_upwards [hc] with d h1 v h r
  have hH := properHorizontalPolynomial_mem_horizontalSpace (activationCoefficients (K d)) (12*K d+2) _
    (retained_support_proper (c d) (K d) (12*K d+2) (polynomialWitness.size d) h1)
  have he := deleted_weight_split (horizontalSource c d) hH (T d) v r
  rw [eq_sub_of_add_eq he.symm]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h.1 r,h.2 r]

theorem deleted_coordinates_at_calibrated_samples :
    DeletedCoordinateEstimate polynomialWitness.sampleMinus polynomialWitness.primalCoefficients ∧
    DeletedCoordinateEstimate polynomialWitness.samplePlus polynomialWitness.dualCoefficients :=
  ⟨deleted_coordinates_of_measurements _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_primal_variance.mono fun _ h => h.2) deleted_measurement_at_calibrated_samples.1,
   deleted_coordinates_of_measurements _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2) deleted_measurement_at_calibrated_samples.2⟩

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `self_gram` -/

section

/-! # Diagonal entries of the actual off-diagonal Gram on the full row sample -/
open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  H2RowNorm RemainingScaffold.FreshQuadraticGate RadialGaussianStein

theorem uniform_coordinate_good {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀r i,|v r i|≤((d:ℝ)^(1/3:ℝ))⁻¹) := by
  let C := (24:ℝ)^24
  have hr := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp tendsto_natCast_atTop_atTop).const_mul C
  simp only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_one,mul_zero] at hr
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr)
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd
  let u := (d:ℝ)^(1/3:ℝ)
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hu : 0< u := Real.rpow_pos_of_pos hd0 _
  have hu3 : u^3=(d:ℝ) := by dsimp only [u];rw [←Real.rpow_natCast,←Real.rpow_mul hd0.le];norm_num
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=aspect d (m d) := by unfold aspect;ring
  have hmd : (m d:ℝ)≤(d:ℝ)^2 := (div_le_one (sq_pos_of_pos hd0)).mp (by linarith only [hcal,hg.2])
  let μ := gaussianSample d (m d)
  let E (t : Fin (m d) × Fin d) := {v : Fin (m d) → Fin d → ℝ | u⁻¹ < |v t.1 t.2|}
  have he (t : Fin (m d) × Fin d) : μ (E t) ≤ ENNReal.ofReal (C/(d:ℝ)^4) := by
    have h := coordinate_tail_le (d:=d) (m:=m d) 12 t.1 t.2 (inv_pos.mpr hu)
    apply h.trans_eq
    congr 1
    change (24:ℝ)^24*(d:ℝ)⁻¹^12/u⁻¹^24=C/(d:ℝ)^4
    rw [inv_pow,inv_pow,div_inv_eq_mul,show u^24=(d:ℝ)^8 by rw [←hu3,←pow_mul]]
    dsimp only [C];field_simp
  apply (measure_mono (t:=⋃t : Fin (m d) × Fin d,E t) ?_).trans
  · apply (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun t _ => he t)).trans ?_)
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by dsimp only [C];positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmd hd0.le) (by dsimp only [C];positivity)).trans_eq
    field_simp
  · intro v hv
    change ¬∀r i,|v r i|≤ u⁻¹ at hv
    push Not at hv
    obtain ⟨r,i,hi⟩ := hv
    exact Set.mem_iUnion.mpr ⟨(r,i),hi⟩

private theorem self_gram_bound {d m : ℕ} (v : Fin m → Fin d → ℝ) (r : Fin m) {t : ℝ}
    (ht : 0≤ t) (hu : t≤1) (hr : |sqRadius (v r)-1|≤ t) (hc : ∀i,|v r i|≤ t) :
    |offdiagGram v r r-1|≤5*t := by
  let s := sqRadius (v r)
  have hs : 0≤ s := by dsimp [s,sqRadius]; positivity
  have hsu : s≤2 := by have := (abs_le.mp hr).2;change s-1≤ t at this; linarith
  have hz : ∑i : Fin d,(v r i)^4≤ t^2*s := by
    dsimp only [s,sqRadius]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    rw [sq_abs] at h
    exact (show (v r i)^4=(v r i)^2*(v r i)^2 by ring).le.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have hg : offdiagGram v r r-1=(s-1)*(s+1)-∑i : Fin d,(v r i)^4 := by
    rw [offdiagGram_eq_gramMatrix_sub_diagonalFeatureGram,Matrix.sub_apply,gramMatrix_apply,←sqRadius_eq_dot]
    simp only [diagonalFeatureGram,Matrix.of_apply,←pow_add]
    dsimp only [s];ring
  rw [hg]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤ s+1),abs_of_nonneg (Finset.sum_nonneg (fun i _ => (by positivity : 0≤(v r i)^4)))]
  have hterm := mul_le_mul hr (by linarith : s+1≤3) (by linarith : 0≤ s+1) ht
  have h2 := mul_le_mul_of_nonneg_right hu ht
  have h3 := mul_le_mul_of_nonneg_left hsu (sq_nonneg t)
  change abs (s-1)*(s+1) + _ ≤ _
  linarith only [hterm,hz,h2,h3]

theorem self_gram_diagonal_good {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀r,|offdiagGram v r r-1|≤5*((d:ℝ)^(1/3:ℝ))⁻¹) := by
  apply ((tight_radius_good ha).and (uniform_coordinate_good ha)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h r
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  exact self_gram_bound v r (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_rpow hd1 (by norm_num))) (h.1 r) (h.2 r)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `zeroth_witness` -/

section

/-! # Calibrated energy for the first outer Jacobi term of the deleted vector -/
open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof RadialRowDecoupling
  RemainingScaffold.VerticalLong.SingleHitDefect VerticalTailVariance MPInsertion.GaussianIBP
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private def firstMass (C : ℝ) := (2*C)^2*(4*C)^2*2*(2^146*C^15*15^2*5^2)
private def secondMass (C : ℝ) := (2*C)^2*(4*C)^2*2*(4*C^2*2^145*(2*C)^14*15^2*5^2)
private def centeredMass (C : ℝ) := (2*C)^2*2^145*C^14*15^2*5^2

private theorem source_constant {d k C W V L D : ℝ} (hd : 1≤ d) (hk : 1≤ k) (hC : 0< C)
    (h0W : 0≤ W) (h0V : 0≤ V) (h0L : 0≤ L) (h0D : 0≤ D) (hw : W≤ C*k^2) (hw' : W+1≤2*C*k^2)
    (hV : V≤ C*k^2) (hL : L≤2*k) (hD : D≤15*k) :
    (L*V)^2*(4*W)^2*(2*(2^146*W^15*D^2*5^2+4*(V^2*2^145*(W+1)^14*D^2*5^2/d)))≤
       (firstMass C+secondMass C)*k^44 := by
  have hk0 := zero_le_one.trans hk
  have hterm := div_le_self (by positivity : 0≤ V^2*2^145*(W+1)^14*D^2*5^2) hd
  calc
    _ ≤ (2*k*(C*k^2))^2*(4*(C*k^2))^2*(2*(2^146*(C*k^2)^15*(15*k)^2*5^2+
        4*((C*k^2)^2*2^145*(2*C*k^2)^14*(15*k)^2*5^2))) := by
      gcongr
      exact hterm.trans (by gcongr)
    _ = firstMass C*k^42 + secondMass C*k^44 := by unfold firstMass secondMass;ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide : 42≤44)) (by dsimp only [firstMass];positivity)) le_rfl

private theorem difference_constant (d k a z γ : ℝ) (hd : 1≤ d) (hk : 1≤ k) (ha : 0≤ a) (hz : 0≤ z)
    (hg : 0≤γ) (hu : γ≤1) :
    3*(Real.sqrt (2^45/d)*(a*k^44)+(2/d^2)^2*(a*k^44)+(4*γ)^2*(z*k^36/d))≤
      (3*((Real.sqrt (2^45)+4)*a+16*z))*k^44/Real.sqrt d := by
  have hd0 := zero_lt_one.trans_le hd
  have hs := Real.sqrt_pos.mpr hd0
  have hsd : Real.sqrt d≤ d := (Real.sqrt_le_iff).mpr ⟨hd0.le,by simpa only [pow_one] using pow_le_pow_right₀ hd (by decide : 1≤2)⟩
  have hs4 : Real.sqrt d≤ d^4 := hsd.trans (by simpa only [pow_one] using pow_le_pow_right₀ hd (by decide : 1≤4))
  have hk0 := zero_le_one.trans hk
  have h1 : (2/d^2)^2≤4/Real.sqrt d := by
    rw [div_pow,←pow_mul];norm_num
    exact div_le_div_of_nonneg_left (by norm_num) hs hs4
  have h2 : (4*γ)^2≤16 := by nlinarith only [pow_le_pow_left₀ hg hu 2]
  rw [Real.sqrt_div (by positivity)]
  calc
    _ ≤ 3*(Real.sqrt (2^45)/Real.sqrt d*(a*k^44)+4/Real.sqrt d*(a*k^44)+16*(z*k^44/Real.sqrt d)) := by
      gcongr
      · decide
    _ = _ := by ring

theorem weighted_exclusive_witness_energy {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃ A : ℝ,0≤ A ∧ ∀ᶠ d in atTop,
      let V := 3*((12*K d+2)*polynomialWitness.size d)+1
      let W := (V+T d+2:ℝ)
      ∀ (n : ℕ), n ≤ m d → ∀ w : ℕ→ℕ→ℝ, (∀j≤ T d,∀s≤ V,|w j s|≤4*W) →
      (∫v : RowStat d n,frobInner (evalPolyMatrix (fun rc => v rc.1 rc.2) (weightedExclusivePolynomial w (horizontalSource c d) (T d)))
        (evalPolyMatrix (fun rc => v rc.1 rc.2) (weightedExclusivePolynomial w (horizontalSource c d) (T d))) ∂gaussianSample d n) ≤ A*(K d:ℝ)^44 := by
  let C : ℝ := 45*(polynomialSizeCutoff+1)+10
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  let A := firstMass C+secondMass C
  have hA : 0≤ A := by dsimp only [A,firstMass,secondMass];positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [ha.aspect_range,hc,hv,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hg h1 hvar hcap hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let L := T d
  let W := (V+L+2:ℝ)
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  let H := horizontalSource c d
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  obtain ⟨hD,hL,hV,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (L:ℝ)+1≤2*k at hL
  change (V:ℝ)+1≤ C*k^2 at hV
  change W≤ C*k^2 at hW
  have hW1 : 1≤ W := by dsimp [W];linarith only [Nat.cast_nonneg (α:=ℝ) V,Nat.cast_nonneg (α:=ℝ) L]
  have hW' : W+1≤2*C*k^2 := by linarith only [hW1,hW]
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by unfold γ aspect;ring
  have hm : m d≤ d^2 := by exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp (show (m d:ℝ)/(d:ℝ)^2≤1 by linarith only [hcal,hg.2])
  have hγ : 0≤γ := by dsimp only [γ,aspect];positivity
  have hu : γ≤1 := hg.2.trans (by norm_num)
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hf := retained_support_proper (c d) (K d) D S h1
  have hbound (n : ℕ) (hn : n≤ m d) (w : ℕ→ℕ→ℝ) (hw : ∀j≤ L,∀s≤ V,|w j s|≤4*W) :
      (∫v : RowStat d n, frobInner (evalPolyMatrix (fun rc => v rc.1 rc.2) (weightedExclusivePolynomial w H L))
        (evalPolyMatrix (fun rc => v rc.1 rc.2) (weightedExclusivePolynomial w H L)) ∂gaussianSample d n) ≤ A*k^44 := by
    have hcaln : (n:ℝ)/(d:ℝ)^2≤γ/2 := by rw [←hcal];exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (sq_nonneg _)
    have he := weighted_exclusive_energy hd (hn.trans hm) hγ hu hcaln f hf (retained_support_cost _ _ _ _) hvar
      (activationCoefficients (K d)) (activationCoefficients_abs_le (K d)) w (D:=D) hw
    apply he.trans
    convert source_constant hd1 hk1 hC (zero_le_one.trans hW1) (by positivity) (by positivity) (by positivity) hW hW' hV hL hD using 1
    have hcast : ((V+L+3:ℕ):ℝ)=W+1 := by dsimp only [W];push_cast;ring
    rw [show 3*(D*S)+1=V from rfl,hcast]
  exact hbound

theorem zeroth_difference_witness_energy {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃ A : ℝ,0≤ A ∧ ∀ᶠ d in atTop,
      (∫v,‖zerothDifference (horizontalSource c d) (T d) v‖^2 ∂gaussianSample d (m d)) ≤ A*(K d:ℝ)^44/Real.sqrt d := by
  let C : ℝ := 45*(polynomialSizeCutoff+1)+10
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  obtain ⟨A,hA,hbound⟩ := weighted_exclusive_witness_energy c ha hc hv
  let Z := centeredMass C
  have hZ : 0≤ Z := by dsimp only [Z,centeredMass];positivity
  refine ⟨3*((Real.sqrt (2^45)+4)*A+16*Z),by positivity,?_⟩
  filter_upwards [ha.aspect_range,hc,hv,hbound,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hg h1 hvar hbound hcap hk hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let L := T d
  let W := (V+L+2:ℝ)
  let N := V+L+1
  let γ := aspect d (m d)
  let f := retained (c d) (K d) D S
  let H := horizontalSource c d
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  obtain ⟨hD,hL,hV,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (L:ℝ)+1≤2*k at hL
  change (V:ℝ)+1≤ C*k^2 at hV
  change W≤ C*k^2 at hW
  have hW1 : 1≤ W := by dsimp [W];linarith only [Nat.cast_nonneg (α:=ℝ) V,Nat.cast_nonneg (α:=ℝ) L]
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by unfold γ aspect;ring
  have hm : m d≤ d^2 := by exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp (show (m d:ℝ)/(d:ℝ)^2≤1 by linarith only [hcal,hg.2])
  have hγ : 0≤γ := by dsimp only [γ,aspect];positivity
  have hu : γ≤1 := hg.2.trans (by norm_num)
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hf := retained_support_proper (c d) (K d) D S h1
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hf
  obtain ⟨hp,hp'⟩ := sparseRootRate_bounds N
  have hN : (N:ℝ)+1=W := by dsimp only [N,W];push_cast;ring
  have hcomp (n : ℕ) (hn : n ≤ m d) := hbound n hn
    (fun j s => -(-1:ℝ)^j*sparseRootWeight (sparseRootRate N) (j+s+1)) (fun j hj s hs => by
      change j≤ L at hj
      change s≤ V at hs
      change abs (-(-1:ℝ)^j*sparseRootWeight (sparseRootRate N) (j+s+1))≤4*W
      rw [abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul,←hN]
      exact sparseRootWeight_le (by dsimp only [N];omega))
  have hocc := hbound (m d) le_rfl (fun j s => -(-1:ℝ)^j*(min (m d) (j+s+1):ℕ)) (fun j hj s hs => by
    change j≤ L at hj
    change s≤ V at hs
    change abs (-(-1:ℝ)^j*(min (m d) (j+s+1):ℕ))≤4*W
    rw [abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hh : min (m d) (j+s+1)≤ N := (min_le_right _ _).trans (by dsimp only [N];omega)
    have h' := (Nat.cast_le (α:=ℝ)).mpr hh
    linarith only [h',hN,hW1])
  have hcen := signed_centered_matrix_energy (D:=D) (L:=L) hd hm hγ hu hcal.le f hf (retained_support_cost _ _ _ _) hvar (activationCoefficients (K d)) (activationCoefficients_abs_le (K d))
  have hcen' : (∫v : RowStat d (m d),frobInner (signedCenteredMatrix H L v) (signedCenteredMatrix H L v) ∂gaussianSample d (m d))≤ Z*k^36/d := by
    apply hcen.trans
    calc
      _ ≤ (2*k*(C*k^2))^2*((2:ℝ)^145*(C*k^2)^14*(15*k)^2*5^2/d) := by gcongr
      _ = _ := by dsimp only [Z,centeredMass];ring
  have hh := zeroth_difference_energy hd hm hp hp' H hH L (fun n hn => by simpa only [compensated_as_weighted] using hcomp n hn) hocc hcen'
  apply hh.trans
  have hg' : 0≤(m d:ℝ)/(d:ℝ)^2 := by positivity
  have hg'' : (m d:ℝ)/(d:ℝ)^2≤1 := by linarith only [hcal,hu]
  simpa only [mul_div_assoc] using difference_constant (d:ℝ) k A Z _ hd1 hk1 hA hZ hg' hg''

end EllipsoidFitting.Quantitative.polynomialWitness

end
