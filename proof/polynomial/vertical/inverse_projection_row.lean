import proof.polynomial.horizontal_profiles
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.secondary.joint
import proof.polynomial.vertical.projected.hessian_energy
import quantitative.polynomial
import proof.polynomial.vertical.scalar.endpoint
import proof.polynomial.vertical.vector_transport
import proof.polynomial.vertical.column.centered
import graph.polynomial.vertical.column_bias_opening

/-!
# Inverse projection row

This module collects the following parts, each in its own section:

- `horizontal_operator`: Operator norm of the original horizontal source at both calibrated samples
- `proper_stem_operator`: Operator energy and terminal Frobenius energy of the proper horizontal stems
- `inverse_projection_row`: Physical row norm of the full inverse projection on the measured horizontal source
-/

/-! ## `horizontal_operator` -/

section

/-! # Operator norm of the original horizontal source at both calibrated samples -/
open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  RemainingScaffold HorizontalJoin
local notation "K" => polynomialDegree

theorem horizontal_operator_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop, let f := retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)
      1-1/(d:ℝ)≤ leadingVariance (aspect d (m d)) f ∧ leadingVariance (aspect d (m d)) f≤1)
    (hcoll : HorizontalCollisionEstimate m (fun d => retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ‖evaluateFramed v (horizontalSource c d)‖≤(d:ℝ)^(3/10:ℝ)) := by
  obtain ⟨he,hh⟩ := retained_spectral_and_horizon hcoll ha hc hv
  let e := polynomialHorizonRadius K
  have hnorm := activation_horizontalNorm_failure_tendsto_zero_at_margin polynomialEdgeMargin m K K
    polynomialWitness.size polynomialWitness.defect e c (.of_forall polynomialWitness.defect_nonneg)
    polynomialWitness.eventually_comparison_parameters he hh
  have he0 : Tendsto e atTop (𝓝 0) := (polynomialHorizonRadius_isLittleO polynomialDegree.tendsto_degree).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  obtain ⟨B,hB,hcap⟩ := eventually_horizontalNormRadius_cap_of_tendsto K e polynomialDegree.tendsto_degree
    he0 (.of_forall fun d => by dsimp only [e,polynomialHorizonRadius,polynomialCollisionRadius];positivity)
  have hl := (polynomialDegree.pow_div_dimension 2 (t:=3/10) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have hg : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    QFBound (evaluateFramed v (horizontalSource c d)) (horizontalNormRadius (12*K d+2) 5 (e d))) := hnorm
  apply hg.mono
  have hB0 : 0< B := zero_lt_one.trans_le hB
  filter_upwards [hcap,hl.eventually_le_const (inv_pos.mpr hB0),eventually_ge_atTop (1:ℕ)] with d hcap hl hd v h
  apply (MiddleTailSourceVariance.norm_le_of_qfBound h hcap.1).trans (hcap.2.trans ?_)
  have hpos := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) (3/10:ℝ)
  have hz := mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mp hl) hB0.le
  rwa [←mul_assoc,mul_inv_cancel₀ hB0.ne',one_mul] at hz

theorem horizontal_operator_at_calibrated_samples :
    GaussianSampleGood (fun d (v : Fin (polynomialWitness.sampleMinus d) → Fin d → ℝ) =>
      ‖evaluateFramed v (horizontalSource polynomialWitness.primalCoefficients d)‖≤(d:ℝ)^(3/10:ℝ)) ∧
    GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
      ‖evaluateFramed v (horizontalSource polynomialWitness.dualCoefficients d)‖≤(d:ℝ)^(3/10:ℝ)) :=
  ⟨horizontal_operator_probability _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (retained_variance.mono fun _ h => h.1) collision_at_calibrated_samples.1,
   horizontal_operator_probability _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (retained_variance.mono fun _ h => h.2) collision_at_calibrated_samples.2⟩

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `proper_stem_operator` -/

section

/-! # Operator energy and terminal Frobenius energy of the proper horizontal stems -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  DerivativeFourier.Secondary DerivativeFourier.Canonical VerticalLongNormalOccupied
  VerticalLongFiniteCoefficients VerticalTailVariance HorizontalMPEvolution FreshBoundaryCovariance
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.RadialCoefficientTransfer
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)
variable {d m : ℕ}

private noncomputable def stemMatrix (H : FramedCombination) (j : ℕ) (v : Fin m→ Fin d→ℝ) :=
  evaluateFramed v (sourceMap H (boundarySourceDepth j))

private theorem matrix_eq_canonical (H : FramedCombination) (j : ℕ) (v : Fin m→ Fin d→ℝ) :
    stemMatrix H j v=baseField (fun i : H.support=>(FramedShape.stem j i.val).toShape) (fun i=>H i.val) v := by
  unfold stemMatrix evaluateFramed sourceMap baseField
  rw [Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Function.comp_apply,←Finset.sum_coe_sort H.support]
  apply Finset.sum_congr rfl
  intro i _
  have he : sourceShape (boundarySourceDepth j) i.val=frameOf (boundarySourceDepth j) i.val := by cases j <;> rfl
  rw [he,stem_eq_frame]

private theorem proper_stem_energies {D S : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (hcal : γ=2*(m:ℝ)/(d:ℝ)^2) (f : DerivationTree→₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1)
    (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (j : ℕ) :
    let H := properHorizontalPolynomial b D f
    let N := 3*(D*S)+1+2*j
    let P := 2*(D+1:ℝ)^2*B^2
    (∫v : Fin m→ Fin d→ℝ,‖stemMatrix H (j+1) v‖^2 ∂gaussianSample d m) ≤
      Real.sqrt (2^45/(d:ℝ))*(32*(N+1:ℝ)^3)^2*(P*d) ∧
    (∫v : Fin m→ Fin d→ℝ,frobInner (stemMatrix H j v) (stemMatrix H j v) ∂gaussianSample d m) ≤
      γ^j*(P*d) := by
  intro H N P
  let τ := fun i : H.support=>i.val
  let w := fun i : H.support=>H i.val
  let Z := baseField (d:=d) (m:=m) (fun i=>(τ i).toShape) (fun i=>|w i|)
  let hsgn := fun o : FramedShape=>if 0≤ H o then (1:ℝ) else -1
  have hz (v) : Z v=weightedLevel v none hsgn H := by
    simp only [Z,baseField,weightedLevel,Finsupp.linearCombination_apply,Finsupp.sum,smul_smul,
      ←Finset.sum_coe_sort H.support]
    apply Finset.sum_congr rfl
    intro i _
    change |H i.val| • i.val.toShape.matrix v=(H i.val*hsgn i.val) • i.val.toShape.matrix v
    dsimp only [hsgn];split
    · next h=> rw [abs_of_nonneg h,mul_one]
    · next h=> rw [abs_of_neg (lt_of_not_ge h)];module
  have hB : (∫v,frobInner (Z v) (Z v) ∂gaussianSample d m)≤ P*d := by
    simp_rw [hz]
    have he : (m:ℝ)/(d:ℝ)^2≤γ/2 := by rw [hcal];apply le_of_eq;ring
    simpa only [one_pow,mul_one,P] using weighted_level_energy (D:=D) hd hγ hu he f hf hm b hb none hsgn
      (by norm_num : (0:ℝ)≤1) (fun _ _ _=>by dsimp only [hsgn];split <;> norm_num)
  have hmeta (i : H.support) : i.val.squares+(i.val.interior+2)≤3*(D*S)+1 :=
    properHorizontalPolynomial_support_vertexCount b D f S hs i.val i.property
  have hr (i : H.support) : (FramedShape.stem j (τ i)).squares≤ N := by
    rw [FramedShape.stem_squares];dsimp only [τ,N];have h:=hmeta i;omega
  have hcols (l : ℕ) (o : FramedShape) : (FramedShape.stem l o).interior=o.interior+2*l := by
    induction l with
    | zero=>rfl
    | succ k ih=>change (FramedShape.stem k o).interior+2=_;rw [ih];omega
  have hc (i : H.support) : (FramedShape.stem j (τ i)).interior+2≤ N := by rw [hcols];dsimp only [τ,N];have h:=hmeta i;omega
  simp_rw [matrix_eq_canonical]
  constructor
  · apply (stem_operator_energy hd hm' τ w j N hr hc).trans
    rw [←hcal,mul_assoc _ (γ^j)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (integral_nonneg fun _=>frobInner_self_nonneg _) (pow_le_one₀ hγ hu)).trans hB)
      (sq_nonneg _)) (Real.sqrt_nonneg _)).trans_eq
    ring
  · exact (integral_stem_base τ w hd hcal j).trans (mul_le_mul_of_nonneg_left hB (pow_nonneg hγ _))

theorem proper_stem_operator_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      let Y := fun j=>evaluateFramed v (sourceMap (horizontalSource c d) (boundarySourceDepth j))
      (∀j≤ T d,‖Y (j+1)‖≤(d:ℝ)^(3/10:ℝ)) ∧
      frobInner (Y (T d)) (Y (T d))≤((d:ℝ)^(3/10:ℝ))^2 ∧
      frobInner (Y (T d+1)) (Y (T d+1))≤((d:ℝ)^(3/10:ℝ))^2) := by
  let C : ℝ := 45*(polynomialSizeCutoff+1)+10
  let A := 2^23*(32*(3*C)^3)^2*(2*15^2*5^2)
  let B : ℝ := 2*15^2*5^2
  have hC : 0≤ C := by norm_num [C,polynomialSizeCutoff]
  have hA : 0≤ A := by dsimp only [A];positivity
  have hB : 0≤ B := by norm_num [B]
  have hl := (polynomialDegree.pow_div_dimension 15 (t:=1/10) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have he := ENNReal.tendsto_ofReal (hl.const_mul (2*(A+2*B)))
  simp only [mul_zero,ENNReal.ofReal_zero] at he
  apply feedback_good_of_rate he
  filter_upwards [ha.aspect_range,hc,hv,feedback_dimensions ha,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),eventually_ge_atTop (1:ℕ)] with d hg hc hv hm hk hcap hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let L := T d
  let f := retained (c d) (K d) D S
  let H := horizontalSource c d
  let γ := aspect d (m d)
  let μ := gaussianSample d (m d)
  let Y := fun j=>stemMatrix (d:=d) (m:=m d) H j
  let F := fun j v=>frobInner (Y j v) (Y j v)
  let E (j : Fin (L+1)) (v : Fin (m d)→ Fin d→ℝ) := ‖Y (j.val+1) v‖^2+F L v+F (L+1) v
  let R := (d:ℝ)^(3/10:ℝ)
  have hk1 : 1≤ k := Nat.one_le_cast.mpr hk
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hR : 0< R := Real.rpow_pos_of_pos hd0 _
  have hγ : 0≤γ := le_trans (by norm_num) hg.1
  have hu : γ≤1 := hg.2.trans (by norm_num)
  obtain ⟨hD,hL,_,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (L:ℝ)+1≤2*k at hL
  change (V+L+2:ℝ)≤ C*k^2 at hW
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hM := proper_stem_energies (D:=D) hd hm.2.1 hγ hu (by rfl) f
    (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hv (activationCoefficients (K d)) (activationCoefficients_abs_le _)
  have hpoly (j) := evaluateFramed_isPolyFn (d:=d) (m:=m d) (sourceMap H (boundarySourceDepth j))
  have hI (j) : Integrable (fun v=>‖Y j v‖^2) μ := integrable_polynomial_matrix_norm_pow (Y j) (hpoly j) 2
  have hF (j) : Integrable (F j) μ := by simpa only [pow_one] using frob_pow_integrable (Y j) (hpoly j) 1
  have hf (s) (hs : L ≤ s) : (∫v,F s v ∂μ)≤ B*k^2 := by
    apply (hM s).2.trans
    apply (mul_le_mul (tail_price hd hγ hg.2 hs) (mul_le_mul_of_nonneg_right
      (show 2*(D+1:ℝ)^2*5^2≤2*(15*k)^2*5^2 by gcongr) (Nat.cast_nonneg d)) (by positivity) (by positivity)).trans_eq
    dsimp only [B];field_simp
  have hprice : Real.sqrt (2^45/(d:ℝ))*(d:ℝ)≤2^23*Real.sqrt d := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,Real.sq_sqrt (by positivity : 0≤2^45/(d:ℝ)),Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
    nlinarith only [Nat.cast_nonneg (α:=ℝ) d]
  have hb (j : Fin (L+1)) : (∫v,E j v ∂μ)≤(A+2*B)*(k^14*Real.sqrt d) := by
    have hn : ((V+2*j.val:ℕ):ℝ)+1≤3*C*k^2 := by
      have hJ : (j.val:ℝ)≤ L := by exact_mod_cast (show j.val≤ L by omega)
      push_cast
      linarith only [hW,hJ,Nat.cast_nonneg (α:=ℝ) V]
    dsimp only [E]
    rw [integral_add (f:=fun v=>‖Y (j.val+1) v‖^2+F L v) (g:=F (L+1)) ((hI _).fun_add (hF _)) (hF _),integral_add (hI (j.val+1)) (hF L)]
    have hop := (hM j.val).1
    change (∫v,‖Y (j.val+1) v‖^2 ∂μ)≤ _ at hop
    have hu' : (∫v,‖Y (j.val+1) v‖^2 ∂μ)≤ A*(k^14*Real.sqrt d) := by
      apply hop.trans
      calc _ = ((Real.sqrt (2^45/(d:ℝ)))*(d:ℝ))*(32*(((V+2*j.val:ℕ):ℝ)+1)^3)^2*(2*(D+1:ℝ)^2*5^2) := by ring
           _ ≤ (2^23*Real.sqrt d)*(32*(3*C*k^2)^3)^2*(2*(15*k)^2*5^2) := by gcongr
           _ = _ := by dsimp only [A];ring
    have hz : k^2≤ k^14*Real.sqrt d := by
      apply (pow_le_pow_right₀ hk1 (by decide : 2≤14)).trans
      exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hk1) _) (Real.one_le_sqrt.mpr (by exact_mod_cast hd))
    have ht := mul_le_mul_of_nonneg_left hz hB
    linarith only [hu',hf L le_rfl,hf (L+1) (by omega),ht]
  let Z (v : Fin (m d)→ Fin d→ℝ) := ∑j,E j v
  have hi : Integrable Z μ := integrable_finsetSum _ (fun j _=>((hI _).add (hF _)).add (hF _))
  have hnon j v : 0≤ E j v := add_nonneg (add_nonneg (sq_nonneg _) (frobInner_self_nonneg _)) (frobInner_self_nonneg _)
  have hsum : (∫v,Z v ∂μ)≤2*k*((A+2*B)*(k^14*Real.sqrt d)) := by
    rw [show (∫v,Z v ∂μ)=_ from integral_finsetSum _ (fun j _=>((hI _).add (hF _)).add (hF _))]
    apply (Finset.sum_le_sum fun j _=>hb j).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  apply ((hi.div_const (R^2)).measure_le_integral (.of_forall fun v=>div_nonneg (Finset.sum_nonneg fun j _=>hnon j v) (sq_nonneg R)) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hsum (sq_nonneg R)).trans_eq ?_)
    have he : Real.sqrt (d:ℝ)*(d:ℝ)^(1/10:ℝ)=R^2 := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_add hd0,show R^2=(d:ℝ)^(3/10*2:ℝ) by dsimp only [R];rw [←Real.rpow_mul_natCast hd0.le];norm_num]
      norm_num
    rw [←he];dsimp only [k];field_simp
  · intro v hh
    apply (one_le_div (sq_pos_of_pos hR)).mpr
    by_contra! h
    apply hh
    have hi' (j : Fin (L+1)) : E j v≤ R^2 := (Finset.single_le_sum (f:=fun k=>E k v) (fun x _=>hnon x v) (Finset.mem_univ j)).trans h.le
    have hzero := hi' 0
    change ‖Y 1 v‖^2+F L v+F (L+1) v≤ R^2 at hzero
    have h0 (j) : 0≤ F j v := frobInner_self_nonneg _
    change (∀j≤ L,‖Y (j+1) v‖≤ R) ∧ F L v≤ R^2 ∧ F (L+1) v≤ R^2
    refine ⟨?_,by linarith only [hzero,sq_nonneg ‖Y 1 v‖,h0 (L+1)],by linarith only [hzero,sq_nonneg ‖Y 1 v‖,h0 L]⟩
    intro j hj
    let q : Fin (L+1) := ⟨j,by change j≤ L at hj;omega⟩
    apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
    have Hq := hi' q
    change ‖Y (j+1) v‖^2+F L v+F (L+1) v≤ R^2 at Hq
    linarith only [Hq,h0 L,h0 (L+1)]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `inverse_projection_row` -/

section

/-! # Physical row norm of the full inverse projection on the measured horizontal source -/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution JacobiKernel
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients FreshBoundaryCovariance CompressedLiftGram
  HorizontalSourceMoments PhysicalColumnLeverage
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private theorem projection_norm {d m : ℕ} (v : Fin m→ Fin d→ℝ) {γ : ℝ}
    (hγ : 1/4≤γ) (hu : γ≤3/4) (Y : ℕ→ Mat d) (L : ℕ) {R : ℝ} (hR : 0≤ R)
    (hp : ∀j≤ L,‖Y j‖≤ R)
    (hQ : QFBound (Y 0-offdiagInverseProjection v (Y 0)-(1-γ) • alternatingSeries Y L)
      (2100*((L:ℝ)+3)^2*R)) :
    ‖offdiagInverseProjection v (Y 0)‖≤(2100*((L:ℝ)+3)^2+(L:ℝ)+2)*R := by
  let U := (1-γ) • alternatingSeries Y L
  let D := Y 0-offdiagInverseProjection v (Y 0)-U
  have hD : ‖D‖≤2100*((L:ℝ)+3)^2*R := MiddleTailSourceVariance.norm_le_of_qfBound hQ (by positivity)
  have hs : ‖alternatingSeries Y L‖≤((L:ℝ)+1)*R := by
    apply (norm_sum_le _ _).trans
    calc _ ≤ ∑ _j∈Finset.range (L+1),R := by
           apply Finset.sum_le_sum
           intro j hj
           rw [norm_smul,Real.norm_eq_abs,abs_neg_one_pow,one_mul]
           exact hp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
         _ = _ := by simp
  have hU : ‖U‖≤((L:ℝ)+1)*R := by
    rw [show ‖U‖= |1-γ| *‖alternatingSeries Y L‖ by rw [←Real.norm_eq_abs,←norm_smul]]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans hs
  have hid : offdiagInverseProjection v (Y 0)=Y 0-U-D := by dsimp only [D];abel
  rw [hid]
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hp 0 (Nat.zero_le _)) hU)) hD)).trans_eq (by ring)

theorem inverse_projection_operator_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hbase : GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      ‖evaluateFramed v (horizontalSource c d)‖≤(d:ℝ)^(3/10:ℝ))) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      ‖offdiagInverseProjection v (evaluateFramed v (horizontalSource c d))‖≤(d:ℝ)^(71/200:ℝ)) := by
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/10-1/6-4*polynomialExponent)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hz := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<71/200-3/10-2*polynomialExponent)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply ((((raw_forcing_frob_good c ha hc hv).and (used_row_raw_good c ha hc hv)).and
    ((initial_hilbert_probability c ha hc hv).and (proper_stem_operator_probability c ha hc hv))).and
    (hbase.and (feedback_source_gates c ha hc hv))).mono
  filter_upwards [ha.aspect_range,hc,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),scalar_source_room c ha,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ),he.eventually_ge_atTop (16*2048^4),
    hz.eventually_ge_atTop (50000*2048^2)] with d hg h1 hcap hrow hk hd he hz v h
  let k : ℝ := K d
  let H := horizontalSource c d
  let L := T d
  let Y := measuredHorizontalStem H v
  let γ := aspect d (m d)
  let R := (d:ℝ)^(3/10:ℝ)
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hk1 : 1≤ k := Nat.one_le_cast.mpr hk
  have hk0 : 0≤ k := zero_le_one.trans hk1
  have hR : 0≤ R := Real.rpow_nonneg hd0.le _
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp only [γ,aspect];ring
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  have hU : 16*(d:ℝ)^(1/6:ℝ)*k^4≤ R := by
    have hp : k^4≤2048^4*(d:ℝ)^(4*polynomialExponent) := by
      simpa only [Nat.cast_ofNat] using
        polynomialDegree.pow_le_rpow hd 4
    calc _ ≤ 16*(d:ℝ)^(1/6:ℝ)*(2048^4*(d:ℝ)^(4*polynomialExponent)) := by gcongr
         _ = (16*2048^4)*((d:ℝ)^(1/6:ℝ)*(d:ℝ)^(4*polynomialExponent)) := by ring
         _ ≤ (d:ℝ)^(3/10-1/6-4*polynomialExponent:ℝ)*((d:ℝ)^(1/6:ℝ)*(d:ℝ)^(4*polynomialExponent)) :=
             mul_le_mul_of_nonneg_right he (by positivity)
         _ = R := by rw [←Real.rpow_add hd0,←Real.rpow_add hd0]; dsimp only [R]; congr 1; ring
  have hU2 : 256*((d:ℝ)^(1/3:ℝ)*k^8)≤ R^2 := by
    have hz := pow_le_pow_left₀ (by positivity : 0≤16*(d:ℝ)^(1/6:ℝ)*k^4) hU 2
    rwa [show (16*(d:ℝ)^(1/6:ℝ)*k^4)^2=256*((d:ℝ)^(1/3:ℝ)*k^8) by
      rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hd0.le,show (1/6:ℝ)*((2:ℕ):ℝ)=1/3 by norm_num];ring] at hz
  have hS : frobInner (seedForcing v γ Y) (seedForcing v γ Y)≤ R^2 := by
    rw [measuredHorizontalStem_seedForcing H hH v γ (fun τ hτ=>(Nat.le_add_right _ _).trans (hrow τ hτ)) hcal,
      frob_neg_self,horizontalInitialLiftError_eq_usedRow_sub_positive]
    apply le_trans _ hU2
    have hh := frob_scaled_sub_young 1 (usedRowCorrection v H) (horizontalPositiveInitialCollision H v)
    have hused : frobInner (usedRowCorrection v H) (usedRowCorrection v H)≤(d:ℝ)^(1/3:ℝ) := h.1.1.2
    have hinit : frobInner (horizontalPositiveInitialCollision H v) (horizontalPositiveInitialCollision H v)≤
        (d:ℝ)^(1/3:ℝ)*k^8 := h.1.2.1
    have hpos := Real.rpow_nonneg hd0.le (1/3:ℝ)
    nlinarith only [hh,hused,hinit,mul_le_mul_of_nonneg_left (one_le_pow₀ hk1 (n:=8)) hpos,hpos]
  have hE (j : ℕ) (hj : j< L) : frobInner (mpForcing v γ Y j) (mpForcing v γ Y j)≤ R^2 := by
    rw [measuredHorizontalStem_mpForcing H hH v γ hcal j L hrow hj,frob_neg_self]
    exact (h.1.1.1 j hj.le).trans hU2
  have hQ := (qfBound_typeA v hg.1 hg.2 h.2.2.1 Y (measuredHorizontalStem_symm H hH v)
    (measuredHorizontalStem_offdiag H v) L hR hS hE h.1.2.2.2.1 h.1.2.2.2.2).1
  have hp (j : ℕ) (hj : j≤ L) : ‖Y j‖≤ R := by
    cases j with
    | zero => simpa only [Y,measuredHorizontalStem_zero] using h.2.1
    | succ j => exact h.1.2.2.1 j (Nat.le_of_succ_le hj)
  have hnorm := projection_norm v hg.1 hg.2 Y L hR hp hQ
  simp only [Y,measuredHorizontalStem_zero] at hnorm
  apply hnorm.trans
  have hLk : (L:ℝ)≤ k := Nat.cast_le.mpr (show L≤ K d from hcap.2.2)
  have hL3 : (L:ℝ)+3≤4*k := by linarith only [hLk,hk1]
  have hcoef : 2100*((L:ℝ)+3)^2+(L:ℝ)+2≤50000*k^2 := by
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ)≤ L+3) hL3 2
    nlinarith only [hh,hLk,hk1,sq_nonneg (k-1)]
  have hP : k^2≤2048^2*(d:ℝ)^(2*polynomialExponent) := by
    simpa only [Nat.cast_ofNat] using
      polynomialDegree.pow_le_rpow hd 2
  calc _ ≤ 50000*k^2*R := mul_le_mul_of_nonneg_right hcoef hR
       _ ≤ 50000*(2048^2*(d:ℝ)^(2*polynomialExponent))*R := by gcongr
       _ = (50000*2048^2)*((d:ℝ)^(2*polynomialExponent)*R) := by ring
       _ ≤ (d:ℝ)^(71/200-3/10-2*polynomialExponent:ℝ)*((d:ℝ)^(2*polynomialExponent)*R) := mul_le_mul_of_nonneg_right hz (by positivity)
       _ = _ := by dsimp only [R];rw [←Real.rpow_add hd0,←Real.rpow_add hd0]; congr 1; ring

theorem inverse_projection_row_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hbase : GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      ‖evaluateFramed v (horizontalSource c d)‖≤(d:ℝ)^(3/10:ℝ))) :
    FullProjectionRowBound m (horizontalSource c) := by
  apply (inverse_projection_operator_probability c ha hc hv hbase).mono
  exact .of_forall fun _ v h i=>(erasedCross_transpose_euclidean_le v i _).trans h

theorem inverse_projection_rows_at_calibrated_samples :
    FullProjectionRowBound polynomialWitness.sampleMinus (horizontalSource polynomialWitness.primalCoefficients) ∧
    FullProjectionRowBound polynomialWitness.samplePlus (horizontalSource polynomialWitness.dualCoefficients) :=
  ⟨inverse_projection_row_probability _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h=>h.1)
    (retained_variance.mono fun _ h=>h.1.2) horizontal_operator_at_calibrated_samples.1,
   inverse_projection_row_probability _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h=>h.1)
    (retained_variance.mono fun _ h=>h.2.2) horizontal_operator_at_calibrated_samples.2⟩

end EllipsoidFitting.Quantitative.polynomialWitness

end
