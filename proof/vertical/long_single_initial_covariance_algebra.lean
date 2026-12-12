import proof.vertical.long_single_image_probability
import proof.vertical.long_masked_creation_moment
import graph.vertical.initial.derivative.terminal
import graph.vertical.tail_variance
import proof.vertical.long_double_decomposition
import proof.vertical.long_single_normal
import proof.vertical.long_single_defect_moment
import Mathlib.Algebra.MvPolynomial.Funext
import proof.vertical.long_single_initial_angular_source
import graph.h1
import graph.vertical.fresh.boundary
import graph.offdiag.lift

/-!
# Long single initial covariance algebra

This module collects the following parts, each in its own section:

- `long_single_image_bound`
- `long_single_initial_fresh_rows`
- `long_single_initial_angular_source_contraction`
- `long_single_initial_fresh_derivative`
- `long_single_initial_covariance_algebra`
-/

/-! ## `long_single_image_bound` -/

section

open Matrix Polynomial Filter MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  CompressedLiftGram MPInverse WrapTelescope HorizontalMPEvolution MPInsertion
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied Quantitative DoubleHit
  VerticalCoarseEnvelope HorizontalSpaceSupport HomogeneousSourceSlices SingleHitMoments GaussianCreationMoment DoubleHitMoments
variable {d m : ℕ}

theorem principalImageResponse_zero (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    principalImageResponse 0 v γ T=0 := by
  simp only [principalImageResponse,principalCreatedSource,stemSourcePolynomial,
    Finsupp.support_zero,Finset.sum_empty,neg_zero,map_zero,smul_zero,Finset.sum_const_zero]

/-- The original logarithmic cap absorbs the entire geometric convolution. -/
theorem eventually_principalImage_receiver_decay (κ : ℝ) (hκ : 1280≤κ) :
    ∀ᶠ d : ℕ in atTop, ∀N : ℕ,
      8000000*(mpLongInverseCap κ d N+1 : ℝ)^2*(15/16 : ℝ)^(mpLongInverseCap κ d N)≤
        (d : ℝ)^(-10 : ℝ) := by
  filter_upwards [eventually_mpInsertion_cubic_tail_sub_two_le κ hκ,
    tendsto_log_dimension.eventually_ge_atTop (1 : ℝ)] with d htail hlog N
  let T := mpLongInverseCap κ d N
  have hTceil : κ*Real.log (d : ℝ)≤(T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast
      (le_max_right N (Nat.ceil (κ*Real.log (d : ℝ)))))
  have hT : (640 : ℝ)≤ T := by nlinarith only [hTceil,hlog,hκ]
  have hTn : 2≤ T := by exact_mod_cast (show (2 : ℝ)≤ T by linarith)
  have hp : (15/16 : ℝ)^T≤(15/16 : ℝ)^(T-2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le T 2)
  have hfactor : 8000000*(T+1 : ℝ)^2≤50000*(T : ℝ)^3 := by
    have h1 : (T+1 : ℝ)^2≤4*(T : ℝ)^2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right hT (sq_nonneg (T : ℝ))
    nlinarith only [h1,h2]
  have hb := mul_le_mul hfactor hp (by positivity : (0 : ℝ)≤(15/16)^T) (by positivity)
  exact hb.trans (by simpa only [T,Nat.sub_add_cancel hTn] using htail N)

theorem principalImage_numeric_of_metadata (d T : ℕ) {C : ℝ}
    (hd : 1≤ d)
    (hmeta : primitiveFrobConstant^32*(T+1 : ℝ)^80*C^32≤(d : ℝ)/128) :
    128*(T+1 : ℝ)*C^32≤(d : ℝ)^61 := by
  have hT1 : (1 : ℝ)≤ T+1 := by have := Nat.cast_nonneg (α:=ℝ) T; linarith
  have hpow : (T+1 : ℝ)≤(T+1 : ℝ)^80 := by
    simpa only [pow_one] using pow_le_pow_right₀ hT1 (by omega : 1≤80)
  have hP : 1≤ primitiveFrobConstant^32 := by
    exact one_le_pow₀ (by norm_num [primitiveFrobConstant] : (1 : ℝ)≤ primitiveFrobConstant)
  have hlow : (T+1 : ℝ)*C^32≤ primitiveFrobConstant^32*(T+1 : ℝ)^80*C^32 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hpow.trans (le_mul_of_one_le_left (by positivity) hP)
  have hh : 128*(T+1 : ℝ)*C^32≤(d : ℝ) := by nlinarith only [hlow,hmeta]
  apply hh.trans
  simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ)≤ d by exact_mod_cast hd)
    (by omega : 1≤61)

/-- A complete bound for the positive-spectrum part of the actual principal
response, with the original source budget and no comparison premise. -/
theorem eventually_principalImageResponse_failure_le (κ : ℝ) (hκ : 1280≤κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0≤ A → 1≤ q →
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      ∀m : ℕ, (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (principalImageResponse H v γ (mpLongInverseCap κ d N))
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)}≤
        ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  filter_upwards [eventually_doubleHit_polynomial_metadata κ ((2 : ℝ)^145) 15
    (by linarith only [hκ]) (by positivity),eventually_principalImage_receiver_decay κ hκ,
    eventually_ge_atTop (4 : ℕ)]
    with d hmeta hdecay hd4 H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  obtain ⟨hd,hsmall,hnumeric⟩ := hmeta N Dv hbudget
  let T := mpLongInverseCap κ d N
  let F : ℝ := A*4^Dv
  let C : ℝ := (2 : ℝ)^145*(Dv+T+2 : ℝ)^15
  have hradius : F*(d : ℝ)^(-3/8 : ℝ)≤
      rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    dsimp only [F]
    gcongr
    norm_num
  by_cases hAz : A=0
  · have hHz : H=0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hH.2.2)
    have hRad : 0≤ rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N :=
      (show 0≤ F*(d : ℝ)^(-3/8 : ℝ) by dsimp [F]; positivity).trans hradius
    have he : {v : Fin m → Fin d → ℝ |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (principalImageResponse H v γ T)
          (rawGraphNoise d q N Dv A+tailEnvelope (1/16 : ℝ) N)}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      apply hv.2
      rw [hHz,principalImageResponse_zero]
      exact QFBound.zero hRad
    rw [show mpLongInverseCap κ d N=T from rfl,he,measure_empty]
    exact bot_le
  have hF : 0< F := by dsimp [F]; positivity
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  have hm : (m : ℝ)≤(d : ℝ)^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2≤1 := by linarith only [hcal,hγ1]
    exact (div_le_iff₀ (sq_pos_of_pos hdR)).mp hr |>.trans_eq (one_mul _)
  have hmoment (j : ℕ) (hj : j≤ T) :
      (∫v : Fin m → Fin d → ℝ,
        frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)^16
          ∂gaussianSample d m)≤(d : ℝ)*(C*F*(7/8 : ℝ)^j)^32 := by
    have hs := integral_jointCreated_stem_geometric_le hd hm H (horizontalSpace_support hH.1)
      (fun n v=>evaluate_framedSquareSlice_isSymm v H hH.1 n) hH.2.1 hA hH.2.2
      (by linarith only [hγ] : 0≤γ) hγ1 hcal hsmall j hj
    have he : (∫v : Fin m → Fin d → ℝ,
        frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)^16
          ∂gaussianSample d m)=
      ∫v : Fin m → Fin d → ℝ,frobInner
        (evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (stemSourcePolynomial H j)))
        (evalPolyMatrix (fun rc=>v rc.1 rc.2) (jointCreatedOperator (stemSourcePolynomial H j)))^16
          ∂gaussianSample d m := by
      simp only [principalCreatedSource,map_neg,frobInner_eq_sum,Matrix.neg_apply,neg_mul_neg]
    rw [he]
    apply hs.trans
    have hc := jointCreated_geometric_coefficient_le Dv T
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by dsimp [singleHitMomentNumerator,freshRowMomentConstant,columnOccupancyMomentConstant]; positivity)
    change (Dv+1 : ℝ)*(8*(singleHitMomentNumerator (4*(Dv+T))+1)*F*(7/8 : ℝ)^j)≤_
    calc
      _ = ((Dv+1 : ℝ)*8*(singleHitMomentNumerator (4*(Dv+T))+1))*F*(7/8 : ℝ)^j := by ring
      _ ≤ _ := by dsimp only [C];gcongr
  have hMean := integral_principalGeometricMomentSum_le H T (show 0≤ C by dsimp [C];positivity)
    hF.le hmoment
  have hnum := principalImage_numeric_of_metadata d T (by omega) hnumeric
  have hs := principalGeometricMomentSum_failure_le hd H T hF hMean hnum
  apply (measure_mono (μ:=gaussianSample d m) ?_).trans hs
  intro v hv
  by_contra hnot
  have hgood : principalGeometricMomentSum H v T≤(F^2*(d : ℝ)^4)^16 := le_of_not_gt hnot
  have hsource := principalGeometricMomentSum_controls_sources H v T (by positivity) hgood
  have hb := principalImageResponse_frob_le H v hγ hγ1 hv.1 T (by positivity) hsource
  have ht := pow_le_pow_left₀ (by positivity) (hdecay N) 2
  have henergy : F^2*(d : ℝ)^4≤ F^2*(d : ℝ)^8 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (show (1 : ℝ)≤ d by exact_mod_cast (show 1≤ d by omega)) (by omega : 4≤8)) (sq_nonneg F)
  have hsmall' : frobInner (principalImageResponse H v γ T) (principalImageResponse H v γ T)≤
      (F*(d : ℝ)^(-3/8 : ℝ))^2 := by
    apply hb.trans
    apply (mul_le_mul_of_nonneg_right ht (by positivity)).trans
    apply le_trans (b:=(4*((d : ℝ)^(-10 : ℝ))^2)*(F^2*(d : ℝ)^4))
    · nlinarith only [show 0≤((d : ℝ)^(-10 : ℝ))^2*(F^2*(d : ℝ)^4) by positivity]
    · exact terminal_energy_le_coarse_radius (by exact_mod_cast hd4) henergy
  exact hv.2 ((QFBound_of_frobInner_self_le (principalImageResponse_isSymm H v γ T)
    (by positivity) hsmall').mono hradius)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_initial_fresh_rows` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
variable {d m : ℕ}

noncomputable def freshSourceLinear (r : Fin m) :
    PolyMat (Fin m×Fin d) d→ₗ[ℝ]PolyMat (Fin m×Fin d) d :=
  LinearMap.id-(1/4 : ℝ) • rowNumberPolyMatrix r

theorem freshSourceLinear_apply (r : Fin m) (K : PolyMat (Fin m×Fin d) d) :
    freshSourceLinear r K=K-(1/4 : ℝ) • rowNumberPolyMatrix r K := rfl

theorem freshSourceLinear_source (τ : FramedShape) (hrow : τ.DegreeFourRows) (r : Fin m) :
    freshSourceLinear r (τ.toShape.matrixPolynomial d m)=
      ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r∉Set.range s then Matrix.single (c 0) (c 1) (sourceLabelPolynomial τ s c) else 0 := by
  rw [source_matrixPolynomial_eq_label_singles, map_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  rw [freshSourceLinear_apply, rowNumberPolyMatrix_single,
    rowNumberOperator_sourceLabel_degreeFour r τ hrow s c]
  by_cases hr : r∈Set.range s
  · simp only [ite_eq_left hr, ite_eq_right (not_not.mpr hr), Matrix.smul_single]
    norm_num only [smul_smul, show (1/4 : ℝ)*4=1 by norm_num, one_smul, sub_self]
  · simp only [ite_eq_right hr, ite_eq_left hr, zero_smul, Matrix.single_zero, smul_zero, sub_zero]

theorem freshSourceLinear_source_derivative_zero (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (r : Fin m) (a i j : Fin d) :
    MvPolynomial.pderiv (r,a) (freshSourceLinear r (τ.toShape.matrixPolynomial d m) i j)=0 := by
  rw [freshSourceLinear_source τ hrow r]
  simp only [Matrix.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro c _
  by_cases hr : r∉Set.range s
  · rw [ite_eq_left hr]
    simp only [Matrix.single_apply]
    split_ifs
    · exact sourceLabelPolynomial_pderiv_fresh τ s c r a hr
    · exact map_zero _
  · simp only [ite_eq_right hr, Matrix.zero_apply, map_zero]

theorem freshSourceLinear_framed_derivative_zero (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (r : Fin m) (a i j : Fin d) :
    MvPolynomial.pderiv (r,a) (freshSourceLinear r (framedPolynomial d m H) i j)=0 := by
  simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, Derivation.map_smul]
  apply Finset.sum_eq_zero
  intro τ hτ
  rw [freshSourceLinear_source_derivative_zero τ (hrow τ hτ) r a i j, smul_zero]

theorem freshSourceLinear_framed_eq_source_sub_occupied (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (r : Fin m) :
    freshSourceLinear r (framedPolynomial d m H)=
      framedPolynomial d m H-signedOccupiedSourceMatrix H r := by
  rw [freshSourceLinear_apply, signedOccupiedSourceMatrix_eq_quarter_rowNumber H hrow r]

theorem framedPolynomial_isSymm_of_evaluate (H : FramedCombination)
    (hsym : ∀v : Fin m→ Fin d→ℝ, (evaluateFramed v H).IsSymm) :
    (framedPolynomial d m H).IsSymm := by
  apply Matrix.ext
  intro i j
  apply MvPolynomial.funext
  intro x
  let v : Fin m→ Fin d→ℝ := fun r a=>x (r,a)
  have hx : (fun rc : Fin m×Fin d=>v rc.1 rc.2)=x := by funext rc; rfl
  rw [←hx]
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2) (framedPolynomial d m H j i)=
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (framedPolynomial d m H i j)
  rw [framedPolynomial_eval, framedPolynomial_eval]
  exact congrArg (fun M : Mat d=>M i j) (hsym v).eq

theorem freshSourceLinear_isSymm (r : Fin m) (K : PolyMat (Fin m×Fin d) d)
    (hK : K.IsSymm) : (freshSourceLinear r K).IsSymm := by
  apply Matrix.ext
  intro i j
  have he : K j i=K i j := congrArg (fun M : PolyMat (Fin m×Fin d) d=>M i j) hK.eq
  simp only [freshSourceLinear_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.smul_apply, rowNumberPolyMatrix_apply, he]

theorem sourceConstraintRow_derivative_of_fresh (r : Fin m) (i : Fin d)
    (K : PolyMat (Fin m×Fin d) d)
    (hfresh : ∀a b, MvPolynomial.pderiv (r,i) (K a b)=0) :
    MvPolynomial.pderiv (r,i) (sourceConstraintRow r K)=
      (∑b : Fin d, K i b*MvPolynomial.X (r,b))+
        ∑a : Fin d, MvPolynomial.X (r,a)*K a i := by
  simp only [sourceConstraintRow, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    MvPolynomial.pderiv_mul, hfresh, MvPolynomial.pderiv_X, Pi.single_apply,
    Prod.mk.injEq, true_and, mul_zero , add_zero ,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true ,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem freshClosedRow_framed_derivative (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows)
    (hsym : (framedPolynomial d m H).IsSymm) (r : Fin m) (i : Fin d) :
    MvPolynomial.pderiv (r,i) (freshClosedRow r (framedPolynomial d m H))=
      (2 : ℝ) • ∑a : Fin d, MvPolynomial.X (r,a)*
        (framedPolynomial d m H a i-signedOccupiedSourceMatrix H r a i) := by
  change MvPolynomial.pderiv (r,i)
    (sourceConstraintRow r (freshSourceLinear r (framedPolynomial d m H)))=_
  rw [sourceConstraintRow_derivative_of_fresh r i _
    (freshSourceLinear_framed_derivative_zero H hrow r i)]
  have hs := freshSourceLinear_isSymm r (framedPolynomial d m H) hsym
  have he (a : Fin d) : freshSourceLinear r (framedPolynomial d m H) i a=
      freshSourceLinear r (framedPolynomial d m H) a i :=
    congrArg (fun M : PolyMat (Fin m×Fin d) d=>M a i) hs.eq
  simp_rw [he, mul_comm (freshSourceLinear r (framedPolynomial d m H) _ _) (MvPolynomial.X _)]
  rw [freshSourceLinear_framed_eq_source_sub_occupied H hrow r]
  simp only [Matrix.sub_apply]
  module

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_initial_angular_source_contraction` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
set_option maxRecDepth 4096

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy
  MPInsertion.GaussianIBP CompressedLiftGram
variable {d m : ℕ}

theorem sum_angularGenerator_sandwich (K : PolyMat (Fin m×Fin d) d) :
    (∑a : Fin d,∑b : Fin d,angularGenerator (m:=m) a b*K*angularGenerator a b)=
      (2 : ℝ) • (Kᵀ-Matrix.diagonal (fun _ : Fin d=>K.trace)) := by
  have hterm (a b : Fin d) : angularGenerator (m:=m) a b*K*angularGenerator a b=
      Matrix.single b a (K a b)-Matrix.single b b (K a a)-
        Matrix.single a a (K b b)+Matrix.single a b (K b a) := by
    simp only [angularGenerator,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.single_mul_mul_single,one_mul,mul_one]
    abel
  have htranspose : (∑a : Fin d,∑b : Fin d,Matrix.single a b (K b a))=Kᵀ :=
    Matrix.sum_sum_single _
  have htranspose' : (∑a : Fin d,∑b : Fin d,Matrix.single b a (K a b))=Kᵀ := by
    rw [Finset.sum_comm]
    exact htranspose
  have hdiag : (∑a : Fin d,∑b : Fin d,Matrix.single b b (K a a))=
      Matrix.diagonal (fun _ : Fin d=>K.trace) := by
    simp only [Matrix.sum_single_eq_diagonal]
    apply Matrix.ext
    intro u v
    by_cases huv : u=v
    · subst v
      simp only [Matrix.sum_apply,Matrix.diagonal_apply_eq,Matrix.trace,Matrix.diag_apply]
    · simp only [Matrix.sum_apply,Matrix.diagonal_apply_ne _ huv,Finset.sum_const_zero]
  have hdiag' : (∑a : Fin d,∑b : Fin d,Matrix.single a a (K b b))=
      Matrix.diagonal (fun _ : Fin d=>K.trace) := by
    rw [Finset.sum_comm]
    exact hdiag
  simp only [hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    htranspose,htranspose',hdiag,hdiag']
  module

theorem sum_angularGenerator_square :
    (∑a : Fin d,∑b : Fin d,angularGenerator (m:=m) a b*angularGenerator a b)=
      (2-2*(d : ℝ)) • (1 : PolyMat (Fin m×Fin d) d) := by
  have hh := sum_angularGenerator_sandwich (1 : PolyMat (Fin m×Fin d) d)
  simp only [Matrix.mul_one,Matrix.transpose_one,Matrix.trace_one,Fintype.card_fin] at hh
  rw [hh]
  apply Matrix.ext
  intro u v
  by_cases huv : u=v
  · subst v
    simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq]
    simp only [Algebra.smul_def,map_sub,map_mul,map_ofNat,map_natCast]
    ring
  · simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply_ne huv,
      Matrix.diagonal_apply_ne _ huv,sub_zero,smul_zero]

theorem sum_angularGenerator_double_commutator (K : PolyMat (Fin m×Fin d) d) :
    (∑a : Fin d,∑b : Fin d,
      (angularGenerator (m:=m) a b*(angularGenerator a b*K-K*angularGenerator a b)-
        (angularGenerator a b*K-K*angularGenerator a b)*angularGenerator a b))=
      (4 : ℝ) • (Matrix.diagonal (fun _ : Fin d=>K.trace)+K-Kᵀ)-
        (4*(d : ℝ)) • K := by
  have he (a b : Fin d) :
      angularGenerator (m:=m) a b*(angularGenerator a b*K-K*angularGenerator a b)-
        (angularGenerator a b*K-K*angularGenerator a b)*angularGenerator a b=
      (angularGenerator a b*angularGenerator a b)*K-
        (2 : ℝ) • (angularGenerator a b*K*angularGenerator a b)+
        K*(angularGenerator a b*angularGenerator a b) := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    module
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.smul_sum,
    ←Matrix.sum_mul,←Matrix.mul_sum]
  rw [sum_angularGenerator_square,sum_angularGenerator_sandwich]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  module

theorem sum_angularGenerator_double_commutator_of_symm_trace_zero
    (K : PolyMat (Fin m×Fin d) d) (hK : K.IsSymm) (htrace : K.trace=0) :
    (∑a : Fin d,∑b : Fin d,
      (angularGenerator (m:=m) a b*(angularGenerator a b*K-K*angularGenerator a b)-
        (angularGenerator a b*K-K*angularGenerator a b)*angularGenerator a b))=
      -(4*(d : ℝ)) • K := by
  rw [sum_angularGenerator_double_commutator,htrace,hK.eq]
  simp only [Matrix.diagonal_zero,zero_add,sub_self,smul_zero,zero_sub,neg_smul]

noncomputable def covariantAngularSource (a b : Fin d)
    (K : PolyMat (Fin m×Fin d) d) : PolyMat (Fin m×Fin d) d :=
  angularPolyMatrix a b K-(angularGenerator a b*K-K*angularGenerator a b)

theorem angularPolyMatrix_angularGenerator (a b c e : Fin d) :
    angularPolyMatrix (m:=m) a b (angularGenerator c e)=0 := by
  ext i j
  simp only [angularPolyMatrix_apply,angularGenerator,Matrix.sub_apply,map_sub,
    Matrix.single_apply,apply_ite,map_zero,Derivation.map_one_eq_zero]
  split_ifs <;> simp

theorem covariantAngularSource_twice (a b : Fin d)
    (K : PolyMat (Fin m×Fin d) d) :
    covariantAngularSource a b (covariantAngularSource a b K)=
      angularPolyMatrix a b (angularPolyMatrix a b K)-
        (2 : ℝ) • (angularGenerator a b*angularPolyMatrix a b K-
          angularPolyMatrix a b K*angularGenerator a b)+
        (angularGenerator a b*(angularGenerator a b*K-K*angularGenerator a b)-
          (angularGenerator a b*K-K*angularGenerator a b)*angularGenerator a b) := by
  simp only [covariantAngularSource,map_sub,angularPolyMatrix_mul,
    angularPolyMatrix_angularGenerator,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    Matrix.mul_sub,Matrix.sub_mul]
  module

/-- The pure physical commutator is contracted exactly. In particular its
ordered-pair sum is linear in d, rather than a sum of d² unrelated terms. -/
theorem sum_covariantAngularSource_twice (K : PolyMat (Fin m×Fin d) d)
    (hK : K.IsSymm) (htrace : K.trace=0) :
    (∑a : Fin d,∑b : Fin d,covariantAngularSource a b (covariantAngularSource a b K))=
      (∑a : Fin d,∑b : Fin d,angularPolyMatrix a b (angularPolyMatrix a b K))-
        (2 : ℝ) • (∑a : Fin d,∑b : Fin d,
          (angularGenerator a b*angularPolyMatrix a b K-
            angularPolyMatrix a b K*angularGenerator a b))-
        (4*(d : ℝ)) • K := by
  simp only [covariantAngularSource_twice,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.smul_sum]
  have hh := sum_angularGenerator_double_commutator_of_symm_trace_zero K hK htrace
  simp only [Finset.sum_sub_distrib] at hh
  rw [hh]
  module

theorem angular_sourceConstraintRow_eq_covariantAngularSource (a b : Fin d)
    (K : PolyMat (Fin m×Fin d) d) (r : Fin m) :
    angularDerivative a b (sourceConstraintRow r K)=
      sourceConstraintRow r (covariantAngularSource a b K) := by
  rw [angular_sourceConstraintRow_eq_covariant_defect]
  congr 1
  unfold covariantAngularSource angularGenerator
  abel

theorem framedPolynomial_trace_zero_contraction (H : FramedCombination) :
    (framedPolynomial d m H).trace=0 := by
  simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.trace_sum,Matrix.trace_smul]
  apply Finset.sum_eq_zero
  intro τ _
  have hz : (τ.toShape.matrixPolynomial d m).trace=0 := by
    rw [source_matrixPolynomial_eq_label_singles]
    simp only [Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro c _
    exact Matrix.trace_single_eq_of_ne (c 0) (c 1) (sourceLabelPolynomial τ s c)
      (c.injective.ne (by norm_num))
  rw [hz,smul_zero]

/-- Exact contraction of the actual horizontal source Hessian. The
physical commutator contributes the explicit -4d times the original
constraint; no source or test derivative has been suppressed. -/
theorem doubleOccupiedAngularHessian_eq_contracted_physical_source
    (H : FramedCombination) (hH : H∈horizontalSpace) (r : Fin m) :
    doubleOccupiedAngularHessian (d:=d) H r=
      sourceConstraintRow r
        ((∑a : Fin d,∑b : Fin d,
          angularPolyMatrix a b (angularPolyMatrix a b (framedPolynomial d m H)))-
          (2 : ℝ) • (∑a : Fin d,∑b : Fin d,
            (angularGenerator a b*angularPolyMatrix a b (framedPolynomial d m H)-
              angularPolyMatrix a b (framedPolynomial d m H)*angularGenerator a b)))-
        (4*(d : ℝ)) • originalConstraintPolynomial H r := by
  rw [doubleOccupiedAngularHessian_horizontal_eq_actual_source_Casimir H hH]
  have hK : (framedPolynomial d m H).IsSymm :=
    SingleHitDefect.framedPolynomial_isSymm_of_evaluate H
      (fun v=>VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v H hH)
  have hh := congrArg (sourceConstraintRow r)
    (sum_covariantAngularSource_twice (framedPolynomial d m H) hK
      (framedPolynomial_trace_zero_contraction H))
  simp only [map_sum,map_sub,map_smul] at hh
  have hc : sourceConstraintRow r (framedPolynomial d m H)=originalConstraintPolynomial H r := rfl
  rw [hc] at hh
  change (∑a : Fin d,∑b : Fin d,angularDerivative a b (angularDerivative a b
    (sourceConstraintRow r (framedPolynomial d m H)))) = _
  simp only [angular_sourceConstraintRow_eq_covariantAngularSource]
  simpa only [map_sub,map_sum,map_smul] using hh

theorem angularDerivative_swap_apply (a b : Fin d) (P : SamplePoly d m) :
    angularDerivative a b P= -angularDerivative b a P := by
  rw [angularDerivative_eq_sum_pderiv,angularDerivative_eq_sum_pderiv,
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

private theorem generator_left_apply (a b u v : Fin d)
    (K : PolyMat (Fin m×Fin d) d) :
    (angularGenerator (m:=m) a b*K) u v=
      (if u=b then K a v else 0)-(if u=a then K b v else 0) := by
  have hs (i j : Fin d) : (Matrix.single i j (1 : SamplePoly d m)*K) u v=
      if u=i then K j v else 0 := by
    by_cases hui : u=i
    · subst u
      rw [Matrix.single_mul_apply_same]
      simp only [one_mul,ite_true]
    · rw [Matrix.single_mul_apply_of_ne 1 i j u v hui K,ite_eq_right hui]
  rw [angularGenerator,Matrix.sub_mul]
  change (Matrix.single b a (1 : SamplePoly d m)*K) u v-
    (Matrix.single a b (1 : SamplePoly d m)*K) u v=_
  rw [hs,hs]

private theorem generator_right_apply (a b u v : Fin d)
    (K : PolyMat (Fin m×Fin d) d) :
    (K*angularGenerator (m:=m) a b) u v=
      (if v=a then K u b else 0)-(if v=b then K u a else 0) := by
  have hs (i j : Fin d) : (K*Matrix.single i j (1 : SamplePoly d m)) u v=
      if v=j then K u i else 0 := by
    by_cases hvj : v=j
    · subst v
      rw [Matrix.mul_single_apply_same]
      simp only [mul_one,ite_true]
    · rw [Matrix.mul_single_apply_of_ne 1 i j u v hvj K,ite_eq_right hvj]
  rw [angularGenerator,Matrix.mul_sub]
  change (K*Matrix.single b a (1 : SamplePoly d m)) u v-
    (K*Matrix.single a b (1 : SamplePoly d m)) u v=_
  rw [hs,hs]

noncomputable def boundaryAngularDivergence (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun u v=>
  (∑c : Fin d,angularDerivative u c (K c v))+
    (∑c : Fin d,angularDerivative v c (K u c))

/-- The mixed angular commutator contracts to derivatives at the two
actual matrix boundaries; there is no residual sum over d² free pairs. -/
theorem sum_angularGenerator_derivative_commutator
    (K : PolyMat (Fin m×Fin d) d) :
    (∑a : Fin d,∑b : Fin d,
      (angularGenerator a b*angularPolyMatrix a b K-
        angularPolyMatrix a b K*angularGenerator a b))=
      (-2 : ℝ) • boundaryAngularDivergence K := by
  apply Matrix.ext
  intro u v
  have hl : (∑a : Fin d,angularDerivative a u (K a v))=
      -(∑a : Fin d,angularDerivative u a (K a v)) := by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun a _=>angularDerivative_swap_apply a u _)
  have hr : (∑a : Fin d,angularDerivative a v (K u a))=
      -(∑a : Fin d,angularDerivative v a (K u a)) := by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun a _=>angularDerivative_swap_apply a v _)
  simp only [Matrix.sum_apply,Matrix.sub_apply,generator_left_apply,generator_right_apply,
    angularPolyMatrix_apply,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.sum_ite_irrel,Finset.mem_univ,ite_true,Finset.sum_const_zero,
    Matrix.smul_apply,boundaryAngularDivergence,hl,hr]
  module

/-- The fully contracted source Casimir, written using its actual two
boundary divergences and its explicit scalar source contact. -/
theorem doubleOccupiedAngularHessian_eq_boundary_divergence
    (H : FramedCombination) (hH : H∈horizontalSpace) (r : Fin m) :
    doubleOccupiedAngularHessian (d:=d) H r=
      sourceConstraintRow r
        ((∑a : Fin d,∑b : Fin d,
          angularPolyMatrix a b (angularPolyMatrix a b (framedPolynomial d m H)))+
          (4 : ℝ) • boundaryAngularDivergence (framedPolynomial d m H))-
        (4*(d : ℝ)) • originalConstraintPolynomial H r := by
  rw [doubleOccupiedAngularHessian_eq_contracted_physical_source H hH r,
    sum_angularGenerator_derivative_commutator]
  congr 2
  module

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_single_initial_fresh_derivative` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
variable {d m : ℕ}

noncomputable def freshOuterDerivativePolynomial (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun i j=>if i=j then 0 else
      (d : ℝ)⁻¹ • ∑r : Fin m,
        (MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) (freshClosedRow r K)+
          MvPolynomial.X (r,i)*MvPolynomial.pderiv (r,j) (freshClosedRow r K))

noncomputable def fullQuadraticPolynomial (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun i j=>(d : ℝ)⁻¹ •
      ∑r : Fin m, ∑a : Fin d, MvPolynomial.X (r,i)*MvPolynomial.X (r,a)*K a j

noncomputable def scaledSampleCovariancePolynomial : PolyMat (Fin m×Fin d) d :=
  fun i j=>(d : ℝ)⁻¹ • ∑r : Fin m, MvPolynomial.X (r,i)*MvPolynomial.X (r,j)

theorem fullQuadraticPolynomial_eq_covariance_mul (K : PolyMat (Fin m×Fin d) d) :
    fullQuadraticPolynomial K=scaledSampleCovariancePolynomial*K := by
  apply Matrix.ext
  intro i j
  simp only [fullQuadraticPolynomial, scaledSampleCovariancePolynomial, Matrix.mul_apply,
    smul_mul_assoc, Finset.sum_mul, ←Finset.smul_sum]
  congr 1
  exact Finset.sum_comm

theorem scaledSampleCovariancePolynomial_isSymm :
    (scaledSampleCovariancePolynomial (d:=d) (m:=m)).IsSymm := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply, scaledSampleCovariancePolynomial, mul_comm]

noncomputable def occupiedOuterDerivativePolynomial (H : FramedCombination) :
    PolyMat (Fin m×Fin d) d := fun i j=>if i=j then 0 else
      (2 : ℝ) • (signedOccupiedQuadratic H (i,j)+signedOccupiedQuadratic H (j,i))

noncomputable def fullOuterCovariancePolynomial (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun i j=>if i=j then 0 else
      (2 : ℝ) • (fullQuadraticPolynomial K i j+fullQuadraticPolynomial K j i)

theorem fullOuterCovariancePolynomial_eq_anticommutator
    (K : PolyMat (Fin m×Fin d) d) (hK : K.IsSymm) :
    fullOuterCovariancePolynomial K=fun (i j : Fin d)=>if i=j then 0 else
      (2 : ℝ) • ((scaledSampleCovariancePolynomial (d:=d) (m:=m)*K+
        K*scaledSampleCovariancePolynomial (d:=d) (m:=m)) i j) := by
  unfold fullOuterCovariancePolynomial
  rw [fullQuadraticPolynomial_eq_covariance_mul]
  apply Matrix.ext
  intro i j
  by_cases hij : i=j
  · simp only [ite_eq_left hij]
  · simp only [ite_eq_right hij, Matrix.add_apply]
    congr 2
    have hs := congrArg (fun M : PolyMat (Fin m×Fin d) d=>M i j)
      (Matrix.transpose_mul scaledSampleCovariancePolynomial K)
    simpa only [Matrix.transpose_apply, hK.eq, scaledSampleCovariancePolynomial_isSymm.eq] using hs

theorem freshQuadratic_contraction_eq_full_sub_occupied (H : FramedCombination) (i j : Fin d) :
    (d : ℝ)⁻¹ • (∑r : Fin m, MvPolynomial.X (r,i)*
      ∑a : Fin d, MvPolynomial.X (r,a)*
        (framedPolynomial d m H a j-signedOccupiedSourceMatrix H r a j))=
      fullQuadraticPolynomial (framedPolynomial d m H) i j-signedOccupiedQuadratic H (i,j) := by
  simp only [fullQuadraticPolynomial, signedOccupiedQuadratic, normalizedOccupiedQuadratic,
    mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, smul_sub, mul_assoc]

/-- The actual fresh outer derivative is the full covariance response
minus the literal occupied field already controlled by its source moment. -/
theorem freshOuterDerivative_eq_covariance_sub_occupied (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hsym : (framedPolynomial d m H).IsSymm) :
    freshOuterDerivativePolynomial (framedPolynomial d m H)=
      fullOuterCovariancePolynomial (framedPolynomial d m H)-occupiedOuterDerivativePolynomial H := by
  apply Matrix.ext
  intro i j
  simp only [freshOuterDerivativePolynomial, fullOuterCovariancePolynomial,
    occupiedOuterDerivativePolynomial, Matrix.sub_apply]
  by_cases hij : i=j
  · simp only [ite_eq_left hij, sub_zero]
  · simp only [ite_eq_right hij, freshClosedRow_framed_derivative H hrow hsym,
      mul_smul_comm, Finset.sum_add_distrib, ←Finset.smul_sum]
    have hi := freshQuadratic_contraction_eq_full_sub_occupied (d:=d) (m:=m) H i j
    have hj := freshQuadratic_contraction_eq_full_sub_occupied (d:=d) (m:=m) H j i
    linear_combination (norm:=module) (2 : ℝ) • hi + (2 : ℝ) • hj

theorem freshOuterDerivative_horizontal_eq_covariance_sub_occupied (H : FramedCombination)
    (hH : H∈horizontalSpace) :
    freshOuterDerivativePolynomial (framedPolynomial d m H)=
      fullOuterCovariancePolynomial (framedPolynomial d m H)-occupiedOuterDerivativePolynomial H := by
  apply freshOuterDerivative_eq_covariance_sub_occupied H
  · intro τ hτ
    exact InitialWrapHermite.degreeFourRows_of_horizontalShape
      (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ)
  · exact framedPolynomial_isSymm_of_evaluate H
      (fun v=>VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v H hH)

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_initial_covariance_algebra` -/

section

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof MPInsertion.GaussianIBP H1Covariance
  CompressedLiftGram MiddleTailSourceVariance
variable {d m : ℕ}

noncomputable def fullOuterCovarianceInitial (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  evalPolyMatrix (fun rc => v rc.1 rc.2) (fullOuterCovariancePolynomial (framedPolynomial d m H))

/-- This is the literal full outer derivative field, centered at its
deterministic covariance mean. The correct coefficient is 2γ. -/
theorem fullOuterCovarianceInitial_sub_mean (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) :
    fullOuterCovarianceInitial H v - (2*γ) • evaluateFramed v H =
      SeedAlgebra.seedOffDiag ((2 : ℝ) •
        (centeredSampleCovariance v * evaluateFramed v H +
          evaluateFramed v H * centeredSampleCovariance v)) := by
  have hK := VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v H hH
  have hEval : evalPolyMatrix (fun rc => v rc.1 rc.2) (framedPolynomial d m H) =
      evaluateFramed v H := by
    ext i j
    exact framedPolynomial_eval H v i j
  have hS : evalPolyMatrix (fun rc => v rc.1 rc.2)
      (scaledSampleCovariancePolynomial (d := d) (m := m)) =
      centeredSampleCovariance v + (γ/2) • (1 : Mat d) := by
    rw [centeredSampleCovariance_eq, hcal]
    have he : evalPolyMatrix (fun rc => v rc.1 rc.2)
        (scaledSampleCovariancePolynomial (d := d) (m := m)) =
        (d : ℝ)⁻¹ • ∑r, Matrix.vecMulVec (v r) (v r) := by
      ext i j
      simp only [evalPolyMatrix_apply, scaledSampleCovariancePolynomial,
        MvPolynomial.smul_eval, map_sum, map_mul, MvPolynomial.eval_X,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [he]
    module
  have hdiag (i : Fin d) : evaluateFramed v H i i = 0 := by
    simp only [evaluateFramed, Finsupp.linearCombination_apply, Finsupp.sum,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, FramedShape.matrix_diag_eq_zero,
      mul_zero, Finset.sum_const_zero]
  have hQ : evalPolyMatrix (fun rc => v rc.1 rc.2)
      (fullQuadraticPolynomial (framedPolynomial d m H)) =
      (centeredSampleCovariance v + (γ/2) • (1 : Mat d))*evaluateFramed v H := by
    rw [fullQuadraticPolynomial_eq_covariance_mul, map_mul, hS, hEval]
  have hQentry (i j : Fin d) :
      MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (fullQuadraticPolynomial (framedPolynomial d m H) i j) =
      ((centeredSampleCovariance v + (γ/2) • (1 : Mat d))*evaluateFramed v H) i j :=
    congrArg (fun M : Mat d => M i j) hQ
  have hCS : (centeredSampleCovariance v + (γ/2) • (1 : Mat d)).IsSymm :=
    (centeredSampleCovariance_isSymm v).add (Matrix.isSymm_one.smul _)
  have hQT (i j : Fin d) :
      ((centeredSampleCovariance v + (γ/2) • (1 : Mat d))*evaluateFramed v H) j i =
      (evaluateFramed v H*(centeredSampleCovariance v + (γ/2) • (1 : Mat d))) i j := by
    have hh := congrArg (fun M : Mat d => M i j)
      (Matrix.transpose_mul (centeredSampleCovariance v + (γ/2) • (1 : Mat d))
        (evaluateFramed v H))
    simpa only [Matrix.transpose_apply, hCS.eq, hK.eq] using hh
  unfold fullOuterCovarianceInitial
  ext i j
  change MvPolynomial.eval (fun rc => v rc.1 rc.2)
    (fullOuterCovariancePolynomial (framedPolynomial d m H) i j) -
      (2*γ)*evaluateFramed v H i j =
    if i=j then 0 else (2 : ℝ)*
      ((centeredSampleCovariance v*evaluateFramed v H+
        evaluateFramed v H*centeredSampleCovariance v) i j)
  rw [fullOuterCovariancePolynomial]
  by_cases hij : i=j
  · subst j
    simp [hdiag]
  · simp only [ite_eq_right hij, MvPolynomial.smul_eval, map_add ]
    rw [hQentry i j, hQentry j i, hQT i j]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem qfBound_of_symmetric_norm {A : Mat d} {a : ℝ}
    (hA : A.IsSymm) (ha : ‖A‖ ≤ a) : QFBound A a := by
  by_cases hd : d = 0
  · subst d
    exact ⟨hA, fun x => by simp⟩
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  have hs : IsSelfAdjoint A := (isHermitian_iff_isSymm.mpr hA).isSelfAdjoint
  have hh : QFBound (cfc (id : ℝ → ℝ) A) a := QFBound_cfc hA fun x hx => by
    simpa only [id_eq, Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hx).trans ha
  simpa only [cfc_id ℝ A hs] using hh

/-- Both norms concern the same original sample; no independence is used.
Removing the diagonal is paid explicitly by the factor eight. -/
theorem fullOuterCovarianceInitial_centered_qfBound (H : FramedCombination)
    (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ) {γ c R : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hc : ‖centeredSampleCovariance v‖ ≤ c) (hR : ‖evaluateFramed v H‖ ≤ R) :
    QFBound (fullOuterCovarianceInitial H v - (2*γ) • evaluateFramed v H) (8*c*R) := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hK := VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v H hH
  have hC := centeredSampleCovariance_isSymm v
  have hnorm : ‖centeredSampleCovariance v * evaluateFramed v H +
      evaluateFramed v H * centeredSampleCovariance v‖ ≤ 2*c*R := by
    apply (norm_add_le _ _).trans
    have hleft := (norm_mul_le _ _).trans (mul_le_mul hc hR (norm_nonneg _) hc0)
    have hright := (norm_mul_le _ _).trans (mul_le_mul hR hc (norm_nonneg _) hR0)
    nlinarith only [hleft, hright]
  have hsym : (centeredSampleCovariance v * evaluateFramed v H +
      evaluateFramed v H * centeredSampleCovariance v).IsSymm := by
    change (_ + _)ᵀ = _
    rw [transpose_add, transpose_mul, transpose_mul, hC.eq, hK.eq]
    exact add_comm _ _
  have hh := qfBound_seedOffDiag ((qfBound_of_symmetric_norm hsym hnorm).smul (2 : ℝ))
  rw [fullOuterCovarianceInitial_sub_mean H hH v hcal]
  convert hh using 1
  norm_num
  ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
