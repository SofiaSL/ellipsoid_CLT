import proof.initial.ridge
import graph.vertical.initial.derivative.divergence
import graph.offdiag.gram.window.power_tail
import graph.vertical.fresh.boundary_eventual
import graph.vertical.receiver_leave_one_row
import graph.vertical.geometric_mass_envelope

/-!
# Ridge receiver moment

This module collects the following parts, each in its own section:

- `ridge_global_moment`
- `ridge_bad_window`
- `ridge_receiver_ward`
- `ridge_receiver_moment`
-/

/-! ## `ridge_global_moment` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  VerticalInverse GaussianLinearHilbertMoment MiddleTailSourceVariance
  GaussianPolynomialEnergy OriginalEstimatesProof.CorePhysical
variable {d m : ℕ}

theorem integral_mul_le_of_square_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f g : Ω→ℝ} {A B : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf0 : ∀x,0≤ f x) (hg0 : ∀x,0≤ g x)
    (hfi : Integrable (fun x=>f x^2) μ) (hgi : Integrable (fun x=>g x^2) μ)
    (hA : 0≤ A) (hB : 0≤ B)
    (hfa : (∫x,f x^2 ∂μ)≤ A^2) (hgb : (∫x,g x^2 ∂μ)≤ B^2) :
    (∫x,f x*g x ∂μ)≤ A*B := by
  have hfm : MemLp f (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hf).mpr hfi
  have hgm : MemLp g (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hg).mpr hgi
  have hh:=integral_mul_le_Lp_mul_Lq_of_nonneg
    (by norm_num [Real.holderConjugate_iff] : (2 : ℝ).HolderConjugate 2)
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hfm hgm
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at hh
  exact hh.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hA,hfa⟩)
    (Real.sqrt_le_iff.mpr ⟨hB,hgb⟩) (Real.sqrt_nonneg _) hA)

-- This proof exceeds Lean's default recursion depth.
set_option maxRecDepth 10000 in
theorem integral_ridgeDerivativeInsertion_norm64_le_finite
    (hReg : RidgePolynomialRegularity) (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace) {F R : ℝ}
    (hF : 0≤ F) (hR : 0≤ R)
    (hc : (∫v : Fin m→ Fin d→ℝ,
      (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v)^64
        ∂gaussianSample d m)≤(d : ℝ)*R^128)
    (hk : (∫v : Fin m→ Fin d→ℝ,‖evaluateFramed v H‖^128 ∂gaussianSample d m)≤(d : ℝ)*F^128) :
    (∫v : Fin m→ Fin d→ℝ,‖ridgeDerivativeInsertion H v‖^64 ∂gaussianSample d m)≤
      (2 : ℝ)^127*((ridgeLength d : ℝ)^64*(256*(m : ℝ))^64*(d : ℝ)*R^64+
        (d : ℝ)^64*(ridgeLength d : ℝ)^128*(1024*(m : ℝ))^256*(d : ℝ)*F^64) := by
  let S:=sampleSquaredNormSum (d:=d) (m:=m)
  let E:=fun v : Fin m→ Fin d→ℝ=>sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v
  let K:=fun v : Fin m→ Fin d→ℝ=>‖evaluateFramed v H‖
  let L : ℝ:=ridgeLength d
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hd2 : (d : ℝ)≤(d : ℝ)^2 := by nlinarith
  have hEp : IsPolyFn E := by
    unfold E dotProduct
    exact IsPolyFn.sum Finset.univ (fun r _=>(sourceDerivativeInitialCoordinates_isPolyFn H hH r).mul
      (sourceDerivativeInitialCoordinates_isPolyFn H hH r))
  have hS0 (v) : 0≤ S v:=sampleSquaredNormSum_nonneg v
  have hE0 (v) : 0≤ E v:=by dsimp [E]; simpa using dotProduct_star_self_nonneg (sourceDerivativeInitialCoordinates H v)
  have hK0 (v) : 0≤ K v:=norm_nonneg _
  have hKi (n : ℕ) : Integrable (fun v=>K v^n) (gaussianSample d m):=
    integrable_polynomial_matrix_norm_pow _ (evaluateFramed_isPolyFn H) n
  have hSi (n : ℕ) : Integrable (fun v=>S v^n) (gaussianSample d m):=
    (sampleSquaredNormSum_isPolyFn.pow n).integrable
  have hEi (n : ℕ) : Integrable (fun v=>E v^n) (gaussianSample d m):=
    sourceDerivativeInitialCoordinates_energy_integrable H hH n
  have hSc : Continuous S:=sampleSquaredNormSum_isPolyFn.continuous
  have hEc : Continuous E:=hEp.continuous
  have hKmeas : Measurable K:=(continuous_polynomial_matrix _ (evaluateFramed_isPolyFn H)).norm.measurable
  have hSm (n : ℕ) : AEStronglyMeasurable (fun v=>S v^n) (gaussianSample d m) := by
    have ht:=(hSc.pow n).aestronglyMeasurable (μ:=gaussianSample d m)
    have he : S^n=(fun v=>S v^n) := by funext v; simp only [Pi.pow_apply]
    rw [he] at ht
    exact ht
  have hEm (n : ℕ) : AEStronglyMeasurable (fun v=>E v^n) (gaussianSample d m) := by
    have ht:=(hEc.pow n).aestronglyMeasurable (μ:=gaussianSample d m)
    have he : E^n=(fun v=>E v^n) := by funext v; simp only [Pi.pow_apply]
    rw [he] at ht
    exact ht
  have hKm (n : ℕ) : AEStronglyMeasurable (fun v=>K v^n) (gaussianSample d m) := by
    simpa only [Pi.pow_apply] using (hKmeas.pow_const n).aestronglyMeasurable
  have hprod1 : (∫v,S v^64*E v^32 ∂gaussianSample d m)≤
      (256*(m : ℝ))^64*((d : ℝ)*R^64) := by
    apply integral_mul_le_of_square_integral_le _ (f:=fun v=>S v^64) (g:=fun v=>E v^32) (A:=(256*(m : ℝ))^64) (B:=(d : ℝ)*R^64)
      (hSm 64)
      (hEm 32)
      (fun _=>by positivity) (fun _=>by positivity)
    · simpa only [←pow_mul] using hSi 128
    · simpa only [←pow_mul] using hEi 64
    · positivity
    · positivity
    · have hs:=integral_sampleSquaredNormSum_pow_le (m:=m) hd 128
      norm_num only [Nat.cast_ofNat,show (2 : ℝ)*128=256 by norm_num] at hs
      simpa only [←pow_mul] using hs
    · simp only [←pow_mul,mul_pow]
      exact hc.trans (mul_le_mul_of_nonneg_right hd2 (pow_nonneg hR 128))
  have hprod2 : (∫v,S v^256*K v^64 ∂gaussianSample d m)≤
      (1024*(m : ℝ))^256*((d : ℝ)*F^64) := by
    apply integral_mul_le_of_square_integral_le _ (f:=fun v=>S v^256) (g:=fun v=>K v^64) (A:=(1024*(m : ℝ))^256) (B:=(d : ℝ)*F^64)
      (hSm 256)
      (hKm 64)
      (fun _=>by positivity) (fun _=>by positivity)
    · simpa only [←pow_mul] using hSi 512
    · simpa only [←pow_mul] using hKi 128
    · positivity
    · positivity
    · have hs:=integral_sampleSquaredNormSum_pow_le (m:=m) hd 512
      norm_num only [Nat.cast_ofNat,show (2 : ℝ)*512=1024 by norm_num] at hs
      simpa only [←pow_mul] using hs
    · simp only [←pow_mul,mul_pow]
      exact hk.trans (mul_le_mul_of_nonneg_right hd2 (pow_nonneg hF 128))
  have hi1 : Integrable (fun v=>S v^64*E v^32) (gaussianSample d m) := by
    apply MemLp.integrable_mul (p:=2) (q:=2)
    · exact (memLp_two_iff_integrable_sq (hSm 64)).mpr
        (by simpa only [←pow_mul] using hSi 128)
    · exact (memLp_two_iff_integrable_sq (hEm 32)).mpr
        (by simpa only [←pow_mul] using hEi 64)
  have hi2 : Integrable (fun v=>S v^256*K v^64) (gaussianSample d m) := by
    apply MemLp.integrable_mul (p:=2) (q:=2)
    · exact (memLp_two_iff_integrable_sq (hSm 256)).mpr
        (by simpa only [←pow_mul] using hSi 512)
    · exact (memLp_two_iff_integrable_sq (hKm 64)).mpr
        (by simpa only [←pow_mul] using hKi 128)
  have hpoint (v : Fin m→ Fin d→ℝ) :
      ‖ridgeDerivativeInsertion H v‖^64≤
      (2 : ℝ)^127*(L^64*(S v^64*E v^32)+(d : ℝ)^64*L^128*(S v^256*K v^64)) := by
    have hSv:=sampleSquaredNormSum_nonneg v
    have hh:= (pow_le_pow_left₀ (norm_nonneg _) (ridgeDerivativeInsertion_norm_le_global hd H hH v) 64).trans
      (add_pow_le (by positivity) (by positivity) 64)
    have he : (Real.sqrt (E v))^64=E v^32 := by
      rw [show (64 : ℕ)=2*32 by omega,pow_mul,Real.sq_sqrt (hE0 v)]
    change ‖ridgeDerivativeInsertion H v‖^64≤(2 : ℝ)^63*
      ((2*L*S v*Real.sqrt (E v))^64+(2*(d : ℝ)*L^2*S v^4*K v)^64) at hh
    apply hh.trans_eq
    simp only [mul_pow,←pow_mul,he]
    ring
  have hi : Integrable (fun v=>(2 : ℝ)^127*(L^64*(S v^64*E v^32)+
      (d : ℝ)^64*L^128*(S v^256*K v^64))) (gaussianSample d m):=
    ((hi1.const_mul _).add (hi2.const_mul _)).const_mul _
  apply (integral_mono (integrable_ridge_polynomial_matrix_norm_four_mul hReg _
    (ridgeDerivativeInsertion_isRidgePolynomial H hH) (by decide : 0<16)) hi hpoint).trans
  rw [integral_const_mul,integral_add (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hprod1 (by positivity))
    (mul_le_mul_of_nonneg_left hprod2 (by positivity))) (by positivity)).trans_eq
  dsimp [L]
  ring

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end

/-! ## `ridge_bad_window` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

private theorem ridge_global64_coefficient_le_aux (δ μ V L W F : ℝ)
    (hδ : 1 ≤ δ) (hμ0 : 0 ≤ μ) (hm : μ ≤ δ^2)
    (hV0 : 0 ≤ V) (hDv : V ≤ W) (hL0 : 0 ≤ L) (hL : L ≤ W)
    (hW : 1 ≤ W) (hF : 0 ≤ F) :
    (2 : ℝ)^127*(L^64*(256*μ)^64*δ*(4096*V^2*F)^64+
      δ^64*L^128*(1024*μ)^256*δ*(4*F)^64) ≤
      (2 : ℝ)^2816*W^192*δ^577*F^64 := by
  have hδ0 : 0 ≤ δ := (by norm_num : (0 : ℝ)≤1).trans hδ
  have hsrc : L^64*V^128 ≤ W^192 := by
    calc
      _ ≤ W^64*W^128 := by gcongr
      _ = _ := by ring
  have hL' : L^128 ≤ W^192 :=
    (pow_le_pow_left₀ hL0 hL 128).trans
      (pow_le_pow_right₀ hW (by decide : 128≤192))
  have hm64 : μ^64 ≤ δ^128 := by
    simpa only [←pow_mul] using pow_le_pow_left₀ hμ0 hm 64
  have hm256 : μ^256 ≤ δ^512 := by
    simpa only [←pow_mul] using pow_le_pow_left₀ hμ0 hm 256
  have hc1 : (256 : ℝ)^64*4096^64 ≤ (2 : ℝ)^2688 := by norm_num
  have hc2 : (1024 : ℝ)^256*4^64 = (2 : ℝ)^2688 := by norm_num
  have hδ29 : δ^129 ≤ δ^577 := pow_le_pow_right₀ hδ (by decide)
  have hfirst : L^64*(256*μ)^64*δ*(4096*V^2*F)^64 ≤
      (2 : ℝ)^2688*W^192*δ^577*F^64 := by
    calc
      _ = ((256 : ℝ)^64*4096^64)*(L^64*V^128)*(μ^64*δ)*F^64 := by ring
      _ ≤ (2 : ℝ)^2688*W^192*(δ^128*δ)*F^64 := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hF 64)
        exact mul_le_mul (mul_le_mul hc1 hsrc (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right hm64 hδ0) (by positivity) (by positivity)
      _ = (2 : ℝ)^2688*W^192*δ^129*F^64 := by ring
      _ ≤ _ := by gcongr
  have hsecond : δ^64*L^128*(1024*μ)^256*δ*(4*F)^64 ≤
      (2 : ℝ)^2688*W^192*δ^577*F^64 := by
    calc
      _ = ((1024 : ℝ)^256*4^64)*L^128*(μ^256*δ^65)*F^64 := by ring
      _ = (2 : ℝ)^2688*L^128*(μ^256*δ^65)*F^64 := by rw [hc2]
      _ ≤ (2 : ℝ)^2688*W^192*(δ^512*δ^65)*F^64 := by gcongr
      _ = _ := by ring
  change (2 : ℝ)^127*(_+_) ≤ _
  calc
    _ ≤ (2 : ℝ)^127*((2 : ℝ)^2688*W^192*δ^577*F^64+
      (2 : ℝ)^2688*W^192*δ^577*F^64) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ = _ := by ring

theorem ridge_global64_coefficient_le {d m Dv : ℕ} (hd : 1 ≤ d)
    (hm : (m : ℝ) ≤ (d : ℝ)^2) {F : ℝ} (hF : 0 ≤ F) :
    (2 : ℝ)^127*((ridgeLength d : ℝ)^64*(256*(m : ℝ))^64*(d : ℝ)*
        (4096*(Dv+1 : ℝ)^2*F)^64+
      (d : ℝ)^64*(ridgeLength d : ℝ)^128*(1024*(m : ℝ))^256*(d : ℝ)*(4*F)^64) ≤
      (2 : ℝ)^2816*((Dv : ℝ)+ridgeLength d+2)^192*(d : ℝ)^577*F^64 := by
  apply ridge_global64_coefficient_le_aux
  · exact_mod_cast hd
  · exact Nat.cast_nonneg m
  · exact hm
  · positivity
  · linarith only [Nat.cast_nonneg (ridgeLength d) (α:=ℝ)]
  · positivity
  · linarith only [Nat.cast_nonneg Dv (α:=ℝ)]
  · linarith only [Nat.cast_nonneg Dv (α:=ℝ),Nat.cast_nonneg (ridgeLength d) (α:=ℝ)]
  · exact hF

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  FreshBoundaryMetadata HorizontalSpaceSupport HomogeneousSourceSlices
  InitialRidgeMomentTransfer FreshBoundaryCovariance

/-- A coarse global growth bound for the actual joint field. It is used
only to control exceptional spectral events, not as the joint decay bound. -/
theorem eventually_ridgeDerivativeInsertion_norm64_le
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (hReg : RidgePolynomialRegularity) (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      (∫v : Fin (m d) → Fin d → ℝ, ‖ridgeDerivativeInsertion H v‖^64
        ∂gaussianSample d (m d)) ≤ (d : ℝ)^578*(A*4^Dv)^64 := by
  filter_upwards [eventually_freshBoundary_metadata 0 (by norm_num),
    eventually_ridge_degree_cost_le_dimension ((2 : ℝ)^2816) 192 (by positivity),
    h.calibrated,h.aspect_range] with d hmeta hcost hcal hwindow H N Dv A hH hA hb
  obtain ⟨hd,_,hsmall,_,_⟩ := hmeta N Dv hb
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  have hcal' : (m d : ℝ)/(d : ℝ)^2=γ d/2 := by rw [hcal,aspect]; ring
  have hm : (m d : ℝ)≤(d : ℝ)^2 := by
    have hh : (m d : ℝ)/(d : ℝ)^2≤1 := by linarith only [hcal',hwindow.2]
    exact (div_le_iff₀ (sq_pos_of_pos hdR)).mp hh |>.trans_eq (one_mul _)
  have hγ : 0≤γ d := by linarith only [hwindow.1]
  have hc := integral_sourceDerivativeInitialCoordinates_sixtyfour_le_divergence
    (T:=mpLongInverseCap 0 d N) hd hm H hH.1 hH.2.1 hA hH.2.2 hγ hwindow.2 hcal' hsmall
  have hk := integral_sourceMap_norm128_of_support_le
    (T:=mpLongInverseCap 0 d N) hd H (horizontalSpace_support hH.1)
    (fun v=>VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v H hH.1)
    hH.2.1 hA hH.2.2 hγ hwindow.2 hcal' hsmall none (by simp)
  rw [sourceMap_none] at hk
  have hfinite := integral_ridgeDerivativeInsertion_norm64_le_finite hReg hd H hH.1
    (by positivity : 0≤4*(A*4^Dv))
    (by positivity : 0≤4096*(Dv+1 : ℝ)^2*(A*4^Dv)) hc hk
  apply (hfinite.trans (ridge_global64_coefficient_le (by omega : 1≤ d) hm
    (by positivity : 0≤ A*4^Dv))).trans
  calc
    _ ≤ (d : ℝ)*(d : ℝ)^577*(A*4^Dv)^64 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hcost N Dv hb) (by positivity)) (by positivity)
    _ = _ := by ring

/-- The actual bad-window operator moment is negligible. The Gaussian
integration-by-parts test remains unrestricted. -/
theorem eventually_ridgeDerivativeInsertion_bad_window_norm32_le
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (hReg : RidgePolynomialRegularity) (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      (∫v in {v : Fin (m d) → Fin d → ℝ | ¬QFBound
        (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ))},
        ‖ridgeDerivativeInsertion H v‖^32 ∂gaussianSample d (m d)) ≤
          (A*4^Dv)^32/(d : ℝ)^21 := by
  filter_upwards [eventually_ridgeDerivativeInsertion_norm64_le hReg h,
    eventually_offdiagGram_original_window_failure_pow_le h 620,
    eventually_ge_atTop (1 : ℕ)] with d hmoment htail hd H N Dv A hH hA hb
  let bad := {v : Fin (m d) → Fin d → ℝ | ¬QFBound
    (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
    (2*Real.sqrt (γ d)*(1001/1000 : ℝ))}
  let μ := gaussianSample d (m d)
  let F : ℝ := A*4^Dv
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr (by omega)
  have hmeas : Measurable (fun v : Fin (m d) → Fin d → ℝ=>‖ridgeDerivativeInsertion H v‖) :=
    (measurable_ridge_polynomial_matrix _ (ridgeDerivativeInsertion_isRidgePolynomial H hH.1)).norm
  have hi64 : Integrable (fun v : Fin (m d) → Fin d → ℝ=>‖ridgeDerivativeInsertion H v‖^64) μ := by
    have h := integrable_ridge_polynomial_matrix_norm_four_mul (d := d) (m := m d) (q := 16) hReg _
      (ridgeDerivativeInsertion_isRidgePolynomial H hH.1) (by decide : 0<16)
    rwa [show 4 * 16 = 64 by norm_num] at h
  have hbad : μ.real bad ≤ 1/(d : ℝ)^620 := by
    change ((gaussianSample d (m d)) bad).toReal ≤ 1/(d : ℝ)^620
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    simpa only [bad, ENNReal.toReal_ofReal (by positivity : 0≤1/(d : ℝ)^620)] using ht
  have hprod := integral_mul_le_of_square_integral_le (μ.restrict bad)
    (f:=fun v=>‖ridgeDerivativeInsertion H v‖^32) (g:=fun _=> (1 : ℝ))
    (A:=(d : ℝ)^289*F^32) (B:=1/(d : ℝ)^310)
    (hmeas.pow_const 32).aestronglyMeasurable measurable_const.aestronglyMeasurable
    (fun _=>by positivity) (fun _=>by positivity)
    (by simpa only [←pow_mul] using hi64.restrict) (by simp)
    (by positivity) (by positivity) ?_ ?_
  · simp only [mul_one] at hprod
    apply hprod.trans_eq
    dsimp [F]
    field_simp [hdR.ne']
  · simp only [←pow_mul,mul_pow]
    apply (setIntegral_le_integral hi64 (Filter.Eventually.of_forall (fun _=>by positivity))).trans
    exact hmoment H N Dv A hH hA hb
  · simp only [one_pow,setIntegral_const,smul_eq_mul,mul_one]
    apply hbad.trans_eq
    field_simp [hdR.ne']

/-- The extra dimension in the even-trace upper bound still leaves an
arbitrarily small contribution from the exceptional spectral window. -/
theorem eventually_ridgeDerivativeInsertion_bad_window_trace32_le
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (hReg : RidgePolynomialRegularity) (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      (∫v in {v : Fin (m d) → Fin d → ℝ | ¬QFBound
        (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ))},
        (ridgeDerivativeInsertion H v^32).trace ∂gaussianSample d (m d)) ≤
          (A*4^Dv)^32/(d : ℝ)^20 := by
  filter_upwards [eventually_ridgeDerivativeInsertion_bad_window_norm32_le hReg h,
    eventually_ge_atTop (1 : ℕ)] with d hnorm hd H N Dv A hH hA hb
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr (by omega)
  have hit := (IsRidgePolynomial.trace_pow
    (ridgeDerivativeInsertion_isRidgePolynomial (d:=d) (m:=m d) H hH.1) 32).integrable hReg
  have hin := integrable_ridgeDerivativeInsertion_norm32 (d:=d) (m:=m d) hReg H hH.1
  apply (integral_mono hit.restrict (hin.const_mul (d : ℝ)).restrict (fun v=>
    symmetric_trace_even_le_norm (ridgeDerivativeInsertion_isSymm H v) 16)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (hnorm H N Dv A hH hA hb) (Nat.cast_nonneg d)).trans_eq
  field_simp [hdR.ne']

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end

/-! ## `ridge_receiver_ward` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  RadialCoefficientTransfer
variable {d m : ℕ}

/-- The actual finite ridge receiver for one constraint coordinate. -/
noncomputable def ridgeCoordinateReceiver (v : Fin m → Fin d → ℝ)
    (L : ℕ) (s : Fin m) : Mat d :=
  offdiagLift v (ridgeNeumannInverse (offdiagGram v) L *ᵥ Pi.single s 1)

/-- Both contacts in the derivative of the actual receiver: the moving
feature and the complete finite ridge differential. -/
noncomputable def ridgeCoordinateReceiverRowDerivative (v : Fin m → Fin d → ℝ)
    (L : ℕ) (r s : Fin m) (w : Fin d → ℝ) : Mat d :=
  ridgeNeumannInverse (offdiagGram v) L r s • offdiagRowDirection v r w +
    offdiagLift v (ridgeNeumannDerivative (offdiagGram v)
      (offdiagRowGramDirection v r (offdiagRowDirection v r w)) L *ᵥ Pi.single s 1)

theorem ridgeCoordinateReceiver_isRidgePolynomial (L : ℕ) (s : Fin m) (i j : Fin d) :
    IsRidgePolynomial (fun v : Fin m → Fin d → ℝ => ridgeCoordinateReceiver v L s i j) := by
  apply IsRidgePolynomial.offdiagLift
  intro t
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
    ridgeNeumannInverse_isRidgePolynomial (d:=d) L t s

theorem offdiagLift_ridge_mulVec_eq_sum (v : Fin m → Fin d → ℝ)
    (L : ℕ) (c : Fin m → ℝ) :
    offdiagLift v (ridgeNeumannInverse (offdiagGram v) L *ᵥ c) =
      ∑ s : Fin m, c s • ridgeCoordinateReceiver v L s := by
  apply Matrix.ext
  intro i j
  simp only [offdiagLift_eq_sum, ridgeCoordinateReceiver, Matrix.mulVec, dotProduct,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec_single_one,
    Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem hasDerivAt_ridgeCoordinateReceiver_perturbSampleRow
    (v : Fin m → Fin d → ℝ) (L : ℕ) (r s : Fin m) (w : Fin d → ℝ) :
    HasDerivAt (fun t => ridgeCoordinateReceiver (perturbSampleRow v r w t) L s)
      (ridgeCoordinateReceiverRowDerivative v L r s w) 0 := by
  have hS := hasDerivAt_ridgeNeumannInverse_perturbSampleRow v r w L
  have hentry (t : Fin m) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hS t) s
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hfeature (t : Fin m) := hasDerivAt_pi.mp
    (hasDerivAt_pi.mp (hasDerivAt_offdiagFeature_perturbSampleRow v r t w) i) j
  have hite (t : Fin m) : (if t=r then offdiagRowDirection v r w else (0 : Mat d)) i j =
      if t=r then offdiagRowDirection v r w i j else 0 := by
    by_cases ht : t=r <;> simp only [ht, ite_true, ite_false, Matrix.zero_apply]
  have hh := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun t (_ : t∈(Finset.univ : Finset (Fin m))) => (hentry t).mul (hfeature t))
  convert! hh using 1 <;>
    simp only [ridgeCoordinateReceiver, ridgeCoordinateReceiverRowDerivative,
      offdiagLift_eq_sum, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      perturbSampleRow_zero, Pi.mul_apply, Finset.sum_add_distrib,
      hite, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  ring

theorem samplePartial_ridgeCoordinateReceiver
    (v : Fin m → Fin d → ℝ) (L : ℕ) (r s : Fin m) (a i j : Fin d) :
    samplePartial (fun v => ridgeCoordinateReceiver v L s i j) r a v =
      ridgeCoordinateReceiverRowDerivative v L r s (Pi.single a 1) i j := by
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp
    (hasDerivAt_ridgeCoordinateReceiver_perturbSampleRow v L r s (Pi.single a 1)) i) j).deriv

/-- Full test differentiation retains every other moment copy and both
receiver contacts. There is no spectral indicator in this identity. -/
theorem samplePartial_ridgeCoordinateReceiver_mul
    (hReg : RidgePolynomialRegularity) {Q : (Fin m → Fin d → ℝ) → ℝ}
    (hQ : IsRidgePolynomial Q) (v : Fin m → Fin d → ℝ)
    (L : ℕ) (r s : Fin m) (a i j : Fin d) :
    samplePartial (fun v => ridgeCoordinateReceiver v L s i j * Q v) r a v =
      ridgeCoordinateReceiverRowDerivative v L r s (Pi.single a 1) i j * Q v +
        ridgeCoordinateReceiver v L s i j * samplePartial Q r a v := by
  have hR := hasDerivAt_pi.mp (hasDerivAt_pi.mp
    (hasDerivAt_ridgeCoordinateReceiver_perturbSampleRow v L r s (Pi.single a 1)) i) j
  have hh := hR.fun_mul (hQ.hasDerivAt hReg r a v)
  unfold samplePartial
  rw [hh.deriv, (hQ.hasDerivAt hReg r a v).deriv]
  simp only [perturbSampleRow_zero]

/-- The derivative of every remaining matrix-power copy is retained in
its original order; commuting the factors would be incorrect. -/
theorem samplePartial_ridgeDerivativeInsertion_pow
    (hReg : RidgePolynomialRegularity) (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (a i j : Fin d) (n : ℕ) :
    samplePartial (fun v => (ridgeDerivativeInsertion H v ^ n) i j) r a v =
      (∑ k ∈ Finset.range n,
        ridgeDerivativeInsertion H v ^ (n-1-k) *
          (show Mat d from fun u w => samplePartial (fun v => ridgeDerivativeInsertion H v u w) r a v) *
            ridgeDerivativeInsertion H v ^ k) i j := by
  have hJ : HasDerivAt (fun t => ridgeDerivativeInsertion H
      (perturbSampleRow v r (Pi.single a 1) t))
      (fun u w => samplePartial (fun v => ridgeDerivativeInsertion H v u w) r a v) 0 := by
    apply hasDerivAt_pi.mpr
    intro u
    apply hasDerivAt_pi.mpr
    intro w
    exact (ridgeDerivativeInsertion_isRidgePolynomial H hH u w).hasDerivAt hReg r a v
  have hh := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hJ.fun_pow' n) i) j
  simpa only [samplePartial, perturbSampleRow_zero, Nat.pred_eq_sub_one] using hh.deriv

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end

/-! ## `ridge_receiver_moment` -/

section

open Matrix Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open CompressedLiftGram MPInsertion.GaussianIBP MPInverse
variable {d m : ℕ}

/-- The receiver error is the lift of the actual finite-inverse error. -/
theorem ridgeCoordinateReceiver_sub_inverse_eq (v : Fin m → Fin d → ℝ)
    (L : ℕ) (r : Fin m) :
    ridgeCoordinateReceiver v L r - inverseCoordinateReceiver v r =
      offdiagLift v ((ridgeNeumannInverse (offdiagGram v) L - (offdiagGram v)⁻¹) *ᵥ
        Pi.single r 1) := by
  rw [Matrix.sub_mulVec,map_sub,←inverseCoordinateReceiver_eq_lift]
  rfl

theorem ridgeCoordinateReceiver_error_mulVec_energy_le
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v - (1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) (r : Fin m) (z : Fin d → ℝ) :
    ((ridgeCoordinateReceiver v L r-inverseCoordinateReceiver v r) *ᵥ z) ⬝ᵥ
      ((ridgeCoordinateReceiver v L r-inverseCoordinateReceiver v r) *ᵥ z) ≤
      4*‖ridgeNeumannInverse (offdiagGram v) L-(offdiagGram v)⁻¹‖^2*(z ⬝ᵥ z) := by
  apply (matrix_mulVec_energy_le_frob _ z).trans
  apply mul_le_mul_of_nonneg_right _ (by simpa using dotProduct_star_self_nonneg z)
  rw [ridgeCoordinateReceiver_sub_inverse_eq]
  simpa only [dotProduct_single,Pi.single_eq_same,one_mul,mul_one] using
    offdiagLift_mulVec_frob_le_of_mp_window v hγ hγ1 hG
      (ridgeNeumannInverse (offdiagGram v) L-(offdiagGram v)⁻¹) (Pi.single r 1)

/-- Transfer to the finite ridge receiver with its full approximation error. -/
theorem ridgeCoordinateReceiver_mulVec_energy_le_projection
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v - (1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) (r : Fin m) (z : Fin d → ℝ) :
    (ridgeCoordinateReceiver v L r *ᵥ z) ⬝ᵥ (ridgeCoordinateReceiver v L r *ᵥ z) ≤
      20000*((leaveRowFeatureComplement v r (offdiagFeature v r) *ᵥ z) ⬝ᵥ
        (leaveRowFeatureComplement v r (offdiagFeature v r) *ᵥ z)) +
      8*‖ridgeNeumannInverse (offdiagGram v) L-(offdiagGram v)⁻¹‖^2*(z ⬝ᵥ z) := by
  have hi := inverseCoordinateReceiver_mulVec_sq_le_leaveRowFeatureComplement v hγ hγ1 hG r z
  have he := ridgeCoordinateReceiver_error_mulVec_energy_le v hγ hγ1 hG L r z
  have hs (a b : Fin d → ℝ) : a ⬝ᵥ a ≤ 2*(b ⬝ᵥ b)+2*((a-b) ⬝ᵥ (a-b)) := by
    have hh : 0 ≤ (a-(2 : ℝ) • b) ⬝ᵥ (a-(2 : ℝ) • b) := by
      simpa using dotProduct_star_self_nonneg (a-(2 : ℝ) • b)
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hh ⊢
    rw [dotProduct_comm b a] at hh ⊢
    nlinarith only [hh]
  have hh := hs (ridgeCoordinateReceiver v L r *ᵥ z) (inverseCoordinateReceiver v r *ᵥ z)
  rw [←Matrix.sub_mulVec] at hh
  linarith only [hi,he,hh]

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open CompressedLiftGram MPInsertion.GaussianIBP MPInverse PhysicalReceiverMoments
variable {d m : ℕ}

/-- Only the selected row varies, on exactly the original spectral gate. -/
noncomputable def conditionalRidgeReceiverEnergy
    (v : Fin m → Fin d → ℝ) (L : ℕ) (r : Fin m) (γ : ℝ) (z x : Fin d → ℝ) : ℝ :=
  if QFBound (offdiagGram (Function.update v r x) - (1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)) then
    (ridgeCoordinateReceiver (Function.update v r x) L r *ᵥ z) ⬝ᵥ
      (ridgeCoordinateReceiver (Function.update v r x) L r *ᵥ z)
  else 0

theorem conditionalRidgeReceiverEnergy_nonneg
    (v : Fin m → Fin d → ℝ) (L : ℕ) (r : Fin m) (γ : ℝ) (z x : Fin d → ℝ) :
    0 ≤ conditionalRidgeReceiverEnergy v L r γ z x := by
  unfold conditionalRidgeReceiverEnergy
  split_ifs
  · simpa using dotProduct_star_self_nonneg (ridgeCoordinateReceiver (Function.update v r x) L r *ᵥ z)
  · rfl

theorem conditionalRidgeReceiverEnergy_measurable
    (v : Fin m → Fin d → ℝ) (L : ℕ) (r : Fin m) (γ : ℝ) (z : Fin d → ℝ) :
    Measurable (conditionalRidgeReceiverEnergy v L r γ z) := by
  have hu : Continuous (fun x : Fin d → ℝ => Function.update v r x) := by fun_prop
  have hR := (measurable_ridge_polynomial_matrix
    (fun v : Fin m → Fin d → ℝ => ridgeCoordinateReceiver v L r)
    (ridgeCoordinateReceiver_isRidgePolynomial L r)).comp hu.measurable
  have hE : Measurable (fun x : Fin d → ℝ =>
      (ridgeCoordinateReceiver (Function.update v r x) L r *ᵥ z) ⬝ᵥ
        (ridgeCoordinateReceiver (Function.update v r x) L r *ᵥ z)) := by
    unfold dotProduct Matrix.mulVec
    fun_prop
  exact hE.ite (measurableSet_rowMPGate v r γ) measurable_const

theorem conditionalRidgeReceiverEnergy_le_of_bound
    (v : Fin m → Fin d → ℝ) (L : ℕ) (r : Fin m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) {e : ℝ} (he : 0 ≤ e)
    (herror : ∀ x : Fin d → ℝ,
      QFBound (offdiagGram (Function.update v r x) - (1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖ridgeNeumannInverse (offdiagGram (Function.update v r x)) L -
        (offdiagGram (Function.update v r x))⁻¹‖^2 ≤ e) (z x : Fin d → ℝ) :
    conditionalRidgeReceiverEnergy v L r γ z x ≤
      20000*physicalFeatureEnergy (leaveRowFeatureComplement v r) z x + 8*e*(z ⬝ᵥ z) := by
  have hz : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  unfold conditionalRidgeReceiverEnergy
  split_ifs with hG
  · have hh := ridgeCoordinateReceiver_mulVec_energy_le_projection
      (Function.update v r x) hγ hγ1 hG L r z
    rw [leaveRowFeatureComplement_update] at hh
    have hf : offdiagFeature (Function.update v r x) r = SeedAlgebra.seedOffDiag (vecMulVec x x) := by
      unfold offdiagFeature
      rw [Function.update_self,offdiagProjection_apply]
    rw [hf] at hh
    exact hh.trans (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (herror x hG) (by norm_num : (0 : ℝ)≤8)) hz))
  · exact add_nonneg (mul_nonneg (by norm_num) (physicalFeatureEnergy_nonneg _ _ _)) (by positivity)

/-- The finite ridge receiver has the same conditional physical variance
scale as the exact receiver, with its approximation error retained. -/
theorem conditionalRidgeReceiverEnergy_control_of_bound (hd : 0 < d)
    (v : Fin m → Fin d → ℝ) (L : ℕ) (r : Fin m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) {e : ℝ} (he : 0 ≤ e)
    (herror : ∀ x : Fin d → ℝ,
      QFBound (offdiagGram (Function.update v r x) - (1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖ridgeNeumannInverse (offdiagGram (Function.update v r x)) L -
        (offdiagGram (Function.update v r x))⁻¹‖^2 ≤ e) (z : Fin d → ℝ) :
    Integrable (conditionalRidgeReceiverEnergy v L r γ z) (gaussianPoint d) ∧
      (∫ x, conditionalRidgeReceiverEnergy v L r γ z x ∂gaussianPoint d) ≤
        (40000/(d : ℝ)+8*e)*(z ⬝ᵥ z) := by
  have hmajor := ((integrable_physicalFeatureEnergy (leaveRowFeatureComplement v r) z).const_mul 20000).add
    (integrable_const (8*e*(z ⬝ᵥ z)))
  have hpoint := conditionalRidgeReceiverEnergy_le_of_bound v L r hγ hγ1 he herror z
  have hi : Integrable (conditionalRidgeReceiverEnergy v L r γ z) (gaussianPoint d) := by
    apply hmajor.mono' (conditionalRidgeReceiverEnergy_measurable v L r γ z).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (conditionalRidgeReceiverEnergy_nonneg v L r γ z x)]
    exact hpoint x
  refine ⟨hi,?_⟩
  have hh := integral_mono hi hmajor hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add ((integrable_physicalFeatureEnergy (leaveRowFeatureComplement v r) z).const_mul 20000)
    (integrable_const _),integral_const_mul,integral_const] at hh
  simp only [MeasureTheory.probReal_univ,one_smul] at hh
  have hm := integral_physicalFeatureEnergy_le hd (leaveRowFeatureComplement v r)
    (leaveRowFeatureComplement_frob_le v r) z
  calc
    _ ≤ 20000*(∫ x, physicalFeatureEnergy (leaveRowFeatureComplement v r) z x ∂gaussianPoint d)+
        8*e*(z ⬝ᵥ z) := hh
    _ ≤ 20000*(2/(d : ℝ)*(z ⬝ᵥ z))+8*e*(z ⬝ᵥ z) :=
      add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ)≤20000)) (le_refl _)
    _ = _ := by ring

/-- Finite-length estimate; no asymptotic approximation is silently substituted. -/
theorem conditionalRidgeReceiverEnergy_control (hd : 0 < d)
    (v : Fin m → Fin d → ℝ) (L : ℕ) (r : Fin m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (z : Fin d → ℝ) :
    Integrable (conditionalRidgeReceiverEnergy v L r γ z) (gaussianPoint d) ∧
      (∫ x, conditionalRidgeReceiverEnergy v L r γ z x ∂gaussianPoint d) ≤
        (40000/(d : ℝ)+80000*((100/101 : ℝ)^L)^2)*(z ⬝ᵥ z) := by
  have hh := conditionalRidgeReceiverEnergy_control_of_bound hd v L r hγ hγ1
    (e:=(100*(100/101 : ℝ)^L)^2) (sq_nonneg _)
    (fun x hx => pow_le_pow_left₀ (norm_nonneg _)
      (norm_ridgeNeumannInverse_sub_inverse_le_of_mp_window _ hγ hγ1 hx L) 2) z
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  ring

/-- The literal01d ridge length has a uniformly negligible squared inverse error. -/
theorem eventually_ridgeInverse_error_sq_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (v : Fin m → Fin d → ℝ) (γ : ℝ),
      1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖ridgeNeumannInverse (offdiagGram v) (ridgeLength d)-(offdiagGram v)⁻¹‖^2 ≤ 1/(d : ℝ) := by
  filter_upwards [eventually_ridgeNeumannInverse_sub_inverse_le 1280 (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with d hd hd1 m v γ hγ hγ1 hG
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have ha := hd m 0 γ v hγ hγ1 hG
  change ‖ridgeNeumannInverse _ (ridgeLength d)-_‖ ≤ _ at ha
  have hp : (d : ℝ)^(-10 : ℝ) ≤ 1/(d : ℝ) := by
    simpa only [Real.rpow_neg_one,one_div] using
      Real.rpow_le_rpow_of_exponent_le hdR (by norm_num : (-10 : ℝ)≤ -1)
  have hsmall : 1/(d : ℝ) ≤ 1 := (div_le_one (by positivity : (0 : ℝ)< d)).mpr hdR
  have hb := ha.trans hp
  have hn := norm_nonneg (ridgeNeumannInverse (offdiagGram v) (ridgeLength d)-(offdiagGram v)⁻¹)
  nlinarith only [hb,hsmall,hn,mul_nonneg hn (sub_nonneg.mpr hsmall)]

/-- Uniform conditional variance at the literal auxiliary length of01d. -/
theorem eventually_conditionalRidgeReceiverEnergy_control :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (v : Fin m → Fin d → ℝ) (r : Fin m)
      (γ : ℝ) (z : Fin d → ℝ), 1/4 ≤ γ → γ ≤ 3/4 →
      Integrable (conditionalRidgeReceiverEnergy v (ridgeLength d) r γ z) (gaussianPoint d) ∧
      (∫ x, conditionalRidgeReceiverEnergy v (ridgeLength d) r γ z x ∂gaussianPoint d) ≤
        40008/(d : ℝ)*(z ⬝ᵥ z) := by
  filter_upwards [eventually_ridgeInverse_error_sq_le,eventually_ge_atTop (1 : ℕ)]
    with d he hd m v r γ z hγ hγ1
  have hh := conditionalRidgeReceiverEnergy_control_of_bound (by omega) v (ridgeLength d) r
    hγ hγ1 (by positivity : 0≤1/(d : ℝ))
    (fun x hx => he m (Function.update v r x) γ hγ hγ1 hx) z
  exact ⟨hh.1,hh.2.trans_eq (by ring)⟩

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open CompressedLiftGram MPInsertion.GaussianIBP MPInverse PhysicalReceiverMoments
variable {d m : ℕ}

theorem conditionalRidgeReceiverEnergy_weighted_control_of_bound (hd : 0 < d)
    (v : Fin m → Fin d → ℝ) (L : ℕ) (r : Fin m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) {e : ℝ} (he : 0 ≤ e)
    (herror : ∀ x : Fin d → ℝ,
      QFBound (offdiagGram (Function.update v r x) - (1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖ridgeNeumannInverse (offdiagGram (Function.update v r x)) L -
        (offdiagGram (Function.update v r x))⁻¹‖^2 ≤ e)
    (z : Fin d → ℝ) (p : (Fin d → ℝ) → ℝ)
    (hp : AEStronglyMeasurable p (gaussianPoint d))
    (hp4 : Integrable (fun x => p x ^ 4) (gaussianPoint d))
    {B : ℝ} (hB : 0 ≤ B) (hpm : (∫ x, p x ^ 4 ∂gaussianPoint d) ≤ B^2) :
    Integrable (fun x => p x ^ 2 * conditionalRidgeReceiverEnergy v L r γ z x) (gaussianPoint d) ∧
      (∫ x, p x ^ 2 * conditionalRidgeReceiverEnergy v L r γ z x ∂gaussianPoint d) ≤
        (1280000 / (d : ℝ) + 8*e) * B * (z ⬝ᵥ z) := by
  obtain ⟨hwi, hwm⟩ := physicalFeatureEnergy_weighted_control hd (leaveRowFeatureComplement v r)
    (leaveRowFeatureComplement_frob_le v r) z p hp hp4 hB hpm
  obtain ⟨hpi, hpm2⟩ := gaussianPoint_square_control_of_fourth p hp hp4 hB hpm
  have hz : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  have hmajor := (hwi.const_mul 20000).add (hpi.const_mul (8*e*(z ⬝ᵥ z)))
  have hpoint (x : Fin d → ℝ) :
      p x^2 * conditionalRidgeReceiverEnergy v L r γ z x ≤
        20000 * (p x^2 * physicalFeatureEnergy (leaveRowFeatureComplement v r) z x) +
          (8*e*(z ⬝ᵥ z))*p x^2 := by
    exact (mul_le_mul_of_nonneg_left
      (conditionalRidgeReceiverEnergy_le_of_bound v L r hγ hγ1 he herror z x)
      (sq_nonneg _)).trans_eq (by ring)
  have hint : Integrable (fun x => p x^2 * conditionalRidgeReceiverEnergy v L r γ z x)
      (gaussianPoint d) := by
    apply hmajor.mono' ((hp.pow 2).mul
      (conditionalRidgeReceiverEnergy_measurable v L r γ z).aestronglyMeasurable)
    filter_upwards [] with x
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (conditionalRidgeReceiverEnergy_nonneg v L r γ z x))]
    exact hpoint x
  refine ⟨hint, ?_⟩
  have hh := integral_mono hint hmajor hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add (hwi.const_mul 20000) (hpi.const_mul (8*e*(z ⬝ᵥ z))),
    integral_const_mul, integral_const_mul] at hh
  exact hh.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hwm (by norm_num : (0 : ℝ) ≤ 20000))
    (mul_le_mul_of_nonneg_left hpm2 (by positivity))).trans_eq (by ring))

/-- Same-row polynomial weights are retained through the literal finite ridge receiver. -/
theorem conditionalRidgeReceiverEnergy_weighted_control (hd : 0 < d)
    (v : Fin m → Fin d → ℝ) (L : ℕ) (r : Fin m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (z : Fin d → ℝ) (p : (Fin d → ℝ) → ℝ)
    (hp : AEStronglyMeasurable p (gaussianPoint d))
    (hp4 : Integrable (fun x => p x ^ 4) (gaussianPoint d))
    {B : ℝ} (hB : 0 ≤ B) (hpm : (∫ x, p x ^ 4 ∂gaussianPoint d) ≤ B^2) :
    Integrable (fun x => p x ^ 2 * conditionalRidgeReceiverEnergy v L r γ z x) (gaussianPoint d) ∧
      (∫ x, p x ^ 2 * conditionalRidgeReceiverEnergy v L r γ z x ∂gaussianPoint d) ≤
        (1280000 / (d : ℝ) + 80000*((100/101 : ℝ)^L)^2) * B * (z ⬝ᵥ z) := by
  have hh := conditionalRidgeReceiverEnergy_weighted_control_of_bound hd v L r hγ hγ1
    (e := (100*(100/101 : ℝ)^L)^2) (sq_nonneg _)
    (fun x hx => pow_le_pow_left₀ (norm_nonneg _)
      (norm_ridgeNeumannInverse_sub_inverse_le_of_mp_window _ hγ hγ1 hx L) 2)
    z p hp hp4 hB hpm
  exact ⟨hh.1, hh.2.trans_eq (by ring)⟩

theorem eventually_conditionalRidgeReceiverEnergy_weighted_control :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (v : Fin m → Fin d → ℝ) (r : Fin m)
      (γ : ℝ) (z : Fin d → ℝ), 1/4 ≤ γ → γ ≤ 3/4 →
      ∀ (p : (Fin d → ℝ) → ℝ), AEStronglyMeasurable p (gaussianPoint d) →
      Integrable (fun x => p x^4) (gaussianPoint d) →
      ∀ B : ℝ, 0 ≤ B → (∫ x, p x^4 ∂gaussianPoint d) ≤ B^2 →
      Integrable (fun x => p x^2 * conditionalRidgeReceiverEnergy v (ridgeLength d) r γ z x)
        (gaussianPoint d) ∧
        (∫ x, p x^2 * conditionalRidgeReceiverEnergy v (ridgeLength d) r γ z x ∂gaussianPoint d) ≤
          1280008/(d : ℝ)*B*(z ⬝ᵥ z) := by
  filter_upwards [eventually_ridgeInverse_error_sq_le, eventually_ge_atTop (1 : ℕ)]
    with d he hd m v r γ z hγ hγ1 p hp hp4 B hB hpm
  have hh := conditionalRidgeReceiverEnergy_weighted_control_of_bound (by omega)
    v (ridgeLength d) r hγ hγ1 (by positivity : 0 ≤ 1/(d : ℝ))
    (fun x hx => he m (Function.update v r x) γ hγ hγ1 hx) z p hp hp4 hB hpm
  exact ⟨hh.1, hh.2.trans_eq (by ring)⟩

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end
