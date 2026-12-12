import proof.seed.window_rotations
import graph.projected.identity
import graph.mp.inverse
import model.invariance
import proof.polynomial.vertical.diagonal_response
import proof.vertical.long_single_initial_derivative_insertion_adapter
import proof.jacobi_kernel_events
import graph.semicircle.window
import roadmap.finite_forcing_energy
import proof.polynomial.vertical.feedback
import graph.mp.long_cap_label_room
import roadmap.ridge
import roadmap.critical_fresh_diagonal
import proof.tracefree_polar
import proof.polynomial.vertical.initial_hilbert

/-!
# Angular

This module collects the following parts, each in its own section:

- `angular_path_base`: A trace-moment target for the centered inverse-polynomial lift
- `angular_inverse_comparison`: Projection gap from the centered polynomial path
- `angular_ridge_comparison`: Comparing the clipped angular lift to regularized projections
- `angular_ridge_moment`: Fixed angular path moments from ridge extrapolation
-/

/-! ## `angular_path_base` -/

section

/-! # A trace-moment target for the centered inverse-polynomial lift

The polynomial is evaluated on the trace-free sample Gram matrix. Cutting off
outside its spectral window permits a moment estimate at logarithmic degree
without charging rare samples on which the polynomial grows rapidly. -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.AngularProjection
open EllipsoidFitting.Graph Graph.GramRankOne Graph.MPInverse Graph.OriginalEstimatesProof
  Graph.RemainingScaffold.RadialCoefficientTransfer Quantitative.polynomialWitness

variable {d m : ℕ}

/-- The trace-free lift of the polynomial applied to the sample squared norms. -/
noncomputable def centeredPath (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  verticalTraceFreePart (liftMap v (aeval (traceFreeGram v) (mpInversePolynomial γ L) *ᵥ
    sampleNormVector v))

/-- The MP window for the trace-free sample Gram matrix. -/
def spectralGate (v : Fin m → Fin d → ℝ) (γ : ℝ) : Prop :=
  QFBound (traceFreeGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ))

noncomputable def clippedPath (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  if spectralGate v γ then centeredPath v γ L else 0

theorem centeredPath_isSymm (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    (centeredPath v γ L).IsSymm :=
  (liftMap_isSymm v _).sub (Matrix.isSymm_one.smul _)

private theorem sub_poly {f g : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsPolyFn f) (hg : IsPolyFn g) : IsPolyFn (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.smul (-1))

private theorem sampleNorm_poly (i : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sampleNormVector v i) := by
  simp only [sampleNormVector_eq_constraint_one, constraintMap_apply, one_mulVec, dotProduct]
  exact IsPolyFn.sum _ fun a _ => (IsPolyFn.coord i a).mul (IsPolyFn.coord i a)

private theorem traceFreeGram_poly (hd : 0 < d) (i j : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => traceFreeGram v i j) := by
  have eqn (v : Fin m → Fin d → ℝ) : traceFreeGram v = gramMatrix v -
      (d : ℝ)⁻¹ • vecMulVec (sampleNormVector v) (sampleNormVector v) :=
    eq_sub_of_add_eq (gramMatrix_eq_traceFreeGram_add_rankOne hd.ne' v).symm
  simp only [eqn, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    gramMatrix_apply, dotProduct]
  exact sub_poly ((IsPolyFn.sum _ fun a _ => (IsPolyFn.coord i a).mul (IsPolyFn.coord j a)).pow 2)
    (((sampleNorm_poly i).mul (sampleNorm_poly j)).smul _)

private theorem centeredPath_poly (hd : 0 < d) (γ : ℝ) (L : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredPath v γ L i j) := by
  let P := mpInversePolynomial γ L
  have hpoly (a b : Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      aeval (traceFreeGram v) P a b) := by
    simp only [Polynomial.aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact IsPolyFn.sum _ fun l _ => (IsPolyFn.matrix_pow (traceFreeGram_poly hd) l a b).smul _
  let w := fun v : Fin m → Fin d → ℝ => aeval (traceFreeGram v) P *ᵥ sampleNormVector v
  have hw (a : Fin m) : IsPolyFn (fun v => w v a) := by
    simp only [w, Matrix.mulVec, dotProduct]
    exact IsPolyFn.sum _ fun b _ => (hpoly a b).mul (sampleNorm_poly b)
  have hM (a b : Fin d) : IsPolyFn (fun v => liftMap v (w v) a b) := by
    simp only [liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply]
    exact IsPolyFn.sum _ fun s _ => (hw s).mul ((IsPolyFn.coord s a).mul (IsPolyFn.coord s b))
  change IsPolyFn (fun v => verticalTraceFreePart (liftMap v (w v)) i j)
  simp only [verticalTraceFreePart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, div_eq_mul_inv]
  exact sub_poly (hM i j) (((IsPolyFn.sum _ fun a _ => hM a a).mul
    (IsPolyFn.const _)).mul (IsPolyFn.const _))

theorem clippedTrace_integrable (hd : 0 < d) (γ : ℝ) (L p : ℕ) (hp : 0 < p) :
    Integrable (fun v : Fin m → Fin d → ℝ => ((clippedPath v γ L)^(2*p)).trace)
      (gaussianSample d m) := by
  have hG : MeasurableSet {v : Fin m → Fin d → ℝ | spectralGate v γ} := by
    apply measurableSet_qfBound
    apply Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    obtain ⟨P, hP⟩ := traceFreeGram_poly (m := m) hd i j
    simp only [Matrix.sub_apply]
    have he : (fun v : Fin m → Fin d → ℝ => traceFreeGram v i j) =
        fun v => MvPolynomial.eval (fun a : Fin m × Fin d => v a.1 a.2) P := funext hP
    have hc : Measurable (fun v : Fin m → Fin d → ℝ => traceFreeGram v i j) := by
      rw [he]
      exact (P.continuous_eval.comp (by fun_prop)).measurable
    exact hc.fun_sub measurable_const
  have hi := ((IsPolyFn.trace_pow (centeredPath_poly (m := m) hd γ L) (2*p)).integrable).indicator hG
  apply hi.congr
  filter_upwards with v
  by_cases hg : spectralGate v γ <;> simp [Set.indicator, clippedPath, hg, hp.ne']

open Graph.RemainingScaffold Graph.CompressedLiftGram Graph.ProjectedIdentityFeedback

theorem gate_quadratic_upper (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : γ ≤ 3/4) (hG : spectralGate v γ) (x : Fin m → ℝ) :
    x ⬝ᵥ (traceFreeGram v *ᵥ x) ≤ 4 * (x ⬝ᵥ x) := by
  have hh := (abs_le.mp (hG.2 x)).2
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hh
  have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  have hs := Real.sqrt_le_one.mpr (hγ.trans (by norm_num : (3/4 : ℝ) ≤ 1))
  have hR : 1 + γ + 2 * Real.sqrt γ * (1001/1000 : ℝ) ≤ 4 := by linarith
  nlinarith only [hh, mul_le_mul_of_nonneg_right hR hx]

theorem gate_norm_energy (hd : 2 ≤ d) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : γ ≤ 3/4) (hG : spectralGate v γ) :
    sampleNormVector v ⬝ᵥ sampleNormVector v ≤ 8 * (m : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv : (d : ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hd'
  have hi (i : Fin m) : sampleNormVector v i * sampleNormVector v i ≤ 8 := by
    have hT : traceFreeGram v i i ≤ 4 := by
      simpa [Matrix.mulVec_single, dotProduct, Pi.single_apply] using
        gate_quadratic_upper v hγ hG (Pi.single i 1)
    have he := congrArg (fun A : Mat m => A i i)
      (gramMatrix_eq_traceFreeGram_add_rankOne (by omega : d ≠ 0) v)
    have hn : sampleNormVector v i = v i ⬝ᵥ v i := by
      rw [sampleNormVector_eq_constraint_one, constraintMap_apply, one_mulVec]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      gramMatrix_apply, ← hn] at he
    nlinarith only [he, hT, mul_le_mul_of_nonneg_right hinv (mul_self_nonneg (sampleNormVector v i))]
  simpa [dotProduct, mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

/-- On the MP window the second trace costs only the number of samples.
Here `B` bounds the norm of the chosen inverse polynomial on that window. -/
theorem centeredPath_trace_two_le (hd : 2 ≤ d) (v : Fin m → Fin d → ℝ) {γ B : ℝ}
    (hγ : γ ≤ 3/4) (hG : spectralGate v γ) (L : ℕ)
    (hB : ‖aeval (traceFreeGram v) (mpInversePolynomial γ L)‖ ≤ B) :
    ((centeredPath v γ L)^2).trace ≤ 32 * B^2 * (m : ℝ) := by
  let A := aeval (traceFreeGram v) (mpInversePolynomial γ L)
  let w := A *ᵥ sampleNormVector v
  have hc : centeredPath v γ L = traceFreeLinearCombination v w := by
    change liftMap v w - ((liftMap v w).trace / d) • 1 = _
    rw [trace_liftMap_eq_sampleNorm_dot (by omega : d ≠ 0)]
    simp only [traceFreeLinearCombination, traceFreeRankOne, smul_sub, Finset.sum_sub_distrib,
      liftMap_apply, smul_smul, ← Finset.sum_smul]
    congr 2
    unfold dotProduct
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [sampleNormVector_eq_constraint_one, constraintMap_apply, Matrix.one_mulVec]
    unfold dotProduct
    ring
  have hF := traceFreeLinearCombination_frob (by omega : d ≠ 0) v w
  rw [← hc, frobInner, (centeredPath_isSymm v γ L).eq, ← pow_two] at hF
  rw [hF]
  have hnorm := dotProduct_mulVec_self_le_l2_opNorm A (sampleNormVector v)
  have hu := gate_norm_energy hd v hγ hG
  calc
    _ ≤ 4 * (w ⬝ᵥ w) := gate_quadratic_upper v hγ hG _
    _ ≤ 4 * (‖A‖^2 * (sampleNormVector v ⬝ᵥ sampleNormVector v)) :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ ≤ 4 * (B^2 * (8 * (m : ℝ))) := by
      have hnonneg : 0 ≤ sampleNormVector v ⬝ᵥ sampleNormVector v := by
        simpa using dotProduct_star_self_nonneg (sampleNormVector v)
      gcongr
    _ = _ := by ring

/-- The second moment of the clipped path at logarithmic depth follows from the
spectral window alone. The inverse has norm at most 100 and the polynomial
approximation eventually contributes at most one. -/
theorem clippedPath_second_moment {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ d : ℕ in atTop,
      (∫ v, ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^2).trace
        ∂gaussianSample d (m d)) ≤ (d : ℝ) * ((d : ℝ)^(1/2 + ξ))^2 := by
  have hbig := (tendsto_rpow_atTop (show 0 < 2 * ξ by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ha.aspect_range, eventually_mp_inverse_tail_at_long_cap 1280 (by norm_num),
    hbig.eventually_ge_atTop (32 * 101^2), eventually_ge_atTop (2 : ℕ)] with d hg htail hbig hd
  let γ := aspect d (m d)
  let L := mpLongInverseCap 1280 d 0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  have hm : (m d : ℝ) ≤ (d : ℝ)^2 := by
    have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
    linarith [sq_nonneg (d : ℝ)]
  have hbound (v : Fin (m d) → Fin d → ℝ) :
      ((clippedPath v γ L)^2).trace ≤ 32 * 101^2 * (d : ℝ)^2 := by
    by_cases hG : spectralGate v γ
    · rw [clippedPath, ite_eq_left hG]
      have hnorm := norm_inverse_le_of_mp_window hg.1 hg.2 hG
      have herr := (mpInversePolynomial_matrix_error hg.1 hg.2 hG L).2
      have htail' : 200 * ((L+2 : ℕ) : ℝ) * (15/16 : ℝ)^L ≤ 1 :=
        (htail 0).trans (Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num))
      have hB := norm_add_le (aeval (traceFreeGram v) (mpInversePolynomial γ L) -
        (traceFreeGram v)⁻¹) ((traceFreeGram v)⁻¹)
      rw [sub_add_cancel] at hB
      exact (centeredPath_trace_two_le hd v hg.2 hG L (B := 101)
        (by linarith only [hB, herr, htail', hnorm])).trans (by gcongr)
    · simp only [clippedPath, ite_eq_right hG, zero_pow (by decide : 2 ≠ 0), Matrix.trace_zero]
      positivity
  have hi := clippedTrace_integrable (m := m d) (by omega : 0 < d) γ L 1 (by decide)
  have h := integral_mono (by simpa using hi) (integrable_const _) hbound
  rw [integral_const, probReal_univ, one_smul] at h
  apply h.trans
  change 32 * 101^2 ≤ (d : ℝ)^(2 * ξ) at hbig
  calc
    _ ≤ (d : ℝ)^(2 * ξ) * (d : ℝ)^2 := by gcongr
    _ = (d : ℝ) * ((d : ℝ)^(1/2 + ξ))^2 := by
      rw [← Real.rpow_natCast ((d : ℝ)^(1/2 + ξ)) 2, ← Real.rpow_mul hd0.le,
        ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hd0]
      nth_rw 2 [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hd0]
      congr 1
      push_cast
      ring

end EllipsoidFitting.Roadmap.AngularProjection

end

/-! ## `angular_inverse_comparison` -/

section

/-! # Projection gap from the centered polynomial path

The existing inverse approximation at logarithmic depth costs at most
`32/d²` after the lift. Centering doubles this error. The inverse
rank-one denominator then contributes a factor of at most `4096/d`.
-/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.AngularProjection
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold GramRankOne MPInverse
  ProjectedIdentityFeedback Quantitative.polynomialWitness

private theorem response_subtraction {d m : ℕ} (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) :
    verticalTraceFreePart (mpLiftedInverseError v γ L (traceFreeGram v) 1) =
      centeredPath v γ L - angularResponse v := by
  rw [mpLiftedInverseError, verticalTraceFreePart_sub, ← sampleNormVector_eq_constraint_one]
  unfold centeredPath angularResponse
  simp only [verticalTraceFreePart, trace_liftMap_eq_sampleNorm_dot hd, identityRankOneResponse]

open scoped Matrix.Norms.L2Operator
open EllipsoidFitting.Roadmap.AngularProjection (gate_norm_energy)

/-- On the spectral gate the polynomial and the exact inverse lifts differ by at most one,
uniformly over the sample. This lets moment comparisons use the gate without a separate
exceptional set for the inverse approximation. -/
theorem path_sub_response_qf : ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ (d:ℝ)^2 →
    ∀ (v : Fin m → Fin d → ℝ) (γ : ℝ), 1/4 ≤ γ → γ ≤ 3/4 → spectralGate v γ →
    QFBound (centeredPath v γ (mpLongInverseCap 1280 d 0) - angularResponse v) 1 := by
  filter_upwards [eventually_mp_inverse_tail_at_long_cap 1280 (by norm_num),
    eventually_ge_atTop (2 : ℕ)] with d ht hd
  intro m hm v γ hl hu hg
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  let L := mpLongInverseCap 1280 d 0
  let E := aeval (traceFreeGram v) (mpInversePolynomial γ L) - (traceFreeGram v)⁻¹
  have hE : ‖E‖ ≤ (d:ℝ)^(-10:ℝ) := (mpInversePolynomial_matrix_error hl hu hg L).2.trans (ht 0)
  have hself (i : Fin m) : sampleNormVector v i = v i ⬝ᵥ v i := by
    rw [sampleNormVector_eq_constraint_one, constraintMap_apply, Matrix.one_mulVec]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1:ℝ)) (sampleNormVector v)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hs
  have hn := gate_norm_energy hd v hu hg
  simp only [dotProduct, ← sq] at hn
  have hsize : (VerticalInverse.sampleSquaredNormSum v)^2 ≤ 8*(d:ℝ)^4 := by
    simp only [VerticalInverse.sampleSquaredNormSum, ← hself]
    calc _ ≤ _ := hs
         _ ≤ (m:ℝ)*(8*m) := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m)
         _ ≤ (d:ℝ)^2*(8*(d:ℝ)^2) := by gcongr
         _ = _ := by ring
  have hI : QFBound (1 : Mat d) 1 := ⟨Matrix.isSymm_one, fun x => by
    rw [Matrix.one_mulVec, one_mul, abs_of_nonneg (by simpa using dotProduct_star_self_nonneg x)]⟩
  have hh := VerticalInverse.lifted_matrix_error_qfBound v hI zero_le_one
    (Real.rpow_nonneg hd0.le (-10)) E (fun i j => (VerticalInverse.abs_entry_le_l2_opNorm E i j).trans hE)
  have he : mpLiftedInverseError v γ L (traceFreeGram v) 1 =
      liftMap v (E *ᵥ constraintMap v 1) := by
    simp only [E, mpLiftedInverseError, Matrix.sub_mulVec, map_sub]
  rw [←he] at hh
  have hh' := verticalTraceFreePart_qf (show 1 ≤ d by omega) hh
  rw [response_subtraction (by omega)] at hh'
  apply hh'.mono
  rw [mul_one, show (d:ℝ)^(-10:ℝ) = ((d:ℝ)^10)⁻¹ by rw [Real.rpow_neg hd0.le]; norm_cast]
  have hs16 : (16:ℝ) ≤ (d:ℝ)^6 := by
    calc _ ≤ (2:ℝ)^6 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) hd2 6
  have hpow := mul_le_mul_of_nonneg_right hs16 (by positivity : 0 ≤ (d:ℝ)^4)
  rw [← div_eq_inv_mul, ← mul_div_assoc, div_le_one (by positivity)]
  nlinarith only [hsize, hpow]

end EllipsoidFitting.Roadmap.AngularProjection

end

/-! ## `angular_ridge_comparison` -/

section

/-! # Comparing the clipped angular lift to regularized projections

The trace-free spectral window both bounds the total row energy and supplies a
trial vector for the ridge objective with bounded cost. These deterministic
bounds allow the capped ridge moments to be used on every sample in the window.
-/
open Filter Topology Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.AngularProjection
open EllipsoidFitting.Graph Graph.RemainingScaffold Graph.CompressedLiftGram Graph.GramRankOne
  Graph.ProjectedIdentityFeedback Graph.MPInverse Graph.VerticalInverse Quantitative.polynomialWitness
open private quadratic_le_operator_norm from graph.projected.identity
open EllipsoidFitting.Roadmap.AngularProjection (gate_norm_energy gate_quadratic_upper centeredPath_isSymm clippedTrace_integrable)
open private u10_liftMap_eq u10_constraintMap_eq u10_conj_inv_mulVec from proof.tracefree_polar

/-- The normalized-row projection used in the resampling argument coincides exactly with
the Gaussian-row projection. Paper: Bandeira–Lu–Nizić-Nikolac, §§1.4 and 5.2. -/
theorem projPerp_unitRows {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (hv : ∀ i, v i ⬝ᵥ v i ≠ 0) (X : Mat d) : projPerp v X = projPerp (unitRows v) X := by
  simp only [projPerp_apply, projS_apply]
  rw [u10_liftMap_eq v hv, u10_constraintMap_eq v hv, gramMatrix_eq_radial_mul_angular v hv,
    u10_conj_inv_mulVec _ hv]

theorem gate_scale_upper {d m : ℕ} (hd : 2 ≤ d) (hm : (m:ℝ) ≤ (d:ℝ)^2)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hG : spectralGate v γ) :
    identityFeedbackScale v ≤ 801*d := by
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hi := norm_inverse_le_of_mp_window hl hu hG
  have hmass := gate_norm_energy hd v hu hG
  have hn : 0 ≤ sampleNormVector v ⬝ᵥ sampleNormVector v := by simpa using dotProduct_star_self_nonneg (sampleNormVector v)
  have hq : identityRankOneResponse v ≤ 800 * (d:ℝ)^2 :=
    (quadratic_le_operator_norm _ _).trans ((mul_le_mul hi hmass hn (by norm_num)).trans (by linarith))
  have ht : identityRankOneResponse v / d ≤ 800*d :=
    (div_le_iff₀ hd0).mpr (by nlinarith only [hq])
  unfold identityFeedbackScale
  linarith

theorem gate_row_sum_sq {d m : ℕ} (hd : 2 ≤ d) (hm : (m:ℝ) ≤ (d:ℝ)^2)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hu : γ ≤ 3/4) (hg : spectralGate v γ) :
    (sampleSquaredNormSum v)^2 ≤ 8*(d:ℝ)^4 := by
  have hself (i : Fin m) : sampleNormVector v i = v i ⬝ᵥ v i := by
    rw [sampleNormVector_eq_constraint_one, constraintMap_apply, Matrix.one_mulVec]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1:ℝ)) (sampleNormVector v)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hs
  have hn := gate_norm_energy hd v hu hg
  simp only [dotProduct, ← sq] at hn
  simp only [sampleSquaredNormSum, ← hself]
  calc _ ≤ _ := hs
       _ ≤ (m:ℝ)*(8*m) := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m)
       _ ≤ (d:ℝ)^2*(8*(d:ℝ)^2) := by gcongr
       _ = _ := by ring

/-- A trial vector proportional to the row squared lengths has exactly the right
trace. Its remaining cost comes entirely from the trace-free Gram form. -/
theorem gate_ridgeTrace {d m : ℕ} (hd : 0 < d) (hm : (d:ℝ)^2/8 ≤ m)
    (v : Fin m → Fin d → ℝ) {γ lam : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4)
    (hg : spectralGate v γ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ridgeTrace v lam ≤ 4000 := by
  let u := sampleNormVector v
  let l := u ⬝ᵥ u
  let z := ((d:ℝ)/l) • u
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hfull := ridge_fullGram_loewnerLB_of_traceFree_window hd.ne' v hl hu hg
  have hlower (i : Fin m) : (1/100:ℝ) ≤ (u i)^2 := by
    have h := hfull.2 (Pi.single i 1)
    simpa [u, sampleNormVector_eq_constraint_one, constraintMap_apply, Matrix.mulVec_single,
      dotProduct, Pi.single_apply, gramMatrix_apply] using h
  have hmass : (d:ℝ)^2 ≤ 800*l := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlower i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    simp only [l, dotProduct, ←sq]
    nlinarith only [hm, h]
  have hlpos : 0 < l := by nlinarith only [sq_pos_of_pos hd0, hmass]
  have hdot : u ⬝ᵥ z = d := by
    simp only [z, dotProduct_smul, smul_eq_mul, ←show u ⬝ᵥ u = l from rfl]
    change (d:ℝ)/l*l=d
    field_simp
  have hzz : z ⬝ᵥ z ≤ 800 := by
    change (((d:ℝ)/l) • u) ⬝ᵥ z ≤ _
    rw [smul_dotProduct, smul_eq_mul, hdot, div_mul_eq_mul_div, div_le_iff₀ hlpos]
    nlinarith only [hmass]
  have hgg : z ⬝ᵥ (gramMatrix v *ᵥ z) = z ⬝ᵥ (traceFreeGram v *ᵥ z) + d := by
    rw [gramMatrix_eq_traceFreeGram_add_rankOne hd.ne', Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change _ + _ * ((u ⬝ᵥ z) * (z ⬝ᵥ u)) = _
    rw [dotProduct_comm z u, hdot]
    field_simp
  have hh := ridge_residual_variational_le v (1 : Mat d) (ridgeCoefficients v lam) z hlam.le
    (ridgeResidual_constraint v hlam)
  rw [←ridgeResidual, frobInner_one_left] at hh
  have htf : frobInner (1-liftMap v z) (1-liftMap v z) = z ⬝ᵥ (traceFreeGram v *ᵥ z) := by
    rw [frobInner_sub_right, frobInner_comm, frobInner_sub_right, frobInner_one_one,
      frobInner_liftMap_right, ←sampleNormVector_eq_constraint_one, frobInner_comm,
      frobInner_sub_right, frobInner_liftMap_left, ←sampleNormVector_eq_constraint_one,
      frobInner_liftMap_liftMap, hgg]
    change (d:ℝ) - u ⬝ᵥ z - (z ⬝ᵥ u - _) = _
    rw [dotProduct_comm z u, hdot]
    ring
  rw [htf] at hh
  have ht := gate_quadratic_upper v hu hg z
  have hn : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  exact hh.trans (by nlinarith only [ht, hzz, mul_le_mul_of_nonneg_right hlam1 hn])

open RidgeExtrapolation Quantitative OriginalEstimatesProof

private theorem trace_le_radius {q : ℕ} (heven : Even q) {d : ℕ} {A : Mat d} {r : ℝ} (hA : QFBound A r) :
    (A^q).trace ≤ d * r^q := by
  let H := Matrix.isHermitian_iff_isSymm.mpr hA.1
  rw [trace_pow_eq_sum_eigenvalues H]
  calc _ ≤ ∑ _i : Fin d, r^q := by
         apply Finset.sum_le_sum
         intro i _
         have hq := hA.2 (⇑(H.eigenvectorBasis i))
         rw [H.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, abs_mul] at hq
         have he : (⇑(H.eigenvectorBasis i)) ⬝ᵥ (⇑(H.eigenvectorBasis i)) = 1 := by
           have hh := H.eigenvectorBasis.norm_eq_one i
           rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hh
           simpa [dotProduct,sq_abs,sq] using hh
         rw [he,abs_one,mul_one,mul_one] at hq
         simpa only [heven.pow_abs] using pow_le_pow_left₀ (abs_nonneg _) hq q
       _ = _ := by simp

private theorem trace_le_of_sum (k : ℕ) {d n : ℕ} (X : Mat d) (B : Fin n → Mat d) (c : Fin n → ℝ)
    {r D : ℝ} (hB : ∀ i, (B i).IsSymm) (hc : ∀ i, |c i| ≤ D)
    (hR : QFBound (X - ∑ i, c i • B i) r) :
    (X^(dyadic k)).trace ≤ ((n+1 : ℕ):ℝ)^(dyadic k-1) * ((d:ℝ)*r^(dyadic k) + D^(dyadic k) * ∑ i, ((B i)^(dyadic k)).trace) := by
  let R := X - ∑ i, c i • B i
  let A : Fin (n+1) → Mat d := Fin.cons (α := fun _ => Mat d) R (fun i => c i • B i)
  have hsum : ∑ j, A j = X := by
    rw [Fin.sum_univ_succ]; simp only [A, Fin.cons_zero, Fin.cons_succ, R, sub_add_cancel]
  have hA : ∀ j, (A j).IsSymm := Fin.cases hR.1 (fun i => (hB i).smul _)
  have h := trace_dyadic_sum_le k A hA
  rw [hsum, Fin.sum_univ_succ] at h
  simp only [A,Fin.cons_zero,Fin.cons_succ,_root_.smul_pow,Matrix.trace_smul,smul_eq_mul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (trace_le_radius (dyadic_even k) hR)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (by rw [dyadic_eq_two_mul]; exact trace_pow_two_mul_nonneg (hB i) _)
  simpa only [(dyadic_even k).pow_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc i) (dyadic k)

private theorem ridge_uncap {d m : ℕ} (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hl : 0 < lam) (htr : ridgeTrace v lam ≤ 4000) :
    let c := (8192+ridgeTrace v lam)/8192
    0 ≤ c ∧ c ≤ 2 ∧ ridgeResidual v lam = c • cappedRidgeResidual v lam := by
  have hh := ridgeTrace_nonneg v hl
  have hn : 8192 + ridgeTrace v lam ≠ 0 := by linarith
  refine ⟨by positivity, by linarith, ?_⟩
  rw [cappedRidgeResidual,smul_smul, show ((8192+ridgeTrace v lam)/8192) *
    (8192/(8192+ridgeTrace v lam))=1 by field_simp,one_smul]

private theorem path_ridge_residual {d m n : ℕ} (v : Fin m → Fin d → ℝ) {γ t : ℝ}
    (hd : 2 ≤ d) (hm : (m:ℝ) ≤ (d:ℝ)^2) (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4)
    (hg : spectralGate v γ) (hn : 0< n) (ht : 0 ≤ t)
    (hp : QFBound (centeredPath v γ (mpLongInverseCap 1280 d 0) - angularResponse v) 1)
    (hscale : t^n * (d:ℝ)^5 ≤ 1) :
    let S := ∑ i : Fin n, weight i • ridgeResidual v (t*node i)
    QFBound (centeredPath v γ (mpLongInverseCap 1280 d 0) - (-(identityFeedbackScale v)) • S)
      (2+6408*errorConstant n) := by
  intro S
  let F := identityFeedbackScale v
  let Q := projPerp v (1 : Mat d)
  have hf0 : 0 < F := zero_lt_one.trans_le (identityFeedbackScale_ge_one (by omega) v)
  have hf := gate_scale_upper hd hm v hl hu hg
  have hc0 : 0 ≤ errorConstant n := by
    unfold errorConstant
    exact Finset.sum_nonneg fun i _ => by unfold node; positivity
  have hI : QFBound (1 : Mat d) 1 := ⟨Matrix.isSymm_one, fun x => by
    rw [Matrix.one_mulVec,one_mul, abs_of_nonneg (by simpa using dotProduct_star_self_nonneg x)]⟩
  have hq : F • Q = 1-angularResponse v := by
    unfold Q F
    rw [projectedIdentity_eq (by omega) v (isUnit_det_of_mp_window hl hu hg), smul_smul,
      mul_inv_cancel₀ hf0.ne',one_smul]
  have herr := (projected_error hn v (ridge_fullGram_loewnerLB_of_traceFree_window
    (by omega) v hl hu hg) ht).smul F
  change QFBound (F • (S-Q)) _ at herr
  have hh := (hp.add hI).add herr
  have he : centeredPath v γ (mpLongInverseCap 1280 d 0) - (-F) • S =
      centeredPath v γ (mpLongInverseCap 1280 d 0) - angularResponse v + 1 + F • (S-Q) := by
    rw [neg_smul,smul_sub,hq]
    abel
  rw [he]
  apply hh.mono
  rw [abs_of_pos hf0]
  have hb : F*(errorConstant n * t^n * (sampleSquaredNormSum v)^2) ≤ 6408*errorConstant n := by
    calc _ ≤ (801*d) * ((errorConstant n * t^n) * (8*(d:ℝ)^4)) := by
               apply mul_le_mul hf (mul_le_mul_of_nonneg_left (gate_row_sum_sq hd hm v hu hg) (by positivity)) (by positivity) (by positivity)
         _ = (6408*errorConstant n)*(t^n*(d:ℝ)^5) := by ring
         _ ≤ _ := mul_le_of_le_one_right (by positivity) hscale
  linarith

/-- Each fixed dyadic capped ridge moment can be integrated before summing.
The term of order `d` pays for the uniformly bounded interpolation error. -/
theorem path_dyadic_compare (k : ℕ) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {a : ℝ} (ha0 : 0< a)
    {n : ℕ} (hn : 0< n) (hlarge : 6 < a*n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ v : Fin (m d) → Fin d → ℝ,
      ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^(dyadic k)).trace ≤
        C * (d:ℝ) + C * (d:ℝ)^(dyadic k) * ∑ i : Fin n,
          ((cappedRidgeResidual v ((d:ℝ)^(-a)*node i))^(dyadic k)).trace := by
  let w := ∑ i : Fin n, |weight i|
  let D := 1602*w
  let R := 2+6408*errorConstant n
  let M := ((n+1:ℕ):ℝ)^(dyadic k-1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hR : 0 ≤ R^(dyadic k) := by exact (dyadic_even k).pow_nonneg _
  have hD : 0 ≤ D^(dyadic k) := (dyadic_even k).pow_nonneg _
  refine ⟨M*(R^(dyadic k)+D^(dyadic k)),by positivity,?_⟩
  have hlim := (tendsto_rpow_atTop ha0).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [feedback_dimensions ha,ha.aspect_range,path_sub_response_qf,
    hlim.eventually_ge_atTop (n:ℝ),eventually_ge_atTop (2:ℕ)] with d hdim hz hp hbig hd
  intro v
  let γ := aspect d (m d)
  let t := (d:ℝ)^(-a)
  let L := mpLongInverseCap 1280 d 0
  let B (i : Fin n) := cappedRidgeResidual v (t*node i)
  let E := ∑ i, ((B i)^(dyadic k)).trace
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => by rw [dyadic_eq_two_mul]; exact trace_pow_two_mul_nonneg (cappedRidgeResidual_isSymm v _) _
  change ((clippedPath v γ L)^(dyadic k)).trace ≤ M*(R^(dyadic k)+D^(dyadic k))*d + M*(R^(dyadic k)+D^(dyadic k))*(d:ℝ)^(dyadic k)*E
  by_cases hg : spectralGate v γ
  swap
  · simp only [clippedPath,ite_eq_right hg,zero_pow (dyadic_pos k).ne',Matrix.trace_zero]
    positivity
  rw [clippedPath,ite_eq_left hg]
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  have ht : 0 < t := Real.rpow_pos_of_pos hd0 _
  have hr (i : Fin n) : 0 < t*node i := mul_pos ht (by unfold node; positivity)
  have hru (i : Fin n) : t*node i ≤ 1 := by
    dsimp only [t]
    rw [Real.rpow_neg hd0.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd0 _),mul_one]
    exact (show node i ≤ n by unfold node; exact_mod_cast i.isLt).trans hbig
  have hmass : (m d : ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hdim.2.1
  have hs : t^n*(d:ℝ)^5 ≤ 1 := by
    rw [show t^n = (d:ℝ)^((-a)*n) by rw [Real.rpow_mul hd0.le,Real.rpow_natCast],
      ←Real.rpow_ofNat (d:ℝ) 5, ←Real.rpow_add hd0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)
  let c := fun i : Fin n => (8192+ridgeTrace v (t*node i))/8192
  have hcap (i : Fin n) : 0 ≤ c i ∧ c i ≤ 2 ∧ ridgeResidual v (t*node i) = c i • B i :=
    ridge_uncap v (hr i) (gate_ridgeTrace (by omega) hdim.1 v hz.1 hz.2 hg (hr i) (hru i))
  let F := identityFeedbackScale v
  let b := fun i : Fin n => (-F) * (weight i * c i)
  have hF : 0 ≤ F := zero_le_one.trans (identityFeedbackScale_ge_one (by omega) v)
  have hF' : F ≤ 801*d := gate_scale_upper hd hmass v hz.1 hz.2 hg
  have hb (i : Fin n) : |b i| ≤ D*d := by
    have hw : |weight i| ≤ w := Finset.single_le_sum (fun j _ => abs_nonneg (weight j)) (Finset.mem_univ i)
    simp only [b,abs_mul,abs_neg,abs_of_nonneg hF,abs_of_nonneg (hcap i).1]
    calc _ ≤ (801*d)*(w*2) := mul_le_mul hF' (mul_le_mul hw (hcap i).2.1 (hcap i).1 (Finset.sum_nonneg fun j _ => abs_nonneg (weight j))) (mul_nonneg (abs_nonneg _) (hcap i).1) (by positivity)
         _ = _ := by unfold D; ring
  have he : (-F) • (∑ i : Fin n, weight i • ridgeResidual v (t*node i)) =
      ∑ i, b i • B i := by simp only [Finset.smul_sum,fun i => (hcap i).2.2,smul_smul,b]
  have hrest := path_ridge_residual v hd hmass hz.1 hz.2 hg hn ht.le (hp _ hmass v γ hz.1 hz.2 hg) hs
  change QFBound (centeredPath v γ L - (-F) • _) R at hrest
  rw [he] at hrest
  have hh := trace_le_of_sum k _ B b (fun i => cappedRidgeResidual_isSymm v _) hb hrest
  change _ ≤ M*((d:ℝ)*R^(dyadic k)+(D*d)^(dyadic k)*E) at hh
  apply hh.trans
  rw [mul_pow]
  nlinarith only [mul_nonneg (mul_nonneg hM hD) hd0.le,
    mul_nonneg (mul_nonneg (mul_nonneg hM hR) (pow_nonneg hd0.le (dyadic k))) hE]

theorem path_sixteen_compare {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {a : ℝ} (ha0 : 0< a)
    {n : ℕ} (hn : 0< n) (hlarge : 6 < a*n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ v : Fin (m d) → Fin d → ℝ,
      ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^16).trace ≤
        C * (d:ℝ) + C * (d:ℝ)^16 * ∑ i : Fin n,
          ((cappedRidgeResidual v ((d:ℝ)^(-a)*node i))^16).trace :=
  path_dyadic_compare 3 ha ha0 hn hlarge

end EllipsoidFitting.Roadmap.AngularProjection

end

/-! ## `angular_ridge_moment` -/

section

/-! # Fixed angular path moments from ridge extrapolation

Integrating the dyadic trace comparison against the Gaussian sample bounds every
fixed dyadic order. Scalar interpolation in an eigenbasis gives each even order.
-/
open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.AngularProjection
open EllipsoidFitting.Graph Graph.RemainingScaffold Graph.RemainingScaffold.ProductVariance Graph.GramRankOne Graph.CompressedLiftGram
  Graph.ProjectedIdentityRotation Graph.MPInverse Graph.OriginalEstimatesProof Quantitative.polynomialWitness
open RidgeExtrapolation
open EllipsoidFitting.Roadmap.AngularProjection (clippedTrace_integrable centeredPath_isSymm)

private theorem capped_power_integrable (q : ℕ) {d m : ℕ} {lam : ℝ} (hl : 0 < lam) :
    Integrable (fun v : Fin m → Fin d → ℝ => ((cappedRidgeResidual v lam)^q).trace) (gaussianSample d m) := by
  refine integrable_bounded (B := (d:ℝ)*((d:ℝ)*128+1)^q) ?_ ?_
  · simp only [Matrix.trace, Matrix.diag]
    exact Finset.measurable_fun_sum _ fun i _ => measurable_matrix_power_entries
      (fun v : Fin m → Fin d → ℝ => cappedRidgeResidual v lam)
      (measurable_cappedRidgeResidual_entry lam) q i i
  · intro v
    exact matrix_trace_abs_le (matrix_power_abs_le (by norm_num) (cappedRidgeResidual_entry_abs_le v hl) q)

/-- A normalized ridge moment at one dyadic order gives the angular moment at that order. -/
theorem clippedPath_dyadic_of_scaled (k : ℕ) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    {V : ℝ} (hV : 0 ≤ V) (hscaled : ∀ {d m : ℕ}, 0 < d → (m:ℝ) ≤ (d:ℝ)^2 →
      ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 →
      (∫ v, (((lam*Real.sqrt (d:ℝ)) • cappedRidgeResidual v lam)^(dyadic k)).trace ∂gaussianSample d m) ≤ V*d)
    {ξ : ℝ} (hξ : 0 < ξ) : ∀ᶠ d : ℕ in atTop,
      (∫ v, ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^(dyadic k)).trace
        ∂gaussianSample d (m d)) ≤ (d:ℝ)*((d:ℝ)^(1/2+ξ))^(dyadic k) := by
  let a := ξ/2
  have ha0 : 0< a := half_pos hξ
  obtain ⟨n,hn⟩ := exists_nat_gt (6/a)
  have hna := (div_lt_iff₀ ha0).mp hn
  have hn0 : 0< n := by by_contra! h; have h := Nat.eq_zero_of_le_zero h; subst n; norm_num at hna
  obtain ⟨C,hC,hcomp⟩ := path_dyadic_compare k ha ha0 hn0 (by linarith only [hna])
  let q := dyadic k
  have hq : 0 < (q:ℝ) := by exact_mod_cast dyadic_pos k
  have hbig := ((tendsto_rpow_atTop ha0).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (n:ℝ)
  have hconst := ((tendsto_rpow_atTop (show 0 < (q:ℝ)*(ξ-a) by apply mul_pos hq; dsimp [a]; linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C+C*(n:ℝ)*V)
  filter_upwards [hcomp, feedback_dimensions ha, hbig, hconst, eventually_ge_atTop (1:ℕ)]
    with d hc hdim hg hb hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  let t := (d:ℝ)^(-a)
  let F := fun (i : Fin n) (v : Fin (m d) → Fin d → ℝ) => ((cappedRidgeResidual v (t*RidgeExtrapolation.node i))^(dyadic k)).trace
  have ht : 0 < t := Real.rpow_pos_of_pos hd0 _
  have hnode (i : Fin n) : 1 ≤ RidgeExtrapolation.node i := by unfold RidgeExtrapolation.node; linarith only [Nat.cast_nonneg (α:=ℝ) i.val]
  have hshift (i : Fin n) : 0 < t*RidgeExtrapolation.node i := mul_pos ht (zero_lt_one.trans_le (hnode i))
  have hI (i : Fin n) : Integrable (F i) (gaussianSample d (m d)) := capped_power_integrable _ (hshift i)
  have hF (i : Fin n) : (∫ v, F i v ∂gaussianSample d (m d)) ≤ V*d/(t*Real.sqrt (d:ℝ))^q := by
    have hu : t*RidgeExtrapolation.node i ≤ 1 := by
      dsimp only [t]
      rw [Real.rpow_neg hd0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd0 _), mul_one]
      exact le_trans (by unfold RidgeExtrapolation.node; exact_mod_cast i.isLt : RidgeExtrapolation.node i ≤ n) hg
    have hscale := hscaled hd (by exact_mod_cast hdim.2.1 : (m d:ℝ) ≤ (d:ℝ)^2) (hshift i) hu
    simp only [_root_.smul_pow,Matrix.trace_smul,smul_eq_mul,integral_const_mul] at hscale
    have hsq : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos_of_pos hd0
    apply le_trans ((le_div_iff₀' (pow_pos (mul_pos (hshift i) hsq) q)).mpr hscale)
    apply div_le_div_of_nonneg_left (mul_nonneg hV hd0.le) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht.le (hnode i)) hsq.le) q
  have hsi := integrable_finsetSum Finset.univ (fun i _ => hI i)
  have hleft := clippedTrace_integrable (m := m d) hd (aspect d (m d)) (mpLongInverseCap 1280 d 0) (2^k) (by positivity)
  rw [← dyadic_eq_two_mul k] at hleft
  apply (integral_mono hleft ((integrable_const _).add (hsi.const_mul (C*(d:ℝ)^(dyadic k)))) hc).trans
  change (∫ v, C*(d:ℝ)+C*(d:ℝ)^(dyadic k)*∑ i, F i v ∂gaussianSample d (m d)) ≤ _
  rw [integral_add (integrable_const _) (hsi.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum _ (fun i _ => hI i)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hF i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  apply (add_le_add (le_refl (C*(d:ℝ))) (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ C*(d:ℝ)^(dyadic k)))).trans
  let U := (d:ℝ)*(d:ℝ)^((1/2+a)*(q:ℝ))
  have hcombine : (d:ℝ)^q/(t*Real.sqrt (d:ℝ))^q = (d:ℝ)^((1/2+a)*(q:ℝ)) := by
    rw [←div_pow,Real.rpow_mul hd0.le,Real.rpow_natCast]
    congr 1
    apply (div_eq_iff (mul_pos ht (Real.sqrt_pos_of_pos hd0)).ne').mpr
    dsimp [t]; rw [Real.sqrt_eq_rpow,←Real.rpow_add hd0,←Real.rpow_add hd0, show (1/2+a)+(-a+1/2) = (1:ℝ) by ring,Real.rpow_one]
  have hdU : (d:ℝ) ≤ U := le_mul_of_one_le_right hd0.le (Real.one_le_rpow hd1 (by positivity))
  have hrate : U*(d:ℝ)^((q:ℝ)*(ξ-a)) = (d:ℝ)*((d:ℝ)^(1/2+ξ))^q := by
    unfold U
    rw [mul_assoc,←Real.rpow_add hd0,←Real.rpow_mul_natCast hd0.le]
    congr 2; ring
  change C+(C*(n:ℝ))*V ≤ (d:ℝ)^((q:ℝ)*(ξ-a)) at hb
  calc
    _ = C*d + C*(n:ℝ)*V*U := by unfold U; rw [←hcombine]; ring
    _ ≤ U*(C+C*(n:ℝ)*V) := by nlinarith only [mul_le_mul_of_nonneg_left hdU hC]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (mul_nonneg hd0.le (Real.rpow_nonneg hd0.le _))).trans_eq hrate

/-- The known sixteenth-moment capped ridge estimate gives this instance independently. -/
theorem clippedPath_sixteenth_moment {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    {ξ : ℝ} (hξ : 0 < ξ) : ∀ᶠ d : ℕ in atTop,
      (∫ v, ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^16).trace
        ∂gaussianSample d (m d)) ≤ (d:ℝ)*((d:ℝ)^(1/2+ξ))^16 := by
  obtain ⟨V,hV,hR⟩ := integral_cappedRidgeResidual_sixteenth_le
  apply clippedPath_dyadic_of_scaled 3 ha hV.le _ hξ
  intro d m hd hm lam hl hu
  have h := hR d m hd (by exact_mod_cast hm) lam hl hu
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [show dyadic 3 = 16 from rfl]
  simp only [_root_.smul_pow,Matrix.trace_smul,smul_eq_mul,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (lam*Real.sqrt (d:ℝ))^16)).trans_eq
  have he : (Real.sqrt (d:ℝ))^16 = (d:ℝ)^8 := by rw [show 16=2*8 by decide,pow_mul,Real.sq_sqrt hd0.le]
  rw [mul_pow,he]; field_simp

/-- Threshold the eigenvalues at `s`, then use a higher even power on the
complement. Both sides retain the ordinary matrix trace. -/
private theorem trace_lower_even {d p q : ℕ} (heven : Even q) (A : Mat d) (hA : A.IsSymm) (hp : 2*p ≤ q)
    {s : ℝ} (hs : 0 < s) :
    (A^(2*p)).trace ≤ s^(2*p)*((d:ℝ)+(A^q).trace/s^q) := by
  let H := Matrix.isHermitian_iff_isSymm.mpr hA
  have hscalar (x : ℝ) : x^(2*p) ≤ s^(2*p)*(1+x^q/s^q) := by
    let y := |x|/s
    have hy : 0 ≤ y := div_nonneg (abs_nonneg _) hs.le
    have hpow : y^(2*p) ≤ 1+y^q := by
      rcases le_total y 1 with h | h
      · linarith only [pow_le_one₀ hy h (n:=2*p), pow_nonneg hy q]
      · linarith only [pow_le_pow_right₀ h hp]
    dsimp only [y] at hpow
    rw [div_pow,div_pow,Even.pow_abs (even_two_mul p), heven.pow_abs] at hpow
    exact ((div_le_iff₀ (pow_pos hs _)).mp hpow).trans_eq (mul_comm _ _)
  rw [trace_pow_eq_sum_eigenvalues H, trace_pow_eq_sum_eigenvalues H]
  apply (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hscalar (H.eigenvalues i)).trans_eq
  rw [←Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_div]
  simp

/-- Smaller powers follow by thresholding at the square-root dimension scale. -/
private theorem clippedPath_lower_of_dyadic {m : ℕ → ℕ}
    (k : ℕ) (hupper : ∀ {τ : ℝ}, 0 < τ → ∀ᶠ d : ℕ in atTop,
      (∫ v, ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^(dyadic k)).trace
        ∂gaussianSample d (m d)) ≤ (d:ℝ)*((d:ℝ)^(1/2+τ))^(dyadic k))
    (p : ℕ) (hp : 0 < p) (hu : 2*p ≤ dyadic k) {ξ : ℝ} (hξ : 0 < ξ) : ∀ᶠ d : ℕ in atTop,
      (∫ v, ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^(2*p)).trace
        ∂gaussianSample d (m d)) ≤ (d:ℝ)*((d:ℝ)^(1/2+ξ))^(2*p) := by
  have hgrow := ((tendsto_rpow_atTop (half_pos hξ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [hupper (half_pos hξ), hgrow, eventually_ge_atTop (1:ℕ)] with d h hd2 hd
  let s := (d:ℝ)^(1/2+ξ/2)
  let X := fun v : Fin (m d) → Fin d → ℝ => clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hs : 0< s := Real.rpow_pos_of_pos hd0 _
  have hXs (v) : (X v).IsSymm := by
    dsimp only [X,clippedPath]; split
    · exact centeredPath_isSymm _ _ _
    · exact Matrix.isSymm_zero
  have hI := clippedTrace_integrable (m:=m d) hd (aspect d (m d)) (mpLongInverseCap 1280 d 0) p hp
  have hI' := clippedTrace_integrable (m:=m d) hd (aspect d (m d)) (mpLongInverseCap 1280 d 0) (2^k) (by positivity)
  rw [←dyadic_eq_two_mul k] at hI'
  have hright : Integrable (fun v => s^(2*p)*((d:ℝ)+((X v)^(dyadic k)).trace/s^(dyadic k))) (gaussianSample d (m d)) :=
    ((integrable_const _).add (hI'.div_const _)).const_mul _
  apply (integral_mono hI hright (fun v => trace_lower_even (dyadic_even k) (X v) (hXs v) hu hs)).trans
  rw [integral_const_mul,integral_add (integrable_const _) (hI'.div_const _),integral_const,probReal_univ,
    one_smul,integral_div]
  have hle : (∫ v, ((X v)^(dyadic k)).trace ∂gaussianSample d (m d))/s^(dyadic k) ≤ d :=
    (div_le_iff₀ (pow_pos hs _)).mpr h
  have hx : (d:ℝ)^(1/2+ξ) = s * (d:ℝ)^(ξ/2) := by
    unfold s; rw [←Real.rpow_add hd0]; congr 1; ring
  change 2 ≤ (d:ℝ)^(ξ/2) at hd2
  have htwo : 2 ≤ ((d:ℝ)^(ξ/2))^(2*p) := hd2.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hd2] : 1 ≤ (d:ℝ)^(ξ/2)) (by omega : 1 ≤ 2*p))
  rw [hx,mul_pow]
  have hbase := mul_le_mul_of_nonneg_left (add_le_add_left hle (d:ℝ)) (pow_nonneg hs.le (2*p))
  nlinarith only [hbase, mul_le_mul_of_nonneg_left htwo (show 0 ≤ (d:ℝ)*s^(2*p) by positivity)]

/-- Transfer of all fixed even ridge moments to the clipped angular path. -/
theorem clippedPath_all_of_scaled {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hscaled : ∀ j : ℕ, 0 < j → ∃ V : ℝ, 1 ≤ V ∧ ∀ {d m : ℕ}, 0 < d → (m:ℝ) ≤ (d:ℝ)^2 →
      ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 →
      (∫ v, (((lam*Real.sqrt (d:ℝ)) • cappedRidgeResidual v lam)^(2*j)).trace ∂gaussianSample d m) ≤ V*d)
    (p : ℕ) (hp : 0 < p) {ξ : ℝ} (hξ : 0 < ξ) : ∀ᶠ d : ℕ in atTop,
      (∫ v, ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^(2*p)).trace
        ∂gaussianSample d (m d)) ≤ (d:ℝ)*((d:ℝ)^(1/2+ξ))^(2*p) := by
  obtain ⟨V,hV,hM⟩ := hscaled (2^p) (by positivity)
  apply clippedPath_lower_of_dyadic p (fun hτ => clippedPath_dyadic_of_scaled p ha (zero_le_one.trans hV) ?_ hτ) p hp ?_ hξ
  · rw [dyadic_eq_two_mul]; exact Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self.le)
  · rw [dyadic_eq_two_mul]; exact hM

/-- The angular path has the square-root dimension scale at every fixed even order. -/
theorem clippedPath_all_even_moments {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (p : ℕ) (hp : 0 < p) {ξ : ℝ} (hξ : 0 < ξ) : ∀ᶠ d : ℕ in atTop,
      (∫ v, ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^(2*p)).trace
        ∂gaussianSample d (m d)) ≤ (d:ℝ)*((d:ℝ)^(1/2+ξ))^(2*p) :=
  clippedPath_all_of_scaled ha RidgeMoment.integral_scaled_even p hp hξ

end EllipsoidFitting.Roadmap.AngularProjection

end
