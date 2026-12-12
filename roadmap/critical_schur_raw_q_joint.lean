import roadmap.critical_schur_native_self
import graph.wishart.projected_identity_event
import proof.polynomial.angular
import proof.seed.identity_lift
import graph.projected.identity
import proof.ridge.gaussian

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph RemainingScaffold CompressedLiftGram WishartProjection ProjectedIdentityRotation
  RemainingScaffold.FreshQuadraticGate

private theorem wishart_factor_le {d n : ℕ} (hd : 16 ≤ d)
    (hcal : (d:ℝ)^2/8 ≤ (n:ℝ)) :
    (∫ w : Fin n → Fin d → ℝ, (2+wishartStatistic w)*wishartStatistic w ∂gaussianSample d n) ≤ 714 := by
  let W := fun w : Fin n → Fin d → ℝ => wishartStatistic w
  let c := ((d:ℝ)^2+d)/(n:ℝ)
  have dd : (16:ℝ) ≤ d := by exact_mod_cast hd
  have npos : (0:ℝ) < n := by nlinarith only [dd,hcal,sq_nonneg ((d:ℝ)-16)]
  have hn : n ≠ 0 := by exact_mod_cast npos.ne'
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hW := integral_wishartStatistic_le_sixteen (by omega : 0< d) hcal
  have hc : c ≤ 16 := by simpa only [c,integral_wishartStatistic (by omega : d≠0) hn] using hW
  have hvar := integral_wishartStatistic_centered_sq_le (by omega : 0< d) hcal
  have hvarle : 109056/(d:ℝ)^2 ≤ 426 := (div_le_iff₀ (by positivity : 0<(d:ℝ)^2)).mpr
    (by nlinarith only [dd,sq_nonneg ((d:ℝ)-16)])
  have hpoly : IsPolyFn W := wishartStatistic_isPolyFn
  have hdev : Integrable (fun w => (W w-c)^2) (gaussianSample d n) :=
    ((hpoly.add (.const (-c))).pow 2).integrable.congr (by filter_upwards with w; simp [sub_eq_add_neg])
  have hmean : (∫w,W w ∂gaussianSample d n) = c :=
    integral_wishartStatistic (by omega) hn
  have he (w : Fin n → Fin d → ℝ) :
      (2+W w)*W w = (W w-c)^2+(2+2*c)*W w-c^2 := by ring
  change (∫w,(2+W w)*W w ∂gaussianSample d n) ≤ _
  simp_rw [he]
  have hlin : Integrable (fun w => (2+2*c)*W w) (gaussianSample d n) := hpoly.integrable.const_mul _
  have hfirst : Integrable (fun w => (W w-c)^2+(2+2*c)*W w) (gaussianSample d n) := hdev.add hlin
  rw [integral_sub hfirst (integrable_const _),integral_add hdev hlin,
    integral_const_mul,hmean,integral_const,probReal_univ,one_smul]
  change (∫w,(W w-c)^2 ∂gaussianSample d n) ≤ _ at hvar
  nlinarith only [hvar,hvarle,hc,pow_le_pow_left₀ hc0 hc 2]

/-- On the joint Gaussian sample and fresh raw row, the mean-square quadratic
measurement of the deleted projected identity is at most 714/d². -/
theorem iterated_raw_projected_identity_second {d n : ℕ} (hd : 16 ≤ d)
    (hl : (d:ℝ)^2/8 ≤ (n:ℝ)) (hu : n ≤ d*(d+1)/2) :
    (∫ w : Fin n → Fin d → ℝ, ∫ g : Fin d → ℝ, (g ⬝ᵥ (projPerp w (1:Mat d) *ᵥ g))^2
      ∂gaussianPoint d ∂gaussianSample d n) ≤ 714/(d:ℝ)^2 := by
  let W (w : Fin n → Fin d → ℝ) := wishartStatistic w
  let F (w : Fin n → Fin d → ℝ) := (2+W w)*W w
  let k := 1/(d:ℝ)^2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hF : IsPolyFn F := ((IsPolyFn.const 2).add wishartStatistic_isPolyFn).mul wishartStatistic_isPolyFn
  have hn : n ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero] at hl
    have dd : (16:ℝ)≤ d := by exact_mod_cast hd
    nlinarith only [hl,dd,sq_nonneg ((d:ℝ)-16)]
  have hraw : ∀ᵐ w ∂gaussianSample d n, IsUnit (gramMatrix w).det :=
    ae_iff.mpr (gaussianSample_gram_singular hu)
  apply (integral_mono_of_nonneg (ae_of_all _ fun w => integral_nonneg fun g => sq_nonneg (g ⬝ᵥ (projPerp w (1:Mat d) *ᵥ g)))
    (hF.integrable.const_mul k) ?_).trans
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (wishart_factor_le hd hl) hk).trans_eq (by dsimp only [k];ring)
  · filter_upwards [hraw] with w hw
    let Y := projPerp w (1:Mat d)
    have htr : frobInner Y Y = Y.trace := t11_frob_projPerp_one w hw
    have hb : 0≤ Y.trace ∧ Y.trace≤ W w := ⟨htr ▸ frobInner_self_nonneg Y,
      htr ▸ frob_projected_identity_le_wishartStatistic hn w hw⟩
    have hp : (2+Y.trace)*Y.trace ≤ F w :=
      mul_le_mul (by simpa only [add_comm] using add_le_add_left hb.2 2) hb.2 hb.1 (by linarith only [hb.1,hb.2])

    have hs : Y.IsSymm := Matrix.isSymm_one.sub (projS_isSymm ..)
    have he := integral_gaussianPoint_quadratic_sq Y hs
    change (∫g : Fin d → ℝ, (g ⬝ᵥ (Y *ᵥ g))^2 ∂gaussianPoint d) ≤ k*F w
    rw [he,htr]
    exact (show _ = k*((2+Y.trace)*Y.trace) from by dsimp only [k];ring).trans_le
      (mul_le_mul_of_nonneg_left hp hk)


theorem measurable_projection_entries {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (W : Ω → Fin n → Fin d → ℝ) (X : Ω → Mat d) (hW : Measurable W)
    (hX : ∀i j, Measurable (fun x => X x i j)) (i j : Fin d) :
    Measurable (fun p => projPerp (W p) (X p) i j) := by
  have hw (a : Fin n) (k : Fin d) : Measurable (fun p => W p a k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply a).comp hW)
  have hG (a b : Fin n) : Measurable (fun p => (gramMatrix (W p))⁻¹ a b) :=
    (OriginalEstimatesProof.measurable_gramMatrix_inv_entry d n a b).comp hW
  simp only [projPerp_apply, Matrix.sub_apply,projS_apply,liftMap_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,constraintMap_apply,Matrix.mulVec,dotProduct]
  apply (hX i j).fun_sub
  apply Finset.measurable_fun_sum
  intro a _
  apply Measurable.fun_mul _ ((hw a i).fun_mul (hw a j))
  apply Finset.measurable_fun_sum
  intro b _
  apply (hG a b).fun_mul
  apply Finset.measurable_fun_sum
  intro k _
  apply (hw b k).fun_mul
  exact Finset.measurable_fun_sum _ (fun t _ => (hX k t).fun_mul (hw b t))

private theorem projected_raw_quadratic_le {d n : ℕ} (w : Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    (x ⬝ᵥ (projPerp w (1:Mat d) *ᵥ x))^2 ≤ (d:ℝ)*(x ⬝ᵥ x)^2 := by
  let Y := projPerp w (1:Mat d)
  have h := frobInner_sq_le_self_mul_self Y (vecMulVec x x)
  rw [frobInner_vecMulVec_same_eq_quadratic,frobInner_vecMulVec_self_same] at h
  have hn : frobInner Y Y ≤ (d:ℝ) := by
    by_cases hfull : IsUnit (gramMatrix w).det
    · have hpy := frobInner_pythagoras w hfull (1:Mat d)
      rw [frobInner_one_one] at hpy
      linarith only [hpy,frobInner_self_nonneg (projS w (1:Mat d))]
    · simp only [Y,projPerp_apply,projS_apply,Matrix.nonsing_inv_apply_not_isUnit _ hfull,
        Matrix.zero_mulVec,map_zero,sub_zero,frobInner_one_one,le_refl]

  exact h.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

theorem projected_raw_memLp {d n : ℕ} (i : Fin (n+1)) :
    MemLp (fun v : Fin (n+1) → Fin d → ℝ =>
      v i ⬝ᵥ (projPerp (deleteRow i v) (1:Mat d) *ᵥ v i)) 2 (gaussianSample d (n+1)) := by
  let w := fun v : Fin (n+1) → Fin d → ℝ => deleteRow i v
  let Y := fun v => projPerp (w v) (1:Mat d)
  let q := fun v => v i ⬝ᵥ (Y v *ᵥ v i)
  have hw : Measurable w := Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j)
  have hY (j k : Fin d) : Measurable (fun v => Y v j k) :=
    measurable_projection_entries w (fun _ => (1:Mat d)) hw (fun _ _ => measurable_const) j k
  have hq : Measurable q := by
    dsimp only [q,dotProduct,Matrix.mulVec]
    apply Finset.measurable_fun_sum
    intro j _
    apply ((measurable_pi_apply j).comp (measurable_pi_apply i)).fun_mul
    exact Finset.measurable_fun_sum _ (fun k _ =>
      (hY j k).fun_mul ((measurable_pi_apply k).comp (measurable_pi_apply i)))
  apply (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mpr
  have hp : IsPolyFn (fun v : Fin (n+1) → Fin d → ℝ => (v i ⬝ᵥ v i)^2) :=
    (IsPolyFn.sum _ fun j _ => (IsPolyFn.coord i j).mul (IsPolyFn.coord i j)).pow 2
  apply (hp.integrable.const_mul (d:ℝ)).mono' (hq.pow_const 2).aestronglyMeasurable
  exact .of_forall fun v => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact projected_raw_quadratic_le (w v) (v i)

/-- Original Gaussian row law, with all other rows used for the actual
raw projector of the identity. -/
theorem deleted_raw_projected_identity_second {d n : ℕ} (hd : 16≤ d)
    (hl : (d:ℝ)^2/8≤(n:ℝ)) (hu : n≤ d*(d+1)/2) (i : Fin (n+1)) :
    (∫ v : Fin (n+1) → Fin d → ℝ, (v i ⬝ᵥ (projPerp (deleteRow i v) (1:Mat d) *ᵥ v i))^2
      ∂gaussianSample d (n+1)) ≤ 714/(d:ℝ)^2 := by
  let F := fun v : Fin (n+1) → Fin d → ℝ => (v i ⬝ᵥ (projPerp (deleteRow i v) (1:Mat d) *ᵥ v i))^2
  change (∫v,F v ∂Measure.pi (fun _ : Fin (n+1) => gaussianPoint d)) ≤ _
  rw [ChainEnergy.integral_insertNth (gaussianPoint d) i F (projected_raw_memLp i).integrable_sq]
  have hw (g : Fin d → ℝ) (u : Fin n → Fin d → ℝ) : deleteRow i (i.insertNth g u) = u := by
    funext j
    exact Fin.insertNth_apply_succAbove i _ _ j
  simpa only [F,hw,Fin.insertNth_apply_same,gaussianSample] using
    iterated_raw_projected_identity_second hd hl hu

end EllipsoidFitting.Roadmap.VerticalPolynomial
