import roadmap.critical_intermediate_projection
import roadmap.critical_intermediate_trace

/-! # Row tests for the short vertical matrix

The fourth trace of a symmetric matrix is the sum of squared row overlaps.
At the intermediate exponent a diagonal test and an off-diagonal test on
the short polynomial therefore suffice. Both tests clip at the operator
threshold and retain the signs in the row overlap.
-/

open Filter Topology Matrix MeasureTheory Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness CompressedLiftGram VerticalRawEvaluation GramRankOne
  VerticalTailVariance HorizontalMPEvolution VerticalLongFiniteCoefficients
open private calibrated_aspect_close from roadmap.critical_vertical_unit_path

private theorem min_sum_le_sum_min {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr : 0 ≤ r) :
    min (∑ i ∈ s, f i) r ≤ ∑ i ∈ s, min (f i) r := by
  by_cases h : ∀ i ∈ s, f i ≤ r
  · exact (min_le_left _ _).trans_eq (Finset.sum_congr rfl fun i hi => (min_eq_left (h i hi)).symm)
  · push Not at h
    obtain ⟨i,hi,hlarge⟩ := h
    exact (min_le_right _ _).trans ((min_eq_right hlarge.le).symm.le.trans
      (Finset.single_le_sum (f:=fun i => min (f i) r) (fun j hj => le_min (hf j hj) hr) hi))

private theorem trace_four_eq_rows {d : ℕ} (A : Mat d) (hA : A.IsSymm) :
    (A^4).trace = ∑ i, ∑ j, (∑ k, A i k * A j k)^2 := by
  have h : frobInner (A^2) (A^2) = (A^4).trace := by
    rw [frobInner,(hA.pow 2).eq,←pow_add]
  rw [←h,frobInner_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hE : (A^2) i j = ∑ k, A i k*A j k := by
    rw [pow_two,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hA.apply j k]
  rw [hE,pow_two]

private theorem short_comparison_symm {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) : (shortPolynomialComparison v γ H).IsSymm := by
  apply Matrix.IsSymm.sub _ (Matrix.isSymm_one.smul _)
  apply Matrix.IsSymm.sub _ ((liftMap_isSymm v _).smul _)
  apply Matrix.IsSymm.smul
  apply Matrix.IsSymm.add _ ((VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v H hH).smul _)
  simp only [Matrix.IsSymm,Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun l _ => (verticalLevel_isSymm v l H).eq

private theorem positive_stem_decay {d T : ℕ} (hd : 0 < d)
    (hT : (26/15:ℝ)*Real.log d ≤ T) :
    (7072/10000:ℝ)^T ≤ (d:ℝ)^(-(299/500:ℝ)) := by
  let a : ℝ := -(69/200)/64
  have hratio : (7072/10000:ℝ) ≤ Real.exp (-(69/200:ℝ)) := calc
    _ ≤ (1+a)^64 := by norm_num [a]
    _ ≤ (Real.exp a)^64 := pow_le_pow_left₀ (by norm_num [a])
      (by linarith only [Real.add_one_le_exp a]) _
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; norm_num [a]
  calc _ ≤ (Real.exp (-(69/200:ℝ)))^T := pow_le_pow_left₀ (by norm_num) hratio _
       _ ≤ _ := by
         rw [←Real.exp_nat_mul,Real.rpow_def_of_pos (by exact_mod_cast hd : (0:ℝ)< d)]
         apply Real.exp_le_exp.mpr
         linarith only [hT]

/-- Every bounded weighting of any stem interval above (26/15) log d fits
the clipped fourth-trace budget on the original sample. This includes the
deep tail and the last stems inside the short comparison. -/
theorem calibrated_stem_interval_clipped_fourth {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ (T N : ℕ) (w : ℕ → ℝ), (26/15:ℝ)*Real.log d ≤ T →
      (∀ l ∈ Finset.Ico T (N+1), |w l| ≤ 32) →
      let H := source ε c (witness hε hu).size d
      let A := fun v : Fin (m d) → Fin d → ℝ => ∑ l ∈ Finset.Ico T (N+1), w l • verticalLevel v l H
      (∫ v, min (((A v)^4).trace) ((d:ℝ)^(-(3/10:ℝ))) ∂gaussianSample d (m d)) ≤
        512^2*(d:ℝ)^(-(173/500:ℝ)) := by
  filter_upwards [ProfileEscape.calibrated_profile_inputs hε hu fam,calibrated_aspect_close hε hu fam,
    (positiveLocalizedActivation_mass_tendsto.comp (degree_tendsto hu)).eventually_le_const
      (by norm_num : (1:ℝ)<4)] with d ⟨hd,_,_,hf,_,hm,_⟩ hγ hc T N w hT hw
  intro H A
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  let K := degree ε d
  let f := retainedWith ε c (witness hε hu).size d
  have coeff : (∑j : Fin (12*K+2+1), activationCoefficients K j.val^2) ≤ 4 := by
    rw [←show (∑j : Fin (12*K+2+1),primalActivationCoefficients K j.val^2) =
      ∑j : Fin (12*K+2+1),activationCoefficients K j.val^2 by simp only [primalActivationCoefficients,neg_sq],
      primalActivationCoefficients_mass]
    exact hc
  have he := weighted_stem_energy_at_ratio (d:=d) (m:=m d) (N:=N) (T:=T) hd
    (by unfold aspect; positivity : 0 ≤ aspect d (m d)) (by linarith) (q:=7072/10000) (by norm_num) (by norm_num)
    (by norm_num at *; linarith only [hγ]) (le_of_eq (by unfold aspect; ring)) w hw f hf hm coeff
  let F := fun v => frobInner (A v) (A v)
  have hF : (∫ v, F v ∂gaussianSample d (m d)) ≤ 512^2*(d:ℝ)^(-(49/250:ℝ)) := by
    apply he.trans
    calc _ ≤ (d:ℝ)*(512*(d:ℝ)^(-(299/500:ℝ)))^2 := by gcongr; exact positive_stem_decay hd hT
         _ = _ := by
           rw [mul_pow,←Real.rpow_mul_natCast hd0.le,mul_left_comm]
           nth_rw 1 [←Real.rpow_one (d:ℝ)]
           rw [←Real.rpow_add hd0]
           norm_num
  have hi : Integrable F (gaussianSample d (m d)) := by
    have hp i j : IsPolyFn (fun v => A v i j) := by
      simp only [A,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      exact IsPolyFn.sum _ fun l _ => (verticalLevel_isPolyFn H l i j).smul _
    apply IsPolyFn.integrable
    simp only [F,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hp i j).mul (hp i j)
  let a := (d:ℝ)^(-(3/20:ℝ))
  have ha : 0 ≤ a := Real.rpow_nonneg hd0.le _
  have hcap : a^2 = (d:ℝ)^(-(3/10:ℝ)) := by
    dsimp only [a]
    rw [←Real.rpow_mul_natCast hd0.le]
    norm_num
  have hs v : (A v).IsSymm := by
    simp only [A,Matrix.IsSymm,Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun l _ => ((verticalLevel_isSymm v l H).smul _).eq
  apply (integral_mono_of_nonneg (μ:=gaussianSample d (m d))
    (.of_forall fun v => le_min (trace_even_pow_nonneg (hs v) (by decide : Even 4))
      (Real.rpow_nonneg hd0.le _)) (hi.const_mul a) (.of_forall fun v => ?_)).trans
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hF ha).trans_eq
    dsimp only [a]
    rw [mul_left_comm,←Real.rpow_add hd0]
    norm_num
  · change min _ _ ≤ a*F v
    by_cases h : F v ≤ a
    · apply (min_le_left _ _).trans (ProductVariance.trace_four_le_frob_sq (hs v) |>.trans ?_)
      simpa only [pow_two,F] using mul_le_mul_of_nonneg_right h (frobInner_self_nonneg (A v))
    · apply (min_le_right _ _).trans
      rw [←hcap,pow_two]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) ha

/-- Uniform diagonal and off-diagonal overlap tests for the row vectors of
the short comparison polynomial. The fixed constant is shared by both tests. -/
def ShortRowOverlapTest (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ i j : Fin d,
    (∫ v : Fin (m d) → Fin d → ℝ, let X := shortPolynomialComparison v (aspect d (m d)) (source ε c S d)
      min ((∑ k, X i k * X j k)^2) ((d:ℝ)^(-(3/10:ℝ))) ∂gaussianSample d (m d)) ≤
      if i = j then C*(d:ℝ)^(-(4/3:ℝ)) else C*(d:ℝ)^(-(7/3:ℝ))

/-- Local overlap bounds on the original Gaussian sample give the complete
vertical certificate wherever the inverse-cube exponent is below 3/40. -/
theorem vertical_of_short_row_overlap {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hbudget : 1/2-ε < 3/40) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hlocal : ShortRowOverlapTest ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  obtain ⟨C,hC,hmom⟩ := hlocal
  apply vertical_of_short_polynomial_comparison hε hu (by linarith) fam
  refine ⟨fun d => (d:ℝ)^(-(3/40:ℝ)),neg_power_small hε hu hbudget,?_⟩
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/30:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2*C)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
  filter_upwards [hmom,ProfileEscape.calibrated_profile_inputs hε hu fam] with d hM ⟨hd,_,_,hf,_,_,_⟩
  let H := source ε c (witness hε hu).size d
  let X := fun v : Fin (m d) → Fin d → ℝ => shortPolynomialComparison v (aspect d (m d)) H
  let μ := gaussianSample d (m d)
  let R := (d:ℝ)^(-(3/10:ℝ))
  let O := fun (i j : Fin d) v => min ((∑ k, X v i k * X v j k)^2) R
  have hhd : (0:ℝ) < d := by exact_mod_cast hd
  have hR : 0 ≤ R := Real.rpow_nonneg hhd.le _
  have hX i j : IsPolyFn (fun v => X v i j) := shortPolynomialComparison_poly hd _ H i j
  have hs v : (X v).IsSymm := short_comparison_symm v _ H
    (properHorizontalPolynomial_mem_horizontalSpace _ _ _ hf)
  have hO i j : Integrable (O i j) μ := by
    have hp := ((IsPolyFn.sum Finset.univ fun k _ => (hX i k).mul (hX j k)).pow 2).integrable
    exact hp.inf (integrable_const _)
  apply qf_failure_le_intermediate_fourth hd X hX hs
  have he (v) : min (((X v)^4).trace) R ≤ ∑ i, ∑ j, O i j v := by
    rw [trace_four_eq_rows _ (hs v)]
    exact (min_sum_le_sum_min _ _ (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) hR).trans
      (Finset.sum_le_sum fun i _ => min_sum_le_sum_min _ _ (fun j _ => sq_nonneg _) hR)
  have hb := integral_mono_of_nonneg (μ:=μ)
    (.of_forall (fun v => le_min (trace_even_pow_nonneg (hs v) (by decide : Even 4)) hR))
    (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hO i j))) (.of_forall he)
  let a := C*(d:ℝ)^(-(4/3:ℝ))
  let b := C*(d:ℝ)^(-(7/3:ℝ))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb' : 0 ≤ b := by dsimp only [b]; positivity
  have hsum (i : Fin d) : (∑ j, ∫ v, O i j v ∂μ) ≤ a+d*b := by
    calc _ ≤ ∑ j, ((if i = j then a else 0) + b) := by
                apply Finset.sum_le_sum
                intro j _
                have h := hM i j
                by_cases hij : i=j
                · simp only [hij,ite_true] at h ⊢
                  exact h.trans (le_add_of_nonneg_right hb')
                · simpa only [hij,ite_false,zero_add] using h
         _ = _ := by simp [Finset.sum_add_distrib]
  apply hb.trans
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hO i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hO _ j)]
  apply (Finset.sum_le_sum fun i _ => hsum i).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,a,b]
  have hpow (u : ℝ) : (d:ℝ)*(d:ℝ)^u = (d:ℝ)^(1+u) := by
    rw [Real.rpow_add hhd,Real.rpow_one]
  rw [mul_add,show (d:ℝ)*(C*(d:ℝ)^(-(4/3:ℝ))) = C*((d:ℝ)*(d:ℝ)^(-(4/3:ℝ))) by ring,hpow,
    show (d:ℝ)*((d:ℝ)*(C*(d:ℝ)^(-(7/3:ℝ)))) = C*((d:ℝ)*((d:ℝ)*(d:ℝ)^(-(7/3:ℝ)))) by ring,hpow,hpow]
  norm_num
  ring

end EllipsoidFitting.Roadmap.VerticalPolynomial
