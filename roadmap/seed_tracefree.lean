import roadmap.seed_pattern_moment
import proof.seed.tracefree_lift
import proof.polynomial.vertical.feedback

/-! # The angular variance estimate for the trace-free diagonal seed lift

Conditionally on the row directions, the centered radial coefficients already have a trace
moment estimate of every fixed order. Choosing its order as a function of the exponent reduces
the square-root bound to a subpolynomial estimate for the angular variance proxy. -/

open Matrix MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator ENNReal
namespace EllipsoidFitting.Roadmap.SeedTracefree
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold GramRankOne MPInverse
  CompressedLiftGram ProductVariance ProjectedIdentityRotation Quantitative.polynomialWitness

/-- Fixed-order Markov arithmetic with proxy at most a constant times the θ-th power of d,
trace at most a constant times d and threshold the (−1/2+θ)-th power of d. -/
theorem radial_markov_budget {θ K A T : ℝ} (hθ : 0 < θ) (hK : 0 < K) (hA : 0 < A)
    (hT : 0 < T) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ᶠ n : ℕ in atTop, let d := (n : ℝ)
      (K*q*(A*d^θ)/d)^(q-1) * (K*(T*d)/d) / (d^(-(1/2)+θ)/2)^(2*q) ≤ d^(-2 : ℝ)/256 := by
  obtain ⟨p,hp⟩ := exists_nat_gt (4/θ)
  have hpθ := (div_lt_iff₀ hθ).mp hp
  let q := p+1
  let C := (K*q*A)^p*(K*T)*2^(2*q)
  refine ⟨q, by dsimp [q]; omega, ?_⟩
  filter_upwards [eventually_ge_atTop (⌈256*C⌉₊+1)] with n hn
  have hd : 1 ≤ n := by omega
  have hdR : (0 : ℝ) < n := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hd
  have hC : C ≤ (n : ℝ)/256 := by
    have hle : (⌈256*C⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈256*C⌉₊ ≤ n)
    linarith [Nat.le_ceil (256*C)]
  have hbase : K*q*(A*(n : ℝ)^θ)/n = (K*q*A)*(n : ℝ)^(θ-1) := by
    rw [Real.rpow_sub hdR, Real.rpow_one]; ring
  have hden : ((n : ℝ)^(-(1/2)+θ)/2)^(2*q) = (n : ℝ)^((-(1/2)+θ)*(2*q : ℕ)) / 2^(2*q) := by
    rw [div_pow, Real.rpow_mul_natCast hdR.le]
  have he : (θ-1)*p - (-(1/2)+θ)*(2*q : ℕ) ≤ -3 := by
    dsimp [q]; push_cast; nlinarith
  change (K*q*(A*(n : ℝ)^θ)/n)^(q-1)*(K*(T*n)/n) / _ ≤ _
  rw [hbase, show q-1=p by simp [q], mul_pow, ← Real.rpow_mul_natCast hdR.le,
    show K*(T*(n : ℝ))/n = K*T by field_simp, hden]
  calc _ = C * (n : ℝ)^((θ-1)*p - (-(1/2)+θ)*(2*q : ℕ)) := by
             rw [Real.rpow_sub hdR, div_div_eq_mul_div]; dsimp [C]; ring
       _ ≤ C*(n : ℝ)^(-3 : ℝ) := mul_le_mul_of_nonneg_left
         (Real.rpow_le_rpow_of_exponent_le h1 he) (by dsimp [C]; positivity)
       _ ≤ ((n : ℝ)/256)*(n : ℝ)^(-3 : ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
       _ = _ := by simp only [Real.rpow_neg hdR.le, Real.rpow_ofNat]; field_simp

/-- The p-th power of the mean squared operator norm is controlled by the
mean of the 2p-th traces over permutations. -/
private theorem averaged_bad_majorant {d m : ℕ} (hd : 2 ≤ d) (v : Fin m → Fin d → ℝ)
    {r : ℝ} (hr : 0 < r) (p : ℕ) (hp : 0 < p) (hbad : ¬QFBound (diagResidualAverage v) r) :
    1 ≤ ((d:ℝ)^p / ((Nat.factorial d:ℝ)*r^p))*∑ π : Equiv.Perm (Fin d),
      ((projPerp v (Matrix.diagonal (twoValuedPattern d ∘ π)))^(2*p)).trace := by
  let R (π : Equiv.Perm (Fin d)) := projPerp v (Matrix.diagonal (twoValuedPattern d ∘ π))
  let N : ℝ := Nat.factorial d
  let S := ∑ π, ‖R π‖^2
  let T := ∑ π, ((R π)^(2*p)).trace
  have hsym (π) : (R π).IsSymm := by
    dsimp only [R,projPerp_apply]
    exact (Matrix.isSymm_diagonal _).sub (projS_isSymm v _)
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.factorial_pos d
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hann : 0 ≤ ((d:ℝ)-1)/N := div_nonneg (by linarith) hN.le
  have hq (π) : QFBound ((R π)^2) (‖R π‖^2) :=
    RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm ((hsym π).pow 2) (norm_pow_le' _ (by decide))
  have hg : QFBound (diagResidualAverage v) (((d:ℝ)-1)/N*S) := by
    exact (abs_of_nonneg hann) ▸ ((QFBound.sum Finset.univ (fun π _ => hq π)).smul (((d:ℝ)-1)/N))
  have hrad := lt_of_not_ge (fun hh => hbad (hg.mono hh))
  have hx : r*N ≤ (d:ℝ)*S := by
    have hh : r < (((d:ℝ)-1)*S)/N := by convert hrad using 1; ring
    nlinarith only [(lt_div_iff₀ hN).mp hh,hS]
  have hstep := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
    (f := fun π => ‖R π‖^2) (fun _ _ => sq_nonneg _) (p-1)
  have hj (π : Equiv.Perm (Fin d)) : (‖R π‖^2)^p ≤ ((R π)^(2*p)).trace := by
    rw [←pow_mul]; exact OriginalEstimatesProof.norm_even_le_symmetric_trace (hsym π) hp
  have hS' : S^p ≤ N^(p-1)*T := by
    simp only [Finset.card_univ,Fintype.card_perm,Fintype.card_fin,show p-1+1=p by omega] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hj π) (pow_nonneg hN.le _))
  have he := pow_le_pow_left₀ (mul_nonneg hr.le hN.le) hx p
  rw [mul_pow,mul_pow] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left hS' (pow_nonneg (Nat.cast_nonneg d) p))
  change 1 ≤ ((d:ℝ)^p / (N*r^p))*T
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hN (pow_pos hr _)),one_mul]
  apply le_of_mul_le_mul_right _ (pow_pos hN (p-1))
  calc N*r^p*N^(p-1) = r^p*N^p := by
         rw [show N^p = N^(p-1)*N by rw [←pow_succ]; congr 1;omega]
         ring
       _ ≤ _ := hh
       _ = _ := by ring

private theorem averaged_of_moments {m : ℕ → ℕ} {γ : ℕ → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (hM : ∀ k : ℕ, ∀ {u : ℝ}, 0< u → ∀ᶠ d : ℕ in atTop, ∀ π : Equiv.Perm (Fin d),
      let G := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        (∀ c, |v c ⬝ᵥ v c-1|≤1/2)}
      let F := fun v : Fin (m d) → Fin d → ℝ => ((projPerp v (Matrix.diagonal (twoValuedPattern d ∘ π)))^(2*2^k)).trace
      Integrable (G.indicator F) (gaussianSample d (m d)) ∧
      (∫ v, G.indicator F v ∂gaussianSample d (m d)) ≤ (d:ℝ)*((d:ℝ)^(-(1/2)+u))^(2*2^k)) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
      (∀ c, |v c ⬝ᵥ v c-1| ≤ 1/2) ∧ ¬QFBound (diagResidualAverage v) ((d:ℝ)^θ)} ≤
        (1/4:ENNReal)*smallFailure d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8/θ)
  let p := 2^k
  have hp : 0< p := by dsimp [p]; positivity
  have hpk : (k:ℝ) ≤ p := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  have hθp : 8 ≤ θ*p := by nlinarith only [(div_lt_iff₀ hθ).mp hk, mul_le_mul_of_nonneg_left hpk hθ.le]
  filter_upwards [hM k (by positivity : 0 < θ/4),eventually_ge_atTop (4:ℕ)] with d hM hd
  have hd4 : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  let N : ℝ := Nat.factorial d
  let r := (d:ℝ)^θ
  let G := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        (∀ c, |v c ⬝ᵥ v c-1|≤1/2)}
  let F (π : Equiv.Perm (Fin d)) (v : Fin (m d) → Fin d → ℝ) :=
    G.indicator (fun w => ((projPerp w (Matrix.diagonal (twoValuedPattern d ∘ π)))^(2*p)).trace) v
  let K := (d:ℝ)^p / (N*r^p)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.factorial_pos d
  have hr : 0 < r := Real.rpow_pos_of_pos hd0 _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hI (π) : Integrable (F π) (gaussianSample d (m d)) := (hM π).1
  have hF0 (π v) : 0 ≤ F π v := by
    apply Set.indicator_nonneg
    intro w _
    apply trace_pow_two_mul_nonneg _ p
    rw [projPerp_apply]; exact (Matrix.isSymm_diagonal _).sub (projS_isSymm _ _)
  have hbad := ((integrable_finsetSum _ (fun π _ => hI π)).const_mul K).measure_le_integral
    (.of_forall (fun v => mul_nonneg hK (Finset.sum_nonneg fun π _ => hF0 π v)))
    (s := {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
      (∀ c, |v c ⬝ᵥ v c-1| ≤ 1/2) ∧ ¬QFBound (diagResidualAverage v) r})
    (fun v hv => by
      have hg : v ∈ G := ⟨hv.1,hv.2.1,hv.2.2.1⟩
      simpa only [F,Set.indicator_of_mem hg] using (averaged_bad_majorant (by omega) v hr p hp hv.2.2.2))
  apply hbad.trans
  rw [integral_const_mul,integral_finsetSum _ (fun π _ => hI π)]
  have hs := Finset.sum_le_sum (fun π (_:π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d)))) => (hM π).2)
  change (∑ π, ∫ v, F π v ∂gaussianSample d (m d)) ≤ _ at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at hs
  apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs hK)).trans
  let x := (d:ℝ)^(-(1/2)+θ/4)
  change ENNReal.ofReal (K*(N*((d:ℝ)*x^(2*p)))) ≤ _
  have hrate : K*(N*((d:ℝ)*x^(2*p))) = (d:ℝ)^(1-θ*p/2) := by
    rw [show K*(N*((d:ℝ)*x^(2*p))) = (d:ℝ)^p*((d:ℝ)*x^(2*p))/r^p by
      dsimp only [K]; field_simp]
    dsimp only [r,x]
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,←Real.rpow_natCast (d:ℝ) p]
    conv_lhs => lhs; rhs; lhs; rw [←Real.rpow_one (d:ℝ)]
    simp only [←Real.rpow_add hd0,←Real.rpow_sub hd0]
    congr 1; push_cast;ring
  rw [hrate,smallFailure, show (1/4:ENNReal) = ENNReal.ofReal (1/4:ℝ) by simp,
    ←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (d:ℝ)) (by linarith only [hθp] : 1-θ*p/2 ≤ -3)).trans
  rw [show (-3:ℝ) = -1 + -2 by norm_num,Real.rpow_add hd0,Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_right (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hd4) (Real.rpow_nonneg hd0.le _)

/-- The angular variance proxy is subpolynomial with the inverse-square failure
rate used by the radial seed calculation. -/
theorem averaged_residual_subpolynomial {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    {θ : ℝ} (hθ : 0 < θ) (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧
      OffdiagWindowGood (γ d) v ∧ (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1/2) ∧
      ¬QFBound (diagResidualAverage v) ((d : ℝ)^θ)} ≤ (1/4 : ENNReal)*smallFailure d := by
  exact averaged_of_moments hθ (fun k {_} hu => gated_projperm_moment h k hu)

/-- The trace-free seed lift at square-root scale from the averaged residual. -/
theorem seed_tracefree_lift {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (h : AdmissibleFamily ε a m γ) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ d : ℕ in atTop,
    gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
      ¬QFBound (offdiagInverseProjection v (calRTraceFreeDiagonal v))
        (F*(d : ℝ)^(-(1/2-θ)))} ≤ (1/2 : ENNReal)*smallFailure d := by
  obtain ⟨Cp,hCp,hproxy⟩ := angularProxy_qfBound_of_average
  obtain ⟨Ct,hCt,htrace⟩ := angularProxy_trace_le
  obtain ⟨K,hK,htail⟩ := angularDiagLift_radial_tail
  obtain ⟨q,hq,hnum⟩ := radial_markov_budget hθ hK (mul_pos (by norm_num : (0 : ℝ)<2) hCp) hCt
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    refine ⟨by norm_num, by norm_num, Eventually.of_forall (fun _ => rfl), ?_⟩
    filter_upwards [h.calibrated,h.aspect_range] with d hcal hz
    rwa [← hcal]
  have hhalf := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15/32)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  have hlarge := ((tendsto_rpow_atTop (by linarith : 0 < 1/2 + θ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2400
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [feedback_dimensions ha,h.aspect_range, eventually_rowNorm_gate_failure_le,
    averaged_residual_subpolynomial hθ h, hnum, hlarge, hhalf, eventually_ge_atTop (8 : ℕ)] with
    d hdim hwindow hgate hWμ hnumd hlarge hhalf hd8
  have hd1 : 1 ≤ d := by omega
  have hd2' : 2 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  obtain ⟨hsl, hsN, -⟩ := hdim
  have hsu : (m d : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast hsN
  have hhalf : (d : ℝ)^(-15/32 : ℝ) ≤ 1/2 := by simpa only [Function.comp_apply, neg_div] using hhalf
  set t := (d : ℝ)^(-(1/2)+θ) with ht_def
  have ht : 0 < t := Real.rpow_pos_of_pos hdpos _
  set ν := (2 * Cp) * (d : ℝ)^θ with hν_def
  have hν : 0 ≤ ν := by positivity
  set T : ℝ := Ct * d with hT_def
  have hsmalld : 2/(d : ℝ)*300 ≤ t/4 := by
    have he : t * d = (d : ℝ)^(1/2+θ) := by
      rw [ht_def, ← Real.rpow_add_one hdpos.ne']; congr 1; ring
    rw [le_div_iff₀ (by norm_num)]
    apply (mul_le_mul_iff_left₀ hdpos).mp
    rw [he]
    calc _ = 2400 := by field_simp; norm_num
         _ ≤ _ := hlarge
  let A : Set (Fin (m d) → Fin d → ℝ) := {θ | QFBound (angularProxy θ) ν ∧
    (angularProxy θ).trace ≤ T ∧ QFBound (angularDiagLift θ (fun _ => 1)) 300}
  let S : Set ((Fin (m d) → Fin d → ℝ) × (Fin (m d) → ℝ)) := {p | (∀ c, |p.2 c - 1| ≤ 1 / 2) ∧
    ¬QFBound (angularDiagLift p.1 (fun c => 1 - (p.2 c)⁻¹)) t}
  let Gt : Set (Fin (m d) → Fin d → ℝ) :=
    {v | ∃ c, (d : ℝ) ^ (-15 / 32 : ℝ) < |v c ⬝ᵥ v c - 1|}
  let W : Set (Fin (m d) → Fin d → ℝ) := {v | SeedWindowGood (γ d) v ∧
    OffdiagWindowGood (γ d) v ∧ (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) ∧
    ¬QFBound (diagResidualAverage v) ((d : ℝ)^θ)}
  let E : Set (Fin (m d) → Fin d → ℝ) := {v | unitRows v ∈ A ∧ (unitRows v, sqNorms v) ∈ S}
  have hA : MeasurableSet A := by
    have h1 := measurableSet_qfBound (fun θ : Fin (m d) → Fin d → ℝ => angularProxy θ)
      (fun i j => measurable_angularProxy_entry i j) ν
    have h2 : MeasurableSet {θ : Fin (m d) → Fin d → ℝ | (angularProxy θ).trace ≤ T} :=
      measurableSet_le (Finset.measurable_sum _
        (fun i _ => measurable_angularProxy_entry i i)) measurable_const
    have h3 := measurableSet_qfBound (fun θ : Fin (m d) → Fin d → ℝ =>
      angularDiagLift θ (fun _ => 1)) (fun i j => measurable_angularDiagLift_fixed_entry _ i j) 300
    exact h1.inter (h2.inter h3)
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : (Fin (m d) → Fin d → ℝ) × (Fin (m d) → ℝ) |
        ∀ c, |p.2 c - 1| ≤ 1 / 2} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun c =>
        measurableSet_le (((measurable_pi_apply c).comp measurable_snd).sub
          measurable_const).abs measurable_const
    have h2 := (measurableSet_qfBound (fun p : (Fin (m d) → Fin d → ℝ) × (Fin (m d) → ℝ) =>
      angularDiagLift p.1 (fun c => 1 - (p.2 c)⁻¹))
      (fun i j => measurable_angularDiagLift_entry i j) t).compl
    exact h1.inter h2
  -- off the gate and the averaged residual, a large step-04 matrix lands in `E`
  have hsub : {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
      ¬QFBound (offdiagInverseProjection v (calRTraceFreeDiagonal v)) (1 * t)} ⊆ Gt ∪ W ∪ E := by
    rintro v ⟨hg, hoff, hbad⟩
    by_cases hGv : v ∈ Gt
    · exact Or.inl (Or.inl hGv)
    have hη : ∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2 := by
      intro c
      by_contra hlt
      exact hGv ⟨c, lt_of_le_of_lt hhalf (not_le.mp hlt)⟩
    by_cases hWv : QFBound (diagResidualAverage v) ((d : ℝ)^θ)
    · right
      have hvz : ∀ c, v c ⬝ᵥ v c ≠ 0 := by
        intro c hc
        have := hη c
        rw [hc, zero_sub, abs_neg, abs_one] at this
        norm_num at this
      have hpolar := tracefree_lift_eq_angular v hvz
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · apply (hproxy hd2' v hwindow.1 hwindow.2 hsl hsu hg.1 hoff hη
          (Real.rpow_nonneg hdpos.le _) hWv).mono
        have hx := Real.one_le_rpow (by exact_mod_cast hd1 : (1 : ℝ) ≤ d) hθ.le
        dsimp [ν]
        nlinarith [mul_le_mul_of_nonneg_left hx hCp.le]
      · exact htrace hd1 v hwindow.1 hwindow.2 hsl hsu hg.1 hoff hη
      · exact angularDiagLift_one_qfBound hd1 v hwindow.1 hwindow.2 hsl hsu hg.1 hoff hη
      · exact hη
      · intro hq
        apply hbad
        rw [one_mul, hpolar]
        exact hq
    · exact Or.inl (Or.inr ⟨hg, hoff, hη, hWv⟩)
  have hGμ : gaussianSample d (m d) Gt ≤ (1 / 64 : ℝ≥0∞) * smallFailure d := hgate (m d) hsN
  have hEμ : gaussianSample d (m d) E ≤ ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 256) := by
    refine measure_le_of_indepFun_section measurable_unitRows measurable_sqNorms
      (indepFun_unitRows_sqNorms hd1) hA hS ?_
    intro θ hθ
    obtain ⟨hθV, hθT, hθ1⟩ := hθ
    have hsec := htail hd8 θ hν hθV hθT hθ1 ht hsmalld q hq
    refine le_trans (le_of_eq ?_) (hsec.trans (ENNReal.ofReal_le_ofReal hnumd))
    rfl
  have hfail : (1/64 : ENNReal)*smallFailure d + (1/4 : ENNReal)*smallFailure d +
      ENNReal.ofReal ((d : ℝ)^(-2 : ℝ)/256) ≤ (1/2 : ENNReal)*smallFailure d := by
    have h64 : (1/64 : ENNReal) = ENNReal.ofReal (1/64 : ℝ) := by simp
    have h4 : (1/4 : ENNReal) = ENNReal.ofReal (1/4 : ℝ) := by simp
    have h2 : (1/2 : ENNReal) = ENNReal.ofReal (1/2 : ℝ) := by simp
    unfold smallFailure
    rw [h64, h4, h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.rpow_nonneg hdpos.le (-2 : ℝ)]
  rw [show -(1/2-θ) = -(1/2)+θ by ring]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans
      ((add_le_add (add_le_add hGμ hWμ) hEμ).trans hfail)))

end EllipsoidFitting.Roadmap.SeedTracefree
