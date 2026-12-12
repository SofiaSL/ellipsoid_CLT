import roadmap.critical_intermediate_mixed_prices
import roadmap.critical_intermediate_creation
import proof.polynomial.vertical.derivative.probability

/-! At degree exponent at most 1/45 every mixed old/fresh initial raw
fourth moment decays. The word length and tree cutoff share a single
scale at bounded deficit, while higher deficits use the full word volume. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open HorizontalSpaceSupport HorizontalPins InitialWrapHermite Quantitative
  OriginalEstimatesProof ProperRecursion HorizontalMPEvolution VerticalTailVariance
open EllipsoidFitting.Roadmap
open private rawDeficit from roadmap.critical_intermediate_created_profiles

noncomputable def mixedMomentConstant : ℝ := (5:ℝ)^4*(3*(mixedWordConstant^2*lowProfileConstant)+2)

theorem mixedMomentConstant_nonneg : 0 ≤ mixedMomentConstant := by
  dsimp only [mixedMomentConstant,lowProfileConstant]; positivity

/-- The actual full weighted four-copy sum, for each nonlinear arity. -/
theorem mixed_raw_fourth_at_word_scale_of_power {d m j N S : ℕ} {γ H α : ℝ} {f : DerivationTree →₀ ℝ}
    (hd : 512 ≤ d) (hm : 512 ≤ m) (hlo : d^2 ≤ 8*m) (hhi : m ≤ d^2)
    (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hv : orderedMass γ f≤1) (hM : FiniteForcing.costMoment γ f≤300000000)
    (hj : 2≤ j) (hN : 2*(j*S)+1≤ N) (hNm : 2*N ≤ m) (hNd : 2*N ≤ d)
    (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ)) (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ))
    (hH : 1≤ H) (hsH : (S:ℝ)≤ H) (hjH : (j:ℝ)≤ H) (hαlo : 1/69 ≤ α) (hαhi : α ≤ 1/3) (hHvol : H≤(d:ℝ)^α) :
    (∑k : Fin 4 → Fin 5,∑x : Raw f j d m,rawTerm k x) ≤ mixedMomentConstant*(d:ℝ)^(23*α-1) := by
  have hd1 : 1≤ d := by omega
  have hdR : 1≤(d:ℝ) := by exact_mod_cast hd1
  have hd0 := zero_lt_one.trans_le hdR
  let A := mixedWordConstant^2*lowProfileConstant
  have hA : 0≤ A := by dsimp only [A,lowProfileConstant];positivity
  have hC : 0≤ lowProfileConstant := by dsimp only [lowProfileConstant];positivity
  have hsector (k : Fin 4 → Fin 5) : (∑x : Raw f j d m,rawTerm k x) ≤
      (3*A+2)*(d:ℝ)^(23*α-1) := by
    have hcover x := mixed_record_total_incidence hj hf hs hN k (d:=d) (m:=m) x
    have hstr z (hz : 2≤ z) (hu : z≤4) :
        (mixedWordConstant^2*H^(3*z+17))*initialProfileStratum d m 256 z ≤ A*(d:ℝ)^(23*α-1) := by
      have hh := (le_div_iff₀ (pow_pos hd0 z)).mpr (low_stratum_scaled_le hz hu hd hm hlo hhi)
      have hpow : H^(3*z+17) ≤ (d:ℝ)^(α*(3*z+17:ℕ)) := by
        simpa only [Real.rpow_mul_natCast hd0.le] using pow_le_pow_left₀ (zero_le_one.trans hH) hHvol (3*z+17)
      calc _ ≤ (mixedWordConstant^2*H^(3*z+17))*(lowProfileConstant*d/(d:ℝ)^z) := mul_le_mul_of_nonneg_left hh (by positivity)
           _ ≤ (mixedWordConstant^2*(d:ℝ)^(α*(3*z+17:ℕ)))*(lowProfileConstant*d/(d:ℝ)^z) :=
             mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) (by positivity)
           _ = A*(d:ℝ)^(α*(3*z+17:ℕ)+1-z) := by
             rw [Real.rpow_sub hd0,Real.rpow_add hd0,Real.rpow_one,Real.rpow_natCast]; dsimp only [A]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hdR
             (by push_cast; nlinarith only [mul_nonneg (sub_nonneg.mpr (show (2:ℝ)≤ z by exact_mod_cast hz)) (show 0≤1-3*α by linarith only [hαhi])])) hA
    have hlow := low_sector_of_stratum_prices (N:=N) (A:=17) (by omega : 0< j) k
      (fun z => mixedWordConstant^2*H^(3*z+17)) (fun _ => by positivity) _ hstr (fun x hx => by
        obtain ⟨_,P,hP,hi⟩ := hcover x hx
        exact ⟨P,hP,hi⟩) (fun z _ hu P hp => mixed_record_sum_at_word_scale hd1 hγ hcal
          (by omega) hf hv hM hH hjH (fun t ht => (Nat.cast_le.mpr (hs t ht)).trans hsH) k hu P hp)
    have hhigh := high_raw_sector_of_records hd1 hγ hcal hf hs hv (by omega : 0< j) hN hlo hhi
      hNm hNd hvol hlarge k (fun x hx => by obtain ⟨_,P,hP,_⟩ := hcover x hx;exact ⟨P,hP⟩)
    have he : (∑x : Raw f j d m,rawTerm k x) =
        (∑x : Raw f j d m, if 2≤ rawDeficit x ∧ rawDeficit x<5 then rawTerm k x else 0) +
         ∑x : Raw f j d m, if 5≤ rawDeficit x then rawTerm k x else 0 := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hzero : rawTerm k x=0
      · simp [hzero]
      have h2 : 2≤ rawDeficit x := (hcover x hzero).1
      by_cases h : rawDeficit x<5 <;> simp [h,h2,le_of_not_gt,not_le_of_gt]
    rw [he]
    exact (add_le_add hlow (hhigh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hdR (by linarith only [hαlo] : -(2/3:ℝ) ≤ 23*α-1)) (by norm_num)))).trans_eq (by ring)
  exact (Finset.sum_le_sum (fun k _ => hsector k)).trans_eq (by norm_num [A,mixedMomentConstant,mul_assoc])

/-- The actual full weighted four-copy sum, for each nonlinear arity. -/
theorem mixed_raw_fourth_at_word_scale {d m j N S : ℕ} {γ H : ℝ} {f : DerivationTree →₀ ℝ}
    (hd : 512 ≤ d) (hm : 512 ≤ m) (hlo : d^2 ≤ 8*m) (hhi : m ≤ d^2)
    (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hv : orderedMass γ f≤1) (hM : FiniteForcing.costMoment γ f≤300000000)
    (hj : 2≤ j) (hN : 2*(j*S)+1≤ N) (hNm : 2*N ≤ m) (hNd : 2*N ≤ d)
    (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ)) (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ))
    (hH : 1≤ H) (hsH : (S:ℝ)≤ H) (hjH : (j:ℝ)≤ H) (hHvol : H≤(d:ℝ)^(1/44:ℝ)) :
    (∑k : Fin 4 → Fin 5,∑x : Raw f j d m,rawTerm k x) ≤ mixedMomentConstant*(d:ℝ)^(-(21/44:ℝ)) := by
  simpa only [show 23*(1/44:ℝ)-1 = -(21/44:ℝ) by norm_num] using
    mixed_raw_fourth_at_word_scale_of_power hd hm hlo hhi hγ hcal hf hs hv hM hj hN hNm hNd
      hvol hlarge hH hsH hjH (by norm_num) (by norm_num) hHvol

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients
  InitialRootedWick.SourcePins CompressedLiftGram InitialSourceDerivative InitialWrapHermite
  DerivativeFourier HorizontalSourceMoments RemainingScaffold.RadialCoefficientTransfer

/-- Uniform mixed raw budget at every nonlinear arity of either actual source. -/
theorem calibrated_mixed_raw_fourth_of_power {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {α : ℝ} (hα : exponent ε < α) (hαlo : 1/69 ≤ α) (hαhi : α ≤ 1/3) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ j, 2≤ j → j≤12*degree ε d+2 →
        (∑k : Fin 4 → Fin 5, ∑ x : Raw f j d (m d),rawTerm k x) ≤ mixedMomentConstant*(d:ℝ)^(23*α-1) := by
  let C := 16+(witnessCutoff+1)
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hα)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ProfileEscape.calibrated_profile_inputs hε hu fam,feedback_dimensions ha,
    calibrated_created_profile_dimensions hε hu hκ fam,(degree_tendsto hu).eventually_ge_atTop 1,
    hlim.eventually_ge_atTop (2*C),eventually_ge_atTop (512:ℕ)] with
    d ⟨hd,hlo,hdm,hf,hs,hv,hM⟩ hdim ⟨hNd,hvol,hlarge⟩ hk hroom hd512 f j hj hjD
  let k : ℝ := degree ε d
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  let N := 2*(D*S+L)+1
  have hd1 : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
  have hd0 := zero_lt_one.trans_le hd1
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hC : 15≤ C := by dsimp only [C];linarith only [witnessCutoff_pos]
  have hC0 : 0≤ C := by linarith
  have hH : 1≤ C*k := le_trans hk1 (le_mul_of_one_le_left (by positivity) (by linarith))
  have hk' : k ≤ 2*(d:ℝ)^(exponent ε) := (degree_bounds hu hd).2
  have hHvol : C*k ≤ (d:ℝ)^α := calc
    _ ≤ C*(2*(d:ℝ)^(exponent ε)) := mul_le_mul_of_nonneg_left hk' hC0
    _ = (2*C)*(d:ℝ)^(exponent ε) := by ring
    _ ≤ (d:ℝ)^(α-exponent ε)*(d:ℝ)^(exponent ε) := mul_le_mul_of_nonneg_right hroom (by positivity)
    _ = _ := by rw [←Real.rpow_add hd0,sub_add_cancel]
  have hD : (D:ℝ)+1 ≤ 15*k := (calibrated_coordinate_dimensions (N:=0) hε hu hk (Nat.zero_le _)).1
  have hjH : (j:ℝ) ≤ C*k := (Nat.cast_le.mpr hjD).trans ((by linarith only [hD] : (D:ℝ)≤15*k).trans
    (mul_le_mul_of_nonneg_right hC (by positivity)))
  have hsH : (S:ℝ) ≤ C*k := (witness_size_le hε hu d).trans
    (mul_le_mul_of_nonneg_right (by dsimp only [C];linarith) (by positivity))
  have hx := Nat.mul_le_mul_right S hjD
  exact mixed_raw_fourth_at_word_scale_of_power (H:=C*k) hd512 (hd512.trans hdm) hlo hdim.2.1
    (by unfold aspect;positivity) (by unfold aspect;exact le_of_eq (by ring)) hf hs hv hM hj
    (by dsimp only [N,D,L] at *;omega : 2*(j*S)+1≤ N) (hNd.trans hdm) hNd hvol hlarge hH hsH hjH hαlo hαhi hHvol

/-- Uniform mixed raw budget at every nonlinear arity of either actual source. -/
theorem calibrated_mixed_raw_fourth {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ j, 2≤ j → j≤12*degree ε d+2 →
        (∑k : Fin 4 → Fin 5, ∑ x : Raw f j d (m d),rawTerm k x) ≤ mixedMomentConstant*(d:ℝ)^(-(21/44:ℝ)) := by
  simpa only [show 23*(1/44:ℝ)-1 = -(21/44:ℝ) by norm_num] using
    calibrated_mixed_raw_fourth_of_power hε hu hκ (α:=1/44) (by linarith only [hκ])
      (by norm_num) (by norm_num) fam

private theorem calibrated_mixed_field_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (Z : {d m : ℕ} → FramedCombination → (Fin m → Fin d → ℝ) → Mat d)
    (hlinear : ∀ {d m : ℕ} (v : Fin m → Fin d → ℝ), ∃ F : FramedCombination →ₗ[ℝ] Mat d, ∀ X, Z X v=F X)
    (hpoly : ∀ {d m : ℕ} (X : FramedCombination) (i j : Fin d), IsPolyFn (fun v : Fin m → Fin d → ℝ => Z X v i j))
    (hsym : ∀ {d m : ℕ} (X : FramedCombination) (v : Fin m → Fin d → ℝ), (Z X v).IsSymm)
    (hchain : ∀ {d m j} {f : DerivationTree →₀ ℝ}, 2≤ j → (∀t∈f.support,Cactus.Proper t) →
      (∫v : Fin m → Fin d → ℝ, (Z (properHorizontalChain f j) v^4).trace ∂gaussianSample d m) ≤
        ∑k : Fin 4 → Fin 5, ∑x : Raw f j d m,rawTerm k x) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (Z (source ε c (witness hε hu).size d) v) ((d:ℝ)^(-(1/12:ℝ)))) := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<21/44-1/3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul ((4:ℝ)^4*mixedMomentConstant)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [calibrated_mixed_raw_fourth hε hu hκ fam,ProfileEscape.calibrated_profile_inputs hε hu fam]
    with d hraw ⟨hd,_,_,hproper,_,_,_⟩
  let K := degree ε d
  let D := 12*K+2
  let f := retainedWith ε c (witness hε hu).size d
  let H := source ε c (witness hε hu).size d
  let μ := gaussianSample d (m d)
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2≤ j.val)
  let b := fun j : Fin (D+1) => activationCoefficients K j.val
  let X := fun (j : Fin (D+1)) (v : Fin (m d) → Fin d → ℝ) => Z (properHorizontalChain f j.val) v
  let U := mixedMomentConstant*(d:ℝ)^(-(21/44:ℝ))
  let r := (d:ℝ)^(-(1/12:ℝ))
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hU : 0≤ U := mul_nonneg mixedMomentConstant_nonneg (by positivity)
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hlin (v) : Z H v=∑j∈s,b j • X j v := by
    obtain ⟨F,hF⟩ := hlinear (m:=m d) (d:=d) v
    dsimp only [X];simp_rw [hF]
    change F (∑j∈s,b j • properHorizontalChain f j.val)=_
    simp only [map_sum,map_smul]
  have hh : (∫v,‖Z H v‖^4 ∂μ) ≤ 4^4*U := by
    simp_rw [hlin]
    apply integral_weighted_matrix_fourth_le s b X hU (activation_nonlinear_abs_sum K)
      (fun _ _ => integrable_polynomial_matrix_norm_pow _ (hpoly _) _)
    intro j hj
    have hj0 := (Finset.mem_filter.mp hj).2
    apply (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (norm_nonneg _) 4)
      ((IsPolyFn.trace_pow (hpoly _) 4).integrable) (.of_forall fun v =>
        norm_even_le_symmetric_trace (hsym (properHorizontalChain f j.val) v) (by decide : 0<2))).trans
    exact (hchain hj0 hproper).trans (hraw j.val hj0 (by have := j.isLt;omega))
  have hi : Integrable (fun v => ‖Z H v‖^4) μ := integrable_polynomial_matrix_norm_pow _ (hpoly _) _
  apply ((hi.div_const (r^4)).measure_le_integral (.of_forall fun _ => by positivity)
    (s:={v | ¬QFBound (Z H v) r}) (fun v hn => (one_le_div (pow_pos hr 4)).mpr
      (pow_le_pow_left₀ hr.le (le_of_lt (lt_of_not_ge fun h => hn
        (qfBound_of_symmetric_operatorNorm (hsym _ _) h))) 4))).trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hh (pow_pos hr 4).le).trans_eq
  dsimp only [U,r,Function.comp_apply]
  rw [←Real.rpow_mul_natCast hd0.le,div_eq_mul_inv,←Real.rpow_neg hd0.le]
  simp only [mul_assoc,←Real.rpow_add hd0]
  norm_num

open private initial_linear from proof.polynomial.vertical.initial_hilbert

/-- Both the complete initial collision and the raw two-boundary derivative
meet an original-sample operator radius d^(-1/12) simultaneously. -/
theorem calibrated_initial_and_raw_leading_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      QFBound (horizontalPositiveInitialCollision H v) ((d:ℝ)^(-(1/12:ℝ))) ∧
        QFBound (rscLeadSequence H v 0) ((d:ℝ)^(-(1/12:ℝ)))) := by
  apply GaussianSampleGood.and
  · exact calibrated_mixed_field_good hε hu hκ fam _ initial_linear
      (fun H => horizontalPositiveInitialCollision_isPolyFn H) horizontalPositiveInitialCollision_isSymm
      (fun hj hf => integral_chain_trace_le_raw hf hj)
  · exact calibrated_mixed_field_good hε hu hκ fam (fun H v => rscLeadSequence H v 0)
      (fun v => ⟨_,fun H => rawLead_linear H v⟩) (fun H => rawLead_family_poly H)
      (fun _ v => PatternExpansion.familyWrap_isSymm v _ _ 0) (fun hj hf => rawLead_chain_trace hj hf)

end EllipsoidFitting.Roadmap.VerticalPolynomial
