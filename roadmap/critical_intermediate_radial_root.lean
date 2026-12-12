import roadmap.critical_intermediate_root_prefix
import proof.polynomial.vertical.shared
import proof.polynomial.vertical.scalar.endpoint

/-! The signed newest-root radial response fits the inverse-cube budget at degree
exponent 1/45. The cutoff of the normalized radial coefficients is d^(-15/16),
and the truncated matrix series is estimated before applying Markov. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  Quantitative.polynomialWitness VerticalTailVariance VerticalLongFiniteCoefficients VerticalLongNormalOccupied
  RemainingScaffold.RadialCoefficientTransfer RemainingScaffold.RadialMatrixMoment
  RemainingScaffold.FreshQuadraticGate RadialGaussianStein RadialRowDecoupling MPInsertion.GaussianIBP
  CompressedLiftGram MPInverse HorizontalSourceMoments

private theorem sharpened_sparse_radial_rate :
    ∃ C : ℝ,0< C ∧ ∀(d m : ℕ),0< d → ∀(γ p A δ : ℝ),
      1/4≤γ → γ≤3/4 → m ≤ d^2 → 0< p → p<1 → 1≤ A → A ≤ d → 0<δ →
      ∀ H : FramedCombination,
      let P := weightedSourceCombination (sparsePassiveWeight p d) H;
      (∀ n ≤ m,∀v : Fin n → Fin d → ℝ,(evaluateFramed v P).IsSymm) →
      (∀ n ≤ m,2+2*(∫v : Fin n → Fin d → ℝ,
        frobInner (evaluateFramed v P) (evaluateFramed v P) ∂gaussianSample d n) ≤ A^2*d) →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000:ℝ)) ∧
        δ < ‖∑r : Fin m,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r‖} ≤
        ENNReal.ofReal (C*A/((d:ℝ)^(3/16:ℝ)*δ)) + ENNReal.ofReal ((40:ℝ)^10/(d:ℝ)^3) := by
  obtain ⟨K,B,hK,hB,h⟩ := exists_sparseRadial_inverse_failure_bound
  let k := 160000*K+1
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 400*B*(514:ℝ)^128 := ⟨_, rfl⟩
  have hk : 0< k := by dsimp [k]; positivity
  have hc : 0< c := by rw [hc_def]; positivity
  refine ⟨k+c,add_pos hk hc,?_⟩
  intro d m hd γ p A δ hg hg' hm hp hp' hA hAupper hδ H P hs hE
  let u := (d:ℝ)^(1/16:ℝ)
  have hdR : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hu : 0< u := by dsimp [u]; positivity
  have hu1 : 1≤ u := Real.one_le_rpow hd1 (by norm_num)
  have hu16 : u^16=(d:ℝ) := by
    dsimp [u]
    rw [←Real.rpow_mul_natCast hdR.le]
    norm_num
  let F := A*u^8
  let R := k/u^11
  let J := 1/u^15
  have hF : 0≤ F := mul_nonneg (by linarith) (pow_nonneg hu.le _)
  have hR : 0≤ R := div_nonneg hk.le (pow_nonneg hu.le _)
  have hJ : 0< J := by dsimp [J]; positivity
  have hM : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  have hFsq : F^2=A^2*d := by dsimp [F]; rw [mul_pow,←pow_mul,show 8*2=16 by decide,hu16]
  have hν : (d:ℝ)*(4*(K/d)*(40000*d*J^2))^2 ≤ R^4 := by
    dsimp only [J,R]
    rw [←hu16]
    have hh : (160000*K)^2 ≤ k^4 := by
      have hk' : 1≤ k := by dsimp [k]; linarith
      exact (pow_le_pow_left₀ (by positivity) (by dsimp [k]; linarith : 160000*K≤ k) 2).trans
        (pow_le_pow_right₀ hk' (by decide))
    calc
      _ = (160000*K)^2/u^44 := by field_simp; ring
      _ ≤ k^4/u^44 := div_le_div_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hprob := h d m hd γ p J F R δ hg hg' hM hp hp' hJ hF hR hδ H hs
    (fun n hn => (hE n hn).trans_eq hFsq.symm) hν
  have hrate : (F*R+(200*B*d/J^127)*(m*(2*((514:ℝ)/d)^128*F^2)))/δ ≤
      (k+c)*A/((d:ℝ)^(3/16:ℝ)*δ) := by
    have hup : u^3=(d:ℝ)^(3/16:ℝ) := by dsimp only [u]; rw [←Real.rpow_mul_natCast hdR.le]; norm_num
    have hg0 : F*R = k*A/u^3 := by dsimp only [F,R]; field_simp
    have hbad : (200*B*d/J^127)*(m*(2*((514:ℝ)/d)^128*F^2)) ≤ c*A/u^3 := calc
      _ ≤ (200*B*d/J^127)*((d:ℝ)^2*(2*((514:ℝ)/d)^128*F^2)) := by gcongr
      _ = c*A^2/u^79 := by dsimp only [F,J]; rw [hc_def, ←hu16]; field_simp; ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (pow_pos hu _) (pow_pos hu _)]
        have hsmall : A*u^3 ≤ u^79 := calc
          _ ≤ u^16*u^3 := mul_le_mul_of_nonneg_right (hAupper.trans_eq hu16.symm) (by positivity)
          _ = u^19 := by ring
          _ ≤ _ := pow_le_pow_right₀ hu1 (by decide)
        nlinarith only [mul_le_mul_of_nonneg_left hsmall (mul_nonneg hc.le (zero_le_one.trans hA))]
    exact (div_le_div_of_nonneg_right (add_le_add hg0.le hbad) hδ.le).trans_eq (by rw [←hup];ring)
  let μ := gaussianSample d m
  let G := fun v : Fin m → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
    (2*Real.sqrt γ*(1001/1000:ℝ))
  let U := fun v : Fin m → Fin d → ℝ => ∑r, (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r
  let Z := fun v : Fin m → Fin d → ℝ => ∑r,concreteRadialZeta d (v r) • initialFreshInverseRootCoefficient H v r
  have hs' : {v | G v ∧ δ<‖U v‖} ⊆ {v | G v ∧ δ<‖Z v‖} ∪ {v | ∃i,sqRadius (v i)∉Set.Icc (1/2:ℝ) 2} := by
    intro v hv
    by_cases hbad : ∃i,sqRadius (v i)∉Set.Icc (1/2:ℝ) 2
    · exact Or.inr hbad
    · refine Or.inl ⟨hv.1,?_⟩
      have hz : Z v=U v := by
        apply Finset.sum_congr rfl
        intro i _
        rw [concreteRadialZeta_eq_centered d (not_exists_not.mp hbad i)]
      exact hz.symm ▸ hv.2
  exact ((measure_mono hs').trans (measure_union_le _ _)).trans
    (add_le_add (hprob.trans (ENNReal.ofReal_le_ofReal hrate)) (gaussianSample_annulus_failure_le_cubic hd hm))

private theorem sharpened_root_source_rate :
    ∃C : ℝ,0< C ∧ ∀(d m D S : ℕ),0< d → ∀(γ B δ : ℝ),1/4≤γ → γ≤3/4 →
      (m:ℝ)/(d:ℝ)^2 ≤ γ/2 → m ≤ d^2 → 0<δ → ∀f : DerivationTree →₀ ℝ,
      (∀t∈f.support,Cactus.Proper t) → (∀t∈f.support,t.cost≤ S) → orderedMass γ f≤1 →
      ∀b : ℕ → ℝ, (∀j,|b j|≤ B) → ∀t : Option ℕ,
      let H := sourceMap (properHorizontalPolynomial b D f) t
      let N := D*S+sourceDepthCost t
      let A := 2+16*((D:ℝ)+1)*B*((N:ℝ)+1)
      A ≤ d → gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000:ℝ)) ∧
        δ < ‖∑r : Fin m,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r‖} ≤
        ENNReal.ofReal (C*A/((d:ℝ)^(3/16:ℝ)*δ)) + ENNReal.ofReal ((40:ℝ)^10/(d:ℝ)^3) := by
  obtain ⟨C,hC,hh⟩ := sharpened_sparse_radial_rate
  refine ⟨C,hC,?_⟩
  intro d m D S hd γ B δ hg hg' hcal hm hδ f hf hs hmass b hb t H N A hAupper
  have hγ : 0≤γ := by linarith
  have hγ' : γ≤1 := by linarith
  have hB : 0≤ B := (abs_nonneg _).trans (hb 0)
  let u := 8*((D:ℝ)+1)*B*((N:ℝ)+1)
  have hu : 0≤ u := by dsimp only [u]; positivity
  have hA : A=2+2*u := by dsimp only [A,u]; ring
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  obtain ⟨hp,hp'⟩ := sparseRootRate_bounds N
  refine hh d m hd γ (sparseRootRate N) A δ hg hg' hm hp hp' (by rw [hA]; linarith) hAupper hδ H
    (fun n _ v => sparsePassive_symm _ (properHorizontalPolynomial_mem_horizontalSpace _ _ _ hf) _ _ v) ?_
  intro n hn
  have hcn := (div_le_div_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ m) (sq_nonneg (d:ℝ))).trans hcal
  have h := sparsePassive_source_energy (D:=D) hd hγ hγ' hcn f hf hs hmass b hb t
  calc
    _ ≤ 2+2*(2*((D:ℝ)+1)^2*B^2*d*(8*((N:ℝ)+1))^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num)) _
    _ = 2+4*u^2*d := by dsimp only [u]; ring
    _ ≤ A^2*d := by rw [hA]; nlinarith only [mul_nonneg hu (Nat.cast_nonneg (α:=ℝ) d),hd1]



/-- The signed radial leading matrices summed over all newest-root depths. -/
theorem intermediate_radial_root_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      (∑ j : Fin (⌈1280*Real.log (d:ℝ)⌉₊+1), ‖∑ r : Fin (m d), (sqRadius (v r)-1) •
        initialFreshInverseRootCoefficient (sourceMap (source ε c (witness hε hu).size d)
          (newestRootDepth j.val)) v r‖) ≤ (d:ℝ)^(-(3/40:ℝ))) := by
  obtain ⟨C,hC,h⟩ := sharpened_root_source_rate
  let Q := 15*(witnessCutoff+1)+3
  let P := 2+16*15*5*Q
  let B := C+40^10
  let T := fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊
  have hQ : 0 < Q := by dsimp [Q]; linarith only [witnessCutoff_pos]
  have hP : 0 < P := by dsimp [P]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/48)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (1+B)
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/120)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (8*P)
  simp only [mul_zero] at hlim
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
  filter_upwards [eventually_offdiagGram_window_failure_le,eventually_cap_near_optimal (κ:=1280) hu (by norm_num),
    ha.aspect_range,calibrated_native_inputs hε hu fam,(degree_tendsto hu).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ),horizon_fourth_rpow (by norm_num : (0:ℝ)<1/120),hlarge]
    with d hgate hcap hg ⟨_,hc,hv,_⟩ hk hd hlog hlarge
  let k : ℝ := degree ε d
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let γ := aspect d (m d)
  let f := retained (c d) (degree ε d) D S
  let X := fun (v : Fin (m d) → Fin d → ℝ) (j : Fin (T d+1)) =>
    ∑r,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient
      (sourceMap (source ε c (witness hε hu).size d) (newestRootDepth j.val)) v r
  let μ := gaussianSample d (m d)
  let G := fun v : Fin (m d) → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1 : Mat (m d)))
    (2*Real.sqrt γ*(1001/1000:ℝ))
  let a := (d:ℝ)^(-(1/12:ℝ))
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ)< d := zero_lt_one.trans_le hd1
  have hk1 : 1≤ k := by dsimp only [k]; exact_mod_cast hk
  have hk0 : 0< k := zero_lt_one.trans_le hk1
  have ha0 : 0< a := by dsimp only [a]; positivity
  have hT : (T d:ℝ)≤ k := by dsimp only [k]; exact_mod_cast hcap.2.2
  have hTl : (T d:ℝ)+1 ≤ (d:ℝ)^(1/120:ℝ) := by
    apply le_trans _ hlog
    change (T d:ℝ)+1 ≤ ((T d:ℝ)+2)^4
    have h1 : 1 ≤ (T d:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) (T d)]
    exact (by linarith : (T d:ℝ)+1 ≤ (T d:ℝ)+2).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1≤4))
  have hD : (D:ℝ)+1≤15*k := (calibrated_coordinate_dimensions hε hu hk hcap.2.2).1
  have hS' : (S:ℝ)≤(witnessCutoff+1)*k := witness_size_le hε hu d
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by unfold γ aspect; ring
  have hm : m d ≤ d^2 := by
    have hh : (m d:ℝ)/(d:ℝ)^2 ≤ 1 := by linarith only [hcal,hg.2]
    exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp hh
  have hm' : leadingVariance γ f ≤ 1 := hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hm'
  have hkbound : k ≤ 2*(d:ℝ)^(1/45:ℝ) := (degree_bounds hu hd).2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hκ) (by norm_num))
  have hPbound : P*k^3 ≤ (d:ℝ)^(3/40:ℝ) := calc
    _ ≤ P*(2*(d:ℝ)^(1/45:ℝ))^3 := by gcongr
    _ = (8*P)*(d:ℝ)^(1/15:ℝ) := by rw [mul_pow,←Real.rpow_mul_natCast hd0.le]; norm_num; ring
    _ ≤ (d:ℝ)^(1/120:ℝ)*(d:ℝ)^(1/15:ℝ) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [←Real.rpow_add hd0];norm_num
  have hEach (j : Fin (T d+1)) :
      μ {v | G v ∧ a<‖X v j‖} ≤ ENNReal.ofReal (B*(d:ℝ)^(-(7/240:ℝ))) := by
    let N := D*S+sourceDepthCost (newestRootDepth j.val)
    let A := 2+16*((D:ℝ)+1)*5*((N:ℝ)+1)
    have ht' : (sourceDepthCost (newestRootDepth j.val):ℝ)≤(T d:ℝ)+1 := by
      rw [newestRootDepth_cost]
      exact_mod_cast (show _ ≤ T d+1 by omega)
    have hN : (N:ℝ)+1≤ Q*k^2 := by
      dsimp only [N,Q]; push_cast
      nlinarith only [mul_le_mul (show (D:ℝ)≤15*k by linarith) hS' (Nat.cast_nonneg _) (by positivity),
        ht',hT,hk1,one_le_pow₀ hk1 (n:=2),mul_nonneg (sub_nonneg.mpr hk1) hk0.le]
    have hA : A≤ (d:ℝ)^(3/40:ℝ) := by
      apply le_trans _ hPbound
      dsimp only [A,P]
      have hh := mul_le_mul hD hN (by positivity : 0≤(N:ℝ)+1) (by positivity : 0≤15*k)
      nlinarith only [hh,one_le_pow₀ hk1 (n:=3)]
    have hAu : A ≤ d := hA.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (3/40:ℝ)≤1))
    apply (h d (m d) D S hd γ 5 a hg.1 hg.2 (by linarith only [hcal]) hm ha0 f
      (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hm' _ (activationCoefficients_abs_le _)
      (newestRootDepth j.val) hAu).trans
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change C*A/((d:ℝ)^(3/16:ℝ)*a)+(40:ℝ)^10/(d:ℝ)^3 ≤ _
    have h1 : C*A/((d:ℝ)^(3/16:ℝ)*a) ≤ C*(d:ℝ)^(-(7/240:ℝ)) := calc
      _ ≤ C*(d:ℝ)^(3/40:ℝ)/((d:ℝ)^(3/16:ℝ)*a) := by gcongr
      _ = _ := by dsimp only [a]; rw [←Real.rpow_add hd0,mul_div_assoc,←Real.rpow_sub hd0];norm_num
    have h2 : (40:ℝ)^10/(d:ℝ)^3 ≤ 40^10*(d:ℝ)^(-(7/240:ℝ)) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simpa only [Real.rpow_neg hd0.le (3:ℝ),Real.rpow_ofNat] using
        Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : -(3:ℝ) ≤ -(7/240:ℝ))
    exact (add_le_add h1 h2).trans_eq (by dsimp only [B];ring)
  have hh := measure_iUnion_le (μ:=μ) (fun j : Fin (T d+1) => {v | G v ∧ a<‖X v j‖})
  rw [tsum_fintype] at hh
  have hU := hh.trans (Finset.sum_le_sum (fun j _ => hEach j))
  have hG := hgate (m d) γ hcal hg.1 hg.2
  have hsub : {v | (d:ℝ)^(-(3/40:ℝ)) < ∑j,‖X v j‖} ⊆ {v | ¬G v} ∪
      ⋃j,{v | G v ∧ a<‖X v j‖} := by
    intro v hv
    by_cases hg : G v
    · apply Or.inr
      by_contra hn
      have he (j) : ‖X v j‖≤ a := by
        by_contra! hgt
        exact hn (Set.mem_iUnion.mpr ⟨j,hg,hgt⟩)
      apply (not_lt_of_ge (b:=(d:ℝ)^(-(3/40:ℝ))) ?_) hv
      calc
        _ ≤ ∑_ : Fin (T d+1),a := Finset.sum_le_sum (fun j _ => he j)
        _ = ((T d:ℝ)+1)*a := by simp
        _ ≤ (d:ℝ)^(1/120:ℝ)*a := mul_le_mul_of_nonneg_right hTl ha0.le
        _ = _ := by dsimp only [a]; rw [←Real.rpow_add hd0];norm_num
    · exact Or.inl hg
  change μ {v | ¬(∑j,‖X v j‖) ≤ (d:ℝ)^(-(3/40:ℝ))} ≤ _
  simp only [not_le]
  apply (((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add hG hU)).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have he1 : 1/(4*(d:ℝ)^2) ≤ (d:ℝ)^(-(1/48:ℝ)) := calc
    _ ≤ 1/(d:ℝ)^2 := by gcongr; nlinarith [sq_nonneg (d:ℝ)]
    _ ≤ _ := by
      simpa only [one_div,Real.rpow_neg hd0.le (2:ℝ),Real.rpow_ofNat] using
        Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : -(2:ℝ) ≤ -(1/48:ℝ))
  have he2 : ((T d:ℝ)+1)*(B*(d:ℝ)^(-(7/240:ℝ))) ≤ B*(d:ℝ)^(-(1/48:ℝ)) := calc
    _ ≤ (d:ℝ)^(1/120:ℝ)*(B*(d:ℝ)^(-(7/240:ℝ))) := by gcongr
    _ = _ := by rw [mul_left_comm,←Real.rpow_add hd0]; norm_num
  exact (add_le_add he1 he2).trans_eq (by dsimp only [Function.comp_apply];ring)

/-- The full, signed newest-root response on the original sample. -/
theorem intermediate_signed_root_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (rootSingleCombinedRawResponse (source ε c (witness hε hu).size d) v (aspect d (m d))
        ⌈1280*Real.log (d:ℝ)⌉₊) ((d:ℝ)^(-(3/40:ℝ)) + 1/(degree ε d:ℝ)^4)) := by
  apply ((intermediate_radial_root_good hε hu hκ fam).and
    (intermediate_root_prefix_good hε hu hκ fam)).mono
  filter_upwards [eventually_cap_near_optimal (κ:=1280) hu (by norm_num),eventually_ge_atTop (1:ℕ)]
    with d hcap hd
  rintro v ⟨hrad,hpre⟩
  let H := source ε c (witness hε hu).size d
  let T := ⌈1280*Real.log (d:ℝ)⌉₊
  let L := T-1
  let A := fun n : ℕ => ‖∑r : Fin (m d),(sqRadius (v r)-1) •
    initialFreshInverseRootCoefficient (sourceMap H (newestRootDepth n)) v r‖
  have hN : L+1=T := by dsimp only [L,T]; have := hcap.2.1; omega
  have hsub : (∑j : Fin (L+1), A j.val) ≤ ∑j : Fin (T+1), A j.val := by
    rw [Fin.sum_univ_eq_sum_range A,Fin.sum_univ_eq_sum_range A,hN,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hb := root_response_norm_le (by omega : d≠0) H v (aspect d (m d)) L
  have hnorm : ‖rootSingleCombinedRawResponse H v (aspect d (m d)) T‖ ≤
      (d:ℝ)^(-(3/40:ℝ)) + 1/(degree ε d:ℝ)^4 := by
    rw [←hN];exact hb.trans (add_le_add (hsub.trans hrad) hpre)
  apply qfBound_of_symmetric_operatorNorm _ hnorm
  have he := root_response_eq_prefix H v (aspect d (m d)) L
  rw [hN] at he
  rw [he]
  show (∑r∈Finset.range _,_)ᵀ=_
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.transpose_smul,(offdiagLift_isSymm _ _).eq]

end EllipsoidFitting.Roadmap.VerticalPolynomial
