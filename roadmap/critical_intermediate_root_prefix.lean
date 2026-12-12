import roadmap.critical_intermediate_scalar_constant
import proof.polynomial.vertical.shared

/-! The nonradial prefix of the newest-root forcing has radius K⁻⁴ on
both calibrated samples through degree exponent 1/45. The vanishing
failure bound is O(K^42/d). -/

open Matrix Filter Topology MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion VerticalTailVariance OriginalEstimatesProof
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied RadialGaussianStein MPInverse
  RemainingScaffold.FreshQuadraticGate RemainingScaffold.RadialCoefficientTransfer
  RemainingScaffold.RadialMatrixMoment MPInsertion.GaussianIBP CompressedLiftGram
  Quantitative.polynomialWitness

/-- Prefix errors in the newest-root response, before adding the radial inverse term. -/
theorem intermediate_root_prefix_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      rootPrefixErrors (source ε c (witness hε hu).size d) v (aspect d (m d))
        (⌈1280*Real.log (d:ℝ)⌉₊-1) ≤ 1/(degree ε d:ℝ)^4) := by
  let C := 45*(witnessCutoff+1)+4
  let P := (2:ℝ)^136*100000^2*15^2*5^2*(1+C^12)
  have hC : 0 < C := by dsimp [C];linarith only [witnessCutoff_pos]
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hlim : Tendsto (fun d : ℕ => (degree ε d:ℝ)^42/(d:ℝ)) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/15)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul ((2:ℝ)^42)
    apply squeeze_zero' (.of_forall fun _ => by positivity) _ (by simpa only [mul_zero] using ht)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
    have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have hd0 := zero_lt_one.trans_le hd1
    calc (degree ε d:ℝ)^42/(d:ℝ) ≤ (2*(d:ℝ)^(1/45:ℝ))^42/(d:ℝ) := by
           apply div_le_div_of_nonneg_right _ hd0.le
           apply pow_le_pow_left₀ (Nat.cast_nonneg _)
           exact (degree_bounds hu hd).2.trans (mul_le_mul_of_nonneg_left
             (Real.rpow_le_rpow_of_exponent_le hd1 hκ) (by norm_num))
         _ = 2^42*(d:ℝ)^(-(1/15:ℝ)) := by
           rw [mul_pow,←Real.rpow_mul_natCast hd0.le,mul_div_assoc,
             show (d:ℝ)^((1/45:ℝ)*(42:ℕ))/(d:ℝ) = (d:ℝ)^(-(1/15:ℝ)) by
               nth_rw 2 [←Real.rpow_one (d:ℝ)];rw [←Real.rpow_sub hd0];norm_num]
  have hrate := hlim.const_mul (1+40^10+P)
  simp only [mul_zero] at hrate
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate)
  filter_upwards [eventually_offdiagGram_window_failure_le,eventually_cap_near_optimal (κ:=1280) hu (by norm_num),
    MPInsertion.eventually_mpInsertion_cubic_tail_sub_two_le 1280 (by norm_num),ha.aspect_range,calibrated_native_inputs hε hu fam,
    (degree_tendsto hu).eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with d hgate hcap htail hg ⟨_,hc,hv,_⟩ hk hd
  let k : ℝ := degree ε d
  let N := ⌈1280*Real.log (d:ℝ)⌉₊
  let L := N-1
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let V := 3*(D*S)+1+L
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  let f := retained (c d) (degree ε d) D S
  let μ := gaussianSample d (m d)
  let G := fun v : Fin (m d) → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1:Mat (m d)))
    (2*Real.sqrt γ*(1001/1000:ℝ))
  let Ann := fun v : Fin (m d) → Fin d → ℝ => ∀i,sqRadius (v i)∈Set.Icc (1/2:ℝ) 2
  let Fail := fun v : Fin (m d) → Fin d → ℝ => 1/(degree ε d:ℝ)^4 < rootPrefixErrors H v γ L
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ)< d := zero_lt_one.trans_le hd1
  have hk1 : 1≤ k := by dsimp only [k]; exact_mod_cast hk
  have hk0 : 0< k := zero_lt_one.trans_le hk1
  have hD : (D:ℝ)+1≤15*k := by dsimp [D,k]; push_cast; linarith
  have hN : 2≤ N := hcap.2.1
  have hNL : L+1=N := by dsimp only [L,N] at *; omega
  have hL : (L:ℝ)+1≤ k := by dsimp only [k]; exact_mod_cast (show L+1 ≤ degree ε d by rw [hNL]; exact hcap.2.2)
  have hS' : (S:ℝ) ≤ (witnessCutoff+1)*k := witness_size_le hε hu d
  have hV : (V:ℝ)+2 ≤ C*k^2 := by
    dsimp only [V,C]; push_cast
    nlinarith only [mul_le_mul (by linarith : (D:ℝ)≤15*k) hS' (Nat.cast_nonneg _) (by positivity),
      hk1,hL,one_le_pow₀ hk1 (n:=2),mul_nonneg (sub_nonneg.mpr hk1) hk0.le]
  have hcal : 2*((m d:ℝ)/(d:ℝ)^2)=γ := by unfold γ aspect; ring
  have hm : m d ≤ d^2 := by
    have hh : (m d:ℝ)/(d:ℝ)^2 ≤ 1 := by linarith only [hcal,hg.2]
    exact_mod_cast (div_le_one (sq_pos_of_pos hd0)).mp hh
  have hmp : 0 < m d := by
    by_contra! hh
    have hz : m d=0 := by omega
    simp [hz] at hcal
    linarith only [hg.1,hcal]
  have hm' : leadingVariance γ f ≤ 1 := hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hm'
  have hgeom : (15/16:ℝ)^L ≤ 1/(d:ℝ)^10 := by
    have ht := htail 0
    simp only [mpLongInverseCap,zero_max] at ht
    change 50000*((N-2+2:ℕ):ℝ)^3*(15/16:ℝ)^(N-2) ≤ (d:ℝ)^(-10:ℝ) at ht
    rw [show (-10:ℝ)=-(10:ℝ) by norm_num,Real.rpow_neg hd0.le,Real.rpow_ofNat,←one_div] at ht
    apply le_trans _ ht
    calc
      _ ≤ (15/16:ℝ)^(N-2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := by
        apply le_mul_of_one_le_left (by positivity)
        have hi : 1≤((N-2+2:ℕ):ℝ) := by exact_mod_cast (show 1≤ N-2+2 by omega)
        nlinarith only [one_le_pow₀ hi (n:=3)]
  have hdim : (d:ℝ)^3*(15/16:ℝ)^(2*L) ≤ 1/(d:ℝ) := by
    have hgeo' : (15/16:ℝ)^(2*L)≤1/(d:ℝ)^10 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : L≤2*L)).trans hgeom
    apply (mul_le_mul_of_nonneg_left hgeo' (by positivity)).trans
    field_simp
    exact one_le_pow₀ hd1
  have hR : 0< 1/(degree ε d:ℝ)^4 := by change 0<1/k^4; positivity
  have hF : μ {v | G v ∧ Ann v ∧ Fail v} ≤ ENNReal.ofReal (P*(k^42/d)) := by
    apply (root_prefix_errors_failure_pos (D:=D) hd hmp hg.1 hg.2 (by linarith only [hcal]) hm f
      (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hm' _ (activationCoefficients_abs_le _) L hR).trans
    apply ENNReal.ofReal_le_ofReal
    have hbr : (d:ℝ)^3*(15/16:ℝ)^(2*L)+(V+2:ℝ)^12/d ≤ ((1+C^12)*k^24)/d := by
      apply (add_le_add hdim (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hV 12) hd0.le)).trans
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ hd0.le
      nlinarith only [one_le_pow₀ hk1 (n:=24)]
    change (2:ℝ)^136*100000^2*(L+1:ℝ)^8*(D+1:ℝ)^2*5^2*((d:ℝ)^3*(15/16:ℝ)^(2*L)+(V+2:ℝ)^12/d)/(1/k^4)^2 ≤ _
    calc
      _ ≤ (2:ℝ)^136*100000^2*k^8*(15*k)^2*5^2*(((1+C^12)*k^24)/d)/(1/k^4)^2 := by
        have hc0 : (0:ℝ) ≤ (2:ℝ)^136*100000^2 := by positivity
        generalize (2:ℝ)^136*100000^2 = c0 at hc0 ⊢
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul _ hbr (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hD 2) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL 8) hc0
      _ = _ := by dsimp only [P]; field_simp
  have hG := hgate (m d) γ hcal hg.1 hg.2
  have hA : μ {v | ¬Ann v} ≤ ENNReal.ofReal ((40:ℝ)^10/(d:ℝ)^3) := by
    simpa only [Ann,not_forall] using gaussianSample_annulus_failure_le_cubic hd hm
  have hsub : {v | Fail v} ⊆ {v | ¬G v} ∪ {v | ¬Ann v} ∪ {v | G v ∧ Ann v ∧ Fail v} := by
    intro v hv
    by_cases hg : G v
    · by_cases ha : Ann v
      · exact Or.inr ⟨hg,ha,hv⟩
      · exact Or.inl (Or.inr ha)
    · exact Or.inl (Or.inl hg)
  change μ {v | ¬rootPrefixErrors H v γ L ≤ 1/(degree ε d:ℝ)^4} ≤ _
  simp only [not_le]
  apply ((((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add (measure_union_le _ _) le_rfl)).trans (add_le_add (add_le_add hG hA) hF)).trans
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : 1/(4*(d:ℝ)^2) ≤ k^42/d := div_le_div₀ (by positivity) (one_le_pow₀ hk1) hd0
    (by nlinarith only [mul_le_mul_of_nonneg_left hd1 hd0.le, hd0])
  have he' : (40:ℝ)^10/(d:ℝ)^3 ≤ 40^10*(k^42/d) := calc
    _ ≤ (40:ℝ)^10/d := div_le_div_of_nonneg_left (by positivity) hd0
      (by simpa only [pow_one] using pow_le_pow_right₀ hd1 (by decide : 1≤3))
    _ ≤ _ := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk1)) hd0.le
  exact (add_le_add (add_le_add he he') le_rfl).trans_eq (by ring)

end EllipsoidFitting.Roadmap.VerticalPolynomial
