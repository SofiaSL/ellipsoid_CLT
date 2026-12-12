import roadmap.critical_intermediate_scalar_constant
import proof.polynomial.vertical.recurrent.raw

/-! # Newest-root forcing at the intermediate degree

The aggregate coordinate energy of all newest-root forcings through the
logarithmic MP cap is at most the cube root of the dimension times the
eighth power of the degree with high probability. At degree exponent
at most one forty-fifth this yields the required uniform Frobenius gate.
-/

open Filter Topology Matrix MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  RemainingScaffold.FreshQuadraticGate RemainingScaffold.InitialUsedColumn RemainingScaffold.InitialInsertion
  MPInsertion.GaussianIBP CompressedLiftGram VerticalTailVariance RadialGaussianStein
  Quantitative.polynomialWitness
open private cube_dimension one_term_le_prefix from proof.polynomial.vertical.recurrent.raw
open private near_trial_gates from roadmap.critical_window_construction

private noncomputable def intermediateRootEnergy {m : ℕ} (ε : ℝ) (S : ℕ → ℕ)
    (c : ℕ → ℕ → ℝ) (d : ℕ) (v : Fin m → Fin d → ℝ) :=
  ∑ j : Fin (⌈1280*Real.log (d:ℝ)⌉₊+1),
    let P := sourceMap (source ε c S d) (newestRootDepth j.val)
    8*((((d:ℝ)^(1/3:ℝ))⁻¹)^2*rootCoefficientEnergy P v+∑ r,(initialUsedColumnCoordinates P v r)^2)

private theorem root_coordinate_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      intermediateRootEnergy ε (witness hε hu).size c d v ≤ (d:ℝ)^(1/3:ℝ)*(degree ε d:ℝ)^8) := by
  let C := 45*(witnessCutoff+1)+10
  let U := C^2*(2:ℝ)^131*C^10*15^2*5^2
  let A := 16*(16*15^2*5^2+1:ℝ)
  have hC : 0< C := by dsimp only [C]; linarith only [witnessCutoff_pos]
  let E := fun (d : ℕ) (v : Fin (m d) → Fin d → ℝ) => intermediateRootEnergy ε (witness hε hu).size c d v
  change GaussianSampleGood (fun d v => E d v≤_)
  have hl := (pow_div_dimension hu 26 (t:=1) (by push_cast; linarith only [hκ])).trans_tendsto
    (quadraticDegree.slack_tendsto (degree_tendsto hu))
  simp only [Real.rpow_one] at hl
  have huu := (hl.const_mul U).eventually_le_const (by simp : U*0<1)
  have hkcast : Tendsto (fun d : ℕ => (degree ε d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (degree_tendsto hu)
  have hbase := (tendsto_inv_atTop_zero.comp hkcast).const_mul A
  simp only [Function.comp_def,mul_zero] at hbase
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hbase)
  filter_upwards [huu,eventually_cap_near_optimal (κ:=1280) hu (by norm_num),ha.aspect_range,ProfileEscape.calibrated_profile_inputs hε hu fam,
    (degree_tendsto hu).eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hur hcap hg ⟨_,_,_,hproper,hcost,hvar,_⟩ hk hd
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let V := 3*(D*S)+1
  let N := ⌈1280*Real.log (d:ℝ)⌉₊
  let k : ℝ := degree ε d
  let u := (d:ℝ)^(1/3:ℝ)
  let γ := aspect d (m d)
  let f := retained (c d) (degree ε d) D S
  let G (j : Fin (N+1)) := sourceMap (source ε c (witness hε hu).size d) (newestRootDepth j.val)
  let z (j : Fin (N+1)) (v : Fin (m d) → Fin d → ℝ) := ∑r,(initialUsedColumnCoordinates (G j) v r)^2
  let μ := gaussianSample d (m d)
  have hd' : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hu1 : 1≤ u := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have hu0 : 0< u := zero_lt_one.trans_le hu1
  have hu3 : u^3=d := cube_dimension hd
  have hγ : 0≤γ := by dsimp [γ,aspect];positivity
  have hγ' : γ≤1 := by linarith only [hg.2]
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect];ring
  have hm' : m d≤ d^2 := by exact_mod_cast (div_le_one (sq_pos_of_pos hd')).mp (show (m d:ℝ)/(d:ℝ)^2≤1 by linarith only [hcal,hγ'])
  have hG := HorizontalSpaceSupport.horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace (activationCoefficients (degree ε d)) D f
    hproper)
  have hi (j : Fin (N+1)) := newest_root_coefficient_energy_all hd hm' hγ hγ' hcal.le f hproper
    hvar (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _) j.val (D:=D)
  have hz (j : Fin (N+1)) : Integrable (z j) μ := used_source_integrable _ hG _
  have ⟨hD,hN,_,hW⟩ := calibrated_coordinate_dimensions hε hu hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (N:ℝ)+1≤2*k at hN
  change (V+N+2:ℝ)≤ C*k^2 at hW
  have hZ (j : Fin (N+1)) : (∫v,z j v ∂μ)≤1 := by
    have hj := used_source_energy (D:=D) hd hγ hγ' hcal.le hm' f hproper
      hcost hvar (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _) (newestRootDepth j.val)
    apply hj.trans
    simp only [newestRootDepth_cost,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one]
    have hW' (a : ℝ) (hh : a≤2) : 3*((D:ℝ)*(S:ℝ))+1+j.val+a≤ C*k^2 := by
      dsimp only [V] at hW
      push_cast at hW
      linarith only [hh,hW,(by exact_mod_cast (show j.val≤ N by omega) : (j.val:ℝ)≤ N)]
    apply le_trans _ hur
    change _≤ U*(k^26/d)
    calc
      _ ≤ (C*k^2)^2*(2:ℝ)^131*(C*k^2)^10*(15*k)^2*5^2/d := by gcongr <;> apply hW' <;> norm_num
      _ = _ := by dsimp only [U];ring
  let Z (j : Fin (N+1)) (v : Fin (m d) → Fin d → ℝ) := 8*((u⁻¹)^2*rootCoefficientEnergy (G j) v+z j v)
  have hZi (j : Fin (N+1)) : Integrable (Z j) μ := (((hi j).1.const_mul _).add (hz j)).const_mul _
  have hstep (j : Fin (N+1)) : (∫v,Z j v ∂μ)≤ 8*(16*15^2*5^2+1:ℝ)*u*k^2 := by
    change (∫v,8*((u⁻¹)^2*rootCoefficientEnergy (G j) v+z j v) ∂μ)≤_
    have hqi : Integrable (rootCoefficientEnergy (d:=d) (m:=m d) (G j)) μ := (hi j).1
    rw [integral_const_mul,integral_add (hqi.const_mul ((u⁻¹)^2)) (hz j),integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hi j).2 (sq_nonneg _)) (hZ j)) (by norm_num : (0:ℝ)≤8)).trans
    change 8*((u⁻¹)^2*(16*(D+1:ℝ)^2*5^2*d)+1)≤_
    rw [←hu3]
    have he : (u⁻¹)^2*(16*(D+1:ℝ)^2*5^2*u^3)=u*16*(D+1:ℝ)^2*5^2 := by field_simp
    rw [he]
    nlinarith only [one_le_mul_of_one_le_of_one_le hu1 (one_le_pow₀ hk1 (n:=2)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD 2) hu0.le]
  have hI : Integrable (E d) μ := integrable_finsetSum _ (fun j _ => hZi j)
  have hE : (∫v,E d v ∂μ)≤ A*u*k^3 := by
    change (∫v,∑j : Fin (N+1),Z j v ∂μ)≤_
    rw [integral_finsetSum _ (fun j _ => hZi j)]
    apply (Finset.sum_le_sum (fun j _ => hstep j)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq
    dsimp only [A];ring
  apply ((hI.div_const (u*k^8)).measure_le_integral (.of_forall (fun v => div_nonneg
    (Finset.sum_nonneg fun j _ => by dsimp only [rootCoefficientEnergy];positivity) (by positivity)))
    (fun v hv => (one_le_div (by positivity)).mpr (le_of_not_ge (show ¬E d v≤ u*k^8 from hv)))).trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hE (by positivity)).trans
  change A*u*k^3/(u*k^8)≤ A*k⁻¹
  have hA : 0≤ A := by dsimp [A];norm_num
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity : 0< u*k^8) (by positivity : 0< k)]
  have hp := pow_le_pow_right₀ hk1 (by decide : 4≤8)
  nlinarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hA hu0.le)]

/-- The newest-root forcing at every depth has squared Frobenius norm at
most the five-sixths power of the dimension on one common event. -/
theorem intermediate_root_forcing_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀ n ≤ ⌈1280*Real.log (d:ℝ)⌉₊,
      let R := rootSingleCombinedForcing (source ε c (witness hε hu).size d) v n
      frobInner R R ≤ (d:ℝ)^(5/6:ℝ)) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hdeg := (pow_div_dimension hu 8 (t:=1/2) (by push_cast; linarith only [hκ])).trans_tendsto
    (quadraticDegree.slack_tendsto (degree_tendsto hu))
  have hwindow : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => feedbackWindow (aspect d (m d)) v) :=
    (near_trial_gates ha).mono (.of_forall fun _ _ h => h.1)
  apply ((hwindow.and (tight_radius_good ha)).and (root_coordinate_good hε hu hκ fam ha)).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ),hdeg.eventually_le_const (by norm_num : (0:ℝ)<1)] with d hg hd hdeg
  intro v h j hj
  let t := ((d:ℝ)^(1/3:ℝ))⁻¹
  let G (i : ℕ) := sourceMap (source ε c (witness hε hu).size d) (newestRootDepth i)
  let g (i : ℕ) := 8*(t^2*rootCoefficientEnergy (G i) v+
    ∑r,(initialUsedColumnCoordinates (G i) v r)^2)
  have hr : ∀i,|sqRadius (v i)-1|≤ t := h.1.2
  have hw : feedbackWindow (aspect d (m d)) v := h.1.1
  have hb : frobInner (rootSingleCombinedForcing (source ε c (witness hε hu).size d) v j)
      (rootSingleCombinedForcing (source ε c (witness hε hu).size d) v j)≤ g j :=
    newest_root_frob_on_window (Nat.ne_of_gt hd) (source ε c (witness hε hu).size d) v j hg.1 hg.2 hw hr
  have hgn (i : ℕ) : 0≤ g i :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hs : g j≤ intermediateRootEnergy ε (witness hε hu).size c d v := one_term_le_prefix hgn hj
  have he : intermediateRootEnergy ε (witness hε hu).size c d v≤(d:ℝ)^(1/3:ℝ)*(degree ε d:ℝ)^8 := h.2
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hK : (degree ε d:ℝ)^8 ≤ (d:ℝ)^(1/2:ℝ) := (div_le_one (Real.rpow_pos_of_pos hd0 _)).mp hdeg
  apply (hb.trans (hs.trans he)).trans
  apply (mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hd0.le _)).trans_eq
  rw [←Real.rpow_add hd0]
  norm_num

end EllipsoidFitting.Roadmap.VerticalPolynomial
