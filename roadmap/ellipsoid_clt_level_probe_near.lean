import roadmap.ellipsoid_clt_level_probe_direction
import roadmap.ellipsoid_clt_offset_forced
import roadmap.ellipsoid_clt_support_probe

/-!
# From a nearby capped direction to the mixed tests

For a normalized projection at distance at most e from the capped
slice, the operator radius has scale η + e. Its second variation
instead uses η + e² by pairing one error in Frobenius norm with
another in operator norm. The two scales are interpolated only for
the cubic remainder in the signed expansion.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral PilotWidth
open RowVariation (CMat)
open private PilotWidth.norm_eigenvalues from roadmap.ellipsoid_clt_row_shift

variable {d : ℕ} {K : SectionCone (MatE d)} {g v w : MatE d}
variable {η e t p : ℝ} {z : ℂ}

/-! ## The sandwich bound -/

private theorem real_op (A : Mat d) (ha : A.IsHermitian) : ‖A‖ ≤ ‖ofMat A‖ := by
  rw [PilotWidth.norm_eigenvalues ha,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_ofMat,
    frobInner_self_eq_sum_eigenvalues_sq ha,Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun j => ha.eigenvalues j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

private theorem op_bound (h : ProbeScale d p η) (hv : (toMat v).IsHermitian)
    (hw : Offset.CappedUnit w) (he : ‖v-w‖ ≤ e) : ‖toMat v‖ ≤ 10*(η+e) := by
  have hd := h.dim
  have ho := (real_op _ (hv.sub hw.2.1.isHermitian))
  have heq : toMat v - toMat w = toMat (v-w) := rfl
  rw [heq,ofMat_toMat] at ho
  have hu : 10/√d ≤ 10*η := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h.lower]
  exact (norm_le_norm_sub_add _ (toMat w)).trans
    ((add_le_add (ho.trans he) (hw.2.2.trans hu)).trans (by linarith [norm_nonneg (v-w)]))

private theorem factor (hz : ‖z‖ ≤ 2*p) : ‖(√2:ℂ)*z‖ ≤ 4*p := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hu : √2 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
  exact (mul_le_mul hu hz (norm_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem test_hs (v : MatE d) (hz : ‖z‖ ≤ 2*p) :
    hs (complexTest v z) ≤ 4*p*‖v‖ := by
  rw [complexTest,hs_smul,hs_ofReal,ofMat_toMat]
  exact mul_le_mul_of_nonneg_right (factor hz) (norm_nonneg _)

private theorem test_op (h : ProbeScale d p η) (hv : (toMat v).IsHermitian)
    (hw : Offset.CappedUnit w) (he : ‖v-w‖ ≤ e) (hz : ‖z‖ ≤ 2*p) :
    ‖complexTest v z‖ ≤ 40*p*(η+e) := by
  have hp := h.ppos
  rw [complexTest,norm_smul,coe_norm_matrix hv]
  exact (mul_le_mul (factor hz) (op_bound h hv hw he) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

private theorem pair_bound (h : ProbeScale d p η) (hv : (toMat v).IsHermitian)
    (hv' : ‖v‖ ≤ 1) (hw : Offset.CappedUnit w) (he : ‖v-w‖ ≤ e) (he' : e ≤ 1)
    (hz : ‖z‖ ≤ 2*p) (Z : CMat d) :
    hs (complexTest v z*Z*complexTest v z) ≤ 1000*p^2*(η+e^2)*‖Z‖ := by
  have hp := h.ppos
  have hd := h.dim
  have hη := h.pos
  have he0 := (norm_nonneg _).trans he
  have h0 : hs (complexTest v z) ≤ 4*p :=
    (test_hs v hz).trans (mul_le_of_le_one_right (by positivity) hv')
  have h1 : ‖complexTest w z‖ ≤ 40*p*η := by
    rw [complexTest,norm_smul,coe_norm_matrix hw.2.1.isHermitian]
    refine (mul_le_mul (factor hz) hw.2.2 (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h.lower hp.le]
  have h2 : hs (complexTest v z-complexTest w z) ≤ 4*p*e := by
    have ha : complexTest v z-complexTest w z = complexTest (v-w) z := by
      unfold complexTest
      rw [← smul_sub,← map_sub]
      rfl
    rw [ha]
    exact (test_hs _ hz).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h3 := test_op h hv hw he hz
  let V := complexTest v z
  let W := complexTest w z
  change hs (V*Z*V) ≤ _
  rw [show V*Z*V = W*(Z*V) + ((V-W)*Z)*V by noncomm_ring]
  refine (hs_add _ _).trans ((add_le_add ((hs_left _ _).trans
    (mul_le_mul h1 ((hs_left _ _).trans (mul_le_mul_of_nonneg_left h0 (norm_nonneg _)))
    (hs_pos _) (by positivity))) ((hs_right _ _).trans (mul_le_mul
      ((hs_right _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) h3
      (norm_nonneg _) (by positivity)))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right he' (show 0 ≤ p^2*η*‖Z‖ by positivity),
    show 0 ≤ p^2*η*‖Z‖ by positivity,show 0 ≤ p^2*e^2*‖Z‖ by positivity]

/-! ## The interpolation scale -/

theorem large_width (hd : 4 ≤ d) (hp : 10^20 ≤ log d)
    (hl : (d:ℝ)*log d^890 ≤ K.dimension) :
    ProbeScale d (log d) (inverseWidth K) ∧ log d^445*inverseWidth K ≤ 1 := by
  have hp' : 1 ≤ log d := by linarith
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL : 0 < log d := by linarith
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  refine ⟨probeScale hd (by linarith) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hp' (by decide)) hD.le).trans hl),?_⟩
  unfold inverseWidth
  rw [← sq_le_sq₀ (by positivity) zero_le_one,mul_pow,sq_sqrt (by positivity),one_pow,
    ← mul_div_assoc,div_le_one hδ,← pow_mul,mul_comm]
  exact hl

theorem choose_scale (h : ProbeScale d p η) (hη : p^445*η ≤ 1) (he : 0 ≤ e)
    (he' : e ≤ (p^38)⁻¹) :
    ∃ t, Scales d p η (η+e^2) (η+e) t ∧ t^3 = (η+e^2)^2*(η+e) := by
  have hp := h.ppos
  have h0 := h.pos
  have he1 : e ≤ 1 := he'.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h.hp))
  have hb : η+e^2 ≤ η+e := by nlinarith
  have h1 : (η+e^2)^3 ≤ (η+e^2)^2*(η+e) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have h2 : (η+e^2)^2*(η+e) ≤ (η+e)^3 := by
    rw [pow_succ (η+e) 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
  obtain ⟨t,⟨hl,hu⟩,ht⟩ := intermediate_value_Icc hb
    (show ContinuousOn (fun x : ℝ => x^3) (Icc (η+e^2) (η+e)) by fun_prop) ⟨h1,h2⟩
  refine ⟨t,⟨h,by linarith [sq_nonneg e],hl,hu,le_of_eq ht.symm,?_⟩,ht⟩
  have he2 : p^21*e ≤ 1 := by
    refine (mul_le_mul (pow_le_pow_right₀ h.hp (show 21 ≤ (38:ℕ) by decide)) he'
      he (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have hη2 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp
    (show 21 ≤ (445:ℕ) by decide)) h0.le).trans hη
  linarith only [he2,hη2,mul_le_mul_of_nonneg_right h.large
    (show 0 ≤ p^20*(η+e) by positivity),show 0 ≤ p^20*(η+e) by positivity]

theorem log_sq_le (h : ProbeScale d p η) : p^2 ≤ d := by
  have hp := h.ppos
  have hh := mul_le_mul_of_nonneg_left h.lower hp.le
  have hi := mul_le_mul_of_nonneg_left h.tiny (Real.sqrt_nonneg d)
  exact (pow_le_pow_left₀ hp.le (show p ≤ √d by linarith [Real.sqrt_nonneg (d:ℝ)]) 2).trans_eq
    (sq_sqrt h.dim.le)

/-! ## The full test for a normalized projection -/

theorem nearby (hd : 4 ≤ d) (hp : 10^20 ≤ log d) (hl : (d:ℝ)*log d^890 ≤ K.dimension)
    {x : MatE d} (hk : (toMat (K.proj x)).IsHermitian)
    (hg : DirectionalPowers K g) (hpg : PurePowers g) (hw : Offset.CappedUnit w)
    (he : ‖unitProj K x-w‖ ≤ e) (he' : e ≤ (log d^38)⁻¹) :
    ∃ t, Direction K g (unitProj K x) (endpointMatrix K x) (inverseWidth K)
      (inverseWidth K+e^2) (inverseWidth K+e) t ∧
        t^3 = (inverseWidth K+e^2)^2*(inverseWidth K+e) := by
  obtain ⟨h,hη⟩ := large_width hd hp hl
  obtain ⟨t,ht,ht'⟩ := choose_scale h hη ((norm_nonneg _).trans he) he'
  have hD := h.dim
  have hL := h.ppos
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  have hv : (toMat (unitProj K x)).IsHermitian := hk.smul (IsSelfAdjoint.all _)
  have hv' := unitProj_le K x
  have hx : endpointMatrix K x = (d:ℝ) • toMat (unitProj K x) := by
    change _ = (d:ℝ) • ‖K.proj x‖⁻¹ • toMat (K.proj x)
    rw [smul_smul,← div_eq_mul_inv]
    rfl
  have he1 : e ≤ 1 := he'.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h.hp))
  refine ⟨t,⟨ht,hpg,hx,hk.smul (IsSelfAdjoint.all _),?_,?_⟩,ht'⟩
  · rw [hx,norm_smul,Real.norm_of_nonneg hD.le,le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left (op_bound h hv hw he)
      (show 0 ≤ (d:ℝ)*log d by positivity),mul_le_mul_of_nonneg_left ht.outer.tiny hD.le,hD]
  intro T z hT hz
  refine ⟨ht,probeHermitian _,probe_norm hg.1,test_op h hv hw he hz,
    (test_hs _ hz).trans (mul_le_of_le_one_right (by positivity) hv'),
    pair_bound h hv hv' hw he he1 hz,hT,hpg.defect,
    test_defect h.hd h.pos ?_ ?_ hg hpg ⟨unitProj_mem _ _,hv'⟩ hz⟩
  · linarith only [h.tiny,h.upper,h.root,inverseWidth_identity K hδ]
  linarith only [h.tiny,h.root]

end EllipsoidFitting.CriticalCLT.Level.Free
