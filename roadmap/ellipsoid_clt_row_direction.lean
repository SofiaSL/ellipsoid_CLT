import roadmap.ellipsoid_clt_row_majorization

/-!
# Uniform directional bounds for invariant spectral tests

The comparison of convex tests is applied to a positive part of
the support function above a threshold. The corresponding Gaussian
expectation is small by concentration. This yields a uniform bound
over all directions of the entire cone on one high-probability event.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow
namespace Spectral

variable {d : ℕ} (K : SectionCone (MatE d))

/-! ## The Gaussian support and its Lipschitz estimate -/

def coneDirections := {v : MatE d | v ∈ K ∧ ‖v‖ ≤ 1}
def coneTest := support (coneDirections K)

theorem direction_unit (v) (hv : v ∈ coneDirections K) : ‖v‖ ≤ 1 := hv.2
theorem direction_zero : 0 ∈ coneDirections K := ⟨K.zero_mem,by simp⟩

theorem coneTest_continuous : Continuous (coneTest K) :=
  support_continuous (direction_unit K) (direction_zero K)

theorem coneTest_bounds (A : Mat d) : 0 ≤ coneTest K A ∧ coneTest K A ≤ ‖ofMat A‖ :=
  support_bounds (direction_unit K) (direction_zero K) A

theorem coneTest_raw (hk : ∀ v ∈ K, (toMat v).IsSymm) (g : MatE d) :
    coneTest K (rawGOE g) ≤ ‖K.proj g‖ := by
  refine csSup_le ⟨_,0,direction_zero K,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  have hh := K.proj_polar g v hv.1
  rw [inner_sub_left] at hh
  dsimp only
  rw [rawGOE_pair g v (hk v hv.1)]
  exact (sub_nonpos.mp hh).trans ((real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv.2))

private theorem centeredGOE_sub (g h : MatE d) :
    ofMat (centeredGOE (g-h)) = ofMat (centeredGOE g) - ofMat (centeredGOE h) := by
  have he : rawGOE (g-h) = rawGOE g - rawGOE h := by
    have h := congrArg toMat (ofMat_symPart_sub g h)
    rw [toMat_ofMat] at h
    exact h
  rw [centeredGOE,he,centerSpectrum,trace_sub,sub_div,sub_smul,
    sub_sub_sub_comm]
  rfl

theorem centered_test_lipschitz :
    LipschitzWith 1 (fun g => coneTest K (centeredGOE g)) := by
  refine LipschitzWith.of_dist_le_mul fun g h => ?_
  have hh := (supOnE_lipschitz (direction_unit K) ⟨_,direction_zero K⟩).dist_le_mul
    (ofMat (centeredGOE g)) (ofMat (centeredGOE h))
  rw [NNReal.coe_one,one_mul,dist_eq_norm _ (ofMat _),← centeredGOE_sub] at hh
  rw [NNReal.coe_one,one_mul,dist_eq_norm g h]
  exact hh.trans ((center_norm _).trans (symPart_norm (g-h)))



theorem centered_test_mean (hd : 0 < d) (hk : ∀ v ∈ K, (toMat v).IsSymm) :
    (∫ g, coneTest K (centeredGOE g) ∂stdGaussian (MatE d)) ≤ √K.dimension + 140 := by
  have hproj : LipschitzWith 1 (fun g => ‖K.proj g‖) := by
    refine LipschitzWith.of_dist_le_mul fun g h => ?_
    rw [Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).symm.le.trans
      (K.proj_lipschitz.dist_le_mul g h))
  have hi := integrable_of_lipschitz hproj
  have h2 : Integrable (fun x => ‖K.proj x‖^2) (stdGaussian (MatE d)) :=
    integrable_sq_of_lipschitz hproj
  have hp : (∫ g, ‖K.proj g‖ ∂stdGaussian (MatE d)) ≤ √K.dimension := by
    apply Real.le_sqrt_of_sq_le
    have hh := (convexOn_pow 2).map_integral_le (by fun_prop) isClosed_Ici
      (.of_forall fun _ => norm_nonneg _) hi h2
    simp only [K.proj_norm_sq] at hh
    exact hh
  obtain ⟨hj,hb⟩ := rawGOE_cost hd
  refine (integral_mono (integrable_of_lipschitz (centered_test_lipschitz K))
    (hi.fun_add hj) ?_).trans ?_
  · intro g
    have hh := abs_le.mp (centering_error (direction_unit K) (direction_zero K) hd (rawGOE g))
    change coneTest K (centerSpectrum (rawGOE g)) ≤ ‖K.proj g‖ + cost (rawGOE g)
    unfold coneTest
    linarith only [hh.1,show support (coneDirections K) (rawGOE g) ≤ _ from coneTest_raw K hk g]
  rw [integral_add hi hj]
  exact add_le_add hp hb

/-! ## The Gaussian excess above a threshold -/

def cutoffSupport (r : ℝ) (A : Mat d) := max (coneTest K A - r) 0

theorem cutoffSupport_continuous (r : ℝ) : Continuous (cutoffSupport K r) :=
  ((coneTest_continuous K).sub continuous_const).max continuous_const

theorem cutoffSupport_convex (r : ℝ) : ConvexOn ℝ univ (cutoffSupport K r) := by
  have h := support_convex (direction_unit K) (direction_zero K)
  refine ⟨convex_univ,fun A ha B hb a b h1 h2 h3 => ?_⟩
  have hh := h.2 ha hb h1 h2 h3
  simp only [cutoffSupport,smul_eq_mul,coneTest]
  rw [smul_eq_mul,smul_eq_mul] at hh
  apply max_le
  · refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h2))
    linarith only [hh,congrArg (fun x => x*r) h3]
  exact add_nonneg (mul_nonneg h1 (le_max_right _ _)) (mul_nonneg h2 (le_max_right _ _))

theorem cutoffSupport_norm {r : ℝ} (hr : 0 ≤ r) (A : Mat d) :
    ‖cutoffSupport K r A‖ ≤ ‖ofMat A‖ := by
  rw [cutoffSupport,Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ hr).trans (coneTest_bounds K A).2) (norm_nonneg _)

private theorem centered_cutoff_estimate {p : ℝ} (hd : 0 < d)
    (hk : ∀ v ∈ K, (toMat v).IsSymm) (hp : 140 ≤ p) {L : ℝ} (hL : 0 < L) :
    let r := √K.dimension + 2*p
    let F := fun g => cutoffSupport K r (centeredGOE g)
    Integrable F (stdGaussian (MatE d)) ∧
      (∫ g, F g ∂stdGaussian (MatE d)) ≤ (d:ℝ)^2/L + L*(2*Real.exp (-(p^2/8))) := by
  intro r F
  have hp' : 0 ≤ p := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  let f := fun g => coneTest K (centeredGOE g)
  let μ := stdGaussian (MatE d)
  let c := ∫ g, f g ∂μ
  let A := {g | p ≤ |f g - c|}
  have hl : LipschitzWith 1 f := centered_test_lipschitz K
  have ha : MeasurableSet A := measurableSet_le measurable_const (hl.continuous.measurable.sub_const _).abs
  have hc : μ.real A ≤ 2*Real.exp (-(p^2/8)) := by
    have h := concentration_matE hl hp'
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal]
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by norm_num)))
    rw [neg_le_neg_iff,le_div_iff₀ (by positivity),one_pow,mul_one]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2) (sq_nonneg p)]
  have hmean : c ≤ √K.dimension + 140 := centered_test_mean K hd hk
  have hi := integrable_norm_sq_matE (d := d) |>.div_const L
  have hj := (integrable_const (μ := μ) L).indicator ha
  have hm (g) : ‖F g‖ ≤ ‖g‖^2/L + A.indicator (fun _ => L) g := by
    by_cases hg : g ∈ A
    · rw [indicator_of_mem hg]
      refine (cutoffSupport_norm K hr _).trans ((center_norm _).trans ((symPart_norm g).trans ?_))
      rw [← sub_le_iff_le_add,le_div_iff₀ hL]
      nlinarith [sq_nonneg (‖g‖-L)]
    have h : f g - c ≤ p := (le_abs_self _).trans (le_of_not_ge hg)
    have hh : F g = 0 := max_eq_right (show f g-r ≤ 0 by unfold r; linarith)
    rw [hh,norm_zero,indicator_of_notMem hg,add_zero]
    positivity
  have hu : Integrable F μ := (hi.fun_add hj).mono'
    ((cutoffSupport_continuous K r).comp centeredGOE_continuous).aestronglyMeasurable
    (.of_forall hm)
  refine ⟨hu,(integral_mono hu (hi.fun_add hj) (fun g => (le_abs_self _).trans (hm g))).trans ?_⟩
  rw [integral_add hi hj,integral_div,integral_norm_sq_matE,integral_indicator_const _ ha,
    smul_eq_mul,mul_comm _ L]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hL.le)

/-! ## Transfer to an invariant bounded spectrum -/

private theorem matrix_norm_bound {X : Mat d} (hX : X.IsHermitian) (hop : ‖X‖ ≤ √d/100) :
    ‖ofMat X‖ ≤ d := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg d),norm_sq_ofMat,
    frobInner_self_eq_sum_eigenvalues_sq hX]
  refine (Finset.sum_le_sum (g := fun _ => (d:ℝ)) (fun i _ => ?_)).trans_eq (by simp [sq])
  have : Nonempty (Fin d) := ⟨i⟩
  have hb : |hX.eigenvalues i| ≤ √d/100 := by
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem (hX.eigenvalues_mem_spectrum_real _)).trans hop
  have hu : |hX.eigenvalues i| ≤ √d := hb.trans (by linarith [Real.sqrt_nonneg (d:ℝ)])
  simpa only [sq_abs,Real.sq_sqrt (Nat.cast_nonneg d)] using pow_le_pow_left₀ (abs_nonneg _) hu 2

theorem invariant_test_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hd : 1000000 ≤ d)
    (hk : ∀ v ∈ K, (toMat v).IsSymm)
    {X : Ω → Mat d} (hx : Measurable X) (hv : Invariant μ X)
    (hb : ∀ z, (X z).IsHermitian ∧ (X z).trace = 0 ∧ ‖X z‖ ≤ √d/100)
    {p L : ℝ} (hp : 140 ≤ p) (hL : 0 < L) :
    μ.real {z | √K.dimension + 2*p + 1 ≤ coneTest K (X z)} ≤
      2 * ((d:ℝ)^2/L + L*(2*Real.exp (-(p^2/8)))) := by
  let r := √K.dimension + 2*p
  have hr : 0 ≤ r := by
    have : 0 ≤ p := by linarith
    unfold r;positivity
  have hm := cutoffSupport_continuous K r
  have hi : Integrable (fun z => cutoffSupport K r (X z)) μ :=
    Integrable.of_bound (hm.measurable.comp hx).aestronglyMeasurable (d:ℝ)
      (.of_forall fun z => (cutoffSupport_norm K hr _).trans (matrix_norm_bound (hb z).1 (hb z).2.2))
  obtain ⟨hj,hc⟩ := centered_cutoff_estimate K (by omega) hk hp hL
  have hu := invariant_convex_bound hd hm (cutoffSupport_convex K r) (fun _ => le_max_right _ _)
    hj hx hv hi hb
  have ht := mul_meas_ge_le_integral_of_nonneg (.of_forall fun z =>
    show 0 ≤ cutoffSupport K r (X z) from le_max_right _ _) hi 1
  rw [one_mul] at ht
  refine (measureReal_mono ?_).trans (ht.trans (hu.trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))))
  intro z hz
  change r+1 ≤ coneTest K (X z) at hz
  change (1:ℝ) ≤ max (coneTest K (X z) - r) 0
  exact le_max_of_le_left (le_sub_iff_add_le'.mpr hz)

private theorem rescaled_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hd : 1000000 ≤ d)
    (hk : ∀ v ∈ K, (toMat v).IsSymm)
    {X : Ω → Mat d} (hx : Measurable X) (hv : Invariant μ X)
    {B a : ℝ} (hB : 0 < B) (ha : |a| = √d/(100*B))
    (hb : ∀ z, (X z).IsHermitian ∧ (X z).trace = 0 ∧ ‖X z‖ ≤ B)
    {p L : ℝ} (hp : 140 ≤ p) (hL : 0 < L) :
    μ.real {z | √K.dimension + 2*p + 1 ≤ coneTest K (a • X z)} ≤
      2 * ((d:ℝ)^2/L + L*(2*Real.exp (-(p^2/8)))) := by
  have hm : Measurable (fun z => a • X z) := hx.const_smul a
  have hv' : Invariant μ (fun z => a • X z) :=
    hv.map (f := fun A => a • A) (fun U A => (conjugate_smul U a A).symm)
  apply invariant_test_tail K hd hk hm hv' _ hp hL
  intro z
  obtain ⟨h1,h2,h3⟩ := hb z
  refine ⟨h1.smul (IsSelfAdjoint.all _),?_,?_⟩
  · rw [trace_smul,h2,smul_zero]
  rw [norm_smul,Real.norm_eq_abs,ha]
  exact (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ √d/(100*B))).trans_eq (by field_simp)

/-- Simultaneous support bounds in both signs for all cone directions.
The matrix may be any measurable, conjugation-invariant test with centered
spectrum and bounded operator norm.
Paper: Successive sections, Section 2, directional estimate in (4). -/
theorem invariant_directional {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hd : 1000000 ≤ d)
    (hk : ∀ v ∈ K, (toMat v).IsSymm)
    {X : Ω → Mat d} (hx : Measurable X) (hv : Invariant μ X)
    {B : ℝ} (hB : 0 < B)
    (hb : ∀ z, (X z).IsHermitian ∧ (X z).trace = 0 ∧ ‖X z‖ ≤ B)
    {p L : ℝ} (hp : 140 ≤ p) (hL : 0 < L) :
    ∃ D : Set Ω, MeasurableSet D ∧
      μ.real Dᶜ ≤ 4 * ((d:ℝ)^2/L + L*(2*Real.exp (-(p^2/8)))) ∧
      ∀ z ∈ D, ∀ v ∈ coneDirections K,
        |frobInner (X z) (toMat v)| ≤ 100*B/√d*(√K.dimension+2*p+1) := by
  let a := √d/(100*B)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have ha : 0 < a := by unfold a;positivity
  let r := √K.dimension+2*p+1
  let bad := fun (s : ℝ) => {z | r ≤ coneTest K (s • X z)}
  have hm (s) : MeasurableSet (bad s) :=
    measurableSet_le measurable_const ((coneTest_continuous K).measurable.comp (hx.const_smul s))
  refine ⟨(bad a ∪ bad (-a))ᶜ,((hm a).union (hm (-a))).compl,?_,?_⟩
  · rw [compl_compl]
    have hu := rescaled_test K hd hk hx hv hB (abs_of_pos ha) hb hp hL
    have hl := rescaled_test K hd hk hx hv hB
      (show |-a| = √d/(100*B) by rw [abs_neg,abs_of_pos ha]) hb hp hL
    exact (measureReal_union_le _ _).trans ((add_le_add hu hl).trans_eq (by ring))
  intro z hz v hv
  have h (s : ℝ) (hs : z ∉ bad s) : s*frobInner (X z) (toMat v) ≤ r := by
    rw [← frobInner_smul_left,frobInner_comm,← inner_ofMat,real_inner_comm]
    exact (le_supOnE (direction_unit K) _ hv).trans (le_of_not_ge hs)
  have hu := h a (fun e => hz (Or.inl e))
  have hl := h (-a) (fun e => hz (Or.inr e))
  rw [show 100*B/√d = a⁻¹ by unfold a; rw [inv_div],inv_mul_eq_div,
    le_div_iff₀ ha,mul_comm,← abs_of_pos ha,← abs_mul,abs_le]
  exact ⟨by linarith,hu⟩

end Spectral
end EllipsoidFitting.CriticalCLT
