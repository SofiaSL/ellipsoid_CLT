import roadmap.ellipsoid_clt_score_interpolate
import roadmap.ellipsoid_clt_score_level

/-!
# Translation by a common unit vector in the corrected Gaussian support

The reference need not lie in the slice. Bound its absolute pairing by
orbit comparison on the operator ball and the second moment outside.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d : ℕ} {S : MatE d} {q p : ℝ}

def translation (S : MatE d) (A : Mat d) := |⟪ofMat A,S⟫|

theorem translation_cont (S : MatE d) : Continuous (translation S) := by
  unfold translation ofMat;fun_prop

private theorem translation_convex (S : MatE d) : ConvexOn ℝ univ (translation S) := by
  refine ⟨convex_univ,fun A _ B _ a b ha hb _ => ?_⟩
  change |⟪a • ofMat A + b • ofMat B,S⟫| ≤ a*|⟪ofMat A,S⟫| + b*|⟪ofMat B,S⟫|
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb])

private theorem translation_le (hs : Reference S) (A : Mat d) :
    translation S A ≤ ‖ofMat A‖ :=
  (abs_real_inner_le_norm _ _).trans (by rw [hs.unit,mul_one])

private theorem translation_centered (hd : 0 < d) (hs : Reference S) :
    Integrable (fun g => translation S (centeredGOE g)) (stdGaussian (MatE d)) ∧
    (∫ g, translation S (centeredGOE g) ∂stdGaussian (MatE d)) ≤ 142 := by
  have hi : MemLp id 2 (stdGaussian (MatE d)) := IsGaussian.memLp_two_id
  have h₂ : Integrable (fun g => ⟪S,g⟫*⟪S,g⟫) (stdGaussian (MatE d)) := by
    simp_rw [← sq]
    exact (hi.const_inner (𝕜:=ℝ) S).integrable_sq
  obtain ⟨hj,hb⟩ := rawGOE_cost hd
  have hk := (h₂.fun_add (integrable_const (1:ℝ))).fun_add hj
  have hh (g : MatE d) : ‖translation S (centeredGOE g)‖ ≤ ⟪S,g⟫*⟪S,g⟫+1+Spectral.cost (rawGOE g) := by
    have h := abs_real_inner_le_norm (ofMat (rawGOE g)-ofMat (centeredGOE g)) S
    rw [hs.unit,mul_one,inner_sub_left,rawGOE_pair g S (isHermitian_iff_isSymm.mp hs.sym),
      real_inner_comm S g] at h
    have hc := h.trans (cost_norm hd (rawGOE g))
    rw [translation,Real.norm_eq_abs,abs_abs,abs_le]
    constructor <;> nlinarith only [(abs_le.mp hc).1,(abs_le.mp hc).2,sq_nonneg (⟪S,g⟫-1),
      sq_nonneg (⟪S,g⟫+1),sq_nonneg ⟪S,g⟫]
  have hx := hk.mono' ((translation_cont S).comp centeredGOE_continuous).aestronglyMeasurable
    (.of_forall hh)
  refine ⟨hx,(integral_mono hx hk (fun g => (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans (hh g)))).trans ?_⟩
  rw [integral_add (h₂.fun_add (integrable_const _)) hj,integral_add h₂ (integrable_const _),
    GaussianPath.std_inner,real_inner_self_eq_norm_sq,hs.unit,integral_const,probReal_univ,one_smul]
  linarith only [hb]

private theorem translation_orbit (hd : 1000000 ≤ d) (hs : Reference S) {X : Mat d}
    (hX : X.IsHermitian) (ht : X.trace = 0) (hop : ‖X‖ ≤ 100*√d) :
    orbit (translation S) X ≤ 3000000 := by
  have hh := translation_centered (by omega) hs
  let c : ℝ := 1/10000
  have hc : 0 < c := by unfold c;norm_num
  have hu : ‖c • X‖ ≤ √d/100 := by
    rw [norm_smul,Real.norm_of_nonneg hc.le]
    unfold c
    linarith only [hop]
  have hm := orbit_le_gaussian hd (translation_cont S) (translation_convex S) (fun _ => abs_nonneg _)
    hh.1 (hX.smul (IsSelfAdjoint.all c)) (by rw [trace_smul,ht,smul_zero]) hu
  have he : orbit (translation S) (c • X) = c * orbit (translation S) X := by
    rw [orbit,orbit,← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun U => ?_
    simp only [conjugate_smul]
    change |⟪c • ofMat (conjugate U X),S⟫| = c*|⟪ofMat (conjugate U X),S⟫|
    rw [real_inner_smul_left,abs_mul,abs_of_pos hc]
  rw [he] at hm
  unfold c at hm
  linarith only [hm,hh.2]

private theorem translation_orbit_le (hs : Reference S) (X : Mat d) :
    orbit (translation S) X ≤ ‖ofMat X‖ := by
  rw [orbit]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const ‖ofMat X‖) (.of_forall fun U => ?_)).trans_eq
    (by simp)
  have hn : ‖ofMat (conjugate U X)‖ = ‖ofMat X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_ofMat,conjugate_frob,← norm_sq_ofMat]
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ translation S _ from abs_nonneg _)]
  exact (translation_le hs _).trans_eq hn

private theorem good_operator (hd : 0 < d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) {g : MatE d}
    (hg : g ∈ GOE.Mixed.Good d) : ‖correctedGOE q p g‖ ≤ 100*√d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hh : ‖GOE.normalized g‖ ≤ 4 := GOE.normalized_norm hg
  have hr : ‖rawGOE g‖ ≤ 2*√d := by
    change ‖(√d)⁻¹ • rawGOE g‖ ≤ 2 at hg
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)] at hg
    exact hg.trans_eq (mul_comm _ _)
  have hn : (GOE.normalized g).IsHermitian :=
    (symPart_isHermitian (toMat g)).smul (IsSelfAdjoint.all _)
  have ht : (polyGOE q p g).IsHermitian := by
    rw [poly_eq]
    apply IsHermitian.add
    · apply IsHermitian.add (symPart_isHermitian (toMat g))
      exact (((hn.pow 2).sub isHermitian_one).smul (IsSelfAdjoint.all _)).smul (IsSelfAdjoint.all _)
    exact (((hn.pow 3).sub (hn.smul (IsSelfAdjoint.all _))).smul (IsSelfAdjoint.all _)).smul (IsSelfAdjoint.all _)
  have hs : √((d:ℝ)/2) ≤ √d := sqrt_le_sqrt (by linarith)
  have h2 : ‖GOE.normalized g^2-1‖ ≤ 17 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith only [(norm_pow_le _ 2).trans (pow_le_pow_left₀ (norm_nonneg _) hh 2)]
  have h3 : ‖GOE.normalized g^3-(2:ℝ) • GOE.normalized g‖ ≤ 72 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith only [(norm_pow_le _ 3).trans (pow_le_pow_left₀ (norm_nonneg _) hh 3),hh]
  apply (center_operator hd ht).trans
  rw [poly_eq]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [secondTest,thirdTest,norm_smul,norm_smul,norm_smul,norm_smul,
    Real.norm_eq_abs q,Real.norm_eq_abs p,Real.norm_of_nonneg (by positivity : 0 ≤ √((d:ℝ)/2)/3),
    Real.norm_of_nonneg (by positivity : 0 ≤ √((d:ℝ)/2)/4)]
  have h₂ := mul_le_mul hq (mul_le_mul (div_le_div_of_nonneg_right hs
    (by norm_num : (0:ℝ) ≤ 3)) h2 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  have h₃ := mul_le_mul hp (mul_le_mul (div_le_div_of_nonneg_right hs
    (by norm_num : (0:ℝ) ≤ 4)) h3 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  linarith only [h₂,h₃,hr,sqrt_nonneg (d:ℝ)]

theorem translation_mean (hd : 1000000 ≤ d) (hl : 10^20 ≤ log d) (hs : Reference S)
    (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    Integrable (fun g => translation S (correctedGOE q p g)) (stdGaussian (MatE d)) ∧
    (∫ g, translation S (correctedGOE q p g) ∂stdGaussian (MatE d)) ≤ 4000000 := by
  have hd' : 0 < d := by omega
  have hd₂ : 2 ≤ d := by omega
  have hn : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have hi := (corrected_int hd₂ hq hp).mono'
    ((translation_cont S).measurable.comp (corrected_meas d q p)).aestronglyMeasurable
    (.of_forall fun g => by
      change ‖translation S (correctedGOE q p g)‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ translation S _ from abs_nonneg _)]
      exact translation_le hs _)
  refine ⟨hi,?_⟩
  obtain ⟨hj,he⟩ := (corrected_invariant d q p).orbit_mean (corrected_meas d q p) (translation_cont S) hi
  obtain ⟨hm,hb⟩ := corrected_moment hd₂ hq hp
  let E := (GOE.Mixed.Good d)ᶜ
  have hE := (GOE.Mixed.good_meas d).compl
  have hr : (stdGaussian (MatE d)).real E ≤ 10/(d:ℝ)^18 := by
    have ht := PilotWidth.Shift.good_snd hd' hl
    rw [measurePreserving_snd.measureReal_preimage hE.nullMeasurableSet] at ht
    exact ht
  have hu : Integrable (E.indicator (fun _ => (d:ℝ)^8)) (stdGaussian (MatE d)) :=
    (integrable_const _).indicator hE
  have hk := (integrable_const (μ:=stdGaussian (MatE d)) (3000000:ℝ)).fun_add hu
  refine he.symm.le.trans ((integral_mono hj (hk.fun_add (hm.div_const ((d:ℝ)^8))) ?_).trans ?_)
  · intro g
    change orbit (translation S) (correctedGOE q p g) ≤ 3000000+ E.indicator (fun _ => (d:ℝ)^8) g+
      ‖ofMat (correctedGOE q p g)‖^2/(d:ℝ)^8
    by_cases hg : g ∈ E
    · rw [indicator_of_mem hg]
      apply (translation_orbit_le hs _).trans
      rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (‖ofMat (correctedGOE q p g)‖-(d:ℝ)^8),
        sq_nonneg ‖ofMat (correctedGOE q p g)‖,show 0 ≤ (d:ℝ)^8 by positivity]
    rw [indicator_of_notMem hg,add_zero]
    exact (translation_orbit hd hs (corrected_sym q p g) (trace_centerSpectrum hd' _)
      (good_operator hd' hq hp (notMem_compl_iff.mp hg))).trans (le_add_of_nonneg_right (by positivity))
  rw [integral_add hk (hm.div_const _),integral_add (integrable_const _) hu,integral_const,
    probReal_univ,one_smul,integral_indicator_const _ hE,smul_eq_mul,integral_div]
  have h1 : (stdGaussian (MatE d)).real E * (d:ℝ)^8 ≤ 10 :=
    (mul_le_mul_of_nonneg_right hr (by positivity)).trans (by
      field_simp;linarith only [one_le_pow₀ hn (n:=10)])
  have h2 := (div_le_div_of_nonneg_right hb (show 0 ≤ (d:ℝ)^8 by positivity)).trans
    (show 3200*(d:ℝ)^7/(d:ℝ)^8 ≤ 3200 by field_simp;linarith)
  linarith only [h1,h2]

end EllipsoidFitting.CriticalCLT.Offset.Score
