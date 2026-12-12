import roadmap.ellipsoid_clt_shift_integrable
import roadmap.ellipsoid_clt_row_velocity_bound

/-!
# Shifted one-row reduction

The Gaussian translation acts on the first, unperturbed coordinate.
The projected point uses the full sum of both probes. This yields the
pair of signed transforms with separate density and support arguments.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
open private PilotWidth.weight_L2 PilotWidth.speed PilotWidth.speed_continuous
  PilotWidth.rise PilotWidth.rise_continuous from roadmap.ellipsoid_clt_row_average
variable {d : ℕ} (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ)

private abbrev probeTime (d : ℕ) (T : ℝ) :=
  (law d).prod (volume.restrict (Ioc 0 T))

private def halfLoss (g : Fin d → ℝ) :=
  ∫ p, K.drop (cutoffTime K) (probe i s q p) (rowVector g) ∂law d

private theorem speed_int (g : Fin d → ℝ) :
    let F := fun p : Pair d × ℝ => PilotWidth.speed K g (probe i s q p.1) p.2
    let μ := probeTime d (cutoffTime K)
    Integrable F μ ∧ (∫ p, F p ∂μ) = halfLoss K i s q g := by
  intro F μ
  let T := cutoffTime K
  have hi (x : Pair d) (a : MatE d) : IntegrableOn (K.ray 0 (probe i s q x) a) (Ioc 0 (cutoffTime K)) :=
    (K.continuous_ray _ _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (x) : (∫ t in Ioc 0 (cutoffTime K), F (x,t)) = K.drop T (probe i s q x) (rowVector g) := by
    rw [K.drop_integral (cutoff_nonneg K)]
    exact integral_add (hi x _) (hi x _)
  have hn (x t) : 0 ≤ F (x,t) := add_nonneg (K.ray_nonneg _ _ _ _) (K.ray_nonneg _ _ _ _)
  have hm : Measurable F := by
    simpa only [Function.comp_def,F] using (PilotWidth.speed_continuous K g).measurable.comp
      (show Measurable (fun p : Pair d × ℝ => (probe i s q p.1,p.2)) from
        ((probe_meas i s q).comp measurable_fst).prodMk measurable_snd)
  have h : Integrable F μ := by
    refine (integrable_prod_iff (f := F) hm.aestronglyMeasurable).mpr
      ⟨.of_forall fun x => (hi x _).add (hi x _),?_⟩
    simp_rw [Real.norm_of_nonneg (hn _ _),he]
    exact drop_int K i s q g
  refine ⟨h,?_⟩
  rw [integral_prod _ h]
  simp_rw [he]
  rfl

private theorem rise_lp (g : Fin d → ℝ) (σ : ℝ) (b : MatE d) :
    MemLp (fun p => PilotWidth.rise K g σ (probe i s q p - b)) 2 (law d) := by
  have hm : Measurable (fun p : Pair d => PilotWidth.rise K g σ (probe i s q p - b)) :=
    (PilotWidth.rise_continuous K g σ).measurable.comp ((probe_meas i s q).sub measurable_const)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hx : MemLp (fun p => probe i s q p - b) 2 (law d) :=
    (probe_lp i s q _ (by norm_num)).sub (memLp_const _)
  refine ((hx.integrable_norm_pow (p:=2) (by decide)).const_mul ((|σ| * ‖rowVector g‖)^2)).mono_nonneg
    ((hm.pow_const 2).aestronglyMeasurable) (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun x => ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (le_max_right _ _)
  refine max_le ((le_abs_self _).trans ?_) (by positivity)
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (K.proj_norm_le _) (norm_nonneg _))) (abs_nonneg _)

private def piece (K : SectionCone (MatE d)) (g : Fin d → ℝ) (z x : MatE d) (t σ : ℝ) :=
  PilotWidth.weight t g x * PilotWidth.rise K g σ z

private theorem piece_nonneg (g : Fin d → ℝ) (z x : MatE d) (t σ : ℝ) :
    0 ≤ piece K g z x t σ := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

private theorem piece_int (g : Fin d → ℝ) (t σ : ℝ) :
    Integrable (fun p => piece K g (probe i s q p) p.1 t σ) (law d) := by
  have h := rise_lp K i s q g σ 0
  simp only [sub_zero] at h
  exact ((PilotWidth.weight_L2 g t).comp_measurePreserving measurePreserving_fst).integrable_mul h

private theorem shift_integral (g : Fin d → ℝ) (t σ : ℝ) :
    Integrable (fun p => PilotWidth.rise K g σ (probe i s q p - t • rowVector g)) (law d) ∧
    (∫ p, PilotWidth.rise K g σ (probe i s q p - t • rowVector g) ∂law d) =
      ∫ p, piece K g (probe i s q p) p.1 t σ ∂law d := by
  have h := (rise_lp K i s q g σ (t • rowVector g)).integrable (by norm_num)
  refine ⟨h,?_⟩
  rw [integral_prod_symm _ h,integral_prod_symm _ (piece_int K i s q g t σ)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hm : Continuous (fun x => PilotWidth.rise K g σ (x+q • Z i s y)) :=
    (PilotWidth.rise_continuous K g σ).comp (continuous_id.add continuous_const)
  simpa only [probe,piece,sub_add_eq_add_sub] using probe_translate t g hm.measurable

private def both (K : SectionCone (MatE d)) (g : Fin d → ℝ) (z x : MatE d) (t : ℝ) :=
  piece K g z x t 1 + piece K g z x (-t) (-1)

private theorem speed_eq (g : Fin d → ℝ) (t : ℝ) :
    (∫ p, both K g (probe i s q p) p.1 t ∂law d) =
      ∫ p, PilotWidth.speed K g (probe i s q p) t ∂law d := by
  have he (x : MatE d) : PilotWidth.speed K g x t =
      PilotWidth.rise K g 1 (x-t • rowVector g) + PilotWidth.rise K g (-1) (x-(-t) • rowVector g) := by
    simp [PilotWidth.speed,SectionCone.ray,PilotWidth.rise]
  simp_rw [he]
  unfold both
  rw [integral_add (piece_int K i s q g t 1) (piece_int K i s q g (-t) (-1)),
    integral_add (shift_integral K i s q g t 1).1 (shift_integral K i s q g (-t) (-1)).1,
    (shift_integral K i s q g t 1).2,(shift_integral K i s q g (-t) (-1)).2]

private theorem both_meas :
    Measurable (fun p : (Fin d → ℝ) × Pair d × ℝ =>
      both K p.1 (probe i s q p.2.1) p.2.1.1 p.2.2) := by
  have h := K.continuous_proj.measurable
  have h' := continuous_rowVector (d:=d).measurable
  have hp := probe_meas (d:=d) i s q
  unfold both piece PilotWidth.weight PilotWidth.rise
  fun_prop

private theorem both_nonneg (g : Fin d → ℝ) (z x : MatE d) (t : ℝ) :
    0 ≤ both K g z x t :=
  add_nonneg (piece_nonneg _ _ _ _ _ _) (piece_nonneg _ _ _ _ _ _)

private theorem both_pair (g : Fin d → ℝ) :
    let F := fun p : Pair d × ℝ => both K g (probe i s q p.1) p.1.1 p.2
    Integrable F (probeTime d (cutoffTime K)) ∧
      (∫ p, F p ∂probeTime d (cutoffTime K)) = halfLoss K i s q g := by
  intro F
  have hm : Measurable F := by
    simpa only [Function.comp_def,F] using (both_meas K i s q).comp
      (show Measurable (fun p : Pair d × ℝ => (g,p)) from measurable_const.prodMk measurable_id)
  obtain ⟨hi,he⟩ := speed_int K i s q g
  have hn (x t) : 0 ≤ F (x,t) := both_nonneg _ _ _ _ _
  have hh (t) : (∫ x, F (x,t) ∂law d) =
      ∫ x, PilotWidth.speed K g (probe i s q x) t ∂law d := speed_eq K i s q g t
  have h : Integrable F (probeTime d (cutoffTime K)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨.of_forall (fun t => (piece_int K i s q g t 1).add
        (piece_int K i s q g (-t) (-1))),?_⟩
    simp_rw [Real.norm_of_nonneg (hn _ _),hh]
    exact hi.integral_prod_right
  refine ⟨h,?_⟩
  rw [integral_prod_symm _ h]
  simp_rw [hh]
  rw [← he,integral_prod_symm _ hi]

private theorem both_full (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian) :
    Integrable (fun p : (Fin d → ℝ) × Pair d × ℝ =>
      both K p.1 (probe i s q p.2.1) p.2.1.1 p.2.2)
      ((standardPointLaw d).prod (probeTime d (cutoffTime K))) := by
  refine (integrable_prod_iff (both_meas K i s q).aestronglyMeasurable).mpr
    ⟨.of_forall fun g => (both_pair K i s q g).1,?_⟩
  simp_rw [Real.norm_of_nonneg (both_nonneg K _ _ _ _),fun g => (both_pair K i s q g).2]
  have h := (J_integrable K i s q hd hs).div_const 2
  simp only [J,mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h
  exact h

private theorem one_part (z x : MatE d) (t σ : ℝ) :
    rowPart (σ • toMat (K.proj z)) (symPart (toMat x)) t =
      ((∫ g, piece K g z x t σ ∂standardPointLaw d : ℝ):ℂ) := by
  unfold rowPart weightedPart piece
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  have he : rowPair (σ • toMat (K.proj z)) g = σ*⟪rowVector g,K.proj z⟫ := by
    rw [rowPair,frobInner_comm,frobInner_smul_left,rowVector,real_inner_comm,inner_ofMat]
  rw [he,weight_eq,Complex.ofReal_mul,Complex.ofReal_exp]
  rfl

private theorem paired_eq (z x : MatE d) (t : ℝ)
    (hi : Integrable (fun g => both K g z x t) (standardPointLaw d)) :
    paired K z x t = ∫ g, both K g z x t ∂standardPointLaw d := by
  have hm (u σ : ℝ) : Continuous (fun g => piece K g z x u σ) := by
    have h := continuous_rowVector (d := d)
    unfold piece PilotWidth.weight PilotWidth.rise
    fun_prop
  have hn (g : Fin d → ℝ) (u σ : ℝ) : 0 ≤ piece K g z x u σ := piece_nonneg _ _ _ _ _ _
  have h1 := hi.mono_nonneg (hm t 1).aestronglyMeasurable
    (.of_forall fun g => hn g t 1) (.of_forall fun g => le_add_of_nonneg_right (hn g (-t) (-1)))
  have h2 := hi.mono_nonneg (hm (-t) (-1)).aestronglyMeasurable
    (.of_forall fun g => hn g (-t) (-1)) (.of_forall fun g => le_add_of_nonneg_left (hn g t 1))
  have he := one_part K z x t 1
  have he' := one_part K z x (-t) (-1)
  rw [one_smul] at he
  rw [neg_one_smul] at he'
  unfold paired both
  rw [he,he',integral_add h1 h2,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]

def proxy (p : Pair d) := 2*∫ t in Ioc 0 (cutoffTime K), paired K (probe i s q p) p.1 t

theorem proxy_nonneg (p : Pair d) : 0 ≤ proxy K i s q p := by
  refine mul_nonneg (by norm_num) (integral_nonneg fun t => ?_)
  have he := one_part K (probe i s q p) p.1 t 1
  have he' := one_part K (probe i s q p) p.1 (-t) (-1)
  rw [one_smul] at he
  rw [neg_one_smul] at he'
  rw [paired,he,he',Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]
  exact add_nonneg (integral_nonneg fun _ => piece_nonneg _ _ _ _ _ _)
    (integral_nonneg fun _ => piece_nonneg _ _ _ _ _ _)

/-- The shifted truncated mean loss is the average of the paired transform.
Paper: Successive sections, Section 6, equation (13). -/
theorem mean_loss (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian) :
    Integrable (proxy K i s q) (law d) ∧
    (∫ g, J K i s q g ∂standardPointLaw d) = ∫ p, proxy K i s q p ∂law d := by
  have h := both_full K i s q hd hs
  have he : (fun p : Pair d × ℝ => paired K (probe i s q p.1) p.1.1 p.2)
      =ᵐ[probeTime d (cutoffTime K)]
      (fun p => ∫ g, both K g (probe i s q p.1) p.1.1 p.2 ∂standardPointLaw d) := by
    filter_upwards [h.prod_left_ae] with p hp
    exact paired_eq K _ _ _ hp
  have hi := h.integral_prod_right.congr he.symm
  refine ⟨hi.integral_prod_left.const_mul _,?_⟩
  unfold J proxy
  rw [integral_const_mul,integral_const_mul,← integral_prod _ hi, integral_congr_ae he,
    ← integral_prod_symm _ h, integral_prod _ h]
  exact congrArg (2 * ·) (integral_congr_ae (.of_forall fun g => (both_pair K i s q g).2.symm))

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
