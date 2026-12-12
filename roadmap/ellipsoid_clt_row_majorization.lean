import roadmap.ellipsoid_clt_row_density
import roadmap.ellipsoid_clt_spectral_comparison

/-!
# Comparing centered bounded spectra to the Gaussian probe

A centered Gaussian matrix typically has enough squared Frobenius norm
at bounded operator norm to majorize every bounded centered spectrum.
This comparison holds for every convex test of a Haar conjugate,
including the positive part of a support function above a threshold.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow
namespace Spectral

variable {d : ℕ}

/-! ## A bounded spectrum under a random orthogonal rotation -/

private theorem centered_bounded {x y : Fin d → ℝ} (ho : Antitone x) (ho' : Antitone y)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) {B c : ℝ}
    (hb : 0 < B) (hu : ∀ i, |y i| ≤ B) (hv : 2*B*c*d ≤ ∑ i, y i^2)
    (hx' : ∀ i, |x i| ≤ c) {F : (Fin d → ℝ) → ℝ}
    (hf : ConvexOn ℝ univ F) (hs : ∀ σ : Equiv.Perm (Fin d), F (y ∘ σ) = F y) :
    F x ≤ F y := by
  refine convex_comparison ho (hx.trans hy.symm) (fun k hk => ?_) hf hs
  have hu' := top_difference (y := fun _ => 0) hx (by simp)
    (δ := c) (fun i _ => by simpa using (abs_le.mp (hx' i)).2)
    (fun i _ => by simpa using neg_le.mp (abs_le.mp (hx' i)).1) hk
  rw [show top (fun _ : Fin d => (0:ℝ)) k = 0 by simp [top],sub_zero,mul_comm] at hu'
  exact hu'.trans (prefix_floor ho' hy hb hu hv hk)

theorem bounded_orbit (F : Mat d → ℝ) (hf : Continuous F) (hc : ConvexOn ℝ univ F)
    {X Y : Mat d} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hx : X.trace = 0) (hy : Y.trace = 0) {B c : ℝ} (hb : 0 < B)
    (hu : ∀ i, |hY.eigenvalues i| ≤ B) (hv : 2*B*c*d ≤ frobInner Y Y) (hop : ‖X‖ ≤ c) :
    orbit F X ≤ orbit F Y := by
  rw [orbit_descending hX F,orbit_descending hY F]
  have htx : ∑ i, hX.eigenvalues i = 0 := by simpa [hX.trace_eq_sum_eigenvalues] using hx
  have hty : ∑ i, hY.eigenvalues i = 0 := by simpa [hY.trace_eq_sum_eigenvalues] using hy
  have hsx : ∑ i, descending hX i = 0 := (sum_descending hX id).trans htx
  have hsy : ∑ i, descending hY i = 0 := (sum_descending hY id).trans hty
  have hu' (i) : |descending hY i| ≤ B := hu _
  have hx' (i) : |descending hX i| ≤ c := by
    rw [← Real.norm_eq_abs]
    have : Nonempty (Fin d) := ⟨i⟩
    exact (spectrum.norm_le_norm_of_mem (hX.eigenvalues_mem_spectrum_real _)).trans hop
  rw [frobInner_self_eq_sum_eigenvalues_sq hY] at hv
  have hv' : 2*B*c*d ≤ ∑ i, descending hY i^2 :=
    hv.trans_eq (sum_descending hY (fun t => t^2)).symm
  exact centered_bounded (Tuple.antitone_sortDesc _) (Tuple.antitone_sortDesc _)
    hsx hsy hb hu' hv' hx' (convex_orbit hf hc) (fun σ => orbit_diagonal F σ _)

/-! ## A reference event for the centered Gaussian -/

def rawGOE (g : MatE d) := symPart (toMat g)
def centeredGOE (g : MatE d) := centerSpectrum (rawGOE g)

theorem rawGOE_continuous : Continuous (@rawGOE d) := by
  have hh := continuous_toMat (d := d)
  unfold rawGOE symPart; fun_prop

theorem centeredGOE_continuous : Continuous (@centeredGOE d) := by
  have hh := rawGOE_continuous (d := d)
  unfold centeredGOE centerSpectrum; fun_prop

theorem centeredGOE_invariant (d : ℕ) :
    Invariant (stdGaussian (MatE d)) centeredGOE :=
  (goe_invariant d).map center_conjugate

theorem rawGOE_pair (g v : MatE d) (hv : (toMat v).IsSymm) :
    ⟪ofMat (rawGOE g),v⟫ = ⟪g,v⟫ := by
  rw [real_inner_comm,inner_ofMat,rawGOE,frobInner_comm,frobInner_symPart _ hv,
    ← inner_ofMat,ofMat_toMat]

theorem rawGOE_cost (hd : 0 < d) :
    Integrable (fun g => cost (rawGOE g)) (stdGaussian (MatE d)) ∧
      (∫ g, cost (rawGOE g) ∂stdGaussian (MatE d)) ≤ 140 := by
  simpa [rawGOE,polyGOE,corrected] using cost_poly hd
    (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(0:ℝ)| ≤ 1)

theorem coneSup_le_rawGOE (g : MatE d) : coneSup g ≤ ‖ofMat (rawGOE g)‖ := by
  refine csSup_le ⟨_,0,zero_mem_psdBall,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  dsimp only
  rw [← rawGOE_pair g v (isHermitian_iff_isSymm.mp hv.1.1)]
  exact inner_le_norm_of_mem_psdBall _ hv

def referenceSet (d : ℕ) := {g : MatE d | OpBound (rawGOE g) (3/2*√d) ∧
    12/25*d ≤ coneSup g ∧ cost (rawGOE g) ≤ d/8}

theorem measurableSet_referenceSet (d : ℕ) : MeasurableSet (referenceSet d) := by
  have hc : Continuous (fun g : MatE d => cost (rawGOE g)) := by
    have hh := rawGOE_continuous (d := d)
    unfold cost;fun_prop
  exact (isClosed_opBound _).measurableSet.inter
    ((measurableSet_le measurable_const continuous_coneSup.measurable).inter
      (measurableSet_le hc.measurable measurable_const))

open private initial_probe_small from roadmap.ellipsoid_clt_initial_uncap

theorem reference_probability (hd : 1000000 ≤ d) :
    1/2 ≤ (stdGaussian (MatE d)).real (referenceSet d) := by
  let μ := stdGaussian (MatE d)
  let S := {g : MatE d | ¬ OpBound (rawGOE g) (3/2*√d)}
  let B := {g : MatE d | coneSup g < 12/25*d}
  let C := {g : MatE d | (d:ℝ)/8 ≤ cost (rawGOE g)}
  have hD : (1000000:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by linarith
  have hu : μ.real (S ∪ B) ≤ 8 * Real.exp (-((d:ℝ)/12500)) := by
    have h : μ (S ∪ B) ≤ ENNReal.ofReal (8 * Real.exp (-((d:ℝ)/12500))) := by
      refine (measure_union_le _ _).trans ((add_le_add (initial_probe_op_tail d)
        (initial_probe_small (by omega))).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    simpa only [Measure.real,ENNReal.toReal_ofReal (by positivity :
      0 ≤ 8*Real.exp (-((d:ℝ)/12500)))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hv : Real.exp (-((d:ℝ)/12500)) ≤ 1/80 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp ((d:ℝ)/12500)])
  obtain ⟨hc,hc'⟩ := rawGOE_cost (by omega : 0 < d)
  have h3 : μ.real C ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)/8 by positivity)
    exact (mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ => by unfold cost;positivity) hc _).trans (hc'.trans (by linarith))
  have hs : (referenceSet d)ᶜ ⊆ (S ∪ B) ∪ C := by
    intro g hg
    simp only [referenceSet,mem_compl_iff,mem_ofPred_eq] at hg
    simp only [S,B,C,mem_union,mem_ofPred_eq]
    grind
  have h := (measureReal_mono (μ := μ) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add hu h3))
  rw [probReal_compl_eq_one_sub (measurableSet_referenceSet d)] at h
  unfold μ at h
  linarith

private theorem centered_hermitian (g : MatE d) : (centeredGOE g).IsHermitian :=
  (symPart_isHermitian _).sub (isHermitian_one.smul (IsSelfAdjoint.all _))

private theorem reference_operator (hd : 0 < d) {g : MatE d} (hg : g ∈ referenceSet d)
    (i : Fin d) : |(centered_hermitian g).eigenvalues i| ≤ 3*√d := by
  let v := ⇑((centered_hermitian g).eigenvectorBasis i)
  obtain ⟨he,hv⟩ := eigenvalue_eq_quad (centered_hermitian g) i
  have hx := hg.1 v
  rw [show v ⬝ᵥ v = 1 from hv,mul_one] at hx
  have hs := hg.2.2
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have hu : |(rawGOE g).trace/(d:ℝ)| ≤ √d/8 := by
    rw [abs_div,abs_of_pos hD,div_le_iff₀ hD]
    unfold cost at hs
    rw [div_le_iff₀ (by positivity)] at hs
    linarith
  rw [he]
  change |v ⬝ᵥ (centeredGOE g *ᵥ v)| ≤ _
  rw [centeredGOE,centerSpectrum,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,show v ⬝ᵥ v = 1 from hv,mul_one]
  exact (abs_sub _ _).trans (by linarith [Real.sqrt_nonneg (d:ℝ)])

private theorem reference_mass (hd : 0 < d) {g : MatE d} (hg : g ∈ referenceSet d) :
    2*(3*√d)*(√d/100)*d ≤ frobInner (centeredGOE g) (centeredGOE g) := by
  have h1 := (hg.2.1.trans (coneSup_le_rawGOE g)).trans
    ((norm_le_norm_sub_add _ (ofMat (centeredGOE g))).trans
      (add_le_add ((cost_norm hd _).trans hg.2.2) le_rfl))
  rw [← norm_sq_ofMat,show 2*(3*√d)*(√d/100)*d = 6*(d:ℝ)^2/100 by
    linear_combination 3*(d:ℝ)/50 * Real.sq_sqrt (Nat.cast_nonneg d)]
  have hh : (d:ℝ)/4 ≤ ‖ofMat (centeredGOE g)‖ := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity) hh 2]

/-- On a reference set of probability at least one half, the centered
Gaussian majorizes any centered spectrum bounded by √d/100. -/
theorem reference_orbit (hd : 0 < d) (F : Mat d → ℝ) (hf : Continuous F)
    (hc : ConvexOn ℝ univ F) {X : Mat d} (hX : X.IsHermitian)
    (hx : X.trace = 0) (hop : ‖X‖ ≤ √d/100) {g : MatE d} (hg : g ∈ referenceSet d) :
    orbit F X ≤ orbit F (centeredGOE g) :=
  bounded_orbit F hf hc hX (centered_hermitian _) hx (trace_centerSpectrum hd _)
    (by positivity) (reference_operator hd hg) (reference_mass hd hg) hop

/-! ## Averaging the reference comparison -/

theorem orbit_le_gaussian (hd : 1000000 ≤ d) {F : Mat d → ℝ} (hf : Continuous F)
    (hc : ConvexOn ℝ univ F) (hn : ∀ A, 0 ≤ F A)
    (hi : Integrable (fun g => F (centeredGOE g)) (stdGaussian (MatE d)))
    {X : Mat d} (hX : X.IsHermitian) (hx : X.trace = 0) (hop : ‖X‖ ≤ √d/100) :
    orbit F X ≤ 2*(∫ g, F (centeredGOE g) ∂stdGaussian (MatE d)) := by
  obtain ⟨hj,he⟩ := (centeredGOE_invariant d).orbit_mean centeredGOE_continuous.measurable hf hi
  have hn' (Y : Mat d) : 0 ≤ orbit F Y := integral_nonneg fun _ => hn _
  have hu := (integrable_const (μ := stdGaussian (MatE d)) (orbit F X)).indicator
    (measurableSet_referenceSet d)
  have h := integral_mono hu hj fun g => show _ ≤ orbit F (centeredGOE g) from by
    by_cases hg : g ∈ referenceSet d
    · rw [indicator_of_mem hg]
      exact reference_orbit (by omega) F hf hc hX hx hop hg
    rw [indicator_of_notMem hg]
    exact hn' _
  rw [integral_indicator_const _ (measurableSet_referenceSet d),smul_eq_mul,he] at h
  linarith only [h,mul_le_mul_of_nonneg_right (reference_probability hd) (hn' X)]

/-- Comparison for a random matrix with invariant law. Measurability
of eigenvectors, independence from Gaussian probes, and continuity of the
spectral map are unnecessary.
Paper: Successive sections, Section 2, directional estimate in (4). -/
theorem invariant_convex_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hd : 1000000 ≤ d) {F : Mat d → ℝ} (hf : Continuous F)
    (hc : ConvexOn ℝ univ F) (hn : ∀ A, 0 ≤ F A)
    (hi : Integrable (fun g => F (centeredGOE g)) (stdGaussian (MatE d)))
    {X : Ω → Mat d} (hx : Measurable X) (hv : Invariant μ X)
    (hj : Integrable (fun z => F (X z)) μ)
    (hb : ∀ z, (X z).IsHermitian ∧ (X z).trace = 0 ∧ ‖X z‖ ≤ √d/100) :
    (∫ z, F (X z) ∂μ) ≤ 2*(∫ g, F (centeredGOE g) ∂stdGaussian (MatE d)) := by
  obtain ⟨hu,he⟩ := hv.orbit_mean hx hf hj
  rw [← he]
  refine (integral_mono hu (integrable_const _) (fun z =>
    orbit_le_gaussian hd hf hc hn hi (hb z).1 (hb z).2.1 (hb z).2.2)).trans_eq ?_
  simp

end Spectral
end EllipsoidFitting.CriticalCLT
