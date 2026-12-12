import roadmap.ellipsoid_clt_row_length

/-!
# Width of a section under rank-one translations

The length of a cone projection changes by at most the length of
the shift. Combining Gaussian projection concentration with the
chi-square bound on the fresh row gives the width estimates uniformly
up to the pilot cutoff.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace EllipsoidFitting.CriticalCLT
open TighterWindow RowVariation
namespace PilotWidth

variable {d : ℕ}

private theorem rowVector_bound (hd : 4 ≤ (d:ℝ)) (g : Fin d → ℝ)
    (hg : radiusSq g ≤ 2*d) : ‖rowVector g‖ ≤ 2 := by
  have hD : 0 < (d:ℝ) := by linarith
  have hr : 0 ≤ radiusSq g := by unfold radiusSq; positivity
  let c := 1 - 4/(d:ℝ)
  have hc : 0 ≤ c := by
    unfold c
    rw [sub_nonneg,div_le_iff₀ hD,one_mul]
    exact hd
  have hc' : c ≤ 1 := sub_le_self _ (by positivity)
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2),rowVector,norm_sq_ofMat,
    pilotRowDirection_sq,div_le_iff₀ (by positivity)]
  change (radiusSq g)^2 - 2*c*radiusSq g + (d:ℝ)*c^2 ≤ _
  nlinarith [pow_le_pow_left₀ hr hg 2, mul_nonneg hc hr,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hc' 2) hD.le]

private theorem rowVector_tail (hd : 4 ≤ d) :
    (standardPointLaw d).real {g | 2 < ‖rowVector g‖} ≤ Real.exp (-((d:ℝ)/16)) := by
  have hD : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := by linarith
  have h := Roadmap.chi_sum_upper_tail d (by omega) d hd'.le (by linarith)
  rw [show (d:ℝ)^2/(16*d) = (d:ℝ)/16 by field_simp] at h
  refine (measureReal_mono ?_).trans h
  intro g hg
  have hh : 2*(d:ℝ) < radiusSq g := lt_of_not_ge fun hu => not_lt.mpr (rowVector_bound hD g hu) hg
  change (d:ℝ) ≤ ∑ i, (g i ^ 2 -1)
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  unfold radiusSq at hh
  linarith

variable (K : SectionCone (MatE d))

def lengthWindow := {x | |‖K.proj x‖-√K.dimension| ≤ √K.dimension/4}

theorem measurableSet_lengthWindow : MeasurableSet (lengthWindow K) :=
  measurableSet_le (K.continuous_proj.norm.measurable.sub_const _).abs measurable_const

private theorem shift_length_movement (p : ProbePair d) (t : ℝ) :
    |‖K.proj (shift t p)‖ - ‖K.proj p.2‖| ≤ |t| * ‖rowVector p.1‖ := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  simpa only [shift,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,one_mul,
    NNReal.coe_one] using K.proj_lipschitz.norm_sub_le (shift t p) p.2

private theorem shift_budget {D p δ : ℝ} (hd : 1 ≤ D) (hp : 16 ≤ p)
    (hl : D*p^126 ≤ δ) :
    p+10 + 2*(p/(√δ/D)) ≤ √δ/4 := by
  have hD : 0 < D := by linarith
  have hp' : 1 ≤ p := by linarith
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hl
  have h4 : D*p^4 ≤ δ := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hp' (by decide : 4 ≤ (126:ℕ))) hD.le).trans hl
  have hs : p^2 ≤ √δ := by
    rw [Real.le_sqrt (sq_nonneg _) hδ.le,← pow_mul]
    exact (le_mul_of_one_le_left (by positivity) hd).trans h4
  have he : 16*p ≤ p^4 := by
    refine (mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ p)).trans ?_
    rw [← sq]; exact pow_le_pow_right₀ hp' (by decide)
  have ht : p/(√δ/D) ≤ √δ/16 := by
    rw [div_div_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),← sq,Real.sq_sqrt hδ.le]
    linarith only [h4,mul_le_mul_of_nonneg_left he hD.le]
  nlinarith

theorem shifted_length_tail (hd : 4 ≤ d) (hp : 16 ≤ log d)
    (hl : (d:ℝ)*log d ^ 126 ≤ K.dimension) {t : ℝ} (ht : |t| ≤ cutoffTime K) :
    shiftedException t (lengthWindow K) ≤
      Real.exp (-((d:ℝ)/16)) + 2*Real.exp (-(log d ^ 2/8)) := by
  let A := {g : Fin d → ℝ | 2 < ‖rowVector g‖}
  let B := {x | log d + 10 ≤ |‖K.proj x‖ - √K.dimension|}
  have hu : log d+10 + 2*cutoffTime K ≤ √K.dimension/4 :=
    shift_budget (by exact_mod_cast (show 1 ≤ d by omega)) hp hl
  have hs : {p | shift t p ∉ lengthWindow K} ⊆ (A ×ˢ univ) ∪ (univ ×ˢ B) := by
    intro p hp'
    by_cases h1 : p.1 ∈ A
    · exact Or.inl ⟨h1,mem_univ _⟩
    by_cases h2 : p.2 ∈ B
    · exact Or.inr ⟨mem_univ _,h2⟩
    have h3 := shift_length_movement K p t
    have h4 : |t| * ‖rowVector p.1‖ ≤ cutoffTime K * 2 :=
      mul_le_mul ht (le_of_not_gt h1) (norm_nonneg _) ((abs_nonneg _).trans ht)
    have h5 : |‖K.proj p.2‖-√K.dimension| < log d+10 := not_le.mp h2
    exact False.elim (hp' ((abs_sub_le _ ‖K.proj p.2‖ _).trans (by linarith)))
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  simp only [pairLaw,Measure.real,Measure.prod_prod,measure_univ,mul_one,one_mul]
  exact add_le_add (rowVector_tail hd) (K.projection_length_tail (by linarith))

/-! ## Operator bound inherited from the cap -/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem norm_eigenvalues {A : Mat d} (h : A.IsHermitian) :
    ‖A‖ = ‖h.eigenvalues‖ := by
  have hu : (eigU h)ᵀ = ((star h.eigenvectorUnitary : Matrix.unitaryGroup (Fin d) ℝ) : Mat d) := by
    simp [eigU,star_eq_conjTranspose]
  conv_lhs => rw [eq_specMat_eigenvalues h]
  rw [specMat,hu,CStarRing.norm_mul_coe_unitary,eigU,CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]

private theorem op_cap {A : Mat d} (ha : A.PosSemidef)
    (hb : ((10*A.trace) • (1:Mat d) - (d:ℝ) • A).PosSemidef) :
    (d:ℝ)*‖A‖ ≤ 10*A.trace := by
  let B := (d:ℝ) • A
  have hB : B.PosSemidef := ha.smul (Nat.cast_nonneg d)
  rw [← Real.norm_of_nonneg (Nat.cast_nonneg d),← norm_smul]
  change ‖B‖ ≤ _
  have hn := ha.trace_nonneg
  rw [norm_eigenvalues hB.1,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨h1,h2⟩ := eigenvalue_eq_quad hB.1 i
  have ht := hB.dotProduct_mulVec_nonneg ⇑(hB.1.eigenvectorBasis i)
  rw [Real.norm_eq_abs,h1, abs_of_nonneg (by simpa using ht)]
  change ((10*A.trace) • (1:Mat d)-B).PosSemidef at hb
  have hh' := hb.dotProduct_mulVec_nonneg ⇑(hB.1.eigenvectorBasis i)
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec,dotProduct_sub,
    dotProduct_smul, smul_eq_mul,h2,mul_one] at hh'
  exact sub_nonneg.mp hh'

theorem prefix_endpoint_op {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) (x : MatE d)
    (hn : 0 < ‖(prefixCone v l).proj x‖) :
    ‖endpointMatrix (prefixCone v l) x‖ ≤ 10*√d := by
  let K := prefixCone v l
  have h := (mem_prefixCone v l _).mp (K.proj_mem x)
  have ho := op_cap h.1 h.2.1
  have ht := trace_sq_le_frob (toMat (K.proj x))
  rw [← norm_sq_ofMat,ofMat_toMat] at ht
  have hc : (toMat (K.proj x)).trace ≤ √d * ‖K.proj x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ht
  rw [endpointMatrix,norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ hn]
  change (d:ℝ)*‖toMat (K.proj x)‖ ≤ 10*√d*‖K.proj x‖
  linarith only [ho,hc]

/-! ## Only deterministic matrix tests remain on typical probes -/

def ProbeTraces (x : MatE d) : Prop :=
  let X := endpointMatrix K x
  let G := symPart (toMat x)
  let p := log d
  let T := cutoffTime K
  (∀ σ : ℝ, σ^2 = 1 → EndpointBounds X G (σ*T) (σ*(p/2)) p) ∧
    ∀ t ∈ Ioc (0:ℝ) T, ∀ σ : ℝ, σ^2 = 1 → SegmentData X G t p (segmentScale K) σ

/-- Matrix trace estimates on a high-probability set under the shifted
probe laws. Projection lengths outside their typical range are free. -/
def ShiftedTraces : Prop :=
  ∃ D : Set (MatE d), MeasurableSet D ∧
    (∀ t ∈ Icc (0:ℝ) (cutoffTime K),
      shiftedException t D + shiftedException (-t) D ≤ 1/(4*(d:ℝ)^8)) ∧
    ∀ x ∈ D, x ∈ lengthWindow K → ProbeTraces K x

private theorem length_probability {D : ℝ} (hd : 24 ≤ D) (hp : 32000 ≤ log D)
    (hl : log D ^ 2 ≤ D) :
    Real.exp (-(D/16)) + 2*Real.exp (-(log D ^ 2/8)) ≤ 1/(8*D^8) := by
  have hD : 0 < D := by linarith
  have h : Real.exp (-(D/16)) ≤ 1/D^9 := by
    rw [one_div,← Real.exp_log (show 0 < D^9 by positivity),← Real.exp_neg,
      Real.log_pow,Real.exp_le_exp]
    norm_num
    nlinarith
  have h2 : Real.exp (-(log D ^ 2/8)) ≤ 1/D^9 := by
    rw [one_div,← Real.exp_log (show 0 < D^9 by positivity),← Real.exp_neg,
      Real.log_pow,Real.exp_le_exp]
    norm_num
    nlinarith
  refine (add_le_add h (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans ?_
  field_simp
  linarith

private theorem intersection_le (t : ℝ) (A B : Set (MatE d)) :
    shiftedException t (A ∩ B) ≤ shiftedException t A + shiftedException t B := by
  unfold shiftedException
  exact (measureReal_mono (μ := pairLaw d) (s₁ := {p | shift t p ∉ A ∩ B})
    (s₂ := {p | shift t p ∉ A} ∪ {p | shift t p ∉ B}) (by intro p; simp;tauto)).trans
    (measureReal_union_le _ _)

private theorem length_range (hd : 0 < (d:ℝ)) (hp : 0 < log d)
    (hl : 0 < K.dimension) {x : MatE d} (hx : x ∈ lengthWindow K) :
    0 < ‖K.proj x‖ ∧ 3*log d*d/4 ≤ cutoffTime K*‖K.proj x‖ ∧
      probeRadius K x * cutoffTime K ≤ 2*log d := by
  have hδ := Real.sqrt_pos.mpr hl
  change |‖K.proj x‖-√K.dimension| ≤ √K.dimension/4 at hx
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  refine ⟨by linarith,?_,?_⟩
  · unfold cutoffTime
    field_simp
    linarith
  · unfold probeRadius cutoffTime
    field_simp
    linarith

open private PilotWidth.cutoff_size from roadmap.ellipsoid_clt_row_typical
open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail

theorem typicalProbes_of_traces {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 24 ≤ d) (hp : 32000 ≤ log d) (hl : (d:ℝ)*log d ^ 126 ≤ (prefixCone v l).dimension)
    (h : ShiftedTraces (prefixCone v l)) : TypicalProbes (prefixCone v l) := by
  let C := prefixCone v l
  have hd' : 24 ≤ (d:ℝ) := by exact_mod_cast hd
  have hD : 0 < (d:ℝ) := by linarith
  have hp' : 0 < log d := by linarith
  have hδ : 0 < C.dimension := lt_of_lt_of_le (by positivity) hl
  have hdp := (PilotWidth.cutoff_size (by linarith : 1 ≤ (d:ℝ)) (by linarith : 4 ≤ log d)
    hl (PilotWidth.dim_bound C)).1
  have hu (t) (ht : |t| ≤ cutoffTime C) :
      shiftedException t (lengthWindow C) ≤ 1/(8*(d:ℝ)^8) :=
    (shifted_length_tail C (by omega) (by linarith) hl ht).trans (length_probability hd' hp hdp)
  obtain ⟨D,hD',hb,he⟩ := h
  refine ⟨D ∩ lengthWindow C,hD'.inter (measurableSet_lengthWindow C),?_,?_⟩
  · intro t ht
    have h1 := hu t (by rw [abs_of_nonneg ht.1];exact ht.2)
    have h2 := hu (-t) (by rw [abs_neg,abs_of_nonneg ht.1];exact ht.2)
    refine (add_le_add (intersection_le _ _ _) (intersection_le _ _ _)).trans ?_
    have heq : 1/(2*(d:ℝ)^8) = 1/(4*(d:ℝ)^8) + 1/(8*(d:ℝ)^8) + 1/(8*(d:ℝ)^8) := by field_simp;ring
    linarith only [h1,h2,hb t ht,heq]
  intro x hx
  obtain ⟨hn,h1,h2⟩ := length_range C hD hp' hδ hx.2
  obtain ⟨h3,h4⟩ := he x hx.1 hx.2
  exact ⟨⟨hn,h1,h3 1 (by norm_num)⟩,⟨hn,h1,h3 (-1) (by norm_num)⟩,h2,
    ⟨hn,prefix_endpoint_op v l x hn,fun t ht =>
      ⟨h4 t ht 1 (by norm_num),h4 t ht (-1) (by norm_num)⟩⟩⟩

open Filter

/-- Reduction of both truncated row estimates to the shifted trace
tests, with the length and operator bounds proved above.
Paper: Successive sections, Section 4, equation (7). -/
theorem truncatedEstimate_of_traces {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (ht : ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), ∀ v : Fin (m d) → Fin d → ℝ,
      |offset l v| ≤ band d → ShiftedTraces (prefixCone v l)) :
    TruncatedEstimate m := by
  apply truncatedEstimate_of_typical hm
  filter_upwards [ht,width_lower hm,eventually_ge_atTop 24,
    log_atTop.eventually_ge_atTop 32000] with d ht' hw hd hp
  intro l hl v hv
  exact typicalProbes_of_traces v l hd hp (hw l hl v hv).2 (ht' l hl v hv)

end PilotWidth
end EllipsoidFitting.CriticalCLT
