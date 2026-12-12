import roadmap.ellipsoid_clt_score_weights

/-!
# The last-block support estimate at a common reference direction

Uniformly for deterministic narrow translated sets, the support in
the direction formed by the reference errors is close to the corrected
Gaussian width times the square root of the block size.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d m : ℕ} {S : MatE d} {T : Set (MatE d)} {W : ℝ} {u : Fin m → ℝ}

theorem sections_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν] {S : Set (X × Y)} (hm : MeasurableSet S)
    {E : Set X} {a b : ℝ} (hb : 0 ≤ b) (he : μ.real E ≤ a)
    (h : ∀ x ∉ E, ν.real (Prod.mk x ⁻¹' S) ≤ b) :
    (μ.prod ν).real S ≤ a+b := by
  let U := toMeasurable μ E
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  let f := S.indicator (1 : X × Y → ℝ)
  have hi : Integrable f (μ.prod ν) := (integrable_const _).indicator hm
  let g := U.indicator (1 : X → ℝ)
  have hg : Integrable g μ := (integrable_const _).indicator hU
  have hu : (∫ x, g x ∂μ) ≤ a := by
    unfold g U
    rw [integral_indicator_one hU,Measure.real_def,measure_toMeasurable]
    exact he
  have hp (x : X) : (∫ y, f (x,y) ∂ν) ≤ g x + b := by
    have hx : (∫ y, f (x,y) ∂ν) = ν.real (Prod.mk x ⁻¹' S) :=
      integral_indicator_one (hm.preimage (measurable_const.prodMk measurable_id))
    rw [hx]
    by_cases hu : x ∈ U
    · rw [show g x = 1 from Set.indicator_of_mem hu _]
      exact measureReal_le_one.trans (le_add_of_nonneg_right hb)
    rw [show g x = 0 from Set.indicator_of_notMem hu _,zero_add]
    exact h x (fun hx => hu (subset_toMeasurable μ E hx))
  rw [← integral_indicator_one hm,integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hg.add (integrable_const b)) hp).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hg (integrable_const b),integral_const,probReal_univ,one_smul]
  exact add_le_add_left hu _

theorem independent_eq (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T) (hu : 0 < size u)
    (z : Cloud d m) :
    independent T (u,z) = size u * support T (sampleMatrix (direction u) 1 z) := by
  unfold independent
  rw [← support_scale hT hz _ hu.le]
  apply congrArg (support T)
  simp only [sampleMatrix,smul_sum,smul_smul,Pi.neg_apply,direction]
  exact sum_congr rfl fun i _ => by rw [← mul_div_assoc,mul_div_cancel₀ _ hu.ne']

attribute [local irreducible] tol in
private theorem root_tol (h : Large d) :
    √(lastBlockSize d)*tol d ≤ (d:ℝ)/log d := by
  have hp := h.pos
  refine (mul_le_mul_of_nonneg_right h.root (le_of_lt h.tol')).trans_eq ?_
  simp only [tol]
  rw [pow_succ _ 500]
  field_simp
  rw [sq_sqrt (by positivity)]

attribute [local irreducible] tol size slack
theorem rescale (h : Large d) (hm : m = lastBlockSize d) (hu : Good d u)
    (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T)
    (hw : 0 ≤ W) (hW : W ≤ 2*√(lastBlockSize d))
    {z : Cloud d m} (he : |support T (sampleMatrix (direction u) 1 z)-W| ≤ 11*tol d) :
    |independent T (u,z)-√(lastBlockSize d)*W| ≤ 24*d/log d := by
  obtain ⟨_,_,hb,ha⟩ := size_bounds h hm hu
  let V := support T (sampleMatrix (direction u) 1 z)
  have hs := size_pos h hm hu
  have h1 : |size u*(V-W)| ≤ 22*((d:ℝ)/log d) := by
    rw [abs_mul,abs_of_pos hs]
    refine (mul_le_mul hb he (abs_nonneg _) (by positivity)).trans ?_
    linarith only [root_tol h]
  have h2 : |(size u - √(lastBlockSize d))*W| ≤ 2*((d:ℝ)/log d) := by
    rw [abs_mul,abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left hW (abs_nonneg _)).trans ?_
    linarith only [ha,h.slack_log]
  rw [independent_eq hT hz hs]
  change |size u*V - √(lastBlockSize d)*W| ≤ _
  rw [show size u*V - √(lastBlockSize d)*W =
    size u*(V-W)+(size u - √(lastBlockSize d))*W by ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem independent_tail (h : Large d) (hm : m = lastBlockSize d)
    (ht : ∀ v ∈ T, ‖v‖ ≤ radius d) (hz : 0 ∈ T)
    (hw : 0 ≤ W) (hW : W ≤ 2*√(lastBlockSize d)) (hB : Width T W) :
    (joint d m).real {p | 24*d/log d < |independent T p-√(lastBlockSize d)*W|} ≤ 7/log d := by
  have hT : ∀ v ∈ T, ‖v‖ ≤ 1 := fun v hv => (ht v hv).trans h.r1
  have hi := (independent_cont hT hz m).measurable
  have h1 : 3/(d:ℝ) ≤ 3/log d := div_le_div_of_nonneg_left (by norm_num) h.pos (h.ld.trans h.sd)
  refine le_trans ?_ ((add_le_add le_rfl h1).trans_eq (by ring : 4/log d + 3/log d = 7/log d))
  refine sections_bound (measurableSet_lt measurable_const
    (hi.sub measurable_const).abs) (by positivity) (good_tail h hm) fun u hu => ?_
  have hu' : Good d u := by_contra hu
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (fixed_width h hm (regular h hm hu') ht hz hW hB)
  intro z hz'
  exact lt_of_not_ge fun hn => (not_lt_of_ge (rescale h hm hu' hT hz hw hW hn)) hz'

def cost (ε : ℝ) := 7 + 30000000/ε

theorem cost_pos {ε : ℝ} (he : 0 < ε) : 0 < cost ε := by unfold cost; positivity

private theorem interpolation_cost (h : Large d) (hm : m = lastBlockSize d) :
    2*radius d*(13000000*m) ≤ 26000000*(d:ℝ)/log d := by
  have hp := h.pos
  rw [hm,radius]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.upper
    (by norm_num : (0:ℝ) ≤ 13000000)) (by positivity : 0 ≤ 2*(log d^3000)⁻¹)).trans ?_
  have hd := h.hd
  field_simp
  linarith only [one_le_pow₀ (n:=1999) h.one]

attribute [local irreducible] radius in
/-- Uniform support estimate for a fixed narrow translated section.
Paper: A test for failure on a deficit in the last block, equation (2). -/
theorem support_tail (h : Large d) (hm : m = lastBlockSize d) (hs : Reference S)
    (ht : ∀ v ∈ T, ‖v‖ ≤ radius d) (hz : 0 ∈ T)
    (hw : 0 ≤ W) (hW : W ≤ 2*√(lastBlockSize d)) (hB : Width T W)
    {ε : ℝ} (he : 0 < ε) :
    (pilotLawMeasure d m).real
      {z | ε*d < |dependent T S z-√(lastBlockSize d)*W|} ≤ cost ε/log d := by
  have hd := h.hd
  have hp := h.pos
  have h1 : 20*d ≤ m := hm.symm ▸ (Nat.mul_le_mul_right _ (by decide : 20 ≤ 100)).trans h.many
  have hi := independent_tail h hm ht hz hw hW hB
  have hh := transfer hd h1 hs (le_of_lt h.r0) h.r1 ht hz (by positivity : 0 ≤ ε*d)
    (by positivity : 0 ≤ 24*d/log d) (√(lastBlockSize d)*W)
  refine le_of_mul_le_mul_right (hh.trans ((add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hi (by positivity))) (interpolation_cost h hm)).trans ?_))
    (by positivity : 0 < ε*d)
  unfold cost
  field_simp
  linarith only [he]

end EllipsoidFitting.CriticalCLT.Offset.Score
