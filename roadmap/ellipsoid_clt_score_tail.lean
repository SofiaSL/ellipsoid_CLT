import roadmap.ellipsoid_clt_score_mean
import roadmap.ellipsoid_clt_support_concentration

/-!
# Two-sided concentration at a deterministic regular direction
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral SupportAlignment Separator.Soft
open private Separator.Soft.flatten Separator.Soft.flatten_law from roadmap.ellipsoid_clt_separator_concentration
open private Spectral.extended_tail Spectral.shift_change from roadmap.ellipsoid_clt_support_extension
open private Spectral.design_cost from roadmap.ellipsoid_clt_support_concentration
variable {d m : ℕ} {w : Fin m → ℝ} {T : Set (MatE d)} {W : ℝ}

private theorem two_tails {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {K : Set (Fin n → ℝ)} (h : Large d)
    (hi : Integrable F (stdGaussianPi n)) (hK : MeasurableSet K) (hz : 0 ∈ K)
    (hf : ∀ x ∈ K, ∀ y ∈ K, |F x - F y| ≤ 1 * √(∑ k, (x k - y k)^2))
    (hF : ∀ x, |F x - F 0| ≤ chiSq n x)
    (hn : (n:ℝ) * (n+2) ≤ (d:ℝ)^8) (hp : (stdGaussianPi n).real Kᶜ ≤ 1/(d:ℝ)^8) :
    (stdGaussianPi n).real {x | log d+3 < |F x - ∫ y, F y ∂stdGaussianPi n|} ≤ 3/(d:ℝ) := by
  have hd := h.hd
  have hb := Spectral.extended_tail zero_lt_one le_rfl h.pos.le hi hK hz hf hF (by positivity) hn hp
  have hn' (x) (hx : x ∈ K) (y) (hy : y ∈ K) : |-F x - -F y| ≤ 1 * √(∑ k, (x k - y k)^2) := by
    rw [neg_sub_neg,abs_sub_comm]; exact hf x hx y hy
  have hn'' (x) : |-F x - -F 0| ≤ chiSq n x := by
    rw [neg_sub_neg,abs_sub_comm]; exact hF x
  have ha := Spectral.extended_tail zero_lt_one le_rfl h.pos.le hi.neg hK hz hn' hn'' (by positivity) hn hp
  simp only [Pi.neg_apply,integral_neg] at ha
  have h1 : exp (-log d ^2/(2*1^2)) ≤ 1/(d:ℝ) := by
    rw [one_div,← exp_log (by positivity : 0 < (d:ℝ)),← exp_neg,log_exp,exp_le_exp]
    nlinarith only [h.big]
  have h2 : 1/(d:ℝ)^8 ≤ 1/(d:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (by exact_mod_cast hd) (by decide))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hp.trans h2)
      ((measureReal_union_le _ _).trans (add_le_add (hb.trans h1) (ha.trans h1)))).trans_eq (by ring)))
  intro x hx
  by_cases hxK : x ∈ K
  · refine Or.inr ?_
    change log d+3 < |F x - ∫ y, F y ∂stdGaussianPi n| at hx
    rcases lt_abs.mp hx with h'|h'
    · exact Or.inr ⟨hxK,by linarith only [h']⟩
    · exact Or.inl ⟨hxK,by linarith only [h']⟩
  exact Or.inl hxK

private theorem Large.dof (h : Large d) (hm : m = lastBlockSize d) :
    ((m*d:ℕ):ℝ) * ((m*d:ℕ)+2) ≤ (d:ℝ)^8 := by
  have h0 : (3:ℝ) ≤ d := by exact_mod_cast le_trans (by decide : 3 ≤ 10000) h.dim
  have h1 : 1 ≤ (d:ℝ) := by linarith
  have h2 : (m:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hm.le.trans h.hm
  have h3 : (m:ℝ)*d ≤ (d:ℝ)^3 := by rw [pow_succ]; gcongr
  have h4 : (m:ℝ)*d+2 ≤ (d:ℝ)^4 := by
    linarith only [h3,one_le_pow₀ (n:=3) h1,mul_le_mul_of_nonneg_left h0
      (show 0 ≤ (d:ℝ)^3 by positivity)]
  push_cast
  exact (mul_le_mul (h3.trans (pow_le_pow_right₀ h1 (by decide : 3 ≤ (4:ℕ)))) h4
    (by positivity) (by positivity)).trans_eq (by ring)

private theorem slope_small (h : Large d) (hm : m = lastBlockSize d) :
    slopeBound (univ : Finset (Fin m)) (radius d) d ≤ 1 := by
  have hd := h.hd
  have hp := h.pos
  have he : 10 * log d^500 ≤ log d^3000 := by
    have hu : 10 ≤ log d^2500 := by
      linarith only [h.big,le_self_pow₀ h.one (show (2500:ℕ) ≠ 0 by decide)]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by rw [← pow_add])
  rw [slopeBound,card_univ,Fintype.card_fin,hm,radius]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.root (by norm_num : (0:ℝ) ≤ 10)) (by positivity))
    (by positivity : 0 ≤ (log d^3000)⁻¹)).trans ?_
  rw [show 10*(√d*log d^500)/√d = 10*log d^500 by field_simp,← div_eq_mul_inv,
    div_le_one (by positivity)]
  exact he

theorem fixed_tail (h : Large d) (hm : m = lastBlockSize d) (hw : Regular d w)
    (ht : ∀ v ∈ T, ‖v‖ ≤ radius d) (hz : 0 ∈ T) :
    (pilotLawMeasure d m).real
      {z | log d+3 < |support T (sampleMatrix w 1 z) - rawWidth T w|} ≤ 3/(d:ℝ) := by
  let e := Separator.Soft.flatten m d
  let F (z : Cloud d m) := support T (sampleMatrix w 1 z)
  let K := {z : Cloud d m | designGood univ z}
  have hT : ∀ v ∈ T, ‖v‖ ≤ 1 := fun v hv => (ht v hv).trans h.r1
  have he : MeasurePreserving e (stdGaussianPi (m*d)) (pilotLawMeasure d m) := Separator.Soft.flatten_law _ _
  have hk : MeasurableSet K := (designGood_closed _).measurableSet
  have hh : (stdGaussianPi (m*d)).real (e ⁻¹' K)ᶜ ≤ 1/(d:ℝ)^8 := by
    rw [← Set.preimage_compl,he.measureReal_preimage hk.compl.nullMeasurableSet]
    refine (design_tail h.hd univ).trans (Spectral.design_cost
      (by exact_mod_cast le_trans (by decide : 3 ≤ 10000) h.dim) ?_)
    rw [card_univ,Fintype.card_fin,hm]
    exact_mod_cast h.many
  have hi : Integrable (F ∘ e) (stdGaussianPi (m*d)) := by
    apply he.integrable_comp_of_integrable
    simpa only [zero_add] using shift_int hT hz w 1 0
  have hd := h.hd
  have hl (i) : |w i| ≤ 1/√d := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    have hu := (hw.flat i).trans (h.scales.flat.trans (by norm_num : (1:ℝ)/8 ≤ 1))
    rwa [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hu
  have hg (x) : |(F ∘ e) x - (F ∘ e) 0| ≤ chiSq (m*d) x := by
    have hu (i) := (hl i).trans (div_le_one_of_le₀
      (Real.one_le_sqrt.mpr (by exact_mod_cast hd)) (by positivity))
    have hx := Spectral.shift_change hT hz hu 1 0 (e x)
    rw [zero_add,zero_add] at hx
    refine hx.trans_eq ?_
    unfold radiusSq chiSq
    rw [← Fintype.sum_prod_type',← Equiv.sum_comp finProdFinEquiv]
    rfl
  have hf : ∀ x ∈ e ⁻¹' K, ∀ y ∈ e ⁻¹' K, |(F ∘ e) x - (F ∘ e) y| ≤
      1 * √(∑ k, (x k - y k)^2) := by
    intro x hx y hy
    have hh := shift_lip hT hz ht hl (s:=univ) (by simp) 1 0 (x:=e x) (y:=e y)
      (designGood.masked hx w) (designGood.masked hy w)
    rw [zero_add,zero_add] at hh
    refine hh.trans (mul_le_mul (slope_small h hm) (le_of_eq ?_) (by positivity) zero_le_one)
    rw [← Fintype.sum_prod_type',← Equiv.sum_comp finProdFinEquiv]
    rfl
  have hu := two_tails h hi (hk.preimage he.measurable) (designGood_empty _) hf hg (h.dof hm) hh
  simp only [Function.comp_apply] at hu
  rw [he.integral_comp' F] at hu
  rw [Measure.real,← he.map_eq,MeasurableEquiv.map_apply]
  exact hu

attribute [local irreducible] tol in
theorem fixed_width (h : Large d) (hm : m = lastBlockSize d) (hw : Regular d w)
    (ht : ∀ v ∈ T, ‖v‖ ≤ radius d) (hz : 0 ∈ T)
    (hW : W ≤ 2*√(lastBlockSize d)) (hB : Width T W) :
    (pilotLawMeasure d m).real
      {z | 11*tol d < |support T (sampleMatrix w 1 z)-W|} ≤ 3/(d:ℝ) := by
  have he : log d+3 ≤ tol d := by nlinarith only [h.tol,h.big]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (fixed_tail h hm hw ht hz)
  intro z hz'
  change 11*tol d < |support T (sampleMatrix w 1 z)-W| at hz'
  change log d + 3 < |support T (sampleMatrix w 1 z) - rawWidth T w|
  linarith only [abs_sub_le (support T (sampleMatrix w 1 z)) (rawWidth T w) W,
    mean_width h hm hw ht hz hW hB,he,hz']

end EllipsoidFitting.CriticalCLT.Offset.Score
