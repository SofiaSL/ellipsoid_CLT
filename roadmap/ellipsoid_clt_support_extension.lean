import roadmap.ellipsoid_clt_support_lipschitz
import roadmap.ellipsoid_clt_separator_concentration
import tighter.small_ball_hybrid_conc

/-!
# Concentration for the shifted support over the light rows

A real Lipschitz extension leaves the support unchanged on the common
operator norm event. A crude second moment makes the change of mean at
most three, uniformly over the frozen matrix.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Matrix Filter Finset WithLp
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow TighterWindow.Concentration
open private flatten flatten_law from roadmap.ellipsoid_clt_separator_concentration

private theorem extend_light {n : ℕ} {F : (Fin n → ℝ) → ℝ} {L : ℝ}
    {K : Set (Fin n → ℝ)} (hL : 0 < L)
    (hf : ∀ x ∈ K, ∀ y ∈ K, |F x - F y| ≤ L * √(∑ k, (x k - y k)^2)) :
    ∃ G : (Fin n → ℝ) → ℝ, EuclidLip G L ∧ ∀ x ∈ K, G x = F x := by
  let Y := EuclideanSpace ℝ (Fin n)
  let f (x : Y) := F (ofLp x)
  let s := {x : Y | ofLp x ∈ K}
  have h : LipschitzOnWith (Real.toNNReal L) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hL.le,Real.dist_eq]
    have hd := Hybrid.Conc.dist_toLp_eq (ofLp x) (ofLp y)
    rw [toLp_ofLp,toLp_ofLp] at hd
    rw [hd]
    exact hf _ hx _ hy
  obtain ⟨g,hg,he⟩ := h.extend_real
  refine ⟨fun x => g (toLp 2 x),fun x y => ?_,fun x hx => (he (show toLp 2 x ∈ s from hx)).symm⟩
  have hu := hg.dist_le_mul (toLp 2 x) (toLp 2 y)
  rwa [Real.coe_toNNReal _ hL.le,Real.dist_eq,Hybrid.Conc.dist_toLp_eq] at hu

private theorem extension_cost {n : ℕ} {F G : (Fin n → ℝ) → ℝ} {L D : ℝ}
    {K : Set (Fin n → ℝ)} (hL : 0 < L) (hL' : L ≤ 1)
    (hi : Integrable F (stdGaussianPi n)) (hg : EuclidLip G L)
    (hK : MeasurableSet K) (hz : 0 ∈ K) (h : ∀ x ∈ K, G x = F x)
    (hF : ∀ x, |F x - F 0| ≤ chiSq n x)
    (hd : 0 < D) (hn : (n:ℝ) * (n+2) ≤ D) (hp : (stdGaussianPi n).real Kᶜ ≤ 1/D) :
    (∫ x, F x ∂stdGaussianPi n) ≤ (∫ x, G x ∂stdGaussianPi n) + 3 := by
  let μ := stdGaussianPi n
  let e := Kᶜ.indicator (1 : (Fin n → ℝ) → ℝ)
  have he : Integrable e μ := (integrable_const (1:ℝ)).indicator hK.compl
  have h0 (x) : F x - G x ≤ 1 + (chiSq n x)^2 / D + D * e x := by
    by_cases hx : x ∈ K
    · simp only [h x hx,sub_self,e,Set.indicator_of_notMem (show x ∉ Kᶜ from fun hn => hn hx)]
      positivity
    · have hw := hg x 0
      simp only [Pi.zero_apply,sub_zero,h 0 hz] at hw
      have h1 : √(chiSq n x) ≤ chiSq n x + 1 := by
        have hh : 0 ≤ chiSq n x := by unfold chiSq; positivity
        exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hh,sq_nonneg (chiSq n x)]⟩
      have h2 : 2*chiSq n x ≤ (chiSq n x)^2/D + D := by
        rw [div_add' _ _ _ hd.ne',le_div_iff₀ hd]
        nlinarith only [sq_nonneg (chiSq n x-D)]
      have hv := hw.trans ((mul_le_of_le_one_left (sqrt_nonneg _) hL').trans h1)
      rw [show e x = 1 from Set.indicator_of_mem (show x ∈ Kᶜ from hx) _]
      linarith only [h2,(abs_le.mp (hF x)).2,(abs_le.mp hv).1]
  have hiG := integrable_of_euclidLip hL.le hg
  have hq := (integrable_chiSq_pow n 2).div_const D
  have hu := integral_mono (hi.sub hiG)
    (((integrable_const (1:ℝ)).fun_add hq).fun_add (he.const_mul D)) h0
  simp only [Pi.sub_apply] at hu
  rw [integral_sub hi hiG,integral_add ((integrable_const _).fun_add hq) (he.const_mul D),
    integral_add (integrable_const _) hq,integral_div,integral_chiSq_sq,integral_const_mul,
    integral_const,probReal_univ,one_smul] at hu
  have hev : ∫ x, e x ∂μ = μ.real Kᶜ := integral_indicator_one hK.compl
  rw [hev] at hu
  have h2 := mul_le_mul_of_nonneg_left hp hd.le
  rw [mul_one_div,div_self hd.ne'] at h2
  unfold μ at hu
  linarith only [hu,h2,div_le_one_of_le₀ hn hd.le]

private theorem extended_tail {n : ℕ} {F : (Fin n → ℝ) → ℝ} {L D t : ℝ}
    {K : Set (Fin n → ℝ)} (hL : 0 < L) (hL' : L ≤ 1) (ht : 0 ≤ t)
    (hi : Integrable F (stdGaussianPi n)) (hK : MeasurableSet K) (hz : 0 ∈ K)
    (hf : ∀ x ∈ K, ∀ y ∈ K, |F x - F y| ≤ L * √(∑ k, (x k - y k)^2))
    (hF : ∀ x, |F x - F 0| ≤ chiSq n x)
    (hd : 0 < D) (hn : (n:ℝ) * (n+2) ≤ D) (hp : (stdGaussianPi n).real Kᶜ ≤ 1/D) :
    (stdGaussianPi n).real {x | x ∈ K ∧ F x + (t+3) ≤ ∫ y, F y ∂stdGaussianPi n} ≤
      exp (-t^2/(2*L^2)) := by
  obtain ⟨G,hg,he⟩ := extend_light hL hf
  have hu := extension_cost hL hL' hi hg hK hz he hF hd hn hp
  have hn' : EuclidLip (fun x => -G x) L := by
    intro x y
    rw [neg_sub_neg,abs_sub_comm]; exact hg x y
  have h := tis_upper hL hn' t
  rw [integral_neg,max_eq_left ht] at h
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono ?_).trans h)).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)
  rintro x ⟨hx,hv⟩
  change t ≤ -G x - -(∫ y, G y ∂stdGaussianPi n)
  rw [he x hx]
  linarith only [hu,hv]

variable {d m : ℕ} {s : Finset (Fin m)} {w : Fin m → ℝ} {R : ℝ}
    {T : Set (MatE d)} (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T)

private theorem sample_zero (c : ℝ) (x : Fin m → Fin d → ℝ) :
    sampleMatrix w c x - sampleMatrix w c 0 = sampleMatrix w 0 x := by
  unfold sampleMatrix
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [smul_sub]

include hT hz in
private theorem shift_change (hw : ∀ i, |w i| ≤ 1) (c : ℝ) (X : Mat d)
    (x : Fin m → Fin d → ℝ) :
    |support T (X + sampleMatrix w c x) - support T (X + sampleMatrix w c 0)| ≤
      ∑ i, radiusSq (x i) := by
  have h := (supOnE_lipschitz hT ⟨0,hz⟩).dist_le_mul
    (ofMat (X + sampleMatrix w c x)) (ofMat (X + sampleMatrix w c 0))
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul] at h
  have he : ofMat (X + sampleMatrix w c x) - ofMat (X + sampleMatrix w c 0) =
      ofMat (sampleMatrix w 0 x) := by
    rw [← sample_zero c x]
    change ofMat X + ofMat (sampleMatrix w c x) - (ofMat X + ofMat (sampleMatrix w c 0)) = _
    rw [add_sub_add_left_eq_sub]
    rfl
  rw [he] at h
  refine h.trans ((raw_norm w 0 x).trans (sum_le_sum fun i _ => ?_))
  rw [zero_smul,show ofMat (0 : Mat d) = 0 by rfl,norm_zero,add_zero,abs_div,
    abs_of_pos (by positivity : 0 < √(2:ℝ))]
  exact mul_le_of_le_one_left (by unfold radiusSq; positivity)
    (div_le_one_of_le₀ ((hw _).trans (one_le_sqrt.mpr (by norm_num))) (by positivity))

def activeDesign (s : Finset (Fin m)) (w : Fin m → ℝ) (x : Fin m → Fin d → ℝ) :=
  designGood s (mask w x)

include hT hz in
theorem shift_tail (hd : 0 < d) (hb : ∀ B ∈ T, ‖B‖ ≤ R)
    (hw : ∀ i, |w i| ≤ 1/√d) (hws : ∀ i ∉ s, w i = 0)
    (c : ℝ) (X : Mat d) {D t : ℝ} (ht : 0 ≤ t)
    (hL : 0 < slopeBound s R d) (hL' : slopeBound s R d ≤ 1)
    (hD : 0 < D) (hn : ((m*d:ℕ):ℝ) * ((m*d:ℕ)+2) ≤ D)
    (hp : 9^d * exp (-(s.card:ℝ)) ≤ 1/D) :
    (pilotLawMeasure d m).real {x | activeDesign s w x ∧
      support T (X + sampleMatrix w c x) + (t+3) ≤ meanShift T w c X} ≤
      exp (-t^2/(2*(slopeBound s R d)^2)) := by
  let e := flatten m d
  let F (x) := support T (X + sampleMatrix w c x)
  let K := {x | activeDesign (d:=d) s w x}
  have he : MeasurePreserving e (stdGaussianPi (m*d)) (pilotLawMeasure d m) := flatten_law _ _
  have hk : MeasurableSet K := by
    have hm : Continuous (mask (d:=d) w) := by
      refine continuous_pi fun i => ?_
      by_cases h : w i = 0
      · simp only [mask,h,ite_true]; exact continuous_const
      · simp only [mask,ite_eq_right h]; exact continuous_apply _
    exact (designGood_closed s).measurableSet.preimage hm.measurable
  have hh : (stdGaussianPi (m*d)).real (e ⁻¹' K)ᶜ ≤ 1/D := by
    rw [← Set.preimage_compl,he.measureReal_preimage hk.compl.nullMeasurableSet]
    exact (measureReal_mono (s₁ := Kᶜ) (s₂ := {x : Fin m → Fin d → ℝ | ¬ designGood s x}) (fun x h hx => h (designGood.masked hx w)) (measure_ne_top _ _)).trans
      ((design_tail hd s).trans hp)
  have h0 : 0 ∈ e ⁻¹' K := by
    change designGood s (mask w (0 : Fin m → Fin d → ℝ))
    exact (designGood_empty s).masked w
  have hi : Integrable (F ∘ e) (stdGaussianPi (m*d)) :=
    he.integrable_comp_of_integrable (shift_int hT hz w c X)
  have hg (x) : |(F ∘ e) x - (F ∘ e) 0| ≤ chiSq (m*d) x := by
    have hu (i) := (hw i).trans (div_le_one_of_le₀
      (Real.one_le_sqrt.mpr (by exact_mod_cast hd)) (by positivity))
    refine (shift_change hT hz hu c X (e x)).trans_eq ?_
    unfold radiusSq chiSq
    rw [← Fintype.sum_prod_type',← Equiv.sum_comp finProdFinEquiv]
    rfl
  have hl : ∀ x ∈ e ⁻¹' K, ∀ y ∈ e ⁻¹' K, |(F ∘ e) x - (F ∘ e) y| ≤
      slopeBound s R d * √(∑ k, (x k - y k)^2) := by
    intro x hx y hy
    refine (shift_lip hT hz hb hw hws c X (x:=e x) (y:=e y) hx hy).trans_eq ?_
    rw [← Fintype.sum_prod_type',← Equiv.sum_comp finProdFinEquiv]
    rfl
  have hu := extended_tail hL hL' ht hi (hk.preimage he.measurable) h0 hl hg hD hn hh
  simp only [Function.comp_apply] at hu
  rw [he.integral_comp' F] at hu
  rw [Measure.real,← he.map_eq,MeasurableEquiv.map_apply]
  exact hu

end EllipsoidFitting.CriticalCLT.Spectral
