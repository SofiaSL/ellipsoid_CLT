import Ellipsoid.CLT.level_scalar_test
import Ellipsoid.CLT.fourier_frequency
import Ellipsoid.CLT.fourier_tail
import Ellipsoid.CLT.mixed_envelope
import Ellipsoid.CLT.level_model

/-!
# From the full scalar test to a finite rectangle

The full integral is a signed polynomial in the mixed traces. Truncating
the ray and the frequency costs at most a fourth inverse power of the
dimension, uniformly over the good probes.
-/

noncomputable section
open Real Set MeasureTheory
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow RowVariation GOE.Mixed
open PilotWidth (probeRadius endpointMatrix cutoffTime)

variable {d : ℕ} {θ : ℝ} {K : SectionCone (MatE d)} {x : MatE d}

private theorem absorb_gaussian {D a : ℝ} (hd : 0 < D) (hl : 64000 ≤ log D)
    (ha : (log D)^2/16 ≤ a) : D^200 * Real.exp (-a) ≤ 1 / D^6 := by
  rw [one_div,← Real.exp_log (by positivity : 0 < D^6),← Real.exp_neg,
    ← Real.exp_log (by positivity : 0 < D^200),← Real.exp_add,Real.exp_le_exp,
    Real.log_pow,Real.log_pow]
  norm_num
  nlinarith only [ha,hl]

private theorem cut_error (F : ℝ → ℂ) (S : ℂ) (R : ℝ) (hi : Integrable F)
    (hS : (2*(π:ℂ))⁻¹ * (∫ u, F u) = S) :
    ‖(π:ℝ)⁻¹ • (∫ u in Icc (-R) R, F u) - 2 * S‖ =
      ‖(π:ℝ)⁻¹ • ∫ u in (Icc (-R) R)ᶜ, F u‖ := by
  have hh (z : ℂ) : 2 * ((2*(π:ℂ))⁻¹ * z) = (π:ℝ)⁻¹ • z := by
    rw [Complex.real_smul,Complex.ofReal_inv]
    ring
  rw [← hS,hh,← integral_add_compl (measurableSet_Icc (a := -R) (b := R)) hi,smul_add,
    sub_add_cancel_left,norm_neg]

private theorem frequency_error (L : List (ℂ × ℕ × ℕ))
    (hL : ∀ t ∈ L, t.2.1 ≤ 6 ∧ t.2.2 ≤ 6)
    (hC : (L.map (fun t => ‖t.1‖)).sum ≤ (d:ℝ)^200)
    (hd : 1 ≤ (d:ℝ)) (hl : 64000 ≤ log d) {s : ℝ} (hs : 0 ≤ s) :
    let F := fun u => leading s u * testPolynomial L (line u) s / (line u)^2
    ‖(π:ℝ)⁻¹ • (∫ u in Icc (-(log d)) (log d), F u) - 2 * testSeries L s‖ ≤ 1 / (d:ℝ)^6 := by
  intro F
  obtain ⟨hi,hi'⟩ := testPolynomial_integral L s
  rw [cut_error F _ (log d) hi hi']
  exact (testPolynomial_frequency L hL hs hl).trans
    ((mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans
      (by rw [neg_div];exact absorb_gaussian (D := (d:ℝ)) (by linarith) hl le_rfl))

/-- The full scalar excess, in units before dividing by the dimension.
Paper: Which traces can matter near the end, equations (8)–(9). -/
def traceGap (θ : ℝ) (K : SectionCone (MatE d)) (x : MatE d) : ℂ :=
  let p := probeRadius K x
  let V := traceMatrix (symPart (toMat x))
  let M := measured V (traceMatrix (endpointMatrix K x))
  (scalarMain θ p M + scalarRemainder θ p M (ordinary V))/(p:ℂ)^2 - drift θ

private def Matches (θ : ℝ) (K : SectionCone (MatE d)) (x : MatE d)
    (L : List (ℂ × ℕ × ℕ)) : Prop :=
  ∀ s u : ℝ, testPolynomial L (line u) s =
    evenCorrection θ (endpointMatrix K x) (symPart (toMat x)) (s/probeRadius K x) (line u) -
      limitPoly θ s u

private theorem full_trace (h : ContourData K x) {L : List (ℂ × ℕ × ℕ)}
    (he : Matches θ K x L) :
    (∫ s in Ioi (0:ℝ), 2 * testSeries L s) = traceGap θ K x := by
  unfold Matches at he
  obtain ⟨_,_,_,hn,_⟩ := h.parameters
  have hd : 0 < d := by have := h.dpos;omega
  let p := probeRadius K x
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (by unfold p probeRadius; positivity : p ≠ 0)
  let X := endpointMatrix K x
  let G := symPart (toMat x)
  let f := fun s u : ℝ => leading s u * evenCorrection θ X G (s/p) (line u) / (line u)^2
  let g := fun s u : ℝ => leading s u * limitPoly θ s u / (line u)^2
  obtain ⟨hi,hj⟩ := scalar_at_probe_integrable θ K x hd h.symmetric hn
  have ht (s : ℝ) : 2 * testSeries L s =
      2 * ((2*(π:ℂ))⁻¹ * ∫ u, f s u) - angularProfile θ s := by
    rw [← (testPolynomial_integral L s).2]
    have hfg : (fun u => leading s u * testPolynomial L (line u) s / (line u)^2) =
        fun u => f s u - g s u := by
      funext u
      rw [he,mul_sub,sub_div]
    rw [hfg,integral_sub (hi s) (angularProfile_integrable θ s),mul_sub,mul_sub]
    rfl
  simp_rw [ht]
  rw [integral_sub (hj.const_mul 2) (angularProfile_integral θ).1.integrableOn,
    (angularProfile_integral θ).2,integral_const_mul]
  have hm := scalar_at_probe θ K x hd h.symmetric hn
  dsimp only at hm
  unfold traceGap
  dsimp only
  rw [← hm,mul_div_cancel_left₀ _ (pow_ne_zero 2 hp)]

private theorem match_window (L : List (ℂ × ℕ × ℕ)) (he : Matches θ K x L) (s : ℝ) :
    windowMean θ (endpointMatrix K x) (symPart (toMat x)) (s/probeRadius K x) s =
      ((π:ℝ)⁻¹ • (∫ u in Icc (-(log d)) (log d),
        leading s u * testPolynomial L (line u) s / (line u)^2)) / d := by
  unfold Matches at he
  unfold windowMean windowKernel
  simp_rw [he,← mul_div_assoc,div_right_comm _ (d:ℂ) _,integral_div,smul_div_assoc]


private theorem ray_error (L : List (ℂ × ℕ × ℕ)) {b : ℝ}
    (hL : ∀ t ∈ L, t.2.1 ≤ 6 ∧ t.2.2 ≤ 6)
    (hC : (L.map (fun t => ‖t.1‖)).sum ≤ (d:ℝ)^200)
    (hd : 1 ≤ (d:ℝ)) (hl : 64000 ≤ log d) (hb : 3*log d/4 ≤ b) :
    ‖(∫ s in Ioc 0 b, 2 * testSeries L s) - (∫ s in Ioi (0:ℝ), 2 * testSeries L s)‖ ≤
      2 * (1/(d:ℝ)^6) := by
  have hb' : 0 ≤ b := by linarith
  have h1 := (testSeries_int L).mono_set (s := Ioc 0 b) Ioc_subset_Ioi_self
  have h2 := (testSeries_int L).mono_set (Ioi_subset_Ioi hb')
  have hu := setIntegral_union (Ioc_disjoint_Ioi (le_refl b)) measurableSet_Ioi h1 h2
  rw [Ioc_union_Ioi_eq_Ioi hb'] at hu
  rw [integral_const_mul,integral_const_mul,← mul_sub,hu,sub_add_cancel_left,norm_mul,
    norm_neg,Complex.norm_ofNat]
  have ht := testSeries_integral_tail L hL hC (show 1000 ≤ b by linarith)
  rw [neg_div] at ht
  refine mul_le_mul_of_nonneg_left (ht.trans (absorb_gaussian (by linarith) hl ?_)) (by norm_num)
  nlinarith only [hl,hb,pow_le_pow_left₀ (by linarith : 0 ≤ 3*log d/4) hb 2]

private theorem rectangle_error (h : ContourData K x)
    (L : List (ℂ × ℕ × ℕ)) (he : Matches θ K x L)
    (hL : ∀ t ∈ L, t.2.1 ≤ 6 ∧ t.2.2 ≤ 6)
    (hC : (L.map (fun t => ‖t.1‖)).sum ≤ (d:ℝ)^200) :
    ‖scalarGap θ K x - traceGap θ K x / d‖ ≤ 1 / (d:ℝ)^4 := by
  let r := probeRadius K x
  let b := r * cutoffTime K
  let f := fun s => windowMean θ (endpointMatrix K x) (symPart (toMat x)) (s/r) s
  let g := fun s => 2 * testSeries L s
  obtain ⟨_,_,_,_,hb,hu⟩ := h.parameters
  have hl := h.large
  have hd : 4 ≤ (d:ℝ) := by exact_mod_cast h.dpos
  have hD : 1 ≤ (d:ℝ) := by linarith
  have hp : 0 < (d:ℝ) := by linarith
  have hf : IntegrableOn f (Ioc 0 b) := windowMean_int _ _ _ _ _
  have hg : IntegrableOn g (Ioc 0 b) :=
    ((testSeries_int L).mono_set Ioc_subset_Ioi_self).const_mul 2
  have hm (s : ℝ) (hs : s ∈ Ioc 0 b) :
      ‖f s - g s / d‖ ≤ (1/(d:ℝ)^6)/d := by
    unfold f g r
    rw [match_window L he,← sub_div,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (frequency_error L hL hC hD hl hs.1.le) hp.le
  have ht := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hm
  have hb' : 0 ≤ b := by unfold b r;linarith
  rw [integral_sub hf (hg.div_const _),integral_div,volume_real_Ioc,sub_zero,max_eq_left hb'] at ht
  rw [← full_trace h he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((∫ s in Ioc 0 b, g s) / d) _).trans
    ((add_le_add ht (show _ ≤ (2 * (1/(d:ℝ)^6)) / d from ?_)).trans ?_)
  · rw [← sub_div,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (ray_error L hL hC hD hl hb) hp.le
  have h1 : b ≤ 2*(d:ℝ) := hu.trans (by linarith [Real.log_le_self hp.le])
  field_simp
  nlinarith only [hd,h1,pow_le_pow_right₀ hD (by decide : 2 ≤ 3)]

private theorem two_lists {D : ℝ} (hd : 2 ≤ D) (c : ℂ) (hc : ‖c‖ ≤ D^2)
    (L A : List (ℂ × ℕ × ℕ))
    (hL : (L.map (fun t => ‖t.1‖)).sum ≤ D^100)
    (hA : (A.map (fun t => ‖t.1‖)).sum ≤ D^100) :
    ((withScale c L ++ A).map (fun t => ‖t.1‖)).sum ≤ D^200 := by
  have h1 : 1 ≤ D := by linarith
  rw [List.map_append,List.sum_append,scaled_bound]
  refine (add_le_add ((mul_le_mul_of_nonneg_left hL (norm_nonneg c)).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))) hA).trans ?_
  rw [← pow_add, show 2+100 = (102:ℕ) by decide]
  calc
    _ ≤ 2 * D^102 := by linarith only [pow_le_pow_right₀ h1 (by decide : 100 ≤ 102)]
    _ ≤ D * D^102 := by gcongr
    _ ≤ D^200 := by rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by decide)

/-- Extending the finite rectangle to the whole contour incurs a uniformly
small error. This bound includes the two terms with a pole at zero.
Paper: A single scalar test for all mixed traces, page 12. -/
theorem scalarGap_trace (hd : 1000000 ≤ d) (hθ : |θ|+4 ≤ log d) (h : ContourData K x) :
    ‖scalarGap θ K x - traceGap θ K x / d‖ ≤ 1 / (d:ℝ)^4 := by
  let p := probeRadius K x
  let X := endpointMatrix K x
  let G := symPart (toMat x)
  let M := measured (traceMatrix G) (traceMatrix X)
  let P := ordinary (traceMatrix G)
  let L := scalarTerms θ p M P
  let c : ℂ := ((p:ℂ)^2)⁻¹
  have hD : 2 ≤ (d:ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
  have hn := h.parameters.2.2.2.1
  have hp' : 0 < p := by unfold p probeRadius; positivity
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast hp'.ne'
  have hc : ‖c‖ ≤ (d:ℝ)^2 := by
    rw [show c = _ from rfl,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp'.le,← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (probeRadius_inv_le h) _
  obtain ⟨h1,h4⟩ := measured_endpoint K x (by omega) h.symmetric hn
  obtain ⟨hL,hl⟩ := scalarTerms_bound h hθ
  obtain ⟨A,hA,ha,he⟩ := limitPoly_list hd hθ
  refine rectangle_error h (withScale c L ++ A) ?_ ?_ (two_lists hD c hc L A hL hA)
  · intro s u
    rw [show testPolynomial (withScale c L ++ A) (line u) s =
      testPolynomial (withScale c L) (line u) s + testPolynomial A (line u) s by
        simp only [testPolynomial,List.map_append,List.sum_append],scaled_eval,he]
    unfold L c
    rw [← scalarTerms_eq _ _ _ _ hp h1 h4,inv_mul_cancel_left₀ (pow_ne_zero 2 hp),
      scalarPolynomial_eq_evenCorrection,sub_eq_add_neg]
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
      exact hl t ht
    exact ha z hz

end EllipsoidFitting.CriticalCLT.Level
