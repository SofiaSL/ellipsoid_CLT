import roadmap.ellipsoid_clt_separator_margin
import tighter.gordon_escape_compact

/-!
# Gaussian width loss from a large-coordinate tail

Complete the square at scale d/2. Each exceptional coordinate forces a
fixed fraction of its square into the remainder, unless the corresponding
Gaussian coordinate is itself large. A polynomial of degree 26 controls
the latter loss in expectation. This works uniformly over all heads and
all subsets of exceptional directions, including nets chosen conditionally.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow

variable {d m : ℕ}

private lemma scalar_loss {D p : ℝ} (hD : 0 < D) (hp : 0 < p) (g z : ℝ) :
    D * (g*z) + D^2/16 * (if p^100/D ≤ |z| then z^2 else 0) ≤
      g^2 + D^2/4 * z^2 + (4/p^100)^24 * |g|^26 := by
  have herr : 0 ≤ (4/p^100)^24 * |g|^26 := by positivity
  split
  next h =>
    by_cases hg : |g| ≤ D*|z|/4
    · have hm : D/4 * |z| ≤ |g - D/2*z| := by
        have ht := abs_sub_abs_le_abs_sub (D/2*z) g
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ D/2), abs_sub_comm] at ht
        linarith only [ht,hg]
      have hs := pow_le_pow_left₀ (by positivity) hm 2
      rw [mul_pow,sq_abs,sq_abs] at hs
      linarith only [hs,herr]
    · have hm : 1 ≤ 4/p^100*|g| := by
        rw [div_mul_eq_mul_div,one_le_div (by positivity)]
        linarith only [not_le.mp hg,(div_le_iff₀' hD).mp h]
      have hs : D^2/16 * z^2 ≤ |g|^2 := by
        have ht := pow_le_pow_left₀ (by positivity) (not_le.mp hg).le 2
        rw [div_pow,mul_pow,sq_abs] at ht
        linarith only [ht]
      have he := hs.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (n:=24) hm))
      rw [mul_pow, mul_assoc, ← pow_add] at he
      linarith only [he,sq_nonneg (g-D/2*z)]
  next => linarith only [herr,sq_nonneg (g-D/2*z)]

def widthBound (d : ℕ) (g : Fin m → ℝ) :=
  (sqSum g + (4 / log d ^ 100)^24 * ∑ i, |g i|^26) / d +
    ((d:ℝ)/4 - d/(16*log d ^ 2200))

theorem exceptional_pointwise (hd : 0 < d) (hp : 0 < log d)
    {H : Finset (Fin m)} {z : Fin m → ℝ} (hz : ExceptionalDirection d H z) (g : Fin m → ℝ) :
    (∑ i, g i * z i) ≤ widthBound d g := by
  have hD : (0:ℝ) < d := by positivity
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => scalar_loss hD hp (g i) (z i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  change (d:ℝ) * (∑ i, g i * z i) + _ ≤ sqSum g + (d:ℝ)^2/4 * sqSum z + _ at hs
  have he := mul_le_mul_of_nonneg_left hz.2.2.2
    (show 0 ≤ (d:ℝ)^2/16 by positivity)
  unfold outlierSq at he
  rw [Finset.sum_filter] at he
  rw [hz.1] at hs
  refine le_of_mul_le_mul_left ?_ hD
  unfold widthBound
  rw [mul_add, mul_div_cancel₀ _ hD.ne']
  have hi : (d:ℝ)^2/16 * (1/log d ^ 2200) = d * (d/(16*log d ^ 2200)) := by
    ring
  rw [hi] at he
  linarith only [hs,he]

private def moment26 := ∫ x : ℝ, |x|^26 ∂gaussianReal 0 1

private theorem coord_moment (m : ℕ) {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun g => ∑ i, f (g i)) (stdGaussianOn (Fin m)) ∧
    (∫ g, ∑ i, f (g i) ∂stdGaussianOn (Fin m)) = m * ∫ x, f x ∂gaussianReal 0 1 := by
  have hi (i : Fin m) : Integrable (fun g => f (g i)) (stdGaussianOn (Fin m)) :=
    integrable_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) hf
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  unfold stdGaussianOn
  simp_rw [integral_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) hf.aestronglyMeasurable]
  simp

private lemma coord_integrable (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k) (gaussianReal 0 1) := by
  simpa only [Real.norm_eq_abs,id_eq] using
    (memLp_id_gaussianReal (μ := 0) (v := 1) k).integrable_norm_pow'

private theorem coord_sq (m : ℕ) :
    Integrable (@sqSum m) (stdGaussianOn (Fin m)) ∧
    (∫ g, sqSum g ∂stdGaussianOn (Fin m)) = m := by
  have hs : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    simpa [norm_pow] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow'
  have he : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
      sub_zero, NNReal.coe_one] using (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  refine ⟨(coord_moment m hs).1, (coord_moment m hs).2.trans ?_⟩
  rw [he,mul_one]

private theorem coord_full (m : ℕ) :
    Integrable (fun g => ∑ i, |g i|^26) (stdGaussianOn (Fin m)) ∧
    (∫ g, ∑ i, |g i|^26 ∂stdGaussianOn (Fin m)) = m * moment26 := by
  unfold moment26
  exact coord_moment m (f:=fun x => |x|^(26:ℕ)) (coord_integrable 26)

private theorem expected_widthBound (d m : ℕ) :
    Integrable (widthBound (m:=m) d) (stdGaussianOn (Fin m)) ∧
    (∫ g, widthBound d g ∂stdGaussianOn (Fin m)) =
      ((m:ℝ)+(4/log d ^ 100)^24*(m * moment26))/d + ((d:ℝ)/4 - d/(16*log d ^ 2200)) := by
  obtain ⟨hs,hse⟩ := coord_sq m
  obtain ⟨ht,hte⟩ := coord_full m
  have hi := ht.const_mul ((4/log d ^ 100)^24)
  refine ⟨((hs.add hi).div_const _).add (integrable_const _),?_⟩
  unfold widthBound
  have hi' : Integrable (fun g => (sqSum g + (4/log d ^ 100)^24 * ∑ i, |g i|^26) / d)
      (stdGaussianOn (Fin m)) := (hs.add hi).div_const _
  rw [integral_add hi' (integrable_const _),integral_div,
    integral_add hs hi, integral_const_mul,hse,hte,integral_const,probReal_univ,one_smul]


private theorem width_scalar {D M p K c : ℝ} (hD : 1 ≤ D) (hp : 1 ≤ p)
    (hm : M ≤ D^2) (hK : M ≤ D^2/4 + K*D) (hK' : 64*K/√D ≤ 1/p^2200)
    (hc : 0 ≤ c) (hc' : 64*4^24*c ≤ p) :
    (M + (4/p^100)^24 * (M*c))/D + (D/4 - D/(16*p^2200)) ≤ D/2 - D/(32*p^2200) := by
  have hD' : 0 < D := by linarith
  have hp' : 0 < p := by linarith
  have hsq : √D ≤ D := Real.sqrt_le_iff.mpr ⟨hD'.le,le_self_pow₀ hD (by decide)⟩
  have hK1 : K ≤ D/(64*p^2200) := by
    field_simp at hK' ⊢
    linarith only [hK',hsq]
  have h1 : M / D ≤ D/4 + K := by
    rw [div_le_iff₀ hD']
    linarith only [hK]
  have h2 : (4/p^100)^24 * (M*c)/D ≤ D/(64*p^2200) := by
    calc _ ≤ (4/p^100)^24 * (D^2*c)/D := by gcongr
         _ ≤ _ := by
           rw [div_pow,← pow_mul]
           field_simp
           have hmul := mul_le_mul_of_nonneg_right (hc'.trans (le_self_pow₀ hp (by decide : (200:ℕ) ≠ 0))) (show 0 ≤ p^2200 by positivity)
           rw [← pow_add] at hmul
           norm_num only [Nat.reduceMul, Nat.reduceAdd] at hmul ⊢
           linarith only [hmul]
  rw [add_div]
  rw [show D/(16*p^2200) = 4*(D/(64*p^2200)) by ring,
      show D/(32*p^2200) = 2*(D/(64*p^2200)) by ring]
  linarith only [h1,h2,hK1]

/-- The envelope has the desired margin uniformly for all exceptional directions. -/
theorem eventually_widthBound {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    ∀ᶠ d : ℕ in atTop, (∫ g, widthBound d g ∂stdGaussianOn (Fin (n d))) ≤
      (d:ℝ)/2 - d/(32*log d ^ 2200) := by
  let K := 1/4 - kappa - α + 1
  have hc : 0 ≤ moment26 := integral_nonneg (fun _ => by positivity)
  filter_upwards [hn.eventually_const_lt (show α-1 < α by linarith), eventually_size hn,
    eventually_ratio_large, eventually_log_gap (64*K) 0 2200,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (64*4^24*moment26)] with d hl hm hd hK hc'
  have hp := hd.1
  have hs : (1:ℝ) ≤ d := by exact_mod_cast hp
  have hx := (lt_div_iff₀ (by positivity : (0:ℝ)<d)).mp hl
  rw [center_expanded] at hx
  rw [(expected_widthBound d (n d)).2]
  rw [pow_zero,mul_one] at hK
  refine width_scalar hs (le_trans (by norm_num) hd.2.1)
    (by nlinarith only [hm,sq_nonneg (d:ℝ)]) ?_ hK hc hc'
  unfold K
  linarith only [hx]

/-- The Gaussian width is bounded for arbitrary nonempty families. Restricting
to a net incurs no loss in this upper bound. -/
theorem exceptional_width {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : Finset (Fin (n d))) (U : Set (Fin (n d) → ℝ)),
      U.Nonempty → (∀ z ∈ U, ExceptionalDirection d H z) →
      (∫ g, supOn U g ∂stdGaussianOn (Fin (n d))) ≤ (d:ℝ)/2 - d/(32*log d ^ 2200) := by
  filter_upwards [eventually_widthBound hn, eventually_ratio_large] with d hw hd H U hU hz
  refine le_trans (integral_mono (integrable_supOn hU (fun z h => (hz z h).1))
    (expected_widthBound d (n d)).1 ?_) hw
  intro g
  refine csSup_le (hU.image _) ?_
  rintro _ ⟨z,hu,rfl⟩
  exact exceptional_pointwise hd.1 (by linarith only [hd.2.1]) (hz z hu) g

/-- Mean Gordon margin on any pair of compact families satisfying the primal
width lower bound and the exceptional-tail constraints. -/
theorem exceptional_gordon {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : Finset (Fin (n d))) (U : Set (Fin (n d) → ℝ))
      {q : ℕ} (V : Set (Fin q → ℝ)), U.Nonempty → V.Nonempty → IsCompact U → IsCompact V →
      (∀ z ∈ U, ExceptionalDirection d H z) → V ⊆ unitSphere q →
      (d:ℝ)/2 - d/log d ^ 2500 ≤ ∫ g, supOn V g ∂stdGaussianOn (Fin q) →
      (d:ℝ)/(64*log d ^ 2200) ≤ ∫ y, TighterWindow.Phi U V y
        ∂stdGaussianOn (Fin (n d) × Fin q) := by
  filter_upwards [exceptional_width hn, eventually_ratio_large,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 64]
    with d hw hd hp H U q V hU hV hc hc' hz hv hb
  have hp' : 1 ≤ log d := by linarith only [hd.2.1]
  have he : (d:ℝ)/log d ^ 2500 ≤ d/(64*log d ^ 2200) := by
    have hh : 64 ≤ log d ^ 300 := le_trans hp (le_self_pow₀ hp' (by decide))
    have hlog : 0 < log d := by linarith
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ log d ^ 2200)).trans_eq
      (by rw [← pow_add])
  refine le_trans ?_ (gordon_bilinear_compact hc hc' hU hV (fun z h => (hz z h).1) hv)
  have hw' := hw H U hU hz
  rw [show (d:ℝ)/(32*log d^2200) = 2*(d/(64*log d^2200)) by ring] at hw'
  linarith only [hb,hw',he]

end EllipsoidFitting.CriticalCLT.Separator
