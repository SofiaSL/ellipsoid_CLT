import roadmap.ellipsoid_clt_separator_probe
import roadmap.ellipsoid_clt_separator_width
import tighter.gordon_escape_bridge

/-!
# Uniform primal width and the Gaussian min-max gap

The successful-probe event works simultaneously for all sparse heads.
The expectation lost on the exceptional probes is bounded using the
second moment of the Gaussian norm.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology ENNReal RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow
open private isClosed_prefixSection from roadmap.ellipsoid_clt_pilot

variable {d m : ℕ}

theorem compact_headSphere (v : Fin m → Fin d → ℝ) (H : Finset (Fin m)) :
    IsCompact (headSphere v H) := by
  apply (isCompact_sphere (0 : MatE d) 1).of_isClosed_subset
  · have hc : IsClosed {x : MatE d | InSectionCone v 0 (toMat x)} :=
      (isClosed_prefixSection d m 0).preimage (continuous_const.prodMk continuous_toMat)
    simp only [headSphere, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq continuous_norm continuous_const).inter (hc.inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_ ?_))
    all_goals simp only [dotProduct,mulVec,trace,diag_apply,toMat]; fun_prop
  · intro x hx
    rw [Metric.mem_sphere,dist_zero_right]
    exact hx.1

private lemma norm_crude {D x : ℝ} (hD : 0 < D) : x ≤ x^2/D + D := by
  rw [div_add' _ _ _ hD.ne',le_div_iff₀ hD]
  nlinarith only [sq_nonneg (x-D),sq_nonneg x,sq_nonneg D]

private theorem integrate_support (hd : 50 ≤ d) {T : Set (MatE d)}
    (hT : ∀ x ∈ T, ‖x‖ ≤ 1) {E : Set (MatE d)} (hE : MeasurableSet E)
    (hp : (stdGaussian (MatE d)).real E < 1/(d:ℝ)^2) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ g ∉ E, ∃ x ∈ T, coneSup g - a*‖g‖ ≤ ⟪g,x⟫) :
    T.Nonempty ∧ (d:ℝ)/2 - 1/2 - a*(2*d) - 4 ≤ gaussWidth T := by
  let μ := stdGaussian (MatE d)
  have hd' : 0 < d := by omega
  have hD : (0:ℝ) < d := by positivity
  have hn : T.Nonempty := by
    by_contra hn
    have hall : E = Set.univ := Set.eq_univ_of_forall fun g => by
      by_contra hg
      obtain ⟨x,hx,_⟩ := h g hg
      exact hn ⟨x,hx⟩
    rw [hall,probReal_univ] at hp
    exact hp.not_ge (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast hd' : (1:ℝ) ≤ d))
      (by positivity))
  let F (g : MatE d) := ‖g‖^2/(d:ℝ) + d
  let G (g : MatE d) := ‖g‖^2/(d:ℝ)^2 + (d:ℝ)^2 * E.indicator (1 : MatE d → ℝ) g
  have hpt (g) : coneSup g - a * F g - 2 * G g ≤ supOnE T g := by
    have hf : ‖g‖ ≤ F g := norm_crude hD
    by_cases hg : g ∈ E
    · have hg' : ‖g‖ ≤ G g := by
        unfold G
        rw [Set.indicator_of_mem hg,Pi.one_apply,mul_one]
        exact norm_crude (by positivity)
      have hnonneg := mul_nonneg ha ((norm_nonneg g).trans hf)
      exact le_trans (by linarith only [coneSup_le_norm g,hg',hnonneg]) (neg_norm_le_supOnE hT hn g)
    · obtain ⟨x,hx,hx'⟩ := h g hg
      have hg' : 0 ≤ G g := by
        unfold G
        rw [Set.indicator_of_notMem hg]
        positivity
      exact le_trans (by linarith only [hx',hg',mul_le_mul_of_nonneg_left hf ha])
        (le_supOnE hT g hx)
  have hI : Integrable (E.indicator (1 : MatE d → ℝ)) μ :=
    (integrable_indicator_iff hE).mpr (integrable_const _)
  have hF : Integrable F μ := (integrable_norm_sq_matE.div_const _).add (integrable_const _)
  have hG : Integrable G μ := (integrable_norm_sq_matE.div_const _).add (hI.const_mul _)
  have hW : Integrable (supOnE T) μ := integrable_of_lipschitz (supOnE_lipschitz hT hn)
  have hfe : ∫ g, F g ∂μ = 2*d := by
    unfold F μ
    rw [integral_add (integrable_norm_sq_matE.div_const _) (integrable_const _),
      integral_div,integral_norm_sq_matE,integral_const,probReal_univ,one_smul]
    field_simp
    ring
  have hge : ∫ g, G g ∂μ ≤ 2 := by
    unfold G
    rw [integral_add (integrable_norm_sq_matE.div_const _) (hI.const_mul _),
      integral_div,integral_norm_sq_matE, integral_const_mul, integral_indicator_one hE,
      div_self (by positivity)]
    linarith only [(lt_div_iff₀' (by positivity : 0 < (d:ℝ)^2)).mp hp]
  have hi : Integrable (fun g => coneSup g - a * F g) μ := integrable_coneSup.sub (hF.const_mul a)
  refine ⟨hn,le_trans ?_ (integral_mono (hi.sub (hG.const_mul 2)) hW hpt)⟩
  simp only [Pi.sub_apply]
  rw [integral_sub hi (hG.const_mul _),integral_sub integrable_coneSup (hF.const_mul _),
    integral_const_mul,integral_const_mul,hfe]
  have hmean : (d:ℝ)/2 - 1/2 ≤ ∫ g, coneSup g ∂μ := mean_coneSup_ge (by omega)
  linarith only [hmean,hge]

def PrimalWidth (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ H : Finset (Fin m), (H.card:ℝ) ≤ d * log d ^ 20002 →
    (headSphere v H).Nonempty ∧ (d:ℝ)/2 - d/log d ^ 2500 ≤ gaussWidth (headSphere v H)

private lemma primal_parameters {D p : ℝ} (hD : 0 < D) (hp : 100 ≤ p)
    (hd : 100*p^2500 ≤ D) :
    let t := 1 / (√D * p ^ 2600)
    3*t*√D ≤ 1/2 ∧ 1/(√D * p ^ 2602) * (100 * p) ≤ t ∧
    D/2 - D/p^2500 ≤ D/2 - 1/2 - 6*t*√D*(2*D) - 4 := by
  intro t
  have hu : 1 ≤ p := by linarith
  have hp' : 0 < p := by linarith
  have hq : 100 ≤ p ^ 100 := hp.trans (le_self_pow₀ hu (by decide))
  have h1 : 100 ≤ p ^ 2600 := hp.trans (le_self_pow₀ hu (by decide))
  refine ⟨?_,?_,?_⟩
  · unfold t
    field_simp
    linarith only [h1]
  · unfold t
    field_simp
    exact hp
  · have h2 : 100 ≤ D / p^2500 := (le_div_iff₀ (by positivity)).mpr hd
    have h3 : 6*t*√D*(2*D) ≤ (D/p^2500)/2 := by
      unfold t
      field_simp
      linarith only [hq]
    linarith only [h2,h3]


private theorem primalWidth_generic {v : Fin m → Fin d → ℝ} (hd : 50 ≤ d)
    {ε t B : ℝ} (ht0 : 0 < t) (hB : 0 < B)
    (hI : SparseInterpolation v ε)
    (hP : (stdGaussian (MatE d)).real {g | ¬ ProbeSuccess v t B g} < 1/(d:ℝ)^2)
    (hh : 3*t*√d ≤ 1/2 ∧ ε * B ≤ t ∧
      (d:ℝ)/2 - d/log d ^ 2500 ≤ d/2 - 1/2 - 6*t*√d*(2*d) - 4) :
    PrimalWidth v := by
  have hd' : 0 < d := by omega
  intro H hH
  have h := integrate_support hd (headSphere_norm (v:=v) (H:=H))
    (measurable_bad_probe v t B) hP
    (show 0 ≤ 6*t*√d by positivity)
    (fun _ hbad => ProbeSuccess.support (not_not.mp hbad) hd' hB ht0
      (hh.1.trans_lt (by norm_num)) hh.2.1 hI hH)
  exact ⟨h.1,hh.2.2.trans h.2⟩

/-- Uniform width lower bound for the normalized capped cone intersected with
the row kernels on every sparse head. -/
theorem primalWidth_high_probability {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real {v | ¬ PrimalWidth v}) atTop (𝓝 0) := by
  have h := (sparseInterpolation_high_probability hn 2602).add (probe_failure_high_probability hn)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_probe_parameters] with d hd
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
  intro v hv
  by_contra hb
  apply hv
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_le] at hb
  have hd' := hd.1
  have hl : 0 < log d := by linarith only [hd.2.1]
  exact primalWidth_generic hd' (by positivity) (by positivity) hb.1 hb.2
    (primal_parameters (by positivity) hd.2.1 hd.2.2.2.1)

/-- Probe-conditional mean min-max margin for all sparse heads and any compact
nonempty subfamily of exceptional directions. -/
def GaussianGap (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ H : Finset (Fin m), (H.card:ℝ) ≤ d * log d ^ 20002 →
    (headSphere v H).Nonempty ∧
    ∀ U : Set (Fin m → ℝ), U.Nonempty → IsCompact U → (∀ z ∈ U, ExceptionalDirection d H z) →
    (d:ℝ)/(64*log d ^ 2200) ≤ ∫ y, TighterWindow.Phi U (coordSet (MatE d) (headSphere v H)) y
      ∂stdGaussianOn (Fin m × Fin (Module.finrank ℝ (MatE d)))

theorem gaussianGap_high_probability {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real {v | ¬ GaussianGap v}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (primalWidth_high_probability hn) (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [exceptional_gordon hn] with d h
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro v hv hw
  change PrimalWidth v at hw
  apply hv
  intro H hh
  obtain ⟨hne,hwidth⟩ := hw H hh
  refine ⟨hne,fun U hu hc he => ?_⟩
  rw [gaussWidth_eq] at hwidth
  exact h H U _ hu (hne.image _) hc (isCompact_coordSet (compact_headSphere v H))
    he (coordSet_subset_unitSphere (fun x hx => hx.1)) hwidth

end EllipsoidFitting.CriticalCLT.Separator
