import Ellipsoid.CLT.level_contour
import Ellipsoid.CLT.level_exception
import Ellipsoid.CLT.level_inversion
import Ellipsoid.CLT.row_average_error

/-! # Averaging the fixed-level drift -/

noncomputable section
open Real Set MeasureTheory ProbabilityTheory Matrix
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Spectral
open PilotWidth (cutoffTime inverseWidth SampleData length_of_close sample_of_powers
  log_atTop probeDeviation probePhase probePhase_int probePhase_norm phaseFactor radialAverage)
open RowVariation (weightedPart phase)

variable {d : ℕ} {K : SectionCone (MatE d)} {B : ℝ}
variable (θ : ℝ)

open private PilotWidth.cutoff_size from Ellipsoid.CLT.row_typical
open private PilotWidth.dim_bound from Ellipsoid.CLT.row_tail
open private PilotWidth.phase_int from Ellipsoid.CLT.row_phase

section
variable (K : SectionCone (MatE d))

def pairedMean (T : ℝ) (x : MatE d) := ∫ t in Ioc 0 T, pairedPart θ K x t

theorem pairedMean_int {T : ℝ} (ht : 0 ≤ T) :
    Integrable (pairedMean θ K T) (stdGaussian (MatE d)) :=
  (pairedPart_integrable θ K ht).integral_prod_left

theorem pairedMean_nonneg (T : ℝ) (x : MatE d) : 0 ≤ pairedMean θ K T x := by
  apply integral_nonneg
  intro t
  have h (X G : Mat d) (s : ℝ) : 0 ≤ (rowPart θ X G s).re := by
    have he : rowPart θ X G s =
        ((∫ g, Real.exp (rowWeight θ G s g)*max (rowPair θ X g) 0 ∂standardPointLaw d : ℝ):ℂ) := by
      rw [rowPart,weightedPart,← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun _ => by simp only [Complex.ofReal_mul,Complex.ofReal_exp])
    rw [he,Complex.ofReal_re]
    exact integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  rw [pairedPart,Complex.add_re]
  exact add_nonneg (h _ _ _) (h _ _ _)

end

/-- A sufficient test for every frequency at once. It controls just the
integral on the rectangle for each good probe. -/
def TypicalWindow (K : SectionCone (MatE d)) (B : ℝ) : Prop :=
  ∃ D : Set (MatE d), MeasurableSet D ∧ (stdGaussian (MatE d)).real Dᶜ ≤ 1/(d:ℝ)^18 ∧
    ∀ g ∈ D, |‖K.proj g‖-√K.dimension| ≤ log d+10 → PurePowers g → DirectionalPowers K g →
      GOE.Mixed.ContourData K g → ‖scalarGap θ K g‖ ≤ Real.exp 2 * (B/d) * (2*log d)

private theorem joint_test {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 1000000 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hb : TypicalWindow θ (prefixCone v l) B) :
    ∃ E : Set (MatE d), MeasurableSet E ∧ (stdGaussian (MatE d)).real Eᶜ ≤ 3/(d:ℝ)^18 ∧
      ∀ x ∈ E, SampleData (prefixCone v l) x ∧
        ‖scalarGap θ (prefixCone v l) x‖ ≤ Real.exp 2 * (B/d) * (2*log d) := by
  let K := prefixCone v l
  let μ := stdGaussian (MatE d)
  let D := {x | |‖K.proj x‖-√K.dimension| ≤ log d+10}
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
  have hD : 0 < (d:ℝ) := by linarith
  have hm : MeasurableSet D :=
    measurableSet_le (K.continuous_proj.norm.measurable.sub_const _).abs measurable_const
  have hr : μ.real Dᶜ ≤ 1/(d:ℝ)^18 := by
    refine (measureReal_mono (fun x hx => show log d+10 ≤ |‖K.proj x‖-√K.dimension| from le_of_not_ge hx)).trans
      ((K.projection_length_tail (t:=log d) (by linarith)).trans ?_)
    have h1 : Real.exp (-(log d^2/8)) ≤ 1/(d:ℝ)^19 := by
      rw [one_div,← Real.exp_log (show 0 < (d:ℝ)^19 by positivity),← Real.exp_neg,
        Real.log_pow,Real.exp_le_exp]
      norm_num
      nlinarith only [hp]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    field_simp
    exact hd'
  have hs : ∀ x ∈ K, (toMat x).IsSymm :=
    fun x hx => isHermitian_iff_isSymm.mp ((mem_prefixCone v l x).mp hx).1.isHermitian
  obtain ⟨A,hA,ha,ha'⟩ := typical_powers K hd (by linarith) hs
  obtain ⟨C,hC,hc,hc'⟩ := hb
  refine ⟨D ∩ A ∩ C,(hm.inter hA).inter hC,?_,?_⟩
  · rw [compl_inter,compl_inter]
    refine (measureReal_union_le _ _).trans
      ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hr ha)) hc).trans_eq ?_)
    ring
  rintro x ⟨⟨hx,hy⟩,hz⟩
  obtain ⟨h1,h2⟩ := ha' x hy
  have hw := length_of_close (by linarith) (by linarith) hl (x:=x) hx
  have hsamp := sample_of_powers v l (by omega) hp hl hw h1 h2
  exact ⟨hsamp,hc' x hz hx h2 h1 (GOE.Mixed.ContourData.ofSample hsamp)⟩

private theorem omitted_cost {D T : ℝ} (hd : 1 ≤ D) (ha : θ^2 ≤ D) (ht : T ≤ D) :
    T*(2*((1+θ^2/(2*D))/D^4) + D^4*(20/D^9)) ≤ 38/D^3 := by
  have hD : 0 < D := by linarith
  have h8 : θ^2/(2*D) ≤ 8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h1 : (1+θ^2/(2*D))/D^4 ≤ 9/D^4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : D^4*(20/D^9) ≤ 20/D^4 := by field_simp;linarith
  refine (mul_le_mul ht (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2)
    (by positivity) hD.le).trans_eq ?_
  field_simp
  ring

private theorem omitted_tail (ha : |θ|+4 ≤ log d) {E : Set (MatE d)} (hd : 4 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ K.dimension) (hs : ∀ x ∈ K, (toMat x).PosSemidef)
    (hE : MeasurableSet E) (hb : (stdGaussian (MatE d)).real Eᶜ ≤ 3/(d:ℝ)^18) :
    (∫ x in Eᶜ, pairedMean θ K (cutoffTime K) x ∂stdGaussian (MatE d)) ≤ 38/(d:ℝ)^3 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hD : 0 < (d:ℝ) := by linarith
  obtain ⟨hdp,hT,hu,hT'⟩ := PilotWidth.cutoff_size hd' (by linarith) hl (PilotWidth.dim_bound K)
  have h : Real.exp (-((d:ℝ)/16)) ≤ 1/(d:ℝ)^9 := by
    rw [one_div,← Real.exp_log (show 0 < (d:ℝ)^9 by positivity),← Real.exp_neg,
      Real.log_pow,Real.exp_le_exp]
    norm_num
    nlinarith only [hp,hdp]
  have ha2 : θ^2 ≤ d := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |θ| ≤ log d) 2).trans hdp
  have hh (t : ℝ) (ht : |t| ≤ cutoffTime K) : shiftedException θ t E ≤ 10/(d:ℝ)^9 := by
    have h1 : 2*|t| ≤ √d := (mul_le_mul_of_nonneg_left ht (by norm_num)).trans hu
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt hD.le,mul_pow,sq_abs] at h2
    refine (shiftedException_le θ hd (by linarith [Real.log_le_sub_one_of_pos hD]) hE (by linarith : t^2 ≤ (d:ℝ)/4)
      (show 0 < (d:ℝ)^9 by positivity)).trans ?_
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl) h).trans_eq ?_
    field_simp
    ring
  refine (le_abs_self _).trans ((omitted_bound θ K (by omega)
    (fun x hx => (hs x hx).isHermitian) hE hT.le (show 0 < (d:ℝ)^4 by positivity) ?_).trans
      (omitted_cost θ hd' ha2 hT'))
  intro t ht
  refine (add_le_add (hh t (by rw [abs_of_pos ht.1];exact ht.2))
    (hh (-t) (by rw [abs_neg,abs_of_pos ht.1];exact ht.2))).trans_eq ?_
  ring

def meanCenter (θ : ℝ) (d : ℕ) : ℂ := 1/2 + drift θ/d

def fixedError (K : SectionCone (MatE d)) (B : ℝ) :=
  inversionError θ d (inverseWidth K) B*(2*log d) +
    (3*Real.exp 32+2*profileSize θ)*(inverseWidth K)^3

def meanError (K : SectionCone (MatE d)) (B : ℝ) :=
  fixedError θ K B + (log d^10/K.dimension)/8 +
    (38/(d:ℝ)^3 + ‖meanCenter θ d‖ * (3/(d:ℝ)^18))

private def centered (K : SectionCone (MatE d)) (u : ℝ) (x : MatE d) :=
  probePhase K u x*(pairedMean θ K (cutoffTime K) x:ℂ) - meanCenter θ d * probePhase K u x

private theorem centered_int (hT : 0 < cutoffTime K) (u : ℝ) :
    Integrable (centered θ K u) (stdGaussian (MatE d)) :=
  (PilotWidth.phase_int K (pairedMean_int θ K hT.le) measurable_id u).sub
    ((probePhase_int K u).const_mul _)

private theorem complement_error (ha : |θ|+4 ≤ log d) {E : Set (MatE d)} (hd : 4 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ K.dimension) (hs : ∀ x ∈ K, (toMat x).PosSemidef)
    (hE : MeasurableSet E) (hb : (stdGaussian (MatE d)).real Eᶜ ≤ 3/(d:ℝ)^18)
    (hT : 0 < cutoffTime K) (u : ℝ) :
    ‖∫ x in Eᶜ, centered θ K u x ∂stdGaussian (MatE d)‖ ≤
      38/(d:ℝ)^3 + ‖meanCenter θ d‖ * (3/(d:ℝ)^18) := by
  have hi := (pairedMean_int θ K hT.le).integrableOn (s:=Eᶜ)
  have hj := integrable_const (μ:=(stdGaussian (MatE d)).restrict Eᶜ) ‖meanCenter θ d‖
  have hk : IntegrableOn (fun x => pairedMean θ K (cutoffTime K) x + ‖meanCenter θ d‖)
      Eᶜ (stdGaussian (MatE d)) := hi.add hj
  refine (norm_integral_le_of_norm_le hk (.of_forall fun x => ?_)).trans ?_
  · exact (norm_sub_le _ _).trans_eq (by rw [norm_mul,norm_mul,probePhase_norm,one_mul,
      mul_one,Complex.norm_real,Real.norm_of_nonneg (pairedMean_nonneg θ K _ _)])
  rw [integral_add hi hj,setIntegral_const,smul_eq_mul,mul_comm _ ‖meanCenter θ d‖]
  exact add_le_add (omitted_tail θ ha hd hp hl hs hE hb) (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

/-- The sole mixed-trace input to the weighted mean. The norm is taken after
both integrations and after the expectation over the Gaussian probe. The
factor `1/d` is included in `scalarGap`.
Paper: A single scalar test for all mixed traces, page 12. -/
def ScalarControl (K : SectionCone (MatE d)) (u A : ℝ) : Prop :=
  ∃ E : Set (MatE d), MeasurableSet E ∧ (stdGaussian (MatE d)).real Eᶜ ≤ 3/(d:ℝ)^18 ∧
    (∀ x ∈ E, SampleData K x) ∧
    IntegrableOn (fun x => probePhase K u x * scalarGap θ K x) E (stdGaussian (MatE d)) ∧
    ‖∫ x in E, probePhase K u x * scalarGap θ K x ∂stdGaussian (MatE d)‖ ≤ A

theorem scalarGap_bound {x : MatE d} (hx : GOE.Mixed.ContourData K x)
    (hB : 0 ≤ B) (h : GapBound θ K x B) :
    ‖scalarGap θ K x‖ ≤ Real.exp 2 * (B/d) * (2*log d) := by
  obtain ⟨_,_,ht,hn,_,hu⟩ := hx.parameters
  have hd : 0 < d := by have := hx.dpos; omega
  have hr : 0 < PilotWidth.probeRadius K x := by unfold PilotWidth.probeRadius; positivity
  let r := PilotWidth.probeRadius K x
  have hc (s : ℝ) (hs : s ∈ Ioc 0 (r*cutoffTime K)) :
      ‖windowMean θ (PilotWidth.endpointMatrix K x) (symPart (toMat x)) (s/r) s‖ ≤
        Real.exp 2 * (B/d) := by
    apply windowMean_bound θ hB hs.1.le
    intro u hlow
    have hq := h (s/r) ⟨div_pos hs.1 hr, (div_le_iff₀ hr).mpr
      (by rw [mul_comm];exact hs.2)⟩ u hlow
    rw [polynomialGap, div_mul_cancel₀ _ hr.ne'] at hq
    exact hq
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hc
  rw [volume_real_Ioc,sub_zero,max_eq_left (mul_pos hr ht).le] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hu (by positivity))

/-- A uniform estimate is one way to supply the scalar input. -/
theorem TypicalGap.window {θ : ℝ} (h : TypicalGap θ K B) (hB : 0 ≤ B) :
    TypicalWindow θ K B := by
  obtain ⟨D,hD,ht,hg⟩ := h
  exact ⟨D,hD,ht,fun g hx hn hp hw hs => scalarGap_bound θ hs hB (hg g hx hn hp hw)⟩

theorem scalarControl_of_window {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 1000000 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hB : 0 ≤ B) (hb : TypicalWindow θ (prefixCone v l) B) (u : ℝ) :
    ScalarControl θ (prefixCone v l) u (Real.exp 2 * (B/d) * (2*log d)) := by
  let K := prefixCone v l
  obtain ⟨E,hE,ht,he⟩ := joint_test θ v l hd hp hl hb
  have hL : 0 < log d := by linarith
  have hm := (PilotWidth.probePhase_continuous K u).measurable.mul (scalarGap_meas θ K)
  have hbound (x : MatE d) (hx : x ∈ E) :
      ‖probePhase K u x * scalarGap θ K x‖ ≤ Real.exp 2 * (B/d) * (2*log d) := by
    rw [norm_mul,probePhase_norm,one_mul]
    exact (he x hx).2
  refine ⟨E,hE,ht,fun x hx => (he x hx).1,?_,?_⟩
  · exact IntegrableOn.of_bound (measure_lt_top _ _) hm.aestronglyMeasurable _
      ((ae_restrict_iff' hE).mpr (.of_forall hbound))
  · exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hbound).trans
      (mul_le_of_le_one_right (by positivity) measureReal_le_one)

private theorem principal_error (hθ : |θ|+4 ≤ log d) {E : Set (MatE d)} {A : ℝ}
    (he : ∀ x ∈ E, SampleData K x)
    (hT : 0 < cutoffTime K) (hp : 64000 ≤ log d) (u : ℝ)
    (hg : IntegrableOn (fun x => probePhase K u x * scalarGap θ K x) E (stdGaussian (MatE d)))
    (hA : ‖∫ x in E, probePhase K u x * scalarGap θ K x ∂stdGaussian (MatE d)‖ ≤ A)
    (hi : IntegrableOn (fun x => probePhase K u x * (probeDeviation K x:ℂ)) E
      (stdGaussian (MatE d))) :
    ‖(∫ x in E, centered θ K u x ∂stdGaussian (MatE d)) -
      (∫ x in E, probePhase K u x * (probeDeviation K x:ℂ) ∂stdGaussian (MatE d))/8‖ ≤
      fixedError θ K 0 + A := by
  have h1 : 0 < log d := by linarith
  have hC := profileSize_pos θ
  have h2 : 0 ≤ fixedError θ K 0 := by unfold fixedError inversionError PilotWidth.inverseWidth;positivity
  refine (le_trans (le_of_eq (congrArg norm (sub_add_cancel _ (∫ x in E,
    probePhase K u x * scalarGap θ K x ∂stdGaussian (MatE d))).symm))
    ((norm_add_le _ _).trans (add_le_add ?_ hA)))
  rw [← integral_div,← integral_sub (centered_int θ hT u).integrableOn (hi.div_const 8),
    ← integral_sub ((centered_int θ hT u).integrableOn.fun_sub (hi.div_const 8)) hg]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x hx => ?_)).trans
    (mul_le_of_le_one_right h2 measureReal_le_one)
  have h := pairedPart_refined θ hθ (he x hx)
  change ‖(pairedMean θ K (cutoffTime K) x:ℂ) - _‖ ≤ fixedError θ K 0 at h
  rw [show centered θ K u x - probePhase K u x * (probeDeviation K x:ℂ)/8 -
      probePhase K u x * scalarGap θ K x =
    probePhase K u x * ((pairedMean θ K (cutoffTime K) x:ℂ) -
      (1/2 + (probeDeviation K x:ℂ)/8 + drift θ/d + scalarGap θ K x)) by unfold centered meanCenter;ring,
    norm_mul,probePhase_norm,one_mul]
  exact h

private theorem combine_error {a b c x f m : ℂ} {A D C : ℝ}
    (ha : ‖a - b/8‖ ≤ A) (hb : ‖b - f*x‖ ≤ D) (hc : ‖c‖ ≤ C) :
    ‖a+c + m*x - (m+f/8)*x‖ ≤ A + D/8 + C := by
  rw [show a+c+m*x-(m+f/8)*x = (a-b/8)+(b-f*x)/8+c by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha ?_)) hc)
  rw [norm_div,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right hb (by norm_num)

def weightedMean (K : SectionCone (MatE d)) (u : ℝ) :=
  ∫ x, probePhase K u x * (pairedMean θ K (cutoffTime K) x:ℂ) ∂stdGaussian (MatE d)

private theorem centered_integral (hT : 0 < cutoffTime K) (u : ℝ) :
    (∫ x, centered θ K u x ∂stdGaussian (MatE d)) =
      weightedMean θ K u - meanCenter θ d * K.characteristic (u/d) := by
  have hi : Integrable (fun x => probePhase K u x * (pairedMean θ K (cutoffTime K) x:ℂ))
      (stdGaussian (MatE d)) := PilotWidth.phase_int K (pairedMean_int θ K hT.le) measurable_id u
  unfold centered
  rw [integral_sub hi ((probePhase_int K u).const_mul _),integral_const_mul]
  rfl

/-- The variance fluctuation contributes the quadratic term of the
Gaussian multiplier. Paper: Successive sections, Section 6, equation (15). -/
theorem weightedMean_scalar (hθ : |θ|+4 ≤ log d) {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 1000000 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    {u A : ℝ} (hu : |u| ≤ d) (hb : ScalarControl θ (prefixCone v l) u A) :
    let K := prefixCone v l
    ‖weightedMean θ K u - (meanCenter θ d + phaseFactor d u/8)*K.characteristic (u/d)‖ ≤
      meanError θ K 0 + A := by
  intro K
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
  have hD : 0 < (d:ℝ) := by linarith
  have hδ : (d:ℝ) ≤ K.dimension :=
    (le_mul_of_one_le_right hD.le (one_le_pow₀ (by linarith : 1 ≤ log d))).trans hl
  have hT : 0 < cutoffTime K := by
    have hδ' := hD.trans_le hδ
    have hp' : 0 < log d := by linarith
    unfold PilotWidth.cutoffTime
    positivity
  have hs : ∀ x ∈ K, (toMat x).PosSemidef := fun x hx => ((mem_prefixCone v l x).mp hx).1
  obtain ⟨E,hE,ht,he,hg,hA⟩ := hb
  have ht' : (stdGaussian (MatE d)).real Eᶜ ≤ 1/(d:ℝ)^12 := by
    refine ht.trans ?_
    field_simp
    exact hd'.trans (le_self_pow₀ (by linarith) (by decide))
  obtain ⟨hi,hr⟩ := radialAverage (by omega) (by linarith) hs hδ hu E hE ht'
    (fun x hx => (he x hx).length)
  have h1 := principal_error θ hθ he hT hp u hg hA hi
  have h2 := complement_error θ hθ (by omega) hp hl hs hE ht hT u
  have heq : phaseFactor d u = 2*Complex.I*u/d := by
    rw [PilotWidth.phaseFactor,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  have h3 := combine_error (m:=meanCenter θ d) h1 hr h2
  rw [integral_add_compl hE (centered_int θ hT u),centered_integral θ hT u,sub_add_cancel] at h3
  rw [heq]
  refine h3.trans_eq ?_
  unfold meanError; ring

/-- The full scalar hypothesis only bounds one complex expectation on a
good event. Cancellation across probes is allowed. The explicit residual
accounts for the two discarded tails.
Paper: A single scalar test for all mixed traces, page 12. -/
theorem weightedMean_of_traces (hθ : |θ|+4 ≤ log d) {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 1000000 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    {u A : ℝ} (hu : |u| ≤ d) {E : Set (MatE d)} (hE : MeasurableSet E)
    (ht : (stdGaussian (MatE d)).real Eᶜ ≤ 3/(d:ℝ)^18)
    (he : ∀ x ∈ E, SampleData (prefixCone v l) x)
    (hi : IntegrableOn (fun x => probePhase (prefixCone v l) u x * traceGap θ (prefixCone v l) x)
      E (stdGaussian (MatE d)))
    (hA : ‖∫ x in E, probePhase (prefixCone v l) u x * traceGap θ (prefixCone v l) x
      ∂stdGaussian (MatE d)‖ ≤ A) :
    let K := prefixCone v l
    ‖weightedMean θ K u - (meanCenter θ d + phaseFactor d u/8)*K.characteristic (u/d)‖ ≤
      meanError θ K 0 + (1/(d:ℝ)^4 + A/d) := by
  intro K
  let μ := stdGaussian (MatE d)
  let f := fun x => probePhase K u x * scalarGap θ K x
  let g := fun x => probePhase K u x * traceGap θ K x
  have hg : IntegrableOn (fun x => g x / d) E μ := hi.div_const _
  have hm := (PilotWidth.probePhase_continuous K u).measurable.mul (scalarGap_meas θ K)
  have hb (x : MatE d) (hx : x ∈ E) : ‖f x - g x / d‖ ≤ 1/(d:ℝ)^4 := by
    unfold f g
    rw [mul_div_assoc,← mul_sub,norm_mul,probePhase_norm,one_mul]
    exact scalarGap_trace hd hθ (GOE.Mixed.ContourData.ofSample (he x hx))
  have hf : IntegrableOn f E μ := by
    have hfg : IntegrableOn (fun x => f x - g x / d) E μ :=
      IntegrableOn.of_bound (measure_lt_top _ _) (hm.aestronglyMeasurable.sub hg.1) _
        ((ae_restrict_iff' hE).mpr (.of_forall hb))
    simpa only [sub_add_cancel] using hfg.fun_add hg
  refine weightedMean_scalar θ hθ v l hd hp hl hu ⟨E,hE,ht,he,hf,?_⟩
  have hfg := norm_setIntegral_le_of_norm_le_const (μ := μ) (measure_lt_top _ _) hb
  rw [integral_sub hf hg, integral_div] at hfg
  refine (norm_le_norm_sub_add (∫ x in E, f x ∂μ) ((∫ x in E, g x ∂μ)/d)).trans
    (add_le_add (hfg.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)) ?_)
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hA (by positivity)

/-- The variance fluctuation contributes the quadratic term of the
Gaussian multiplier. Paper: Successive sections, Section 6, equation (15). -/
theorem weightedMean_bound (hθ : |θ|+4 ≤ log d) {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 1000000 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hB : 0 ≤ B) (hb : TypicalWindow θ (prefixCone v l) B)
    {u : ℝ} (hu : |u| ≤ d) :
    let K := prefixCone v l
    ‖weightedMean θ K u - (meanCenter θ d + phaseFactor d u/8)*K.characteristic (u/d)‖ ≤
      meanError θ K B := by
  intro K
  refine (weightedMean_scalar θ hθ v l hd hp hl hu
    (scalarControl_of_window θ v l hd hp hl hB hb u)).trans_eq ?_
  unfold meanError fixedError inversionError
  ring

/-- The unweighted estimate is obtained by setting the frequency to
zero. Paper: Successive sections, Section 4, equation (7). -/
theorem mean_loss_refined (hθ : |θ|+4 ≤ log d) {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 1000000 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hB : 0 ≤ B) (hb : TypicalWindow θ (prefixCone v l) B) :
    let K := prefixCone v l
    |(∫ g, loss θ K (cutoffTime K) g ∂standardPointLaw d) - (1/2 + drift θ/d)| ≤
      meanError θ K B := by
  intro K
  have h := weightedMean_bound θ hθ v l hd hp hl hB hb (u:=0) (by simp)
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp' : 0 < log d := by linarith
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  have hT : 0 < cutoffTime K := by unfold PilotWidth.cutoffTime;positivity
  have hc : meanCenter θ d = ((1/2 + drift θ/d:ℝ):ℂ) := by simp [meanCenter]
  rw [mean_loss_eq θ K hT.le,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    ← hc,← integral_complex_ofReal]
  simpa [weightedMean,pairedMean,probePhase,phase,phaseFactor,SectionCone.characteristic,K] using h

end EllipsoidFitting.CriticalCLT.Level
