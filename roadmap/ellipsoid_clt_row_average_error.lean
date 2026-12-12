import roadmap.ellipsoid_clt_row_phase
import roadmap.ellipsoid_clt_row_radial_average

/-!
# Averaging the refined characteristic decrement

First restrict to the joint length, power, and signed polynomial
tests. The change of Gaussian density controls the contribution of
the complement to the translated rays. On the joint event, radial
integration gives the quadratic characteristic coefficient.
-/

noncomputable section
open Real Set MeasureTheory ProbabilityTheory Matrix
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow RowVariation Spectral

variable {d : ℕ} {K : SectionCone (MatE d)} {B : ℝ}

open private PilotWidth.cutoff_size from roadmap.ellipsoid_clt_row_typical
open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail
open private PilotWidth.shift_budget from roadmap.ellipsoid_clt_row_shift
open private PilotWidth.phase_int from roadmap.ellipsoid_clt_row_phase

/-! ## Joint Gaussian test -/

theorem length_of_close (hd : 1 ≤ (d:ℝ)) (hp : 16 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ K.dimension) {x : MatE d}
    (hx : |‖K.proj x‖-√K.dimension| ≤ log d+10) : x ∈ lengthWindow K := by
  have h := PilotWidth.shift_budget hd hp hl
  have h1 : 0 ≤ log d := by linarith
  exact hx.trans ((le_add_of_nonneg_right (by positivity)).trans h)

private theorem joint_test {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 1000000 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hb : TypicalGap (prefixCone v l) B) :
    ∃ E : Set (MatE d), MeasurableSet E ∧ (stdGaussian (MatE d)).real Eᶜ ≤ 3/(d:ℝ)^18 ∧
      ∀ x ∈ E, SampleData (prefixCone v l) x ∧ GapBound (prefixCone v l) x B := by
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
  exact ⟨sample_of_powers v l (by omega) hp hl hw h1 h2,hc' x hz hx h2 h1⟩

private theorem omitted_cost {D T : ℝ} (hd : 1 ≤ D) (ht : T ≤ D) :
    T*(2*((1+8/D)/D^4) + D^4*(20/D^9)) ≤ 38/D^3 := by
  have hD : 0 < D := by linarith
  have h8 : 8/D ≤ 8 := (div_le_iff₀ hD).mpr (by linarith)
  have h1 : (1+8/D)/D^4 ≤ 9/D^4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : D^4*(20/D^9) ≤ 20/D^4 := by field_simp;linarith
  refine (mul_le_mul ht (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2)
    (by positivity) hD.le).trans_eq ?_
  field_simp
  ring

private theorem omitted_tail {E : Set (MatE d)} (hd : 4 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ K.dimension) (hs : ∀ x ∈ K, (toMat x).PosSemidef)
    (hE : MeasurableSet E) (hb : (stdGaussian (MatE d)).real Eᶜ ≤ 3/(d:ℝ)^18) :
    (∫ x in Eᶜ, pairedMean K (cutoffTime K) x ∂stdGaussian (MatE d)) ≤ 38/(d:ℝ)^3 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hD : 0 < (d:ℝ) := by linarith
  obtain ⟨hdp,hT,hu,hT'⟩ := PilotWidth.cutoff_size hd' (by linarith) hl (PilotWidth.dim_bound K)
  have h : Real.exp (-((d:ℝ)/16)) ≤ 1/(d:ℝ)^9 := by
    rw [one_div,← Real.exp_log (show 0 < (d:ℝ)^9 by positivity),← Real.exp_neg,
      Real.log_pow,Real.exp_le_exp]
    norm_num
    nlinarith only [hp,hdp]
  have hh (t : ℝ) (ht : |t| ≤ cutoffTime K) : shiftedException t E ≤ 10/(d:ℝ)^9 := by
    have h1 : 2*|t| ≤ √d := (mul_le_mul_of_nonneg_left ht (by norm_num)).trans hu
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt hD.le,mul_pow,sq_abs] at h2
    refine (shiftedException_le hd hE (by linarith : t^2 ≤ (d:ℝ)/4)
      (show 0 < (d:ℝ)^9 by positivity)).trans ?_
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl) h).trans_eq ?_
    field_simp
    ring
  refine (le_abs_self _).trans ((omitted_bound K (by omega)
    (fun x hx => (hs x hx).isHermitian) hE hT.le (show 0 < (d:ℝ)^4 by positivity) ?_).trans
      (omitted_cost hd' hT'))
  intro t ht
  refine (add_le_add (hh t (by rw [abs_of_pos ht.1];exact ht.2))
    (hh (-t) (by rw [abs_neg,abs_of_pos ht.1];exact ht.2))).trans_eq ?_
  ring

/-! ## Centering the loss and integrating the fluctuation -/

def meanCenter (d : ℕ) : ℂ := 1/2 + angularDrift/d

def fixedError (K : SectionCone (MatE d)) (B : ℝ) :=
  inversionError d (inverseWidth K) B*(2*log d) +
    (3*Real.exp 32+20000000000000)*(inverseWidth K)^3

def meanError (K : SectionCone (MatE d)) (B : ℝ) :=
  fixedError K B + (log d^10/K.dimension)/8 +
    (38/(d:ℝ)^3 + ‖meanCenter d‖ * (3/(d:ℝ)^18))

private def centered (K : SectionCone (MatE d)) (u : ℝ) (x : MatE d) :=
  probePhase K u x*(pairedMean K (cutoffTime K) x:ℂ) - meanCenter d * probePhase K u x

private theorem centered_int (hT : 0 < cutoffTime K) (u : ℝ) :
    Integrable (centered K u) (stdGaussian (MatE d)) :=
  (PilotWidth.phase_int K (pairedMean_int K hT.le) measurable_id u).sub
    ((probePhase_int K u).const_mul _)

private theorem complement_error {E : Set (MatE d)} (hd : 4 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ K.dimension) (hs : ∀ x ∈ K, (toMat x).PosSemidef)
    (hE : MeasurableSet E) (hb : (stdGaussian (MatE d)).real Eᶜ ≤ 3/(d:ℝ)^18)
    (hT : 0 < cutoffTime K) (u : ℝ) :
    ‖∫ x in Eᶜ, centered K u x ∂stdGaussian (MatE d)‖ ≤
      38/(d:ℝ)^3 + ‖meanCenter d‖ * (3/(d:ℝ)^18) := by
  have hi := (pairedMean_int K hT.le).integrableOn (s:=Eᶜ)
  have hj := integrable_const (μ:=(stdGaussian (MatE d)).restrict Eᶜ) ‖meanCenter d‖
  have hk : IntegrableOn (fun x => pairedMean K (cutoffTime K) x + ‖meanCenter d‖)
      Eᶜ (stdGaussian (MatE d)) := hi.add hj
  refine (norm_integral_le_of_norm_le hk (.of_forall fun x => ?_)).trans ?_
  · exact (norm_sub_le _ _).trans_eq (by rw [norm_mul,norm_mul,probePhase_norm,one_mul,
      mul_one,Complex.norm_real,Real.norm_of_nonneg (pairedMean_nonneg K _ _)])
  rw [integral_add hi hj,setIntegral_const,smul_eq_mul,mul_comm _ ‖meanCenter d‖]
  exact add_le_add (omitted_tail hd hp hl hs hE hb) (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

private theorem principal_error {E : Set (MatE d)} (hB : 0 ≤ B)
    (he : ∀ x ∈ E, SampleData K x ∧ GapBound K x B)
    (hT : 0 < cutoffTime K) (hp : 64000 ≤ log d) (u : ℝ)
    (hi : IntegrableOn (fun x => probePhase K u x * (probeDeviation K x:ℂ)) E
      (stdGaussian (MatE d))) :
    ‖(∫ x in E, centered K u x ∂stdGaussian (MatE d)) -
      (∫ x in E, probePhase K u x * (probeDeviation K x:ℂ) ∂stdGaussian (MatE d))/8‖ ≤
      fixedError K B := by
  have h1 : 0 < log d := by linarith
  have h2 : 0 ≤ fixedError K B := by unfold fixedError inversionError inverseWidth;positivity
  rw [← integral_div,← integral_sub (centered_int hT u).integrableOn (hi.div_const 8)]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x hx => ?_)).trans
    (mul_le_of_le_one_right h2 measureReal_le_one)
  obtain ⟨ha,hb⟩ := he x hx
  have h := ha.pairedPart_refined hB hb
  change ‖(pairedMean K (cutoffTime K) x:ℂ) - _‖ ≤ fixedError K B at h
  rw [show centered K u x - probePhase K u x * (probeDeviation K x:ℂ)/8 =
    probePhase K u x * ((pairedMean K (cutoffTime K) x:ℂ) -
      (1/2 + (probeDeviation K x:ℂ)/8 + angularDrift/d)) by unfold centered meanCenter;ring,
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
  ∫ x, probePhase K u x * (pairedMean K (cutoffTime K) x:ℂ) ∂stdGaussian (MatE d)

private theorem centered_integral (hT : 0 < cutoffTime K) (u : ℝ) :
    (∫ x, centered K u x ∂stdGaussian (MatE d)) =
      weightedMean K u - meanCenter d * K.characteristic (u/d) := by
  have hi : Integrable (fun x => probePhase K u x * (pairedMean K (cutoffTime K) x:ℂ))
      (stdGaussian (MatE d)) := PilotWidth.phase_int K (pairedMean_int K hT.le) measurable_id u
  unfold centered
  rw [integral_sub hi ((probePhase_int K u).const_mul _),integral_const_mul]
  rfl

/-- The variance fluctuation contributes the quadratic term of the
Gaussian multiplier. Paper: Successive sections, Section 6, equation (15). -/
theorem weightedMean_bound {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 1000000 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hB : 0 ≤ B) (hb : TypicalGap (prefixCone v l) B)
    {u : ℝ} (hu : |u| ≤ d) :
    let K := prefixCone v l
    ‖weightedMean K u - (meanCenter d + phaseFactor d u/8)*K.characteristic (u/d)‖ ≤
      meanError K B := by
  intro K
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
  have hD : 0 < (d:ℝ) := by linarith
  have hδ : (d:ℝ) ≤ K.dimension :=
    (le_mul_of_one_le_right hD.le (one_le_pow₀ (by linarith : 1 ≤ log d))).trans hl
  have hT : 0 < cutoffTime K := by
    have hδ' := hD.trans_le hδ
    have hp' : 0 < log d := by linarith
    unfold cutoffTime
    positivity
  have hs : ∀ x ∈ K, (toMat x).PosSemidef := fun x hx => ((mem_prefixCone v l x).mp hx).1
  obtain ⟨E,hE,ht,he⟩ := joint_test v l hd hp hl hb
  have ht' : (stdGaussian (MatE d)).real Eᶜ ≤ 1/(d:ℝ)^12 := by
    refine ht.trans ?_
    field_simp
    exact hd'.trans (le_self_pow₀ (by linarith) (by decide))
  obtain ⟨hi,hr⟩ := radialAverage (by omega) (by linarith) hs hδ hu E hE ht'
    (fun x hx => (he x hx).1.length)
  have h1 := principal_error hB he hT hp u hi
  have h2 := complement_error (by omega) hp hl hs hE ht hT u
  have heq : phaseFactor d u = 2*Complex.I*u/d := by
    rw [phaseFactor,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  have h3 := combine_error (m:=meanCenter d) h1 hr h2
  rw [integral_add_compl hE (centered_int hT u),centered_integral hT u,sub_add_cancel] at h3
  rw [heq]
  exact h3

/-- The unweighted estimate is obtained by setting the frequency to
zero. Paper: Successive sections, Section 4, equation (7). -/
theorem mean_loss_refined {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 1000000 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hB : 0 ≤ B) (hb : TypicalGap (prefixCone v l) B) :
    let K := prefixCone v l
    |(∫ g, loss K (cutoffTime K) g ∂standardPointLaw d) - (1/2 + angularDrift/d)| ≤
      meanError K B := by
  intro K
  have h := weightedMean_bound v l hd hp hl hB hb (u:=0) (by simp)
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp' : 0 < log d := by linarith
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  have hT : 0 < cutoffTime K := by unfold cutoffTime;positivity
  have hc : meanCenter d = ((1/2 + angularDrift/d:ℝ):ℂ) := by simp [meanCenter]
  rw [mean_loss_eq K hT.le,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    ← hc,← integral_complex_ofReal]
  simpa [weightedMean,pairedMean,probePhase,phase,phaseFactor,SectionCone.characteristic,K] using h

end EllipsoidFitting.CriticalCLT.PilotWidth
