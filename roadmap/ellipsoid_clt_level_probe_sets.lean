import roadmap.ellipsoid_clt_level_escape
import roadmap.ellipsoid_clt_row_average_error

/-!
# Gaussian probe events at fixed levels

The stronger polynomial probability available in the individual power
bounds permits an escape estimate with exponent sixteen. We retain
this estimate for comparing successive dimensions at different levels.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix Set
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Spectral
open PilotWidth (SampleData sample_of_powers length_of_close cutoffTime log_atTop)

variable {d : ℕ} {K : SectionCone (MatE d)}

open private Spectral.badPower Spectral.badPower_measurable Spectral.badPower_bound
  Spectral.pure_large from roadmap.ellipsoid_clt_row_traces
open private PilotWidth.cutoff_size from roadmap.ellipsoid_clt_row_typical
open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail

/-! ## Stronger rate for the joint power event -/

private theorem rate {D : ℝ} (hd : 1000000 ≤ D) :
    18/D^49+D*(2/D^50) ≤ 1/D^36 := by
  have : 0 < D := by linarith
  field_simp
  linarith [show D ≤ D^13 by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ D) (show 1 ≤ (13:ℕ) by decide)]

private theorem strong_powers (K : SectionCone (MatE d)) (hd : 1000000 ≤ d) (hp : 32000 ≤ log d)
    (hk : ∀ v ∈ K, (toMat v).IsSymm) :
    ∃ D : Set (MatE d), MeasurableSet D ∧ (stdGaussian (MatE d)).real Dᶜ ≤ 1/(d:ℝ)^36 ∧
      ∀ g ∈ D, DirectionalPowers K g ∧ PurePowers g := by
  obtain ⟨D,hD,hb,he⟩ := directional_powers K hd hp hk
  have hd' : 0 < d := by omega
  have hd'' : 1000000 ≤ (d:ℝ) := by exact_mod_cast hd
  have hD' : 0 < (d:ℝ) := by linarith
  have hp' : 0 ≤ log d := by linarith
  let A := Spectral.badPower d
  have hm := Spectral.badPower_measurable d
  have ha := Spectral.badPower_bound hd' hp
  let S := ⋃ i : Fin d, A i.val
  refine ⟨(Dᶜ ∪ S)ᶜ,(hD.compl.union (MeasurableSet.iUnion fun i : Fin d => hm i.val)).compl,?_,?_⟩
  · have hu : (stdGaussian (MatE d)).real S ≤ (d:ℝ)*(2/(d:ℝ)^50) := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
        (fun (i : Fin d) _ => ha i.val)).trans_eq ?_)
      simp
    rw [compl_compl]
    refine (measureReal_union_le _ _).trans ((add_le_add hb hu).trans ?_)
    exact rate hd''
  intro g hg
  have hg' : g ∈ D := by
    by_contra hn
    exact hg (Or.inl hn)
  refine ⟨he g hg',fun n => ?_⟩
  rcases le_total (n:ℝ) (log d) with hn|hn
  · have hnd : n < d := by exact_mod_cast hn.trans_lt (show log d < d by linarith [Real.log_le_sub_one_of_pos hD'])
    have hs : g ∉ A n := fun ha => hg (Or.inr (mem_iUnion.mpr ⟨⟨n,hnd⟩,ha⟩))
    refine le_trans (b := 4*log d*64^n) ?_ ?_
    · exact le_of_not_ge (fun hw => hs ⟨hn,(he g hg').1,hw⟩)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  exact Spectral.pure_large hd' hp (he g hg').1 n hn

private theorem joint_test {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 1000000 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    :
    ∃ E : Set (MatE d), MeasurableSet E ∧ (stdGaussian (MatE d)).real Eᶜ ≤ 2/(d:ℝ)^36 ∧
      ∀ x ∈ E, SampleData (prefixCone v l) x := by
  let K := prefixCone v l
  let μ := stdGaussian (MatE d)
  let D := {x | |‖K.proj x‖-√K.dimension| ≤ log d+10}
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
  have hD : 0 < (d:ℝ) := by linarith
  have hm : MeasurableSet D :=
    measurableSet_le (K.continuous_proj.norm.measurable.sub_const _).abs measurable_const
  have hr : μ.real Dᶜ ≤ 1/(d:ℝ)^36 := by
    refine (measureReal_mono (fun x hx => show log d+10 ≤ |‖K.proj x‖-√K.dimension| from le_of_not_ge hx)).trans
      ((K.projection_length_tail (t:=log d) (by linarith)).trans ?_)
    have h1 : Real.exp (-(log d^2/8)) ≤ 1/(d:ℝ)^37 := by
      rw [one_div,← Real.exp_log (show 0 < (d:ℝ)^37 by positivity),← Real.exp_neg,
        Real.log_pow,Real.exp_le_exp]
      norm_num
      nlinarith only [hp]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    field_simp
    exact hd'
  have hs : ∀ x ∈ K, (toMat x).IsSymm :=
    fun x hx => isHermitian_iff_isSymm.mp ((mem_prefixCone v l x).mp hx).1.isHermitian
  obtain ⟨A,hA,ha,ha'⟩ := strong_powers K hd (by linarith) hs
  refine ⟨D ∩ A,hm.inter hA,?_,?_⟩
  · rw [compl_inter]
    refine (measureReal_union_le _ _).trans
      ((add_le_add hr ha).trans_eq ?_)
    ring
  rintro x ⟨hx,hy⟩
  obtain ⟨h1,h2⟩ := ha' x hy
  have hw := length_of_close (by linarith) (by linarith) hl (x:=x) hx
  exact sample_of_powers v l (by omega) hp hl hw h1 h2


/-! ## Escape of the two rays -/

theorem escape (a : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {n : ℕ} (v : Fin n → Fin d → ℝ) (l : ℕ),
      let K := prefixCone v l
      let T := cutoffTime K
      (d:ℝ)*log d^126 ≤ K.dimension → escapeProbability a K T ≤ 1/(d:ℝ)^16 := by
  filter_upwards [log_atTop.eventually_ge_atTop 64000,log_atTop.eventually_ge_atTop (|a|+4),
    eventually_ge_atTop 1000000] with d hp ha hd
  intro n v l K T hl
  obtain ⟨E,hE,hb,hg⟩ := joint_test v l hd hp hl
  have hd' : 1000000 ≤ (d:ℝ) := by exact_mod_cast hd
  have hD : 0 < (d:ℝ) := by linarith
  have ha' : |a| ≤ d := by linarith [Real.log_le_sub_one_of_pos hD]
  obtain ⟨hdp,hT,hu,_⟩ := PilotWidth.cutoff_size (by linarith : 1 ≤ (d:ℝ))
    (by linarith) hl (PilotWidth.dim_bound K)
  have h : Real.exp (-((d:ℝ)/16)) ≤ 1/(d:ℝ)^18 := by
    rw [one_div,← Real.exp_log (show 0 < (d:ℝ)^18 by positivity),← Real.exp_neg,
      Real.log_pow,Real.exp_le_exp]
    norm_num
    nlinarith only [hp,hdp]
  have hh (t : ℝ) (ht : |t| ≤ T) : shiftedException a t E ≤ 9/(d:ℝ)^18 := by
    have h1 : 2*|t| ≤ √d := (mul_le_mul_of_nonneg_left ht (by norm_num)).trans hu
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt hD.le,mul_pow,sq_abs] at h2
    refine (shiftedException_le a (by omega) ha' hE (by linarith : t^2 ≤ (d:ℝ)/4)
      (show 0 < (d:ℝ)^18 by positivity)).trans ?_
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl) h).trans_eq ?_
    field_simp
    ring
  apply escape_of_samples a K (by omega) ha hp hT hE _ hg
  refine (add_le_add (hh T (by rw [abs_of_pos (show 0 < T from hT)]))
    (hh (-T) (by rw [abs_neg,abs_of_pos (show 0 < T from hT)]))).trans ?_
  field_simp
  nlinarith only [hd']

end EllipsoidFitting.CriticalCLT.Level
