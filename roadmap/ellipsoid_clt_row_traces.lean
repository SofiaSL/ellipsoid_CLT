import roadmap.ellipsoid_clt_goe_power_concentration
import roadmap.ellipsoid_clt_row_density

/-!
# A simultaneous good event for traces and directional powers

The normalized matrix here is √2 times the probe, so its moments target
the unit-variance semicircle. For powers exceeding the logarithm of the
dimension, the operator bound absorbs the dimension factor.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Matrix Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow Graph.OriginalEstimatesProof
namespace Spectral

variable {d : ℕ}

/-! ## Ordinary traces in the variance-one normalization -/

def PurePowers (g : MatE d) : Prop :=
  ∀ n : ℕ, |(GOE.normalized g ^ n).trace - d*unitSemicircleMoment n| ≤ 4*log d*128^n

theorem reference_power (n : ℕ) : |unitSemicircleMoment n| ≤ 32^n := by
  apply le_trans _ (GOE.envelope_upper n)
  simpa [GOE.reference,GOE.productBound] using GOE.reference_bound [n]

private theorem log_degree {D : ℝ} (hd : 0 < D) (hp : 32000 ≤ log D) {n : ℕ}
    (hn : (n:ℝ) ≤ log D) : (2*(n:ℝ)+2)^5 ≤ D := by
  have hu := Real.pow_div_factorial_le_exp (log D) (show 0 ≤ log D by linarith) 10
  rw [Real.exp_log hd] at hu
  norm_num [Nat.factorial] at hu
  refine (pow_le_pow_left₀ (by positivity) (show 2*(n:ℝ)+2 ≤ 3*log D by linarith) 5).trans
    (le_trans ?_ hu)
  rw [mul_pow,le_div_iff₀ (by norm_num),show log D ^ 10 = log D^5 * log D^5 by ring]
  have hx := pow_le_pow_left₀ (by norm_num) hp 5
  linarith only [mul_le_mul_of_nonneg_left
    (show 243*3628800 ≤ log D^5 by linarith only [hx]) (show 0 ≤ log D^5 by linarith only [hx])]

theorem trace_operator {A : Mat d} (ha : A.IsHermitian) : |A.trace| ≤ d*‖A‖ := by
  exact (GOE.trace_frob_bound _).trans ((mul_le_mul_of_nonneg_left
    (frob_le_operator ha) (Real.sqrt_nonneg _)).trans_eq
      (by rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity)]))

private theorem pure_large (hd : 0 < d) (hp : 32000 ≤ log d)
    {g : MatE d} (hg : ‖probeMatrix g‖ ≤ 2) (n : ℕ) (hn : log d ≤ n) :
    |(GOE.normalized g ^ n).trace - d*unitSemicircleMoment n| ≤ 4*log d*128^n := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hu : (d:ℝ) ≤ 3^n := by
    have h := Real.exp_le_exp.mpr hn
    rw [Real.exp_log hD,← mul_one (n:ℝ),Real.exp_nat_mul] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) n)
  have hh : (GOE.normalized g).IsHermitian := by
    rw [GOE.normalized_probe]
    exact (probe_symmetric _).smul (IsSelfAdjoint.all _)
  have hb : |(GOE.normalized g ^ n).trace| ≤ (d:ℝ)*32^n :=
    (trace_operator (hh.pow n)).trans (mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) ((GOE.normalized_norm hg).trans (by norm_num)) _)) hD.le)
  have hs : (d:ℝ)*32^n ≤ 128^n := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (32:ℝ)^n)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos hD]
  refine (add_le_add (hb.trans hs)
    ((mul_le_mul_of_nonneg_left (reference_power n) hD.le).trans hs)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ 4*log d by linarith)
    (by positivity : 0 ≤ (128:ℝ)^n)]

/-! ## Uniform control of both power families -/

private def badPower (d n : ℕ) : Set (MatE d) := {g : MatE d | (n:ℝ) ≤ log d ∧ ‖probeMatrix g‖ ≤ 2 ∧
    4 * log d * (64:ℝ)^n ≤ |(GOE.normalized g ^ n).trace - d*unitSemicircleMoment n|}

private theorem badPower_measurable (d n : ℕ) : MeasurableSet (badPower d n) := by
    have ht := continuous_toMat (d := d)
    have hc : Continuous (fun g : MatE d => |(GOE.normalized g ^ n).trace - d*unitSemicircleMoment n|) := by
      unfold GOE.normalized symPart
      fun_prop
    by_cases hn : (n:ℝ) ≤ log d
    · simp only [badPower,hn,true_and]
      exact (measurableSet_le probe_continuous.norm.measurable measurable_const).inter
        (measurableSet_le measurable_const hc.measurable)
    simp [badPower,hn]

private theorem badPower_bound (hd' : 0 < d) (hp : 32000 ≤ log d) (n : ℕ) :
    (stdGaussian (MatE d)).real (badPower d n) ≤ 2/(d:ℝ)^50 := by
    have hD' : 0 < (d:ℝ) := by exact_mod_cast hd'
    by_cases hn : (n:ℝ) ≤ log d
    · simp only [badPower,hn,true_and]
      exact GOE.power_concentration hd' hp n hn (log_degree hD' hp hn)
    simp [badPower,hn]
    positivity

private theorem rate {D : ℝ} (hd : 1000000 ≤ D) :
    18/D^49+D*(2/D^50) ≤ 1/D^18 := by
  have : 0 < D := by linarith
  field_simp
  linarith [show D ≤ D^31 by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ D) (show 1 ≤ (31:ℕ) by decide)]

theorem typical_powers (K : SectionCone (MatE d)) (hd : 1000000 ≤ d) (hp : 32000 ≤ log d)
    (hk : ∀ v ∈ K, (toMat v).IsSymm) :
    ∃ D : Set (MatE d), MeasurableSet D ∧ (stdGaussian (MatE d)).real Dᶜ ≤ 1/(d:ℝ)^18 ∧
      ∀ g ∈ D, DirectionalPowers K g ∧ PurePowers g := by
  obtain ⟨D,hD,hb,he⟩ := directional_powers K hd hp hk
  have hd' : 0 < d := by omega
  have hd'' : 1000000 ≤ (d:ℝ) := by exact_mod_cast hd
  have hD' : 0 < (d:ℝ) := by linarith
  have hp' : 0 ≤ log d := by linarith
  let A := badPower d
  have hm := badPower_measurable d
  have ha := badPower_bound hd' hp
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
  exact pure_large hd' hp (he g hg').1 n hn

end Spectral

namespace PilotWidth
open Spectral

/-- In the truncated row estimate it suffices to deduce the deterministic
trace tests from simultaneous control of the powers for an ordinary probe.
Paper: Successive sections, Sections 2–4, equations (4) and (7). -/
theorem truncatedEstimate_of_powers {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (ht : ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), ∀ v : Fin (m d) → Fin d → ℝ,
      |offset l v| ≤ band d → ∀ x ∈ lengthWindow (prefixCone v l),
      DirectionalPowers (prefixCone v l) x → PurePowers x → ProbeTraces (prefixCone v l) x) :
    TruncatedEstimate m := by
  apply truncatedEstimate_of_gaussian hm
  filter_upwards [ht,eventually_ge_atTop 1000000,log_atTop.eventually_ge_atTop 32000]
    with d h hd hp
  intro l hl v hv
  obtain ⟨D,hD,hb,he⟩ := typical_powers (prefixCone v l) hd hp
    (fun x hx => isHermitian_iff_isSymm.mp ((mem_prefixCone v l x).mp hx).1.isHermitian)
  exact ⟨D,hD,hb,fun x hx hw => h l hl v hv x hw (he x hx).1 (he x hx).2⟩

end PilotWidth
end EllipsoidFitting.CriticalCLT
