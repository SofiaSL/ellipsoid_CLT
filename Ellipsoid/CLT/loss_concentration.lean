import Ellipsoid.CLT.loss_convexity
import Ellipsoid.CLT.loss_endpoints

/-! # Concentration of the test function at the stopping index

Apply the quantitative Jensen bound to the two real test functions. Their
means converge to c and c⁴, and the second test is uniformly close to the
fourth power of the first, even on paths that stop before the reserve.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth

variable {d n : ℕ} {m : ℕ → ℕ}

private lemma halt_meas : Measurable (haltAt : Sample d n → ℕ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have he : (haltAt : Sample 0 n → ℕ) = fun _ => haltAt (0 : Sample 0 n) :=
      funext fun v => congrArg haltAt (Subsingleton.elim v _)
    rw [he]
    exact measurable_const
  exact measurable_of_Ioi (measurable_active hd)

private lemma measurable_stopped_real {Ω : Type*} [MeasurableSpace Ω] {k : Ω → ℕ}
    (hk : Measurable k) (f : ℕ → Ω → ℂ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun v => (f (k v) v).re) := by
  have hm : Measurable (fun p : Ω × ℕ => f p.2 p.1) :=
    measurable_from_prod_countable_left hf
  exact Complex.continuous_re.measurable.comp (hm.comp (measurable_id.prodMk hk))

/-- A stopping index no later than the error, width and variance caps.
The decision to take row i is unchanged when that row is redrawn. -/
structure Checkpoint (d n : ℕ) where
  time : Sample d n → ℕ
  le : ∀ v, time v ≤ haltAt v
  meas : Measurable time
  past : ∀ v (i : Fin n) g, i.val < time (Function.update v i g) ↔ i.val < time v

def Checkpoint.last : Checkpoint d n where
  time := haltAt
  le _ := le_rfl
  meas := halt_meas
  past v i g := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Subsingleton.elim (Function.update v i g) v]
    exact active_update hd v i g

lemma Checkpoint.le_count (τ : Checkpoint d n) (v : Sample d n) :
    τ.time v ≤ pilotCount d n :=
  (τ.le v).trans (halt_le v)

lemma Checkpoint.bounds (τ : Checkpoint d n) (v : Sample d n) :
    spent (τ.time v) v ≤ 1 ∧ bracket (τ.time v) v ≤ 4 :=
  ⟨(spent_mono v (τ.le v)).trans (halt_bounds v).1,
   (bracket_mono v (τ.le v)).trans (halt_bounds v).2⟩

/-- The real part of the first stopped test function converges in probability
to its initial limit. Only its expectation and that of the second test need
to be transported along the cuts.
Paper: Companion Proposition 8.3 (diagonal variance). -/
theorem testCF_concentration (τ : ∀ d, Checkpoint d (m d))
    (h : ∀ t : ℝ, t = 1 ∨ t = 2 →
      Tendsto (fun d => ∫ v, (testCF t ((τ d).time v) v).re ∂pilotLawMeasure d (m d))
        atTop (𝓝 (Real.exp (-t^2 * ((sigmaSq + 1/2)/2))))) :
    ∀ ε > 0, Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ε ≤ |(testCF 1 ((τ d).time v) v).re - Real.exp (-((sigmaSq + 1/2)/2))|})
      atTop (𝓝 0) := by
  let f := fun (t : ℝ) (d : ℕ) (v : Sample d (m d)) => (testCF t ((τ d).time v) v).re
  have hb (t : ℝ) (d : ℕ) (v : Sample d (m d)) : |f t d v| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (testCF_bound _ _ _)
  refine fourth_concentration (fun d => pilotLawMeasure d (m d)) (f 1) (f 2)
    (Real.exp_pos _)
    (fun d => measurable_stopped_real (τ d).meas (testCF 1) (testCF_meas 1))
    (fun d => measurable_stopped_real (τ d).meas (testCF 2) (testCF_meas 2))
    (hb 1) (hb 2) ?_ ?_ ?_
  · simpa only [f, one_pow, neg_mul, one_mul] using h 1 (Or.inl rfl)
  · rw [← Real.exp_nat_mul,
      show ((4:ℕ):ℝ) * (-((sigmaSq + 1/2)/2)) = -2^2 * ((sigmaSq + 1/2)/2) by norm_num]
    exact h 2 (Or.inr rfl)
  intro δ hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [testCF_fourth _ (half_pos hδ)] with d hd
  have he : {v | δ ≤ |f 2 d v - f 1 d v ^ 4|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v => not_le.mpr ((hd v ((τ d).time v)).trans_lt
      (half_lt_self hδ))
  rw [he, measureReal_empty]

end EllipsoidFitting.CriticalCLT.PilotWidth
