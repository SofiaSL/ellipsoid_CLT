import Ellipsoid.CLT.centered_losses
import Ellipsoid.CLT.loss_schedule

/-! # One fluctuation for several systems of cuts

The last assertion of Companion Proposition 8.3 supplies agreement of the centered
sums. For each system we keep its own endpoint, dimension correction and
predictable drift. The drift can be extended to the same deterministic
index for every system, even when the chosen levels depend on the past.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal
namespace EllipsoidFitting.CriticalCLT.CenteredLoss

variable {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
  {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
  {ρ : ℝ} {r : ℕ → ℕ}

/-- One system in the common case of Companion Lemma 8.4. The array gives the
normalized centered losses. At every cut before stopping, the predictable
loss minus the actual loss equals the entry of the array times d.
Paper: Companion Lemma 8.4. -/
structure System (P : ∀ d, Measure (Ω d)) (ρ : ℝ) (r : ℕ → ℕ) where
  n : ℕ → ℕ
  B : ℝ
  rows : ∀ d, Row (P d) (n d) B
  z : ℝ
  b : ℕ → ℝ
  D : ∀ d, ℕ → Ω d → ℝ
  mean : ∀ d, ℕ → Ω d → ℝ
  coeff : ∀ d, ℕ → Ω d → ℝ
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ d i ω, |coeff d i ω| ≤ C
  schedule : Tendsto (fun d => ((n d : ℝ) + r d - ρ * (d : ℝ)^2) / d) atTop (𝓝 z)
  initial : ∀ ε > 0, ∀ᶠ d in atTop, ∀ ω, |(D d 0 ω - ρ * (d : ℝ)^2) / d - b d| < ε
  survival : Tendsto (fun d => (P d).real {ω | ∃ i < n d,
    D d (i+1) ω - D d i ω + mean d i ω ≠ d * (rows d).X i ω}) atTop (𝓝 0)
  drift : ∀ ε > 0, Tendsto (fun d => (P d).real {ω | ε ≤ (∑ i ∈ range (n d),
    |mean d i ω - (1 + 2 * coeff d i ω / d)|) / d}) atTop (𝓝 0)

namespace System
variable (S : System P ρ r)

def fluctuation (d : ℕ) := total (S.rows d).X (S.n d)

def surplus (d : ℕ) (ω : Ω d) := (S.D d (S.n d) ω - (r d : ℝ)) / d

def shift (d : ℕ) (ω : Ω d) :=
  S.b d - S.z - 2 / (d : ℝ)^2 * ∑ i ∈ range ⌊ρ * (d : ℝ)^2⌋₊, S.coeff d i ω

omit [∀ d, IsProbabilityMeasure (P d)] in
private lemma telescope {d : ℕ} (hd : 0 < d) (ω : Ω d)
    (h : ∀ i < S.n d, S.D d (i+1) ω - S.D d i ω + S.mean d i ω = d * (S.rows d).X i ω) :
    S.surplus d ω - (S.shift d ω + S.fluctuation d ω) =
      ((S.D d 0 ω - ρ * (d : ℝ)^2) / d - S.b d) -
      (((S.n d : ℝ) + r d - ρ * (d : ℝ)^2) / d - S.z) -
      2 / (d : ℝ)^2 * ((∑ i ∈ range (S.n d), S.coeff d i ω) -
        ∑ i ∈ range ⌊ρ * (d : ℝ)^2⌋₊, S.coeff d i ω) -
      (∑ i ∈ range (S.n d), (S.mean d i ω - (1 + 2 * S.coeff d i ω / d))) / d := by
  have he := Finset.sum_congr (rfl : range (S.n d) = range (S.n d)) (fun i hi => h i (mem_range.mp hi))
  rw [sum_add_distrib, sum_range_sub (fun i => S.D d i ω), ← Finset.mul_sum] at he
  unfold surplus shift fluctuation total
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← Finset.sum_div,
    ← Finset.mul_sum, ← mul_div_cancel_left₀ (∑ i ∈ range (S.n d), (S.rows d).X i ω)
      (by positivity : (d:ℝ) ≠ 0), ← he]
  ring

/-- The predictable drift can be summed through the common index ⌊ρd²⌋.
The agreement hypothesis is the centered-difference conclusion of
Proposition 8.3 for this system and the reference system.
Paper: Companion Lemma 8.4, common surplus formula. -/
theorem common_surplus (hρ : 0 ≤ ρ)
    (hr : Tendsto (fun d => (r d : ℝ) / (d : ℝ)^2) atTop (𝓝 0))
    (Z : ∀ d, Ω d → ℝ)
    (hZ : ∀ ε > 0, Tendsto (fun d => (P d).real
      {ω | ε ≤ |S.fluctuation d ω - Z d ω|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun d => (P d).real
      {ω | ε ≤ |S.surplus d ω - (S.shift d ω + Z d ω)|}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨C, hC, hc⟩ := S.bound
  have hp : 0 < ε / 5 := by positivity
  have ht := (S.survival.add (S.drift _ hp)).add (hZ _ hp)
  simp only [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℕ), S.initial _ hp,
    (Metric.tendsto_nhds.mp S.schedule) _ hp, common_schedule hρ hr S.schedule hC _ hp]
    with d hd h0 hn hcoef
  refine le_trans ?_ (add_le_add (measureReal_union_le _ _) le_rfl)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω hw
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_contra! h
  have hq := hcoef (fun i => S.coeff d i ω) (fun i => hc d i ω)
  have hm : |(∑ i ∈ range (S.n d), (S.mean d i ω - (1 + 2 * S.coeff d i ω / d))) / d| < ε/5 := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _)
      (Nat.cast_nonneg d)) h.1.2
  have he := S.telescope hd ω h.1.1
  rw [Real.dist_eq] at hn
  specialize h0 ω
  have hz := h.2
  rw [abs_lt] at hq h0 hn hm hz
  change ε ≤ |S.surplus d ω - (S.shift d ω + Z d ω)| at hw
  exact hw.not_gt (abs_lt.mpr (by constructor <;> linarith only [he,hq,h0,hn,hm,hz]))

end System

/-- With common leading dimension ρd², one reference sum supplies the
fluctuation of every surplus. The diagonal variance and agreement of
the centered sums are the two inputs from Proposition 8.3.
Paper: Companion Lemma 8.4. -/
theorem common_fluctuation {ι : Type*} (S : ι → System P ρ r) (ref : ι)
    (hρ : 0 ≤ ρ) (hr : Tendsto (fun d => (r d : ℝ) / (d : ℝ)^2) atTop (𝓝 0))
    {v : ℝ} (hv : 2 * ρ ≤ v)
    (hvariance : ∀ ε > 0, Tendsto (fun d => (P d).real {ω |
      ε ≤ dist (total ((S ref).rows d).v ((S ref).n d) ω) (v - 2 * ρ)}) atTop (𝓝 0))
    (h₃ : Tendsto (fun d => ((S ref).rows d).thirdSum) atTop (𝓝 0))
    (h₂ : Tendsto (fun d => ((S ref).rows d).squareSum) atTop (𝓝 0))
    (hagree : ∀ i, ∀ ε > 0, Tendsto (fun d => (P d).real
      {ω | ε ≤ |(S i).fluctuation d ω - (S ref).fluctuation d ω|}) atTop (𝓝 0)) :
    TendstoInDistribution (S ref).fluctuation atTop id P (gaussianReal 0 (v - 2 * ρ).toNNReal) ∧
    ∀ i, ∀ ε > 0, Tendsto (fun d => (P d).real {ω |
      ε ≤ |(S i).surplus d ω - ((S i).shift d ω + (S ref).fluctuation d ω)|}) atTop (𝓝 0) := by
  refine ⟨gaussian_limit (S ref).rows ?_ h₃ h₂,
    fun i => (S i).common_surplus hρ hr _ (hagree i)⟩
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hv)]
  exact hvariance

end EllipsoidFitting.CriticalCLT.CenteredLoss
