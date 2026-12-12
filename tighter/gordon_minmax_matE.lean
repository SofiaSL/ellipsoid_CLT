import tighter.gordon_escape_compact
import tighter.gordon_escape_bridge
import tighter.gaussian_opnorm

/-!
# Gordon's min-max lower tail: `GordonMinMaxStatement E` (proved)

For any finite-dimensional real inner product space `E`, `gordonMinMax_holds E` proves
`GordonMinMaxStatement E` without hypotheses. It assembles the following.

* A01's compact Gordon inequality `gordon_bilinear_compact`, whose finite form is derived from the
  probability comparison `gordon_comparison`, and its lower tail `Phi_lower_tail` (sharp TIS).
* A01's bridge `designMeasure_apply`, `gaussWidth_eq`, `gaussNormMean_eq` and `coordSet`
  (`tighter/gordon_escape_bridge.lean`).
* Here: the inclusion of the min-max event in `{Phi ≤ θ}`, and `θ ≤ E Phi - t`.

Corollary `fit_final_unconditional`: FIT_G with no analytic hypothesis.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp Real
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem isCompact_unitSphere (k : ℕ) : IsCompact (unitSphere k) := by
  have hsub : unitSphere k ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
    intro u hu a _
    exact abs_le.mp (abs_le_one_of_mem_unitSphere hu a)
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
  exact isClosed_eq (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2)
    continuous_const

/-- **Gordon's min-max lower tail, proved.** -/
theorem gordonMinMax_holds : GordonMinMaxStatement E := by
  intro k T hTc hTne hT1 t ht
  set q := Module.finrank ℝ E
  set U := unitSphere k
  set V := coordSet E T
  set θ := gaussWidth T - gaussNormMean k - t
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- no unit vector in `ℝ⁰`
    have : {X : Fin 0 → E | ∃ z : Fin 0 → ℝ, ∑ i, z i ^ 2 = 1 ∧
        ∀ v ∈ T, ∑ i, z i * ⟪X i, v⟫ ≤ gaussWidth T - gaussNormMean 0 - t} = ∅ := by
      ext X; simp
    rw [this, measure_empty]; exact bot_le
  have hUne : U.Nonempty := ⟨Pi.single ⟨0, hk⟩ 1, single_mem_unitSphere _⟩
  have hVne : V.Nonempty := hTne.image _
  have hVs : V ⊆ unitSphere q := coordSet_subset_unitSphere hT1
  have hVc : IsCompact V := isCompact_coordSet hTc
  have hpair : ∀ (y : Fin k × Fin q → ℝ) (z : Fin k → ℝ) (v : E),
      ∑ i, z i * ⟪designEquiv E k y i, v⟫ =
        bil y z (fun a => ⟪stdOrthonormalBasis ℝ E a, v⟫) := by
    intro y z v
    simp only [bil, designEquiv_apply, sum_inner, real_inner_smul_left, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro a _
    ring
  -- the event, in coordinates, is contained in `{Phi ≤ θ}`
  have hsub : {y : Fin k × Fin q → ℝ | designEquiv E k y ∈ {X : Fin k → E |
      ∃ z : Fin k → ℝ, ∑ i, z i ^ 2 = 1 ∧ ∀ v ∈ T, ∑ i, z i * ⟪X i, v⟫ ≤ θ}} ⊆
      {y | Phi U V y ≤ θ} := by
    rintro y ⟨z, hz, hzv⟩
    show Phi U V y ≤ θ
    have hsup : sSup ((fun v => bil y z v) '' V) ≤ θ := by
      refine csSup_le (hVne.image _) ?_
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      show bil y z (fun a => ⟪stdOrthonormalBasis ℝ E a, v⟫) ≤ θ
      rw [← hpair]; exact hzv v hv
    refine le_trans (csInf_le ?_ ⟨z, hz, rfl⟩) hsup
    obtain ⟨c0, hc0⟩ := hVne
    refine ⟨-(gordonL1 y), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h1 := abs_bil_le y hu (hVs hc0)
    have h2 : bil y u c0 ≤ sSup ((fun v => bil y u v) '' V) :=
      le_csSup ⟨gordonL1 y, by
        rintro _ ⟨v, hv, rfl⟩
        exact (le_abs_self _).trans (abs_bil_le y hu (hVs hv))⟩ ⟨c0, hc0, rfl⟩
    linarith [neg_abs_le (bil y u c0)]
  -- Gordon in expectation and the TIS tail
  have hG := gordon_bilinear_compact (isCompact_unitSphere k) hVc hUne hVne (fun u hu => hu) hVs
  have hθ : θ ≤ ∫ y, Phi U V y ∂stdGaussianOn (Fin k × Fin q) - t := by
    simp only [θ]; rw [gaussWidth_eq, gaussNormMean_eq]; linarith
  have htail := Phi_lower_tail hUne hVne (fun u hu => hu) hVs t
  rw [designMeasure_apply]
  calc stdGaussianOn (Fin k × Fin q) _ ≤ stdGaussianOn (Fin k × Fin q) {y | Phi U V y ≤ θ} :=
        measure_mono hsub
    _ ≤ stdGaussianOn (Fin k × Fin q)
          {y | Phi U V y ≤ ∫ z, Phi U V z ∂stdGaussianOn (Fin k × Fin q) - t} :=
        measure_mono fun y hy => le_trans hy hθ
    _ ≤ ENNReal.ofReal (exp (-(max t 0) ^ 2 / 2)) := htail
    _ ≤ ENNReal.ofReal (2 * exp (-t ^ 2 / 4)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [max_eq_left ht]
        have : exp (-t ^ 2 / 2) ≤ exp (-t ^ 2 / 4) := exp_le_exp.mpr (by nlinarith [sq_nonneg t])
        linarith [exp_pos (-t ^ 2 / 4)]

end general

/-- **FIT_G, unconditional.** -/
theorem fit_final_unconditional {d k : ℕ} {f : ℝ} (hd : 90000 ≤ d) (hf0 : 0 < f) (hf1 : f ≤ 1)
    (hfd : 72 ≤ f * d) (hk : (k : ℝ) ≤ (1 - f) * muD d) :
    designMeasure (MatE d) k {X | ¬ HasWellConditionedFit d f X} ≤
      ENNReal.ofReal (2 * Real.exp (-(f ^ 2 * (d : ℝ) ^ 2 / 1024))) :=
  fit_final_gordon_only gordonMinMax_holds hd hf0 hf1 hfd hk

end EllipsoidFitting.TighterWindow
