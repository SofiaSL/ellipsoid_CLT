import roadmap.critical_signed_trace_tail

/-! # A common measurable event for all retained collision operators -/

open MeasureTheory
open scoped Matrix.Norms.L2Operator Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph

/-- On a common event all the operator errors satisfy their individual bounds.
Its complement costs the sum of the individual failure probabilities. -/
theorem common_collision_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d L : ℕ} (A B : ℕ → Ω → Mat d) {r p : ℝ} (hp : 0≤ p)
    (cuts : ∀j∈Finset.Icc 2 L, μ {v | r<‖A j v-B j v‖} ≤ ENNReal.ofReal p) :
    ∃G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ (L:ℝ)*p ∧
      ∀v∈G, ∀j∈Finset.Icc 2 L, ‖A j v-B j v‖≤ r := by
  let I := Finset.Icc 2 L
  let F (j : ℕ) := {v | r<‖A j v-B j v‖}
  let V := ⋃j∈I,F j
  let E := toMeasurable μ V
  refine ⟨Eᶜ,(measurableSet_toMeasurable μ V).compl,?_,?_⟩
  · rw [compl_compl]
    change (μ (toMeasurable μ V)).toReal ≤ _
    rw [measure_toMeasurable]
    apply (measureReal_biUnion_finset_le (μ:=μ) I F).trans
    have ht j (hj : j∈I) : μ.real (F j) ≤ p :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (cuts j hj)).trans_eq (ENNReal.toReal_ofReal hp)
    have hcard : (I.card:ℝ)≤ L := by
      exact_mod_cast (by simp [I,Nat.card_Icc] <;> omega : I.card≤ L)
    apply (Finset.sum_le_sum ht).trans
    simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard hp
  · intro v hv j hj
    apply le_of_not_gt
    intro hbad
    exact hv (subset_toMeasurable μ V (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hbad⟩⟩))

end EllipsoidFitting.Roadmap.CriticalGram
