import Ellipsoid.CLT.light_game

/-! # Conditioning on a prescribed head in the light-tail game

The event that all the directions win is closed. This lets us apply
Fubini without choosing measurable nets in the constrained test sphere.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Separator.Light
open Offset TighterWindow

variable {d m : ℕ}

private theorem closed_wins (H : Finset (Fin m)) (U : Set (Fin m → ℝ)) :
    IsClosed {v : Fin m → Point d | Wins v H U} := by
  simp only [Wins,Set.ofPred_forall]
  refine isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  let K := Metric.sphere (0 : MatE d) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let B : Set ((Fin m → Point d) × K) :=
    {z | (toMat z.2.val).IsHermitian ∧ ‖toMat z.2.val‖ ≤ 10 / √d ∧
      (∀ i ∈ H, ⟪Offset.feature (z.1 i),z.2.val⟫ = (0:ℝ)) ∧
      (d:ℝ)/100 ≤ rowScore z.1 w z.2.val}
  have ht : Continuous (fun z : (Fin m → Point d) × K => toMat z.2.val) :=
    continuous_toMat.comp (continuous_subtype_val.comp continuous_snd)
  have hrow (i : Fin m) : Continuous
      (fun z : (Fin m → Point d) × K => ⟪Offset.feature (z.1 i),z.2.val⟫) := by
    unfold Offset.feature ofMat rankOneRow
    fun_prop
  have hcl : IsClosed B := by
    simp only [B,Set.ofPred_and,Set.ofPred_forall]
    refine (isClosed_eq ht.matrix_conjTranspose ht).inter
      ((isClosed_le ht.norm continuous_const).inter
        ((isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (hrow i) continuous_const).inter (isClosed_le continuous_const ?_)))
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hrow i)
  convert isClosedMap_fst_of_compactSpace B hcl using 1
  ext v
  constructor
  · rintro ⟨X,⟨hn,hs,ho,hh⟩,hw⟩
    have hx : X ∈ K := by rw [Metric.mem_sphere,dist_zero_right]; exact hn
    exact ⟨(v,⟨X,hx⟩),⟨hs,ho,hh,hw⟩,rfl⟩
  · rintro ⟨⟨v,X⟩,⟨hs,ho,hh,hw⟩,rfl⟩
    have hx := X.property
    rw [Metric.mem_sphere,dist_zero_right] at hx
    exact ⟨X.val,⟨hx,hs,ho,hh⟩,hw⟩

/-- A bound for every realization of the frozen rows gives the same
unconditional failure probability. Paper: Proposition 3.14 (related estimate). -/
theorem condition_bound (H : Finset (Fin m)) (U : Set (Fin m → ℝ)) {p : ℝ}
    (h : ∀ v : Fin m → Point d, (iid (stdGaussianPi d) m).real
      {x | (∀ i, Soft.Regular (redraw H v x i)) ∧ ¬ Wins (redraw H v x) H U} ≤ p) :
    (iid (stdGaussianPi d) m).real {v | (∀ i, Soft.Regular (v i)) ∧ ¬ Wins v H U} ≤ p := by
  let μ := iid (stdGaussianPi d) m
  let T (z : (Fin m → Point d) × (Fin m → Point d)) := redraw H z.1 z.2
  let E := {v : Fin m → Point d | (∀ i, Soft.Regular (v i)) ∧ ¬ Wins v H U}
  have hT : MeasurePreserving T (μ.prod μ) μ := redraw_preserving H
  have hE : MeasurableSet E := by
    change MeasurableSet ({v : Fin m → Point d | ∀ i, Soft.Regular (v i)} ∩
      {v | Wins v H U}ᶜ)
    refine MeasurableSet.inter ?_ (closed_wins (d:=d) H U).measurableSet.compl
    simp only [Soft.Regular,Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const
  have hET : MeasurableSet (T ⁻¹' E) := hE.preimage hT.measurable
  change μ.real E ≤ p
  rw [measureReal_def,← hT.measure_preimage hE.nullMeasurableSet,Measure.prod_apply hET,
    ← integral_toReal (measurable_measure_prodMk_left hET).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (integrable_const p) (ae_of_all _ fun v => h v)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

end EllipsoidFitting.CriticalCLT.Separator.Light
