import roadmap.ellipsoid_clt_separator_frozen

/-!
# Conditioning on each sparse head

A fixed-head failure is measurable by projection over the compact trace
slice. The restriction to good Gaussian gaps can be arbitrary. It is
enough that it forces the conditional failure probability to be small.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Separator
open Offset TighterWindow
open private compact_pilot_slice from roadmap.ellipsoid_clt_last_block

variable {d m : ℕ}

private theorem closed_head (H : Finset (Fin m)) :
    IsClosed {v : Fin m → Point d | HeadMargin v H} := by
  simp only [HeadMargin, Set.ofPred_forall]
  refine isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  let K := {X : Mat d | InSectionCone (0 : Fin m → Point d) 0 X ∧ X.trace = 1}
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compact_pilot_slice _ _)
  let B : Set ((Fin m → Point d) × K) :=
    {z | (∀ i ∈ H, z.1 i ⬝ᵥ (z.2.val *ᵥ z.1 i) = 1 - 4 / (d : ℝ)) ∧
      lastScore z.1 w z.2.val ≤ 0}
  have hcl : IsClosed B := by
    simp only [B,Set.ofPred_and,Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ?_ continuous_const).inter (isClosed_le ?_ continuous_const)
    · exact (by fun_prop : Continuous (fun z : (Fin m → Point d) × K => z.1 i)).dotProduct
        ((by fun_prop : Continuous (fun z : (Fin m → Point d) × K => z.2.val)).matrix_mulVec
          (by fun_prop))
    · unfold lastScore
      apply continuous_finsetSum
      intro i _
      exact continuous_const.mul (((by fun_prop : Continuous
        (fun z : (Fin m → Point d) × K => z.1 i)).dotProduct
        ((by fun_prop : Continuous (fun z : (Fin m → Point d) × K => z.2.val)).matrix_mulVec
          (by fun_prop))).sub continuous_const)
  convert isClosedMap_fst_of_compactSpace B hcl using 1
  ext v
  constructor
  · rintro ⟨X,⟨hx,ht,he⟩,hl⟩
    exact ⟨(v,⟨X,⟨hx.1,hx.2.1,fun _ hi => by omega⟩,ht⟩),⟨he,hl⟩,rfl⟩
  · rintro ⟨⟨v,X⟩,⟨he,hl⟩,rfl⟩
    exact ⟨X.val,⟨⟨X.property.1.1,X.property.1.2.1,fun _ hi => by omega⟩,
      X.property.2,he⟩,hl⟩

private theorem reject_measurable (H : Finset (Fin m)) :
    MeasurableSet (reject (d:=d) H) := by
  change MeasurableSet ({v : Fin m → Point d | ∀ r, Soft.Regular (v r)} ∩ {v | HeadMargin v H}ᶜ)
  refine MeasurableSet.inter ?_ (closed_head (d:=d) H).measurableSet.compl
  simp only [Soft.Regular,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const

private theorem redraw_preserving (H : Finset (Fin m)) :
    let μ := iid (stdGaussianPi d) m
    MeasurePreserving (fun p => redraw H p.1 p.2) (μ.prod μ) μ := by
  let ν := stdGaussianPi d
  let g (r : Fin m) : Point d × Point d → Point d := if r ∈ H then Prod.fst else Prod.snd
  have hg (r : Fin m) : MeasurePreserving (g r) (ν.prod ν) ν := by
    unfold g
    split
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have hp := (measurePreserving_arrowProdEquivProdArrow _ _ (Fin m)
    (fun _ => ν) (fun _ => ν)).symm _
  have ht := (measurePreserving_pi _ _ hg).comp hp
  convert ht using 1
  funext p r
  by_cases h : r ∈ H <;> simp only [redraw,g,Function.comp_apply,h,ite_true,ite_false] <;> rfl

theorem head_bound {δ β L t : ℝ} (hs : NetScales d m δ β L t)
    (H : Finset (Fin m)) (hH : (H.card:ℝ) ≤ d * log d ^ 20002) :
    (iid (stdGaussianPi d) m).real ({v | GaussianGap v} ∩ reject H) ≤
      exp (-t^2/(2*40^2)) := by
  let μ := iid (stdGaussianPi d) m
  let T (p : (Fin m → Point d) × (Fin m → Point d)) := redraw H p.1 p.2
  have hT : MeasurePreserving T (μ.prod μ) μ := redraw_preserving H
  have hR := reject_measurable (d:=d) H
  have hTR : MeasurableSet (T ⁻¹' reject H) := hR.preimage hT.measurable
  let q (v : Fin m → Point d) := μ.real (Prod.mk v ⁻¹' (T ⁻¹' reject H))
  have hq : Measurable q := (measurable_measure_prodMk_left hTR).ennreal_toReal
  have hqu (v x : Fin m → Point d) : q (redraw H v x) = q v := by
    apply congrArg μ.real
    ext y
    change redraw H (redraw H v x) y ∈ reject H ↔ redraw H v y ∈ reject H
    rw [show redraw H (redraw H v x) y = redraw H v y by
      ext r j; by_cases hr : r ∈ H <;> simp [redraw,hr]]
  let p := exp (-t^2/(2*40^2))
  let E := {v | q v ≤ p} ∩ reject H
  have hE : MeasurableSet E := (measurableSet_le hq measurable_const).inter hR
  have hET : MeasurableSet (T ⁻¹' E) := hE.preimage hT.measurable
  refine (measureReal_mono (μ:=μ) (s₁:={v | GaussianGap v} ∩ reject H) (s₂:=E) (fun v hv => ⟨frozen_bound hs hv.1 hH,hv.2⟩)
    (measure_ne_top _ _)).trans ?_
  rw [measureReal_def, ← hT.measure_preimage hE.nullMeasurableSet, Measure.prod_apply hET,
    ← integral_toReal (measurable_measure_prodMk_left hET).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  calc
    _ ≤ ∫ _ : Fin m → Point d, p ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (integrable_const p)
      filter_upwards with v
      by_cases hv : q v ≤ p
      · apply le_trans (measureReal_mono (μ:=μ) (s₂:=Prod.mk v ⁻¹' (T ⁻¹' reject H)) ?_) hv
        exact fun w hw => hw.2
      · have he : Prod.mk v ⁻¹' (T ⁻¹' E) = ∅ := by
          ext x
          change (q (redraw H v x) ≤ p ∧ _) ↔ False
          rw [hqu]
          exact iff_false_intro fun h => hv h.1
        simpa [he] using (exp_pos (-t^2/(2*40^2))).le
    _ = _ := by simp [p]

def headCount (d : ℕ) := ⌊(d:ℝ) * log d ^ 20002⌋₊

theorem margin_bound {δ β L t : ℝ} (hs : NetScales d m δ β L t) :
    let μ := iid (stdGaussianPi d) m
    μ.real {v | ¬ Margin v} ≤
      (μ.real {v | ¬ GaussianGap v} + μ.real {v | ¬ ∀ r, Soft.Regular (v r)}) +
      ((headCount d + 1:ℕ) * (m + 1)^headCount d : ℕ) * exp (-t^2/(2*40^2)) := by
  let F := Finset.univ.filter (fun H : Finset (Fin m) => H.card ≤ headCount d)
  let E (H : Finset (Fin m)) := {v : Fin m → Point d | GaussianGap v} ∩ reject H
  have hsub : {v : Fin m → Point d | ¬ Margin v} ⊆
      ({v | ¬ GaussianGap v} ∪ {v | ¬ ∀ r, Soft.Regular (v r)}) ∪ ⋃ H ∈ F, E H := by
    intro v hv
    by_cases hg : GaussianGap v
    · by_cases hr : ∀ r, Soft.Regular (v r)
      · right
        change ¬ (∀ H : Finset (Fin m), (H.card:ℝ) ≤ d * log d ^ 20002 → HeadMargin v H) at hv
        obtain ⟨H,hH⟩ := not_forall.mp hv
        obtain ⟨hc,hh⟩ := not_imp.mp hH
        exact Set.mem_iUnion₂.mpr ⟨H,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_floor hc⟩,
          hg,hr,hh⟩
      · exact Or.inl (Or.inr hr)
    · exact Or.inl (Or.inl hg)
  intro μ
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) ((measureReal_biUnion_finset_le F E).trans ?_)))
  have hf (H : Finset (Fin m)) (hH : H ∈ F) : μ.real (E H) ≤ exp (-t^2/(2*40^2)) := by
    have hc : (H.card:ℝ) ≤ d * log d ^ 20002 := (Nat.le_floor_iff (by positivity)).mp
      (Finset.mem_filter.mp hH).2
    exact head_bound hs H hc
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_card_le m (headCount d))
    (exp_pos _).le

end EllipsoidFitting.CriticalCLT.Separator
