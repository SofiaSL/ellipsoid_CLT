import Mathlib
import tighter.small_ball_hybrid_defs

/-!
# Hybrid small ball: the seed laws (worker A10)

The seed maps push `seedLaw` forward to the row laws of `tighter/stretch_conditional.lean`, the
hybrid law is the image of i.i.d. seeds, `n` seeds are a flattened standard Gaussian vector, and
the diagonal energy has a chi-square upper tail.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Hybrid.Laws

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Hybrid
  EllipsoidFitting.TighterWindow.Stretch EllipsoidFitting.TighterWindow.Upper

/-! ## Generic reindexing / currying of product measures -/

theorem pi_map_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : ι ≃ κ) :
    (Measure.pi fun _ : κ => μ).map (fun y => y ∘ e) = Measure.pi fun _ : ι => μ := by
  have h := (measurePreserving_piCongrLeft (fun _ : ι => μ) e.symm).map_eq
  have hf : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm) :
      (κ → ℝ) → ι → ℝ) = fun y => y ∘ e := by
    funext y i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hf] at h
  exact h

theorem pi_map_curry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : ι × κ => μ).map (MeasurableEquiv.curry ι κ ℝ) =
      Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ := by
  have hc := Measure.infinitePi_map_curry (ι := ι) (κ := κ) (X := ℝ) (fun _ _ => μ)
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at hc
  rw [hc]
  congr 1
  funext i
  exact Measure.infinitePi_eq_pi _

/-! ## Row maps -/

theorem continuous_diagSeed (d : ℕ) : Continuous (diagSeed : Seed d → Fin d → ℝ) := by
  unfold diagSeed; fun_prop

theorem continuous_quadFeature (d : ℕ) : Continuous (quadFeature : (Fin d → ℝ) → SqMat d) := by
  have h : Continuous fun g : Fin d → ℝ => vecMulVec g g - (1 : SqMat d) :=
    (Continuous.matrix_vecMulVec continuous_id continuous_id).sub continuous_const
  exact h.const_smul (Real.sqrt (d : ℝ))⁻¹

theorem continuous_gaussMat (d : ℕ) : Continuous (gaussMat d) := by
  have h : Continuous (seedMat : Seed d → SqMat d) := by
    refine continuous_pi fun k => continuous_pi fun l => ?_
    exact continuous_apply (k, l)
  unfold gaussMat
  exact ((h.add h.matrix_transpose).const_smul (1 / 2 : ℝ)).const_smul (Real.sqrt (2 / (d : ℝ)))

theorem continuous_rowMap (d : ℕ) (b : Bool) : Continuous (rowMap d b) := by
  cases b
  · exact continuous_gaussMat d
  · exact (continuous_quadFeature d).comp (continuous_diagSeed d)

theorem measurable_rowMap (d : ℕ) (b : Bool) : Measurable (rowMap d b) :=
  (continuous_rowMap d b).measurable

/-! ## Laws of the seed maps -/

theorem seedLaw_map_diagSeed (d : ℕ) : (seedLaw d).map diagSeed = stdGaussianPi d := by
  unfold stdGaussianPi
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (continuous_diagSeed d).measurable (MeasurableSet.univ_pi hs)]
  have hpre : diagSeed ⁻¹' Set.univ.pi s =
      Set.univ.pi fun q : Fin d × Fin d => if q.1 = q.2 then s q.1 else Set.univ := by
    ext X
    simp only [Set.mem_preimage, Set.mem_univ_pi, diagSeed]
    constructor
    · intro h q
      split_ifs with hq
      · have := h q.1
        have hq' : (q.1, q.1) = q := Prod.ext rfl hq
        rwa [hq'] at this
      · trivial
    · intro h k
      simpa using h (k, k)
  rw [hpre, seedLaw, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_congr rfl (g := fun l => if k = l then gaussianReal 0 1 (s k) else 1)]
  · simp
  · intro l _
    split_ifs <;> simp

theorem seedLaw_map_rowMap (d : ℕ) (b : Bool) : (seedLaw d).map (rowMap d b) = rowLaw d b := by
  cases b
  · have hr : rowMap d false = gaussMat d := by rfl
    rw [hr]
    change _ = frobGaussPoint d
    rw [frobGaussPoint, seedLaw]
    rw [← pi_map_curry (gaussianReal 0 1),
      Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    · rfl
  · have hr : rowMap d true = quadFeature ∘ diagSeed := by rfl
    rw [hr, ← Measure.map_map (continuous_quadFeature d).measurable
      (continuous_diagSeed d).measurable, seedLaw_map_diagSeed]
    change _ = featLaw d
    rw [featLaw_eq_map]
    congr 1
    funext g
    unfold featW quadFeature
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp
    · have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast h0)).ne'
      rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem hybridLaw_eq_map (d n : ℕ) (p : Fin n → Bool) :
    hybridLaw d n p = (Measure.pi fun _ : Fin n => seedLaw d).map
      (fun x j => rowMap d (p j) (x j)) := by
  rw [Measure.pi_map_pi (fun j => (measurable_rowMap d (p j)).aemeasurable), hybridLaw]
  congr 1
  funext j
  exact (seedLaw_map_rowMap d (p j)).symm

/-! ## Flattening -/

/-- `Fin n × (Fin d × Fin d) ≃ Fin (n * (d * d))`. -/
def flatEquiv (d n : ℕ) : Fin n × (Fin d × Fin d) ≃ Fin (n * (d * d)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem flatSeed_eq (d n : ℕ) (y : Fin (n * (d * d)) → ℝ) :
    flatSeed d n y = MeasurableEquiv.curry (Fin n) (Fin d × Fin d) ℝ (y ∘ flatEquiv d n) := rfl

theorem measurable_flatSeed (d n : ℕ) : Measurable (flatSeed d n) := by
  unfold flatSeed; fun_prop

theorem map_flatSeed (d n : ℕ) :
    (stdGaussianPi (n * (d * d))).map (flatSeed d n) = Measure.pi fun _ : Fin n => seedLaw d := by
  have hf : flatSeed d n = MeasurableEquiv.curry (Fin n) (Fin d × Fin d) ℝ ∘
      (fun y : Fin (n * (d * d)) → ℝ => y ∘ flatEquiv d n) := rfl
  rw [hf, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), stdGaussianPi,
    pi_map_comp_equiv, pi_map_curry]
  rfl

theorem sum_sq_flatSeed (d n : ℕ) (y y' : Fin (n * (d * d)) → ℝ) :
    ∑ j, ∑ q, (flatSeed d n y j q - flatSeed d n y' j q) ^ 2 = ∑ c, (y c - y' c) ^ 2 := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (flatEquiv d n)]
  rfl

/-! ## The diagonal energy -/

theorem measurable_diagEnergy (d n : ℕ) : Measurable (diagEnergy (d := d) (n := n)) := by
  unfold diagEnergy; fun_prop

theorem pi_stdGaussianPi_eq_map (d n : ℕ) :
    (Measure.pi fun _ : Fin n => stdGaussianPi d) =
      (stdGaussianPi (n * d)).map (fun y j k => y (finProdFinEquiv (j, k))) := by
  have hf : (fun (y : Fin (n * d) → ℝ) (j : Fin n) (k : Fin d) => y (finProdFinEquiv (j, k))) =
      MeasurableEquiv.curry (Fin n) (Fin d) ℝ ∘ (fun y => y ∘ finProdFinEquiv) := rfl
  rw [hf, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  unfold stdGaussianPi
  rw [pi_map_comp_equiv, pi_map_curry]

theorem diagEnergy_tail (d n : ℕ) :
    (Measure.pi fun _ : Fin n => seedLaw d) {x | 4 * (n : ℝ) * d ≤ diagEnergy x} ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) * d / 2))) := by
  set D : (Fin n → Seed d) → Fin n → Fin d → ℝ := fun x j => diagSeed (x j) with hDdef
  have hDm : Measurable D := by
    rw [hDdef]
    exact measurable_pi_iff.mpr fun j =>
      (continuous_diagSeed d).measurable.comp (measurable_pi_apply j)
  have hD : (Measure.pi fun _ : Fin n => seedLaw d).map D =
      Measure.pi fun _ : Fin n => stdGaussianPi d := by
    rw [hDdef, Measure.pi_map_pi (fun _ => (continuous_diagSeed d).measurable.aemeasurable)]
    congr 1
    funext j
    exact seedLaw_map_diagSeed d
  set T : Set (Fin n → Fin d → ℝ) := {z | 4 * (n : ℝ) * d ≤ ∑ j, ∑ k, z j k ^ 2} with hT
  have hTm : MeasurableSet T := measurableSet_le measurable_const (by fun_prop)
  have hset : {x : Fin n → Seed d | 4 * (n : ℝ) * d ≤ diagEnergy x} = D ⁻¹' T := rfl
  set K : ℕ := n * d with hK
  have hKr : (K : ℝ) = n * d := by rw [hK]; push_cast; ring
  have hflat : (fun y : Fin K → ℝ => fun (j : Fin n) (k : Fin d) => y (finProdFinEquiv (j, k))) ⁻¹' T
      = {y | 4 * (K : ℝ) ≤ chiSq K y} := by
    ext y
    simp only [Set.mem_preimage, hT, Set.mem_ofPred_eq, chiSq]
    rw [hKr, ← mul_assoc, ← Fintype.sum_prod_type' (f := fun j k => y (finProdFinEquiv (j, k)) ^ 2),
      Equiv.sum_comp finProdFinEquiv (fun c => y c ^ 2)]
  rw [hset, ← Measure.map_apply hDm hTm, hD, pi_stdGaussianPi_eq_map,
    Measure.map_apply (by fun_prop) hTm, hflat]
  -- Laurent–Massart with `x = K / 2`.
  have hx : (0 : ℝ) ≤ K / 2 := by positivity
  have hLM := chiSq_upper_tail K hx
  have hsq : Real.sqrt ((K : ℝ) * (K / 2)) ≤ K := by
    calc Real.sqrt ((K : ℝ) * (K / 2)) ≤ Real.sqrt ((K : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [(K.cast_nonneg : (0 : ℝ) ≤ K)])
      _ = K := Real.sqrt_sq K.cast_nonneg
  have hsub : {y : Fin K → ℝ | 4 * (K : ℝ) ≤ chiSq K y} ⊆
      {y | (K : ℝ) + 2 * Real.sqrt (K * (K / 2)) + 2 * (K / 2) ≤ chiSq K y} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith
  calc stdGaussianPi K {y | 4 * (K : ℝ) ≤ chiSq K y}
      ≤ stdGaussianPi K {y | (K : ℝ) + 2 * Real.sqrt (K * (K / 2)) + 2 * (K / 2) ≤ chiSq K y} :=
        measure_mono hsub
    _ = ENNReal.ofReal ((stdGaussianPi K).real
          {y | (K : ℝ) + 2 * Real.sqrt (K * (K / 2)) + 2 * (K / 2) ≤ chiSq K y}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * d / 2))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← hKr]
        exact hLM

end EllipsoidFitting.TighterWindow.Hybrid.Laws
