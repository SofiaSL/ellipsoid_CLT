import roadmap.ellipsoid_clt_haar_energy
import roadmap.ellipsoid_clt_alignment

/-!
# Splitting the trace of a symmetric Gaussian row

One orthogonal reflection exchanges the unit trace coordinate with an
independent real Gaussian while fixing the traceless part.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix WithLp Submodule
open scoped RealInnerProductSpace

namespace EllipsoidFitting.CriticalCLT
namespace TraceSwap

private abbrev Raw (d : ℕ) := Fin d → Fin d → ℝ
private abbrev rawLaw (d : ℕ) := Measure.pi fun _ : Fin d => standardPointLaw d
private abbrev J (d : ℕ) := Fin d ⊕ (Fin d × Fin d)
private abbrev E (d : ℕ) := EuclideanSpace ℝ (J d)

variable {d : ℕ}

private def pack (z : RowNoise d) : E d :=
  toLp 2 (Sum.elim z.1 (Function.uncurry z.2.2))

private def extract (x : E d) : Raw d := fun i j => x (.inr (i,j))

private lemma pack_pres (d : ℕ) :
    MeasurePreserving pack (rowNoiseLaw d) (stdGaussian (E d)) := by
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin d) (Fin d) ℝ)
      (Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1) (rawLaw d) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable, by
      simpa only [Measure.infinitePi_eq_pi, rawLaw, standardPointLaw] using
        Measure.infinitePi_map_curry (fun (_ : Fin d) (_ : Fin d) => gaussianReal 0 1)⟩
  have h1 : MeasurePreserving Prod.snd ((standardPointLaw d).prod (rawLaw d))
      (rawLaw d) := measurePreserving_snd
  have h2 := (MeasurePreserving.id (standardPointLaw d)).prod ((hc.symm _).comp h1)
  have h3 := measurePreserving_sumPiEquivProdPi_symm (fun _ : J d => gaussianReal 0 1)
  have h4 : MeasurePreserving (MeasurableEquiv.toLp 2 (J d → ℝ))
      (Measure.pi fun _ : J d => gaussianReal 0 1) (stdGaussian (E d)) :=
    ⟨(MeasurableEquiv.toLp _ _).measurable, map_pi_eq_stdGaussian⟩
  exact h4.comp (h3.comp h2)

private lemma raw_pres (d : ℕ) :
    MeasurePreserving (fun z : RowNoise d => z.2.2) (rowNoiseLaw d) (rawLaw d) := by
  have h1 : MeasurePreserving Prod.snd ((standardPointLaw d).prod (rawLaw d))
      (rawLaw d) := measurePreserving_snd
  exact h1.comp (measurePreserving_snd (μ := standardPointLaw d))

private lemma extract_pres (d : ℕ) :
    MeasurePreserving extract (stdGaussian (E d)) (rawLaw d) := by
  have h : Measurable (extract (d := d)) := by unfold extract; fun_prop
  refine ⟨h, ?_⟩
  rw [← (pack_pres d).map_eq, Measure.map_map h (pack_pres d).measurable]
  exact (raw_pres d).map_eq

private def dir (hd : 0 < d) : E d :=
  toLp 2 (Sum.elim (Pi.single ⟨0,hd⟩ (1 : ℝ)) (fun p => -traceAxis d p.1 p.2))

private lemma inner_dir (hd : 0 < d) (x : E d) :
    ⟪dir hd, x⟫ = x (.inl ⟨0,hd⟩) - frobInner (traceAxis d) (of (extract x)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, frobInner_eq_sum]
  simp [dir, extract, Pi.single_apply, mul_comm, sub_eq_add_neg]

private lemma axis_unit (hd : 0 < d) :
    frobInner (traceAxis d) (traceAxis d) = 1 := by
  unfold frobInner traceAxis
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin]
  have h := (Real.sqrt_pos.2 (by exact_mod_cast hd : (0:ℝ) < d)).ne'
  field_simp [h]
  exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm

private lemma norm_dir (hd : 0 < d) : ‖dir hd‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_dir]
  have h : of (extract (dir hd)) = -traceAxis d := rfl
  rw [h, ← neg_one_smul ℝ (traceAxis d), frobInner_comm, frobInner_smul_left, axis_unit hd]
  simp [dir]
  norm_num

private def swapped (hd : 0 < d) (z : RowNoise d) : Raw d :=
  extract (reflection (ℝ ∙ dir hd)ᗮ (pack z))

private lemma swapped_pres (hd : 0 < d) :
    MeasurePreserving (swapped hd) (rowNoiseLaw d) (rawLaw d) := by
  let R := reflection (ℝ ∙ dir hd)ᗮ
  have hR : MeasurePreserving R (stdGaussian (E d)) (stdGaussian (E d)) :=
    ⟨R.continuous.measurable, stdGaussian_map R⟩
  exact (extract_pres d).comp (hR.comp (pack_pres d))

private lemma swapped_eq (hd : 0 < d) (z : RowNoise d) :
    of (swapped hd z) = of z.2.2 +
      (z.1 ⟨0,hd⟩ - frobInner (traceAxis d) (of z.2.2)) • traceAxis d := by
  unfold swapped
  rw [reflection_orthogonal_apply, reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq, norm_dir, inner_dir, two_smul]
  have hx : extract (pack z) = z.2.2 := rfl
  rw [hx]
  ext i j
  simp [extract, dir, pack, Function.uncurry]
  ring

private lemma axis_part (hd : 0 < d) (M : Raw d) :
    frobInner (traceAxis d) (of M) • traceAxis d =
      ((canonicalGaussian M).trace / d) • (1 : Mat d) := by
  unfold traceAxis
  rw [frobInner_smul_left, frobInner_one_left, smul_smul]
  congr 1
  simp only [canonicalGaussian, trace_smul, trace_add, trace_transpose, smul_eq_mul]
  have h := (Real.sqrt_pos.2 (by exact_mod_cast hd : (0:ℝ) < d)).ne'
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

private lemma row_eq (hd : 0 < d) (z : RowNoise d) (t : ℝ) :
    let H := canonicalGaussian (swapped hd z)
    H + (t/d * frobInner (traceAxis d) H) • traceAxis d =
    ((1+t/d) * z.1 ⟨0,hd⟩) • traceAxis d + tracelessGaussian z.2.2 := by
  let x := z.1 ⟨0,hd⟩
  let c := frobInner (traceAxis d) (of z.2.2)
  have he : canonicalGaussian (swapped hd z) =
      canonicalGaussian z.2.2 + (x - c) • traceAxis d := by
    have hs : (traceAxis d)ᵀ = traceAxis d := by simp [traceAxis]
    unfold canonicalGaussian
    rw [swapped_eq, transpose_add, transpose_smul, hs]
    dsimp only [x, c]
    module
  have hc : frobInner (traceAxis d) (canonicalGaussian z.2.2) = c := by
    simp only [c, traceAxis, frobInner_smul_left, frobInner_one_left, canonicalGaussian,
      trace_smul, trace_add, trace_transpose, smul_eq_mul]
    ring
  have ht : frobInner (traceAxis d) (canonicalGaussian (swapped hd z)) = x := by
    rw [he, frobInner_add_right, hc, frobInner_comm _ ((_ - _) • _), frobInner_smul_left,
      axis_unit hd]
    ring
  dsimp only [tracelessGaussian]
  rw [ht, he, ← axis_part hd]
  dsimp only [x, c]
  module

end TraceSwap

open TraceSwap in
/-- The deformed row law uses an independent scalar on the trace axis. -/
theorem deformedHaarProb_split {d m : ℕ} (hd : 0 < d) (t : ℝ) :
    deformedHaarProb d m t = commonProb (d := d) (m := m)
      (fun z i => ((1+t/d) * (z i).1 ⟨0,hd⟩) • traceAxis d + tracelessGaussian (z i).2.2) := by
  let _ : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let F := fun (a : Fin m → Raw d) (i : Fin m) =>
    let H := canonicalGaussian (a i)
    H + (t/d * frobInner (traceAxis d) H) • traceAxis d
  let S := {a | commonLevel (F a)}
  have hS : MeasurableSet S := by
    apply (measurableSet_commonLevel d m).preimage
    apply Continuous.measurable
    unfold F
    simp only [frobInner_eq_sum]
    fun_prop [canonicalGaussian]
  have h1 := measurePreserving_pi (fun _ : Fin m => rowNoiseLaw d) (fun _ => rawLaw d)
    (fun _ => raw_pres d)
  have h2 := measurePreserving_pi (fun _ : Fin m => rowNoiseLaw d) (fun _ => rawLaw d)
    (fun _ => swapped_pres hd)
  apply congrArg ENNReal.toReal
  refine (h1.measure_preimage hS.nullMeasurableSet).trans
    ((h2.measure_preimage hS.nullMeasurableSet).symm.trans ?_)
  apply congrArg (noiseLaw d m)
  ext z
  exact iff_of_eq (congrArg commonLevel (funext fun i => row_eq hd (z i) t))

end EllipsoidFitting.CriticalCLT
