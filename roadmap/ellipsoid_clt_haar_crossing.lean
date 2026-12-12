import roadmap.ellipsoid_clt_contrasts
import roadmap.ellipsoid_clt_crossing
import roadmap.ellipsoid_clt_stretch_cone

/-!
# Centered Haar rows and crossings of the stretched PSD cone

Trace stretch is self-adjoint, so one can stretch the cone before applying
the Gaussian constraints. Removing the intercept by rotation leaves one
fewer independent Gaussian equation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow
open private stretchTrace_inv from roadmap.ellipsoid_clt_stretch_cone

variable {d n : ℕ}

private theorem stretch_nonzero {a : ℝ} (ha : 0 < 1+a) (X : Mat d) :
    ofMat (stretchTrace a X) ≠ 0 ↔ X ≠ 0 := by
  constructor
  · intro hn hx
    apply hn
    rw [hx,stretchTrace_zero]
    rfl
  · intro hx he
    have hz := congrArg toMat he
    rw [toMat_ofMat,toMat_zero] at hz
    have h := stretchTrace_inv (a := -a / (1+a)) (b := a) (by
      rw [div_mul_cancel₀ _ ha.ne',add_neg_cancel]) X
    rw [hz,stretchTrace_zero] at h
    exact hx h.symm

private theorem stretched_reading (a : ℝ) (z : RowNoise d) {X : Mat d} (hX : X.PosSemidef) :
    frobInner (stretchTrace a (haarMatrix z)) X =
      ⟪initialProbe z,ofMat (stretchTrace a X)⟫ := by
  have hs : symPart (toMat (initialProbe z)) = haarMatrix z := by
    simp only [haarMatrix,canonicalGaussian,symPart,one_div]
    rfl
  rw [inner_ofMat,← frobInner_symPart _ (stretchTrace_symmetric a hX.isHermitian.isSymm),hs,
    stretchTrace,stretchTrace,frobInner_add_left,frobInner_add_right,
    frobInner_smul_left,frobInner_smul_right,frobInner_comm (haarMatrix z) (traceAxis d)]
  ring

private def contrastRows (z : Fin (n+1) → RowNoise d) : Fin n → MatE d :=
  Contrasts.rows fun i => initialProbe (z i)

private theorem contrastRows_preserving (d n : ℕ) :
    MeasurePreserving contrastRows (noiseLaw d (n+1)) (designMeasure (MatE d) n) :=
  (Contrasts.rows_preserving (MatE d) n).comp
    (measurePreserving_pi (fun _ : Fin (n+1) => rowNoiseLaw d) (fun _ => stdGaussian (MatE d))
      (f := fun _ => @initialProbe d) (fun _ => initialProbe_preserving d))

private theorem common_stretched_iff (a : ℝ) (ha : 0 < 1+a) (z : Fin (n+1) → RowNoise d) :
    commonLevel (fun i => stretchTrace a (haarMatrix (z i))) ↔
      ∃ x ∈ (stretchedCone a ha).carrier, x ≠ 0 ∧ ∀ i, ⟪contrastRows z i,x⟫ = 0 := by
  constructor
  · rintro ⟨X,hX,hn,hb⟩
    refine ⟨ofMat (stretchTrace a X), ⟨X,hX,rfl⟩, (stretch_nonzero ha X).mpr hn, ?_⟩
    apply (Contrasts.equal_iff (fun i => initialProbe (z i)) _).mp
    simpa only [stretched_reading a _ hX] using hb
  · rintro ⟨_,⟨X,hX,rfl⟩,hn,h⟩
    refine ⟨X,hX,(stretch_nonzero ha X).mp hn,?_⟩
    simp only [stretched_reading a _ hX]
    exact (Contrasts.equal_iff (fun i => initialProbe (z i)) _).mpr h

/-- The intercept consumes exactly one independent Gaussian row. -/
theorem deformedHaarProb_succ_eq_crossing (d n : ℕ) (t : ℝ) (ht : 0 < 1+t/(d:ℝ)) :
    deformedHaarProb d (n+1) t = (stretchedCone (d := d) (t/d) ht).crossing n := by
  let K := stretchedCone (d := d) (t/d) ht
  change (noiseLaw d (n+1)).real {z | commonLevel
    (fun i => stretchTrace (t/d) (haarMatrix (z i)))} = K.crossing n
  simp_rw [common_stretched_iff _ ht]
  exact (contrastRows_preserving d n).measureReal_preimage
    (K.measurableSet_crossing n).nullMeasurableSet

theorem deformedHaarProb_eq_crossing {m : ℕ} {t : ℝ} (hm : 2 ≤ m) (ht : 0 < 1+t/(d:ℝ)) :
    deformedHaarProb d m t = (stretchedCone (d := d) (t/d) ht).crossing (m-1) := by
  cases m with
  | zero => omega
  | succ n => exact deformedHaarProb_succ_eq_crossing d n t ht

end EllipsoidFitting.CriticalCLT
