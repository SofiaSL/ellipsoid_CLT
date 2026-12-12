import Ellipsoid.CLT.goe_variance

/-! # Concentration of the GOE projection slope -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology RealInnerProductSpace

namespace EllipsoidFitting.CriticalCLT
open EllipsoidFitting.TighterWindow

/-- Positive trace at the Lipschitz scale. -/
def traceSupport {d : ℕ} (g : MatE d) : ℝ :=
  positiveTrace (symPart (toMat g)) / Real.sqrt d

private lemma trace_ball_norm {d : ℕ} {X : Mat d}
    (hx : X.PosSemidef) (h1 : ((1 : Mat d) - X).PosSemidef) :
    ‖ofMat X‖ ≤ Real.sqrt d := by
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq_ofMat]
  have h := frobInner_nonneg_of_posSemidef hx h1
  rw [frobInner_sub_right, frobInner_comm X 1, frobInner_one_left] at h
  have ht := h1.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at ht
  linarith

private def traceOutputs {d : ℕ} (g : MatE d) : Set ℝ :=
  {q | ∃ X : Mat d, X.PosSemidef ∧ ((1 : Mat d) - X).PosSemidef ∧
    q = frobInner (symPart (toMat g)) X}

private lemma traceOutputs_zero {d : ℕ} (g : MatE d) : 0 ∈ traceOutputs g := by
  exact ⟨0, PosSemidef.zero, by simpa using (PosSemidef.one (n := Fin d) (R := ℝ)),
    by simp [frobInner]⟩

private lemma traceOutputs_bound {d : ℕ} (g : MatE d) :
    ‖g‖ * Real.sqrt d ∈ upperBounds (traceOutputs g) := by
  rintro _ ⟨X,hx,h1,rfl⟩
  rw [frobInner_symPart _ hx.isHermitian.isSymm, ← inner_ofMat]
  exact (real_inner_le_norm g _).trans
    (mul_le_mul_of_nonneg_left (trace_ball_norm hx h1) (norm_nonneg g))

theorem traceSupport_lipschitz {d : ℕ} (hd : 0 < d) :
    LipschitzWith 1 (@traceSupport d) := by
  have hr := Real.sqrt_pos.mpr (by exact_mod_cast hd : (0:ℝ) < d)
  refine LipschitzWith.of_le_add fun x y => ?_
  change sSup (traceOutputs x) / Real.sqrt d ≤ sSup (traceOutputs y) / Real.sqrt d + dist x y
  rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne', dist_eq_norm]
  apply csSup_le ⟨_,traceOutputs_zero x⟩
  rintro _ ⟨X,hx,h1,rfl⟩
  have hy := le_csSup (show BddAbove (traceOutputs y) from ⟨_,traceOutputs_bound y⟩)
    (show frobInner (symPart (toMat y)) X ∈ traceOutputs y from ⟨X,hx,h1,rfl⟩)
  have hxy := traceOutputs_bound (x-y)
    (show frobInner (symPart (toMat (x-y))) X ∈ traceOutputs (x-y) from ⟨X,hx,h1,rfl⟩)
  rw [frobInner_symPart _ hx.isHermitian.isSymm, ← inner_ofMat, inner_sub_left] at hxy
  rw [frobInner_symPart _ hx.isHermitian.isSymm, ← inner_ofMat] at hy ⊢
  linarith

/-- Mean trace divided by the natural d^(3/2) scale. -/
def meanPositiveTrace (d : ℕ) : ℝ :=
  (∫ g : MatE d, traceSupport g ∂stdGaussian (MatE d)) / d

/-- The support on positive contractions is the sum of the positive eigenvalues. -/
theorem positiveTrace_eq_eigenvalues {d : ℕ} {H : Mat d} (h : H.IsHermitian) :
    positiveTrace H = ∑ i, max (h.eigenvalues i) 0 := by
  let p (i : Fin d) := max (h.eigenvalues i) 0
  let s (i : Fin d) : ℝ := if 0 < h.eigenvalues i then 1 else 0
  have hs : (specMat h s).PosSemidef :=
    posSemidef_iff_loewnerLB_zero.mpr (loewnerLB_specMat h
      (fun i => by unfold s; split <;> norm_num))
  have ht : ((1 : Mat d) - specMat h s).PosSemidef := by
    have h1 : specMat h (fun _ => 1) = 1 := by
      rw [specMat, diagonal_one, Matrix.mul_one, eigU_mul_transpose]
    rw [← h1, ← specMat_sub]
    exact posSemidef_iff_loewnerLB_zero.mpr (loewnerLB_specMat h
      (fun i => by unfold s; split <;> norm_num))
  unfold positiveTrace
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨specMat h s, hs, ht, ?_⟩
    have he := frobInner_specMat h h.eigenvalues s
    rw [← eq_specMat_eigenvalues h] at he
    rw [he]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold s
    split
    · next hpos => rw [mul_one, max_eq_left hpos.le]
    · next hneg => rw [mul_zero, max_eq_right (le_of_not_gt hneg)]
  · rintro _ ⟨X, hx, hu, rfl⟩
    have h1 := frobInner_specMat_nonneg h (ψ := p) (fun i => le_max_right _ _) hu
    have h2 := frobInner_specMat_nonneg h (ψ := fun i => p i - h.eigenvalues i)
      (fun i => sub_nonneg.mpr (le_max_left _ _)) hx
    rw [frobInner_sub_right, frobInner_one_right, trace_specMat] at h1
    rw [specMat_sub, ← eq_specMat_eigenvalues h, frobInner_sub_left] at h2
    change frobInner H X ≤ ∑ i, p i
    linarith

end EllipsoidFitting.CriticalCLT
