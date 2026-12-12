import roadmap.ellipsoid_clt_inward_energy
import roadmap.ellipsoid_clt_transport_quantile

/-!
# From scalar transport to the matrix comparison hypotheses

All estimates are returned at the matrix scaling used by the support
function. The trace corrections cost less than one transport step.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
open TighterWindow
variable {d m : ℕ} {η r : ℝ} {M : Model m} {x y : Fin d → ℝ}
  {A B : Mat d} {g : MatE d} {v : Fin m → Fin d → ℝ} {w : Fin m → ℝ}

private theorem recenter_zero (hd : 0 < d) (x : Fin d → ℝ) :
    ∑ i, recenter x i = 0 := by
  unfold recenter avg
  rw [← Finset.mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity),sub_self,mul_zero]

private theorem recenter_diff {e : ℝ} (he : 0 ≤ e) (hx : |avg x| ≤ e/2) (hy : |avg y| ≤ e/2)
    (i j : Fin d) (h : x i - y j ≤ 3*e) :
    recenter x i - recenter y j ≤ 5*e*scale d := by
  rw [recenter,recenter,← mul_sub,mul_comm (5*e)]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [h,(abs_le.mp hx).1,(abs_le.mp hy).2,he]) (sqrt_nonneg _)

theorem edge_of_spec (hd : 0 < d) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (σ τ : Equiv.Perm (Fin d)) (hσ : Antitone (x ∘ σ)) (hτ : Antitone (y ∘ τ))
    {e : ℝ} (he : 0 ≤ e) (hx : |avg x| ≤ e/2) (hy : |avg y| ≤ e/2)
    (hb : ∀ i, |recenter x i| ≤ 4*scale d)
    (hv : 2*(4*scale d)*(scale d/32)*d ≤ ∑ i, recenter x i ^2)
    (hh : ∀ i : Fin d, i.val < d/2 → x (σ i) - y (τ i) ≤ 3*e)
    (hl : ∀ i : Fin d, d/2 ≤ i.val → y (τ i) - x (σ i) ≤ 3*e) :
    EdgeBounds (specMat hA (recenter x)) (specMat hB (recenter y)) (scale d/32)
      (5*e*scale d) := by
  have hU := isHermitian_iff_isSymm.mpr (specMat_isSymm hA (recenter x))
  have hV := isHermitian_iff_isSymm.mpr (specMat_isSymm hB (recenter y))
  have hd₁ : descending hU = recenter x ∘ σ := by
    apply descending_of_spec hA hU rfl
    exact fun _ _ hi => mul_le_mul_of_nonneg_left (sub_le_sub_right (hσ hi) _) (scale_pos hd).le
  have hd₂ : descending hV = recenter y ∘ τ := by
    apply descending_of_spec hB hV rfl
    exact fun _ _ hi => mul_le_mul_of_nonneg_left (sub_le_sub_right (hτ hi) _) (scale_pos hd).le
  refine ⟨hU,hV,4*scale d,(trace_specMat _ _).trans (recenter_zero hd _),
    (trace_specMat _ _).trans (recenter_zero hd _),mul_pos (by norm_num) (scale_pos hd),?_,?_,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := (Tuple.sortDesc hU.eigenvalues).surjective i
    change |descending hU j| ≤ _
    rw [hd₁]; exact hb _
  · rw [frobInner_specMat]
    simpa only [sq] using hv
  · intro i hi
    rw [hd₁,hd₂]
    exact recenter_diff he hx hy _ _ (hh i hi)
  · intro i hi
    rw [hd₁,hd₂]
    exact recenter_diff he hy hx _ _ (hl i hi)

structure Coupling (M : Model m) (w : Fin m → ℝ) (g : MatE d)
    (v : Fin m → Fin d → ℝ) (η r : ℝ) : Prop where
  sample : Law M (sampleSpectrum w v) η r
  gaussian : Law zeroModel (goeSpectrum g) η r
  moments : Moments (goeSpectrum g) η
  trace : |avg (sampleSpectrum w v)| ≤ η

namespace Coupling
variable (h : Coupling M w g v η r)
include h

theorem coarse : η ≤ 1/100 := by
  have he := step_bounds h.sample
  linarith only [he.2.1,he.2.2.1]

theorem ordered : Antitone ((move M ∘ goeSpectrum g) ∘ Tuple.sortDesc (goeSpectrum g)) := by
  intro i j hij
  have hp (k) : |goeSpectrum g k| ≤ 3 := (h.moments.bound k).trans
    (by linarith only [h.coarse])
  exact (move_lip h.sample.toSmall (hp _) (hp _) (Tuple.antitone_sortDesc _ hij)).1

theorem variance : (∑ i, order (goeSpectrum g) i ^ 2) / d ≤ 11/10 := by
  have hs := (abs_le.mp (h.moments.permute (Tuple.sortDesc (goeSpectrum g))).second).2
  change (∑ i, order (goeSpectrum g) i ^ 2) / d - 1 ≤ η at hs
  linarith only [hs,h.coarse]

theorem centered :
    |avg (move M ∘ goeSpectrum g)| ≤ step r / 2 ∧ |avg (sampleSpectrum w v)| ≤ step r / 2 := by
  have he := (step_bounds h.sample).2.2.1
  exact ⟨(trace_move h.sample.dim h.sample.toSmall h.moments).trans (by linarith only [he]),
    h.trace.trans (by linarith only [he,h.sample.eta])⟩

theorem raw :
    (∀ i : Fin d, i.val < d/2 →
      move M (order (goeSpectrum g) i) - order (sampleSpectrum w v) i ≤ 3*step r) ∧
    (∀ i : Fin d, d/2 ≤ i.val →
      order (sampleSpectrum w v) i - move M (order (goeSpectrum g) i) ≤ 3*step r) :=
  quantiles (h.sample.permute _) (h.gaussian.permute _)
    (fun _ => h.moments.bound _) h.variance (Tuple.antitone_sortDesc _) (Tuple.antitone_sortDesc _)

theorem edge (b : ℝ) :
    EdgeBounds (correctedGOE M.q M.p g) (blockMatrix w b v) (scale d/32)
      (5*step r*scale d) := by
  have he := move_energy h.sample.dim h.sample.toSmall h.moments h.coarse
  rw [corrected_eq h.sample.dim,block_eq h.sample.dim]
  exact edge_of_spec h.sample.dim _ _ _ _ h.ordered (Tuple.antitone_sortDesc _)
    (step_bounds h.sample).1.le h.centered.1 h.centered.2 he.1 he.2 h.raw.1 h.raw.2

end Coupling
end EllipsoidFitting.CriticalCLT.Spectral.Transport
