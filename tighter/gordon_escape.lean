import tighter.gordon_escape_bridge
import tighter.gaussian_gap_conditional

/-!
# Gordon's escape theorem (event form), unconditionally

`gordonEscapeStatement E : GordonEscapeStatement E` for every finite-dimensional real inner product
space `E`: for compact nonempty `T` in the unit sphere and `t ≥ 0`,

  `P(∃ v ∈ T, ‖(⟪Yⱼ, v⟫)ⱼ‖₂ ≤ E‖g_k‖ - w(T) - t) ≤ exp(-t²/2)`

for an i.i.d. `stdGaussian E` design `Y₁, …, Y_k`.

Proof: in coordinates (`designMeasure_apply`) the event is contained in
`{Phi U V ≤ E‖g_k‖ - w(T) - t}` with `U = coordSet E T`, `V = unitSphere k` and the transposed
design; Gordon's compact min-max inequality (`gordon_bilinear_compact`) gives
`E‖g_k‖ - w(T) ≤ E Phi`, and the sharp concentration bound `Phi_lower_tail` concludes.
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

lemma isCompact_unitSphere (n : ℕ) : IsCompact (unitSphere n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2)
      continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset fun u hu => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => by
      rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_unitSphere hu a

lemma measure_swap (k q : ℕ) (S : Set (Fin q × Fin k → ℝ)) :
    stdGaussianOn (Fin k × Fin q) {y | (fun p : Fin q × Fin k => y (p.2, p.1)) ∈ S} =
      stdGaussianOn (Fin q × Fin k) S := by
  set f := Equiv.prodComm (Fin k) (Fin q)
  have h := measurePreserving_piCongrLeft (fun _ : Fin q × Fin k => gaussianReal 0 1) f
  have hS := h.measure_preimage_equiv S
  rw [← hS]
  refine congrArg (stdGaussianOn (Fin k × Fin q)) ?_
  ext y
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  have : (MeasurableEquiv.piCongrLeft (fun _ : Fin q × Fin k => ℝ) f) y =
      fun p : Fin q × Fin k => y (p.2, p.1) := by
    funext p
    have h2 := MeasurableEquiv.piCongrLeft_apply_apply f (β := fun _ : Fin q × Fin k => ℝ) y
      (f.symm p)
    simp only [Equiv.apply_symm_apply] at h2
    rw [h2]
    rfl
  rw [this]

lemma integral_dot_on {n : ℕ} (u : Fin n → ℝ) :
    ∫ g, ∑ b, g b * u b ∂stdGaussianOn (Fin n) = 0 := by
  rw [integral_finsetSum _ fun b _ => (integrable_coord_on b).mul_const _]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [integral_mul_const, integral_coord_on, zero_mul]

section Escape

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma gaussWidth_nonneg {T : Set E} (hTn : T.Nonempty) (hT1 : ∀ v ∈ T, ‖v‖ = 1) :
    0 ≤ gaussWidth T := by
  rw [gaussWidth_eq]
  obtain ⟨v0, hv0⟩ := hTn
  have hU : (coordSet E T).Nonempty := ⟨_, v0, hv0, rfl⟩
  have hUs := coordSet_subset_unitSphere hT1
  set u0 : Fin (Module.finrank ℝ E) → ℝ := fun a => ⟪stdOrthonormalBasis ℝ E a, v0⟫
  have hu0 : u0 ∈ coordSet E T := ⟨v0, hv0, rfl⟩
  rw [← integral_dot_on u0]
  refine integral_mono (integrable_finsetSum _ fun b _ => (integrable_coord_on b).mul_const _)
    (integrable_supOn hU hUs) fun g => ?_
  exact le_csSup (bddAbove_image_of_abs_le fun v hv => abs_dot_le g (hUs hv)) ⟨u0, hu0, rfl⟩

/-- **Gordon's escape theorem (event form).** -/
theorem gordonEscapeStatement : GordonEscapeStatement E := by
  intro k T hTc hTn hT1 t ht
  set θ := gaussNormMean k - gaussWidth T - t
  rcases ht.eq_or_lt with rfl | htpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  set q := Module.finrank ℝ E
  set U := coordSet E T
  have hU : U.Nonempty := hTn.image _
  have hUs : U ⊆ unitSphere q := coordSet_subset_unitSphere hT1
  have hUc : IsCompact U := isCompact_coordSet hTc
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- no rows: the event is empty
    have hw := gaussWidth_nonneg E hTn hT1
    have hg : gaussNormMean 0 = 0 := by
      rw [gaussNormMean_eq]; simp [supOn_unitSphere]
    refine le_trans (le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_)) bot_le
    refine Filter.Eventually.of_forall fun Y hY => ?_
    obtain ⟨v, -, hv⟩ := hY
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, hg] at hv
    linarith
  set V := unitSphere k
  have hV : V.Nonempty := ⟨_, single_mem_unitSphere ⟨0, hk⟩⟩
  have hVs : V ⊆ unitSphere k := le_rfl
  have hVc : IsCompact V := isCompact_unitSphere k
  have hG := gordon_bilinear_compact hUc hVc hU hV hUs hVs
  rw [← gaussNormMean_eq, ← gaussWidth_eq] at hG
  change gaussNormMean k - gaussWidth T ≤ ∫ z, Phi U V z ∂stdGaussianOn (Fin q × Fin k) at hG
  have hθ : θ ≤ ∫ z, Phi U V z ∂stdGaussianOn (Fin q × Fin k) - t := by
    show gaussNormMean k - gaussWidth T - t ≤ _
    linarith
  rw [designMeasure_apply]
  calc stdGaussianOn (Fin k × Fin q) {y | designEquiv E k y ∈
        {Y | ∃ v ∈ T, Real.sqrt (∑ j, ⟪Y j, v⟫ ^ 2) ≤ θ}}
      ≤ stdGaussianOn (Fin k × Fin q)
          {y | (fun p : Fin q × Fin k => y (p.2, p.1)) ∈ {y' | Phi U V y' ≤ θ}} := by
        refine measure_mono fun y hy => ?_
        obtain ⟨v, hv, hle⟩ := hy
        set u : Fin q → ℝ := fun a => ⟪stdOrthonormalBasis ℝ E a, v⟫
        have hu : u ∈ U := ⟨v, hv, rfl⟩
        set y' : Fin q × Fin k → ℝ := fun p => y (p.2, p.1)
        set w : Fin k → ℝ := fun j => ∑ a, y (j, a) * u a
        have hw : ∀ j, ⟪designEquiv E k y j, v⟫ = w j := fun j => by
          rw [designEquiv_apply, sum_inner]
          simp only [real_inner_smul_left]
          rfl
        have hbil : ∀ z, bil y' u z = ∑ j, w j * z j := fun z => by
          simp only [bil, y', w, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
        have hsup : sSup ((fun z => bil y' u z) '' V) = Real.sqrt (∑ j, w j ^ 2) := by
          rw [← supOn_unitSphere]
          unfold supOn
          congr 1
          refine Set.image_congr fun z _ => ?_
          exact hbil z
        show Phi U V y' ≤ θ
        refine le_trans (csInf_le (bddBelow_image_of_abs_le fun u hu =>
          abs_sSup_image_le hV fun z hz => abs_bil_le y' (hUs hu) (hVs hz)) ⟨u, hu, rfl⟩) ?_
        simp only [hsup]
        simp only [hw] at hle
        exact hle
    _ = stdGaussianOn (Fin q × Fin k) {y' | Phi U V y' ≤ θ} := measure_swap k q _
    _ ≤ stdGaussianOn (Fin q × Fin k)
          {y' | Phi U V y' ≤ ∫ z, Phi U V z ∂stdGaussianOn (Fin q × Fin k) - t} :=
        measure_mono fun y' hy' => le_trans hy' hθ
    _ ≤ ENNReal.ofReal (exp (-(max t 0) ^ 2 / 2)) := Phi_lower_tail hU hV hUs hVs t
    _ = ENNReal.ofReal (exp (-t ^ 2 / 2)) := by rw [max_eq_left ht]

end Escape

end EllipsoidFitting.TighterWindow
