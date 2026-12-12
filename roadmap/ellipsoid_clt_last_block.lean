import roadmap.ellipsoid_clt_coefficient
import roadmap.ellipsoid_clt_pilot_tails

/-!
# The last block of Gaussian equations

On a surplus, strict separation gives a test on the reserved rows.
On a deficit, one common test on three *fixed* pilot slices controls every
unrestricted fit, even if its level is chosen from the entire sample.
-/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

section Completion

open Set

/-! ## Separation on the trace-one slice -/

/-- The weighted sum of measurement residuals at the prescribed common level. -/
def lastScore {d m : ℕ} (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (X : Mat d) : ℝ :=
  ∑ i : Fin m, w i * (v i ⬝ᵥ (X *ᵥ v i) - (1 - 4 / (d : ℝ)))

/-- A strict linear separator of the residuals supported on the reserved block. -/
def LastSeparator {d m : ℕ} (v : Fin m → Fin d → ℝ) : Prop :=
  ∃ w : Fin m → ℝ, (∀ i : Fin m, i.val < pilotCount d m → w i = 0) ∧
    ∀ X : Mat d, InSectionCone v (pilotCount d m) X → X.trace = 1 → 0 < lastScore v w X

variable {d m : ℕ}

private theorem compact_pilot_slice (v : Fin m → Fin d → ℝ) (l : ℕ) :
    IsCompact {X : Mat d | InSectionCone v l X ∧ X.trace = 1} := by
  let K : Set (Mat d) := pi univ fun _ => pi univ fun _ => Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hK.of_isClosed_subset
  · simp only [InSectionCone, ofPred_and, ofPred_forall]
    refine (isClosed_setOfPred_posSemidef.inter
      ((isClosed_setOfPred_posSemidef.preimage (by fun_prop)).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_ (by fun_prop)))).inter
      (isClosed_eq (by fun_prop) continuous_const)
    exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  rintro X ⟨⟨hX, _⟩, ht⟩ i _ j _
  have hdiag (a : Fin d) : X a a ≤ X.trace :=
    Finset.single_le_sum (f := fun l => X l l) (fun _ _ => hX.diag_nonneg) (Finset.mem_univ a)
  let ei : Fin d → ℝ := Pi.single i 1
  let ej : Fin d → ℝ := Pi.single j 1
  have eji : X j i = X i j := by simpa using congrFun (congrFun hX.isHermitian.eq i) j
  have hp := hX.dotProduct_mulVec_nonneg (ei + ej)
  have hn := hX.dotProduct_mulVec_nonneg (ei - ej)
  simp [ei, ej, Pi.single_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_add, sub_mul, add_mul, mul_sub, eji] at hp hn
  constructor <;> linarith [hdiag i, hdiag j]

private theorem convex_pilot_slice (v : Fin m → Fin d → ℝ) (l : ℕ) :
    Convex ℝ {X : Mat d | InSectionCone v l X ∧ X.trace = 1} := by
  rintro X ⟨⟨hX, hCX, hEX⟩, htx⟩ Y ⟨⟨hY, hCY, hEY⟩, hty⟩ a b ha hb hab
  have ht : (a • X + b • Y).trace = 1 := by
    simp [Matrix.trace_add, Matrix.trace_smul, htx, hty, hab]
  refine ⟨⟨(hX.smul ha).add (hY.smul hb), ?_, fun i hi => ?_⟩, ht⟩
  · have h := (hCX.smul ha).add (hCY.smul hb)
    convert h using 1
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    module
  · rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, hEX i hi, hEY i hi,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul]
    ring

/-- If no trace-one capped witness satisfies the full sample, strict separation
is possible using weights on the final block alone.
Paper: Successive sections, Section 8. -/
theorem lastSeparator_of_not_cappedFit {v : Fin m → Fin d → ℝ} (hv : ¬ CappedFit v) :
    LastSeparator v := by
  let S := {X : Mat d | InSectionCone v (pilotCount d m) X ∧ X.trace = 1}
  let t : Fin m → ℝ := fun _ => 1 - 4 / (d : ℝ)
  have hc : IsClosed (constraintMap v '' S) :=
    ((compact_pilot_slice v _).image (constraintMap v).continuous_of_finiteDimensional).isClosed
  have hn : t ∉ constraintMap v '' S := by
    rintro ⟨X, ⟨⟨hX, hcap, _⟩, ht⟩, he⟩
    rw [ht, mul_one] at hcap
    exact hv ⟨X, hX, ht, hcap, fun i => congrFun he i⟩
  obtain ⟨f, r, hr, hf⟩ := geometric_hahn_banach_point_closed
    ((convex_pilot_slice v _).linear_image (constraintMap v)) hc hn
  let w (i : Fin m) := if i.val < pilotCount d m then 0 else f (Pi.single i 1)
  refine ⟨w, fun i hi => by simp [w, hi], fun X hX ht => ?_⟩
  let z := constraintMap v X - t
  have hz : 0 < f z := by
    rw [show z = constraintMap v X - t from rfl, map_sub]
    exact sub_pos.mpr (hr.trans (hf _ ⟨X, ⟨hX, ht⟩, rfl⟩))
  have he : z = ∑ i, z i • Pi.single i (1 : ℝ) := by ext i; simp [Pi.single_apply]
  rw [he, map_sum] at hz
  apply hz.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  by_cases hi : i.val < pilotCount d m
  · simp [w, hi, z, t, constraintMap_apply, hX.2.2 i hi, ht]
  · simp [w, hi, z, t, constraintMap_apply, mul_comm]

/-! ## Reduction to spread and support estimates -/

/-- Bounds on normalized weights on the reserved block. The tail cutoff gains a
factor of the square root of log L over the scale required for the support estimate.
Paper: Completing a narrow pilot cone, equation (4). -/
def RegularWeight (d : ℕ) {m : ℕ} (C a : ℝ) (w : Fin m → ℝ) : Prop :=
  let r : ℝ := lastBlockSize d
  let L := r / d
  (∀ i : Fin m, i.val < pilotCount d m → w i = 0) ∧
    (∑ i, |w i|) / Real.sqrt r ∈ Icc (1/2 : ℝ) 2 ∧
    (∃ T : Finset (Fin m), (∑ i ∈ T, |w i|) ≤ L ∧ (∑ i ∈ Tᶜ, (w i)^2) ≤ C^2) ∧
    (∑ i with a / Real.sqrt d < |w i|, |w i|) / Real.sqrt r ≤
      1 / (L * Real.log L * Real.sqrt (Real.log L))

/-- A strict separator that satisfies the weight bounds for the final block. -/
def RegularSeparator {d m : ℕ} (v : Fin m → Fin d → ℝ) (C a : ℝ) : Prop :=
  ∃ w : Fin m → ℝ, RegularWeight d C a w ∧
    ∀ X : Mat d, InSectionCone v (pilotCount d m) X → X.trace = 1 → 0 < lastScore v w X

/-- With vanishing exceptional probability, strict separation admits regular weights. -/
def SeparatorSpread (m : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → Tendsto (fun d =>
    (Measure.pi fun _ : Fin (m d) => standardPointLaw d).real
      {v | LastSeparator v ∧ ¬ RegularSeparator v C a}) atTop (𝓝 0)

/-- On a surplus, every regular weight has a negative score somewhere on the pilot
slice, outside an event of vanishing probability.
Paper: Completing a narrow pilot cone, Section 5. -/
def PilotSupport (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C → ∃ a : ℝ, 0 < a ∧ Tendsto (fun d =>
    (Measure.pi fun _ : Fin (m d) => standardPointLaw d).real
      {v | v ∈ pilotSurplus d (m d) ε ∧ ∃ w : Fin (m d) → ℝ, RegularWeight d C a w ∧
        ¬ ∃ X : Mat d, InSectionCone v (pilotCount d (m d)) X ∧ X.trace = 1 ∧
          lastScore v w X < 0}) atTop (𝓝 0)

/-- A regular strict separator contradicts the support estimate in the direction
of its negative. Outer subadditivity suffices for the two exceptional events.
Paper: Completing a narrow pilot cone, Section 5. -/
theorem pilotCompletion_of_support {m : ℕ → ℕ} (hspread : SeparatorSpread m)
    (hsupport : PilotSupport m) : PilotCompletion m := by
  intro ε hε
  obtain ⟨C, hC, hs⟩ := hspread
  obtain ⟨a, ha, ht⟩ := hsupport ε hε C hC
  have hlim := (hs a ha).add ht
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => measureReal_nonneg) fun d => ?_
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro v ⟨hv, hn⟩
  by_cases hreg : RegularSeparator v C a
  · obtain ⟨w, hw, hpos⟩ := hreg
    refine Or.inr ⟨hv, w, hw, ?_⟩
    rintro ⟨X, hX, htr, hneg⟩
    exact (hpos X hX htr).not_ge hneg.le
  · exact Or.inl ⟨lastSeparator_of_not_cappedFit hn, hreg⟩

end Completion

/-! ## Trace-one slices at any level -/

/-- A trace-one positive semidefinite matrix satisfying the pilot equations
at the shifted level. -/
def InPilotSlice {d m : ℕ} (v : Fin m → Fin d → ℝ) (x : ℝ) (X : Mat d) : Prop :=
  X.PosSemidef ∧ X.trace = 1 ∧ ∀ i : Fin m, i.val < pilotCount d m →
    v i ⬝ᵥ (X *ᵥ v i) = 1 - (4 + x) / (d : ℝ)

/-- The weighted residual. On the pilot slice only the final block contributes. -/
def sliceScore {d m : ℕ} (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (x : ℝ) (X : Mat d) : ℝ :=
  ∑ i : Fin m, w i * (v i ⬝ᵥ (X *ᵥ v i) - (1 - (4 + x) / (d : ℝ)))

/-- An attainable score at a given level. -/
def SlicePoint {d m : ℕ} (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (x y : ℝ) : Prop :=
  ∃ X, InPilotSlice v x X ∧ sliceScore v w x X = y

/-- Normalizing a fit to trace one gives common level `1 / trace X` on every row.
Paper: Signed angular sharpness, Section 3. -/
theorem slicePoint_of_fit {d m : ℕ} {v : Fin m → Fin d → ℝ} (hd : 0 < d) (hm : 0 < m)
    (hv : HasEllipsoidFit v) (w : Fin m → ℝ) : ∃ x, SlicePoint v w x 0 := by
  obtain ⟨X, hX, hfit⟩ := hv
  have hx : X ≠ 0 := by
    intro he
    have h := hfit ⟨0, hm⟩
    simp [he] at h
  have ht : 0 < X.trace :=
    lt_of_le_of_ne hX.trace_nonneg (Ne.symm (mt hX.trace_eq_zero_iff.mp hx))
  let x := (d : ℝ) * (1 - X.trace⁻¹) - 4
  have hlevel : 1 - (4 + x) / (d : ℝ) = X.trace⁻¹ := by
    have hd' : (d : ℝ) ≠ 0 := by positivity
    unfold x
    rw [add_sub_cancel, mul_div_cancel_left₀ _ hd', sub_sub_cancel]
  have he (i : Fin m) : v i ⬝ᵥ ((X.trace⁻¹ • X) *ᵥ v i) = 1 - (4 + x) / (d : ℝ) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hfit, mul_one, hlevel]
  refine ⟨x, X.trace⁻¹ • X, ⟨hX.smul (inv_nonneg.mpr ht.le), ?_, fun i _ => he i⟩, ?_⟩
  · simp [Matrix.trace_smul, ht.ne']
  · simp [sliceScore, he]

/-- Mixing two witnesses mixes both their levels and their scores.
Paper: Signed angular sharpness, Section 3. -/
theorem slicePoint_mix {d m : ℕ} (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ)
    {x y x' y' a b : ℝ} (h : SlicePoint v w x y) (h' : SlicePoint v w x' y')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    SlicePoint v w (a*x + b*x') (a*y + b*y') := by
  obtain ⟨X, ⟨hX, ht, he⟩, rfl⟩ := h
  obtain ⟨X', ⟨hX', ht', he'⟩, rfl⟩ := h'
  have hlevel : 1 - (4 + (a*x + b*x')) / (d : ℝ) =
      a * (1 - (4 + x) / (d : ℝ)) + b * (1 - (4 + x') / (d : ℝ)) := by
    linear_combination (4 / (d : ℝ) - 1) * hab
  have hrow (i : Fin m) : v i ⬝ᵥ ((a • X + b • X') *ᵥ v i) =
      a * (v i ⬝ᵥ (X *ᵥ v i)) + b * (v i ⬝ᵥ (X' *ᵥ v i)) := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  refine ⟨a • X + b • X', ⟨(hX.smul ha).add (hX'.smul hb), ?_, ?_⟩, ?_⟩
  · simp [Matrix.trace_add, Matrix.trace_smul, ht, ht', hab]
  · intro i hi
    rw [hrow, he i hi, he' i hi, hlevel]
  · unfold sliceScore
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrow, hlevel]
    ring

/-! ## Bounding all levels by three slices -/

/-- All values on the slice at `x` are at most `z + δ`, and one is at least `z - δ`. -/
def SliceApprox (P : ℝ → ℝ → Prop) (x z δ : ℝ) : Prop :=
  (∀ y, P x y → y ≤ z + δ) ∧ ∃ y, P x y ∧ z - δ ≤ y

private theorem three_level_bound_right {P : ℝ → ℝ → Prop} {h c z δ : ℝ}
    (mix : ∀ {x y x' y' a b : ℝ}, P x y → P x' y' → 0 ≤ a → 0 ≤ b → a + b = 1 →
      P (a * x + b * x') (a * y + b * y'))
    (hh : 0 < h) (hδ : 0 ≤ δ) (hc : 2 * δ ≤ c)
    (hm : SliceApprox P (-h) (z - c) δ) (h0 : SliceApprox P 0 z δ)
    (hp : SliceApprox P h (z - c) δ) {x y : ℝ} (hx : 0 ≤ x) (hy : P x y) :
    y ≤ z + c + 3 * δ := by
  rcases le_total x h with hxh | hhx
  · -- Between the center and the right slice, interpolate with the left slice.
    obtain ⟨v, hv, hlo⟩ := hm.2
    have hd : 0 < h + x := by positivity
    have ht := mix hy hv (div_nonneg hh.le hd.le) (div_nonneg hx hd.le)
      (by rw [← add_div, div_self hd.ne'])
    rw [show h / (h + x) * x + x / (h + x) * -h = 0 by field_simp; ring] at ht
    have hu := h0.1 _ ht
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hd] at hu
    apply le_of_mul_le_mul_left _ hh
    linarith [mul_le_mul_of_nonneg_left hlo hx,
      mul_le_mul_of_nonneg_right hxh (show 0 ≤ c + 2 * δ by linarith)]
  · -- Beyond the right slice, interpolate back to that slice from the center.
    obtain ⟨v, hv, hlo⟩ := h0.2
    have hx' := hh.trans_le hhx
    have ht := mix hy hv (div_nonneg hh.le hx) (div_nonneg (sub_nonneg.mpr hhx) hx)
      (by rw [← add_div, add_sub_cancel, div_self hx'.ne'])
    rw [mul_zero, add_zero, div_mul_cancel₀ _ hx'.ne'] at ht
    have hu := hp.1 _ ht
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hx'] at hu
    suffices y ≤ z - δ by linarith
    apply le_of_mul_le_mul_left _ hh
    linarith [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hhx),
      mul_le_mul_of_nonneg_right hc hx]

/-- A drop of at least twice the tolerance at the two outer slices gives a uniform
upper bound at every real level, including any level chosen from the data.
Paper: From three fixed levels to an unrestricted upper bound, (S8)–(S9). -/
theorem three_level_bound {P : ℝ → ℝ → Prop} {h c z δ : ℝ}
    (mix : ∀ {x y x' y' a b : ℝ}, P x y → P x' y' → 0 ≤ a → 0 ≤ b → a + b = 1 →
      P (a * x + b * x') (a * y + b * y'))
    (hh : 0 < h) (hδ : 0 ≤ δ) (hc : 2 * δ ≤ c)
    (hm : SliceApprox P (-h) (z - c) δ) (h0 : SliceApprox P 0 z δ)
    (hp : SliceApprox P h (z - c) δ) {x y : ℝ} (hy : P x y) :
    y ≤ z + c + 3 * δ := by
  rcases le_total 0 x with hx | hx
  · exact three_level_bound_right mix hh hδ hc hm h0 hp hx hy
  refine three_level_bound_right (P := fun s v => P (-s) v) ?_ hh hδ hc ?_ ?_
    hm (neg_nonneg.mpr hx) ?_
  · intro s v s' v' a b hv hv' ha hb hab
    simpa only [mul_neg, neg_add] using mix hv hv' ha hb hab
  · simpa only [SliceApprox, neg_neg] using hp
  · simpa only [SliceApprox, neg_zero] using h0
  · simpa only [neg_neg] using hy

variable {m : ℕ → ℕ} {α : ℝ}

/-! ## Deficit and three fixed levels -/

/-- The three estimates have to hold for the same weights. The score is on
the trace-one slice, with all scalar normalization absorbed in the weights.
Paper: From three fixed levels to an unrestricted upper bound, (S8). -/
def ThreeSliceTest {d m : ℕ} (v : Fin m → Fin d → ℝ) (h δ : ℝ) : Prop :=
  ∃ w : Fin m → ℝ, ∀ x ∈ ({-h, 0, h} : Set ℝ),
    SliceApprox (SlicePoint v w) x
      (pilotSurplusRV v - (AngularCoefficient.correction (4+x) - AngularCoefficient.correction 4)) δ

/-- High probability simultaneous test for fixed spacing and tolerance.
Outer probability suffices, so no measurable choice of weights is needed. -/
def ThreeSliceEstimate (m : ℕ → ℕ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun d => (pilotLawMeasure d (m d)).real {v | ¬ ThreeSliceTest v h δ})
      atTop (𝓝 0)

/-- At a fit the affine score is zero at some level. Interpolation with the
three known levels bounds how far below the reserved count the pilot can lie.
Paper: From three fixed levels to an unrestricted upper bound, (S9). -/
theorem ThreeSliceTest.fit_bound {d n : ℕ} {v : Fin n → Fin d → ℝ} {h δ : ℝ}
    (ht : ThreeSliceTest v h δ) (hd : 0 < d) (hn : 0 < n) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hc : 2 * δ ≤ kappa/4 * h^2) (hv : HasEllipsoidFit v) :
    0 ≤ pilotSurplusRV v + kappa/4 * h^2 + 3 * δ := by
  obtain ⟨w, hw⟩ := ht
  obtain ⟨x, hx⟩ := slicePoint_of_fit hd hn hv w
  have he (t : ℝ) :
      AngularCoefficient.correction (4+t) - AngularCoefficient.correction 4 = kappa/4 * t^2 := by
    rw [AngularCoefficient.correction_eq, AngularCoefficient.correction_eq]
    ring
  simp_rw [he] at hw
  refine three_level_bound (P := SlicePoint v w) (z := pilotSurplusRV v)
    (slicePoint_mix v w) hh hδ hc ?_ ?_ ?_ hx
  · simpa only [neg_sq] using hw (-h) (by simp)
  · simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] using hw 0 (by simp)
  · exact hw h (by simp)

/-- The unrestricted deficit estimate follows from tests at just three
deterministic levels, for each fixed tolerance.
Paper: From three fixed levels to an unrestricted upper bound, (S1). -/
theorem pilotExclusion_of_three_slices (hm : CriticalScale m α)
    (ht : ThreeSliceEstimate m) : PilotExclusion m := by
  intro ε hε
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), kappa/4 * h^2 < ε/2 :=
    (show Continuous (fun h : ℝ => kappa/4 * h^2) by fun_prop).continuousAt.continuousWithinAt.tendsto
      |>.eventually_lt_const (by simpa using half_pos hε)
  obtain ⟨h, hc, hh, h1⟩ := (small.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  let δ := kappa/4 * h^2 / 4
  have hδ : 0 < δ := by have := kappa_pos; unfold δ; positivity
  have he : 2 * δ ≤ kappa/4 * h^2 := by unfold δ at *; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht h hh h1 δ hδ)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hm.eventually_admissible] with d hd
  refine measureReal_mono ?_
  rintro v ⟨hv, hneg⟩ htest
  have hb := ThreeSliceTest.fit_bound htest hd.1 (hd.1.trans_le hd.2) hh hδ.le he hv
  apply hneg
  rw [← pilotSurplusRV_preimage_Ici hd.1]
  change -ε ≤ pilotSurplusRV v
  unfold δ at hb
  linarith

end EllipsoidFitting.CriticalCLT
