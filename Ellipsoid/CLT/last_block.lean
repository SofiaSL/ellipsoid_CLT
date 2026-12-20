import Ellipsoid.CLT.coefficient
import Ellipsoid.CLT.pilot_tails

/-! # The last block of Gaussian equations -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

section Completion

open Set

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

/-- Separate the full target from the image of the trace-one slice after any
number of equations. The first ℓ residuals vanish on the slice, so we can
discard their weights. Taking ℓ = 0 gives a separator on the entire sample.
Paper: Corollary 2.2. -/
theorem separator_after {v : Fin m → Fin d → ℝ} (ℓ : ℕ) (hv : ¬ CappedFit v) :
    ∃ w : Fin m → ℝ, (∀ i, i.val < ℓ → w i = 0) ∧
      ∀ X, InSectionCone v ℓ X → X.trace = 1 → 0 < lastScore v w X := by
  let S := {X : Mat d | InSectionCone v ℓ X ∧ X.trace = 1}
  let t : Fin m → ℝ := fun _ => 1 - 4 / (d : ℝ)
  have hc : IsClosed (constraintMap v '' S) :=
    ((compact_pilot_slice v _).image (constraintMap v).continuous_of_finiteDimensional).isClosed
  have hn : t ∉ constraintMap v '' S := by
    rintro ⟨X, ⟨⟨hX, hcap, _⟩, ht⟩, he⟩
    rw [ht, mul_one] at hcap
    exact hv ⟨X, hX, ht, hcap, fun i => congrFun he i⟩
  obtain ⟨f, r, hr, hf⟩ := geometric_hahn_banach_point_closed
    ((convex_pilot_slice v _).linear_image (constraintMap v)) hc hn
  let w (i : Fin m) := if i.val < ℓ then 0 else f (Pi.single i 1)
  refine ⟨w, fun i hi => by simp [w, hi], fun X hX ht => ?_⟩
  let z := constraintMap v X - t
  have hz : 0 < f z := by
    rw [show z = constraintMap v X - t from rfl, map_sub]
    exact sub_pos.mpr (hr.trans (hf _ ⟨X, ⟨hX, ht⟩, rfl⟩))
  have he : z = ∑ i, z i • Pi.single i (1 : ℝ) := by ext i; simp [Pi.single_apply]
  rw [he, map_sum] at hz
  refine hz.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : i.val < ℓ
  · simp [w, hi, z, t, constraintMap_apply, hX.2.2 i hi, ht]
  · simp [w, hi, z, t, constraintMap_apply, mul_comm]

/-- If no trace-one capped witness satisfies the full sample, strict separation
is possible using weights on the final block alone.
Paper: Corollary 2.2. -/
theorem lastSeparator_of_not_cappedFit {v : Fin m → Fin d → ℝ} (hv : ¬ CappedFit v) :
    LastSeparator v :=
  separator_after (pilotCount d m) hv

/-- Bounds on normalized weights on the reserved block. The tail cutoff gains a
factor of the square root of log L over the scale required for the support estimate.
Paper: Proposition 3.18. -/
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
Paper: Proposition 2.6. -/
def PilotSupport (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C → ∃ a : ℝ, 0 < a ∧ Tendsto (fun d =>
    (Measure.pi fun _ : Fin (m d) => standardPointLaw d).real
      {v | v ∈ pilotSurplus d (m d) ε ∧ ∃ w : Fin (m d) → ℝ, RegularWeight d C a w ∧
        ¬ ∃ X : Mat d, InSectionCone v (pilotCount d (m d)) X ∧ X.trace = 1 ∧
          lastScore v w X < 0}) atTop (𝓝 0)

/-- A regular strict separator contradicts the support estimate in the direction
of its negative. Outer subadditivity suffices for the two exceptional events.
Paper: Proposition 2.6. -/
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
Paper: Lemma 2.3. -/
theorem slicePoint_of_fit {d m : ℕ} {v : Fin m → Fin d → ℝ} (hd : 0 < d) (hm : 0 < m)
    (hv : HasEllipsoidFit v) : ∃ x, ∀ w, SlicePoint v w x 0 := by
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
  refine ⟨x, fun w => ⟨X.trace⁻¹ • X, ⟨hX.smul (inv_nonneg.mpr ht.le), ?_, fun i _ => he i⟩, ?_⟩⟩
  · simp [Matrix.trace_smul, ht.ne']
  · simp [sliceScore, he]

/-- Mixing two witnesses mixes both their levels and their scores.
Paper: Lemma 2.3. -/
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

end EllipsoidFitting.CriticalCLT
