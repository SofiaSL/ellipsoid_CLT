import roadmap.ellipsoid_clt_joint_radius
import roadmap.ellipsoid_clt_insertion_bound

/-!
# Scalar smoothing of the coupled signed insertion sum at critical scale

Averaging both row tests over levels uniformly distributed in a window of radius
`d⁻³` about one changes the signed replacement sum by a term tending to zero.
The proof bounds the perturbation on every nonempty good cavity and transfers the
bound to the original coupled hybrid. Empty and bad cavities contribute zero.
-/

noncomputable section

open Set MeasureTheory Matrix Filter Topology
open scoped BigOperators symmDiff
namespace EllipsoidFitting.CriticalCLT

/-- Good backgrounds admitting an inserted row at affine level `1+t`. -/
def shiftedInsertionEvent {d m : ℕ} (i : Fin m) (F : RowNoise d → Mat d)
    (t : ℝ) : Set (Fin m → RowNoise d) :=
  {z | goodCavity z i.val ∧ ∃ X ∈ cavityWitnesses z i.val,
    frobInner (affineMeasurement (F (z i))) X = 1+t}

private theorem continuous_inserted_row {d : ℕ} {F : RowNoise d → Mat d}
    (hF : F = (fun w => rankOneRow w.1) ∨ F = oneLegRow) : Continuous F := by
  rcases hF with rfl | rfl
  · fun_prop [rankOneRow, Matrix.vecMulVec]
  · fun_prop [oneLegRow, traceAxis, oneLegScale, traceCoordinate, tracelessGaussian,
      canonicalGaussian, radiusSq]

private theorem measurable_shiftedInsertionEvent {d m : ℕ} (i : Fin m) (F : RowNoise d → Mat d)
    (hF : Continuous F) :
    MeasurableSet {p : ℝ × (Fin m → RowNoise d) | p.2 ∈ shiftedInsertionEvent i F p.1} := by
  let C : Set ((ℝ × (Fin m → RowNoise d)) × Mat d) :=
    {p | p.2.PosSemidef} ∩ (⋂ j : Fin m, ⋂ (_ : j.val ≠ i.val),
      {p | frobInner (affineMeasurement (hybridRows p.1.2 i.val j)) p.2 = 1}) ∩
      {p | frobInner (affineMeasurement (F (p.1.2 i))) p.2 = 1+p.1.1}
  have hr (j : Fin m) : Continuous (fun p : (ℝ × (Fin m → RowNoise d)) × Mat d =>
      affineMeasurement (hybridRows p.1.2 i.val j)) := by
    unfold hybridRows
    split_ifs <;> fun_prop [affineMeasurement, rankOneRow, oneLegRow, traceAxis, oneLegScale,
      traceCoordinate, tracelessGaussian, canonicalGaussian, radiusSq, Matrix.vecMulVec]
  have he (j : Fin m) : Continuous (fun p : (ℝ × (Fin m → RowNoise d)) × Mat d =>
      frobInner (affineMeasurement (hybridRows p.1.2 i.val j)) p.2) := by
    simp only [frobInner_eq_sum]
    fun_prop (disch := exact hr j)
  have ht : Continuous (fun p : (ℝ × (Fin m → RowNoise d)) × Mat d =>
      frobInner (affineMeasurement (F (p.1.2 i))) p.2) := by
    simp only [frobInner_eq_sum]
    fun_prop [affineMeasurement]
  have hC : IsClosed C := ((isClosed_setOfPred_posSemidef.preimage continuous_snd).inter
    (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (he j) continuous_const)).inter
    (isClosed_eq ht (by fun_prop))
  have hset : {p : ℝ × (Fin m → RowNoise d) | p.2 ∈ shiftedInsertionEvent i F p.1} =
      (Prod.snd ⁻¹' {z | goodCavity z i.val}) ∩ (Prod.fst '' C) := by
    ext p
    change (goodCavity p.2 i.val ∧ _) ↔ _
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_image, C, mem_iInter, cavityWitnesses]
    constructor
    · rintro ⟨hg, X, hX, hf⟩
      exact ⟨hg, (p,X), ⟨⟨hX.1,hX.2⟩,hf⟩, rfl⟩
    · rintro ⟨hg, ⟨_,X⟩, ⟨⟨hx,hb⟩,hf⟩, rfl⟩
      exact ⟨hg, X, ⟨hx,hb⟩, hf⟩
  rw [hset]
  apply ((measurableSet_goodCavity d m i.val).preimage measurable_snd).inter
  let _ : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  obtain ⟨K,hK,e⟩ := (isSigmaCompact_univ.of_isClosed_subset hC (subset_univ _)).image continuous_fst
  rw [←e]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

private theorem measurable_shift_fiber {d m : ℕ} (i : Fin m) (F : RowNoise d → Mat d)
    (hF : Continuous F) (t : ℝ) : MeasurableSet (shiftedInsertionEvent i F t) := by
  have H := (measurable_shiftedInsertionEvent i F hF).preimage
    (measurable_const.prodMk measurable_id : Measurable (fun z : Fin m → RowNoise d => (t,z)))
  change MeasurableSet {z : Fin m → RowNoise d | z ∈ shiftedInsertionEvent i F t} at H
  exact H

private theorem zero_shiftedInsertionProb {d m : ℕ} (hm : 2 ≤ m) (i : Fin m) (F : RowNoise d → Mat d) :
    (noiseLaw d m).real (shiftedInsertionEvent i F 0) = goodInsertedProb F m i.val := by
  unfold goodInsertedProb
  apply congrArg ((noiseLaw d m).real)
  ext z
  change (goodCavity z i.val ∧ _) ↔ (goodCavity z i.val ∧ _)
  apply and_congr_right
  intro hg
  have he : (fun j : Fin m => if j.val = i.val then F (z j) else hybridRows z i.val j) =
      (fun j : Fin m => if j.val = i.val then F (z i) else hybridRows z i.val j) := by
    funext j
    by_cases h : j.val = i.val
    · rw [Fin.ext h]
    · simp [h]
  rw [he]
  simpa using (commonLevel_iff_affine_insertion hm i (F (z i)) hg).symm

private theorem shifted_insert_event_update {d m : ℕ} (z : Fin m → RowNoise d) (i : Fin m)
    (F : RowNoise d → Mat d) (w : RowNoise d) (t : ℝ) :
    Function.update z i w ∈ shiftedInsertionEvent i F t ↔
      goodCavity z i.val ∧ 1+t ∈ (frobInner (affineMeasurement (F w))) '' cavityWitnesses z i.val := by
  simp only [shiftedInsertionEvent, mem_ofPred_eq, goodCavity_update, cavityWitnesses_update,
    Function.update_self, mem_image]

/-- A fixed scalar shift changes the original coupled good-insertion probability
by at most the cost of the two endpoint bands, uniformly in the hybrid index. -/
theorem shiftedInsertionProb_sub_le {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (i : Fin m)
    (F : RowNoise d → Mat d) (hF : F = (fun w => rankOneRow w.1) ∨ F = oneLegRow)
    {δ t : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) (ht : |t| ≤ δ) :
    |(noiseLaw d m).real (shiftedInsertionEvent i F t) - goodInsertedProb F m i.val| ≤
      2 * (Real.sqrt d * Real.log ((1+δ)/(1-δ))) := by
  have hc := continuous_inserted_row hF
  let A := shiftedInsertionEvent i F t
  let B := shiftedInsertionEvent i F 0
  rw [←zero_shiftedInsertionProb hm i F]
  refine (abs_measureReal_sub_le_measureReal_symmDiff
    (measurable_shift_fiber i F hc t).nullMeasurableSet
    (measurable_shift_fiber i F hc 0).nullMeasurableSet).trans ?_
  have hp : 0 ≤ 2 * (Real.sqrt d * Real.log ((1+δ)/(1-δ))) := by
    have hl := Real.log_nonneg ((one_le_div (sub_pos.mpr hδ1)).mpr (by linarith : 1-δ ≤ 1+δ))
    positivity
  have H := row_event_le_of_frozen_bound i (S := univ) (reject := A ∆ B)
    ((measurable_shift_fiber i F hc t).symmDiff (measurable_shift_fiber i F hc 0)) hp
  rw [univ_inter] at H
  apply H
  intro z _
  by_cases hg : goodCavity z i.val
  · let K := cavityWitnesses z i.val
    obtain ⟨hK,hv⟩ := cavity_compact hd hm i.isLt hg
    by_cases hn : K.Nonempty
    · let G := fun w => affineMeasurement (F w)
      let L := fun w => sInf (frobInner (G w) '' K)
      let U := fun w => sSup (frobInner (G w) '' K)
      have hG : G = (fun w => affineMeasurement (rankOneRow w.1)) ∨
          G = (fun w => affineMeasurement (oneLegRow w)) := by
        rcases hF with h | h
        · exact Or.inl (by simp only [G,h])
        · exact Or.inr (by simp only [G,h])
      have he (w : RowNoise d) : frobInner (G w) '' K = Icc (L w) (U w) := by
        have hcont : Continuous (frobInner (G w)) := by
          change Continuous (fun X : Mat d => frobInner (G w) X)
          simp only [frobInner_eq_sum]
          fun_prop
        have hk : IsCompact (frobInner (G w) '' K) := hK.image hcont
        exact eq_Icc_csInf_csSup_of_connected_bdd_closed
          (⟨hn.image _, hv.isPreconnected.image _ hcont.continuousOn⟩)
          hk.bddBelow hk.bddAbove hk.isClosed
      apply (measureReal_mono (s₂ := {w | ¬ ((L w ≤ 1 ∧ 1 ≤ U w) ↔
          (L w - t ≤ 1 ∧ 1 ≤ U w - t))}) ?_).trans
        (compact_cavity_crossing_perturbation_le hd hK hn G hG
          (fun w => L w-t) (fun w => U w-t) hδ hδ1
          (fun w => by simpa [L, K] using ht) (fun w => by simpa [U, K] using ht))
      intro w hw hiff
      have hiff' : 1 ∈ frobInner (G w) '' K ↔ 1+t ∈ frobInner (G w) '' K := by
        rw [he]
        exact hiff.trans (and_congr (by simp only [sub_le_iff_le_add]) (by simp only [le_sub_iff_add_le]))
      rcases hw with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact h2 ((shifted_insert_event_update z i F w 0).mpr
          ⟨hg, by simpa using hiff'.mpr ((shifted_insert_event_update z i F w t).mp h1).2⟩)
      · exact h2 ((shifted_insert_event_update z i F w t).mpr
          ⟨hg, hiff'.mp (by simpa using ((shifted_insert_event_update z i F w 0).mp h1).2)⟩)
    · have h0 : K = ∅ := not_nonempty_iff_eq_empty.mp hn
      have he : {w | Function.update z i w ∈ A ∆ B} = ∅ := by
        ext w
        simp [A, B, Set.mem_symmDiff, shifted_insert_event_update, ← show K = cavityWitnesses z i.val from rfl, h0]
      simpa only [he, measureReal_empty] using hp
  · have he : {w | Function.update z i w ∈ A ∆ B} = ∅ := by
      ext w
      simp [A, B, Set.mem_symmDiff, shifted_insert_event_update, hg]
    simpa only [he, measureReal_empty] using hp


/-- Average the coupled good-insertion probability over affine levels uniformly
distributed between `1-δ` and `1+δ`. -/
def uniformLevelInsertionProb {d m : ℕ} (i : Fin m) (F : RowNoise d → Mat d) (δ : ℝ) : ℝ :=
  ∫ u : Icc (0:ℝ) 1, (noiseLaw d m).real (shiftedInsertionEvent i F (δ*(2*(u:ℝ)-1)))

/-- Uniformly averaging the inserted level preserves each frozen-index good
insertion probability up to the endpoint-band bound. -/
theorem uniformLevelInsertionProb_error {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (i : Fin m)
    (F : RowNoise d → Mat d) (hF : F = (fun w => rankOneRow w.1) ∨ F = oneLegRow)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    |uniformLevelInsertionProb i F δ - goodInsertedProb F m i.val| ≤
      2 * (Real.sqrt d * Real.log ((1+δ)/(1-δ))) := by
  let t (u : Icc (0:ℝ) 1) := δ*(2*(u:ℝ)-1)
  let f (u : Icc (0:ℝ) 1) := (noiseLaw d m).real (shiftedInsertionEvent i F (t u))
  have hc := continuous_inserted_row hF
  have hf : Measurable f := by
    have h := (measurable_measure_prodMk_left (ν := noiseLaw d m)
      (measurable_shiftedInsertionEvent i F hc)).ennreal_toReal
    exact h.comp (by dsimp [t]; fun_prop : Measurable t)
  have hi : Integrable f volume := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg (μ := noiseLaw d m))]
    exact measureReal_le_one)
  let P := goodInsertedProb F m i.val
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure (Icc (0:ℝ) 1)))
    (f := fun x => f x-P) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      apply shiftedInsertionProb_sub_le hd hm i F hF hδ hδ1
      change |δ * (2*(x:ℝ)-1)| ≤ δ
      rw [abs_mul, abs_of_nonneg hδ]
      apply mul_le_of_le_one_right hδ
      exact abs_le.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩)
  rw [integral_sub hi (integrable_const P)] at h
  simpa [uniformLevelInsertionProb, f, t, P] using h

/-- Signed surrogate obtained by averaging both affine insertion tests over the
same uniform scalar level window. -/
def uniformLevelSignedSum (d m : ℕ) (δ : ℝ) : ℝ :=
  ∑ i : Fin m, (uniformLevelInsertionProb i (fun w : RowNoise d => rankOneRow w.1) δ -
    uniformLevelInsertionProb (d := d) i oneLegRow δ)

/-- At critical scale scalar uniform smoothing of width `d⁻³` preserves the signed
replacement sum up to a vanishing error. -/
theorem uniformLevelSignedSum_remainder {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => uniformLevelSignedSum d (m d) (1/(d:ℝ)^3) -
      ∑ k ∈ Finset.range (m d), (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0) := by
  let b := fun d : ℕ => (m d : ℝ) * (2 * (Real.sqrt d *
    Real.log ((1+1/(d:ℝ)^3)/(1-1/(d:ℝ)^3))))
  have hzero : Tendsto b atTop (𝓝 0) := hm.endpoint_band_budget_tendsto_zero
  have htwo : Tendsto (fun d => 2 * b d) atTop (𝓝 0) := by
    simpa using hzero.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using htwo.neg) htwo
  all_goals
    filter_upwards [hm.eventually_interior, eventually_ge_atTop (2:ℕ)] with d hd hd2
    let δ := 1/(d:ℝ)^3
    let B := 2 * (Real.sqrt (d:ℝ) * Real.log ((1+δ)/(1-δ)))
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd2
    have hδ1 : δ < 1 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hd' 3]
    have herr (i : Fin (m d)) :
        |(uniformLevelInsertionProb i (fun w : RowNoise d => rankOneRow w.1) δ -
          uniformLevelInsertionProb (d := d) i oneLegRow δ) -
          (angularFlux d (m d) i.val - ghostFlux d (m d) i.val)| ≤ B+B := by
      obtain ⟨hT,_,hJ⟩ := conditional_interval_formula hd.1 hd.2.1 i.isLt
      simp only [angularFlux, ghostFlux, sub_sub_sub_cancel_right, ←hT, ←hJ]
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add
        (uniformLevelInsertionProb_error hd.1 hd.2.1 i _ (Or.inl rfl) hδ hδ1)
        (uniformLevelInsertionProb_error hd.1 hd.2.1 i _ (Or.inr rfl) hδ hδ1))
    have hsum : |uniformLevelSignedSum d (m d) δ - ∑ k ∈ Finset.range (m d),
        (angularFlux d (m d) k - ghostFlux d (m d) k)| ≤ 2*b d := by
      rw [←Fin.sum_univ_eq_sum_range (fun k => angularFlux d (m d) k - ghostFlux d (m d) k),
        uniformLevelSignedSum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => herr i)).trans_eq ?_)
      simp [b,B,δ]
      ring
  · exact (abs_le.mp hsum).1
  · exact (abs_le.mp hsum).2

/-- The uniformly smoothed signed sum vanishes exactly when the original
signed angular balance holds along this schedule. -/
theorem signed_balance_iff_uniform_level_smoothing {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d),
      (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0) ↔
    Tendsto (fun d => uniformLevelSignedSum d (m d) (1/(d:ℝ)^3)) atTop (𝓝 0) := by
  have he := uniformLevelSignedSum_remainder hm
  constructor
  · intro h
    simpa using he.add h
  · intro h
    simpa using h.sub he

end EllipsoidFitting.CriticalCLT
