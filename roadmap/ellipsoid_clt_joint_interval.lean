import roadmap.ellipsoid_clt_joint_radius
import roadmap.ellipsoid_clt_insertion_bound

/-!
# Conditional fitting probabilities from a common inverse radius

The affine measurements of both row laws are linear in the same independent
squared radius. The associated linear support intervals use its reciprocal CDF in
twice the ambient dimension.
-/

noncomputable section
open MeasureTheory Matrix EllipsoidFitting.Graph.RemainingScaffold
namespace EllipsoidFitting.CriticalCLT

/-- Rows for which some member of a fixed witness set has affine measurement one. -/
def cavityFitEvent {d : ℕ} (F : RowNoise d → Mat d) (C : Set (Mat d)) : Set (RowNoise d) :=
  {w | ∃ X ∈ C, frobInner (affineMeasurement (F w)) X = 1}

theorem measurableSet_cavityFitEvent {d : ℕ} {F : RowNoise d → Mat d}
    (hF : Continuous F) {C : Set (Mat d)} (hC : IsCompact C) : MeasurableSet (cavityFitEvent F C) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let E := {p : RowNoise d × C | frobInner (affineMeasurement (F p.1)) p.2.val = 1}
  have hA : Continuous (fun p : RowNoise d × C => affineMeasurement (F p.1)) := by
    unfold affineMeasurement
    fun_prop
  have hX : Continuous (fun p : RowNoise d × C => (p.2.val : Mat d)) :=
    continuous_subtype_val.comp continuous_snd
  have hE : IsClosed E := by
    apply isClosed_eq _ continuous_const
    simp only [frobInner_eq_sum]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (hA.matrix_elem i j).mul (hX.matrix_elem i j)
  convert (isClosedMap_fst_of_compactSpace E hE).measurableSet using 1
  ext w
  change (∃ X ∈ C, frobInner _ X = 1) ↔ _
  constructor
  · rintro ⟨X,hX,h⟩
    exact ⟨(w,⟨X,hX⟩),h,rfl⟩
  · rintro ⟨⟨_,X⟩,h,rfl⟩
    exact ⟨X.val,X.property,h⟩

/-- After drawing the joint direction and the matrix, feasibility is membership of
the independent reciprocal radius in the linear image of the witness set. -/
theorem polarJointRow_mem_fit_iff {d : ℕ} (F : RowNoise d → Mat d)
    (hscale : ∀ (t : ℝ) (u : Fin (d+d) → ℝ) a,
      affineMeasurement (F (jointRow (t • u) a)) = t^2 • affineMeasurement (F (jointRow u a)))
    (K : Set (Mat d)) (u g : Fin (d+d) → ℝ) (a : Fin d → Fin d → ℝ) (hg : 0 < radiusSq g) :
    jointRow (Real.sqrt (radiusSq g) • unitDir u) a ∈ cavityFitEvent F K ↔
      (radiusSq g)⁻¹ ∈ frobInner (affineMeasurement (F (jointRow (unitDir u) a))) '' K := by
  unfold cavityFitEvent
  simp only [Set.mem_ofPred_eq, hscale, frobInner_smul_left, Real.sq_sqrt hg.le, Set.mem_image]
  exact exists_congr fun X => and_congr_right fun _ =>
    ⟨eq_inv_of_mul_eq_one_right, fun h => by rw [h, mul_inv_cancel₀ hg.ne']⟩

/-- Conditional on the joint direction and the Gaussian matrix, each endpoint
uses the same inverse chi-square CDF. Empty and singleton intervals have zero mass. -/
theorem compact_fit_eq_joint_interval {d : ℕ} (hd : 0 < d) (F : RowNoise d → Mat d)
    (hF : Continuous F) (hscale : ∀ (t : ℝ) (u : Fin (d+d) → ℝ) a,
      affineMeasurement (F (jointRow (t • u) a)) = t^2 • affineMeasurement (F (jointRow u a)))
    {K : Set (Mat d)} (hK : IsCompact K) (hv : Convex ℝ K) :
    (rowNoiseLaw d).real (cavityFitEvent F K) =
      ∫ p, let f := frobInner (affineMeasurement (F (jointRow (unitDir p.1) p.2)))
        invRadiusCDF (d+d) (sSup (f '' K)) - invRadiusCDF (d+d) (sInf (f '' K))
          ∂((standardPointLaw (d+d)).prod (Measure.pi fun _ : Fin d => standardPointLaw d)) := by
  let E := cavityFitEvent F K
  have hE := measurableSet_cavityFitEvent hF hK
  have hp := measurePreserving_polarJointRow hd
  rw [measureReal_def, ← hp.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply (hE.preimage hp.measurable), ← integral_toReal
      (measurable_measure_prodMk_left (hE.preimage hp.measurable)).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with p
  let f := frobInner (affineMeasurement (F (jointRow (unitDir p.1) p.2)))
  have hf : Continuous f := by
    change Continuous (fun X => frobInner _ X)
    simp only [frobInner_eq_sum]
    fun_prop
  rw [invRadiusCDF_compact_image (by omega : 0 < d+d) hK hv hf]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d+d)] with g hg
  exact polarJointRow_mem_fit_iff F hscale K p.1 g p.2 hg

/-- Interval bound for the reciprocal squared length of the concatenated Gaussian points. -/
theorem joint_invRadius_band {d : ℕ} (hd : 0 < d) {a b : ℝ} (h : a ≤ b) :
      (standardPointLaw (d+d)).real {g | a ≤ (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ b} ≤
        (2*(d:ℝ)*Real.sqrt ((d:ℝ)+1)) * (b-a) := by
    have he : 2*((d+d:ℕ)+2:ℝ) = 4*((d:ℝ)+1) := by push_cast; ring
    have hb := standardPoint_invRadius_band (d := d+d) (by omega) h
    rw [he, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hb
    convert hb using 1
    push_cast
    ring


/-- Average the two-dimensional-block inverse-radius CDF increment over the angular
draw and the original background, giving empty and bad cavities zero contribution. -/
def jointIntervalResponse {d m : ℕ} (i : Fin m) (F : RowNoise d → Mat d) : ℝ := by
  classical
  exact ∫ z, (if goodCavity z i.val then
    ∫ p, let f := frobInner (affineMeasurement (F (jointRow (unitDir p.1) p.2)))
      let K := cavityWitnesses z i.val
      invRadiusCDF (d+d) (sSup (f '' K)) - invRadiusCDF (d+d) (sInf (f '' K))
      ∂((standardPointLaw (d+d)).prod (Measure.pi fun _ : Fin d => standardPointLaw d))
    else 0) ∂noiseLaw d m

/-- Independent redraw and conditioning give the averaged linear support interval
formula without choosing a background witness or either extremizer. -/
theorem goodInsertedProb_eq_jointIntervalResponse {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (i : Fin m) (F : RowNoise d → Mat d) (hF : Continuous F)
    (hscale : ∀ (t : ℝ) (u : Fin (d+d) → ℝ) a,
      affineMeasurement (F (jointRow (t • u) a)) = t^2 • affineMeasurement (F (jointRow u a))) :
    goodInsertedProb F m i.val = jointIntervalResponse i F := by
  classical
  let E := {z : Fin m → RowNoise d | goodCavity z i.val ∧ commonLevel
    (fun j => if j.val = i.val then F (z j) else hybridRows z i.val j)}
  let rows (z : Fin m → RowNoise d) (j : Fin m) :=
    if j.val = i.val then F (z j) else hybridRows z i.val j
  have hrows : Continuous rows := by
    apply continuous_pi
    intro j
    dsimp only [rows, hybridRows]
    split_ifs <;> fun_prop [rankOneRow, oneLegRow, traceAxis, oneLegScale,
      traceCoordinate, tracelessGaussian, canonicalGaussian, radiusSq, Matrix.vecMulVec]
  let _ : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hE : MeasurableSet E := (measurableSet_goodCavity d m i.val).inter
    ((measurableSet_commonLevel d m).preimage hrows.measurable)
  have hp := measurePreserving_replaceRow (d := d) i
  change (noiseLaw d m).real E = _
  rw [measureReal_def, ← hp.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply (hE.preimage hp.measurable), ← integral_toReal
      (measurable_measure_prodMk_left (hE.preimage hp.measurable)).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  unfold jointIntervalResponse
  apply integral_congr_ae
  filter_upwards with z
  by_cases hg : goodCavity z i.val
  · simp only [ite_eq_left hg]
    obtain ⟨hc, hv⟩ := cavity_compact hd hm i.isLt hg
    rw [← compact_fit_eq_joint_interval hd F hF hscale hc hv]
    apply congrArg ENNReal.toReal
    congr 1
    ext w
    let z' := Function.update z i w
    change (goodCavity z' i.val ∧ commonLevel
      (fun j => if j.val = i.val then F (z' j) else hybridRows z' i.val j)) ↔ _
    rw [and_iff_right ((goodCavity_update z i w).2 hg)]
    have hi (j : Fin m) : (if j.val = i.val then F (z' j) else hybridRows z' i.val j) =
        (if j.val = i.val then F w else hybridRows z' i.val j) := by
      by_cases h : j.val = i.val
      · rw [Fin.ext h]
        simp [z']
      · simp [h]
    simp_rw [hi]
    rw [commonLevel_iff_affine_insertion hm i _ ((goodCavity_update z i w).2 hg),
      show cavityWitnesses z' i.val = cavityWitnesses z i.val from cavityWitnesses_update z i w]
    rfl
  · simp only [hg, ite_false]
    have hnull : Prod.mk z ⁻¹' ((fun p : (Fin m → RowNoise d) × RowNoise d =>
        Function.update p.1 i p.2) ⁻¹' E) = ∅ := by
      ext w
      change (goodCavity (Function.update z i w) i.val ∧ _) ↔ False
      simp [goodCavity_update, hg]
    simp [hnull]

/-- Each original signed increment equals the difference of two averaged linear
support interval masses for the very same reciprocal chi-square law in `2d`. -/
theorem signed_flux_eq_jointIntervalResponse {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (i : Fin m) :
    angularFlux d m i.val - ghostFlux d m i.val =
      jointIntervalResponse (d := d) i (fun w => rankOneRow w.1) -
        jointIntervalResponse (d := d) i oneLegRow := by
  have hc := conditional_interval_formula hd hm i.isLt
  rw [angularFlux, ghostFlux, sub_sub_sub_cancel_right, ← hc.1, ← hc.2.2,
    goodInsertedProb_eq_jointIntervalResponse hd hm i _ _ affine_jointRow_scale_true,
    goodInsertedProb_eq_jointIntervalResponse hd hm i _ _ (affine_jointRow_scale_oneLeg hd)]
  · fun_prop [oneLegRow, oneLegScale, traceCoordinate, traceAxis, tracelessGaussian,
      canonicalGaussian, radiusSq]
  · fun_prop [rankOneRow, Matrix.vecMulVec]

end EllipsoidFitting.CriticalCLT
