import roadmap.ellipsoid_clt_signed_interval
import roadmap.ellipsoid_clt_tangent

/-!
# One-leg insertion on a cavity with a spectral floor

A witness bounded below on a subspace permits perturbations in its background-null
directions. Projecting the surrogate angle onto these directions gives an explicit
upper bound on rejection by an independent row. The bound combines the operator
tail, a lower tail for its squared Frobenius norm, and the residual at the witness.
At critical scale the sum of true-only crossing probabilities on the resulting
certified backgrounds tends to zero.
-/

noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped BigOperators
namespace EllipsoidFitting.CriticalCLT

/-- In a fixed good cavity, a spectral floor and orthonormal background-null directions
bound the chance that the one-leg row fails despite a small residual at the witness.
Both tails use the same inserted row. -/
theorem oneLeg_rejection_with_small_residual {d m h : ℕ} {z : Fin m → RowNoise d} {i : Fin m}
    (hd : 0 < d) (hm : 2 ≤ m) (hh : 0 < h) (hg : goodCavity z i.val)
    {X P : Mat d} {r t : ℝ} (hX : X ∈ cavityWitnesses z i.val) (hr : 0 ≤ r) (ht : 0 < t)
    (hfloor : (X - r • P).PosSemidef) (hP : P.IsSymm) (hPP : P * P = P)
    (E : Fin h → Mat d) (hs : ∀ j, (E j).IsSymm) (htr : ∀ j, (E j).trace = 0)
    (ho : ∀ j l, frobInner (E j) (E l) = if j = l then 1 else 0)
    (hsupp : ∀ j, P * E j * P = E j)
    (hnull : ∀ j (l : Fin m), l.val ≠ i.val →
      frobInner (affineMeasurement (hybridRows z i.val l)) (E j) = 0) :
    (rowNoiseLaw d).real {w |
      ¬commonLevel (fun l => if l.val = i.val then oneLegRow w else hybridRows z i.val l) ∧
        |1 - frobInner (affineMeasurement (oneLegRow w)) X| <
          r / (3 * t) * (Real.sqrt 2 * oneLegScale d (radiusSq w.1) (radiusSq w.2.1)) *
            ((h : ℝ) / 2)} ≤
      (9 : ℝ)^d * (2 * Real.exp (-t^2/2)) + Real.exp (-(h : ℝ)/32) := by
  let B (w : RowNoise d) := frobBasisProjection E (tracelessGaussian w.2.2)
  let energy (w : RowNoise d) := ∑ j, frobInner (tracelessGaussian w.2.2) (E j) ^ 2
  let large := {w : RowNoise d | ∃ u, Roadmap.enorm u = 1 ∧
    3 * t < |Roadmap.qf (B w) u|}
  let small := {w : RowNoise d | energy w ≤ (h : ℝ) / 2}
  have hlarge := frobBasisProjection_tracelessGaussian_tail hd E hs htr ho ht.le
  have hsmall : (rowNoiseLaw d).real small ≤ Real.exp (-(h : ℝ)/32) := by
    have hpos : 0 < (h : ℝ) := by exact_mod_cast hh
    have htail := tracelessGaussian_projection_lower_tail hh E hs htr ho ((h : ℝ)/2) (by positivity)
    rwa [show (h : ℝ) - (h:ℝ)/2 = (h:ℝ)/2 by ring,
      show -(((h:ℝ)/2)^2/(8*h)) = -(h:ℝ)/32 by field_simp; ring] at htail
  apply (le_trans (b := (rowNoiseLaw d).real (large ∪ small)) ?_
    ((measureReal_union_le ..).trans (add_le_add hlarge hsmall)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨hrej, hw⟩
  by_contra hn
  have hu : ∀ u, Roadmap.enorm u = 1 → |Roadmap.qf (B w) u| ≤ 3 * t := by
    intro u hu
    exact le_of_not_gt (fun h => hn <| Or.inl ⟨u, hu, h⟩)
  have he : (h:ℝ)/2 ≤ energy w := le_of_lt (lt_of_not_ge (fun h => hn <| Or.inr h))
  have hq : QFBound (B w) (3 * t) := by
    constructor
    · exact frobBasisProjection_isSymm E hs _
    · intro u
      rw [← qf_eq_dot_mulVec]
      convert Roadmap.qf_le_of_sphere _ hu u using 2
      rw [← Roadmap.sqn_eq]
      simp [Graph.RadialGaussianStein.sqRadius, dotProduct, sq]
  have hsup : P * B w * P = B w := by
    simp only [B, frobBasisProjection, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, hsupp]
  have hpair (A : Mat d) : frobInner A (B w) =
      ∑ j, frobInner (tracelessGaussian w.2.2) (E j) * frobInner A (E j) := by
    rw [frobInner_comm, frobBasisProjection_inner]
    simp_rw [frobInner_comm _ A]
  apply hrej (commonLevel_of_scaled_qf_chord hd hm hg (oneLegRow w) hX hr hfloor hP hPP
    hsup hq (by positivity) ?_ ?_)
  · intro l hl
    simp [hpair, hnull _ l hl]
  · let s := Real.sqrt 2 * oneLegScale d (radiusSq w.1) (radiusSq w.2.1)
    have hs0 : 0 ≤ s := by dsimp [s, oneLegScale]; positivity
    have heq : frobInner (affineMeasurement (oneLegRow w)) (B w) = s * energy w := by
      rw [hpair, affine_oneLegRow_matrix hd]
      simp only [frobInner_add_left, frobInner_smul_left, frobInner_one_left, htr, mul_zero,
        zero_add, energy, s, Finset.mul_sum, sq]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq, ← mul_assoc]
    exact hw.trans_le (mul_le_mul_of_nonneg_left he (mul_nonneg (div_nonneg hr (by positivity)) hs0))

/-- Typical radii and a bounded Gaussian probe control the scale and the residual at a fixed witness. -/
private theorem oneLeg_residual_of_regular_probes {d : ℕ} (hd : 0 < d) (w : RowNoise d) (X : Mat d)
    {a b : ℝ} (had : a ≤ (d : ℝ) / 2)
    (hR : |radiusSq w.1 - d| ≤ a) (hS : |radiusSq w.2.1 - d| ≤ (d : ℝ) / 2)
    (hprobe : |frobInner (tracelessGaussian w.2.2) X| ≤ b) :
    1/2 ≤ Real.sqrt 2 * oneLegScale d (radiusSq w.1) (radiusSq w.2.1) ∧
      |1 - frobInner (affineMeasurement (oneLegRow w)) X| ≤
        |1 - X.trace| + a / (d : ℝ) * |X.trace| + 3*b := by
  let R := radiusSq w.1
  let S := radiusSq w.2.1
  let c := Real.sqrt 2 * oneLegScale d R S
  let p := frobInner (tracelessGaussian w.2.2) X
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hR' := abs_le.mp hR
  have hS' := abs_le.mp hS
  have hRl : (d : ℝ)/2 ≤ R := by dsimp [R]; linarith
  have hRu : R ≤ 3*(d : ℝ)/2 := by dsimp [R]; linarith
  have hSl : (d : ℝ)/2 ≤ S := by dsimp [S]; linarith
  have hSu : S ≤ 3*(d : ℝ)/2 := by dsimp [S]; linarith
  have hlo : (d : ℝ)/2 ≤ Real.sqrt (R*S) := by
    calc
      _ = Real.sqrt (((d : ℝ)/2)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul hRl hSl (by positivity) (by linarith))
  have hhi : Real.sqrt (R*S) ≤ 3*(d : ℝ)/2 := by
    calc
      _ ≤ Real.sqrt ((3*(d : ℝ)/2)^2) := Real.sqrt_le_sqrt (by
        rw [sq]; exact mul_le_mul hRu hSu (by linarith) (by positivity))
      _ = _ := Real.sqrt_sq (by positivity)
  have hscaleL : 1/2 ≤ oneLegScale d R S :=
    (le_div_iff₀ hd').2 (by linarith)
  have hscaleU : oneLegScale d R S ≤ 3/2 :=
    (div_le_iff₀ hd').2 (by linarith)
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hrootL : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hrootU : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hcL : 1/2 ≤ c := by
    calc
      _ = 1 * (1/2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul hrootL hscaleL (by norm_num) (Real.sqrt_nonneg _)
  have hcU : c ≤ 3 := by
    calc
      _ ≤ (2 : ℝ) * (3/2 : ℝ) := mul_le_mul hrootU hscaleU (by linarith) (by norm_num)
      _ = _ := by norm_num
  refine ⟨hcL, ?_⟩
  rw [affine_oneLegRow_matrix hd, frobInner_add_left, frobInner_smul_left, frobInner_one_left,
    frobInner_smul_left]
  change |1 - (R / d * X.trace + c * p)| ≤ _
  have hratio : |1 - R / d| ≤ a / d := by
    rw [show (1 : ℝ) - R/d = ((d : ℝ)-R)/d by field_simp, abs_div, abs_of_pos hd', abs_sub_comm]
    exact div_le_div_of_nonneg_right hR hd'.le
  calc
    _ = |((1-X.trace) + (1-R/d)*X.trace) - c*p| := by congr 1; ring
    _ ≤ |(1-X.trace) + (1-R/d)*X.trace| + |c*p| := abs_sub _ _
    _ ≤ (|1-X.trace| + |(1-R/d)*X.trace|) + |c*p| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ c by linarith)]
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hratio (abs_nonneg _)) _)
        (mul_le_mul hcU hprobe (abs_nonneg _) (by norm_num))

/-- Finite rejection bound for an independent one-leg insertion on a fixed cavity. The
first two terms control projected Gaussian width. The last three control the residual
of the same row at the center of the chord. -/
theorem oneLeg_rejection_of_spectral_floor {d m h : ℕ} {z : Fin m → RowNoise d} {i : Fin m}
    (hd : 0 < d) (hm : 2 ≤ m) (hh : 0 < h) (hg : goodCavity z i.val)
    {X P : Mat d} {r t a k v : ℝ} (hX : X ∈ cavityWitnesses z i.val)
    (hr : 0 ≤ r) (ht : 0 < t) (ha : 0 < a) (had : a ≤ (d:ℝ)/2) (hk : 0 ≤ k)
    (hv : 0 < v) (hF : frobInner X X ≤ v ^ 2)
    (hfloor : (X - r • P).PosSemidef) (hP : P.IsSymm) (hPP : P * P = P)
    (E : Fin h → Mat d) (hs : ∀ j, (E j).IsSymm) (htr : ∀ j, (E j).trace = 0)
    (ho : ∀ j l, frobInner (E j) (E l) = if j = l then 1 else 0)
    (hsupp : ∀ j, P * E j * P = E j)
    (hnull : ∀ j (l : Fin m), l.val ≠ i.val →
      frobInner (affineMeasurement (hybridRows z i.val l)) (E j) = 0)
    (hwidth : |1 - X.trace| + a / d * |X.trace| + 3 * (k*v) < r / (3*t) * (1/2) * ((h:ℝ)/2)) :
    (rowNoiseLaw d).real {w | ¬commonLevel
      (fun l => if l.val = i.val then oneLegRow w else hybridRows z i.val l)} ≤
      (9 : ℝ)^d * (2 * Real.exp (-t^2/2)) + Real.exp (-(h : ℝ)/32) +
      (2 * Real.exp (-(a^2/(16*d))) + 2 * Real.exp (-(d : ℝ)/64)) +
      2 * Real.exp (-k^2/2) := by
  let reject := {w : RowNoise d | ¬commonLevel
    (fun l => if l.val = i.val then oneLegRow w else hybridRows z i.val l)}
  let small := {w : RowNoise d | w ∈ reject ∧
    |1 - frobInner (affineMeasurement (oneLegRow w)) X| <
      r / (3 * t) * (Real.sqrt 2 * oneLegScale d (radiusSq w.1) (radiusSq w.2.1)) * ((h:ℝ)/2)}
  let radii := {w : RowNoise d | a ≤ |radiusSq w.1 - d| ∨ (d:ℝ)/2 ≤ |radiusSq w.2.1 - d|}
  let probe := {w : RowNoise d | k * v ≤ |frobInner (tracelessGaussian w.2.2) X|}
  have hsub : reject ⊆ small ∪ radii ∪ probe := by
    intro w hw
    by_cases hrad : w ∈ radii
    · exact Or.inl (Or.inr hrad)
    by_cases hp : w ∈ probe
    · exact Or.inr hp
    apply Or.inl (Or.inl ?_)
    refine ⟨hw, ?_⟩
    obtain ⟨hmult, hres⟩ := oneLeg_residual_of_regular_probes hd w X had
      (le_of_not_ge (fun q => hrad (Or.inl q))) (le_of_not_ge (fun q => hrad (Or.inr q)))
      (le_of_not_ge hp)
    exact (hres.trans_lt hwidth).trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmult (div_nonneg hr (by positivity))) (by positivity))
  have hsmall := oneLeg_rejection_with_small_residual hd hm hh hg hX hr ht hfloor hP hPP
    E hs htr ho hsupp hnull
  have hrad := row_radii_deviation_le hd ha had
  have hp := tracelessGaussian_pair_abs_tail hd X (isHermitian_iff_isSymm.mp hX.1.isHermitian)
    hv hF hk
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add hsmall hrad)) hp))

/-! ## Returning to the original hybrid sample -/

/-- Independently redrawing a whole row preserves the joint sample law. -/
theorem measurePreserving_replaceRow {d m : ℕ} (i : Fin m) :
    MeasurePreserving (fun p : (Fin m → RowNoise d) × RowNoise d => Function.update p.1 i p.2)
      ((noiseLaw d m).prod (rowNoiseLaw d)) (noiseLaw d m) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => RowNoise d) i
    have he : MeasurePreserving e (noiseLaw d (n+1)) ((rowNoiseLaw d).prod (noiseLaw d n)) :=
      measurePreserving_piFinSuccAbove (fun _ => rowNoiseLaw d) i
    have h := (he.symm e).comp (Measure.measurePreserving_swap.comp (measurePreserving_snd.comp
      ((measurePreserving_prodAssoc (rowNoiseLaw d) (noiseLaw d n) (rowNoiseLaw d)).comp
        (he.prod (MeasurePreserving.id (rowNoiseLaw d))))))
    convert h using 1
    funext z
    exact (Fin.insertNth_removeNth i _ _).symm

/-- A uniform conditional bound on a sample event transfers through an independent
redraw of one row. The restricting set can be specified by existence of witnesses. -/
theorem row_event_le_of_frozen_bound {d m : ℕ} (i : Fin m)
    {S reject : Set (Fin m → RowNoise d)} (hR : MeasurableSet reject)
    {p : ℝ} (hp : 0 ≤ p)
    (hbound : ∀ z ∈ S, (rowNoiseLaw d).real {w | Function.update z i w ∈ reject} ≤ p) :
    (noiseLaw d m).real (S ∩ reject) ≤ p := by
  classical
  let T (q : (Fin m → RowNoise d) × RowNoise d) := Function.update q.1 i q.2
  have hT := measurePreserving_replaceRow (d := d) i
  have hTR : MeasurableSet (T ⁻¹' reject) := hR.preimage hT.measurable
  let q (z : Fin m → RowNoise d) := (rowNoiseLaw d).real (Prod.mk z ⁻¹' (T ⁻¹' reject))
  have hq : Measurable q := (measurable_measure_prodMk_left hTR).ennreal_toReal
  have hqu (z : Fin m → RowNoise d) (w : RowNoise d) : q (Function.update z i w) = q z := by
    apply congrArg ((rowNoiseLaw d).real)
    ext v
    change (Function.update (Function.update z i w) i v ∈ reject) ↔ _
    rw [Function.update_idem]
    rfl
  let E := {z | q z ≤ p} ∩ reject
  have hE : MeasurableSet E := (measurableSet_le hq measurable_const).inter hR
  have hET : MeasurableSet (T ⁻¹' E) := hE.preimage hT.measurable
  apply (measureReal_mono (μ := noiseLaw d m) (s₁ := S ∩ reject) (s₂ := E) (fun z hz => ⟨hbound z hz.1, hz.2⟩)).trans
  rw [measureReal_def, ← hT.measure_preimage hE.nullMeasurableSet, Measure.prod_apply hET,
    ← integral_toReal (measurable_measure_prodMk_left hET).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  calc
    _ ≤ ∫ _ : Fin m → RowNoise d, p ∂noiseLaw d m := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (integrable_const p)
      filter_upwards with z
      by_cases hz : q z ≤ p
      · apply le_trans (measureReal_mono (μ := rowNoiseLaw d) (s₂ := Prod.mk z ⁻¹' (T ⁻¹' reject)) ?_) hz
        exact fun w hw => hw.2
      · have he : Prod.mk z ⁻¹' (T ⁻¹' E) = ∅ := by
          ext w
          change (q (Function.update z i w) ≤ p ∧ _) ↔ False
          rw [hqu]
          exact iff_false_intro fun h => hz h.1
        simpa [he] using hp
    _ = p := by simp

/-- On any set of backgrounds whose independent insertions reject with probability at most
`p`, the original sample rejects with probability at most `p`. The background set can
be specified by the existence of a witness, without a measurable choice of witnesses. -/
theorem hybrid_rejection_le_of_frozen_bound {d m : ℕ} (i : Fin m)
    {S : Set (Fin m → RowNoise d)} {p : ℝ} (hp : 0 ≤ p)
    (hbound : ∀ z ∈ S, (rowNoiseLaw d).real {w | ¬commonLevel
      (fun l => if l.val = i.val then oneLegRow w else hybridRows z i.val l)} ≤ p) :
    (noiseLaw d m).real {z | z ∈ S ∧ ¬commonLevel (hybridRows z i.val)} ≤ p := by
  apply row_event_le_of_frozen_bound i (measurableSet_hybridCommonLevel d m i.val).compl hp
  intro z hz
  convert hbound z hz using 3
  ext w
  apply not_congr
  apply Iff.of_eq
  apply congrArg commonLevel
  funext l
  by_cases hl : l = i
  · subst l
    simp [hybridRows]
  · simp [hybridRows, Function.update_of_ne hl, show l.val ≠ i.val from fun e => hl (Fin.ext e)]

/-- The same conditional bound transfers for a genuine insertion at the distinguished row. -/
theorem trueHybrid_rejection_le_of_frozen_bound {d m : ℕ} (i : Fin m)
    {S : Set (Fin m → RowNoise d)} {p : ℝ} (hp : 0 ≤ p)
    (hbound : ∀ z ∈ S, (rowNoiseLaw d).real {w | ¬commonLevel
      (fun l => if l.val = i.val then rankOneRow w.1 else hybridRows z i.val l)} ≤ p) :
    (noiseLaw d m).real {z | z ∈ S ∧ ¬commonLevel (hybridRows z (i.val + 1))} ≤ p := by
  apply row_event_le_of_frozen_bound i (measurableSet_hybridCommonLevel d m (i.val + 1)).compl hp
  intro z hz
  convert hbound z hz using 3
  ext w
  apply not_congr
  apply Iff.of_eq
  apply congrArg commonLevel
  funext l
  by_cases hl : l = i
  · subst l
    simp [hybridRows]
  · have hne : l.val ≠ i.val := fun e => hl (Fin.ext e)
    have hlt : l.val < i.val + 1 ↔ l.val < i.val := by omega
    simp [hybridRows, Function.update_of_ne hl, hne, hlt]

/-! ## True-only crossings at critical scale -/

/-- At the indicated logarithmic probe thresholds all five terms in the one-leg
rejection bound sum to at most nine times the inverse fourth power. -/
private theorem oneLeg_rejection_log_bounds {d h : ℕ} (hd : 1 ≤ d) (hh : d ≤ h)
    (hlog : 256 * Real.log d ≤ d) :
    8 * Real.sqrt ((d : ℝ) * Real.log d) ≤ (d : ℝ)/2 ∧
    (9 : ℝ)^d * (2 * Real.exp (-(4 * Real.sqrt d)^2/2)) + Real.exp (-(h : ℝ)/32) +
      (2 * Real.exp (-((8 * Real.sqrt ((d : ℝ) * Real.log d))^2/(16*d))) +
        2 * Real.exp (-(d : ℝ)/64)) + 2 * Real.exp (-(4 * Real.sqrt (Real.log d))^2/2) ≤
      9 / (d : ℝ)^4 := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdh : (d:ℝ) ≤ h := by exact_mod_cast hh
  have hd0 : 0 < (d:ℝ) := by linarith
  have hl := Real.log_nonneg hd1
  have hs := Real.sq_sqrt (mul_nonneg hd0.le hl)
  have hs' := Real.sq_sqrt hl
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hs, mul_nonneg hd0.le (sub_nonneg.mpr hlog)]
  · have h9 : (9 : ℝ) ≤ Real.exp 4 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3) h3]
    have hnet : (9 : ℝ)^d * (2 * Real.exp (-(4 * Real.sqrt d)^2/2)) ≤
        2 * Real.exp (-4 * (d:ℝ)) := by
      calc
        _ ≤ (Real.exp 4)^d * (2 * Real.exp (-(4 * Real.sqrt d)^2/2)) := by gcongr
        _ = _ := by
          rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
          congr 2
          nlinarith [Real.sq_sqrt hd0.le]
    have hpow : Real.exp (-(4 * Real.log (d:ℝ))) = 1 / (d : ℝ)^4 := by
      have he : Real.log ((d:ℝ)^4) = 4 * Real.log d := by
        norm_num only [Real.log_pow, Nat.cast_ofNat]
      rw [← he, Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hmono (x : ℝ) (hx : x ≤ -(4 * Real.log d)) : Real.exp x ≤ 1 / (d : ℝ)^4 :=
      (Real.exp_le_exp.mpr hx).trans_eq hpow
    have hr : -((8 * Real.sqrt ((d : ℝ) * Real.log d))^2/(16*d)) = -(4 * Real.log d) := by
      field_simp
      nlinarith only [hs]
    have hrad := (hmono _ hr.le)
    have hchi := hmono (-(h : ℝ)/32) (by linarith)
    have hang := hmono (-(d : ℝ)/64) (by linarith)
    have hprobe := hmono (-(4 * Real.sqrt (Real.log d))^2/2) (by nlinarith only [hs', hl])
    have hfront := hmono (-4 * (d:ℝ)) (by linarith)
    have hfront' := hnet.trans (mul_le_mul_of_nonneg_left hfront (by norm_num))
    let u := 1 / (d : ℝ)^4
    calc
      _ ≤ 2*u + u + (2*u + 2*u) + 2*u := by
        exact add_le_add (add_le_add (add_le_add hfront' hchi) (add_le_add
          (mul_le_mul_of_nonneg_left hrad (by norm_num))
          (mul_le_mul_of_nonneg_left hang (by norm_num))))
          (mul_le_mul_of_nonneg_left hprobe (by norm_num))
      _ = _ := by dsimp [u]; ring

/-- The logarithmic radius cutoff used in the row rejection bound is eventually
in the Gaussian moderate-deviation range. -/
private theorem eventually_oneLeg_log_cutoff : ∀ᶠ d : ℕ in atTop, 256 * Real.log d ≤ d := by
  have ht : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hn := (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const
    (show (0:ℝ) < 1/256 by norm_num)
  filter_upwards [hn, eventually_ge_atTop (1:ℕ)] with d h hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h' := (div_lt_iff₀ hd').mp h
  linarith

/-- A uniform inverse fourth power bound remains negligible after summing over
the quadratically many replacement locations of a critical schedule. -/
theorem CriticalScale.inverseFourth_rejection_tendsto {m : ℕ → ℕ} {α c : ℝ}
    (hm : CriticalScale m α) (hc : 0 ≤ c) :
    Tendsto (fun d : ℕ => (m d : ℝ) * (c / (d:ℝ)^4)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℕ => c / (d : ℝ)^2) atTop (𝓝 0) := by
    exact (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ hlim
  filter_upwards [hm.eventually_quadratic_bounds, eventually_ge_atTop (1:ℕ)] with d hh hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  calc
    _ ≤ (d:ℝ)^2 * (c / (d:ℝ)^4) := mul_le_mul_of_nonneg_right hh.2 (by positivity)
    _ = _ := by field_simp

/-- A certificate for a one-leg insertion. Its orthonormal directions are supported
on a spectral subspace of the witness and annihilated by all background measurements.
The last inequality compares the residual bound with the available half-width. -/
def HasOneLegInsertionMargin {d m : ℕ} (z : Fin m → RowNoise d) (i : Fin m) : Prop :=
  let t := 4 * Real.sqrt d
  let a := 8 * Real.sqrt ((d : ℝ) * Real.log d)
  let k := 4 * Real.sqrt (Real.log d)
  goodCavity z i.val ∧ ∃ (h : ℕ) (r v : ℝ) (X P : Mat d) (E : Fin h → Mat d),
    d ≤ h ∧ 0 ≤ r ∧ 0 < v ∧ X ∈ cavityWitnesses z i.val ∧ frobInner X X ≤ v^2 ∧ (X - r • P).PosSemidef ∧
    P.IsSymm ∧ P * P = P ∧ (∀ j, (E j).IsSymm) ∧ (∀ j, (E j).trace = 0) ∧
    (∀ j l, frobInner (E j) (E l) = if j = l then 1 else 0) ∧
    (∀ j, P * E j * P = E j) ∧ (∀ j (l : Fin m), l.val ≠ i.val →
      frobInner (affineMeasurement (hybridRows z i.val l)) (E j) = 0) ∧
    |1 - X.trace| + a / d * |X.trace| + 3 * (k*v) < r / (3*t) * (1/2) * ((h:ℝ)/2)

/-- Probability that only the true insertion succeeds on backgrounds admitting
the indicated spectral certificate. Both endpoints use the original coupled rows. -/
def trueOnlyOnInsertionMargin (d m : ℕ) (i : Fin m) : ℝ :=
  (noiseLaw d m).real {z | HasOneLegInsertionMargin z i ∧
    commonLevel (hybridRows z (i.val + 1)) ∧ ¬commonLevel (hybridRows z i.val)}

/-- At a certified location, a true-only crossing has probability at most `9 / d^4`. -/
theorem trueOnlyOnInsertionMargin_le {d m : ℕ} (hd : 1 < d) (hm : 2 ≤ m) (i : Fin m)
    (hlog : 256 * Real.log d ≤ d) :
    trueOnlyOnInsertionMargin d m i ≤ 9 / (d:ℝ)^4 := by
  have hd' : 0 < d := by omega
  have hloga : 0 < Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast hd)
  let S := {z : Fin m → RowNoise d | HasOneLegInsertionMargin z i}
  have hfixed (z : Fin m → RowNoise d) (hz : z ∈ S) :
      (rowNoiseLaw d).real {w | ¬commonLevel
        (fun l => if l.val = i.val then oneLegRow w else hybridRows z i.val l)} ≤ 9 / (d:ℝ)^4 := by
    obtain ⟨hg, h, r, v, X, P, E, hh, hr, hv, hX, hF, hfloor, hP, hPP, hs, htr, ho,
      hsupp, hnull, hwidth⟩ := hz
    have hh' : 0 < h := by omega
    obtain ⟨ha, htail⟩ := oneLeg_rejection_log_bounds (by omega : 1 ≤ d) hh hlog
    exact (oneLeg_rejection_of_spectral_floor hd' hm hh' hg hX hr (by positivity)
      (by positivity) ha (by positivity) hv hF hfloor hP hPP E hs htr ho hsupp hnull hwidth).trans htail
  have hbound := hybrid_rejection_le_of_frozen_bound (S := S) (i := i) (by positivity) hfixed
  apply le_trans (b := (noiseLaw d m).real {z | z ∈ S ∧ ¬commonLevel (hybridRows z i.val)})
    (measureReal_mono ?_ (measure_ne_top _ _)) hbound
  exact fun _ hz => ⟨hz.1, hz.2.2⟩

/-- The true-only crossings on backgrounds with a sufficient one-leg spectral
margin have vanishing total mass over all replacement locations at critical scale. -/
theorem trueOnlyOnInsertionMargin_sum_tendsto_zero {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Filter.Tendsto (fun d => ∑ i : Fin (m d), trueOnlyOnInsertionMargin d (m d) i)
      Filter.atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg (fun _ _ => measureReal_nonneg)) _
    (hm.inverseFourth_rejection_tendsto (c := 9) (by norm_num))
  filter_upwards [hm.eventually_interior, eventually_oneLeg_log_cutoff,
    Filter.eventually_ge_atTop (2:ℕ)] with d hm' hlog hd
  exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    trueOnlyOnInsertionMargin_le (by omega : 1 < d) hm'.2.1 i hlog)).trans_eq
      (by simp)

/-- True-only crossings on backgrounds outside the one-leg margin minus all
one-leg-only crossings, under the original coupling of the two insertions. -/
def remainingInsertionDifference (d m : ℕ) (i : Fin m) : ℝ :=
  let T := {z : Fin m → RowNoise d | commonLevel (hybridRows z (i.val + 1))}
  let J := {z : Fin m → RowNoise d | commonLevel (hybridRows z i.val)}
  let M := {z : Fin m → RowNoise d | HasOneLegInsertionMargin z i}
  (noiseLaw d m).real ((T \ J) \ M) - (noiseLaw d m).real (J \ T)

/-- Each hybrid increment exceeds the remaining difference by at most the
true-only mass on the margin. This holds even for outer measure of the margin. -/
theorem remainingInsertionDifference_error (d m : ℕ) (i : Fin m) :
    0 ≤ (hybridProb d m (i.val + 1) - hybridProb d m i.val) -
      remainingInsertionDifference d m i ∧
    (hybridProb d m (i.val + 1) - hybridProb d m i.val) -
      remainingInsertionDifference d m i ≤ trueOnlyOnInsertionMargin d m i := by
  let μ := noiseLaw d m
  let T := {z : Fin m → RowNoise d | commonLevel (hybridRows z (i.val + 1))}
  let J := {z : Fin m → RowNoise d | commonLevel (hybridRows z i.val)}
  let M := {z : Fin m → RowNoise d | HasOneLegInsertionMargin z i}
  have hT := measureReal_inter_add_sdiff (μ := μ) (s := T) (t := J) (measurableSet_hybridCommonLevel d m i.val)
  have hJ := measureReal_inter_add_sdiff (μ := μ) (s := J) (t := T) (measurableSet_hybridCommonLevel d m (i.val+1))
  rw [Set.inter_comm J T] at hJ
  have hdis : μ.real T - μ.real J = μ.real (T \ J) - μ.real (J \ T) := by linarith
  have hlo : μ.real ((T \ J) \ M) ≤ μ.real (T \ J) := measureReal_mono Set.sdiff_subset
  have hhi := measureReal_union_le (μ := μ) ((T \ J) \ M) ((T \ J) ∩ M)
  rw [Set.sdiff_union_inter, Set.inter_comm (T \ J) M] at hhi
  change 0 ≤ (μ.real T - μ.real J) - (μ.real ((T \ J) \ M) - μ.real (J \ T)) ∧
    (μ.real T - μ.real J) - (μ.real ((T \ J) \ M) - μ.real (J \ T)) ≤ μ.real (M ∩ (T \ J))
  rw [hdis]
  constructor <;> linarith only [hlo, hhi]

/-- Along a critical schedule the sum of remaining crossing differences tracks
the actual minus one-leg fitting probability with a vanishing error. -/
theorem remainingInsertionDifference_remainder_tendsto_zero {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d => (actualProb d (m d) - oneLegProb d (m d)) -
      ∑ i : Fin (m d), remainingInsertionDifference d (m d) i)
      atTop (𝓝 0) := by
  have hzero := trueOnlyOnInsertionMargin_sum_tendsto_zero hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  all_goals
    filter_upwards [hm.eventually_admissible] with d hd
    have htel : ∑ i : Fin (m d), (hybridProb d (m d) (i.val+1) - hybridProb d (m d) i.val) =
        actualProb d (m d) - oneLegProb d (m d) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => hybridProb d (m d) (k+1) - hybridProb d (m d) k),
        hybrid_telescope, hybridProb_all hd.1 hd.2, hybridProb_zero]
    rw [← htel, ← Finset.sum_sub_distrib]
  · exact Finset.sum_nonneg fun i _ => (remainingInsertionDifference_error _ _ i).1
  · exact Finset.sum_le_sum fun i _ => (remainingInsertionDifference_error _ _ i).2

/-- The signed angular balance is equivalent to cancellation of true-only
crossings outside the one-leg margin against all one-leg-only crossings. -/
theorem signed_balance_iff_remaining_insertions {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d),
      (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0) ↔
      Tendsto (fun d => ∑ i : Fin (m d),
        remainingInsertionDifference d (m d) i) atTop (𝓝 0) := by
  rw [signed_balance_iff_endpoint_comparison hm]
  have he := remainingInsertionDifference_remainder_tendsto_zero hm
  constructor
  · intro hgap
    simpa using hgap.sub he
  · intro hrem
    simpa using he.add hrem

end EllipsoidFitting.CriticalCLT
