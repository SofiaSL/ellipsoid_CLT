import roadmap.ellipsoid_clt_true_projection
import roadmap.ellipsoid_clt_insertion_bound
import graph.gaussian.centered_quadratic_moment

/-!
# Rank-one insertion on a cavity with a spectral floor

For an independent Gaussian row, the deviation at a cavity witness is controlled
by moments of its centered quadratic form. Projecting the outer product onto
supported background-null directions gives a feasible chord whenever the witness
residual is smaller than the chord's measurement half-width. Summing the two rejection
bounds at critical scale restricts the signed comparison to the remaining crossings.
-/

noncomputable section

open MeasureTheory Matrix Filter Topology
open EllipsoidFitting.Graph.GaussianQuadratic
open scoped BigOperators

namespace EllipsoidFitting.CriticalCLT

private theorem affine_rankOneRow_evaluation {d : ℕ} (g : Fin d → ℝ) (X : Mat d) :
    frobInner (affineMeasurement (rankOneRow g)) X = g ⬝ᵥ (X *ᵥ g) := by
  rw [affineMeasurement, frobInner_add_left, frobInner_one_left, frobInner_smul_left,
    rankOne_evaluation, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  abel

/-- An even moment of order `2*q` controls the deviation of the inserted
true affine measurement at a fixed symmetric witness. -/
theorem trueRow_residual_moment_tail {d q : ℕ} (hq : 0 < q) (X : Mat d)
    (hX : X.IsSymm) {v : ℝ} (hv : 0 < v) (hF : frobInner X X ≤ v^2) :
    (rowNoiseLaw d).real {w | 4 * Real.exp 1 * (q : ℝ) * v ≤
      |frobInner (affineMeasurement (rankOneRow w.1)) X - X.trace|} ≤
      Real.exp (-(2 * (q : ℝ))) := by
  let M : ℝ := 4 * (q:ℝ) * v
  have hM : 0 < M := by dsimp [M]; positivity
  let R := Real.exp 1 * M
  have hR : 0 < R := mul_pos (Real.exp_pos _) hM
  have hp : MeasurePreserving Prod.fst (rowNoiseLaw d) (standardPointLaw d) :=
    measurePreserving_fst
  have hm : MeasurableSet {g : Fin d → ℝ | R ≤ |centeredQuadratic X g|} := by
    apply measurableSet_le measurable_const
    simp only [centeredQuadratic, dotProduct, Matrix.mulVec]
    fun_prop
  simp_rw [affine_rankOneRow_evaluation]
  rw [show 4 * Real.exp 1 * (q : ℝ) * v = R by dsimp [R,M]; ring]
  change (rowNoiseLaw d).real (Prod.fst ⁻¹' {g : Fin d → ℝ | R ≤ |centeredQuadratic X g|}) ≤ _
  rw [hp.measureReal_preimage hm.nullMeasurableSet]
  change (standardGaussian d).real {g | R ≤ |centeredQuadratic X g|} ≤ _
  have hi : Integrable (fun g => |centeredQuadratic X g|^(2*q)) (standardGaussian d) := by
    simpa only [Real.norm_eq_abs, abs_pow] using (integrable_centeredQuadratic_pow X (2*q)).norm
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun _ => pow_nonneg (abs_nonneg _) _)) hi (R^(2*q))
  have hmoment := integral_abs_centeredQuadratic_pow_even_le X hX q
  have hupper : (4 * (q:ℝ))^(2*q) * frobInner X X ^ q ≤ M^(2*q) := by
    rw [show M = (4 * (q:ℝ)) * v from rfl, mul_pow (4 * (q:ℝ)) v, pow_mul v 2 q]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobInner_self_nonneg _) hF q) (by positivity)
  have hRpow : Real.exp (-(2 * (q:ℝ))) * R^(2*q) = M^(2*q) := by
    rw [Real.exp_neg, show R = Real.exp 1 * M from rfl, mul_pow, ← Real.exp_nat_mul]
    push_cast
    rw [mul_one, inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
  have hsub : {g : Fin d → ℝ | R ≤ |centeredQuadratic X g|} ⊆
      {g | R^(2*q) ≤ |centeredQuadratic X g|^(2*q)} :=
    fun _ hg => pow_le_pow_left₀ hR.le hg _
  refine (measureReal_mono (μ := standardGaussian d) hsub (measure_ne_top _ _)).trans ?_
  apply le_of_mul_le_mul_right (a := R^(2*q)) ?_ (pow_pos hR _)
  rw [hRpow, mul_comm]
  exact (hMarkov.trans hmoment).trans hupper

/-- With logarithmic moment order, the true insertion has at most inverse fourth
power probability of deviating from its trace by this amount. -/
theorem trueRow_residual_log_tail {d : ℕ} (hd : 1 < d) (X : Mat d) (hX : X.IsSymm)
    {v : ℝ} (hv : 0 < v) (hF : frobInner X X ≤ v^2) :
    (rowNoiseLaw d).real {w | 4 * Real.exp 1 * (⌈2 * Real.log d⌉₊ : ℝ) * v ≤
      |frobInner (affineMeasurement (rankOneRow w.1)) X - X.trace|} ≤ 1 / (d:ℝ)^4 := by
  have hd' : 1 < (d:ℝ) := by exact_mod_cast hd
  have hl := Real.log_pos hd'
  have hq : 0 < ⌈2 * Real.log d⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hc := Nat.le_ceil (2 * Real.log d)
  apply (trueRow_residual_moment_tail hq X hX hv hF).trans
  calc
    _ ≤ Real.exp (-(4 * Real.log d)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      have he : Real.log ((d:ℝ)^4) = 4 * Real.log d := by simp only [Real.log_pow, Nat.cast_ofNat]
      rw [← he, Real.exp_neg, Real.exp_log (by positivity), one_div]

/-- Projecting the inserted outer product onto supported background-null directions
gives a chord with measurement half-width equal to its Frobenius norm times the floor. -/
theorem true_commonLevel_of_projection_energy {d m h : ℕ} {z : Fin m → RowNoise d} {i : Fin m}
    (hd : 0 < d) (hm : 2 ≤ m) (hg : goodCavity z i.val)
    {X P : Mat d} {r : ℝ} (hX : X ∈ cavityWitnesses z i.val) (hr : 0 ≤ r)
    (hfloor : (X - r • P).PosSemidef) (hP : P.IsSymm) (hPP : P * P = P)
    (E : Fin h → Mat d) (hs : ∀ j, (E j).IsSymm)
    (ho : ∀ j l, frobInner (E j) (E l) = if j = l then 1 else 0)
    (hsupp : ∀ j, P * E j * P = E j)
    (hnull : ∀ j (l : Fin m), l.val ≠ i.val →
      frobInner (affineMeasurement (hybridRows z i.val l)) (E j) = 0)
    (w : RowNoise d) (he : 0 < rankOneProjectionEnergy E w.1)
    (hwidth : |1 - frobInner (affineMeasurement (rankOneRow w.1)) X| <
      r * Real.sqrt (rankOneProjectionEnergy E w.1)) :
    commonLevel (fun l => if l.val = i.val then rankOneRow w.1 else hybridRows z i.val l) := by
  let A := affineMeasurement (rankOneRow w.1)
  let B := frobBasisProjection E A
  let b := Real.sqrt (rankOneProjectionEnergy E w.1)
  have hb : 0 < b := Real.sqrt_pos.mpr he
  have hb2 : b^2 = rankOneProjectionEnergy E w.1 := Real.sq_sqrt he.le
  have hcoord (j : Fin h) : frobInner A (E j) = w.1 ⬝ᵥ (E j *ᵥ w.1) :=
    affine_rankOneRow_evaluation _ _
  have hnorm : frobInner B B = rankOneProjectionEnergy E w.1 := by
    simp only [B, frobBasisProjection_normSq E ho, hcoord, rankOneProjectionEnergy]
  have hpair (D : Mat d) : frobInner D B = ∑ j, frobInner A (E j) * frobInner D (E j) := by
    rw [frobInner_comm, frobBasisProjection_inner]
    simp_rw [frobInner_comm (E _) D]
  have hsup : P * B * P = B := by
    simp only [B, frobBasisProjection, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, hsupp]
  have hq := Graph.CompressedLiftGram.QFBound_of_frobInner_self_le
    (frobBasisProjection_isSymm E hs A) hb.le (hnorm.trans hb2.symm).le
  apply commonLevel_of_scaled_qf_chord hd hm hg (rankOneRow w.1) hX hr hfloor hP hPP hsup hq hb
  · intro l hl
    simp [hpair, hnull _ l hl]
  · change _ < (r/b) * frobInner A B
    have hAB : frobInner A B = b^2 := by
      rw [hpair, hb2, rankOneProjectionEnergy]
      simp only [hcoord, sq]
    rwa [hAB, sq, ← mul_assoc, div_mul_cancel₀ r hb.ne']

/-- An independent true row rejects this cavity only if its projected energy is
small or its measurement at the witness deviates from the trace. At the logarithmic
threshold both events have probability at most the inverse fourth power of the dimension. -/
theorem trueRow_rejection_le_of_margin {d m h : ℕ} {z : Fin m → RowNoise d} {i : Fin m}
    (hd : 64 ≤ d) (hm : 2 ≤ m) (hh : 0 < h) (hg : goodCavity z i.val)
    {X P : Mat d} {r v : ℝ} (hX : X ∈ cavityWitnesses z i.val)
    (hr : 0 ≤ r) (hv : 0 < v) (hF : frobInner X X ≤ v^2)
    (hfloor : (X - r • P).PosSemidef) (hP : P.IsSymm) (hPP : P * P = P)
    (E : Fin h → Mat d) (hs : ∀ j, (E j).IsSymm) (htr : ∀ j, (E j).trace = 0)
    (ho : ∀ j l, frobInner (E j) (E l) = if j = l then 1 else 0)
    (hsupp : ∀ j, P * E j * P = E j)
    (hnull : ∀ j (l : Fin m), l.val ≠ i.val →
      frobInner (affineMeasurement (hybridRows z i.val l)) (E j) = 0)
    (hexp : 4 * Real.log d ≤ 2 * ((h:ℝ)/(36*(d:ℝ)^2))^2 /
      (Real.pi^2*(8/Real.sqrt d)^2))
    (hwidth : |1 - X.trace| + 4 * Real.exp 1 * (⌈2 * Real.log d⌉₊ : ℝ) * v <
      r * Real.sqrt ((h:ℝ)/36)) :
    (rowNoiseLaw d).real {w | ¬commonLevel
      (fun l => if l.val = i.val then rankOneRow w.1 else hybridRows z i.val l)} ≤
      2 / (d:ℝ)^4 := by
  let small := {w : RowNoise d | rankOneProjectionEnergy E w.1 ≤ (h:ℝ)/36}
  let residual := {w : RowNoise d | 4 * Real.exp 1 * (⌈2 * Real.log d⌉₊ : ℝ) * v ≤
    |frobInner (affineMeasurement (rankOneRow w.1)) X - X.trace|}
  have hsmall := trueProjectionEnergy_lower_tail hd hh E hs htr ho hexp
  have hres := trueRow_residual_log_tail (by omega : 1 < d) X
    (isHermitian_iff_isSymm.mp hX.1.isHermitian) hv hF
  apply (measureReal_mono (s₂ := small ∪ residual) ?_).trans
    ((measureReal_union_le ..).trans ((add_le_add hsmall hres).trans_eq (by ring)))
  rintro w hreject
  by_contra hout
  have he : (h:ℝ)/36 < rankOneProjectionEnergy E w.1 :=
    lt_of_not_ge (fun h => hout <| Or.inl h)
  have hdev : |frobInner (affineMeasurement (rankOneRow w.1)) X - X.trace| <
      4 * Real.exp 1 * (⌈2 * Real.log d⌉₊ : ℝ) * v :=
    lt_of_not_ge (fun h => hout <| Or.inr h)
  apply hreject (true_commonLevel_of_projection_energy (by omega) hm hg hX hr hfloor hP hPP
    E hs ho hsupp hnull w (lt_of_le_of_lt (by positivity) he) ?_)
  calc
    _ ≤ |1 - X.trace| + |frobInner (affineMeasurement (rankOneRow w.1)) X - X.trace| := by
      rw [abs_sub_comm (frobInner _ _) X.trace]
      exact abs_sub_le _ _ _
    _ < _ := ((add_lt_add_right hdev _).trans hwidth).trans_le
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he.le) hr)


/-! ## Certified crossings in the coupled hybrid -/

/-- A feasible witness with spectral floor `r` and enough traceless, supported
background-null directions for the genuine insertion. The final inequality compares
the measurement residual with the width of the feasible chord. -/
def HasTrueInsertionMargin {d m : ℕ} (z : Fin m → RowNoise d) (i : Fin m) : Prop :=
  goodCavity z i.val ∧ ∃ (h : ℕ) (r v : ℝ) (X P : Mat d) (E : Fin h → Mat d),
    0 < h ∧ 0 ≤ r ∧ 0 < v ∧ X ∈ cavityWitnesses z i.val ∧ frobInner X X ≤ v^2 ∧
    (X - r • P).PosSemidef ∧ P.IsSymm ∧ P * P = P ∧
    (∀ j, (E j).IsSymm) ∧ (∀ j, (E j).trace = 0) ∧
    (∀ j l, frobInner (E j) (E l) = if j = l then 1 else 0) ∧
    (∀ j, P * E j * P = E j) ∧ (∀ j (l : Fin m), l.val ≠ i.val →
      frobInner (affineMeasurement (hybridRows z i.val l)) (E j) = 0) ∧
    4 * Real.log d ≤ 2 * ((h:ℝ)/(36*(d:ℝ)^2))^2 / (Real.pi^2*(8/Real.sqrt d)^2) ∧
    |1 - X.trace| + 4 * Real.exp 1 * (⌈2 * Real.log d⌉₊ : ℝ) * v <
      r * Real.sqrt ((h:ℝ)/36)

/-- The dimension required for the true projection tail also supplies the
one-leg chord width, and its log-moment cutoff covers the one-leg residual. -/
theorem HasTrueInsertionMargin.toOneLeg {d m : ℕ} (hd : 64 ≤ d)
    {z : Fin m → RowNoise d} {i : Fin m} (htrue : HasTrueInsertionMargin z i) :
    HasOneLegInsertionMargin z i := by
  obtain ⟨hg, h, r, v, X, P, E, hh, hr, hv, hX, hF, hfloor, hP, hPP, hs, htr, ho,
    hsupp, hnull, hexp, hwidth⟩ := htrue
  have hd64 : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := by linarith
  have hd1 : 1 ≤ (d : ℝ) := by linarith
  have hsqd := Real.sq_sqrt hdpos.le
  have hsd := Real.sqrt_pos.mpr hdpos
  have hhpos : 0 < (h : ℝ) := by exact_mod_cast hh
  have hlog : 1 ≤ Real.log (d : ℝ) :=
    (Real.le_log_iff_exp_le hdpos).mpr (by linarith [Real.exp_one_lt_d9])
  have hpi : 1 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
  rw [show 2 * ((h : ℝ) / (36 * (d : ℝ)^2))^2 /
      (Real.pi^2 * (8 / Real.sqrt d)^2) = (h : ℝ)^2 / (41472 * Real.pi^2 * (d : ℝ)^3) by
    rw [div_pow 8, hsqd]
    field_simp
    ring] at hexp
  have hR : 64 * (d : ℝ) ≤ (h : ℝ) := by
    have he := (le_div_iff₀ (by positivity)).mp hexp
    have hcoeff : (4096 : ℝ) ≤ (4 * Real.log d) * (41472 * Real.pi^2 * (d : ℝ)) := by
      calc
        (4096 : ℝ) ≤ (4 * 1) * (41472 * 1 * 1) := by norm_num
        _ ≤ _ := by gcongr
    have hsq : (64 * (d : ℝ))^2 ≤ (h : ℝ)^2 := calc
      _ = 4096 * (d : ℝ)^2 := by ring
      _ ≤ ((4 * Real.log d) * (41472 * Real.pi^2 * (d : ℝ))) * (d : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = (4 * Real.log d) * (41472 * Real.pi^2 * (d : ℝ)^3) := by ring
      _ ≤ _ := he
    nlinarith only [hsq, hhpos]
  have hdh : d ≤ h := by exact_mod_cast (by linarith : (d : ℝ) ≤ h)
  refine ⟨hg, h, r, v, X, P, E, hdh, hr, hv, hX, hF, hfloor, hP, hPP, hs, htr, ho,
    hsupp, hnull, ?_⟩
  have htrace : |X.trace| ≤ Real.sqrt d * v := by
    have hcs := Graph.CompressedLiftGram.frobInner_sq_le_self_mul_self (1 : Mat d) X
    rw [frobInner_one_left, frobInner_one_one] at hcs
    have hh : X.trace^2 ≤ (Real.sqrt d * v)^2 := by
      rw [mul_pow, hsqd]
      exact hcs.trans (mul_le_mul_of_nonneg_left hF hdpos.le)
    exact (abs_le_of_sq_le_sq hh (by positivity))
  have htrle : 8 * Real.sqrt ((d : ℝ) * Real.log d) / d * |X.trace| ≤
      8 * Real.sqrt (Real.log d) * v := by
    calc
      _ ≤ 8 * Real.sqrt ((d : ℝ) * Real.log d) / d * (Real.sqrt d * v) := by
        gcongr
      _ = _ := by
        rw [Real.sqrt_mul hdpos.le]
        field_simp
        exact hsqd
  have hlogroot : Real.sqrt (Real.log (d : ℝ)) ≤ Real.log d :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hlog, sq_nonneg (Real.log d - 1)]⟩
  have hmult : 20 * Real.sqrt (Real.log (d : ℝ)) ≤
      4 * Real.exp 1 * (⌈2 * Real.log d⌉₊ : ℝ) := calc
    _ ≤ 10 * (2 * Real.log d) := by linarith
    _ ≤ _ := by
      gcongr
      · linarith [Real.exp_one_gt_d9]
      · exact Nat.le_ceil _
  have hS : 8 * Real.sqrt d ≤ Real.sqrt h := by
    apply (Real.le_sqrt (by positivity) hhpos.le).mpr
    rw [mul_pow, hsqd]
    norm_num
    exact hR
  have hW : Real.sqrt ((h : ℝ) / 36) ≤
      1 / (3 * (4 * Real.sqrt d)) * (1/2) * ((h : ℝ)/2) := by
    rw [Real.sqrt_div hhpos.le, show Real.sqrt 36 = 6 by norm_num]
    field_simp [hsd.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg h), Real.sq_sqrt hhpos.le]
  calc
    _ ≤ |1 - X.trace| + 4 * Real.exp 1 * (⌈2 * Real.log d⌉₊ : ℝ) * v := by
      linarith only [htrle, mul_le_mul_of_nonneg_right hmult hv.le]
    _ < r * Real.sqrt ((h : ℝ) / 36) := hwidth
    _ ≤ _ := (mul_le_mul_of_nonneg_left hW hr).trans_eq (by ring)

/-- Probability that only the one-leg insertion fits on a background admitting
the true-row spectral margin. -/
def oneLegOnlyOnTrueMargin (d m : ℕ) (i : Fin m) : ℝ :=
  (noiseLaw d m).real {z | HasTrueInsertionMargin z i ∧
    commonLevel (hybridRows z i.val) ∧ ¬commonLevel (hybridRows z (i.val + 1))}

/-- At a certified location, a one-leg-only crossing has probability at most `2 / d^4`. -/
theorem oneLegOnlyOnTrueMargin_le {d m : ℕ} (hd : 64 ≤ d) (hm : 2 ≤ m) (i : Fin m) :
    oneLegOnlyOnTrueMargin d m i ≤ 2 / (d:ℝ)^4 := by
  let S := {z : Fin m → RowNoise d | HasTrueInsertionMargin z i}
  have hfixed (z : Fin m → RowNoise d) (hz : z ∈ S) :
      (rowNoiseLaw d).real {w | ¬commonLevel
        (fun l => if l.val = i.val then rankOneRow w.1 else hybridRows z i.val l)} ≤
          2 / (d:ℝ)^4 := by
    obtain ⟨hg, h, r, v, X, P, E, hh, hr, hv, hX, hF, hfloor, hP, hPP, hs, htr, ho,
      hsupp, hnull, hexp, hwidth⟩ := hz
    exact trueRow_rejection_le_of_margin hd hm hh hg hX hr hv hF hfloor hP hPP E hs htr ho
      hsupp hnull hexp hwidth
  have hbound := trueHybrid_rejection_le_of_frozen_bound (S := S) i (by positivity) hfixed
  apply le_trans (b := (noiseLaw d m).real {z | z ∈ S ∧ ¬commonLevel (hybridRows z (i.val + 1))})
    (measureReal_mono ?_ (measure_ne_top _ _)) hbound
  exact fun _ hz => ⟨hz.1, hz.2.2⟩

/-- On a background with a true-row margin, the original coupled fits disagree
with total probability at most eleven times the inverse fourth power of the dimension. -/
theorem disagreementOnTrueMargin_le {d m : ℕ} (hd : 64 ≤ d) (hm : 2 ≤ m)
    (i : Fin m) (hlog : 256 * Real.log d ≤ d) :
    (noiseLaw d m).real {z | HasTrueInsertionMargin z i ∧
      ¬(commonLevel (hybridRows z (i.val + 1)) ↔ commonLevel (hybridRows z i.val))} ≤
      11 / (d:ℝ)^4 := by
  let T := {z : Fin m → RowNoise d | HasOneLegInsertionMargin z i ∧
    commonLevel (hybridRows z (i.val + 1)) ∧ ¬commonLevel (hybridRows z i.val)}
  let J := {z : Fin m → RowNoise d | HasTrueInsertionMargin z i ∧
    commonLevel (hybridRows z i.val) ∧ ¬commonLevel (hybridRows z (i.val + 1))}
  apply (measureReal_mono (s₂ := T ∪ J) ?_).trans ((measureReal_union_le ..).trans ?_)
  · rintro z ⟨hM, hne⟩
    by_cases ht : commonLevel (hybridRows z (i.val + 1))
    · exact Or.inl ⟨hM.toOneLeg hd, ht, fun hj => hne ⟨fun _ => hj, fun _ => ht⟩⟩
    · exact Or.inr ⟨hM, by_contra fun hj => hne ⟨fun h => (ht h).elim, fun h => (hj h).elim⟩, ht⟩
  · exact (add_le_add (trueOnlyOnInsertionMargin_le (by omega) hm i hlog)
      (oneLegOnlyOnTrueMargin_le hd hm i)).trans_eq (by ring)

/-- The one-leg-only crossings on backgrounds with a true insertion margin have
vanishing total probability across the replacement locations of a critical schedule. -/
theorem oneLegOnlyOnTrueMargin_sum_tendsto_zero {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ i : Fin (m d), oneLegOnlyOnTrueMargin d (m d) i) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg (fun _ _ => measureReal_nonneg)) _
    (hm.inverseFourth_rejection_tendsto (c := 2) (by norm_num))
  filter_upwards [hm.eventually_interior, eventually_ge_atTop (64 : ℕ)] with d hm' hd
  exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    oneLegOnlyOnTrueMargin_le hd hm'.2.1 i)).trans_eq (by simp)

/-- Signed crossing probability after removing the margins for the two rejected insertions. -/
def offMarginInsertionDifference (d m : ℕ) (i : Fin m) : ℝ :=
  let T := {z : Fin m → RowNoise d | commonLevel (hybridRows z (i.val + 1))}
  let J := {z : Fin m → RowNoise d | commonLevel (hybridRows z i.val)}
  let M := {z : Fin m → RowNoise d | HasOneLegInsertionMargin z i}
  let N := {z : Fin m → RowNoise d | HasTrueInsertionMargin z i}
  (noiseLaw d m).real ((T \ J) \ M) - (noiseLaw d m).real ((J \ T) \ N)

/-- Removing the true insertion margin changes the signed difference by at most
the probability of a one-leg-only crossing on that margin, even for outer measure. -/
theorem offMarginInsertionDifference_error (d m : ℕ) (i : Fin m) :
    0 ≤ offMarginInsertionDifference d m i - remainingInsertionDifference d m i ∧
    offMarginInsertionDifference d m i - remainingInsertionDifference d m i ≤
      oneLegOnlyOnTrueMargin d m i := by
  let μ := noiseLaw d m
  let T := {z : Fin m → RowNoise d | commonLevel (hybridRows z (i.val + 1))}
  let J := {z : Fin m → RowNoise d | commonLevel (hybridRows z i.val)}
  let M := {z : Fin m → RowNoise d | HasOneLegInsertionMargin z i}
  let N := {z : Fin m → RowNoise d | HasTrueInsertionMargin z i}
  have hlo : μ.real ((J \ T) \ N) ≤ μ.real (J \ T) := measureReal_mono Set.sdiff_subset
  have hhi := measureReal_union_le (μ := μ) ((J \ T) \ N) ((J \ T) ∩ N)
  rw [Set.sdiff_union_inter, Set.inter_comm (J \ T) N] at hhi
  change 0 ≤ (μ.real ((T \ J) \ M) - μ.real ((J \ T) \ N)) -
      (μ.real ((T \ J) \ M) - μ.real (J \ T)) ∧
    (μ.real ((T \ J) \ M) - μ.real ((J \ T) \ N)) -
      (μ.real ((T \ J) \ M) - μ.real (J \ T)) ≤ μ.real (N ∩ (J \ T))
  constructor <;> linarith only [hlo, hhi]

/-- Signed angular balance is equivalent to cancellation between the two kinds
of crossings outside the respective rejection margins. -/
theorem signed_balance_iff_off_both_insertion_margins {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d),
      (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0) ↔
      Tendsto (fun d => ∑ i : Fin (m d),
        offMarginInsertionDifference d (m d) i) atTop (𝓝 0) := by
  rw [signed_balance_iff_remaining_insertions hm]
  have he : Tendsto (fun d => (∑ i : Fin (m d), offMarginInsertionDifference d (m d) i) -
      ∑ i : Fin (m d), remainingInsertionDifference d (m d) i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (oneLegOnlyOnTrueMargin_sum_tendsto_zero hm)
    · exact .of_forall fun d => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_nonneg fun i _ => (offMarginInsertionDifference_error _ _ i).1
    · exact .of_forall fun d => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => (offMarginInsertionDifference_error _ _ i).2
  constructor
  · intro h
    simpa using he.add h
  · intro h
    simpa using h.sub he

/-- Both signs of the hybrid crossing on backgrounds outside the true insertion margin. -/
def commonOffMarginInsertionDifference (d m : ℕ) (i : Fin m) : ℝ :=
  let T := {z : Fin m → RowNoise d | commonLevel (hybridRows z (i.val + 1))}
  let J := {z : Fin m → RowNoise d | commonLevel (hybridRows z i.val)}
  let N := {z : Fin m → RowNoise d | HasTrueInsertionMargin z i}
  (noiseLaw d m).real ((T \ J) \ N) - (noiseLaw d m).real ((J \ T) \ N)

private theorem commonOffMarginInsertionDifference_error {d m : ℕ} (hd : 64 ≤ d) (i : Fin m) :
    0 ≤ commonOffMarginInsertionDifference d m i - offMarginInsertionDifference d m i ∧
    commonOffMarginInsertionDifference d m i - offMarginInsertionDifference d m i ≤
      trueOnlyOnInsertionMargin d m i := by
  let μ := noiseLaw d m
  let A := {z : Fin m → RowNoise d | commonLevel (hybridRows z (i.val + 1)) ∧
      ¬ commonLevel (hybridRows z i.val)}
  let M := {z : Fin m → RowNoise d | HasOneLegInsertionMargin z i}
  let N := {z : Fin m → RowNoise d | HasTrueInsertionMargin z i}
  have hlo : μ.real (A \ M) ≤ μ.real (A \ N) :=
    measureReal_mono fun _ hx => ⟨hx.1, fun hn => hx.2 (hn.toOneLeg hd)⟩
  have hm : μ.real (A \ N) ≤ μ.real A := measureReal_mono Set.sdiff_subset
  have hhi := measureReal_union_le (μ := μ) (A \ M) (A ∩ M)
  rw [Set.sdiff_union_inter, Set.inter_comm A M] at hhi
  unfold commonOffMarginInsertionDifference offMarginInsertionDifference
  dsimp only
  simp only [sub_sub_sub_cancel_right]
  change 0 ≤ μ.real (A \ N) - μ.real (A \ M) ∧ μ.real (A \ N) - μ.real (A \ M) ≤ μ.real (M ∩ A)
  constructor <;> linarith only [hlo, hm, hhi]

/-- Along a critical schedule it suffices, and is necessary, to balance the two
crossing probabilities restricted to the same exceptional backgrounds. -/
theorem signed_balance_iff_off_true_insertion_margin {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d),
      (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0) ↔
      Tendsto (fun d => ∑ i : Fin (m d),
        commonOffMarginInsertionDifference d (m d) i) atTop (𝓝 0) := by
  rw [signed_balance_iff_off_both_insertion_margins hm]
  have he : Tendsto (fun d => (∑ i : Fin (m d), commonOffMarginInsertionDifference d (m d) i) -
      ∑ i : Fin (m d), offMarginInsertionDifference d (m d) i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (trueOnlyOnInsertionMargin_sum_tendsto_zero hm)
    all_goals
      filter_upwards [eventually_ge_atTop (64 : ℕ)] with d hd
      rw [← Finset.sum_sub_distrib]
    · exact Finset.sum_nonneg fun i _ => (commonOffMarginInsertionDifference_error hd i).1
    · exact Finset.sum_le_sum fun i _ => (commonOffMarginInsertionDifference_error hd i).2
  constructor
  · intro h
    simpa using he.add h
  · intro h
    simpa using h.sub he

end EllipsoidFitting.CriticalCLT
