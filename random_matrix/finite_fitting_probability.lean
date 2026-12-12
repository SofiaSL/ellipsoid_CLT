import random_matrix.overdetermined_fit
import model.monotone
import linalg.duality

/-! # The finite-dimensional fitting probability

For Gaussian points, the probability equals one up to the ambient dimension
and equals zero above the symmetric dimension. Between these thresholds both
fitting and failure occur on nonempty open sets. This distinguishes the exact
finite thresholds from the asymptotic transition at one quarter.
-/

open Filter MeasureTheory ProbabilityTheory Matrix Topology
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator

namespace EllipsoidFitting

open private exists_gram_det_ne_zero gaussianSample_zeroSet from random_matrix.hermite_contractions
open private hasEllipsoidFit_of_mulVec from model.invariance

private theorem sampleOpenPos {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (gaussianSample d m).IsOpenPosMeasure := by
  have hrow : (gaussianReal 0 (d : ℝ≥0)⁻¹).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by simpa using hd.ne')).isOpenPosMeasure
  have hpoint : (gaussianPoint d).IsOpenPosMeasure :=
    @Measure.pi.isOpenPosMeasure _ _ _ _ (fun _ : Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹) _ _ (fun _ => hrow)
  exact @Measure.pi.isOpenPosMeasure _ _ _ _ (fun _ : Fin m => gaussianPoint d) _ _ (fun _ => hpoint)

private theorem fit_of_invertible_sample {d : ℕ} (v : Mat d) (hv : IsUnit v.det) :
    HasEllipsoidFit v := by
  apply hasEllipsoidFit_of_mulVec v⁻¹ᵀ
  refine ⟨1, Matrix.PosSemidef.one, fun i => ?_⟩
  have hi : v⁻¹ᵀ *ᵥ v i = Pi.single i 1 := by
    funext j
    have h := congrArg (fun A : Mat d => A i j) (Matrix.mul_nonsing_inv v hv)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply,
      mul_comm, eq_comm] using h
  simp [hi]

/-- With at most as many rows as coordinates, a Gaussian sample has a fit almost surely. -/
theorem fitProb_eq_one_of_le_dimension {d m : ℕ} (hm : m ≤ d) : fitProb d m = 1 := by
  apply le_antisymm (fitProb_le_one _ _)
  apply le_trans _ (fitProb_antitone d hm)
  have hrow : ∀ᵐ v ∂gaussianSample d d, IsUnit (Matrix.of v).det := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact .of_forall fun v => by simp
    let P : MvPolynomial (Fin d × Fin d) ℝ := (Matrix.of fun i j => MvPolynomial.X (i,j)).det
    have heval (v : Fin d → Fin d → ℝ) :
        MvPolynomial.eval (fun p : Fin d × Fin d => v p.1 p.2) P = (Matrix.of v).det := by
      dsimp only [P]
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp
    have hP : P ≠ 0 := by
      intro h
      have hi := heval (1 : Mat d)
      rw [h, map_zero] at hi
      change 0 = (1 : Mat d).det at hi
      simp at hi
    apply ae_iff.mpr
    simpa only [isUnit_iff_ne_zero, not_not, heval] using gaussianSample_zeroSet hd P hP
  have he : ∀ᵐ v ∂gaussianSample d d, HasEllipsoidFit v :=
    hrow.mono fun v hv => fit_of_invertible_sample (Matrix.of v) hv
  exact ((mem_ae_iff_prob_eq_one (measurableSet_hasEllipsoidFit d d)).mp he).ge

private theorem lift_symm {d m : ℕ} (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (liftMap v w).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem near_identity_psd {d : ℕ} {A : Mat d} (hs : A.IsSymm) (h : ‖1 - A‖ ≤ 1) :
    A.PosSemidef := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim A 1]
    exact Matrix.PosSemidef.one
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hE := Matrix.isSymm_one.sub hs
  have ha : IsSelfAdjoint (1 - A) := (isHermitian_iff_isSymm.mpr hE).isSelfAdjoint
  have hb : QFBound (cfc (id : ℝ → ℝ) (1 - A)) 1 :=
    QFBound_cfc hE fun x hx => by simpa only [id_eq, Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hx).trans h
  rw [cfc_id ℝ (1 - A) ha] at hb
  have hI : LoewnerLB (1 : Mat d) 1 := ⟨Matrix.isSymm_one, fun x => by simp⟩
  simpa using (hI.sub_QFBound hb).posSemidef (by norm_num)

private theorem exists_unit_sample {d m : ℕ} (hm : m ≤ d * (d + 1) / 2) :
    ∃ v : Fin m → Fin d → ℝ, IsUnit (gramMatrix v).det ∧ eta v = 0 := by
  obtain ⟨u, hu⟩ := exists_gram_det_ne_zero hm
  have hi := (isUnit_gram_iff_linearIndependent u).mp (isUnit_iff_ne_zero.mpr hu)
  have hp (i : Fin m) : 0 < u i ⬝ᵥ u i := by
    have hn : u i ≠ 0 := fun h => hi.ne_zero i (by simp [h])
    exact lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg (u i)) (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
  let c := fun i => (Real.sqrt (u i ⬝ᵥ u i))⁻¹
  have hc (i) : c i ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hp i)).ne'
  let v := fun i => c i • u i
  refine ⟨v, (isUnit_gram_iff_linearIndependent v).mpr ?_, ?_⟩
  · convert hi.units_smul (fun i => Units.mk0 ((c i)^2) (pow_ne_zero _ (hc i))) using 1
    funext i
    ext a b
    change (c i * u i a) * (c i * u i b) = (c i)^2 * (u i a * u i b)
    ring
  · funext i
    change v i ⬝ᵥ ((1 : Mat d) *ᵥ v i) - 1 = 0
    rw [Matrix.one_mulVec]
    dsimp only [v]
    rw [smul_dotProduct, dotProduct_smul]
    change (Real.sqrt (u i ⬝ᵥ u i))⁻¹ * ((Real.sqrt (u i ⬝ᵥ u i))⁻¹ * (u i ⬝ᵥ u i)) - 1 = 0
    have hs := Real.sq_sqrt (hp i).le
    field_simp [(Real.sqrt_pos.mpr (hp i)).ne']
    nlinarith only [hs]

/-- Through the symmetric dimension, fitting has strictly positive Gaussian probability. -/
theorem fitProb_pos_of_le_symm_dimension {d m : ℕ} (hm : m ≤ d * (d + 1) / 2) :
    0 < fitProb d m := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa [fitProb_eq_one_of_le_dimension (d := 0) (by simpa using hm)]
  have := sampleOpenPos hd m
  obtain ⟨v₀, hu, hη⟩ := exists_unit_sample hm
  have hg : Continuous (gramMatrix : (Fin m → Fin d → ℝ) → Mat m) := by unfold gramMatrix; fun_prop
  have hdet : ∀ᶠ v in 𝓝 v₀, (gramMatrix v).det ≠ 0 :=
    hg.matrix_det.continuousAt.eventually_ne hu.ne_zero
  have hInv : ContinuousAt (fun v => (gramMatrix v)⁻¹) v₀ :=
    (continuousAt_matrix_inv _ (by
      have h : (@Ring.inverse ℝ _) = Inv.inv := funext Ring.inverse_eq_inv
      rw [h]
      exact continuousAt_inv₀ hu.ne_zero)).comp hg.continuousAt
  have heta : Continuous (eta : (Fin m → Fin d → ℝ) → Fin m → ℝ) := by
    unfold eta
    change Continuous (fun v : Fin m → Fin d → ℝ => (fun i => v i ⬝ᵥ ((1 : Mat d) *ᵥ v i)) - 1)
    fun_prop
  have hmv : Continuous (fun p : Mat m × (Fin m → ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hw : ContinuousAt (fun v => (gramMatrix v)⁻¹ *ᵥ eta v) v₀ :=
    hmv.continuousAt.comp (f := fun v => ((gramMatrix v)⁻¹, eta v))
      (hInv.prodMk heta.continuousAt)
  have hcal : ContinuousAt (fun v => calR v) v₀ := by
    apply ContinuousAt.comp (f := fun v => (v, (gramMatrix v)⁻¹ *ᵥ eta v)) (g := fun z => liftMap z.1 z.2) _ (continuousAt_id.prodMk hw)
    apply Continuous.continuousAt
    simp only [liftMap_apply]
    fun_prop
  have hcal0 : calR v₀ = 0 := by simp [calR, hη]
  have hnorm : ∀ᶠ v in 𝓝 v₀, ‖calR v‖ < 1 :=
    hcal.norm.eventually_lt continuousAt_const (by simp [hcal0])
  apply Measure.measure_pos_of_mem_nhds (gaussianSample d m) (x := v₀)
  filter_upwards [hdet, hnorm] with v hv hn
  refine ⟨1 - calR v, near_identity_psd (Matrix.isSymm_one.sub (lift_symm v _)) (by simpa using hn.le), ?_⟩
  exact fun i => congrFun (constraintMap_one_sub_calR v (isUnit_iff_ne_zero.mpr hv)) i

/-- As soon as there are more rows than coordinates, refutation has strictly positive probability. -/
theorem fitProb_lt_one_of_dimension_lt {d m : ℕ} (hm : d < m) : fitProb d m < 1 := by
  apply lt_of_le_of_lt (fitProb_antitone d (show d+1 ≤ m from hm))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa [fitProb_eq_zero_of_symm_dimension_lt (d := 0) (m := 1) (by decide)]
  have := sampleOpenPos hd (d+1)
  let v₀ : Fin (d+1) → Fin d → ℝ := Fin.cons 0 (fun i => Pi.single i 1)
  let w : Fin (d+1) → ℝ := Fin.cons (-(d+1 : ℝ)) (fun _ => 1)
  have hw : ∑ i, w i < 0 := by simp [w, Fin.sum_univ_succ]
  have hbase : liftMap v₀ w = 1 := by
    ext i j
    simp [v₀, w, liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      Fin.sum_univ_succ, Pi.single_apply, Matrix.one_apply]
  have hcont : Continuous (fun v : Fin (d+1) → Fin d → ℝ => liftMap v w) := by
    simp only [liftMap_apply]
    fun_prop
  have hsmall : ∀ᶠ v in 𝓝 v₀, ‖1 - liftMap v w‖ < 1 :=
    (continuous_const.sub hcont).norm.continuousAt.eventually_lt continuousAt_const (by simp [hbase])
  have hno : 0 < noFitProb d (d+1) := by
    apply Measure.measure_pos_of_mem_nhds (gaussianSample d (d+1)) (x := v₀)
    filter_upwards [hsmall] with v hv
    exact not_hasEllipsoidFit_of_certificate v w (near_identity_psd (lift_symm v w) hv.le) hw
  rwa [noFitProb_eq, tsub_pos_iff_lt] at hno

end EllipsoidFitting
