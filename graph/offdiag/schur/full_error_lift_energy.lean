import graph.offdiag.schur.projected_deficit_decomposition
import graph.h2.covariance
import graph.offdiag.gram.actual.mp_window
import graph.offdiag.schur.centered.main_lift_transfer

/-!
# Full error lift energy

This module collects the following parts, each in its own section:

- `coarse_spectral_eventual`: Genuine constant spectral bands for both diagonal-response channels
- `full_error_lift_energy`
-/

/-! ## `coarse_spectral_eventual` -/

section

/-! # Genuine constant spectral bands for both diagonal-response channels

The event is proved from the actual offdiagonal window and the independently
counted iid second-Hermite covariance. No full-feature MP upper edge enters.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse

variable {d m : ℕ}

/-- On the actual two events the trace-free sample Gram and the small
coordinate Schur matrix have explicit dimension-independent bounds. -/
theorem coarseSchurBands_of_offdiag_and_h2 (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) {γ : ℝ} (hγ0 : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ)•(1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH : ‖H2Covariance.h2Gram v‖≤2) :
    ‖traceFreeGram v‖≤6 ∧ ‖traceFreeDiagonalSchurGram v‖≤201 := by
  have hh : ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖≤2:=hH
  constructor
  · simpa only [show (4 : ℝ)+2=6 by norm_num] using
      norm_traceFreeGram_le_of_offdiag_window_and_centeredSquareGram hd v hγ0 hγ1 hG hh
  · simpa only [show (1 : ℝ)+100*2=201 by norm_num] using
      norm_traceFreeDiagonalSchurGram_le_of_window_and_centeredSquareGram hd v hγ0 hγ1 hG hh

/-- Both broad spectral bands hold with a proved inverse-square failure
probability. The strict lower bounds are structural or follow from G. -/
theorem eventually_coarseSchurBands_failure_le :
    ∀ᶠ d : ℕ in atTop,∀(m : ℕ)(γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4≤γ → γ≤3/4 →
      gaussianSample d m {v | ¬(QFBound (offdiagGram v-(1+γ)•(1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ‖traceFreeGram v‖≤6 ∧ ‖traceFreeDiagonalSchurGram v‖≤201)}≤
          ENNReal.ofReal (5/(16*(d : ℝ)^2)) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_offdiagGram_window_failure_le,H2Covariance.eventually_h2Gram_norm_failure_le]
    with d hd hwindow hh2 m γ hcal hγ0 hγ1
  have hsub : {v : Fin m→ Fin d→ℝ | ¬(QFBound (offdiagGram v-(1+γ)•(1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ‖traceFreeGram v‖≤6 ∧ ‖traceFreeDiagonalSchurGram v‖≤201)}⊆
      {v | ¬QFBound (offdiagGram v-(1+γ)•(1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} ∪ {v | 2<‖H2Covariance.h2Gram v‖} := by
    intro v hv
    by_cases hG : QFBound (offdiagGram v-(1+γ)•(1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))
    · right
      change 2<‖H2Covariance.h2Gram v‖
      by_contra hH
      exact hv ⟨hG,coarseSchurBands_of_offdiag_and_h2 (by omega) v hγ0 hγ1 hG
        (le_of_not_gt hH)⟩
    · exact Or.inl hG
  calc
    _≤ gaussianSample d m ({v | ¬QFBound (offdiagGram v-(1+γ)•(1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} ∪ {v | 2<‖H2Covariance.h2Gram v‖}):=
      measure_mono hsub
    _≤ gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ)•(1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))}+
      gaussianSample d m {v | 2<‖H2Covariance.h2Gram v‖}:=measure_union_le _ _
    _≤ ENNReal.ofReal (1/(4*(d : ℝ)^2))+ENNReal.ofReal (1/(16*(d : ℝ)^2)):=
      add_le_add (hwindow m γ hcal hγ0 hγ1) (hh2 m γ hcal (by linarith) hγ1)
    _=ENNReal.ofReal (5/(16*(d : ℝ)^2)):=by
      rw [←ENNReal.ofReal_add (by positivity : 0≤1/(4*(d : ℝ)^2))
        (by positivity : 0≤1/(16*(d : ℝ)^2))]
      congr 1
      ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `full_error_lift_energy` -/

section

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse
variable {d m : ℕ}

/-- Euclidean source energy under a genuine RECTANGULAR matrix. -/
theorem rectangular_mulVec_energy_le_l2_opNorm {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℝ) (w : Fin c → ℝ) :
    (A*ᵥw) ⬝ᵥ (A*ᵥw) ≤ ‖A‖^2*(w ⬝ᵥ w) := by
  let x : EuclideanSpace ℝ (Fin c):=(EuclideanSpace.equiv (Fin c) ℝ).symm w
  have hn := Matrix.l2_opNorm_mulVec A x
  change ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (A*ᵥw)‖ ≤
    ‖A‖*‖(EuclideanSpace.equiv (Fin c) ℝ).symm w‖ at hn
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hs
  change (∑i,((A*ᵥw) i)^2) ≤ ‖A‖^2*(∑i,(w i)^2) at hs
  simpa only [dotProduct,pow_two] using hs

/-- The actual sample-norm vector is the constant vector plus the
centered-square matrix applied to the constant coordinate vector. -/
theorem sampleNormVector_eq_one_add_centered_mulVec
    (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ) :
    sampleNormVector v = (1 : Fin m  →  ℝ)+
      centeredSquareCoordinates v *ᵥ (1 : Fin d  →  ℝ) := by
  have hdR : (d : ℝ)  ≠  0 := by exact_mod_cast hd
  have hc : (∑a : Fin d,1/(d : ℝ))=1 := by
    simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,hdR]
  ext i
  rw [sampleNormVector_eq_constraint_one,constraintMap_apply,Matrix.one_mulVec]
  change (∑a : Fin d,v i a*v i a)=
    1+∑a : Fin d,((v i a)^2-1/(d : ℝ))*1
  simp only [mul_one,Finset.sum_sub_distrib,hc]
  simp only [pow_two]
  ring

/-- The independently counted actual H2 covariance event controls the
sample-norm energy at order d squared, with no extra Gaussian event. -/
theorem sampleNormVector_energy_le_four_dimension_sq_of_h2
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m  →  Fin d  →  ℝ)
    (hH : ‖H2Covariance.h2Gram v‖  ≤  2) :
    sampleNormVector v ⬝ᵥ sampleNormVector v  ≤  4*(d : ℝ)^2 := by
  let A := centeredSquareCoordinates v
  have ht : Aᴴ=Aᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,star_trivial]
  have hn : ‖A‖^2  ≤  2 := by
    have hg := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [ht] at hg
    calc
      _ = ‖Aᵀ*A‖ := by simpa only [pow_two] using hg.symm
      _  ≤  2 := hH
  have hdR : 0  ≤  (d : ℝ) := by positivity
  have ho : (1 : Fin d  →  ℝ) ⬝ᵥ (1 : Fin d  →  ℝ)=(d : ℝ) := by
    simp [dotProduct]
  have ha : (A *ᵥ (1 : Fin d  →  ℝ)) ⬝ᵥ (A *ᵥ (1 : Fin d  →  ℝ))  ≤ 
      2*(d : ℝ) := by
    have hh := rectangular_mulVec_energy_le_l2_opNorm A (1 : Fin d  →  ℝ)
    rw [ho] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hn hdR)
  have hs : sampleNormVector v ⬝ᵥ sampleNormVector v  ≤ 
      2*(m : ℝ)+2*((A *ᵥ (1 : Fin d  →  ℝ)) ⬝ᵥ (A *ᵥ (1 : Fin d  →  ℝ))) := by
    rw [sampleNormVector_eq_one_add_centered_mulVec (by omega)]
    change (∑i : Fin m,(1+(A *ᵥ (1 : Fin d  →  ℝ)) i)*
      (1+(A *ᵥ (1 : Fin d  →  ℝ)) i))  ≤  _
    calc
      _  ≤  ∑i : Fin m,(2+2*((A *ᵥ (1 : Fin d  →  ℝ)) i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg (1-(A *ᵥ (1 : Fin d  →  ℝ)) i)]
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum,dotProduct,pow_two]; ring
  have hmR : (m : ℝ)  ≤  (d : ℝ)^2 := by exact_mod_cast hm
  have hd2 : (2 : ℝ)  ≤  d := by exact_mod_cast hd
  nlinarith [mul_nonneg hdR (sub_nonneg.mpr hd2)]

/-- The literal main lift plus the forced scalar projection correction.
For x equal to the centered Schur-coordinate error this is the complete
error of the inverse surrogate, including the scalar sample-norm bracket. -/
noncomputable def traceFreeSchurFullErrorLift
    (v : Fin m  →  Fin d  →  ℝ) (x : Fin d  →  ℝ) : Mat d :=
  traceFreeSchurMainLift v x-
    ((sampleNormVector v ⬝ᵥ ((offdiagGram v)⁻¹ *ᵥ
      (traceFreeDiagonalCoordinates v *ᵥ x)))/(d : ℝ)) •
        projPerp v (1 : Mat d)

/-- The complete scalar channel costs only the SAME actual small-Schur
energy as the main channel. No separate source/K estimate is multiplied. -/
theorem traceFreeSchurFullErrorLift_qfBound_energy
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m  →  Fin d  →  ℝ)
    {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH : ‖H2Covariance.h2Gram v‖  ≤  2)
    (hPI : QFBound (projPerp v (1 : Mat d)) 64) (x : Fin d  →  ℝ) :
    QFBound (traceFreeSchurFullErrorLift v x)
      (1281*Real.sqrt (x ⬝ᵥ (traceFreeDiagonalSchurGram v *ᵥ x))) := by
  let t := (offdiagGram v)⁻¹ *ᵥ (traceFreeDiagonalCoordinates v *ᵥ x)
  let E := x ⬝ᵥ (traceFreeDiagonalSchurGram v *ᵥ x)
  have hE : 0  ≤  E := by
    change 0 ≤ x ⬝ᵥ (traceFreeDiagonalSchurGram v *ᵥ x)
    rw [←frobInner_traceFreeSchurMainLift_eq_schurGram]
    exact frobInner_self_nonneg _
  have hK : t ⬝ᵥ (offdiagGram v *ᵥ t)=
      x ⬝ᵥ (traceFreeDiagonalSchurKernel v *ᵥ x) := by
    rw [←frobInner_offdiagLift_self]
    exact frobInner_offdiagInverseTraceFreeLift_self v x
  have heK : E=x ⬝ᵥ x+x ⬝ᵥ (traceFreeDiagonalSchurKernel v *ᵥ x) := by
    change x ⬝ᵥ (traceFreeDiagonalSchurGram v *ᵥ x)=_
    rw [←frobInner_traceFreeSchurMainLift_eq_schurGram,
      frobInner_traceFreeSchurMainLift_self]
  have ht : t ⬝ᵥ t  ≤  100*E := by
    have hl := (offdiagGram_loewnerLB_of_mp_window v hγ0 hγ1 hG).2 t
    rw [hK] at hl
    have hx : 0  ≤  x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
    nlinarith [heK]
  have hs := sampleNormVector_energy_le_four_dimension_sq_of_h2 hd hm v hH
  have hcs : (sampleNormVector v ⬝ᵥ t)^2  ≤ 
      (sampleNormVector v ⬝ᵥ sampleNormVector v)*(t ⬝ᵥ t) := by
    simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin m)) (sampleNormVector v) t
  have ht0 : 0  ≤  t ⬝ᵥ t := by simpa using dotProduct_star_self_nonneg t
  have hsq : (sampleNormVector v ⬝ᵥ t)^2  ≤  400*(d : ℝ)^2*E := by
    calc
      _  ≤  (sampleNormVector v ⬝ᵥ sampleNormVector v)*(t ⬝ᵥ t) := hcs
      _  ≤  (4*(d : ℝ)^2)*(100*E) :=
        mul_le_mul hs ht ht0 (by positivity)
      _ = _ := by ring
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc : |(sampleNormVector v ⬝ᵥ t)/(d : ℝ)|  ≤  20*Real.sqrt E := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,div_pow,mul_pow,Real.sq_sqrt hE]
    apply (div_le_iff₀ (sq_pos_of_pos hdR)).mpr
    nlinarith [hsq]
  have hmain : QFBound (traceFreeSchurMainLift v x) (Real.sqrt E) := by
    apply QFBound_of_frobInner_self_le
      ((Matrix.isSymm_diagonal _).sub (offdiagLift_isSymm v _)) (Real.sqrt_nonneg _)
    change frobInner (traceFreeSchurMainLift v x) (traceFreeSchurMainLift v x) ≤ (Real.sqrt E)^2
    rw [frobInner_traceFreeSchurMainLift_eq_schurGram,Real.sq_sqrt hE]
  apply (hmain.sub (hPI.smul ((sampleNormVector v ⬝ᵥ t)/(d : ℝ)))).mono
  change Real.sqrt E+|(sampleNormVector v ⬝ᵥ t)/(d : ℝ)| *64  ≤  1281*Real.sqrt E
  nlinarith [hc]

end EllipsoidFitting.Graph.CompressedLiftGram

end
