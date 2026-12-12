import graph.vertical.angular.leverage_decomposition
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import graph.offdiag.graph_terminal_decay

/-!
# Receiver

This module collects the following parts, each in its own section:

- `receiver_derivatives`
- `receiver_radial`
- `receiver_square`
- `receiver_transport`
-/

/-! ## `receiver_derivatives` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators Topology Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram
variable {m : ℕ}

/-- The actual nonsingular matrix inverse has the ordered inverse-sandwich
directional derivative. No polynomial receiver is substituted. -/
theorem hasDerivAt_matrix_inverse {G : ℝ → Mat m} {A : Mat m} {t : ℝ}
    (hG : HasDerivAt G A t) (hu : IsUnit (G t).det) :
    HasDerivAt (fun s => (G s)⁻¹) (-(G t)⁻¹*A*(G t)⁻¹) t := by
  obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det (G t)).mpr hu
  have hi := hasFDerivAt_ringInverse (𝕜:=ℝ) u
  rw [hu] at hi
  have hh := hi.comp_hasDerivAt t hG
  have huinv : (↑u⁻¹ : Mat m)=(G t)⁻¹ := by
    rw [Matrix.coe_units_inv,hu]
  simpa only [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse,_root_.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,huinv,neg_mul] using hh

/-- Differentiating the genuine inverse derivative preserves both ordered
first-direction terms and the separate second Gram direction. -/
theorem hasDerivAt_matrix_inverse_first_response
    {G A : ℝ → Mat m} {B : Mat m} {t : ℝ}
    (hG : HasDerivAt G (A t) t) (hA : HasDerivAt A B t)
    (hu : IsUnit (G t).det) :
    HasDerivAt (fun s => -(G s)⁻¹*A s*(G s)⁻¹)
      ((2 : ℝ) • ((G t)⁻¹*A t*(G t)⁻¹*A t*(G t)⁻¹)-
        (G t)⁻¹*B*(G t)⁻¹) t := by
  have hi := hasDerivAt_matrix_inverse hG hu
  have hh := (hi.neg.mul hA).mul hi
  convert hh using 1
  simp only [two_smul,Pi.mul_apply,Pi.neg_apply]
  noncomm_ring

noncomputable def quadraticMatrixCurve (G A B : Mat m) (t : ℝ) : Mat m :=
  G+t • A+(t^2/2) • B

theorem hasDerivAt_quadraticMatrixCurve (G A B : Mat m) (t : ℝ) :
    HasDerivAt (quadraticMatrixCurve G A B) (A+t • B) t := by
  have hs : HasDerivAt (fun s : ℝ => s^2/2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1 <;> simp
  convert! ((hasDerivAt_const t G).add ((hasDerivAt_id t).smul_const A)).add
    (hs.smul_const B) using 1; simp []

/-- The displayed second response is the actual second derivative of the
inverse along a matrix curve with first jet A and second jet B. Invertibility
is supplied only at the base point; openness supplies the local inverse. -/
theorem hasDerivAt_deriv_inverse_quadratic (G A B : Mat m) (hu : IsUnit G.det) :
    HasDerivAt (fun t => deriv (fun s => (quadraticMatrixCurve G A B s)⁻¹) t)
      ((2 : ℝ) • (G⁻¹*A*G⁻¹*A*G⁻¹)-G⁻¹*B*G⁻¹) 0 := by
  have hA : HasDerivAt (fun s : ℝ => A+s • B) B 0 := by
    convert! (hasDerivAt_const (0 : ℝ) A).add
      ((hasDerivAt_id (0 : ℝ)).smul_const B) using 1; simp
  have hu0 : IsUnit (quadraticMatrixCurve G A B 0).det := by
    simpa only [quadraticMatrixCurve,zero_smul,zero_pow (by decide : 2≠0),zero_div,add_zero] using hu
  have hr := hasDerivAt_matrix_inverse_first_response
    (hasDerivAt_quadraticMatrixCurve G A B 0) hA hu0
  have hlocal : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (quadraticMatrixCurve G A B t) :=
    (hasDerivAt_quadraticMatrixCurve G A B 0).continuousAt
      (Units.isOpen.mem_nhds ((Matrix.isUnit_iff_isUnit_det _).mpr hu0))
  have he : (fun t => deriv (fun s => (quadraticMatrixCurve G A B s)⁻¹) t)=ᶠ[𝓝 0]
      (fun t => -(quadraticMatrixCurve G A B t)⁻¹*(A+t • B)*(quadraticMatrixCurve G A B t)⁻¹) := by
    filter_upwards [hlocal] with t ht
    exact (hasDerivAt_matrix_inverse (hasDerivAt_quadraticMatrixCurve G A B t)
      ((Matrix.isUnit_iff_isUnit_det _).mp ht)).deriv
  have hh := hr.congr_of_eventuallyEq he
  simpa only [quadraticMatrixCurve,zero_smul,zero_pow (by decide : 2≠0),zero_div,add_zero] using hh

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `receiver_radial` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators Topology Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram
variable {d m : ℕ}

/-- Independent scaling of the actual sample rows. -/
def scaleSampleRows (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ) : Fin m → Fin d → ℝ :=
  fun r i => a r*v r i

theorem offdiagFeature_scaleSampleRows (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ)
    (r : Fin m) :
    offdiagFeature (scaleSampleRows v a) r=(a r)^2 • offdiagFeature v r := by
  ext i j
  by_cases hij : i=j
  · simp [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,hij]
  · simp only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,
      ite_eq_right hij,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,scaleSampleRows]
    ring

theorem offdiagGram_scaleSampleRows (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ) :
    offdiagGram (scaleSampleRows v a)=
      Matrix.diagonal (fun r=>(a r)^2)*offdiagGram v*Matrix.diagonal (fun r=>(a r)^2) := by
  ext r s
  simp only [offdiagGram,Matrix.of_apply,offdiagFeature_scaleSampleRows,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [frobInner_smul_left,frobInner_comm,frobInner_smul_left,frobInner_comm]
  ring

/-- The true receiver of one coordinate in the literal initial prefix. -/
noncomputable def inverseCoordinateReceiver (v : Fin m → Fin d → ℝ) (r : Fin m) : Mat d :=
  ∑s : Fin m,(offdiagGram v)⁻¹ s r • offdiagFeature v s

theorem inverseCoordinateReceiver_eq_lift (v : Fin m → Fin d → ℝ) (r : Fin m) :
    inverseCoordinateReceiver v r=
      offdiagLift v ((offdiagGram v)⁻¹*ᵥPi.single r 1) := by
  simp only [inverseCoordinateReceiver,offdiagLift_eq_sum,Matrix.mulVec, dotProduct,
    Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Row scaling of the feature and inverse receiver cancels exactly. This
holds even with the total nonsingular-inverse convention at singular G. -/
theorem inverseCoordinateReceiver_scaleSampleRows
    (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ) (ha : ∀s,a s≠0) (r : Fin m) :
    inverseCoordinateReceiver (scaleSampleRows v a) r=
      ((a r)^2)⁻¹ • inverseCoordinateReceiver v r := by
  have hi : (Matrix.diagonal (fun s=>(a s)^2))⁻¹=
      Matrix.diagonal (fun s=>((a s)^2)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [ha i]
    · simp [hij]
  simp only [inverseCoordinateReceiver,offdiagGram_scaleSampleRows,Matrix.mul_inv_rev,
    hi,Matrix.diagonal_mul,Matrix.mul_diagonal,
    offdiagFeature_scaleSampleRows,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  field_simp [ha s,ha r]

def radialSampleCurve (v : Fin m → Fin d → ℝ) (r : Fin m) (t : ℝ) : Fin m → Fin d → ℝ :=
  scaleSampleRows v (fun s => if s=r then 1+t else 1)

theorem radialSampleCurve_zero (v : Fin m → Fin d → ℝ) (r : Fin m) :
    radialSampleCurve v r 0=v := by
  funext s i
  simp [radialSampleCurve,scaleSampleRows]

/-- The radial derivative of the full actual inverse receiver is exactly
-2 times its own row, and zero for every other row. In particular the
derivative of the outer feature cancels the inverse diagonal contact. -/
theorem hasDerivAt_inverseCoordinateReceiver_radial
    (v : Fin m → Fin d → ℝ) (r s : Fin m) :
    HasDerivAt (fun t=>inverseCoordinateReceiver (radialSampleCurve v r t) s)
      (if s=r then (-2 : ℝ) • inverseCoordinateReceiver v s else 0) 0 := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0,1+t≠0 :=
    ((continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (1 : ℝ)+0≠0))
  have he : (fun t=>inverseCoordinateReceiver (radialSampleCurve v r t) s)=ᶠ[𝓝 0]
      (fun t=>((if s=r then 1+t else 1)^2)⁻¹ • inverseCoordinateReceiver v s) := by
    filter_upwards [hn] with t ht
    exact inverseCoordinateReceiver_scaleSampleRows v _ (by
      intro u
      by_cases hur : u=r <;> simp [hur,ht]) s
  by_cases hsr : s=r
  · subst s
    have hi : HasDerivAt (fun t : ℝ=>((1+t)^2)⁻¹) (-2) 0 := by
      convert! (((hasDerivAt_const (0 : ℝ) 1).add (hasDerivAt_id 0)).pow 2).inv
        (by norm_num : ((1 : ℝ)+0)^2≠0) using 1
      norm_num
    have hh := hi.smul_const (inverseCoordinateReceiver v r)
    simp only [ite_true] at he ⊢
    exact hh.congr_of_eventuallyEq he
  · have hh := hasDerivAt_const (0 : ℝ) (inverseCoordinateReceiver v s)
    simp only [hsr,ite_false,one_pow,inv_one,one_smul] at he ⊢
    exact hh.congr_of_eventuallyEq he

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `receiver_square` -/

section

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInsertion.GaussianIBP
variable {d m : ℕ}

/-- The actual response to one measurement coordinate. -/
noncomputable def sampleMatrixReceiver (v : Fin m → Fin d → ℝ)
    (B : Mat m) (r : Fin m) : Mat d :=
  offdiagLift v (B *ᵥ Pi.single r 1)

theorem sampleMatrixReceiver_eq_sum (v : Fin m → Fin d → ℝ)
    (B : Mat m) (r : Fin m) :
    sampleMatrixReceiver v B r =
      ∑ s, B s r • offdiagProjection d (vecMulVec (v s) (v s)) := by
  simp only [sampleMatrixReceiver,offdiagLift,LinearMap.comp_apply,liftMap_apply,
    Matrix.mulVec_single,op_smul_eq_smul,one_smul,Matrix.col,Matrix.transpose_apply,map_sum,map_smul]

theorem symmetric_square_quadratic (A : Mat d) (hA : A.IsSymm)
    (x : Fin d → ℝ) : x ⬝ᵥ ((A^2) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [pow_two,←Matrix.mulVec_mulVec,hA.dotProduct_mulVec_comm]

/-- Mixing an entire matrix frame costs the square of the mixing norm,
without a factor for the number of measurement rows. -/
theorem matrix_frame_mixing_energy (F : Fin m → Mat d) (B : Mat m)
    (hB : B.IsSymm) (x : Fin d → ℝ) :
    (∑ r, ((∑ s, B s r • F s) *ᵥ x) ⬝ᵥ ((∑ s, B s r • F s) *ᵥ x)) ≤
      ‖B‖^2 * ∑ s, (F s *ᵥ x) ⬝ᵥ (F s *ᵥ x) := by
  have he (r : Fin m) (i : Fin d) :
      ((∑ s, B s r • F s) *ᵥ x) i =
        (B *ᵥ fun s => (F s *ᵥ x) i) r := by
    simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    change (∑ s, B s r * (F s *ᵥ x) i) = ∑ s, B r s * (F s *ᵥ x) i
    apply Finset.sum_congr rfl
    intro s _
    rw [hB.apply s r]
  simp only [dotProduct,he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i : Fin d, ‖B‖^2 * ∑ s : Fin m, ((F s *ᵥ x) i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [dotProduct,pow_two] using
        dotProduct_mulVec_self_le_l2_opNorm B (fun s => (F s *ᵥ x) i)
    _ = _ := by rw [←Finset.mul_sum,Finset.sum_comm]; simp only [pow_two]

theorem sampleMatrixReceiver_square_qfBound (v : Fin m → Fin d → ℝ)
    (B : Mat m) (hB : B.IsSymm) {R : ℝ}
    (hF : QFBound (∑ s, (offdiagProjection d (vecMulVec (v s) (v s)))^2) R) :
    QFBound (∑ r, (sampleMatrixReceiver v B r)^2) (‖B‖^2 * R) := by
  have hr (r : Fin m) : (sampleMatrixReceiver v B r).IsSymm :=
    offdiagLift_isSymm v _
  have hf (s : Fin m) : (offdiagProjection d (vecMulVec (v s) (v s))).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply]
    split_ifs <;> simp_all [mul_comm]
  have hsq (x : Fin d → ℝ) :
      x ⬝ᵥ ((∑ r, (sampleMatrixReceiver v B r)^2) *ᵥ x) =
        ∑ r, (sampleMatrixReceiver v B r *ᵥ x) ⬝ᵥ
          (sampleMatrixReceiver v B r *ᵥ x) := by
    simp only [Matrix.sum_mulVec,dotProduct_sum,symmetric_square_quadratic _ (hr _)]
  refine ⟨?_,fun x => ?_⟩
  · show (∑ r, (sampleMatrixReceiver v B r)^2)ᵀ = _
    simp only [Matrix.transpose_sum,Matrix.transpose_pow,fun r => (hr r).eq]
  · rw [hsq,abs_of_nonneg (Finset.sum_nonneg (fun r _ => by
      simpa using dotProduct_star_self_nonneg (sampleMatrixReceiver v B r *ᵥ x)))]
    simp_rw [sampleMatrixReceiver_eq_sum]
    apply (matrix_frame_mixing_energy _ B hB x).trans
    have hh := (le_abs_self _).trans (hF.2 x)
    simp only [Matrix.sum_mulVec,dotProduct_sum,symmetric_square_quadratic _ (hf _)] at hh
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg ‖B‖)).trans_eq (by ring)

noncomputable def offdiagRowTest (x : Fin d → ℝ) (i : Fin d) : Mat d :=
  offdiagProjection d (vecMulVec (Pi.single i 1) x)

theorem offdiagRowTest_apply (x : Fin d → ℝ) (i a b : Fin d) :
    offdiagRowTest x i a b = if a=i then (if a=b then 0 else x b) else 0 := by
  by_cases hai : a=i
  · subst a
    simp [offdiagRowTest,SeedAlgebra.seedOffDiag,vecMulVec_apply]
  · simp [offdiagRowTest,SeedAlgebra.seedOffDiag,vecMulVec_apply,hai]

theorem constraintMap_offdiagRowTest (v : Fin m → Fin d → ℝ)
    (x : Fin d → ℝ) (i : Fin d) (r : Fin m) :
    constraintMap v (offdiagRowTest x i) r = (offdiagFeature v r *ᵥ x) i := by
  simp only [constraintMap_apply,Matrix.mulVec,dotProduct,offdiagRowTest_apply,
    ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply,
    Finset.mul_sum,ite_mul]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem offdiagRowTest_frob_le (x : Fin d → ℝ) (i : Fin d) :
    frobInner (offdiagRowTest x i) (offdiagRowTest x i) ≤ x ⬝ᵥ x := by
  simp only [frobInner_eq_sum,offdiagRowTest_apply,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,dotProduct]
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> nlinarith only [sq_nonneg (x j)]

/-- The original MP event alone bounds the physical feature square sum.
No row-norm or ordinary-covariance event is required. -/
theorem offdiagFeature_square_qfBound_of_mp_window (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    QFBound (∑ r, (offdiagFeature v r)^2) (4*(d : ℝ)) := by
  have hs (r : Fin m) : (offdiagFeature v r).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply]
    split_ifs <;> simp_all [mul_comm]
  refine ⟨?_,fun x => ?_⟩
  · show (∑ r, (offdiagFeature v r)^2)ᵀ = _
    simp only [Matrix.transpose_sum,Matrix.transpose_pow,fun r => (hs r).eq]
  · simp only [Matrix.sum_mulVec,dotProduct_sum,symmetric_square_quadratic _ (hs _)]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun r _ => by
      simpa using dotProduct_star_self_nonneg (offdiagFeature v r *ᵥ x)))]
    have hi (i : Fin d) : (∑ r, ((offdiagFeature v r *ᵥ x) i)^2) ≤ 4*(x ⬝ᵥ x) := by
      have hh := constraintMap_energy_le_frob_of_mp_window v hγ hγ1 hG
        (offdiagRowTest x i) (offdiagProjection_idempotent _)
      simp only [dotProduct,constraintMap_offdiagRowTest,←pow_two] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (offdiagRowTest_frob_le x i) (by norm_num))
    simp only [dotProduct,←pow_two]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : Fin d, 4*(x ⬝ᵥ x) := Finset.sum_le_sum (fun i _ => hi i)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];
                  simp only [dotProduct,←pow_two]; ring

/-- A linear-in-dimension square-sum bound for the genuine inverse
receivers, on precisely the original offdiagonal MP event. -/
theorem inverseCoordinateReceiver_square_qfBound_of_mp_window
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    QFBound (∑ r, (inverseCoordinateReceiver v r)^2) (40000*(d : ℝ)) := by
  simp_rw [inverseCoordinateReceiver_eq_lift]
  change QFBound (∑ r, (sampleMatrixReceiver v (offdiagGram v)⁻¹ r)^2) _
  have hb := MPInverse.norm_inverse_le_of_mp_window hγ hγ1 hG
  have hi : ((offdiagGram v)⁻¹).IsSymm := (offdiagGram_isSymm v).inv
  have hh := sampleMatrixReceiver_square_qfBound v (offdiagGram v)⁻¹ hi
    (offdiagFeature_square_qfBound_of_mp_window v hγ hγ1 hG)
  apply hh.mono
  have hs : ‖(offdiagGram v)⁻¹‖^2 ≤ 10000 := by nlinarith only [hb,norm_nonneg (offdiagGram v)⁻¹]
  nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 4*(d : ℝ) by positivity)]

/-- A signed coefficient bound controls the full matrix variance proxy;
the coefficient may depend on the same sample as the receiver. -/
theorem weighted_inverseCoordinateReceiver_square_qfBound
    (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) {γ J : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hJ : 0 ≤ J) (hw : ∀ r, |w r| ≤ J) :
    QFBound (∑ r, (w r • inverseCoordinateReceiver v r)^2)
      (40000*(d : ℝ)*J^2) := by
  have hs (r : Fin m) : (inverseCoordinateReceiver v r).IsSymm := by
    rw [inverseCoordinateReceiver_eq_lift]
    exact offdiagLift_isSymm v _
  have hb := inverseCoordinateReceiver_square_qfBound_of_mp_window v hγ hγ1 hG
  have hws (r : Fin m) : (w r • inverseCoordinateReceiver v r).IsSymm := (hs r).smul _
  refine ⟨?_,fun x => ?_⟩
  · show (∑ r, (w r • inverseCoordinateReceiver v r)^2)ᵀ = _
    simp only [Matrix.transpose_sum,Matrix.transpose_pow,fun r => (hws r).eq]
  · simp only [Matrix.sum_mulVec,dotProduct_sum,symmetric_square_quadratic _ (hws _)]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun r _ => by
      simpa using dotProduct_star_self_nonneg ((w r • inverseCoordinateReceiver v r) *ᵥ x)))]
    have hpoint (r : Fin m) :
        ((w r • inverseCoordinateReceiver v r) *ᵥ x) ⬝ᵥ
          ((w r • inverseCoordinateReceiver v r) *ᵥ x) ≤
        J^2*((inverseCoordinateReceiver v r *ᵥ x) ⬝ᵥ
          (inverseCoordinateReceiver v r *ᵥ x)) := by
      simp only [Matrix.smul_mulVec,dotProduct_smul,smul_dotProduct,smul_eq_mul]
      have hh : (w r)^2 ≤ J^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hJ).mpr (hw r)
      have ht := mul_le_mul_of_nonneg_right hh (show 0 ≤
        (inverseCoordinateReceiver v r *ᵥ x) ⬝ᵥ (inverseCoordinateReceiver v r *ᵥ x) by
        simpa using dotProduct_star_self_nonneg (inverseCoordinateReceiver v r *ᵥ x))
      nlinarith only [ht]
    have ht := (le_abs_self _).trans (hb.2 x)
    simp only [Matrix.sum_mulVec,dotProduct_sum,symmetric_square_quadratic _ (hs _)] at ht
    calc
      _ ≤ ∑ r, J^2*((inverseCoordinateReceiver v r *ᵥ x) ⬝ᵥ
          (inverseCoordinateReceiver v r *ᵥ x)) := Finset.sum_le_sum (fun r _ => hpoint r)
      _ = J^2*∑ r, (inverseCoordinateReceiver v r *ᵥ x) ⬝ᵥ
          (inverseCoordinateReceiver v r *ᵥ x) := by rw [Finset.mul_sum]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg J)]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `receiver_transport` -/

section

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram
variable {d m : ℕ}

private theorem frob_sum_left {A : Type*} [Fintype A] (f : A → Mat d) (Z : Mat d) :
    frobInner (∑i,f i) Z=∑i,frobInner (f i) Z := by
  simp only [frobInner_eq_sum,Matrix.sum_apply,Finset.sum_mul]
  calc
    _=∑a : Fin d,∑i : A,∑b : Fin d,f i a b*Z a b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _=_ := by rw [Finset.sum_comm]

noncomputable def offdiagFeatureCoordinates (v : Fin m → Fin d → ℝ)
    (U : Mat d) : Fin m → ℝ := fun s => frobInner (offdiagFeature v s) U

noncomputable def offdiagReceiverProjection (v : Fin m → Fin d → ℝ)
    (U : Mat d) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹*ᵥoffdiagFeatureCoordinates v U)

noncomputable def offdiagRowGramDirection (v : Fin m → Fin d → ℝ)
    (r : Fin m) (U : Mat d) : Mat m :=
  vecMulVec (Pi.single r 1) (offdiagFeatureCoordinates v U)+
    vecMulVec (offdiagFeatureCoordinates v U) (Pi.single r 1)

theorem offdiagFeatureCoordinates_eq_constraint_projection
    (v : Fin m → Fin d → ℝ) (U : Mat d) :
    offdiagFeatureCoordinates v U=constraintMap v (offdiagProjection d U) := by
  ext s
  change frobInner (offdiagProjection d (vecMulVec (v s) (v s))) U=_
  rw [frob_offdiagProjection]
  have hh := frobInner_liftMap_left v (Pi.single s 1) (offdiagProjection d U)
  simpa [liftMap_apply,Pi.single_apply,dotProduct] using hh

theorem offdiagFeatureCoordinates_offdiagLift
    (v : Fin m → Fin d → ℝ) (c : Fin m → ℝ) :
    offdiagFeatureCoordinates v (offdiagLift v c)=offdiagGram v*ᵥc := by
  rw [offdiagFeatureCoordinates_eq_constraint_projection]
  have hp : offdiagProjection d (offdiagLift v c)=offdiagLift v c :=
    offdiagProjection_idempotent (liftMap v c)
  rw [hp,constraintMap_offdiagLift]

/-- The first term of the receiver derivative is orthogonal to every
actual measurement feature; this cancellation is exact. -/
theorem offdiagReceiverProjection_complement_orthogonal
    (v : Fin m → Fin d → ℝ) (U : Mat d)
    (hu : IsUnit (offdiagGram v).det) (s : Fin m) :
    frobInner (offdiagFeature v s) (U-offdiagReceiverProjection v U)=0 := by
  have hh := offdiagFeatureCoordinates_offdiagLift v
    ((offdiagGram v)⁻¹*ᵥoffdiagFeatureCoordinates v U)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec] at hh
  have hs := congrFun hh s
  simp only [offdiagFeatureCoordinates,offdiagReceiverProjection] at hs ⊢
  rw [frobInner_sub_right,hs,sub_self]

private theorem real_vecMulVec_mulVec (a b z : Fin m → ℝ) :
    vecMulVec a b *ᵥ z=(b ⬝ᵥ z) • a := by
  ext i
  simp only [Matrix.mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem offdiagFeatureCoordinates_dot_inverse_column
    (v : Fin m → Fin d → ℝ) (U : Mat d) (s : Fin m) :
    offdiagFeatureCoordinates v U ⬝ᵥ ((offdiagGram v)⁻¹*ᵥPi.single s 1)=
      frobInner (inverseCoordinateReceiver v s) U := by
  simp only [inverseCoordinateReceiver,frob_sum_left,frobInner_smul_left,
    Matrix.mulVec_single_one,Matrix.col_apply,dotProduct,offdiagFeatureCoordinates]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The derivative of the outer feature and the ordered inverse sandwich
combine into a projection-complement term and one dual-receiver contact. -/
theorem inverseCoordinateReceiver_row_transport
    (v : Fin m → Fin d → ℝ) (r s : Fin m) (U : Mat d) :
    (offdiagGram v)⁻¹ r s • U-
      offdiagLift v (((offdiagGram v)⁻¹*offdiagRowGramDirection v r U*
        (offdiagGram v)⁻¹)*ᵥPi.single s 1)=
      (offdiagGram v)⁻¹ r s • (U-offdiagReceiverProjection v U)-
        frobInner (inverseCoordinateReceiver v s) U • inverseCoordinateReceiver v r := by
  simp only [offdiagRowGramDirection,←Matrix.mulVec_mulVec,Matrix.add_mulVec,
    real_vecMulVec_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,map_add,map_smul,
    offdiagFeatureCoordinates_dot_inverse_column]
  have he : (Pi.single r 1 : Fin m → ℝ) ⬝ᵥ
      ((offdiagGram v)⁻¹*ᵥPi.single s 1)=(offdiagGram v)⁻¹ r s := by
    simp []
  rw [he,←inverseCoordinateReceiver_eq_lift]
  simp only [offdiagReceiverProjection,smul_sub]
  abel

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
