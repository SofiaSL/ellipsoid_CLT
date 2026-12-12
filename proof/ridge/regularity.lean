import proof.ridge.projection
import graph.coarse.completion
import graph.projected.identity
import random_matrix.trace_method

/-!
# Measurability, orthogonal covariance, bounded trace cap, and transfer to the exact projection.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse OriginalEstimatesProof

variable {d m : ℕ}

theorem ridgeTrace_le_dimension (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    ridgeTrace v lam≤(d : ℝ) := by
  have hh:=ridge_residual_variational_le v (1 : Mat d) (ridgeCoefficients v lam) 0 hlam.le
    (ridgeResidual_constraint v hlam)
  simpa only [map_zero,sub_zero,dotProduct_zero,mul_zero,add_zero,frobInner_one_one,
    frobInner_one_left,ridgeTrace,ridgeResidual,Matrix.trace_one,Fintype.card_fin] using hh

theorem ridgeResidual_frob_le_trace (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    frobInner (ridgeResidual v lam) (ridgeResidual v lam)≤ ridgeTrace v lam := by
  have hh:=ridgeTrace_objective_identity v hlam
  have hp : 0≤ lam*(ridgeCoefficients v lam ⬝ᵥ ridgeCoefficients v lam) :=
    mul_nonneg hlam.le (Finset.sum_nonneg (fun _ _=>mul_self_nonneg _))
  linarith only [hh,hp]

theorem cappedRidgeResidual_scale_bounds (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) : 0≤8192/(8192+ridgeTrace v lam) ∧
      8192/(8192+ridgeTrace v lam)≤(1 : ℝ) := by
  have hJ:=ridgeTrace_nonneg v hlam
  have hd : (0 : ℝ)<8192+ridgeTrace v lam := by linarith only [hJ]
  exact ⟨div_nonneg (by norm_num) hd.le,(div_le_one hd).mpr (by linarith only [hJ])⟩

theorem cappedRidgeResidual_trace_bounds (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) : 0≤(cappedRidgeResidual v lam).trace ∧
      (cappedRidgeResidual v lam).trace≤8192 := by
  have hJ:=ridgeTrace_nonneg v hlam
  have hd : (0 : ℝ)<8192+ridgeTrace v lam := by linarith only [hJ]
  rw [cappedRidgeResidual,Matrix.trace_smul,smul_eq_mul]
  change 0≤(8192/(8192+ridgeTrace v lam))*ridgeTrace v lam ∧
    (8192/(8192+ridgeTrace v lam))*ridgeTrace v lam≤8192
  refine ⟨mul_nonneg (div_nonneg (by norm_num) hd.le) hJ,?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  nlinarith only [hJ]

theorem cappedRidgeResidual_frob_le (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) :
    frobInner (cappedRidgeResidual v lam) (cappedRidgeResidual v lam)≤8192 := by
  let a : ℝ:=8192/(8192+ridgeTrace v lam)
  have ha:=cappedRidgeResidual_scale_bounds v hlam
  have hJ:=ridgeTrace_nonneg v hlam
  have he:=ridgeResidual_frob_le_trace v hlam
  have ht:=(cappedRidgeResidual_trace_bounds v hlam).2
  rw [cappedRidgeResidual,Matrix.trace_smul,smul_eq_mul] at ht
  change a*ridgeTrace v lam≤8192 at ht
  have ha2 : a^2≤ a := by change 0≤ a ∧ a≤1 at ha;nlinarith only [ha.1,ha.2]
  have hfr : frobInner (cappedRidgeResidual v lam) (cappedRidgeResidual v lam)=
      a^2*frobInner (ridgeResidual v lam) (ridgeResidual v lam) := by
    rw [cappedRidgeResidual,frobInner_smul_left,frobInner_comm,frobInner_smul_left,
      frobInner_comm]
    ring
  rw [hfr]
  exact ((mul_le_mul_of_nonneg_left he (sq_nonneg a)).trans
    (mul_le_mul_of_nonneg_right ha2 hJ)).trans ht

theorem cappedRidgeResidual_isSymm (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    (cappedRidgeResidual v lam).IsSymm :=
  (ridgeResidual_isSymm v lam).smul _

theorem continuous_ridgeGram (lam : ℝ) :
    Continuous (fun v : Fin m → Fin d → ℝ=>ridgeGram v lam) :=
  (continuous_gramMatrix d m).add continuous_const

theorem measurable_ridgeGram_inverse_entry (lam : ℝ) (i j : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>(ridgeGram v lam)⁻¹ i j) := by
  have hc:=continuous_ridgeGram (d:=d) (m:=m) lam
  simpa only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul] using
    hc.matrix_det.measurable.fun_inv.fun_mul
      (hc.matrix_adjugate.measurable.eval_matrix (i:=i) (j:=j))

theorem measurable_ridgeCoefficients_entry (lam : ℝ) (i : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>ridgeCoefficients v lam i) := by
  simp only [ridgeCoefficients,Matrix.mulVec,dotProduct]
  apply Finset.measurable_fun_sum
  intro j _
  have hn : Measurable (fun v : Fin m → Fin d → ℝ=>sampleNormVector v j) := by
    simpa only [sampleNormVector_eq_constraint_one] using
      (measurable_constraintMap_entry (d:=d) (m:=m) (1 : Mat d) j)
  exact (measurable_ridgeGram_inverse_entry lam i j).fun_mul hn

theorem measurable_ridgeResidual_entry (lam : ℝ) (a b : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ=>ridgeResidual v lam a b) := by
  change Measurable (fun v : Fin m → Fin d → ℝ=>(1 : Mat d) a b-
    liftMap v (ridgeCoefficients v lam) a b)
  exact measurable_const.fun_sub (measurable_liftMap_entry
    (fun v=>ridgeCoefficients v lam) (fun i=>measurable_ridgeCoefficients_entry lam i) a b)

theorem measurable_ridgeTrace (lam : ℝ) :
    Measurable (fun v : Fin m → Fin d → ℝ=>ridgeTrace v lam) := by
  change Measurable (fun v : Fin m → Fin d → ℝ=>∑a : Fin d,ridgeResidual v lam a a)
  exact Finset.measurable_fun_sum _ (fun a _=>measurable_ridgeResidual_entry lam a a)

theorem measurable_cappedRidgeResidual_entry (lam : ℝ) (a b : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ=>cappedRidgeResidual v lam a b) := by
  simp only [cappedRidgeResidual,Matrix.smul_apply,smul_eq_mul]
  exact (measurable_const.fun_div (measurable_const.fun_add (measurable_ridgeTrace lam))).fun_mul
    (measurable_ridgeResidual_entry lam a b)

@[simp] theorem ridgeDeleteRow_update (v : Fin m → Fin d → ℝ) (i : Fin m)
    (x : Fin d → ℝ) : ridgeDeleteRow (Function.update v i x) i=ridgeDeleteRow v i := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [ridgeDeleteRow]
  · simp [ridgeDeleteRow,hj]

theorem ridgeDeleteRow_congr (v w : Fin m → Fin d → ℝ) (i : Fin m)
    (hvw : ∀j,j≠i → v j=w j) : ridgeDeleteRow v i=ridgeDeleteRow w i := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [ridgeDeleteRow]
  · simp only [ridgeDeleteRow,Function.update_of_ne hj]
    exact hvw j hj

theorem sampleNormVector_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) :
    sampleNormVector (rotateSample U v)=sampleNormVector v := by
  rw [sampleNormVector_eq_constraint_one,sampleNormVector_eq_constraint_one]
  simpa only [conjugate_one] using constraintMap_rotate U v (1 : Mat d)

theorem ridgeGram_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    ridgeGram (rotateSample U v) lam=ridgeGram v lam := by
  simp only [ridgeGram,gramMatrix_rotate]

theorem ridgeCoefficients_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    ridgeCoefficients (rotateSample U v) lam=ridgeCoefficients v lam := by
  simp only [ridgeCoefficients,ridgeGram_rotate,sampleNormVector_rotate]

theorem ridgeResidual_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    ridgeResidual (rotateSample U v) lam=conjugate U (ridgeResidual v lam) := by
  simp only [ridgeResidual,ridgeCoefficients_rotate,liftMap_rotate,
    conjugate_sub,conjugate_one]

theorem ridgeTrace_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    ridgeTrace (rotateSample U v) lam=ridgeTrace v lam := by
  simp only [ridgeTrace,ridgeResidual_rotate,trace_conjugate]

theorem cappedRidgeResidual_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    cappedRidgeResidual (rotateSample U v) lam=conjugate U (cappedRidgeResidual v lam) := by
  simp only [cappedRidgeResidual,ridgeTrace_rotate,ridgeResidual_rotate,conjugate_smul]

theorem ridgeMap_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (lam : ℝ) (Z : Mat d) :
    ridgeMap (rotateSample U v) lam (conjugate U Z)=conjugate U (ridgeMap v lam Z) := by
  simp only [ridgeMap_apply,ridgeGram_rotate,constraintMap_rotate,liftMap_rotate,conjugate_sub]

theorem cappedRidgeResidual_entry_abs_le (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) (a b : Fin d) : |cappedRidgeResidual v lam a b|≤128 := by
  have hh:=(entry_square_le_frobInner (cappedRidgeResidual v lam) a b).trans
    (cappedRidgeResidual_frob_le v hlam)
  have ha:=abs_nonneg (cappedRidgeResidual v lam a b)
  have hs:=sq_abs (cappedRidgeResidual v lam a b)
  nlinarith only [hh,ha,hs]

theorem integrable_cappedRidgeResidual_entry_pow {lam : ℝ} (hlam : 0< lam)
    (a b : Fin d) (k : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ=>(cappedRidgeResidual v lam a b)^k)
      (gaussianSample d m) := by
  apply (integrable_const ((128 : ℝ)^k)).mono'
    ((measurable_cappedRidgeResidual_entry lam a b).pow_const k).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun v=>by
    simpa only [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg _)
      (cappedRidgeResidual_entry_abs_le v hlam a b) k)

theorem integrable_cappedRidgeResidual_trace_four {lam : ℝ} (hlam : 0< lam) :
    Integrable (fun v : Fin m → Fin d → ℝ=>(cappedRidgeResidual v lam^4).trace)
      (gaussianSample d m) := by
  let F:=fun v : Fin m → Fin d → ℝ=>cappedRidgeResidual v lam
  have he (v : Fin m → Fin d → ℝ) : (F v^4).trace=
      ∑a : Fin d,∑b : Fin d,∑c : Fin d,∑e : Fin d,
        (F v a c*F v c b)*(F v b e*F v e a) := by
    rw [show (4 : ℕ)=2+2 by decide,pow_add,pow_two]
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
  simp_rw [show ∀ v : Fin m → Fin d → ℝ,
    (cappedRidgeResidual v lam^4).trace=
      ∑a : Fin d,∑b : Fin d,∑c : Fin d,∑e : Fin d,
        (F v a c*F v c b)*(F v b e*F v e a) from he]
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  intro b _
  apply integrable_finsetSum
  intro c _
  apply integrable_finsetSum
  intro e _
  have hmeas : Measurable (fun v : Fin m → Fin d → ℝ=>
      (F v a c*F v c b)*(F v b e*F v e a)) :=
    ((measurable_cappedRidgeResidual_entry lam a c).fun_mul
      (measurable_cappedRidgeResidual_entry lam c b)).fun_mul
      ((measurable_cappedRidgeResidual_entry lam b e).fun_mul
        (measurable_cappedRidgeResidual_entry lam e a))
  apply (integrable_const ((128 : ℝ)^4)).mono' hmeas.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  simp only [Real.norm_eq_abs,abs_mul]
  have h1:=cappedRidgeResidual_entry_abs_le v hlam a c
  have h2:=cappedRidgeResidual_entry_abs_le v hlam c b
  have h3:=cappedRidgeResidual_entry_abs_le v hlam b e
  have h4:=cappedRidgeResidual_entry_abs_le v hlam e a
  have hh:=mul_le_mul
    (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
    (mul_le_mul h3 h4 (abs_nonneg _) (by norm_num))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num : (0 : ℝ)≤128*128)
  simpa only [F,show (128 : ℝ)*128*(128*128)=128^4 by norm_num] using hh

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse

variable {d m : ℕ}

theorem ridgeResidual_qfBound_of_capped (v : Fin m → Fin d → ℝ)
    (hd : 0< d) (hm : (d : ℝ)^2/8≤(m : ℝ))
    (hstat : WishartProjection.wishartStatistic v≤4096)
    {lam r : ℝ} (hlam : 0< lam) (hlam1 : lam≤1) (hr : 0≤ r)
    (hF : QFBound (cappedRidgeResidual v lam) r) : QFBound (ridgeResidual v lam) (2*r) := by
  let a : ℝ:=8192/(8192+ridgeTrace v lam)
  have hJ:=ridgeTrace_nonneg v hlam
  have hJupper:=ridgeTrace_le_4104 v hd hm hstat hlam hlam1
  have hden : (0 : ℝ)<8192+ridgeTrace v lam := by linarith only [hJ]
  have ha : (1/2 : ℝ)≤ a := by
    dsimp only [a]
    apply (le_div_iff₀ hden).mpr
    linarith only [hJupper]
  have hap : 0< a := by linarith only [ha]
  have he : a⁻¹ • cappedRidgeResidual v lam=ridgeResidual v lam := by
    rw [cappedRidgeResidual,smul_smul]
    change (a⁻¹*a) • ridgeResidual v lam=ridgeResidual v lam
    rw [inv_mul_cancel₀ hap.ne',one_smul]
  have hh:=hF.smul a⁻¹
  rw [he,abs_of_pos (inv_pos.mpr hap)] at hh
  apply hh.mono
  have hai : a⁻¹≤2 := by
    rw [←one_div]
    exact (div_le_iff₀ hap).mpr (by linarith only [ha])
  exact mul_le_mul_of_nonneg_right hai hr

theorem traceFree_part_qfBound {E : Mat d} {r : ℝ}
    (hd : 0< d) (hE : QFBound E r) :
    QFBound (E-(E.trace/(d : ℝ)) • (1 : Mat d)) (2*r) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  have hdiag (i : Fin d) : |E i i|≤ r := by
    have hh:=hE.2 (Pi.single i 1)
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using hh
  have htrace : |E.trace|≤(d : ℝ)*r := by
    calc
      _≤∑i : Fin d,|E i i| := Finset.abs_sum_le_sum_abs _ _
      _≤∑_i : Fin d,r := Finset.sum_le_sum (fun i _=>hdiag i)
      _=_ := by simp
  have hc : |E.trace/(d : ℝ)|≤ r := by
    rw [abs_div,abs_of_pos hdR]
    exact (div_le_iff₀ hdR).mpr (by simpa only [mul_comm] using htrace)
  have hI : QFBound ((E.trace/(d : ℝ)) • (1 : Mat d)) r := by
    refine ⟨Matrix.isSymm_one.smul _,fun x=>?_⟩
    have hx : 0≤ x ⬝ᵥx := by simpa using dotProduct_star_self_nonneg x
    rw [Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul,abs_mul,
      abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right hc hx
  convert hE.sub hI using 1
  ring

theorem truncatedTraceFreeIdentity_qfBound_of_capped_ridge
    (v : Fin m → Fin d → ℝ) (hd : 0< d)
    (hm : (d : ℝ)^2/8≤(m : ℝ))
    (hstat : WishartProjection.wishartStatistic v≤4096)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    {lam r : ℝ} (hlam : 0< lam) (hlam1 : lam≤1) (hr : 0≤ r)
    (hF : QFBound (cappedRidgeResidual v lam) r) :
    QFBound (truncatedTraceFreeIdentity v) (4*r+1282*Real.sqrt lam) := by
  have hC:=ridgeResidual_qfBound_of_capped v hd hm hstat hlam hlam1 hr hF
  have he:=ridgeResidual_projected_identity_qfBound_of_traceFree_window v hd hm hstat
    hγ hγ1 hB hlam hlam1
  have hP : QFBound (projPerp v (1 : Mat d)) (2*r+641*Real.sqrt lam) := by
    convert hC.sub he using 1
    abel
  have ht:=traceFree_part_qfBound hd hP
  have hrad : 2*(2*r+641*Real.sqrt lam)=4*r+1282*Real.sqrt lam := by ring
  rw [hrad] at ht
  by_cases hg : identityTruncationGood v
  · rw [truncatedTraceFreeIdentity,ite_eq_left hg]
    exact ht
  · rw [truncatedTraceFreeIdentity,ite_eq_right hg]
    exact QFBound.zero (by positivity)

theorem cappedRidgeResidual_failure_le_trace_four {lam r : ℝ} (hlam : 0< lam)
    (hr : 0< r) :
    gaussianSample d m {v | ¬QFBound (cappedRidgeResidual v lam) r}≤
      ENNReal.ofReal ((∫v : Fin m → Fin d → ℝ,
        (cappedRidgeResidual v lam^4).trace ∂gaussianSample d m)/r^4) := by
  have hint:=integrable_cappedRidgeResidual_trace_four (d:=d) (m:=m) hlam
  have hpos : 0≤ᵐ[gaussianSample d m] (fun v : Fin m → Fin d → ℝ=>
      (cappedRidgeResidual v lam^4).trace/r^4) := by
    apply Filter.Eventually.of_forall
    intro v
    exact div_nonneg (by simpa only [show 2*2=4 by decide] using
      trace_pow_two_mul_nonneg (cappedRidgeResidual_isSymm v lam) 2) (pow_nonneg hr.le _)
  calc
    _≤ ENNReal.ofReal (∫v : Fin m → Fin d → ℝ,
      (cappedRidgeResidual v lam^4).trace/r^4 ∂gaussianSample d m) :=
      (hint.div_const _).measure_le_integral hpos (fun v hv=>by
        apply (le_div_iff₀ (pow_pos hr 4)).mpr
        have hh:=pow_lt_trace_of_not_QFBound (cappedRidgeResidual_isSymm v lam)
          hr.le (by norm_num : 0<(2 : ℕ)) hv
        simpa only [show 2*2=4 by decide,one_mul] using hh.le)
    _=_ := by rw [integral_div]

end EllipsoidFitting.Graph.RemainingScaffold
