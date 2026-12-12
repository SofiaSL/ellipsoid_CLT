import proof.common
import graph.offdiag.schur.full_error_lift_energy
import graph.projected.identity_source_feedback_probability
import graph.coarse.completion
import graph.positive.rank_one_inverse_error
import graph.offdiag.inverse_projection_energy
import graph.offdiag.lift
import proof.ridge.projection

/-!
# Rotational control of the actual seed diagonal

This opt-in support module proves the deterministic inverse bounds and
Gaussian rotation estimates used for the joint seed diagonal. The gate is
stated in terms of the actual matrix's Frobenius energy and trace. It is
measurable and invariant under coordinate rotations; it does not assume
that the target coordinate bound already holds. No ungated inverse moment
or sharp trace-free Gram window probability is needed.
-/

open Matrix Polynomial MeasureTheory Filter Topology Asymptotics ProbabilityTheory WithLp
open scoped Classical BigOperators Matrix.Norms.L2Operator ENNReal
namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation
open CompressedLiftGram GramRankOne ProjectedIdentityRotation

variable {d s : ℕ}

theorem scaffold_eta_eq_centered_mulVec (hd : d≠0) (v : Fin s → Fin d → ℝ) :
    eta v=centeredSquareCoordinates v *ᵥ (1 : Fin d → ℝ) := by
  have h:=sampleNormVector_eq_one_add_centered_mulVec hd v
  ext i
  have hi:=congrFun h i
  simp only [sampleNormVector,Pi.add_apply,Pi.one_apply] at hi
  linarith only [hi]

theorem scaffold_eta_energy_le_of_h2 (hd : d≠0) (v : Fin s → Fin d → ℝ)
    (hH : ‖H2Covariance.h2Gram v‖≤2) :
    eta v ⬝ᵥ eta v≤2*(d : ℝ) := by
  let A:=centeredSquareCoordinates v
  have ht : Aᴴ=Aᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,star_trivial]
  have hn : ‖A‖^2≤2 := by
    have hg:=Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [ht] at hg
    calc
      _=‖Aᵀ*A‖ := by simpa only [pow_two] using hg.symm
      _≤2 := hH
  rw [scaffold_eta_eq_centered_mulVec hd]
  have hh:=rectangular_mulVec_energy_le_l2_opNorm A (1 : Fin d → ℝ)
  have ho : (1 : Fin d → ℝ) ⬝ᵥ (1 : Fin d → ℝ)=(d : ℝ) := by simp [dotProduct]
  rw [ho] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg d))

theorem scaffold_eta_energy_failure_le :
    ∀ᶠ d : ℕ in atTop,∀ (s : ℕ) (γ : ℝ),
      2*((s : ℝ)/(d : ℝ)^2)=γ → 0≤γ → γ≤3/4 →
      gaussianSample d s {v | 2*(d : ℝ)< eta v ⬝ᵥ eta v}≤
        ENNReal.ofReal (1/(16*(d : ℝ)^2)) := by
  filter_upwards [H2Covariance.eventually_h2Gram_norm_failure_le,
    eventually_ge_atTop (1 : ℕ)] with d hH hd s γ hcal hγ0 hγ1
  apply (measure_mono ?_).trans (hH s γ hcal hγ0 hγ1)
  intro v hv
  change 2<‖H2Covariance.h2Gram v‖
  by_contra hn
  exact (not_lt_of_ge (scaffold_eta_energy_le_of_h2 (by omega) v (le_of_not_gt hn))) hv

theorem scaffold_eta_rotate (U : Rotation d) (v : Fin s → Fin d → ℝ) :
    eta (rotateSample U v)=eta v := by
  unfold eta
  rw [show (1 : Mat d)=conjugate U (1 : Mat d) from (conjugate_one U).symm]
  rw [constraintMap_rotate]
  rw [conjugate_one]

theorem scaffold_calR_rotate (U : Rotation d) (v : Fin s → Fin d → ℝ) :
    calR (rotateSample U v)=conjugate U (calR v) := by
  simp only [calR,gramMatrix_rotate,scaffold_eta_rotate,liftMap_rotate]

theorem scaffold_eta_energy_rotate (U : Rotation d) (v : Fin s → Fin d → ℝ) :
    eta (rotateSample U v) ⬝ᵥ eta (rotateSample U v)=eta v ⬝ᵥ eta v := by
  rw [scaffold_eta_rotate]

@[fun_prop] theorem scaffold_measurable_eta_entry (i : Fin s) :
    Measurable (fun v : Fin s → Fin d → ℝ=>eta v i) := by
  have he : (fun v : Fin s → Fin d → ℝ=>eta v i)=
      (fun v=>v i ⬝ᵥ v i-1) := by
    funext v
    simp only [eta,Pi.sub_apply,Pi.one_apply,constraintMap_apply,Matrix.one_mulVec]
  rw [he]
  unfold dotProduct
  exact (Finset.measurable_sum _ (fun j _=>
    (measurable_pi_apply j |>.comp (measurable_pi_apply i)).mul
      (measurable_pi_apply j |>.comp (measurable_pi_apply i)))).sub_const 1

@[fun_prop] theorem scaffold_measurable_eta_energy :
    Measurable (fun v : Fin s → Fin d → ℝ=>eta v ⬝ᵥ eta v) := by
  unfold dotProduct
  exact Finset.measurable_sum _ (fun i _=>
    (scaffold_measurable_eta_entry i).mul (scaffold_measurable_eta_entry i))

theorem scaffold_measurableSet_eta_energy_good :
    MeasurableSet {v : Fin s → Fin d → ℝ | eta v ⬝ᵥ eta v≤2*(d : ℝ)} :=
  measurableSet_le scaffold_measurable_eta_energy measurable_const

open Quantitative ProperRecursion GramRankOne MPInverse CompressedLiftGram

private theorem seedBounds_qfBound_of_norm {n : ℕ} {M : Mat n} {B : ℝ}
    (hM : M.IsSymm) (hB : ‖M‖≤ B) : QFBound M B := by
  by_cases hn : n=0
  · subst n
    refine ⟨hM,?_⟩
    intro x
    simp
  let : Nonempty (Fin n):=Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have hsa : IsSelfAdjoint M := (isHermitian_iff_isSymm.mpr hM).isSelfAdjoint
  have h : QFBound (cfc (id : ℝ→ℝ) M) B :=
    QFBound_cfc hM fun x hx=>by
      simpa only [id_eq,Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hx).trans hB
  simpa only [cfc_id ℝ M hsa] using h

private theorem traceFreeGram_lower_of_window {d m : ℕ}
    (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    LoewnerLB (traceFreeGram v) (1/100) := by
  let R:=2*Real.sqrt γ*(1001/1000 : ℝ)
  have hR : 0≤ R := by dsimp [R];positivity
  have hgap : (1/100 : ℝ)≤1+γ-R :=
    mp_window_lower_bound hγ hγ1 (by
      rw [show 1+γ-R-(1+γ) = -R by ring,abs_neg,abs_of_nonneg hR])
  refine ⟨traceFreeGram_isSymm v,fun x=>?_⟩
  have hquad : -(R*(x ⬝ᵥx))≤ x ⬝ᵥ((traceFreeGram v-(1+γ) • (1 : Mat m))*ᵥx) :=
    (abs_le.mp (hB.2 x)).1
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul] at hquad
  have hx : 0≤ x ⬝ᵥx := by simpa using dotProduct_star_self_nonneg x
  have hh:=mul_le_mul_of_nonneg_right hgap hx
  nlinarith only [hquad,hh]

/-- On the rough trace-free Gram window the inverse has norm at most 100,
and the row fluctuation bound gives a dimension-linear energy bound. -/
theorem seed_calR_energy_le {d m : ℕ} (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (he : eta v ⬝ᵥ eta v ≤ 2*(d : ℝ)) :
    frobInner (calR v) (calR v) ≤ 200*(d : ℝ) := by
  have hMlower:=ridge_fullGram_loewnerLB_of_traceFree_window hd v hγ hγ1 hB
  have hM : IsUnit (gramMatrix v).det := isUnit_det_of_LoewnerLB hMlower (by norm_num)
  have hMinv : ‖(gramMatrix v)⁻¹‖≤100 := by
    simpa using norm_inverse_le_of_LoewnerLB hMlower (by norm_num)
  have hEf : frobInner (calR v) (calR v) =
      eta v ⬝ᵥ((gramMatrix v)⁻¹*ᵥeta v) := by
    change frobInner (calR v) (liftMap v ((gramMatrix v)⁻¹*ᵥeta v))=_
    rw [frobInner_liftMap_right,constraintMap_calR v hM]
  rw [hEf]
  have hh:=(seedBounds_qfBound_of_norm (gramMatrix_isSymm v).inv hMinv).2 (eta v)
  exact (le_abs_self _).trans (hh.trans (by linarith only [he]))

theorem seed_calR_energy_trace_bounds {d m : ℕ} (hd : 128≤ d)
    (hm : (d : ℝ)^2/8≤(m : ℝ)) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (he : eta v ⬝ᵥeta v≤2*(d : ℝ)) :
    frobInner (calR v) (calR v)≤(10^12 : ℝ)*(d : ℝ) ∧
      ((calR v).trace)^2≤(10^12 : ℝ)*(d : ℝ) := by
  have hdpos : 0< d := by omega
  have hdR : (0 : ℝ)< d := by exact_mod_cast hdpos
  have hd128 : (128 : ℝ)≤ d := by exact_mod_cast hd
  have hE := seed_calR_energy_le hdpos.ne' v hγ hγ1 hB he
  refine ⟨hE.trans (by nlinarith only [hdR.le]),?_⟩
  let u:=sampleNormVector v
  let T:=(traceFreeGram v)⁻¹
  let q:=u ⬝ᵥu
  let s:=u ⬝ᵥ(T*ᵥu)
  let D:=1+(d : ℝ)⁻¹*s
  let n:=u ⬝ᵥ(T*ᵥeta v)
  have hq0 : 0≤ q := by simpa [q] using dotProduct_star_self_nonneg u
  have he0 : 0≤ eta v ⬝ᵥeta v := by simpa using dotProduct_star_self_nonneg (eta v)
  have hm8 : 8*(d : ℝ)≤(m : ℝ) := by nlinarith only [hm,hd128]
  have hsum : (m : ℝ)≤2*q+2*(eta v ⬝ᵥeta v) := by
    have hp (i : Fin m) : (1 : ℝ)≤2*(u i)^2+2*(eta v i)^2 := by
      have hu : u i=1+eta v i := rfl
      nlinarith only [sq_nonneg (u i+eta v i),hu]
    have hh:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin m)))=>hp i)
    simpa only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,pow_two,dotProduct,q] using hh
  have hq : (m : ℝ)/4≤ q := by nlinarith only [hsum,he,hm8]
  have hdq : (d : ℝ)^2≤32*q := by nlinarith only [hm,hq]
  have hqpos : 0< q := by nlinarith only [hdq,sq_pos_of_pos hdR]
  have hs : q/4≤ s := by
    have hh:=(inverse_loewnerLB_of_mp_window hγ hγ1 hB).2 u
    change (1/4 : ℝ)*q≤ s at hh
    linarith only [hh]
  have hspos : 0< s := by linarith only [hs,hqpos]
  have hDpos : 0< D := by dsimp only [D];positivity
  have hDd : D*(d : ℝ)=(d : ℝ)+s := by dsimp only [D];field_simp
  have hqD : q≤4*(d : ℝ)*D := by nlinarith only [hs,hDd,hdR.le]
  have hqDsq : q^2≤16*(d : ℝ)^2*D^2 := by
    have hh:=(sq_le_sq₀ hq0 (by positivity : 0≤4*(d : ℝ)*D)).mpr hqD
    nlinarith only [hh]
  have hqDnorm : q≤512*D^2 := by
    have hh:=mul_le_mul_of_nonneg_right hdq (sq_nonneg D)
    have hc : q*q≤ q*(512*D^2) := by nlinarith only [hqDsq,hh]
    exact le_of_mul_le_mul_left hc hqpos
  have hT : ‖T‖≤100 := norm_inverse_le_of_mp_window hγ hγ1 hB
  have hn : n^2≤10000*q*(eta v ⬝ᵥeta v) := by
    have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      u (T*ᵥeta v)
    have hc : n^2≤ q*((T*ᵥeta v) ⬝ᵥ(T*ᵥeta v)) := by
      simpa only [n,q,dotProduct,pow_two] using hcs
    have hh:=dotProduct_mulVec_self_le_l2_opNorm T (eta v)
    have ht2 : ‖T‖^2≤10000 := by nlinarith only [hT,norm_nonneg T]
    have ht:=mul_le_mul_of_nonneg_right ht2 he0
    have hmul:=mul_le_mul_of_nonneg_left (hh.trans ht) hq0
    exact hc.trans (hmul.trans_eq (by ring))
  have htrace : (calR v).trace*D=n := by
    have hInv:=(gramMatrix_inv_eq_rankOne_of_mp_window hdpos.ne' v hγ hγ1 hB).2
    have ht : (calR v).trace=u ⬝ᵥ((gramMatrix v)⁻¹*ᵥeta v) := by
      rw [←frobInner_one_left]
      change frobInner (1 : Mat d) (liftMap v ((gramMatrix v)⁻¹*ᵥeta v))=_
      rw [frobInner_liftMap_right,←sampleNormVector_eq_constraint_one]
    rw [ht,hInv]
    change (u ⬝ᵥ((T-((d : ℝ)⁻¹/D) • (T*vecMulVec u u*T))*ᵥeta v))*D=n
    simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,←Matrix.mulVec_mulVec,Matrix.vecMulVec_mulVec,
      op_smul_eq_smul,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
    change (n-((d : ℝ)⁻¹/D)*(n*s))*D=n
    have hD : D=1+(d : ℝ)⁻¹*s := rfl
    field_simp [hDpos.ne']
    have hdn:=congrArg (fun x : ℝ=>n*x) hDd
    nlinarith only [hdn]
  have hnupper : n^2≤10240000*(d : ℝ)*D^2 := by
    have h1:=mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ)≤10000*q)
    have h2:=mul_le_mul_of_nonneg_right hqDnorm (by positivity : (0 : ℝ)≤20000*(d : ℝ))
    nlinarith only [hn,h1,h2]
  have htraceSq : (calR v).trace^2≤10240000*(d : ℝ) := by
    have hh : (calR v).trace^2*D^2≤(10240000*(d : ℝ))*D^2 := by
      rw [←mul_pow,htrace]
      exact hnupper
    exact le_of_mul_le_mul_right hh (sq_pos_of_pos hDpos)
  exact htraceSq.trans (by nlinarith only [hdR.le])

open GaussianQuadratic ProjectedIdentityRotation

/-- Gaussian probe averaging gives a dimension factor for any measurable,
uniformly Frobenius-bounded, traceless symmetric matrix which transforms
by conjugation under rotations of the Gaussian sample. -/
theorem scaffold_rotation_diagonal_moment_le {d m : ℕ}
    (F : (Fin m → Fin d → ℝ) → Mat d)
    (hmeas : ∀ a b,Measurable (fun v=>F v a b))
    (hsymm : ∀ v,(F v).IsSymm) (htrace : ∀ v,(F v).trace=0)
    (hrot : ∀ (U : Rotation d) v,F (rotateSample U v)=conjugate U (F v))
    {B : ℝ} (hB : 0 ≤ B) (hFrob : ∀ v,frobInner (F v) (F v) ≤ B)
    (a : Fin d) (q : ℕ) :
    (∫v : Fin m → Fin d → ℝ,(F v a a)^(2*q) ∂gaussianSample d m) ≤
      (((4*(q : ℝ))^2*B)/(d : ℝ)^2)^q := by
  let Q : (Fin m → Fin d → ℝ) → (Fin d → ℝ) → ℝ:=
    fun v z=>z ⬝ᵥ(F v *ᵥ z)
  have hQbound (v : Fin m → Fin d → ℝ) (z : Fin d → ℝ) :
      |Q v z| ≤ Real.sqrt B*(z ⬝ᵥ z) := by
    exact (CompressedLiftGram.QFBound_of_frobInner_self_le (hsymm v)
      (Real.sqrt_nonneg B) (by simpa only [Real.sq_sqrt hB] using hFrob v)).2 z
  have hQmeas : Measurable (fun x : (Fin m → Fin d → ℝ) × (Fin d → ℝ)=>
      Q x.1 x.2) := by
    dsimp only [Q]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.measurable_fun_sum
    intro i _
    apply Measurable.fun_mul
    · fun_prop
    · apply Finset.measurable_fun_sum
      intro j _
      exact ((hmeas i j).comp measurable_fst).fun_mul (by fun_prop)
  have hQjoint (k : ℕ) : Integrable
      (fun x : (Fin m → Fin d → ℝ) × (Fin d → ℝ)=>(Q x.1 x.2)^k)
      ((gaussianSample d m).prod (standardGaussian d)) := by
    have hg := (integrable_const ((Real.sqrt B)^k) :
      Integrable (fun _ : Fin m → Fin d → ℝ=>(Real.sqrt B)^k)
        (gaussianSample d m)).mul_prod
          (integrable_probe_squaredNorm_pow (d := d) k)
    apply hg.mono' (hQmeas.pow_const k).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x=>by
      simpa only [Real.norm_eq_abs,abs_pow,mul_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hQbound x.1 x.2) k
  have hQrotate (U : Rotation d) (v : Fin m → Fin d → ℝ) (z : Fin d → ℝ) :
      Q (rotateSample U v) (rotatePoint U z)=Q v z := by
    simp only [Q,hrot,conjugate_mulVec_rotatePoint,rotatePoint_dotProduct]
  have hIntegralRotate (U : Rotation d) (z : Fin d → ℝ) (k : ℕ) :
      (∫v : Fin m → Fin d → ℝ,(Q v (rotatePoint U z))^k ∂gaussianSample d m)=
        ∫v : Fin m → Fin d → ℝ,(Q v z)^k ∂gaussianSample d m := by
    calc
      _ = ∫v : Fin m → Fin d → ℝ,
          (Q (rotateSample U v) (rotatePoint U z))^k ∂gaussianSample d m :=
        (integral_rotateSample U (fun v=>(Q v (rotatePoint U z))^k)).symm
      _ = _ := by simp only [hQrotate]
  have hQsmul (v : Fin m → Fin d → ℝ) (z : Fin d → ℝ) (r : ℝ) :
      Q v (r • z)=r^2*Q v z := by
    simp only [Q,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    ring
  have hQsingle (v : Fin m → Fin d → ℝ) :
      Q v (Pi.single a (1 : ℝ))=F v a a := by
    simp [Q,Matrix.mulVec,dotProduct,Pi.single_apply]
  have hRadial (z : Fin d → ℝ) :
      (∫v : Fin m → Fin d → ℝ,(Q v z)^(2*q) ∂gaussianSample d m)=
        (z ⬝ᵥ z)^(2*q)*
          ∫v : Fin m → Fin d → ℝ,(F v a a)^(2*q) ∂gaussianSample d m := by
    let r : ℝ:=‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖
    obtain ⟨U,hU⟩:=exists_rotation_radial_coordinate a z
    have hr : r^2=z ⬝ᵥ z := by
      change ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖^2=_
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct,pow_two]
    calc
      _ = ∫v : Fin m → Fin d → ℝ,
          (Q v (r • Pi.single a (1 : ℝ)))^(2*q) ∂gaussianSample d m := by
        rw [←hU]
        exact hIntegralRotate U _ _
      _ = _ := by simp only [hQsmul,hQsingle,mul_pow,hr,integral_const_mul]
  have hGaussian (v : Fin m → Fin d → ℝ) :
      (∫z : Fin d → ℝ,(Q v z)^(2*q) ∂standardGaussian d) ≤
        (4*(q : ℝ))^(2*q)*B^q := by
    have h:=integral_abs_centeredQuadratic_pow_even_le (F v) (hsymm v) q
    have h' : (∫z : Fin d → ℝ,(Q v z)^(2*q) ∂standardGaussian d) ≤
        (4*(q : ℝ))^(2*q)*(frobInner (F v) (F v))^q := by
      simpa only [centeredQuadratic,htrace v,sub_zero,pow_mul,sq_abs,Q] using h
    exact h'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (frobInner_self_nonneg _) (hFrob v) q)
      (pow_nonneg (by positivity) _))
  let D : ℝ:=∫v : Fin m → Fin d → ℝ,(F v a a)^(2*q) ∂gaussianSample d m
  let R : ℝ:=∫z : Fin d → ℝ,(z ⬝ᵥ z)^(2*q) ∂standardGaussian d
  have hD : 0 ≤ D := integral_nonneg fun v=>by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hd : (0 : ℝ)< d := by exact_mod_cast Fin.pos a
  have hJ:=dimension_pow_le_integral_probe_squaredNorm_pow (d := d) (2*q)
  have hJoint:=hQjoint (2*q)
  have heq : (∫v : Fin m → Fin d → ℝ,
      (∫z : Fin d → ℝ,(Q v z)^(2*q) ∂standardGaussian d) ∂gaussianSample d m)=R*D := by
    rw [integral_integral_swap hJoint]
    simp only [hRadial,integral_mul_const]
    rfl
  have hupper : R*D ≤ (4*(q : ℝ))^(2*q)*B^q := by
    rw [←heq]
    calc
      _ ≤ ∫_v : Fin m → Fin d → ℝ,(4*(q : ℝ))^(2*q)*B^q ∂gaussianSample d m :=
        integral_mono hJoint.integral_prod_left (integrable_const _) hGaussian
      _ = _ := by simp
  have hDiv : D ≤ ((4*(q : ℝ))^(2*q)*B^q)/(d : ℝ)^(2*q) := by
    apply (le_div_iff₀ (pow_pos hd _)).mpr
    calc
      D*(d : ℝ)^(2*q)=(d : ℝ)^(2*q)*D := mul_comm _ _
      _ ≤ R*D := mul_le_mul_of_nonneg_right hJ hD
      _ ≤ _ := hupper
  calc
    _ ≤ ((4*(q : ℝ))^(2*q)*B^q)/(d : ℝ)^(2*q) := hDiv
    _ = (((4*(q : ℝ))^2*B)/(d : ℝ)^2)^q := by
      simp only [div_pow,mul_pow,pow_mul]

/-- Finite coordinate union and even-moment Markov for the same actual
rotation-equivariant matrix. The radius is sixteen times q*sqrt(B)/d. -/
theorem scaffold_rotation_diagonal_failure_le {d m : ℕ}
    (hd : 0 < d) (F : (Fin m → Fin d → ℝ) → Mat d)
    (hmeas : ∀ a b,Measurable (fun v=>F v a b))
    (hsymm : ∀ v,(F v).IsSymm) (htrace : ∀ v,(F v).trace=0)
    (hrot : ∀ (U : Rotation d) v,F (rotateSample U v)=conjugate U (F v))
    {B : ℝ} (hB : 0 < B) (hFrob : ∀ v,frobInner (F v) (F v) ≤ B)
    (q : ℕ) (hq : 0 < q) :
    gaussianSample d m {v | ∃ a : Fin d,
      16*(q : ℝ)*Real.sqrt B/(d : ℝ) < |F v a a|} ≤
      ENNReal.ofReal ((d : ℝ)/4^(2*q)) := by
  let R : ℝ:=4*(q : ℝ)*Real.sqrt B/(d : ℝ)
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  have hqR : (0 : ℝ)< q := by exact_mod_cast hq
  have hR : 0 < R := by dsimp only [R]; positivity
  have hden : 0 < (4*R)^(2*q) := pow_pos (by positivity) _
  have hEntry (v : Fin m → Fin d → ℝ) (a : Fin d) : |F v a a| ≤ Real.sqrt B := by
    have h := (CompressedLiftGram.QFBound_of_frobInner_self_le (hsymm v)
      (Real.sqrt_nonneg B) (by simpa only [Real.sq_sqrt hB.le] using hFrob v)).2
      (Pi.single a (1 : ℝ))
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using h
  have hInt (a : Fin d) : Integrable (fun v : Fin m → Fin d → ℝ=>(F v a a)^(2*q))
      (gaussianSample d m) := by
    apply (integrable_const ((Real.sqrt B)^(2*q))).mono'
      ((hmeas a a).pow_const (2*q)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v=>by
      simpa only [Real.norm_eq_abs,abs_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hEntry v a) (2*q)
  have hMoment (a : Fin d) :
      (∫v : Fin m → Fin d → ℝ,(F v a a)^(2*q) ∂gaussianSample d m) ≤ R^(2*q) := by
    have h:=scaffold_rotation_diagonal_moment_le F hmeas hsymm htrace hrot hB.le hFrob a q
    have hR2 : R^2=((4*(q : ℝ))^2*B)/(d : ℝ)^2 := by
      dsimp only [R]
      rw [div_pow,mul_pow,Real.sq_sqrt hB.le]
    have hPower : R^(2*q)=(((4*(q : ℝ))^2*B)/(d : ℝ)^2)^q := by
      rw [pow_mul,hR2]
    exact h.trans_eq hPower.symm
  have hOne (a : Fin d) : gaussianSample d m {v | 4*R < |F v a a|} ≤
      ENNReal.ofReal ((1 : ℝ)/4^(2*q)) := by
    have hEven (x : ℝ) : |x|^(2*q)=x^(2*q) := by
      rw [pow_mul,pow_mul,sq_abs]
    have hsub (v : Fin m → Fin d → ℝ) (hv : 4*R < |F v a a|) :
        1 ≤ (F v a a)^(2*q)/(4*R)^(2*q) := by
      apply (le_div_iff₀ hden).mpr
      simpa only [one_mul,hEven] using
        pow_le_pow_left₀ (by positivity : (0 : ℝ)≤4*R) hv.le (2*q)
    calc
      _ ≤ ENNReal.ofReal (∫v : Fin m → Fin d → ℝ,
          (F v a a)^(2*q)/(4*R)^(2*q) ∂gaussianSample d m) :=
        ((hInt a).div_const _).measure_le_integral
          (Filter.Eventually.of_forall (fun v=>div_nonneg
            (by rw [pow_mul]; positivity) hden.le)) hsub
      _ ≤ ENNReal.ofReal (R^(2*q)/(4*R)^(2*q)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_div]
        exact div_le_div_of_nonneg_right (hMoment a) hden.le
      _ = _ := by
        congr 1
        rw [mul_pow]
        field_simp [pow_ne_zero (2*q) hR.ne']
  have hThreshold : 16*(q : ℝ)*Real.sqrt B/(d : ℝ)=4*R := by dsimp [R]; ring
  rw [hThreshold]
  calc
    _ = gaussianSample d m (⋃a : Fin d,{v | 4*R < |F v a a|}) := by
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    _ ≤ ∑a : Fin d,gaussianSample d m {v | 4*R < |F v a a|} :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑_a : Fin d,ENNReal.ofReal ((1 : ℝ)/4^(2*q)) :=
      Finset.sum_le_sum (fun a _=>hOne a)
    _ = ENNReal.ofReal ((d : ℝ)*((1 : ℝ)/4^(2*q))) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg d),ENNReal.ofReal_natCast]
    _ = _ := by congr 1; ring

def scaffoldSeedDiagonalGood (B : ℝ) (v : Fin s → Fin d → ℝ) : Prop :=
  frobInner (calR v) (calR v)≤ B*(d : ℝ) ∧ ((calR v).trace)^2≤ B*(d : ℝ)

noncomputable def scaffoldTruncatedSeed (B : ℝ) (v : Fin s → Fin d → ℝ) : Mat d :=
  if scaffoldSeedDiagonalGood B v then
    calR v-((calR v).trace/(d : ℝ)) • (1 : Mat d) else 0

theorem scaffoldSeedDiagonalGood_rotate (B : ℝ) (U : Rotation d)
    (v : Fin s → Fin d → ℝ) :
    scaffoldSeedDiagonalGood B (rotateSample U v) ↔ scaffoldSeedDiagonalGood B v := by
  simp only [scaffoldSeedDiagonalGood,scaffold_calR_rotate,frobInner_conjugate,trace_conjugate]

theorem scaffoldTruncatedSeed_rotate (B : ℝ) (U : Rotation d)
    (v : Fin s → Fin d → ℝ) :
    scaffoldTruncatedSeed B (rotateSample U v)=conjugate U (scaffoldTruncatedSeed B v) := by
  by_cases hg : scaffoldSeedDiagonalGood B v
  · simp only [scaffoldTruncatedSeed,scaffoldSeedDiagonalGood_rotate,hg,ite_eq_left,
      scaffold_calR_rotate,trace_conjugate,conjugate_sub,conjugate_smul,conjugate_one]
  · have hr : ¬scaffoldSeedDiagonalGood B (rotateSample U v) :=
      fun h=>hg ((scaffoldSeedDiagonalGood_rotate B U v).mp h)
    simp only [scaffoldTruncatedSeed,ite_eq_right hr,ite_eq_right hg,conjugate_zero]

theorem scaffoldTruncatedSeed_isSymm (B : ℝ) (v : Fin s → Fin d → ℝ) :
    (scaffoldTruncatedSeed B v).IsSymm := by
  by_cases hg : scaffoldSeedDiagonalGood B v
  · simp only [scaffoldTruncatedSeed,ite_eq_left hg]
    exact (calR_isSymm v).sub (Matrix.isSymm_one.smul _)
  · simp only [scaffoldTruncatedSeed,ite_eq_right hg]
    exact Matrix.isSymm_zero

theorem scaffoldTruncatedSeed_trace (B : ℝ) (v : Fin s → Fin d → ℝ) :
    (scaffoldTruncatedSeed B v).trace=0 := by
  by_cases hg : scaffoldSeedDiagonalGood B v
  · rw [scaffoldTruncatedSeed,ite_eq_left hg,Matrix.trace_sub,Matrix.trace_smul,
      Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
    by_cases hd : d=0
    · subst d
      simp only [Matrix.trace,Fin.sum_univ_zero,Nat.cast_zero,div_zero,mul_zero,sub_self]
    · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd),sub_self]
  · rw [scaffoldTruncatedSeed,ite_eq_right hg,Matrix.trace_zero]

theorem scaffoldTruncatedSeed_frob_le {B : ℝ} (hB : 0≤ B) (v : Fin s → Fin d → ℝ) :
    frobInner (scaffoldTruncatedSeed B v) (scaffoldTruncatedSeed B v)≤ B*(d : ℝ) := by
  by_cases hg : scaffoldSeedDiagonalGood B v
  · rw [scaffoldTruncatedSeed,ite_eq_left hg]
    exact (frobInner_remove_trace_le (calR v)).trans hg.1
  · rw [scaffoldTruncatedSeed,ite_eq_right hg,frobInner_zero_left]
    positivity

@[fun_prop] theorem scaffold_measurable_calR_trace :
    Measurable (fun v : Fin s → Fin d → ℝ=>(calR v).trace) := by
  simp only [Matrix.trace,Matrix.diag]
  exact Finset.measurable_fun_sum _ (fun a _=>measurable_calR_entry a a)

@[fun_prop] theorem scaffold_measurable_calR_frob :
    Measurable (fun v : Fin s → Fin d → ℝ=>frobInner (calR v) (calR v)) := by
  simp only [frobInner_eq_sum]
  exact Finset.measurable_fun_sum _ (fun a _=>Finset.measurable_fun_sum _
    (fun b _=>(measurable_calR_entry a b).fun_mul (measurable_calR_entry a b)))

theorem scaffold_measurableSet_seedDiagonalGood (B : ℝ) :
    MeasurableSet {v : Fin s → Fin d → ℝ | scaffoldSeedDiagonalGood B v} := by
  exact (measurableSet_le scaffold_measurable_calR_frob measurable_const).inter
    (measurableSet_le (scaffold_measurable_calR_trace.pow_const 2) measurable_const)

@[fun_prop] theorem scaffold_measurable_truncatedSeed_entry (B : ℝ) (a b : Fin d) :
    Measurable (fun v : Fin s → Fin d → ℝ=>scaffoldTruncatedSeed B v a b) := by
  have h : Measurable (fun v : Fin s → Fin d → ℝ=>if scaffoldSeedDiagonalGood B v
      then calR v a b-((calR v).trace/(d : ℝ))*(1 : Mat d) a b else (0 : ℝ)) :=
    Measurable.ite (scaffold_measurableSet_seedDiagonalGood B)
      ((measurable_calR_entry a b).fun_sub
        ((scaffold_measurable_calR_trace.div_const (d : ℝ)).fun_mul measurable_const))
      measurable_const
  convert h using 1
  funext v
  by_cases hg : scaffoldSeedDiagonalGood B v
  · simp only [scaffoldTruncatedSeed,ite_eq_left hg,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul]
  · simp only [scaffoldTruncatedSeed,ite_eq_right hg,Matrix.zero_apply]

theorem scaffold_calR_diagonal_le_truncated {B : ℝ} (v : Fin s → Fin d → ℝ)
    (hg : scaffoldSeedDiagonalGood B v) (hd : 0< d) (a : Fin d) :
    |calR v a a|≤|scaffoldTruncatedSeed B v a a|+Real.sqrt (B*(d : ℝ))/(d : ℝ) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  have hBd : 0≤ B*(d : ℝ) := le_trans (sq_nonneg _) hg.2
  have ht : |(calR v).trace|≤ Real.sqrt (B*(d : ℝ)) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    simpa only [sq_abs,Real.sq_sqrt hBd] using hg.2
  have he : calR v a a=scaffoldTruncatedSeed B v a a+(calR v).trace/(d : ℝ) := by
    simp only [scaffoldTruncatedSeed,ite_eq_left hg,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.one_apply_eq,mul_one,sub_add_cancel]
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  rw [abs_div,abs_of_pos hdR]
  exact div_le_div_of_nonneg_right ht hdR.le

open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation

/-- A coordinate bound controls exactly the diagonal matrix. -/
theorem scaffold_diagPart_qfBound_of_entries {d : ℕ} (X : Mat d) {r : ℝ}
    (h : ∀i,|X i i|≤ r) : QFBound (diagPart X) r := by
  refine ⟨Matrix.isSymm_diagonal _,fun x=>?_⟩
  simp only [diagPart,Matrix.mulVec_diagonal,dotProduct]
  calc
    _ ≤ ∑i,|x i*(X i i*x i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑i,|X i i| * (x i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show x i*(X i i*x i)=X i i*(x i)^2 by ring,abs_mul,
        show |(x i)^2|=(x i)^2 from abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑i,r*(x i)^2 := Finset.sum_le_sum (fun i _=>
      mul_le_mul_of_nonneg_right (h i) (sq_nonneg _))
    _ = _ := by simp only [Finset.mul_sum,pow_two]

/-- The original seed noise already pays a squared trace-order factor. -/
theorem scaffold_seed_noise_lower (d q N : ℕ) :
    (q : ℝ)^2/Real.sqrt (d : ℝ) ≤ rawGraphNoise d q N 0 1 := by
  have hV : (1 : ℝ)≤ rawVertexBudget N 0 := by
    have h : 1≤ rawVertexBudget N 0 := by simp only [rawVertexBudget]; omega
    exact_mod_cast h
  have hA : (1 : ℝ)≤3*rawCoefficientBudget N 1 := by
    unfold rawCoefficientBudget
    have hN : (0 : ℝ)≤ N := Nat.cast_nonneg N
    nlinarith only [hN]
  have hp : (1 : ℝ)≤(3*rawCoefficientBudget N 1)^(3*rawVertexBudget N 0) :=
    one_le_pow₀ hA
  have hqV : (q : ℝ)≤(q : ℝ)*(rawVertexBudget N 0 : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg q) hV
  have hc : (q : ℝ)^2≤ coefficientMomentFactor (rawCoefficientBudget N 1)
      (q : ℝ) (rawVertexBudget N 0) := by
    unfold coefficientMomentFactor
    exact (pow_le_pow_left₀ (Nat.cast_nonneg q) hqV 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) hp)
  have he : (d : ℝ)^(-1/2 : ℝ)=(Real.sqrt (d : ℝ))⁻¹ := by
    rw [show (-1/2 : ℝ)=-(1/2 : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg d),Real.sqrt_eq_rpow]
  unfold rawGraphNoise
  rw [he]
  calc
    _ = (Real.sqrt (d : ℝ))⁻¹*(q : ℝ)^2 := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- All rotation, scalar-trace and inverse-approximation radii fit in the
original seed noise, uniformly over the target cap. -/
theorem scaffold_seed_diagonal_radius_le_noise {d q : ℕ} (hd : 1≤ d) (hq : 1≤ q)
    {B E : ℝ} (hB : 0≤ B) (hE : 0≤ E) (N : ℕ) :
    (16*(q : ℝ)+1)*Real.sqrt (B*(d : ℝ))/(d : ℝ)+E*(d : ℝ)^(-2 : ℝ) ≤
      (17*(B+1)+E)*rawGraphNoise d q N 0 1 := by
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ)< d := by linarith
  have hq1 : (1 : ℝ)≤ q := by exact_mod_cast hq
  have hspos : (0 : ℝ)< Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hsquare:=Real.sq_sqrt hdpos.le
  have hBbound : Real.sqrt B≤ B+1 := by
    nlinarith [Real.sq_sqrt hB,Real.sqrt_nonneg B]
  have hroot : Real.sqrt (B*(d : ℝ))/(d : ℝ)=
      Real.sqrt B/Real.sqrt (d : ℝ) := by
    rw [Real.sqrt_mul hB]
    field_simp
    rw [hsquare]
  have hi : (d : ℝ)^(-2 : ℝ)≤1/Real.sqrt (d : ℝ) := by
    rw [show (-2 : ℝ)=-(2 : ℝ) by norm_num,
      Real.rpow_neg hdpos.le,Real.rpow_two,inv_eq_one_div]
    apply one_div_le_one_div_of_le hspos
    have hs : Real.sqrt (d : ℝ)≤(d : ℝ) := by
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    nlinarith only [hs,hd1]
  have hpoly : (16*(q : ℝ)+1)*Real.sqrt B+E ≤
      (17*(B+1)+E)*(q : ℝ)^2 := by
    have hq2 : (q : ℝ)≤(q : ℝ)^2 := by nlinarith only [hq1]
    have hp:=mul_le_mul_of_nonneg_left hBbound (by positivity : (0 : ℝ)≤16*(q : ℝ)+1)
    have h1:=mul_le_mul_of_nonneg_left hq2 (by positivity : (0 : ℝ)≤17*(B+1))
    have hqB:=mul_le_mul_of_nonneg_right hq1 (by positivity : (0 : ℝ)≤ B+1)
    have heq:=mul_le_mul_of_nonneg_left (one_le_pow₀ hq1 : (1 : ℝ)≤(q : ℝ)^2) hE
    nlinarith only [hp,h1,hqB,heq]
  calc
    _ ≤ (16*(q : ℝ)+1)*Real.sqrt (B*(d : ℝ))/(d : ℝ)+E/Real.sqrt (d : ℝ) :=
      add_le_add le_rfl (by simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left hi hE)
    _ = ((16*(q : ℝ)+1)*Real.sqrt B+E)/Real.sqrt (d : ℝ) := by
      rw [mul_div_assoc,hroot]
      ring
    _ ≤ ((17*(B+1)+E)*(q : ℝ)^2)/Real.sqrt (d : ℝ) :=
      div_le_div_of_nonneg_right hpoly hspos.le
    _ = (17*(B+1)+E)*((q : ℝ)^2/Real.sqrt (d : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaffold_seed_noise_lower d q N) (by positivity)

end EllipsoidFitting.Graph.RemainingScaffold
