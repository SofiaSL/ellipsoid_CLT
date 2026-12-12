import graph.wishart.projection
import graph.offdiag.lift
import graph.offdiag.inverse_projection_energy

/-!
# Projected identity event

This module collects the following parts, each in its own section:

- `projection_frobenius_variance`: Actual mean and variance of the Wishart Frobenius approximation
- `projected_identity_event`: A genuine constant-radius event for the actual projected identity
-/

/-! ## `projection_frobenius_variance` -/

section

/-! # Actual mean and variance of the Wishart Frobenius approximation

The normalized double row sum has its exact mean and centered second moment.
The original eighth Gaussian moment yields a dimension-uniform variance
bound109056/d² at the actual sample scale m≥d²/8.
-/
open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.WishartProjection
variable {d m : ℕ}

noncomputable def rowInnerSum (v : Fin m → Fin d → ℝ) : ℝ:=∑i,∑j,rowInner v i j

 theorem rowInnerSum_isPolyFn : IsPolyFn (rowInnerSum (d:=d) (m:=m)):=
  IsPolyFn.sum _ (fun i _=>IsPolyFn.sum _ (fun j _=>rowInner_isPolyFn i j))

 theorem integral_rowInnerSum (hd : d≠0) :
    (∫v : Fin m → Fin d → ℝ,rowInnerSum v ∂gaussianSample d m)=
      (m : ℝ)*((d : ℝ)^2+(d : ℝ)):=by
  unfold rowInnerSum
  rw [integral_finsetSum]
  · have he (i : Fin m) : (∫v : Fin m → Fin d → ℝ,∑j,rowInner v i j ∂gaussianSample d m)=
        (d : ℝ)^2+(d : ℝ):=by
      rw [integral_finsetSum]
      · simp_rw [integral_rowInner hd]
        simp
      · exact fun j _=>(rowInner_isPolyFn i j).integrable
    simp_rw [he]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · exact fun i _=>integrable_finsetSum _ (fun j _=>(rowInner_isPolyFn i j).integrable)

 theorem integral_rowInnerSum_sq (hd : d≠0) :
    (∫v : Fin m → Fin d → ℝ,(rowInnerSum v)^2 ∂gaussianSample d m)=
      (m : ℝ)^2*((d : ℝ)^2+(d : ℝ))^2+
      4*(m : ℝ)^2*(d : ℝ)*((d : ℝ)+1)+
      (m : ℝ)*(rowFourthMoment d-((d : ℝ)^2+(d : ℝ))^2-
        4*(d : ℝ)*((d : ℝ)+1)):=by
  have he (v : Fin m → Fin d → ℝ) : (rowInnerSum v)^2=
      ∑i : Fin m,∑j : Fin m,∑k : Fin m,∑l : Fin m,rowInner v i j*rowInner v k l:=by
    simp only [rowInnerSum,pow_two,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have hp (i j k l : Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      rowInner v i j*rowInner v k l):=(rowInner_isPolyFn i j).mul (rowInner_isPolyFn k l)
  have hInt : (∫v : Fin m → Fin d → ℝ,(rowInnerSum v)^2 ∂gaussianSample d m)=
      ∑i : Fin m,∑j : Fin m,∑k : Fin m,∑l : Fin m,
        ∫v : Fin m → Fin d → ℝ,rowInner v i j*rowInner v k l ∂gaussianSample d m:=by
    simp_rw [he]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro k _
          exact integral_finsetSum _ (fun l _=>(hp i j k l).integrable)
        · exact fun k _=>integrable_finsetSum _ (fun l _=>(hp i j k l).integrable)
      · exact fun j _=>integrable_finsetSum _ (fun k _=>integrable_finsetSum _
          (fun l _=>(hp i j k l).integrable))
    · exact fun i _=>integrable_finsetSum _ (fun j _=>integrable_finsetSum _
        (fun k _=>integrable_finsetSum _ (fun l _=>(hp i j k l).integrable)))
  rw [hInt]
  simp_rw [integral_rowInner_mul hd,ite_and]
  simp [Finset.sum_add_distrib]
; ring

noncomputable def wishartStatistic (v : Fin m → Fin d → ℝ) : ℝ:=
  (m : ℝ)⁻¹^2*rowInnerSum v

 theorem wishartStatistic_isPolyFn : IsPolyFn (wishartStatistic (d:=d) (m:=m)):=
  rowInnerSum_isPolyFn.smul _

 theorem integral_wishartStatistic (hd : d≠0) (hm : m≠0) :
    (∫v : Fin m → Fin d → ℝ,wishartStatistic v ∂gaussianSample d m)=
      ((d : ℝ)^2+(d : ℝ))/(m : ℝ):=by
  have hm0 : (m : ℝ)≠0:=Nat.cast_ne_zero.mpr hm
  change (∫v : Fin m → Fin d → ℝ,(m : ℝ)⁻¹^2*rowInnerSum v ∂gaussianSample d m)=_
  rw [integral_const_mul,integral_rowInnerSum hd]
  field_simp [hm0]


 theorem integral_wishartStatistic_sq (hd : d≠0) :
    (∫v : Fin m → Fin d → ℝ,(wishartStatistic v)^2 ∂gaussianSample d m)=
      (m : ℝ)⁻¹^4*((m : ℝ)^2*((d : ℝ)^2+(d : ℝ))^2+
      4*(m : ℝ)^2*(d : ℝ)*((d : ℝ)+1)+
      (m : ℝ)*(rowFourthMoment d-((d : ℝ)^2+(d : ℝ))^2-
        4*(d : ℝ)*((d : ℝ)+1))):=by
  have he (v : Fin m → Fin d → ℝ) : (wishartStatistic v)^2=
      (m : ℝ)⁻¹^4*(rowInnerSum v)^2:=by unfold wishartStatistic;ring
  simp_rw [he]
  rw [integral_const_mul,integral_rowInnerSum_sq hd]

 theorem integral_wishartStatistic_centered_sq (hd : d≠0) (hm : m≠0) :
    (∫v : Fin m → Fin d → ℝ,
      (wishartStatistic v-((d : ℝ)^2+(d : ℝ))/(m : ℝ))^2 ∂gaussianSample d m)=
      (m : ℝ)⁻¹^3*(rowFourthMoment d-((d : ℝ)^2+(d : ℝ))^2-
        4*(d : ℝ)*((d : ℝ)+1))+
      4*(m : ℝ)⁻¹^2*(d : ℝ)*((d : ℝ)+1):=by
  have hm0 : (m : ℝ)≠0:=Nat.cast_ne_zero.mpr hm
  let c:=((d : ℝ)^2+(d : ℝ))/(m : ℝ)
  have he (v : Fin m → Fin d → ℝ) : (wishartStatistic v-c)^2=
      (wishartStatistic v)^2+(-2*c)*wishartStatistic v+c^2:=by ring
  change (∫v : Fin m → Fin d → ℝ,(wishartStatistic v-c)^2 ∂gaussianSample d m)=_
  simp_rw [he]
  have hi2 : Integrable (fun v : Fin m → Fin d → ℝ=>(wishartStatistic v)^2)
      (gaussianSample d m):=(wishartStatistic_isPolyFn.pow 2).integrable
  have hil : Integrable (fun v : Fin m → Fin d → ℝ=>(-2*c)*wishartStatistic v)
      (gaussianSample d m):=wishartStatistic_isPolyFn.integrable.const_mul _
  have hic : Integrable (fun _ : Fin m → Fin d → ℝ=>c^2)
      (gaussianSample d m):=integrable_const _
  have hsplit : (∫v : Fin m → Fin d → ℝ,
      (wishartStatistic v)^2+(-2*c)*wishartStatistic v+c^2 ∂gaussianSample d m)=
      (∫v : Fin m → Fin d → ℝ,(wishartStatistic v)^2 ∂gaussianSample d m)+
      (∫v : Fin m → Fin d → ℝ,(-2*c)*wishartStatistic v ∂gaussianSample d m)+
      (∫_v : Fin m → Fin d → ℝ,c^2 ∂gaussianSample d m):=by
    calc
      _=(∫v : Fin m → Fin d → ℝ,
          (wishartStatistic v)^2+(-2*c)*wishartStatistic v ∂gaussianSample d m)+
          (∫_v : Fin m → Fin d → ℝ,c^2 ∂gaussianSample d m):=by
        simpa only [Pi.add_apply] using (integral_add (hi2.add hil) hic)
      _=_:=congrArg (fun z : ℝ=>z+(∫_v : Fin m → Fin d → ℝ,c^2 ∂gaussianSample d m))
        (integral_add hi2 hil)
  rw [hsplit,integral_const_mul,integral_wishartStatistic hd hm,integral_wishartStatistic_sq hd]
  simp only [integral_const,probReal_univ,one_smul]
  dsimp only [c]
  field_simp [hm0]
; ring

 theorem integral_wishartStatistic_le_sixteen (hd : 0< d)
    (hcal : (d : ℝ)^2/8≤(m : ℝ)) :
    (∫v : Fin m → Fin d → ℝ,wishartStatistic v ∂gaussianSample d m)≤16:=by
  have hd1 : (1 : ℝ)≤ d:=by exact_mod_cast hd
  have hmp : (0 : ℝ)<(m : ℝ):=by nlinarith [sq_pos_of_pos (show (0 : ℝ)< d by exact_mod_cast hd)]
  rw [integral_wishartStatistic hd.ne' (by exact_mod_cast hmp.ne')]
  apply (div_le_iff₀ hmp).2
  nlinarith only [hcal,hd1,mul_nonneg (show (0 : ℝ)≤ d by positivity) (sub_nonneg.mpr hd1)]

 theorem integral_wishartStatistic_centered_sq_le (hd : 0< d)
    (hcal : (d : ℝ)^2/8≤(m : ℝ)) :
    (∫v : Fin m → Fin d → ℝ,
      (wishartStatistic v-((d : ℝ)^2+(d : ℝ))/(m : ℝ))^2 ∂gaussianSample d m)≤
      109056/(d : ℝ)^2:=by
  have hdp : (0 : ℝ)< d:=by exact_mod_cast hd
  have hd0 : (d : ℝ)≠0:=hdp.ne'
  have hd1 : (1 : ℝ)≤ d:=by exact_mod_cast hd
  have hmp : (0 : ℝ)<(m : ℝ):=by nlinarith [sq_pos_of_pos hdp]
  have hmi : (m : ℝ)⁻¹≤8*(d : ℝ)⁻¹^2:=by
    have h:=div_le_div_of_nonneg_left (by norm_num : (0 : ℝ)≤1)
      (by positivity : (0 : ℝ)<(d : ℝ)^2/8) hcal
    convert h using 1 <;> field_simp [hd0]
  have hmi2 : (m : ℝ)⁻¹^2≤(8*(d : ℝ)⁻¹^2)^2:=
    pow_le_pow_left₀ (by positivity) hmi 2
  have hmi3 : (m : ℝ)⁻¹^3≤(8*(d : ℝ)⁻¹^2)^3:=
    pow_le_pow_left₀ (by positivity) hmi 3
  rw [integral_wishartStatistic_centered_sq hd.ne' (by exact_mod_cast hmp.ne')]
  calc
    _≤(m : ℝ)⁻¹^3*rowFourthMoment d+
        4*(m : ℝ)⁻¹^2*(d : ℝ)*((d : ℝ)+1):=by
      have hnon : 0≤(m : ℝ)⁻¹^3*(((d : ℝ)^2+(d : ℝ))^2+
          4*(d : ℝ)*((d : ℝ)+1)):=by positivity
      nlinarith only [hnon]
    _≤(m : ℝ)⁻¹^3*(212*(d : ℝ)^4)+8*(m : ℝ)⁻¹^2*(d : ℝ)^2:=by
      have hfour:=mul_le_mul_of_nonneg_left (rowFourthMoment_le hd)
        (show 0≤(m : ℝ)⁻¹^3 by positivity)
      have hdim : (d : ℝ)*((d : ℝ)+1)≤2*(d : ℝ)^2:=by
        nlinarith only [mul_nonneg hdp.le (sub_nonneg.mpr hd1)]
      have hdim':=mul_le_mul_of_nonneg_left hdim (show 0≤4*(m : ℝ)⁻¹^2 by positivity)
      nlinarith only [hfour,hdim']
    _≤(8*(d : ℝ)⁻¹^2)^3*(212*(d : ℝ)^4)+
        8*(8*(d : ℝ)⁻¹^2)^2*(d : ℝ)^2:=by
      have h₃:=mul_le_mul_of_nonneg_right hmi3 (show 0≤212*(d : ℝ)^4 by positivity)
      have h₂:=mul_le_mul_of_nonneg_right hmi2 (show 0≤8*(d : ℝ)^2 by positivity)
      nlinarith only [h₃,h₂]
    _=109056/(d : ℝ)^2:=by field_simp [hd0];ring

end EllipsoidFitting.Graph.WishartProjection

end

/-! ## `projected_identity_event` -/

section

/-! # A genuine constant-radius event for the actual projected identity

The span candidate (d/m)Σvᵢvᵢᵀ gives a Frobenius best approximation to I.
Its actual Gaussian variance yields projected-identity radius64, with only
1/(128d²) additional failure beyond the true offdiagonal MP window.
-/
open MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.WishartProjection
open GramRankOne CompressedLiftGram
variable {d m : ℕ}

noncomputable def wishartError (v : Fin m → Fin d → ℝ) : Mat d:=
  (1 : Mat d)-((d : ℝ)/(m : ℝ)) • liftMap v (1 : Fin m → ℝ)

 theorem wishartError_eq_centeredRow_sum (hm : m≠0) (v : Fin m → Fin d → ℝ) :
    wishartError v=(-(m : ℝ)⁻¹) • ∑i : Fin m,centeredRow v i:=by
  have hm0 : (m : ℝ)≠0:=Nat.cast_ne_zero.mpr hm
  ext a b
  simp only [wishartError,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    liftMap_apply,Pi.one_apply]
  simp only [Matrix.sum_apply]
  simp only [centeredRow,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,smul_eq_mul,one_mul]
  change (1 : Mat d) a b-((d : ℝ)/(m : ℝ))*(∑i : Fin m,v i a*v i b)=
    (-(m : ℝ)⁻¹)*(∑i : Fin m,((d : ℝ)*(v i a*v i b)-(1 : Mat d) a b))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hm0]
  ring

private theorem frob_sum_left {A : Type*} [Fintype A] (f : A → Mat d) (Z : Mat d) :
    frobInner (∑i,f i) Z=∑i,frobInner (f i) Z:=by
  simp only [frobInner_eq_sum,Matrix.sum_apply,Finset.sum_mul]
  calc
    _=∑a : Fin d,∑i : A,∑b : Fin d,f i a b*Z a b:=by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _=_:=by rw [Finset.sum_comm]
private theorem frob_sum_right {A : Type*} [Fintype A] (f : A → Mat d) (Z : Mat d) :
    frobInner Z (∑i,f i)=∑i,frobInner Z (f i):=by
  rw [frobInner_comm,frob_sum_left]
  simp only [frobInner_comm]

 theorem wishartError_frob_eq (hm : m≠0) (v : Fin m → Fin d → ℝ) :
    frobInner (wishartError v) (wishartError v)=wishartStatistic v:=by
  rw [wishartError_eq_centeredRow_sum hm,frobInner_smul_left,frobInner_comm,
    frobInner_smul_left,frob_sum_left]
  simp only [frob_sum_right]
  change (-(m : ℝ)⁻¹)*((-(m : ℝ)⁻¹)*(∑i,∑j,rowInner v i j))=_
  unfold wishartStatistic rowInnerSum
  ring

 theorem frob_projected_identity_le_wishartStatistic (hm : m≠0)
    (v : Fin m → Fin d → ℝ) (hM : IsUnit (gramMatrix v).det) :
    frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d))≤ wishartStatistic v:=by
  have hzero : projPerp v (liftMap v (1 : Fin m → ℝ))=0:=by
    rw [projPerp_apply,projS_liftMap v hM,sub_self]
  have hproj : projPerp v (wishartError v)=projPerp v (1 : Mat d):=by
    rw [wishartError,map_sub,map_smul,hzero,smul_zero,sub_zero]
  have hpy:=frobInner_pythagoras v hM (wishartError v)
  rw [hproj,wishartError_frob_eq hm] at hpy
  have hn:=frobInner_self_nonneg (projS v (wishartError v))
  linarith

 theorem projected_identity_qfBound_of_wishartStatistic (hm : m≠0)
    (v : Fin m → Fin d → ℝ) (hM : IsUnit (gramMatrix v).det)
    (hstat : wishartStatistic v≤4096) : QFBound (projPerp v (1 : Mat d)) 64:=by
  apply QFBound_of_frobInner_self_le
  · rw [projPerp_apply,projS_apply]
    exact (Matrix.isSymm_one).sub (liftMap_isSymm v _)
  · norm_num
  · norm_num only [show (64 : ℝ)^2=4096 by norm_num]
    exact (frob_projected_identity_le_wishartStatistic hm v hM).trans hstat

 theorem wishartStatistic_tail_le (hd : 0< d) (hcal : (d : ℝ)^2/8≤(m : ℝ)) :
    gaussianSample d m {v | 4096< wishartStatistic v}≤
      ENNReal.ofReal (1/(128*(d : ℝ)^2)):=by
  have hdp : (0 : ℝ)< d:=by exact_mod_cast hd
  have hmp : (0 : ℝ)<(m : ℝ):=by nlinarith [sq_pos_of_pos hdp]
  have hm : m≠0:=by exact_mod_cast hmp.ne'
  let c:=((d : ℝ)^2+(d : ℝ))/(m : ℝ)
  have hc : c≤16:=by
    change ((d : ℝ)^2+(d : ℝ))/(m : ℝ)≤16
    rw [←integral_wishartStatistic hd.ne' hm]
    exact integral_wishartStatistic_le_sixteen hd hcal
  have hpoly : IsPolyFn (fun v : Fin m → Fin d → ℝ=>(wishartStatistic v-c)^2):=by
    simpa only [sub_eq_add_neg] using
      (wishartStatistic_isPolyFn.add (IsPolyFn.const (-c))).pow 2
  have hpos : 0≤ᵐ[gaussianSample d m] (fun v : Fin m → Fin d → ℝ=>
      (wishartStatistic v-c)^2/(4080 : ℝ)^2):=
    Filter.Eventually.of_forall (fun v=>div_nonneg (sq_nonneg _) (by norm_num))
  calc
    _≤ ENNReal.ofReal (∫v : Fin m → Fin d → ℝ,
        (wishartStatistic v-c)^2/(4080 : ℝ)^2 ∂gaussianSample d m):=
      (hpoly.integrable.div_const _).measure_le_integral hpos (fun v hv=>by
        change (4096 : ℝ)< wishartStatistic v at hv
        apply (le_div_iff₀ (by norm_num : (0 : ℝ)<(4080 : ℝ)^2)).2
        have hdif : (4080 : ℝ)≤ wishartStatistic v-c:=by linarith
        have hs:=pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤4080) hdif 2
        simpa only [one_mul] using hs)
    _≤ ENNReal.ofReal ((109056/(d : ℝ)^2)/(4080 : ℝ)^2):=by
      rw [integral_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (integral_wishartStatistic_centered_sq_le hd hcal) (by norm_num))
    _≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)):=by
      apply ENNReal.ofReal_le_ofReal
      field_simp [hdp.ne']
      <;>norm_num

 theorem projected_identity_qfBound_of_singular (v : Fin m → Fin d → ℝ)
    (hM : ¬IsUnit (gramMatrix v).det) : QFBound (projPerp v (1 : Mat d)) 1:=by
  rw [projPerp_apply,projS_apply,Matrix.nonsing_inv_apply_not_isUnit _ hM,
    Matrix.zero_mulVec,map_zero,sub_zero]
  refine ⟨Matrix.isSymm_one,fun x=>?_⟩
  have hx : 0≤ x ⬝ᵥx:=by simpa using dotProduct_star_self_nonneg x
  simp only [Matrix.one_mulVec,abs_of_nonneg hx,one_mul,le_refl]

/-- This actual probability bound also covers singular samples: the
specified inverse junk makes their projected identity exactly I. -/
 theorem projected_identity_failure_le_unconditional (hd : 0< d)
    (hcal : (d : ℝ)^2/8≤(m : ℝ)) :
    gaussianSample d m {v | ¬QFBound (projPerp v (1 : Mat d)) 64}≤
      ENNReal.ofReal (1/(128*(d : ℝ)^2)):=by
  have hdp : (0 : ℝ)< d:=by exact_mod_cast hd
  have hm : m≠0:=by
    have hmp : (0 : ℝ)<(m : ℝ):=by nlinarith [sq_pos_of_pos hdp]
    exact_mod_cast hmp.ne'
  have hs : {v : Fin m → Fin d → ℝ | ¬QFBound (projPerp v (1 : Mat d)) 64}⊆
      {v | 4096< wishartStatistic v}:=by
    intro v hv
    by_contra hgt
    have hstat : wishartStatistic v≤4096:=le_of_not_gt hgt
    by_cases hM : IsUnit (gramMatrix v).det
    · exact hv (projected_identity_qfBound_of_wishartStatistic hm v hM hstat)
    · exact hv ((projected_identity_qfBound_of_singular v hM).mono (by norm_num))
  exact (measure_mono hs).trans (wishartStatistic_tail_le hd hcal)

 theorem projected_identity_failure_le (hd : 0< d)
    (hcal : (d : ℝ)^2/8≤(m : ℝ)) {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4) :
    gaussianSample d m {v | ¬QFBound (projPerp v (1 : Mat d)) 64}≤
      gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))}+
      ENNReal.ofReal (1/(128*(d : ℝ)^2)):=by
  have hdp : (0 : ℝ)< d:=by exact_mod_cast hd
  have hm : m≠0:=by
    have hmp : (0 : ℝ)<(m : ℝ):=by nlinarith [sq_pos_of_pos hdp]
    exact_mod_cast hmp.ne'
  have hs : {v : Fin m → Fin d → ℝ | ¬QFBound (projPerp v (1 : Mat d)) 64}⊆
      {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))}∪{v | 4096< wishartStatistic v}:=by
    intro v hv
    by_cases hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))
    · apply Or.inr
      by_contra he
      exact hv (projected_identity_qfBound_of_wishartStatistic hm v
        (gramMatrix_inverse_of_offdiag_window v hγ hγ1 hG).1 (le_of_not_gt he))
    · exact Or.inl hG
  exact (measure_mono hs).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (wishartStatistic_tail_le hd hcal)))

end EllipsoidFitting.Graph.WishartProjection

end
