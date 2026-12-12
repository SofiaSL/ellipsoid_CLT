import proof.common
import proof.ridge.regularity
import proof.ridge.gaussian

/-!
# Smooth trace-cap stability and conditional Gaussian moments of one row increment.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.RidgeClipping

noncomputable def updatedEnergy (lam J q s : ℝ) : ℝ := J-q^2/(lam+s)

noncomputable def smoothScale (B J : ℝ) : ℝ := B/(B+J)

theorem smoothScale_bounds {B J : ℝ} (hB : 0< B) (hJ : 0 ≤ J) :
    0 ≤ smoothScale B J ∧ smoothScale B J ≤ 1 ∧ smoothScale B J*J ≤ B ∧
      (smoothScale B J)^2*J ≤ B := by
  have hd : 0< B+J := by linarith
  have ha0 : 0 ≤ smoothScale B J := div_nonneg hB.le hd.le
  have ha1 : smoothScale B J ≤ 1 := (div_le_one hd).mpr (by linarith)
  have haJ : smoothScale B J*J ≤ B := by
    unfold smoothScale
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    nlinarith only [sq_nonneg B]
  refine ⟨ha0,ha1,haJ,?_⟩
  calc
    _=smoothScale B J*(smoothScale B J*J) := by ring
    _ ≤ 1*B := mul_le_mul ha1 haJ (mul_nonneg ha0 hJ) (by norm_num)
    _=B := one_mul B

theorem updatedEnergy_nonneg {lam J q s : ℝ} (hlam : 0< lam) (hJ : 0 ≤ J)
    (hs : 0 ≤ s) (hq : q^2 ≤ s*J) :
    0 ≤ updatedEnergy lam J q s ∧ updatedEnergy lam J q s ≤ J := by
  have hd : 0< lam+s := by linarith
  have hquot : q^2/(lam+s) ≤ J := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hq,mul_nonneg hlam.le hJ]
  refine ⟨sub_nonneg.mpr hquot,?_⟩
  exact sub_le_self _ (div_nonneg (sq_nonneg q) hd.le)

theorem smooth_update_denominator {B lam J q s : ℝ} (hB : 0< B) (hlam : 0< lam)
    (_hJ : 0 ≤ J) (hs : 0 ≤ s) (hq : q^2 ≤ s*J) :
    lam*(B+J) ≤ (B+updatedEnergy lam J q s)*(lam+s) := by
  have hd : 0< lam+s := by linarith
  have hmul : updatedEnergy lam J q s*(lam+s)=J*(lam+s)-q^2 := by
    unfold updatedEnergy
    field_simp [hd.ne']
  nlinarith only [hmul,hq,mul_nonneg hB.le hs]

theorem smooth_update_coefficient {B lam J q s : ℝ} (hB : 0< B) (hlam : 0< lam)
    (hJ : 0 ≤ J) (hs : 0 ≤ s) (hq : q^2 ≤ s*J) :
    |smoothScale B (updatedEnergy lam J q s)*(q/(lam+s))| ≤
      (B/lam)*|q/(B+J)| := by
  have hd : 0< lam+s := by linarith
  have hK := (updatedEnergy_nonneg hlam hJ hs hq).1
  have hnew : 0< B+updatedEnergy lam J q s := by linarith
  have hold : 0< B+J := by linarith
  have hden:=smooth_update_denominator hB hlam hJ hs hq
  have hleft : |smoothScale B (updatedEnergy lam J q s)*(q/(lam+s))|=
      B*|q|/((B+updatedEnergy lam J q s)*(lam+s)) := by
    rw [smoothScale,abs_mul,abs_div,abs_div,abs_of_pos hB,abs_of_pos hnew,
      abs_of_pos hd]
    field_simp [hnew.ne',hd.ne']
  have hright : (B/lam)*|q/(B+J)|=B*|q|/(lam*(B+J)) := by
    rw [abs_div,abs_of_pos hold]
    field_simp [hlam.ne',hold.ne']
  rw [hleft,hright]
  exact div_le_div_of_nonneg_left (mul_nonneg hB.le (abs_nonneg q))
    (mul_pos hlam hold) hden

theorem smooth_update_scale_difference {B lam J q s : ℝ} (hB : 0< B) (hlam : 0< lam)
    (hJ : 0 ≤ J) (hs : 0 ≤ s) (hq : q^2 ≤ s*J) :
    0 ≤ smoothScale B (updatedEnergy lam J q s)-smoothScale B J ∧
      smoothScale B (updatedEnergy lam J q s)-smoothScale B J ≤
        (B/lam)*(q/(B+J))^2 := by
  have hd : 0< lam+s := by linarith
  have hK:=updatedEnergy_nonneg hlam hJ hs hq
  have hnew : 0< B+updatedEnergy lam J q s := by linarith
  have hold : 0< B+J := by linarith
  have hden:=smooth_update_denominator hB hlam hJ hs hq
  have heq : smoothScale B (updatedEnergy lam J q s)-smoothScale B J=
      B*q^2/(((B+updatedEnergy lam J q s)*(lam+s))*(B+J)) := by
    have hrel : (J-updatedEnergy lam J q s)*(lam+s)=q^2 := by
      unfold updatedEnergy
      field_simp [hd.ne']
      ring
    unfold smoothScale
    field_simp [hd.ne',hold.ne',hnew.ne']
    nlinarith only [hrel]
  refine ⟨?_,?_⟩
  · rw [heq]
    positivity
  · rw [heq]
    have hr : (B/lam)*(q/(B+J))^2=B*q^2/((lam*(B+J))*(B+J)) := by
      field_simp [hlam.ne',hold.ne']
    rw [hr]
    exact div_le_div_of_nonneg_left (mul_nonneg hB.le (sq_nonneg q))
      (mul_pos (mul_pos hlam hold) hold)
      (mul_le_mul_of_nonneg_right hden hold.le)

end EllipsoidFitting.Graph.RemainingScaffold.RidgeClipping

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold
open GaussianRidgeMoments GaussianQuadratic RidgeClipping

noncomputable def ridgeRowDelta {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    (lam : ℝ) (z : Fin d → ℝ) : Mat d :=
  cappedRidgeResidual (Function.update v0 i z) lam-cappedRidgeResidual v0 lam

theorem ridgeDeleteRow_update_of_zero {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    (hzero : v0 i=0) (z : Fin d → ℝ) : ridgeDeleteRow (Function.update v0 i z) i=v0 := by
  ext j a
  by_cases hj : j=i
  · subst j
    simp [ridgeDeleteRow,hzero]
  · simp [ridgeDeleteRow,hj]

theorem ridgeRowDelta_isSymm {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    (lam : ℝ) (z : Fin d → ℝ) : (ridgeRowDelta v0 i lam z).IsSymm :=
  (cappedRidgeResidual_isSymm _ lam).sub (cappedRidgeResidual_isSymm _ lam)

theorem ridgeRowDelta_coefficients {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    (hzero : v0 i=0) {lam : ℝ} (hlam : 0< lam) (z : Fin d → ℝ) :
    ∃u w : ℝ,0≤ w ∧
      |u|≤(8192/lam)*|(z ⬝ᵥ(ridgeResidual v0 lam*ᵥz))/(8192+ridgeTrace v0 lam)| ∧
      w≤(8192/lam)*((z ⬝ᵥ(ridgeResidual v0 lam*ᵥz))/(8192+ridgeTrace v0 lam))^2 ∧
      ridgeRowDelta v0 i lam z=
        -u • ridgeMap v0 lam (vecMulVec z z)+w • ridgeResidual v0 lam := by
  let v:=Function.update v0 i z
  let A:=vecMulVec z z
  let C:=ridgeResidual v0 lam
  let J:=ridgeTrace v0 lam
  let q:=z ⬝ᵥ(C*ᵥz)
  let s:=frobInner A (ridgeMap v0 lam A)
  have hv : v i=z := by dsimp [v];simp
  have hdel : ridgeDeleteRow v i=v0 := ridgeDeleteRow_update_of_zero v0 i hzero z
  have hJ : 0≤ J := ridgeTrace_nonneg v0 hlam
  have hs : 0≤ s := ridgeMap_positive v0 hlam A
  have hq : q^2≤ s*J := by
    have hh:=ridge_deleted_row_weighted_cauchy v i hlam
    simpa only [hdel,hv,ridge_frob_rankOne,A,C,J,q,s] using hh
  have hres : ridgeResidual v lam=C-(q/(lam+s)) • ridgeMap v0 lam A := by
    have hh:=ridgeResidual_deleted_row_update v i hlam
    simpa only [hdel,hv,ridge_frob_rankOne,A,C,J,q,s] using hh
  have htrace : ridgeTrace v lam=updatedEnergy lam J q s := by
    have hh:=ridgeTrace_deleted_row_update v i hlam
    simpa only [hdel,hv,ridge_frob_rankOne,A,C,J,q,s,updatedEnergy] using hh
  let a0:=smoothScale 8192 J
  let a1:=smoothScale 8192 (updatedEnergy lam J q s)
  refine ⟨a1*(q/(lam+s)),a1-a0,
    (smooth_update_scale_difference (by norm_num) hlam hJ hs hq).1,
    smooth_update_coefficient (by norm_num) hlam hJ hs hq,
    (smooth_update_scale_difference (by norm_num) hlam hJ hs hq).2,?_⟩
  change cappedRidgeResidual v lam-cappedRidgeResidual v0 lam=_
  rw [cappedRidgeResidual,cappedRidgeResidual,htrace,hres]
  change a1 • (C-(q/(lam+s)) • ridgeMap v0 lam A)-a0 • C=_
  module

private theorem row_vector_add_energy_le {d : ℕ} (u v : Fin d → ℝ) :
    (u+v) ⬝ᵥ(u+v)≤2*(u ⬝ᵥu)+2*(v ⬝ᵥv) := by
  change (∑i,(u i+v i)*(u i+v i))≤_
  calc
    _≤∑i,(2*(u i)^2+2*(v i)^2) := Finset.sum_le_sum (fun i _=>by nlinarith [sq_nonneg (u i-v i)])
    _=_ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum,dotProduct,pow_two]

private theorem row_frob_add_energy_le {d : ℕ} (A B : Mat d) :
    frobInner (A+B) (A+B)≤2*frobInner A A+2*frobInner B B := by
  simp only [frobInner_eq_sum,Matrix.add_apply]
  calc
    _≤∑i,∑j,(2*A i j*A i j+2*B i j*B i j) :=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>by nlinarith [sq_nonneg (A i j-B i j)]))
    _=_ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum,mul_assoc]

private theorem row_frob_smul {d : ℕ} (a : ℝ) (C : Mat d) :
    frobInner (a • C) (a • C)=a^2*frobInner C C := by
  rw [frobInner_smul_left,frobInner_comm,frobInner_smul_left,frobInner_comm]
  ring

private theorem row_mulVec_energy_le_frob {d : ℕ} (C : Mat d) (x : Fin d → ℝ) :
    (C*ᵥx) ⬝ᵥ(C*ᵥx)≤ frobInner C C*(x ⬝ᵥx) := by
  have he (i : Fin d) : ((C*ᵥx) i)^2≤(∑j,(C i j)^2)*(x ⬝ᵥx) := by
    simpa only [Matrix.mulVec,dotProduct,pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (C i) x
  calc
    _=∑i,((C*ᵥx) i)^2 := by simp only [dotProduct,pow_two]
    _≤∑i,(∑j,(C i j)^2)*(x ⬝ᵥx) := Finset.sum_le_sum (fun i _=>he i)
    _=_ := by rw [←Finset.sum_mul,frobInner_eq_sum];simp only [pow_two]

private theorem row_frob_rankOne {d : ℕ} (z : Fin d → ℝ) :
    frobInner (vecMulVec z z) (vecMulVec z z)=(z ⬝ᵥz)^2 := by
  simp only [frobInner_eq_sum,vecMulVec_apply,dotProduct,pow_two]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ridgeRowDelta_directional_domination {d m : ℕ}
    (v0 : Fin m → Fin d → ℝ) (i : Fin m) (hzero : v0 i=0)
    {lam : ℝ} (hlam : 0< lam) (x z : Fin d → ℝ) :
    (ridgeRowDelta v0 i lam z*ᵥx) ⬝ᵥ(ridgeRowDelta v0 i lam z*ᵥx)≤
      2*(8192/lam)^2*
        (((z ⬝ᵥ(ridgeResidual v0 lam*ᵥz))/(8192+ridgeTrace v0 lam))^2*
          ((ridgeMap v0 lam (vecMulVec z z)*ᵥx) ⬝ᵥ(ridgeMap v0 lam (vecMulVec z z)*ᵥx))+
        ((z ⬝ᵥ(ridgeResidual v0 lam*ᵥz))/(8192+ridgeTrace v0 lam))^4*(d : ℝ)*(x ⬝ᵥx)) := by
  obtain ⟨u,w,hw0,hu,hw,hD⟩:=ridgeRowDelta_coefficients v0 i hzero hlam z
  let t:=(z ⬝ᵥ(ridgeResidual v0 lam*ᵥz))/(8192+ridgeTrace v0 lam)
  let K:ℝ:=8192/lam
  let Y:=ridgeMap v0 lam (vecMulVec z z)*ᵥx
  let V:=ridgeResidual v0 lam*ᵥx
  have hK : 0≤ K := by dsimp [K];positivity
  have hu2 : u^2≤ K^2*t^2 := by
    have hh:=pow_le_pow_left₀ (abs_nonneg u) hu 2
    simpa only [mul_pow,sq_abs] using hh
  have hw2 : w^2≤ K^2*t^4 := by
    have hh:=pow_le_pow_left₀ hw0 hw 2
    simpa only [mul_pow,←pow_mul] using hh
  have hY : 0≤ Y ⬝ᵥY := by simpa using dotProduct_star_self_nonneg Y
  have hV : 0≤ V ⬝ᵥV := by simpa using dotProduct_star_self_nonneg V
  have hCV : V ⬝ᵥV≤(d : ℝ)*(x ⬝ᵥx) :=
    (row_mulVec_energy_le_frob _ x).trans (mul_le_mul_of_nonneg_right
      ((ridgeResidual_frob_le_trace v0 hlam).trans (ridgeTrace_le_dimension v0 hlam))
      (by simpa using dotProduct_star_self_nonneg x))
  rw [hD,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
  have hsum:=row_vector_add_energy_le (-u • Y) (w • V)
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul] at hsum
  change (-u • Y+w • V) ⬝ᵥ(-u • Y+w • V)≤_
  calc
    _≤2*u^2*(Y ⬝ᵥY)+2*w^2*(V ⬝ᵥV) := by nlinarith only [hsum]
    _≤2*(K^2*t^2)*(Y ⬝ᵥY)+2*(K^2*t^4)*((d : ℝ)*(x ⬝ᵥx)) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith only [hu2]) hY)
        (mul_le_mul (by nlinarith only [hw2]) hCV hV (by positivity))
    _=_ := by change _=2*K^2*(t^2*(Y ⬝ᵥY)+t^4*(d : ℝ)*(x ⬝ᵥx));ring

theorem ridgeRowDelta_frob_fourth_domination {d m : ℕ}
    (v0 : Fin m → Fin d → ℝ) (i : Fin m) (hzero : v0 i=0)
    {lam : ℝ} (hlam : 0< lam) (z : Fin d → ℝ) :
    (frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z))^2≤
      8*(8192/lam)^4*
        (((z ⬝ᵥ(ridgeResidual v0 lam*ᵥz))/(8192+ridgeTrace v0 lam))^4*(z ⬝ᵥz)^4+
        ((z ⬝ᵥ(ridgeResidual v0 lam*ᵥz))/(8192+ridgeTrace v0 lam))^8*(d : ℝ)^2) := by
  obtain ⟨u,w,hw0,hu,hw,hD⟩:=ridgeRowDelta_coefficients v0 i hzero hlam z
  let t:=(z ⬝ᵥ(ridgeResidual v0 lam*ᵥz))/(8192+ridgeTrace v0 lam)
  let K:ℝ:=8192/lam
  let Y:=ridgeMap v0 lam (vecMulVec z z)
  let C:=ridgeResidual v0 lam
  have hu4 : u^4≤ K^4*t^4 := by
    have hh:=pow_le_pow_left₀ (abs_nonneg u) hu 4
    simpa only [mul_pow,show (4 : ℕ)=2*2 from rfl,pow_abs_two_mul] using hh
  have hw4 : w^4≤ K^4*t^8 := by
    have hh:=pow_le_pow_left₀ hw0 hw 4
    simpa only [mul_pow,←pow_mul] using hh
  have hY : 0≤ frobInner Y Y := frobInner_self_nonneg Y
  have hC : 0≤ frobInner C C := frobInner_self_nonneg C
  have hYe : (frobInner Y Y)^2≤(z ⬝ᵥz)^4 := by
    have hh:=ridgeMap_frob_contraction v0 hlam (vecMulVec z z)
    rw [row_frob_rankOne] at hh
    simpa only [←pow_mul] using pow_le_pow_left₀ hY hh 2
  have hCe : (frobInner C C)^2≤(d : ℝ)^2 :=
    pow_le_pow_left₀ hC ((ridgeResidual_frob_le_trace v0 hlam).trans
      (ridgeTrace_le_dimension v0 hlam)) 2
  rw [hD]
  have hs:=row_frob_add_energy_le (-u • Y) (w • C)
  simp only [row_frob_smul,neg_sq] at hs
  have hsq:=pow_le_pow_left₀ (frobInner_self_nonneg (-u • Y+w • C)) hs 2
  calc
    _≤(2*u^2*frobInner Y Y+2*w^2*frobInner C C)^2 := by simpa only [mul_assoc] using hsq
    _≤8*(u^4*(frobInner Y Y)^2+w^4*(frobInner C C)^2) := by
      nlinarith only [sq_nonneg (u^2*frobInner Y Y-w^2*frobInner C C)]
    _≤8*((K^4*t^4)*(z ⬝ᵥz)^4+(K^4*t^8)*(d : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul hu4 hYe (sq_nonneg _) (by positivity))
        (mul_le_mul hw4 hCe (sq_nonneg _) (by positivity))
    _=_ := by change _=8*K^4*(t^4*(z ⬝ᵥz)^4+t^8*(d : ℝ)^2);ring

theorem integral_ridgeRowDelta_directional_le {d m : ℕ} (hd : 0< d)
    (v0 : Fin m → Fin d → ℝ) (i : Fin m) (hzero : v0 i=0)
    {lam : ℝ} (hlam : 0< lam) (x : Fin d → ℝ) :
    (∫z : Fin d → ℝ,(ridgeRowDelta v0 i lam z*ᵥx) ⬝ᵥ(ridgeRowDelta v0 i lam z*ᵥx)
      ∂gaussianPoint d)≤((10 : ℝ)^16/(lam^2*(d : ℝ)^3))*(x ⬝ᵥx) := by
  let P:=ridgeMap v0 lam
  let C:=ridgeResidual v0 lam
  let t : (Fin d → ℝ) → ℝ:=fun z=>(z ⬝ᵥ(C*ᵥz))/(8192+C.trace)
  let Y : (Fin d → ℝ) → Fin d → ℝ:=fun z=>P (vecMulVec z z)*ᵥx
  let K:ℝ:=8192/lam
  have hId : frobInner (P 1) (P 1)≤ d := by
    simpa only [frobInner_one_one,Fintype.card_fin] using ridgeMap_frob_contraction v0 hlam (1 : Mat d)
  have hCs : C.IsSymm := ridgeResidual_isSymm v0 lam
  have ht : 0≤ C.trace := ridgeTrace_nonneg v0 hlam
  have he : frobInner C C≤ C.trace := ridgeResidual_frob_le_trace v0 hlam
  have hcross:=quadratic_sq_rankOne_energy_control P (ridgeMap_selfAdjoint v0 lam)
    (fun A hA=>ridgeMap_isSymm v0 lam hA) (ridgeMap_frob_contraction v0 hlam) hId C hCs ht he
    (by norm_num : (1 : ℝ)≤8192) x
  have ht4 : Integrable (fun z : Fin d → ℝ=>(t z)^4) (gaussianPoint d) :=
    integrable_normalized_gaussianPoint_quadratic_pow C 8192 4
  have ht4b : (∫z : Fin d → ℝ,(t z)^4 ∂gaussianPoint d)≤2*((18 : ℝ)/(d : ℝ))^4 := by
    simpa only [t,show (2*2 : ℕ)=4 from rfl,Nat.cast_ofNat,
      show (8*(2 : ℝ)+2)=18 by norm_num] using
        normalized_gaussianPoint_quadratic_pow_even_le C hCs ht he (by norm_num : (1 : ℝ)≤8192) 2
  have hint : Integrable (fun z : Fin d → ℝ=>2*K^2*
      ((t z)^2*(Y z ⬝ᵥY z)+(t z)^4*((d : ℝ)*(x ⬝ᵥx)))) (gaussianPoint d) :=
    (hcross.1.add (ht4.mul_const ((d : ℝ)*(x ⬝ᵥx)))).const_mul _
  have hpoint (z : Fin d → ℝ) :
      (ridgeRowDelta v0 i lam z*ᵥx) ⬝ᵥ(ridgeRowDelta v0 i lam z*ᵥx)≤
        2*K^2*((t z)^2*(Y z ⬝ᵥY z)+(t z)^4*((d : ℝ)*(x ⬝ᵥx))) := by
    convert ridgeRowDelta_directional_domination v0 i hzero hlam x z using 1
    dsimp only [K,t,Y,P,C,ridgeTrace]
    ring
  have hi:=integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z : Fin d → ℝ=>by simpa using dotProduct_star_self_nonneg (ridgeRowDelta v0 i lam z*ᵥx))) hint
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hi
  have hsum : (∫z : Fin d → ℝ,(t z)^2*(Y z ⬝ᵥY z)+(t z)^4*((d : ℝ)*(x ⬝ᵥx))
      ∂gaussianPoint d)=
      (∫z : Fin d → ℝ,(t z)^2*(Y z ⬝ᵥY z) ∂gaussianPoint d)+
        (∫z : Fin d → ℝ,(t z)^4 ∂gaussianPoint d)*((d : ℝ)*(x ⬝ᵥx)) := by
    simpa only [Pi.add_apply,integral_mul_const] using integral_add hcross.1 (ht4.mul_const ((d : ℝ)*(x ⬝ᵥx)))
  rw [hsum] at hi
  have hX : 0≤ x ⬝ᵥx := by simpa using dotProduct_star_self_nonneg x
  have hb:=hi.trans (mul_le_mul_of_nonneg_left (add_le_add hcross.2
    (mul_le_mul_of_nonneg_right ht4b (mul_nonneg (Nat.cast_nonneg d) hX))) (by positivity))
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  calc
    _≤2*K^2*((1000000/(d : ℝ)^3)*(x ⬝ᵥx)+(2*((18 : ℝ)/(d : ℝ))^4)*((d : ℝ)*(x ⬝ᵥx))) := hb
    _=((2*(8192 : ℝ)^2*(1000000+2*18^4))/(lam^2*(d : ℝ)^3))*(x ⬝ᵥx) := by
      dsimp [K]
      field_simp [hlam.ne',hdR.ne']
    _≤_ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hX

theorem integral_ridgeRowDelta_frob_fourth_le {d m : ℕ} (hd : 0< d)
    (v0 : Fin m → Fin d → ℝ) (i : Fin m) (hzero : v0 i=0)
    {lam : ℝ} (hlam : 0< lam) :
    (∫z : Fin d → ℝ,(frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z))^2
      ∂gaussianPoint d)≤(10 : ℝ)^32/(lam^4*(d : ℝ)^4) := by
  let C:=ridgeResidual v0 lam
  let t : (Fin d → ℝ) → ℝ:=fun z=>(z ⬝ᵥ(C*ᵥz))/(8192+C.trace)
  let K:ℝ:=8192/lam
  have hCs : C.IsSymm := ridgeResidual_isSymm v0 lam
  have ht : 0≤ C.trace := ridgeTrace_nonneg v0 hlam
  have he : frobInner C C≤ C.trace := ridgeResidual_frob_le_trace v0 hlam
  have hcross:=quadratic_fourth_squaredNorm_fourth_control hd C hCs ht he
    (by norm_num : (1 : ℝ)≤8192)
  have ht8 : Integrable (fun z : Fin d → ℝ=>(t z)^8) (gaussianPoint d) :=
    integrable_normalized_gaussianPoint_quadratic_pow C 8192 8
  have ht8b : (∫z : Fin d → ℝ,(t z)^8 ∂gaussianPoint d)≤2*((34 : ℝ)/(d : ℝ))^8 := by
    simpa only [t,show (2*4 : ℕ)=8 from rfl,Nat.cast_ofNat,
      show (8*(4 : ℝ)+2)=34 by norm_num] using
        normalized_gaussianPoint_quadratic_pow_even_le C hCs ht he (by norm_num : (1 : ℝ)≤8192) 4
  have hint : Integrable (fun z : Fin d → ℝ=>8*K^4*
      ((t z)^4*(z ⬝ᵥz)^4+(t z)^8*(d : ℝ)^2)) (gaussianPoint d) :=
    (hcross.1.add (ht8.mul_const ((d : ℝ)^2))).const_mul _
  have hpoint (z : Fin d → ℝ) :
      (frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z))^2≤
        8*K^4*((t z)^4*(z ⬝ᵥz)^4+(t z)^8*(d : ℝ)^2) := by
    simpa only [K,t,C,ridgeTrace] using ridgeRowDelta_frob_fourth_domination v0 i hzero hlam z
  have hi:=integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z : Fin d → ℝ=>sq_nonneg _)) hint
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hi
  have hsum : (∫z : Fin d → ℝ,(t z)^4*(z ⬝ᵥz)^4+(t z)^8*(d : ℝ)^2 ∂gaussianPoint d)=
      (∫z : Fin d → ℝ,(t z)^4*(z ⬝ᵥz)^4 ∂gaussianPoint d)+
        (∫z : Fin d → ℝ,(t z)^8 ∂gaussianPoint d)*(d : ℝ)^2 := by
    simpa only [Pi.add_apply,integral_mul_const] using integral_add hcross.1 (ht8.mul_const ((d : ℝ)^2))
  rw [hsum] at hi
  have hb:=hi.trans (mul_le_mul_of_nonneg_left (add_le_add hcross.2
    (mul_le_mul_of_nonneg_right ht8b (sq_nonneg _))) (by positivity))
  have hdR : (1 : ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hsecond : (2*((34 : ℝ)/(d : ℝ))^8)*(d : ℝ)^2≤(2*(34 : ℝ)^8)/(d : ℝ)^4 := by
    have hinv : (d : ℝ)⁻¹≤1 := (inv_le_one₀ (by linarith)).mpr hdR
    have hp:=pow_le_pow_of_le_one (inv_nonneg.mpr (Nat.cast_nonneg d)) hinv (by omega : 4≤6)
    calc
      _=(2*(34 : ℝ)^8)*((d : ℝ)⁻¹)^6 := by field_simp [hd0]
      _≤(2*(34 : ℝ)^8)*((d : ℝ)⁻¹)^4 := mul_le_mul_of_nonneg_left hp (by positivity)
      _=_ := by rw [div_eq_mul_inv,←inv_pow]
  calc
    _≤8*K^4*((2*(34 : ℝ)^8)/(d : ℝ)^4+(2*((34 : ℝ)/(d : ℝ))^8)*(d : ℝ)^2) := hb
    _≤8*K^4*((2*(34 : ℝ)^8)/(d : ℝ)^4+(2*(34 : ℝ)^8)/(d : ℝ)^4) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hsecond) (by positivity)
    _=(32*(34 : ℝ)^8*(8192 : ℝ)^4)/(lam^4*(d : ℝ)^4) := by
      dsimp [K]
      field_simp [hlam.ne',hd0]
      ring
    _≤_ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem ridgeRowDelta_frob_le {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    {lam : ℝ} (hlam : 0< lam) (z : Fin d → ℝ) :
    frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z)≤32768 := by
  have he : ridgeRowDelta v0 i lam z=cappedRidgeResidual (Function.update v0 i z) lam+
      (-1 : ℝ) • cappedRidgeResidual v0 lam := by unfold ridgeRowDelta;module
  rw [he]
  have hh:=row_frob_add_energy_le (cappedRidgeResidual (Function.update v0 i z) lam)
    ((-1 : ℝ) • cappedRidgeResidual v0 lam)
  rw [row_frob_smul] at hh
  have h1:=cappedRidgeResidual_frob_le (Function.update v0 i z) hlam
  have h0:=cappedRidgeResidual_frob_le v0 hlam
  norm_num only [neg_one_sq,one_mul] at hh
  linarith

theorem measurable_ridgeRowDelta_entry {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    (lam : ℝ) (a b : Fin d) : Measurable (fun z : Fin d → ℝ=>ridgeRowDelta v0 i lam z a b) := by
  have hupdate : Measurable (fun z : Fin d → ℝ=>Function.update v0 i z) := by fun_prop
  exact ((measurable_cappedRidgeResidual_entry lam a b).comp hupdate).sub measurable_const

theorem measurable_ridgeRowDelta {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m) (lam : ℝ) :
    Measurable (ridgeRowDelta v0 i lam) :=
  Measurable.of_eval (fun a=>Measurable.of_eval (fun b=>measurable_ridgeRowDelta_entry v0 i lam a b))

theorem integrable_ridgeRowDelta_directional {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    {lam : ℝ} (hlam : 0< lam) (x : Fin d → ℝ) :
    Integrable (fun z : Fin d → ℝ=>(ridgeRowDelta v0 i lam z*ᵥx) ⬝ᵥ
      (ridgeRowDelta v0 i lam z*ᵥx)) (gaussianPoint d) := by
  have hM:=measurable_ridgeRowDelta v0 i lam
  have hfun : Measurable (fun z : Fin d → ℝ=>(ridgeRowDelta v0 i lam z*ᵥx) ⬝ᵥ
      (ridgeRowDelta v0 i lam z*ᵥx)) := by fun_prop
  apply (integrable_const ((32768 : ℝ)*(x ⬝ᵥx))).mono' hfun.aestronglyMeasurable
  filter_upwards [] with z
  have hz0 : 0≤(ridgeRowDelta v0 i lam z*ᵥx) ⬝ᵥ(ridgeRowDelta v0 i lam z*ᵥx) := by
    simpa using dotProduct_star_self_nonneg (ridgeRowDelta v0 i lam z*ᵥx)
  rw [Real.norm_eq_abs,abs_of_nonneg hz0]
  exact (row_mulVec_energy_le_frob _ x).trans (mul_le_mul_of_nonneg_right
    (ridgeRowDelta_frob_le v0 i hlam z) (by simpa using dotProduct_star_self_nonneg x))

theorem integrable_ridgeRowDelta_frob_fourth {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    {lam : ℝ} (hlam : 0< lam) :
    Integrable (fun z : Fin d → ℝ=>(frobInner (ridgeRowDelta v0 i lam z)
      (ridgeRowDelta v0 i lam z))^2) (gaussianPoint d) := by
  have hM:=measurable_ridgeRowDelta v0 i lam
  have hfun : Measurable (fun z : Fin d → ℝ=>(frobInner (ridgeRowDelta v0 i lam z)
      (ridgeRowDelta v0 i lam z))^2) := by
    simp only [frobInner_eq_sum]
    fun_prop
  apply (integrable_const ((32768 : ℝ)^2)).mono' hfun.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (frobInner_self_nonneg _) (ridgeRowDelta_frob_le v0 i hlam z) 2

end EllipsoidFitting.Graph.RemainingScaffold
