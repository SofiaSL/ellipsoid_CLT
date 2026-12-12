import graph.gaussian.coordinate_even_tail
import graph.unrestricted_wick_pairing_count
import graph.weighted.offdiag_measurement_response
import graph.trace.free
import Mathlib.Probability.Independence.Integration

/-!
# Projection

This module collects the following parts, each in its own section:

- `projection_row_moments`: Actual fixed Gaussian row moments for the projected identity
- `projection_row_covariance`: Genuine centered rank-one covariance and its exact finite traces
- `projection_independent_rows`: Exact independence on the original Gaussian sample rows
- `projection_four_row_collisions`: Exact four-row collisions for the original Wishart Frobenius statistic
-/

/-! ## `projection_row_moments` -/

section

/-! # Actual fixed Gaussian row moments for the projected identity

The unrestricted original-coordinate Wick count gives the exact eighth
coordinate moment105. Jensen then bounds the fourth power of a genuine
standardized Gaussian row radius. The centered rank-one Frobenius fourth
moment costs at most212d^4. No inverse-Gram or projection estimate is assumed.
-/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.WishartProjection
open InitialWrapHermite OriginalEstimatesProof
variable {d m : ℕ}

noncomputable def constantNumericPairingEquiv (q : ℕ) (i : Fin m) (a : Fin d) :
    GlobalNumericPairing (fun _ : Fin (2*q)=>1) (fun _=>(i,a))≃
      Wick.Pairing (fun z : GlobalSlots (fun _ : Fin (2*q)=>1)=>z.1) where
  toFun:=Subtype.val
  invFun P:=⟨P,fun _=>rfl⟩
  left_inv P:=by cases P;rfl
  right_inv _:=rfl

 theorem integral_coordinate_even_eq (q : ℕ) (i : Fin m) (a : Fin d) :
    (∫v : Fin m → Fin d → ℝ,v i a^(2*q) ∂gaussianSample d m)=
      (Wick.unrestrictedPairingCount q : ℝ)*(d : ℝ)⁻¹^q:=by
  have h:=integral_numeric_hermite_product_global (fun _ : Fin (2*q)=>1) (fun _=>(i,a))
  have hc : Nat.card (GlobalNumericPairing (fun _ : Fin (2*q)=>1) (fun _=>(i,a)))=
      Wick.unrestrictedPairingCount q:=by
    rw [Nat.card_congr (constantNumericPairingEquiv q i a)]
    apply Wick.pairing_card_of_injective_color q
      (GlobalSlots (fun _ : Fin (2*q)=>1)) (Fin (2*q))
    · simp only [GlobalSlots,Fintype.card_sigma,Fintype.card_fin,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_id]
    · rintro ⟨b,u⟩ ⟨c,z⟩ he
      change b=c at he
      subst c
      have hz : u=z:=Subsingleton.elim _ _
      subst z
      rfl
  have he : (∑_b : Fin (2*q),(1 : ℕ))/2=q:=by simp
  simpa only [sampleHermite_one,Polynomial.eval_X,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,he,hc] using h

 theorem integral_scaled_coordinate_four (hd : d≠0) (i : Fin m) (a : Fin d) :
    (∫v : Fin m → Fin d → ℝ,((d : ℝ)*(v i a)^2)^4 ∂gaussianSample d m)=105:=by
  have hd0 : (d : ℝ)≠0:=Nat.cast_ne_zero.mpr hd
  have he : (fun v : Fin m → Fin d → ℝ=>((d : ℝ)*(v i a)^2)^4)=
      fun v=>(d : ℝ)^4*(v i a)^8:=by funext v;ring
  rw [he,integral_const_mul,show (8 : ℕ)=2*4 by norm_num,integral_coordinate_even_eq]
  norm_num only [Wick.unrestrictedPairingCount,Nat.doubleFactorial]
  have hp : (d : ℝ)^4*(d : ℝ)⁻¹^4=1:=by rw [←mul_pow,mul_inv_cancel₀ hd0,one_pow]
  calc
    _=105*((d : ℝ)^4*(d : ℝ)⁻¹^4):=by ring
    _=105:=by rw [hp];ring

noncomputable def rowRadius (v : Fin m → Fin d → ℝ) (i : Fin m) : ℝ:=
  ∑a : Fin d,(d : ℝ)*(v i a)^2

 theorem rowRadius_nonneg (v : Fin m → Fin d → ℝ) (i : Fin m) : 0≤ rowRadius v i:=by
  exact Finset.sum_nonneg (fun _ _=>mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _))

 theorem rowRadius_isPolyFn (i : Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ=>rowRadius v i):=
  IsPolyFn.sum Finset.univ (fun a _=>((IsPolyFn.coord i a).pow 2).smul (d : ℝ))

 theorem integral_rowRadius_four_le (hd : 0< d) (i : Fin m) :
    (∫v : Fin m → Fin d → ℝ,rowRadius v i^4 ∂gaussianSample d m)≤105*(d : ℝ)^4:=by
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast hd.ne'
  have hdp : (0 : ℝ)< d:=by exact_mod_cast hd
  have hpoint (v : Fin m → Fin d → ℝ) : rowRadius v i^4≤
      (d : ℝ)^4*∑a : Fin d,(1/(d : ℝ))*((d : ℝ)*(v i a)^2)^4:=by
    have h:=sum_pow_le_weighted_radii (Finset.univ : Finset (Fin d)) 4
      (fun a=>(d : ℝ)*(v i a)^2) (fun _=>1)
      (fun _ _=>mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)) (fun _ _=>by norm_num)
      (by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using hdp)
    simpa only [rowRadius,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,div_one] using h
  have hentry (a : Fin d) : Integrable
      (fun v : Fin m → Fin d → ℝ=>(1/(d : ℝ))*((d : ℝ)*(v i a)^2)^4) (gaussianSample d m):=
    ((((IsPolyFn.coord i a).pow 2).smul (d : ℝ)).pow 4).integrable.const_mul _
  have hmajor : Integrable (fun v : Fin m → Fin d → ℝ=>
      (d : ℝ)^4*∑a : Fin d,(1/(d : ℝ))*((d : ℝ)*(v i a)^2)^4) (gaussianSample d m):=
    (integrable_finsetSum Finset.univ (fun a _=>hentry a)).const_mul _
  calc
    _≤∫v : Fin m → Fin d → ℝ,
        (d : ℝ)^4*∑a : Fin d,(1/(d : ℝ))*((d : ℝ)*(v i a)^2)^4 ∂gaussianSample d m:=
      integral_mono ((rowRadius_isPolyFn i).pow 4).integrable hmajor hpoint
    _=(d : ℝ)^4*∑a : Fin d,(1/(d : ℝ))*105:=by
      rw [integral_const_mul,integral_finsetSum]
      · simp_rw [integral_const_mul,integral_scaled_coordinate_four hd.ne']
      · exact fun a _=>hentry a
    _=105*(d : ℝ)^4:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp [hd0]

noncomputable def centeredRow (v : Fin m → Fin d → ℝ) (i : Fin m) : Mat d:=
  (d : ℝ) • Matrix.vecMulVec (v i) (v i)-(1 : Mat d)

 theorem centeredRow_entry_isPolyFn (i : Fin m) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>centeredRow v i a b):=by
  simpa only [centeredRow,Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
    smul_eq_mul,sub_eq_add_neg,neg_mul,one_mul] using
    (((IsPolyFn.coord i a).mul (IsPolyFn.coord i b)).smul (d : ℝ)).add
      ((IsPolyFn.const ((1 : Mat d) a b)).smul (-1))

private theorem frob_sub_left (X Y Z : Mat d) : frobInner (X-Y) Z=frobInner X Z-frobInner Y Z:=by
  rw [frobInner_comm,frobInner_sub_right,frobInner_comm Z X,frobInner_comm Z Y]
private theorem frob_smul_right (c : ℝ) (X Y : Mat d) : frobInner X (c • Y)=c*frobInner X Y:=by
  rw [frobInner_comm,frobInner_smul_left,frobInner_comm Y X]
private theorem frob_rankOne_self (x : Fin d → ℝ) :
    frobInner (vecMulVec x x) (vecMulVec x x)=(x ⬝ᵥx)^2:=by
  simp only [frobInner_eq_sum,Matrix.vecMulVec_apply,dotProduct,pow_two,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring
private theorem trace_rankOne (x : Fin d → ℝ) : (vecMulVec x x).trace=x ⬝ᵥx:=by
  simp only [Matrix.trace,Matrix.diag,Matrix.vecMulVec_apply,dotProduct]

 theorem frob_centeredRow_self (v : Fin m → Fin d → ℝ) (i : Fin m) :
    frobInner (centeredRow v i) (centeredRow v i)=rowRadius v i^2-2*rowRadius v i+(d : ℝ):=by
  have hr : rowRadius v i=(d : ℝ)*(v i ⬝ᵥv i):=by
    simp only [rowRadius,dotProduct,pow_two,Finset.mul_sum]
  simp only [centeredRow,frob_sub_left,frobInner_sub_right,frobInner_smul_left,
    frob_smul_right,frobInner_one_left,frobInner_one_right,
    frob_rankOne_self,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
    smul_eq_mul,trace_rankOne,Fintype.card_fin,hr]
  ring

 theorem frob_centeredRow_self_isPolyFn (i : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>frobInner (centeredRow v i) (centeredRow v i)):=by
  simp_rw [frob_centeredRow_self]
  simpa only [sub_eq_add_neg,neg_mul] using
    (((rowRadius_isPolyFn i).pow 2).add ((rowRadius_isPolyFn i).smul (-2))).add
      (IsPolyFn.const (d : ℝ))

 theorem integral_centeredRow_frob_four_le (hd : 0< d) (i : Fin m) :
    (∫v : Fin m → Fin d → ℝ,(frobInner (centeredRow v i) (centeredRow v i))^2
      ∂gaussianSample d m)≤212*(d : ℝ)^4:=by
  have hd1 : (1 : ℝ)≤ d:=by exact_mod_cast hd
  have hpoint (v : Fin m → Fin d → ℝ) :
      (frobInner (centeredRow v i) (centeredRow v i))^2≤2*rowRadius v i^4+2*(d : ℝ)^2:=by
    have hr:=rowRadius_nonneg v i
    have hF:=frobInner_self_nonneg (centeredRow v i)
    have hle : frobInner (centeredRow v i) (centeredRow v i)≤ rowRadius v i^2+(d : ℝ):=by
      rw [frob_centeredRow_self]
      linarith
    have hs:=(sq_le_sq₀ hF (by positivity : 0≤ rowRadius v i^2+(d : ℝ))).mpr hle
    nlinarith only [hs,sq_nonneg (rowRadius v i^2-(d : ℝ))]
  have hmajor : Integrable (fun v : Fin m → Fin d → ℝ=>
      2*rowRadius v i^4+2*(d : ℝ)^2) (gaussianSample d m):=
    (((rowRadius_isPolyFn i).pow 4).smul 2).integrable.add (integrable_const _)
  have hi:=integral_mono ((frob_centeredRow_self_isPolyFn i).pow 2).integrable hmajor hpoint
  have hI : (∫v : Fin m → Fin d → ℝ,2*rowRadius v i^4+2*(d : ℝ)^2 ∂gaussianSample d m)=
      2*(∫v : Fin m → Fin d → ℝ,rowRadius v i^4 ∂gaussianSample d m)+2*(d : ℝ)^2:=by
    rw [integral_add (((rowRadius_isPolyFn i).pow 4).integrable.const_mul _) (integrable_const _),
      integral_const_mul]
    simp
  rw [hI] at hi
  have hr:=integral_rowRadius_four_le hd i
  have hpow : (d : ℝ)^2≤(d : ℝ)^4:=pow_le_pow_right₀ hd1 (by norm_num : (2 : ℕ)≤4)
  nlinarith only [hi,hr,hpow]

end EllipsoidFitting.Graph.WishartProjection

end

/-! ## `projection_row_covariance` -/

section

/-! # Genuine centered rank-one covariance and its exact finite traces

All row/coordinate coincidences are retained. The standardized centered
rank-one covariance is the actual symmetric-coordinate delta tensor, whose
trace and squared trace are d²+d and2d(d+1), respectively.
-/
open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.WishartProjection
open GramRankOne CompressedLiftGram CenteredGramLift
variable {d m : ℕ}

noncomputable def entryCovariance (a b c e : Fin d) : ℝ:=
  featureDelta a c*featureDelta b e+featureDelta a e*featureDelta b c

private theorem samplePair_eq_iff (i j : Fin m) (a b c e : Fin d) :
    ({(i,a),(i,b)} : Finset (Fin m×Fin d))={(j,c),(j,e)} ↔
      i=j ∧ ((a=c ∧ b=e) ∨ (a=e ∧ b=c)):=by
  rw [←Finset.coe_inj]
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.pair_eq_pair_iff,Prod.mk.injEq]
  tauto

 theorem centeredRankOne_diagonal (v : Fin m → Fin d → ℝ) (i : Fin m) (a : Fin d) :
    centeredRankOne v i a a=centeredSquareCoordinate v (i,a):=by
  simp only [centeredRankOne,Matrix.sub_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply_eq,mul_one,centeredSquareCoordinate,one_div,pow_two]

 theorem centeredRankOne_offdiag (v : Fin m → Fin d → ℝ) (i : Fin m) (a b : Fin d) (hab : a≠b) :
    centeredRankOne v i a b=v i a*v i b:=by
  simp [centeredRankOne,hab,Matrix.vecMulVec_apply]

 theorem integral_centeredRankOne_entry (i : Fin m) (a b : Fin d) :
    (∫v : Fin m → Fin d → ℝ,centeredRankOne v i a b ∂gaussianSample d m)=0:=by
  by_cases hab : a=b
  · subst b
    simp_rw [centeredRankOne_diagonal]
    exact integral_centeredSquareCoordinate (i,a)
  · simp_rw [centeredRankOne_offdiag _ i a b hab]
    exact integral_pairCoordinateProduct (i,a) (i,b) (by simp [hab])

 theorem integral_centeredRankOne_entries_mul (i j : Fin m) (a b c e : Fin d) :
    (∫v : Fin m → Fin d → ℝ,centeredRankOne v i a b*centeredRankOne v j c e ∂gaussianSample d m)=
      if i=j then (1/(d : ℝ))^2*entryCovariance a b c e else 0:=by
  by_cases hab : a=b
  · subst b
    by_cases hce : c=e
    · subst e
      simp_rw [centeredRankOne_diagonal]
      rw [integral_centeredSquareCoordinate_mul]
      by_cases hij : i=j
      · subst j
        by_cases hac : a=c
        · subst c
          simp [entryCovariance,featureDelta]
          <;>ring
        · simp [entryCovariance,featureDelta,hac]
      · simp [hij,Prod.mk.injEq]
    · simp_rw [centeredRankOne_diagonal,centeredRankOne_offdiag _ j c e hce]
      rw [integral_centeredSquareCoordinate_mul_pair _ (j,c) (j,e) (by simp [hce])]
      by_cases hij : i=j <;> by_cases hac : a=c <;> by_cases hae : a=e <;>
        simp_all [entryCovariance,featureDelta]
  · by_cases hce : c=e
    · subst e
      simp_rw [centeredRankOne_offdiag _ i a b hab,centeredRankOne_diagonal]
      have hfun : (fun v : Fin m → Fin d → ℝ=>
          (v i a*v i b)*centeredSquareCoordinate v (j,c))=
          fun v=>centeredSquareCoordinate v (j,c)*(v i a*v i b):=by funext v;ring
      rw [hfun,integral_centeredSquareCoordinate_mul_pair _ (i,a) (i,b) (by simp [hab])]
      by_cases hij : i=j <;> by_cases hac : a=c <;> by_cases hbc : b=c <;>
        simp_all [entryCovariance,featureDelta]
    · simp_rw [centeredRankOne_offdiag _ i a b hab,centeredRankOne_offdiag _ j c e hce]
      rw [integral_pairCoordinateProduct_mul (i,a) (i,b) (j,c) (j,e) (by simp [hab]) (by simp [hce])]
      simp only [samplePair_eq_iff]
      by_cases hij : i=j
      · subst j
        by_cases hac : a=c <;> by_cases hbe : b=e <;>
          by_cases hae : a=e <;> by_cases hbc : b=c <;>
            simp_all [entryCovariance,featureDelta]
      · simp [hij]

 theorem centeredRow_eq_smul_centeredRankOne (hd : d≠0) (v : Fin m → Fin d → ℝ) (i : Fin m) :
    centeredRow v i=(d : ℝ) • centeredRankOne v i:=by
  have hd0 : (d : ℝ)≠0:=Nat.cast_ne_zero.mpr hd
  simp only [centeredRow,centeredRankOne,smul_sub,smul_smul,mul_inv_cancel₀ hd0,one_smul]

 theorem integral_centeredRow_entry (hd : d≠0) (i : Fin m) (a b : Fin d) :
    (∫v : Fin m → Fin d → ℝ,centeredRow v i a b ∂gaussianSample d m)=0:=by
  simp_rw [centeredRow_eq_smul_centeredRankOne hd,Matrix.smul_apply,smul_eq_mul]
  rw [integral_const_mul,integral_centeredRankOne_entry,mul_zero]

 theorem integral_centeredRow_entries_mul (hd : d≠0) (i j : Fin m) (a b c e : Fin d) :
    (∫v : Fin m → Fin d → ℝ,centeredRow v i a b*centeredRow v j c e ∂gaussianSample d m)=
      if i=j then entryCovariance a b c e else 0:=by
  have hd0 : (d : ℝ)≠0:=Nat.cast_ne_zero.mpr hd
  have he : (fun v : Fin m → Fin d → ℝ=>centeredRow v i a b*centeredRow v j c e)=
      fun v=>(d : ℝ)^2*(centeredRankOne v i a b*centeredRankOne v j c e):=by
    funext v
    rw [centeredRow_eq_smul_centeredRankOne hd,centeredRow_eq_smul_centeredRankOne hd]
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he,integral_const_mul,integral_centeredRankOne_entries_mul]
  by_cases hij : i=j
  · rw [ite_eq_left hij,ite_eq_left hij]
    field_simp [hd0]

  · simp [hij]

 theorem integral_centeredRow_entry_sq (hd : d≠0) (i : Fin m) (a b : Fin d) :
    (∫v : Fin m → Fin d → ℝ,(centeredRow v i a b)^2 ∂gaussianSample d m)=
      1+(if a=b then 1 else 0):=by
  have he : (∫v : Fin m → Fin d → ℝ,(centeredRow v i a b)^2 ∂gaussianSample d m)=
      ∫v : Fin m → Fin d → ℝ,centeredRow v i a b*centeredRow v i a b ∂gaussianSample d m:=
    integral_congr_ae (Filter.Eventually.of_forall (fun v=>pow_two (centeredRow v i a b)))
  rw [he,integral_centeredRow_entries_mul hd,ite_eq_left rfl]
  by_cases hab : a=b
  · subst b
    simp [entryCovariance,featureDelta]
  · simp [entryCovariance,featureDelta,hab,Ne.symm hab]

 theorem integral_centeredRow_frob_self (hd : d≠0) (i : Fin m) :
    (∫v : Fin m → Fin d → ℝ,frobInner (centeredRow v i) (centeredRow v i) ∂gaussianSample d m)=
      (d : ℝ)^2+(d : ℝ):=by
  simp_rw [frobInner_eq_sum,←pow_two]
  rw [integral_finsetSum]
  · apply Eq.trans _ (show (d : ℝ)*((d : ℝ)+1)=(d : ℝ)^2+(d : ℝ) by ring)
    calc
      _=∑a : Fin d,∑b : Fin d,(1+(if a=b then 1 else 0)):=by
        apply Finset.sum_congr rfl
        intro a _
        rw [integral_finsetSum]
        · simp_rw [integral_centeredRow_entry_sq hd]
        · exact fun b _=>((centeredRow_entry_isPolyFn i a b).pow 2).integrable
      _=(d : ℝ)*((d : ℝ)+1):=by simp [Finset.sum_add_distrib];ring
  · intro a _
    exact integrable_finsetSum Finset.univ (fun b _=>((centeredRow_entry_isPolyFn i a b).pow 2).integrable)

 theorem entryCovariance_sq_sum :
    (∑a : Fin d,∑b : Fin d,∑c : Fin d,∑e : Fin d,(entryCovariance a b c e)^2)=
      2*(d : ℝ)*((d : ℝ)+1):=by
  have hp (a b c e : Fin d) : (entryCovariance a b c e)^2=
      (if a=c ∧ b=e then 1 else 0)+(if a=e ∧ b=c then 1 else 0)+
        2*(if a=b ∧ b=c ∧ c=e then 1 else 0):=by
    by_cases hac : a=c <;> by_cases hbe : b=e <;>
      by_cases hae : a=e <;> by_cases hbc : b=c <;>
        simp_all [entryCovariance,featureDelta] <;> norm_num
  simp_rw [hp,ite_and]
  simp only [Finset.sum_add_distrib]
  simp
  <;>ring

end EllipsoidFitting.Graph.WishartProjection

end

/-! ## `projection_independent_rows` -/

section

/-! # Exact independence on the original Gaussian sample rows

Products are grouped by their actual repeated row labels in the genuine
product measure. A singleton centered row kills its contribution; distinct
rows factor exactly. No artificial distinct-label restriction is introduced.
-/
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.WishartProjection
variable {d m : ℕ}

 theorem integral_row_product {A : Type*} [Fintype A] [DecidableEq A]
    (r : A → Fin m) (f : A → (Fin d → ℝ) → ℝ) :
    (∫v : Fin m → Fin d → ℝ,∏a,f a (v (r a)) ∂gaussianSample d m)=
      ∏i : Fin m,∫x : Fin d → ℝ,∏a ∈ Finset.univ.filter (fun a=>r a=i),f a x ∂gaussianPoint d:=by
  have hprod (v : Fin m → Fin d → ℝ) :
      (∏i : Fin m,∏a ∈ Finset.univ.filter (fun a=>r a=i),f a (v i))=
        ∏a,f a (v (r a)):=by
    calc
      _=∏i : Fin m,∏a ∈ Finset.univ.filter (fun a=>r a=i),f a (v (r a)):=by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      _=∏a,f a (v (r a)):=Finset.prod_fiberwise Finset.univ r _
  simp_rw [←hprod]
  exact integral_fintype_prod_eq_prod (μ:=fun _ : Fin m=>gaussianPoint d)
    (fun i (x : Fin d → ℝ)=>∏a ∈ Finset.univ.filter (fun a=>r a=i),f a x)

 theorem integral_row_product_eq_zero_of_singleton
    {A : Type*} [Fintype A] [DecidableEq A]
    (r : A → Fin m) (f : A → (Fin d → ℝ) → ℝ) (a₀ : A)
    (hsingle : ∀a,r a=r a₀→ a=a₀)
    (hmean : (∫x : Fin d → ℝ,f a₀ x ∂gaussianPoint d)=0) :
    (∫v : Fin m → Fin d → ℝ,∏a,f a (v (r a)) ∂gaussianSample d m)=0:=by
  rw [integral_row_product]
  apply Finset.prod_eq_zero (Finset.mem_univ (r a₀))
  have hs : Finset.univ.filter (fun a=>r a=r a₀)={a₀}:=by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hsingle a,fun h=>by subst a;rfl⟩
  simpa only [hs,Finset.prod_singleton] using hmean

 theorem integral_distinct_rows_mul (i j : Fin m) (hij : i≠j)
    (f g : (Fin d → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫v : Fin m → Fin d → ℝ,f (v i)*g (v j) ∂gaussianSample d m)=
      (∫v : Fin m → Fin d → ℝ,f (v i) ∂gaussianSample d m)*
      (∫v : Fin m → Fin d → ℝ,g (v j) ∂gaussianSample d m):=by
  have hind : iIndepFun (fun i : Fin m=>(fun v : Fin m → Fin d → ℝ=>v i))
      (gaussianSample d m):=by
    exact iIndepFun_pi (X:=fun _ : Fin m=>id) (fun _=>aemeasurable_id)
  exact ((hind.indepFun hij).comp hf.measurable hg.measurable).integral_fun_mul_eq_mul_integral
    (hf.comp (continuous_apply i)).aestronglyMeasurable
    (hg.comp (continuous_apply j)).aestronglyMeasurable

noncomputable def singleCenteredRow (x : Fin d → ℝ) : Mat d:=
  (d : ℝ) • vecMulVec x x-(1 : Mat d)

 theorem centeredRow_eq_single (v : Fin m → Fin d → ℝ) (i : Fin m) :
    centeredRow v i=singleCenteredRow (v i):=rfl

 theorem singleCenteredRow_entry_continuous (a b : Fin d) :
    Continuous (fun x : Fin d → ℝ=>singleCenteredRow x a b):=by
  unfold singleCenteredRow
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  fun_prop

 theorem integral_singleCenteredRow_entry (hd : d≠0) (a b : Fin d) :
    (∫x : Fin d → ℝ,singleCenteredRow x a b ∂gaussianPoint d)=0:=by
  have he := integral_comp_eval (μ:=fun _ : Fin 1=>gaussianPoint d) (i:=0)
    (singleCenteredRow_entry_continuous a b).aestronglyMeasurable
  rw [←he]
  exact integral_centeredRow_entry hd (0 : Fin 1) a b

 theorem integral_four_entries_eq_zero_of_singleton (hd : d≠0)
    (r : Fin 4 → Fin m) (a b : Fin 4 → Fin d) (t : Fin 4)
    (ht : ∀u,r u=r t→ u=t) :
    (∫v : Fin m → Fin d → ℝ,∏u : Fin 4,centeredRow v (r u) (a u) (b u)
      ∂gaussianSample d m)=0:=by
  exact integral_row_product_eq_zero_of_singleton r
    (fun u x=>singleCenteredRow x (a u) (b u)) t ht
    (integral_singleCenteredRow_entry hd (a t) (b t))

 theorem integral_distinct_row_entry_pairs (hd : d≠0)
    (i j : Fin m) (hij : i≠j) (a b c e p q r s : Fin d) :
    (∫v : Fin m → Fin d → ℝ,
      (centeredRow v i a b*centeredRow v i c e)*
      (centeredRow v j p q*centeredRow v j r s) ∂gaussianSample d m)=
      entryCovariance a b c e*entryCovariance p q r s:=by
  have h:=integral_distinct_rows_mul i j hij
    (fun x=>singleCenteredRow x a b*singleCenteredRow x c e)
    (fun x=>singleCenteredRow x p q*singleCenteredRow x r s)
    ((singleCenteredRow_entry_continuous a b).mul (singleCenteredRow_entry_continuous c e))
    ((singleCenteredRow_entry_continuous p q).mul (singleCenteredRow_entry_continuous r s))
  change (∫v : Fin m → Fin d → ℝ,
      (centeredRow v i a b*centeredRow v i c e)*
      (centeredRow v j p q*centeredRow v j r s) ∂gaussianSample d m)=
    (∫v : Fin m → Fin d → ℝ,centeredRow v i a b*centeredRow v i c e ∂gaussianSample d m)*
    (∫v : Fin m → Fin d → ℝ,centeredRow v j p q*centeredRow v j r s ∂gaussianSample d m) at h
  rw [h,integral_centeredRow_entries_mul hd,integral_centeredRow_entries_mul hd]
  simp only [ite_true]

end EllipsoidFitting.Graph.WishartProjection

end

/-! ## `projection_four_row_collisions` -/

section

/-! # Exact four-row collisions for the original Wishart Frobenius statistic

The fourth moment retains every repeated row label. Its three pair partitions
are separated from the all-equal correction; all other profiles vanish by
actual Gaussian-row independence and centering.
-/
open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.WishartProjection
variable {d m : ℕ}

noncomputable def rowInner (v : Fin m → Fin d → ℝ) (i j : Fin m) : ℝ:=
  frobInner (centeredRow v i) (centeredRow v j)

 theorem rowInner_comm (v : Fin m → Fin d → ℝ) (i j : Fin m) :
    rowInner v i j=rowInner v j i:=frobInner_comm _ _

 theorem rowInner_isPolyFn (i j : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>rowInner v i j):=by
  unfold rowInner
  simp only [frobInner_eq_sum]
  exact IsPolyFn.sum _ (fun a _=>IsPolyFn.sum _ (fun b _=>
    (centeredRow_entry_isPolyFn i a b).mul (centeredRow_entry_isPolyFn j a b)))

noncomputable def singleRowEnergy (x : Fin d → ℝ) : ℝ:=
  frobInner (singleCenteredRow x) (singleCenteredRow x)

 theorem singleRowEnergy_continuous : Continuous (singleRowEnergy (d:=d)):=by
  unfold singleRowEnergy
  simp only [frobInner_eq_sum]
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  exact (singleCenteredRow_entry_continuous a b).mul (singleCenteredRow_entry_continuous a b)

noncomputable def rowFourthMoment (d : ℕ) : ℝ:=
  ∫x : Fin d → ℝ,(singleRowEnergy x)^2 ∂gaussianPoint d

 theorem integral_rowInner_self_sq (i : Fin m) :
    (∫v : Fin m → Fin d → ℝ,(rowInner v i i)^2 ∂gaussianSample d m)=rowFourthMoment d:=by
  have h := integral_comp_eval (μ:=fun _ : Fin m=>gaussianPoint d) (i:=i)
    (f:=fun x : Fin d → ℝ=>(singleRowEnergy x)^2)
    (singleRowEnergy_continuous.pow 2).aestronglyMeasurable
  have hrow (v : Fin m → Fin d → ℝ) : rowInner v i i=singleRowEnergy (v i) := rfl
  simp only [hrow]
  exact h

 theorem rowFourthMoment_le (hd : 0< d) : rowFourthMoment d≤212*(d : ℝ)^4:=by
  rw [←integral_rowInner_self_sq (0 : Fin 1)]
  exact integral_centeredRow_frob_four_le hd 0

 theorem integral_rowInner (hd : d≠0) (i j : Fin m) :
    (∫v : Fin m → Fin d → ℝ,rowInner v i j ∂gaussianSample d m)=
      if i=j then (d : ℝ)^2+(d : ℝ) else 0:=by
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl]
    exact integral_centeredRow_frob_self hd i
  · rw [ite_eq_right hij]
    unfold rowInner
    simp only [frobInner_eq_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro a _
      rw [integral_finsetSum]
      · simp_rw [integral_centeredRow_entries_mul hd,ite_eq_right hij]
        exact Finset.sum_const_zero
      · exact fun b _=>((centeredRow_entry_isPolyFn i a b).mul
          (centeredRow_entry_isPolyFn j a b)).integrable
    · intro a _
      exact integrable_finsetSum _ (fun b _=>((centeredRow_entry_isPolyFn i a b).mul
        (centeredRow_entry_isPolyFn j a b)).integrable)

 theorem integral_rowInner_diagonal_mul (hd : d≠0) (i j : Fin m) (hij : i≠j) :
    (∫v : Fin m → Fin d → ℝ,rowInner v i i*rowInner v j j ∂gaussianSample d m)=
      ((d : ℝ)^2+(d : ℝ))^2:=by
  have h:=integral_distinct_rows_mul (d:=d) i j hij (singleRowEnergy (d:=d)) (singleRowEnergy (d:=d))
    (singleRowEnergy_continuous (d:=d)) (singleRowEnergy_continuous (d:=d))
  change (∫v : Fin m → Fin d → ℝ,rowInner v i i*rowInner v j j ∂gaussianSample d m)=
    (∫v : Fin m → Fin d → ℝ,rowInner v i i ∂gaussianSample d m)*
    (∫v : Fin m → Fin d → ℝ,rowInner v j j ∂gaussianSample d m) at h
  simpa only [integral_rowInner hd,ite_eq_left rfl,ite_true,pow_two] using h

 theorem integral_rowInner_sq_distinct (hd : d≠0) (i j : Fin m) (hij : i≠j) :
    (∫v : Fin m → Fin d → ℝ,(rowInner v i j)^2 ∂gaussianSample d m)=
      2*(d : ℝ)*((d : ℝ)+1):=by
  have he (v : Fin m → Fin d → ℝ) : (rowInner v i j)^2=
      ∑a : Fin d,∑b : Fin d,∑c : Fin d,∑e : Fin d,
        (centeredRow v i a b*centeredRow v i c e)*
        (centeredRow v j a b*centeredRow v j c e):=by
    simp only [rowInner,frobInner_eq_sum,pow_two,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hp (a b c e : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      (centeredRow v i a b*centeredRow v i c e)*
      (centeredRow v j a b*centeredRow v j c e)):=
    ((centeredRow_entry_isPolyFn i a b).mul (centeredRow_entry_isPolyFn i c e)).mul
      ((centeredRow_entry_isPolyFn j a b).mul (centeredRow_entry_isPolyFn j c e))
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Eq.trans _ entryCovariance_sq_sum
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro c _
        rw [integral_finsetSum]
        · simp_rw [integral_distinct_row_entry_pairs hd i j hij,←pow_two]
        · exact fun e _=>(hp a b c e).integrable
      · exact fun c _=>integrable_finsetSum _ (fun e _=>(hp a b c e).integrable)
    · exact fun b _=>integrable_finsetSum _ (fun c _=>integrable_finsetSum _
        (fun e _=>(hp a b c e).integrable))
  · exact fun a _=>integrable_finsetSum _ (fun b _=>integrable_finsetSum _
      (fun c _=>integrable_finsetSum _ (fun e _=>(hp a b c e).integrable)))

private theorem four_rows_singleton (i j k l : Fin m)
    (hp : ¬((i=j ∧ k=l) ∨ (i=k ∧ j=l) ∨ (i=l ∧ j=k))) :
    ∃t : Fin 4,∀u : Fin 4,(![i,j,k,l] u)=(![i,j,k,l] t)→ u=t:=by
  by_cases hij : i=j
  · subst j
    have hkl : k≠l:=by intro h;exact hp (Or.inl ⟨rfl,h⟩)
    by_cases hki : k=i
    · refine ⟨3,?_⟩
      intro u hu
      fin_cases u <;> simp_all
    · refine ⟨2,?_⟩
      intro u hu
      fin_cases u <;> simp_all
  · by_cases hik : i=k
    · subst k
      have hjl : j≠l:=by intro h;exact hp (Or.inr (Or.inl ⟨rfl,h⟩))
      refine ⟨1,?_⟩
      intro u hu
      fin_cases u <;> simp_all
    · by_cases hil : i=l
      · subst l
        have hjk : j≠k:=by intro h;exact hp (Or.inr (Or.inr ⟨rfl,h⟩))
        refine ⟨1,?_⟩
        intro u hu
        fin_cases u <;> simp_all
      · refine ⟨0,?_⟩
        intro u hu
        fin_cases u <;> simp_all

 theorem integral_rowInner_mul_eq_zero_of_unpaired (hd : d≠0)
    (i j k l : Fin m) (hp : ¬((i=j ∧ k=l) ∨ (i=k ∧ j=l) ∨ (i=l ∧ j=k))) :
    (∫v : Fin m → Fin d → ℝ,rowInner v i j*rowInner v k l ∂gaussianSample d m)=0:=by
  obtain ⟨t,ht⟩:=four_rows_singleton i j k l hp
  have he (v : Fin m → Fin d → ℝ) : rowInner v i j*rowInner v k l=
      ∑a : Fin d,∑b : Fin d,∑c : Fin d,∑e : Fin d,
        ∏u : Fin 4,centeredRow v (![i,j,k,l] u) (![a,a,c,c] u) (![b,b,e,e] u):=by
    simp only [rowInner,frobInner_eq_sum,Finset.sum_mul_sum,Fin.prod_univ_succ,
      Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.prod_univ_zero,mul_one,mul_assoc]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  have hp (a b c e : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      ∏u : Fin 4,centeredRow v (![i,j,k,l] u) (![a,a,c,c] u) (![b,b,e,e] u)):=
    IsPolyFn.prod _ (fun u _=>centeredRow_entry_isPolyFn _ _ _)
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro b _
      rw [integral_finsetSum]
      · apply Finset.sum_eq_zero
        intro c _
        rw [integral_finsetSum]
        · simp_rw [integral_four_entries_eq_zero_of_singleton hd _ _ _ t ht]
          exact Finset.sum_const_zero
        · exact fun e _=>(hp a b c e).integrable
      · exact fun c _=>integrable_finsetSum _ (fun e _=>(hp a b c e).integrable)
    · exact fun b _=>integrable_finsetSum _ (fun c _=>integrable_finsetSum _
        (fun e _=>(hp a b c e).integrable))
  · exact fun a _=>integrable_finsetSum _ (fun b _=>integrable_finsetSum _
      (fun c _=>integrable_finsetSum _ (fun e _=>(hp a b c e).integrable)))

 theorem integral_rowInner_mul (hd : d≠0) (i j k l : Fin m) :
    (∫v : Fin m → Fin d → ℝ,rowInner v i j*rowInner v k l ∂gaussianSample d m)=
      (((d : ℝ)^2+(d : ℝ))^2)*(if i=j ∧ k=l then 1 else 0)+
      (2*(d : ℝ)*((d : ℝ)+1))*(if i=k ∧ j=l then 1 else 0)+
      (2*(d : ℝ)*((d : ℝ)+1))*(if i=l ∧ j=k then 1 else 0)+
      (rowFourthMoment d-((d : ℝ)^2+(d : ℝ))^2-4*(d : ℝ)*((d : ℝ)+1))*
        (if i=j ∧ j=k ∧ k=l then 1 else 0):=by
  by_cases hp : (i=j ∧ k=l) ∨ (i=k ∧ j=l) ∨ (i=l ∧ j=k)
  · rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · by_cases hik : i=k
      · subst k
        simp only [and_self,ite_true,mul_one,←pow_two,integral_rowInner_self_sq]
        ring
      · rw [integral_rowInner_diagonal_mul hd i k hik]
        simp [hik]
    · by_cases hij : i=j
      · subst j
        simp only [and_self,ite_true,mul_one,←pow_two,integral_rowInner_self_sq]
        ring
      · have he (v : Fin m → Fin d → ℝ) : rowInner v i j*rowInner v i j=(rowInner v i j)^2:=by ring
        simp_rw [he]
        rw [integral_rowInner_sq_distinct hd i j hij]
        simp [hij,Ne.symm hij]
    · by_cases hij : i=j
      · subst j
        simp only [and_self,ite_true,mul_one,←pow_two,integral_rowInner_self_sq]
        ring
      · have he (v : Fin m → Fin d → ℝ) : rowInner v i j*rowInner v j i=(rowInner v i j)^2:=by
          rw [rowInner_comm v j i];ring
        simp_rw [he]
        rw [integral_rowInner_sq_distinct hd i j hij]
        simp [hij,Ne.symm hij]
  · have h₁ : ¬(i=j ∧ k=l):=by tauto
    have h₂ : ¬(i=k ∧ j=l):=by tauto
    have h₃ : ¬(i=l ∧ j=k):=by tauto
    have h₄ : ¬(i=j ∧ j=k ∧ k=l):=by rintro ⟨rfl,rfl,rfl⟩;exact hp (Or.inl ⟨rfl,rfl⟩)
    rw [integral_rowInner_mul_eq_zero_of_unpaired hd i j k l hp]
    simp only [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h₄,mul_zero,add_zero]

end EllipsoidFitting.Graph.WishartProjection

end
