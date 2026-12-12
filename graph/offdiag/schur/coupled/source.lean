import graph.offdiag.schur.tensor_bessel_norm
import graph.mp.weighted_binomial_bound
import graph.offdiag.gram.finite.window_remainder
import graph.finite.paired
import Mathlib.Logic.Equiv.Prod

/-!
# Source

This module collects the following parts, each in its own section:

- `source_primitive_bessel`: Uniform local squared norms for the ACTUAL triangular source/response coefficient. The response polynomial depends on the same signed source mode. A source-injective fiber is summed geometrically, so 
- `source_tensor_contraction`: The source mode and response mode share every paired coordinate. Their signed triangular coefficient is formed before tensor contraction. Only actual physical loops and excess physical incidences pay 
-/

/-! ## `source_primitive_bessel` -/

section

/-! Uniform local squared norms for the ACTUAL triangular source/response
coefficient. The response polynomial depends on the same signed source
mode. A source-injective fiber is summed geometrically, so varying the
polynomial on that fiber introduces no source-cutoff loss. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse MPForcedRecurrence

noncomputable def coupledRawPrimitiveMode (d m : ℕ) (γ : ℝ) (N r q : ℕ) : ℝ :=
  (-1 : ℝ)^r * mpSeriesCoefficientFunctional
    (HorizontalMPEvolution.rawMPPrimitivePolynomial γ (N-r))
    (gramIndependentGapWeightSeries d m *
      (PowerSeries.X * gramIndependentGapWeightSeries d m)^q)

private theorem coupledPrimitive_sign_sq (r : ℕ) : ((-1 : ℝ)^r)^2=1 := by
  rw [←pow_mul, Nat.mul_comm r 2, pow_mul]
  norm_num

private theorem coupledPrimitive_mode_sq (d m : ℕ) (γ : ℝ) (N r q : ℕ) :
    (coupledRawPrimitiveMode d m γ N r q)^2 =
      (mpSeriesCoefficientFunctional
        (HorizontalMPEvolution.rawMPPrimitivePolynomial γ (N-r))
        (gramIndependentGapWeightSeries d m *
          (PowerSeries.X * gramIndependentGapWeightSeries d m)^q))^2 := by
  unfold coupledRawPrimitiveMode
  rw [mul_pow, coupledPrimitive_sign_sq, one_mul]

private theorem coupledPrimitive_weight_bounds {d : ℕ} (hd : 2000≤ d)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4) :
    0≤ gramFiniteFeatureScale d*γ ∧ gramFiniteFeatureScale d*γ≤3/4 := by
  have ha0 := (gramFiniteFeatureScale_pos (by omega : 1< d)).le
  have ha1 : gramFiniteFeatureScale d≤1 := by
    rw [gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1< d)]
    have hi : 0≤(d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  refine ⟨mul_nonneg ha0 (by linarith), ?_⟩
  calc
    _≤1*γ:=mul_le_mul_of_nonneg_right ha1 (by linarith)
    _≤3/4:=by simpa only [one_mul] using hγ1

private theorem coupledPrimitive_geometric_mass {W : ℝ}
    (hW : 0≤ W) (hW1 : W≤3/4) (S : Finset ℕ) : ∑r∈S,W^r≤4 := by
  calc
    _≤∑r∈S,(3/4 : ℝ)^r:=Finset.sum_le_sum (fun r _=>pow_le_pow_left₀ hW hW1 r)
    _≤4:=by
      have hh:=finite_geometric_mass_le (by norm_num : (0 : ℝ)≤3/4)
        (by norm_num : (3/4 : ℝ)<1) S
      norm_num at hh
      exact hh

/-- A response mode retains the source weight while its own signed
polynomial coefficients are controlled by the genuine MP Bessel bound. -/
theorem coupledRawPrimitiveMode_weighted_sq_le {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (N r q : ℕ) :
    (gramFiniteFeatureScale d*γ)^(r+q)*(coupledRawPrimitiveMode d m γ N r q)^2≤
      (gramFiniteFeatureScale d*γ)^r*(4*17440^2) := by
  obtain ⟨hW,_⟩:=coupledPrimitive_weight_bounds hd hγ hγ1
  have hh:=gramIndependentGapWeightSeries_raw_primitive_mode_sq_le
    hd hm hcal hγ hγ1 (N-r) q
  rw [coupledPrimitive_mode_sq, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg hW r)

/-- The full source mode and response mode are jointly bounded without
an exponential or a linear loss in either cutoff. The triangular N-r
polynomial and the original source sign are kept in the squared norm. -/
theorem coupledRawPrimitiveMode_rectangular_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (N : ℕ) (S T : Finset ℕ) :
    (∑r∈S,∑q∈T,(gramFiniteFeatureScale d*γ)^(r+q)*
      (coupledRawPrimitiveMode d m γ N r q)^2)≤16*17440^2 := by
  obtain ⟨hW,hW1⟩:=coupledPrimitive_weight_bounds hd hγ hγ1
  have hrow (r : ℕ) :
      (∑q∈T,(gramFiniteFeatureScale d*γ)^(r+q)*
        (coupledRawPrimitiveMode d m γ N r q)^2)≤
      (gramFiniteFeatureScale d*γ)^r*(4*17440^2) := by
    simp_rw [coupledPrimitive_mode_sq, pow_add, mul_assoc]
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (gramIndependentGapWeightSeries_raw_primitive_bessel hd hm hcal hγ hγ1 (N-r) T)
      (pow_nonneg hW r)
  calc
    _≤∑r∈S,(gramFiniteFeatureScale d*γ)^r*(4*17440^2):=
      Finset.sum_le_sum (fun r _=>hrow r)
    _=(∑r∈S,(gramFiniteFeatureScale d*γ)^r)*(4*17440^2):=(Finset.sum_mul _ _ _).symm
    _≤4*(4*17440^2):=mul_le_mul_of_nonneg_right
      (coupledPrimitive_geometric_mass hW hW1 S) (by positivity)
    _=16*17440^2:=by ring

/-- A single genuine source-injective fiber permits an arbitrary response
mode, even when its polynomial changes at every point of the fiber.
The finite source set is computed by the map; no fiber count is assumed. -/
theorem coupledRawPrimitiveMode_source_injective_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {A : Type*} (S : Finset A) (N : ℕ) (source response : A→ℕ)
    (hinj : Set.InjOn source S) :
    (∑a∈S,(gramFiniteFeatureScale d*γ)^(source a+response a)*
      (coupledRawPrimitiveMode d m γ N (source a) (response a))^2)≤16*17440^2 := by
  obtain ⟨hW,hW1⟩:=coupledPrimitive_weight_bounds hd hγ hγ1
  have hgeom : (∑a∈S,(gramFiniteFeatureScale d*γ)^(source a))≤4 := by
    have hh:=coupledPrimitive_geometric_mass hW hW1 (S.image source)
    rw [Finset.sum_image hinj] at hh
    exact hh
  calc
    _≤∑a∈S,(gramFiniteFeatureScale d*γ)^(source a)*(4*17440^2):=
      Finset.sum_le_sum (fun a _=>coupledRawPrimitiveMode_weighted_sq_le
        hd hm hcal hγ hγ1 N (source a) (response a))
    _=(∑a∈S,(gramFiniteFeatureScale d*γ)^(source a))*(4*17440^2):=
      (Finset.sum_mul _ _ _).symm
    _≤4*(4*17440^2):=mul_le_mul_of_nonneg_right hgeom (by positivity)
    _=16*17440^2:=by ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_tensor_contraction` -/

section

/-! The source mode and response mode share every paired coordinate.
Their signed triangular coefficient is formed before tensor contraction.
Only actual physical loops and excess physical incidences pay a cap. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteUniformAverage

private theorem coupledTensor_weight_bounds {d : ℕ} (hd : 2000≤ d)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4) :
    0≤ gramFiniteFeatureScale d*γ ∧gramFiniteFeatureScale d*γ≤1 := by
  have ha0:=(gramFiniteFeatureScale_pos (by omega : 1< d)).le
  have ha1 : gramFiniteFeatureScale d≤1 := by
    rw [gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1< d)]
    have hi : 0≤(d : ℝ)⁻¹:=inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  refine ⟨mul_nonneg ha0 (by linarith),?_⟩
  calc
    _≤1*γ:=mul_le_mul_of_nonneg_right ha1 (by linarith)
    _≤1:=by linarith

private theorem coupledTensor_sign_sq (r : ℕ) : ((-1 : ℝ)^r)^2=1 := by
  rw [←pow_mul,Nat.mul_comm r 2,pow_mul]
  norm_num

theorem coupledTensor_mode_sq (d m : ℕ) (γ : ℝ) (N r q : ℕ) :
    (coupledRawPrimitiveMode d m γ N r q)^2=
      (mpSeriesCoefficientFunctional
        (HorizontalMPEvolution.rawMPPrimitivePolynomial γ (N-r))
        (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^q))^2 := by
  unfold coupledRawPrimitiveMode
  rw [mul_pow,coupledTensor_sign_sq,one_mul]

private theorem coupledTensor_response_injective_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {A : Type*} (S : Finset A) (N r : ℕ) (response : A→ℕ)
    (hinj : Set.InjOn response S) :
    (∑a∈S,(gramFiniteFeatureScale d*γ)^(r+response a)*
      (coupledRawPrimitiveMode d m γ N r (response a))^2)≤4*17440^2 := by
  obtain ⟨hW,hW1⟩:=coupledTensor_weight_bounds hd hγ hγ1
  have hh:=gramIndependentGapWeightSeries_raw_primitive_bessel
    hd hm hcal hγ hγ1 (N-r) (S.image response)
  rw [Finset.sum_image hinj] at hh
  simp_rw [coupledTensor_mode_sq,pow_add,mul_assoc]
  rw [←Finset.mul_sum]
  calc
    _≤(gramFiniteFeatureScale d*γ)^r*(4*17440^2):=
      mul_le_mul_of_nonneg_left hh (pow_nonneg hW r)
    _≤1*(4*17440^2):=mul_le_mul_of_nonneg_right (pow_le_one₀ hW hW1) (by positivity)
    _=4*17440^2:=one_mul _

private theorem coupledTensor_affine_at {E : Type*} [Fintype E] (i : E)
    (c : E→ℕ) (n L : ℕ) (x : {j : E //j≠i}→ Fin (L+1)) (a : Fin (L+1)) :
    n+∑j : E,c j*((Equiv.funSplitAt i (Fin (L+1))).symm (a,x) j).val=
      n+c i*a.val+∑j∈Finset.univ.erase i,
        c j*((Equiv.funSplitAt i (Fin (L+1))).symm (0,x) j).val := by
  let e:=Equiv.funSplitAt i (Fin (L+1))
  have hrest : (∑j∈Finset.univ.erase i,c j*(e.symm (a,x) j).val)=
      ∑j∈Finset.univ.erase i,c j*(e.symm (0,x) j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j≠i:=(Finset.mem_erase.mp hj).1
    simp only [e,Equiv.funSplitAt_symm_apply,dite_eq_right hji]
  have hea : e.symm (a,x) i=a:=by simp [e,Equiv.funSplitAt_symm_apply]
  change n+∑j : E,c j*(e.symm (a,x) j).val=
    n+c i*a.val+∑j∈Finset.univ.erase i,c j*(e.symm (0,x) j).val
  rw [←Finset.add_sum_erase (Finset.univ : Finset E)
    (fun j=>c j*(e.symm (a,x) j).val) (Finset.mem_univ i),hea,hrest]
  omega

private theorem coupledTensor_affine_injective {E : Type*} [Fintype E] (i : E)
    (c : E→ℕ) (hc : 0< c i) (n L : ℕ) (x : {j : E //j≠i}→ Fin (L+1)) :
    Function.Injective (fun a : Fin (L+1)=>n+∑j : E,
      c j*((Equiv.funSplitAt i (Fin (L+1))).symm (a,x) j).val) := by
  intro a b hab
  change n+∑j : E,c j*((Equiv.funSplitAt i (Fin (L+1))).symm (a,x) j).val=
    n+∑j : E,c j*((Equiv.funSplitAt i (Fin (L+1))).symm (b,x) j).val at hab
  have ha:=coupledTensor_affine_at i c n L x a
  have hb:=coupledTensor_affine_at i c n L x b
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_left hc
  omega

/-- A physical incidence changes at least one of the two genuine modes.
The changing source case keeps the response polynomial coupled to it. -/
theorem coupledRawPrimitiveMode_affine_tensor_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {E : Type*} [Fintype E] (cS cQ : E→ℕ) (hc : ∀i,0< cS i+cQ i)
    (N nS nQ L : ℕ) :
    (∑r : E→ Fin (L+1),
      (gramFiniteFeatureScale d*γ)^((nS+∑j : E,cS j*(r j).val)+(nQ+∑j : E,cQ j*(r j).val))*
        (coupledRawPrimitiveMode d m γ N
          (nS+∑j : E,cS j*(r j).val) (nQ+∑j : E,cQ j*(r j).val))^2)≤
      (L+1 : ℝ)^(Fintype.card E-1)*(16*17440^2) := by
  by_cases he : Fintype.card E=0
  · let : IsEmpty E:=Fintype.card_eq_zero_iff.mp he
    obtain ⟨hW,hW1⟩:=coupledTensor_weight_bounds hd hγ hγ1
    have hh:=coupledRawPrimitiveMode_weighted_sq_le hd hm hcal hγ hγ1 N nS nQ
    have hh' : (gramFiniteFeatureScale d*γ)^(nS+nQ)*
        (coupledRawPrimitiveMode d m γ N nS nQ)^2≤16*17440^2 := by
      calc
        _≤(gramFiniteFeatureScale d*γ)^nS*(4*17440^2):=hh
        _≤1*(4*17440^2):=mul_le_mul_of_nonneg_right (pow_le_one₀ hW hW1) (by positivity)
        _≤16*17440^2:=by norm_num
    simpa [he] using hh'
  · let i : E:=Classical.choice (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero he))
    let e:=Equiv.funSplitAt i (Fin (L+1))
    have hcard : Fintype.card {j : E //j≠i}=Fintype.card E-1:=by
      simpa only [Fintype.card_unique] using Fintype.card_subtype_compl (fun j : E=>j=i)
    have hf (x : {j : E //j≠i}→ Fin (L+1)) :
        (∑a : Fin (L+1),
          (gramFiniteFeatureScale d*γ)^((nS+∑j : E,cS j*(e.symm (a,x) j).val)+
            (nQ+∑j : E,cQ j*(e.symm (a,x) j).val))*
          (coupledRawPrimitiveMode d m γ N
            (nS+∑j : E,cS j*(e.symm (a,x) j).val)
            (nQ+∑j : E,cQ j*(e.symm (a,x) j).val))^2)≤16*17440^2 := by
      by_cases hs : 0< cS i
      · exact coupledRawPrimitiveMode_source_injective_bessel hd hm hcal hγ hγ1
          Finset.univ N
          (fun a=>nS+∑j : E,cS j*(e.symm (a,x) j).val)
          (fun a=>nQ+∑j : E,cQ j*(e.symm (a,x) j).val)
          (coupledTensor_affine_injective i cS hs nS L x).injOn
      · have hs0 : cS i=0:=by omega
        have hq : 0< cQ i:=by have hh:=hc i;omega
        let r0:=nS+∑j : E,cS j*(e.symm (0,x) j).val
        have hconst (a : Fin (L+1)) : nS+∑j : E,cS j*(e.symm (a,x) j).val=r0 := by
          have ha:=coupledTensor_affine_at i cS nS L x a
          have hb:=coupledTensor_affine_at i cS nS L x 0
          change nS+∑j : E,cS j*(e.symm (a,x) j).val=
            nS+∑j : E,cS j*(e.symm (0,x) j).val
          dsimp only [e] at ha hb ⊢
          simp only [hs0,zero_mul,add_zero] at ha hb
          omega
        simp_rw [hconst]
        exact (coupledTensor_response_injective_bessel hd hm hcal hγ hγ1 Finset.univ N r0
          (fun a=>nQ+∑j : E,cQ j*(e.symm (a,x) j).val)
          (coupledTensor_affine_injective i cQ hq nQ L x).injOn).trans (by norm_num)
    calc
      _=∑z : Fin (L+1)×({j : E //j≠i}→ Fin (L+1)),
        (gramFiniteFeatureScale d*γ)^((nS+∑j : E,cS j*(e.symm z j).val)+
          (nQ+∑j : E,cQ j*(e.symm z j).val))*
        (coupledRawPrimitiveMode d m γ N
          (nS+∑j : E,cS j*(e.symm z j).val)
          (nQ+∑j : E,cQ j*(e.symm z j).val))^2 :=
            (Equiv.sum_comp e.symm (fun r : E → Fin (L+1) =>
              (gramFiniteFeatureScale d*γ)^((nS+∑j : E,cS j*(r j).val)+
                (nQ+∑j : E,cQ j*(r j).val))*
              (coupledRawPrimitiveMode d m γ N
                (nS+∑j : E,cS j*(r j).val) (nQ+∑j : E,cQ j*(r j).val))^2)).symm
      _=∑x : {j : E //j≠i}→ Fin (L+1),∑a : Fin (L+1),
        (gramFiniteFeatureScale d*γ)^((nS+∑j : E,cS j*(e.symm (a,x) j).val)+
          (nQ+∑j : E,cQ j*(e.symm (a,x) j).val))*
        (coupledRawPrimitiveMode d m γ N
          (nS+∑j : E,cS j*(e.symm (a,x) j).val)
          (nQ+∑j : E,cQ j*(e.symm (a,x) j).val))^2 := by
        rw [Fintype.sum_prod_type,Finset.sum_comm]
      _≤∑_x : {j : E //j≠i}→ Fin (L+1),(16*17440^2 : ℝ):=
        Finset.sum_le_sum (fun x _=>hf x)
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,
        Fintype.card_fin,hcard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

/-- The concrete triangular cutoff is retained inside the signed local
factor; false gives the uncut literal coupled mode. -/
noncomputable def coupledRawPrimitiveTensorMode (triangular : Bool)
    (d m : ℕ) (γ : ℝ) (N r q : ℕ) : ℝ :=
  if triangular=true ∧N< r then 0 else coupledRawPrimitiveMode d m γ N r q

private theorem coupledTensor_cut_sq_le (triangular : Bool)
    (d m : ℕ) (γ : ℝ) (N r q : ℕ) :
    (coupledRawPrimitiveTensorMode triangular d m γ N r q)^2≤
      (coupledRawPrimitiveMode d m γ N r q)^2 := by
  unfold coupledRawPrimitiveTensorMode
  split_ifs
  · simpa using (sq_nonneg (coupledRawPrimitiveMode d m γ N r q))
  · exact le_rfl

theorem coupledRawPrimitiveMode_affine_sqrt_tensor_norm {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {E : Type*} [Fintype E] (cS cQ : E→ℕ) (hc : ∀i,0< cS i+cQ i)
    (triangular : Bool) (N nS nQ L : ℕ) :
    (∑r : E→ Fin (L+1),
      ((Real.sqrt (gramFiniteFeatureScale d*γ))^((nS+∑j : E,cS j*(r j).val)+
        (nQ+∑j : E,cQ j*(r j).val))*coupledRawPrimitiveTensorMode triangular d m γ N
          (nS+∑j : E,cS j*(r j).val) (nQ+∑j : E,cQ j*(r j).val))^2)≤
      (L+1 : ℝ)^(Fintype.card E-1)*(16*17440^2) := by
  obtain ⟨hW,_⟩:=coupledTensor_weight_bounds hd hγ hγ1
  have hs (k : ℕ) : ((Real.sqrt (gramFiniteFeatureScale d*γ))^k)^2=
      (gramFiniteFeatureScale d*γ)^k := by
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt hW]
  have hsquare (k : ℕ) (z : ℝ) :
      ((Real.sqrt (gramFiniteFeatureScale d*γ))^k*z)^2=
        (gramFiniteFeatureScale d*γ)^k*z^2 := by rw [mul_pow,hs]
  simp_rw [hsquare]
  apply le_trans _ (coupledRawPrimitiveMode_affine_tensor_bessel
    hd hm hcal hγ hγ1 cS cQ hc N nS nQ L)
  apply Finset.sum_le_sum
  intro r _
  exact mul_le_mul_of_nonneg_left (coupledTensor_cut_sq_le triangular d m γ N _ _)
    (pow_nonneg hW _)

/-- Both source and response modes use the same physical incident
coordinate, with the actual copy-side multiplicities. -/
noncomputable def coupledPhysicalMode {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V⊕V) (base : V⊕V→ℕ) (v : V) (copy : V⊕V)
    (r : incidentCoordinates ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt) v→ℕ) : ℕ :=
  base copy+∑e : incidentCoordinates ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt) v,
    incidentMultiplicity src tgt copy e*r e

private theorem coupledTensor_multiplicities {E V : Type*} [Fintype E]
    (src tgt : E→ V⊕V) (v : V) (e : E) :
    incidentMultiplicity src tgt (.inl v) e+incidentMultiplicity src tgt (.inr v) e=
      incidentMultiplicity ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt) v e := by
  rcases hs : src e with a|a <;> rcases ht : tgt e with b|b <;>
    by_cases ha : a=v <;> by_cases hb : b=v <;>
    simp [incidentMultiplicity,Function.comp_apply,hs,ht,ha,hb]

private theorem coupledTensor_incident_full_sum {E C : Type*} [Fintype E] [Fintype C]
    (src tgt : E→ C) (base : C→ℕ) (c : C) (r : E→ℕ) :
    incidentMode src tgt base c (fun e=>r e)=
      base c+∑e : E,incidentMultiplicity src tgt c e*r e := by
  unfold incidentMode
  congr 1
  rw [Finset.sum_coe_sort (incidentCoordinates src tgt c)
    (fun e : E=>incidentMultiplicity src tgt c e*r e)]
  unfold incidentCoordinates
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : src e=c <;> by_cases ht : tgt e=c <;>
    simp [incidentMultiplicity,hs,ht]

private theorem coupledPhysicalMode_global {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V⊕V) (base : V⊕V→ℕ) (v : V) (copy : V⊕V)
    (r : E→ℕ) (hv : Sum.elim id id copy=v) :
    coupledPhysicalMode src tgt base v copy (fun e=>r e)=
      incidentMode src tgt base copy (fun e=>r e) := by
  rw [coupledTensor_incident_full_sum]
  unfold coupledPhysicalMode
  congr 1
  rw [Finset.sum_coe_sort
    (incidentCoordinates ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt) v)
    (fun e : E=>incidentMultiplicity src tgt copy e*r e)]
  unfold incidentCoordinates
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hp : Sum.elim id id (src e)=v ∨Sum.elim id id (tgt e)=v
  · simp only [Function.comp_apply,hp,ite_true]
  · have hs : src e≠copy:=fun h=>hp (Or.inl (by rw [h];exact hv))
    have ht : tgt e≠copy:=fun h=>hp (Or.inr (by rw [h];exact hv))
    simp only [Function.comp_apply,hp,ite_false,incidentMultiplicity,hs,ht,zero_add,zero_mul]

private theorem coupledTensor_sum_le_instance {X : Type*} {FX GX : Fintype X}
    (f : X→ℝ) (C : ℝ) (h : (∑x∈@Finset.univ X FX,f x)≤ C) :
    (∑x∈@Finset.univ X GX,f x)≤ C := by
  have hx : FX=GX:=Subsingleton.elim _ _
  cases hx
  exact h

theorem coupledRawPrimitiveMode_physical_incident_sqrt_norm {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V⊕V) (base : V⊕V→ℕ) (v : V) (triangular : Bool) (N L : ℕ) :
    (∑r : incidentCoordinates ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt) v→ Fin (L+1),
      ((Real.sqrt (gramFiniteFeatureScale d*γ))^
        (coupledPhysicalMode src tgt base v (.inl v) (fun e=>(r e).val)+
          coupledPhysicalMode src tgt base v (.inr v) (fun e=>(r e).val))*
        coupledRawPrimitiveTensorMode triangular d m γ N
          (coupledPhysicalMode src tgt base v (.inl v) (fun e=>(r e).val))
          (coupledPhysicalMode src tgt base v (.inr v) (fun e=>(r e).val)))^2)≤
      (L+1 : ℝ)^((incidentCoordinates ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt) v).card-1)*
        (16*17440^2) := by
  have hc (e : incidentCoordinates ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt) v) :
      0< incidentMultiplicity src tgt (.inl v) e+incidentMultiplicity src tgt (.inr v) e := by
    rw [coupledTensor_multiplicities]
    exact incidentMultiplicity_pos _ _ v e
  apply coupledTensor_sum_le_instance
  simpa only [Fintype.card_coe,coupledPhysicalMode] using
    coupledRawPrimitiveMode_affine_sqrt_tensor_norm hd hm hcal hγ hγ1
      (fun e : incidentCoordinates ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt) v=>
        incidentMultiplicity src tgt (.inl v) e)
      (fun e : incidentCoordinates ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt) v=>
        incidentMultiplicity src tgt (.inr v) e) hc triangular N (base (.inl v)) (base (.inr v)) L

/-- Shared source/response lengths are summed once, keeping the original
source sign and polynomial N-source before Cauchy--Schwarz. The Boolean
switch permits the genuine local source<=N triangular cutoff. -/
theorem coupledRawPrimitiveMode_paired_contraction {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {V : Type*} [Fintype V] (n L : ℕ) (src tgt : Fin n→ V⊕V)
    (base : V⊕V→ℕ) (triangular : Bool) (N : ℕ) :
    (gramFiniteFeatureScale d*γ)^(∑c : V⊕V,base c)*
      (∑r : Fin n→ Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑e : Fin n,(r e).val)*
        ∏v : V,coupledRawPrimitiveTensorMode triangular d m γ N
          (incidentMode src tgt base (.inl v) (fun e=>(r e).val))
          (incidentMode src tgt base (.inr v) (fun e=>(r e).val)))^2≤
      (L+1 : ℝ)^((loopCoordinates ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt)).card+
        ∑v : V,((incidentCoordinates ((Sum.elim id id)∘src) ((Sum.elim id id)∘tgt) v).card-1))*
          (16*17440^2 : ℝ)^Fintype.card V := by
  let W : ℝ:=gramFiniteFeatureScale d*γ
  let ps : Fin n→ V:=(Sum.elim id id)∘src
  let pt : Fin n→ V:=(Sum.elim id id)∘tgt
  let f : (v : V)→(incidentCoordinates ps pt v→ Fin (L+1))→ℝ:=fun v r=>
    (Real.sqrt W)^(coupledPhysicalMode src tgt base v (.inl v) (fun e=>(r e).val)+
      coupledPhysicalMode src tgt base v (.inr v) (fun e=>(r e).val))*
      coupledRawPrimitiveTensorMode triangular d m γ N
        (coupledPhysicalMode src tgt base v (.inl v) (fun e=>(r e).val))
        (coupledPhysicalMode src tgt base v (.inr v) (fun e=>(r e).val))
  have hW : 0≤ W:=(coupledTensor_weight_bounds hd hγ hγ1).1
  have hs (k : ℕ) : ((Real.sqrt W)^k)^2=W^k := by
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt hW]
  have hlocal (v : V) : (∑r : incidentCoordinates ps pt v→ Fin (L+1),(f v r)^2)≤
      (L+1 : ℝ)^((incidentCoordinates ps pt v).card-1)*(16*17440^2) := by
    have ht:=coupledRawPrimitiveMode_physical_incident_sqrt_norm
      hd hm hcal hγ hγ1 src tgt base v triangular N L
    apply coupledTensor_sum_le_instance
    dsimp only [f,W,ps,pt]
    exact ht
  have hprod : (∏v : V,∑r : incidentCoordinates ps pt v→ Fin (L+1),(f v r)^2)≤
      ∏v : V,(L+1 : ℝ)^((incidentCoordinates ps pt v).card-1)*(16*17440^2) := by
    apply Finset.prod_le_prod₀
    · intro v _;exact Finset.sum_nonneg (fun r _=>sq_nonneg (f v r))
    · intro v _;exact hlocal v
  have hraw:=paired_tensor_contraction_sq_le n ps pt f
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hraw
  have hh:=hraw.trans (mul_le_mul_of_nonneg_left hprod
    (pow_nonneg (by positivity : (0 : ℝ)≤ L+1) _))
  have heval (v : V) (r : Fin n→ Fin (L+1)) :
      f v (fun e=>r e)=(Real.sqrt W)^(
        incidentMode src tgt base (.inl v) (fun e=>(r e).val)+
        incidentMode src tgt base (.inr v) (fun e=>(r e).val))*
        coupledRawPrimitiveTensorMode triangular d m γ N
          (incidentMode src tgt base (.inl v) (fun e=>(r e).val))
          (incidentMode src tgt base (.inr v) (fun e=>(r e).val)) := by
    dsimp only [f]
    rw [coupledPhysicalMode_global src tgt base v (.inl v) (fun e=>(r e).val) rfl,
      coupledPhysicalMode_global src tgt base v (.inr v) (fun e=>(r e).val) rfl]
  have hweight (r : Fin n→ Fin (L+1)) :
      (∏v : V,(Real.sqrt W)^(incidentMode src tgt base (.inl v) (fun e=>(r e).val)+
        incidentMode src tgt base (.inr v) (fun e=>(r e).val)))=
        (Real.sqrt W)^(∑c : V⊕V,base c)*W^(∑e : Fin n,(r e).val) := by
    calc
      _=∏c : V⊕V,(Real.sqrt W)^(incidentMode src tgt base c (fun e=>(r e).val)) := by
        rw [Fintype.prod_sum_type]
        simp_rw [pow_add]
        exact Finset.prod_mul_distrib
      _=_:=prod_incident_mode_sqrt_weights src tgt base (fun e=>(r e).val) hW
  have heq : (∑r : Fin n→ Fin (L+1),∏v : V,f v (fun e=>r e))=
      (Real.sqrt W)^(∑c : V⊕V,base c)*
        (∑r : Fin n→ Fin (L+1),W^(∑e : Fin n,(r e).val)*
          ∏v : V,coupledRawPrimitiveTensorMode triangular d m γ N
            (incidentMode src tgt base (.inl v) (fun e=>(r e).val))
            (incidentMode src tgt base (.inr v) (fun e=>(r e).val))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp_rw [heval]
    rw [Finset.prod_mul_distrib,hweight]
    ring
  rw [heq,mul_pow,hs] at hh
  have hr : (L+1 : ℝ)^(loopCoordinates ps pt).card*
      (∏v : V,(L+1 : ℝ)^((incidentCoordinates ps pt v).card-1)*(16*17440^2))=
        (L+1 : ℝ)^((loopCoordinates ps pt).card+
          ∑v : V,((incidentCoordinates ps pt v).card-1))*(16*17440^2 : ℝ)^Fintype.card V := by
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,pow_add,Finset.prod_const,Finset.card_univ]
    ring
  rw [hr] at hh
  exact hh

end EllipsoidFitting.Graph.CompressedLiftGram

end
