import graph.mp.rescaled_root_coefficient_bessel
import graph.offdiag.schur.tensor_bessel_norm
import graph.finite.paired
import graph.offdiag.gram.finite.window_remainder

/-! Shared clean lengths with the protected-endpoint ROOT response.
All original polynomial signs stay inside the whole incidence-network
sum. The exact finite-feature base weight and loop/cap cost are retained. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteUniformAverage

 theorem gramLocalTreeWeightSeries_root_affine_tensor_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB0 : 0≤ B) (p : ℝ[X]) {E : Type*} [Fintype E]
    (c : E → ℕ) (hc : ∀i,0 < c i) (n L : ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑r : E → Fin (L+1),(gramFiniteFeatureScale d*γ)^(n+∑j : E,c j*(r j).val)*
      (mpSeriesCoefficientFunctional p (gramLocalTreeWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(n+∑j : E,c j*(r j).val)))^2)≤
      (L+1 : ℝ)^(Fintype.card E-1)*B^2:=by
  classical
  by_cases he : Fintype.card E=0
  · let : IsEmpty E:=(Fintype.card_eq_zero_iff).mp he
    have hh:=gramLocalTreeWeightSeries_root_window_bessel hd hm hcal hγ hγ1 hB0 p ({n} : Finset ℕ) hB
    simpa [he] using hh
  · have hp : Nonempty E:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero he)
    let i : E:=Classical.choice hp
    exact sum_affine_modes_le i c (hc i) n L
      (fun k=>(gramFiniteFeatureScale d*γ)^k*(mpSeriesCoefficientFunctional p
        (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k))^2)
      (B^2) (fun S=>gramLocalTreeWeightSeries_root_window_bessel hd hm hcal hγ hγ1 hB0 p S hB)

 theorem gramLocalTreeWeightSeries_root_sqrt_tensor_norm {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB0 : 0≤ B) (p : ℝ[X]) {E : Type*} [Fintype E]
    (c : E → ℕ) (hc : ∀i,0 < c i) (n L : ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑r : E → Fin (L+1),((Real.sqrt (gramFiniteFeatureScale d*γ))^(n+∑j : E,c j*(r j).val)*
      mpSeriesCoefficientFunctional p (gramLocalTreeWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(n+∑j : E,c j*(r j).val)))^2)≤
      (L+1 : ℝ)^(Fintype.card E-1)*B^2:=by
  have hW : 0≤ gramFiniteFeatureScale d*γ:=mul_nonneg
    (gramFiniteFeatureScale_pos (by omega : 1 < d)).le (by linarith)
  have hs (k : ℕ) : ((Real.sqrt (gramFiniteFeatureScale d*γ))^k)^2=
      (gramFiniteFeatureScale d*γ)^k:=by
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt hW]
  have hmul (k : ℕ) (z : ℝ) :
      ((Real.sqrt (gramFiniteFeatureScale d*γ))^k*z)^2=
        (gramFiniteFeatureScale d*γ)^k*z^2:=by rw [mul_pow,hs]
  simp_rw [hmul]
  exact gramLocalTreeWeightSeries_root_affine_tensor_bessel hd hm hcal hγ hγ1 hB0 p c hc n L hB

 theorem gramLocalTreeWeightSeries_root_incident_sqrt_tensor_norm {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB0 : 0≤ B) (p : ℝ[X]) {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E → V) (base : V → ℕ) (v : V) (L : ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑r : incidentCoordinates src tgt v → Fin (L+1),
      ((Real.sqrt (gramFiniteFeatureScale d*γ))^(incidentMode src tgt base v (fun e=>(r e).val))*
        mpSeriesCoefficientFunctional p (gramLocalTreeWeightSeries d m*
          (PowerSeries.X*gramIndependentGapWeightSeries d m)^
            (incidentMode src tgt base v (fun e=>(r e).val))))^2)≤
      (L+1 : ℝ)^((incidentCoordinates src tgt v).card-1)*B^2:=by
  apply sum_le_instance_transport
  simpa only [Fintype.card_coe,incidentMode] using
    gramLocalTreeWeightSeries_root_sqrt_tensor_norm hd hm hcal hγ hγ1 hB0 p
      (fun e : incidentCoordinates src tgt v=>incidentMultiplicity src tgt v e)
      (incidentMultiplicity_pos src tgt v) (base v) L hB

 theorem gramLocalTreeWeightSeries_root_paired_response_contraction {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {V : Type*} [Fintype V] (n L : ℕ) (src tgt : Fin n → V)
    (base : V → ℕ) (p : V → ℝ[X]) (B : V → ℝ) (hB0 : ∀v,0≤ B v)
    (hB : ∀v (x : ℝ),|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|(p v).eval x|≤ B v) :
    (gramFiniteFeatureScale d*γ)^(∑v : V,base v)*
      (∑r : Fin n → Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑e : Fin n,(r e).val)*
        ∏v : V,mpSeriesCoefficientFunctional (p v) (gramLocalTreeWeightSeries d m*
          (PowerSeries.X*gramIndependentGapWeightSeries d m)^
            (incidentMode src tgt base v (fun e=>(r e).val))))^2≤
      (L+1 : ℝ)^((loopCoordinates src tgt).card+
        ∑v : V,((incidentCoordinates src tgt v).card-1))*(∏v : V,(B v)^2):=by
  classical
  let W : ℝ:=gramFiniteFeatureScale d*γ
  let response : V → ℕ → ℝ:=fun v k=>mpSeriesCoefficientFunctional (p v)
    (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^k)
  let f : (v : V) → (incidentCoordinates src tgt v → Fin (L+1)) → ℝ:=
    fun v r=>(Real.sqrt W)^(incidentMode src tgt base v (fun e=>(r e).val))*
      response v (incidentMode src tgt base v (fun e=>(r e).val))
  have hW : 0≤ W:=mul_nonneg (gramFiniteFeatureScale_pos (by omega : 1 < d)).le (by linarith)
  have hs (k : ℕ) : ((Real.sqrt W)^k)^2=W^k:=by
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt hW]
  have hlocal (v : V) : (∑r : incidentCoordinates src tgt v → Fin (L+1),(f v r)^2)≤
      (L+1 : ℝ)^((incidentCoordinates src tgt v).card-1)*(B v)^2:=by
    apply sum_le_instance_transport
    exact gramLocalTreeWeightSeries_root_incident_sqrt_tensor_norm hd hm hcal hγ hγ1
      (hB0 v) (p v) src tgt base v L (hB v)
  have hprod : (∏v : V,∑r : incidentCoordinates src tgt v → Fin (L+1),(f v r)^2)≤
      ∏v : V,(L+1 : ℝ)^((incidentCoordinates src tgt v).card-1)*(B v)^2:=by
    apply Finset.prod_le_prod₀
    · intro v _
      exact Finset.sum_nonneg (fun r _=>sq_nonneg (f v r))
    · intro v _
      exact hlocal v
  have hraw:=paired_tensor_contraction_sq_le n src tgt f
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hraw
  have hh:=hraw.trans
    (mul_le_mul_of_nonneg_left hprod (pow_nonneg (by positivity : (0 : ℝ)≤ L+1) _))
  have heq : (∑r : Fin n → Fin (L+1),∏v : V,
      f v (fun e : incidentCoordinates src tgt v=>r e))=
      (Real.sqrt W)^(∑v : V,base v)*
        (∑r : Fin n → Fin (L+1),W^(∑e : Fin n,(r e).val)*
          ∏v : V,response v (incidentMode src tgt base v (fun e=>(r e).val))):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    change (∏v : V,(Real.sqrt W)^(incidentMode src tgt base v (fun e=>(r e).val))*
      response v (incidentMode src tgt base v (fun e=>(r e).val)))=_
    rw [Finset.prod_mul_distrib,prod_incident_mode_sqrt_weights src tgt base (fun e=>(r e).val) hW]
    ring
  rw [heq,mul_pow,hs] at hh
  have hr : (L+1 : ℝ)^(loopCoordinates src tgt).card*
      (∏v : V,(L+1 : ℝ)^((incidentCoordinates src tgt v).card-1)*(B v)^2)=
      (L+1 : ℝ)^((loopCoordinates src tgt).card+
        ∑v : V,((incidentCoordinates src tgt v).card-1))*(∏v : V,(B v)^2):=by
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,pow_add]
    ring
  rw [hr] at hh
  exact hh

 theorem gramLocalTreeWeightSeries_root_inverse_paired_response_contraction {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    {V : Type*} [Fintype V] (n L N : ℕ) (src tgt : Fin n → V) (base : V → ℕ) :
    (gramFiniteFeatureScale d*γ)^(∑v : V,base v)*
      (∑r : Fin n → Fin (L+1),(gramFiniteFeatureScale d*γ)^(∑e : Fin n,(r e).val)*
        ∏v : V,mpSeriesCoefficientFunctional (mpInversePolynomial γ N)
          (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^
            (incidentMode src tgt base v (fun e=>(r e).val))))^2≤
      (L+1 : ℝ)^((loopCoordinates src tgt).card+
        ∑v : V,((incidentCoordinates src tgt v).card-1))*
          (54500^2)^(Fintype.card V):=by
  simpa only [Finset.prod_const,Finset.card_univ] using
    gramLocalTreeWeightSeries_root_paired_response_contraction hd hm hcal hγ hγ1 n L src tgt base
      (fun _=>mpInversePolynomial γ N) (fun _=>54500) (fun _=>by norm_num)
      (fun _ x hx=>mpInversePolynomial_uniform_eval_bound hγ hγ1 hx N)

end EllipsoidFitting.Graph.CompressedLiftGram
