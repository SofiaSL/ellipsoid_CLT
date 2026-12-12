import graph.offdiag.gram.ordered.gap_mp_series
import graph.mp.rescaled_tail_coefficient_bessel
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Prod
import graph.finite.paired
import graph.offdiag.gram.finite.window_remainder

/-!
# Tensor bessel norm

This module collects the following parts, each in its own section:

- `independent_gap_bessel`: Cap-independent bounds for the literal independent-gap series in the original d,m Gaussian normalization. The clean-pair weight aγ and the original source polynomial are both retained exactly.
- `gap_multiplicity_bessel`: Bessel on a literal incident-coordinate fiber. Clean loops contribute twice to one copy's length, and the positive multiplicity is retained in the mode map. Summing one injective fiber has no extra cu
- `gap_tensor_bessel`: An incident clean-index tensor costs one fewer cutoff factor than its number of ports: one genuine mode is summed by Bessel exactly. In particular a degree-one endpoint has no artificial cap loss.
- `incident_tensor_bessel`: A local square norm on the actual incident-coordinate set. The chosen incidence has positive multiplicity, including multiplicity two for an edge returning to the same copy. Its summation costs no cap
- `tensor_bessel_norm`: Local squared norms for the signed ordinary response. Zero-incidence copies use a singleton Bessel mode; active copies save one cap factor. No absolute values of the polynomial coefficients are taken.
-/

/-! ## `independent_gap_bessel` -/

section

/-! Cap-independent bounds for the literal independent-gap series in
the original d,m Gaussian normalization. The clean-pair weight aγ and
the original source polynomial are both retained exactly. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing

 theorem gramFiniteFeatureScale_eq_one_sub_inv {d : ℕ} (hd : 1< d) :
    gramFiniteFeatureScale d=1-(d : ℝ)⁻¹:=by
  rw [gramFiniteFeatureScale_eq_pair_scale hd]
  have hdR : (0 : ℝ)< d:=by exact_mod_cast (show 0< d by omega)
  field_simp [hdR.ne']

 theorem gramIndependentGapWeightSeries_window_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (p : ℝ[X]) (S : Finset ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑j∈S,(gramFiniteFeatureScale d*γ)^j*(mpSeriesCoefficientFunctional p
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^j))^2)≤
        4*B^2:=by
  have hd1 : 1< d:=by omega
  have he:=gramFiniteFeatureScale_eq_one_sub_inv hd1
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,ha1,hdef,hν0,hν1⟩
  rw [←he] at ha ha1 hdef hν0 hν1
  have hν : gramFiniteFeatureAspect d m=γ/gramFiniteFeatureScale d:=by
    dsimp only [gramFiniteFeatureAspect]
    rw [hcal]
  simp_rw [gramIndependentGapWeightSeries_eq_finite_MP_tail hd1 hm,hν]
  exact mpSeriesCoefficientFunctional_rescaled_tail_window_bessel ha ha1 hdef hγ
    (hν1.trans (by norm_num)) (ncMPMoment_isMPRecurrence _) p S hB

 theorem gramIndependentGapWeightSeries_raw_primitive_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (L : ℕ) (S : Finset ℕ) :
    (∑j∈S,(gramFiniteFeatureScale d*γ)^j*(mpSeriesCoefficientFunctional
      (HorizontalMPEvolution.rawMPPrimitivePolynomial γ L)
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^j))^2)≤
        4*17440^2:=by
  apply gramIndependentGapWeightSeries_window_bessel hd hm hcal hγ hγ1
  intro x hx
  exact HorizontalMPEvolution.rawMPPrimitivePolynomial_uniform_eval_bound hγ hγ1 (Or.inr hx) L

 theorem gramIndependentGapWeightSeries_raw_primitive_mode_sq_le {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (L j : ℕ) :
    (gramFiniteFeatureScale d*γ)^j*(mpSeriesCoefficientFunctional
      (HorizontalMPEvolution.rawMPPrimitivePolynomial γ L)
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^j))^2≤
        4*17440^2:=by
  simpa only [Finset.sum_singleton] using
    gramIndependentGapWeightSeries_raw_primitive_bessel hd hm hcal hγ hγ1 L {j}

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_multiplicity_bessel` -/

section

/-! Bessel on a literal incident-coordinate fiber. Clean loops contribute
twice to one copy's length, and the positive multiplicity is retained in
the mode map. Summing one injective fiber has no extra cutoff loss. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

private theorem sum_injective_modes_le {A : Type*} [Fintype A]
    (w : ℕ → ℝ) (C : ℝ) (h : ∀S : Finset ℕ,(∑j∈S,w j)≤ C)
    (mode : A → ℕ) (hinj : Function.Injective mode) :
    (∑a : A,w (mode a))≤ C:=by
  classical
  have hh:=h ((Finset.univ : Finset A).image mode)
  rw [Finset.sum_image] at hh
  · exact hh
  · intro i _ j _ hij
    exact hinj hij

 theorem sum_modes_le_of_injective_fibers (w : ℕ → ℝ) (C : ℝ)
    (h : ∀S : Finset ℕ,(∑j∈S,w j)≤ C) (t L : ℕ)
    (mode : (Fin (t+1) → Fin (L+1)) → ℕ)
    (hinj : ∀x : Fin t → Fin (L+1),Function.Injective (fun a : Fin (L+1)=>mode (Fin.cons a x))) :
    (∑r : Fin (t+1) → Fin (L+1),w (mode r))≤(L+1 : ℝ)^t*C:=by
  classical
  let e : ((Fin t → Fin (L+1))×Fin (L+1))≃(Fin (t+1) → Fin (L+1)):=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _=>Fin (L+1)))
  calc
    _=∑z : ((Fin t → Fin (L+1))×Fin (L+1)),w (mode (e z)):=(e.sum_comp _).symm
    _=∑x : Fin t → Fin (L+1),∑a : Fin (L+1),w (mode (Fin.cons a x)):=by
      rw [Fintype.sum_prod_type]
      rfl
    _≤∑_x : Fin t → Fin (L+1),C:=by
      apply Finset.sum_le_sum
      intro x _
      exact sum_injective_modes_le w C h (fun a : Fin (L+1)=>mode (Fin.cons a x)) (hinj x)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

 theorem gramIndependentGapWeightSeries_window_tensor_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (p : ℝ[X]) (t L : ℕ) (mode : (Fin (t+1) → Fin (L+1)) → ℕ)
    (hinj : ∀x : Fin t → Fin (L+1),Function.Injective (fun a : Fin (L+1)=>mode (Fin.cons a x)))
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑r : Fin (t+1) → Fin (L+1),(gramFiniteFeatureScale d*γ)^(mode r)*
      (mpSeriesCoefficientFunctional p (gramIndependentGapWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(mode r)))^2)≤
      (L+1 : ℝ)^t*(4*B^2):=by
  exact sum_modes_le_of_injective_fibers
    (fun j=>(gramFiniteFeatureScale d*γ)^j*(mpSeriesCoefficientFunctional p
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^j))^2)
    (4*B^2) (fun S=>gramIndependentGapWeightSeries_window_bessel hd hm hcal hγ hγ1 p S hB)
    t L mode hinj

 theorem gramIndependentGapWeightSeries_raw_primitive_multiplicity_tensor_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (N n t L : ℕ) (c : Fin (t+1) → ℕ) (hc : 0< c 0) :
    (∑r : Fin (t+1) → Fin (L+1),(gramFiniteFeatureScale d*γ)^(n+∑i : Fin (t+1),c i*(r i).val)*
      (mpSeriesCoefficientFunctional (HorizontalMPEvolution.rawMPPrimitivePolynomial γ N)
        (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^
          (n+∑i : Fin (t+1),c i*(r i).val)))^2)≤(L+1 : ℝ)^t*(4*17440^2):=by
  apply gramIndependentGapWeightSeries_window_tensor_bessel hd hm hcal hγ hγ1
    (HorizontalMPEvolution.rawMPPrimitivePolynomial γ N) t L
    (fun r=>n+∑i : Fin (t+1),c i*(r i).val)
  · intro x a b hab
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at hab
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hc
    omega
  · intro x hx
    exact HorizontalMPEvolution.rawMPPrimitivePolynomial_uniform_eval_bound hγ hγ1 (Or.inr hx) N

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_tensor_bessel` -/

section

/-! An incident clean-index tensor costs one fewer cutoff factor than
its number of ports: one genuine mode is summed by Bessel exactly.
In particular a degree-one endpoint has no artificial cap loss. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

private theorem shifted_mode_sum_le (w : ℕ → ℝ) (C : ℝ)
    (h : ∀S : Finset ℕ,(∑j∈S,w j)≤ C) (n L : ℕ) :
    (∑r : Fin (L+1),w (n+r.val))≤ C:=by
  classical
  have hh:=h ((Finset.univ : Finset (Fin (L+1))).image (fun r=>n+r.val))
  rw [Finset.sum_image] at hh
  · exact hh
  · intro i _ j _ hij
    change n+i.val=n+j.val at hij
    apply Fin.ext
    omega

private theorem additive_mode_tensor_sum_le (w : ℕ → ℝ) (C : ℝ)
    (h : ∀S : Finset ℕ,(∑j∈S,w j)≤ C) (n t L : ℕ) :
    (∑r : Fin (t+1) → Fin (L+1),w (n+∑i : Fin (t+1),(r i).val))≤
      (L+1 : ℝ)^t*C:=by
  classical
  let e : ((Fin t → Fin (L+1))×Fin (L+1))≃(Fin (t+1) → Fin (L+1)):=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _=>Fin (L+1)))
  have he : (∑r : Fin (t+1) → Fin (L+1),w (n+∑i : Fin (t+1),(r i).val))=
      ∑x : Fin t → Fin (L+1),∑a : Fin (L+1),w ((n+∑i : Fin t,(x i).val)+a.val):=by
    calc
      _=∑z : ((Fin t → Fin (L+1))×Fin (L+1)),w (n+∑i : Fin (t+1),(e z i).val):=
        (e.sum_comp _).symm
      _=_:=by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro a _
        change w (n+∑i : Fin (t+1),((Fin.cons a x : Fin (t+1) → Fin (L+1)) i).val)=_
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        congr 1
        omega
  rw [he]
  calc
    _≤∑_x : Fin t → Fin (L+1),C:=by
      apply Finset.sum_le_sum
      intro x _
      exact shifted_mode_sum_le w C h _ L
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

 theorem gramIndependentGapWeightSeries_raw_primitive_tensor_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (N n t L : ℕ) :
    (∑r : Fin (t+1) → Fin (L+1),
      (gramFiniteFeatureScale d*γ)^(n+∑i : Fin (t+1),(r i).val)*
        (mpSeriesCoefficientFunctional (HorizontalMPEvolution.rawMPPrimitivePolynomial γ N)
          (gramIndependentGapWeightSeries d m*
            (PowerSeries.X*gramIndependentGapWeightSeries d m)^(n+∑i : Fin (t+1),(r i).val)))^2)≤
      (L+1 : ℝ)^t*(4*17440^2):=by
  exact additive_mode_tensor_sum_le
    (fun j=>(gramFiniteFeatureScale d*γ)^j*
      (mpSeriesCoefficientFunctional (HorizontalMPEvolution.rawMPPrimitivePolynomial γ N)
        (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^j))^2)
    (4*17440^2)
    (fun S=>gramIndependentGapWeightSeries_raw_primitive_bessel hd hm hcal hγ hγ1 N S) n t L

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `incident_tensor_bessel` -/

section

/-! A local square norm on the actual incident-coordinate set. The
chosen incidence has positive multiplicity, including multiplicity two
for an edge returning to the same copy. Its summation costs no cap. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 theorem sum_affine_modes_le {E : Type*} [Fintype E] (i : E)
    (c : E → ℕ) (hc : 0< c i) (n L : ℕ) (w : ℕ → ℝ) (C : ℝ)
    (hC : ∀S : Finset ℕ,(∑j∈S,w j)≤ C) :
    (∑r : E → Fin (L+1),w (n+∑j : E,c j*(r j).val))≤
      (L+1 : ℝ)^(Fintype.card E-1)*C:=by
  classical
  let e := Equiv.funSplitAt i (Fin (L+1))
  have hcard : Fintype.card {j : E // j≠i}=Fintype.card E-1:=by
    simpa only [Fintype.card_unique] using Fintype.card_subtype_compl (fun j : E=>j=i)
  have hi (x : {j : E // j≠i} → Fin (L+1)) :
      Function.Injective (fun a : Fin (L+1)=>n+∑j : E,c j*(e.symm (a,x) j).val):=by
    intro a b hab
    change n+(∑j : E,c j*(e.symm (a,x) j).val)=
      n+(∑j : E,c j*(e.symm (b,x) j).val) at hab
    have hrest : (∑j∈Finset.univ.erase i,c j*(e.symm (a,x) j).val)=
        ∑j∈Finset.univ.erase i,c j*(e.symm (b,x) j).val:=by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j≠i:=(Finset.mem_erase.mp hj).1
      simp only [e,Equiv.funSplitAt_symm_apply,dite_eq_right hji]
    have hea : e.symm (a,x) i=a:=by simp [e,Equiv.funSplitAt_symm_apply]
    have heb : e.symm (b,x) i=b:=by simp [e,Equiv.funSplitAt_symm_apply]
    rw [←Finset.add_sum_erase (Finset.univ : Finset E)
      (fun j=>c j*(e.symm (a,x) j).val) (Finset.mem_univ i),
      ←Finset.add_sum_erase (Finset.univ : Finset E)
      (fun j=>c j*(e.symm (b,x) j).val) (Finset.mem_univ i),hea,heb,hrest] at hab
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hc
    omega
  have hf (x : {j : E // j≠i} → Fin (L+1)) :
      (∑a : Fin (L+1),w (n+∑j : E,c j*(e.symm (a,x) j).val))≤ C:=by
    have hh:=hC ((Finset.univ : Finset (Fin (L+1))).image
      (fun a=>n+∑j : E,c j*(e.symm (a,x) j).val))
    rw [Finset.sum_image] at hh
    · exact hh
    · intro a _ b _ hab
      exact hi x hab
  calc
    _=∑z : Fin (L+1)×({j : E // j≠i} → Fin (L+1)),
        w (n+∑j : E,c j*(e.symm z j).val):=(e.symm.sum_comp _).symm
    _=∑x : {j : E // j≠i} → Fin (L+1),∑a : Fin (L+1),
        w (n+∑j : E,c j*(e.symm (a,x) j).val):=by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
    _≤∑_x : {j : E // j≠i} → Fin (L+1),C:=
      Finset.sum_le_sum (fun x _=>hf x)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,hcard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

 theorem gramIndependentGapWeightSeries_incident_tensor_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (p : ℝ[X]) {E : Type*} [Fintype E] (i : E)
    (c : E → ℕ) (hc : 0< c i) (n L : ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑r : E → Fin (L+1),(gramFiniteFeatureScale d*γ)^(n+∑j : E,c j*(r j).val)*
      (mpSeriesCoefficientFunctional p (gramIndependentGapWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(n+∑j : E,c j*(r j).val)))^2)≤
      (L+1 : ℝ)^(Fintype.card E-1)*(4*B^2):=by
  exact sum_affine_modes_le i c hc n L
    (fun j=>(gramFiniteFeatureScale d*γ)^j*(mpSeriesCoefficientFunctional p
      (gramIndependentGapWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^j))^2)
    (4*B^2) (fun S=>gramIndependentGapWeightSeries_window_bessel hd hm hcal hγ hγ1 p S hB)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `tensor_bessel_norm` -/

section

/-! Local squared norms for the signed ordinary response. Zero-incidence
copies use a singleton Bessel mode; active copies save one cap factor.
No absolute values of the polynomial coefficients are taken. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteUniformAverage

 theorem sum_le_instance_transport {X : Type*} {FX GX : Fintype X}
    (f : X → ℝ) (C : ℝ) (h : (∑x∈@Finset.univ X FX,f x)≤ C) :
    (∑x∈@Finset.univ X GX,f x)≤ C:=by
  have hx : FX=GX:=Subsingleton.elim _ _
  cases hx
  exact h

 theorem gramIndependentGapWeightSeries_affine_tensor_bessel {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (p : ℝ[X]) {E : Type*} [Fintype E]
    (c : E → ℕ) (hc : ∀i,0< c i) (n L : ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑r : E → Fin (L+1),(gramFiniteFeatureScale d*γ)^(n+∑j : E,c j*(r j).val)*
      (mpSeriesCoefficientFunctional p (gramIndependentGapWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(n+∑j : E,c j*(r j).val)))^2)≤
      (L+1 : ℝ)^(Fintype.card E-1)*(4*B^2):=by
  classical
  by_cases he : Fintype.card E=0
  · let : IsEmpty E:=(Fintype.card_eq_zero_iff).mp he
    have hh:=gramIndependentGapWeightSeries_window_bessel hd hm hcal hγ hγ1 p ({n} : Finset ℕ) hB
    simpa [he] using hh
  · have hp : Nonempty E:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero he)
    let i : E:=Classical.choice hp
    exact gramIndependentGapWeightSeries_incident_tensor_bessel hd hm hcal hγ hγ1 p i c (hc i) n L hB

 theorem gramIndependentGapWeightSeries_sqrt_tensor_norm {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (p : ℝ[X]) {E : Type*} [Fintype E]
    (c : E → ℕ) (hc : ∀i,0< c i) (n L : ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑r : E → Fin (L+1),((Real.sqrt (gramFiniteFeatureScale d*γ))^(n+∑j : E,c j*(r j).val)*
      mpSeriesCoefficientFunctional p (gramIndependentGapWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^(n+∑j : E,c j*(r j).val)))^2)≤
      (L+1 : ℝ)^(Fintype.card E-1)*(4*B^2):=by
  have hW : 0≤ gramFiniteFeatureScale d*γ:=mul_nonneg
    (gramFiniteFeatureScale_pos (by omega : 1< d)).le (by linarith)
  have hs (k : ℕ) : ((Real.sqrt (gramFiniteFeatureScale d*γ))^k)^2=
      (gramFiniteFeatureScale d*γ)^k:=by
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt hW]
  have hh:=gramIndependentGapWeightSeries_affine_tensor_bessel hd hm hcal hγ hγ1 p c hc n L hB
  have hmul (k : ℕ) (z : ℝ) :
      ((Real.sqrt (gramFiniteFeatureScale d*γ))^k*z)^2=
        (gramFiniteFeatureScale d*γ)^k*z^2:=by rw [mul_pow,hs]
  simp_rw [hmul]
  exact hh

 theorem gramIndependentGapWeightSeries_incident_sqrt_tensor_norm {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ B : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (p : ℝ[X]) {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E → V) (base : V → ℕ) (v : V) (L : ℕ)
    (hB : ∀x : ℝ,|x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)→|p.eval x|≤ B) :
    (∑r : incidentCoordinates src tgt v → Fin (L+1),
      ((Real.sqrt (gramFiniteFeatureScale d*γ))^(incidentMode src tgt base v (fun e=>(r e).val))*
        mpSeriesCoefficientFunctional p (gramIndependentGapWeightSeries d m*
          (PowerSeries.X*gramIndependentGapWeightSeries d m)^
            (incidentMode src tgt base v (fun e=>(r e).val))))^2)≤
      (L+1 : ℝ)^((incidentCoordinates src tgt v).card-1)*(4*B^2):=by
  apply sum_le_instance_transport
  simpa only [Fintype.card_coe,incidentMode] using
    gramIndependentGapWeightSeries_sqrt_tensor_norm hd hm hcal hγ hγ1 p
      (fun e : incidentCoordinates src tgt v=>incidentMultiplicity src tgt v e)
      (incidentMultiplicity_pos src tgt v) (base v) L hB

end EllipsoidFitting.Graph.CompressedLiftGram

end
