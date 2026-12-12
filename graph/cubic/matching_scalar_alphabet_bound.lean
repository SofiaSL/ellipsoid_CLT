import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Scalar bounds for the genuine cubic exploration alphabet. Local
closure ranks use the component size, while discoveries use K rows. -/
open scoped BigOperators
namespace EllipsoidFitting.Graph.CubicMatchingScalar

 theorem local_closure_alphabet_le (K m : ℕ) (hm : 2 ≤ m) (hK : m ≤ K) :
    m^(m/2) ≤ 2^m*K^(m/2-1):=by
  have hhalf : m/2-1+1=m/2:=by omega
  calc
    _=m^(m/2-1)*m:=by rw [←pow_succ,hhalf]
    _≤ K^(m/2-1)*2^m:=Nat.mul_le_mul (Nat.pow_le_pow_left hK _) (m.lt_two_pow_self.le)
    _=_:=by ac_rfl

 theorem component_word_alphabet_le (K m : ℕ) (hm : 2 ≤ m) (hK : m ≤ K) :
    2^(3*m/2-1)*(3*K)^(m-1)*(3*m)^(m/2) ≤ 128^m*K^(m+m/2-2):=by
  have hlocal:=local_closure_alphabet_le K m hm hK
  have he : (m-1)+(m/2-1)=m+m/2-2:=by omega
  have htwo : 3*m/2-1 ≤ 2*m:=by omega
  have hthree : m-1+m/2 ≤ 2*m:=by omega
  calc
    _=(2^(3*m/2-1)*3^(m-1+m/2))*(K^(m-1)*m^(m/2)):=by
      rw [mul_pow,mul_pow,pow_add]
      ring
    _≤(2^(2*m)*3^(2*m))*(K^(m-1)*(2^m*K^(m/2-1))):=by
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) htwo) (Nat.pow_le_pow_right (by omega) hthree)
      · exact Nat.mul_le_mul_left _ hlocal
    _=72^m*K^(m+m/2-2):=by
      rw [←he,pow_add]
      rw [show (72 : ℕ)=2^2*3^2*2 by norm_num]
      simp only [pow_mul,mul_pow]
      ring
    _≤128^m*K^(m+m/2-2):=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

 theorem component_exponent_sum {A : Type} [Fintype A] (m : A → ℕ) (K : ℕ)
    (hm : ∀a,2 ≤ m a) (heven : ∀a,2 ∣ m a) (hsum : ∑a,m a=K) :
    (∑a,(m a+m a/2-2))=K+K/2-2*Fintype.card A:=by
  have hdiv : ∑a,m a/2=K/2:=by
    rw [←hsum]
    exact (Nat.sum_div (fun a _=>heven a)).symm
  have hterm (a : A) : (m a+m a/2-2)+2=m a+m a/2:=by have h:=hm a;omega
  have h : (∑a : A,((m a+m a/2-2)+2))=∑a : A,(m a+m a/2):=by
    apply Finset.sum_congr rfl
    intro a _
    exact hterm a
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,hsum,hdiv] at h
  omega

 theorem component_word_alphabet_product_le {A : Type} [Fintype A] (m : A → ℕ) (K : ℕ)
    (hm : ∀a,2 ≤ m a) (hK : ∀a,m a ≤ K) (heven : ∀a,2 ∣ m a) (hsum : ∑a,m a=K) :
    (∏a,2^(3*m a/2-1)*(3*K)^(m a-1)*(3*m a)^(m a/2)) ≤
      128^K*K^(K+K/2-2*Fintype.card A):=by
  calc
    _≤∏a,128^(m a)*K^(m a+m a/2-2):=by
      exact Finset.prod_le_prod (fun a _=>component_word_alphabet_le K (m a) (hm a) (hK a))
    _=128^K*K^(K+K/2-2*Fintype.card A):=by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,hsum,
        component_exponent_sum m K hm heven hsum]

 theorem component_queue_alphabet_le (K m : ℕ) (hm : 2 ≤ m) (hK : m ≤ K) :
    2^((m-1)+m/2)*(3*K)^(m-1)*(3*m)^(m/2) ≤128^m*K^(m+m/2-2):=by
  have he : (m-1)+m/2=3*m/2-1:=by omega
  rw [he]
  exact component_word_alphabet_le K m hm hK

 theorem component_queue_alphabet_list_le (L : List ℕ) (K : ℕ)
    (hmin : ∀m ∈ L,2 ≤ m) (heven : ∀m ∈ L,Even m) (hsum : L.sum=K) :
    (L.map (fun m=>2^((m-1)+m/2)*(3*K)^(m-1)*(3*m)^(m/2))).prod ≤
      128^K*K^(3*K/2-2*L.length):=by
  let f : Fin L.length → ℕ:=L.get
  have hf : ∑i,f i=K:=by
    change (∑i : Fin L.length,L.get i)=K
    rw [←Fin.sum_ofFn,List.ofFn_get]
    exact hsum
  have hm (i : Fin L.length) : 2 ≤ f i:=hmin _ (List.get_mem L i)
  have he (i : Fin L.length) : 2 ∣ f i:=by
    exact even_iff_two_dvd.mp (heven _ (List.get_mem L i))
  have hK (i : Fin L.length) : f i ≤ K:=by
    rw [←hf]
    exact Finset.single_le_sum (fun j _=>Nat.zero_le (f j)) (Finset.mem_univ i)
  have hp (g : ℕ → ℕ) : (L.map g).prod=∏i : Fin L.length,g (f i):=by
    rw [←Fin.prod_ofFn]
    change (L.map g).prod=(List.ofFn (g ∘ L.get)).prod
    rw [←List.map_ofFn,List.ofFn_get]
  rw [hp]
  calc
    _≤∏i : Fin L.length,128^(f i)*K^(f i+f i/2-2):=
      Finset.prod_le_prod (fun i _=>component_queue_alphabet_le K (f i) (hm i) (hK i))
    _=128^K*K^(3*K/2-2*L.length):=by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,hf,
        component_exponent_sum f K hm he hf,Fintype.card_fin]
      congr 1
      congr 1
      omega

end EllipsoidFitting.Graph.CubicMatchingScalar
