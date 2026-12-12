import graph.rooted.ladder
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Run profile

This module collects the following parts, each in its own section:

- `run_profile_geometric_bound`: Joint run-length summation with the actual profile factorial kept. The estimate has no auxiliary cap, and its dependence on the number of original runs is explicit. No independence of graph records is
- `run_profile_address_bound`: Separate row addresses and circle packet lengths can be summed jointly. The real circle-profile factorial cancels a full a powers; original source/run counts stay explicit, with no auxiliary cutoff.
-/

/-! ## `run_profile_geometric_bound` -/

section

/-! Joint run-length summation with the actual profile factorial kept.
The estimate has no auxiliary cap, and its dependence on the number of
original runs is explicit. No independence of graph records is presumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

 theorem choose_mul_ascFactorial (s L t : ℕ) :
    (s+L-1).choose L*(s+L).ascFactorial t=
      s.ascFactorial t*(s+t+L-1).choose L:=by
  apply Nat.mul_left_cancel (Nat.factorial_pos L)
  calc
    L.factorial*((s+L-1).choose L*(s+L).ascFactorial t)=
        s.ascFactorial L*(s+L).ascFactorial t:=by
      rw [←Nat.mul_assoc,←Nat.ascFactorial_eq_factorial_mul_choose']
    _=s.ascFactorial (L+t):=Nat.ascFactorial_mul_ascFactorial s L t
    _=s.ascFactorial (t+L):=by rw [Nat.add_comm L t]
    _=s.ascFactorial t*(s+t).ascFactorial L:=
      (Nat.ascFactorial_mul_ascFactorial s t L).symm
    _=L.factorial*(s.ascFactorial t*(s+t+L-1).choose L):=by
      rw [Nat.ascFactorial_eq_factorial_mul_choose' (s+t) L]
      ring

 theorem run_profile_fiber_card_le {s : ℕ} (F : Finset (Fin s→ℕ)) (L : ℕ) :
    (F.filter (fun p=>∑i,p i=L)).card≤(s+L-1).choose L:=by
  let A:={p : Fin s→ℕ //∑i,p i=L}
  let : Finite A:=Finite.of_equiv (Sym (Fin s) L) (Sym.equivNatSumOfFintype (Fin s) L)
  let enc : {p //p∈F.filter (fun p=>∑i,p i=L)}→ A:=
    fun p=>⟨p.val,(Finset.mem_filter.mp p.property).2⟩
  have hi : Function.Injective enc:=by
    intro p q h
    have hh : (enc p).val=(enc q).val:=congrArg (fun a : A=>a.val) h
    exact Subtype.ext hh
  have h:=Nat.card_le_card_of_injective enc hi
  have hc : Nat.card A=(s+L-1).choose L:=by
    rw [Nat.card_congr (Sym.equivNatSumOfFintype (Fin s) L).symm,
      Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [hc] at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

 theorem run_profile_weighted_sum_le (s : ℕ) (hs : 1≤ s) (t : ℕ)
    (F : Finset (Fin s→ℕ)) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑p∈F,((s+∑i,p i : ℕ) : ℝ)^t*ρ^(∑i,p i))≤
      (s.ascFactorial t : ℝ)*4^(s+t):=by
  let total : (Fin s→ℕ)→ℕ:=fun p=>∑i,p i
  let S:=F.image total
  have hgroup : (∑p∈F,((s+total p : ℕ) : ℝ)^t*ρ^(total p))=
      ∑L∈S,((F.filter (fun p=>total p=L)).card : ℝ)*((s+L : ℕ) : ℝ)^t*ρ^L:=by
    rw [←Finset.sum_fiberwise_of_maps_to (s:=F) (t:=S)
      (fun p hp=>Finset.mem_image.mpr ⟨p,hp,rfl⟩)]
    apply Finset.sum_congr rfl
    intro L _
    calc
      _=∑p∈F.filter (fun p=>total p=L),((s+L : ℕ) : ℝ)^t*ρ^L:=by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _=_:=by simp only [Finset.sum_const, nsmul_eq_mul];ring
  have hbound : (∑L∈S,((F.filter (fun p=>total p=L)).card : ℝ)*((s+L : ℕ) : ℝ)^t*ρ^L)≤
      (s.ascFactorial t : ℝ)*∑L∈S,((s+t+L-1).choose L : ℝ)*ρ^L:=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro L _
    have hc : ((F.filter (fun p=>total p=L)).card : ℝ)≤((s+L-1).choose L : ℝ):=by
      exact_mod_cast run_profile_fiber_card_le F L
    have hp : ((s+L : ℕ) : ℝ)^t≤((s+L).ascFactorial t : ℝ):=by
      exact_mod_cast Nat.pow_succ_le_ascFactorial (s+L) t
    calc
      _≤((s+L-1).choose L : ℝ)*((s+L).ascFactorial t : ℝ)*ρ^L:=
        mul_le_mul_of_nonneg_right (mul_le_mul hc hp (by positivity) (by positivity)) (pow_nonneg hρ _)
      _=_:=by rw [←Nat.cast_mul,choose_mul_ascFactorial,Nat.cast_mul];ring
  have hgeom : (∑L∈S,((s+t+L-1).choose L : ℝ)*ρ^L)≤4^(s+t):=by
    let k:=s+t-1
    have hk : k+1=s+t:=by dsimp only [k];omega
    have hc (L : ℕ) : (s+t+L-1).choose L=(L+k).choose k:=by
      have he : s+t+L-1=L+k:=by dsimp only [k];omega
      rw [he,Nat.choose_symm_add]
    simp_rw [hc]
    have hr : ‖ρ‖<1:=by rw [Real.norm_eq_abs,abs_of_nonneg hρ];linarith
    have hh:=hasSum_choose_mul_geometric_of_norm_lt_one k hr
    have hi : 1/(1-ρ)≤4:=(div_le_iff₀ (by linarith : 0<1-ρ)).mpr (by linarith)
    calc
      _≤∑'L : ℕ,((L+k).choose k : ℝ)*ρ^L:=
        hh.summable.sum_le_tsum S (fun L _=>by positivity)
      _=(1-ρ)⁻¹^(k+1):=by rw [hh.tsum_eq];simp only [inv_pow,one_div]
      _≤4^(k+1):=pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
        (by simpa only [one_div] using hi) _
      _=4^(s+t):=by rw [hk]
  rw [hgroup]
  exact hbound.trans (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _))

 theorem profile_ascFactorial_le (s a : ℕ) (hs : 1≤ s) :
    s.ascFactorial (2*a)≤ a.factorial*2^(s+2*a)*(s+a)^a:=by
  have hfirst : s.ascFactorial a≤(s+a)^a:=by
    have he : s=(s-1)+1:=by omega
    nth_rw 1 [he]
    exact (Nat.ascFactorial_le_pow_add (s-1) a).trans
      (Nat.pow_le_pow_left (by omega) _)
  have hchoose : (s+a+a-1).choose a≤2^(s+2*a):=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num : 0<2) (by omega))
  calc
    _=s.ascFactorial a*(s+a).ascFactorial a:=by
      simpa only [show a+a=2*a by omega] using (Nat.ascFactorial_mul_ascFactorial s a a).symm
    _=s.ascFactorial a*(a.factorial*(s+a+a-1).choose a):=by
      rw [Nat.ascFactorial_eq_factorial_mul_choose' (s+a) a]
    _≤(s+a)^a*(a.factorial*2^(s+2*a)):=
      Nat.mul_le_mul hfirst (Nat.mul_le_mul_left _ hchoose)
    _=_:=by ring

 theorem joint_run_profile_geometric_sum_le (s : ℕ) (hs : 1≤ s) (a : ℕ)
    (F : Finset (Fin s→ℕ)) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑p∈F,((s+∑i,p i : ℕ) : ℝ)^(2*a)*ρ^(∑i,p i))≤
      (a.factorial : ℝ)*8^(s+2*a)*((s+a : ℕ) : ℝ)^a:=by
  apply (run_profile_weighted_sum_le s hs (2*a) F hρ hρ1).trans
  have h : (s.ascFactorial (2*a) : ℝ)≤
      (a.factorial : ℝ)*2^(s+2*a)*((s+a : ℕ) : ℝ)^a:=by
    exact_mod_cast profile_ascFactorial_le s a hs
  calc
    _≤((a.factorial : ℝ)*2^(s+2*a)*((s+a : ℕ) : ℝ)^a)*4^(s+2*a):=
      mul_le_mul_of_nonneg_right h (by positivity)
    _=_:=by rw [show (8 : ℝ)=2*4 by norm_num,mul_pow];ring

end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

end

/-! ## `run_profile_address_bound` -/

section

/-! Separate row addresses and circle packet lengths can be summed
jointly. The real circle-profile factorial cancels a full a powers;
original source/run counts stay explicit, with no auxiliary cutoff. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

 theorem address_profile_ascFactorial_le (s r a : ℕ) (hs : 1≤ s) :
    s.ascFactorial (r+2*a)≤ a.factorial*2^(s+r+2*a)*(s+r+a)^(r+a):=by
  have hfirst : s.ascFactorial (r+a)≤(s+r+a)^(r+a):=by
    have he : s=(s-1)+1:=by omega
    nth_rw 1 [he]
    exact (Nat.ascFactorial_le_pow_add (s-1) (r+a)).trans
      (Nat.pow_le_pow_left (by omega) _)
  have hchoose : (s+(r+a)+a-1).choose a≤2^(s+r+2*a):=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num : 0<2) (by omega))
  calc
    _=s.ascFactorial (r+a)*(s+(r+a)).ascFactorial a:=by
      simpa only [show r+a+a=r+2*a by omega] using
        (Nat.ascFactorial_mul_ascFactorial s (r+a) a).symm
    _=s.ascFactorial (r+a)*(a.factorial*(s+(r+a)+a-1).choose a):=by
      rw [Nat.ascFactorial_eq_factorial_mul_choose' (s+(r+a)) a]
    _≤(s+r+a)^(r+a)*(a.factorial*2^(s+r+2*a)):=
      Nat.mul_le_mul hfirst (Nat.mul_le_mul_left _ hchoose)
    _=_:=by ring

 theorem joint_run_profile_address_sum_le (s : ℕ) (hs : 1≤ s) (r a : ℕ)
    (F : Finset (Fin s→ℕ)) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑p∈F,((s+∑i,p i : ℕ) : ℝ)^(r+2*a)*ρ^(∑i,p i))≤
      (a.factorial : ℝ)*8^(s+r+2*a)*((s+r+a : ℕ) : ℝ)^(r+a):=by
  apply (run_profile_weighted_sum_le s hs (r+2*a) F hρ hρ1).trans
  have h : (s.ascFactorial (r+2*a) : ℝ)≤
      (a.factorial : ℝ)*2^(s+r+2*a)*((s+r+a : ℕ) : ℝ)^(r+a):=by
    exact_mod_cast address_profile_ascFactorial_le s r a hs
  calc
    _≤((a.factorial : ℝ)*2^(s+r+2*a)*((s+r+a : ℕ) : ℝ)^(r+a))*4^(s+(r+2*a)):=
      mul_le_mul_of_nonneg_right h (by positivity)
    _=_:=by
      rw [show s+(r+2*a)=s+r+2*a by omega,show (8 : ℝ)=2*4 by norm_num,mul_pow]
      ring

 theorem joint_run_profile_address_factorial_cancel (s : ℕ) (hs : 1≤ s) (r a : ℕ)
    (F : Finset (Fin s→ℕ)) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑p∈F,((s+∑i,p i : ℕ) : ℝ)^(r+2*a)*ρ^(∑i,p i))/(a.factorial : ℝ)≤
      8^(s+r+2*a)*((s+r+a : ℕ) : ℝ)^(r+a):=by
  apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos a : (0 : ℝ)< a.factorial)).mpr
  have h:=joint_run_profile_address_sum_le s hs r a F hρ hρ1
  simpa only [mul_assoc,mul_comm (a.factorial : ℝ),mul_left_comm (a.factorial : ℝ)] using h

end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

end
