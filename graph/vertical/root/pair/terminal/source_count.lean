import graph.vertical.root.pair.terminal.profile_sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Ring.Pow
import graph.vertical.root.pair.terminal.all_run_count
import graph.vertical.root.pair.terminal.feasible_profile_resources
import graph.vertical.root.pair.terminal.mask_envelope

/-!
# Source count

This module collects the following parts, each in its own section:

- `weighted_binomial`: Weighted binomial estimates keep the source-size exponential close to one. The reciprocal weight is raised only to actual profile addresses or the fixed number of length coordinates.
- `source_mask`: Sharpened literal mask entropy: source size occurs in orientations and in a near-one weighted weak-composition factor, rather than2^(c*slots).
- `source_count`: Actual original terminal entropy with a small, explicit source-size exponential. All remaining exponential constants depend only onq+h.
-/

/-! ## `weighted_binomial` -/

section

/-! Weighted binomial estimates keep the source-size exponential close
to one. The reciprocal weight is raised only to actual profile addresses
or the fixed number of length coordinates. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

noncomputable def entropyRatio : ℝ:=4097/4096

theorem entropyRatio_one_le : 1≤ entropyRatio:=by norm_num [entropyRatio]
theorem entropyRatio_nonneg : 0≤ entropyRatio:=le_trans (by norm_num) entropyRatio_one_le

theorem choose_add_le_weighted (n a : ℕ) (b : ℝ) (hb : 0< b) :
    ((n+a).choose a : ℝ) ≤ ((b+1)/b)^n*(b+1)^a := by
  have ht : b^n*((n+a).choose a : ℝ) ≤ (1+b)^(n+a) := by
    rw [add_pow]
    have hs:=Finset.single_le_sum
      (f:=fun j : ℕ=>(1 : ℝ)^j*b^(n+a-j)*((n+a).choose j : ℝ))
      (fun j hj=>by positivity)
      (show a∈Finset.range (n+a+1) from Finset.mem_range.mpr (by omega))
    simpa only [one_pow,one_mul,Nat.add_sub_cancel] using hs
  have he : ((b+1)/b)^n*(b+1)^a=((b+1)^(n+a))/b^n := by
    rw [div_pow,pow_add]
    ring
  rw [he]
  apply (le_div_iff₀ (pow_pos hb n)).mpr
  simpa only [add_comm,mul_comm] using ht

theorem choose_add_le_entropy (n a : ℕ) :
    ((n+a).choose a : ℝ) ≤ entropyRatio^n*(4097 : ℝ)^a := by
  simpa only [entropyRatio,show (4096 : ℝ)+1=4097 by norm_num] using
    choose_add_le_weighted n a 4096 (by norm_num)

theorem choose_profile_le_entropy (r c a : ℕ) :
    ((r+c+a-1).choose a : ℝ) ≤ entropyRatio^(r+c)*(4097 : ℝ)^a := by
  have hc : (r+c+a-1).choose a ≤ (r+c+a).choose a:=
    Nat.choose_le_choose a (Nat.sub_le _ _)
  exact (by exact_mod_cast hc : ((r+c+a-1).choose a : ℝ)≤((r+c+a).choose a : ℝ)).trans
    (choose_add_le_entropy (r+c) a)

theorem polynomial_le_entropy (n : ℕ) :
    (n+1 : ℝ)≤4096*entropyRatio^n := by
  have hb:=one_add_mul_le_pow (show (-2 : ℝ)≤1/4096 by norm_num) n
  have he : (1 : ℝ)+1/4096=entropyRatio:=by norm_num [entropyRatio]
  rw [he] at hb
  nlinarith

theorem polynomial_power_le_entropy (n k : ℕ) :
    (n+1 : ℝ)^k≤(4096 : ℝ)^k*entropyRatio^(k*n) := by
  have h:=pow_le_pow_left₀ (by positivity : (0 : ℝ)≤ n+1) (polynomial_le_entropy n) k
  simpa only [mul_pow,←pow_mul,Nat.mul_comm] using h

theorem entropyRatio_pow_1024_le_two : entropyRatio^1024≤2 := by
  have h64 : entropyRatio^64≤(33/32 : ℝ):=by norm_num [entropyRatio]
  calc
    _=(entropyRatio^64)^16:=by rw [←pow_mul]
    _≤(33/32 : ℝ)^16:=pow_le_pow_left₀ (pow_nonneg entropyRatio_nonneg 64) h64 16
    _≤2:=by norm_num

theorem entropyRatio_pow_le_two_pow (n k : ℕ) (hn : n≤1024*k) :
    entropyRatio^n≤(2 : ℝ)^k := by
  calc
    _≤ entropyRatio^(1024*k):=pow_le_pow_right₀ entropyRatio_one_le hn
    _=(entropyRatio^1024)^k:=pow_mul _ _ _
    _≤_:=pow_le_pow_left₀ (pow_nonneg entropyRatio_nonneg _) entropyRatio_pow_1024_le_two k

theorem orientation_entropy_le (S q h r : ℕ)
    (hr : 2*r≤9*S+68*q+172*h) :
    (2 : ℝ)^r*entropyRatio^((36*S+280*q+688*h)+
      6*(1+36*S+280*q+688*h)+2*(8*S+64*q+172*h)) ≤
      (2 : ℝ)^(5*S+40*q+92*h+7) := by
  let t:=S/2+6*(q+h+1)+1
  have ht : (36*S+280*q+688*h)+6*(1+36*S+280*q+688*h)+
      2*(8*S+64*q+172*h)≤1024*t := by dsimp only [t];omega
  have hpow:=entropyRatio_pow_le_two_pow _ t ht
  have hexp : r+t≤5*S+40*q+92*h+7:=by dsimp only [t];omega
  calc
    _≤(2 : ℝ)^r*2^t:=mul_le_mul_of_nonneg_left hpow (by positivity)
    _=2^(r+t):=(pow_add _ _ _).symm
    _≤_:=pow_le_pow_right₀ (by norm_num) hexp

variable {q : ℕ}

theorem boundedLengths_card_le_entropy (b : ℕ) :
    (Nat.card (BoundedLengths (q:=q) b) : ℝ) ≤
      entropyRatio^b*(4097 : ℝ)^(4*q) := by
  have hc:=boundedLengths_card_le_choose (q:=q) b
  have he : (b+4*q).choose b=(b+4*q).choose (4*q):=by
    exact Nat.choose_symm_add
  rw [he] at hc
  exact (by exact_mod_cast hc : (Nat.card (BoundedLengths (q:=q) b) : ℝ)≤
    ((b+4*q).choose (4*q) : ℝ)).trans (choose_add_le_entropy b (4*q))
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end

/-! ## `source_mask` -/

section

/-! Sharpened literal mask entropy: source size occurs in orientations and
in a near-one weighted weak-composition factor, rather than2^(c*slots). -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
open RootPairTrace MatchingEdges MatchingFiber RootPairAngular
open RootPairTrace.MaskedAlternating.Profile
variable {q : ℕ}
noncomputable local instance sourceMaskEnvelopeFintype
    (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
    (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ) (v : Index) :
    Fintype (EnvelopeMask σ κ L hσ h v):=Fintype.ofFinite _

def seedCoreScalar (s K e M kA a W R : ℕ) : ℕ:=
  (s/2+1)*((R-K)^M*
    (((e+1)*(512^(K+e)*(K+e)^(K/2+kA-M+4*e)))*(4*K+2*M)^M*2^(4*K+2*M))*W^s)*W^a

private theorem seedCoreScalar_le (q h s K e M kA a W R V p : ℕ)
    (hV : 0< V) (hR : R ≤ V) (hW : W ≤ V) (hKVe : K+e ≤ V) (hMp : 4*K+2*M ≤ V)
    (hs : s ≤ 20*h) (he : e ≤ 22*h) (hK : K ≤ 2*q+s) (hM : M ≤ 2*q+88*h)
    (hd : s+2*M+a+(K/2+kA-M+4*e) ≤ p-s) :
    seedCoreScalar s K e M kA a W R  ≤ 
      2^(30*q+666*h+2)*V^(p-s) := by
  let n:=K/2+kA-M+4*e
  have hs' : s/2+1 ≤ 2^(10*h+1):=
    (s/2+1).lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have he' : e+1 ≤ 2^(22*h+1):=
    (e+1).lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hR' : (R-K)^M ≤ V^M:=Nat.pow_le_pow_left ((Nat.sub_le R K).trans hR) M
  have hW' : W^s ≤ V^s:=Nat.pow_le_pow_left hW s
  have hWa : W^a ≤ V^a:=Nat.pow_le_pow_left hW a
  have hKn : (K+e)^n ≤ V^n:=Nat.pow_le_pow_left hKVe n
  have hMp' : (4*K+2*M)^M ≤ V^M:=Nat.pow_le_pow_left hMp M
  have hbit : 2^(4*K+2*M) ≤ 2^(12*q+256*h):=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h512 : 512^(K+e) ≤ 2^(18*q+378*h) := by
    calc
      _=(2^9)^(K+e):=by norm_num
      _=2^(9*(K+e)):=(pow_mul 2 9 (K+e)).symm
      _ ≤ _:=Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ 2^(10*h+1)*(V^M*(2^(22*h+1)*(2^(18*q+378*h)*V^n)*V^M*
        2^(12*q+256*h))*V^s)*V^a := by
      unfold seedCoreScalar
      gcongr
    _=(2^(10*h+1)*2^(22*h+1)*2^(18*q+378*h)*2^(12*q+256*h))*
        (V^M*V^n*V^M*V^s*V^a):=by ac_rfl
    _=2^(30*q+666*h+2)*V^(s+2*M+a+n) := by
      have htwo : 2^(10*h+1)*2^(22*h+1)*2^(18*q+378*h)*2^(12*q+256*h)=
          (2 : ℕ)^(30*q+666*h+2) := by
        rw [←pow_add,←pow_add,←pow_add]
        congr 1
        omega
      have hv : V^M*V^n*V^M*V^s*V^a=V^(s+2*M+a+n) := by
        rw [←pow_add,←pow_add,←pow_add,←pow_add]
        congr 1
        omega
      rw [htwo,hv]
    _ ≤ _:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hV hd)

noncomputable def rowOrientationBudget (σ : Fin (2*q)→ FramedShape) (h : ℕ) : ℕ:=
  (9*(∑b : Fin (2*q),(σ b).squares)+68*q+172*h)/2

noncomputable def sourceWeightedProfileBound (σ : Fin (2*q)→ FramedShape) (h : ℕ) : ℝ:=
  2^(56*q+1810*h+2)*(envelopeSize σ h : ℝ)^(3*q+292*h)*
    2^(rowOrientationBudget σ h)*entropyRatio^(slotBudget σ h)

variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ)

noncomputable def chooseMaskScalarTerm (v : Index) (A : EnvelopeMask σ κ L hσ h v) : ℕ:=
  seedCoreScalar v.mask (maskRootCount σ κ L hσ h v A) (maskExceptions σ κ L hσ h v A)
    v.added v.anchored v.addresses
    (Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L))))
    (Fintype.card (PhysicalRow (stemFamily σ (sourceProfile L)) (gramProfile L)))*
    2^v.rows*(v.rows+v.circles+v.addresses-1).choose v.addresses

theorem chooseProfileNumerator_eq_sum_maskTerms (v : Index) :
    chooseProfileNumerator σ κ L hσ h v=
      ∑A : EnvelopeMask σ κ L hσ h v,chooseMaskScalarTerm σ κ L hσ h v A := by
  simp only [chooseProfileNumerator,Filtered.seedEnvelope,Finset.sum_mul]
  rfl

theorem chooseMaskScalarTerm_le (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q)
    (v : Index) (hv : v∈actualProfiles σ κ L hσ h hq) (A : EnvelopeMask σ κ L hσ h v) :
    (chooseMaskScalarTerm σ κ L hσ h v A : ℝ) ≤ 
      2^(56*q+1810*h+2)*(envelopeSize σ h : ℝ)^(3*q+292*h-v.mask)*
        2^(rowOrientationBudget σ h)*entropyRatio^(slotBudget σ h) := by
  let V:=envelopeSize σ h
  let K:=maskRootCount σ κ L hσ h v A
  let e:=maskExceptions σ κ L hσ h v A
  have hs:=actualProfiles_mask_le σ κ L hσ h hq v hv
  have hj:=actualProfiles_joint_address_le σ κ L hσ h hq v hv
  have hMa:=actualProfiles_added_le σ κ L hσ h hq v hv
  have hM : v.added ≤ 2*q+88*h:=by omega
  have ha : v.addresses ≤ 2*q+88*h:=by omega
  have hK : K ≤ 2*q+v.mask:=maskRootCount_le σ κ L hσ h v A
  have he : e ≤ 22*h:=A.property
  have hW : Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L))) ≤ V:=
    (originalSlots_le_of_length σ κ L hσ h hL).trans (by dsimp only [V,envelopeSize];omega)
  have hR : Fintype.card (PhysicalRow (stemFamily σ (sourceProfile L)) (gramProfile L)) ≤ V:=
    originalRows_le_of_length (σ:=σ) (L:=L) (h:=h) hL
  have hdeg:=clipped_address_exponent_le hs he hK hMa hj
  have hcore:=seedCoreScalar_le q h v.mask K e v.added v.anchored v.addresses _ _ V
    (3*q+292*h) (by dsimp only [V,envelopeSize];omega) hR hW
    (by dsimp only [V,envelopeSize,slotBudget,lengthBudget];omega)
    (by dsimp only [V,envelopeSize,slotBudget,lengthBudget];omega)
    hs he hK hM (by omega)
  have hcoreR : (seedCoreScalar v.mask K e v.added v.anchored v.addresses
      (Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L))))
      (Fintype.card (PhysicalRow (stemFamily σ (sourceProfile L)) (gramProfile L))) : ℝ) ≤ 
      2^(30*q+666*h+2)*(V : ℝ)^(3*q+292*h-v.mask) := by exact_mod_cast hcore
  have haddress : (4097 : ℝ)^v.addresses ≤ 2^(26*q+1144*h) := by
    calc
      _ ≤ ((2 : ℝ)^13)^v.addresses:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _=2^(13*v.addresses):=(pow_mul _ _ _).symm
      _ ≤ _:=pow_le_pow_right₀ (by norm_num) (by omega)
  have hchoose:=(choose_profile_le_entropy v.rows v.circles v.addresses).trans
    (mul_le_mul_of_nonneg_left haddress (pow_nonneg entropyRatio_nonneg _))
  have hr : v.rows ≤ rowOrientationBudget σ h := by
    have hh:=actualProfiles_row_twice_le σ κ L hσ h hL hq v hv
    dsimp only [rowOrientationBudget]
    omega
  have hrc : v.rows+v.circles ≤ slotBudget σ h := by
    obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hv
    exact layer_packet_count_le σ κ L hσ h hL hq P
  have hbits : (2 : ℝ)^v.rows ≤ 2^(rowOrientationBudget σ h):=
    pow_le_pow_right₀ (by norm_num) hr
  have hratio : entropyRatio^(v.rows+v.circles) ≤ entropyRatio^(slotBudget σ h):=
    pow_le_pow_right₀ entropyRatio_one_le hrc
  calc
    _=(seedCoreScalar v.mask K e v.added v.anchored v.addresses
      (Nat.card (GlobalSlots (productDegree (stemFamily σ (sourceProfile L)) κ (gramProfile L))))
      (Fintype.card (PhysicalRow (stemFamily σ (sourceProfile L)) (gramProfile L))) : ℝ)*
      2^v.rows*((v.rows+v.circles+v.addresses-1).choose v.addresses : ℝ) := by
        simp only [chooseMaskScalarTerm,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,K,e]
    _ ≤ (2^(30*q+666*h+2)*(V : ℝ)^(3*q+292*h-v.mask))*
      2^(rowOrientationBudget σ h)*(entropyRatio^(slotBudget σ h)*2^(26*q+1144*h)) := by
        apply mul_le_mul
        · exact mul_le_mul hcoreR hbits (by positivity) (by positivity)
        · exact hchoose.trans (mul_le_mul_of_nonneg_right hratio (by positivity))
        · positivity
        · positivity
    _=_:=by
      have hcoef : (2 : ℝ)^(56*q+1810*h+2)=
          2^(30*q+666*h+2)*2^(26*q+1144*h) := by
        rw [←pow_add]
        congr 1
        omega
      rw [hcoef]
      dsimp only [V]
      ring

theorem chooseProfileNumerator_le_sourceWeighted
    (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q)
    (v : Index) (hv : v∈actualProfiles σ κ L hσ h hq) :
    (chooseProfileNumerator σ κ L hσ h v : ℝ) ≤ sourceWeightedProfileBound σ h := by
  let V:=envelopeSize σ h
  let C:=(2 : ℝ)^(56*q+1810*h+2)*2^(rowOrientationBudget σ h)*entropyRatio^(slotBudget σ h)
  have hs : v.mask ≤ 3*q+292*h:=by
    have hh:=actualProfiles_mask_le σ κ L hσ h hq v hv
    omega
  rw [chooseProfileNumerator_eq_sum_maskTerms,Nat.cast_sum]
  calc
    _ ≤ ∑A : EnvelopeMask σ κ L hσ h v,C*(V : ℝ)^(3*q+292*h-v.mask) := by
      apply Finset.sum_le_sum
      intro A hA
      exact (chooseMaskScalarTerm_le σ κ L hσ h hL hq v hv A).trans_eq (by dsimp only [C,V];ring)
    _=(Nat.card (EnvelopeMask σ κ L hσ h v) : ℝ)*(C*(V : ℝ)^(3*q+292*h-v.mask)) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ (V : ℝ)^v.mask*(C*(V : ℝ)^(3*q+292*h-v.mask)) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast envelopeMask_card_le_size_power σ κ L hσ h hL v
      · dsimp only [C]
        unfold entropyRatio
        positivity
    _=sourceWeightedProfileBound σ h := by
      rw [mul_left_comm,←pow_add,Nat.add_sub_of_le hs]
      dsimp only [sourceWeightedProfileBound,C,V]
      ring

theorem chooseProfileTerm_le_div_factorial_sourceWeighted
    (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q)
    (v : Index) (hv : v∈actualProfiles σ κ L hσ h hq) :
    (chooseProfileNumerator σ κ L hσ h v : ℝ)/(v.added.factorial : ℝ) ≤ 
      sourceWeightedProfileBound σ h/(v.added.factorial : ℝ) :=
  div_le_div_of_nonneg_right (chooseProfileNumerator_le_sourceWeighted σ κ L hσ h hL hq v hv)
    (by positivity)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end

/-! ## `source_count` -/

section

/-! Actual original terminal entropy with a small, explicit source-size
exponential. All remaining exponential constants depend only onq+h. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
variable {q N : ℕ}
noncomputable local instance sourceCountBoundedLengthsFintype (b : ℕ) :
    Fintype (BoundedLengths (q:=q) b):=Fintype.ofFinite _

noncomputable def sourceWeightedRawBound (σ : Fin (2*q)→ FramedShape) (h : ℕ) : ℝ:=
  (4096 : ℝ)^6*entropyRatio^(6*envelopeSize σ h)*sourceWeightedProfileBound σ h
noncomputable def sourceWeightedTerminalBound (σ : Fin (2*q)→ FramedShape) (h : ℕ) : ℝ:=
  entropyRatio^(lengthBudget σ h)*(4097 : ℝ)^(4*q)*sourceWeightedRawBound σ h

variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ)

theorem actual_choose_profile_sum_le_sourceWeighted
    (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q) :
    (∑v : actualProfiles σ κ L hσ h hq,
      (chooseProfileNumerator σ κ L hσ h v.val : ℝ)/(v.val.added.factorial : ℝ)) ≤ 
      sourceWeightedRawBound σ h := by
  have hprofile : (Nat.card (actualProfiles σ κ L hσ h hq) : ℝ) ≤ 
      (4096 : ℝ)^6*entropyRatio^(6*envelopeSize σ h) := by
    have hc:=actualProfiles_card_le_size_power σ κ L hσ h hL hq
    exact (by exact_mod_cast hc : (Nat.card (actualProfiles σ κ L hσ h hq) : ℝ) ≤ 
      (envelopeSize σ h+1 : ℝ)^6).trans (polynomial_power_le_entropy _ 6)
  calc
    _ ≤ ∑v : actualProfiles σ κ L hσ h hq,sourceWeightedProfileBound σ h := by
      apply Finset.sum_le_sum
      intro v hv
      have hf : (1 : ℝ) ≤ (v.val.added.factorial : ℝ):=by
        exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos v.val.added))
      exact (chooseProfileTerm_le_div_factorial_sourceWeighted σ κ L hσ h hL hq v.val v.property).trans
        (div_le_self (by unfold sourceWeightedProfileBound entropyRatio;positivity) hf)
    _=(Nat.card (actualProfiles σ κ L hσ h hq) : ℝ)*sourceWeightedProfileBound σ h := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ _:=mul_le_mul_of_nonneg_right hprofile (by unfold sourceWeightedProfileBound entropyRatio;positivity)

include hσ in
theorem rawLayer_card_le_sourceWeighted (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q) :
    (Nat.card (RawLayerAt σ κ L h) : ℝ) ≤ sourceWeightedRawBound σ h :=
  (rawLayer_card_le_choose_profile_sum σ κ L hσ h hq).trans
    (actual_choose_profile_sum_le_sourceWeighted σ κ L hσ h hL hq)

include hσ in
theorem terminalLayer_normalized_card_le_sourceWeighted (hq : 0< q) :
    normalizedTerminalCount σ κ h N ≤ sourceWeightedTerminalBound σ h := by
  calc
    _ ≤ ∑l : BoundedLengths (q:=q) (lengthBudget σ h),
      ∑v : actualProfiles σ κ l.val hσ h hq,
        (chooseProfileNumerator σ κ l.val hσ h v.val : ℝ)/(v.val.added.factorial : ℝ) :=
      terminalLayer_normalized_card_le_choose_profile_sum σ κ hσ h hq
    _ ≤ ∑l : BoundedLengths (q:=q) (lengthBudget σ h),sourceWeightedRawBound σ h := by
      apply Finset.sum_le_sum
      intro l hl
      exact actual_choose_profile_sum_le_sourceWeighted σ κ l.val hσ h l.property hq
    _=(Nat.card (BoundedLengths (q:=q) (lengthBudget σ h)) : ℝ)*sourceWeightedRawBound σ h := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ _:=mul_le_mul_of_nonneg_right (boundedLengths_card_le_entropy (q:=q) _)
      (by unfold sourceWeightedRawBound sourceWeightedProfileBound entropyRatio;positivity)

theorem sourceWeightedTerminalBound_times_budget_le :
    (lengthBudget σ h+1 : ℝ)*sourceWeightedTerminalBound σ h ≤ 
      (2 : ℝ)^(5*(∑b : Fin (2*q),(σ b).squares)+148*q+1902*h+93)*
        (envelopeSize σ h : ℝ)^(3*q+292*h) := by
  let S:=∑b : Fin (2*q),(σ b).squares
  let B:=lengthBudget σ h
  let V:=envelopeSize σ h
  let r:=rowOrientationBudget σ h
  have hr : 2*r ≤ 9*S+68*q+172*h:=by
    dsimp only [r,rowOrientationBudget,S]
    omega
  have hor:=orientation_entropy_le S q h r hr
  have hN : (B+1 : ℝ) ≤ 4096*entropyRatio^B:=polynomial_le_entropy B
  have h4097 : (4097 : ℝ)^(4*q) ≤ 2^(52*q) := by
    calc
      _ ≤ ((2 : ℝ)^13)^(4*q):=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _=2^(52*q):=by rw [←pow_mul];congr 1;omega
  have he : entropyRatio^B*entropyRatio^B*entropyRatio^(6*V)*entropyRatio^(slotBudget σ h)=
      entropyRatio^((36*S+280*q+688*h)+6*(1+36*S+280*q+688*h)+2*(8*S+64*q+172*h)) := by
    simp only [←pow_add]
    congr 1
    dsimp only [B,V,S,envelopeSize,slotBudget,lengthBudget]
    ring
  calc
    _ ≤ (4096*entropyRatio^B)*
      (entropyRatio^B*2^(52*q)*((4096 : ℝ)^6*entropyRatio^(6*V)*
        (2^(56*q+1810*h+2)*(V : ℝ)^(3*q+292*h)*2^r*entropyRatio^(slotBudget σ h)))) := by
      unfold sourceWeightedTerminalBound sourceWeightedRawBound sourceWeightedProfileBound
      apply mul_le_mul hN
      · gcongr <;> unfold entropyRatio <;> positivity
      · unfold entropyRatio
        positivity
      · unfold entropyRatio
        positivity
    _=(2 : ℝ)^(108*q+1810*h+86)*(V : ℝ)^(3*q+292*h)*
      (2^r*entropyRatio^((36*S+280*q+688*h)+6*(1+36*S+280*q+688*h)+2*(8*S+64*q+172*h))) := by
      rw [←he]
      have hc : (4096 : ℝ)*(4096 : ℝ)^6=2^84:=by norm_num
      have hcoef : (2 : ℝ)^(108*q+1810*h+86)=
          2^(52*q)*2^(56*q+1810*h+2)*(4096*(4096 : ℝ)^6) := by
        rw [hc,←pow_add,←pow_add]
        congr 1
        omega
      rw [hcoef]
      ring
    _ ≤ (2 : ℝ)^(108*q+1810*h+86)*(V : ℝ)^(3*q+292*h)*2^(5*S+40*q+92*h+7) :=
      mul_le_mul_of_nonneg_left hor (by positivity)
    _=_:=by
      have hcoef : (2 : ℝ)^(5*S+148*q+1902*h+93)=
          2^(108*q+1810*h+86)*2^(5*S+40*q+92*h+7) := by
        rw [←pow_add]
        congr 1
        omega
      dsimp only [V,S]
      rw [hcoef]
      ring

include hσ in
theorem sum_normalizedTerminalCount_le_sourceWeighted (hq : 0< q) (F : Finset ℕ) :
    (∑N∈F,normalizedTerminalCount σ κ h N) ≤ 
      (2 : ℝ)^(5*(∑b : Fin (2*q),(σ b).squares)+148*q+1902*h+93)*
        (envelopeSize σ h : ℝ)^(3*q+292*h) := by
  let B:=lengthBudget σ h
  let G:=F.filter (fun N=>N ≤ B)
  have hGF : G⊆Finset.range (B+1) := by
    intro N hN
    have hn:=(Finset.mem_filter.mp hN).2
    exact Finset.mem_range.mpr (by omega)
  have hcard : G.card ≤ B+1:=by simpa only [Finset.card_range] using Finset.card_le_card hGF
  have hsum : (∑N∈F,normalizedTerminalCount σ κ h N)=∑N∈G,normalizedTerminalCount σ κ h N := by
    symm
    apply Finset.sum_subset (Finset.filter_subset (fun N=>N ≤ B) F)
    intro N hN hNG
    have hlarge : B< N:=by
      have hn : ¬N ≤ B:=fun hn=>hNG (Finset.mem_filter.mpr ⟨hN,hn⟩)
      omega
    exact normalizedTerminalCount_eq_zero_of_large σ κ h hσ hq N hlarge
  rw [hsum]
  calc
    _ ≤ ∑N∈G,sourceWeightedTerminalBound σ h := by
      apply Finset.sum_le_sum
      intro N hN
      exact terminalLayer_normalized_card_le_sourceWeighted σ κ hσ h hq
    _=(G.card : ℝ)*sourceWeightedTerminalBound σ h:=by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (B+1 : ℝ)*sourceWeightedTerminalBound σ h:=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (by unfold sourceWeightedTerminalBound sourceWeightedRawBound sourceWeightedProfileBound entropyRatio;positivity)
    _ ≤ _:=sourceWeightedTerminalBound_times_budget_le σ h

include hσ in
theorem sum_normalizedTerminalCount_le_small_source (hq : 0< q) (F : Finset ℕ) :
    (∑N∈F,normalizedTerminalCount σ κ h N) ≤ 
      (2 : ℝ)^(5*(∑b : Fin (2*q),(σ b).squares)+2048*(q+h+1))*
        (envelopeSize σ h : ℝ)^(3*q+292*h) := by
  apply (sum_normalizedTerminalCount_le_sourceWeighted σ κ hσ h hq F).trans
  apply mul_le_mul_of_nonneg_right
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · positivity
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end
