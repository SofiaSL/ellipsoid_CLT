import graph.marked.polynomial_absorption

/-!
# Counted

This module collects the following parts, each in its own section:

- `counted_metadata_domination`: Numeric domination of the actual joint packet and quotient extensions
- `counted_cost_domination`: Remaining arity/cost prefactors in the actual counted stratum
-/

/-! ## `counted_metadata_domination` -/

section

/-! # Numeric domination of the actual joint packet and quotient extensions

Only the proved shared degree2M+R carries global factor addresses. All local
vertex powers and fixed alphabets contribute a constant or D polynomial per
actual deficit. No decoder, multiplicity or counting hypothesis is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def referenceMetadataConstant : ℝ := (2 : ℝ)^500*10590^2*3^56

set_option exponentiation.threshold 900 in
/-- This is the explicit raw product supplied by the actual finite global
writer and the checked quotient-extension count. -/
theorem reference_metadata_extension_numeric_bound (k D q δ0 δ M R : ℕ)
    (hqδ : q ≤ δ0) (hδ : δ0 ≤ δ) (hM : M ≤ 2*δ0) (hR : R ≤ 8*δ0)
    (hjoint : 2*M+R ≤ 4*q+8*(δ0-q)) :
    (2*(D : ℝ)+2)^(6*δ0)*10590^M*((k : ℝ)*D)^(2*M)*
        (2*(k : ℝ)*(D : ℝ)^2)^R*(2 : ℝ)^(450*δ0)*(3 : ℝ)^(56*δ0)*
          (max 2 ((k : ℝ)*D))^(3*(δ-δ0)) ≤
      referenceMetadataConstant^δ*((D : ℝ)+1)^(50*δ)*
        ((k : ℝ)+1)^(4*q+8*(δ-q)) := by
  let U : ℝ := (D : ℝ)+1
  let K : ℝ := (k : ℝ)+1
  let e : ℕ := δ-δ0
  have hU : 1 ≤ U := by dsimp only [U]; have hh : (0 : ℝ) ≤ D := Nat.cast_nonneg D; linarith
  have hK : 1 ≤ K := by dsimp only [K]; have hh : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hD : (D : ℝ) ≤ U := by dsimp only [U]; linarith
  have hk : (k : ℝ) ≤ K := by dsimp only [K]; linarith
  have hKU : 1 ≤ K*U := one_le_mul_of_one_le_of_one_le hK hU
  have hrowBase : (k : ℝ)*D ≤ K*U :=
    mul_le_mul hk hD (Nat.cast_nonneg D) (zero_le_one.trans hK)
  have hslotBase : 2*(k : ℝ)*(D : ℝ)^2 ≤ 2*K*U^2 := by
    have hh := mul_le_mul hk (pow_le_pow_left₀ (Nat.cast_nonneg D) hD 2)
      (pow_nonneg (Nat.cast_nonneg D) _) (zero_le_one.trans hK)
    nlinarith
  have hextBase : max 2 ((k : ℝ)*D) ≤ 2*K*U := by
    apply max_le
    · nlinarith
    · nlinarith
  have hlocal : (2*(D : ℝ)+2)^(6*δ0) ≤ (2*U)^(6*δ0) := by
    apply le_of_eq
    congr 1
    dsimp only [U]
    ring
  have hwick : (10590 : ℝ)^M ≤ 10590^(2*δ) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hrow : ((k : ℝ)*D)^(2*M) ≤ (K*U)^(2*M) :=
    pow_le_pow_left₀ (by positivity) hrowBase _
  have hslot : (2*(k : ℝ)*(D : ℝ)^2)^R ≤ (2*K*U^2)^R :=
    pow_le_pow_left₀ (by positivity) hslotBase _
  have htwo : (2 : ℝ)^(450*δ0) ≤ 2^(450*δ) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hthree : (3 : ℝ)^(56*δ0) ≤ 3^(56*δ) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hext : (max 2 ((k : ℝ)*D))^(3*e) ≤ (2*K*U)^(3*e) :=
    pow_le_pow_left₀ (by positivity) hextBase _
  have h1 := mul_le_mul hlocal hwick (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hrow (by positivity) (by positivity)
  have h3 := mul_le_mul h2 hslot (by positivity) (by positivity)
  have h4 := mul_le_mul h3 htwo (by positivity) (by positivity)
  have h5 := mul_le_mul h4 hthree (by positivity) (by positivity)
  have h6 := mul_le_mul h5 hext (by positivity) (by positivity)
  have h2exp : 6*δ0+R+450*δ+3*e ≤ 500*δ := by dsimp only [e]; omega
  have hUexp : 6*δ0+2*M+2*R+3*e ≤ 50*δ := by dsimp only [e]; omega
  have hKexp : 2*M+R+3*e ≤ 4*q+8*(δ-q) := by dsimp only [e]; omega
  have hp2 : (2 : ℝ)^(6*δ0+R+450*δ+3*e) ≤ 2^(500*δ) :=
    pow_le_pow_right₀ (by norm_num) h2exp
  have hpU : U^(6*δ0+2*M+2*R+3*e) ≤ U^(50*δ) := pow_le_pow_right₀ hU hUexp
  have hpK : K^(2*M+R+3*e) ≤ K^(4*q+8*(δ-q)) := pow_le_pow_right₀ hK hKexp
  have hh1 := mul_le_mul hp2 (le_refl ((10590 : ℝ)^(2*δ))) (by positivity) (by positivity)
  have hh2 := mul_le_mul hh1 (le_refl ((3 : ℝ)^(56*δ))) (by positivity) (by positivity)
  have hh3 := mul_le_mul hh2 hpU (by positivity) (by positivity)
  have hh4 := mul_le_mul hh3 hpK (by positivity) (by positivity)
  calc
    _ ≤ (2*U)^(6*δ0)*10590^(2*δ)*(K*U)^(2*M)*(2*K*U^2)^R*
        (2 : ℝ)^(450*δ)*(3 : ℝ)^(56*δ)*(2*K*U)^(3*e) := h6
    _ = (2 : ℝ)^(6*δ0+R+450*δ+3*e)*10590^(2*δ)*(3 : ℝ)^(56*δ)*
        U^(6*δ0+2*M+2*R+3*e)*K^(2*M+R+3*e) := by
      simp only [mul_pow,pow_mul,pow_add]
      ring
    _ ≤ (2 : ℝ)^(500*δ)*10590^(2*δ)*(3 : ℝ)^(56*δ)*U^(50*δ)*K^(4*q+8*(δ-q)) := hh4
    _ = _ := by
      dsimp only [referenceMetadataConstant,U,K]
      simp only [mul_pow,pow_mul]

/-- Flattening k original factors into 2q residual copies adds only local
j powers and the same sharp q address degree, up to an exponential constant. -/
theorem reference_flattened_address_numeric_bound (j k q δ L : ℕ)
    (hqδ : q ≤ δ) (hk : k ≤ j*(2*q)) :
    ((k : ℝ)+1)^(4*q+L*(δ-q)) ≤
      (2 : ℝ)^((4+L)*δ)*((j : ℝ)+1)^((4+L)*δ)*
        ((q : ℝ)+1)^(4*q+L*(δ-q)) := by
  have hbase : (k : ℝ)+1 ≤ 2*((j : ℝ)+1)*((q : ℝ)+1) := by
    have hh : (k : ℝ) ≤ (j : ℝ)*(2*(q : ℝ)) := by exact_mod_cast hk
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j),(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hdegree : 4*q+L*(δ-q) ≤ (4+L)*δ := by
    have hh := Nat.mul_le_mul_left L (Nat.sub_le δ q)
    nlinarith
  have hp2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdegree
  have hpj := pow_le_pow_right₀
    (by have hh : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith : (1 : ℝ) ≤ (j : ℝ)+1) hdegree
  calc
    _ ≤ (2*((j : ℝ)+1)*((q : ℝ)+1))^(4*q+L*(δ-q)) :=
      pow_le_pow_left₀ (by positivity) hbase _
    _ = (2 : ℝ)^(4*q+L*(δ-q))*((j : ℝ)+1)^(4*q+L*(δ-q))*
        ((q : ℝ)+1)^(4*q+L*(δ-q)) := by rw [mul_pow,mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hp2 hpj (by positivity) (by positivity)) (by positivity)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `counted_cost_domination` -/

section

/-! # Remaining arity/cost prefactors in the actual counted stratum -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The exact original and extension dimension factors combine before
any polynomial absorption, preserving the full excess dimension loss. -/
theorem reference_extension_dimension_scalar (d δ0 e : ℕ) (hd : 0 < d) :
    (((8 : ℝ)/(d : ℝ))^e)*((d : ℝ)*(8 : ℝ)^δ0/(d : ℝ)^δ0) =
      (d : ℝ)*(8 : ℝ)^(δ0+e)/(d : ℝ)^(δ0+e) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_pow,pow_add,pow_add]
  field_simp [hdR]

/-- The clean-pair arity sum and the square-root cost cap add only two
fixed q powers. Every D/j power fits into one extra local degree per deficit. -/
theorem reference_arity_sqrt_cost_all (j k q δ T D cap : ℕ)
    (hq : 0 < q) (hqδ : q ≤ δ) (hk : k ≤ j*(2*q))
    (hT : T ≤ D) (hcap : cap ≤ 28*T*δ) :
    ((k/2+1 : ℕ) : ℝ)*Real.sqrt (cap+1 : ℝ) ≤
      (114 : ℝ)^δ*((D : ℝ)+1)^δ*((j : ℝ)+1)^δ*((q : ℝ)+1)^2 := by
  have hδ1 : 1 ≤ δ := by omega
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hD1 : (1 : ℝ) ≤ (D : ℝ)+1 := by linarith
  have hj1 : (1 : ℝ) ≤ (j : ℝ)+1 := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ)+1 := by linarith
  have hArity : ((k/2+1 : ℕ) : ℝ) ≤ 2*((j : ℝ)+1)*((q : ℝ)+1) := by
    have hdiv : k/2+1 ≤ k+1 := Nat.add_le_add_right (Nat.div_le_self k 2) 1
    have hkr : (k : ℝ) ≤ (j : ℝ)*(2*(q : ℝ)) := by exact_mod_cast hk
    have hdr : ((k/2+1 : ℕ) : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hdiv
    nlinarith
  have hSQ : Real.sqrt (cap+1 : ℝ) ≤ ((cap+1 : ℕ) : ℝ) := by
    have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (cap+1 : ℝ))
    have hs0 := Real.sqrt_nonneg (cap+1 : ℝ)
    have hc1 : (1 : ℝ) ≤ (cap+1 : ℝ) := by
      have hh : (0 : ℝ) ≤ cap := Nat.cast_nonneg cap
      linarith
    have hle : Real.sqrt (cap+1 : ℝ) ≤ (cap+1 : ℝ) := by nlinarith
    simpa only [Nat.cast_add,Nat.cast_one] using hle
  have hd1 : (δ:ℝ)+1 ≤ 2^δ := by
    simpa only [mul_one, show (1:ℝ)+1=2 by norm_num, add_comm 1 (δ:ℝ)] using one_add_mul_le_pow (a := (1:ℝ)) (by norm_num) δ
  have hcapD : (cap:ℝ) ≤ 28*(D:ℝ)*δ := by
    exact_mod_cast hcap.trans (Nat.mul_le_mul_right δ (Nat.mul_le_mul_left 28 hT))
  have hcost : ((cap+1 : ℕ) : ℝ) ≤ 28*((D:ℝ)+1)*((δ:ℝ)+1) := by
    push_cast
    nlinarith only [hcapD, Nat.cast_nonneg (α:=ℝ) δ, hD0]
  have hcost' := hSQ.trans (hcost.trans (mul_le_mul_of_nonneg_left hd1 (by positivity)))
  have hproduct := mul_le_mul hArity hcost' (Real.sqrt_nonneg _) (by positivity)
  have h56 : (56:ℝ) ≤ 57^δ := by
    apply le_trans (by norm_num : (56:ℝ) ≤ 57)
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 57) hδ1
  have hpD : (D : ℝ)+1 ≤ ((D : ℝ)+1)^δ := by
    simpa only [pow_one] using pow_le_pow_right₀ hD1 hδ1
  have hpj : (j : ℝ)+1 ≤ ((j : ℝ)+1)^δ := by
    simpa only [pow_one] using pow_le_pow_right₀ hj1 hδ1
  have hconst : 56*(2:ℝ)^δ ≤ 114^δ := by
    apply (mul_le_mul_of_nonneg_right h56 (by positivity : 0 ≤ (2:ℝ)^δ)).trans_eq
    rw [←mul_pow]; norm_num
  have hlocal := mul_le_mul (mul_le_mul hconst hpD (by positivity) (by positivity)) hpj
    (by positivity) (by positivity)
  have hqq : (q:ℝ)+1 ≤ ((q:ℝ)+1)^2 := by nlinarith only [hq1, sq_nonneg (q:ℝ)]
  calc
    _ ≤ (2*((j:ℝ)+1)*((q:ℝ)+1))*(28*((D:ℝ)+1)*2^δ) := hproduct
    _ = ((56*2^δ)*((D:ℝ)+1)*((j:ℝ)+1))*((q:ℝ)+1) := by ring
    _ ≤ _ := mul_le_mul hlocal hqq (by positivity) (by positivity)

set_option linter.unusedVariables false in
theorem reference_arity_sqrt_cost_numeric_bound (j k q δ T D cap : ℕ)
    (hq : 0 < q) (hqδ : q ≤ δ) (hδ : δ ≤ 2*q) (hk : k ≤ j*(2*q))
    (hT : T ≤ D) (hcap : cap ≤ 28*T*δ) :
    ((k/2+1 : ℕ) : ℝ)*Real.sqrt (cap+1 : ℝ) ≤
      (114 : ℝ)^δ*((D : ℝ)+1)^δ*((j : ℝ)+1)^δ*((q : ℝ)+1)^2 :=
  reference_arity_sqrt_cost_all j k q δ T D cap hq hqδ hk hT hcap

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
