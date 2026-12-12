import graph.marked.polynomial_absorption
import graph.k2.graph_noise_allocation

/-!
# Low

This module collects the following parts, each in its own section:

- `excess_marked_absorption`: Uniform numerical absorption of actual low-excess marked metadata
- `excess_marked_finite_sum`: Finite deficit strata sum with an absolute geometric factor
- `excess_marked_eventual_ratio`: Eventual dimension payment for every fixed excess-address power
-/

/-! ## `excess_marked_absorption` -/

section

/-! # Uniform numerical absorption of actual low-excess marked metadata

The address power above 4q is paid entirely by excess dimension. Fixed
polynomials in q enter a constant to the 2q power. The two checked polynomial
absorption lemmas pay local D and j powers with the strict tree entropy and
factor-radius margins respectively.
-/

set_option maxRecDepth 4096
open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem fixed_q_polynomial_bound (P q : ℕ) :
    ((q : ℝ)+1)^P ≤ ((2 : ℝ)^P)^(2*q) := by
  have hn : q+1 ≤ 2^q := Nat.succ_le_of_lt (show q < 2^q from Nat.lt_two_pow_self)
  have hr : (q : ℝ)+1 ≤ (2 : ℝ)^q := by exact_mod_cast hn
  have hr' : (q : ℝ)+1 ≤ (2 : ℝ)^(2*q) :=
    hr.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  calc
    _ ≤ ((2 : ℝ)^(2*q))^P := pow_le_pow_left₀ (by positivity) hr' P
    _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; exact Nat.mul_comm _ _

/-- The real global address degree is 4q. Additional powers and the fixed
stratum polynomial are absorbed without introducing any further q degree. -/
theorem low_excess_global_address_decay (L P q δ d : ℕ)
    (hq : 0 < q) (hqδ : q ≤ δ) (hd : 0 < d)
    (hratio : (((q : ℝ)+1)^L)/(d : ℝ) ≤ 1/2) :
    (((q : ℝ)+1)^(4*q+L*(δ-q)+P))/(d : ℝ)^δ ≤
      (4*(2 : ℝ)^P)^(2*q)*(q : ℝ)^(4*q)/(d : ℝ)^q*(1/2 : ℝ)^(δ-q) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hq)
  have hqbase : (q : ℝ)+1 ≤ 2*(q : ℝ) := by linarith
  have hmain : ((q : ℝ)+1)^(4*q) ≤ (4 : ℝ)^(2*q)*(q : ℝ)^(4*q) := by
    calc
      _ ≤ (2*(q : ℝ))^(4*q) := pow_le_pow_left₀ (by positivity) hqbase _
      _ = _ := by
        rw [mul_pow,show (4 : ℝ)=(2 : ℝ)^2 by norm_num,←pow_mul]
        congr 1
        congr 1
        omega
  have hfixed := fixed_q_polynomial_bound P q
  have hnum : ((q : ℝ)+1)^(4*q+P) ≤
      (4*(2 : ℝ)^P)^(2*q)*(q : ℝ)^(4*q) := by
    rw [pow_add]
    have hh := mul_le_mul hmain hfixed (by positivity) (by positivity)
    exact hh.trans_eq (by rw [mul_pow]; ring)
  have hrat : ((((q : ℝ)+1)^L)/(d : ℝ))^(δ-q) ≤ (1/2 : ℝ)^(δ-q) :=
    pow_le_pow_left₀ (by positivity) hratio _
  have heq : δ = q+(δ-q) := by omega
  have hdSplit : (d : ℝ)^δ = (d : ℝ)^q*(d : ℝ)^(δ-q) := by
    conv_lhs => rw [heq]
    exact pow_add _ _ _
  have hfactor : (((q : ℝ)+1)^(4*q+L*(δ-q)+P))/(d : ℝ)^δ =
      (((q : ℝ)+1)^(4*q+P))/(d : ℝ)^q *
        ((((q : ℝ)+1)^L)/(d : ℝ))^(δ-q) := by
    rw [show 4*q+L*(δ-q)+P=(4*q+P)+L*(δ-q) by omega,pow_add]
    rw [hdSplit,pow_mul,div_pow]
    field_simp [hdne]
  rw [hfactor]
  exact mul_le_mul (div_le_div_of_nonneg_right hnum (pow_nonneg hdR.le q)) hrat
    (by positivity) (by positivity)

/-- This generic form applies to the actual aggregate with, for example,
M=2000, L=20 and P=20. All constants are independent of dimension, treeword,
residual length and trace order. -/
theorem exists_low_excess_marked_absorption (M L P : ℕ) (C0 : ℝ) (hC0 : 1 ≤ C0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T D j q δ d : ℕ,
      0 < q → q ≤ δ → 0 < d → 3*T ≤ D → 1000*δ ≤ 1001*q →
      (((q : ℝ)+1)^L)/(d : ℝ) ≤ 1/2 →
      (d : ℝ)*C0^δ*((D : ℝ)+1)^(M*δ)*((j : ℝ)+1)^(M*δ)*
        ((q : ℝ)+1)^(4*q+L*(δ-q)+P)*(2 : ℝ)^(28*T*δ)/(d : ℝ)^δ ≤
      (d : ℝ)*C^(2*q)*(2 : ℝ)^(j*(2*q))*(3 : ℝ)^(6*D*q)*
        (q : ℝ)^(4*q)/(d : ℝ)^q*(1/2 : ℝ)^(δ-q) := by
  obtain ⟨Ce,hCe,he⟩ := exists_low_excess_ordinary_entropy_bound M
  obtain ⟨Ca,hCa,ha⟩ := exists_local_arity_polynomial_bound M
  let E : ℝ := max 1 Ce
  let A : ℝ := max 1 Ca
  let B : ℝ := C0*E*A
  let Q : ℝ := 4*(2 : ℝ)^P
  let C : ℝ := B*Q
  have hE : 1 ≤ E := le_max_left _ _
  have hA : 1 ≤ A := le_max_left _ _
  have hQ : 1 ≤ Q := by
    have hh : (1 : ℝ) ≤ (2 : ℝ)^P := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    dsimp only [Q]
    linarith
  have hB : 1 ≤ B := by
    have h01 := mul_nonneg (sub_nonneg.mpr hC0) (sub_nonneg.mpr hE)
    have h02 : 1 ≤ C0*E := by nlinarith
    have h03 := mul_nonneg (sub_nonneg.mpr h02) (sub_nonneg.mpr hA)
    dsimp only [B]
    nlinarith
  have hC : 1 ≤ C := by
    have hh := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hQ)
    dsimp only [C]
    nlinarith
  refine ⟨C,hC,?_⟩
  intro T D j q δ d hq hqδ hd hT hδ hratio
  have hδ2 : δ ≤ 2*q := by omega
  have hEnt : (2 : ℝ)^(28*T*δ)*((D : ℝ)+1)^(M*δ) ≤
      E^(2*q)*(3 : ℝ)^(6*D*q) :=
    (he T D q δ hT hδ).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCe.le (le_max_right 1 Ce) _) (by positivity))
  have hArity : ((j : ℝ)+1)^(M*δ) ≤ A^(2*q)*(2 : ℝ)^(j*(2*q)) :=
    (ha j q δ hδ2).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCa.le (le_max_right 1 Ca) _) (by positivity))
  have hBase : C0^δ ≤ C0^(2*q) := pow_le_pow_right₀ hC0 hδ2
  have hLocal : C0^δ*((D : ℝ)+1)^(M*δ)*((j : ℝ)+1)^(M*δ)*(2 : ℝ)^(28*T*δ) ≤
      B^(2*q)*(2 : ℝ)^(j*(2*q))*(3 : ℝ)^(6*D*q) := by
    have hh := mul_le_mul hBase hEnt (by positivity) (by positivity)
    have hh' := mul_le_mul hh hArity (by positivity) (by positivity)
    calc
      _ = (C0^δ*((2 : ℝ)^(28*T*δ)*((D : ℝ)+1)^(M*δ)))*((j : ℝ)+1)^(M*δ) := by ring
      _ ≤ _ := hh'
      _ = _ := by dsimp only [B]; rw [mul_pow,mul_pow]; ring
  have hAddress := low_excess_global_address_decay L P q δ d hq hqδ hd hratio
  have hfinal := mul_le_mul hLocal hAddress (by positivity) (by positivity)
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc
    _ = (d : ℝ)*
        ((C0^δ*((D : ℝ)+1)^(M*δ)*((j : ℝ)+1)^(M*δ)*(2 : ℝ)^(28*T*δ))*
          (((q : ℝ)+1)^(4*q+L*(δ-q)+P)/(d : ℝ)^δ)) := by ring
    _ ≤ (d : ℝ)*_ := mul_le_mul_of_nonneg_left hfinal hdR
    _ = _ := by dsimp only [C,Q]; rw [mul_pow]; ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `excess_marked_finite_sum` -/

section

/-! # Finite deficit strata sum with an absolute geometric factor -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem finite_half_geometric_sum_le_two (n : ℕ) :
    (∑ e ∈ Finset.range n, (1/2 : ℝ)^e) ≤ 2 := by
  have hformula : ∀ n : ℕ, (∑ e ∈ Finset.range n, (1/2 : ℝ)^e) =
      2*(1-(1/2 : ℝ)^n) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [hformula]
  have hh := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n
  linarith

/-- Subtracting the mandatory q deficit is injective on genuine strata.
An arbitrary finite collection of those strata costs geometric mass at most2. -/
theorem finite_excess_geometric_sum_le_two (q : ℕ) (F : Finset ℕ)
    (hF : ∀ δ ∈ F, q ≤ δ) :
    (∑ δ ∈ F, (1/2 : ℝ)^(δ-q)) ≤ 2 := by
  let N := (∑ n ∈ F, n)+1
  have hsub : F.image (fun δ => δ-q) ⊆ Finset.range N := by
    intro e he
    obtain ⟨δ,hδ,rfl⟩ := Finset.mem_image.mp he
    have hle : δ ≤ ∑ n ∈ F, n :=
      Finset.single_le_sum (fun n _ => Nat.zero_le n) hδ
    apply Finset.mem_range.mpr
    dsimp only [N]
    omega
  have hsum : (∑ e ∈ F.image (fun δ => δ-q), (1/2 : ℝ)^e) =
      (∑ δ ∈ F, (1/2 : ℝ)^(δ-q)) := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    have hqa := hF a ha
    have hqb := hF b hb
    change a-q = b-q at hab
    omega
  rw [←hsum]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (finite_half_geometric_sum_le_two N)

/-- A pointwise actual low-excess bound therefore sums over all its
finite deficit strata with a factor2, independently of the stratum cutoff. -/
theorem finite_low_excess_mass_le {A : ℝ} (hA : 0 ≤ A) (q : ℕ)
    (F : Finset ℕ) (hF : ∀ δ ∈ F, q ≤ δ) (mass : ℕ → ℝ)
    (hbound : ∀ δ ∈ F, mass δ ≤ A*(1/2 : ℝ)^(δ-q)) :
    (∑ δ ∈ F, mass δ) ≤ 2*A := by
  calc
    _ ≤ ∑ δ ∈ F, A*(1/2 : ℝ)^(δ-q) := Finset.sum_le_sum (fun δ hδ => hbound δ hδ)
    _ = A*∑ δ ∈ F, (1/2 : ℝ)^(δ-q) := (Finset.mul_sum _ _ _).symm
    _ ≤ A*2 := mul_le_mul_of_nonneg_left (finite_excess_geometric_sum_le_two q F hF) hA
    _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `excess_marked_eventual_ratio` -/

section

/-! # Eventual dimension payment for every fixed excess-address power -/

open Filter Topology
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

/-- The checked polynomial metadata certificate, at local vertex size
zero, supplies the exact geometric ratio required by low-excess summation. -/
theorem eventually_sharpenedTraceOrder_power_div_dimension_le_half (ε : ℝ) (L : ℕ) :
    ∀ᶠ d : ℕ in atTop,
      (((sharpenedTraceOrder ε d : ℝ)+1)^L)/(d : ℝ) ≤ 1/2 := by
  have hcert := K2ScalarEnvelope.eventually_polynomial_metadata_certificate ε
    (B := (1 : ℝ)) (by norm_num) L
  filter_upwards [hcert,eventually_gt_atTop (0 : ℕ)] with d hc hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have hlog : (0 : ℝ) ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  let q := sharpenedTraceOrder ε d
  let X : ℝ := (((2*q : ℕ) : ℝ)+1)^L
  have hX : 1 ≤ X := by
    dsimp only [X]
    exact one_le_pow₀ (by have hh : (0 : ℝ) ≤ ((2*q : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  have hpow : (4*X)^100 ≤ (d : ℝ) := by
    simpa only [q,X,Nat.cast_zero,zero_add,mul_one,one_mul] using hc 0 (by simpa only [Nat.cast_zero] using hlog)
  have hmono : 4*X ≤ (4*X)^100 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 4*X)
      (by norm_num : 1 ≤ 100)
  have hbase : (q : ℝ)+1 ≤ ((2*q : ℕ) : ℝ)+1 := by
    push_cast
    linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hloc : ((q : ℝ)+1)^L ≤ X :=
    pow_le_pow_left₀ (by positivity) hbase L
  apply (div_le_iff₀ hdR).mpr
  change ((q : ℝ)+1)^L ≤ (1/2 : ℝ)*d
  linarith

/-- The same certificate also pays doubled trace order in the low-excess
Holder term; its polynomial pool already contains2q+1. -/
theorem eventually_doubled_sharpenedTraceOrder_power_div_dimension_le_half (ε : ℝ) (L : ℕ) :
    ∀ᶠ d : ℕ in atTop,
      (((2*sharpenedTraceOrder ε d : ℕ) : ℝ)+1)^L/(d : ℝ) ≤ 1/2 := by
  have hcert := K2ScalarEnvelope.eventually_polynomial_metadata_certificate ε
    (B := (1 : ℝ)) (by norm_num) L
  filter_upwards [hcert,eventually_gt_atTop (0 : ℕ)] with d hc hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have hlog : (0 : ℝ) ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  let X : ℝ := (((2*sharpenedTraceOrder ε d : ℕ) : ℝ)+1)^L
  have hX : 1 ≤ X := by
    dsimp only [X]
    exact one_le_pow₀ (by have hh : (0 : ℝ) ≤ ((2*sharpenedTraceOrder ε d : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  have hpow : (4*X)^100 ≤ (d : ℝ) := by
    simpa only [X,Nat.cast_zero,zero_add,mul_one,one_mul] using
      hc 0 (by simpa only [Nat.cast_zero] using hlog)
  have hmono : 4*X ≤ (4*X)^100 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 4*X)
      (by norm_num : 1 ≤ 100)
  apply (div_le_iff₀ hdR).mpr
  change X ≤ (1/2 : ℝ)*d
  linarith

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
