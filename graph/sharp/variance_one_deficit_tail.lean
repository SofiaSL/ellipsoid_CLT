import graph.native_mirrored_literal_mark
import graph.actual.wick_finite_label_realization
import graph.greedy.actual_terminal_mass
import graph.sharp.actual
import graph.k2.graph_noise_allocation
import graph.unrestricted_wick_pairing_count
import graph.terminal.metadata_smallness

/-!
# Variance one deficit tail

This module collects the following parts, each in its own section:

- `finite_trace`: The finite actual trace estimate from the actual weighted core encoder
- `eventual_trace`: The original sharpened trace estimate with uniform constant two
- `variance_one_deficit_tail`: Variance-only bounds on actual high-deficit fibers
-/

/-! ## `finite_trace` -/

section

/-!
# The finite actual trace estimate from the actual weighted core encoder

The same positive deficit passes through every greedy deletion. Its stopped
actual pattern/Wick mass is bounded at the original metadata scale, then
the original sparse word and geometric deficit sums are paid exactly once.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion CorePhysical

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `eventual_trace` -/

section

/-!
# The original sharpened trace estimate with uniform constant two

Polynomial metadata is eventually absorbed uniformly over Dv ≤ log d.
Signed isomorphic coefficients are collected before absolute values. The
finite proof preserves their original variance and coefficient budgets.
-/

open Filter MeasureTheory
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion CorePhysical

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `variance_one_deficit_tail` -/

section

/-!
# Variance-only bounds on actual high-deficit fibers

At variance one, exact clean covariance summation and the proper-tree orbit
bound cost only `sqrt(R+1)*2^R` for an ordinary word of cost at most `R`.
The actual original-cost cutoff keeps this exponential at `2^(k*T)`.
All other finite data fit the existing deficit polynomial. The final fiber
bound can therefore reserve dimension loss for a genuine marked sector,
without inserting an L1 noise radius at each original graph factor.
-/

open scoped BigOperators Classical

set_option maxRecDepth 4096

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion NonnegativeMoments CostConstrainedWords
  ProperOrbitCoefficientMass CorePhysical

theorem sharpCleanCodeMass_le_variance_one
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 0 ≤ γ)
    (hV : leadingVariance γ f = 1) (p u R : ℕ) (M : Type*) [Fintype M] :
    sharpCleanCodeMass f γ p u R M ≤
      (Nat.card M : ℝ)*Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R := by
  let S := ∑ w ∈ supportedWordsWithinCost f u R, discountedWord γ f w
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun w _ => discountedWord_nonneg γ w)
  have hSsq : S^2 ≤ (R+1 : ℝ)*(4 : ℝ)^R := by
    simpa only [S,hV,one_pow,mul_one,Nat.cast_add,Nat.cast_one] using
      supported_joint_sum_sq_le_variance f hf hγ u R
  have hbound : S ≤ Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R := by
    have hright0 : 0 ≤ Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R := by positivity
    have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ (R+1 : ℝ))
    have hright : (Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R)^2 =
        (R+1 : ℝ)*(4 : ℝ)^R := by
      rw [mul_pow,hsqrt,← pow_mul,show R*2 = 2*R by omega,pow_mul]
      norm_num
    nlinarith
  calc
    _ ≤ (Nat.card M : ℝ)*S := by
      simpa only [hV,one_pow,one_mul,S] using sharpCleanCodeMass_le_joint f hf hγ p u R M
    _ ≤ (Nat.card M : ℝ)*(Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R) :=
      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = _ := by ring

theorem sharpAllCleanCodeMass_le_variance_one
    (f : DerivationTree →₀ ℝ) (hf : Separated f) {γ : ℝ} (hγ : 0 ≤ γ)
    (hV : leadingVariance γ f = 1) (k R : ℕ) (M : Type*) [Fintype M] :
    sharpAllCleanCodeMass f γ k R M ≤
      ((k/2+1 : ℕ) : ℝ)*(Nat.card M : ℝ)*Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R := by
  unfold sharpAllCleanCodeMass
  calc
    _ ≤ ∑ _p : Fin (k/2+1),
        (Nat.card M : ℝ)*Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R := by
      apply Finset.sum_le_sum
      intro p _
      exact sharpCleanCodeMass_le_variance_one f hf hγ hV p.val (k-2*p.val) R M
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]
      ring

/-- Metadata is paid at the original arity `K`, whereas the actual emitted
ordinary tree word costs at most `K*T`. No smallness assumption is used in
this explicit dimension-deficit estimate. -/
theorem actualSharpTerminalMass_variance_one_scaled
    (f : DerivationTree →₀ ℝ) (hf : Separated f)
    {l K d m Dv T δ : ℕ} (hl0 : 0 < l) (hl : l ≤ K) (hd : 0 < d)
    (hδ : 0 < δ) (hcap : δ ≤ 2*K*T+1) (hT : T ≤ Dv)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1) (word : Fin l → Bool × Bool) :
    (K+1 : ℝ)^(2*δ)*actualSharpTerminalMass f l d m δ word ≤
      (d : ℝ)*((terminalMetadataBase K Dv : ℝ)/(d : ℝ))^δ*(2 : ℝ)^(K*T) := by
  let R := actualSharpCostCap l T δ
  let S : ℝ := (K+1 : ℝ)^(2*δ)
  let M := ActualSharpCoreMetadata l Dv δ
  have hactual := actualSharpTerminalMass_le_costCappedMass
    hl0 hδ hd hvertex hcost hcal hγ hγ1 (word := word)
  have hmass := sharpAllCleanCodeMass_le_variance_one f hf (by linarith : 0 ≤ γ) hV l R M
  have hRold : R ≤ 28*T*δ := Nat.min_le_left _ _
  have hRK : R ≤ K*T :=
    (Nat.min_le_right _ _).trans (Nat.mul_le_mul_right T hl)
  have hsqrt : Real.sqrt (R+1 : ℝ) ≤ ((28*T*δ+1 : ℕ) : ℝ) := by
    have hcount : (R+1 : ℝ) ≤ ((28*T*δ+1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hRold 1
    have hs := Real.sq_sqrt (by positivity : 0 ≤ (R+1 : ℝ))
    have hs0 := Real.sqrt_nonneg (R+1 : ℝ)
    have h1 : 1 ≤ (R+1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ R+1)
    have hsle : Real.sqrt (R+1 : ℝ) ≤ (R+1 : ℝ) := by nlinarith
    exact hsle.trans hcount
  have hcard : ((l/2+1 : ℕ) : ℝ)*(8 : ℝ)^δ*S*(Nat.card M : ℝ)*
      (((28*T*δ+1 : ℕ) : ℝ)) ≤ (terminalMetadataBase K Dv : ℝ)^δ := by
    have hc := terminal_metadata_radius_certificate_below hl hT (by omega : 1 ≤ δ) hcap
    dsimp only [S,M]
    exact_mod_cast hc
  have hpack : S*(8 : ℝ)^δ*(((l/2+1 : ℕ) : ℝ)*(Nat.card M : ℝ)*
      Real.sqrt (R+1 : ℝ)) ≤ (terminalMetadataBase K Dv : ℝ)^δ := by
    calc
      _ = ((l/2+1 : ℕ) : ℝ)*(8 : ℝ)^δ*S*(Nat.card M : ℝ)*
          Real.sqrt (R+1 : ℝ) := by ring
      _ ≤ ((l/2+1 : ℕ) : ℝ)*(8 : ℝ)^δ*S*(Nat.card M : ℝ)*
          (((28*T*δ+1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsqrt (by dsimp [S]; positivity)
      _ ≤ _ := hcard
  have hpow : (2 : ℝ)^R ≤ (2 : ℝ)^(K*T) :=
    pow_le_pow_right₀ (by norm_num) hRK
  have hddiv0 : 0 ≤ (d : ℝ)/(d : ℝ)^δ :=
    div_nonneg (Nat.cast_nonneg d) (pow_nonneg (Nat.cast_nonneg d) δ)
  have hmetadata0 : 0 ≤ (terminalMetadataBase K Dv : ℝ)^δ :=
    pow_nonneg (Nat.cast_nonneg _) δ
  calc
    _ ≤ S*(((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ)*
        sharpAllCleanCodeMass f γ l R M) :=
      mul_le_mul_of_nonneg_left hactual (by dsimp [S]; positivity)
    _ ≤ S*(((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ)*
        (((l/2+1 : ℕ) : ℝ)*(Nat.card M : ℝ)*Real.sqrt (R+1 : ℝ)*(2 : ℝ)^R)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmass (by positivity)) (by dsimp [S]; positivity)
    _ = ((d : ℝ)/(d : ℝ)^δ)*
        (S*(8 : ℝ)^δ*(((l/2+1 : ℕ) : ℝ)*(Nat.card M : ℝ)*Real.sqrt (R+1 : ℝ)))*
          (2 : ℝ)^R := by ring
    _ ≤ ((d : ℝ)/(d : ℝ)^δ)*(terminalMetadataBase K Dv : ℝ)^δ*
        (2 : ℝ)^(K*T) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hpack hddiv0) hpow
        (pow_nonneg (by norm_num) _) (mul_nonneg hddiv0 hmetadata0)
    _ = _ := by rw [div_pow]; ring

/-- Exact peak covariance contraction extends the variance-one tail bound
to the full actual original-word deficit fiber. -/
theorem actualDeficitCoefficientSum_variance_one_le
    {d m K Dv T δ : ℕ} (hd : 0 < d) (hK : 0 < K) (hδ : 0 < δ)
    (hcap : δ ≤ 2*K*T+1) (hT : T ≤ Dv)
    (f : DerivationTree →₀ ℝ) (hsep : Separated f) (hf : ∀ t, 0 ≤ f t)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1) :
    actualDeficitCoefficientSum f d m K δ ≤
      (d : ℝ)*((terminalMetadataBase K Dv : ℝ)/(d : ℝ))^δ*
        (2 : ℝ)^(K*(T+1)) := by
  let S : ℝ := (K+1 : ℝ)^(2*δ)
  let B : ℝ := (d : ℝ)*((terminalMetadataBase K Dv : ℝ)/(d : ℝ))^δ*
    (2 : ℝ)^(K*T)
  let L : ℝ := B/S
  have hS : 0 < S := by dsimp [S]; positivity
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hbase0 : 0 ≤ (terminalMetadataBase K Dv : ℝ)/(d : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hB0 : 0 ≤ B := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hbase0 δ))
    (pow_nonneg (by norm_num) _)
  have hL : 0 ≤ L := div_nonneg hB0 hS.le
  have hterminal (n : ℕ) (hn : n+3 ≤ K)
      (word : Fin (n+3) → Bool × Bool) (ha : greedyFRPeak word = none) :
      weightedGreedyDeficitMass d m (fun t : f.support => t.val) (fun t => f t.val)
        (n+3) word (δ : ℤ) ≤ L*(1 : ℝ)^(n+3) := by
    rw [weightedGreedyDeficitMass_none_eq_actualSharpTerminalMass_of_nonneg n d m δ f hf word ha]
    have hm := actualSharpTerminalMass_variance_one_scaled f hsep
      (by omega : 0 < n+3) hn hd hδ hcap hT hvertex hcost hcal hγ hγ1 hV word
    change S*actualSharpTerminalMass f (n+3) d m δ word ≤ B at hm
    simp only [one_pow,mul_one]
    calc
      _ = (S*actualSharpTerminalMass f (n+3) d m δ word)/S := by field_simp [hS0]
      _ ≤ B/S := div_le_div_of_nonneg_right hm hS.le
      _ = L := rfl
  have hb := actualDeficitCoefficientSum_le_of_terminal_bounds hd hK hδ f hf hcal hL
    (by norm_num : (0 : ℝ) ≤ 1) (by rw [hV]; norm_num) hterminal
  have hSL : S*L = B := mul_div_cancel₀ B hS0
  calc
    _ ≤ (2 : ℝ)^K*S*L*(1 : ℝ)^K := hb
    _ = (2 : ℝ)^K*(S*L) := by rw [one_pow,mul_one,mul_assoc]
    _ = (2 : ℝ)^K*B := congrArg (fun b : ℝ => (2 : ℝ)^K*b) hSL
    _ = (d : ℝ)*((terminalMetadataBase K Dv : ℝ)/(d : ℝ))^δ*
        (2 : ℝ)^(K*(T+1)) := by
      dsimp only [B]
      rw [Nat.mul_add,Nat.mul_one,pow_add]
      ac_rfl

private theorem sum_range_pow_le_two {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1/2)
    (n : ℕ) : (∑ i ∈ Finset.range n, x^i) ≤ 2 := by
  have hsharp : ∀ n : ℕ, (∑ i ∈ Finset.range n, x^i) ≤ 2-2*x^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]
      have hgap : 0 ≤ (1-2*x)*x^n :=
        mul_nonneg (by linarith) (pow_nonneg hx n)
      linarith
  exact (hsharp n).trans (by nlinarith [pow_nonneg hx n])

/-- A finite geometric high-deficit tail. This keeps its minimum deficit
visible, so a concrete residual-sector loss can be inserted afterwards. -/
theorem actualDeficitCoefficientSum_variance_one_tail_le
    {d m K Dv T r : ℕ} (hd : 0 < d) (hK : 0 < K) (hr : 0 < r)
    (hT : T ≤ Dv) (f : DerivationTree →₀ ℝ) (hsep : Separated f)
    (hf : ∀ t, 0 ≤ f t)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1)
    (hsmall : (terminalMetadataBase K Dv : ℝ)/(d : ℝ) ≤ 1/2) :
    (∑ δ ∈ Finset.Ico r (2*K*T+2), actualDeficitCoefficientSum f d m K δ) ≤
      2*(d : ℝ)*((terminalMetadataBase K Dv : ℝ)/(d : ℝ))^r*
        (2 : ℝ)^(K*(T+1)) := by
  let x : ℝ := (terminalMetadataBase K Dv : ℝ)/(d : ℝ)
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hgeom : (∑ δ ∈ Finset.Ico r (2*K*T+2), x^δ) ≤ 2*x^r := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_range_pow_le_two hx hsmall _) (pow_nonneg hx r)).trans_eq
      (by ring)
  calc
    _ ≤ ∑ δ ∈ Finset.Ico r (2*K*T+2),
        (d : ℝ)*x^δ*(2 : ℝ)^(K*(T+1)) := by
      apply Finset.sum_le_sum
      intro δ hδ
      have hh := Finset.mem_Ico.mp hδ
      exact actualDeficitCoefficientSum_variance_one_le hd hK (by omega) (by omega)
        hT f hsep hf hvertex hcost hcal hγ hγ1 hV
    _ = (d : ℝ)*(∑ δ ∈ Finset.Ico r (2*K*T+2), x^δ)*
        (2 : ℝ)^(K*(T+1)) := by simp only [Finset.sum_mul,Finset.mul_sum]
    _ ≤ (d : ℝ)*(2*x^r)*(2 : ℝ)^(K*(T+1)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg d)) (by positivity)
    _ = _ := by dsimp [x]; ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
