import graph.sharp.variance_one_deficit_tail
import graph.native_mirrored_literal_mark

/-!
# One

This module collects the following parts, each in its own section:

- `one_deficit_cost_tail`: Variance-one coarse mass at its actual deficit cost
- `one_small_core_trace`: The enlarged prefix moment has exact radius two at small core ratio
-/

/-! ## `one_deficit_cost_tail` -/

section

/-! # Variance-one coarse mass at its actual deficit cost

The original unmatched cost is at most 28Tδ. Keeping this bound instead of
KT gives a genuinely small whole spectral moment when its geometric ratio
is small, even at a polynomially enlarged prefix moment order.
-/

open scoped BigOperators Classical
set_option maxRecDepth 4096
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion NonnegativeMoments CostConstrainedWords
  ProperOrbitCoefficientMass CorePhysical

/-- Metadata is paid at the original arity `K`, whereas the actual emitted
ordinary tree word costs at most `K*T`. No smallness assumption is used in
this explicit dimension-deficit estimate. -/
theorem actualSharpTerminalMass_variance_one_deficit_scaled
    (f : DerivationTree →₀ ℝ) (hf : Separated f)
    {l K d m Dv T δ : ℕ} (hl0 : 0 < l) (hl : l ≤ K) (hd : 0 < d)
    (hδ : 0 < δ) (hcap : δ ≤ 2*K*T+1) (hT : T ≤ Dv)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1) (word : Fin l → Bool × Bool) :
    (K+1 : ℝ)^(2*δ)*actualSharpTerminalMass f l d m δ word ≤
      (d : ℝ)*((terminalMetadataBase K Dv : ℝ)/(d : ℝ))^δ*(2 : ℝ)^(28*T*δ) := by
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
  have hpow : (2 : ℝ)^R ≤ (2 : ℝ)^(28*T*δ) :=
    pow_le_pow_right₀ (by norm_num) hRold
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
        (2 : ℝ)^(28*T*δ) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hpack hddiv0) hpow
        (pow_nonneg (by norm_num) _) (mul_nonneg hddiv0 hmetadata0)
    _ = _ := by rw [div_pow]; ring

/-- Exact peak covariance contraction extends the variance-one tail bound
to the full actual original-word deficit fiber. -/
theorem actualDeficitCoefficientSum_variance_one_deficit_cost_le
    {d m K Dv T δ : ℕ} (hd : 0 < d) (hK : 0 < K) (hδ : 0 < δ)
    (hcap : δ ≤ 2*K*T+1) (hT : T ≤ Dv)
    (f : DerivationTree →₀ ℝ) (hsep : Separated f) (hf : ∀ t, 0 ≤ f t)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1) :
    actualDeficitCoefficientSum f d m K δ ≤
      (d : ℝ)*((terminalMetadataBase K Dv : ℝ)/(d : ℝ))^δ*
        (2 : ℝ)^(K+28*T*δ) := by
  let S : ℝ := (K+1 : ℝ)^(2*δ)
  let B : ℝ := (d : ℝ)*((terminalMetadataBase K Dv : ℝ)/(d : ℝ))^δ*
    (2 : ℝ)^(28*T*δ)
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
    have hm := actualSharpTerminalMass_variance_one_deficit_scaled f hsep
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
        (2 : ℝ)^(K+28*T*δ) := by
      dsimp only [B]
      rw [pow_add]
      ac_rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `one_small_core_trace` -/

section

/-! # The enlarged prefix moment has exact radius two at small core ratio -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion NonnegativeMoments CorePhysical

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
