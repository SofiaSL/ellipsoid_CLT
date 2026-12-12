import graph.sharp.variance_one_deficit_tail
import graph.terminal.metadata_smallness
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The pure-backtracking high-deficit tail has the required dimension scale

The extra full deficit per centered backtrack copy leaves enough dimension
margin for the already proved coarse metadata alphabet. This numerical step
uses the original cost cap `3*T ≤ log d`, never a merged graph's vertex cap.
-/

open scoped BigOperators Classical

set_option maxRecDepth 4096

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion NonnegativeMoments CorePhysical

private theorem backtrack_metadata_cost_le_sqrt {d h : ℝ} {T : ℕ}
    (hd : 1 ≤ d) (hh : 0 < h) (hmeta : (4*h)^100 ≤ d)
    (hcost : 3*(T : ℝ) ≤ Real.log d) :
    4*h*(2 : ℝ)^(2*T) ≤ Real.sqrt d := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have ha : 0 < 4*h := by positivity
  have hlog := Real.log_le_log (pow_pos ha 100) hmeta
  rw [Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hproduct := mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ 2*(T : ℝ))
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd
  apply (Real.log_le_log_iff
    (mul_pos ha (pow_pos (by norm_num : (0 : ℝ) < 2) _))
    (Real.sqrt_pos.2 hd0)).mp
  rw [Real.log_mul (ne_of_gt ha) (by positivity),Real.log_pow,Real.log_sqrt hd0.le]
  push_cast at hlog ⊢
  nlinarith

/-- The complete coarse high-deficit tail at `K=4q`, `δ≥2q` fits an
absolute `2/sqrt(d)` radius. No L1 coefficient or extra arity factor occurs. -/
theorem backtrack_high_deficit_tail_scale {d h : ℝ} {q T : ℕ}
    (hd : 1 ≤ d) (hh : 0 < h) (hq : 0 < q)
    (hmeta : (4*h)^100 ≤ d) (hcost : 3*(T : ℝ) ≤ Real.log d) :
    2*d*(h/d)^(2*q)*(2 : ℝ)^(4*q*(T+1)) ≤
      d*(2/Real.sqrt d)^(2*q) := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hroot := backtrack_metadata_cost_le_sqrt hd hh hmeta hcost
  have hratio : (h/d)*(2 : ℝ)^(2*(T+1)) ≤ 1/Real.sqrt d := by
    calc
      _ = (4*h*(2 : ℝ)^(2*T))/d := by
        rw [Nat.mul_add,Nat.mul_one,pow_add]
        norm_num
        ring
      _ ≤ Real.sqrt d/d := div_le_div_of_nonneg_right hroot hd0.le
      _ = 1/Real.sqrt d := by
        have hs0 : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hd0)
        have hs := Real.sq_sqrt hd0.le
        field_simp [ne_of_gt hd0,hs0]
        nlinarith
  have hratio0 : 0 ≤ (h/d)*(2 : ℝ)^(2*(T+1)) := by positivity
  have htwo : (2 : ℝ) ≤ (2 : ℝ)^(2*q) := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2*q))
  calc
    _ = 2*d*((h/d)*(2 : ℝ)^(2*(T+1)))^(2*q) := by
      rw [mul_pow,← pow_mul,show (2*(T+1))*(2*q) = 4*q*(T+1) by ring]
      ring
    _ ≤ 2*d*(1/Real.sqrt d)^(2*q) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio0 hratio _) (by positivity)
    _ ≤ (2 : ℝ)^(2*q)*d*(1/Real.sqrt d)^(2*q) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htwo hd0.le) (by positivity)
    _ = _ := by simp only [div_pow,one_pow]; ring

/-- The actual original-pattern tail, ready to dominate a sector whose
compensated expansion has `4q` original blocks and deficit at least `2q`.
This theorem does not assume or assert that an arbitrary SC collision
sector has such an expansion. -/
theorem actual_backtrack_high_deficit_tail_le
    {d m q Dv T : ℕ} (hd : 0 < d) (hq : 0 < q) (hT : T ≤ Dv)
    (f : DerivationTree →₀ ℝ) (hsep : Separated f) (hf : ∀ t, 0 ≤ f t)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1)
    (hmeta : (4*(terminalMetadataBase (4*q) Dv : ℝ))^100 ≤ d)
    (hlogcost : 3*(T : ℝ) ≤ Real.log (d : ℝ)) :
    (∑ δ ∈ Finset.Ico (2*q) (2*(4*q)*T+2),
      actualDeficitCoefficientSum f d m (4*q) δ) ≤
        (d : ℝ)*(2/Real.sqrt (d : ℝ))^(2*q) := by
  let h : ℝ := terminalMetadataBase (4*q) Dv
  have hh : 0 < h := Nat.cast_pos.mpr (terminalMetadataBase_pos (4*q) Dv)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hbase : 1 ≤ h := by
    simpa only [h,Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (by
      have := terminalMetadataBase_pos (4*q) Dv
      omega : 1 ≤ terminalMetadataBase (4*q) Dv)
  have hsmall : h/(d : ℝ) ≤ 1/2 := by
    have ha1 : 1 ≤ 4*h := by linarith
    have hpow : 4*h ≤ (4*h)^100 := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ ha1 (by norm_num : 1 ≤ 100))
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    apply (div_le_iff₀ hd0).mpr
    change (4*h)^100 ≤ (d : ℝ) at hmeta
    linarith
  have htail := actualDeficitCoefficientSum_variance_one_tail_le
    hd (by omega : 0 < 4*q) (by omega : 0 < 2*q) hT f hsep hf
    hvertex hcost hcal hγ hγ1 hV hsmall
  exact htail.trans (backtrack_high_deficit_tail_scale hd1 hh hq hmeta hlogcost)

set_option exponentiation.threshold 2000 in
/-- The existing polynomial certificate at `2q` also pays the actual
`4q`-block backtracking pool; doubling that pool only changes its fixed
leading coefficient. -/
theorem eventually_backtrack_terminalMetadataBase_certificate (ε : ℝ) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ Dv : ℕ, (Dv : ℝ) ≤ Real.log (d : ℝ) →
      (4*(terminalMetadataBase (4*sharpenedTraceOrder ε d) Dv : ℝ))^100 ≤ d := by
  let B : ℕ := 680*(5^241*3^96)
  have hcert := K2ScalarEnvelope.eventually_polynomial_metadata_certificate ε
    (B := ((B*2^1000 : ℕ) : ℝ)) (Nat.cast_nonneg _) 1000
  filter_upwards [hcert] with d hd Dv hDv
  have hsmall := hd Dv hDv
  have hpool : ((4*sharpenedTraceOrder ε d+1)*(Dv+1)) ≤
      2*((2*sharpenedTraceOrder ε d+1)*(Dv+1)) := by
    calc
      _ ≤ (2*(2*sharpenedTraceOrder ε d+1))*(Dv+1) :=
        Nat.mul_le_mul_right (Dv+1) (by omega)
      _ = _ := by ring
  have hnat : terminalMetadataBase (4*sharpenedTraceOrder ε d) Dv ≤
      (B*2^1000)*((2*sharpenedTraceOrder ε d+1)*(Dv+1))^1000 := by
    calc
      _ = B*((4*sharpenedTraceOrder ε d+1)*(Dv+1))^1000 := rfl
      _ ≤ B*(2*((2*sharpenedTraceOrder ε d+1)*(Dv+1)))^1000 :=
        Nat.mul_le_mul_left B (Nat.pow_le_pow_left hpool 1000)
      _ = _ := by rw [mul_pow]; ac_rfl
  have hreal : (terminalMetadataBase (4*sharpenedTraceOrder ε d) Dv : ℝ) ≤
      ((B*2^1000 : ℕ) : ℝ)*
        (((2*sharpenedTraceOrder ε d : ℕ)+1 : ℝ)*(Dv+1 : ℝ))^1000 := by
    exact_mod_cast hnat
  exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hreal (by norm_num : (0 : ℝ) ≤ 4)) 100).trans hsmall

/-- Uniform actual-`qsharp` pure-backtrack deficit tail. This is a proved
bound on the original overlap fibers, awaiting the separate exact sector
expansion to connect it to a matrix residual. -/
theorem eventually_actual_backtrack_high_deficit_tail (ε : ℝ) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ (m : ℕ) (γ : ℝ)
      (f : DerivationTree →₀ ℝ) (Dv : ℕ),
      (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 →
      Separated f → (∀ t, 0 ≤ f t) → leadingVariance γ f = 1 →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) →
      (Dv : ℝ) ≤ Real.log (d : ℝ) →
      (∑ δ ∈ Finset.Ico (2*sharpenedTraceOrder ε d)
        (2*(4*sharpenedTraceOrder ε d)*(Dv/3)+2),
        actualDeficitCoefficientSum f d m (4*sharpenedTraceOrder ε d) δ) ≤
          (d : ℝ)*(2/Real.sqrt (d : ℝ))^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_backtrack_terminalMetadataBase_certificate ε,
    eventually_sharpenedTraceOrder ε]
    with d hmeta horder m γ f Dv hcal hγ hγ1 hsep hf hV hvertex hDv
  have hcost : ∀ t ∈ f.support, t.cost ≤ Dv/3 := by
    intro t ht
    have hh := hvertex t ht
    rw [Cactus.encode_vertexCount] at hh
    omega
  have hlogcost : 3*((Dv/3 : ℕ) : ℝ) ≤ Real.log (d : ℝ) := by
    have hNat : 3*(Dv/3) ≤ Dv := by omega
    have hReal : 3*((Dv/3 : ℕ) : ℝ) ≤ Dv := by exact_mod_cast hNat
    exact hReal.trans hDv
  exact actual_backtrack_high_deficit_tail_le horder.1 horder.2.1
    (by omega : Dv/3 ≤ Dv) f hsep hf hvertex hcost hcal hγ hγ1 hV
    (hmeta Dv hDv) hlogcost

end EllipsoidFitting.Graph.OriginalEstimatesProof
