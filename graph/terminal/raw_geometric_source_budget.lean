import graph.vertical.root.pair.terminal.source_count
import graph.mp.weighted_binomial_bound
import graph.horizontal.source

/-!
# Raw geometric source budget

This module collects the following parts, each in its own section:

- `excess_geometric_mass`: The terminal polynomial pool changes with the actual deficit excess. Its baseline3q power costs a CONSTANT per excess, not a cutoff or q per excess. The remaining power is bounded on its true finite e
- `raw_geometric_source_budget`: Scalar funding for the actual raw-terminal expression. All auxiliary powers are paid by the original source-vertex budget or the true excess. The signed dimension exponent is an integer power througho
-/

/-! ## `excess_geometric_mass` -/

section

/-! The terminal polynomial pool changes with the actual deficit excess.
Its baseline3q power costs a CONSTANT per excess, not a cutoff or q per
excess. The remaining power is bounded on its true finite excess domain
before a geometric sum is used. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open MPForcedRecurrence

noncomputable def terminalExcessPool (S q e : ℕ) : ℝ :=
  (1+36*S+280*q+688*e : ℕ)

private theorem exp_eight_le_two_pow_twelve : Real.exp 8 ≤ (2 : ℝ)^12 := by
  have hl : (8 : ℝ) ≤ 12*Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc
    _ ≤ Real.exp (12*Real.log 2):=Real.exp_le_exp.mpr hl
    _=_:=by rw [show (12 : ℝ)*Real.log 2=(12 : ℕ)*Real.log 2 by norm_num,
      Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The growing terminal pool has a fixed per-excess deformation cost.
The original3q polynomial budget remains at the ZERO-excess source pool. -/
theorem terminalExcessPool_baseline_power_le (S q e : ℕ) :
    (terminalExcessPool S q e)^(3*q) ≤
      (terminalExcessPool S q 0)^(3*q)*(2 : ℝ)^(12*e) := by
  let V : ℝ:=terminalExcessPool S q 0
  let x : ℝ:=688*(e : ℝ)/V
  have hV : 0 < V := by dsimp only [V,terminalExcessPool];positivity
  have hx : 0 ≤ x:=by dsimp only [x];positivity
  have hpool : terminalExcessPool S q e=V*(1+x) := by
    dsimp only [terminalExcessPool,V,x]
    push_cast
    field_simp
    ring
  have hbase : 280*(q : ℝ) ≤ V := by
    dsimp only [V,terminalExcessPool]
    push_cast
    nlinarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
  have hscale : ((3*q : ℕ) : ℝ)*x ≤ 8*(e : ℝ) := by
    have hc : 2064*(q : ℝ) ≤ 8*V:=by linarith
    have hh:=mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg e)
    dsimp only [x]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hV).mpr
    push_cast
    nlinarith only [hh]
  have hexp : (1+x)^(3*q) ≤ Real.exp (8*(e : ℝ)) := by
    calc
      _ ≤ (Real.exp x)^(3*q):=pow_le_pow_left₀ (by linarith)
        (by simpa only [add_comm] using Real.add_one_le_exp x) _
      _=Real.exp (((3*q : ℕ) : ℝ)*x):=(Real.exp_nat_mul x (3*q)).symm
      _ ≤ _:=Real.exp_le_exp.mpr hscale
  have hpow : Real.exp (8*(e : ℝ)) ≤ (2 : ℝ)^(12*e) := by
    calc
      _=(Real.exp 8)^e:=by rw [show (8 : ℝ)*(e : ℝ)=(e : ℝ)*8 by ring,Real.exp_nat_mul]
      _ ≤ ((2 : ℝ)^12)^e:=pow_le_pow_left₀ (Real.exp_nonneg _) exp_eight_le_two_pow_twelve e
      _=_:=(pow_mul _ _ _).symm
  rw [hpool,mul_pow]
  exact mul_le_mul_of_nonneg_left (hexp.trans hpow) (pow_nonneg hV.le _)

set_option exponentiation.threshold 4238 in
/-- The complete finite excess sum is geometric only after bounding its
actual finite pool. No unrestricted growing-pool tail is asserted. -/
theorem terminalExcessPool_finite_mass_le_two (S q E : ℕ) {d : ℝ} (hd : 0 < d)
    (hsmall : (2 : ℝ)^2119*(terminalExcessPool S q E)^292/d ≤ 1/2) :
    (∑e : Fin (E+1),(2 : ℝ)^(2107*e.val)*
      (terminalExcessPool S q e.val)^(3*q+292*e.val)/d^e.val) ≤
      2*(terminalExcessPool S q 0)^(3*q) := by
  let r : ℝ:=(2 : ℝ)^2119*(terminalExcessPool S q E)^292/d
  have hp (e : ℕ) : 0 ≤ terminalExcessPool S q e:=by unfold terminalExcessPool;positivity
  have hpoint (e : Fin (E+1)) :
      (2 : ℝ)^(2107*e.val)*(terminalExcessPool S q e.val)^(3*q+292*e.val)/d^e.val ≤
      (terminalExcessPool S q 0)^(3*q)*r^e.val := by
    clear hsmall
    have he : e.val ≤ E:=Nat.le_of_lt_succ e.isLt
    have hpool : terminalExcessPool S q e.val ≤ terminalExcessPool S q E := by
      unfold terminalExcessPool
      exact_mod_cast (show 1+36*S+280*q+688*e.val ≤ 1+36*S+280*q+688*E by omega)
    have hb:=terminalExcessPool_baseline_power_le S q e.val
    calc
      _=(2 : ℝ)^(2107*e.val)*(terminalExcessPool S q e.val)^(3*q)*
          (terminalExcessPool S q e.val)^(292*e.val)/d^e.val := by rw [pow_add];ring
      _ ≤ (2 : ℝ)^(2107*e.val)*
          ((terminalExcessPool S q 0)^(3*q)*(2 : ℝ)^(12*e.val))*
          (terminalExcessPool S q E)^(292*e.val)/d^e.val := by
        gcongr <;> unfold terminalExcessPool <;> positivity
      _=_:=by
        dsimp only [r]
        have heq : (2119 : ℕ)*e.val=2107*e.val+12*e.val:=by omega
        rw [div_pow,mul_pow,←pow_mul,heq,pow_add]
        ring
  have hr : 0 ≤ r:=by dsimp only [r];positivity
  have hr2 : r ≤ 1/2 := hsmall
  clear_value r
  clear hsmall
  have hgeom : (∑e : Fin (E+1),r^e.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range]
    have hh:=finite_geometric_mass_le hr (lt_of_le_of_lt hr2 (by norm_num)) (Finset.range (E+1))
    have hi:=inv_anti₀ (by norm_num : (0 : ℝ) < 1/2)
      (show (1/2 : ℝ) ≤ 1-r by linarith)
    norm_num at hi
    exact hh.trans hi
  calc
    _ ≤ ∑e : Fin (E+1),(terminalExcessPool S q 0)^(3*q)*r^e.val :=
      Finset.sum_le_sum (fun e _=>hpoint e)
    _=(terminalExcessPool S q 0)^(3*q)*(∑e : Fin (E+1),r^e.val):=(Finset.mul_sum _ _ _).symm
    _ ≤ (terminalExcessPool S q 0)^(3*q)*2:=mul_le_mul_of_nonneg_left hgeom (pow_nonneg (hp 0) _)
    _=_:=by ring

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end

/-! ## `raw_geometric_source_budget` -/

section

/-! Scalar funding for the actual raw-terminal expression. All auxiliary
powers are paid by the original source-vertex budget or the true excess.
The signed dimension exponent is an integer power throughout. No Gaussian
moment, terminal count or centered Schur estimate is assumed here. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite HorizontalSpaceSupport

theorem rawTerminal_source_factor_le (S q Dv : ℕ)
    (hbudget : 3*S+2*q ≤ 2*q*Dv) :
    (2 : ℝ)^(5*S)*(7/2 : ℝ)^(4*S) ≤ 3^(6*q*Dv) := by
  have hb : 3*S+2*q ≤ 2*(q*Dv) := by simpa only [Nat.mul_assoc] using hbudget
  have he : 9*S ≤ 6*q*Dv := by
    have hh : 9*S ≤ 6*(q*Dv) := by omega
    simpa only [Nat.mul_assoc] using hh
  calc
    _ = ((2 : ℝ)^5*(7/2 : ℝ)^4)^S := by rw [mul_pow,←pow_mul,←pow_mul]
    _ ≤ ((3 : ℝ)^9)^S := pow_le_pow_left₀ (by norm_num) (by norm_num) S
    _ = (3 : ℝ)^(9*S) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) he

/-- The source budget comes from the genuine balanced horizontal grammar. -/
theorem properHorizontalFamily_rawTerminal_source_factor_le (q Dv : ℕ)
    (σ : Fin (2*q) → FramedShape) (hσ : ∀b,ProperHorizontalShape (σ b))
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv) :
    (2 : ℝ)^(5*(∑b,(σ b).squares)) *
      (7/2 : ℝ)^(4*(∑b,(σ b).squares)) ≤ 3^(6*q*Dv) :=
  rawTerminal_source_factor_le _ q Dv
    (properHorizontalFamily_square_vertex_budget σ hσ Dv hDv)

theorem terminalExcessPool_zero_le_original_budget (S q Dv : ℕ) (hq : 0 < q)
    (hbudget : 3*S+2*q ≤ 2*q*Dv) :
    terminalExcessPool S q 0 ≤ (512 : ℝ)*(q : ℝ)*(Dv : ℝ) := by
  have hb : 3*S+2*q ≤ 2*(q*Dv) := by simpa only [Nat.mul_assoc] using hbudget
  have hn : 1+36*S+280*q ≤ 512*(q*Dv) := by omega
  have hr : ((1+36*S+280*q : ℕ) : ℝ) ≤ ((512*(q*Dv) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hn
  simpa only [terminalExcessPool,mul_zero,add_zero,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using hr

noncomputable def rawTerminalScalarProduct (S q e : ℕ) (Bgeo d : ℝ) : ℝ :=
  8*Bgeo^(2*q)*(7/2 : ℝ)^(4*S+32*q+86*e)*8^(11*e+q)*
    2^(5*S+148*q+1902*e+93)*(terminalExcessPool S q e)^(3*q+292*e)*
      d^((1 : ℤ)-(q : ℤ)-(e : ℤ))

private theorem rawTerminal_remaining_scalar_le (q e : ℕ) :
    (8 : ℝ)*(7/2 : ℝ)^(32*q+86*e)*8^(11*e+q)*2^(148*q+1902*e+93) ≤
      2^(215*q+2107*e+96) := by
  have hseven : (7/2 : ℝ)^(32*q+86*e) ≤ (2 : ℝ)^(64*q+172*e) := by
    calc
      _ ≤ (4 : ℝ)^(32*q+86*e) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = _ := by
        rw [show (4 : ℝ)=2^2 by norm_num,←pow_mul]
        congr 1
        omega
  have height : (8 : ℝ)^(11*e+q) = (2 : ℝ)^(33*e+3*q) := by
    rw [show (8 : ℝ)=2^3 by norm_num,←pow_mul]
    congr 1
    omega
  calc
    _ ≤ (8 : ℝ)*2^(64*q+172*e)*2^(33*e+3*q)*2^(148*q+1902*e+93) := by
      rw [height]
      gcongr
    _ = _ := by
      rw [show (8 : ℝ)=2^3 by norm_num,←pow_add,←pow_add,←pow_add]
      congr 1
      omega

private theorem even_radius_nonneg (Bgeo : ℝ) (q : ℕ) : 0 ≤ Bgeo^(2*q) := by
  rw [show 2*q=q*2 by omega,pow_mul]
  exact sq_nonneg _

/-- Exact scalar accounting with every true excess power retained.
The only source allowance is the actual3S+2q vertex budget. -/
theorem rawTerminalScalarProduct_pointwise_le (S q Dv e : ℕ) (Bgeo : ℝ)
    {d : ℝ} (hd : 0 < d) (hbudget : 3*S+2*q ≤ 2*q*Dv) :
    rawTerminalScalarProduct S q e Bgeo d ≤
      Bgeo^(2*q)*3^(6*q*Dv)*2^(215*q+96)*d^((1 : ℤ)-(q : ℤ)) *
        ((2 : ℝ)^(2107*e)*(terminalExcessPool S q e)^(3*q+292*e)/d^e) := by
  have hB := even_radius_nonneg Bgeo q
  have hz : d^((1 : ℤ)-(q : ℤ)-(e : ℤ)) = d^((1 : ℤ)-(q : ℤ))/d^e := by
    rw [zpow_sub₀ hd.ne',zpow_natCast]
  have hp : 0 ≤ terminalExcessPool S q e := by unfold terminalExcessPool;positivity
  calc
    _ = Bgeo^(2*q)*((2 : ℝ)^(5*S)*(7/2 : ℝ)^(4*S))*
        ((8 : ℝ)*(7/2 : ℝ)^(32*q+86*e)*8^(11*e+q)*2^(148*q+1902*e+93))*
        (terminalExcessPool S q e)^(3*q+292*e)*d^((1 : ℤ)-(q : ℤ))/d^e := by
      unfold rawTerminalScalarProduct
      rw [show 4*S+32*q+86*e=4*S+(32*q+86*e) by omega,
        show 5*S+148*q+1902*e+93=5*S+(148*q+1902*e+93) by omega,
        pow_add,pow_add,hz]
      ring
    _ ≤ Bgeo^(2*q)*(3 : ℝ)^(6*q*Dv)*2^(215*q+2107*e+96)*
        (terminalExcessPool S q e)^(3*q+292*e)*d^((1 : ℤ)-(q : ℤ))/d^e := by
      gcongr
      · exact rawTerminal_source_factor_le S q Dv hbudget
      · exact rawTerminal_remaining_scalar_le q e
    _ = _ := by
      rw [show 215*q+2107*e+96=(215*q+96)+2107*e by omega,pow_add]
      ring

/-- Sum the genuine finite excess domain using its proved changing-pool
majorant. The zero-excess polynomial pool stays explicit. -/
theorem rawTerminalScalarProduct_finite_mass_le_baseline (S q Dv E : ℕ)
    (Bgeo : ℝ) {d : ℝ} (hd : 0 < d)
    (hbudget : 3*S+2*q ≤ 2*q*Dv)
    (hsmall : (2 : ℝ)^2119*(terminalExcessPool S q E)^292/d ≤ 1/2) :
    (∑e : Fin (E+1),rawTerminalScalarProduct S q e.val Bgeo d) ≤
      Bgeo^(2*q)*3^(6*q*Dv)*2^(215*q+97)*
        (terminalExcessPool S q 0)^(3*q)*d^((1 : ℤ)-(q : ℤ)) := by
  have hB := even_radius_nonneg Bgeo q
  have hC : 0 ≤ Bgeo^(2*q)*(3 : ℝ)^(6*q*Dv)*2^(215*q+96)*d^((1 : ℤ)-(q : ℤ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hB (by positivity)) (by positivity))
      (zpow_nonneg hd.le _)
  calc
    _ ≤ ∑e : Fin (E+1),
        Bgeo^(2*q)*(3 : ℝ)^(6*q*Dv)*2^(215*q+96)*d^((1 : ℤ)-(q : ℤ)) *
          ((2 : ℝ)^(2107*e.val)*(terminalExcessPool S q e.val)^(3*q+292*e.val)/d^e.val) :=
      Finset.sum_le_sum (fun e _ => rawTerminalScalarProduct_pointwise_le S q Dv e.val Bgeo hd hbudget)
    _ = Bgeo^(2*q)*(3 : ℝ)^(6*q*Dv)*2^(215*q+96)*d^((1 : ℤ)-(q : ℤ)) *
        (∑e : Fin (E+1),(2 : ℝ)^(2107*e.val)*
          (terminalExcessPool S q e.val)^(3*q+292*e.val)/d^e.val) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ Bgeo^(2*q)*(3 : ℝ)^(6*q*Dv)*2^(215*q+96)*d^((1 : ℤ)-(q : ℤ)) *
        (2*(terminalExcessPool S q 0)^(3*q)) :=
      mul_le_mul_of_nonneg_left (terminalExcessPool_finite_mass_le_two S q E hd hsmall) hC
    _ = _ := by
      have ht : (2 : ℝ)^(215*q+97) = (2 : ℝ)^(215*q+96)*2 := by
        rw [show 215*q+97=(215*q+96)+1 by omega]
        exact pow_succ _ _
      rw [ht]
      ring

/-- The remaining baseline is polynomial in the ORIGINAL vertex budget,
with no auxiliary stem length and no cutoff to a source-square power. -/
theorem rawTerminalScalarProduct_finite_mass_le_original_budget (S q Dv E : ℕ)
    (hq : 0 < q) (Bgeo : ℝ) {d : ℝ} (hd : 0 < d)
    (hbudget : 3*S+2*q ≤ 2*q*Dv)
    (hsmall : (2 : ℝ)^2119*(terminalExcessPool S q E)^292/d ≤ 1/2) :
    (∑e : Fin (E+1),rawTerminalScalarProduct S q e.val Bgeo d) ≤
      Bgeo^(2*q)*3^(6*q*Dv)*2^(215*q+97)*
        ((512 : ℝ)*(q : ℝ)*(Dv : ℝ))^(3*q)*d^((1 : ℤ)-(q : ℤ)) := by
  apply (rawTerminalScalarProduct_finite_mass_le_baseline S q Dv E Bgeo hd hbudget hsmall).trans
  have hB := even_radius_nonneg Bgeo q
  clear hsmall
  gcongr
  · unfold terminalExcessPool
    positivity
  · exact terminalExcessPool_zero_le_original_budget S q Dv hq hbudget


/-- The full finite scalar mass fits the original per-copy radius. The
remaining degree-four budget is (q*Dv)^4q, not an auxiliary-cutoff power. -/
theorem rawTerminalScalarProduct_finite_mass_le_original_scale (S q Dv E : ℕ)
    (hq : 0 < q) (Bgeo : ℝ) {d : ℝ} (hd : 0 < d)
    (hbudget : 3*S+2*q ≤ 2*q*Dv)
    (hsmall : (2 : ℝ)^2119*(terminalExcessPool S q E)^292/d ≤ 1/2) :
    (∑e : Fin (E+1),rawTerminalScalarProduct S q e.val Bgeo d) ≤
      d^((1 : ℤ)-(q : ℤ)) *
        (Bgeo*(2 : ℝ)^174*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2)^(2*q) := by
  apply (rawTerminalScalarProduct_finite_mass_le_original_budget S q Dv E
    hq Bgeo hd hbudget hsmall).trans
  let x : ℝ := (q : ℝ)*(Dv : ℝ)
  have hb : 3*S+2*q ≤ 2*(q*Dv) := by simpa only [Nat.mul_assoc] using hbudget
  have hnat : 1 ≤ q*Dv := by omega
  have hx : 1 ≤ x := by dsimp only [x];exact_mod_cast hnat
  have hB := even_radius_nonneg Bgeo q
  have hD : 0 ≤ d^((1 : ℤ)-(q : ℤ)) := zpow_nonneg hd.le _
  have hA : 0 ≤ Bgeo^(2*q)*(3 : ℝ)^(6*q*Dv)*d^((1 : ℤ)-(q : ℤ)) :=
    mul_nonneg (mul_nonneg hB (by positivity)) hD
  have htwo : (2 : ℝ)^(242*q+97) ≤ (2 : ℝ)^(348*q) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hxp : x^(3*q) ≤ x^(4*q) := pow_le_pow_right₀ hx (by omega)
  have hprod : (2 : ℝ)^(242*q+97)*x^(3*q) ≤ (2 : ℝ)^(348*q)*x^(4*q) :=
    mul_le_mul htwo hxp (pow_nonneg (by linarith) _) (by positivity)
  have hbase : ((512 : ℝ)*(q : ℝ)*(Dv : ℝ))^(3*q) =
      (2 : ℝ)^(27*q)*x^(3*q) := by
    rw [show (512 : ℝ)*(q : ℝ)*(Dv : ℝ)=(512 : ℝ)*x by dsimp only [x];ring,
      mul_pow,show (512 : ℝ)=2^9 by norm_num,←pow_mul,
      show 9*(3*q)=27*q by omega]
  have hpowers : (2 : ℝ)^(215*q+97)*2^(27*q) = (2 : ℝ)^(242*q+97) := by
    rw [←pow_add]
    congr 1
    omega
  have hscale : (Bgeo*(2 : ℝ)^174*3^(3*Dv)*x^2)^(2*q) =
      Bgeo^(2*q)*(2 : ℝ)^(348*q)*3^(6*q*Dv)*x^(4*q) := by
    simp only [mul_pow,←pow_mul]
    rw [show 174*(2*q)=348*q by omega,show 3*Dv*(2*q)=6*q*Dv by ring,
      show 2*(2*q)=4*q by omega]
  calc
    _ = (Bgeo^(2*q)*(3 : ℝ)^(6*q*Dv)*d^((1 : ℤ)-(q : ℤ))) *
        ((2 : ℝ)^(242*q+97)*x^(3*q)) := by
      rw [hbase]
      calc
        _ = (Bgeo^(2*q)*(3 : ℝ)^(6*q*Dv)*d^((1 : ℤ)-(q : ℤ))) *
            (((2 : ℝ)^(215*q+97)*2^(27*q))*x^(3*q)) := by ring
        _ = _ := by rw [hpowers]
    _ ≤ (Bgeo^(2*q)*(3 : ℝ)^(6*q*Dv)*d^((1 : ℤ)-(q : ℤ))) *
        ((2 : ℝ)^(348*q)*x^(4*q)) := mul_le_mul_of_nonneg_left hprod hA
    _ = _ := by
      change _ = d^((1 : ℤ)-(q : ℤ))*(Bgeo*(2 : ℝ)^174*3^(3*Dv)*x^2)^(2*q)
      rw [hscale]
      ring

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end
