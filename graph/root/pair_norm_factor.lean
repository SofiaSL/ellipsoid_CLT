import graph.vertical.root.pair.reduced_continuation_charge
import graph.h2.row
import graph.sample_norm_coordinate_event
import graph.unrestricted_wick_pairing_count

/-!
# Pair norm factor

This module collects the following parts, each in its own section:

- `pair_norm_factor_bound`: The genuine common root factor is small on explicit norm/coordinate bounds
- `pair_norm_factor_event`: Explicit small common-root factor with inverse-square failure
- `pair_norm_factor_sharp_order`: The common root factor at the actual project trace order
-/

/-! ## `pair_norm_factor_bound` -/

section

/-! # The genuine common root factor is small on explicit norm/coordinate bounds -/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open H2RowNorm

 theorem abs_rootPairUnrestrictedFactor_le {d m : ℕ} (hd : 0 < d)
    (v : Fin m → Fin d → ℝ) (a : Fin m) {η ν : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hν : 0 ≤ ν)
    (ha : |fluctuation v a| ≤ η) (hc : ∀ c, |v a c| ≤ ν) :
    |rootPairUnrestrictedFactor (v a)| ≤ 3*η+2*ν^2+1/(d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : fluctuation v a=(∑ c, v a c^2)-1 := by
    simpa only [dotProduct,pow_two] using fluctuation_eq_norm_sub_one hd v a
  let M : ℝ := ∑ c, v a c^2
  let F : ℝ := fluctuation v a
  let Q : ℝ := ∑ c, v a c^4
  have hM : M=1+F := by dsimp only [M,F];linarith
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun c _ => sq_nonneg _)
  have hM2 : M ≤ 2 := by
    have hf := (le_abs_self F).trans ha
    linarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun c _ => by positivity)
  have hQ : Q ≤ 2*ν^2 := by
    calc
      _ ≤ ∑ c, ν^2*(v a c)^2 := by
        apply Finset.sum_le_sum
        intro c _
        have hs : (v a c)^2 ≤ ν^2 := by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hν).mpr (hc c)
        nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (v a c))]
      _ = ν^2*M := by rw [←Finset.mul_sum]
      _ ≤ 2*ν^2 := by nlinarith [mul_le_mul_of_nonneg_left hM2 (sq_nonneg ν)]
  have hFsq : F^2 ≤ η := by
    have hh : F^2 ≤ η^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hη).mpr ha
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have he : rootPairUnrestrictedFactor (v a)=2*F+F^2-Q+1/(d : ℝ) := by
    unfold rootPairUnrestrictedFactor
    change M^2-Q-(d : ℝ)*((d : ℝ)-1)/(d : ℝ)^2=_
    rw [hM]
    field_simp [hdR.ne']
    ring
  rw [he]
  calc
    _ ≤ |2*F|+|F^2|+|Q|+|1/(d : ℝ)| := by
      calc
        _ ≤ |2*F+F^2-Q|+|1/(d : ℝ)| := abs_add_le _ _
        _ ≤ |2*F+F^2|+|Q|+|1/(d : ℝ)| := by
          have h : |2*F+F^2-Q| ≤ |2*F+F^2|+|Q| := by
            simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (2*F+F^2) (-Q)
          linarith
        _ ≤ _ := by linarith [abs_add_le (2*F) (F^2)]
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg F),abs_of_nonneg hQ0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/(d : ℝ))]
      norm_num
      nlinarith

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `pair_norm_factor_event` -/

section

/-! # Explicit small common-root factor with inverse-square failure -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open H2RowNorm

 theorem rootPairUnrestrictedFactor_order_bound {d m q : ℕ} (hd : 1 ≤ d) (hq : 0 < q)
    (v : Fin m → Fin d → ℝ)
    (hsize : ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) ≤ 1)
    (hn : ∀ a, |fluctuation v a| ≤ ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ))
    (hc : ∀ a c, |v a c| ≤ ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ)) (a : Fin m) :
    |rootPairUnrestrictedFactor (v a)| ≤ 6*((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) := by
  let b : ℝ := ((4*q : ℕ) : ℝ)
  let c : ℝ := ((2*q : ℕ) : ℝ)
  let s : ℝ := Real.sqrt (d : ℝ)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < d := by omega
  have hs : 0 < s := by dsimp [s];positivity
  have hsD : s ≤ (d : ℝ) := by
    have hss := Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)
    have hsn := Real.sqrt_nonneg (d : ℝ)
    change Real.sqrt (d : ℝ) ≤ (d : ℝ)
    nlinarith
  have hs2 : s^2=(d : ℝ) := Real.sq_sqrt (by positivity)
  have hb : 1 ≤ b := by dsimp [b];exact_mod_cast (by omega : 1 ≤ 4*q)
  have hc0 : 0 ≤ c := by dsimp [c];positivity
  have hcb : c ≤ b := by dsimp [b,c];push_cast;linarith [Nat.cast_nonneg (α := ℝ) q]
  have hν0 : 0 ≤ c^2/s := by positivity
  have hν1 : c^2/s ≤ b^2/s :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hc0 hcb 2) hs.le
  have hν : (c^2/s)^2 ≤ b^2/s := by
    have hh : (c^2/s)^2 ≤ (b^2/s)^2 :=
      pow_le_pow_left₀ hν0 hν1 2
    have ht : 0 ≤ b^2/s := by positivity
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hsize)]
  have hsmall : 1/(d : ℝ) ≤ b^2/s := by
    calc
      _ ≤ 1/s := div_le_div_of_nonneg_left (by norm_num) hs hsD
      _ ≤ _ := div_le_div_of_nonneg_right (one_le_pow₀ hb) hs.le
  have ha := abs_rootPairUnrestrictedFactor_le hd0 v a
    (by positivity : 0 ≤ b^2/s) hsize (by positivity : 0 ≤ c^2/s) (hn a) (hc a)
  change |rootPairUnrestrictedFactor (v a)| ≤ 6*b^2/s
  have hh : |rootPairUnrestrictedFactor (v a)| ≤ 6*(b^2/s) := by linarith
  convert hh using 1
  ring

 theorem eventually_rootPairUnrestrictedFactor_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m q : ℕ), (m : ℝ) ≤ (d : ℝ)^2 →
      3*Real.log (d : ℝ) ≤ 2*(q : ℝ) →
      ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) ≤ 1 →
      gaussianSample d m {v | ∃ a : Fin m,
        6*((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |rootPairUnrestrictedFactor (v a)|} ≤
          ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_simultaneous_norm_coordinate_tail_le,
    eventually_ge_atTop (2 : ℕ)] with d htail hd m q hm hqlog hsize
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd : (1 : ℝ) < d)
  have hq : 0 < q := by
    have hqr : (0 : ℝ) < q := by linarith
    exact_mod_cast hqr
  have hsub : {v : Fin m → Fin d → ℝ | ∃ a : Fin m,
      6*((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |rootPairUnrestrictedFactor (v a)|} ⊆
      {v | (∃ a : Fin m, ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |fluctuation v a|) ∨
        (∃ a : Fin m, ∃ c : Fin d, ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |v a c|)} := by
    intro v hv
    by_contra hbad
    obtain ⟨a,ha⟩ := hv
    have hn : ∀ a, |fluctuation v a| ≤ ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) := by
      intro a
      by_contra h
      exact hbad (Or.inl ⟨a,lt_of_not_ge h⟩)
    have hc : ∀ a c, |v a c| ≤ ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) := by
      intro a c
      by_contra h
      exact hbad (Or.inr ⟨a,c,lt_of_not_ge h⟩)
    exact (not_lt_of_ge (rootPairUnrestrictedFactor_order_bound (by omega : 1 ≤ d) hq v hsize hn hc a)) ha
  exact (measure_mono hsub).trans (htail m q hm hqlog)

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `pair_norm_factor_sharp_order` -/

section

/-! # The common root factor at the actual project trace order

The arbitrary-order moment and its explicit Gaussian tail are specialized
to sharpenedTraceOrder. Both the lower logarithmic order and the small
quadratic-order radius are discharged by proved limits.
-/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open Quantitative

 theorem eventually_sharp_order_sample_norm_radius (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop,
      3*Real.log (d : ℝ) ≤ 2*(sharpenedTraceOrder ε d : ℝ) ∧
      ((4*sharpenedTraceOrder ε d : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) ≤ 1 := by
  have hlim : Tendsto (fun d : ℕ => 16*Real.log (d : ℝ)^6/Real.sqrt (d : ℝ))
      atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_rpow_atTop (6 : ℝ)
      (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (16 : ℝ)
    simpa only [Real.rpow_natCast,Real.rpow_ofNat,Real.sqrt_eq_rpow,mul_zero,
      mul_div_assoc,Function.comp_def] using h
  have hb := (sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one
  filter_upwards [eventually_sharpenedTraceOrder ε,hb,
    hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop (1 : ℕ)] with d horder hb hlim hd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdR
  have hq : 0 ≤ (sharpenedTraceOrder ε d : ℝ) := Nat.cast_nonneg _
  have hqb : (sharpenedTraceOrder ε d : ℝ) ≤ Real.log (d : ℝ)^3 := by
    simpa only [Real.norm_of_nonneg hq,Real.norm_of_nonneg (pow_nonneg hlog 3),one_mul] using hb
  constructor
  · have hmul := mul_le_mul_of_nonneg_left horder.2.2.2.1 hq
    have hl := horder.2.2.2.2
    nlinarith
  · have hsq := pow_le_pow_left₀ hq hqb 2
    have hden : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    calc
      _ ≤ 16*Real.log (d : ℝ)^6/Real.sqrt (d : ℝ) := by
        apply div_le_div_of_nonneg_right _ hden
        push_cast
        nlinarith [hsq]
      _ ≤ 1 := hlim.le

 theorem eventually_rootPairUnrestrictedFactor_sharp_failure_le (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (d : ℝ)^2 →
      gaussianSample d m {v | ∃ a : Fin m,
        96*(sharpenedTraceOrder ε d : ℝ)^2/Real.sqrt (d : ℝ) <
          |rootPairUnrestrictedFactor (v a)|} ≤ ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_rootPairUnrestrictedFactor_failure_le,
    eventually_sharp_order_sample_norm_radius ε] with d htail horder m hm
  have h := htail m (sharpenedTraceOrder ε d) hm horder.1 horder.2
  convert h using 1
  congr 1
  ext v
  push_cast
  ring_nf

end EllipsoidFitting.Graph.VerticalRootPairWick

end
