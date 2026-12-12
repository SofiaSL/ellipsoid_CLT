import graph.h2.row
import graph.overlap.rough_count

/-! # Actual coordinate moments and a simultaneous coordinate tail -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.H2RowNorm
open InitialWrapHermite
variable {d m : ℕ}

 theorem integral_coordinate_even_le (q : ℕ) (a : Fin m) (c : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, v a c^(2*q) ∂gaussianSample d m) ≤
      ((2*q : ℕ) : ℝ)^(2*q)*(d : ℝ)⁻¹^q := by
  have h := integral_numeric_hermite_product_global (fun _ : Fin (2*q) => 1)
    (fun _ => (a,c))
  have he : (∑ _b : Fin (2*q), (1 : ℕ))/2=q := by simp
  simp only [sampleHermite_one,Polynomial.eval_X,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,he] at h
  rw [h]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) q)
  have hc : Nat.card (GlobalNumericPairing (fun _ : Fin (2*q) => 1) (fun _ => (a,c))) ≤
      (2*q)^(2*q) := by
    have hi := Nat.card_le_card_of_injective
      (f := fun P : GlobalNumericPairing (fun _ : Fin (2*q) => 1) (fun _ => (a,c)) => P.val)
      Subtype.val_injective
    apply hi.trans
    simpa only [GlobalSlots,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_id] using
      Wick.pairing_card_le_pow (fun z : GlobalSlots (fun _ : Fin (2*q) => 1) => z.1)
  exact_mod_cast hc

 theorem coordinate_tail_le (q : ℕ) (a : Fin m) (c : Fin d)
    {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v | t < |v a c|} ≤
      ENNReal.ofReal ((((2*q : ℕ) : ℝ)^(2*q)*(d : ℝ)⁻¹^q)/t^(2*q)) := by
  have hT : 0 < t^(2*q) := pow_pos ht _
  have hi := ((IsPolyFn.coord a c).pow (2*q)).integrable.div_const (t^(2*q))
  have hp (x : ℝ) : |x|^(2*q)=x^(2*q) := by rw [pow_mul,pow_mul,sq_abs]
  have hn : 0 ≤ᵐ[gaussianSample d m] (fun v => v a c^(2*q)/t^(2*q)) :=
    Filter.Eventually.of_forall (fun v => div_nonneg (by rw [←hp]; positivity) hT.le)
  calc
    _ ≤ ENNReal.ofReal (∫ v : Fin m → Fin d → ℝ, v a c^(2*q)/t^(2*q)
        ∂gaussianSample d m) :=
      hi.measure_le_integral (s := {v | t < |v a c|}) hn (fun v (hv : t < |v a c|) => (le_div_iff₀ hT).mpr (by
        have h := pow_le_pow_left₀ ht.le hv.le (2*q)
        rw [hp] at h
        rwa [one_mul]))
    _ ≤ _ := by
      rw [integral_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (integral_coordinate_even_le q a c) hT.le)

 theorem coordinate_tail_square_order (q : ℕ) (hq : 0 < q) (hd : 0 < d)
    (a : Fin m) (c : Fin d) :
    gaussianSample d m {v | ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |v a c|} ≤
      ENNReal.ofReal (((2*q : ℕ) : ℝ)⁻¹^(2*q)) := by
  let b : ℝ := ((2*q : ℕ) : ℝ)
  have hb : 0 < b := by dsimp [b]; exact_mod_cast (by omega : 0 < 2*q)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
  have hsp : (Real.sqrt (d : ℝ))^(2*q)=(d : ℝ)^q := by
    rw [pow_mul,Real.sq_sqrt hdR.le]
  have hp : b^(2*q)*(d : ℝ)⁻¹^q/(b^2/Real.sqrt (d : ℝ))^(2*q)=b⁻¹^(2*q) := by
    rw [div_pow,←pow_mul,hsp,inv_pow]
    field_simp [hb.ne',hdR.ne']
    rw [show 2*(2*q)=(2*q)+(2*q) by omega,pow_add]
    rw [one_div,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hb.ne'),mul_one]
  exact (coordinate_tail_le q a c (by positivity : 0 < b^2/Real.sqrt (d : ℝ))).trans
    (ENNReal.ofReal_le_ofReal hp.le)

 theorem exists_coordinate_tail_square_order (q : ℕ) (hq : 0 < q) (hd : 0 < d) :
    gaussianSample d m {v | ∃ a : Fin m, ∃ c : Fin d,
      ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |v a c|} ≤
      ((m*d : ℕ) : ENNReal)*ENNReal.ofReal (((2*q : ℕ) : ℝ)⁻¹^(2*q)) := by
  have hset : {v : Fin m → Fin d → ℝ | ∃ a : Fin m, ∃ c : Fin d,
      ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |v a c|} =
      ⋃ ac : Fin m × Fin d, {v | ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |v ac.1 ac.2|} := by
    ext v
    simp
  rw [hset]
  calc
    _ ≤ ∑ ac : Fin m × Fin d, gaussianSample d m
        {v | ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |v ac.1 ac.2|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ac : Fin m × Fin d, ENNReal.ofReal (((2*q : ℕ) : ℝ)⁻¹^(2*q)) :=
      Finset.sum_le_sum (fun ac _ => coordinate_tail_square_order q hq hd ac.1 ac.2)
    _ = _ := by simp [nsmul_eq_mul]

end EllipsoidFitting.Graph.H2RowNorm
