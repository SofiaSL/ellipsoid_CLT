import graph.offdiag.schur.whole.inverse_strip_bound
import graph.finite.paired

/-!
# Cross clean inverse

This module collects the following parts, each in its own section:

- `cross_clean_inverse_response`
- `cross_clean_inverse_box`
-/

/-! ## `cross_clean_inverse_response` -/

section

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

noncomputable def gramPhysicalInverseStripResponse
    (d m : ℕ) (γ : ℝ) (N c b s t : ℕ) : ℝ :=
  (Real.sqrt (gramFiniteFeatureScale d*γ))^(c+b)*
    mpSeriesRootFunctional (mpInversePolynomial γ N)
      (gramActualLocalStripWeightSeries d m γ c b s t)

/-- A complete finite shared clean stream costs seventeen independently
of either polynomial cutoff. The reciprocal-count parameter remains in
the original signed finite sum, and its bound is uniform on [0,1]. -/
theorem gramPhysicalInverseStripResponse_cross_clean_sum_abs_le
    {d m : ℕ} (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 c0 c1 b0 b1 s0 s1 t0 t1 : ℕ)
    (hell0 : 1  ≤  c0+b0) (hell1 : 1  ≤  c1+b1)
    {u : ℝ} (hu0 : 0  ≤  u) (hu1 : u  ≤  1) (S : Finset ℕ) :
    |∑n∈S, u^(4*n)*
      gramPhysicalInverseStripResponse d m γ N0 (c0+n) b0 s0 t0*
      gramPhysicalInverseStripResponse d m γ N1 (c1+n) b1 s1 t1|  ≤ 
      17*((4*(31 : ℝ)^4)*(31/32 : ℝ)^(c0+b0)*8^b0*17^s0*2^t0)*
        ((4*(31 : ℝ)^4)*(31/32 : ℝ)^(c1+b1)*8^b1*17^s1*2^t1) := by
  let τ : ℝ := 31/32
  let A0 := (4*(31 : ℝ)^4)*τ^(c0+b0)*8^b0*17^s0*2^t0
  let A1 := (4*(31 : ℝ)^4)*τ^(c1+b1)*8^b1*17^s1*2^t1
  have hA0 : 0  ≤  A0 := by dsimp only [A0,τ]; positivity
  have hA1 : 0  ≤  A1 := by dsimp only [A1,τ]; positivity
  have hτ : 0  ≤  τ := by norm_num [τ]
  have hresp (N c b s t n : ℕ) (hell : 1  ≤  c+b) :
      |gramPhysicalInverseStripResponse d m γ N (c+n) b s t|  ≤ 
        ((4*(31 : ℝ)^4)*τ^(c+b)*8^b*17^s*2^t)*τ^n := by
    have hh := gramActualLocalStrip_inverse_geometric_abs_le
      hd hm hcal hγ hγ1 N (c+n) b s t (by omega)
    change |gramPhysicalInverseStripResponse d m γ N (c+n) b s t|  ≤  _ at hh
    apply hh.trans_eq
    rw [show c+n+b=(c+b)+n by omega,pow_add (31/32 : ℝ) (c+b) n]
    dsimp only [τ]
    ring
  have hterm (n : ℕ) :
      |u^(4*n)*gramPhysicalInverseStripResponse d m γ N0 (c0+n) b0 s0 t0*
        gramPhysicalInverseStripResponse d m γ N1 (c1+n) b1 s1 t1|  ≤ 
      (A0*A1)*(τ^2)^n := by
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hu0 _)]
    have h0 := hresp N0 c0 b0 s0 t0 n hell0
    have h1 := hresp N1 c1 b1 s1 t1 n hell1
    have hp : u^(4*n)  ≤  1 := pow_le_one₀ hu0 hu1
    calc
      _  ≤  (1*(A0*τ^n))*(A1*τ^n) := by
        exact mul_le_mul
          (mul_le_mul hp h0 (abs_nonneg _) (by norm_num)) h1
          (abs_nonneg _) (by positivity)
      _ = (A0*A1)*(τ^n*τ^n) := by ring
      _ = _ := by rw [←mul_pow,←pow_two]
  have hg : ∑n∈S,(τ^2)^n  ≤  17 := by
    apply (MPForcedRecurrence.finite_geometric_mass_le
      (sq_nonneg τ) (by norm_num [τ] : τ^2 < 1) S).trans
    norm_num [τ]
  calc
    _  ≤  ∑n∈S,|u^(4*n)*
        gramPhysicalInverseStripResponse d m γ N0 (c0+n) b0 s0 t0*
        gramPhysicalInverseStripResponse d m γ N1 (c1+n) b1 s1 t1| :=
      Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑n∈S,(A0*A1)*(τ^2)^n := Finset.sum_le_sum (fun n _ => hterm n)
    _ = (A0*A1)*(∑n∈S,(τ^2)^n) := (Finset.mul_sum _ _ _).symm
    _  ≤  (A0*A1)*17 := mul_le_mul_of_nonneg_left hg (mul_nonneg hA0 hA1)
    _ = _ := by dsimp only [A0,A1,τ];ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cross_clean_inverse_box` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

private theorem inversePhysical_shift_bound
    {d m : ℕ} (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N c b s t n : ℕ) (hell : 1  ≤  c+b) :
    |gramPhysicalInverseStripResponse d m γ N (c+n) b s t|  ≤ 
      ((4*(31 : ℝ)^4)*(31/32 : ℝ)^(c+b)*8^b*17^s*2^t)*(31/32 : ℝ)^n := by
  have hh := gramActualLocalStrip_inverse_geometric_abs_le
    hd hm hcal hγ hγ1 N (c+n) b s t (by omega)
  change |gramPhysicalInverseStripResponse d m γ N (c+n) b s t|  ≤  _ at hh
  apply hh.trans_eq
  rw [show c+n+b=(c+b)+n by omega,pow_add (31/32 : ℝ) (c+b) n]
  ring

/-- Every shared stream is summed ONCE and costs seventeen, including
an empty stream carrier. Neither polynomial cutoff enters the bound. -/
theorem gramPhysicalInverseStripResponse_cross_clean_box_abs_le
    {E : Type*} [Fintype E] {d m : ℕ}
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 c0 c1 b0 b1 s0 s1 t0 t1 : ℕ)
    (hell0 : 1  ≤  c0+b0) (hell1 : 1  ≤  c1+b1)
    {u : ℝ} (hu0 : 0  ≤  u) (hu1 : u  ≤  1) (M : ℕ) :
    |∑f : E  →  Fin (M+1),u^(4*(∑i : E,(f i).val))*
      gramPhysicalInverseStripResponse d m γ N0 (c0+∑i : E,(f i).val) b0 s0 t0*
      gramPhysicalInverseStripResponse d m γ N1 (c1+∑i : E,(f i).val) b1 s1 t1|  ≤ 
      17^Fintype.card E*
        ((4*(31 : ℝ)^4)*(31/32 : ℝ)^(c0+b0)*8^b0*17^s0*2^t0)*
        ((4*(31 : ℝ)^4)*(31/32 : ℝ)^(c1+b1)*8^b1*17^s1*2^t1) := by
  let τ : ℝ := 31/32
  let A0 := (4*(31 : ℝ)^4)*τ^(c0+b0)*8^b0*17^s0*2^t0
  let A1 := (4*(31 : ℝ)^4)*τ^(c1+b1)*8^b1*17^s1*2^t1
  let total (f : E  →  Fin (M+1)) := ∑i : E,(f i).val
  have hA0 : 0  ≤  A0 := by dsimp only [A0,τ];positivity
  have hA1 : 0  ≤  A1 := by dsimp only [A1,τ];positivity
  have hτ : 0  ≤  τ := by norm_num [τ]
  have hterm (f : E  →  Fin (M+1)) :
      |u^(4*total f)*gramPhysicalInverseStripResponse d m γ N0 (c0+total f) b0 s0 t0*
        gramPhysicalInverseStripResponse d m γ N1 (c1+total f) b1 s1 t1|  ≤ 
      (A0*A1)*(τ^2)^(total f) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hu0 _)]
    have h0 := inversePhysical_shift_bound hd hm hcal hγ hγ1 N0 c0 b0 s0 t0 (total f) hell0
    have h1 := inversePhysical_shift_bound hd hm hcal hγ hγ1 N1 c1 b1 s1 t1 (total f) hell1
    have hp : u^(4*total f)  ≤  1 := pow_le_one₀ hu0 hu1
    calc
      _  ≤  (1*(A0*τ^(total f)))*(A1*τ^(total f)) := by
        exact mul_le_mul
          (mul_le_mul hp h0 (abs_nonneg _) (by norm_num)) h1
          (abs_nonneg _) (by positivity)
      _ = (A0*A1)*(τ^(total f)*τ^(total f)) := by ring
      _ = _ := by rw [←mul_pow,←pow_two]
  have hbox : (∑f : E  →  Fin (M+1),(τ^2)^(total f))  ≤  (17 : ℝ)^Fintype.card E := by
    apply (FiniteUniformAverage.independent_geometric_box_le (E:=E)
      τ (by norm_num [τ] : τ^2 < 1) M).trans
    apply pow_le_pow_left₀ (by norm_num [τ])
    norm_num [τ]
  calc
    _  ≤  ∑f : E  →  Fin (M+1),|u^(4*total f)*
        gramPhysicalInverseStripResponse d m γ N0 (c0+total f) b0 s0 t0*
        gramPhysicalInverseStripResponse d m γ N1 (c1+total f) b1 s1 t1| :=
      Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑f : E  →  Fin (M+1),(A0*A1)*(τ^2)^(total f) :=
      Finset.sum_le_sum (fun f _ => hterm f)
    _ = (A0*A1)*(∑f : E  →  Fin (M+1),(τ^2)^(total f)) := (Finset.mul_sum _ _ _).symm
    _  ≤  (A0*A1)*17^Fintype.card E :=
      mul_le_mul_of_nonneg_left hbox (mul_nonneg hA0 hA1)
    _ = _ := by dsimp only [A0,A1,τ];ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
