import model.invariance
import proof.ridge.gaussian
import graph.gaussian.chaos_fourth_moment

open Matrix MeasureTheory
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph RemainingScaffold.GaussianRidgeMoments

/-- At both critical densities, a scalar raw quadratic measurement with the
extra one-power gain in the receiver's second moment contributes only O(1)
to the sum of absolute row pairings. Both functions live on the same joint law. -/
theorem summed_joint_quadratic_l1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d n : ℕ} (hd : 0< d) (hm : n+1≤ d^2) (q F : Fin (n+1) → Ω → ℝ)
    (hq : ∀i, MemLp (q i) 2 μ) (hF : ∀i, MemLp (F i) 2 μ)
    (hmq : ∀i, (∫x,(q i x)^2 ∂μ) ≤ 1396/(d:ℝ)^2)
    (hmF : ∀i, (∫x,(F i x)^2 ∂μ) ≤ 252*4800000000/((n+1:ℕ):ℝ)) :
    (∫x,∑i,|q i x*F i x| ∂μ) ≤ 50000000 := by
  let a (i : Fin (n+1)) := ∫x, |q i x * F i x| ∂μ
  have hp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hn : 0<((n+1:ℕ):ℝ) := by positivity
  have hN : ((n+1:ℕ):ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hm
  have hi (i : Fin (n+1)) : Integrable (fun x => |q i x*F i x|) μ :=
    ((hq i).integrable_mul (hF i)).abs
  rw [integral_finsetSum _ (fun i _ => hi i)]
  change (∑i,a i) ≤ 50000000
  let B := (1396/(d:ℝ)^2)*(252*4800000000/((n+1:ℕ):ℝ))
  have ha (i : Fin (n+1)) : (a i)^2 ≤ B := by
    have h := integral_mul_sq_le (fun x => |q i x|) (fun x => |F i x|)
      (by simpa only [sq_abs] using (hq i).integrable_sq)
      (by simpa only [sq_abs] using (hF i).integrable_sq)
      (by simpa only [←abs_mul] using hi i)
    simp only [←abs_mul,sq_abs] at h
    apply h.trans
    exact mul_le_mul (hmq i) (hmF i) (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (n+1) => (1:ℝ)) a
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  have hs' := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ha i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs'
  apply le_of_sq_le_sq _ (by norm_num)
  apply (hs.trans (mul_le_mul_of_nonneg_left hs' hn.le)).trans
  calc ((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)*B) = 1688601600000000*((n+1:ℕ):ℝ)/(d:ℝ)^2 := by
          dsimp only [B]; field_simp [hn.ne',hp.ne'];ring
       _ ≤ 50000000^2 := (div_le_iff₀ (sq_pos_of_pos hp)).mpr
           (by nlinarith only [hN,sq_nonneg (d:ℝ)])

end EllipsoidFitting.Roadmap.VerticalPolynomial
