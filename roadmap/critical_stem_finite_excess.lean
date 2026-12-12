import roadmap.critical_stem_trace_transfer
import roadmap.critical_stem_detection

/-! # Operator-norm excess at finite sample count

At fixed dimension the first two moments of the normalized trace
give a positive probability of an excess for one finite Gaussian
sample count. Both the covariance normalization and the matrix
in this event are those of the original retained family.
-/

open MeasureTheory Filter Topology Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.Backtrack
open Quantitative EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof

private theorem bareWordSign_sq {J k : ℕ} (w : Fin J → Fin (k+1)) : (bareWordSign w)^2 = 1 := by
  unfold bareWordSign
  rw [←Finset.prod_pow]
  have h (l : ℕ) : ((-1:ℝ)^l)^2 = 1 := by
    rw [←pow_mul,Nat.mul_comm l 2,pow_mul]
    norm_num
  simp [h]

noncomputable def stemLoss (d j k : ℕ) : ℝ :=
  1 - Graph.finiteExtensionRatio d (2*((j+1)*(k+1))+1) (2*(k+1))

private theorem multiplier_scale_even (d j k n : ℕ) :
    ((limitMultiplier d j k)*(StemComb.TopMoment.wordScale j k d))^(2*n) =
    (stemLoss d j k)^(2*n)*(StemComb.TopMoment.normalizedScale j k d)^(2*n) := by
  let s := bareWordSign (fun _ : Fin (j+1) => Fin.last k)
  have hs : (-s)^2=1 := (neg_sq s).trans (bareWordSign_sq _)
  convert StemComb.TopMoment.signed_scale_even (-s) (stemLoss d j k) (StemComb.TopMoment.normalizedScale j k d) hs n using 2
  unfold limitMultiplier stemLoss StemComb.TopMoment.normalizedScale
  rw [Nat.mul_comm (k+1) (j+1)]
  dsimp only [s]
  ring

/-- At every dimension with sufficiently many distinct column labels, a
finite sample count already witnesses the limiting lower and upper trace
bounds. -/
theorem exists_sample_of_stem_bounds (d D j k : ℕ) (hd : 0 < d)
    (hℓ : 0 < stemLoss d j k)
    (hlabel : (3/4 : ℝ) ≤ Graph.finiteLabelRatio d (2*((j+1)*(k+1))+1))
    (hJ : (j+1)^2 ≤ (j+1)*(k+1))
    (hsize : 2*((49*StemComb.stepCount^6)*((j+1)*(k+1))^3) ≤ d) {r : ℝ}
    (hr : r < stemLoss d j k/2) (M : ℕ) :
    ∃ m : ℕ, max d M ≤ m ∧ ENNReal.ofReal (1/(48*(StemComb.baseCount : ℝ))) ≤
      gaussianSample d m {x | r < ‖HorizontalJoin.backtrackNormCorrection (bareSampleFamily d k D m) (j+2) x‖} := by
  let ℓ := stemLoss d j k
  let b := limitMultiplier d j k
  let W := StemComb.TopMoment.wordScale j k d
  let Z := correctionTrace d k D j
  let A : ℝ := StemComb.baseCount
  have hA : 0 < A := by norm_num [A,StemComb.baseCount]
  obtain ⟨L,hL,h₂⟩ := StemComb.TopMoment.second_limit j k d hd
  obtain ⟨L',hL',h₄⟩ := StemComb.TopMoment.fourth_limit j k d hd hJ hsize
  have lim₂ := (correctionTrace_moment_difference hd D j k 1).add (h₂.const_mul (b^2/(d : ℝ)))
  have lim₄ := (correctionTrace_moment_difference hd D j k 2).add (h₄.const_mul (b^4/(d : ℝ)^2))
  change Tendsto (fun m => _) atTop _ at lim₂ lim₄
  simp only [Nat.mul_one,pow_one,zero_add,b,sub_add_cancel] at lim₂
  simp only [show 2*2=4 by decide,Nat.mul_comm ((j+1)*(k+1)) 2,zero_add,b,sub_add_cancel] at lim₄
  have he₂ : (b^2/(d : ℝ))*(W^2*(L : ℝ)) =
      ℓ^2*((StemComb.TopMoment.normalizedScale j k d)^2*(L : ℝ)/d) := by
    have h := multiplier_scale_even d j k 1
    change (b*W)^(2*1) = ℓ^(2*1)*_ at h
    norm_num only [Nat.mul_one] at h
    rw [show (b^2/(d : ℝ))*(W^2*(L : ℝ)) = (b*W)^2*(L : ℝ)/d by ring,h]
    ring
  have he₄ : (b^4/(d : ℝ)^2)*(W^4*(L' : ℝ)) =
      ℓ^4*((StemComb.TopMoment.normalizedScale j k d)^4*(L' : ℝ)/(d : ℝ)^2) := by
    have h := multiplier_scale_even d j k 2
    change (b*W)^(2*2) = ℓ^(2*2)*_ at h
    norm_num only at h
    rw [show (b^4/(d : ℝ)^2)*(W^4*(L' : ℝ)) = (b*W)^4*(L' : ℝ)/(d : ℝ)^2 by ring,h]
    ring
  have lower : ℓ^2/2 < (b^2/(d : ℝ))*(W^2*(L : ℝ)) := by
    rw [he₂]
    have hl := hlabel.trans (StemComb.TopMoment.normalized_second_lower j k d L hd hL)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hl (sq_nonneg ℓ))
    nlinarith only [sq_pos_of_pos hℓ]
  have upper : (b^4/(d : ℝ)^2)*(W^4*(L' : ℝ)) < 3*A*(ℓ^2)^2 := by
    rw [he₄]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (StemComb.TopMoment.normalized_fourth_upper j k d L' hd hL') (pow_nonneg hℓ.le 4)) _
    nlinarith only [mul_pos hA (pow_pos hℓ 4)]
  obtain ⟨m,hm,hl,hu⟩ := ((eventually_ge_atTop (max d M)).and
    ((lim₂.eventually_const_lt lower).and (lim₄.eventually_lt_const upper))).exists
  refine ⟨m,hm,?_⟩
  have pol := correctionTrace_poly (d:=d) (m:=m) hd (hd.trans_le ((le_max_left d M).trans hm)) D j k
  exact norm_probability_of_trace_moments (gaussianSample d m) hd _ hℓ hA hr
    pol.integrable (pol.pow 2).integrable pol.continuous.measurable hl.le hu.le

end EllipsoidFitting.Roadmap.Backtrack
