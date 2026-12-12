import roadmap.critical_schur_prefix_uniform

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph

/-- Weighted Cauchy–Schwarz on the consecutive raw prefix levels. The price 16
is uniform in the number of vertical levels. -/
theorem frob_geometric_sum {d : ℕ} (L : ℕ) (X : ℕ→ Mat d) :
    frobInner (∑s∈Finset.range L,X s) (∑s∈Finset.range L,X s) ≤
      16*∑s∈Finset.range L,((16/15:ℝ)^2)^s*frobInner (X s) (X s) := by
  let S := Finset.range L
  let a (s : ℕ) := (15/16:ℝ)^s
  let b (s : ℕ) := (16/15:ℝ)^s
  have ha (s : ℕ) : a s*b s=1 := by dsimp only [a,b];rw [←mul_pow];norm_num
  have hsum : (∑s∈S,(a s)^2)≤16 := by
    have h (s : ℕ) : (a s)^2≤(15/16:ℝ)^s := by
      dsimp only [a]
      rw [sq]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    apply (Finset.sum_le_sum (s:=S) fun s _=>h s).trans
    have H := geom_sum_Ico_le_of_lt_one (m:=0) (n:=L) (by norm_num : (0:ℝ)≤15/16) (by norm_num : (15/16:ℝ)<1)
    norm_num only [Nat.Ico_zero_eq_range,pow_zero] at H
    exact H.trans (by norm_num)
  have hpoint (i j : Fin d): (∑s∈S,X s i j)^2≤16*∑s∈S,((16/15:ℝ)^2)^s*(X s i j)^2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq S a (fun s=>b s*X s i j)
    simp only [←mul_assoc,ha,one_mul] at hh
    apply hh.trans
    apply (mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg fun s _=>sq_nonneg _)).trans_eq
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_pow,show (b s)^2=((16/15:ℝ)^2)^s by dsimp only [b];rw [←pow_mul,Nat.mul_comm,pow_mul]]
  simp only [frobInner_eq_sum,Matrix.sum_apply,←sq]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hpoint i j))).trans_eq
  simp only [←Finset.mul_sum]
  congr 1
  calc
    _ = ∑i : Fin d,∑s∈S,∑j : Fin d,((16/15:ℝ)^2)^s*(X s i j)^2 := Finset.sum_congr rfl fun i _=>Finset.sum_comm
    _ = ∑s∈S,∑i : Fin d,∑j : Fin d,((16/15:ℝ)^2)^s*(X s i j)^2 := Finset.sum_comm
    _ = _ := by simp only [S,Finset.mul_sum]

end EllipsoidFitting.Roadmap.VerticalPolynomial
