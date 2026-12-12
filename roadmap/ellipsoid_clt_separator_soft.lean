import roadmap.ellipsoid_clt_offset_gibbs_bounds

/-!
# Smooth min-max of a single row of affine measurements

Each outer direction has its own scalar coefficient in the row being
varied. The third derivative mass is controlled by the Gibbs average of
the cubes of these coefficients. The outer probabilities are common to
all rows when the offsets are the scores from the other rows.
-/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT
open Offset
variable {J I : Type*} [Fintype J] [Fintype I]

namespace Offset.Gibbs

variable (S : I → SoftTest J) (β : ℝ) (x : J → ℝ)

theorem avg_mul (r : ℝ) (f : I → ℝ) :
    avg S β x (fun a => r * f a) = r * avg S β x f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_add (f g : I → ℝ) :
    avg S β x (fun a => f a + g a) = avg S β x f + avg S β x g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

theorem avg_sub (f g : I → ℝ) :
    avg S β x (fun a => f a - g a) = avg S β x f - avg S β x g := by
  simp [avg,mul_sub,Finset.sum_sub_distrib]

variable [Nonempty I]

theorem avg_nonneg {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg S β x f :=
  (avg_const S β x 0).symm.le.trans (avg_mono _ _ _ hf)

theorem avg_sq (f : I → ℝ) :
    avg S β x f ^ 2 ≤ avg S β x (fun i => f i ^ 2) := by
  let A := avg S β x f
  have h : 0 ≤ avg S β x (fun i => f i^2 - (2*A)*f i + A^2) :=
    avg_nonneg _ _ _ (fun i => by linarith only [sq_nonneg (f i-A)])
  rw [avg_add,avg_sub,avg_mul,avg_const] at h
  unfold A at h
  linarith only [h]

theorem avg_cube {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) :
    avg S β x f * avg S β x (fun i => f i ^ 2) ≤ avg S β x (fun i => f i ^ 3) := by
  let A := avg S β x f
  have hA : 0 ≤ A := avg_nonneg _ _ _ hf
  have h : 0 ≤ avg S β x (fun i => f i^3 - A * f i^2 - A^2 * f i + A^3) :=
    avg_nonneg _ _ _ (fun i => by
      linarith only [mul_nonneg (sq_nonneg (f i - A)) (add_nonneg (hf i) hA)])
  rw [avg_add,avg_sub,avg_sub,avg_mul,avg_mul,avg_const] at h
  unfold A at h
  linarith only [h]


end Offset.Gibbs

namespace Separator.Soft
open Offset.Gibbs

variable [DecidableEq J] [Nonempty J]

private def linear (c a : ℝ) (j : J) : SoftTest J where
  F u := c + a * u j
  d1 _ k := if k=j then a else 0
  d2 _ _ _ := 0
  d3 _ _ _ _ := 0
  cont := by fun_prop
  cont1 _ := continuous_const
  cont2 _ _ := continuous_const
  cont3 _ _ _ := continuous_const
  chain := by
    intro v w t h
    simpa [ite_mul] using ((h j).const_mul a).const_add c
  chain1 := by
    intro i v w t h
    simp
    exact hasDerivAt_const _ _
  chain2 := by
    intro i k v w t h
    simp
    exact hasDerivAt_const _ _

def innerTest (w : J → ℝ) (a : ℝ) {β : ℝ} (hβ : 0 < β) :=
  combine (fun j => linear (w j) a j) (-β) (neg_ne_zero.mpr hβ.ne')

private theorem linear_bounds (w : J → ℝ) (a : ℝ) {β : ℝ} (hβ : 0 < β) (x : J → ℝ) :
    let T := innerTest w a hβ
    T.m1 x ≤ |a| ∧ T.m2 x ≤ 2*β*|a|^2 ∧ T.m3 x ≤ 6*β^2*|a|^3 := by
  intro T
  let U j := linear (w j) a j
  have hβ' := neg_ne_zero.mpr hβ.ne'
  have hab : |-β| = β := by rw [abs_neg,abs_of_pos hβ]
  have hl (j : J) : (U j).m1 x = |a| ∧ (U j).m2 x = 0 ∧ (U j).m3 x = 0 := by
    simp [U,linear,SoftTest.m1,SoftTest.m2,SoftTest.m3,apply_ite abs]
  have h1 : T.m1 x ≤ |a| := (m1_le U _ x hβ').trans
    ((avg_mono _ _ _ (fun j => (hl j).1.le)).trans_eq (avg_const _ _ _ _))
  have hn (j : J) : n2 U (-β) x j ≤ β*|a|^2 := by
    have h := n2_le U (-β) x j
    rwa [(hl j).1,(hl j).2.1,hab,zero_add] at h
  have hv := (v2_le U (-β) x).trans ((avg_mono _ _ _ hn).trans_eq (avg_const _ _ _ _))
  have h2 : T.m2 x ≤ 2*β*|a|^2 := by
    refine (m2_le U _ x hβ').trans ?_
    rw [hab]
    exact (add_le_add hv (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (SoftTest.m1_nonneg _ _) h1 2) hβ.le)).trans_eq (by ring)
  have hn3 (j : J) : n3 U (-β) x j ≤ β^2*|a|^3 := by
    refine (n3_le U (-β) x j).trans ?_
    rw [(hl j).1,(hl j).2.1,(hl j).2.2,hab,zero_mul,mul_zero,zero_add,zero_add,mul_zero,zero_add]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hn j) hβ.le) (abs_nonneg a)).trans_eq (by ring)
  refine ⟨h1,h2,(m3_le U _ x hβ').trans ?_⟩
  rw [hab]
  have hv3 := (avg_mono U (-β) x hn3).trans_eq (avg_const _ _ _ _)
  have h21 := mul_le_mul h2 h1 (SoftTest.m1_nonneg _ _) (by positivity)
  have h12 := mul_le_mul h1 h2 (SoftTest.m2_nonneg _ _) (by positivity)
  exact (add_le_add (add_le_add hv3 (mul_le_mul
    (mul_le_mul_of_nonneg_left hv hβ.le) h1 (SoftTest.m1_nonneg _ _) (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add h21 h12) hβ.le)).trans_eq (by ring)

variable [Nonempty I]

def minmaxTest (w : I → J → ℝ) (a : I → ℝ) {β : ℝ} (hβ : 0 < β) :=
  combine (fun i => innerTest (w i) (a i) hβ) β hβ.ne'

def rowMass (w : I → J → ℝ) (a : I → ℝ) {β : ℝ} (hβ : 0 < β) (x : J → ℝ)
    (k : ℕ) := avg (fun i => innerTest (w i) (a i) hβ) β x (fun i => |a i|^k)

theorem minmax_bounds (w : I → J → ℝ) (a : I → ℝ) {β : ℝ} (hβ : 0 < β) (x : J → ℝ) :
    let F := minmaxTest w a hβ
    F.m1 x ≤ rowMass w a hβ x 1 ∧ F.m2 x ≤ 4*β*rowMass w a hβ x 2 ∧
    F.m3 x ≤ 24*β^2*rowMass w a hβ x 3 := by
  intro F
  let U i := innerTest (w i) (a i) hβ
  let A := avg U β x (fun i => |a i|)
  let B := avg U β x (fun i => |a i|^2)
  let C := avg U β x (fun i => |a i|^3)
  have hA : 0 ≤ A := avg_nonneg _ _ _ fun _ => abs_nonneg _
  have hB : 0 ≤ B := avg_nonneg _ _ _ fun _ => sq_nonneg _
  have hsq : A^2 ≤ B := avg_sq _ _ _ _
  have hcu : A*B ≤ C := avg_cube _ _ _ (fun _ => abs_nonneg _)
  have h (i : I) := linear_bounds (w i) (a i) hβ x
  have h1 : F.m1 x ≤ A :=
    (m1_le U β x hβ.ne').trans (avg_mono _ _ _ (fun i => (h i).1))
  have hn (i : I) : n2 U β x i ≤ 3*β*|a i|^2 := by
    refine (n2_le U β x i).trans ?_
    rw [abs_of_pos hβ]
    exact (add_le_add (h i).2.1 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (SoftTest.m1_nonneg _ _) (h i).1 2) hβ.le)).trans_eq (by ring)
  have hv : v2 U β x ≤ 3*β*B :=
    (v2_le U β x).trans ((avg_mono _ _ _ hn).trans_eq (avg_mul _ _ _ _ _))
  have h2 : F.m2 x ≤ 4*β*B := by
    refine (m2_le U β x hβ.ne').trans ?_
    rw [abs_of_pos hβ]
    exact (add_le_add hv (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (SoftTest.m1_nonneg _ _) h1 2).trans hsq) hβ.le)).trans_eq (by ring)
  have hn3 (i : I) : n3 U β x i ≤ 13*β^2*|a i|^3 := by
    refine (n3_le U β x i).trans ?_
    rw [abs_of_pos hβ]
    have h21 := mul_le_mul (h i).2.1 (h i).1 (SoftTest.m1_nonneg _ _) (by positivity)
    have h12 := mul_le_mul (h i).1 (h i).2.1 (SoftTest.m2_nonneg _ _) (by positivity)
    exact (add_le_add (add_le_add (h i).2.2 (mul_le_mul_of_nonneg_left
      (add_le_add h21 h12) hβ.le)) (mul_le_mul (mul_le_mul_of_nonneg_left (hn i) hβ.le)
        (h i).1 (SoftTest.m1_nonneg _ _) (by positivity))).trans_eq (by ring)
  refine ⟨by simpa only [rowMass,pow_one] using h1,h2,(m3_le U β x hβ.ne').trans ?_⟩
  rw [abs_of_pos hβ]
  have hv3 : avg U β x (n3 U β x) ≤ 13*β^2*C :=
    (avg_mono U β x hn3).trans_eq (avg_mul _ _ _ _ _)
  have h21 := mul_le_mul h2 h1 (SoftTest.m1_nonneg _ _) (by positivity)
  have h12 := mul_le_mul h1 h2 (SoftTest.m2_nonneg _ _) (by positivity)
  refine (add_le_add (add_le_add hv3 (mul_le_mul
    (mul_le_mul_of_nonneg_left hv hβ.le) h1 (SoftTest.m1_nonneg _ _) (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add h21 h12) hβ.le)).trans ?_
  change _ ≤ 24*β^2*C
  linarith only [mul_le_mul_of_nonneg_left hcu (sq_nonneg β)]

end Separator.Soft
end EllipsoidFitting.CriticalCLT
