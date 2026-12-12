import Ellipsoid.CLT.offset_gibbs

/-! # Bounds for the total absolute derivatives of smooth extrema -/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.Offset

variable {J I : Type*} [Fintype J] [Fintype I]

namespace Gibbs
variable (S : I → SoftTest J) (β : ℝ) (x : J → ℝ)

def n2 (a : I) := ∑ i, ∑ j, |num2 S β x a i j|
def n3 (a : I) := ∑ i, ∑ j, ∑ k, |num3 S β x a i j k|
def v2 := ∑ i, ∑ j, |V2 S β x i j|

omit [Fintype I] in
theorem n2_le (a : I) : n2 S β x a ≤ (S a).m2 x + |β| * (S a).m1 x ^ 2 := by
  have h (i j : J) : |num2 S β x a i j| ≤ |(S a).d2 x i j| +
      |β| * |(S a).d1 x i| * |(S a).d1 x j| := by
    simpa only [abs_mul,num2] using abs_sub _ (β * (S a).d1 x i * (S a).d1 x j)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,SoftTest.m1,SoftTest.m2]
  ring

omit [Fintype I] in
theorem n3_le (a : I) : n3 S β x a ≤ (S a).m3 x +
    |β| * ((S a).m2 x * (S a).m1 x + (S a).m1 x * (S a).m2 x) +
    |β| * n2 S β x a * (S a).m1 x := by
  have h (i j k : J) : |num3 S β x a i j k| ≤ |(S a).d3 x i j k| +
      |β| * (|(S a).d2 x i k| * |(S a).d1 x j| +
        |(S a).d1 x i| * |(S a).d2 x j k|) +
      |β| * |num2 S β x a i j| * |(S a).d1 x k| := by
    unfold num3
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
    · rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by simpa only [abs_mul] using abs_add_le ((S a).d2 x i k * (S a).d1 x j) ((S a).d1 x i * (S a).d2 x j k)) (abs_nonneg _))
    · rw [abs_mul,abs_mul]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => h i j k).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    SoftTest.m1,SoftTest.m2,SoftTest.m3,n2]

variable [Nonempty I]

theorem abs_avg_le (f : I → ℝ) : |avg S β x f| ≤ avg S β x (fun a => |f a|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
  rw [abs_mul,abs_of_pos (prob_pos S β x a)]

omit [Nonempty I] in
theorem sum_avg (f : J → I → ℝ) :
    (∑ i, avg S β x (fun a => f i a)) = avg S β x (fun a => ∑ i, f i a) := by
  unfold avg
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem m1_le (hβ : β ≠ 0) :
    (combine S β hβ).m1 x ≤ avg S β x (fun a => (S a).m1 x) := by
  refine (Finset.sum_le_sum fun i _ => abs_avg_le S β x (fun a => (S a).d1 x i)).trans_eq ?_
  exact sum_avg S β x (fun i a => |(S a).d1 x i|)

theorem v2_le : v2 S β x ≤ avg S β x (n2 S β x) := by
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    abs_avg_le S β x (fun a => num2 S β x a i j)).trans_eq ?_
  simp_rw [sum_avg]
  rfl

theorem m2_le (hβ : β ≠ 0) :
    (combine S β hβ).m2 x ≤ v2 S β x + |β| * (combine S β hβ).m1 x ^ 2 := by
  have h (i j : J) : |D2 S β x i j| ≤ |V2 S β x i j| + |β| * |D1 S β x i| * |D1 S β x j| := by
    simpa only [abs_mul,D2] using abs_add_le (V2 S β x i j) (β * D1 S β x i * D1 S β x j)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    SoftTest.m1,combine,v2]
  ring

theorem m3_le (hβ : β ≠ 0) :
    (combine S β hβ).m3 x ≤ avg S β x (n3 S β x) +
      |β| * v2 S β x * (combine S β hβ).m1 x +
      |β| * ((combine S β hβ).m2 x * (combine S β hβ).m1 x +
        (combine S β hβ).m1 x * (combine S β hβ).m2 x) := by
  have h (i j k : J) : |D3 S β x i j k| ≤
      avg S β x (fun a => |num3 S β x a i j k|) +
      |β| * |V2 S β x i j| * |D1 S β x k| +
      |β| * (|D2 S β x i k| * |D1 S β x j| + |D1 S β x i| * |D2 S β x j k|) := by
    unfold D3
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_avg_le _ _ _ _) ?_)) ?_)
    · rw [abs_mul,abs_mul]
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [abs_mul] using abs_add_le (D2 S β x i k * D1 S β x j) (D1 S β x i * D2 S β x j k)) (abs_nonneg _)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => h i j k).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    SoftTest.m1,SoftTest.m2,combine,v2,sum_avg]
  rfl

omit [Nonempty I] in
theorem avg_mul (r : ℝ) (f : I → ℝ) :
    avg S β x (fun a => r * f a) = r * avg S β x f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Nonempty I] in
theorem avg_add (f g : I → ℝ) :
    avg S β x (fun a => f a + g a) = avg S β x f + avg S β x g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

omit [Nonempty I] in
theorem avg_sub (f g : I → ℝ) :
    avg S β x (fun a => f a - g a) = avg S β x f - avg S β x g := by
  simp [avg,mul_sub,Finset.sum_sub_distrib]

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

/-- Combining smooth tests by either a soft minimum or a soft maximum
propagates the first three derivative bounds through Gibbs moments.
The scale `a i` may vary with each choice of the player. -/
theorem moment_bounds (hβ : β ≠ 0) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    {b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, (S i).m1 x ≤ a i ∧ (S i).m2 x ≤ b * a i^2 ∧ (S i).m3 x ≤ c * a i^3) :
    let F := combine S β hβ
    F.m1 x ≤ avg S β x a ∧
    F.m2 x ≤ (b+2*|β|) * avg S β x (fun i => a i^2) ∧
    F.m3 x ≤ (c+6*b*|β|+6*|β|^2) * avg S β x (fun i => a i^3) := by
  intro F
  let A := avg S β x a
  let B := avg S β x (fun i => a i^2)
  let D := avg S β x (fun i => a i^3)
  have hA : 0 ≤ A := avg_nonneg _ _ _ ha
  have hB : 0 ≤ B := avg_nonneg _ _ _ fun _ => sq_nonneg _
  have h1 : F.m1 x ≤ A :=
    (m1_le S β x hβ).trans (avg_mono _ _ _ (fun i => (h i).1))
  have hn (i : I) : n2 S β x i ≤ (b+|β|) * a i^2 := by
    refine (n2_le S β x i).trans ?_
    rw [add_mul]
    exact add_le_add (h i).2.1 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (SoftTest.m1_nonneg _ _) (h i).1 2) (abs_nonneg _))
  have hv : v2 S β x ≤ (b+|β|)*B :=
    (v2_le S β x).trans ((avg_mono _ _ _ hn).trans_eq (avg_mul _ _ _ _ _))
  have h2 : F.m2 x ≤ (b+2*|β|)*B := by
    refine (m2_le S β x hβ).trans ?_
    exact (add_le_add hv (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (SoftTest.m1_nonneg _ _) h1 2).trans (avg_sq _ _ _ _))
      (abs_nonneg _))).trans_eq (by ring)
  have hn3 (i : I) : n3 S β x i ≤ (c+3*b*|β|+|β|^2)*a i^3 := by
    refine (n3_le S β x i).trans ?_
    have h21 := mul_le_mul (h i).2.1 (h i).1 (SoftTest.m1_nonneg _ _) (by positivity)
    have h12 := mul_le_mul (h i).1 (h i).2.1 (SoftTest.m2_nonneg _ _) (ha i)
    exact (add_le_add (add_le_add (h i).2.2 (mul_le_mul_of_nonneg_left
      (add_le_add h21 h12) (abs_nonneg _))) (mul_le_mul
      (mul_le_mul_of_nonneg_left (hn i) (abs_nonneg _))
      (h i).1 (SoftTest.m1_nonneg _ _) (by positivity))).trans_eq (by ring)
  refine ⟨h1,h2,(m3_le S β x hβ).trans ?_⟩
  have hv3 : avg S β x (n3 S β x) ≤ (c+3*b*|β|+|β|^2)*D :=
    (avg_mono S β x hn3).trans_eq (avg_mul _ _ _ _ _)
  have h21 := mul_le_mul h2 h1 (SoftTest.m1_nonneg _ _) (by positivity)
  have h12 := mul_le_mul h1 h2 (SoftTest.m2_nonneg _ _) hA
  refine (add_le_add (add_le_add hv3 (mul_le_mul
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) h1 (SoftTest.m1_nonneg _ _) (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add h21 h12) (abs_nonneg _))).trans ?_
  change _ ≤ (c+6*b*|β|+6*|β|^2)*D
  have hcu : A*B ≤ D := avg_cube _ _ _ ha
  linarith only [mul_le_mul_of_nonneg_left hcu
    (by positivity : 0 ≤ 3*b*|β|+5*|β|^2)]

theorem uniform_bounds (hβ : 0 < β) {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ a, (S a).m1 x ≤ L ∧ (S a).m2 x ≤ L ∧ (S a).m3 x ≤ L) :
    let U := combine S β hβ.ne'
    let C := 20 * L^3 * (1 + β^2)
    U.m1 x ≤ C ∧ U.m2 x ≤ C ∧ U.m3 x ≤ C := by
  intro U C
  have hL0 : 0 ≤ L := by linarith
  have h3 : L ≤ L^3 := le_self_pow₀ hL (by decide)
  have hb := moment_bounds S β x hβ.ne' (fun _ => L) (fun _ => hL0)
    (b:=1) (c:=1) zero_le_one (by
      intro i
      rw [one_mul,one_mul]
      exact ⟨(h i).1,(h i).2.1.trans (le_self_pow₀ hL (by decide)),(h i).2.2.trans h3⟩)
  simp only [avg_const,abs_of_pos hβ] at hb
  have h2 : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide)
  have h0 := pow_nonneg hL0 3
  have hβ' := mul_le_mul_of_nonneg_right (sq_nonneg (1-β)) h0
  have hh := mul_nonneg (sq_nonneg β) h0
  refine ⟨hb.1.trans ?_,hb.2.1.trans ?_,hb.2.2.trans ?_⟩ <;> unfold C
  · linarith only [h3,hh,h0]
  · linarith only [hβ',hh,h0,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+2*β)]
  · linarith only [hβ',hh,h0]

end Gibbs
end EllipsoidFitting.CriticalCLT.Offset
