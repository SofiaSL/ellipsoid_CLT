import roadmap.ellipsoid_clt_offset_gibbs

/-!
# Bounds for the total absolute derivatives of smooth extrema

The key estimates are in terms of probability averages of the derivative
masses of the inputs. They have no factor depending on the number of tests.
-/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.Offset

variable {J I : Type*} [Fintype J] [Fintype I]

def SoftTest.m1 (S : SoftTest J) (x : J → ℝ) := ∑ i, |S.d1 x i|
def SoftTest.m2 (S : SoftTest J) (x : J → ℝ) := ∑ i, ∑ j, |S.d2 x i j|
def SoftTest.m3 (S : SoftTest J) (x : J → ℝ) := ∑ i, ∑ j, ∑ k, |S.d3 x i j k|

theorem SoftTest.m1_nonneg (S : SoftTest J) (x : J → ℝ) : 0 ≤ S.m1 x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem SoftTest.m2_nonneg (S : SoftTest J) (x : J → ℝ) : 0 ≤ S.m2 x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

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


theorem uniform_bounds (hβ : 0 < β) {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ a, (S a).m1 x ≤ L ∧ (S a).m2 x ≤ L ∧ (S a).m3 x ≤ L) :
    let U := combine S β hβ.ne'
    let C := 20 * L^3 * (1 + β^2)
    U.m1 x ≤ C ∧ U.m2 x ≤ C ∧ U.m3 x ≤ C := by
  intro U C
  have hL0 : 0 ≤ L := by linarith
  have h1 : U.m1 x ≤ L := (m1_le S β x hβ.ne').trans
    ((avg_mono S β x (fun a => (h a).1)).trans_eq (avg_const _ _ _ L))
  have hn (a : I) : n2 S β x a ≤ L + β * L^2 := by
    refine (n2_le _ _ _ _).trans ?_
    rw [abs_of_pos hβ]
    exact add_le_add (h a).2.1 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (SoftTest.m1_nonneg _ _) (h a).1 2) hβ.le)
  have hv := (v2_le S β x).trans ((avg_mono S β x hn).trans_eq (avg_const _ _ _ _))
  have h2 : U.m2 x ≤ L + 2*β*L^2 := by
    refine (m2_le _ _ _ hβ.ne').trans ?_
    rw [abs_of_pos hβ]
    exact (add_le_add hv (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (SoftTest.m1_nonneg _ _) h1 2) hβ.le)).trans_eq (by ring)
  have h3 (a : I) : n3 S β x a ≤ L + β * (L*L + L*L) + β * (L + β * L^2) * L := by
    refine (n3_le _ _ _ _).trans ?_
    rw [abs_of_pos hβ]
    have h12 := mul_le_mul (h a).1 (h a).2.1 (SoftTest.m2_nonneg _ _) hL0
    have h21 := mul_le_mul (h a).2.1 (h a).1 (SoftTest.m1_nonneg _ _) hL0
    exact add_le_add (add_le_add (h a).2.2 (mul_le_mul_of_nonneg_left (add_le_add h21 h12) hβ.le))
      (mul_le_mul (mul_le_mul_of_nonneg_left (hn a) hβ.le) (h a).1 (SoftTest.m1_nonneg _ _) (by positivity))
  have h4 := (avg_mono S β x h3).trans_eq (avg_const _ _ _ _)
  have h11 : L ≤ L^3 := le_self_pow₀ hL (by decide)
  have h12 : β * L^2 ≤ (1+β^2)*L^3 :=
    mul_le_mul (by nlinarith only [sq_nonneg (1-β),sq_nonneg β]) (pow_le_pow_right₀ hL (by decide))
      (sq_nonneg _) (by positivity)
  have h13 : 0 ≤ β^2 * L^3 := by positivity
  have h14 : 0 ≤ L^3 := by positivity
  refine ⟨h1.trans ?_,h2.trans ?_,(m3_le S β x hβ.ne').trans ?_⟩
  · unfold C; linarith only [h11,h13,h14]
  · unfold C; linarith only [h11,h12,h13,h14]
  · rw [abs_of_pos hβ]
    have h21 := mul_le_mul h2 h1 (SoftTest.m1_nonneg _ _) (by positivity)
    have h22 := mul_le_mul h1 h2 (SoftTest.m2_nonneg _ _) hL0
    refine (add_le_add (add_le_add h4 (mul_le_mul
      (mul_le_mul_of_nonneg_left hv hβ.le) h1 (SoftTest.m1_nonneg _ _) (by positivity)))
      (mul_le_mul_of_nonneg_left (add_le_add h21 h22) hβ.le)).trans ?_
    unfold C
    linarith only [h11,h12,h13,h14]

end Gibbs
end EllipsoidFitting.CriticalCLT.Offset
