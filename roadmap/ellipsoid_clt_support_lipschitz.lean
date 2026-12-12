import roadmap.ellipsoid_clt_support_design
import roadmap.ellipsoid_clt_support_heavy

/-!
# Lipschitz control for a support with small coefficients

The matrix norm of the whole block controls the sum of the squared
changes of a quadratic form. Only rows with nonzero coefficient enter
the bound. The offset is unrestricted.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Matrix Filter Finset
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {d m : ℕ} {s : Finset (Fin m)} {x y : Fin m → Fin d → ℝ}
  {R : ℝ} {w : Fin m → ℝ}

def mask (w : Fin m → ℝ) (x : Fin m → Fin d → ℝ) (i : Fin m) :=
  if w i = 0 then 0 else x i

theorem designGood.masked (hx : designGood s x) (w : Fin m → ℝ) : designGood s (mask w x) := by
  intro z
  refine le_trans (sum_le_sum fun i _ => ?_) (hx z)
  unfold mask
  split
  · rw [zero_dotProduct]
    simpa using sq_nonneg (x i ⬝ᵥ z)
  · exact le_rfl

def slopeBound (s : Finset (Fin m)) (R : ℝ) (d : ℕ) := 10 * √s.card / √d * R

private theorem column_bound (hx : designGood s (mask w x))
    (hw : ∀ i, |w i| ≤ 1/√d) (A : Mat d) (hA : ‖ofMat A‖ ≤ R) :
    ∑ i ∈ s, ∑ j, (w i * (A *ᵥ x i) j)^2 ≤ (5 * √s.card / √d * R)^2 := by
  have h1 (j : Fin d) : ∑ i ∈ s, (w i * (A *ᵥ x i) j)^2 ≤
      (1/√d)^2 * (25 * s.card * (A j ⬝ᵥ A j)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx (A j)) (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : w i = 0
    · rw [h,zero_mul]; simpa using mul_nonneg (sq_nonneg (1/√d)) (sq_nonneg (mask w x i ⬝ᵥ A j))
    · rw [mul_pow,mask,ite_eq_right h,dotProduct_comm]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
  rw [sum_comm]
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [← mul_sum,← mul_sum]
  have he : ∑ j, A j ⬝ᵥ A j = ‖ofMat A‖^2 := by rw [norm_sq_ofMat,frobInner_eq_sum]; rfl
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hA 2) (by positivity)) (by positivity)).trans_eq ?_
  rw [mul_pow,div_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring

private theorem weighted_cross (hx : designGood s (mask w x))
    (hw : ∀ i, |w i| ≤ 1/√d) (hws : ∀ i ∉ s, w i = 0)
    (A : Mat d) (hA : ‖ofMat A‖ ≤ R) (u : Fin m → Fin d → ℝ) :
    |∑ i, w i * (u i ⬝ᵥ (A *ᵥ x i))| ≤
      5 * √s.card / √d * R * √(∑ i, ∑ j, (u i j)^2) := by
  have hr := (norm_nonneg _).trans hA
  have hh := sum_mul_sq_le_sq_mul_sq (s ×ˢ univ)
    (fun p : Fin m × Fin d => w p.1 * (A *ᵥ x p.1) p.2) (fun p => u p.1 p.2)
  simp only [sum_product] at hh
  have he : (∑ i, w i * (u i ⬝ᵥ (A *ᵥ x i))) =
      ∑ i ∈ s, ∑ j, w i * (A *ᵥ x i) j * u i j := by
    rw [← sum_subset (subset_univ s) (fun i _ hi => by rw [hws _ hi,zero_mul])]
    refine sum_congr rfl fun i _ => ?_
    rw [dotProduct_comm]
    simp only [dotProduct,mul_sum,mul_assoc]
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)]
  exact hh.trans (mul_le_mul (column_bound hx hw A hA)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
    (by positivity) (sq_nonneg _))

private theorem sample_change (hx : designGood s (mask w x)) (hy : designGood s (mask w y))
    (hw : ∀ i, |w i| ≤ 1/√d) (hws : ∀ i ∉ s, w i = 0)
    (c : ℝ) (B : MatE d) (hb : ‖B‖ ≤ R) :
    |⟪ofMat (sampleMatrix w c x),B⟫ - ⟪ofMat (sampleMatrix w c y),B⟫| ≤
      slopeBound s R d * √(∑ i, ∑ j, (x i j - y i j)^2) := by
  let A := toMat B
  let u := x-y
  have ha : ‖ofMat A‖ ≤ R := by simpa only [A,ofMat_toMat]
  have h1 := weighted_cross hx hw hws A ha u
  have h2 := weighted_cross (R:=R) hy hw hws Aᵀ (by rw [transpose_norm]; exact ha) u
  have he : ⟪ofMat (sampleMatrix w c x),B⟫ - ⟪ofMat (sampleMatrix w c y),B⟫ =
      ((∑ i, w i * (u i ⬝ᵥ (A *ᵥ x i))) + (∑ i, w i * (u i ⬝ᵥ (Aᵀ *ᵥ y i))))/√2 := by
    rw [sample_pair,sample_pair,← sum_sub_distrib,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    have ht : u i ⬝ᵥ (Aᵀ *ᵥ y i) = y i ⬝ᵥ (A *ᵥ u i) := by
      rw [dotProduct_comm,mulVec_transpose,← dotProduct_mulVec]
    rw [ht]
    simp only [testRow,u,Pi.sub_apply,mulVec_sub,sub_dotProduct,dotProduct_sub,A]
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < √(2:ℝ))]
  refine (div_le_self (abs_nonneg _) (one_le_sqrt.mpr (by norm_num))).trans
    ((abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  simp only [u,Pi.sub_apply,slopeBound]
  ring

theorem shift_lip {T : Set (MatE d)} (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T)
    (hb : ∀ B ∈ T, ‖B‖ ≤ R) (hw : ∀ i, |w i| ≤ 1/√d) (hws : ∀ i ∉ s, w i = 0)
    (c : ℝ) (X : Mat d)
    (hx : designGood s (mask w x)) (hy : designGood s (mask w y)) :
    |support T (X + sampleMatrix w c x) - support T (X + sampleMatrix w c y)| ≤
      slopeBound s R d * √(∑ i, ∑ j, (x i j - y i j)^2) := by
  let M := slopeBound s R d * √(∑ i, ∑ j, (x i j - y i j)^2)
  have h (B : MatE d) (hB : B ∈ T) :
      |⟪ofMat (X + sampleMatrix w c x),B⟫ - ⟪ofMat (X + sampleMatrix w c y),B⟫| ≤ M := by
    change |⟪ofMat X + ofMat (sampleMatrix w c x),B⟫ - ⟪ofMat X + ofMat (sampleMatrix w c y),B⟫| ≤ M
    rw [inner_add_left,inner_add_left,add_sub_add_left_eq_sub]
    exact sample_change hx hy hw hws c B (hb _ hB)
  have aux {A D : Mat d} (he : ∀ B ∈ T, ⟪ofMat A,B⟫ - ⟪ofMat D,B⟫ ≤ M) :
      support T A ≤ M + support T D := by
    refine csSup_le ⟨_,0,hz,rfl⟩ ?_
    rintro _ ⟨B,hB,rfl⟩
    exact (sub_le_iff_le_add.mp (he B hB)).trans (add_le_add le_rfl (le_supOnE hT _ hB))
  refine abs_le.mpr ⟨?_,sub_le_iff_le_add.mpr (aux (fun B hB => (abs_le.mp (h B hB)).2))⟩
  rw [neg_le,neg_sub,sub_le_iff_le_add]
  exact aux fun B hB => by rw [← neg_sub,neg_le]; exact (abs_le.mp (h B hB)).1

end EllipsoidFitting.CriticalCLT.Spectral
