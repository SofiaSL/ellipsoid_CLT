import roadmap.ellipsoid_clt_inward_sort

/-!
# Trace and energy under the quantile polynomial

The first three moments control the trace adjustment at its required
scale. The second moment gives a lower bound on the energy even after
centering and the small polynomial perturbation.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
open TighterWindow
variable {d m : ℕ} {η r : ℝ} {M : Model m} {x : Fin d → ℝ}

structure Moments (x : Fin d → ℝ) (η : ℝ) : Prop where
  bound : ∀ i, |x i| ≤ 2+η
  first : |avg x| ≤ η
  second : |avg (fun i => x i^2)-1| ≤ η
  third : |avg (fun i => x i^3)| ≤ η

theorem Moments.permute (h : Moments x η) (σ : Equiv.Perm (Fin d)) : Moments (x ∘ σ) η := by
  refine ⟨fun i => h.bound _,(congrArg abs (avg_permute x σ)).le.trans h.first,?_,?_⟩
  · simp only [Function.comp_apply]
    rw [← Function.comp_def (fun i => x i ^ 2) σ,avg_permute]
    exact h.second
  · simp only [Function.comp_apply]
    rw [← Function.comp_def (fun i => x i ^ 3) σ,avg_permute]
    exact h.third

theorem move_near (h : Small M r) {u : ℝ} (hu : |u| ≤ 3) : |move M u-u| ≤ 1/100 := by
  have h2 : |c₂ u| ≤ 4 := by
    rw [c₂,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    have hh := (abs_sub _ _).trans (add_le_add (show |u^2| ≤ 9 by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans_eq (by norm_num)) (le_refl |(1:ℝ)|))
    rw [abs_one] at hh
    linarith only [hh]
  have h3 : |c₃ u| ≤ 10 := by
    rw [c₃,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have hh := abs_sub (u^3) (2*u)
    rw [abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    linarith only [hh,hu,pow_le_pow_left₀ (abs_nonneg _) hu 3]
  rw [move,add_assoc,add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg M.p_nonneg]
  linarith only [mul_le_mul h.first h2 (abs_nonneg _) h.pos.le,
    mul_le_mul h.second h3 (abs_nonneg _) h.pos.le,h.tiny]

private theorem avg_move (hd : 0 < d) (M : Model m) (x : Fin d → ℝ) :
    avg (move M ∘ x) = avg x + M.q * ((avg (fun i => x i^2)-1)/3) +
      M.p * ((avg (fun i => x i^3)-2*avg x)/4) := by
  simp only [avg,Function.comp_apply,move,c₂,c₃,sum_add_distrib,← Finset.mul_sum,← sum_div,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp

theorem trace_move (hd : 0 < d) (h : Small M r) (hg : Moments x η) :
    |avg (move M ∘ x)| ≤ 2*η := by
  have hp := (abs_nonneg _).trans hg.first
  have h2 : |(avg (fun i => x i^2)-1)/3| ≤ η := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [hg.second,hp]
  have h3 : |(avg (fun i => x i^3)-2*avg x)/4| ≤ η := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have hh := abs_sub (avg (fun i => x i^3)) (2*avg x)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    linarith only [hh,hg.first,hg.third,hp]
  rw [avg_move hd]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg M.p_nonneg]
  linarith only [hg.first,hp,mul_le_mul h.first h2 (abs_nonneg _) h.pos.le,
    mul_le_mul h.second h3 (abs_nonneg _) h.pos.le,mul_le_mul_of_nonneg_right h.tiny hp]

theorem move_energy (hd : 0 < d) (h : Small M r) (hg : Moments x η) (he : η ≤ 1/100) :
    (∀ i, |recenter (move M ∘ x) i| ≤ 4*scale d) ∧
      2*(4*scale d)*(scale d/32)*d ≤ ∑ i, recenter (move M ∘ x) i ^2 := by
  let y (i) := move M (x i) - avg (move M ∘ x)
  have hv (i) : |y i - x i| ≤ 1/10 := by
    unfold y
    rw [sub_right_comm]
    have hu := move_near h ((hg.bound i).trans (by linarith only [he]))
    refine (abs_sub _ _).trans ?_
    linarith only [trace_move hd h hg,hu,he]
  constructor
  · intro i
    change |scale d * y i| ≤ _
    rw [abs_mul,abs_of_pos (scale_pos hd),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (scale_pos hd).le
    linarith only [abs_sub_abs_le_abs_sub (y i) (x i),hg.bound i,hv i,he]
  · have h₀ (i) : x i ^2 ≤ 2*y i^2 + 1/10 := by
      have hu := pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      rw [sq_abs] at hu
      nlinarith only [hu,sq_nonneg (x i-2*y i)]
    have hu := sum_le_sum (s:=univ) (fun i _ => h₀ i)
    rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
    have h₂ : 9/10 ≤ (∑ i, x i^2)/(d:ℝ) := by
      have hh := (abs_le.mp hg.second).1
      unfold avg at hh
      linarith only [hh,he]
    have hh : (d:ℝ)/4 ≤ ∑ i, y i^2 := by
      linarith only [hu,(le_div_iff₀ (by positivity)).mp h₂,Nat.cast_nonneg (α:=ℝ) d]
    change _ ≤ ∑ i, (scale d * y i)^2
    simp only [mul_pow,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (scale d))]

end EllipsoidFitting.CriticalCLT.Spectral.Transport
