import roadmap.ellipsoid_clt_joint_projection

/-!
# Two pilot projections driven by the same Gaussian
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed PilotWidth
variable {d j m : ℕ} {a b : ℝ}

open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot

private lemma point_gap {D L C X : ℝ} (hd : 0 < D) (hl : 100 ≤ L)
    (hc : 0 ≤ C) (hu : C ≤ 1) (hx : |X/D - C/2| ≤ (L^500)⁻¹) :
    (D*C/2 + D/L^600)^2-X^2 ≤ 8*D^2/L^500 := by
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have he : D/L^600 ≤ D/L^500 := div_le_div_of_nonneg_left hd.le (by positivity)
    (pow_le_pow_right₀ h1 (by decide))
  have hw : D/L^500 ≤ D := div_le_self hd.le (one_le_pow₀ h1)
  have hX : |X - D*C/2| ≤ D/L^500 := by
    rw [show X - D*C/2 = (X/D-C/2)*D by field_simp,abs_mul,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_right hx hd.le).trans_eq (by ring)
  have hY : |D*C/2+D/L^600-X| ≤ 2*(D/L^500) := by
    rw [abs_le] at *
    constructor <;> linarith [show 0 ≤ D/L^600 by positivity]
  have hZ : |D*C/2+D/L^600+X| ≤ 4*D := by
    rw [abs_le] at *
    constructor <;> linarith [show 0 ≤ D/L^600 by positivity,mul_le_mul_of_nonneg_left hu hd.le,
      mul_nonneg hd.le hc]
  rw [sq_sub_sq]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm]
  exact (mul_le_mul hY hZ (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma close_norm {D L C X Y Z : ℝ} (hd : 0 < D) (hl : 100 ≤ L)
    (hc : C ∈ Icc (0:ℝ) 1) (hx : |X/D - C/2| ≤ (L^500)⁻¹)
    (hy : |Y/D - C/2| ≤ (L^500)⁻¹)
    (hz : Z^2 ≤ 4*(D*C/2 + D/L^600)^2 - 2*(X^2+Y^2)) :
    Z ≤ D/L^200 := by
  have hp : 0 < L := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  have ht : 32*D^2/L^500 ≤ (D/L^200)^2 := by
    field_simp
    exact (by linarith : 32 ≤ L).trans (le_self_pow₀ (by linarith) (by decide))
  apply le_trans _ ht
  rw [show 32*D^2/L^500 = 4*(8*D^2/L^500) by ring]
  linarith only [hz,point_gap hd hl hc.1 hc.2 hx,point_gap hd hl hc.1 hc.2 hy]

def Close (K M : SectionCone (MatE d)) :=
  (stdGaussian (MatE d)).real {g | (d:ℝ)/log d^200 < ‖K.proj g-M.proj g‖} ≤ 2/(d:ℝ)^18

set_option maxRecDepth 16384
theorem close (ha : a ∈ Icc (3:ℝ) 5) (hb : b ∈ Icc (3:ℝ) 5) :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ} (v : Offset.Cloud d m), Middle d j →
      |offset j (history a v)| ≤ band d → |offset j (history b v)| ≤ band d →
      v ∉ rare d m j → Close (cone a v j) (cone b v j) := by
  filter_upwards [failure_tail,scale_control,Offset.large_log 1000000,
    eventually_gt_atTop (5:ℕ)] with d ht hu hL hd
  intro m j v hj hA hB hv
  have hd' : 5 < (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < d := by omega
  have hp : 0 < log d := by linarith
  let K := cone a v j
  let M := cone b v j
  let R (C : SectionCone (MatE d)) := {g | log d + 10 ≤ |‖C.proj g‖-√C.dimension|}
  have h1 := (coefficients hd0 hp hj).1
  have h3 : 4*(d:ℝ)^18 ≤ (d:ℝ)^40 := by
    rw [show 40=22+18 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right ((show (4:ℝ) ≤ d by linarith).trans
      (le_self_pow₀ (by linarith) (by decide))) (by positivity)
  have h4 : 4*exp (-(log d^2/8)) ≤ 1/(d:ℝ)^18 := by
    apply (mul_le_mul_of_nonneg_left (Late.log_tail (by positivity) hL)
      (by norm_num : (0:ℝ) ≤ 4)).trans
    field_simp at h3 ⊢
    exact h3
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le (failure j v) (R K ∪ R M)).trans ((add_le_add (ht v hv)
      ((measureReal_union_le _ _).trans (add_le_add (K.projection_length_tail hp.le)
        (M.projection_length_tail hp.le)))).trans ?_))
  · intro g hg
    by_contra hn
    obtain ⟨hf,hr⟩ := not_or.mp hn
    obtain ⟨hx,hy⟩ := not_or.mp hr
    have hh := support_bound hf (feasible_add
      (feasible_cone hd' ha (K.proj_mem g)) (feasible_cone hd' hb (M.proj_mem g)))
    exact (not_lt_of_ge (close_norm (by positivity) (by linarith) h1
      (hu hj _ hA g (le_of_not_ge hx)).2.2.1 (hu hj _ hB g (le_of_not_ge hy)).2.2.1
      (close_sq (K.inner_proj g) (M.inner_proj g) hh))) hg
  · rw [show 2/(d:ℝ)^18 = 2*(1/(d:ℝ)^18) by ring]
    linarith only [h4]

end EllipsoidFitting.CriticalCLT.Level.Joint
