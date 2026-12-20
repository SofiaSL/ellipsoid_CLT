import Ellipsoid.CLT.joint_projection

/-!
# Two pilot projections driven by the same Gaussian

The ordinary width bands at the two endpoints and their midpoint suffice.
The trace cap makes the weights in the midpoint inequality comparable.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed PilotWidth
variable {d j m : ℕ} {a b : ℝ}

open private Offset.large_log from Ellipsoid.CLT.offset_pilot

private def Calibrated (j : ℕ) (x : MatE d) :=
  0 < ‖x‖ ∧ |‖x‖/d-first d j/2| ≤ (log (d:ℝ)^500)⁻¹

private lemma comparison_radius {x y : MatE d}
    (hd : 0 < d) (hl : 1000 ≤ log d) (hj : Middle d j)
    (hx : Calibrated j x) (hy : Calibrated j y) :
    ‖x‖ ≤ 4*‖y‖ ∧ ‖x‖^2-‖y‖^2 ≤ 4*(d:ℝ)^2/log d^500 := by
  have hp : 0 < log d := by linarith
  have hd' : 0 < (d:ℝ) := by positivity
  obtain ⟨hc,_,_,hr,_⟩ := coefficients hd hp hj
  have ht : 4*(log d^500)⁻¹ ≤ first d j := by
    apply le_trans _ hr
    rw [show 500=400+100 from rfl,pow_add]
    field_simp
    exact (by linarith : 4 ≤ log d).trans (le_self_pow₀ (by linarith) (by decide))
  have hx' := abs_le.mp hx.2
  have hy' := abs_le.mp hy.2
  constructor
  · apply (div_le_div_iff_of_pos_right hd').mp
    rw [mul_div_assoc]
    linarith only [hx',hy',ht]
  rw [sq_sub_sq]
  have h₁ : ‖x‖-‖y‖ ≤ 2*d/log d^500 := by
    apply (div_le_div_iff_of_pos_right hd').mp
    rw [sub_div,show 2*d/log d^500/d=2*(log d^500)⁻¹ by field_simp]
    linarith only [hx',hy']
  have h₂ : ‖x‖+‖y‖ ≤ 2*d := by
    rw [← div_le_iff₀ hd',add_div]
    linarith only [hx',hy',ht,hc.2]
  rw [mul_comm]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

private lemma balance {D X Y u w : ℝ} (hd : 0 < D) (hw : 0 < w)
    (hx : u^2 ≤ D*X^2) (hy : D*Y^2 ≤ 10*w^2) (hc : X ≤ 4*Y) (hp : 0 ≤ X) : u ≤ 20*w := by
  apply le_of_sq_le_sq _ (by positivity)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hc 2) hd.le
  linarith only [hx,hy,ht,sq_nonneg w]

private lemma weighted_gap {u w X Y E : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (huv : u ≤ 20*w) (hvu : w ≤ 20*u)
    (h : u*X+w*Y ≤ (u+w)*E) : X+Y ≤ 21*E := by
  apply le_of_mul_le_mul_left _ (add_pos hu hw)
  linarith only [h,mul_le_mul_of_nonneg_right huv hy,mul_le_mul_of_nonneg_right hvu hx]

private lemma midpoint_distance {v : Offset.Cloud d m} {g : MatE d}
    (hd : 5 < (d:ℝ)) (hl : 1000 ≤ log d) (ha : a < d) (hb : b < d)
    (hj : Middle d j)
    (hx : Calibrated j ((cone a v j).proj g))
    (hy : Calibrated j ((cone b v j).proj g))
    (hz : Calibrated j ((cone ((a+b)/2) v j).proj g)) :
    ‖(cone a v j).proj g - (cone b v j).proj g‖ ≤ (d:ℝ)/log d^200 := by
  let K := cone a v j
  let M := cone b v j
  let P := cone ((a+b)/2) v j
  let x := K.proj g
  let y := M.proj g
  let z := P.proj g
  have hd0 : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  have hl0 : 0 < log d := by linarith
  have cmp := fun {x y : MatE d} => comparison_radius (x:=x) (y:=y) hd0 hl hj
  obtain ⟨hu,hul,huh⟩ := trace_range (v:=v) (a:=b) (M.proj_mem g) hy.1 hd0
  obtain ⟨hw,hwl,hwh⟩ := trace_range (v:=v) (a:=a) (K.proj_mem g) hx.1 hd0
  have huv := balance (by positivity) hw huh hwl (cmp hy hx).1 hy.1.le
  have hvu := balance (by positivity) hu hwh hul (cmp hx hy).1 hx.1.le
  have hm := midpoint_mem (by linarith) ha hb (v:=v) (j:=j) (K.proj_mem g) (M.proj_mem g)
  have hp := mixture_gap (K.inner_proj g) (M.inner_proj g) (P.proj_polar g _ hm)
  have hsum := weighted_gap hu hw (sq_nonneg ‖x-z‖) (sq_nonneg ‖y-z‖) huv hvu
    (hp.trans ((add_le_add (mul_le_mul_of_nonneg_left (cmp hz hx).2 hu.le)
      (mul_le_mul_of_nonneg_left (cmp hz hy).2 hw.le)).trans_eq (add_mul _ _ _).symm))
  have hn := norm_sub_le_norm_sub_add_norm_sub x z y
  rw [norm_sub_rev z y] at hn
  apply le_of_sq_le_sq _ (by positivity)
  have ht : 168*(d:ℝ)^2/log d^500 ≤ ((d:ℝ)/log d^200)^2 := by
    field_simp
    exact (by linarith : 168 ≤ log d).trans (le_self_pow₀ (by linarith) (by decide))
  apply le_trans _ ht
  change ‖x-y‖^2 ≤ _
  rw [show 168*(d:ℝ)^2/log d^500 = 2*(21*(4*(d:ℝ)^2/log d^500)) by ring]
  linarith only [hsum,pow_le_pow_left₀ (norm_nonneg _) hn 2,sq_nonneg (‖x-z‖-‖y-z‖)]

def Close (K M : SectionCone (MatE d)) :=
  (stdGaussian (MatE d)).real {g | (d:ℝ)/log d^200 < ‖K.proj g-M.proj g‖} ≤ 2/(d:ℝ)^18

set_option maxRecDepth 16384 in
/-- Three width bands suffice for the projection comparison used by the row loss.
Paper: Proposition 5.17 (projection estimate for the alternative midpoint argument). -/
theorem close (ha : a ∈ Icc (3:ℝ) 5) (hb : b ∈ Icc (3:ℝ) 5) :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ} (v : Offset.Cloud d m), Middle d j →
      |offset j (history a v)| ≤ band d → |offset j (history b v)| ≤ band d →
      |offset j (history ((a+b)/2) v)| ≤ band d → Close (cone a v j) (cone b v j) := by
  filter_upwards [scale_control,Offset.large_log 1000000,
    eventually_gt_atTop (5:ℕ)] with d hu hL hd
  intro m j v hj hA hB hC
  have hd' : 5 < (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < log d := by linarith
  let K := cone a v j
  let M := cone b v j
  let P := cone ((a+b)/2) v j
  let R (C : SectionCone (MatE d)) := {g | log d + 10 ≤ |‖C.proj g‖-√C.dimension|}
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
    ((measureReal_union_le (R P) (R K ∪ R M)).trans ((add_le_add (P.projection_length_tail hp.le)
      ((measureReal_union_le _ _).trans (add_le_add (K.projection_length_tail hp.le)
        (M.projection_length_tail hp.le)))).trans ?_))
  · intro g hg
    by_contra hn
    obtain ⟨hz,hr⟩ := not_or.mp hn
    obtain ⟨hx,hy⟩ := not_or.mp hr
    exact (not_lt_of_ge (midpoint_distance hd' (by linarith) (ha.2.trans_lt hd')
      (hb.2.trans_lt hd') hj (v:=v) (g:=g)
      ((hu hj _ hA g (le_of_not_ge hx)).2.imp_right And.left)
      ((hu hj _ hB g (le_of_not_ge hy)).2.imp_right And.left)
      ((hu hj _ hC g (le_of_not_ge hz)).2.imp_right And.left))) hg
  · rw [show 2/(d:ℝ)^18 = 2*(1/(d:ℝ)^18) by ring]
    linarith only [h4,exp_pos (-(log d^2/8))]

end EllipsoidFitting.CriticalCLT.Level.Joint
