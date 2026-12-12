import roadmap.ellipsoid_clt_goe_mixed_rate

/-!
# Short trace words

Write a word as a list of booleans, using true for the Gaussian probe
and false for the other matrix. The same telescoping estimate controls
the Gaussian Lipschitz constant and the later change of direction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open TighterWindow Resolvent
open private GOE.mul_left GOE.mul_right from roadmap.ellipsoid_clt_goe_power_concentration

variable {d : ℕ} {X Y A B : Mat d}

def word (X Y : Mat d) : List Bool → Mat d
  | [] => 1
  | c::cs => (if c then X else Y) * word X Y cs

def value (w : List Bool) (X Y : Mat d) := (d:ℝ)⁻¹ * (word X Y w).trace

theorem word_cont (d : ℕ) (w : List Bool) : Continuous (fun p : Mat d × Mat d => word p.1 p.2 w) := by
  induction w with
  | nil => exact continuous_const
  | cons c w hw =>
    cases c
    · exact continuous_snd.mul hw
    · exact continuous_fst.mul hw

theorem value_cont (d : ℕ) (w : List Bool) :
    Continuous (fun p : Mat d × Mat d => value w p.1 p.2) := by
  have h : Continuous (fun p : Mat d × Mat d => word p.1 p.2 w) := word_cont _ _
  unfold value
  fun_prop

theorem word_norm (hd : 0 < d) {r : ℝ} (hx : ‖X‖ ≤ r) (hy : ‖Y‖ ≤ r)
    (w : List Bool) : ‖word X Y w‖ ≤ r^w.length := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  induction w with
  | nil => simp [word]
  | cons c w ih =>
    rw [word,List.length_cons,pow_succ']
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ih (norm_nonneg _) ((norm_nonneg _).trans hx))
    split <;> assumption

theorem word_difference (hd : 0 < d) {r : ℝ}
    (hx : ‖X‖ ≤ 10) (hy : ‖Y‖ ≤ 10) (ha : ‖A‖ ≤ 10) (hb : ‖B‖ ≤ 10)
    (hxa : ‖ofMat (X-A)‖ ≤ r) (hyb : ‖ofMat (Y-B)‖ ≤ r)
    (w : List Bool) : ‖ofMat (word X Y w - word A B w)‖ ≤ 20^w.length*r := by
  have hr := (norm_nonneg _).trans hxa
  induction w with
  | nil =>
    simp only [word,sub_self,show ofMat (0:Mat d) = 0 by rfl,norm_zero]
    positivity
  | cons c w ih =>
    let U := if c then X else Y
    let V := if c then A else B
    have hu : ‖U‖ ≤ 10 := by unfold U;split <;> assumption
    have hv : ‖ofMat (U-V)‖ ≤ r := by unfold U V;split <;> assumption
    have he : word X Y (c::w) - word A B (c::w) =
        U*(word X Y w - word A B w) + (U-V)*word A B w := by
      rw [mul_sub,sub_mul,sub_add_sub_cancel]
      rfl
    have hw := word_norm hd (ha.trans (by norm_num : (10:ℝ) ≤ 20))
      (hb.trans (by norm_num : (10:ℝ) ≤ 20)) w
    rw [he,List.length_cons,pow_succ']
    refine (Spectral.norm_add _ _).trans ((add_le_add
      ((GOE.mul_left _ _).trans (mul_le_mul hu ih (norm_nonneg _) (by norm_num)))
      ((GOE.mul_right _ _).trans (mul_le_mul hw hv (norm_nonneg _) (by positivity)))).trans ?_)
    linarith only [show 0 ≤ 20^w.length*r by positivity]

theorem value_difference (hd : 0 < d) {r : ℝ}
    (hx : ‖X‖ ≤ 10) (hy : ‖Y‖ ≤ 10) (ha : ‖A‖ ≤ 10) (hb : ‖B‖ ≤ 10)
    (hxa : ‖ofMat (X-A)‖ ≤ r) (hyb : ‖ofMat (Y-B)‖ ≤ r)
    (w : List Bool) (hw : w.length ≤ 4) :
    |value w X Y - value w A B| ≤ (d:ℝ)⁻¹ * (√d * (160000*r)) := by
  have ht : (20:ℝ)^w.length ≤ 160000 := (pow_le_pow_right₀ (by norm_num) hw).trans (by norm_num)
  rw [value,value,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹),← trace_sub]
  refine mul_le_mul_of_nonneg_left ((trace_frob_bound _).trans (mul_le_mul_of_nonneg_left
    ((word_difference hd hx hy ha hb hxa hyb w).trans
      (mul_le_mul_of_nonneg_right ht ((norm_nonneg _).trans hxa))) (by positivity))) (by positivity)

def rotated (a b : ℝ) (g h : MatE d) := a • normalized g + b • normalized h
def raw (w : List Bool) (a b : ℝ) (g h : MatE d) := value w (rotated a b g h) (positive g)

theorem raw_cont (w : List Bool) (d : ℕ) (a b : ℝ) :
    Continuous (fun p : MatE d × MatE d => raw w a b p.1 p.2) := by
  refine (value_cont d w).comp (show Continuous
    (fun p : MatE d × MatE d => (rotated a b p.1 p.2,positive p.1)) from ?_)
  have ht := continuous_toMat (d:=d)
  have hg := (goePositive_lipschitz d).continuous
  unfold rotated normalized symPart positive
  fun_prop

private theorem value_growth {A B : MatE d → Mat d} (hd' : 0 < d)
    (hA : Small A) (hB : Small B) (w : List Bool) (hw : w.length ≤ 4) :
    ∀ h, |value w (A h) (B h)| ≤ 1000000*(1+‖h‖^4) := by
  intro h
  have hi : 1 ≤ max 1 ‖h‖ := le_max_left _ _
  have hj : max 1 ‖h‖ ^ 4 ≤ 1+‖h‖^4 := by
    rcases le_total 1 ‖h‖ with u|u
    · rw [max_eq_right u];linarith
    · rw [max_eq_left u,one_pow];linarith [show 0 ≤ ‖h‖^4 by positivity]
  refine (trace_operator hd' _).trans ((word_norm hd' (hA.growth h) (hB.growth h) w).trans
    ((pow_le_pow_right₀ (by linarith) hw).trans ?_))
  rw [mul_pow]
  linarith only [hj,show 0 ≤ ‖h‖^4 by positivity]

private theorem value_lip {A B : MatE d → Mat d} (hd' : 0 < d)
    (hA : Small A) (hB : Small B) (w : List Bool) (hw : w.length ≤ 4) :
    ∀ h ∈ Good d, ∀ x ∈ Good d, |value w (A h) (B h)-value w (A x) (B x)| ≤
      1000000/d*‖h-x‖ := by
  intro h hh x hx
  have hu (u : MatE d) (hy : u ∈ Good d) := (hA.bounded u hy).trans (by norm_num : (8:ℝ) ≤ 10)
  have hv (u : MatE d) (hy : u ∈ Good d) := (hB.bounded u hy).trans (by norm_num : (8:ℝ) ≤ 10)
  refine (value_difference hd' (hu h hh) (hv h hh) (hu x hx) (hv x hx) (hA.dist h x)
    (hB.dist h x) w hw).trans ?_
  unfold scale
  field_simp
  nlinarith [show √2 ≤ 2 by rw [Real.sqrt_le_iff];norm_num,norm_nonneg (h-x)]

private theorem bounded_tail (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ (A B : MatE d → Mat d), Small A → Small B →
    ∀ w : List Bool, w.length ≤ 4 →
    Integrable (fun h => value w (A h) (B h)) (stdGaussian (MatE d)) ∧
    (stdGaussian (MatE d)).real {h | (log (d:ℝ)^k)⁻¹ <
      |value w (A h) (B h) - ∫ y, value w (A y) (B y) ∂stdGaussian (MatE d)|} ≤
      8*exp (-((d:ℝ)/12500)) := by
  filter_upwards [local_tail (by norm_num : (1:ℝ) ≤ 1000000) k,eventually_gt_atTop (0:ℕ)]
    with d ht hd
  intro A B hA hB w hw
  exact ht (fun h => value w (A h) (B h))
    ((value_cont d w).comp (hA.cont.prodMk hB.cont))
    (value_growth hd hA hB w hw) (value_lip hd hA hB w hw)

theorem raw_tail (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → ∀ g ∈ Good d,
    ∀ w : List Bool, w.length ≤ 4 →
    Integrable (raw w a b g) (stdGaussian (MatE d)) ∧
    (stdGaussian (MatE d)).real {h | (log (d:ℝ)^k)⁻¹ <
      |raw w a b g h - ∫ y, raw w a b g y ∂stdGaussian (MatE d)|} ≤
      8*exp (-((d:ℝ)/12500)) := by
  filter_upwards [bounded_tail k,eventually_ge_atTop (2:ℕ)] with d ht hd
  intro a b ha hb g hg w hw
  unfold raw rotated
  exact ht _ _ (small_mix hd hg ha hb)
    (small_const ((small_positive hd).bounded g hg)) w hw

end EllipsoidFitting.CriticalCLT.GOE.Mixed
