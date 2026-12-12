import roadmap.ellipsoid_clt_separator_soft_rows
import roadmap.ellipsoid_clt_offset_rank_one

/-!
# Simultaneous variation of the rows

The derivative of the smooth min-max separates into row derivatives.
The estimates on individual terms also justify integration over the
Gaussian product space.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset Offset.Gibbs
open private softProb mass_eq softProb_sum from roadmap.ellipsoid_clt_separator_soft_rows

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable {m : ℕ}

def full (z : I → Fin m → ℝ) (β : ℝ) (b : Fin m → J → ℝ) := minmax β (score z b)

omit [Nonempty J] [Fintype J] in
theorem smooth_contDiff (β : ℝ) : ContDiff ℝ 1 (smooth (I:=I) β) := by
  have h : ContDiff ℝ 1 (fun u : I → ℝ => ∑ i, exp (-β * u i)) := by fun_prop
  exact (h.log (fun _ => ne_of_gt (Finset.sum_pos (fun _ _ => exp_pos _)
    Finset.univ_nonempty))).neg.div_const _

theorem full_contDiff (z : I → Fin m → ℝ) (β : ℝ) :
    ContDiff ℝ 1 (full (J:=J) z β) := by
  apply (smooth_contDiff (I:=I) β).comp (f:=fun b : Fin m → J → ℝ => fun i => smooth (-β) (score z b i))
  refine contDiff_pi.mpr fun i => (smooth_contDiff (I:=J) (-β)).comp
    (f:=fun b => score z b i) ?_
  unfold score
  fun_prop

def dRow (z : I → Fin m → ℝ) (β : ℝ) (b : Fin m → J → ℝ) (r : Fin m) (f : J → ℝ) :=
  fderiv ℝ (full z β) b (Pi.single r f)

theorem dRow_cont {X : Type*} [TopologicalSpace X] {b : X → Fin m → J → ℝ} {f : X → J → ℝ}
    (z : I → Fin m → ℝ) (β : ℝ) (r : Fin m) (hb : Continuous b) (hf : Continuous f) :
    Continuous (fun x => dRow z β (b x) r (f x)) := by
  refine (((full_contDiff z β).continuous_fderiv (by norm_num)).comp hb).clm_apply ?_
  refine continuous_pi fun s => ?_
  by_cases h : s = r
  · simpa only [h,Pi.single_eq_same] using hf
  · simp [Pi.single_eq_of_ne h]; exact continuous_const

theorem deriv_full (z : I → Fin m → ℝ) (β : ℝ) {v : ℝ → Fin m → J → ℝ}
    {w : Fin m → J → ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => v s i j) (w i j) t) :
    HasDerivAt (fun s => full z β (v s)) (∑ r, dRow z β (v t) r (w r)) t := by
  have h' : HasDerivAt v w t := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  have hf := ((full_contDiff z β).differentiable (by norm_num) (v t)).hasFDerivAt
  refine (hf.comp_hasDerivAt t h').congr_deriv ?_
  unfold dRow
  rw [← map_sum]
  congr 1
  ext r j
  simp [Finset.sum_apply,Pi.single_apply,ite_apply]

theorem deriv_dRow (z : I → Fin m → ℝ) (β : ℝ) (b : Fin m → J → ℝ) (r : Fin m)
    {v : ℝ → J → ℝ} {w : J → ℝ} {t : ℝ}
    (h : ∀ j, HasDerivAt (fun s => v s j) (w j) t) :
    HasDerivAt (fun s => full z β (Function.update b r (v s)))
      (dRow z β (Function.update b r (v t)) r w) t := by
  have h' : HasDerivAt (fun s => Function.update b r (v s)) (Pi.single r w) t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    by_cases hi : i = r
    · simp only [hi,Function.update_self,Pi.single_eq_same]
      exact hasDerivAt_pi.mpr h
    · simp only [Function.update_of_ne hi,Pi.single_eq_of_ne hi]
      exact hasDerivAt_const _ _
  exact (((full_contDiff z β).differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t h'

variable [DecidableEq J]

theorem dRow_test (z : I → Fin m → ℝ) {β : ℝ} (hβ : 0 < β) (b : Fin m → J → ℝ)
    (r : Fin m) (f : J → ℝ) : dRow z β b r f =
      ∑ j, (rowTest z b hβ r).d1 (b r) j * f j := by
  let v (s : ℝ) (j : J) := b r j + s*f j
  have h0 : v 0 = b r := by ext j; simp [v]
  have hd (j : J) : HasDerivAt (fun s => v s j) (f j) 0 := by
    simpa [v] using (((hasDerivAt_id' (0:ℝ)).mul_const (f j)).const_add (b r j))
  have h := (rowTest z b hβ r).chain hd
  simp_rw [rowTest_update] at h
  have he := (deriv_dRow z β b r hd).unique h
  rwa [h0,Function.update_eq_self] at he

theorem dRow_bound {z : I → Fin m → ℝ} (hz : ∀ i r, |z i r| ≤ 1) {β : ℝ} (hβ : 0 < β)
    (b : Fin m → J → ℝ) (r : Fin m) (f : J → ℝ) :
    ‖dRow z β b r f‖ ≤ ∑ j, ‖f j‖ := by
  have h1 : (rowTest z b hβ r).m1 (b r) ≤ 1 :=
    (minmax_bounds (offset z b r) (fun i => z i r) hβ (b r)).1.trans
      (rowMass_le_one _ hβ (fun i => hz i r) _ 1)
  rw [dRow_test z hβ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ((Finset.single_le_sum
    (f:=fun k => |(rowTest z b hβ r).d1 (b r) k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans h1)

def cubic (z : I → Fin m → ℝ) (β : ℝ) (b : Fin m → J → ℝ) (r : Fin m) :=
  24 * β^2 * ∑ i, softProb β (score z b) i * |z i r|^3

theorem mass_le_cubic (z : I → Fin m → ℝ) {β : ℝ} (hβ : 0 < β) (b : Fin m → J → ℝ)
    (r : Fin m) : (rowTest z b hβ r).m3 (b r) ≤ cubic z β b r := by
  unfold cubic
  rw [← mass_eq z b hβ r]
  exact (minmax_bounds _ _ hβ _).2.2


omit [DecidableEq J] [Nonempty J] in
theorem cubic_nonneg (z : I → Fin m → ℝ) (β : ℝ) (b : Fin m → J → ℝ) (r : Fin m) :
    0 ≤ cubic z β b r := by
  unfold cubic softProb
  positivity

omit [DecidableEq J] in
theorem cubic_cont (z : I → Fin m → ℝ) (β : ℝ) (r : Fin m) :
    Continuous (fun b : Fin m → J → ℝ => cubic z β b r) := by
  have h (i : I) : Continuous (fun b : Fin m → J → ℝ => exp (-β * smooth (-β) (score z b i))) := by
    refine (continuous_const.mul ((smooth_contDiff _).continuous.comp ?_)).rexp
    unfold score
    fun_prop
  unfold cubic softProb
  refine (continuous_finsetSum _ fun i _ =>
    ((h i).div (continuous_finsetSum _ fun k _ => h k) (fun _ =>
      ne_of_gt (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty))).mul_const _).const_mul _

omit [DecidableEq J] [Nonempty J] in
theorem cubic_sum (z : I → Fin m → ℝ) (β : ℝ) (b : Fin m → J → ℝ)
    {ε : ℝ} (hz : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε) :
    ∑ r, cubic z β b r ≤ 24*β^2*ε := by
  unfold cubic
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc _ ≤ ∑ i, softProb β (score z b) i * ε := by
          apply Finset.sum_le_sum
          intro i _
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by unfold softProb; positivity)
          calc _ ≤ ∑ r, z i r ^ 2 * ε := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  rw [pow_succ, sq_abs]
                  exact mul_le_mul_of_nonneg_left (he _ _) (sq_nonneg _)
               _ = ε := by rw [← Finset.sum_mul,hz,one_mul]
       _ = _ := by rw [← Finset.sum_mul,softProb_sum,one_mul]

omit [DecidableEq J] in
theorem full_abs {z : I → Fin m → ℝ} (hz : ∀ i r, |z i r| ≤ 1)
    {β : ℝ} (hβ : 0 < β) (b : Fin m → J → ℝ) :
    |full z β b| ≤ (∑ r, ‖b r‖) + log (Fintype.card J) / β + log (Fintype.card I) / β := by
  refine minmax_abs hβ fun i j =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hz i r)).trans (by simpa using norm_le_pi_norm (b r) j)

end EllipsoidFitting.CriticalCLT.Separator.Soft
