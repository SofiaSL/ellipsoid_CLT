import roadmap.ellipsoid_clt_separator_gaussian_net
import roadmap.ellipsoid_clt_offset_spectral
import roadmap.ellipsoid_clt_residual

/-!
# Recovering a nonpositive separator score from the finite game

The outer net approximates the negation of the exceptional direction. The
inner family is contained in the normalized head section. Restoring the
deterministic shift of the centered rank-one row costs at most 4√d.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Separator
open Offset TighterWindow SupportAlignment
open private normalize_slice from roadmap.ellipsoid_clt_separator_dual
open private spectral_norm from roadmap.ellipsoid_clt_offset_spectral
open private smooth_le le_smooth from roadmap.ellipsoid_clt_offset_smoothing
open private bilinear from roadmap.ellipsoid_clt_separator_clip

variable {d m : ℕ} {v x : Fin m → Point d} {H : Finset (Fin m)}

def HeadMargin (v : Fin m → Point d) (H : Finset (Fin m)) : Prop :=
  ∀ z, ExceptionalDirection d H z → ∃ X, PassesHead v H X ∧ lastScore v z X ≤ 0

theorem exceptional_neg {z : Fin m → ℝ} (h : ExceptionalDirection d H z) :
    ExceptionalDirection d H (-z) := by
  simpa only [ExceptionalDirection,sqSum,outlierSq, Pi.neg_apply, neg_sq, neg_eq_zero,
    abs_neg] using h

theorem head_cap {B : MatE d} (h : B ∈ headSphere v H) : UnitCap (toMat B) := by
  refine ⟨h.2.1.1,h.2.1.2.1,?_⟩
  rw [← norm_sq_ofMat,ofMat_toMat,h.1,one_pow]

theorem head_op_norm (hd : 0 < d) {B : MatE d} (h : B ∈ headSphere v H) :
    ‖toMat B‖ ≤ 10 / √d := by
  have hu := head_cap h
  rw [eq_specMat_eigenvalues hu.psd.1,spectral_norm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
    rw [Real.norm_eq_abs]; exact hu.spectrum hd i

private theorem feature_bound (hd : 0 < d) {B : MatE d} (h : B ∈ headSphere v H)
    (y : Point d) (hy : Soft.Regular y) : |⟪feature y,B⟫| ≤ 41 * √d := by
  have hu : |y ⬝ᵥ (toMat B *ᵥ y)| ≤ 40 * √d := by
    have hh := bilinear (toMat B) (toLp 2 y) (toLp 2 y)
    refine hh.trans ((mul_le_mul (mul_le_mul (head_op_norm hd h)
      (show ‖(toLp 2 y : V (Fin d))‖ ≤ 2*√d from hy) (by positivity) (by positivity))
      hy (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp
    ring
  rw [feature_inner,rankOne_evaluation,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (√(2:ℝ))⁻¹)]
  have hs : (√(2:ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans ((abs_sub _ _).trans
    ((add_le_add hu (head_cap h).trace).trans_eq (by ring)))

private theorem head_normalize {B : MatE d} (h : B ∈ headSphere v H) :
    0 < (toMat B).trace ∧ PassesHead v H ((toMat B).trace⁻¹ • toMat B) := by
  have hu := head_cap h
  have hb : toMat B ≠ 0 := by
    intro h0
    have hh := hu.unit
    simp [h0,frobInner] at hh
  have ht := lt_of_le_of_ne hu.psd.trace_nonneg (Ne.symm (mt hu.psd.trace_eq_zero_iff.mp hb))
  have hn := normalize_slice v hu.psd hu.cap ht
  refine ⟨ht,hn.1,hn.2,fun r hr => ?_⟩
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,h.2.2 _ hr,mul_left_comm,inv_mul_cancel₀ ht.ne',mul_one]

def rowScore (v : Fin m → Point d) (z : Fin m → ℝ) (B : MatE d) :=
  ∑ r, z r * ⟪feature (v r),B⟫

private theorem shifted_score {B : MatE d} (h : B ∈ headSphere v H) (z : Fin m → ℝ) :
    rowScore v (-z) B = (√2)⁻¹ * ((4*(toMat B).trace/d) * (∑ r, z r) -
      (toMat B).trace * lastScore v z ((toMat B).trace⁻¹ • toMat B)) := by
  have ht := (head_normalize h).1
  unfold rowScore lastScore
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [feature_inner,rankOne_evaluation,smul_mulVec,dotProduct_smul,smul_eq_mul,Pi.neg_apply]
  field_simp
  ring

private theorem missed_score (hd : 0 < d) (hm : m ≤ d^2) {B : MatE d}
    (h : B ∈ headSphere v H) {z : Fin m → ℝ} (hz : ExceptionalDirection d H z)
    (hmiss : ∀ X, PassesHead v H X → 0 < lastScore v z X) :
    rowScore v (-z) B ≤ 4*√d := by
  obtain ⟨ht,hp⟩ := head_normalize h
  have hu := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (fun _ => (1:ℝ))
  have h1 : ∑ r, z r ^ 2 = 1 := hz.1
  simp only [mul_one,h1,one_mul,one_pow,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hu
  have hs : (∑ r, z r) ≤ (d:ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    exact hu.trans (by exact_mod_cast hm)
  have hv : 4 * (toMat B).trace / d * (∑ r, z r) ≤ 4*√d := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    rw [div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (head_cap h).trace) (by norm_num)
  have hw : (√(2:ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  rw [shifted_score h]
  exact (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (mul_pos ht (hmiss _ hp)).le).trans hv) (by positivity)).trans
      (mul_le_of_le_one_left (by positivity) hw)

private theorem score_net (hd : 0 < d) (hreg : ∀ r, Soft.Regular (v r))
    {B : MatE d} (h : B ∈ headSphere v H) {z u : Fin m → ℝ} {δ : ℝ}
    (he : l2 (z-u) ≤ δ) :
    rowScore v u B ≤ rowScore v z B + m * (δ * (41*√d)) := by
  have hu (r : Fin m) : |u r - z r| ≤ δ := by
    rw [abs_sub_comm]
    exact (abs_le_sqrt (Finset.single_le_sum (f:=fun k => (z k - u k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ r))).trans he
  unfold rowScore
  rw [← sub_le_iff_le_add',← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun r _ => ?_).trans_eq
    (show (∑ _ : Fin m, δ * (41*√d)) = _ by simp)
  rw [← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hu r) (feature_bound hd h _ (hreg r)) (abs_nonneg _)
    ((abs_nonneg _).trans (hu r))

theorem netGame_miss (hd : 0 < d) (hm : m ≤ d^2) (hreg : ∀ r, Soft.Regular (v r))
    (hmiss : ¬ HeadMargin v H) (hx : ∀ r ∉ H, v r = x r)
    {U : Set (Fin m → ℝ)} [Fintype U] {S : Set (MatE d)} [Fintype S] [Nonempty S]
    {δ β : ℝ} (hβ : 0 < β) (hu : ∀ u ∈ U, ExceptionalDirection d H u)
    (hU : ∀ z, ExceptionalDirection d H z → ∃ u ∈ U, l2 (z-u) ≤ δ)
    (hS : S ⊆ headSphere v H) :
    Soft.netGame U S β (feature ∘ x) ≤
      4*√d + m * (δ * (41*√d)) + log (Fintype.card S) / β := by
  unfold HeadMargin at hmiss
  push Not at hmiss
  obtain ⟨z,hz,hbad⟩ := hmiss
  obtain ⟨u,hu',he⟩ := hU _ (exceptional_neg hz)
  let A (i : U) (B : S) := rowScore x i.val B.val
  refine (smooth_le hβ (fun i => smooth (-β) (A i)) ⟨u,hu'⟩).trans ?_
  rw [Soft.neg_beta]
  have hv (B : S) : -(4*√d + m * (δ * (41*√d))) ≤ -A ⟨u,hu'⟩ B := by
    have heq : A ⟨u,hu'⟩ B = rowScore v u B.val := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ H
      · simp [(hu u hu').2.1 r hr]
      · rw [hx r hr]
    rw [heq,neg_le_neg_iff]
    exact (score_net hd hreg (hS B.property) he).trans
      (add_le_add (missed_score hd hm (hS B.property) hz hbad) le_rfl)
  have hl := le_smooth hβ _ hv
  linarith only [hl]

end EllipsoidFitting.CriticalCLT.Separator
