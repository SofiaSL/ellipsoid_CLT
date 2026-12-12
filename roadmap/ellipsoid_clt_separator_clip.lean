import roadmap.ellipsoid_clt_separator_transfer

/-!
# Lipschitz extensions of the centered row payoffs

On the ball of radius twice the typical length each centered quadratic form
is Lipschitz with a dimension-independent constant. The cost of replacing
the form by a Lipschitz extension is controlled by the fourth moment of
the centered squared radius.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset TighterWindow
open private excess excess_int integrable_pull from roadmap.ellipsoid_clt_separator_transfer
open private integral_pull from roadmap.ellipsoid_clt_offset_rank_one

variable {d m : ℕ}

private theorem bilinear (A : Mat d) (x y : V (Fin d)) :
    |x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)| ≤ ‖A‖ * ‖y‖ * ‖x‖ := by
  have h := abs_real_inner_le_norm (toLp 2 (A *ᵥ y.ofLp) : V (Fin d)) x
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [star_trivial] at h
  exact h.trans (mul_le_mul_of_nonneg_right (A.l2_opNorm_mulVec y) (norm_nonneg _))

private theorem quad_diff (A : Mat d) (x y : V (Fin d)) :
    |x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) - y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)| ≤
      ‖A‖ * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have hx := bilinear A (x-y) x
  have hy := bilinear A y (x-y)
  rw [ofLp_sub,sub_dotProduct] at hx
  rw [ofLp_sub,mulVec_sub,dotProduct_sub] at hy
  exact (abs_sub_le _ _ _).trans ((add_le_add hx hy).trans_eq (by ring))

private def payoff (B : MatE d) (x : V (Fin d)) := ⟪feature x.ofLp,B⟫

private theorem payoff_diff (B : MatE d) (x y : V (Fin d)) :
    |payoff B x - payoff B y| ≤ ‖toMat B‖ * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  unfold payoff
  rw [feature_inner,feature_inner,rankOne_evaluation,rankOne_evaluation,← mul_sub,
    sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (√(2:ℝ))⁻¹)]
  have h : (√(2:ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (quad_diff _ _ _)

def Regular (x : Point d) := ‖(toLp 2 x : V (Fin d))‖ ≤ 2*√d

def costRow (x : Point d) := 100 / √d * excess x

theorem costRow_nonneg (x : Point d) : 0 ≤ costRow x := by
  unfold costRow excess
  positivity

private theorem costRow_large (hd : 0 < d) (x : V (Fin d)) (hx : 2*√d < ‖x‖) :
    10 / √d * ‖x‖^2 + 40 * ‖x‖ ≤ costRow x.ofLp := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hu : 4*(d:ℝ) ≤ ‖x‖^2 := by
    have h := pow_le_pow_left₀ (by positivity) hx.le 2
    rw [mul_pow,sq_sqrt (by positivity)] at h
    linarith only [h]
  let u := ‖x‖^2 - d
  have hv : (d:ℝ) ≤ u := by unfold u; linarith only [hu,hd']
  have hw : u ≤ u^4 / (d:ℝ)^3 := by
    rw [le_div_iff₀ (by positivity),pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd'.le hv 3) (hd'.le.trans hv)
  have he : chiSq d x.ofLp = ‖x‖^2 := (EuclideanSpace.real_norm_sq_eq _).symm
  unfold costRow excess
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 100/√d))
  unfold u
  field_simp
  nlinarith only [hu,mul_le_mul_of_nonneg_right hx.le (norm_nonneg x),sq_nonneg ‖x‖]

private theorem row_extension (hd : 0 < d) (B : MatE d) (hb : ‖toMat B‖ ≤ 10 / √d) :
    ∃ f : Point d → ℝ, (∀ x y, |f x - f y| ≤ 40 * √(∑ j, (x j - y j)^2)) ∧
      (∀ x, Regular x → f x = ⟪feature x,B⟫) ∧
      (∀ x, |⟪feature x,B⟫ - f x| ≤ costRow x) := by
  let K := {x : V (Fin d) | ‖x‖ ≤ 2*√d}
  have h : LipschitzOnWith 40 (payoff B) K := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq,dist_eq_norm]
    refine (payoff_diff B x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (mul_le_mul hb (add_le_add (show ‖x‖ ≤ 2*√d from hx) (show ‖y‖ ≤ 2*√d from hy))
      (by positivity) (by positivity)).trans_eq ?_
    norm_num
    field_simp
    ring
  obtain ⟨g,hg,hgK⟩ := h.extend_real
  have hl (x y : V (Fin d)) : |g x - g y| ≤ 40 * ‖x-y‖ := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_ofNat] using hg.dist_le_mul x y
  refine ⟨fun x => g (toLp 2 x), ?_, fun x hx => (hgK (show toLp 2 x ∈ K from hx)).symm, ?_⟩
  · intro x y
    have he : ‖(toLp 2 x : V (Fin d)) - toLp 2 y‖^2 = ∑ j, (x j - y j)^2 :=
      EuclideanSpace.real_norm_sq_eq _
    rw [← he,Real.sqrt_sq (norm_nonneg _)]
    exact hl _ _
  · intro x
    let y : V (Fin d) := toLp 2 x
    change |payoff B y - g y| ≤ costRow y.ofLp
    by_cases hy : y ∈ K
    · rw [hgK hy,sub_self,abs_zero]
      exact costRow_nonneg _
    have h0 : (0 : V (Fin d)) ∈ K := by simp [K]
    refine (abs_sub_le _ (payoff B 0) _).trans (le_trans ?_
      (costRow_large hd y (lt_of_not_ge hy)))
    apply add_le_add
    · have hu := payoff_diff B y 0
      rw [norm_zero,add_zero,sub_zero] at hu
      rw [sq,← mul_assoc]
      exact hu.trans (by gcongr)
    · rw [hgK h0,abs_sub_comm]
      simpa only [sub_zero] using hl y 0

theorem costRow_int (d : ℕ) : Integrable (costRow (d:=d)) (stdGaussianPi d) :=
  (excess_int d).const_mul _

theorem costRow_sum (hd : 0 < d) (hm : m ≤ d^2) :
    Integrable (fun x : Fin m → Point d => ∑ r, costRow (x r)) (iid (stdGaussianPi d) m) ∧
    (∫ x, ∑ r, costRow (x r) ∂iid (stdGaussianPi d) m) ≤ 6000*√d := by
  have hp (r : Fin m) := measurePreserving_eval (fun _ : Fin m => stdGaussianPi d) r
  have hi (r : Fin m) : Integrable (fun x => costRow (x r)) (iid (stdGaussianPi d) m) :=
    integrable_pull (hp r) (costRow_int d)
  refine ⟨integrable_finsetSum _ fun r _ => hi r, ?_⟩
  rw [integral_finsetSum _ (fun r _ => hi r)]
  have hv (r : Fin m) : (∫ x, costRow (x r) ∂iid (stdGaussianPi d) m) =
      (∫ y, costRow y ∂stdGaussianPi d) :=
    integral_pull (hp r) (h:=costRow) (by unfold costRow excess chiSq; fun_prop)
  simp_rw [hv]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold costRow excess
  rw [integral_const_mul,integral_div]
  have hm' : (m:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hm
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (integral_chiSq_sub_fourth d)
      (by positivity)) (by positivity)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq ?_
  field_simp
  ring_nf
  rw [sq_sqrt (by positivity)]


variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {β : ℝ}

omit [Fintype J] [Nonempty J] in
theorem smooth_mono_add (hβ : 0 < β) {u v : I → ℝ} {M : ℝ}
    (h : ∀ i, u i ≤ v i + M) : smooth β u ≤ smooth β v + M := by
  have hV : 0 < ∑ i, exp (-β * v i) := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  have hs : (∑ i, exp (-β * v i)) * exp (-β * M) ≤ ∑ i, exp (-β * u i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← exp_add,← mul_add]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (h i) (neg_nonpos.mpr hβ.le))
  have hl := log_le_log (by positivity) hs
  rw [log_mul hV.ne' (exp_pos _).ne', log_exp] at hl
  unfold smooth
  rw [div_le_iff₀ hβ,add_mul,div_mul_cancel₀ _ hβ.ne']
  linarith

theorem minmax_mono_add (hβ : 0 < β) {u v : I → J → ℝ} {M : ℝ}
    (h : ∀ i j, u i j ≤ v i j + M) : minmax β u ≤ minmax β v + M := by
  apply smooth_mono_add hβ
  intro i
  rw [neg_beta,neg_beta]
  have he := smooth_mono_add hβ (u:=fun j => -v i j) (v:=fun j => -u i j)
    (M:=M) (fun j => by linarith [h i j])
  linarith only [he]

theorem minmax_lip (hβ : 0 < β) {u v : I → J → ℝ} {M : ℝ}
    (h : ∀ i j, |u i j - v i j| ≤ M) : |minmax β u - minmax β v| ≤ M := by
  have h1 := minmax_mono_add hβ (u:=u) (v:=v) (M:=M)
    (fun i j => by linarith only [(abs_le.mp (h i j)).2])
  have h2 := minmax_mono_add hβ (u:=v) (v:=u) (M:=M)
    (fun i j => by linarith only [(abs_le.mp (h i j)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {z : I → Fin m → ℝ}

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem score_sub (z : I → Fin m → ℝ) (b c : Fin m → J → ℝ) (i : I) (j : J) :
    score z b i j - score z c i j = ∑ r, z i r * (b r j - c r j) := by
  simp only [score,mul_sub,Finset.sum_sub_distrib]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
private theorem score_lip (hn : ∀ i, (∑ r, z i r ^ 2) = 1)
    {f : Point d → J → ℝ}
    (hf : ∀ j x y, |f x j - f y j| ≤ 40 * √(∑ k, (x k - y k)^2))
    (x y : Fin m → Point d) (i : I) (j : J) :
    |score z (f ∘ x) i j - score z (f ∘ y) i j| ≤
      40 * √(∑ r, ∑ k, (x r k - y r k)^2) := by
  rw [score_sub]
  have hu := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (z i) (fun r => f (x r) j - f (y r) j)
  rw [hn, one_mul] at hu
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (by positivity),Finset.mul_sum]
  refine hu.trans (Finset.sum_le_sum fun r _ => ?_)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hf j (x r) (y r)) 2
  rwa [sq_abs,mul_pow,sq_sqrt (by positivity)] at hh

omit [Fintype I] [Nonempty I] in
theorem unit_coord (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (i : I) (r : Fin m) : |z i r| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow,← hn i]
  exact Finset.single_le_sum (f:=fun k => z i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r)

theorem clip_game (hd : 0 < d) (hβ : 0 < β) (hn : ∀ i, (∑ r, z i r ^ 2) = 1)
    {S : Set (MatE d)} [Fintype S] [Nonempty S] (hc : ∀ B ∈ S, ‖toMat B‖ ≤ 10 / √d) :
    ∃ F : (Fin m → Point d) → ℝ,
      (∀ x y, |F x - F y| ≤ 40 * √(∑ r, ∑ k, (x r k - y r k)^2)) ∧
      (∀ x, (∀ r, Regular (x r) ∨ ∀ i, z i r = 0) → F x = game z S β (feature ∘ x)) ∧
      (∀ x, |game z S β (feature ∘ x) - F x| ≤ ∑ r, costRow (x r)) := by
  choose b hb hb' hb'' using fun B : S => row_extension hd B.val (hc B.val B.property)
  let f (x : Point d) (B : S) := b B x
  refine ⟨fun x => full z β (f ∘ x), ?_, ?_, ?_⟩
  · exact fun x y => minmax_lip hβ (score_lip hn (f:=f) hb x y)
  · intro x hx
    refine congrArg (minmax β) (show score z (f ∘ x) =
      score z (fun r (B : S) => ⟪feature (x r), B.val⟫) from ?_)
    funext i B
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases hx r with h|h
    · exact congrArg (z i r * ·) (hb' B _ h)
    · rw [h i,zero_mul,zero_mul]
  · intro x
    refine minmax_lip hβ fun i B => ?_
    rw [score_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit_coord hn i r)).trans (hb'' B _)

end EllipsoidFitting.CriticalCLT.Separator.Soft
