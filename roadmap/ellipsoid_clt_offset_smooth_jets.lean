import roadmap.ellipsoid_clt_offset_gibbs_bounds

/-!
# Smooth loss derivatives for the replacement of a single row

A dimension-free bound on the first three scalar derivatives of the bounded
loss is combined with the normalized exponential averages. Only the shift
and the deterministic weights enter the bound on the value of the test.
-/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.Offset
open private smooth_le le_smooth from roadmap.ellipsoid_clt_offset_smoothing

private theorem loss_derivs :
    ∃ (L : ℝ) (f g h : ℝ → ℝ), 1 ≤ L ∧ Continuous h ∧
    (∀ x, HasDerivAt loss (f x) x) ∧ (∀ x, HasDerivAt f (g x) x) ∧
    (∀ x, HasDerivAt g (h x) x) ∧
    (∀ x, |f x| ≤ L) ∧ (∀ x, |g x| ≤ L) ∧ (∀ x, |h x| ≤ L) := by
  let e (x : ℝ) := exp (-x^2)
  let f (x : ℝ) := (2*x)*e x
  let g (x : ℝ) := (2-4*x^2)*e x
  let h (x : ℝ) := (8*x^3-12*x)*e x
  have he (x : ℝ) : HasDerivAt e (-2*x*e x) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.exp) using 1
    unfold e
    simp only [Pi.neg_apply, Pi.pow_apply]
    ring
  have hb (x : ℝ) : |x * e x| ≤ 1 ∧ |x^2*e x| ≤ 1 ∧ |x^3*e x| ≤ 4 := by
    have hv : |x| ≤ x^2+1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (x+1),sq_nonneg (x-1)])
    have hm := add_one_le_exp (x^2)
    have hq := pow_le_pow_left₀ (by positivity) (add_one_le_exp (x^2/2)) 2
    rw [sq (exp _),← exp_add,add_halves] at hq
    have h3 : |x|^3 ≤ 4 * exp (x^2) := by
      nlinarith only [hq,mul_le_mul_of_nonneg_right hv (sq_nonneg x),sq_abs x,
        mul_le_mul_of_nonneg_left (sq_abs x).le (abs_nonneg x),
        sq_nonneg x]
    unfold e
    simp only [abs_mul,abs_pow,abs_of_pos (exp_pos _)]
    simp only [exp_neg,← div_eq_mul_inv]
    exact ⟨(div_le_one (exp_pos _)).mpr (hv.trans hm),
      (div_le_one (exp_pos _)).mpr (by rw [sq_abs]; linarith),
      (div_le_iff₀ (exp_pos _)).mpr h3⟩
  refine ⟨44,f,g,h,by norm_num,by unfold h e; fun_prop,?_,?_,?_,?_,?_,?_⟩
  · intro x
    convert (he x).const_sub 1 using 1 <;> try rfl
    unfold f
    ring
  · intro x
    convert ((hasDerivAt_id' x).const_mul 2).mul (he x) using 1
    unfold g
    ring
  · intro x
    convert ((((hasDerivAt_id' x).pow 2).const_mul 4).const_sub 2).mul (he x) using 1
    unfold h
    simp only [Pi.pow_apply]
    ring
  · intro x
    rw [show f x = 2*(x*e x) by unfold f; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [(hb x).1]
  · intro x
    have hx : |e x| ≤ 1 := by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (by exact neg_nonpos.mpr (sq_nonneg _))
    rw [show g x = 2*e x-4*(x^2*e x) by unfold g; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [hx,(hb x).2.1]
  · intro x
    rw [show h x = 8*(x^3*e x)-12*(x*e x) by unfold h; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul 12,abs_of_pos (by norm_num : (0:ℝ)<8),abs_of_pos (by norm_num : (0:ℝ)<12)]
    linarith only [(hb x).2.2,(hb x).1]

variable {I : Type*} [Fintype I]

private def coordinate [DecidableEq I] (w : I → ℝ) (r : ℝ) (f g h : ℝ → ℝ)
    (hh : Continuous h) (hf : ∀ x, HasDerivAt loss (f x) x)
    (hg : ∀ x, HasDerivAt f (g x) x) (hh' : ∀ x, HasDerivAt g (h x) x) (a : I) :
    SoftTest I where
  F x := w a + loss (x a + r)
  d1 x i := if i=a then f (x a+r) else 0
  d2 x i j := if i=a then (if j=a then g (x a+r) else 0) else 0
  d3 x i j k := if i=a then (if j=a then (if k=a then h (x a+r) else 0) else 0) else 0
  cont := by unfold loss; fun_prop
  cont1 i := by
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
    split <;> fun_prop
  cont2 i j := by
    have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hh' x).continuousAt
    split_ifs <;> fun_prop
  cont3 i j k := by split_ifs <;> fun_prop
  chain := by
    intro v u t hv
    simpa [ite_mul] using (((hf _).comp t ((hv a).add_const r)).const_add (w a))
  chain1 := by
    intro i v u t hv
    by_cases hi : i = a
    · simp [hi,ite_mul]; exact ((hg _).comp t ((hv a).add_const r))
    · simp [hi]; exact hasDerivAt_const _ _
  chain2 := by
    intro i j v u t hv
    by_cases hi : i = a
    · by_cases hj : j = a
      · simp [hi,hj,ite_mul]; exact ((hh' _).comp t ((hv a).add_const r))
      · simp [hj]; exact hasDerivAt_const _ _
    · simp [hi]; exact hasDerivAt_const _ _

private theorem smooth_value_bounded [Nonempty I] (w : I → ℝ) {β : ℝ} (hβ : 0 < β) (r : ℝ) :
    ∃ L : ℝ, ∀ x : I → ℝ, |smooth β (fun i => w i + loss (x i+r))| ≤ L := by
  let W := ∑ i, |w i|
  have hw (i : I) : |w i| ≤ W := Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
  let a := Classical.arbitrary I
  refine ⟨max (W + log (Fintype.card I) / β) (W+1), fun x => abs_le.mpr ⟨?_,?_⟩⟩
  · refine le_trans ?_ (le_smooth (a := -W) hβ _ fun i => le_add_of_le_of_nonneg
      (abs_le.mp (hw i)).1 (loss_nonneg _))
    linarith only [le_max_left (W + log (Fintype.card I) / β) (W+1)]
  · refine (smooth_le hβ _ a).trans (le_trans ?_ (le_max_right _ _))
    exact add_le_add (abs_le.mp (hw a)).2 (sub_le_self _ (exp_pos _).le)

theorem smooth_jets : ∃ K : ℝ, 0 < K ∧ ∀ {I : Type} [Fintype I] [Nonempty I]
    (w : I → ℝ) (β r : ℝ), 0 < β →
    Nonempty (Jets (fun u => smooth β fun i => w i + loss (u i+r)) (K*(1+β^2))) := by
  classical
  obtain ⟨L,f,g,h,hL,hc,hf,hg,hh,hf',hg',hh'⟩ := loss_derivs
  have hL0 : 0 < L := by linarith
  refine ⟨20*L^3,by positivity,?_⟩
  intro I _ _ w β r hβ
  let S := coordinate w r f g h hc hf hg hh
  let U := Gibbs.combine S β hβ.ne'
  have hb (x : I → ℝ) := Gibbs.uniform_bounds S β x hβ hL (by
    intro a
    simpa [S,coordinate,SoftTest.m1,SoftTest.m2,SoftTest.m3,apply_ite abs]
      using And.intro (hf' (x a + r)) (And.intro (hg' (x a + r)) (hh' (x a + r))))
  refine ⟨⟨U.d1,U.d2,U.d3,U.cont,U.cont1,U.cont2,U.cont3,smooth_value_bounded w hβ r,
    ?_,?_,fun x => (hb x).2.2,by positivity,U.chain,U.chain1,U.chain2⟩⟩
  · intro x i
    exact (Finset.single_le_sum (f := fun j => |U.d1 x j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (hb x).1
  · intro x i j
    exact (Finset.single_le_sum (f := fun k => |U.d2 x i k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans ((Finset.single_le_sum (f := fun k => ∑ l, |U.d2 x k l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (hb x).2.1)

end EllipsoidFitting.CriticalCLT.Offset
