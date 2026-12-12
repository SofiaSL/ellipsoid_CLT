import roadmap.critical_vertical_unit_terminal
import graph.mp.orthogonal_window_criterion
import graph.offdiag.schur.root.inverse

/-! # Simple fresh chains in the short inverse polynomial

Replacing injective internal rows by arbitrary rows gives the signed
polynomial divided difference at zero. The price of repeated rows is
quadratic in the chain length and uniform in the excluded row set.
-/

open Filter Topology Polynomial Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  MPInverse MPDividedDifference GramRankOne

private theorem scaled_falling_gap (n k : ℕ) {z : ℝ} (hz : 0 ≤ z) (hx : (n:ℝ)*z ≤ 1) :
    |(n.descFactorial k:ℝ)*z^k-((n:ℝ)*z)^k| ≤ (k:ℝ)^2*z := by
  let x := (n:ℝ)*z
  let A := fun k : ℕ => (n.descFactorial k:ℝ)*z^k
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hz
  have hAx (k : ℕ) : A k ≤ x^k := by
    rw [show x^k=(n:ℝ)^k*z^k by rw [mul_pow]]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow n k) (pow_nonneg hz _)
  change |A k-x^k| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (hAx k)),neg_sub]
  induction k with
  | zero => simp [A]
  | succ k ih =>
    have hstep : A (k+1) = ((n-k:ℕ):ℝ)*z*A k := by
      simp only [A,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]; ring
    have hAk : A k ≤ 1 := (hAx k).trans (pow_le_one₀ hx0 hx)
    have hn : (n:ℝ)-((n-k:ℕ):ℝ) ≤ k := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (by omega : n ≤ k+(n-k))
    have hDelta : 0 ≤ (n:ℝ)-((n-k:ℕ):ℝ) := sub_nonneg.mpr (by exact_mod_cast Nat.sub_le n k)
    have ht := mul_le_mul_of_nonneg_left hAk (mul_nonneg hDelta hz)
    have hq := mul_le_mul_of_nonneg_right hn hz
    have hy := mul_le_mul hx ih (sub_nonneg.mpr (hAx k)) (by norm_num)
    rw [pow_succ,hstep,Nat.cast_succ]
    dsimp only [x] at hy ⊢
    nlinarith only [ht,hq,hy,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hz,hz]

private theorem divided_zero_eval (p : ℝ[X]) (x : ℝ) :
    (differenceAt 0 p).eval x =
      ∑ k ∈ Finset.range p.natDegree, p.coeff (k+1)*x^k := by
  have h : differenceAt 0 p = p.divX := by
    apply differenceAt_unique
    simpa only [map_zero,sub_zero,←coeff_zero_eq_eval_zero] using eq_sub_of_add_eq (X_mul_divX_add p)
  rw [h]
  by_cases hp : p.natDegree = 0
  · have hc : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp
    rw [hp,Finset.range_zero,Finset.sum_empty]
    conv_lhs => rw [hc,divX_C,eval_zero]
  · rw [p.divX.eval_eq_sum_range' (n:=p.natDegree)
      (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
    simp only [Polynomial.coeff_divX]

/-- Finite comparison for any polynomial and every excluded row count. -/
theorem fresh_multiplier_divided_difference_gap (p : ℝ[X]) (d m h : ℕ)
    (hm : (m:ℝ)*(2/(d:ℝ)^2) ≤ 1) :
    |freshPolynomialMultiplier p d m h -
      (differenceAt 0 p).eval (((m-h:ℕ):ℝ)*(2/(d:ℝ)^2))| ≤
      (∑ k ∈ Finset.range p.natDegree, |p.coeff (k+1)| *(k:ℝ)^2)*(2/(d:ℝ)^2) := by
  let z := 2/(d:ℝ)^2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hx : ((m-h:ℕ):ℝ)*z ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m h) hz).trans hm
  rw [divided_zero_eval,freshPolynomialMultiplier,←Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [mul_assoc,←mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaled_falling_gap _ _ hz hx) (abs_nonneg _)

private theorem orthogonal_coeff_le {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1) (n k : ℕ) :
    |(mpOrthogonal γ n).coeff k| ≤ (4:ℝ)^n := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => by_cases hk : k = 0 <;> simp [hk,Polynomial.coeff_one]
  | one =>
    cases k with
    | zero =>
      simp only [mpOrthogonal_one,coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub,abs_neg,pow_one]
      rw [abs_of_nonneg (by linarith)]
      linarith
    | succ k =>
      simp only [mpOrthogonal_one,coeff_sub,coeff_C_succ,sub_zero,pow_one,Polynomial.coeff_X]
      split_ifs <;> norm_num
  | more n h0 h1 =>
    have hx : |(X*mpOrthogonal γ (n+1)).coeff k| ≤ (4:ℝ)^(n+1) := by
      cases k with
      | zero => simp
      | succ k => exact (by simpa only [coeff_X_mul] using h1 k)
    rw [mpOrthogonal_add_two,sub_mul,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) le_rfl).trans
    simp only [abs_mul,abs_of_nonneg hγ,abs_of_nonneg (by linarith : 0 ≤ 1+γ)]
    have h0' := mul_le_mul hu (h0 k) (abs_nonneg _) zero_le_one
    have h1' := mul_le_mul (by linarith : 1+γ ≤ 2) (h1 k) (abs_nonneg _) (by norm_num)
    rw [pow_succ (4:ℝ) (n+1),pow_succ (4:ℝ) n]
    rw [pow_succ (4:ℝ) n] at hx h1'
    linarith only [hx,h0',h1',pow_nonneg (by norm_num : 0 ≤ (4:ℝ)) n]

private theorem inverse_coeff_le {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1) (L k : ℕ) :
    |(mpInversePolynomial γ L).coeff k| ≤ ((L:ℝ)+1)*4^L := by
  rw [mpInversePolynomial,finsetSum_coeff]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range (L+1), (4:ℝ)^L := by
      apply Finset.sum_le_sum
      intro j hj
      rw [show (-1:ℝ[X])^j=C ((-1:ℝ)^j) by simp,coeff_C_mul,abs_mul,abs_pow]
      simp only [abs_neg,abs_one,one_pow,one_mul]
      exact (orthogonal_coeff_le hγ hu j k).trans
        (pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.mp hj; omega))
    _ = _ := by simp

/-- The complete injectivity cost depends exponentially only on the inverse
polynomial cutoff. It is uniform even when all rows have been excluded. -/
theorem fresh_inverse_divided_difference_gap {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 1) (L d m h : ℕ)
    (hm : (m:ℝ)*(2/(d:ℝ)^2) ≤ 1) :
    let p := mpInversePolynomial γ L
    |freshPolynomialMultiplier p d m h -
      (differenceAt 0 p).eval (((m-h:ℕ):ℝ)*(2/(d:ℝ)^2))| ≤
      ((L:ℝ)+1)^4*4^L*(2/(d:ℝ)^2) := by
  intro p
  have hdeg : p.natDegree ≤ L := mpInversePolynomial_natDegree_le _ _
  apply (fresh_multiplier_divided_difference_gap p d m h hm).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ Finset.range p.natDegree, (((L:ℝ)+1)*4^L)*((L:ℝ)+1)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : (k:ℝ) ≤ (L:ℝ)+1 := by
        exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ L+1)
      exact mul_le_mul (inverse_coeff_le hγ hu L _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2)
        (sq_nonneg _) (by positivity)
    _ ≤ ((L:ℝ)+1)*((((L:ℝ)+1)*4^L)*((L:ℝ)+1)^2) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      gcongr
      exact_mod_cast (Nat.le_succ L |>.trans' hdeg)
    _ = _ := by ring

private theorem mp_eval_between_zero_and_one {γ x : ℝ} (hγ : 0 < γ) (hu : γ ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) : |(mpOrthogonal γ n).eval x| ≤ (n:ℝ)+1 := by
  let t := Real.sqrt γ
  let R := (1+γ)/(2*t)
  have ht : 0 < t := Real.sqrt_pos.mpr hγ
  have ht2 : t^2 = γ := Real.sq_sqrt hγ.le
  have hden : 0 < 2*t := by positivity
  have hR : 1 ≤ R := (le_div_iff₀ hden).mpr (by nlinarith only [sq_nonneg (t-1),ht2])
  have hband : |x-(1+γ)| ≤ 2*t*R := by
    rw [show 2*t*R=1+γ by dsimp only [R]; field_simp]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hs : R^2-1 = ((1-γ)/(2*t))^2 := by
    dsimp only [R]
    field_simp
    nlinarith only [ht2]
  have hscale : t*chebRatio R = 1 := by
    rw [chebRatio,hs,Real.sqrt_sq (div_nonneg (by linarith) hden.le)]
    dsimp only [R]
    field_simp
    ring
  have h := mpOrthogonal_eval_bound hγ hR hband n
  change _ ≤ ((n+1:ℕ):ℝ)*(t*chebRatio R)^n at h
  simpa only [hscale,one_pow,mul_one,Nat.cast_add,Nat.cast_one] using h

/-- Uniform divided-difference bound including the repeated node at zero.
The zero-node factor costs a constant and the other MP factor costs one
power of its order. -/
theorem inverse_divided_difference_between_zero_and_one {γ x : ℝ} (hγ : 0 < γ) (hu : γ ≤ 3/4)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (L : ℕ) :
    |(differenceAt 0 (mpInversePolynomial γ L)).eval x| ≤ 4*((L:ℝ)+1)^3 := by
  have hmode (j : ℕ) (hj : j ≤ L) : |(differenceAt 0 (mpOrthogonal γ j)).eval x| ≤ 4*((L:ℝ)+1)^2 := by
    cases j with
    | zero =>
      rw [mpOrthogonal_zero,←Polynomial.C_1,differenceAt_C,eval_zero,abs_zero]
      positivity
    | succ n =>
      rw [mpOrthogonal_difference_eval_convolution]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ ∈ Finset.range (n+1), 4*((L:ℝ)+1) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          have hg : (n-i:ℕ) ≤ L := by omega
          exact mul_le_mul (mpOrthogonal_eval_zero_abs_le_four hγ.le hu _)
            ((mp_eval_between_zero_and_one hγ (by linarith) hx hx' _).trans
              (add_le_add (Nat.cast_le.mpr hg) le_rfl)) (abs_nonneg _) (by norm_num)
        _ ≤ ((L:ℝ)+1)*(4*((L:ℝ)+1)) := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          gcongr
          exact_mod_cast (by omega : n+1 ≤ L+1)
        _ = _ := by ring
  rw [mpInversePolynomial,map_sum,eval_finsetSum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range (L+1), 4*((L:ℝ)+1)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [show (-1:ℝ[X])^j=C ((-1:ℝ)^j) by simp,differenceAt_C_mul,eval_mul,eval_C,abs_mul,abs_pow]
      simp only [abs_neg,abs_one,one_pow,one_mul]
      exact hmode _ (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by simp; ring

private theorem mp_difference_eval_le {γ x y : ℝ} (hg : 0 < γ) (hu : γ ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (n : ℕ) :
    |(mpOrthogonal γ n).eval x - (mpOrthogonal γ n).eval y| ≤
      |x-y| *((n:ℝ)+1)^3 := by
  have hident := congrArg (Polynomial.eval x) (differenceAt_mul_identity y (mpOrthogonal γ n))
  simp only [eval_mul,eval_sub,eval_X,eval_C] at hident
  rw [← hident,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  cases n with
  | zero =>
    rw [mpOrthogonal_zero,←Polynomial.C_1,differenceAt_C,eval_zero,abs_zero]
    positivity
  | succ n =>
    rw [mpOrthogonal_difference_eval_convolution]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hsum : (∑ i ∈ Finset.range (n+1), |(mpOrthogonal γ i).eval y * (mpOrthogonal γ (n-i)).eval x|) ≤
        ∑ _ ∈ Finset.range (n+1), ((n:ℝ)+1)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,pow_two]
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul ((mp_eval_between_zero_and_one hg hu hy hy' _).trans
        (add_le_add (Nat.cast_le.mpr hi') le_rfl))
        ((mp_eval_between_zero_and_one hg hu hx hx' _).trans (add_le_add (Nat.cast_le.mpr (Nat.sub_le n i)) le_rfl))
        (abs_nonneg _) (by positivity)
    apply hsum.trans
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
    rw [show ((n:ℝ)+1)*((n:ℝ)+1)^2=((n:ℝ)+1)^3 by ring]
    gcongr
    linarith

/-- Uniform continuity of the signed divided difference down to the node zero.
The polynomial price is uniform across all admissible excluded row counts. -/
theorem inverse_divided_difference_lipschitz {γ x y : ℝ} (hg : 0 < γ) (hu : γ ≤ 3/4)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (L : ℕ) :
    let p := differenceAt 0 (mpInversePolynomial γ L)
    |p.eval x-p.eval y| ≤ 4*((L:ℝ)+1)^5*|x-y| := by
  have hmode (j : ℕ) (hj : j ≤ L) :
      let P := differenceAt 0 (mpOrthogonal γ j)
      |P.eval x-P.eval y| ≤ 4*((L:ℝ)+1)^4*|x-y| := by
    dsimp only
    cases j with
    | zero =>
      rw [mpOrthogonal_zero,←Polynomial.C_1,differenceAt_C,eval_zero,eval_zero,sub_self,abs_zero]
      positivity
    | succ n =>
      rw [mpOrthogonal_difference_eval_convolution,mpOrthogonal_difference_eval_convolution,←Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ ∈ Finset.range (n+1), 4*(|x-y| *((L:ℝ)+1)^3) := by
          apply Finset.sum_le_sum
          intro i _
          rw [←mul_sub,abs_mul]
          have hk : ((n-i:ℕ):ℝ)+1 ≤ (L:ℝ)+1 := add_le_add (Nat.cast_le.mpr (by omega)) le_rfl
          exact mul_le_mul (mpOrthogonal_eval_zero_abs_le_four hg.le hu _)
            ((mp_difference_eval_le hg (by linarith) hx hx' hy hy' _).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 3) (abs_nonneg _)))
            (abs_nonneg _) (by norm_num)
        _ ≤ ((L:ℝ)+1)*(4*(|x-y| *((L:ℝ)+1)^3)) := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          gcongr
          exact_mod_cast (by omega : n+1 ≤ L+1)
        _ = _ := by ring
  dsimp only
  rw [mpInversePolynomial,map_sum,eval_finsetSum,eval_finsetSum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range (L+1), 4*((L:ℝ)+1)^4*|x-y| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [show (-1:ℝ[X])^j=C ((-1:ℝ)^j) by simp,differenceAt_C_mul,eval_mul,eval_mul,eval_C,eval_C,←mul_sub,abs_mul,abs_pow]
      simp only [abs_neg,abs_one,one_pow,one_mul]
      exact hmode _ (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by simp; ring

/-- At the one-third logarithmic inverse cutoff, the cost of replacing the
falling factorials by powers is uniformly of order `1/d`. -/
theorem third_log_fresh_inverse_gap :
    ∀ᶠ d : ℕ in atTop, ∀ (m h : ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ 1 → (m:ℝ)*(2/(d:ℝ)^2) ≤ 1 →
      let L := ⌈Real.log (d:ℝ)/3⌉₊
      let p := mpInversePolynomial γ L
      |freshPolynomialMultiplier p d m h -
        (differenceAt 0 p).eval (((m-h:ℕ):ℝ)*(2/(d:ℝ)^2))| ≤ 162*Real.exp 2/d := by
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/12:ℝ))).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound zero_lt_one
  filter_upwards [hlog,eventually_ge_atTop (1:ℕ)] with d hlog hd m h γ hγ hu hm
  let L := ⌈Real.log (d:ℝ)/3⌉₊
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by positivity
  have hl := Real.log_nonneg hd1
  have hceil : (L:ℝ) ≤ Real.log (d:ℝ)/3+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hlog' : Real.log (d:ℝ) ≤ (d:ℝ)^(1/12:ℝ) := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg hl,Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _),one_mul] using hlog
  have hsize : (L:ℝ)+1 ≤ 3*(d:ℝ)^(1/12:ℝ) := by
    linarith only [Real.one_le_rpow hd1 (by norm_num : 0 ≤ (1/12:ℝ)),hceil,hlog']
  have hbase : (4:ℝ) ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.add_one_le_exp 1, sq_nonneg (Real.exp 1-2)]
  have hp : (4:ℝ)^L ≤ Real.exp 2*(d:ℝ)^(2/3:ℝ) := calc
    _ ≤ (Real.exp 2)^L := pow_le_pow_left₀ (by norm_num) hbase _
    _ = Real.exp (L*2) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (2+Real.log (d:ℝ)*(2/3)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add,Real.rpow_def_of_pos hd0]
  apply (fresh_inverse_divided_difference_gap hγ hu L d m h hm).trans
  calc
    _ ≤ (3*(d:ℝ)^(1/12:ℝ))^4*(Real.exp 2*(d:ℝ)^(2/3:ℝ))*(2/(d:ℝ)^2) := by gcongr
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hd0.le]
      have hd' : (d:ℝ)^(1/12*(4:ℕ):ℝ)*(d:ℝ)^(2/3:ℝ) = d := by rw [←Real.rpow_add hd0]; norm_num
      field_simp
      norm_num at hd' ⊢
      linear_combination 162*hd'

/-- All fresh chain lengths in the original short inverse polynomial together
cost at most a cubic logarithm plus a uniform inverse-dimension error. -/
theorem third_log_fresh_inverse_multiplier :
    ∀ᶠ d : ℕ in atTop, ∀ (m h : ℕ) (γ : ℝ), 0 < γ → γ ≤ 3/4 → (m:ℝ)*(2/(d:ℝ)^2) ≤ 1 →
      let L := ⌈Real.log (d:ℝ)/3⌉₊
      |freshPolynomialMultiplier (mpInversePolynomial γ L) d m h| ≤
        4*((L:ℝ)+1)^3 + 162*Real.exp 2/d := by
  filter_upwards [third_log_fresh_inverse_gap] with d hgap m h γ hg hu hm
  let L := ⌈Real.log (d:ℝ)/3⌉₊
  let x := ((m-h:ℕ):ℝ)*(2/(d:ℝ)^2)
  let p := mpInversePolynomial γ L
  have hx : x ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m h)
    (by positivity : 0 ≤ 2/(d:ℝ)^2)).trans hm
  have htriangle : |freshPolynomialMultiplier p d m h| ≤ |(differenceAt 0 p).eval x| +
      |freshPolynomialMultiplier p d m h-(differenceAt 0 p).eval x| := by
    simpa only [show (differenceAt 0 p).eval x + (freshPolynomialMultiplier p d m h-(differenceAt 0 p).eval x) = freshPolynomialMultiplier p d m h by ring] using
      abs_add_le ((differenceAt 0 p).eval x) (freshPolynomialMultiplier p d m h-(differenceAt 0 p).eval x)
  exact htriangle.trans (add_le_add (inverse_divided_difference_between_zero_and_one hg hu (by dsimp [x]; positivity) hx L)
      (hgap m h γ hg.le (by linarith) hm))

/-- Freezing the divided-difference node at the original aspect keeps the
multiplier independent of the support of the test polynomial. Omitting
`h` rows costs only `2 h/d²` times the fifth-degree logarithmic factor. -/
theorem third_log_fresh_inverse_common_node :
    ∀ᶠ d : ℕ in atTop, ∀ (m h : ℕ) (γ : ℝ), 0 < γ → γ ≤ 3/4 → aspect d m ≤ 1 →
      let L := ⌈Real.log (d:ℝ)/3⌉₊
      let p := mpInversePolynomial γ L
      |freshPolynomialMultiplier p d m h - (differenceAt 0 p).eval (aspect d m)| ≤
        162*Real.exp 2/d + 4*((L:ℝ)+1)^5*((h:ℝ)*(2/(d:ℝ)^2)) := by
  filter_upwards [third_log_fresh_inverse_gap] with d hgap m h γ hg hu hm
  let L := ⌈Real.log (d:ℝ)/3⌉₊
  let z := 2/(d:ℝ)^2
  let x := ((m-h:ℕ):ℝ)*z
  let p := mpInversePolynomial γ L
  let Q := differenceAt 0 p
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hnode : (m:ℝ)*z = aspect d m := by dsimp [z,aspect]; ring
  have hxy : x ≤ aspect d m := (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m h) hz).trans_eq hnode
  have hdist : |x-aspect d m| ≤ (h:ℝ)*z := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,←hnode,←sub_mul]
    apply mul_le_mul_of_nonneg_right _ hz
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (by omega : m ≤ h+(m-h))
  have hg' := hgap m h γ hg.le (by linarith) (hnode.trans_le hm)
  have hlip := inverse_divided_difference_lipschitz hg hu (x:=x) (y:=aspect d m)
    (by dsimp [x]; positivity) (hxy.trans hm) (by dsimp [aspect]; positivity) hm L
  apply (abs_sub_le (freshPolynomialMultiplier p d m h) (Q.eval x) (Q.eval (aspect d m))).trans
  exact add_le_add hg' (hlip.trans (mul_le_mul_of_nonneg_left hdist (by positivity)))

/-- In a terminal polynomial integral the simple chains can be replaced by one
support-independent coefficient. The error only charges the one-edge integral
and the remaining walk polynomial contains the internal returns. -/
theorem third_log_integral_common_node :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ), 0 < aspect d m → aspect d m ≤ 3/4 →
      ∀ (S : Finset (Fin m)) (r s : Fin m), r ∈ S → s ∈ S →
      ∀ (Q : (Fin m → Fin d → ℝ) → ℝ), IsPolyFn Q →
      (∀ v w, (∀ i ∈ S, v i = w i) → Q v = Q w) →
      let γ := aspect d m
      let L := ⌈Real.log (d:ℝ)/3⌉₊
      let p := mpInversePolynomial γ L
      let edge := ∫ v, Q v * traceFreeGram v r s ∂gaussianSample d m
      |(∫ v, Q v * aeval (traceFreeGram v) p r s ∂gaussianSample d m) -
        (p.coeff 0 * (1 : Mat m) r s * (∫ v, Q v ∂gaussianSample d m) +
          (differenceAt 0 p).eval γ * edge +
          ∫ v, Q v * returningPolynomial p v S r s ∂gaussianSample d m)| ≤
        (162*Real.exp 2/d + 4*((L:ℝ)+1)^5*((S.card:ℝ)*(2/(d:ℝ)^2)))*|edge| := by
  filter_upwards [third_log_fresh_inverse_common_node,eventually_gt_atTop (0:ℕ)] with
    d hgap hd m hg hu S r s hr hs Q hQ hlocal
  intro γ L p edge
  have h := hgap m S.card γ hg hu (by linarith)
  rw [polynomial_integral_eq_contraction_add_returns hd p S r s hr hs Q hQ hlocal]
  calc
    _ = |(freshPolynomialMultiplier p d m S.card - (differenceAt 0 p).eval γ)*edge| := by
      dsimp only [edge]
      congr 1
      ring
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg edge)

end EllipsoidFitting.Roadmap.VerticalPolynomial
