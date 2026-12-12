import roadmap.critical_stem_coefficients
import roadmap.finite_forcing_energy
import graph.polynomial.spectral_escape

/-! # Finite-label loss in horizontal backtracking

Extending a fixed labeling charges only pairs that involve a new label.
Averaging the resulting linear dependence on the old tail against the
retained tree law keeps its second moment independent of the cutoff.
-/
open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.Backtrack
open EllipsoidFitting.Graph Graph.HorizontalJoin Graph.ProperRecursion Quantitative
  Graph.OriginalEstimatesProof Graph.BipartiteShape

/-- For b new labels and a labels already occupied, only b(a+b) possible
coincidences enter the union bound. -/
theorem extension_loss {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    1-finiteExtensionRatio n a b ≤ (b:ℝ)*(a+b)/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  induction b with
  | zero => simp [finiteExtensionRatio]
  | succ b ih =>
    by_cases hab : a+b ≤ n
    · have he : finiteExtensionRatio n a (b+1) = finiteExtensionRatio n a b *
          (1-((a:ℝ)+b)/n) := by
        simp only [finiteExtensionRatio,Nat.descFactorial_succ,Nat.cast_mul,
          Nat.cast_sub (show b ≤ n-a by omega),Nat.cast_sub (show a ≤ n by omega),pow_succ]
        field_simp
        ring
      rw [he]
      have h := mul_le_mul_of_nonneg_right (finiteExtensionRatio_le_one hn a b)
        (show 0 ≤ ((a:ℝ)+b)/n by positivity)
      have hid : 1-finiteExtensionRatio n a b*(1-((a:ℝ)+b)/n) =
          (1-finiteExtensionRatio n a b)+finiteExtensionRatio n a b*(((a:ℝ)+b)/n) := by ring
      rw [hid]
      apply (add_le_add ih h).trans
      rw [one_mul,←add_div,div_le_div_iff_of_pos_right hn']
      push_cast
      nlinarith only [Nat.cast_nonneg (α:=ℝ) b]
    · have ha : (n:ℝ) ≤ (a:ℝ)+(b+1) := by exact_mod_cast (show n ≤ a+(b+1) by omega)
      have hb : (1:ℝ) ≤ (b+1:ℕ) := by exact_mod_cast Nat.succ_pos b
      have hb' : 0 ≤ (a:ℝ)+(b+1:ℕ) := by positivity
      apply (sub_le_self _ (finiteExtensionRatio_nonneg ..)).trans
      apply (le_div_iff₀ hn').mpr
      push_cast at *
      nlinarith only [ha,mul_le_mul_of_nonneg_right hb hb']

/-- The signed, calibrated extension coefficient has loss linear in the
old square and circle counts, uniformly in the size cutoff. -/
theorem coefficient_loss {d m : ℕ} (hd : 0 < d) (hdm : d ≤ m) {γ : ℝ} (hg : 0 ≤ γ)
    (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1 = 0) (a c : ℕ) :
    let f := retained b L D S
    let cov := weightedCovariance γ f (fun C =>
      finiteExtensionRatio m a (graphClassCost C) * finiteExtensionRatio d c (2*graphClassCost C))
    1-1/(d:ℝ) ≤ leadingVariance γ f → leadingVariance γ f ≤ 1 →
      |cov-1| ≤ (1+((a:ℝ)+2*c+5)*FiniteForcing.costMoment γ f)/d := by
  intro f cov hv hu
  let q := fun t : DerivationTree => γ^t.cost*(f t)^2
  let r := fun t : DerivationTree => finiteExtensionRatio m a t.cost * finiteExtensionRatio d c (2*t.cost)
  have hq (t) : 0 ≤ q t := by dsimp [q]; positivity
  have hm := hd.trans_le hdm
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  have hdm' : (d:ℝ) ≤ m := by exact_mod_cast hdm
  have hr (t : DerivationTree) : 0 ≤ 1-r t ∧
      1-r t ≤ (((a:ℝ)+2*c+5)/d)*(t.cost:ℝ)^2 := by
    let x := finiteExtensionRatio m a t.cost
    let y := finiteExtensionRatio d c (2*t.cost)
    have hx : 0 ≤ 1-x := sub_nonneg.mpr (finiteExtensionRatio_le_one hm _ _)
    have hy : 0 ≤ 1-y := sub_nonneg.mpr (finiteExtensionRatio_le_one hd _ _)
    have hx' : 1-x ≤ (t.cost:ℝ)*(a+t.cost)/d :=
      (extension_loss hm a t.cost).trans (div_le_div_of_nonneg_left (by positivity) hd' hdm')
    have hy' := extension_loss hd c (2*t.cost)
    change 1-y ≤ _ at hy'
    have hcost : (1:ℝ) ≤ t.cost := by exact_mod_cast t.cost_pos
    have hs : (t.cost:ℝ) ≤ (t.cost:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α:=ℝ) t.cost)]
    change 0 ≤ 1-x*y ∧ 1-x*y ≤ _
    refine ⟨by nlinarith only [hx,mul_nonneg (finiteExtensionRatio_nonneg m a t.cost) hy], ?_⟩
    apply (show 1-x*y ≤ (1-x)+(1-y) by nlinarith only [mul_nonneg hx hy]).trans ((add_le_add hx' hy').trans ?_)
    rw [←add_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd']
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (a:ℝ)+2*c by positivity)]
  have hV : leadingVariance γ f = ∑ t ∈ f.support, q t := retained_leadingVariance_eq b L D S hb γ
  have he : cov = ∑ t ∈ f.support, q t * r t := retained_covariance γ b L D S hb _
  have hp : leadingVariance γ f - cov = ∑ t ∈ f.support, q t*(1-r t) := by
    rw [he,hV]; simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  have hpos : 0 ≤ leadingVariance γ f-cov := hp ▸ Finset.sum_nonneg fun t _ => mul_nonneg (hq t) (hr t).1
  have hle : leadingVariance γ f-cov ≤ (((a:ℝ)+2*c+5)/d)*FiniteForcing.costMoment γ f := by
    rw [hp,FiniteForcing.costMoment,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    exact (mul_le_mul_of_nonneg_left (hr t).2 (hq t)).trans_eq (by dsimp only [q]; ring)
  rw [abs_of_nonpos (by linarith only [hpos,hu]),add_div]
  rw [div_mul_eq_mul_div] at hle
  linarith only [hv,hle]


/-- At every positive location the complete backtrack correction has squared
Frobenius energy O(s²/d) when the second retained child cost is bounded. -/
theorem level_energy {d m : ℕ} (hd : 0 < d) (hdm : d ≤ m) {γ : ℝ} (hg : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1 = 0)
    {M : ℝ} {s : ℕ} (hs : 0 < s) :
    let f := retained b L D S
    1-1/(d:ℝ) ≤ leadingVariance γ f → leadingVariance γ f ≤ 1 →
    FiniteForcing.costMoment γ f ≤ M →
    (∫ v : Fin m → Fin d → ℝ, (backtrackNormCorrection f s v ^ 2).trace ∂gaussianSample d m) ≤
      (2*(1+12*M)^2*(1+M))*(s:ℝ)^2/d := by
  intro f hv hu hM
  have hm := hd.trans_le hdm
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hM0 : 0 ≤ M := (Finset.sum_nonneg (fun t _ => by positivity) :
    0 ≤ ∑ t ∈ f.support, γ^t.cost * (f t)^2 * (t.cost:ℝ)^2).trans hM
  have hcoef (a c : ℕ) := coefficient_loss hd hdm hg b L D S hb a c hv hu
  cases s with
  | zero => omega
  | succ j =>
    by_cases hj : j=0
    · subst j
      have hw := hcoef 0 1
      change |normTerminalCoefficient γ f d m-1| ≤ _ at hw
      have hw' : |normTerminalCoefficient γ f d m-1| ≤ (1+12*M)/d := by
        refine hw.trans (div_le_div_of_nonneg_right ?_ hd'.le)
        norm_num
        linarith only [hM,hM0]
      have hh := pow_le_pow_left₀ (abs_nonneg _) hw' 2
      rw [sq_abs] at hh
      simp only [backtrackNormCorrection_one_eq_scalar hd hm hcal,smul_pow,Matrix.trace_smul,
        one_pow,Matrix.trace_one,Fintype.card_fin,smul_eq_mul,integral_const,probReal_univ,one_mul,Nat.zero_add,Nat.cast_one,one_pow,mul_one]
      apply (mul_le_mul_of_nonneg_right hh hd'.le).trans
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg (1+12*M)) hM0,sq_nonneg (1+12*M)]
    · have hj' : 0 < j := Nat.pos_of_ne_zero hj
      let w := fun t => normTailCoefficient γ f t d m - 1
      let F := fun a : Fin j → f.support => FramedShape.chain (List.ofFn (fun i => Cactus.encode (a i).val))
      let k := fun a : Fin j → f.support => ∑ i, (a i).val.cost
      let q := fun t : f.support => γ^t.val.cost*(f t.val)^2
      let A := (1+12*M)/d
      have hw (a : Fin j → f.support) : |w (F a)| ≤ A*(k a:ℝ) := by
        obtain ⟨_,_,_,hsa,hca⟩ := TerminalChain.word_fourier_geometry hj' a
        change (F a).toShape.squares = k a at hsa
        change (F a).toShape.circles = 2*k a+1 at hca
        have hh := hcoef (F a).toShape.squares (F a).toShape.circles
        change |w (F a)| ≤ _ at hh
        rw [hsa,hca] at hh
        have ht : 1 ≤ k a := (a ⟨0,hj'⟩).val.cost_pos.trans_le
          (Finset.single_le_sum (f:=fun i => (a i).val.cost) (by simp) (Finset.mem_univ _))
        have ht' : (1:ℝ) ≤ k a := by exact_mod_cast ht
        apply hh.trans
        dsimp only [A]
        rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd']
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hM (show 0 ≤ (k a:ℝ)+2*(2*(k a:ℝ)+1)+5 by positivity),
          mul_le_mul_of_nonneg_right ht' hM0,ht']
      have hq (t) : 0 ≤ q t := by dsimp [q]; positivity
      have hmass : ∑ t : f.support, q t = leadingVariance γ f := by
        rw [retained_leadingVariance_eq b L D S hb γ]
        exact Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
      have hcost := FiniteForcing.word_cost_energy j q (fun t => (t.val.cost:ℝ)) hq (hmass.le.trans hu)
      have hcost' : ∑ t : f.support, q t*(t.val.cost:ℝ)^2 = FiniteForcing.costMoment γ f :=
        Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
      rw [hcost'] at hcost
      let coeff := fun a : Fin j → f.support => (∏ i, f (a i).val) * w (F a)
      have hsec := TerminalChain.arbitrary_word_second_moment hd hg hcal.le f
        (retained_support_proper b L D S hb) hj' coeff
      have hsum : (∑ a : Fin j → f.support, (coeff a)^2*(2*γ^(k a))) ≤
          (2*A^2)*((j:ℝ)^2*M) := by
        calc
          _ ≤ ∑ a : Fin j → f.support, (2*A^2)*((∏ i, q (a i))*(k a:ℝ)^2) := by
            apply Finset.sum_le_sum
            intro a _
            have hh := pow_le_pow_left₀ (abs_nonneg _) (hw a) 2
            rw [sq_abs,mul_pow] at hh
            simp only [coeff,q,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow,k,mul_pow]
            have hg' : 0 ≤ (∏ i, f (a i).val)^2 * (2*γ^(∑ i, (a i).val.cost)) := by positivity
            dsimp only [k] at hh
            nlinarith only [mul_le_mul_of_nonneg_left hh hg']
          _ ≤ _ := by
            rw [←Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa only [k,Nat.cast_sum] using hcost.trans (mul_le_mul_of_nonneg_left hM (sq_nonneg _))
      have hsum' := (div_le_iff₀ hd').mp (hsec.trans hsum)
      let B := fun v : Fin m → Fin d → ℝ => backtrackNormCorrection f (j+1) v
      have ha (v) : B v = weightedHorizontalWord f w j v := by
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        dsimp [B]
        rw [backtrackNormCorrection_firstTail hd hm hcal,weightedHorizontalWord_eq_sum]
      have htrace (v) : ((B v)^2).trace = ∑ i, ∑ k, (B v i k)^2 := by
        have hh := backtrackNormCorrection_isSymm hd hm hcal f (Nat.succ_pos j) v
        change (B v).IsSymm at hh
        simp only [pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [hh.apply k i]
      have hi (i k : Fin d) : Integrable (fun v => (B v i k)^2) (gaussianSample d m) :=
        ((backtrackNormCorrection_isPolyFn hd hm hcal f (Nat.succ_pos j) i k).pow 2).integrable
      change (∫ v, ((B v)^2).trace ∂gaussianSample d m) ≤ _
      simp_rw [htrace]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hi i k))]
      simp_rw [integral_finsetSum _ (fun k _ => hi _ k),ha,weightedHorizontalWord_eq_sum,
        Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      apply hsum'.trans
      dsimp only [A]
      push_cast
      field_simp
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2)
        (sq_nonneg _) (by linarith)

end EllipsoidFitting.Roadmap.Backtrack
