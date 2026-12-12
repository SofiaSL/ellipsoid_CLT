import roadmap.critical_nonback

/-! # Matrix-entry prices for large physical interfaces

At the critical tree cutoff, every shared row saves three half-powers
of the dimension and each additional shared column saves one. Six such
half-powers suffice for the squared Frobenius bound after summing over
the two exterior coordinates. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof

private theorem finite_interface_price_at_order {A B p m x : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hp : 1 ≤ p)
    (hm : p^4/8 ≤ m) (hx : 0 ≤ x) (hprice : 8*A*x^3 ≤ B*p) (hfit : 16*B ≤ p)
    (r h k : ℕ) (hw : 2*r ≤ 3*h+k) :
    A^(h+k+1)*x^(3*(h+k))/(m^h*(p^2)^k) ≤ A*(16*B)^(2*r)*(1/16:ℝ)^(h+k)/(p^2)^r := by
  let z := 16*B/p
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 < B := by linarith
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := (div_le_one hp0).2 hfit
  have hBp : 1 ≤ B*p := one_le_mul_of_one_le_of_one_le hB hp
  have hBp2 := mul_le_mul_of_nonneg_left hBp (show 0 ≤ B*p by positivity)
  have hr : A*x^3/m ≤ (1/16:ℝ)*z^3 := by
    apply (div_le_iff₀ hm0).2
    have hBc : B≤ B^3 := by
      calc B=B*1 := (mul_one _).symm
           _≤ B*B^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hB) hB0.le
           _=B^3 := by ring
    calc A*x^3 ≤ B*p/8 := by linarith only [hprice]
         _ ≤ ((1/16:ℝ)*z^3)*(p^4/8) := by
           rw [show ((1/16:ℝ)*z^3)*(p^4/8)=32*B^3*p by dsimp [z];field_simp;ring]
           linarith only [mul_le_mul_of_nonneg_right hBc hp0.le,mul_nonneg hB0.le hp0.le]
         _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have hc : A*x^3/p^2 ≤ (1/16:ℝ)*z := by
    apply (div_le_iff₀ (sq_pos_of_pos hp0)).2
    rw [show 1/16*z*p^2=B*p by dsimp [z]; field_simp]
    linarith only [hprice,hBp]
  calc _ = A*((A*x^3/m)^h*(A*x^3/p^2)^k) := by
         rw [pow_mul,pow_add,pow_add,pow_one,pow_add]
         simp only [mul_pow,div_eq_mul_inv,_root_.mul_inv_rev]
         ring
       _ ≤ A*(((1/16:ℝ)*z^3)^h*((1/16:ℝ)*z)^k) := by gcongr
       _ = A*((1/16:ℝ)^(h+k)*z^(3*h+k)) := by simp only [mul_pow,pow_add,pow_mul]; ring
       _ ≤ A*((1/16:ℝ)^(h+k)*z^(2*r)) := by
         exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz hz1 hw) (by positivity)) hA0
       _ = A*(16*B)^(2*r)*(1/16:ℝ)^(h+k)/(p^2)^r := by
           rw [show z^(2*r)=(16*B)^(2*r)/(p^2)^r by dsimp [z];rw [div_pow,pow_mul p 2 r]]
           ring

private theorem interface_schedule_at_order {ε : ℝ} (hε : 0< ε) (hu : ε < 1/2) (m sizes : ℕ → ℕ) (H : ℝ)
    (hH : 0 ≤ H) (hsize : ∀ d, (sizes d:ℝ) ≤ H*(degree ε d:ℝ))
    (hdim : ∀ᶠ d : ℕ in atTop, (d:ℝ)^2/8 ≤ m d) (A : ℝ) (hA : 1 ≤ A) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ h k : ℕ, 2*r ≤ 3*h+k →
      A^(h+k+1)*(2*(sizes d:ℝ)+2)^(3*(h+k))/((m d:ℝ)^h*(d:ℝ)^k) ≤ C*(1/16:ℝ)^(h+k)/(d:ℝ)^r := by
  let M := 4*H+2
  let B := 1+8*A*M^3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA0 : 0 ≤ A := by linarith
  have hB : 1 ≤ B := by dsimp [B]; linarith only [mul_nonneg (by positivity : 0 ≤ 8*A) (pow_nonneg hM 3)]
  refine ⟨A*(16*B)^(2*r),by positivity,?_⟩
  have hgrow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hdim,eventually_ge_atTop (1:ℕ),hgrow.eventually_ge_atTop (16*B)]
    with d hsample hd hfit h k hw
  let u := (d:ℝ)^(1/6:ℝ)
  let S := sizes d
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hu1 : 1 ≤ u := Real.one_le_rpow hd1 (by norm_num)
  have he : (u^3)^2=(d:ℝ) := by
    rw [←pow_mul,show 3*2=6 by decide]
    dsimp [u]
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d),show (1/6:ℝ)*(6:ℕ)=1 by norm_num,Real.rpow_one]
  have hs : (S:ℝ) ≤ H*(2*u) := (hsize d).trans (mul_le_mul_of_nonneg_left
    ((degree_bounds hu hd).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1
      (show exponent ε ≤ 1/6 by unfold exponent; linarith)) (by norm_num))) hH)
  have hdiam : 2*(S:ℝ)+2 ≤ M*u := by dsimp [M]; nlinarith only [hs,hu1]
  have hscale : 8*A*(2*(S:ℝ)+2)^3 ≤ B*u^3 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiam 3) (by positivity : 0 ≤ 8*A)
    rw [mul_pow] at hh
    dsimp [B]
    nlinarith only [hh,pow_nonneg (show 0 ≤ u by linarith) 3]
  have hfit' : 16*B ≤ u^3 := by
    dsimp [u]
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d),show (1/6:ℝ)*(3:ℕ)=1/2 by norm_num]
    exact hfit
  have hsample' : (u^3)^4/8 ≤ m d := by
    rw [show (u^3)^4=((u^3)^2)^2 by ring,he]
    exact hsample
  simpa only [he] using finite_interface_price_at_order hA hB (one_le_pow₀ (n:=3) hu1) hsample' (by positivity : (0:ℝ) ≤ 2*S+2) hscale hfit' r h k hw


theorem calibrated_interface_prices_at_order {ε : ℝ} (hε : 0< ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (A : ℝ) (hA : 1 ≤ A) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ h k : ℕ, 2*r ≤ 3*h+k →
      A^(h+k+1)*(2*((witness hε hu).size d:ℝ)+2)^(3*(h+k))/((m d:ℝ)^h*(d:ℝ)^k) ≤
        C*(1/16:ℝ)^(h+k)/(d:ℝ)^r :=
  interface_schedule_at_order hε hu m (witness hε hu).size (witnessCutoff+1) (by linarith only [witnessCutoff_pos])
    (witness_size_le hε hu) (witness_contact_sample_lower hε hu fam) A hA r

theorem calibrated_matrix_interface_prices {ε : ℝ} (hε : 0< ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ h k : ℕ, 6 ≤ 3*h+k →
      A^(h+k+1)*(2*((witness hε hu).size d:ℝ)+2)^(3*(h+k))/((m d:ℝ)^h*(d:ℝ)^k) ≤
        C*(1/16:ℝ)^(h+k)/(d:ℝ)^3 :=
  calibrated_interface_prices_at_order hε hu fam A hA 3


end EllipsoidFitting.Roadmap.FirstFluctuation
