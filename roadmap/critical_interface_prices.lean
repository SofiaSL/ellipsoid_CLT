import roadmap.critical_nonback

/-! # Row and column prices for an interface of two cactus trees

At the calibrated sample size each named row buys two powers of the
per-column contraction factor. This makes the price summable over every
pair of interface counts with at least two units of weighted size.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof

private theorem finite_interface_price {A B p m x : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hp : 1 ≤ p)
    (hm : p^4/8 ≤ m) (hx : 0 ≤ x) (hprice : 8*A*x^3 ≤ B*p) (hfit : 16*B ≤ p)
    (h k : ℕ) (hw : 2 ≤ 2*h+k) :
    A^(h+k+1)*x^(3*(h+k))/(m^h*(p^2)^k) ≤ A*(16*B)^2*(1/16:ℝ)^(h+k)/p^2 := by
  let z := 16*B/p
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 < B := by linarith
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := (div_le_one hp0).2 hfit
  have hBp : 1 ≤ B*p := one_le_mul_of_one_le_of_one_le hB hp
  have hBp2 := mul_le_mul_of_nonneg_left hBp (show 0 ≤ B*p by positivity)
  have hr : A*x^3/m ≤ (1/16:ℝ)*z^2 := by
    apply (div_le_iff₀ hm0).2
    calc A*x^3 ≤ B*p/8 := by linarith only [hprice]
         _ ≤ ((1/16:ℝ)*z^2)*(p^4/8) := by
           rw [show ((1/16:ℝ)*z^2)*(p^4/8)=2*(B*p)^2 by dsimp [z]; field_simp; ring]
           nlinarith only [hBp,hBp2]
         _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have hc : A*x^3/p^2 ≤ (1/16:ℝ)*z := by
    apply (div_le_iff₀ (sq_pos_of_pos hp0)).2
    rw [show 1/16*z*p^2=B*p by dsimp [z]; field_simp]
    linarith only [hprice,hBp]
  calc _ = A*((A*x^3/m)^h*(A*x^3/p^2)^k) := by
         rw [pow_mul,pow_add,pow_add,pow_one,pow_add]
         simp only [mul_pow,div_eq_mul_inv,_root_.mul_inv_rev]
         ring
       _ ≤ A*(((1/16:ℝ)*z^2)^h*((1/16:ℝ)*z)^k) := by gcongr
       _ = A*((1/16:ℝ)^(h+k)*z^(2*h+k)) := by simp only [mul_pow,pow_add,pow_mul]; ring
       _ ≤ A*((1/16:ℝ)^(h+k)*z^2) := by
         exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz hz1 hw) (by positivity)) hA0
       _ = _ := by dsimp [z]; ring

private theorem pin_fraction {a N q : ℕ} (hN : 0 < N) (hq : 2*q ≤ N) {U : ℝ} (ha : (a:ℝ) ≤ U) :
    (a.descFactorial q:ℝ)/(N.descFactorial q:ℝ) ≤ (2*U/(N:ℝ))^q := by
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hhalf : (N:ℝ)/2 ≤ (N+1-q:ℕ) := by
    have hn : N ≤ 2*(N+1-q) := by omega
    have hh : (N:ℝ) ≤ 2*((N+1-q:ℕ):ℝ) := by exact_mod_cast hn
    linarith
  have hd : ((N:ℝ)/2)^q ≤ (N.descFactorial q:ℝ) :=
    (pow_le_pow_left₀ (by positivity) hhalf q).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial N q)
  have hn : (a.descFactorial q:ℝ) ≤ U^q :=
    (show (a.descFactorial q:ℝ) ≤ (a:ℝ)^q by exact_mod_cast Nat.descFactorial_le_pow a q).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ha _)
  calc _ ≤ (a.descFactorial q:ℝ)/((N:ℝ)/2)^q := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hd
       _ ≤ U^q/((N:ℝ)/2)^q := div_le_div_of_nonneg_right hn (by positivity)
       _ = _ := by rw [←div_pow]; congr 1; ring

/-- Even counting all names for the common pins by the unrestricted powers
of the pool sizes, two independent tree completions pay one inverse power
of the pool per shared pin. The falling factorials keep the labels distinct. -/
theorem two_tree_pin_price {S m d h k s₁ s₂ c₁ c₂ : ℕ} (hm : 0 < m) (hd : 0 < d) (hh : 2*h ≤ m) (hk : 2*k ≤ d)
    (hs₁ : s₁ ≤ 2*S+2) (hs₂ : s₂ ≤ 2*S+2) (hc₁ : c₁ ≤ 2*S+2) (hc₂ : c₂ ≤ 2*S+2) :
    (m:ℝ)^h*(d:ℝ)^k*
      ((s₁.descFactorial h:ℝ)/(m.descFactorial h:ℝ)*(c₁.descFactorial k:ℝ)/(d.descFactorial k:ℝ))*
      ((s₂.descFactorial h:ℝ)/(m.descFactorial h:ℝ)*(c₂.descFactorial k:ℝ)/(d.descFactorial k:ℝ)) ≤
    4^(h+k)*(2*(S:ℝ)+2)^(2*(h+k))/((m:ℝ)^h*(d:ℝ)^k) := by
  let U : ℝ := 2*(S:ℝ)+2
  let r (a : ℕ) := (a.descFactorial h:ℝ)/(m.descFactorial h:ℝ)
  let l (a : ℕ) := (a.descFactorial k:ℝ)/(d.descFactorial k:ℝ)
  have hr (a : ℕ) (ha : a ≤ 2*S+2) : r a ≤ (2*U/m)^h := pin_fraction hm hh (by dsimp [U]; exact_mod_cast ha)
  have hl (a : ℕ) (ha : a ≤ 2*S+2) : l a ≤ (2*U/d)^k := pin_fraction hd hk (by dsimp [U]; exact_mod_cast ha)
  have hpair (a b : ℕ) (ha : a ≤ 2*S+2) (hb : b ≤ 2*S+2) : r a*l b ≤ (2*U/m)^h*(2*U/d)^k :=
    mul_le_mul (hr a ha) (hl b hb) (by dsimp [l]; positivity) (by dsimp [U]; positivity)
  change _ ≤ 4^(h+k)*U^(2*(h+k))/((m:ℝ)^h*(d:ℝ)^k)
  rw [show (s₁.descFactorial h:ℝ)/(m.descFactorial h:ℝ)*(c₁.descFactorial k:ℝ)/(d.descFactorial k:ℝ)=r s₁*l c₁ by dsimp [r,l]; ring,
    show (s₂.descFactorial h:ℝ)/(m.descFactorial h:ℝ)*(c₂.descFactorial k:ℝ)/(d.descFactorial k:ℝ)=r s₂*l c₂ by dsimp [r,l]; ring]
  calc _ ≤ (m:ℝ)^h*(d:ℝ)^k*((2*U/m)^h*(2*U/d)^k)*((2*U/m)^h*(2*U/d)^k) := by
           apply mul_le_mul _ (hpair s₂ c₂ hs₂ hc₂) (by dsimp [r,l]; positivity) (by dsimp [U]; positivity)
           exact mul_le_mul_of_nonneg_left (hpair s₁ c₁ hs₁ hc₁) (by positivity)
       _ = ((m:ℝ)^h*(2*U/m)^h*(2*U/m)^h)*((d:ℝ)^k*(2*U/d)^k*(2*U/d)^k) := by ring
       _ = (4*U^2/m)^h*(4*U^2/d)^k := by
         have step (N : ℕ) (hN : 0 < N) (q : ℕ) :
             (N:ℝ)^q*(2*U/N)^q*(2*U/N)^q=(4*U^2/N)^q := by
           rw [←mul_pow,←mul_pow]
           congr 1
           field_simp
           ring
         rw [step m hm,step d hd]
       _ = _ := by rw [div_pow,div_pow,div_mul_div_comm,←pow_add,mul_pow,←pow_mul]

/-- Sum over the actual ordered distinct row and column pin names. The
two completion factors refer to independent trees using the same names. -/
theorem two_tree_pin_sum {S m d h k s₁ s₂ c₁ c₂ : ℕ} (hm : 0 < m) (hd : 0 < d) (hh : 2*h ≤ m) (hk : 2*k ≤ d)
    (hs₁ : s₁ ≤ 2*S+2) (hs₂ : s₂ ≤ 2*S+2) (hc₁ : c₁ ≤ 2*S+2) (hc₂ : c₂ ≤ 2*S+2) :
    (∑ _r : Fin h ↪ Fin m, ∑ _c : Fin k ↪ Fin d,
      ((s₁.descFactorial h:ℝ)/(m.descFactorial h:ℝ)*(c₁.descFactorial k:ℝ)/(d.descFactorial k:ℝ))*
      ((s₂.descFactorial h:ℝ)/(m.descFactorial h:ℝ)*(c₂.descFactorial k:ℝ)/(d.descFactorial k:ℝ))) ≤
    4^(h+k)*(2*(S:ℝ)+2)^(2*(h+k))/((m:ℝ)^h*(d:ℝ)^k) := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,nsmul_eq_mul]
  apply le_trans _ (two_tree_pin_price hm hd hh hk hs₁ hs₂ hc₁ hc₂)
  have hr : (m.descFactorial h:ℝ) ≤ (m:ℝ)^h := by exact_mod_cast Nat.descFactorial_le_pow m h
  have hc : (d.descFactorial k:ℝ) ≤ (d:ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow d k
  calc _ ≤ (m:ℝ)^h*((d:ℝ)^k*_) := by gcongr
       _ = _ := by ring

private theorem interface_schedule {ε : ℝ} (hε : 0<ε) (hu : ε < 1/2) (m sizes : ℕ → ℕ) (H : ℝ)
    (hH : 0 ≤ H) (hsize : ∀ d, (sizes d:ℝ) ≤ H*(degree ε d:ℝ))
    (hdim : ∀ᶠ d : ℕ in atTop, (d:ℝ)^2/8 ≤ m d) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ h k : ℕ, 2 ≤ 2*h+k →
      A^(h+k+1)*(2*(sizes d:ℝ)+2)^(3*(h+k))/((m d:ℝ)^h*(d:ℝ)^k) ≤ C*(1/16:ℝ)^(h+k)/d := by
  let M := 4*H+2
  let B := 1+8*A*M^3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA0 : 0 ≤ A := by linarith
  have hB : 1 ≤ B := by dsimp [B]; linarith only [mul_nonneg (by positivity : 0 ≤ 8*A) (pow_nonneg hM 3)]
  refine ⟨A*(16*B)^2,by positivity,?_⟩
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
  simpa only [he] using finite_interface_price hA hB (one_le_pow₀ (n:=3) hu1) hsample' (by positivity : (0:ℝ) ≤ 2*S+2) hscale hfit' h k hw

private theorem quarter_sum (n : ℕ) : ∑ j∈Finset.range n,(1/4:ℝ)^j ≤ 4/3 := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).sum_le_tsum
    (Finset.range n) (fun j _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)] at h
  norm_num at h ⊢
  exact h

private theorem finite_root_sum {m d S : ℕ} {A C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ h k : ℕ, 2 ≤ 2*h+k →
      A^(h+k+1)*(2*(S:ℝ)+2)^(3*(h+k))/((m:ℝ)^h*(d:ℝ)^k) ≤ C*(1/16:ℝ)^(h+k)/d) (H K : ℕ) :
    (∑ h∈Finset.range H, ∑ k∈Finset.range K, if 2 ≤ 2*h+k then
      Real.sqrt (A^(h+k+1)*(2*(S:ℝ)+2)^(3*(h+k))/((m:ℝ)^h*(d:ℝ)^k)) else 0) ≤
      (16/9:ℝ)*Real.sqrt C/Real.sqrt d := by
  let u := Real.sqrt C/Real.sqrt d
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let x : ℝ := 1/4
  have hx : 0 ≤ x := by norm_num [x]
  have hbudget (h k : ℕ) (hw : 2 ≤ 2*h+k) :
      Real.sqrt (A^(h+k+1)*(2*(S:ℝ)+2)^(3*(h+k))/((m:ℝ)^h*(d:ℝ)^k)) ≤ u*x^h*x^k := by
    apply (Real.sqrt_le_sqrt (hc h k hw)).trans_eq
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul hC,
      show (1/16:ℝ)^(h+k)=(x^(h+k))^2 by rw [←pow_mul,Nat.mul_comm,pow_mul]; dsimp [x]; norm_num,
      Real.sqrt_sq (pow_nonneg hx _),pow_add]
    dsimp [u]
    ring
  have hsum (h : ℕ) : (∑ k∈Finset.range K, if 2 ≤ 2*h+k then
      Real.sqrt (A^(h+k+1)*(2*(S:ℝ)+2)^(3*(h+k))/((m:ℝ)^h*(d:ℝ)^k)) else 0) ≤
      u*x^h*(4/3) := by
    apply (Finset.sum_le_sum (g:=fun k => u*x^h*x^k) (fun k _ => ?_)).trans
    · rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (quarter_sum K) (mul_nonneg hu (pow_nonneg hx _))
    split_ifs with hk
    · exact hbudget h k hk
    · positivity
  apply (Finset.sum_le_sum (fun h _ => hsum h)).trans
  rw [←Finset.sum_mul,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (quarter_sum H) hu) (by norm_num : (0:ℝ) ≤ 4/3)).trans_eq
    (by dsimp [u]; ring)

/-- Uniform price for every row/column overlap with at least two weighted
pins. The geometric factor makes the sum over unbounded pin counts finite. -/
theorem calibrated_interface_prices {ε : ℝ} (hε : 0<ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ h k : ℕ, 2 ≤ 2*h+k →
      A^(h+k+1)*(2*((witness hε hu).size d:ℝ)+2)^(3*(h+k))/((m d:ℝ)^h*(d:ℝ)^k) ≤
        C*(1/16:ℝ)^(h+k)/d :=
  interface_schedule hε hu m (witness hε hu).size (witnessCutoff+1) (by linarith only [witnessCutoff_pos])
    (witness_size_le hε hu) (witness_contact_sample_lower hε hu fam) A hA

/-- Sum of the square roots of all admissible entry prices. The same
constant holds for every rectangle of row and column pin counts. -/
theorem calibrated_interface_root_sum {ε : ℝ} (hε : 0<ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ H K : ℕ, let S := (witness hε hu).size d
      (∑ h∈Finset.range H, ∑ k∈Finset.range K, if 2 ≤ 2*h+k then
        Real.sqrt (A^(h+k+1)*(2*(S:ℝ)+2)^(3*(h+k))/((m d:ℝ)^h*(d:ℝ)^k)) else 0) ≤ C/Real.sqrt d := by
  obtain ⟨C,hC,h⟩ := calibrated_interface_prices hε hu fam A hA
  refine ⟨(16/9)*Real.sqrt C,by positivity,?_⟩
  exact h.mono fun d hg H K => finite_root_sum hC hg H K

end EllipsoidFitting.Roadmap.FirstFluctuation
