import roadmap.critical_matrix_interface_large

/-! # Rooted labels priced by the second tree cost moment -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private TreeShape fixed_tree from roadmap.critical_interface_tree_mass
open private pin_fraction from roadmap.critical_interface_prices
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
private theorem cost_pin_pair {c S m d h k : ℕ} (hc : 0< c) (hcS : c≤ S)
    (hm : 0< m) (hd : 0< d) (hr : 2*h≤ m) (hq : 2*k≤ d) (hn : 2≤ h+k) :
    ((c.descFactorial h:ℝ)/(m.descFactorial h:ℝ))*(((2*c+2).descFactorial k:ℝ)/(d.descFactorial k:ℝ))≤
      (16*2^(h+k)*(2*(S:ℝ)+2)^(h+k-2)/((m:ℝ)^h*(d:ℝ)^k))*(c:ℝ)^2 := by
  let x : ℝ := 2*c+2
  have h₁ : (c:ℝ)≤ x := by dsimp [x];linarith only [Nat.cast_nonneg (α:=ℝ) c]
  have h₂ : ((2*c+2:ℕ):ℝ)≤ x := by simp [x]
  have hl := mul_le_mul (pin_fraction hm hr h₁) (pin_fraction hd hq h₂) (by positivity) (by dsimp [x];positivity)
  have h₃ : x≤4*(c:ℝ) := by
    have h : (1:ℝ)≤ c := by exact_mod_cast hc
    dsimp only [x]
    linarith only [h]
  have h₄ : x≤2*(S:ℝ)+2 := by dsimp [x];gcongr
  have h₅ : x^(h+k)≤16*(c:ℝ)^2*(2*(S:ℝ)+2)^(h+k-2) := by
    calc x^(h+k)=x^2*x^(h+k-2) := by rw [←pow_add,show 2+(h+k-2)=h+k by omega]
         _ ≤ (4*(c:ℝ))^2*(2*(S:ℝ)+2)^(h+k-2) :=
           mul_le_mul (pow_le_pow_left₀ (by dsimp [x];positivity) h₃ _) (pow_le_pow_left₀ (by dsimp [x];positivity) h₄ _)
             (by dsimp [x];positivity) (by positivity)
         _ = _ := by ring
  apply hl.trans
  calc (2*x/m)^h*(2*x/d)^k=2^(h+k)*x^(h+k)/((m:ℝ)^h*(d:ℝ)^k) := by
         rw [div_pow,div_pow,div_mul_div_comm,mul_pow,mul_pow,pow_add,pow_add];ring
       _ ≤ 2^(h+k)*(16*(c:ℝ)^2*(2*(S:ℝ)+2)^(h+k-2))/((m:ℝ)^h*(d:ℝ)^k) :=
         div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (by positivity)) (by positivity)
       _ = _ := by ring

private theorem rooted_cost_pin_mass {d m S : ℕ} (hd : 0< d) (hm : 0< m) (f : DerivationTree →₀ ℝ)
    (hS : ∀t∈f.support,t.cost≤ S) (γ : ℝ) (hg : 0≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (e : (t : f.support) → Fin (TreeShape t.val).circles) (i : Fin d)
    (P : Finset (Fin m)) (Q : Finset (Fin d)) (hi : i∉Q)
    (hr : 2*P.card≤ m) (hq : 2*Q.card≤ d) (hn : 2≤ P.card+Q.card) :
    rootedPinMass f e i P Q≤(32*2^(P.card+Q.card)*(2*(S:ℝ)+2)^(P.card+Q.card-2)/
      ((m:ℝ)^P.card*(d:ℝ)^Q.card))*FiniteForcing.costMoment γ f := by
  have hdq : 0< d-Q.card := by omega
  have hd2 : (d:ℝ)/(d-Q.card:ℕ)≤2 := (div_le_iff₀ (Nat.cast_pos.mpr hdq : (0:ℝ)<(d-Q.card:ℕ))).2
    (by exact_mod_cast (show d≤2*(d-Q.card) by omega))
  let W : ℝ := 16*2^(P.card+Q.card)*(2*(S:ℝ)+2)^(P.card+Q.card-2)/((m:ℝ)^P.card*(d:ℝ)^Q.card)
  have ht (t : f.support) := fixed_tree hd γ hg hcal t.val (le_refl _) (f t.val) (e t) i P Q hi
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun t _ => (ht t).trans ?_)).trans_eq
  · let M (t : f.support) := γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^2
    change (∑t : f.support,2*W*M t)=_
    rw [←Finset.mul_sum,show (∑t,M t)=FiniteForcing.costMoment γ f from
      Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)]
    dsimp [W];ring
  let u : ℝ := (t.val.cost.descFactorial P.card:ℝ)/(m.descFactorial P.card:ℝ)
  let v : ℝ := ((2*t.val.cost+2).descFactorial Q.card:ℝ)/(d.descFactorial Q.card:ℝ)
  let q : ℝ := γ^t.val.cost*(f t.val)^2
  have hp : u*v≤ W*(t.val.cost:ℝ)^2 := cost_pin_pair t.val.cost_pos (hS t.val t.property) hm hd hr hq hn
  change (d:ℝ)/(d-Q.card:ℕ)*u*v*q≤2*W*(q*(t.val.cost:ℝ)^2)
  rw [mul_assoc ((d:ℝ)/(d-Q.card:ℕ))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hd2 hp (by dsimp [u,v];positivity) (by norm_num))
    (by dsimp [q];positivity)).trans_eq (by ring)

private theorem two_rooted_cost_pin_mass {d m S h k : ℕ} (hd : 0< d) (hm : 0< m) (hr : 2*h≤ m) (hq : 2*k≤ d)
    (hn : 2≤ h+k) (f : DerivationTree →₀ ℝ) (hS : ∀t∈f.support,t.cost≤ S) (γ : ℝ) (hg : 0≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (e₁ e₂ : (t : f.support) → Fin (TreeShape t.val).circles) (i j : Fin d) :
    (∑P∈(Finset.univ : Finset (Fin m)).powersetCard h,
      ∑Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ j∉Q),
        rootedPinMass f e₁ i P Q*rootedPinMass f e₂ j P Q)≤
      (32*2^(h+k)*FiniteForcing.costMoment γ f)^2*(2*(S:ℝ)+2)^(2*(h+k-2))/((m:ℝ)^h*(d:ℝ)^k) := by
  let M := FiniteForcing.costMoment γ f
  let U : ℝ := 32*2^(h+k)*(2*(S:ℝ)+2)^(h+k-2)/((m:ℝ)^h*(d:ℝ)^k)*M
  let R := (Finset.univ : Finset (Fin m)).powersetCard h
  let C := ((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ j∉Q)
  have hM : 0≤ M := Finset.sum_nonneg fun t _ => by positivity
  have hU : 0≤ U := by dsimp [U];positivity
  have bound (P : Finset (Fin m)) (hp : P∈R) (Q : Finset (Fin d)) (hq' : Q∈C)
      (e : (t : f.support) → Fin (TreeShape t.val).circles) (l : Fin d) (hl : l∉Q) :
      rootedPinMass f e l P Q≤ U := by
    obtain hp' := (Finset.mem_powersetCard.mp hp).2
    obtain hc' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq').1).2
    have hh := rooted_cost_pin_mass hd hm f hS γ hg hcal e l P Q hl (by rwa [hp']) (by rwa [hc']) (by omega)
    simpa only [hp',hc',U,M] using hh
  have cardR : (R.card:ℝ)≤(m:ℝ)^h := by
    exact_mod_cast (show R.card≤ m^h by simpa only [R,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using Nat.choose_le_pow m h)
  have cardC : (C.card:ℝ)≤(d:ℝ)^k := by
    exact_mod_cast (show C.card≤ d^k from (Finset.card_filter_le ..).trans (by
      simpa only [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using Nat.choose_le_pow d k))
  calc _ ≤ ∑_∈R,∑_∈C,U*U := Finset.sum_le_sum fun P hp => Finset.sum_le_sum fun Q hc =>
          mul_le_mul (bound P hp Q hc e₁ i (Finset.mem_filter.mp hc).2.1) (bound P hp Q hc e₂ j (Finset.mem_filter.mp hc).2.2)
            (rootedPinMass_nonneg ..) hU
       _ ≤ ((m:ℝ)^h*(d:ℝ)^k)*(U*U) := by
         simp only [Finset.sum_const,nsmul_eq_mul]
         have bound := mul_le_mul cardR cardC (Nat.cast_nonneg C.card) (pow_nonneg (Nat.cast_nonneg m) h)
         exact (mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right bound (mul_nonneg hU hU))
       _ = _ := by
         dsimp only [U,M]
         rw [show 2*(h+k-2)=(h+k-2)+(h+k-2) by omega,pow_add (2*(S:ℝ)+2)]
         field_simp [Nat.cast_ne_zero.mpr hm.ne', Nat.cast_ne_zero.mpr hd.ne']
         <;> ring

private theorem weight_five_price {A H M u x m : ℝ} (hA : 1≤ A) (hH : 1≤ H) (hM : 0≤ M)
    (hu : 1≤ u) (hx0 : 0≤ x) (hx : x≤ H*u) (hm : (u^6)^2/8≤ m) {h k : ℕ} (hw : 3*h+k=5) :
    A^(h+k+1)*x^(h+k)*((32*2^(h+k)*M)^2*x^(2*(h+k-2))/(m^h*(u^6)^k))≤
      (16^5*A^6*(32*2^5*M)^2*H^11+16^3*A^4*8*(32*2^3*M)^2*H^5)*(1/16:ℝ)^(h+k)/(u^6)^3 := by
  have hu0 : 0< u := by linarith
  have hA0 : 0≤ A := by linarith
  have hH0 : 0≤ H := by linarith
  have hm0 : 0< m := lt_of_lt_of_le (by positivity) hm
  have short : x^5≤ H^5*u^6 :=
    (pow_le_pow_left₀ hx0 hx 5).trans (by rw [mul_pow];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide : 5≤6)) (pow_nonneg hH0 _))
  have long : x^11≤ H^11*(u^6)^2 :=
    (pow_le_pow_left₀ hx0 hx 11).trans (by rw [mul_pow,←pow_mul];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide : 11≤6*2)) (pow_nonneg hH0 _))
  let B := A^6*(32*2^5*M)^2
  let D := A^4*(32*2^3*M)^2
  have B0 : 0≤ B := mul_nonneg (pow_nonneg hA0 _) (sq_nonneg _)
  have D0 : 0≤ D := mul_nonneg (pow_nonneg hA0 _) (sq_nonneg _)
  let V := 16^5*B*H^11 + 16^3*8*D*H^5
  have cases : h=0 ∧ k=5 ∨ h=1 ∧ k=2 := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · calc
      _ = B*x^11/(u^6)^5 := by dsimp only [B];ring
      _ ≤ B*H^11/(u^6)^3 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left long B0) (by positivity : 0≤(u^6)^3)).trans_eq (by ring)
      _ ≤ V*(1/16:ℝ)^5/(u^6)^3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have rest : 0≤ D*H^5 := mul_nonneg D0 (pow_nonneg hH0 _)
        dsimp only [V];nlinarith only [rest]
      _ = _ := by dsimp only [V,B,D];ring
  · calc
      _ = D*x^5/(m*(u^6)^2) := by dsimp only [D];ring
      _ ≤ 8*D*H^5/(u^6)^3 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have pre := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left short D0) (by positivity : 0≤(u^6)^3)
        have mul : (u^6)^2≤8*m := by linarith only [hm]
        have step := mul_le_mul_of_nonneg_left mul (show 0≤ D*H^5*(u^6)^2 from mul_nonneg (mul_nonneg D0 (pow_nonneg hH0 _)) (sq_nonneg _))
        exact pre.trans (by linear_combination step)
      _ ≤ V*(1/16:ℝ)^3/(u^6)^3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have rest : 0≤ B*H^11 := mul_nonneg B0 (pow_nonneg hH0 _)
        dsimp only [V];nlinarith only [rest]
      _ = _ := by dsimp only [V,B,D];ring

/-- The native second cost moment pays for the two smallest interfaces of
weighted size five: five columns, or one row and two columns. -/
private theorem calibrated_weight_five_mass {ε : ℝ} (hε : 0< ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (A : ℝ) (hA : 1≤ A) :
    ∃C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀h k : ℕ,3*h+k=5 → ∀(e₁ e₂ : (t : f.support) → Fin (TreeShape t.val).circles) (i j : Fin d),
      A^(h+k+1)*(2*(S:ℝ)+2)^(h+k)*(∑P∈(Finset.univ : Finset (Fin (m d))).powersetCard h,
        ∑Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ j∉Q),
        rootedPinMass f e₁ i P Q*rootedPinMass f e₂ j P Q)≤ C*(1/16:ℝ)^(h+k)/(d:ℝ)^3 := by
  let H := 4*(witnessCutoff+1)+2
  let M : ℝ := 300000000
  have hh : 1≤ H := by dsimp [H];linarith only [witnessCutoff_pos]
  have hh0 : 0≤ H := by linarith
  have hm0 : 0≤ M := by norm_num [M]
  have ha0 : 0≤ A := by linarith
  refine ⟨16^5*A^6*(32*2^5*M)^2*H^11+16^3*A^4*8*(32*2^3*M)^2*H^5,by positivity,?_⟩
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,witness_contact_sample_lower hε hu fam,eventually_ge_atTop (10:ℕ)]
    with d ⟨hd,hdm,_,_,_,mom⟩ sample hd10 S f h k hw e₁ e₂ i j
  let u := (d:ℝ)^(1/6:ℝ)
  let γ := aspect d (m d)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hu1 : 1≤ u := Real.one_le_rpow hd1 (by norm_num)
  have eq : u^6=(d:ℝ) := by dsimp [u];rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _),show (1/6:ℝ)*(6:ℕ)=1 by norm_num,Real.rpow_one]
  have hS : (S:ℝ)≤(witnessCutoff+1)*(2*u) := (witness_size_le hε hu d).trans
    (mul_le_mul_of_nonneg_left ((degree_bounds hu hd).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (show exponent ε≤1/6 by unfold exponent;linarith)) (by norm_num)))
        (by linarith only [witnessCutoff_pos]))
  have hx : 2*(S:ℝ)+2≤ H*u := by dsimp [H];nlinarith only [hS,hu1]
  have price := weight_five_price hA hh hm0 hu1 (by positivity : 0≤2*(S:ℝ)+2) hx (by simpa only [eq] using sample) hw
  rw [eq] at price
  have hg : 0≤ γ := by dsimp [γ,aspect];positivity
  have mass := two_rooted_cost_pin_mass hd (hd.trans_le hdm) (by omega : 2*h≤ m d) (by omega : 2*k≤ d) (by omega : 2≤ h+k)
    f (fun _ ht => retained_support_cost _ _ _ _ _ ht) γ hg (by dsimp [γ,aspect];ring) e₁ e₂ i j
  apply (mul_le_mul_of_nonneg_left mass (by positivity : 0≤ A^(h+k+1)*(2*(S:ℝ)+2)^(h+k))).trans
  apply le_trans _ price
  change FiniteForcing.costMoment γ f≤ M at mom
  have pos : 0≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg (fun t _ => by positivity)
  gcongr

theorem calibrated_third_rooted_pin_mass {ε : ℝ} (hε : 0< ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (A : ℝ) (hA : 1≤ A) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀h k : ℕ,5≤3*h+k → ∀(e₁ e₂ : (t : f.support) → Fin (TreeShape t.val).circles) (i j : Fin d),
      A^(h+k+1)*(2*(S:ℝ)+2)^(h+k)*(∑P∈(Finset.univ : Finset (Fin (m d))).powersetCard h,
        ∑Q∈((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun Q => i∉Q ∧ j∉Q),
        rootedPinMass f e₁ i P Q*rootedPinMass f e₂ j P Q)≤ C*(1/16:ℝ)^(h+k)/(d:ℝ)^3 := by
  obtain ⟨C,hC,H⟩ := calibrated_weighted_rooted_pin_mass_at_order hε hu hs fam A hA 3
  obtain ⟨D,hD,G⟩ := calibrated_weight_five_mass hε hu hs fam A hA
  refine ⟨max C D,le_trans hC (le_max_left ..),?_⟩
  filter_upwards [H,G] with d many few S f h k hsum e₁ e₂ i j
  by_cases eq : 3*h+k=5
  · exact (few h k eq e₁ e₂ i j).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity))
  · exact (many h k (by omega) e₁ e₂ i j).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) (by positivity))

end EllipsoidFitting.Roadmap.FirstFluctuation
