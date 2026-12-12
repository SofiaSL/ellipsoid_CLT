import graph.polynomial.collision.critical_fourth
import graph.polynomial.spectral_escape
import roadmap.critical_window_construction

/-! # Cumulative escape from recovered horizontal fourth moments

A fourth moment for each signed random collision gives a cumulative operator
estimate with four powers of the escape length. The word-volume and horizon
exponents remain independent until the degree specialization. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  ActualMixedCollision CorePhysical

/-- A uniform fourth trace bound on the actual signed collisions charges
four powers of the horizon for their cumulative escape budget. -/
theorem escape_failure_le_fourth {skip : ℕ} {radius : ℝ} (hr : 0 < radius) {d m : ℕ} (J : ℕ) (f : DerivationTree →₀ ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hfourth : ∀s ∈ Finset.Ico (skip+1) J,
      (∫ v : Fin m → Fin d → ℝ, let X := randomCollisionPart f s v
        ((X*X.transpose)^2).trace ∂gaussianSample d m) ≤ A) :
    gaussianSample d m {v | ¬(∑s ∈ Finset.Ico (skip+1) J, ‖randomCollisionPart f s v‖) ≤ radius} ≤
      ENNReal.ofReal (radius⁻¹^4*(J:ℝ)^4*A) := by
  let μ := gaussianSample d m
  let I := Finset.Ico (skip+1) J
  let X := fun s (v : Fin m → Fin d → ℝ) => randomCollisionPart f s v
  let T := fun s v => ((X s v * (X s v).transpose)^2).trace
  let Y := fun v => (J:ℝ)^3 * ∑ s ∈ I,T s v
  have hnorm s v : ‖X s v‖^4 ≤ T s v := norm_four_mul_le_trace_mul_transpose (X s v) (q:=1) (by decide)
  have hn s v : 0 ≤ T s v := (by positivity : 0 ≤ ‖X s v‖^4).trans (hnorm s v)
  have hi s (hs : s ∈ I) : Integrable (T s) μ := by
    have hpos := (Finset.mem_Ico.mp hs).1
    have hpoly (i j : Fin d) : IsPolyFn (fun v => X s v i j) := by
      have h₁ := randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=s-1) f false i j
      have h₂ := randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=s-1) f true i j
      simpa only [X,randomCollisionPart,Matrix.add_apply,randomCollisionLevel,Bool.false_eq_true,
        ite_false,ite_true,show s-1+1=s by omega] using h₁.add h₂
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (hpoly i k).mul (hpoly j k)
  have hc : (I.card:ℝ) ≤ J := by exact_mod_cast (show I.card ≤ J by simp [I])
  have hpoint (v) : (∑s ∈ I, ‖X s v‖)^4 ≤ Y v := by
    apply (pow_sum_le_card_mul_sum_pow (s:=I) (fun s _ => norm_nonneg (X s v)) 3).trans
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 3)
      (Finset.sum_le_sum (fun s _ => hnorm s v)) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hInt : Integrable Y μ := (integrable_finsetSum I hi).const_mul _
  have hE : (∫v,Y v ∂μ) ≤ (J:ℝ)^4*A := by
    rw [show (∫v,Y v ∂μ) = (J:ℝ)^3*(∑s ∈ I,∫v,T s v ∂μ) by
      dsimp only [Y]; rw [integral_const_mul,integral_finsetSum I hi]]
    have hu := Finset.sum_le_sum (s:=I) (fun s hs => hfourth s hs)
    simp only [Finset.sum_const,nsmul_eq_mul] at hu
    exact (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right hc hA)) (by positivity : 0 ≤ (J:ℝ)^3)).trans_eq (by ring)
  let r : ℝ := radius^4
  have hr' : 0 < r := pow_pos hr _
  apply (measure_mono (t:={v | r ≤ Y v}) ?_).trans
  · have hmark := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun v => (pow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) 4).trans (hpoint v)) hInt r
    rw [←ofReal_measureReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    have hm := (le_div_iff₀' hr').mpr (hmark.trans hE)
    exact hm.trans_eq (by dsimp only [r]; rw [div_eq_mul_inv,inv_pow]; ring)
  · intro v hv
    exact (pow_le_pow_left₀ hr.le (le_of_lt (lt_of_not_ge hv)) 4).trans (hpoint v)

/-- The signed random-sector fourth trace is bounded by the absolute sum
of its exact four-copy Wick expansion, with arbitrary retained amplitudes. -/
theorem escape_failure_le_native {skip : ℕ} {radius : ℝ} (hr : 0 < radius) {d m : ℕ} (J : ℕ) (f : DerivationTree →₀ ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hfourth : ∀n, n+1 ∈ Finset.Ico (skip+1) J →
      (∑ C : Fin 4 → Bool, ∑ W : SupportedOriginalWickInput f (4*(n+2)),
        |collisionFourthTerm d m C W|) ≤ A) :
    gaussianSample d m {v | ¬(∑s ∈ Finset.Ico (skip+1) J, ‖randomCollisionPart f s v‖) ≤ radius} ≤
      ENNReal.ofReal (radius⁻¹^4*(J:ℝ)^4*A) := by
  apply escape_failure_le_fourth (skip:=skip) hr J f hA
  intro s hs
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by have := (Finset.mem_Ico.mp hs).1; omega)
  rw [collision_fourth_eq_wick_sum]
  exact (Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun W _ => le_abs_self _).trans (hfourth n hs)

private theorem eventually_power_cap {N : ℕ → ℕ} (p : ℕ) {β : ℝ} (D : ℝ) (hβ : (p:ℝ)*β < 1)
    (hN : ∀ᶠ d : ℕ in atTop,(N d:ℝ) ≤ (d:ℝ)^β) :
    ∀ᶠ d : ℕ in atTop,D*(N d:ℝ)^p ≤ d := by
  have h := ((tendsto_rpow_atTop (show 0 < 1-(p:ℝ)*β by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop D
  filter_upwards [h,hN,eventually_ge_atTop (1:ℕ)] with d hD hn hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  change D ≤ (d:ℝ)^(1-(p:ℝ)*β) at hD
  apply (mul_le_mul hD (pow_le_pow_left₀ (Nat.cast_nonneg _) hn p)
    (by positivity) (by positivity)).trans_eq
  rw [←Real.rpow_mul_natCast hd'.le,←Real.rpow_add hd']
  convert Real.rpow_one (d:ℝ) using 2
  ring

/-- The eighth-power geometric condition holds eventually for every
volume schedule of exponent below one eighth and every fixed constant. -/
theorem eventually_profile_cap {N : ℕ → ℕ} {β : ℝ} (D : ℝ) (hβ : 8*β < 1)
    (hN : ∀ᶠ d : ℕ in atTop,(N d:ℝ) ≤ (d:ℝ)^β) :
    ∀ᶠ d : ℕ in atTop,D*(N d:ℝ)^8 ≤ d :=
  eventually_power_cap 8 D (by simpa only [Nat.cast_ofNat] using hβ) hN

/-- A horizon of exponent `α` and a word volume of exponent `β` turn
`C N^15/d` per level into a vanishing cumulative fourth-moment budget. -/
theorem escape_good_of_profile_rate {skip : ℕ} {radius : ℝ} (hr : 0 < radius) {m J N : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {α β C : ℝ}
    (hC : 0 ≤ C) (hpow : 4*α+15*β < 1)
    (hJ : ∀ᶠ d : ℕ in atTop,(J d:ℝ) ≤ (d:ℝ)^α) (hN : ∀ᶠ d : ℕ in atTop,(N d:ℝ) ≤ (d:ℝ)^β)
    (hfourth : ∀ᶠ d : ℕ in atTop,∀n, n+1 ∈ Finset.Ico (skip+1) (J d) →
      (∑ c : Fin 4 → Bool, ∑ W : SupportedOriginalWickInput (f d) (4*(n+2)),
        |collisionFourthTerm d (m d) c W|) ≤ C*(N d:ℝ)^15/d) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico (skip+1) (J d), ‖randomCollisionPart (f d) s v‖ ≤ radius) := by
  let t := 1-(4*α+15*β)
  have ht : 0 < t := sub_pos.mpr hpow
  have hlim := ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop ht).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (radius⁻¹^4*C))
  simp only [mul_zero,ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ => zero_le)
  filter_upwards [hJ,hN,hfourth,eventually_ge_atTop (1:ℕ)] with d hj hn hfourth hd
  apply (escape_failure_le_native (skip:=skip) hr (J d) (f d) (show 0 ≤ C*(N d:ℝ)^15/d by positivity) hfourth).trans
  apply ENNReal.ofReal_le_ofReal
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hprod := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 4)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 15) (by positivity) (by positivity)
  calc
    _ = (radius⁻¹^4*C)*(((J d:ℝ)^4*(N d:ℝ)^15)/d) := by ring
    _ ≤ (radius⁻¹^4*C)*((((d:ℝ)^α)^4*((d:ℝ)^β)^15)/d) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod hd'.le) (by positivity)
    _ = (radius⁻¹^4*C)*(d:ℝ)^(-t) := by
      have hdiv (u : ℝ) : (d:ℝ)^u/d=(d:ℝ)^(u-1) := by rw [Real.rpow_sub hd',Real.rpow_one]
      rw [←Real.rpow_mul_natCast hd'.le,←Real.rpow_mul_natCast hd'.le,←Real.rpow_add hd',hdiv]
      congr 2
      dsimp [t]; ring

/-- For degree-size horizons and quadratic word volumes, the cumulative
escape estimate is available whenever `34κ < 1`. The strict inequality
allows fixed constants and logarithmic length factors to be absorbed by
choosing the bounding exponent slightly above the degree exponent. -/
theorem escape_good_of_degree_rate {m J N : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {κ C : ℝ}
    (hC : 0 ≤ C) (hκ : 34*κ < 1)
    (hJ : ∀ᶠ d : ℕ in atTop,(J d:ℝ) ≤ (d:ℝ)^κ)
    (hN : ∀ᶠ d : ℕ in atTop,(N d:ℝ) ≤ (d:ℝ)^(2*κ))
    (hfourth : ∀ᶠ d : ℕ in atTop,∀n, n+1 ∈ Finset.Ico 2 (J d) →
      (∑ c : Fin 4 → Bool, ∑ W : SupportedOriginalWickInput (f d) (4*(n+2)),
        |collisionFourthTerm d (m d) c W|) ≤ C*(N d:ℝ)^15/d) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (J d), ‖randomCollisionPart (f d) s v‖ ≤ 1/8) :=
  escape_good_of_profile_rate (skip:=1) (by norm_num) f hC (by linarith : 4*κ+15*(2*κ)<1) hJ hN hfourth

/-- For the actual logarithmic escape detector, a tree-size cap and a
degree of order `d^κ` give the horizon and volume powers at every
`α > κ`. This includes the rounding in the terminal level and both extra
boundary positions in `2*S*(J+1)+1`. -/
theorem escape_schedule_bounds (K S : ℕ → ℕ) {κ α B : ℝ} (hκ : 0 ≤ κ) (hα : κ < α) (hB : 0 ≤ B)
    (hK : ∀ᶠ d : ℕ in atTop,(K d:ℝ) ≤ B*(d:ℝ)^κ)
    (hS : ∀ᶠ d : ℕ in atTop,(S d:ℝ) ≤ B*(d:ℝ)^κ) :
    ∀ᶠ d : ℕ in atTop, ((max (S d) (polynomialEscapeLength K d+1):ℕ):ℝ) ≤ (d:ℝ)^α ∧
      ((2*S d*(polynomialEscapeLength K d+1)+1:ℕ):ℝ) ≤ (d:ℝ)^(2*α) := by
  let t := (α-κ)/2
  have ht : 0 < t := by dsimp [t]; linarith
  let C := 18*(12*B+2)+1
  have he := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlog := (isLittleO_log_rpow_atTop ht).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hK,hS,he.eventually_ge_atTop C,hlog.bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℕ)] with d hk hs hC hl hd
  let x := (d:ℝ)^κ
  let y := (d:ℝ)^t
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hx : 1 ≤ x := Real.one_le_rpow hd1 hκ
  have hy : 1 ≤ y := Real.one_le_rpow hd1 ht.le
  change C ≤ y at hC
  change (K d:ℝ) ≤ B*x at hk
  change (S d:ℝ) ≤ B*x at hs
  have hlg : Real.log d ≤ y := by
    simpa only [y,Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _),one_mul] using hl
  have hlg' : Real.log ((d:ℝ)+1) ≤ 2*y := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)< d+1) (by linarith : (d:ℝ)+1 ≤ 2*d)
    rw [Real.log_mul (by norm_num) hd0.ne'] at hh
    linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hlg,hy]
  have hx0 := zero_le_one.trans hx
  have hy0 := zero_le_one.trans hy
  have hxy : 1 ≤ x*y := one_le_mul_of_one_le_of_one_le hx hy
  have hxy' : (x*y)*y = (d:ℝ)^α := by
    rw [show x*y = (d:ℝ)^(κ+t) from (Real.rpow_add hd0 ..).symm, ←Real.rpow_add hd0]
    congr 1
    dsimp [t]; ring
  have hdegree : 12*(K d:ℝ)+2 ≤ (12*B+2)*x := by linarith only [hk,hx]
  have hlen := mul_le_mul hdegree (by linarith only [hlg',hy] : 2+8*Real.log ((d:ℝ)+1) ≤ 18*y)
    (by have := Real.log_nonneg (by linarith only [hd1] : 1 ≤ (d:ℝ)+1); positivity) (by positivity)
  have hJ : (polynomialEscapeLength K d:ℝ)+1 ≤ (d:ℝ)^α := by
    rw [←hxy']
    apply (show (polynomialEscapeLength K d:ℝ)+1 ≤ C*(x*y) by
      dsimp only [C]
      nlinarith only [polynomialEscapeLength_le K d,hlen,hxy]).trans
    simpa only [mul_comm C] using mul_le_mul_of_nonneg_left hC (mul_nonneg hx0 hy0)
  have hcost : 2*(S d:ℝ)+1 ≤ (d:ℝ)^α := by
    rw [←hxy']
    have hyC : 2*B+1 ≤ y := by dsimp only [C] at hC; linarith only [hC,hB]
    calc
      _ ≤ x*(2*B+1) := by linarith only [hs,hx]
      _ ≤ x*y := mul_le_mul_of_nonneg_left hyC hx0
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hx0 hy0) hy
  refine ⟨?_,?_⟩
  · rw [Nat.cast_max,Nat.cast_add,Nat.cast_one]
    exact max_le (by linarith only [hcost,Nat.cast_nonneg (α:=ℝ) (S d)]) hJ
  have hn := mul_le_mul hcost hJ (by positivity) (Real.rpow_nonneg hd0.le α)
  push_cast
  calc
    _ ≤ (2*(S d:ℝ)+1)*((polynomialEscapeLength K d:ℝ)+1) := by
      nlinarith only [Nat.cast_nonneg (α:=ℝ) (polynomialEscapeLength K d)]
    _ ≤ _ := hn.trans_eq (by rw [←Real.rpow_add hd0]; congr 1; ring)

/-- With an exponential word tilt, the fifteenth power is paid at the scale
of the larger of the horizon and the tree cutoff. -/
theorem escape_good_of_tilted_rate_at {skip : ℕ} {radius : ℝ} (hr : 0 < radius) {m J H : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {κ C : ℝ}
    (hC : 0 ≤ C) (hκ : 19*κ < 1)
    (hJ : ∀ᶠ d : ℕ in atTop,(J d:ℝ) ≤ (d:ℝ)^κ)
    (hH : ∀ᶠ d : ℕ in atTop,(H d:ℝ) ≤ (d:ℝ)^κ)
    (hfourth : ∀ᶠ d : ℕ in atTop,∀n, n+1 ∈ Finset.Ico (skip+1) (J d) →
      (∑ c : Fin 4 → Bool, ∑ W : SupportedOriginalWickInput (f d) (4*(n+2)),
        |collisionFourthTerm d (m d) c W|) ≤ C*(H d:ℝ)^15/d) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico (skip+1) (J d), ‖randomCollisionPart (f d) s v‖ ≤ radius) :=
  escape_good_of_profile_rate (skip:=skip) hr f hC (by linarith : 4*κ+15*κ<1) hJ hH hfourth

/-- The cumulative collision budget used in the escape detector. -/
theorem escape_good_of_tilted_rate {m J H : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {κ C : ℝ}
    (hC : 0 ≤ C) (hκ : 19*κ < 1)
    (hJ : ∀ᶠ d : ℕ in atTop,(J d:ℝ) ≤ (d:ℝ)^κ)
    (hH : ∀ᶠ d : ℕ in atTop,(H d:ℝ) ≤ (d:ℝ)^κ)
    (hfourth : ∀ᶠ d : ℕ in atTop,∀n, n+1 ∈ Finset.Ico 2 (J d) →
      (∑ c : Fin 4 → Bool, ∑ W : SupportedOriginalWickInput (f d) (4*(n+2)),
        |collisionFourthTerm d (m d) c W|) ≤ C*(H d:ℝ)^15/d) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (J d), ‖randomCollisionPart (f d) s v‖ ≤ 1/8) :=
  escape_good_of_tilted_rate_at (skip:=1) (by norm_num) f hC hκ hJ hH hfourth

/-- Any fixed constant in the tilted profile cutoff is absorbed strictly
inside the nineteenth-power degree range. -/
theorem eventually_tilted_cap {H : ℕ → ℕ} {κ : ℝ} (D : ℝ) (hκ : 19*κ < 1)
    (hH : ∀ᶠ d : ℕ in atTop,(H d:ℝ) ≤ (d:ℝ)^κ) :
    ∀ᶠ d : ℕ in atTop,D*(H d:ℝ)^19 ≤ d :=
  eventually_power_cap 19 D (by simpa only [Nat.cast_ofNat] using hκ) hH

/-- Both signed witness families have subprobability tree mass and bounded second
cost moment throughout the degree range. The fourth-trace argument uses only
the upper side of the retained variance estimate. -/
theorem calibrated_profile_inputs {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ}
    {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε c (witness hε hu).size d
      0 < d ∧ d^2 ≤ 8*m d ∧ d ≤ m d ∧ (∀t∈f.support,Cactus.Proper t) ∧
        (∀t∈f.support,t.cost ≤ S) ∧ VerticalTailVariance.orderedMass (aspect d (m d)) f ≤ 1 ∧
          FiniteForcing.costMoment (aspect d (m d)) f ≤ 300000000 := by
  let P := witness hε hu
  have hdim {u : ℕ → ℕ} (ha : AdmissibleFamily 0 1 u (fun d => aspect d (u d))) :
      ∀ᶠ d : ℕ in atTop,0 < d ∧ d^2 ≤ 8*u d ∧ d ≤ u d := by
    filter_upwards [ha.aspect_range,eventually_ge_atTop (8:ℕ)] with d ha hd
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hl := (le_div_iff₀ (sq_pos_of_pos hd')).mp ha.1
    have hh : d^2 ≤ 8*u d := by exact_mod_cast (show (d:ℝ)^2 ≤ 8*u d by linarith only [hl])
    have hg := Nat.mul_le_mul_left d hd
    rw [←pow_two] at hg
    exact ⟨by omega,hh,by omega⟩
  have hM := RetainedCost.calibrated_second_cost P.toWitnessGeometry
  have hin (d u : ℕ) (b : ℕ → ℝ) (hc : b 1 = 0)
      (hv : leadingVariance (aspect d u) (retained b (degree ε d) (12*degree ε d+2) (P.size d)) ≤ 1) :
      let f := retained b (degree ε d) (12*degree ε d+2) (P.size d)
      (∀t ∈ f.support,Cactus.Proper t) ∧ (∀t ∈ f.support,t.cost ≤ P.size d) ∧
        VerticalTailVariance.orderedMass (aspect d u) f ≤ 1 := by
    rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
    exact ⟨retained_support_proper _ _ _ _ hc,retained_support_cost _ _ _ _,hv⟩
  rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · filter_upwards [hdim P.endpointPrimalAdmissible,P.eventually_primal_variance,
      P.eventually_primal_coefficients,hM] with d ⟨hd,hm,hmd⟩ hv hc hM
    obtain ⟨hf,hs,hv⟩ := hin d (P.sampleMinus d) (P.primalCoefficients d) hc.1 hv.2
    exact ⟨hd,hm,hmd,hf,hs,hv,hM.1⟩
  · filter_upwards [hdim P.endpointDualAdmissible,P.eventually_dual_variance,
      P.eventually_dual_coefficients,hM] with d ⟨hd,hm,hmd⟩ hv hc hM
    obtain ⟨hf,hs,hv⟩ := hin d (P.samplePlus d) (P.dualCoefficients d) hc.1 hv.2
    exact ⟨hd,hm,hmd,hf,hs,hv,hM.2⟩

/-- The actual calibrated tree cutoff, rounded degree, and logarithmic escape
levels obey the polynomial bounds with arbitrarily small positive slack. -/
theorem calibrated_escape_schedule_bounds {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hα : exponent ε < α) :
    ∀ᶠ d : ℕ in atTop,((max ((witness hε hu).size d) (levels ε d+1):ℕ):ℝ) ≤ (d:ℝ)^α ∧
      ((2*(witness hε hu).size d*(levels ε d+1)+1:ℕ):ℝ) ≤ (d:ℝ)^(2*α) := by
  let B := 2*(witnessCutoff+1)
  have hC := witnessCutoff_pos
  apply escape_schedule_bounds (degree ε) (witness hε hu).size (exponent_pos hu).le hα (show 0 ≤ B by dsimp [B]; positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
    apply (degree_bounds hu hd).2.trans
    exact mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith only [hC] : 2 ≤ B) (by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
    exact (witness_size_le hε hu d).trans ((mul_le_mul_of_nonneg_left (degree_bounds hu hd).2
      (by positivity : 0 ≤ witnessCutoff+1)).trans_eq (by dsimp only [B]; ring))

end EllipsoidFitting.Roadmap.ProfileEscape
