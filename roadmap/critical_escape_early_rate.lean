import roadmap.critical_escape_frequency_band
import roadmap.critical_escape_early_fourth

/-! # Full-cost random escape through polynomially early locations

At early locations the four-copy trace spends different powers on the word
length and the maximum cost of a retained tree. The cubic cost moment grows
logarithmically with degree. These estimates control the original signed
collision at the calibrated tree cutoff through a polynomial number of
locations. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

private theorem early_of_cubic_bounds {ε β ρ C B : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hr : 0 < ρ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (h₁ : 11*exponent ε+19*β < 1) (h₂ : 23*exponent ε+27*β < 2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hwick : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let J := ⌊(d:ℝ)^β⌋₊
      let S := (witness hε hu).size d
      let N := 2*(J*S)+1
      16*N ≤ d → 2*recoveredProfileConstant*(N:ℝ)^8 ≤ d → ∀ n, n+1 < J →
      (∑ z : Fin 4 → Bool,∑ w : SupportedOriginalWickInput f (4*(n+2)),|collisionFourthTerm d (m d) z w|) ≤
        C*(1+thirdCostBound (degree ε d))^4*(J:ℝ)^15*((S:ℝ)+1)^11/d + B*(N:ℝ)^23/(d:ℝ)^2) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 ⌊(d:ℝ)^β⌋₊, ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ ρ) := by
  let κ := exponent ε
  let t := min (1-(11*κ+19*β)) (2-(23*κ+27*β))/100
  have ht : 0 < t := by dsimp [t,κ]; exact div_pos (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (by norm_num)
  have ht₁ : 100*t ≤ 1-(11*κ+19*β) := by dsimp [t]; linarith only [min_le_left (1-(11*κ+19*β)) (2-(23*κ+27*β))]
  have ht₂ : 100*t ≤ 2-(23*κ+27*β) := by dsimp [t]; linarith only [min_le_right (1-(11*κ+19*β)) (2-(23*κ+27*β))]
  have hk : 0 < κ := exponent_pos hu
  let α := κ+2*t
  let u := 1-(8*t+19*β+11*α)
  let v := 2-(4*β+23*(β+α))
  have hu' : 0 < u := by dsimp only [u,α]; linarith only [ht₁,ht]
  have hv : 0 < v := by dsimp only [v,α]; linarith only [ht₂,ht]
  let J := fun d : ℕ => ⌊(d:ℝ)^β⌋₊
  let S := (witness hε hu).size
  let N := fun d => 2*(J d*S d)+1
  let M := fun d => thirdCostBound (degree ε d)
  let f := retainedWith ε c S
  have hlarge := ((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 3
  have hS := calibrated_escape_schedule_bounds hε hu (show exponent ε < κ+t by dsimp only [κ]; linarith)
  have hscale : ∀ᶠ d : ℕ in atTop, (J d:ℝ) ≤ (d:ℝ)^β ∧
      (S d:ℝ)+1 ≤ (d:ℝ)^α ∧ (N d:ℝ) ≤ (d:ℝ)^(β+α) ∧ 1+M d ≤ (d:ℝ)^(2*t) := by
    filter_upwards [hlarge,hS,thirdCostBound_eventually_le_rpow hε hu ht,eventually_ge_atTop (1:ℕ)] with d hlg hs hm hd
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 := zero_lt_one.trans_le hd1
    have hJ : (J d:ℝ) ≤ (d:ℝ)^β := Nat.floor_le (by positivity)
    have hs0 : (S d:ℝ) ≤ (d:ℝ)^(κ+t) := (Nat.cast_le.mpr (le_max_left ..)).trans hs.1
    have hs1 := Real.one_le_rpow hd1 (show 0 ≤ κ+t by linarith)
    have hj1 := Real.one_le_rpow hd1 hβ
    have ht1 := Real.one_le_rpow hd1 ht.le
    change 3 ≤ (d:ℝ)^t at hlg
    have hx : (d:ℝ)^α = (d:ℝ)^(κ+t)*(d:ℝ)^t := by
      rw [←Real.rpow_add hd0]; congr 1; dsimp [α]; ring
    refine ⟨hJ,?_,?_,?_⟩
    · rw [hx]
      linarith only [hs0,hs1,mul_le_mul_of_nonneg_left hlg (Real.rpow_nonneg hd0.le (κ+t))]
    · rw [Real.rpow_add hd0,hx]
      have hjS := mul_le_mul hJ hs0 (Nat.cast_nonneg _) (Real.rpow_nonneg hd0.le _)
      have hjs1 := one_le_mul_of_one_le_of_one_le hj1 hs1
      have h3 := mul_le_mul_of_nonneg_left hlg (mul_nonneg (Real.rpow_nonneg hd0.le β) (Real.rpow_nonneg hd0.le (κ+t)))
      dsimp only [N]; push_cast
      nlinarith only [hjS,hjs1,h3]
    · rw [show 2*t=t+t by ring,Real.rpow_add hd0]
      change 1+thirdCostBound (degree ε d) ≤ _
      nlinarith only [hm,ht1,mul_le_mul_of_nonneg_right hlg (Real.rpow_nonneg hd0.le t)]
  have hsize := hscale.mono fun _ h => h.2.2.1
  have hcap := eventually_profile_cap (N:=N) (max 16 (2*recoveredProfileConstant))
    (show 8*(β+α) < 1 by dsimp only [v,α] at hv ⊢; linarith only [hv,hβ]) hsize
  have decay (a : ℝ) (ha : 0 < a) (b : ℝ) :
      Tendsto (fun d : ℕ => b*(d:ℝ)^(-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul b
  have hlim := ENNReal.tendsto_ofReal ((decay u hu' (ρ⁻¹^4*C)).add (decay v hv (ρ⁻¹^4*B)))
  simp only [add_zero,ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ => zero_le)
  filter_upwards [hcap,hscale,hwick,eventually_ge_atTop (1:ℕ)] with d hc ⟨hj,hs,hn,hm⟩ hwick hd
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hN1 : 1 ≤ (N d:ℝ) := by exact_mod_cast (show 1 ≤ N d by dsimp [N]; omega)
  have h8 : 0 ≤ (N d:ℝ)^8 := by positivity
  have hN8 : (N d:ℝ) ≤ (N d:ℝ)^8 := by simpa using pow_le_pow_right₀ hN1 (by decide : 1 ≤ 8)
  have hdN : 16*N d ≤ d := by
    exact_mod_cast ((mul_le_mul_of_nonneg_left hN8 (by norm_num : (0:ℝ)≤16)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left 16 (2*recoveredProfileConstant)) h8).trans hc))
  have hncap := (mul_le_mul_of_nonneg_right (le_max_right 16 (2*recoveredProfileConstant)) h8).trans hc
  let R := 1+M d
  have hM0 : 0 ≤ M d := by
    dsimp [M,thirdCostBound]
    have h := Real.log_nonneg (show 1 ≤ 12*(degree ε d:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) (degree ε d)])
    positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply (escape_failure_le_native (skip:=0) hr (J d) (f d)
    (show 0 ≤ C*R^4*(J d:ℝ)^15*((S d:ℝ)+1)^11/d + B*(N d:ℝ)^23/(d:ℝ)^2 by positivity)
    (fun n he => hwick hdN hncap n (Finset.mem_Ico.mp he).2)).trans
  apply ENNReal.ofReal_le_ofReal
  have hdiv (z : ℝ) : (d:ℝ)^z/d = (d:ℝ)^(z-1) := by rw [Real.rpow_sub hd0,Real.rpow_one]
  have h₁' : ρ⁻¹^4*C*(R^4*(J d:ℝ)^19*((S d:ℝ)+1)^11/(d:ℝ)) ≤ ρ⁻¹^4*C*(d:ℝ)^(-u) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ hR hm 4) (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 19)
        (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) hs 11) (by positivity) (by positivity)) hd0.le).trans_eq
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,
      ←Real.rpow_add hd0,←Real.rpow_add hd0,hdiv]
    congr 1
    dsimp [u]; ring
  have h₂' : ρ⁻¹^4*B*((J d:ℝ)^4*(N d:ℝ)^23/(d:ℝ)^2) ≤ ρ⁻¹^4*B*(d:ℝ)^(-v) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 4)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 23) (by positivity) (by positivity)) (sq_nonneg (d:ℝ))).trans_eq
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,
      ←Real.rpow_natCast (d:ℝ) 2,←Real.rpow_sub hd0]
    congr 1
    dsimp [v]; ring
  apply le_trans (le_of_eq ?_) (add_le_add h₁' h₂')
  ring

/-- Full-cost calibrated random collision, cumulatively over the positive
locations below `floor(d^β)`, at every fixed positive radius. -/
theorem calibrated_early_all_tree_escape {ε β ρ : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hr : 0 < ρ) (hβ : 0 ≤ β) (h₁ : 11*exponent ε+19*β < 1) (h₂ : 23*exponent ε+27*β < 2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 ⌊(d:ℝ)^β⌋₊, ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ ρ) := by
  let b := recoveredProfileConstant
  have hb : 0 ≤ b := by dsimp [b,recoveredProfileConstant]; positivity
  have hc := cubicDeficitConstant_nonneg
  apply early_of_cubic_bounds hε hu hr (C:=2*b^5*cubicDeficitConstant) (B:=4*b^6)
    (by positivity) (by positivity) hβ h₁ h₂
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_third_cost hε hu fam]
    with d ⟨hd,hm,hdm,hf,hs,hv,_⟩ hM
  let S := (witness hε hu).size d
  let J := ⌊(d:ℝ)^β⌋₊
  let N := 2*(J*S)+1
  let M := thirdCostBound (degree ε d)
  let f := retainedWith ε c (witness hε hu).size d
  have hM0 : 0 ≤ M := by
    dsimp [M,thirdCostBound]
    have h := Real.log_nonneg (show 1 ≤ 12*(degree ε d:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) (degree ε d)])
    positivity
  dsimp only
  intro hdim hcap n hn
  have hle : n+1 ≤ J := Nat.le_of_lt hn
  have hN := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right S hle)) 1
  have h := cubic_early_fourth_bound hd hm (hdim.trans hdm) hdim (by unfold aspect; positivity)
    (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    f hf hs hv hM0 hM hN hcap
  apply h.trans
  calc
    _ = (2*b^5*cubicDeficitConstant)*(1+M)^4*((n+1:ℕ):ℝ)^15*((S:ℝ)+1)^11/d + 4*b^6*(N:ℝ)^23/(d:ℝ)^2 := by dsimp only [b]; ring
    _ ≤ _ := by
      gcongr

/-- The internal endpoint schedule with parameter one quarter admits every
positive location exponent below `1/324` at the original tree cutoff. -/
theorem calibrated_quarter_early_escape {β ρ : ℝ} (hr : 0 < ρ) (hβ : 0 ≤ β) (hb : β < 1/324)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1:ℝ)/4 < 1/2) m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 ⌊(d:ℝ)^β⌋₊,
        ‖randomCollisionPart (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) s v‖ ≤ ρ) :=
  calibrated_early_all_tree_escape _ _ hr hβ (by unfold exponent; linarith) (by unfold exponent; linarith) fam

private theorem late_band_triangle {A : Type*} [SeminormedAddCommGroup A] (X Y Z : ℕ → A) (j J : ℕ) :
    (∑s ∈ Finset.Ico 2 J, ‖X s‖) ≤ (∑s ∈ Finset.Ico 1 j, ‖X s‖) +
      (∑s ∈ Finset.Ico 2 J, ‖X s - Y s‖) + (∑s ∈ Finset.Ico (max 2 j) J, ‖Y s - Z s‖) +
      (∑s ∈ Finset.Ico 2 J, ‖Z s‖) := by
  let I := Finset.Ico 2 J
  let E := I.filter (·< j)
  let L := I.filter (fun s => ¬s< j)
  have subearly : E ⊆ Finset.Ico 1 j := by
    intro s hs
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_Ico.mpr ⟨(by decide : 1≤2).trans (Finset.mem_Ico.mp hi).1,hj⟩
  have sublate : L ⊆ Finset.Ico (max 2 j) J := by
    intro s hs
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hs
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr ⟨max_le ha (le_of_not_gt hj), hb⟩
  have hlate : (∑s∈L, ‖X s‖) ≤ (∑s∈L, ‖X s-Y s‖) + ((∑s∈L, ‖Y s-Z s‖)+(∑s∈L, ‖Z s‖)) := by
    simp only [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ =>
      (norm_le_norm_sub_add (X s) (Y s)).trans (add_le_add (le_refl _) (norm_le_norm_sub_add (Y s) (Z s)))
  have hsub : L ⊆ I := Finset.filter_subset ..
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun s => ‖X s‖) subearly (fun _ _ _ => norm_nonneg _)
  have h₂ := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun s => ‖X s-Y s‖) hsub (fun _ _ _ => norm_nonneg _)
  have h₃ := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun s => ‖Y s-Z s‖) sublate (fun _ _ _ => norm_nonneg _)
  have h₄ := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun s => ‖Z s‖) hsub (fun _ _ _ => norm_nonneg _)
  have hsplit : (∑ s∈E, ‖X s‖) + (∑s∈L, ‖X s‖) = ∑s∈I, ‖X s‖ :=
    Finset.sum_filter_add_sum_filter_not I (·< j) _
  change (∑s∈I, ‖X s‖) ≤ (∑s∈Finset.Ico 1 j, ‖X s‖) + (∑s∈I, ‖X s-Y s‖) +
    (∑s∈Finset.Ico (max 2 j) J, ‖Y s-Z s‖) + (∑s∈I, ‖Z s‖)
  linarith only [hsplit,hlate,h₁,h₂,h₃,h₄]

/-- Inside the early degree range the remaining escape task only concerns
later locations and the count-restricted tails. Its radius is one sixteenth. -/
theorem calibrated_escape_of_late_band_remainder {ε α β : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hα : 0≤α) (hpow : 57*α<1) (hβ : 0≤β)
    (h₁ : 11*exponent ε+19*β<1) (h₂ : 23*exponent ε+27*β<2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hlate : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      let T := ⌊(d:ℝ)^α⌋₊
      (∑s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels ε d),
        ‖wordFilteredCollision f (aspect d (m d)) (escapeFrequencyBand d (degree ε d) T) s v -
          randomCollisionPart (ShortCollision.shortInput T f) s v‖) ≤ 1/16)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      (∑s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart f s v‖) ≤ 1/8) := by
  let T := fun d : ℕ => ⌊(d:ℝ)^α⌋₊
  have he := calibrated_early_all_tree_escape hε hu (by norm_num : (0:ℝ)<1/64) hβ h₁ h₂ fam
  have hs := calibrated_truncated_full_escape_at (by norm_num : (0:ℝ)<1/64) hε hu fam hα hpow
  apply ((he.and hs).and ((calibrated_escape_frequency_band_sum hε hu fam T).and hlate)).mono
  filter_upwards [eventually_ge_atTop (32:ℕ)] with d hd v hv
  let f := retainedWith ε c (witness hε hu).size d
  let X := fun s => randomCollisionPart f s v
  let Y := fun s => wordFilteredCollision f (aspect d (m d)) (escapeFrequencyBand d (degree ε d) (T d)) s v
  let Z := fun s => randomCollisionPart (ShortCollision.shortInput (T d) f) s v
  let J := levels ε d
  let j := ⌊(d:ℝ)^β⌋₊
  let I := Finset.Ico 2 J
  have early : (∑s ∈ Finset.Ico 1 j, ‖X s‖) ≤ 1/64 := hv.1.1
  have short : (∑s ∈ I, ‖Z s‖) ≤ 1/64 := hv.1.2
  have err : (∑s ∈ I, ‖X s-Y s‖) ≤ 3/(d:ℝ)^2 := hv.2.1
  have rem : (∑s ∈ Finset.Ico (max 2 j) J, ‖Y s-Z s‖) ≤ 1/16 := hv.2.2
  have hd' : (32:ℝ) ≤ d := by exact_mod_cast hd
  have herr : 3/(d:ℝ)^2 ≤ 1/32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 32) hd']
  change (∑s∈I, ‖X s‖) ≤ 1/8
  apply (late_band_triangle X Y Z j J).trans
  exact (add_le_add (add_le_add (add_le_add early (err.trans herr)) rem) short).trans_eq (by norm_num)

/-- A single later-location estimate on the quarter schedule. All degree
inequalities, the cost cutoff, and the first remaining location are fixed. -/
theorem calibrated_quarter_escape_of_late_band {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (hlate : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d
      let T := ⌊(d:ℝ)^(1/60:ℝ)⌋₊
      (∑s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^(1/400:ℝ)⌋₊) (levels (1/4) d),
        ‖wordFilteredCollision f (aspect d (m d)) (escapeFrequencyBand d (degree (1/4) d) T) s v -
          randomCollisionPart (ShortCollision.shortInput T f) s v‖) ≤ 1/16)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d
      (∑s ∈ Finset.Ico 2 (levels (1/4) d), ‖randomCollisionPart f s v‖) ≤ 1/8) :=
  calibrated_escape_of_late_band_remainder (ε:=1/4) (α:=1/60) (β:=1/400)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [exponent]) (by norm_num [exponent]) fam hlate

end EllipsoidFitting.Roadmap.ProfileEscape
