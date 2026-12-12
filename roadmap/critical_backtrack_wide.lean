import roadmap.near_optimal_window

/-! # Finite-label backtracking on arbitrary normalized families

The second moment of a tree's cost is at most the square of its cutoff
under the retained squared coefficient measure. For `3/8 ≤ ε < 1/2`,
the corresponding second-moment bound suffices at every escape level.
-/

open MeasureTheory Matrix Filter Topology
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.Backtrack
open Quantitative EllipsoidFitting.Graph HorizontalJoin ProperRecursion OriginalEstimatesProof

private theorem cutoff_moment {γ : ℝ} (hg : 0≤γ) (b : ℕ→ℝ) (L D S : ℕ) (hb : b 1=0)
    (hv : leadingVariance γ (retained b L D S)≤1) :
    FiniteForcing.costMoment γ (retained b L D S) ≤ (S:ℝ)^2 := by
  let f := retained b L D S
  have hmass := (retained_leadingVariance_eq b L D S hb γ).symm.le.trans hv
  change ∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)^2 ≤ _
  calc _ ≤ ∑ t ∈ f.support, γ^t.cost*(f t)^2*(S:ℝ)^2 := by
            apply Finset.sum_le_sum
            intro t ht
            have h : (t.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost b L D S t ht
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2) (by positivity)
       _ ≤ _ := by
            rw [←Finset.sum_mul]
            exact (mul_le_mul_of_nonneg_right hmass (sq_nonneg _)).trans_eq (one_mul _)

private theorem finite_cutoff_tail {d m : ℕ} (hd : 0< d) (hm : d≤ m) (b : ℕ→ℝ)
    (L D S J : ℕ) (hb : b 1=0)
    (hv : 1-1/(d:ℝ) ≤ leadingVariance (aspect d m) (retained b L D S) ∧
      leadingVariance (aspect d m) (retained b L D S)≤1) {r : ℝ} (hr : 0< r) :
    gaussianSample d m {v | ∃ s ∈ Finset.Ico 1 J, r < ‖backtrackNormCorrection (retained b L D S) s v‖} ≤
      ENNReal.ofReal (2*(1+12*(S:ℝ)^2)^2*(1+(S:ℝ)^2)*(J:ℝ)^3/((d:ℝ)*r^2)) := by
  let I := Finset.Ico 1 J
  let f := retained b L D S
  let B := fun s (v : Fin m → Fin d → ℝ) => backtrackNormCorrection f s v
  let E := fun s => {v | r < ‖B s v‖}
  let A : ℝ := 2*(1+12*(S:ℝ)^2)^2*(1+(S:ℝ)^2)
  have hA : 0≤ A := by dsimp [A]; positivity
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hcal : (m:ℝ)/(d:ℝ)^2=aspect d m/2 := by unfold aspect; ring
  have hγ : 0≤ aspect d m := by unfold aspect; positivity
  have hs (s : ℕ) (hsi : s∈I) : gaussianSample d m (E s) ≤ ENNReal.ofReal (A*(J:ℝ)^2/d/r^2) := by
    have hs0 := (Finset.mem_Ico.mp hsi).1
    have hi := (IsPolyFn.trace_pow (backtrackNormCorrection_isPolyFn hd (hd.trans_le hm) hcal f hs0) 2).integrable
    let F := fun v => ((B s v)^2).trace
    have hn (v) : ‖B s v‖^2 ≤ F v := norm_even_le_symmetric_trace
      (backtrackNormCorrection_isSymm hd (hd.trans_le hm) hcal f hs0 v) (by decide : 0<1)
    have htr := level_energy hd hm hγ hcal b L D S hb hs0 hv.1 hv.2 (cutoff_moment hγ b L D S hb hv.2)
    have hsJ : (s:ℝ)≤ J := by exact_mod_cast (Finset.mem_Ico.mp hsi).2.le
    have htr' : (∫ v,F v ∂gaussianSample d m) ≤ A*(J:ℝ)^2/d := by
      apply htr.trans
      change A*(s:ℝ)^2/d ≤ _
      gcongr
    have htail := mul_meas_ge_le_integral_of_nonneg (.of_forall fun v => (sq_nonneg _).trans (hn v)) hi (r^2)
    apply (measure_mono (t:={v | r^2 ≤ F v}) (fun v hv =>
      (pow_le_pow_left₀ hr.le (le_of_lt hv) 2).trans (hn v))).trans
    rw [←ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (sq_pos_of_pos hr),mul_comm]
    exact htail.trans htr'
  apply (measure_mono (t:=⋃ s∈I,E s) (fun _ ⟨s,hsi,hv⟩ =>
    Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hsi,hv⟩⟩)).trans
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hs).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have hc : (I.card:ℝ)≤ J := by exact_mod_cast (show I.card≤ J by simp [I])
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0≤ A*(J:ℝ)^2/d/r^2)).trans_eq
  change _ = A*(J:ℝ)^3/((d:ℝ)*r^2)
  ring

private noncomputable def wideScale (d : ℕ) : ℝ := (d:ℝ)^(1/96:ℝ)

private theorem wide_bounds {ε : ℝ} (hlo : 3/8≤ε) (hu : ε<1/2) {d : ℕ} (hd : 1≤ d) :
    let u := wideScale d
    1≤ u ∧ u^96=(d:ℝ) ∧ 1≤(degree ε d:ℝ) ∧ (degree ε d:ℝ)≤2*u^4 ∧ (levels ε d:ℝ)≤40000*u^5 := by
  intro u
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 : 0<(d:ℝ) := by linarith
  have hu1 : 1≤ u := Real.one_le_rpow hd1 (by norm_num)
  have hpow (n : ℕ) : u^n=(d:ℝ)^((n:ℝ)/96) := by
    change ((d:ℝ)^(1/96:ℝ))^n=_
    rw [←Real.rpow_mul_natCast hd0.le]
    congr 1
    ring
  have hk1 := (Real.one_le_rpow hd1 (exponent_pos hu).le).trans (degree_bounds hu hd).1
  have hk : (degree ε d:ℝ) ≤ 2*u^4 := by
    rw [hpow]
    apply (degree_bounds hu hd).2.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le hd1
    unfold exponent
    norm_num
    linarith only [hlo]
  have hl : Real.log ((d:ℝ)+1) ≤ 192*u := by
    have ha := Real.log_le_rpow_div (by positivity : 0≤(d:ℝ)+1) (by norm_num : (0:ℝ)<1/96)
    have hb : ((d:ℝ)+1)^(1/96:ℝ) ≤ 2*u := by
      calc _ ≤ (2*(d:ℝ))^(1/96:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
           _ = 2^(1/96:ℝ)*u := Real.mul_rpow (by norm_num) hd0.le
           _ ≤ 2*u := by
             apply mul_le_mul_of_nonneg_right _ (by linarith)
             exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
               (by norm_num : (1/96:ℝ)≤1)).trans_eq (Real.rpow_one _)
    linarith only [ha,hb]
  refine ⟨hu1,by rw [hpow]; norm_num,hk1,hk,(polynomialEscapeLength_le (degree ε) d).trans ?_⟩
  have h4 := one_le_pow₀ (n:=4) hu1
  have hx : 12*(degree ε d:ℝ)+2 ≤ 26*u^4 := by linarith only [hk,h4]
  have hy : 2+8*Real.log ((d:ℝ)+1) ≤ 1538*u := by linarith only [hu1,hl]
  have hxy := mul_le_mul hx hy (by have := Real.log_nonneg (show 1≤(d:ℝ)+1 by linarith); linarith)
    (by positivity : 0≤26*u^4)
  nlinarith only [hxy,pow_nonneg (by linarith : 0≤ u) 5]

private theorem wide_budget {ε C : ℝ} (hlo : 3/8≤ε) (hu : ε<1/2) {d S : ℕ} (hd : 1≤ d)
    (hc : (S:ℝ)≤ C*(degree ε d:ℝ)) :
    2*(1+12*(S:ℝ)^2)^2*(1+(S:ℝ)^2)*(levels ε d:ℝ)^3 /
      ((d:ℝ)*(collisionRadius ε d/4)^2) ≤
      (32*(1+12*(2*|C|)^2)^3*40000^3*2^14)/wideScale d := by
  let u := wideScale d
  let K : ℝ := degree ε d
  let A := 1+12*(2*|C|)^2
  obtain ⟨hu1,hud,hk1,hk,hJ⟩ := wide_bounds hlo hu hd
  change 1≤ u at hu1
  change u^96=(d:ℝ) at hud
  change 1≤ K at hk1
  change K≤2*u^4 at hk
  change (levels ε d:ℝ)≤40000*u^5 at hJ
  have hu0 : 0< u := by linarith
  have hk0 : 0< K := by linarith
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hS : (S:ℝ) ≤ (2*|C|)*u^4 := by
    apply hc.trans
    exact (mul_le_mul (le_abs_self _) hk hk0.le (abs_nonneg _)).trans_eq (by ring)
  have hSq := pow_le_pow_left₀ (Nat.cast_nonneg _) hS 2
  have h8 := one_le_pow₀ (n:=8) hu1
  have hBig : 1+12*(S:ℝ)^2 ≤ A*u^8 := by dsimp [A]; nlinarith only [hSq,h8]
  have hSmall : 1+(S:ℝ)^2 ≤ A*u^8 := (by nlinarith only [sq_nonneg (S:ℝ)] : 1+(S:ℝ)^2≤1+12*(S:ℝ)^2).trans hBig
  have hr : 1/(4*K^7) ≤ collisionRadius ε d/4 := by
    have hep : -(7:ℝ) ≤ -(4+6*ε) := by linarith
    have h := Real.rpow_le_rpow_of_exponent_le hk1 hep
    rw [Real.rpow_neg hk0.le,show (7:ℝ)=(7:ℕ) by norm_num,Real.rpow_natCast,←one_div] at h
    change 1/(4*K^7)≤ K^(-(4+6*ε))/4
    linarith only [h,show 1/(4*K^7)=(1/K^7)/4 by ring]
  have hr0 : 0<1/(4*K^7) := by positivity
  have hinv : 1/(collisionRadius ε d/4)^2 ≤ (4*K^7)^2 := by
    have h := one_div_le_one_div_of_le (sq_pos_of_pos hr0) (pow_le_pow_left₀ hr0.le hr 2)
    simpa only [one_div_pow,one_div_one_div] using h
  have hnum : 2*(1+12*(S:ℝ)^2)^2*(1+(S:ℝ)^2)*(levels ε d:ℝ)^3 ≤
      2*(A*u^8)^2*(A*u^8)*(40000*u^5)^3 := by gcongr
  have hden : 1/(collisionRadius ε d/4)^2 ≤ (4*(2*u^4)^7)^2 := by
    apply hinv.trans
    gcongr
  rw [show ∀ a d r : ℝ, a/(d*r^2)=a*(1/r^2)/d by intros; ring]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul hnum hden (by positivity) (by dsimp [A]; positivity)) hd0.le).trans_eq
  change _ = (32*A^3*40000^3*2^14)/u
  rw [←hud]
  field_simp <;> ring

/-- For every normalized retained family with cost cutoff at most a constant
times the degree and at least as many samples as coordinates, the actual
finite-label correction satisfies the roadmap radius at all escape levels
when `3/8 ≤ ε < 1/2`. -/
theorem correction_near_optimal_of_three_eighths_le {ε : ℝ} (hlo : 3/8≤ε) (hu : ε<1/2)
    (m : ℕ→ℕ) (c : ℕ→ℕ→ℝ) (S : ℕ→ℕ) (C : ℝ)
    (hS : ∀ d, (S d:ℝ)≤ C*(degree ε d:ℝ)) (hm : ∀ᶠ d : ℕ in atTop, d≤ m d)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1=0)
    (hv : ∀ᶠ d : ℕ in atTop, 1-1/(d:ℝ)≤ leadingVariance (aspect d (m d)) (retainedWith ε c S d) ∧
      leadingVariance (aspect d (m d)) (retainedWith ε c S d)≤1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (levels ε d),
      collisionRadius ε d/4 < ‖backtrackNormCorrection (retainedWith ε c S d) s v‖}) atTop (𝓝 0) := by
  let B := 32*(1+12*(2*|C|)^2)^3*40000^3*2^14
  have ht : Tendsto wideScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/96)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim : Tendsto (fun d => B/wideScale d) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hlim' : Tendsto (fun d => ENNReal.ofReal (B/wideScale d)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' (.of_forall fun _ => zero_le) _
  filter_upwards [hm,hc,hv,eventually_ge_atTop (1:ℕ)] with d hm hc hv hd
  have hk := (wide_bounds hlo hu hd).2.2.1
  have hr : 0< collisionRadius ε d/4 := by
    unfold collisionRadius
    exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (by norm_num)
  exact (finite_cutoff_tail hd hm (c d) _ _ (S d) (levels ε d) hc hv hr).trans
    (ENNReal.ofReal_le_ofReal (wide_budget hlo hu hd (hS d)))

end EllipsoidFitting.Roadmap.Backtrack
