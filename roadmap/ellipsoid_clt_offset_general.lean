import roadmap.ellipsoid_clt_offset_union

/-!
# Escape from arbitrary sets of capped directions

At every sample size from d² / log(d)^200 to d², the centered rank-one
measurements avoid any prescribed family of unit symmetric matrices
of sufficiently small Gaussian width and operator norm. The width
condition accommodates sets depending on independent random data.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
open private log_eventually large_log separated entropy gaussian_tail
  from roadmap.ellipsoid_clt_offset_pilot
open private trim keep keep_law norm_keep lowEnergy entropy_bound
  from roadmap.ellipsoid_clt_offset_loss
open private error_bound large_sqrt from roadmap.ellipsoid_clt_offset_net
open private remainder_net from roadmap.ellipsoid_clt_offset_frame
open private norm_tail from roadmap.ellipsoid_clt_offset_union

attribute [local irreducible] η ζ cap invTemp

variable {d j q : ℕ} {S : Set (MatE d)}

/-! ## Residual on the surviving rows -/

private lemma removed {x : ℝ} (hx : 0 ≤ x) (hj : (j:ℝ) ≤ (d:ℝ)^2)
    (hq : q ≤ j) (hqn : (q:ℝ) ≤ j*x^6) :
    √(j:ℝ) ≤ √((j-q:ℕ):ℝ) + d*x^3 := by
  have h : (q:ℝ) ≤ ((d:ℝ)*x^3)^2 := by
    rw [mul_pow,← pow_mul]
    exact hqn.trans (mul_le_mul_of_nonneg_right hj (by positivity))
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hs := Real.sq_sqrt (by positivity : 0 ≤ ((j-q:ℕ):ℝ))
  have hv := Nat.cast_sub (R := ℝ) hq
  linarith only [hs,hv,h,show 0 ≤ √((j-q:ℕ):ℝ) * (d*x^3) by positivity]

private theorem survivor {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 2048*x ≤ y^2)
    (hj : (j:ℝ) ≤ (d:ℝ)^2) (hq : q < j) (hqn : (q:ℝ) ≤ j*x^6)
    (hS : S.Nonempty) (hn : ∀ B ∈ S, ‖B‖ = 1)
    (hw : (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤ √j - d*y^2/64)
    (J : Finset (Fin j)) (hJ : J.card = j-q) :
    (Measure.pi fun _ : Fin j => stdGaussian (MatE d)).real (lowEnergy S 0 (j*x^6) J)
      ≤ 4 * exp (-((d:ℝ)*y^2/1024)^2/2) := by
  have hgap (B) (hB : B ∈ S) :
      d*x^3 + 12*((d:ℝ)*y^2/1024) + (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤
        √((J.card:ℝ)*‖B‖^2 + ‖(0 : V (Fin J.card))‖^2) := by
    rw [hn B hB,one_pow,mul_one,norm_zero,zero_pow (by decide),add_zero,hJ]
    have h1 := removed hx hj hq.le hqn
    have h2 := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) d)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_of_le_one hx hx' (by decide : (3:ℕ) ≠ 0))
      (Nat.cast_nonneg (α := ℝ) d)
    linarith only [hw,h1,h2,h3,show 0 ≤ (d:ℝ)*x by positivity]
  have he := residual_tail (by positivity) (by omega : 0 < J.card) hS
    (fun B hB => by rw [hn B hB]; norm_num) 0 hgap
  refine le_trans ?_ he
  have hp := keep_law (stdGaussian (MatE d)) J
  refine (measureReal_mono ?_).trans (ENNReal.toReal_mono
    (measure_ne_top _ _) (hp.measure_preimage_le _))
  rintro Γ ⟨B,hB,hΓ⟩
  refine ⟨B,hB,?_⟩
  rw [add_zero]
  have heq := norm_keep J (fun i => ⟪Γ i,B⟫)
  simp only [Pi.zero_apply,add_zero] at hΓ
  have hu : (j:ℝ)*x^6 ≤ ((d:ℝ)*x^3)^2 := by
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  exact lt_of_not_ge fun hh => (not_le_of_gt (heq.trans_lt (hΓ.trans_le hu)))
    (pow_le_pow_left₀ (by positivity) hh 2)

private lemma gaussian_loss {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hy : 2048*x ≤ y^2)
    (hj : 0 < j) (hhi : (j:ℝ) ≤ (d:ℝ)^2)
    (hen : 4194304 * (x^6 * log j) ≤ y^4)
    (hS : S.Nonempty) (hn : ∀ B ∈ S, ‖B‖ = 1)
    (hw : (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤ √j - d*y^2/64) :
    (Measure.pi fun _ : Fin j => stdGaussian (MatE d)).real (lowLoss S 0 (j*x^6)) ≤
      4 * exp (-((d:ℝ)^2 * y^4)/4194304) := by
  let q := ⌊(j:ℝ)*x^6⌋₊
  have hqn : (q:ℝ) ≤ j*x^6 := Nat.floor_le (by positivity)
  have hq : q < j := by
    have h : (q:ℝ) < j := hqn.trans_lt (mul_lt_of_lt_one_right (by positivity)
      (pow_lt_one₀ hx hx' (by decide)))
    exact_mod_cast h
  let F := Finset.univ.powersetCard (α := Fin j) (j-q)
  have hs : lowLoss S 0 (j*x^6) ⊆ ⋃ J ∈ F, lowEnergy S 0 (j*x^6) J := by
    rintro Γ ⟨B,hB,hΓ⟩
    obtain ⟨J,hJ,ht⟩ := trim hq.le (Nat.lt_floor_add_one _).le
      (r := fun i => ⟪Γ i,B⟫ + (0 : Fin j → ℝ) i) hΓ
    exact mem_iUnion₂.mpr ⟨J,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hJ⟩,B,hB,ht⟩
  refine le_trans ?_ (entropy_bound hj hhi hen)
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  let c := 4 * exp (-((d:ℝ)*y^2/1024)^2/2)
  refine le_trans (b := ∑ _ ∈ F, c) (Finset.sum_le_sum fun J hJ => ?_) ?_
  · exact survivor hx hx'.le hy hhi hq hqn hS hn hw J (Finset.mem_powersetCard.mp hJ).2
  rw [Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold c; positivity)
  have hc : F.card ≤ j^q := by
    unfold F
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,Nat.choose_symm hq.le]
    exact Nat.choose_le_pow j q
  exact_mod_cast hc

/-! ## Transfer to a finite net -/

private lemma cost {x n L : ℝ} (hn : x^2/L^200 ≤ n) (h : 64 ≤ L) :
    4*x^2*L ≤ n * (((L^20000)⁻¹)^6/16) * L^240001 := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  refine le_trans (b := x^2/L^200 * (((L^20000)⁻¹)^6/16) * L^240001) ?_ (by gcongr)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (h.trans (le_self_pow₀ hl (by decide : (119800:ℕ) ≠ 0))) (sq_nonneg x)]

private lemma exponent {x n L : ℝ} (hx : 0 < x) (hn : x^2/L^200 ≤ n) (h : 512 ≤ L)
    (hp : L^240201 ≤ x) :
    x ≤ n * ((L^20000)⁻¹)^12 / 512 := by
  have hl : 0 < L := by linarith
  refine le_trans (b := x^2/L^200 * ((L^20000)⁻¹)^12 / 512) ?_ (by gcongr)
  field_simp
  refine le_trans ?_ hp
  rw [pow_succ (n := 240200)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem general_comparison [Fintype S] {U : Set (MatE d)} {β a x e : ℝ}
    (hj : 0 < j) (hS : S.Nonempty) (hs : S ⊆ U)
    (hβ : 0 < β) (he : e ≤ x^6 / 16) (ha : log (Fintype.card S) ≤ j * (x^6/16) * β)
    (hg : (Measure.pi fun _ : Fin j => stdGaussian (MatE d)).real (lowLoss U 0 (j*x^6)) ≤ 1/2)
    (hc : OneRowComparison S β e (stdGaussianPi d) feature) (ha' : a ≤ j*x^12/512) :
    (pilotLawMeasure d j).real (lowTrue 0 S (j*(x^6/16))) ≤ exp (-a) := by
  have hh : lowLoss (j := j) S 0 (j*x^6) ⊆ lowLoss U 0 (j*x^6) := by
    rintro Γ ⟨B,hB,h⟩
    exact ⟨B,hs hB,h⟩
  have hn := bestLoss_mean hS hj ((measureReal_mono hh (measure_ne_top _ _)).trans hg)
  refine le_trans ?_ ((oneRow_loss_tail hS hβ (measurable_feature d) hc 0 hj hn he ha).trans
    (Real.exp_le_exp.mpr (by linarith only [ha'])))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨B,hB,h⟩
  refine ⟨B,hB,?_⟩
  simpa only [totalLoss,Function.comp_apply,Pi.zero_apply,add_zero,feature_inner,
    trueLoss,zero_add] using h

private theorem escape_finite :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ,
      (d:ℝ)^2 / log (d:ℝ)^200 ≤ j → (j:ℝ) ≤ (d:ℝ)^2 →
      ∀ (U S : Set (MatE d)) [Fintype S], S.Nonempty → S ⊆ U →
      log (Fintype.card S) ≤ 4*(d:ℝ)^2*log d →
      (∀ B ∈ U, ‖B‖ = 1 ∧ (toMat B).IsHermitian ∧ ‖toMat B‖ ≤ cap d) →
      (∫ g, directionSupport U g ∂stdGaussian (MatE d)) ≤ √j - d*(ζ d)^2/64 →
      (pilotLawMeasure d j).real (lowTrue 0 S (j*(η d^6/16))) ≤ exp (-(d:ℝ)) := by
  obtain ⟨K,hK,hcmp⟩ := quadratic_one_row
  filter_upwards [large_log (32*K),large_log 8388608,large_sqrt 1200003,log_eventually 32000,
    log_eventually 240201,eventually_ge_atTop (33554432:ℕ)] with d hk hL hs hp hp' hd
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog : 1 ≤ log (d:ℝ) := by linarith only [hL]
  have hc : 0 ≤ cap d := by unfold cap; positivity
  have hb : 0 < invTemp d := by unfold invTemp; positivity
  intro j hlo hhi U S _ hS hSU hcard hn hw
  have hj : 0 < j := by exact_mod_cast (show (0:ℝ) < j by exact lt_of_lt_of_le (by positivity) hlo)
  obtain ⟨hx,hx',hy⟩ := separated hL
  have ht : η d < 1 := by linarith only [hx']
  have hg := (gaussian_loss hx ht (by linarith only [hx,hy] : 2048 * η d ≤ ζ d ^ 2)
    hj hhi (entropy hL hj hhi) (hS.mono hSU) (fun B hB => (hn B hB).1) hw).trans
    (gaussian_tail hd hlog hp)
  have he : K*(1+invTemp d^2)*d*cap d^3 ≤ η d^6/16 := by
    unfold invTemp cap η
    exact error_bound hK.le hd' hlog hk hs
  have ha : log (Fintype.card S) ≤ j * (η d^6/16) * invTemp d := by
    unfold η invTemp
    exact hcard.trans (cost hlo (by linarith only [hL]))
  have ha' : (d:ℝ) ≤ j * η d^12/512 := by
    unfold η
    exact exponent hd' hlo (by linarith only [hL]) hp'
  exact general_comparison hj hS hSU hb he ha hg
    (hcmp S hS _ _ hc hb fun B hB => (hn B (hSU hB)).2) ha'

private theorem norm_failure (hd : 0 < d) (hL : 32 ≤ log (d:ℝ))
    (hpow : log (d:ℝ)^2 ≤ d) (hj : (j:ℝ) ≤ (d:ℝ)^2) :
    (pilotLawMeasure d j).real {v | ¬ NormGood v} + exp (-(d:ℝ)) ≤
      3*exp (-(d:ℝ)/16) := by
  have h : (d:ℝ)^2 * exp (-(1/8)*(d:ℝ)) ≤ exp (-(d:ℝ)/16) := by
    rw [← Real.exp_log (by positivity : 0 < (d:ℝ)^2),Real.log_pow,← Real.exp_add,
      Real.exp_le_exp]
    push_cast
    nlinarith only [hL,hpow]
  have h' : exp (-(d:ℝ)) ≤ exp (-(d:ℝ)/16) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
  linarith only [h,h',norm_tail hj]

private lemma spare_width (hL : 1 ≤ log (d:ℝ)) :
    (d:ℝ)*(ζ d)^2/64 ≤ d / log (d:ℝ)^1101 := by
  have hp : 0 < log (d:ℝ) := by linarith
  rw [ζ,inv_pow,← pow_mul,← div_eq_mul_inv]
  have hu := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) d)
    (by positivity : 0 < log (d:ℝ)^1101)
    (pow_le_pow_right₀ hL (by decide : 1101 ≤ (8000:ℕ)*2))
  linarith only [hu,show (0:ℝ) ≤ d / log (d:ℝ)^1101 by positivity]

/-- Uniform avoidance in the entire sample range of the mixed-moment
argument. The set of candidates need not be compact or measurable.
Paper: Diameter of the capped cone, (1)–(3), kernel consequence. -/
theorem escape :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ,
      (d:ℝ)^2 / log (d:ℝ)^200 ≤ j → (j:ℝ) ≤ (d:ℝ)^2 →
      ∀ S : Set (MatE d),
      (∀ B ∈ S, ‖B‖ = 1 ∧ (toMat B).IsHermitian ∧ ‖toMat B‖ ≤ 10 / √d) →
      (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤ √j - d / log (d:ℝ)^1101 →
      (pilotLawMeasure d j).real {v | ∃ B ∈ S,
        ∀ i, |frobInner (rankOneRow (v i)) (toMat B)| ≤ 10 / √d} ≤
        3*exp (-(d:ℝ)/16) := by
  filter_upwards [escape_finite,large_log 5776,log_eventually 120001,
    log_eventually 2,eventually_ge_atTop (5:ℕ)] with d hf hL hp hp' hd
  have hd' : 1 ≤ d := by omega
  have hl : 1 ≤ log (d:ℝ) := by linarith only [hL]
  have hlog : 0 < log (d:ℝ) := by linarith only [hL]
  have hη : 5776*log (d:ℝ)^120000 ≤ d := by
    refine le_trans (mul_le_mul_of_nonneg_right hL (by positivity)) ?_
    rw [← pow_succ']
    exact hp
  intro j hlo hhi S hn hw
  by_cases hS : S.Nonempty
  · obtain ⟨s,hs,hs',hc,hnet⟩ := remainder_net hd S hS
      (fun B hB => by rw [(hn B hB).1]; norm_num)
    have hcap : 10 / √d ≤ cap d := by
      rw [cap]
      exact div_le_div_of_nonneg_right ((by linarith only [hL] : 10 ≤ log (d:ℝ)).trans
        (le_self_pow₀ hl (by decide))) (by positivity)
    have hh := hf j hlo hhi S (s : Set (MatE d)) hs'.to_set hs (by simpa using hc)
      (fun B hB => ⟨(hn B hB).1,(hn B hB).2.1,(hn B hB).2.2.trans hcap⟩)
      (hw.trans (sub_le_sub_left (spare_width hl) _))
    refine le_trans ?_ (norm_failure hd' (by linarith only [hL]) hp' hhi)
    refine le_trans ?_ (add_le_add le_rfl hh)
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    rintro v ⟨B,hB,h⟩
    by_cases hv : NormGood v
    · obtain ⟨U,hU,he⟩ := hnet B hB
      refine Or.inr ⟨U,hU,net_loss hd' hη hlog 0 hv B U he (fun i => ?_)⟩
      rw [zero_add]
      exact (h i).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    exact Or.inl hv
  rw [Set.not_nonempty_iff_eq_empty.mp hS]
  simp only [Set.notMem_empty,false_and,exists_false,Set.ofPred_false,measureReal_empty]
  positivity

end EllipsoidFitting.CriticalCLT.Offset
