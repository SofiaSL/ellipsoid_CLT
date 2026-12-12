import roadmap.ellipsoid_clt_offset_stability

/-!
# Simultaneous pilot trace localization

The entropy of the large-eigenvalue frames is absorbed by the
exponential loss bound. This controls every unit positive semidefinite
matrix nearly annihilated by the centered pilot measurements, with
no operator norm restriction on that matrix.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
open private log_eventually large_log from roadmap.ellipsoid_clt_offset_pilot

variable {d j : ℕ} {J : Finset (Fin d)} {m : ℕ → ℕ} {α : ℝ}

/-! ## Frame entropy -/

private theorem frame_net (hd : 5 ≤ d) (J : Finset (Fin d)) :
    ∃ s : Finset (Frame J), (∀ y ∈ s, valid y) ∧
      (s.card:ℝ) ≤ exp (20*d*J.card*log d) ∧
      ∀ x : Frame J, valid x → ∃ y ∈ s, ‖x-y‖ ≤ radius d := by
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  obtain ⟨s,hs,hc,hnet⟩ := euclidean_net {x : Frame J | valid x}
    (by positivity : 0 < 2*(d:ℝ)) (by unfold radius; positivity : 0 < radius d)
    (fun _ hx => frame_radius hx)
  refine ⟨s,fun _ hy => hs hy,?_,hnet⟩
  have h : 1+2*(2*(d:ℝ))/radius d ≤ (d:ℝ)^10 := by
    rw [radius,div_inv_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (d:ℝ)^9),
      one_le_pow₀ (by linarith : (1:ℝ) ≤ d) (n := 9)]
  refine hc.trans ((pow_le_pow_left₀ (by unfold radius; positivity) h _).trans_eq ?_)
  rw [← Real.exp_log (by positivity : 0 < ((d:ℝ)^10)^Fintype.card (Bool × Fin d × J)),
    Real.log_pow,Real.log_pow,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_coe]
  push_cast
  ring_nf

private lemma rank_cost {k : ℕ} {c : ℝ} (hd : 0 < d) (hL : 1000000 ≤ log (d:ℝ))
    (hc : c = log (d:ℝ)^200000 / √d) (hk : (k:ℝ)*c^2 ≤ 1) :
    20*d*k*log d ≤ (d:ℝ)^2 * η d^12/32768 := by
  have h : 1 ≤ log (d:ℝ) := by linarith
  have hp : 0 < log (d:ℝ) := by linarith
  rw [hc,div_pow,Real.sq_sqrt (by positivity),← pow_mul,← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul] at hk
  rw [η,inv_pow,← pow_mul]
  field_simp
  have hu : 655360 * log (d:ℝ) * log (d:ℝ)^(20000*12:ℕ) ≤ log (d:ℝ)^(200000*2:ℕ) := by
    refine le_trans (b := log (d:ℝ)^2 * log (d:ℝ)^(20000*12:ℕ))
      (mul_le_mul_of_nonneg_right (by nlinarith only [hL]) (by positivity)) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h (by decide)
  linarith only [hk,mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ k)]

private lemma index_cost (hd : 0 < d) (hL : 1000000 ≤ log (d:ℝ))
    (hpow : log (d:ℝ)^240001 ≤ d) :
    (d:ℝ) ≤ (d:ℝ)^2 * η d^12/32768 := by
  have hp : 0 < log (d:ℝ) := by linarith
  rw [η,inv_pow,← pow_mul]
  field_simp
  have hh : 32768 * log (d:ℝ)^240000 ≤ d := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 32768 ≤ log (d:ℝ))
      (by positivity)) ?_
    rw [← pow_succ']
    exact hpow
  rw [show (20000:ℕ)*12 = 240000 by decide,mul_comm]
  exact hh

/-! ## Two finite unions -/

private def family (c : ℝ) (j : ℕ) (J : Finset (Fin d)) : Set (Cloud d j) :=
  {v | (J.card:ℝ)*c^2 ≤ 1 ∧ ∃ x : Frame J, valid x ∧
    ∀ y : Frame J, valid y → ‖x-y‖ ≤ radius d →
      v ∈ frameEvent (frameMat y true) (frameMat y false) j}

private theorem finite_union {A : Type} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {I : Type} (s : Finset I) (T : I → Set A) {a b : ℝ}
    (hc : (s.card:ℝ) ≤ exp a) (h : ∀ i ∈ s, μ.real (T i) ≤ 2*exp b) :
    μ.real (⋃ i ∈ s, T i) ≤ 2*exp (a+b) := by
  refine (measureReal_biUnion_finset_le s T).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Real.exp_add,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

private theorem family_bound (hd : 5 ≤ d) {c a : ℝ}
    (hcost : ∀ k : ℕ, (k:ℝ)*c^2 ≤ 1 → 20*d*k*log d ≤ a)
    (hp : ∀ (P T : Mat d), Pᵀ = P → P*P = P → T.IsHermitian → ‖ofMat T‖ ≤ 1 → P*T = T →
      (pilotLawMeasure d j).real (frameEvent P T j) ≤ 2*exp (-8*a)) (J : Finset (Fin d)) :
    (pilotLawMeasure d j).real (family c j J) ≤ 2*exp (a+(-8*a)) := by
  by_cases hk : (J.card:ℝ)*c^2 ≤ 1
  · obtain ⟨s,hs,hc,hnet⟩ := frame_net hd J
    let T (y : Frame J) := frameEvent (frameMat y true) (frameMat y false) j
    have he : family c j J ⊆ ⋃ y ∈ s, T y := by
      rintro v ⟨_,x,hx,h⟩
      obtain ⟨y,hy,hy'⟩ := hnet x hx
      exact Set.mem_iUnion₂.mpr ⟨y,hy,h y (hs y hy) hy'⟩
    refine (measureReal_mono he (measure_ne_top _ _)).trans (finite_union s T
      (hc.trans (Real.exp_le_exp.mpr (hcost J.card hk))) (fun y hy => ?_))
    obtain ⟨_,h1,h2,h3,h4,h5⟩ := hs y hy
    exact hp _ _ h1 h2 h3 h4 h5
  have he : family c j J = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => hk h.1)
  rw [he,measureReal_empty]
  positivity

private theorem all_bound {c a : ℝ} (ha : (d:ℝ) ≤ a)
    (hb : ∀ J : Finset (Fin d), (pilotLawMeasure d j).real (family c j J) ≤
      2*exp (a+(-8*a))) :
    (pilotLawMeasure d j).real (⋃ J ∈ Finset.univ, family c j J) ≤ 2*exp (-(d:ℝ)) := by
  have hc : ((Finset.univ : Finset (Finset (Fin d))).card:ℝ) ≤ exp a := by
    rw [Finset.card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    refine le_trans (b := (exp 1)^d) (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) _) ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_one]
    exact ha
  refine (finite_union Finset.univ (family c j) hc (fun J _ => hb J)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d]))
    (by norm_num)

private theorem two_terms {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hj : (d:ℝ)^2 / 8 ≤ j) :
    exp (-(j:ℝ)*t^2) + exp (-(j:ℝ)*t^12/512) ≤ 2*exp (-8*((d:ℝ)^2*t^12/32768)) := by
  have h := mul_le_mul_of_nonneg_right hj (by positivity : (0:ℝ) ≤ t^12)
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' (by decide : 2 ≤ 12))
    (Nat.cast_nonneg (α := ℝ) j)
  have hp : (0:ℝ) ≤ (j:ℝ)*t^12 := by positivity
  rw [two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [h,hu,hp]))
    (Real.exp_le_exp.mpr (by linarith only [h]))

/-! ## Exceptional probability -/

private theorem pilot_cover {c : ℝ} (hc : 0 < c) (hcap : c = cap d) (hd : 32 ≤ d) (hL : 1000000 ≤ log (d:ℝ))
    (hpow : log (d:ℝ)^240001 ≤ d) (hz : 2*ε d ≤ ζ d)
    (hj : (d:ℝ)^2 / 8 ≤ j)
    (hp : ∀ (P T : Mat d), Pᵀ = P → P*P = P → T.IsHermitian → ‖ofMat T‖ ≤ 1 → P*T = T →
      (pilotLawMeasure d j).real (frameEvent P T j) ≤
        exp (-(j:ℝ)*η d^2) + exp (-(j:ℝ)*η d^12/512)) :
    (pilotLawMeasure d j).real (badTrace d j) ≤
      (pilotLawMeasure d j).real {v | ¬ NormGood v} + 2*exp (-(d:ℝ)) := by
  have hd' : 0 < d := by omega
  have h : 1 ≤ log (d:ℝ) := by linarith
  have ht : 0 ≤ η d := by unfold η; positivity
  have ht' : η d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h)
  have he : badTrace d j ⊆ {v | ¬ NormGood v} ∪ ⋃ J ∈ Finset.univ, family c j J := by
    intro v hv
    by_cases hn : NormGood v
    · obtain ⟨J,hJ,hx⟩ := frame_cover hd hz hc hcap.le hn hv
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨J,Finset.mem_univ _,hJ,hx⟩)
    exact Or.inl hn
  refine (measureReal_mono he (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (all_bound (index_cost hd' hL hpow) ?_)))
  exact family_bound (by omega) (fun _ hk => rank_cost hd' hL hcap hk) fun P T h1 h2 h3 h4 h5 =>
    (hp P T h1 h2 h3 h4 h5).trans (two_terms ht ht' hj)

private theorem comparison_scale (hd : 32 ≤ d) (hL : 1 ≤ log (d:ℝ))
    (hpow : log (d:ℝ)^8000 ≤ d) : 2*ε d ≤ ζ d := by
  have hd' : (32:ℝ) ≤ d := by exact_mod_cast hd
  have h : (0:ℝ) < d := by linarith
  have hl : 0 < log (d:ℝ) := by linarith
  rw [ε,ζ]
  field_simp
  linarith only [hpow,mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ (d:ℝ)^2 by nlinarith only [hd']) h.le]

private lemma norm_tail (hj : (j:ℝ) ≤ (d:ℝ)^2) :
    (pilotLawMeasure d j).real {v | ¬ NormGood v} ≤
      2*((d:ℝ)^2 * exp (-(1/8)*(d:ℝ))) := by
  have h := ENNReal.toReal_mono (by finiteness) (normBad_le (d := d) (m := j))
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)] at h
  refine h.trans ((mul_le_mul_of_nonneg_right hj (by positivity)).trans_eq ?_)
  rw [show -(1/8:ℝ)*(d:ℝ) = -((d:ℝ)/8) by ring]
  ring

theorem pilot_badTrace_bound (hm : CriticalScale m α) :
    ∀ᶠ d : ℕ in atTop, let j := pilotCount d (m d)
      (pilotLawMeasure d j).real (badTrace d j) ≤
        2*((d:ℝ)^2 * exp (-(1/8)*(d:ℝ))) + 2*exp (-(d:ℝ)) := by
  filter_upwards [pilot_frame hm,large_log 1000000,log_eventually 240001,log_eventually 8000,
    eventually_ge_atTop (32:ℕ),hm.pilotCount_div_sq.eventually
      (Ioo_mem_nhds (by norm_num : (1:ℝ)/8 < 1/4) (by norm_num : (1:ℝ)/4 < 1))]
    with d hp hL hpow hpow' hd hj
  have hd' : 0 < d := by omega
  have hd2 : (0:ℝ) < (d:ℝ)^2 := by positivity
  have hj' : (d:ℝ)^2 / 8 ≤ pilotCount d (m d) := by
    linarith only [(lt_div_iff₀ hd2).mp hj.1]
  have hj'' : (pilotCount d (m d):ℝ) ≤ (d:ℝ)^2 := by
    linarith only [(div_lt_iff₀ hd2).mp hj.2]
  have hz := comparison_scale hd (by linarith only [hL]) hpow'
  have hlog : 0 < log (d:ℝ) := by linarith only [hL]
  generalize hcap : cap d = c
  have hc : 0 < c := by rw [← hcap]; unfold cap; positivity
  exact (pilot_cover hc hcap.symm hd hL hpow hz hj' hp).trans (add_le_add (norm_tail hj'') le_rfl)

/-- Simultaneous pilot trace control for all unit PSD directions with
small centered measurements. The reference trace is deterministic.
Paper: From three fixed levels to an unrestricted upper bound, (S2), finite-dimensional center. -/
theorem pilot_badTrace (hm : CriticalScale m α) :
    Tendsto (fun d => (pilotLawMeasure d (pilotCount d (m d))).real
      (badTrace d (pilotCount d (m d)))) atTop (𝓝 0) := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/8) (by norm_num)).comp h
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (pilot_badTrace_bound hm) ?_
  simpa only [Function.comp_def,Real.rpow_two,mul_zero,add_zero] using
    (h1.const_mul 2).add (h2.const_mul 2)

end EllipsoidFitting.CriticalCLT.Offset
