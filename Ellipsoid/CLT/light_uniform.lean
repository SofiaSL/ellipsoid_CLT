import Ellipsoid.CLT.light_width
import Ellipsoid.CLT.light_frozen
import Ellipsoid.CLT.light_condition
import Ellipsoid.CLT.light_certificate
import Ellipsoid.Library.tighter.stretch_discharge

/-! # Uniform detection of diffuse tails

Paper: Proposition 3.13 (related estimate). We retain the full centered adjoint used by the Lean
separator argument. A common operator bound pays for rounding the tail.
Only the conditional failure of the finite game is summed over heads. -/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace EllipsoidFitting.CriticalCLT.Separator.Light
open Offset TighterWindow

variable {d m : ℕ} {C δ R A : ℝ}

/-- All coefficients supported on the head are allowed, with no bound on
their total mass. Paper: Proposition 3.13 (related estimate). -/
def Detects (K : ℝ) (v : Fin m → Point d) (H : Finset (Fin m)) : Prop :=
  ∀ h t : Fin m → ℝ, (∀ i, i ∉ H → h i = 0) → (∀ i, i ∈ H → t i = 0) →
    IsLight K d t → NucGe (adjMap v (h + t)) ((1/2000:ℝ)*d*l2 t)

private theorem one_head (hd : 0 < d) (hm : (m:ℝ) ≤ 3*(d:ℝ)^2/10)
    (hC : 0 < C) (hδ : 0 < δ) (hc : δ ≤ 1/1000) (hb : C*δ ≤ 1/4000)
    (hr : R = 1000*(1+2/δ)) (ha : A = 6000000000*R^2)
    (ht : deviation d ≤ (d:ℝ)/1000) (hsqrt : 6000*√d ≤ (d:ℝ)/1000)
    (H : Finset (Fin m)) (hw : ∀ v : Fin m → Point d,
      (tests v H).Nonempty ∧ 3*(d:ℝ)/5 ≤ gaussWidth (tests v H)) :
    (iid (stdGaussianPi d) m).real
      {v | UpperGood C v ∧ (∀ i, Soft.Regular (v i)) ∧ ¬ Detects (A^2) v H}
      ≤ exp (-(deviation d)^2/(2*40^2)) := by
  classical
  obtain ⟨U,hu,hi,hn⟩ := exists_l2_net (lightSphere (A^2) d H) (fun _ h => h.2.2.le) hδ
  have h := condition_bound (d:=d) H (U : Set (Fin m → ℝ)) fun v =>
    frozen_bound hd hm hδ hc hr ha ht hsqrt hu (by simpa using hi) v (hw v).1 (hw v).2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  rintro v ⟨hv,hreg,hfail⟩
  exact ⟨hreg,fun hw' => hfail (certify hd hC hb hv hn hw')⟩

private theorem all_heads (hd : 0 < d) (hm : (m:ℝ) ≤ 3*(d:ℝ)^2/10)
    (hC : 0 < C) (hδ : 0 < δ) (hc : δ ≤ 1/1000) (hb : C*δ ≤ 1/4000)
    (hr : R = 1000*(1+2/δ)) (ha : A = 6000000000*R^2)
    (ht : deviation d ≤ (d:ℝ)/1000) (hsqrt : 6000*√d ≤ (d:ℝ)/1000)
    (hw : ∀ (v : Fin m → Point d) (H : Finset (Fin m)),
       (H.card:ℝ) ≤ (d:ℝ)*log d^2 →
       (tests v H).Nonempty ∧ 3*(d:ℝ)/5 ≤ gaussWidth (tests v H))
    {C₀ : ℝ} (hp : 1 ≤ log d) (hb₀ : C₀ ≤ log d) :
    let μ := iid (stdGaussianPi d) m
    μ.real {v | ¬ LightTailGood (A^2) (1/2000) C₀ v} ≤
      (μ.real {v | ¬ UpperGood C v} + μ.real {v | ¬ ∀ r, Soft.Regular (v r)}) +
      ((headCount d + 1:ℕ) * (m + 1)^headCount d : ℕ) * exp (-(deviation d)^2/(2*40^2)) := by
  classical
  intro μ
  let F := Finset.univ.filter (fun H : Finset (Fin m) => (H.card:ℝ) ≤ (d:ℝ)*log d^2)
  let E (H : Finset (Fin m)) :=
    {v : Fin m → Point d | UpperGood C v ∧ (∀ i, Soft.Regular (v i)) ∧ ¬ Detects (A^2) v H}
  have hsub : {v : Fin m → Point d | ¬ LightTailGood (A^2) (1/2000) C₀ v} ⊆
      ({v | ¬ UpperGood C v} ∪ {v | ¬ ∀ r, Soft.Regular (v r)}) ∪ ⋃ H ∈ F, E H := by
    intro v hv
    by_cases hv' : UpperGood C v
    · by_cases hreg : ∀ r, Soft.Regular (v r)
      · right
        by_contra hn
        apply hv
        intro H hh
        have hH : H ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.trans ?_⟩
          have hl : 0 ≤ log d := by linarith
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb₀
            (Nat.cast_nonneg d)) hl).trans_eq (by ring)
        have hgood : Detects (A^2) v H := by
          by_contra hbad
          exact hn (Set.mem_iUnion₂.mpr ⟨H,hH,hv',hreg,hbad⟩)
        exact hgood
      · exact Or.inl (Or.inr hreg)
    · exact Or.inl (Or.inl hv')
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) ((measureReal_biUnion_finset_le F E).trans ?_)))
  have hf (H : Finset (Fin m)) (hH : H ∈ F) :
      μ.real (E H) ≤ exp (-(deviation d)^2/(2*40^2)) :=
    one_head hd hm hC hδ hc hb hr ha ht hsqrt H (fun v => hw v H (Finset.mem_filter.mp hH).2)
  have hF : F ⊆ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ headCount d) := by
    intro H hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_floor
      ((Finset.mem_filter.mp hh).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hp (by decide)) (Nat.cast_nonneg d)))⟩
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard := (Finset.card_le_card hF).trans (card_filter_card_le m (headCount d))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (exp_pos _).le

private lemma scale_bounds (hd : 0 < d) (hp : 1000 ≤ log d) (hs : 6000000 ≤ √d) :
    deviation d ≤ (d:ℝ)/1000 ∧ 6000*√d ≤ (d:ℝ)/1000 := by
  have h : 1 ≤ log d := by linarith
  constructor
  · exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (hp.trans (le_self_pow₀ h (by decide)))
  · have hh := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (d:ℝ))
    rw [← sq, sq_sqrt (Nat.cast_nonneg d)] at hh
    linarith only [hh]

/-- Uniform light-tail bound from a constant mesh and the same Gaussian
comparison used to exclude exceptional separators. Paper: Proposition 3.13 (related estimate). -/
theorem uniform (hC : 0 < C) (hup : Stretch.KSUpperUniform C) :
    ∃ K : ℝ, 0 < K ∧ ∀ C₀ : ℝ, 0 < C₀ → Stretch.KSLightTailUniform K (1/2000) C₀ := by
  let δ := 1 / (4000*(1+C))
  let R := 1000*(1+2/δ)
  let A := 6000000000*R^2
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : δ ≤ 1/1000 := by
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hC])
  have hb : C*δ ≤ 1/4000 := by
    unfold δ
    field_simp
    linarith
  have hr : 0 < R := by unfold R; positivity
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A^2,by positivity,?_⟩
  intro C₀ _ n hn
  have hu := (ENNReal.tendsto_toReal_iff (fun d => measure_ne_top _ _) ENNReal.zero_ne_top).mpr
    (hup n hn)
  rw [ENNReal.toReal_zero] at hu
  have hrad : Tendsto (fun d : ℕ => 2 / (d:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_pow₀ (by norm_num))
  have he : Tendsto (fun d : ℕ => exp (-(d:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hbound := (hu.add hrad).add he
  rw [zero_add,zero_add] at hbound
  refine (ENNReal.tendsto_toReal_iff (fun d => measure_ne_top _ _) ENNReal.zero_ne_top).mp ?_
  rw [ENNReal.toReal_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hn,tests_width,eventually_ge_atTop 2,
    hlog.eventually_ge_atTop 1000,hlog.eventually_ge_atTop C₀,
    eventually_log_gap 4 1 0,eventually_log_gap 22400 24803 0,
    eventually_log_gap 6000000 0 0] with d hm hw hd hp hp' hs hu' hg
  change 1000 ≤ log d at hp
  have hd' : 0 < d := by omega
  have hdim : n d ≤ d^2 := by
    have hh : (n d:ℝ) ≤ (d:ℝ)^2 := by linarith only [hm,sq_nonneg (d:ℝ)]
    exact_mod_cast hh
  have h1 : 1 ≤ log d := by linarith
  have hsqrt : √d ≤ d := Real.sqrt_le_iff.mpr
    ⟨by positivity, le_self_pow₀ (by exact_mod_cast hd' : (1:ℝ) ≤ d) (by decide)⟩
  rw [pow_zero,div_one,pow_one] at hs
  rw [pow_zero,div_one,div_le_iff₀ (by positivity),one_mul] at hu'
  rw [pow_zero,div_one,mul_one,div_le_iff₀ (by positivity),one_mul] at hg
  obtain ⟨ht,hs'⟩ := scale_bounds hd' hp hg
  have hm' := all_heads hd' hm hC hδ hc hb (R:=R) rfl (A:=A) rfl ht hs' hw h1 hp'
  exact hm'.trans (add_le_add
    (add_le_add le_rfl (regular_rate hd' (by linarith only [hp]) hs hdim))
    (count_rate hd hdim h1 (hu'.trans hsqrt)))

end EllipsoidFitting.CriticalCLT.Separator.Light
