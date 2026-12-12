import roadmap.ellipsoid_clt_models
import roadmap.gaussian_rotation
import roadmap.ellipsoid_clt_profile

/-! # Lower tail of the true Gaussian block in a mixed cavity

A subcollection of primary vectors in the joint noise has the independent standard
Gaussian row law. The Wishart edge bound controls its deficit in every direction
at the scale of the whole cavity, including when the subcollection is empty.
The module also bounds the exceptional primary and ghost radii and proves that
both tail bounds remain negligible after summation at critical scale.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Topology
open scoped BigOperators

namespace EllipsoidFitting.CriticalCLT

/-! ## True Gaussian background rows -/

/-- Select any distinct primary vectors from the joint row noise. -/
theorem measurePreserving_primaryRows {d m k : ℕ} (e : Fin k ↪ Fin m) :
    MeasurePreserving (fun z : Fin m → RowNoise d => fun i => (z (e i)).1)
      (noiseLaw d m) (Roadmap.rowMeasure k d) := by
  let F (i : Fin k) (z : Fin m → RowNoise d) := (z (e i)).1
  have hrow : iIndepFun (fun i (z : Fin m → RowNoise d) => z i) (noiseLaw d m) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hind : iIndepFun F (noiseLaw d m) :=
    (hrow.precomp e.injective).comp (fun _ : Fin k => Prod.fst) (fun _ => measurable_fst)
  have hF (i : Fin k) : MeasurePreserving (F i) (noiseLaw d m) (standardPointLaw d) :=
    measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin m => rowNoiseLaw d) (e i))
  refine ⟨Measurable.of_eval (fun i => (hF i).measurable), ?_⟩
  change (noiseLaw d m).map (fun z i => F i z) = _
  rw [hind.map_fun_eq_pi_map (fun i => (hF i).measurable.aemeasurable)]
  simp_rw [(hF _).map_eq]
  rfl

/-- With an error allowance of one eighth of all `n` background rows, every
subcollection of true rows has the same exponential lower-tail bound. -/
theorem trueBlock_lower_tail {d m n k : ℕ} (hd : 0 < d) (hn : 0 < n) (hk : k ≤ n)
    (e : Fin k ↪ Fin m) :
    (noiseLaw d m).real {z | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
      ∑ i : Fin k, (u ⬝ᵥ (z (e i)).1) ^ 2 < (k : ℝ) - (n : ℝ) / 8} ≤
      ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ^ d *
        (2 * Real.exp (-(n : ℝ) / 16384)) := by
  by_cases hsmall : (k : ℝ) ≤ (n : ℝ) / 8
  · have hempty : {z : Fin m → RowNoise d | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
        ∑ i : Fin k, (u ⬝ᵥ (z (e i)).1) ^ 2 < (k : ℝ) - (n : ℝ) / 8} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨u, -, hu⟩
      exact (not_lt_of_ge ((sub_nonpos.mpr hsmall).trans
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))) hu
    rw [hempty, measureReal_empty]
    positivity
  push Not at hsmall
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (0 : ℝ) < k := lt_trans (by positivity : (0 : ℝ) < n / 8) hsmall
  have hk0 : 0 < k := by exact_mod_cast hkr
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  let B : Set (Fin k → Fin d → ℝ) :=
    {X | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
      4 * ((n : ℝ) / 32) < |Roadmap.qf (Roadmap.rowMat X) u|}
  let sel (z : Fin m → RowNoise d) (i : Fin k) := (z (e i)).1
  have hsub : {z : Fin m → RowNoise d | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
      ∑ i : Fin k, (u ⬝ᵥ (z (e i)).1) ^ 2 < (k : ℝ) - (n : ℝ) / 8} ⊆ sel ⁻¹' B := by
    rintro z ⟨u, hu, hsum⟩
    refine ⟨u, hu, ?_⟩
    have hs : ∑ j, u j ^ 2 = 1 := by
      change Graph.RadialGaussianStein.sqRadius u = 1
      rw [Roadmap.sqn_eq, hu, one_pow]
    rw [← Roadmap.rowStat_eq_qf, Roadmap.rowStat, Finset.sum_sub_distrib, hs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    apply lt_of_lt_of_le _ (neg_le_abs _)
    change 4 * ((n : ℝ) / 32) < -(∑ i : Fin k, (u ⬝ᵥ (z (e i)).1)^2 - (k : ℝ))
    linarith
  have hp : MeasurePreserving sel (noiseLaw d m) (Roadmap.rowMeasure k d) :=
    measurePreserving_primaryRows e
  have hpre : (noiseLaw d m).real (sel ⁻¹' B) ≤ (Roadmap.rowMeasure k d).real B := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← hp.map_eq]
    exact Measure.le_map_apply hp.measurable.aemeasurable _
  have htail := Roadmap.wishart_edge k d hk0 hd ((n : ℝ) / 32) (by positivity) (by linarith)
  apply (measureReal_mono hsub).trans (hpre.trans (htail.trans ?_))
  gcongr
  have h : (n : ℝ) / 16384 ≤ ((n : ℝ) / 32) ^ 2 / (16 * k) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hkn hnr.le]
  linarith

/-- The cavity uses precisely the primary vectors at indices strictly below
the replacement location. -/
theorem truePrefix_lower_tail {d m k : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hk : k < m) :
    (noiseLaw d m).real {z | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
      (∑ i : Fin m, if i.val < k then (u ⬝ᵥ (z i).1) ^ 2 else 0) <
        (k : ℝ) - ((m-1 : ℕ) : ℝ) / 8} ≤
      ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ^ d *
        (2 * Real.exp (-((m-1 : ℕ) : ℝ) / 16384)) := by
  let e := Fin.castLEEmb hk.le
  have hsum (f : Fin m → ℝ) :
      (∑ i : Fin k, f (e i)) = ∑ i : Fin m, if i.val < k then f i else 0 := by
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      apply ite_eq_right _
      exact fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    · intro i
      exact (ite_eq_left_iff.mpr (fun h => (h i.isLt).elim)).symm
  simp_rw [← hsum]
  exact trueBlock_lower_tail hd (by omega) (by omega) e

/-! ## Simultaneous control of primary and ghost radii -/

private theorem preimage_probability_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {f : Ω → Ω'} (h : MeasurePreserving f μ ν) (B : Set Ω') :
    μ.real (f ⁻¹' B) ≤ ν.real B := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← h.map_eq]
  exact Measure.le_map_apply h.measurable.aemeasurable _

/-- An inserted row has a primary squared radius within `a` of its mean and a
ghost squared radius within `d/2` except on the stated two chi-square tails. -/
theorem row_radii_deviation_le {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    (had : a ≤ (d : ℝ) / 2) :
    (rowNoiseLaw d).real {z | a ≤ |radiusSq z.1 - d| ∨
      (d : ℝ) / 2 ≤ |radiusSq z.2.1 - d|} ≤
      2 * Real.exp (-(a ^ 2 / (16 * d))) + 2 * Real.exp (-(d : ℝ) / 64) := by
  let B (t : ℝ) := {x : Fin d → ℝ | t ≤ |radiusSq x - d|}
  have hc (x : Fin d → ℝ) : ∑ i, (x i ^ 2 - 1) = radiusSq x - d := by
    simp [radiusSq, Finset.sum_sub_distrib]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have htail {t : ℝ} (ht : 0 ≤ t) (htd : t ≤ 2 * d) :
      (standardPointLaw d).real (B t) ≤ 2 * Real.exp (-(t ^ 2 / (16 * d))) := by
    have hl := Roadmap.chi_sum_lower_tail d hd t ht
    have hu := Roadmap.chi_sum_upper_tail d hd t ht htd
    have hs : B t ⊆ {x | t ≤ ∑ i, (x i ^ 2 - 1)} ∪ {x | t ≤ -∑ i, (x i ^ 2 - 1)} := by
      intro x hx
      change t ≤ |radiusSq x - d| at hx
      simp only [Set.mem_union, Set.mem_ofPred_eq, hc]
      rcases le_abs'.mp hx with hl | hu
      · right; linarith
      · exact Or.inl hu
    have he : Real.exp (-(t ^ 2 / (8 * d))) ≤ Real.exp (-(t ^ 2 / (16 * d))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    calc
      _ ≤ _ := measureReal_mono (μ := standardPointLaw d) hs
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := (add_le_add hu (hl.trans he)).trans_eq (two_mul _).symm
  have hp : MeasurePreserving Prod.fst (rowNoiseLaw d) (standardPointLaw d) :=
    measurePreserving_fst
  have hg : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d)
      (standardPointLaw d) := measurePreserving_fst.comp measurePreserving_snd
  have hu := measureReal_union_le (μ := rowNoiseLaw d)
    (Prod.fst ⁻¹' B a) ((fun z : RowNoise d => z.2.1) ⁻¹' B ((d : ℝ) / 2))
  have he : -(((d : ℝ) / 2) ^ 2 / (16 * d)) = -(d : ℝ) / 64 := by
    field_simp
    ring
  apply hu.trans
  apply add_le_add ((preimage_probability_le hp _).trans (htail ha.le (by linarith)))
  rw [← he]
  exact (preimage_probability_le hg _).trans (htail (by positivity) (by linarith))

/-- Except on a set of probability at most `3m exp(-d/512)`, each primary
squared radius lies in `[7d/8,2d]` and each ghost squared radius is at most `2d`. -/
theorem irregularRadii_prob_le {d m : ℕ} (hd : 0 < d) :
    (noiseLaw d m).real {z | ∃ i : Fin m, ¬(7 / 8 * (d : ℝ) ≤ radiusSq (z i).1 ∧
      radiusSq (z i).1 ≤ 2 * d ∧ radiusSq (z i).2.1 ≤ 2 * d)} ≤
      3 * (m : ℝ) * Real.exp (-(d : ℝ)/512) := by
  let μ := noiseLaw d m
  let L : Set (Fin d → ℝ) := {x | radiusSq x < 7 / 8 * (d : ℝ)}
  let U : Set (Fin d → ℝ) := {x | 2 * (d : ℝ) < radiusSq x}
  let a := Real.exp (-(d : ℝ)/512)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc (x : Fin d → ℝ) : ∑ j, (x j ^ 2 - 1) = radiusSq x - d := by
    simp [radiusSq, Finset.sum_sub_distrib]
  have hL : (standardPointLaw d).real L ≤ a := by
    have htail := Roadmap.chi_sum_lower_tail d hd ((d : ℝ)/8) (by positivity)
    have hsub : L ⊆ {x : Fin d → ℝ | (d : ℝ)/8 ≤ -∑ i, (x i ^ 2 - 1)} := by
      intro x hx
      change radiusSq x < 7 / 8 * (d : ℝ) at hx
      change (d : ℝ)/8 ≤ -∑ i, (x i ^ 2 - 1)
      rw [hc]
      linarith
    refine (measureReal_mono (μ := standardPointLaw d) hsub).trans (htail.trans ?_)
    apply Real.exp_le_exp.mpr
    field_simp
    nlinarith
  have hU : (standardPointLaw d).real U ≤ a := by
    have htail := Roadmap.chi_sum_upper_tail d hd d hd0.le (by linarith)
    have hsub : U ⊆ {x : Fin d → ℝ | (d : ℝ) ≤ ∑ i, (x i ^ 2 - 1)} := by
      intro x hx
      change 2 * (d : ℝ) < radiusSq x at hx
      change (d : ℝ) ≤ ∑ i, (x i ^ 2 - 1)
      rw [hc]
      linarith
    refine (measureReal_mono (μ := standardPointLaw d) hsub).trans (htail.trans ?_)
    apply Real.exp_le_exp.mpr
    field_simp
    nlinarith
  let E (i : Fin m) := {z : Fin m → RowNoise d | ¬(7 / 8 * (d : ℝ) ≤ radiusSq (z i).1 ∧
      radiusSq (z i).1 ≤ 2 * d ∧ radiusSq (z i).2.1 ≤ 2 * d)}
  have hi (i : Fin m) : μ.real (E i) ≤ 3*a := by
    let f (z : Fin m → RowNoise d) := (z i).1
    let g (z : Fin m → RowNoise d) := (z i).2.1
    have hef := measurePreserving_eval (fun _ : Fin m => rowNoiseLaw d) i
    have hf : MeasurePreserving f μ (standardPointLaw d) := measurePreserving_fst.comp hef
    have hg : MeasurePreserving g μ (standardPointLaw d) :=
      (measurePreserving_fst.comp measurePreserving_snd).comp hef
    have hsub : E i ⊆ f ⁻¹' L ∪ f ⁻¹' U ∪ g ⁻¹' U := by
      intro z hz
      simp only [E, f, g, U, L, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
      grind
    have h1 := (preimage_probability_le hf L).trans hL
    have h2 := (preimage_probability_le hf U).trans hU
    have h3 := (preimage_probability_le hg U).trans hU
    apply (measureReal_mono hsub).trans ((measureReal_union_le ..).trans ?_)
    have := measureReal_union_le (μ := μ) (f ⁻¹' L) (f ⁻¹' U)
    linarith
  have hm : {z : Fin m → RowNoise d | ∃ i, z ∈ E i} = ⋃ i, E i := by ext; simp
  change μ.real {z | ∃ i, z ∈ E i} ≤ _
  rw [hm]
  refine (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum (fun i _ => hi i)).trans ?_)
  simp [a]
  ring_nf
  exact le_rfl

/-! ## Summability over replacement locations -/

/-- In the critical window the cavity contains at least `d²/8` rows eventually. -/
theorem CriticalScale.eventually_quadratic_bounds {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    ∀ᶠ d : ℕ in atTop, (d : ℝ)^2 / 8 ≤ ((m d - 1 : ℕ) : ℝ) ∧ (m d : ℝ) ≤ (d : ℝ)^2 := by
  have ht : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually_interior, ht.eventually_ge_atTop (8 * (kappa + α + 3)),
    hm.eventually_lt_const (show α < α+1 by linarith), eventually_ge_atTop (1 : ℕ)]
    with d hi hbig hwindow hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h := (div_lt_iff₀ hd0).mp hwindow
  rw [center_expanded] at h
  constructor
  · rw [Nat.cast_sub (by omega : 1 ≤ m d), Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbig) hd0.le]
  · have hh : m d * 2 ≤ d * (d+1) := by
      have := hi.2.2.le
      exact (Nat.le_div_iff_mul_le (by decide)).mp this
    have hhr : (m d : ℝ) * 2 ≤ (d : ℝ) * (d + 1) := by exact_mod_cast hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) hd0.le]

private theorem nat_pow_mul_exp_tendsto (p : ℕ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun d : ℕ => (d : ℝ)^p * Real.exp (-(d : ℝ)/C)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) C⁻¹ (inv_pos.mpr hC)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, Real.rpow_natCast, div_eq_mul_inv, mul_comm] using h

/-- A union bound over pairs of row locations preserves exponential decay in the dimension. -/
theorem CriticalScale.sq_mul_exp_dimension_tendsto {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    {C : ℝ} (hC : 0 < C) :
    Tendsto (fun d : ℕ => (m d : ℝ)^2 * Real.exp (-(d : ℝ)/C)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (nat_pow_mul_exp_tendsto 4 hC)
  filter_upwards [hm.eventually_quadratic_bounds] with d h
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc (m d : ℝ)^2 ≤ ((d : ℝ)^2)^2 := by gcongr; exact h.2
       _ = _ := by ring

/-- The Wishart grid has `exp(O(d log d))` points. Multiplying by its size and
by the number of cavity locations preserves exponential decay in the cavity size. -/
theorem CriticalScale.grid_mul_exp_cavity_tendsto {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    {C : ℝ} (hC : 0 < C) :
    Tendsto (fun d : ℕ => (m d : ℝ) * ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ)^d *
      Real.exp (-((m d-1 : ℕ) : ℝ)/C)) atTop (𝓝 0) := by
  have hD : 0 < 32*C := by positivity
  have hexp := (nat_pow_mul_exp_tendsto 1 hD).eventually_lt_const (by norm_num : (0:ℝ) < 1/7)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (nat_pow_mul_exp_tendsto 2 hD)
  filter_upwards [hm.eventually_quadratic_bounds, hexp, eventually_ge_atTop (1 : ℕ)] with d h he hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hd0
  have hrt : Real.sqrt (d : ℝ) ≤ d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) hd0, sq_nonneg (Real.sqrt d - d)]
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.sqrt (d : ℝ))
  have hg : ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ≤ Real.exp ((d:ℝ)/(32*C)) := by
    rw [pow_one, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at he
    push_cast
    linarith
  rw [mul_assoc]
  apply mul_le_mul h.2 _ (by positivity) (by positivity)
  calc
    _ ≤ (Real.exp ((d:ℝ)/(32*C)))^d * Real.exp (-((m d-1 : ℕ) : ℝ)/C) := by gcongr
    _ = Real.exp (((d:ℝ)*((d:ℝ)/(32*C))) - ((m d-1 : ℕ) : ℝ)/C) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      field_simp [hC.ne']
      nlinarith [h.1, mul_nonneg (sub_nonneg.mpr hd1) hd0]

end EllipsoidFitting.CriticalCLT
