import roadmap.ellipsoid_clt_goe_mixed_lip
import roadmap.ellipsoid_clt_gaussian_path

/-!
# Exponential tails for mixed moments of degree up to four

Condition on the Gaussian probe whose positive part appears in the trace.
The remaining conditional means are explicit functions of single-probe
statistics. A union bound retains exponential decay uniformly over the
two scalar coefficients.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open TighterWindow Resolvent
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot
open private Offset.sections_bound from roadmap.ellipsoid_clt_offset_splitting
open private Resolvent.expect_odd Resolvent.inner_sym from roadmap.ellipsoid_clt_goe_positive_rate

variable {d n : ℕ} {a b t : ℝ}

private theorem factor_eq (g : MatE d) : factor g = average (fun x => x^1) g := by
  rw [avg_power,pow_one,factor,div_eq_mul_inv,mul_comm]

private theorem factor_mean (d : ℕ) : (∫ g, factor g ∂stdGaussian (MatE d)) = 0 := by
  simp_rw [factor_eq]
  rw [(power_integral d 1).2,Resolvent.expect_odd _ (by decide)]

theorem centered_one (g : MatE d) : centered g 1 = 2*(‖goePositive d g‖/d)^2 := by
  rw [centered,show average (posTest 1) g = _ from avg_positive g 1,pow_one]
  have h := Resolvent.inner_sym g _ (goePositive_psd g)
  conv at h => lhs; rhs; rw [← ofMat_toMat (goePositive d g)]
  rw [inner_ofMat,toMat_ofMat,frobInner,
    (symPart_isHermitian (toMat g)).isSymm.eq,goePositive_orthogonal] at h
  rw [normalized,positive,scale,smul_mul_assoc,mul_smul_comm,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,h]
  by_cases hd : d = 0
  · simp [hd]
  field_simp
  rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
  ring

def Base (d : ℕ) (t : ℝ) := {g : MatE d | g ∈ Good d ∧ |factor g| ≤ t ∧
  ∀ n ≤ 3, |centered g n - posMoment d n| ≤ t}

private theorem base_tail (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, (stdGaussian (MatE d)).real (Base d (log (d:ℝ)^k)⁻¹)ᶜ ≤
    46*exp (-((d:ℝ)/12500)) := by
  filter_upwards [stat_tail k,eventually_ge_atTop (2:ℕ)] with d hs hd
  have hd' : 0 < d := by omega
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd'
  let t := (log (d:ℝ)^k)⁻¹
  let E (n : ℕ) := {g : MatE d | t < |centered g n - posMoment d n|}
  have he (n : ℕ) (hn : n ∈ Finset.range 4) :
      (stdGaussian (MatE d)).real (E n) ≤ 8*exp (-((d:ℝ)/12500)) := by
    have he : (fun g : MatE d => centered g n) = stat n normalized positive := by
      funext g
      exact avg_positive g n
    change (stdGaussian (MatE d)).real
      {g | t < |centered g n - ∫ y, centered y n ∂stdGaussian (MatE d)|} ≤ _
    simp only [show ∀ g : MatE d, centered g n = _ from fun g => congrFun he g]
    exact (hs n (by simp at hn; omega) _ _ (small_normalized hd) (small_positive hd)).2
  have hu : (stdGaussian (MatE d)).real (⋃ i ∈ Finset.range 4, E i) ≤
      32*exp (-((d:ℝ)/12500)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum he).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have hf : (stdGaussian (MatE d)).real {g : MatE d | t < |factor g|} ≤
      8*exp (-((d:ℝ)/12500)) := by
    have he : stat 0 (fun _ : MatE d => 1) normalized = factor := by
      funext g
      rw [stat,pow_zero,one_mul,factor,div_eq_mul_inv,mul_comm]
    have h := (hs 0 (by decide) _ _ (small_const (M:=(1:Mat d)) (by rw [norm_one];norm_num))
      (small_normalized hd)).2
    rw [he,factor_mean] at h
    simpa only [sub_zero] using h
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (good_tail hd') ((measureReal_union_le _ _).trans (add_le_add hf hu))).trans_eq
      (by ring)))
  intro g hg
  by_contra hn
  simp only [mem_union,mem_compl_iff,mem_ofPred_eq,Set.mem_iUnion,E,Finset.mem_range] at hn
  push Not at hn
  exact hg ⟨hn.1,hn.2.1,fun i hi => hn.2.2 i (by omega)⟩

structure Accurate (g : MatE d) (t : ℝ) : Prop where
  good : g ∈ Good d
  fac : |factor g| ≤ t
  zero : |centered g 0 - 4/(3*π)| ≤ 2*t
  one : |centered g 1 - 1/2| ≤ 2*t
  two : |centered g 2 - 32/(15*π)| ≤ 2*t
  three : |centered g 3 - 1| ≤ 6*t

private theorem base_accurate (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ g ∈ Base d (log (d:ℝ)^k)⁻¹, Accurate g (log (d:ℝ)^k)⁻¹ := by
  filter_upwards [moment_zero_log k,moment_two_log k,Offset.log_eventually k,
    Offset.large_log 1,eventually_gt_atTop (0:ℕ)] with d h0 h2 hL hp hd
  have hi : 0 < log d := by linarith
  have hD : (d:ℝ)⁻¹ ≤ (log (d:ℝ)^k)⁻¹ := (inv_anti₀ (by positivity) hL)
  have hu : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hv : (d:ℝ)⁻¹ ^ 2 ≤ (d:ℝ)⁻¹ := by nlinarith [show (0:ℝ) ≤ (d:ℝ)⁻¹ by positivity]
  rintro g ⟨hg,hf,h⟩
  have hz := h 0 (by decide)
  have ho := h 1 (by decide)
  have ht := h 2 (by decide)
  have hr := h 3 (by decide)
  rw [moment_one hd] at ho
  rw [moment_three hd] at hr
  have hn : (0:ℝ) ≤ (d:ℝ)⁻¹ := by positivity
  refine ⟨hg,hf,?_,?_,?_,?_⟩
  · linarith only [abs_sub_le (centered g 0) (posMoment d 0) (4/(3*π)),h0,hz,hD,hn]
  · rw [abs_le] at ho ⊢; constructor <;> linarith only [ho,hD,hn]
  · linarith only [abs_sub_le (centered g 2) (posMoment d 2) (32/(15*π)),h2,ht,hD,hn]
  · rw [abs_le] at hr ⊢; constructor <;> linarith only [hr,hD,hn,hv,sq_nonneg ((d:ℝ)⁻¹)]

private theorem mul_abs {u x y : ℝ} (hu : |u| ≤ 1) (h : |x| ≤ y) : |u*x| ≤ y := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans h

private theorem conditional_close (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ht : t ≤ 1)
    (hd : (d:ℝ)⁻¹ ≤ t) {g : MatE d} (hg : Accurate g t) (hn : n ≤ 3) :
    |conditional n a b g - limit n a b| ≤ 22*t := by
  have hD : 0 ≤ (d:ℝ)⁻¹ := by positivity
  have ht' : 0 ≤ t := hD.trans hd
  have hz : |centered g 0| ≤ 3 := by
    have he : |4/(3*π)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 4/(3*π)),div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    linarith only [abs_sub_abs_le_abs_sub (centered g 0) (4/(3*π)),he,hg.zero,ht]
  have ho : |centered g 1| ≤ 3 := by
    have he : |(1:ℝ)/2| ≤ 1 := by norm_num
    linarith only [abs_sub_abs_le_abs_sub (centered g 1) (1/2),he,hg.one,ht]
  have ha2 : |a^2| ≤ 1 := by simpa only [sq] using mul_abs ha ha
  have hb2 : |b^2| ≤ 1 := by simpa only [sq] using mul_abs hb hb
  have ha3 : |a^3| ≤ 1 := by rw [pow_succ];exact mul_abs ha2 ha
  have hb3 := mul_abs ha hb2
  interval_cases n
  · exact hg.zero.trans (by linarith)
  · rw [conditional,limit,show a*centered g 1-a/2 = a*(centered g 1-1/2) by ring]
    exact (mul_abs ha hg.one).trans (by linarith)
  · have he : |(d:ℝ)⁻¹*centered g 0| ≤ t*3 := by
      rw [abs_mul,abs_of_nonneg hD]
      exact mul_le_mul hd hz (abs_nonneg _) ht'
    rw [conditional,limit,show a^2*centered g 2+b^2*(1+(d:ℝ)⁻¹)*centered g 0-
      (a^2*(32/(15*π))+b^2*(4/(3*π))) =
      a^2*(centered g 2-32/(15*π)) + b^2*(centered g 0-4/(3*π)+(d:ℝ)⁻¹*centered g 0) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (mul_abs ha2 hg.two)
      (mul_abs hb2 ((abs_add_le _ _).trans (add_le_add hg.zero he)))).trans (by linarith))
  · have he : |3*(d:ℝ)⁻¹*centered g 1| ≤ 3*t*3 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*(d:ℝ)⁻¹)]
      exact mul_le_mul (by linarith) ho (abs_nonneg _) (by positivity)
    have hf : |centered g 0*factor g| ≤ 3*t := by
      rw [abs_mul];exact mul_le_mul hz hg.fac (abs_nonneg _) (by norm_num)
    have ho' : |2*(centered g 1-1/2)| ≤ 4*t := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith only [hg.one]
    rw [conditional,limit,show a^3*centered g 3+a*b^2*((2+3*(d:ℝ)⁻¹)*centered g 1+
      centered g 0*factor g)-(a^3+a*b^2) =
      a^3*(centered g 3-1) + a*b^2*(2*(centered g 1-1/2) + 3*(d:ℝ)⁻¹*centered g 1 +
      centered g 0*factor g) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (mul_abs ha3 hg.three)
      (mul_abs hb3 ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ho' he)) hf)))).trans (by linarith))
    all_goals decide

theorem obs_cont (d n : ℕ) (a b : ℝ) :
    Continuous (fun p : MatE d × MatE d => obs n a b p.1 p.2) := by
  have ht := continuous_toMat (d:=d)
  have hu := (goePositive_lipschitz d).continuous
  unfold obs normalized symPart positive
  fun_prop

def Deviates (d : ℕ) (a b t : ℝ) :=
  {p : MatE d × MatE d | ∃ n ≤ 3, t < |obs n a b p.1 p.2 - limit n a b|}

theorem dev_meas (d : ℕ) (a b t : ℝ) : MeasurableSet (Deviates d a b t) := by
  simp only [Deviates,ofPred_exists,ofPred_and]
  refine MeasurableSet.iUnion fun n => MeasurableSet.inter (by by_cases h : n ≤ 3 <;> simp [h]) ?_
  exact measurableSet_lt measurable_const (((obs_cont d n a b).sub continuous_const).abs.measurable)

private theorem dev_conditional (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
    ∀ g ∈ Base d (log (d:ℝ)^k)⁻¹,
      (stdGaussian (MatE d)).real (Prod.mk g ⁻¹' Deviates d a b (23*(log (d:ℝ)^k)⁻¹)) ≤
        32*exp (-((d:ℝ)/12500)) := by
  filter_upwards [stat_tail k,base_accurate k,Offset.large_log 1,Offset.log_eventually k,
    eventually_ge_atTop (2:ℕ)] with d hs hu hL hp hd
  intro a b ha hb g hg
  have ht : 1 ≤ log (d:ℝ)^k := one_le_pow₀ hL
  have hD : (d:ℝ)⁻¹ ≤ (log (d:ℝ)^k)⁻¹ := inv_anti₀ (by linarith) hp
  have hm := hu g hg
  let E (n : ℕ) := {h : MatE d | (log (d:ℝ)^k)⁻¹ < |obs n a b g h - conditional n a b g|}
  have he (n : ℕ) (hn : n ∈ Finset.range 4) :
      (stdGaussian (MatE d)).real (E n) ≤ 8*exp (-((d:ℝ)/12500)) := by
    have hn' : n ≤ 3 := by simp at hn;omega
    have h := hs n hn' _ _ (small_mix hd hm.good ha hb)
      (small_const ((small_positive hd).bounded g hm.good))
    change Integrable (obs n a b g) _ ∧ _ at h
    unfold E
    rw [← conditional_mean (by omega) n hn' a b g h.1]
    exact h.2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le (Finset.range 4) E).trans
    ((Finset.sum_le_sum he).trans_eq ?_))
  · rintro h ⟨n,hn,hy⟩
    refine Set.mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (by omega),?_⟩
    change (log (d:ℝ)^k)⁻¹ < |obs n a b g h - conditional n a b g|
    have hc := conditional_close ha hb (inv_le_one_of_one_le₀ ht) hD hm hn
    change 23*(log (d:ℝ)^k)⁻¹ < |obs n a b g h - limit n a b| at hy
    linarith only [hy,hc,abs_sub_le (obs n a b g h) (conditional n a b g) (limit n a b)]
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
    ring

theorem Accurate.norm {g : MatE d} (hg : Accurate g t) :
    |‖goePositive d g‖/d - 1/2| ≤ 2*t := by
  have ho := hg.one
  rw [centered_one] at ho
  have h : 0 ≤ ‖goePositive d g‖/d := by positivity
  refine le_trans ?_ ho
  rw [show 2*(‖goePositive d g‖/d)^2 - 1/2 =
    (‖goePositive d g‖/d - 1/2)*(2* (‖goePositive d g‖/d)+1) by ring,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [le_abs_self (2*(‖goePositive d g‖/d)+1)])

def Joint (d : ℕ) (a b t : ℝ) :=
  {p : MatE d × MatE d | p.1 ∈ Good d ∧ |‖goePositive d p.1‖/d - 1/2| ≤ t ∧
    ∀ n ≤ 3, |obs n a b p.1 p.2 - limit n a b| ≤ t}

theorem joint_meas (d : ℕ) (a b t : ℝ) : MeasurableSet (Joint d a b t) := by
  have h : Joint d a b t = (Prod.fst ⁻¹' Good d) ∩
      {p : MatE d × MatE d | |‖goePositive d p.1‖/d-1/2| ≤ t} ∩ (Deviates d a b t)ᶜ := by
    ext p
    simp [Joint,Deviates,and_assoc]
  rw [h]
  refine MeasurableSet.inter (MeasurableSet.inter ((good_meas d).preimage measurable_fst)
    (measurableSet_le ?_ measurable_const)) (dev_meas _ _ _ _).compl
  have hc := (goePositive_lipschitz d).continuous
  fun_prop

/-- The quantitative mixed moment bound for the words containing a
single positive part, with arbitrary logarithmic precision. -/
theorem joint_tail (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      (GaussianPath.pairLaw (MatE d)).real (Joint d a b (log (d:ℝ)^k)⁻¹)ᶜ ≤
        78*exp (-((d:ℝ)/12500)) := by
  filter_upwards [base_tail (k+1),base_accurate (k+1),dev_conditional (k+1),
    Offset.large_log 23] with d ht hu hc hL
  intro a b ha hb
  have hp : 0 < log d := by linarith
  have hq : 23*(log (d:ℝ)^(k+1))⁻¹ ≤ (log (d:ℝ)^k)⁻¹ := by
    rw [pow_succ]
    field_simp
    exact hL
  rw [show (78:ℝ)*exp (-((d:ℝ)/12500)) = 46*exp (-((d:ℝ)/12500)) +
    32*exp (-((d:ℝ)/12500)) by ring]
  refine Offset.sections_bound (joint_meas _ _ _ _).compl (by positivity) ht ?_
  intro g hg
  have h := notMem_compl_iff.mp hg
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hc _ _ ha hb g h)
  intro x hx
  by_contra hh
  refine hx ⟨(hu _ h).good,(hu _ h).norm.trans (le_trans ?_ hq),fun n hn => le_trans ?_ hq⟩
  · gcongr;norm_num
  · exact le_of_not_gt fun h' => hh ⟨n,hn,h'⟩

end EllipsoidFitting.CriticalCLT.GOE.Mixed
