import roadmap.ellipsoid_clt_goe_trace_word

/-!
# Mixed trace words with more than one positive factor

Cyclic permutation leaves eleven non-pure-Gaussian words through degree
four. The alternating word uses the covariance contraction with the same
positive part in the two intervening positions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open TighterWindow Resolvent
open private Offset.spectral_mul from roadmap.ellipsoid_clt_offset_spectral
open private Resolvent.normalized_neg from roadmap.ellipsoid_clt_goe_resolvent
open private twice_angle pos_comm sym_mean from roadmap.ellipsoid_clt_goe_contraction

variable {d : ℕ} {a b : ℝ}

def shape : ℕ → List Bool
  | 0 => [false]
  | 1 => [true,false]
  | 2 => [true,true,false]
  | 3 => [true,true,true,false]
  | 4 => [false,false]
  | 5 => [false,false,false]
  | 6 => [false,false,false,false]
  | 7 => [true,false,false]
  | 8 => [true,false,false,false]
  | 9 => [true,true,false,false]
  | _ => [true,false,true,false]

theorem shape_length {n : ℕ} (hn : n ≤ 10) : (shape n).length ≤ 4 := by
  interval_cases n <;> decide

def reference (a b : ℝ) : ℕ → ℝ
  | 0 => 4/(3*π)
  | 1 => a/2
  | 2 => a^2*(32/(15*π)) + b^2*(4/(3*π))
  | 3 => a^3+a*b^2
  | 4 => 1/2
  | 5 => 32/(15*π)
  | 6 => 1
  | 7 => a*(32/(15*π))
  | 8 => a
  | 9 => a^2 + b^2/2
  | _ => a^2 + b^2*(4/(3*π))^2

def expected (a b : ℝ) (g : MatE d) : ℕ → ℝ
  | 0 => conditional 0 a b g
  | 1 => conditional 1 a b g
  | 2 => conditional 2 a b g
  | 3 => conditional 3 a b g
  | 4 => centered g 1
  | 5 => centered g 2
  | 6 => centered g 3
  | 7 => a*centered g 2
  | 8 => a*centered g 3
  | 9 => a^2*centered g 3 + b^2*(1+(d:ℝ)⁻¹)*centered g 1
  | _ => a^2*centered g 3 + b^2*((d:ℝ)⁻¹*centered g 1+(centered g 0)^2)

private theorem pos_sq (g : MatE d) : positive g ^ 2 = normalized g * positive g := by
  rw [sq,positive_spec,normalized_spectral,Offset.spectral_mul,Offset.spectral_mul]
  congr 1
  ext i
  change max (eig g i) 0 * max (eig g i) 0 = eig g i * max (eig g i) 0
  rcases le_total 0 (eig g i) with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h,mul_zero,mul_zero]

theorem pos_pow (g : MatE d) (k : ℕ) : positive g ^ (k+1) = normalized g ^ k * positive g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,Matrix.mul_assoc,← sq,pos_sq,← Matrix.mul_assoc,← pow_succ]

theorem centered_eq (g : MatE d) (k : ℕ) :
    centered g k = (d:ℝ)⁻¹ * (positive g ^ (k+1)).trace := by
  rw [pos_pow];exact avg_positive g k

private theorem single {k : ℕ} (hk : k ≤ 3) (a b : ℝ) (g h : MatE d) :
    raw (shape k) a b g h = obs k a b g h := by
  interval_cases k <;> simp [raw,shape,value,word,rotated,obs,pow_succ,Matrix.mul_assoc]

private theorem pure {k : ℕ} (hk : k ≤ 2) (a b : ℝ) (g h : MatE d) :
    raw (shape (4+k)) a b g h = centered g (k+1) := by
  rw [centered_eq]
  interval_cases k <;> simp [raw,shape,value,word,pow_succ,Matrix.mul_assoc]

private theorem linear_pair {k : ℕ} (hk : k ≤ 1) (a b : ℝ) (g h : MatE d) :
    raw (shape (7+k)) a b g h + raw (shape (7+k)) a b g (-h) =
      2*a*centered g (k+2) := by
  have he (y : MatE d) : raw (shape (7+k)) a b g y =
      (d:ℝ)⁻¹*((rotated a b g y)*(positive g ^ (k+2))).trace := by
    interval_cases k <;> simp [raw,shape,value,word,pow_succ,Matrix.mul_assoc]
  have hq : normalized g * positive g ^ (k+2) = positive g ^ (k+2+1) := by
    rw [pos_pow,pos_pow,← Matrix.mul_assoc,← pow_succ']
  rw [he,he,← mul_add,← trace_add,← add_mul,rotated,rotated,Resolvent.normalized_neg,
    smul_neg,← sub_eq_add_neg,show ∀ X Y : Mat d, X+Y+(X-Y) = X+X by intros; abel,
    add_mul,trace_add,smul_mul_assoc,trace_smul,smul_eq_mul,hq,centered_eq]
  ring

private theorem quadratic_pair (a b : ℝ) (g h : MatE d) :
    raw (shape 9) a b g h + raw (shape 9) a b g (-h) =
      2*(a^2*centered g 3 + b^2*((d:ℝ)⁻¹*(positive g ^ 2 * normalized h ^ 2).trace)) := by
  have he (y : MatE d) : raw (shape 9) a b g y =
      (d:ℝ)⁻¹*((rotated a b g y)^2*(positive g ^ 2)).trace := by
    simp [raw,shape,value,word,sq,Matrix.mul_assoc]
  have hq : normalized g ^ 2 * positive g ^ 2 = positive g ^ 4 := by
    rw [pos_pow g 1,pos_pow g 3,← Matrix.mul_assoc,← pow_add]
  rw [he,he,← mul_add,← trace_add,← add_mul,rotated,rotated,Resolvent.normalized_neg,
    smul_neg,← sub_eq_add_neg,twice_angle,smul_mul_assoc,trace_smul,smul_eq_mul,add_mul,
    trace_add,_root_.smul_pow,_root_.smul_pow,smul_mul_assoc,smul_mul_assoc,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,hq,trace_mul_comm (normalized h ^ 2),centered_eq]
  ring

private theorem alternating_pair (a b : ℝ) (g h : MatE d) :
    raw (shape 10) a b g h + raw (shape 10) a b g (-h) =
      2*(a^2*centered g 3 + b^2*((d:ℝ)⁻¹*(positive g * (normalized h * positive g *
        normalized h)).trace)) := by
  have he (y : MatE d) : raw (shape 10) a b g y =
      (d:ℝ)⁻¹*((a • (normalized g * positive g) + b • (normalized y * positive g))^2).trace := by
    simp [raw,shape,value,word,rotated,add_mul,sq,Matrix.mul_assoc]
  have hq : (normalized g * positive g)^2 = positive g ^ 4 := by
    rw [← pos_sq,← pow_mul]
  have hw : ((normalized h * positive g)^2).trace =
      (positive g * (normalized h * positive g * normalized h)).trace := by
    rw [sq,← Matrix.mul_assoc,trace_mul_comm]
  rw [he,he,← mul_add,← trace_add,Resolvent.normalized_neg,neg_mul,smul_neg,← sub_eq_add_neg,
    twice_angle,trace_smul,smul_eq_mul,trace_add,_root_.smul_pow,_root_.smul_pow,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,hq,hw,centered_eq]
  ring

private theorem quadratic_mean (hd : 0 < d) (g : MatE d)
    (hi : Integrable (raw (shape 9) a b g) (stdGaussian (MatE d))) :
    (∫ y, raw (shape 9) a b g y ∂stdGaussian (MatE d)) = expected a b g 9 := by
  have h := sym_mean hi
  simp_rw [quadratic_pair] at h
  have hq := square_mean hd (positive g ^ 2)
  rw [integral_const_mul,integral_add (integrable_const _) ((hq.1.const_mul _).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,hq.2] at h
  rw [expected,centered_eq g 1]
  linarith only [h]

private theorem alternating_mean (hd : 0 < d) (g : MatE d)
    (hi : Integrable (raw (shape 10) a b g) (stdGaussian (MatE d))) :
    (∫ y, raw (shape 10) a b g y ∂stdGaussian (MatE d)) = expected a b g 10 := by
  have h := sym_mean hi
  simp_rw [alternating_pair] at h
  have hq := contraction hd (positive g) (positive g)
  have hs : (positive g).IsSymm := by rw [positive_spec]; exact specMat_isSymm _ _
  rw [integral_const_mul,integral_add (integrable_const _) ((hq.1.const_mul _).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,hq.2,
    frobInner,hs.eq,← sq] at h
  change _ = a^2*centered g 3 + b^2*((d:ℝ)⁻¹*centered g 1+(centered g 0)^2)
  rw [centered_eq g 1,centered_eq g 0,pow_one]
  linarith only [h]

private theorem linear_mean (g : MatE d) {k : ℕ} (hk : k ≤ 1)
    (hi : Integrable (raw (shape (7+k)) a b g) (stdGaussian (MatE d))) :
    (∫ y, raw (shape (7+k)) a b g y ∂stdGaussian (MatE d)) = expected a b g (7+k) := by
  have h := sym_mean hi
  simp_rw [linear_pair hk] at h
  rw [integral_const,probReal_univ,one_smul] at h
  have he : expected a b g (7+k) = a*centered g (k+2) := by interval_cases k <;> rfl
  rw [he]
  linarith only [h]

theorem raw_mean (hd : 0 < d) (g : MatE d) {n : ℕ} (hn : n ≤ 10)
    (hi : Integrable (raw (shape n) a b g) (stdGaussian (MatE d))) :
    (∫ y, raw (shape n) a b g y ∂stdGaussian (MatE d)) = expected a b g n := by
  by_cases h : n ≤ 3
  · have he : raw (shape n) a b g = obs n a b g := funext (single h a b g)
    rw [he] at hi ⊢
    rw [conditional_mean hd n h a b g hi]
    interval_cases n <;> rfl
  by_cases h' : n ≤ 6
  · obtain ⟨k,rfl⟩ : ∃ k, n = 4+k := ⟨n-4,by omega⟩
    have hk : k ≤ 2 := by omega
    simp_rw [pure hk]
    rw [integral_const,probReal_univ,one_smul]
    interval_cases k <;> rfl
  have hn' : 7 ≤ n := by omega
  interval_cases n
  · exact linear_mean g (k:=0) (by decide) hi
  · exact linear_mean g (k:=1) (by decide) hi
  · exact quadratic_mean hd g hi
  · exact alternating_mean hd g hi

open private conditional_close mul_abs from roadmap.ellipsoid_clt_goe_mixed_rate

theorem expected_close {t : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ht : t ≤ 1)
    (hd : (d:ℝ)⁻¹ ≤ t) {g : MatE d} (hg : Accurate g t) {n : ℕ} (hn : n ≤ 10) :
    |expected a b g n - reference a b n| ≤ 22*t := by
  by_cases h : n ≤ 3
  · have hu := conditional_close ha hb ht hd hg h
    interval_cases n <;> exact hu
  have hD : 0 ≤ (d:ℝ)⁻¹ := by positivity
  have ht' : 0 ≤ t := hD.trans hd
  have hb' : |4/(3*π)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 4/(3*π)),div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hz : |centered g 0| ≤ 3 := by
    linarith only [abs_sub_abs_le_abs_sub (centered g 0) (4/(3*π)),hb',hg.zero,ht]
  have ho : |centered g 1| ≤ 3 := by
    have he : |(1:ℝ)/2| ≤ 1 := by norm_num
    linarith only [abs_sub_abs_le_abs_sub (centered g 1) (1/2),he,hg.one,ht]
  have ha2 : |a^2| ≤ 1 := by simpa only [sq] using mul_abs ha ha
  have hb2 : |b^2| ≤ 1 := by simpa only [sq] using mul_abs hb hb
  have he : |(d:ℝ)⁻¹*centered g 1| ≤ t*3 := by
    rw [abs_mul,abs_of_nonneg hD]
    exact mul_le_mul hd ho (abs_nonneg _) ht'
  have hf : |(centered g 0)^2-(4/(3*π))^2| ≤ 8*t := by
    rw [sq_sub_sq,abs_mul]
    exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add hz hb')) hg.zero
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h3 : |a^2*(centered g 3-1)| ≤ 6*t := mul_abs ha2 hg.three
  have hn' : 4 ≤ n := by omega
  interval_cases n
  · exact hg.one.trans (by linarith)
  · exact hg.two.trans (by linarith)
  · exact hg.three.trans (by linarith)
  · rw [expected,reference,← mul_sub]
    exact (mul_abs ha hg.two).trans (by linarith)
  · rw [expected,reference,show a*centered g 3 - a = a*(centered g 3-1) by ring]
    exact (mul_abs ha hg.three).trans (by linarith)
  · rw [expected,reference,show a^2*centered g 3 + b^2*(1+(d:ℝ)⁻¹)*centered g 1-
      (a^2+b^2/2) = a^2*(centered g 3-1) + b^2*((d:ℝ)⁻¹*centered g 1+(centered g 1-1/2)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h3
      (mul_abs hb2 ((abs_add_le _ _).trans (add_le_add he hg.one)))).trans (by linarith))
  · change |a^2*centered g 3 + b^2*((d:ℝ)⁻¹*centered g 1+(centered g 0)^2)-
      (a^2+b^2*(4/(3*π))^2)| ≤ _
    rw [show a^2*centered g 3 + b^2*((d:ℝ)⁻¹*centered g 1+(centered g 0)^2)-
      (a^2+b^2*(4/(3*π))^2) = a^2*(centered g 3-1) +
        b^2*((d:ℝ)⁻¹*centered g 1+((centered g 0)^2-(4/(3*π))^2)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h3
      (mul_abs hb2 ((abs_add_le _ _).trans (add_le_add he hf)))).trans (by linarith))

open private base_tail base_accurate from roadmap.ellipsoid_clt_goe_mixed_rate
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot
open private Offset.sections_bound from roadmap.ellipsoid_clt_offset_splitting

def Certified (d : ℕ) (a b t : ℝ) :=
  {p : MatE d × MatE d | p.1 ∈ Good d ∧ |‖goePositive d p.1‖/d - 1/2| ≤ t ∧
    ∀ n ≤ 10, |raw (shape n) a b p.1 p.2 - reference a b n| ≤ t}

theorem certified_meas (d : ℕ) (a b t : ℝ) : MeasurableSet (Certified d a b t) := by
  simp only [Certified,ofPred_and,ofPred_forall]
  refine ((good_meas d).preimage measurable_fst).inter ((measurableSet_le ?_ measurable_const).inter
    (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (((raw_cont (shape n) d a b).sub continuous_const).abs.measurable)
        measurable_const))
  have hc := (goePositive_lipschitz d).continuous
  fun_prop

theorem certified_tail (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      (GaussianPath.pairLaw (MatE d)).real (Certified d a b (log (d:ℝ)^k)⁻¹)ᶜ ≤
        134*exp (-((d:ℝ)/12500)) := by
  filter_upwards [raw_tail (k+1),base_tail (k+1),base_accurate (k+1),
    Offset.large_log 23,Offset.log_eventually (k+1),eventually_gt_atTop (0:ℕ)]
    with d hs ht hu hL hD hd
  intro a b ha hb
  let t := (log (d:ℝ)^(k+1))⁻¹
  have hp : 0 < log d := by linarith
  have hq : 23*t ≤ (log (d:ℝ)^k)⁻¹ := by
    unfold t
    rw [pow_succ]
    field_simp
    exact hL
  have h1 : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h2 : (d:ℝ)⁻¹ ≤ t := inv_anti₀ (by positivity) hD
  rw [show (134:ℝ)*exp (-((d:ℝ)/12500)) = 46*exp (-((d:ℝ)/12500)) +
    88*exp (-((d:ℝ)/12500)) by ring]
  refine Offset.sections_bound (certified_meas _ _ _ _).compl (by positivity) ht ?_
  intro g hg
  have h := notMem_compl_iff.mp hg
  have hA := hu g h
  let E (n : ℕ) := {y : MatE d | t < |raw (shape n) a b g y - expected a b g n|}
  have he (n : ℕ) (hn : n ∈ Finset.range 11) :
      (stdGaussian (MatE d)).real (E n) ≤ 8*exp (-((d:ℝ)/12500)) := by
    have hn' : n ≤ 10 := by simp at hn;omega
    have hh := hs a b ha hb g hA.good (shape n) (shape_length hn')
    unfold E
    rw [← raw_mean hd g hn' hh.1]
    exact hh.2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (Finset.range 11) E).trans ((Finset.sum_le_sum he).trans_eq ?_))
  · intro y hy
    by_contra hz
    refine hy ⟨hA.good,hA.norm.trans (le_trans ?_ hq),fun n hn => le_trans ?_ hq⟩
    · unfold t;gcongr;norm_num
    · have hw : |raw (shape n) a b g y - expected a b g n| ≤ t := le_of_not_gt
        fun ht => hz (Set.mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (by omega),ht⟩)
      exact (abs_sub_le _ (expected a b g n) _).trans
        ((add_le_add hw (expected_close ha hb h1 h2 hA hn)).trans_eq (by ring))
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
    ring

end EllipsoidFitting.CriticalCLT.GOE.Mixed
