import roadmap.ellipsoid_clt_goe_rate
import roadmap.ellipsoid_clt_row_powers

/-!
# Concentrating GOE traces of growing degree

Normalize the trace by an exponential factor in its degree. This gives
a one-Lipschitz function on the operator ball. The two-trace estimate
controls the error in the mean upon extending to the full Gaussian space.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow Spectral Graph.OriginalEstimatesProof
namespace GOE
open Graph.MPInsertion.GaussianIBP Graph.GaussianLinearHilbertMoment Graph.GaussianQuadratic

variable {d : ℕ}

/-! ## Lipschitz estimate on the operator ball -/

open private RowVariation.frob_left RowVariation.frob_right from roadmap.ellipsoid_clt_row_frequency

theorem normalized_probe (g : MatE d) : normalized g = √2 • probeMatrix g := by
  rw [probeMatrix,smul_smul,normalized,div_eq_mul_inv]
  rfl

theorem normalized_norm {g : MatE d} (hg : ‖probeMatrix g‖ ≤ 2) : ‖normalized g‖ ≤ 4 := by
  rw [normalized_probe,norm_smul,Real.norm_of_nonneg (by positivity)]
  nlinarith [show √2 ≤ 2 by rw [Real.sqrt_le_iff];norm_num,Real.sqrt_nonneg 2]

private theorem mul_left (A B : Mat d) : ‖ofMat (A*B)‖ ≤ ‖A‖*‖ofMat B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,norm_sq_ofMat,norm_sq_ofMat]
  exact RowVariation.frob_left _ _

private theorem mul_right (A B : Mat d) : ‖ofMat (A*B)‖ ≤ ‖B‖*‖ofMat A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,norm_sq_ofMat,norm_sq_ofMat]
  exact RowVariation.frob_right _ _

private theorem power_distance (hd : 0 < d) {A B : Mat d} (ha : ‖A‖ ≤ 4) (hb : ‖B‖ ≤ 4)
    (n : ℕ) : ‖ofMat (A^n-B^n)‖ ≤ 8^n*‖ofMat (A-B)‖ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  induction n with
  | zero => simp [show ofMat (0:Mat d) = 0 by rfl]
  | succ n ih =>
    have he : ofMat (A^(n+1)-B^(n+1)) =
        ofMat (A*(A^n-B^n)) + ofMat ((A-B)*B^n) := by
      rw [pow_succ',pow_succ',Matrix.mul_sub,Matrix.sub_mul]
      change _ = ofMat (_ + _)
      rw [sub_add_sub_cancel]
    have hB : ‖B^n‖ ≤ 8^n := (norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _)
    rw [he,pow_succ]
    exact (norm_add_le _ _).trans ((add_le_add
      ((mul_left _ _).trans (mul_le_mul ha ih (norm_nonneg _) (by norm_num)))
      ((mul_right _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))).trans
      (by linarith [show 0 ≤ 8^n*‖ofMat (A-B)‖ by positivity]))

private theorem normalized_distance (g h : MatE d) :
    ‖ofMat (normalized g-normalized h)‖ ≤ √2/√d*‖g-h‖ := by
  unfold normalized
  rw [← smul_sub]
  change ‖(√2/√d) • (ofMat (symPart (toMat g))-ofMat (symPart (toMat h)))‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by positivity),← ofMat_symPart_sub]
  exact mul_le_mul_of_nonneg_left (symPart_norm _) (by positivity)

theorem trace_frob_bound (A : Mat d) : |A.trace| ≤ √d*‖ofMat A‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,sq_sqrt (by positivity),norm_sq_ofMat]
  exact trace_sq_le_frob _

def powerStat (n : ℕ) (g : MatE d) := (normalized g ^ n).trace / (64:ℝ)^n

theorem powerStat_lipschitz (hd : 0 < d) (n : ℕ) :
    LipschitzOnWith 1 (powerStat n (d := d)) {g | ‖probeMatrix g‖ ≤ 2} := by
  refine LipschitzOnWith.of_dist_le_mul fun g hg h hh => ?_
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm,powerStat,powerStat]
  by_cases hn : n = 0
  · simp [hn]
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : √2*8^n ≤ (64:ℝ)^n := by
    rw [show (64:ℝ) = 8*8 by norm_num,mul_pow]
    exact mul_le_mul_of_nonneg_right ((show √2 ≤ 8 by rw [Real.sqrt_le_iff];norm_num).trans
      (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (show 1 ≤ n by omega))) (by positivity)
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (64:ℝ)^n),div_le_iff₀ (by positivity),
    ← trace_sub]
  refine (trace_frob_bound _).trans ((mul_le_mul_of_nonneg_left
    ((power_distance hd (normalized_norm hg) (normalized_norm hh) n).trans
      (mul_le_mul_of_nonneg_left (normalized_distance g h) (by positivity))) (by positivity)).trans ?_)
  field_simp
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg (g-h))]

/-! ## Moments of the normalized trace -/

theorem powerStat_continuous (n : ℕ) : Continuous (powerStat n (d := d)) := by
  have ht := continuous_toMat (d := d)
  unfold powerStat normalized symPart
  fun_prop

private theorem stat_polynomial (hd : 0 < d) (n : ℕ) (z : Idx d → ℝ) :
    powerStat n (WithLp.toLp 2 z) = ((d:ℝ)/64^n)*MvPolynomial.eval z (T d n) := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : MvPolynomial.eval z (H d ^ n).trace = (normalized (WithLp.toLp 2 z) ^ n).trace := by
    rw [← eval_H, ← map_pow]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, evalPolyMatrix_apply]
  rw [T,map_mul,MvPolynomial.eval_C,he,powerStat]
  field_simp

private theorem powerStat_moment (hd : 0 < d) (n j : ℕ) :
    Integrable (fun g => powerStat n g ^ j) (stdGaussian (MatE d)) ∧
    (∫ g, powerStat n g ^ j ∂stdGaussian (MatE d)) =
      ((d:ℝ)/64^n)^j * expect d ((T d n)^j) := by
  let μ := iidGaussian (Idx d) 1
  have hm : MeasurePreserving (WithLp.toLp 2) μ (stdGaussian (MatE d)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have hc : Continuous (fun g : MatE d => powerStat n g ^ j) := ((powerStat_continuous (d := d) n).pow j)
  rw [← hm.map_eq,integrable_map_measure hc.aestronglyMeasurable hm.measurable.aemeasurable,
    integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [stat_polynomial hd,mul_pow,← map_pow (MvPolynomial.eval _)]
  refine ⟨(integrable_iid_polynomial_eval 1 _).const_mul _,?_⟩
  rw [integral_const_mul]
  rfl

private theorem stat_second (hd : 0 < d) (n : ℕ) (hl : (2*(n:ℝ)+2)^5 ≤ d) :
    (∫ g, powerStat n g ^ 2 ∂stdGaussian (MatE d)) ≤ 2*(d:ℝ)^2 := by
  let N := 2*n+2
  have hN : 1 ≤ N := by unfold N;omega
  have hN' : (N:ℝ)^5 ≤ d := by unfold N;push_cast;exact hl
  have h := product_rate hd hN hN' [n,n] (by simp [N];omega)
  have hx : (N:ℝ)/d ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hd : 0 < (d:ℝ))]
    exact (show (N:ℝ) ≤ N^5 by
      simpa using pow_le_pow_right₀ (by exact_mod_cast hN : 1 ≤ (N:ℝ)) (show 1 ≤ (5:ℕ) by decide)).trans hN'
  have ht := h.trans (mul_le_of_le_one_left (productBound_pos _).le hx)
  have hs : expect d (M d [n,n]) ≤ 2*productBound [n,n] := by
    linarith only [(abs_le.mp ht).2,(abs_le.mp (reference_bound [n,n])).2]
  simp only [M,productBound,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,← sq] at hs
  have hm : envelope n ≤ (64:ℝ)^n := (envelope_upper n).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  rw [(powerStat_moment hd n 2).2]
  exact (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (envelope_pos _).le hm 2) (by norm_num))) (by positivity)).trans_eq
    (by field_simp)

private theorem stat_mean (hd : 0 < d) (n : ℕ) (hl : ((n:ℝ)+1)^5 ≤ d) :
    |(∫ g, powerStat n g ∂stdGaussian (MatE d)) -
      (d:ℝ)/64^n * unitSemicircleMoment n| ≤ n+1 := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := (powerStat_moment hd n 1).2
  simp only [pow_one] at h
  rw [h,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (d:ℝ)/64^n)]
  exact (mul_le_mul_of_nonneg_left ((moment_rate hd n hl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num : (32:ℝ) ≤ 64) n)
      (by positivity))) (by positivity)).trans_eq (by field_simp)

/-! ## Comparing the Lipschitz extension to the exact trace -/

private theorem stat_zero (d n : ℕ) : |powerStat n (0:MatE d)| ≤ d := by
  have h : normalized (0:MatE d) = 0 := by simp [normalized,symPart]
  by_cases hn : n = 0
  · simp [powerStat,hn]
  simp [powerStat,h,zero_pow hn]

private theorem extension_majorant (hd : 0 < d) (n : ℕ)
    {F : MatE d → ℝ} (hf : LipschitzWith 1 F)
    (he : EqOn (powerStat n) F {g | ‖probeMatrix g‖ ≤ 2}) :
    let A := {g : MatE d | ¬ ‖probeMatrix g‖ ≤ 2}
    ∀ g, ‖F g-powerStat n g‖ ≤
      (‖g‖^2+(d:ℝ)^2 + powerStat n g^2)/(d:ℝ)^4 + A.indicator (fun _ => 3*(d:ℝ)^4) g := by
  intro A g
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  by_cases hg : ‖probeMatrix g‖ ≤ 2
  · rw [he hg,sub_self,norm_zero,indicator_of_notMem (show g ∉ A by simpa [A])]
    positivity
  rw [indicator_of_mem (show g ∈ A from hg)]
  have hz : ‖F 0‖ ≤ d := by
    rw [Real.norm_eq_abs,← he (show (0:MatE d) ∈ {g | ‖probeMatrix g‖ ≤ 2} by
      simp [probeMatrix,rawGOE,symPart])]
    exact stat_zero _ _
  have hs : ‖F g‖ ≤ ‖g‖ + d := by
    refine (norm_le_norm_sub_add _ (F 0)).trans (add_le_add ?_ hz)
    simpa only [dist_eq_norm,sub_zero,NNReal.coe_one,one_mul] using hf.dist_le_mul g 0
  have hb (x : ℝ) : x ≤ x^2/(d:ℝ)^4 + (d:ℝ)^4 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x-(d:ℝ)^4)]
  refine (norm_sub_le _ _).trans ?_
  rw [add_div,add_div]
  have hu := hb ‖powerStat n g‖
  rw [Real.norm_eq_abs,sq_abs,← Real.norm_eq_abs] at hu
  linarith only [hu,hb ‖g‖,hb d,hs]

private theorem extension_mean (hd : 0 < d) (hp : 32000 ≤ log d) (n : ℕ)
    (hl : (2*(n:ℝ)+2)^5 ≤ d) {F : MatE d → ℝ} (hf : LipschitzWith 1 F)
    (he : EqOn (powerStat n) F {g | ‖probeMatrix g‖ ≤ 2}) :
    |(∫ g, F g ∂stdGaussian (MatE d)) - ∫ g, powerStat n g ∂stdGaussian (MatE d)| ≤ 58 := by
  let A := {g : MatE d | ¬ ‖probeMatrix g‖ ≤ 2}
  let μ := stdGaussian (MatE d)
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hD' : 0 < (d:ℝ) := by linarith
  have ha : MeasurableSet A :=
    (measurableSet_le probe_continuous.norm.measurable measurable_const).compl
  have hi := integrable_norm_sq_matE (d := d)
  have hj := (powerStat_moment hd n 2).1
  have hu := (hi.fun_add (integrable_const ((d:ℝ)^2))).fun_add hj
  have hv := (integrable_const (μ := μ) (3*(d:ℝ)^4)).indicator ha
  have hm : Integrable (powerStat n) μ := by
    simpa only [pow_one] using (powerStat_moment hd n 1).1
  rw [← integral_sub (integrable_of_lipschitz hf) hm,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hu.div_const ((d:ℝ)^4)).fun_add hv)
    (.of_forall (extension_majorant hd n hf he))).trans ?_
  rw [integral_add (hu.div_const _) hv,integral_div,
    integral_add (hi.fun_add (integrable_const _)) hj,integral_add hi (integrable_const _),
    integral_norm_sq_matE,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ ha,smul_eq_mul]
  have hA : μ.real A ≤ 18/(d:ℝ)^49 := (probe_tail hd).trans
    ((le_add_of_nonneg_right (by positivity)).trans (power_cutoff hD hp))
  have hh : 18/(d:ℝ)^49 ≤ 18/(d:ℝ)^4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hD (by decide))
  refine (add_le_add (div_le_div_of_nonneg_right
    (add_le_add le_rfl (stat_second hd n hl)) (by positivity))
    (mul_le_mul_of_nonneg_right (hA.trans hh) (by positivity))).trans ?_
  field_simp
  nlinarith [one_le_pow₀ (n := 2) hD]

/-- Concentration for one normalized GOE trace with a polynomially small
exception bound. The degree may grow with the logarithm of the dimension. -/
theorem power_concentration (hd : 0 < d) (hp : 32000 ≤ log d) (n : ℕ)
    (hn : (n:ℝ) ≤ log d) (hl : (2*(n:ℝ)+2)^5 ≤ d) :
    let A := {g : MatE d | ‖probeMatrix g‖ ≤ 2 ∧
      4 * log d * (64:ℝ)^n ≤ |(normalized g ^ n).trace - d*unitSemicircleMoment n|}
    (stdGaussian (MatE d)).real A ≤ 2/(d:ℝ)^50 := by
  intro A
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp' : 0 ≤ log d := by linarith
  obtain ⟨F,hf,he⟩ := (powerStat_lipschitz hd n).extend_real
  let μ := stdGaussian (MatE d)
  let c := ∫ g, F g ∂μ
  let m := (d:ℝ)/64^n * unitSemicircleMoment n
  have hc : |c-m| ≤ 2*log d := by
    have hh : ((n:ℝ)+1)^5 ≤ d := (pow_le_pow_left₀ (by positivity)
      (show (n:ℝ)+1 ≤ 2*n+2 by linarith [Nat.cast_nonneg (α := ℝ) n]) 5).trans hl
    refine (abs_sub_le _ _ _).trans ((add_le_add (extension_mean hd hp n hl hf he)
      (stat_mean hd n hh)).trans (by linarith))
  have hs : A ⊆ {g | log d ≤ |F g-c|} := by
    intro g hg
    have h : 4*log d ≤ |F g-m| := by
      rw [← he hg.1,powerStat,show m = (d:ℝ)*unitSemicircleMoment n/64^n by unfold m;ring,
        ← sub_div,abs_div,abs_of_pos (by positivity : 0 < (64:ℝ)^n),le_div_iff₀ (by positivity)]
      exact hg.2
    change log d ≤ |F g-c|
    linarith [abs_sub_le (F g) c m]
  refine (measureReal_mono hs).trans ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal]
  refine (concentration_matE hf hp').trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_eq_mul_one_div (2:ℝ) ((d:ℝ)^50)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [one_div,← Real.exp_log (by positivity : 0 < (d:ℝ)^50), ← Real.exp_neg,Real.log_pow,
    Real.exp_le_exp,neg_le_neg_iff,one_pow,mul_one,le_div_iff₀ (by positivity)]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left pi_sq_lt_ten.le hp']

end GOE
end EllipsoidFitting.CriticalCLT
