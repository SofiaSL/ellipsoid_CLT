import roadmap.ellipsoid_clt_row_direction

/-!
# Directional trace estimates for all powers of the Gaussian probe

Normalize the Gaussian matrix to the semicircle of variance one half.
All centered powers, tested uniformly on directions of the section, obey
a single exponential-in-degree bound except on one Gaussian event.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow
namespace Spectral

variable {d : ℕ}

/-! ## An invariant truncation of the Gaussian powers -/

def probeMatrix (g : MatE d) := (√d)⁻¹ • rawGOE g

theorem probe_continuous : Continuous (@probeMatrix d) :=
  (continuous_const (y := (√d)⁻¹)).smul rawGOE_continuous

theorem probe_symmetric (g : MatE d) : (probeMatrix g).IsHermitian :=
  (symPart_isHermitian _).smul (IsSelfAdjoint.all _)

theorem probe_invariant (d : ℕ) : Invariant (stdGaussian (MatE d)) probeMatrix :=
  (goe_invariant d).map (f := fun A => (√d)⁻¹ • A) (fun U A => (conjugate_smul U _ A).symm)

theorem conjugate_norm (U : Rot d) (A : Mat d) : ‖conjugate U A‖ = ‖A‖ := by
  have hu : U.valᵀ = ((star U : Rot d) : Mat d) := by simp [star_eq_conjTranspose]
  rw [conjugate,hu,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem conjugate_pow (U : Rot d) (A : Mat d) (n : ℕ) :
    conjugate U (A^n) = (conjugate U A)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,conjugate_one]
  | succ n ih => rw [pow_succ,pow_succ,conjugate_product,ih]

def centeredPower (n : ℕ) (A : Mat d) :=
  if ‖A‖ ≤ 2 then centerSpectrum (A^n) else 0

theorem centeredPower_invariant (d n : ℕ) :
    Invariant (stdGaussian (MatE d)) (fun g => centeredPower n (probeMatrix g)) := by
  apply (probe_invariant d).map (f := centeredPower n)
  intro U A
  unfold centeredPower
  rw [conjugate_norm,← conjugate_pow,center_conjugate]
  split_ifs <;> simp [conjugate]

theorem centeredPower_measurable (n : ℕ) : Measurable (centeredPower (d := d) n) := by
  have hc : Continuous (fun A : Mat d => centerSpectrum (A^n)) := by
    unfold centerSpectrum;fun_prop
  exact hc.measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const

open private PilotWidth.norm_eigenvalues from roadmap.ellipsoid_clt_row_shift

theorem center_operator (hd : 0 < d) {A : Mat d} (ha : A.IsHermitian) :
    ‖centerSpectrum A‖ ≤ 2*‖A‖ := by
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have h : |A.trace| ≤ (d:ℝ)*‖A‖ := by
    rw [ha.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id,id_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ => ‖A‖) (fun i _ => ?_)).trans_eq (by simp))
    rw [← Real.norm_eq_abs]
    exact spectrum.norm_le_norm_of_mem (ha.eigenvalues_mem_spectrum_real i)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_div,abs_of_pos hD]
  have hh := (div_le_iff₀ hD).mpr (show |A.trace| ≤ ‖A‖*d by linarith)
  linarith

theorem centeredPower_bound (hd : 0 < d) (n : ℕ) (g : MatE d) :
    let X := centeredPower n (probeMatrix g)
    X.IsHermitian ∧ X.trace = 0 ∧ ‖X‖ ≤ 2*2^n := by
  unfold centeredPower
  split_ifs with h
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hh := (probe_symmetric g).pow n
    refine ⟨hh.sub (isHermitian_one.smul (IsSelfAdjoint.all _)),trace_centerSpectrum hd _,?_⟩
    exact (center_operator hd hh).trans (mul_le_mul_of_nonneg_left
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h _)) (by norm_num))
  simp only [trace_zero,norm_zero,isHermitian_zero,true_and]
  positivity

theorem probe_operator (hd : 0 < d) {g : MatE d} (hg : OpBound (rawGOE g) (3/2*√d)) :
    ‖probeMatrix g‖ ≤ 2 := by
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have h := symPart_isHermitian (toMat g)
  rw [probeMatrix,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀
    (by positivity),rawGOE,PilotWidth.norm_eigenvalues h,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨he,hv⟩ := eigenvalue_eq_quad h i
  rw [Real.norm_eq_abs,he]
  have hh := hg ⇑(h.eigenvectorBasis i)
  rw [hv,mul_one] at hh
  exact hh.trans (by linarith [Real.sqrt_nonneg (d:ℝ)])

/-! ## One probability bound for all degrees -/

theorem probe_tail (hd : 0 < d) :
    (stdGaussian (MatE d)).real {g | ¬ ‖probeMatrix g‖ ≤ 2} ≤
      6*Real.exp (-((d:ℝ)/12500)) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal]
  refine (measure_mono ?_).trans (initial_probe_op_tail d)
  exact fun _ hg hw => hg (probe_operator hd hw)

private theorem power_tail_rate {D : ℝ} (hd : 1 ≤ D) (hp : 32000 ≤ log D) :
    4*(D^2/D^52 + D^52*(2*Real.exp (-(log D^2/8)))) ≤ 12/D^50 := by
  have hD : 0 < D := by linarith
  have he : Real.exp (-(log D^2/8)) ≤ 1/D^102 := by
    rw [one_div,← Real.exp_log (by positivity : 0 < D^102), ← Real.exp_neg,Real.log_pow,
      Real.exp_le_exp]
    norm_num
    nlinarith
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num))
      (by positivity : 0 ≤ D^52))) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  field_simp
  ring

theorem power_cutoff (hd : 1 ≤ (d:ℝ)) (hp : 32000 ≤ log d) :
    6*Real.exp (-((d:ℝ)/12500)) + (d:ℝ)*(12/(d:ℝ)^50) ≤ 18/(d:ℝ)^49 := by
  have hD : 0 < (d:ℝ) := by linarith
  have hs : (log d)^3/6 ≤ (d:ℝ) := by
    have he := Real.pow_div_factorial_le_exp (log d) (show 0 ≤ log d by linarith) 3
    rw [Real.exp_log hD] at he
    norm_num [Nat.factorial] at he
    exact he
  have he : Real.exp (-((d:ℝ)/12500)) ≤ 1/(d:ℝ)^49 := by
    rw [one_div,← Real.exp_log (by positivity : 0 < (d:ℝ)^49), ← Real.exp_neg,Real.log_pow,
      Real.exp_le_exp]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp 2)
      (show 0 ≤ log d by linarith)]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6)) le_rfl).trans_eq ?_
  field_simp
  ring

theorem frob_le_operator {A : Mat d} (ha : A.IsHermitian) :
    ‖ofMat A‖ ≤ √d*‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_sq_ofMat,
    frobInner_self_eq_sum_eigenvalues_sq ha,mul_pow,Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_sum (g := fun _ => ‖A‖^2) (fun i _ => ?_)).trans_eq (by simp)
  have : Nonempty (Fin d) := ⟨i⟩
  have hh : |ha.eigenvalues i| ≤ ‖A‖ := by
    rw [← Real.norm_eq_abs]
    exact spectrum.norm_le_norm_of_mem (ha.eigenvalues_mem_spectrum_real i)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

variable (K : SectionCone (MatE d))

/-- The probe is bounded and every centered power is small uniformly
over unit directions of the cone. -/
def DirectionalPowers (g : MatE d) : Prop :=
  ‖probeMatrix g‖ ≤ 2 ∧ ∀ n : ℕ, ∀ v ∈ coneDirections K,
    |frobInner (centerSpectrum (probeMatrix g ^ n)) (toMat v)| ≤
      200*4^n/√d*(√K.dimension+2*log d+1)

private theorem direction_large (hd : 0 < d) (hp : 0 ≤ log d)
    {g : MatE d} (hg : ‖probeMatrix g‖ ≤ 2) (n : ℕ) (hn : d ≤ n)
    {v : MatE d} (hv : v ∈ coneDirections K) :
    |frobInner (centerSpectrum (probeMatrix g ^ n)) (toMat v)| ≤
      200*4^n/√d*(√K.dimension+2*log d+1) := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hu : (d:ℝ) ≤ 2^n := by exact_mod_cast (hn.trans (Nat.lt_two_pow_self (n := n)).le)
  rw [frobInner_comm,← inner_ofMat]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv.2).trans
    ((center_norm _).trans ((frob_le_operator ((probe_symmetric g).pow n)).trans
      ((mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) hg n)) (Real.sqrt_nonneg _)).trans ?_))))
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (show 1 ≤ √K.dimension + 2*log d+1 by linarith [Real.sqrt_nonneg K.dimension]))
  rw [le_div_iff₀ (by positivity),show √d*2^n*√d = (d:ℝ)*2^n by
    rw [mul_right_comm,← sq,Real.sq_sqrt (by positivity)]]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2:ℝ)^n)).trans ?_
  rw [← mul_pow,show (2:ℝ)*2 = 4 by norm_num]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- The whole family of centered powers obeys the directional inequality
outside one event of probability at most 18/d⁴⁹.
Paper: Successive sections, Section 2, equation (4), second estimate. -/
theorem directional_powers (hd : 1000000 ≤ d) (hp : 32000 ≤ log d)
    (hk : ∀ v ∈ K, (toMat v).IsSymm) :
    ∃ D : Set (MatE d), MeasurableSet D ∧ (stdGaussian (MatE d)).real Dᶜ ≤ 18/(d:ℝ)^49 ∧
      ∀ g ∈ D, DirectionalPowers K g := by
  have hd' : 0 < d := by omega
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have hD' : 0 < (d:ℝ) := by linarith
  have hp' : 0 ≤ log d := by linarith
  have h (i : Fin d) := invariant_directional K hd hk
    ((centeredPower_measurable i.val).comp probe_continuous.measurable)
    (centeredPower_invariant d i.val) (by positivity : 0 < (2:ℝ)*2^i.val)
    (centeredPower_bound hd' i.val) (show 140 ≤ log d by linarith)
    (show 0 < (d:ℝ)^52 by positivity)
  choose D hm hb he using h
  let S := {g : MatE d | ¬ ‖probeMatrix g‖ ≤ 2}
  let A := ⋃ i : Fin d, (D i)ᶜ
  have ha : MeasurableSet A := MeasurableSet.iUnion fun i => (hm i).compl
  have hs : MeasurableSet S :=
    (measurableSet_le probe_continuous.norm.measurable measurable_const).compl
  refine ⟨(S ∪ A)ᶜ,(hs.union ha).compl,?_,?_⟩
  · have hu : (stdGaussian (MatE d)).real A ≤ (d:ℝ)*(12/(d:ℝ)^50) := by
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
        (fun i _ => (hb i).trans (power_tail_rate hD hp))).trans_eq ?_)
      simp
    rw [compl_compl]
    exact (measureReal_union_le _ _).trans ((add_le_add (probe_tail hd') hu).trans
      (power_cutoff hD hp))
  intro g hg
  have hs' : ‖probeMatrix g‖ ≤ 2 := by
    by_contra hn
    exact hg (Or.inl hn)
  refine ⟨hs',fun n v hv => ?_⟩
  rcases lt_or_ge n d with hn|hn
  · have hh : g ∈ D ⟨n,hn⟩ := by
      by_contra hu
      exact hg (Or.inr (mem_iUnion.mpr ⟨⟨n,hn⟩,hu⟩))
    have ht := he _ g hh v hv
    simp [centeredPower,hs'] at ht
    refine ht.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_
      (by positivity)) (by positivity))
    rw [← mul_assoc,show (100:ℝ)*2 = 200 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
  exact direction_large K hd' hp' hs' n hn hv

end Spectral
end EllipsoidFitting.CriticalCLT
