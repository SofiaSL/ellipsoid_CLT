import roadmap.ellipsoid_clt_goe_positive_rate
import roadmap.ellipsoid_clt_row_powers

/-!
# Two appearances of a Gaussian matrix in a mixed trace

A direct contraction of the independent real Gaussian coordinates
retains both pairings of symmetric matrix entries.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open TighterWindow Resolvent
open private Offset.spectral_mul from roadmap.ellipsoid_clt_offset_spectral

variable {d : ℕ}

private def unit (i j : Fin d) : MatE d := ofMat (Matrix.single i j 1)

private theorem unit_inner (i j : Fin d) (g : MatE d) :
    ⟪unit i j,g⟫ = g (i,j) := by
  rw [unit,real_inner_comm,inner_ofMat,frobInner_comm]
  simp [frobInner,Matrix.trace_single_mul,toMat]

private theorem unit_pair (i j k l : Fin d) :
    ⟪unit i j,unit k l⟫ = if i = k ∧ j = l then 1 else 0 := by
  rw [unit_inner]
  simp [unit,ofMat,Matrix.single_apply,eq_comm]

private def symUnit (i j : Fin d) : MatE d :=
  (scale d/2) • (unit i j + unit j i)

private theorem symUnit_inner (i j : Fin d) (g : MatE d) :
    ⟪symUnit i j,g⟫ = normalized g i j := by
  rw [symUnit,real_inner_smul_left,inner_add_left,unit_inner,unit_inner]
  simp only [scale,normalized,symPart,toMat,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
    Matrix.transpose_apply,Matrix.of_apply]
  ring

private theorem symUnit_pair (hd : 0 < d) (i j k l : Fin d) :
    ⟪symUnit i j,symUnit k l⟫ =
      (d:ℝ)⁻¹*((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) := by
  simp only [symUnit,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    unit_pair]
  simp only [and_comm (a := j=k),and_comm (a := j=l)]
  have h : scale d/2 * (scale d/2) = (d:ℝ)⁻¹/2 := by
    unfold scale
    field_simp
    rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
    ring
  rw [← mul_add,← mul_assoc,h]
  ring

private theorem entry_covariance (hd : 0 < d) (i j k l : Fin d) :
    Integrable (fun g => normalized g i j * normalized g k l) (stdGaussian (MatE d)) ∧
    (∫ g, normalized g i j * normalized g k l ∂stdGaussian (MatE d)) =
      (d:ℝ)⁻¹*((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) := by
  simp_rw [← symUnit_inner]
  refine ⟨?_,(GaussianPath.std_inner _ _).trans (symUnit_pair hd _ _ _ _)⟩
  have h1 : MemLp id 2 (stdGaussian (MatE d)) := IsGaussian.memLp_two_id
  exact (h1.const_inner (𝕜 := ℝ) _).integrable_mul (h1.const_inner _)

private theorem sandwich_expand (A : Mat d) (i j : Fin d) (g : MatE d) :
    (normalized g * A * normalized g) i j =
      ∑ k, ∑ l, A k l * (normalized g i k * normalized g l j) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem sandwich_mean (hd : 0 < d) (A : Mat d) (i j : Fin d) :
    Integrable (fun g => (normalized g*A*normalized g) i j) (stdGaussian (MatE d)) ∧
    (∫ g, (normalized g*A*normalized g) i j ∂stdGaussian (MatE d)) =
      (d:ℝ)⁻¹*(A j i + if i=j then A.trace else 0) := by
  have h (k l : Fin d) (_ : l ∈ Finset.univ) :=
    (entry_covariance hd i k l j).1.const_mul (A k l)
  have hi (k : Fin d) (_ : k ∈ Finset.univ) := integrable_finsetSum _ (h k)
  simp_rw [sandwich_expand]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [integral_finsetSum _ (h _),integral_const_mul,fun k l => (entry_covariance hd i k l j).2]
  simp only [mul_left_comm _ ((d:ℝ)⁻¹),← Finset.mul_sum]
  congr 1
  by_cases hij : i=j
  · subst j
    simp [mul_add,Finset.sum_add_distrib,ite_and,Matrix.trace]
  simp [hij,ite_and]

theorem contraction (hd : 0 < d) (A B : Mat d) :
    Integrable (fun g => (A * (normalized g * B * normalized g)).trace) (stdGaussian (MatE d)) ∧
    (∫ g, (A * (normalized g * B * normalized g)).trace ∂stdGaussian (MatE d)) =
      (d:ℝ)⁻¹*(frobInner A B + A.trace*B.trace) := by
  have hi (i j : Fin d) (_ : j ∈ Finset.univ) := (sandwich_mean hd B j i).1.const_mul (A i j)
  have hu (i : Fin d) (_ : i ∈ Finset.univ) := integrable_finsetSum _ (hi i)
  have he (g : MatE d) : (A * (normalized g * B * normalized g)).trace =
      ∑ i, ∑ j, A i j * (normalized g * B * normalized g) j i := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hu,?_⟩
  rw [integral_finsetSum _ hu]
  simp_rw [integral_finsetSum _ (hi _),integral_const_mul,fun i j => (sandwich_mean hd B j i).2]
  simp only [mul_left_comm _ ((d:ℝ)⁻¹),← Finset.mul_sum]
  congr 1
  rw [frobInner_eq_sum,Matrix.trace,Matrix.trace,Finset.sum_mul]
  simp [mul_add,Finset.sum_add_distrib]

theorem square_mean (hd : 0 < d) (A : Mat d) :
    Integrable (fun g => (A * normalized g ^ 2).trace) (stdGaussian (MatE d)) ∧
    (∫ g, (A * normalized g ^ 2).trace ∂stdGaussian (MatE d)) =
      (1+(d:ℝ)⁻¹)*A.trace := by
  have h := contraction hd A 1
  simp only [Matrix.mul_one,frobInner_one_right,Matrix.trace_one,Fintype.card_fin,← sq] at h
  exact ⟨h.1,h.2.trans (by field_simp; ring)⟩

/-! ## Mixed powers under reflection of the second probe -/

def obs (n : ℕ) (a b : ℝ) (g h : MatE d) :=
  (d:ℝ)⁻¹ * ((a • normalized g + b • normalized h)^n * positive g).trace

def limit (n : ℕ) (a b : ℝ) :=
  match n with
  | 0 => 4/(3*π)
  | 1 => a/2
  | 2 => a^2*(32/(15*π)) + b^2*(4/(3*π))
  | _ => a^3+a*b^2

private lemma twice_angle (A B : Mat d) :
    (A+B)^2 + (A-B)^2 = (2:ℝ) • (A^2+B^2) := by
  rw [two_smul ℝ]
  noncomm_ring

private lemma thrice_angle (A B : Mat d) :
    (A+B)^3 + (A-B)^3 = (2:ℝ) • (A^3 + A*B^2 + B*A*B + B^2*A) := by
  rw [two_smul ℝ]
  noncomm_ring

open private normalized_neg from roadmap.ellipsoid_clt_goe_resolvent

private lemma sym_sum (n : ℕ) (a b : ℝ) (g h : MatE d) :
    obs n a b g h + obs n a b g (-h) =
      (d:ℝ)⁻¹ * (((a • normalized g + b • normalized h)^n +
        (a • normalized g - b • normalized h)^n) * positive g).trace := by
  rw [obs,obs,normalized_neg,smul_neg,← sub_eq_add_neg,← mul_add,← trace_add,add_mul]

private lemma pos_comm (g : MatE d) : positive g * normalized g = normalized g * positive g := by
  rw [positive_spec,normalized_spectral,Offset.spectral_mul,Offset.spectral_mul]
  congr 1
  ext
  rw [mul_comm]

private lemma even_two (a b : ℝ) (g h : MatE d) :
    obs 2 a b g h + obs 2 a b g (-h) =
      2*(a^2*average (posTest 2) g + b^2*((d:ℝ)⁻¹ * (positive g * normalized h ^ 2).trace)) := by
  rw [sym_sum,twice_angle,smul_mul_assoc,trace_smul,smul_eq_mul,add_mul,trace_add,
    _root_.smul_pow,_root_.smul_pow,smul_mul_assoc,smul_mul_assoc,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,trace_mul_comm (normalized h ^ 2),show average (posTest _) g = _ from avg_positive g _]
  ring

private lemma even_three (a b : ℝ) (g h : MatE d) :
    obs 3 a b g h + obs 3 a b g (-h) =
      2*(a^3*average (posTest 3) g +
        a*b^2*((d:ℝ)⁻¹ * (2*((normalized g*positive g)*normalized h ^ 2).trace +
        (positive g * (normalized h * normalized g * normalized h)).trace))) := by
  rw [sym_sum,thrice_angle,smul_mul_assoc,trace_smul,smul_eq_mul]
  simp only [_root_.smul_pow,add_mul,trace_add,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_cycle (normalized g) _ (positive g),pos_comm,Matrix.mul_assoc (normalized h ^ 2),
    trace_mul_comm (normalized h ^ 2),trace_mul_comm (_*_ * _) (positive g),show average (posTest _) g = _ from avg_positive g _]
  ring

/-! ## Conditional means -/

private theorem sym_mean {f : MatE d → ℝ} (hf : Integrable f (stdGaussian (MatE d))) :
    (∫ g, f g + f (-g) ∂stdGaussian (MatE d)) = 2*∫ g, f g ∂stdGaussian (MatE d) := by
  have hn : MeasurePreserving (fun g : MatE d => -g) (stdGaussian (MatE d))
      (stdGaussian (MatE d)) := ⟨measurable_neg,stdGaussian_map_neg⟩
  have he := integral_map hn.measurable.aemeasurable
    (f := f) (by rw [hn.map_eq]; exact hf.aestronglyMeasurable)
  rw [hn.map_eq] at he
  have hi : Integrable (fun g => f (-g)) (stdGaussian (MatE d)) := hn.integrable_comp_of_integrable hf
  rw [integral_add hf hi,← he,two_mul]

def centered (g : MatE d) (n : ℕ) := average (posTest n) g
def factor (g : MatE d) := (normalized g).trace / d

def conditional (n : ℕ) (a b : ℝ) (g : MatE d) :=
  match n with
  | 0 => centered g 0
  | 1 => a*centered g 1
  | 2 => a^2*centered g 2 + b^2*(1+(d:ℝ)⁻¹)*centered g 0
  | _ => a^3*centered g 3 + a*b^2*((2+3*(d:ℝ)⁻¹)*centered g 1 + centered g 0*factor g)

private theorem conditional_two (hd : 0 < d) (a b : ℝ) (g : MatE d)
    (hi : Integrable (obs 2 a b g) (stdGaussian (MatE d))) :
    (∫ h, obs 2 a b g h ∂stdGaussian (MatE d)) = conditional 2 a b g := by
  have h := sym_mean hi
  simp_rw [even_two] at h
  have hq := square_mean hd (positive g)
  rw [integral_const_mul,integral_add (integrable_const _) ((hq.1.const_mul _).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,hq.2] at h
  have he : centered g 0 = (d:ℝ)⁻¹*(positive g).trace := by
    change average (fun x => x^0*max x 0) g = _
    rw [avg_positive,pow_zero,one_mul]
  rw [conditional,he]
  unfold centered
  linarith only [h]

private theorem conditional_three (hd : 0 < d) (a b : ℝ) (g : MatE d)
    (hi : Integrable (obs 3 a b g) (stdGaussian (MatE d))) :
    (∫ h, obs 3 a b g h ∂stdGaussian (MatE d)) = conditional 3 a b g := by
  have h := sym_mean hi
  simp_rw [even_three] at h
  have hq := square_mean hd (normalized g * positive g)
  have hc := contraction hd (positive g) (normalized g)
  have hw : Integrable (fun h => 2*((normalized g*positive g)*normalized h ^ 2).trace +
      (positive g * (normalized h * normalized g * normalized h)).trace)
      (stdGaussian (MatE d)) := (hq.1.const_mul _).add hc.1
  rw [integral_const_mul,integral_add (integrable_const _) ((hw.const_mul _).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
    integral_add (hq.1.const_mul _) hc.1,integral_const_mul,hq.2,hc.2] at h
  have he : centered g 0 = (d:ℝ)⁻¹*(positive g).trace := by
    change average (fun x => x^0*max x 0) g = _
    rw [avg_positive,pow_zero,one_mul]
  have h1 : centered g 1 = (d:ℝ)⁻¹*(normalized g*positive g).trace := by
    change average (fun x => x^1*max x 0) g = _
    rw [avg_positive,pow_one]
  rw [frobInner_comm,frobInner,normalized_sym] at h
  rw [conditional,he,h1,factor,div_eq_mul_inv]
  all_goals try decide
  unfold centered
  linarith only [h]

theorem conditional_mean (hd : 0 < d) (n : ℕ) (hn : n ≤ 3) (a b : ℝ) (g : MatE d)
    (hi : Integrable (obs n a b g) (stdGaussian (MatE d))) :
    (∫ h, obs n a b g h ∂stdGaussian (MatE d)) = conditional n a b g := by
  interval_cases n
  · simp only [obs,pow_zero,one_mul,integral_const,probReal_univ,one_smul,conditional,centered]
    rw [show average (posTest 0) g = _ from avg_positive g 0,pow_zero,one_mul]
  · have h := sym_mean hi
    have he (z : MatE d) : obs 1 a b g z + obs 1 a b g (-z) = 2*a*centered g 1 := by
      rw [sym_sum,pow_one,pow_one,show ∀ X Y : Mat d, X+Y+(X-Y) = X+X by intros; abel,
        add_mul,smul_mul_assoc,trace_add,trace_smul,smul_eq_mul,centered,
        show average (posTest 1) g = _ from avg_positive g 1,pow_one]
      ring
    simp_rw [he] at h
    rw [integral_const,probReal_univ,one_smul] at h
    rw [conditional]
    linarith only [h]
  · exact conditional_two hd a b g hi
  · exact conditional_three hd a b g hi

end EllipsoidFitting.CriticalCLT.GOE.Mixed
