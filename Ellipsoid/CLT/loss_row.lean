import Ellipsoid.CLT.centered_losses
import Ellipsoid.CLT.width_stop

/-! # Centering the losses on an exposed Gaussian sample

Refresh one equation while fixing the other rows. This computes the predictable
mean and variance, and proves both conditional identities of Lemma 8.4 against
functions of the preceding increments and the current predictable variance.
-/

noncomputable section
open MeasureTheory Set
namespace EllipsoidFitting.CriticalCLT.CenteredLoss

variable {d m n : ℕ} {B : ℝ}

/-- Integrate a function over a fresh draw of row `i`. -/
def fresh (F : (Fin m → Fin d → ℝ) → ℝ) (i : ℕ) (v : Fin m → Fin d → ℝ) :=
  if h : i < m then ∫ g, F (Function.update v ⟨i,h⟩ g) ∂standardPointLaw d else 0

/-- Predictable change in the dimension or its deterministically shifted version. -/
def drift (U : ℕ → (Fin m → Fin d → ℝ) → ℝ) (i : ℕ) :=
  fresh (fun v => U (i+1) v - U i v) i

/-- The sign for a decreasing dimension is predictable loss minus actual loss.
Paper: Companion Lemma 8.4. -/
def stoppedX (U : ℕ → (Fin m → Fin d → ℝ) → ℝ) (A : ℕ → Set (Fin m → Fin d → ℝ)) (i : ℕ) :=
  (A i).indicator (fun v => (U (i+1) v - U i v - drift U i v) / d)

/-- Predictable variance of the stopped centered loss.
Paper: Companion Lemma 8.4. -/
def stoppedV (U : ℕ → (Fin m → Fin d → ℝ) → ℝ) (A : ℕ → Set (Fin m → Fin d → ℝ)) (i : ℕ) :=
  fresh (fun v => stoppedX U A i v ^ 2) i

/-- The process and its survival event at step `l` depend only on the first `l`
rows. The bounds here are only for integrability at fixed dimension. -/
structure Adapted (U : ℕ → (Fin m → Fin d → ℝ) → ℝ) (A : ℕ → Set (Fin m → Fin d → ℝ)) : Prop where
  meas : ∀ i, Measurable (U i)
  bound : ∀ i, ∃ L, ∀ v, |U i v| ≤ L
  past : ∀ l v (i : Fin m), l ≤ i.val → ∀ g, U l (Function.update v i g) = U l v
  measA : ∀ i, MeasurableSet (A i)
  pastA : ∀ l v (i : Fin m), l ≤ i.val → ∀ g, Function.update v i g ∈ A l ↔ v ∈ A l

/-! ## Fresh-row identities -/

open private RowVariation.redraw from Ellipsoid.CLT.row_gaussian

theorem integral_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : (Fin m → Fin d → ℝ) → E} (i : Fin m) (hF : Integrable F (pilotLawMeasure d m)) :
    (∫ v, ∫ g, F (Function.update v i g) ∂standardPointLaw d ∂pilotLawMeasure d m) =
      ∫ v, F v ∂pilotLawMeasure d m := by
  have ht := RowVariation.redraw d i
  have hj := ht.integrable_comp_of_integrable hF
  refine (integral_prod _ hj).symm.trans ?_
  simp only [Function.comp_apply]
  rw [← integral_map ht.measurable.aemeasurable
    (by rw [ht.map_eq]; exact hF.aestronglyMeasurable), ht.map_eq]

variable {F : (Fin m → Fin d → ℝ) → ℝ}

theorem integral_fresh {i : ℕ} (hi : i < m) (hF : Integrable F (pilotLawMeasure d m)) :
    (∫ v, fresh F i v ∂pilotLawMeasure d m) = ∫ v, F v ∂pilotLawMeasure d m := by
  simp only [fresh, dite_eq_left hi]
  exact integral_update ⟨i, hi⟩ hF

theorem measurable_fresh (hF : Measurable F) (l : ℕ) : Measurable (fresh F l) := by
  change Measurable (fun v => fresh F l v)
  by_cases hl : l < m
  · have hm : Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
        F (Function.update p.1 ⟨l,hl⟩ p.2)) := hF.comp (by fun_prop)
    simp only [fresh, dite_eq_left hl]
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := standardPointLaw d)).measurable
  simp only [fresh, dite_eq_right hl]
  exact measurable_const

theorem abs_fresh_le {L : ℝ} (hF : ∀ v, |F v| ≤ L) (l : ℕ) (v : Fin m → Fin d → ℝ) :
    |fresh F l v| ≤ L := by
  by_cases hl : l < m
  · rw [fresh, dite_eq_left hl, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hF _))).trans (by simp)
  rw [fresh, dite_eq_right hl, abs_zero]
  exact (abs_nonneg _).trans (hF v)

theorem fresh_update {l : ℕ}
    (hF : ∀ v (i : Fin m), l < i.val → ∀ g, F (Function.update v i g) = F v)
    (v : Fin m → Fin d → ℝ) (i : Fin m) (hl : l ≤ i.val) (g : Fin d → ℝ) :
    fresh F l (Function.update v i g) = fresh F l v := by
  have hlm := hl.trans_lt i.isLt
  simp only [fresh, dite_eq_left hlm]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rcases hl.eq_or_lt with rfl | hlt
  · rw [Function.update_idem]
  rw [Function.update_comm (Fin.ne_of_val_ne hlt.ne.symm), hF _ i hlt]

variable {U : ℕ → (Fin m → Fin d → ℝ) → ℝ} {A : ℕ → Set (Fin m → Fin d → ℝ)}

theorem stoppedV_nonneg (U : ℕ → (Fin m → Fin d → ℝ) → ℝ) (A : ℕ → Set (Fin m → Fin d → ℝ))
    (l : ℕ) (v : Fin m → Fin d → ℝ) : 0 ≤ stoppedV U A l v := by
  unfold stoppedV fresh
  split
  · exact integral_nonneg fun _ => sq_nonneg _
  exact le_rfl

namespace Adapted

variable (h : Adapted U A)
include h

lemma meas_drift (l : ℕ) : Measurable (drift U l) :=
  measurable_fresh ((h.meas _).sub (h.meas _)) l

lemma measX (l : ℕ) : Measurable (stoppedX U A l) :=
  ((((h.meas _).sub (h.meas _)).sub (h.meas_drift _)).div_const _).indicator (h.measA l)

lemma measV (l : ℕ) : Measurable (stoppedV U A l) :=
  measurable_fresh ((h.measX l).pow_const 2) l

lemma past_drift (l : ℕ) (v : Fin m → Fin d → ℝ) (i : Fin m) (hl : l ≤ i.val) (g : Fin d → ℝ) :
    drift U l (Function.update v i g) = drift U l v := by
  refine fresh_update (fun w j hj x => ?_) v i hl g
  rw [h.past _ w j hj, h.past _ w j hj.le]

lemma pastX (l : ℕ) (v : Fin m → Fin d → ℝ) (i : Fin m) (hl : l < i.val) (g : Fin d → ℝ) :
    stoppedX U A l (Function.update v i g) = stoppedX U A l v := by
  unfold stoppedX
  by_cases hv : v ∈ A l
  · rw [indicator_of_mem ((h.pastA _ v i hl.le g).mpr hv), indicator_of_mem hv, h.past _ v i hl,
      h.past _ v i hl.le, h.past_drift _ v i hl.le]
  rw [indicator_of_notMem (mt (h.pastA _ v i hl.le g).mp hv), indicator_of_notMem hv]

lemma pastV (l : ℕ) (v : Fin m → Fin d → ℝ) (i : Fin m) (hl : l ≤ i.val) (g : Fin d → ℝ) :
    stoppedV U A l (Function.update v i g) = stoppedV U A l v := by
  refine fresh_update (fun w j hj x => ?_) v i hl g
  rw [h.pastX _ w j hj]

lemma boundX (l : ℕ) : ∃ L, ∀ v, |stoppedX U A l v| ≤ L := by
  obtain ⟨K, hK⟩ := h.bound (l+1)
  obtain ⟨L, hL⟩ := h.bound l
  have hh (v) : |U (l+1) v - U l v| ≤ K+L := (abs_sub _ _).trans (add_le_add (hK v) (hL v))
  refine ⟨(K+L+(K+L)) / |(d : ℝ)|, fun v => ?_⟩
  unfold stoppedX
  by_cases hv : v ∈ A l
  · rw [indicator_of_mem hv, abs_div]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (hh v) (abs_fresh_le hh l v))) (abs_nonneg _)
  rw [indicator_of_notMem hv, abs_zero]
  have hKL := (abs_nonneg _).trans (hh v)
  exact div_nonneg (add_nonneg hKL hKL) (abs_nonneg _)

lemma boundV (l : ℕ) : ∃ L, ∀ v, |stoppedV U A l v| ≤ L := by
  obtain ⟨K, hK⟩ := h.boundX l
  refine ⟨K^2, abs_fresh_le (fun v => ?_) l⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hK v) _

lemma third (i : ℕ) : Integrable (fun v => |stoppedX U A i v|^3) (pilotLawMeasure d m) := by
  obtain ⟨K, hK⟩ := h.boundX i
  refine Integrable.of_bound ((h.measX _).abs.pow_const _).aestronglyMeasurable
    (K^3) (.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hK v) _

lemma square (i : ℕ) : Integrable (fun v => stoppedV U A i v ^ 2) (pilotLawMeasure d m) := by
  obtain ⟨K, hK⟩ := h.boundV i
  refine Integrable.of_bound ((h.measV _).pow_const _).aestronglyMeasurable
    (K^2) (.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hK v) _

/-! ## Conditional centering -/

lemma meanX (v : Fin m → Fin d → ℝ) (i : Fin m) :
    (∫ g, stoppedX U A i.val (Function.update v i g) ∂standardPointLaw d) = 0 := by
  by_cases hv : v ∈ A i.val
  · let Y := fun g => U (i.val+1) (Function.update v i g) - U i.val v
    have hY : Integrable Y (standardPointLaw d) := by
      obtain ⟨L, hL⟩ := h.bound (i.val+1)
      have hm : Measurable (fun g => U (i.val+1) (Function.update v i g)) :=
        (h.meas _).comp (by fun_prop)
      exact (Integrable.of_bound hm.aestronglyMeasurable L
        (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hL _))).sub (integrable_const _)
    have hx (g) : stoppedX U A i.val (Function.update v i g) =
        (Y g - drift U i.val v) / d := by
      rw [stoppedX, indicator_of_mem ((h.pastA _ v i le_rfl g).mpr hv),
        h.past _ v i le_rfl, h.past_drift _ v i le_rfl]
    have hd : drift U i.val v = ∫ g, Y g ∂standardPointLaw d := by
      simp only [drift, fresh, dite_eq_left i.isLt, h.past _ v i le_rfl, Y]
    simp_rw [hx]
    rw [integral_div, integral_sub hY (integrable_const _), hd]
    simp
  · have hx (g) : stoppedX U A i.val (Function.update v i g) = 0 :=
      indicator_of_notMem (mt (h.pastA _ v i le_rfl g).mp hv) _
    simp only [hx, integral_zero]

lemma mean_linear (v : Fin m → Fin d → ℝ) (i : Fin m) (a b : ℂ) :
    (∫ g, a * (stoppedX U A i.val (Function.update v i g) : ℂ) +
      b * (↑(stoppedV U A i.val (Function.update v i g)) -
        (stoppedX U A i.val (Function.update v i g) : ℂ)^2) ∂standardPointLaw d) = 0 := by
  let X := fun g => stoppedX U A i.val (Function.update v i g)
  have hm : Measurable X := (h.measX _).comp (by fun_prop)
  obtain ⟨L, hL⟩ := h.boundX i.val
  have hi : MemLp X 2 (standardPointLaw d) :=
    MemLp.of_bound hm.aestronglyMeasurable L
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hL _))
  have h₁ : Integrable (fun g => (X g : ℂ)) (standardPointLaw d) :=
    (hi.integrable (by norm_num)).ofReal
  have h₂ : Integrable (fun g => ((X g ^ 2 : ℝ) : ℂ)) (standardPointLaw d) :=
    hi.integrable_sq.ofReal
  have hv : stoppedV U A i.val v = ∫ g, X g ^ 2 ∂standardPointLaw d := by
    rw [stoppedV, fresh, dite_eq_left i.isLt]
  simp only [h.pastV _ v i le_rfl, ← Complex.ofReal_pow]
  rw [integral_add (h₁.const_mul _) (((integrable_const _).sub' h₂).const_mul _),
    integral_const_mul, integral_const_mul, integral_sub (integrable_const _) h₂,
    integral_const, integral_complex_ofReal, integral_complex_ofReal, hv]
  simp [X, h.meanX]

lemma integral_linear (i : Fin m) (f : (Fin m → Fin d → ℝ) → ℂ) (hf : Measurable f)
    (hb : ∀ v, ‖f v‖ ≤ 1) (hp : ∀ v g, f (Function.update v i g) = f v) (a b : ℂ) :
    let Z := fun v => f v * (a * stoppedX U A i.val v +
      b * (↑(stoppedV U A i.val v) - (stoppedX U A i.val v : ℂ)^2))
    Integrable Z (pilotLawMeasure d m) ∧ (∫ v, Z v ∂pilotLawMeasure d m) = 0 := by
  intro Z
  obtain ⟨K, hK⟩ := h.boundX i.val
  obtain ⟨L, hL⟩ := h.boundV i.val
  have hz : Integrable Z (pilotLawMeasure d m) := by
    have hx := h.measX i.val
    have hv := h.measV i.val
    refine Integrable.of_bound ?_ (‖a‖*K + ‖b‖*(L + K^2)) (.of_forall fun v => ?_)
    · unfold Z
      fun_prop
    unfold Z
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hb v)).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _))
    · simpa using hK v
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add (hL v) (pow_le_pow_left₀ (abs_nonneg _) (hK v) _)
  refine ⟨hz, ?_⟩
  rw [← integral_update i hz]
  have he (v) : (∫ g, Z (Function.update v i g) ∂standardPointLaw d) = 0 := by
    simp only [Z, hp]
    rw [integral_const_mul, h.mean_linear, mul_zero]
  simp only [he, integral_zero]

/-- Refreshing a single row leaves the test function unchanged. The mean
and centered second moment then vanish under the fresh integral, so these
increments form a row of the array in the martingale limit.
Paper: Companion Lemma 8.4. -/
def row (h : Adapted U A) (hn : n ≤ m) (hb : ∀ i ≤ n, ∀ v, total (stoppedV U A) i v ≤ B) :
    Row (pilotLawMeasure d m) n B where
  X := stoppedX U A
  v := stoppedV U A
  measX := h.measX
  measV := h.measV
  nonneg := stoppedV_nonneg U A
  bound := hb
  third i _ := h.third i
  square i _ := h.square i
  centered := by
    intro l hl f hf hf' a b
    let i : Fin m := ⟨l, hl.trans_le hn⟩
    let F := fun v => f (total (stoppedX U A) l v) (total (stoppedV U A) (l+1) v)
    refine h.integral_linear i F ?_ hf' ?_ a b
    · have hx : Measurable (total (stoppedX U A) l) :=
        Finset.measurable_sum _ fun j _ => h.measX j
      have hv : Measurable (total (stoppedV U A) (l+1)) :=
        Finset.measurable_sum _ fun j _ => h.measV j
      exact hf.measurable.comp (hx.prodMk hv)
    · intro v g
      have hx : total (stoppedX U A) l (Function.update v i g) = total (stoppedX U A) l v :=
        Finset.sum_congr rfl fun j hj => h.pastX _ _ i (Finset.mem_range.mp hj) _
      have hv : total (stoppedV U A) (l+1) (Function.update v i g) =
          total (stoppedV U A) (l+1) v :=
        Finset.sum_congr rfl fun j hj => h.pastV _ _ i (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _
      unfold F
      rw [hx, hv]

end Adapted
end EllipsoidFitting.CriticalCLT.CenteredLoss
