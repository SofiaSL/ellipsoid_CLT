import roadmap.ellipsoid_clt_sample_gordon
import tighter.quadratic_form

/-!
# Variational representation with signed coefficients

Positive coordinates are maximized and negative coordinates minimized.
The minimizing auxiliary coordinates are independent of the maximizer.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Signed
open TighterWindow
variable {d m : ℕ} {σ : ℝ}

abbrev Trial (m d : ℕ) := {b : Fin d → ℝ // (∑ j, b j^2) = 1} × (Fin m → ℝ)
def split (w z r : Fin m → ℝ) (i : Fin m) := if 0 ≤ w i then z i else r i
def weight (w z r : Fin m → ℝ) (i : Fin m) := w i * split w z r i
def price (w z r : Fin m → ℝ) := ∑ i, w i * split w z r i ^2
def ratio (u : ℝ) := u/(1-u)

def objective (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (b : Fin d → ℝ) :=
  ∑ i, w i * (v i ⬝ᵥ b)^2

def lower (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (q : Trial m d) :=
  ∑ i, if 0 ≤ w i then 2*(w i * q.2 i)*(v i ⬝ᵥ q.1.val)-w i*q.2 i^2
    else w i*(v i ⬝ᵥ q.1.val)^2

def upper (w : Fin m → ℝ) (y : Auxiliary m d → ℝ) (r : Fin m → ℝ) :=
  chiSq d (right y) + ∑ i, if 0 ≤ w i then ratio (w i) * left y i ^2
    else 2*w i*r i*left y i - w i*(1-w i)*r i ^2

def optimum (w : Fin m → ℝ) (y : Auxiliary m d → ℝ) :=
  chiSq d (right y) + ∑ i, ratio (w i) * left y i ^2

theorem lower_cont (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) : Continuous (lower w v) := by
  unfold lower
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous (fun q : Trial m d => q.1.val) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun q : Trial m d => q.2) := continuous_snd
  have h3 : Continuous (fun q : Trial m d => v i ⬝ᵥ q.1.val) :=
    (show Continuous (fun b : Fin d → ℝ => v i ⬝ᵥ b) from by unfold dotProduct; fun_prop).comp h1
  by_cases hi : 0 ≤ w i <;> simp only [hi,ite_true,ite_false] <;> fun_prop

theorem upper_cont (w : Fin m → ℝ) (y : Auxiliary m d → ℝ) : Continuous (upper w y) := by
  have h : Continuous (fun r : Fin m → ℝ => ∑ i, if 0 ≤ w i then ratio (w i) * left y i ^2
      else 2*w i*r i*left y i - w i*(1-w i)*r i ^2) := by
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases hi : 0 ≤ w i <;> simp only [hi,ite_true,ite_false] <;> fun_prop
  exact continuous_const.add h

theorem upper_meas (w r : Fin m → ℝ) : Measurable (fun y : Auxiliary m d → ℝ => upper w y r) := by
  have h : Continuous (fun y : Auxiliary m d → ℝ => ∑ i, if 0 ≤ w i then ratio (w i) * left y i ^2
      else 2*w i*r i*left y i - w i*(1-w i)*r i ^2) := by
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases hi : 0 ≤ w i <;> simp only [hi,ite_true,ite_false,left] <;> fun_prop
  have h' : Continuous (fun y : Auxiliary m d → ℝ => chiSq d (right y)) := by
    unfold chiSq right; fun_prop
  exact (h'.add h).measurable

theorem lower_attain (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (b : Fin d → ℝ)
    (hb : ∑ j, b j^2 = 1) :
    lower w v (⟨b,hb⟩,fun i => v i ⬝ᵥ b) = objective w v b := by
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  split <;> ring

theorem upper_attain {w : Fin m → ℝ} (hw : ∀ i, w i < 1) (y : Auxiliary m d → ℝ) :
    upper w y (fun i => left y i / (1-w i)) = optimum w y := by
  unfold upper optimum ratio
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split
  · rfl
  · have h := (sub_pos.mpr (hw i)).ne'
    field_simp
    ring

theorem lower_le (w : Fin m → ℝ) (x : Primary m d → ℝ) (hσ : 0 ≤ σ * scalar x)
    (q : Trial m d) (r : Fin m → ℝ) :
    lower w (data x) q ≤ 2 * primary σ x q.1.val (weight w q.2 r) - price w q.2 r := by
  have h : 0 ≤ σ * scalar x * size (weight w q.2 r) :=
    mul_nonneg hσ (sqrt_nonneg _)
  unfold primary
  refine le_trans ?_ (sub_le_sub_right (c:=price w q.2 r)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h) (by norm_num : (0:ℝ) ≤ 2)))
  rw [price,Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold weight split
  split
  · exact le_of_eq (by ring)
  · next hi =>
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hi)
      (sq_nonneg (r i - data x i ⬝ᵥ q.1.val))]

private theorem young (y : Auxiliary m d → ℝ) (q : Trial m d) (u : Fin m → ℝ) :
    2*(size u * (q.1.val ⬝ᵥ right y)) ≤ chiSq d (right y) + ∑ i, u i ^2 := by
  have h : q.1.val ⬝ᵥ right y ≤ √(chiSq d (right y)) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt univ q.1.val (right y)).trans_eq ?_
    rw [show (∑ j, q.1.val j ^2) = 1 from q.1.property,sqrt_one,one_mul]; rfl
  have hq : 0 ≤ chiSq d (right y) := by unfold chiSq; positivity
  have hu : 0 ≤ ∑ i, u i ^2 := by positivity
  unfold size
  nlinarith only [sq_nonneg (√(∑ i, u i ^2)-√(chiSq d (right y))),
    sq_sqrt hq,sq_sqrt hu,mul_le_mul_of_nonneg_left h (sqrt_nonneg (∑ i, u i ^2))]

private theorem maximum {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (a t : ℝ) :
    2*(x*a*t)+(x*a)^2 - x*a^2 ≤ ratio x*t^2 := by
  have h : 0 < 1-x := sub_pos.mpr hx'
  unfold ratio
  field_simp
  nlinarith only [mul_nonneg hx (sq_nonneg ((1-x)*a-t))]

theorem auxiliary_le {w : Fin m → ℝ} (hw : ∀ i, w i < 1) (y : Auxiliary m d → ℝ)
    (q : Trial m d) (r : Fin m → ℝ) :
    2 * auxiliary y q.1.val (weight w q.2 r) - price w q.2 r ≤ upper w y r := by
  rw [auxiliary,mul_add]
  refine le_trans (sub_le_sub_right (c:=price w q.2 r)
    (add_le_add le_rfl (young y q (weight w q.2 r)))) ?_
  rw [← add_assoc,add_comm _ (chiSq _ _),add_assoc,add_sub_assoc,upper]
  apply add_le_add le_rfl
  rw [price,dotProduct,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold weight split
  split
  · next hi => exact maximum hi (hw i) _ _
  · exact le_of_eq (by ring)
end EllipsoidFitting.CriticalCLT.Spectral.Signed
