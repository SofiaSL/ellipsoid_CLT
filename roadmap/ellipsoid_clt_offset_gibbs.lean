import roadmap.ellipsoid_clt_offset_jets

/-!
# A reusable derivative rule for finite log-sum-exp

A family of smooth scalar tests on a finite vector is combined at any
nonzero inverse temperature. The sign of the inverse temperature selects
a smooth minimum or maximum. The probability weights and the numerator
derivatives are kept separate to estimate total derivative mass.
-/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.Offset

structure SoftTest (J : Type*) [Fintype J] where
  F : (J → ℝ) → ℝ
  d1 : (J → ℝ) → J → ℝ
  d2 : (J → ℝ) → J → J → ℝ
  d3 : (J → ℝ) → J → J → J → ℝ
  cont : Continuous F
  cont1 : ∀ i, Continuous (fun x => d1 x i)
  cont2 : ∀ i j, Continuous (fun x => d2 x i j)
  cont3 : ∀ i j k, Continuous (fun x => d3 x i j k)
  chain : ∀ {v : ℝ → J → ℝ} {w : J → ℝ} {t : ℝ},
    (∀ i, HasDerivAt (fun u => v u i) (w i) t) →
    HasDerivAt (fun u => F (v u)) (∑ i, d1 (v t) i * w i) t
  chain1 : ∀ i, ∀ {v : ℝ → J → ℝ} {w : J → ℝ} {t : ℝ},
    (∀ j, HasDerivAt (fun u => v u j) (w j) t) →
    HasDerivAt (fun u => d1 (v u) i) (∑ j, d2 (v t) i j * w j) t
  chain2 : ∀ i j, ∀ {v : ℝ → J → ℝ} {w : J → ℝ} {t : ℝ},
    (∀ k, HasDerivAt (fun u => v u k) (w k) t) →
    HasDerivAt (fun u => d2 (v u) i j) (∑ k, d3 (v t) i j k * w k) t

namespace Gibbs

variable {J I : Type*} [Fintype J] [Fintype I]
variable (S : I → SoftTest J) (β : ℝ) (x : J → ℝ)

def wt (a : I) := Real.exp (-β * (S a).F x)
def Z := ∑ a, wt S β x a
def prob (a : I) := wt S β x a / Z S β x
def avg (h : I → ℝ) := ∑ a, prob S β x a * h a

def num2 (a : I) (i j : J) :=
  (S a).d2 x i j - β * (S a).d1 x i * (S a).d1 x j
def num3 (a : I) (i j k : J) :=
  (S a).d3 x i j k -
    β * ((S a).d2 x i k * (S a).d1 x j + (S a).d1 x i * (S a).d2 x j k) -
    β * num2 S β x a i j * (S a).d1 x k

def D1 (i : J) := avg S β x (fun a => (S a).d1 x i)
def V2 (i j : J) := avg S β x (fun a => num2 S β x a i j)
def D2 (i j : J) := V2 S β x i j + β * D1 S β x i * D1 S β x j
def D3 (i j k : J) := avg S β x (fun a => num3 S β x a i j k) +
  β * V2 S β x i j * D1 S β x k +
  β * (D2 S β x i k * D1 S β x j + D1 S β x i * D2 S β x j k)

variable [Nonempty I]

theorem Z_pos : 0 < Z S β x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem prob_pos (a : I) : 0 < prob S β x a := div_pos (exp_pos _) (Z_pos _ _ _)

theorem sum_prob : ∑ a, prob S β x a = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (Z_pos S β x).ne'

theorem avg_const (r : ℝ) : avg S β x (fun _ => r) = r := by
  rw [avg, ← Finset.sum_mul, sum_prob, one_mul]

theorem avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg S β x f ≤ avg S β x g :=
  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (prob_pos _ _ _ _).le)

variable {x} {v : ℝ → J → ℝ} {w : J → ℝ} {t : ℝ}

omit [Nonempty I] in
theorem continuous_Z : Continuous (Z S β) := by
  unfold Z wt
  exact continuous_finsetSum _ fun a _ => (continuous_const.mul (S a).cont).rexp

theorem continuous_prob (a : I) : Continuous (fun x => prob S β x a) :=
  (continuous_const.mul (S a).cont).rexp.div (continuous_Z _ _) fun _ => (Z_pos _ _ _).ne'

theorem continuous_avg {h : I → (J → ℝ) → ℝ} (hh : ∀ a, Continuous (h a)) :
    Continuous (fun x => avg S β x (fun a => h a x)) :=
  continuous_finsetSum _ fun a _ => (continuous_prob S β a).mul (hh a)

theorem continuous_D1 (i : J) : Continuous (fun x => D1 S β x i) :=
  continuous_avg _ _ (h := fun a x => (S a).d1 x i) (fun a => (S a).cont1 i)

omit [Fintype I] [Nonempty I] in
theorem continuous_num2 (a : I) (i j : J) : Continuous (fun x => num2 S β x a i j) :=
  ((S a).cont2 i j).sub ((continuous_const.mul ((S a).cont1 i)).mul ((S a).cont1 j))

theorem continuous_V2 (i j : J) : Continuous (fun x => V2 S β x i j) :=
  continuous_avg _ _ (h := fun a x => num2 S β x a i j) (fun a => continuous_num2 _ _ a i j)

theorem continuous_D2 (i j : J) : Continuous (fun x => D2 S β x i j) :=
  (continuous_V2 _ _ _ _).add ((continuous_const.mul (continuous_D1 _ _ _)).mul (continuous_D1 _ _ _))

omit [Fintype I] [Nonempty I] in
theorem continuous_num3 (a : I) (i j k : J) : Continuous (fun x => num3 S β x a i j k) :=

  (((S a).cont3 i j k).sub (continuous_const.mul ((((S a).cont2 i k).mul
    ((S a).cont1 j)).add (((S a).cont1 i).mul ((S a).cont2 j k))))).sub
      ((continuous_const.mul (continuous_num2 _ _ _ _ _)).mul ((S a).cont1 k))

theorem continuous_D3 (i j k : J) : Continuous (fun x => D3 S β x i j k) :=
  ((continuous_avg _ _ (h := fun a x => num3 S β x a i j k)
    (fun a => continuous_num3 _ _ a i j k)).add
      ((continuous_const.mul (continuous_V2 _ _ _ _)).mul (continuous_D1 _ _ _))).add
        (continuous_const.mul (((continuous_D2 _ _ _ _).mul (continuous_D1 _ _ _)).add
          ((continuous_D1 _ _ _).mul (continuous_D2 _ _ _ _))))

theorem deriv_Z (h : ∀ i, HasDerivAt (fun u => v u i) (w i) t) :
    HasDerivAt (fun u => Z S β (v u))
      (-β * Z S β (v t) * ∑ j, D1 S β (v t) j * w j) t := by
  have hh (a : I) (_ : a ∈ Finset.univ) := (((S a).chain h).const_mul (-β)).exp
  have hZ := HasDerivAt.fun_sum hh
  convert hZ using 1 <;> try rfl
  unfold D1 avg prob
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold wt
  have hp : 0 < Z S β (v t) := Z_pos S β _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp


theorem deriv_smooth (hβ : β ≠ 0) (h : ∀ i, HasDerivAt (fun u => v u i) (w i) t) :
    HasDerivAt (fun u => smooth β (fun a => (S a).F (v u)))
      (∑ j, D1 S β (v t) j * w j) t := by
  have hp := (Z_pos S β (v t)).ne'
  convert (((deriv_Z S β h).log hp).neg.div_const β) using 1 <;> try rfl
  field_simp

theorem deriv_prob (h : ∀ i, HasDerivAt (fun u => v u i) (w i) t) (a : I) :
    HasDerivAt (fun u => prob S β (v u) a)
      (prob S β (v t) a * ((-β) * (∑ j, (S a).d1 (v t) j * w j)) +
        β * prob S β (v t) a * (∑ j, D1 S β (v t) j * w j)) t := by
  have hp := (Z_pos S β (v t)).ne'
  convert ((((S a).chain h).const_mul (-β)).exp.div (deriv_Z S β h) hp) using 1 <;> try rfl
  unfold prob wt
  field_simp
  ring

theorem deriv_avg (h : ∀ i, HasDerivAt (fun u => v u i) (w i) t)
    (f : I → (J → ℝ) → ℝ) (g : I → J → ℝ)
    (hf : ∀ a, HasDerivAt (fun u => f a (v u)) (∑ j, g a j * w j) t) :
    HasDerivAt (fun u => avg S β (v u) (fun a => f a (v u)))
      (∑ j, (avg S β (v t) (fun a => g a j - β * f a (v t) * (S a).d1 (v t) j) +
        β * avg S β (v t) (fun a => f a (v t)) * D1 S β (v t) j) * w j) t := by
  have hh (a : I) (_ : a ∈ Finset.univ) := (deriv_prob S β h a).mul (hf a)
  convert HasDerivAt.fun_sum hh using 1 <;> try rfl
  unfold avg
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem deriv_D1 (h : ∀ i, HasDerivAt (fun u => v u i) (w i) t) (i : J) :
    HasDerivAt (fun u => D1 S β (v u) i) (∑ j, D2 S β (v t) i j * w j) t :=
  deriv_avg S β h (fun a x => (S a).d1 x i) (fun a j => (S a).d2 (v t) i j)
    (fun a => (S a).chain1 i h)

omit [Fintype I] [Nonempty I] in
theorem deriv_num2 (h : ∀ i, HasDerivAt (fun u => v u i) (w i) t) (a : I) (i j : J) :
    HasDerivAt (fun u => num2 S β (v u) a i j)
      (∑ k, ((S a).d3 (v t) i j k - β * ((S a).d2 (v t) i k * (S a).d1 (v t) j +
        (S a).d1 (v t) i * (S a).d2 (v t) j k)) * w k) t := by
  convert ((S a).chain2 i j h).sub ((((S a).chain1 i h).const_mul β).mul
    ((S a).chain1 j h)) using 1 <;> try rfl
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem deriv_D2 (h : ∀ i, HasDerivAt (fun u => v u i) (w i) t) (i j : J) :
    HasDerivAt (fun u => D2 S β (v u) i j) (∑ k, D3 S β (v t) i j k * w k) t := by
  have hV := deriv_avg S β h (fun a x => num2 S β x a i j)
    (fun a k => (S a).d3 (v t) i j k - β * ((S a).d2 (v t) i k * (S a).d1 (v t) j +
      (S a).d1 (v t) i * (S a).d2 (v t) j k)) (fun a => deriv_num2 S β h a i j)
  convert hV.add (((deriv_D1 S β h i).const_mul β).mul (deriv_D1 S β h j)) using 1 <;> try rfl
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold D3 num3 V2
  ring

def combine (hβ : β ≠ 0) : SoftTest J where
  F x := smooth β (fun a => (S a).F x)
  d1 := D1 S β
  d2 := D2 S β
  d3 := D3 S β
  cont := (((continuous_Z S β).log (fun _ => (Z_pos S β _).ne')).neg).div_const _
  cont1 := continuous_D1 S β
  cont2 := continuous_D2 S β
  cont3 := continuous_D3 S β
  chain h := deriv_smooth S β hβ h
  chain1 i _ _ _ h := deriv_D1 S β h i
  chain2 i j _ _ _ h := deriv_D2 S β h i j

end Gibbs
end EllipsoidFitting.CriticalCLT.Offset
