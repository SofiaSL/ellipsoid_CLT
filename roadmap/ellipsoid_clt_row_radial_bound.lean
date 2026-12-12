import roadmap.ellipsoid_clt_row_radial_stein

/-!
# Error bounds for removing the regularization of the radial test
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow RowVariation Spectral GaussianPath
variable {d : ℕ} {K : SectionCone (MatE d)} {u : ℝ}
namespace Radial

variable {e D δ n : ℝ}

def main (K : SectionCone (MatE d)) (u : ℝ) (g : MatE d) :=
  2 * Complex.I * (u:ℂ) * wave u (K.energy g)

lemma regularize (he : 0 < e) (n u : ℝ) :
    ‖wave u e*((n/e:ℝ):ℂ) - n • f u e‖ ≤ |n| / e^2 := by
  have hm : wave u e*((n/e:ℝ):ℂ) - n • f u e = wave u e * ((n/(e*(1+e)):ℝ):ℂ) := by
    have hn : ((1+e:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have he' : (e:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
    rw [f,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_mul]
    field_simp
    push_cast; ring
  rw [hm,norm_mul,wave_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0 < e*(1+e))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)

lemma remainder (he : 0 ≤ e) (hu : |u| ≤ 1) :
    ‖e • coeff u e - 2 * Complex.I * (u:ℂ) * wave u e‖ ≤ 4/(1+e) := by
  have hh : e • coeff u e - 2 * Complex.I * (u:ℂ) * wave u e =
      -2 * f u e * ((u:ℂ)*Complex.I + ((e/(1+e):ℝ):ℂ)) := by
    have hn : ((1+e:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [Complex.real_smul,Complex.ofReal_div]
    unfold coeff f
    field_simp
    push_cast; ring
  rw [hh,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,norm_f he]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ e/(1+e))]
  have hb : e/(1+e) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  field_simp
  nlinarith

lemma price_good (hD : 1 ≤ D) (hδ : D ≤ δ) (he : δ ≤ 2*e) (n : ℝ) :
    |n|/e^2 + 4/(1+e) ≤ 12/δ + (4/(δ*D^2))*n^2 := by
  have hd : 0 < D := by linarith
  have hp : 0 < δ := by linarith
  have he' : 0 < e := by linarith
  have h₁ : 4/(1+e) ≤ 8/δ := by field_simp;linarith
  have h₂ : |n|/e^2 ≤ 4*|n|/δ^2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he 2) (abs_nonneg n)]
  have h₃ : 4*|n|/δ^2 ≤ 4/δ + (4/(δ*D^2))*n^2 := by
    have h₀ : |n| ≤ D+n^2/D := by
      rw [← sub_le_iff_le_add',le_div_iff₀ hd]
      nlinarith [sq_abs n,sq_nonneg (|n|-D)]
    calc
      _ ≤ 4*|n|/(δ*D) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        nlinarith
      _ ≤ 4*(D+n^2/D)/(δ*D) := by gcongr
      _ = _ := by field_simp
  apply (add_le_add (h₂.trans h₃) h₁).trans_eq;ring

lemma price_bad (hD : 1 ≤ D) (hl : D ≤ δ) (hu : δ ≤ D^2) (he : 0 ≤ e) (n : ℝ) :
    |n| + 4/(1+e) ≤ 12/δ + (4/(δ*D^2))*n^2 + 5*D^4 := by
  have hd : 0 < D := by linarith
  have hp : 0 < δ := by linarith
  have h₁ : 4/(1+e) ≤ 4 := div_le_self (by norm_num) (by linarith)
  have h₂ : |n| ≤ D^4 + n^2/D^4 := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith only [sq_abs n,sq_nonneg (|n|-D^4),sq_nonneg (D^4),sq_nonneg n]
  have h₃ : n^2/D^4 ≤ (4/(δ*D^2))*n^2 := by
    rw [div_mul_eq_mul_div]
    apply le_trans (div_le_div_of_nonneg_left (sq_nonneg n)
      (by positivity : 0 < δ*D^2) (by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg D)]
        : δ*D^2 ≤ D^4))
    gcongr
    nlinarith
  linarith [one_le_pow₀ hD (n:=4),show 0 < 12/δ by positivity]


def cost (K : SectionCone (MatE d)) (E : Set (MatE d)) (g : MatE d) :=
  12/K.dimension + (4/(K.dimension*(d:ℝ)^2))*noise g^2 +
    Eᶜ.indicator (fun _ => 5*(d:ℝ)^4) g

def value (K : SectionCone (MatE d)) (u : ℝ) (g : MatE d) :=
  wave u (K.energy g) * (probeDeviation K g:ℂ)

def error (K : SectionCone (MatE d)) (u : ℝ) (E : Set (MatE d)) (g : MatE d) :=
  (E.indicator (value K u) g - left K u g) + (right K u g - main K u g)

theorem cost_bound (hd : 0 < d) (hl : (d:ℝ) ≤ K.dimension)
    (hu : K.dimension ≤ (d:ℝ)^2) {E : Set (MatE d)} (hw : E ⊆ lengthWindow K)
    (ht : |u| ≤ 1) (g : MatE d) :
    ‖error K u E g‖ ≤ cost K E g := by
  have he := K.energy_nonneg g
  have hh : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  unfold error cost
  apply (norm_add_le _ _).trans
  have hr : ‖right K u g - main K u g‖ ≤ 4/(1+K.energy g) := remainder he ht
  by_cases hg : g ∈ E
  · have hb : K.dimension ≤ 2*K.energy g := by
      have hx := hw hg
      change |‖K.proj g‖-√K.dimension| ≤ √K.dimension/4 at hx
      rw [K.energy_eq]
      have hp : 0 ≤ K.dimension := by linarith
      have hq := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * √K.dimension / 4)
        (by linarith [(abs_le.mp hx).1] : 3 * √K.dimension / 4 ≤ ‖K.proj g‖) 2
      nlinarith [sq_sqrt hp]
    rw [Set.indicator_of_mem hg,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hg),
      add_zero,value,deviation hd,left]
    exact (add_le_add (regularize (by linarith : 0 < K.energy g) (noise g) u) hr).trans
      (price_good hh hl hb (noise g))
  · rw [Set.indicator_of_notMem hg,Set.indicator_of_mem (Set.mem_compl hg),zero_sub,norm_neg,left,
      norm_smul,Real.norm_eq_abs,norm_f he]
    exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (div_le_self zero_le_one
      (by linarith))) hr).trans (price_bad hh hl hu he (noise g))

end Radial
end EllipsoidFitting.CriticalCLT.PilotWidth
