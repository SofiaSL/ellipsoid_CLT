import Ellipsoid.CLT.late_control

/-! # Width and score estimates for late rows -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Late
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d j m : ℕ} {K : SectionCone (MatE d)} {g y x : MatE d}

lemma width_upper {L D δ a : ℝ} (hd : 0 < D) (hl : 10^20 ≤ L) (hp : L^240 ≤ D)
    (hδ : 0 ≤ δ) (ha : D^2/4 - D^2/L^200 ≤ a)
    (hh : δ - (D*(D+1)/4 - a) ≤ 2*(D*L^70)) : √δ/D ≤ (L^80)⁻¹ := by
  have h1 : 1 ≤ L := by linarith
  have h2 : 0 < L := by linarith
  have h₁ : D^2/L^200 ≤ D^2/L^161 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have h₂ : D*L^70 ≤ D^2/L^161 := by
    field_simp
    exact (pow_le_pow_right₀ h1 (by decide : 231 ≤ 240)).trans hp
  have h₃ : D ≤ D*L^70 := le_mul_of_one_le_right hd.le (one_le_pow₀ h1)
  have h₄ : 4*(D^2/L^161) ≤ D^2/L^160 := by field_simp;linarith
  rw [div_le_iff₀ hd,inv_mul_eq_div,Real.sqrt_le_iff,div_pow,← pow_mul]
  exact ⟨by positivity,by linarith only [hh,ha,h₁,h₂,h₃,h₄,hδ]⟩

lemma width_lower {L D δ : ℝ} (hd : 1 ≤ D) (hl : 10^20 ≤ L) (hδ : D*L^126 ≤ δ) :
    L+10 ≤ √δ := by
  apply Real.le_sqrt_of_sq_le
  have h1 : 1 ≤ L := by linarith
  have hh : L^3 ≤ L^126 := pow_le_pow_right₀ h1 (by decide)
  nlinarith only [hδ,hh,le_mul_of_one_le_left (by positivity : 0 ≤ L^126) hd,
    mul_le_mul_of_nonneg_right hl (sq_nonneg L),hl,show L ≤ L^2 by nlinarith]

lemma score_set {v : Offset.Cloud d m} (hd : 100 ≤ d) (hv : v ∉ rare d m j)
    (ht : (d:ℝ)^2*exp (-((d:ℝ)/50000)) ≤ 1/(d:ℝ)^18)
    (hm : ∀ b, (stdGaussian (MatE d)).real (miss (prefixCone v j) b) ≤ 10/(d:ℝ)^40) :
    let K := prefixCone v j
    (stdGaussian (MatE d)).real (failure j v ∪ (miss K false ∪ miss K true)) ≤ 1/(d:ℝ)^18 := by
  have hd' : 100 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : 1 ≤ (d:ℝ) := by linarith
  have h2 : 0 < (d:ℝ) := by positivity
  have hf : (stdGaussian (MatE d)).real (failure j v) ≤ exp (-((d:ℝ)/50000)) := le_of_not_ge hv
  refine (measureReal_union_le _ _).trans ((add_le_add hf ((measureReal_union_le _ _).trans
    (add_le_add (hm false) (hm true)))).trans ?_)
  have h3 : 2*exp (-((d:ℝ)/50000)) ≤ 1/(d:ℝ)^18 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 2 ≤ (d:ℝ)^2) (by positivity)).trans ht
  have h4 : 40/(d:ℝ)^40 ≤ 1/(d:ℝ)^18 := by
    field_simp
    linarith [le_self_pow₀ h1 (by decide : (22:ℕ) ≠ 0)]
  rw [show 40/(d:ℝ)^40 = 4*(10/(d:ℝ)^40) by ring] at h4
  linarith

end EllipsoidFitting.CriticalCLT.PilotWidth.Late
