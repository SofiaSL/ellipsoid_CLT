import Mathlib

open Set Filter Function
open scoped Topology ContDiff

namespace EllipsoidFitting.Graph.RadialGaussianStein

/-- A fixed smooth cutoff of the squared row radius. -/
noncomputable def compactRadialCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (4*t-1)*(1-Real.smoothTransition (t-2))

theorem compactRadialCutoff_contDiff : ContDiff ℝ ∞ compactRadialCutoff := by
  unfold compactRadialCutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem compactRadialCutoff_zero_of_le_quarter {t : ℝ} (ht : t≤1/4) :
    compactRadialCutoff t=0 := by
  rw [compactRadialCutoff,Real.smoothTransition.zero_of_nonpos (by linarith : 4*t-1≤0)]
  ring

theorem compactRadialCutoff_zero_of_three_le {t : ℝ} (ht : 3≤ t) :
    compactRadialCutoff t=0 := by
  rw [compactRadialCutoff,Real.smoothTransition.one_of_one_le (by linarith : 1≤ t-2)]
  ring

theorem compactRadialCutoff_eq_one {t : ℝ} (ht : t∈Icc (1/2 : ℝ) 2) :
    compactRadialCutoff t=1 := by
  rw [compactRadialCutoff,Real.smoothTransition.one_of_one_le (by linarith [ht.1] : 1≤4*t-1),
    Real.smoothTransition.zero_of_nonpos (by linarith [ht.2] : t-2≤0)]
  norm_num

theorem compactRadialCutoff_mem_Icc (t : ℝ) : compactRadialCutoff t∈Icc (0 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg (4*t-1)
  have h1 := Real.smoothTransition.le_one (4*t-1)
  have h2 := Real.smoothTransition.nonneg (t-2)
  have h3 := Real.smoothTransition.le_one (t-2)
  constructor
  · exact mul_nonneg h0 (sub_nonneg.mpr h3)
  · change Real.smoothTransition (4*t-1)*(1-Real.smoothTransition (t-2))≤1
    nlinarith only [h0,h1,h2,h3,mul_nonneg h0 h2]

theorem compactRadialCutoff_tsupport_subset :
    tsupport compactRadialCutoff⊆Icc (1/4 : ℝ) 3 := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hn : compactRadialCutoff t≠0 := ht
  exact ⟨le_of_not_gt (fun h => hn (compactRadialCutoff_zero_of_le_quarter h.le)),
    le_of_not_gt (fun h => hn (compactRadialCutoff_zero_of_three_le h.le))⟩

theorem compactRadialCutoff_hasCompactSupport : HasCompactSupport compactRadialCutoff :=
  isCompact_Icc.of_isClosed_subset isClosed_closure compactRadialCutoff_tsupport_subset

theorem deriv_compactRadialCutoff_eq_zero {t : ℝ} (ht : t∈Icc (1/2 : ℝ) 2) :
    deriv compactRadialCutoff t=0 := by
  have he : EqOn compactRadialCutoff (fun _ : ℝ=>1) (Ioo (1/2 : ℝ) 2) :=
    fun x hx => compactRadialCutoff_eq_one ⟨hx.1.le,hx.2.le⟩
  have hd := he.deriv isOpen_Ioo
  have hd0 : EqOn (deriv compactRadialCutoff) (fun _ : ℝ=>0) (Ioo (1/2 : ℝ) 2) := by
    intro x hx
    simpa only [deriv_const] using hd hx
  have hc := hd0.closure (compactRadialCutoff_contDiff.continuous_deriv (by simp)) continuous_const
  rw [closure_Ioo (by norm_num : (1/2 : ℝ)≠2)] at hc
  exact hc ht

theorem abs_mul_compactRadialCutoff_le_three (t : ℝ) : |t*compactRadialCutoff t|≤3 := by
  by_cases hz : compactRadialCutoff t=0
  · simp [hz]
  have ht := compactRadialCutoff_tsupport_subset (subset_closure hz)
  rw [abs_mul,abs_of_nonneg (by linarith [ht.1] : 0≤ t),
    abs_of_nonneg (compactRadialCutoff_mem_Icc t).1]
  have hc := (compactRadialCutoff_mem_Icc t).2
  nlinarith only [ht.2,hc,mul_nonneg (by linarith [ht.1] : 0≤ t) (sub_nonneg.mpr hc)]

/-- The exact scalar coefficient in the normalized Gaussian radial Stein identity. -/
noncomputable def radialSteinCoefficient (d : ℕ) (t : ℝ) : ℝ :=
  (t-1)*compactRadialCutoff t-(2/(d : ℝ))*t*deriv compactRadialCutoff t

theorem radialSteinCoefficient_contDiff (d : ℕ) : ContDiff ℝ ∞ (radialSteinCoefficient d) := by
  have hc := compactRadialCutoff_contDiff
  have hc' := (contDiff_infty_iff_deriv.mp hc).2
  unfold radialSteinCoefficient
  fun_prop

theorem radialSteinCoefficient_hasCompactSupport (d : ℕ) :
    HasCompactSupport (radialSteinCoefficient d) := by
  have h1 : HasCompactSupport (fun t : ℝ=>(t-1)*compactRadialCutoff t) :=
    compactRadialCutoff_hasCompactSupport.mul_left
  have h2 : HasCompactSupport (fun t : ℝ=>(2/(d : ℝ))*t*deriv compactRadialCutoff t) :=
    compactRadialCutoff_hasCompactSupport.deriv.mul_left
  exact h1.sub h2

theorem radialSteinCoefficient_eq_centered (d : ℕ) {t : ℝ}
    (ht : t∈Icc (1/2 : ℝ) 2) : radialSteinCoefficient d t=t-1 := by
  simp only [radialSteinCoefficient,compactRadialCutoff_eq_one ht,
    deriv_compactRadialCutoff_eq_zero ht,mul_one,mul_zero,sub_zero]

theorem deriv_radialSteinCoefficient_eq_one (d : ℕ) {t : ℝ}
    (ht : t∈Icc (1/2 : ℝ) 2) : deriv (radialSteinCoefficient d) t=1 := by
  have he : EqOn (radialSteinCoefficient d) (fun t : ℝ=>t-1) (Ioo (1/2 : ℝ) 2) :=
    fun x hx => radialSteinCoefficient_eq_centered d ⟨hx.1.le,hx.2.le⟩
  have hd := he.deriv isOpen_Ioo
  have hd1 : EqOn (deriv (radialSteinCoefficient d)) (fun _ : ℝ=>1) (Ioo (1/2 : ℝ) 2) := by
    intro x hx
    simpa only [deriv_sub_const,deriv_id''] using hd hx
  have hc := hd1.closure ((radialSteinCoefficient_contDiff d).continuous_deriv (by simp)) continuous_const
  rw [closure_Ioo (by norm_num : (1/2 : ℝ)≠2)] at hc
  exact hc ht

/-- Uniform constants for the coefficient, its derivative, and the composed
Stein derivative factor. Their values depend only on the fixed cutoff. -/
theorem exists_radialSteinCoefficient_uniform_bounds :
    ∃B K : ℝ, 0< B ∧ 0< K ∧ ∀ (d : ℕ), 1≤ d → ∀t : ℝ,
      |radialSteinCoefficient d t|≤ B ∧ |deriv (radialSteinCoefficient d) t|≤ B ∧
      |(2/(d : ℝ))*t*compactRadialCutoff t*deriv (radialSteinCoefficient d) t|≤ K/(d : ℝ) := by
  let u : ℝ→ℝ := fun t=>(t-1)*compactRadialCutoff t
  let v : ℝ→ℝ := fun t=>t*deriv compactRadialCutoff t
  have hχ := compactRadialCutoff_contDiff
  have hχ' := (contDiff_infty_iff_deriv.mp hχ).2
  have hu : ContDiff ℝ ∞ u := by dsimp [u];fun_prop
  have hv : ContDiff ℝ ∞ v := by dsimp [v];fun_prop
  have hsu : HasCompactSupport u := compactRadialCutoff_hasCompactSupport.mul_left
  have hsv : HasCompactSupport v := compactRadialCutoff_hasCompactSupport.deriv.mul_left
  obtain ⟨Bu,hBu⟩ := hu.continuous.bounded_above_of_compact_support hsu
  obtain ⟨Bv,hBv⟩ := hv.continuous.bounded_above_of_compact_support hsv
  obtain ⟨Du,hDu⟩ := (hu.continuous_deriv (by simp)).bounded_above_of_compact_support hsu.deriv
  obtain ⟨Dv,hDv⟩ := (hv.continuous_deriv (by simp)).bounded_above_of_compact_support hsv.deriv
  let B : ℝ := 1+|Bu|+2*|Bv|+|Du|+2*|Dv|
  have hB : 0< B := by dsimp [B];positivity
  refine ⟨B,6*B,hB,by positivity,?_⟩
  intro d hd t
  have hdR : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ)< d := by linarith only [hdR]
  have hc0 : 0≤2/(d : ℝ) := by positivity
  have hc2 : 2/(d : ℝ)≤2 := (div_le_iff₀ hdpos).mpr (by linarith only [hdR])
  have he : radialSteinCoefficient d t=u t-(2/(d : ℝ))*v t := by
    dsimp [radialSteinCoefficient,u,v]
    ring
  have he' : deriv (radialSteinCoefficient d) t=deriv u t-(2/(d : ℝ))*deriv v t := by
    have hfun : radialSteinCoefficient d=fun x=>u x-(2/(d : ℝ))*v x := by
      funext x
      dsimp [radialSteinCoefficient,u,v]
      ring
    rw [hfun]
    exact ((hu.differentiable (by simp) t).hasDerivAt.sub
      ((hv.differentiable (by simp) t).hasDerivAt.const_mul (2/(d : ℝ)))).deriv
  have huabs : |u t|≤|Bu| := (show |u t|≤ Bu by simpa only [Real.norm_eq_abs] using hBu t).trans (le_abs_self Bu)
  have hvabs : |v t|≤|Bv| := (show |v t|≤ Bv by simpa only [Real.norm_eq_abs] using hBv t).trans (le_abs_self Bv)
  have hduabs : |deriv u t|≤|Du| := (show |deriv u t|≤ Du by simpa only [Real.norm_eq_abs] using hDu t).trans (le_abs_self Du)
  have hdvabs : |deriv v t|≤|Dv| := (show |deriv v t|≤ Dv by simpa only [Real.norm_eq_abs] using hDv t).trans (le_abs_self Dv)
  have hψ : |radialSteinCoefficient d t|≤ B := by
    rw [he]
    calc
      _ ≤ |u t|+|2/(d : ℝ)*v t| := abs_sub _ _
      _ = |u t|+(2/(d : ℝ))*|v t| := by rw [abs_mul (2/(d : ℝ)) (v t),abs_of_nonneg hc0]
      _ ≤ |Bu|+2*|Bv| := add_le_add
        huabs
        (mul_le_mul hc2 hvabs
          (abs_nonneg _) (by norm_num))
      _ ≤ B := by dsimp [B];linarith only [abs_nonneg Du,abs_nonneg Dv]
  have hψ' : |deriv (radialSteinCoefficient d) t|≤ B := by
    rw [he']
    calc
      _ ≤ |deriv u t|+|2/(d : ℝ)*deriv v t| := abs_sub _ _
      _ = |deriv u t|+(2/(d : ℝ))*|deriv v t| := by rw [abs_mul (2/(d : ℝ)) (deriv v t),abs_of_nonneg hc0]
      _ ≤ |Du|+2*|Dv| := add_le_add
        hduabs
        (mul_le_mul hc2 hdvabs
          (abs_nonneg _) (by norm_num))
      _ ≤ B := by dsimp [B];linarith only [abs_nonneg Bu,abs_nonneg Bv]
  refine ⟨hψ,hψ',?_⟩
  calc
    _ = |(2/(d : ℝ))*(t*compactRadialCutoff t)*deriv (radialSteinCoefficient d) t| := by
      congr 1
      ring
    _ = (2/(d : ℝ))*|t*compactRadialCutoff t| * |deriv (radialSteinCoefficient d) t| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hc0]
    _ ≤ (2/(d : ℝ))*3*B := mul_le_mul
      (mul_le_mul_of_nonneg_left (abs_mul_compactRadialCutoff_le_three t) hc0) hψ'
      (abs_nonneg _) (by positivity)
    _ = (6*B)/(d : ℝ) := by ring

end EllipsoidFitting.Graph.RadialGaussianStein
