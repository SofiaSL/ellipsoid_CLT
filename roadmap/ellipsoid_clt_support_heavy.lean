import roadmap.ellipsoid_clt_support_subgradient
import roadmap.ellipsoid_clt_support_jensen
import tighter.exact_sparse
import tighter.quadratic_form_matrix

/-!
# The displacement due to a frozen heavy part

The supporting functional is deterministic for each multiset of binned
light coefficients. A scalar quadratic-form tail holds for every row and
every representative of these multisets. The displacement is consequently
at most the total absolute mass of the heavy coefficients.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Matrix Filter Finset
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {d m : ℕ}

def testRow (A : MatE d) (c : ℝ) (x : Fin d → ℝ) :=
  (x ⬝ᵥ (toMat A *ᵥ x) - c*(toMat A).trace)/√2

theorem sample_pair (w : Fin m → ℝ) (c : ℝ) (v : Fin m → Fin d → ℝ) (A : MatE d) :
    ⟪ofMat (sampleMatrix w c v),A⟫ = ∑ i, w i * testRow A c (v i) := by
  have he : ⟪ofMat (sampleMatrix w c v),A⟫ = frobInner (sampleMatrix w c v) (toMat A) := by
    rw [← ofMat_toMat A,inner_ofMat,toMat_ofMat,toMat_ofMat]
  rw [he,sampleMatrix,frobInner_sum_smul_left]
  refine sum_congr rfl fun i _ => ?_
  rw [frobInner_sub_left,frobInner_smul_left,frobInner_one_left,frobInner_vecMulVec_self,testRow]
  ring

theorem testRow_sym (A : MatE d) (c : ℝ) (x : Fin d → ℝ) :
    testRow A c x =
      (x ⬝ᵥ (symPart (toMat A) *ᵥ x) - c*(symPart (toMat A)).trace)/√2 := by
  rw [trace_symPart,testRow]
  have h : (vecMulVec x x).IsSymm := by simp [Matrix.IsSymm,transpose_vecMulVec]
  rw [← frobInner_vecMulVec_self,← frobInner_vecMulVec_self,
    frobInner_comm _ (symPart _),frobInner_symPart _ h,frobInner_comm]

private theorem heavy_scalar {D R t : ℝ} (hd : 1 ≤ D) (hR : 0 < R)
    (ht : 1 ≤ t) (h4 : 8*R*t ≤ 1) :
    2*R*√t + 2*R*t + 4/D*(√D*R) ≤ 1 := by
  have hd' : 0 < D := by linarith
  have h1 : √t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ ht (by decide)⟩
  have h2 : √D ≤ D := Real.sqrt_le_iff.mpr ⟨hd'.le,le_self_pow₀ hd (by decide)⟩
  have h3 : 4/D*(√D*R) ≤ 4*R := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hR.le)
      (by positivity : 0 ≤ 4/D)).trans_eq ?_
    field_simp
  linarith only [h3,h4,mul_le_mul_of_nonneg_left h1 hR.le,mul_le_mul_of_nonneg_left ht hR.le]

private theorem testRow_tail_of {A : MatE d} {R t : ℝ} (hR : 0 < R) (ht' : 0 ≤ t)
    (hA : ‖A‖ ≤ R) (hh : 2*R*√t + 2*R*t + 4/(d:ℝ)*(√d*R) ≤ 1) :
    (standardPointLaw d).real {x | 1 < |testRow A (1-4/(d:ℝ)) x|} ≤ 2 * exp (-t) := by
  let M := symPart (toMat A)
  have hM : M.IsHermitian := symPart_isHermitian _
  have hm : ‖ofMat M‖ ≤ R := (symPart_norm A).trans hA
  have hs : ∑ i, hM.eigenvalues i ^ 2 ≤ R^2 := by
    rw [← frobInner_self_eq_sum_eigenvalues_sq,← norm_sq_ofMat]
    exact pow_le_pow_left₀ (norm_nonneg _) hm 2
  have hl (i : Fin d) : |hM.eigenvalues i| ≤ R := by
    apply le_of_sq_le_sq _ hR.le
    rw [sq_abs]
    exact (single_le_sum (f:=fun j => hM.eigenvalues j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans hs
  have ht : |M.trace| ≤ √d*R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt (by positivity)]
    exact (trace_sq_le_frob M).trans (mul_le_mul_of_nonneg_left
      (by rw [← norm_sq_ofMat]; exact pow_le_pow_left₀ (norm_nonneg _) hm 2) (by positivity))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (quadForm_two_sided hM hR hR hs hl ht')
  intro x hx
  change 1 < |testRow A _ x| at hx
  rw [testRow_sym,abs_div,abs_of_pos (by positivity : 0 < √(2:ℝ))] at hx
  have hv := hx.trans_le (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by norm_num)))
  change 1 < |x ⬝ᵥ (M *ᵥ x) - (1-4/(d:ℝ))*M.trace| at hv
  rw [show x ⬝ᵥ (M *ᵥ x) - (1-4/(d:ℝ))*M.trace =
      x ⬝ᵥ (M *ᵥ x) - M.trace + 4/(d:ℝ)*M.trace by ring] at hv
  have hu := hv.trans_le (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4/(d:ℝ))] at hu
  change 2*R*√t + 2*R*t ≤ |x ⬝ᵥ (M *ᵥ x) - M.trace|
  linarith only [hu,hh,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4/(d:ℝ))]

theorem testRow_tail (hd : 0 < d) (hp : 8 ≤ log d) {A : MatE d}
    (hA : ‖A‖ ≤ (log d ^ 3500)⁻¹) :
    (standardPointLaw d).real {x | 1 < |testRow A (1-4/(d:ℝ)) x|} ≤
      2 * exp (-(log d ^ 3000)) := by
  have hp1 : 1 ≤ log d := by linarith only [hp]
  have hp' : 0 < log d := by linarith only [hp]
  have h8 : 8 * (log d ^3500)⁻¹ * log d^3000 ≤ 1 := by
    have hh := hp.trans (le_self_pow₀ hp1 (by decide : (500:ℕ) ≠ 0))
    field_simp
    exact hh
  exact testRow_tail_of (by positivity) (by positivity) hA
    (heavy_scalar (by exact_mod_cast hd) (by positivity) (one_le_pow₀ hp1) h8)

private theorem heavy_test (A : MatE d) (c : ℝ) (v : Fin m → Fin d → ℝ)
    (ha : ∀ i, |testRow A c (v i)| ≤ 1) (z : Fin m → ℝ) :
    -(∑ i, |z i|) ≤ ⟪ofMat (sampleMatrix z c v),A⟫ := by
  rw [sample_pair,← sum_neg_distrib]
  refine sum_le_sum fun i _ => neg_le.mpr ?_
  exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ha i))

def HeavyGood (T : Set (MatE d)) (P : Finset (Fin m → ℝ)) (c : ℝ)
    (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ u ∈ P, ∀ z : Fin m → ℝ, (∫ y, support T (sampleMatrix u c y) ∂pilotLawMeasure d m) -
    (∑ i, |z i|) ≤ meanShift T u c (sampleMatrix z c v)

theorem heavy_tail (hd : 0 < d) (hp : 8 ≤ log d) {T : Set (MatE d)}
    (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T) (hb : ∀ B ∈ T, ‖B‖ ≤ (log d ^ 3500)⁻¹)
    (P : Finset (Fin m → ℝ)) :
    (pilotLawMeasure d m).real {v | ¬ HeavyGood T P (1-4/(d:ℝ)) v} ≤
      P.card * (m * (2 * exp (-(log d ^ 3000)))) := by
  let c := 1-4/(d:ℝ)
  choose A hA hminor using fun u : Fin m → ℝ =>
    meanShift_minorant hT hz u c (by positivity) hb
  let E (u : Fin m → ℝ) (i : Fin m) :=
    {v : Fin m → Fin d → ℝ | 1 < |testRow (A u) c (v i)|}
  have he (u : Fin m → ℝ) (i : Fin m) :
      (pilotLawMeasure d m).real (E u i) ≤ 2 * exp (-(log d ^ 3000)) := by
    have hm : MeasurableSet {x | 1 < |testRow (A u) c x|} := by
      apply measurableSet_lt measurable_const
      unfold testRow dotProduct mulVec
      fun_prop
    exact ((measurePreserving_eval (fun _ : Fin m => standardPointLaw d) i).measureReal_preimage
      hm.nullMeasurableSet).le.trans (testRow_tail hd hp (hA u))
  have hu (u) : (pilotLawMeasure d m).real (⋃ i, E u i) ≤
      m * (2 * exp (-(log d ^ 3000))) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    exact (sum_le_sum (fun i _ => he u i)).trans_eq (by simp)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le P (fun u => ⋃ i, E u i)).trans
      ((sum_le_sum fun u _ => hu u).trans_eq (by simp)))
  intro v hv
  by_contra h
  apply hv
  intro u hu' z
  have hh (i : Fin m) : |testRow (A u) c (v i)| ≤ 1 := le_of_not_gt fun hi =>
    h (Set.mem_iUnion₂.mpr ⟨u,hu',Set.mem_iUnion.mpr ⟨i,hi⟩⟩)
  rw [sub_eq_neg_add]
  exact (add_le_add (heavy_test _ c v hh z) le_rfl).trans (hminor u _)

end EllipsoidFitting.CriticalCLT.Spectral
