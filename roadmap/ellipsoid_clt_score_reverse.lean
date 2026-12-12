import roadmap.ellipsoid_clt_score_transfer
import roadmap.ellipsoid_clt_outward

/-!
# Upper comparison for the support of an independent weighted sample
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
open private Spectral.block_norm from roadmap.ellipsoid_clt_spectral_moment
variable {d m : ℕ} {w : Fin m → ℝ} {T : Set (MatE d)}

private def envelope (x : Point d) := 2*(x ⬝ᵥ x - d)^2 + 8*(d:ℝ)^2

private theorem envelope_bound (hd : 0 < d) (x : Point d) :
    (radiusSq x + √d)^2 ≤ envelope x := by
  have hh : √d ≤ d := Real.sqrt_le_iff.mpr ⟨by positivity,
    le_self_pow₀ (by exact_mod_cast hd) (by decide)⟩
  have he : radiusSq x = x ⬝ᵥ x := by simp [radiusSq,dotProduct,sq]
  rw [he]
  refine (pow_le_pow_left₀ (add_nonneg (dot_self_nonneg _) (by positivity))
    (add_le_add le_rfl hh) 2).trans ?_
  unfold envelope
  nlinarith only [sq_nonneg (x ⬝ᵥ x - 3*d)]

private theorem envelope_int (hd : 0 < d) (i : Fin m) :
    Integrable (fun z : Cloud d m => envelope (z i)) (pilotLawMeasure d m) ∧
    (∫ z : Cloud d m, envelope (z i) ∂pilotLawMeasure d m) ≤ 12*(d:ℝ)^2 := by
  have he : MeasurePreserving (fun z : Cloud d m => z i)
      (pilotLawMeasure d m) (stdGaussianPi d) :=
    measurePreserving_eval (fun _ : Fin m => stdGaussianPi d) i
  have hi := he.integrable_comp_of_integrable (length_int d).1
  simp only [Function.comp_def] at hi
  refine ⟨(hi.const_mul 2).add (integrable_const (8*(d:ℝ)^2)),?_⟩
  have hh : (∫ z : Cloud d m, (z i ⬝ᵥ z i - d)^2 ∂pilotLawMeasure d m) = 2*d :=
    (pull he (length_int d).1).trans (length_int d).2
  unfold envelope
  rw [integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul,hh,integral_const,
    probReal_univ,one_smul]
  linarith only [le_self_pow₀ (by exact_mod_cast hd : (1:ℝ) ≤ d) (show (2:ℕ) ≠ 0 by decide)]

private theorem support_sq (hd : 0 < d) (hm : m ≤ d^2) (hw : ∑ i, w i^2 = 1)
    (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T) :
    Integrable (fun z => support T (blockMatrix w 1 z)^2) (pilotLawMeasure d m) ∧
    (∫ z, support T (blockMatrix w 1 z)^2 ∂pilotLawMeasure d m) ≤ 12*(d:ℝ)^4 := by
  have hi := integrable_finsetSum univ fun i _ => (envelope_int hd (m:=m) i).1
  have hl (z : Cloud d m) : support T (blockMatrix w 1 z)^2 ≤ ∑ i, envelope (z i) := by
    obtain ⟨hl,hu⟩ := support_bounds hT hz (blockMatrix w 1 z)
    have hh := hu.trans (Spectral.block_norm w 1 z)
    rw [one_smul,identity_norm] at hh
    refine (pow_le_pow_left₀ hl hh 2).trans ((sum_mul_sq_le_sq_mul_sq univ
      (fun i => |w i / √2|) (fun i => radiusSq (z i)+√d)).trans ?_)
    simp only [sq_abs,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← sum_div,hw]
    exact (mul_le_of_le_one_left (by positivity) (by norm_num : (1:ℝ)/2 ≤ 1)).trans
      (sum_le_sum fun i _ => envelope_bound hd _)
  have hj : Integrable (fun z => support T (blockMatrix w 1 z)^2) (pilotLawMeasure d m) := by
    refine hi.mono' ((support_integrable hT hz w 1).aestronglyMeasurable.pow 2)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hl z
  refine ⟨hj,(integral_mono hj hi hl).trans ?_⟩
  rw [integral_finsetSum _ fun i _ => (envelope_int hd i).1]
  refine (sum_le_sum fun i _ => (envelope_int hd i).2).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m:ℝ) ≤ (d:ℝ)^2)
    (by positivity)).trans_eq (by ring)

theorem support_reverse (hm : m ≤ d^2) (hw : ∑ i, w i^2 = 1)
    (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T) {q p : ℝ}
    (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1)
    {c δ : ℝ} (hpos : 0 < c) (hδ : 0 ≤ δ) (he : δ ≤ c)
    {E : Set (MatE d × Cloud d m)}
    (hgood : ∀ z ∉ E, EdgeBounds (blockMatrix w 1 z.2) (correctedGOE q p z.1) c δ)
    (hbad : ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)).real E ≤ ((d:ℝ)^10)⁻¹) :
    (1-δ/c)*(∫ z, support T (blockMatrix w 1 z) ∂pilotLawMeasure d m) ≤
      (∫ g, support T (correctedGOE q p g) ∂stdGaussian (MatE d)) + 13 := by
  let μ := stdGaussian (MatE d)
  let ν := pilotLawMeasure d m
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd0
  obtain ⟨hx,hx'⟩ := support_sq hd0 hm hw hT hz
  have hy := ((memLp_two_iff_integrable_sq ((support_continuous hT hz).measurable.comp
    (corrected_meas d q p)).aestronglyMeasurable).mpr
      (support_moment hT hz hd hq hp).1).integrable (by norm_num)
  have hi := support_integrable hT hz w 1 (d:=d)
  have h := expected_comparison (support_continuous hT hz)
    (fun A => (support_bounds hT hz A).1) (support_convex hT hz) (support_scale hT hz)
    ((shifted_invariant d w 1).second μ) ((corrected_invariant d q p).first ν)
    ((sample_meas _ _ _).comp measurable_snd) ((corrected_meas _ _ _).comp measurable_fst)
    (hi.comp_snd μ) (hy.comp_fst ν) (hx.comp_snd μ) hpos hδ he (by positivity : 0 < (d:ℝ)^4) hgood
  erw [integral_prod _ (hi.comp_snd μ),integral_prod _ (hy.comp_fst ν),
    integral_prod _ (hx.comp_snd μ)] at h
  simp only [Function.comp_def,integral_const,probReal_univ,one_smul] at h
  refine h.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hbad (by positivity : 0 ≤ (d:ℝ)^4))
    (div_le_div_of_nonneg_right hx' (by positivity : 0 ≤ (d:ℝ)^4))).trans ?_
  field_simp
  linarith only [one_le_pow₀ (n:=6) hd1]

end EllipsoidFitting.CriticalCLT.Offset.Score
