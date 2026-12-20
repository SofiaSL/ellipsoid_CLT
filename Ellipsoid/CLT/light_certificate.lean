import Ellipsoid.CLT.light_game

/-! # Turning a win on a light-tail net into a nuclear norm certificate

Paper: Proposition 3.14 (related estimate). The chosen matrix kills the head exactly. Only the
normalized tail is rounded, so the mesh error is uniform in the head. -/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Separator.Light
open Offset TighterWindow
open private bilinear from Ellipsoid.CLT.separator_clip

variable {d m : ℕ} {v : Fin m → Point d} {H : Finset (Fin m)}

private theorem scaled_test (hd : 0 < d) {B : MatE d} (hB : B ∈ tests v H) :
    QFBound ((√d / 10) • toMat B) 1 := by
  refine ⟨hB.2.1.isSymm.smul _, fun x => ?_⟩
  let y : V (Fin d) := toLp 2 x
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ √d / 10)]
  have h := (bilinear (toMat B) y y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB.2.2.1 (norm_nonneg _))
      (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √d / 10)).trans_eq ?_
  calc
    _ = ‖y‖^2 := by field_simp
    _ = _ := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [y,one_mul,dotProduct,sq]

private theorem scaled_pairing (hd : 0 < d) (z : Fin m → ℝ) (B : MatE d) :
    frobInner (adjMap v z) ((√d / 10) • toMat B) = √2 / 10 * rowScore v z B := by
  rw [frobInner_adjMap_left,rowScore,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frobInner_smul_right',features,frobInner_feature,Offset.feature_inner,rankOne_evaluation]
  field_simp

/-- The matrix winning at a net point remains a certificate after rounding
the tail and restoring arbitrary values on the head. Paper: Proposition 3.14 (related estimate). -/
theorem certify {C K δ : ℝ} (hd : 0 < d) (hc : 0 < C) (hb : C*δ ≤ 1/4000)
    (hv : UpperGood C v) {U : Set (Fin m → ℝ)}
    (hn : ∀ z ∈ lightSphere K d H, ∃ u ∈ U, l2 (z-u) ≤ δ) (hw : Wins v H U)
    (h t : Fin m → ℝ) (hh : ∀ i, i ∉ H → h i = 0) (ht : ∀ i, i ∈ H → t i = 0)
    (hl : IsLight K d t) :
    NucGe (adjMap v (h + t)) ((1/2000:ℝ) * d * l2 t) := by
  rcases (l2_nonneg t).eq_or_lt with h0 | hp
  · exact nucGe_of_l2_eq_zero h0.symm
  let z := (l2 t)⁻¹ • t
  have hz : z ∈ lightSphere K d H := by
    refine ⟨fun i hi => by simp [z,ht i hi],fun i => ?_,?_⟩
    · unfold z
      rw [sqSum_smul,Pi.smul_apply,smul_eq_mul,
        mul_pow,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hl i) (sq_nonneg _)
    · have he : sqSum t = l2 t ^ 2 := (Real.sq_sqrt (sqSum_nonneg t)).symm
      unfold z
      rw [sqSum_smul,he,← mul_pow,inv_mul_cancel₀ hp.ne',one_pow]
  obtain ⟨u,hu,hzu⟩ := hn z hz
  obtain ⟨B,hB,hwin⟩ := hw u hu
  let X := (√d / 10) • toMat B
  have hX : QFBound X 1 := scaled_test hd hB
  have hgain : (d:ℝ)/1000 ≤ frobInner (adjMap v u) X := by
    unfold X
    rw [scaled_pairing hd]
    have hs : (1:ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
    calc
      _ = 1/10 * ((d:ℝ)/100) := by ring
      _ ≤ _ := mul_le_mul (by gcongr) hwin (by positivity) (by positivity)
  have herr : frobInner (adjMap v (u-z)) X ≤ (d:ℝ)/4000 := by
    have hdist : l2 (u-z) ≤ δ := by rw [← l2_neg,neg_sub]; exact hzu
    refine (hv (u-z) X hX).trans ?_
    calc
      _ ≤ C*d*δ := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (C*δ)*d := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg d)).trans_eq (by ring)
  have htail : (1/2000:ℝ)*d ≤ frobInner (adjMap v z) X := by
    rw [← sub_add_cancel u z,adjMap_add,frobInner_add_left] at hgain
    linarith only [hgain,herr,Nat.cast_nonneg (α:=ℝ) d]
  have hhead : frobInner (adjMap v h) X = 0 := by
    unfold X
    rw [scaled_pairing hd,rowScore,Finset.sum_eq_zero, mul_zero]
    intro i _
    by_cases hi : i ∈ H
    · rw [hB.2.2.2 i hi,mul_zero]
    · rw [hh i hi,zero_mul]
  intro s hs
  refine ⟨X,hX,hs.le.trans ?_⟩
  have htz : t = l2 t • z := by unfold z; rw [smul_inv_smul₀ hp.ne']
  rw [adjMap_add,frobInner_add_left,hhead,zero_add]
  conv_rhs => rw [htz,adjMap_smul,frobInner_smul_left]
  rw [mul_comm _ (l2 t)]
  exact mul_le_mul_of_nonneg_left htail hp.le

end EllipsoidFitting.CriticalCLT.Separator.Light
