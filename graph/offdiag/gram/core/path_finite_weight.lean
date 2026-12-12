import graph.offdiag.gram.core.path
import graph.offdiag.gram.glued.support_degrees
import Mathlib.Data.Fintype.CardEmbedding
import graph.offdiag.gram.core.path_old_coordinate_degrees
import graph.offdiag.gram.finite.leading

/-!
# Path finite weight

This module collects the following parts, each in its own section:

- `path_coordinate_colors`: Exact proper numerical colors of a literal clean path unit
- `path_finite_weight`: Exact finite weight of an actual clean path insertion
-/

/-! ## `path_coordinate_colors` -/

section

/-! # Exact proper numerical colors of a literal clean path unit

The fresh ordered unequal pair of numerical colors is independent of all old
proper colors. Numerical colors from different coordinate classes may agree;
only the original within-edge conflicts are enforced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem corePath_coordinate_inverse_old {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k)
    (c : GramCoordinateOccurrence k) :
    (gramCorePathCoordinateQuotientEquiv L s π P).symm (.inl (Quotient.mk _ c))=
      Quotient.mk _ (gramCorePathOldCoordinate L c) := by
  apply (gramCorePathCoordinateQuotientEquiv L s π P).injective
  rw [Equiv.apply_symm_apply,gramCorePathCoordinateQuotientEquiv_old]

private theorem corePath_coordinate_inverse_new {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (u : Fin 2) :
    (gramCorePathCoordinateQuotientEquiv L s π P).symm (.inr u)=
      Quotient.mk _ (gramCorePathNewCoordinate L (0,u)) := by
  apply (gramCorePathCoordinateQuotientEquiv L s π P).injective
  rw [Equiv.apply_symm_apply,gramCorePathCoordinateQuotientEquiv_new]
  rfl

private theorem corePath_fresh_colors_injective {k d : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k)
    (F : GramGeneratedCoordinateClassLabels (gramCorePathInsert L s π P) d) :
    Function.Injective (fun u : Fin 2 => F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inr u))) := by
  intro u v h
  change F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inr u))=
    F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inr v)) at h
  rw [corePath_coordinate_inverse_new,corePath_coordinate_inverse_new] at h
  change F.val (Quotient.mk _ (FiniteDoubleGap.left L,u))=
    F.val (Quotient.mk _ (FiniteDoubleGap.left L,v)) at h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (F.property (FiniteDoubleGap.left L) h)
  · exact False.elim (F.property (FiniteDoubleGap.left L) h.symm)
  · rfl

noncomputable def gramCorePathCoordinateColorsEquiv {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (d : ℕ) :
    GramGeneratedCoordinateClassLabels (gramCorePathInsert L s π P) d ≃
      GramGeneratedCoordinateClassLabels P d × (Fin 2↪Fin d) where
  toFun F := (⟨fun C => F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inl C)),by
      intro e h
      change F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inl (Quotient.mk _ (e,0))))=
        F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inl (Quotient.mk _ (e,1)))) at h
      rw [corePath_coordinate_inverse_old,corePath_coordinate_inverse_old] at h
      exact F.property (FiniteDoubleGap.old L e) h⟩,
    ⟨fun u => F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inr u)),
      corePath_fresh_colors_injective L s π P F⟩)
  invFun F := ⟨fun C => Sum.elim F.1.val F.2 (gramCorePathCoordinateQuotientEquiv L s π P C),by
    intro e h
    obtain ⟨j,rfl⟩ := (FiniteDoubleGap.edgeEquiv L).surjective e
    cases j with
    | inl e =>
      change Sum.elim F.1.val F.2
          (gramCorePathCoordinateQuotientEquiv L s π P (Quotient.mk _ (gramCorePathOldCoordinate L (e,0))))=
        Sum.elim F.1.val F.2
          (gramCorePathCoordinateQuotientEquiv L s π P (Quotient.mk _ (gramCorePathOldCoordinate L (e,1)))) at h
      rw [gramCorePathCoordinateQuotientEquiv_old,gramCorePathCoordinateQuotientEquiv_old] at h
      exact F.1.property e h
    | inr j =>
      change Sum.elim F.1.val F.2
          (gramCorePathCoordinateQuotientEquiv L s π P (Quotient.mk _ (gramCorePathNewCoordinate L (j,0))))=
        Sum.elim F.1.val F.2
          (gramCorePathCoordinateQuotientEquiv L s π P (Quotient.mk _ (gramCorePathNewCoordinate L (j,1)))) at h
      rw [gramCorePathCoordinateQuotientEquiv_new,gramCorePathCoordinateQuotientEquiv_new] at h
      fin_cases j
      · have hh : (0 : Fin 2)=1 := F.2.injective h
        norm_num at hh
      · have hh : (0 : Fin 2)=1 := π.symm.injective (F.2.injective h)
        norm_num at hh⟩
  left_inv F := by
    apply Subtype.ext
    funext C
    change Sum.elim
      (fun D => F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inl D)))
      (fun u => F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inr u)))
      (gramCorePathCoordinateQuotientEquiv L s π P C)=F.val C
    cases h : gramCorePathCoordinateQuotientEquiv L s π P C with
    | inl D =>
      change F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inl D))=F.val C
      rw [←h,Equiv.symm_apply_apply]
    | inr u =>
      change F.val ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inr u))=F.val C
      rw [←h,Equiv.symm_apply_apply]
  right_inv F := by
    apply Prod.ext
    · apply Subtype.ext
      funext C
      change Sum.elim F.1.val F.2 (gramCorePathCoordinateQuotientEquiv L s π P
        ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inl C)))=F.1.val C
      rw [Equiv.apply_symm_apply]
      rfl
    · apply Function.Embedding.ext
      intro u
      change Sum.elim F.1.val F.2 (gramCorePathCoordinateQuotientEquiv L s π P
        ((gramCorePathCoordinateQuotientEquiv L s π P).symm (.inr u)))=F.2 u
      rw [Equiv.apply_symm_apply]
      rfl

theorem gramCorePathCoordinateColors_card {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (d : ℕ) :
    Nat.card (GramGeneratedCoordinateClassLabels (gramCorePathInsert L s π P) d)=
      Nat.card (GramGeneratedCoordinateClassLabels P d)*d.descFactorial 2 := by
  rw [Nat.card_congr (gramCorePathCoordinateColorsEquiv L s π P d),Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_finite_weight` -/

section

/-! # Exact finite weight of an actual clean path insertion

The supplied boundary is the proved two-endpoint fiber of an actual intrinsic
clean incidence in the old generated minimum. Its sample quotient is proved
by the actual insertion. No sample-card or weight identity is assumed here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramCorePathGeneratedClassLabels_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S)
    (π : Equiv.Perm (Fin 2)) (d m : ℕ) :
    Nat.card (GramGeneratedClassLabels (gramCorePathInsert A.layout A.side π W.val) d m)=
      m*d.descFactorial 2*Nat.card (GramGeneratedClassLabels W.val d m) := by
  have hs := Nat.card_congr (gramCorePathSampleQuotientEquiv p W B S A π)
  simp only [Nat.card_sum,Nat.card_unique] at hs
  change Nat.card (Quotient (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)))=
    Nat.card (Quotient (gramSampleSetoid W.val))+1 at hs
  rw [gramGeneratedClassLabels_card,gramGeneratedClassLabels_card,hs,
    gramCorePathCoordinateColors_card,pow_succ]
  ring

theorem gramCorePathGeneratedColorWeight {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S)
    (π : Equiv.Perm (Fin 2)) (d m : ℕ) :
    gramGeneratedColorWeight (gramCorePathInsert A.layout A.side π W.val) d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*gramGeneratedColorWeight W.val d m := by
  unfold gramGeneratedColorWeight
  rw [gramCorePathGeneratedClassLabels_card,Nat.cast_mul,Nat.cast_mul]
  have he : 2*(k+2)=4+2*k := by omega
  rw [he,pow_add]
  ring

theorem gramCorePathGeneratedColorWeight_sum_orientations {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S) (d m : ℕ) :
    (∑ π : Equiv.Perm (Fin 2),gramGeneratedColorWeight (gramCorePathInsert A.layout A.side π W.val) d m)=
      ((2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*gramGeneratedColorWeight W.val d m := by
  simp only [gramCorePathGeneratedColorWeight,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem gramCorePathGeneratedColorWeight_sum_eq_featureScale_mul {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S) (d m : ℕ) (hd : 0 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑ π : Equiv.Perm (Fin 2),gramGeneratedColorWeight (gramCorePathInsert A.layout A.side π W.val) d m)=
      (gramFiniteFeatureScale d*γ)*gramGeneratedColorWeight W.val d m := by
  rw [gramCorePathGeneratedColorWeight_sum_orientations]
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hdesc : d.descFactorial 2=d*(d-1) := by
    simp only [show 2=1+1 from rfl,Nat.descFactorial_succ,Nat.descFactorial_zero,
      mul_one,Nat.sub_zero]
    rw [Nat.mul_comm]
  have hf : (2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4=gramFiniteFeatureScale d*γ := by
    rw [hdesc,Nat.cast_mul,Nat.cast_sub (by omega : 1≤ d),Nat.cast_one,←hcal]
    unfold gramFiniteFeatureScale
    field_simp [hd0]
  rw [hf]

end EllipsoidFitting.Graph.CompressedLiftGram

end
