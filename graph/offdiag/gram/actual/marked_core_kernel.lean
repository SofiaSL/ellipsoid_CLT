import graph.offdiag.gram.restricted.core_family_equiv
import graph.offdiag.gram.ordered.gap_mark_transport

/-!
# Marked core kernel

This module collects the following parts, each in its own section:

- `core_decoration_kernel`: The literal clean/dirty source kernel of each actual terminal
- `marked_core_kernel`: Actual marked rooted families retain their literal terminal marks
-/

/-! ## `core_decoration_kernel` -/

section

/-! # The literal clean/dirty source kernel of each actual terminal

The clean count is read from the actual retained original edges. It is
not an extra scheme address. The exact original-family identity becomes
a product of the two genuine local series, before any signed polynomial
functional or bound is applied.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramRestrictedGapWeightSeries_actual_mask {q : ℕ} (B : GramMinimalConfiguration q)
    (j : Fin q) (d m : ℕ) :
    gramRestrictedGapWeightSeries (gramActualCoreSourceMask B j) d m=
      if j∈gramIntrinsicCoveredEdges B.1 then gramIndependentGapWeightSeries d m
      else gramLocalTreeWeightSeries d m := by
  by_cases hc : j∈gramIntrinsicCoveredEdges B.1
  · have hm : gramActualCoreSourceMask B j=true:=(gramActualCoreSourceMask_eq_true B j).mpr hc
    rw [hm,ite_eq_left hc,gramRestrictedGapWeightSeries_true]
  · have hm : gramActualCoreSourceMask B j=false:=by
      cases he : gramActualCoreSourceMask B j with
      | false => rfl
      | true => exact False.elim (hc ((gramActualCoreSourceMask_eq_true B j).mp he))
    rw [hm,ite_eq_right hc,gramRestrictedGapWeightSeries_false]

 theorem gramActualCoreSourceSeries_product {q : ℕ} (B : GramMinimalConfiguration q) (d m : ℕ) :
    (∏j : Fin q,gramRestrictedGapWeightSeries (gramActualCoreSourceMask B j) d m)=
      (gramIndependentGapWeightSeries d m)^(gramIntrinsicCoveredEdges B.1).card*
        (gramLocalTreeWeightSeries d m)^(q-(gramIntrinsicCoveredEdges B.1).card) := by
  simp_rw [gramRestrictedGapWeightSeries_actual_mask]
  rw [Finset.prod_ite]
  have ht : Finset.univ.filter (fun j : Fin q=>j∈gramIntrinsicCoveredEdges B.1)=
      gramIntrinsicCoveredEdges B.1:=by ext j;simp
  have hf : Finset.univ.filter (fun j : Fin q=>j∉gramIntrinsicCoveredEdges B.1)=
      Finset.univ\gramIntrinsicCoveredEdges B.1:=by ext j;simp
  rw [ht,hf]
  simp only [Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin]

 noncomputable def gramActualCoreDecorationSeries {q : ℕ} (B : GramMinimalConfiguration q)
    (d m : ℕ) : PowerSeries ℝ :=
  (gramIndependentGapWeightSeries d m)^(gramIntrinsicCoveredEdges B.1).card*
    (gramLocalTreeWeightSeries d m)^(q-(gramIntrinsicCoveredEdges B.1).card)

 theorem gramActualRootedCoreConfiguration_weighted_kernel (q n : ℕ) (hq : 0 < q)
    (d m : ℕ) (Φ : ℤ → ℝ) :
    (∑A : GramActualRootedCoreConfiguration q n,
      Φ (gramDimensionDeficit A.val.1)*gramMinimalColorWeight A.val d m)=
      ∑B : GramActualAllCoreConfiguration q,
        Φ (gramDimensionDeficit B.val.1)*gramMinimalColorWeight B.val d m*
          PowerSeries.coeff n (gramActualCoreDecorationSeries B.val d m) := by
  rw [gramActualRootedCoreConfiguration_weighted_sum q n hq d m Φ]
  apply Finset.sum_congr rfl
  intro B _
  rw [gramActualCoreSourceSeries_product]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `marked_core_kernel` -/

section

/-! # Actual marked rooted families retain their literal terminal marks

The admissible decoder's real attachment equivalences preserve the full
attachment cardinality. Thus arbitrary signed functions of deficit and
mark count pass through the actual original-family bijection. In
particular a low-defect marked cutoff remains a terminal condition.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramCoreMarkTransport_attachment_card {j k : ℕ} {p : GramWickPattern j}
    {q : GramWickPattern k} {f : GramSampleEndpoint j↪GramSampleEndpoint k}
    (T : GramCoreMarkTransport p q f) :
    (gramIntrinsicCoreAttachments q).card=(gramIntrinsicCoreAttachments p).card := by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    (Nat.card_congr T.attachments).symm

 theorem gramLength_attachment_card {j k : ℕ} (h : j=k) (Q : GramMinimalConfiguration j) :
    (gramIntrinsicCoreAttachments (gramMinimalConfigurationLengthEquiv h Q).1).card=
      (gramIntrinsicCoreAttachments Q.1).card := by
  subst k
  rfl

 theorem gramOrderedGapInsert_attachment_card_of_admissible {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (hC : C.1.val=0 ∨ i∈gramIntrinsicCoveredEdges Q.1) :
    (gramIntrinsicCoreAttachments (gramOrderedGapInsert hq i n C Q).1).card=
      (gramIntrinsicCoreAttachments Q.1).card :=
  gramCoreMarkTransport_attachment_card (gramOrderedGapCoreMarkTransport hq i n C Q hC)

 theorem gramRestrictedAscendingDecode_attachment_card (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r ≤ q) (Q : GramMinimalConfiguration q)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE hr j))) :
    (gramIntrinsicCoreAttachments (gramRestrictedAscendingDecode r n hq hr Q C).1).card=
      (gramIntrinsicCoreAttachments Q.1).card := by
  induction r generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => exact Empty.elim C
  | succ r ih =>
    let t:=n-C.1.val
    let R:=gramRestrictedAscendingDecode r t hq (by omega) Q C.2.2
    let i : Fin (q+t):=⟨r+t,by omega⟩
    have ha : (gramRestrictedGapEmbed _ C.1.val C.2.1).1.val=0 ∨
        i∈gramIntrinsicCoveredEdges R.1 :=
      gramRestrictedAscendingDecode_next_admissible r t C.1.val hq (by omega) Q C.2.2 C.2.1
    change (gramIntrinsicCoreAttachments
      (gramMinimalConfigurationLengthEquiv
        (by have hc:=C.1.isLt;dsimp [t];omega : (q+t)+C.1.val=q+n)
        (gramOrderedGapInsert (by omega) i C.1.val (gramRestrictedGapEmbed _ C.1.val C.2.1) R)).1).card=_
    rw [gramLength_attachment_card,gramOrderedGapInsert_attachment_card_of_admissible _ _ _ _ _ ha]
    exact ih t (by omega) C.2.2

 theorem gramActualRootedCoreConfiguration_marked_weighted_kernel (q n : ℕ) (hq : 0 < q)
    (d m : ℕ) (Ψ : ℤ → ℕ → ℝ) :
    (∑A : GramActualRootedCoreConfiguration q n,
      Ψ (gramDimensionDeficit A.val.1) (gramIntrinsicCoreAttachments A.val.1).card*
        gramMinimalColorWeight A.val d m)=
      ∑B : GramActualAllCoreConfiguration q,
        Ψ (gramDimensionDeficit B.val.1) (gramIntrinsicCoreAttachments B.val.1).card*
          gramMinimalColorWeight B.val d m*
            PowerSeries.coeff n (gramActualCoreDecorationSeries B.val d m) := by
  calc
    _=∑X : GramRestrictedCorePrefixCode q q n le_rfl,
        Ψ (gramDimensionDeficit (gramRestrictedCorePrefixDecode q q n hq le_rfl X).1)
          (gramIntrinsicCoreAttachments (gramRestrictedCorePrefixDecode q q n hq le_rfl X).1).card*
          gramMinimalColorWeight (gramRestrictedCorePrefixDecode q q n hq le_rfl X) d m :=
      ((gramActualRootedCoreFamilyEquiv q n hq).sum_comp
        (fun A : GramActualRootedCoreConfiguration q n=>
          Ψ (gramDimensionDeficit A.val.1) (gramIntrinsicCoreAttachments A.val.1).card*
            gramMinimalColorWeight A.val d m)).symm
    _=∑B : GramActualAllCoreConfiguration q,
        Ψ (gramDimensionDeficit B.val.1) (gramIntrinsicCoreAttachments B.val.1).card*
          gramMinimalColorWeight B.val d m*
            gramRestrictedGapArrayCoefficient q n d m (fun j=>gramActualCoreSourceMask B.val j) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro B _
      change (∑C : GramRestrictedGapArray q n (fun j=>gramActualCoreSourceMask B.val j),
        Ψ (gramDimensionDeficit (gramRestrictedAscendingDecode q n hq le_rfl B.val C).1)
          (gramIntrinsicCoreAttachments (gramRestrictedAscendingDecode q n hq le_rfl B.val C).1).card*
          gramMinimalColorWeight (gramRestrictedAscendingDecode q n hq le_rfl B.val C) d m)=_
      simp_rw [gramRestrictedAscendingDecode_deficit,gramRestrictedAscendingDecode_attachment_card,
        gramRestrictedAscendingDecode_weight]
      unfold gramRestrictedGapArrayCoefficient
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      simp only [Fin.castLE_rfl,Function.id_def]
      ring
    _=_:=by
      apply Finset.sum_congr rfl
      intro B _
      rw [gramRestrictedGapArrayCoefficient_eq_coeff_product,gramActualCoreSourceSeries_product]
      rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
