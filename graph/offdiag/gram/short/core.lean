import graph.offdiag.gram.all.core
import graph.offdiag.gram.intrinsic.segment_coordinates
import graph.offdiag.gram.defect_tail_split

/-!
# Core

This module collects the following parts, each in its own section:

- `core_schemes`: Actual short marked residual cores form a bounded finite family
- `core_mass`: Finite-label mass of the genuine bounded residual cores
-/

/-! ## `core_schemes` -/

section

/-! # Actual short marked residual cores form a bounded finite family

The physical-edge partition and the literal occurrence ledger bound the
original trace length. The finite family below consists of genuine
original minima with their actual enriched structure, not abstract graphs.
No contraction, fiber surjection or whole-moment estimate is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance shortCoreQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance shortCoreVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

 theorem gramAllCore_short_segments_length_le {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (hk : 0 < k) (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (hshort : ∀C : GramIntrinsicCoreSegmentClass p,Nat.card (GramIntrinsicSegmentPhysicalEdge p C) ≤ 4) :
    k ≤ 56*(gramDimensionDeficit p).toNat := by
  have hlength:=gramAllCore_length_le_core_physical_edges p W hmin hk hfull
  have hcoord:=congrArg GramWickPattern.coordinate hmin
  have hclasses:=gramIntrinsicCoreSegmentClasses_card_le_fourteen_deficit p W hcoord hk hA
  have hphysical : Nat.card (GramIntrinsicCorePhysicalEdge p)≤
      4*Nat.card (GramIntrinsicCoreSegmentClass p) := by
    rw [gramIntrinsicCorePhysicalEdge_card_eq_sum_segments]
    calc
      _ ≤ ∑ _C : GramIntrinsicCoreSegmentClass p,4:=Finset.sum_le_sum (fun C _ => hshort C)
      _=_:=by simp [Nat.card_eq_fintype_card,Nat.mul_comm]
  omega

 theorem exists_gramAllCore_long_segment_of_length {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (hk : 0 < k) (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (hlong : 56*(gramDimensionDeficit p).toNat < k) :
    ∃C : GramIntrinsicCoreSegmentClass p,4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C) := by
  by_contra hh
  have hs : ∀C : GramIntrinsicCoreSegmentClass p,Nat.card (GramIntrinsicSegmentPhysicalEdge p C) ≤ 4:=by
    intro C
    by_contra hc
    exact hh ⟨C,by omega⟩
  have h:=gramAllCore_short_segments_length_le p W hmin hk hfull hA hs
  omega

 def GramActualShortCoreProperty {k : ℕ} (δ : ℕ) (A : GramMinimalConfiguration k) : Prop :=
  0 < k ∧ (∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v) ∧
    (gramIntrinsicCoreAttachments A.1).Nonempty ∧ (gramDimensionDeficit A.1).toNat=δ ∧
    ∀C : GramIntrinsicCoreSegmentClass A.1,Nat.card (GramIntrinsicSegmentPhysicalEdge A.1 C) ≤ 4

 abbrev GramActualShortCoreScheme (δ : ℕ) :=
  Σ q : Fin (56*δ+1),{A : GramMinimalConfiguration q.val // GramActualShortCoreProperty δ A}

 noncomputable instance gramActualShortCoreSchemeFintype (δ : ℕ) :
    Fintype (GramActualShortCoreScheme δ) := Fintype.ofFinite _

 noncomputable def gramActualShortCoreSchemeOf {k : ℕ} (δ : ℕ)
    (A : GramMinimalConfiguration k) (hA : GramActualShortCoreProperty δ A) :
    GramActualShortCoreScheme δ :=
  ⟨⟨k,by
    have h:=gramAllCore_short_segments_length_le A.1 A.2.val A.2.property
      hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.2
    rw [hA.2.2.2.1] at h
    omega⟩,⟨A,hA⟩⟩

 theorem gramActualShortCoreScheme_card_le (δ : ℕ) :
    Nat.card (GramActualShortCoreScheme δ) ≤ (56*δ+1)*(4*(56*δ+1))^(112*δ) := by
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ q : Fin (56*δ+1),(4*(56*δ+1))^(112*δ):=by
      apply Finset.sum_le_sum
      intro q _
      have hsub : Nat.card {A : GramMinimalConfiguration q.val // GramActualShortCoreProperty δ A}≤
          Nat.card (GramMinimalConfiguration q.val):=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      apply hsub.trans
      apply (gramMinimalConfiguration_card_le_raw_mates q.val).trans
      exact (Nat.pow_le_pow_left (by have hq:=q.isLt;omega : 4*q.val ≤ 4*(56*δ+1)) _).trans
        (Nat.pow_le_pow_right (by omega : 0 < 4*(56*δ+1)) (by have hq:=q.isLt;omega : 2*q.val ≤ 112*δ))
    _=_:=by simp [Nat.mul_comm]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_mass` -/

section

/-! # Finite-label mass of the genuine bounded residual cores

Only the bounded actual residual family is summed here. This does not
replace the still-required signed contraction/decoration fiber identity
for full original marked configurations.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramActualShortCoreScheme_weight_le {δ d m : ℕ}
    (hd : 0 < d) (hm : (m : ℝ)/(d : ℝ)^2 ≤ 1)
    (S : GramActualShortCoreScheme δ) :
    gramMinimalColorWeight S.2.val d m ≤ (d : ℝ)^(2-(δ : ℤ)) := by
  let A:=S.2.val
  have hnonneg:=gram_dimension_deficit_nonneg A.1 A.2.val S.2.property.1
  have hδ : gramDimensionDeficit A.1=(δ : ℤ):=by
    have h:=congrArg (fun n : ℕ=>(n : ℤ)) S.2.property.2.2.2.1
    exact (Int.toNat_of_nonneg hnonneg).symm.trans h
  have hρ0 : 0 ≤ (m : ℝ)/(d : ℝ)^2:=by positivity
  have hp : ((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient A.1.sample) ≤ 1:=pow_le_one₀ hρ0 hm
  have hbase:=gramMinimalColorWeight_le_independent_class_weight (d:=d) (m:=m) A hd
  rw [hδ] at hbase
  exact hbase.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hp (zpow_nonneg (Nat.cast_nonneg d) _))

 noncomputable def gramActualShortCoreMass (δ d m : ℕ) : ℝ :=
  ∑ S : GramActualShortCoreScheme δ,gramMinimalColorWeight S.2.val d m

 theorem gramActualShortCoreMass_le (δ d m : ℕ) (hd : 0 < d)
    (hm : (m : ℝ)/(d : ℝ)^2 ≤ 1) :
    gramActualShortCoreMass δ d m ≤
      (((56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ)*(d : ℝ)^(2-(δ : ℤ)) := by
  unfold gramActualShortCoreMass
  calc
    _≤∑ _S : GramActualShortCoreScheme δ,(d : ℝ)^(2-(δ : ℤ)):=
      Finset.sum_le_sum (fun S _=>gramActualShortCoreScheme_weight_le hd hm S)
    _=((Nat.card (GramActualShortCoreScheme δ) : ℕ) : ℝ)*(d : ℝ)^(2-(δ : ℤ)):=by
      simp [Nat.card_eq_fintype_card]
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast gramActualShortCoreScheme_card_le δ)
      (zpow_nonneg (Nat.cast_nonneg d) _)

end EllipsoidFitting.Graph.CompressedLiftGram

end
