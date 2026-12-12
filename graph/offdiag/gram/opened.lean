import graph.finite.partition.opened_kernel
import graph.offdiag.gram.leading.twist_equiv

/-!
# Opened

This module collects the following parts, each in its own section:

- `opened_sample_kernel`: The actual opened sample kernel of a leading Gram word
- `opened_root_connected_kernel`: Folding the literal opened endpoints gives the GENERATED closed sample kernel whenever those endpoints are already related by actual raw mates. No numerical/coarser pattern and no deficit premise ente
-/

/-! ## `opened_sample_kernel` -/

section

/-! # The actual opened sample kernel of a leading Gram word

Original outgoing factors use castSucc positions; original incoming factors
use succ positions, so the final incoming root is kept distinct literally.
Every actual zero-deficit matching is a checked normalized canonical twist.
Its real mate generators open the root successor cycle into a chain, proving
the folded full sample kernel exactly. No root connection is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof FinitePartitionCycles

def gramFactorOpenedSample {k : ℕ} (x : GramTraceFactor k) : Fin (k+1) :=
  if x.2.val < 2 then x.1.castSucc else x.1.succ

@[simp] theorem gramFactorOpenedSample_outgoing {k : ℕ} (i : Fin k) (u : Fin 2) :
    gramFactorOpenedSample (gramOutgoingSlot i u).1=i.castSucc := by
  fin_cases u <;> rfl

@[simp] theorem gramFactorOpenedSample_incoming {k : ℕ} (i : Fin k) (u : Fin 2) :
    gramFactorOpenedSample (gramIncomingSlot i u).1=i.succ := by
  fin_cases u <;> rfl

@[simp] theorem gramFactorOpenedSample_fold {k : ℕ} (hk : 0 < k)
    (x : GramTraceFactor k) :
    openedIndexFold hk (gramFactorOpenedSample x)=gramFactorSample x := by
  rcases x with ⟨i,u⟩
  fin_cases u
  · exact openedIndexFold_castSucc hk i
  · exact openedIndexFold_castSucc hk i
  · apply Fin.ext
    rfl
  · apply Fin.ext
    rfl

inductive GramOpenedSampleStep {k : ℕ} (P : GramRawPairing k) :
    Fin (k+1) → Fin (k+1) → Prop
  | mate (x : GramWickSlot k) : GramOpenedSampleStep P
      (gramFactorOpenedSample (P.val x).1) (gramFactorOpenedSample x.1)

def gramOpenedSampleSetoid {k : ℕ} (P : GramRawPairing k) : Setoid (Fin (k+1)) :=
  Relation.EqvGen.setoid (GramOpenedSampleStep P)

/-- Folding each original opened factor recovers the actual closed sample
coordinate. This direction holds for every actual pattern and matching. -/
theorem gramOpenedSampleSetoid_le_actual {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    gramOpenedSampleSetoid W.val ≤ Setoid.comap (openedIndexFold hk) p.sample := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    change p.sample.r
      (openedIndexFold hk (gramFactorOpenedSample (W.val.val x).1))
      (openedIndexFold hk (gramFactorOpenedSample x.1))
    rw [gramFactorOpenedSample_fold,gramFactorOpenedSample_fold]
    exact Quotient.exact (congrArg Prod.fst (W.property x))

/-- The incoming edge of a canonical sample link is the literal opened
successor, including its wrap to the new incoming root endpoint. -/
theorem gramCanonicalEdgePerm_succ_opened {k : ℕ} (r : Setoid (Fin k))
    (_hk : 0 < k) (i : Fin k) :
    (gramCanonicalEdgePerm r i).succ=openedClassSuccessor r i := by
  have hv := congrArg (fun j : Fin k => j.val) (gramCanonicalEdgePerm_next r i)
  change ((gramCanonicalEdgePerm r i).val+1)%k=(classSuccessor r i).val at hv
  have hb : (gramCanonicalEdgePerm r i).val+1 ≤ k := by
    have := (gramCanonicalEdgePerm r i).isLt
    omega
  by_cases h : (classSuccessor r i).val=0
  · have he : (gramCanonicalEdgePerm r i).val+1=k := by
      by_contra hn
      have hl : (gramCanonicalEdgePerm r i).val+1 < k := by omega
      rw [Nat.mod_eq_of_lt hl,h] at hv
      omega
    rw [openedClassSuccessor,ite_eq_left h]
    exact Fin.ext he
  · have hl : (gramCanonicalEdgePerm r i).val+1 < k := by
      by_contra hn
      have he : (gramCanonicalEdgePerm r i).val+1=k := by omega
      rw [he,Nat.mod_self] at hv
      exact h hv.symm
    rw [openedClassSuccessor,ite_eq_right h]
    apply Fin.ext
    exact (Nat.mod_eq_of_lt hl).symm.trans hv

/-- All original opened mate generators produce the full folded sample
kernel of an ACTUAL zero-deficit word. Its minimum and twist form are derived
from the checked leading classification, rather than supplied premises. -/
theorem gramOpenedSampleSetoid_eq_comap_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hδ : gramDimensionDeficit p=0) :
    gramOpenedSampleSetoid W.val=Setoid.comap (openedIndexFold hk) p.sample := by
  apply le_antisymm (gramOpenedSampleSetoid_le_actual p W hk)
  obtain ⟨t,hraw⟩ := exists_gramTwistedRawPairing_eq_of_zero_deficit p W hk hδ
  have hle : openedClassSuccessorSetoid p.sample ≤ gramOpenedSampleSetoid W.val := by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge i =>
      have hm : W.val.val (gramOutgoingSlot i 0)=
          gramIncomingSlot (gramCanonicalEdgePerm p.sample i)
            (gramPortFlip (t.val (gramCanonicalEdgePerm p.sample i))
              (gramPortFlip (t.val i) 0)) := by
        rw [←hraw,gramTwistedRawPairing_outgoing]
      have hh := Relation.EqvGen.rel _ _
        (GramOpenedSampleStep.mate (P := W.val) (gramOutgoingSlot i 0))
      rw [hm,gramFactorOpenedSample_incoming,gramFactorOpenedSample_outgoing,
        gramCanonicalEdgePerm_succ_opened p.sample hk] at hh
      exact (gramOpenedSampleSetoid W.val).symm hh
  rw [openedClassSuccessorSetoid_eq_comap p.sample hk] at hle
  exact hle

theorem gramOpenedSample_root_connected_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hδ : gramDimensionDeficit p=0) :
    (gramOpenedSampleSetoid W.val).r 0 (Fin.last k) := by
  rw [gramOpenedSampleSetoid_eq_comap_of_zero_deficit p W hk hδ]
  change p.sample.r (openedIndexFold hk 0) (openedIndexFold hk (Fin.last k))
  rw [openedIndexFold_last]
  have hzero : openedIndexFold hk (0 : Fin (k+1))=(⟨0,hk⟩ : Fin k) := by
    apply Fin.ext
    exact Nat.zero_mod k
  rw [hzero]

def gramOpenedSampleFoldMap {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    Quotient (gramOpenedSampleSetoid W.val) → Quotient p.sample :=
  Quotient.map (openedIndexFold hk) (fun _ _ h => gramOpenedSampleSetoid_le_actual p W hk h)

/-- The quotient equivalence uses the literal fold, not an arbitrary
class bijection; both split root occurrences map to the same actual class. -/
noncomputable def gramOpenedSampleQuotientEquiv {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hδ : gramDimensionDeficit p=0) :
    Quotient (gramOpenedSampleSetoid W.val) ≃ Quotient p.sample :=
  Equiv.ofBijective (gramOpenedSampleFoldMap p W hk) (by
    constructor
    · intro A B
      refine Quotient.inductionOn₂ A B ?_
      intro x y h
      apply Quotient.sound
      rw [gramOpenedSampleSetoid_eq_comap_of_zero_deficit p W hk hδ]
      change Quotient.mk p.sample (openedIndexFold hk x)=
        Quotient.mk p.sample (openedIndexFold hk y) at h
      change p.sample.r (openedIndexFold hk x) (openedIndexFold hk y)
      exact Quotient.exact h
    · intro C
      induction C using Quotient.inductionOn with
      | h i =>
        refine ⟨Quotient.mk _ i.castSucc,?_⟩
        change Quotient.mk p.sample (openedIndexFold hk i.castSucc)=Quotient.mk p.sample i
        rw [openedIndexFold_castSucc])

@[simp] theorem gramOpenedSampleQuotientEquiv_mk {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hδ : gramDimensionDeficit p=0) (i : Fin (k+1)) :
    gramOpenedSampleQuotientEquiv p W hk hδ (Quotient.mk _ i)=
      Quotient.mk p.sample (openedIndexFold hk i) := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `opened_root_connected_kernel` -/

section

/-! Folding the literal opened endpoints gives the GENERATED closed sample
kernel whenever those endpoints are already related by actual raw mates.
No numerical/coarser pattern and no deficit premise enters this bridge. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FinitePartitionCycles
variable {k : ℕ} (P : GramRawPairing k) (hk : 0< k)

theorem gramOpenedSampleSetoid_le_generated :
    gramOpenedSampleSetoid P ≤ Setoid.comap (openedIndexFold hk) (gramSampleSetoid P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    change (gramSampleSetoid P).r
      (openedIndexFold hk (gramFactorOpenedSample (P.val z).1))
      (openedIndexFold hk (gramFactorOpenedSample z.1))
    rw [gramFactorOpenedSample_fold,gramFactorOpenedSample_fold]
    exact Relation.EqvGen.rel _ _ (GramSampleStep.mate z)

variable (hr : (gramOpenedSampleSetoid P).r 0 (Fin.last k))

include hr in
theorem gramOpenedSample_fold_related_of_root_connected (x : Fin (k+1)) :
    (gramOpenedSampleSetoid P).r x (openedIndexFold hk x).castSucc := by
  by_cases hx : x.val< k
  · have he : (openedIndexFold hk x).castSucc=x := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hx
    rw [he]
  · have he : x=Fin.last k := Fin.ext (by have h:=x.isLt;change x.val=k;omega)
    rw [he,openedIndexFold_last]
    exact (gramOpenedSampleSetoid P).symm hr

include hk hr in
theorem gramSampleSetoid_castSucc_le_opened_of_root_connected :
    gramSampleSetoid P ≤ Setoid.comap (Fin.castSucc : Fin k→ Fin (k+1)) (gramOpenedSampleSetoid P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    have h0:=gramOpenedSample_fold_related_of_root_connected P hk hr (gramFactorOpenedSample (P.val z).1)
    have h1:=gramOpenedSample_fold_related_of_root_connected P hk hr (gramFactorOpenedSample z.1)
    rw [gramFactorOpenedSample_fold] at h0 h1
    exact (gramOpenedSampleSetoid P).trans ((gramOpenedSampleSetoid P).symm h0)
      ((gramOpenedSampleSetoid P).trans
        (Relation.EqvGen.rel _ _ (GramOpenedSampleStep.mate z)) h1)

include hr in
theorem gramOpenedSampleSetoid_eq_comap_of_root_connected :
    gramOpenedSampleSetoid P=Setoid.comap (openedIndexFold hk) (gramSampleSetoid P) := by
  apply le_antisymm (gramOpenedSampleSetoid_le_generated P hk)
  intro x y h
  exact (gramOpenedSampleSetoid P).trans
    (gramOpenedSample_fold_related_of_root_connected P hk hr x)
    ((gramOpenedSampleSetoid P).trans
      (gramSampleSetoid_castSucc_le_opened_of_root_connected P hk hr h)
      ((gramOpenedSampleSetoid P).symm
        (gramOpenedSample_fold_related_of_root_connected P hk hr y)))

noncomputable def gramOpenedGeneratedSampleFold :
    Quotient (gramOpenedSampleSetoid P)→ Quotient (gramSampleSetoid P) :=
  Quotient.map (openedIndexFold hk) (fun _ _ h=>gramOpenedSampleSetoid_le_generated P hk h)

/-- The actual fold is bijective; its inverse uses the literal outgoing
section. In particular this map preserves the real root class. -/
noncomputable def gramOpenedGeneratedSampleQuotientEquiv
    (hr : (gramOpenedSampleSetoid P).r 0 (Fin.last k)) :
    Quotient (gramOpenedSampleSetoid P)≃Quotient (gramSampleSetoid P) :=
  Equiv.ofBijective (gramOpenedGeneratedSampleFold P hk) (by
    constructor
    · intro A B
      refine Quotient.inductionOn₂ A B ?_
      intro x y h
      apply Quotient.sound
      rw [gramOpenedSampleSetoid_eq_comap_of_root_connected P hk hr]
      change Quotient.mk (gramSampleSetoid P) (openedIndexFold hk x)=
        Quotient.mk (gramSampleSetoid P) (openedIndexFold hk y) at h
      change (gramSampleSetoid P).r (openedIndexFold hk x) (openedIndexFold hk y)
      exact Quotient.exact h
    · intro C
      induction C using Quotient.inductionOn with
      | h i=>
        refine ⟨Quotient.mk _ i.castSucc,?_⟩
        change Quotient.mk (gramSampleSetoid P) (openedIndexFold hk i.castSucc)=Quotient.mk _ i
        rw [openedIndexFold_castSucc])

@[simp] theorem gramOpenedGeneratedSampleQuotientEquiv_mk
    (hr : (gramOpenedSampleSetoid P).r 0 (Fin.last k)) (x : Fin (k+1)) :
    gramOpenedGeneratedSampleQuotientEquiv P hk hr (Quotient.mk _ x)=
      Quotient.mk (gramSampleSetoid P) (openedIndexFold hk x) := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
