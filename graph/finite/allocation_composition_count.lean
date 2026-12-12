import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Allocation composition count

This module collects the following parts, each in its own section:

- `box_zero_extension`: Exact completion of a dependent finite length box. The omitted points vanish individually; no absolute values or extra count occur.
- `bridge_hull_iso`: Original bridge-cut hulls commute with graph isomorphisms
- `class_split`: Splitting finite quotient classes into retained and removed classes
- `composition_subset_count`: Fixed-length compositions have a literal subset code
- `allocation_composition_count`: Positive-support allocations have a pair of literal subset codes
-/

/-! ## `box_zero_extension` -/

section

/-! Exact completion of a dependent finite length box. The omitted
points vanish individually; no absolute values or extra count occur. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteCoordinateAdjoint
variable {I : Type*} [Fintype I]

 def finiteBoxEmbedding (D : I → ℕ) (L : ℕ) (hD : ∀i,D i≤ L) :
    ((i : I) → Fin (D i+1)) ↪ (I → Fin (L+1)) where
  toFun q i:=⟨(q i).val,lt_of_lt_of_le (q i).isLt (Nat.add_le_add_right (hD i) 1)⟩
  inj' q r h:=by
    funext i
    apply Fin.ext
    exact congrArg (fun x : I → Fin (L+1)=>(x i).val) h

 theorem finiteBox_sum_eq_of_vanishing (D : I → ℕ) (L : ℕ) (hD : ∀i,D i≤ L)
    (f : (I → Fin (L+1)) → ℝ)
    (hzero : ∀q,(∃i,D i<(q i).val)→ f q=0) :
    (∑q : (i : I) → Fin (D i+1),f (finiteBoxEmbedding D L hD q))=
      ∑q : I → Fin (L+1),f q:=by
  classical
  let S : Finset (I → Fin (L+1)):=Finset.univ.filter (fun q=>∀i,(q i).val≤ D i)
  have hs : (∑q : (i : I) → Fin (D i+1),f (finiteBoxEmbedding D L hD q))=∑q∈S,f q:=by
    apply Finset.sum_bij (fun q _=>finiteBoxEmbedding D L hD q)
    · intro q _
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      intro i
      exact Nat.le_of_lt_succ (q i).isLt
    · intro q _ r _ h
      exact (finiteBoxEmbedding D L hD).injective h
    · intro q hq
      have hh : ∀i,(q i).val≤ D i:=(Finset.mem_filter.mp hq).2
      refine ⟨fun i=>⟨(q i).val,Nat.lt_succ_iff.mpr (hh i)⟩,Finset.mem_univ _,?_⟩
      funext i
      apply Fin.ext
      rfl
    · intro q _
      rfl
  rw [hs]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q _ hq
  apply hzero
  have hn : ¬∀i,(q i).val≤ D i:=by
    simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using hq
  push Not at hn
  exact hn

end EllipsoidFitting.Graph.FiniteCoordinateAdjoint

end

/-! ## `bridge_hull_iso` -/

section

/-! # Original bridge-cut hulls commute with graph isomorphisms -/

namespace EllipsoidFitting.Graph.CompressedLiftGram

def graphBridgeCutHull {A : Type*} (G : SimpleGraph A) (P : A → Prop) (v : A) : Prop :=
  ∀ x y : A,G.Adj x y → G.IsBridge s(x,y) →
    ∃ q : A,P q ∧ (G.deleteEdges {s(x,y)}).Reachable v q

def graphIsoDeletePair {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (u v : A) :
    G.deleteEdges {s(u,v)} ≃g H.deleteEdges {s(f u,f v)} where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro x y
    have heq : s(f x,f y)=s(f u,f v) ↔ s(x,y)=s(u,v) := by
      simp only [Sym2.eq_iff,f.injective.eq_iff]
    simp only [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff]
    change (H.Adj (f x) (f y) ∧ ¬s(f x,f y)=s(f u,f v)) ↔
      (G.Adj x y ∧ ¬s(x,y)=s(u,v))
    rw [f.map_rel_iff,heq]

theorem graphIso_isBridge_iff {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (u v : A) : H.IsBridge s(f u,f v) ↔ G.IsBridge s(u,v) := by
  rw [SimpleGraph.isBridge_iff,SimpleGraph.isBridge_iff]
  exact not_congr (@SimpleGraph.Iso.reachable_iff _ _ _ _ (graphIsoDeletePair f u v) u v)

theorem graphBridgeCutHull_map {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (P : A → Prop) (Q : B → Prop)
    (hP : ∀ v,P v → Q (f v)) (v : A) :
    graphBridgeCutHull G P v → graphBridgeCutHull H Q (f v) := by
  intro hv x y hxy hbr
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  obtain ⟨q,hq,hr⟩ := hv x y (f.map_rel_iff.mp hxy) ((graphIso_isBridge_iff f x y).mp hbr)
  refine ⟨f q,hP q hq,?_⟩
  exact (@SimpleGraph.Iso.reachable_iff _ _ _ _ (graphIsoDeletePair f x y) v q).mpr hr

theorem graphBridgeCutHull_iso_iff {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (P : A → Prop) (Q : B → Prop)
    (hP : ∀ v,P v ↔ Q (f v)) (v : A) :
    graphBridgeCutHull G P v ↔ graphBridgeCutHull H Q (f v) := by
  constructor
  · exact graphBridgeCutHull_map f P Q (fun u => (hP u).mp) v
  · intro hv
    have hh := graphBridgeCutHull_map f.symm Q P (fun u hu =>
      (hP (f.symm u)).mpr (by simpa only [f.apply_symm_apply] using hu)) (f v) hv
    simpa only [f.symm_apply_apply] using hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `class_split` -/

section

/-! # Splitting finite quotient classes into retained and removed classes -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Two injective class maps with disjoint and covering ranges give an
explicit decomposition of the target into their coproduct. -/
noncomputable def sumEquivOfInjectionsCover {A B C : Type*}
    (f : A → C) (g : B → C) (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisjoint : ∀ a b, f a ≠ g b)
    (hcover : ∀ c, (∃ a, f a = c) ∨ (∃ b, g b = c)) : A ⊕ B ≃ C :=
  Equiv.ofBijective (Sum.elim f g) (by
    constructor
    · intro x y h
      cases x with
      | inl a =>
        cases y with
        | inl a' => exact congrArg Sum.inl (hf h)
        | inr b => exact (hdisjoint a b h).elim
      | inr b =>
        cases y with
        | inl a => exact (hdisjoint a b h.symm).elim
        | inr b' => exact congrArg Sum.inr (hg h)
    · intro c
      rcases hcover c with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact ⟨Sum.inl a, ha⟩
      · exact ⟨Sum.inr b, hb⟩)

/-- Cardinal bookkeeping for the retained quotient classes plus the removed
vertices. No chosen enumeration or quotient representatives are needed. -/
theorem nat_card_eq_add_of_injections_cover {A B C : Type*} [Finite A] [Finite B]
    (f : A → C) (g : B → C) (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisjoint : ∀ a b, f a ≠ g b)
    (hcover : ∀ c, (∃ a, f a = c) ∨ (∃ b, g b = c)) :
    Nat.card C = Nat.card A + Nat.card B := by
  calc
    Nat.card C = Nat.card (A ⊕ B) :=
      (Nat.card_congr (sumEquivOfInjectionsCover f g hf hg hdisjoint hcover)).symm
    _ = Nat.card A + Nat.card B := Nat.card_sum

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `composition_subset_count` -/

section

/-! # Fixed-length compositions have a literal subset code

Keeping all left boundaries and omitting the virtual final boundary yields
one subset of Fin k with exactly as many elements as composition blocks.
This supplies the sharp binomial envelope for noncrossing size/minimum codes.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteCompositionCount

noncomputable def cutSet {k : ℕ} (c : Composition k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => i.castSucc∈c.boundaries)

theorem cutSet_image {k : ℕ} (c : Composition k) :
    (cutSet c).image Fin.castSucc=c.boundaries.erase (Fin.last k) := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,(Finset.mem_filter.mp hi).2⟩
  · intro hx
    obtain ⟨hn,hmem⟩ := Finset.mem_erase.mp hx
    have hval : x.val < k := by
      have hxk : x.val ≠ k := fun h => hn (Fin.ext h)
      omega
    let i : Fin k := ⟨x.val,hval⟩
    have hi : i.castSucc=x := Fin.ext rfl
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ hmem⟩,hi⟩

theorem cutSet_card {k : ℕ} (c : Composition k) : (cutSet c).card=c.length := by
  have hm : Fin.last k∈c.boundaries := c.toCompositionAsSet.getLast_mem
  have hh := congrArg Finset.card (cutSet_image c)
  have hinj : Function.Injective (Fin.castSucc : Fin k → Fin (k+1)) := by
    intro a b h
    exact Fin.ext (congrArg (fun x : Fin (k+1) => x.val) h)
  rw [Finset.card_image_of_injective _ hinj,Finset.card_erase_of_mem hm,
    c.card_boundaries_eq_succ_length] at hh
  omega

theorem cutSet_injective (k : ℕ) : Function.Injective (cutSet (k := k)) := by
  intro c d h
  have hc : Fin.last k∈c.boundaries := c.toCompositionAsSet.getLast_mem
  have hd : Fin.last k∈d.boundaries := d.toCompositionAsSet.getLast_mem
  have he : c.boundaries.erase (Fin.last k)=d.boundaries.erase (Fin.last k) := by
    rw [←cutSet_image c,←cutSet_image d,h]
  have hb := congrArg (fun S : Finset (Fin (k+1)) => insert (Fin.last k) S) he
  rw [Finset.insert_erase hc,Finset.insert_erase hd] at hb
  apply (compositionEquiv k).injective
  apply CompositionAsSet.ext
  exact hb

/-- The relaxed binomial bound includes the empty composition convention. -/
theorem fixedLengthComposition_natCard_le (k C : ℕ) :
    Nat.card {c : Composition k // c.length=C} ≤ k.choose C := by
  classical
  let f : {c : Composition k // c.length=C} → {S : Finset (Fin k) // S.card=C} :=
    fun c => ⟨cutSet c.val,(cutSet_card c.val).trans c.property⟩
  have hf : Function.Injective f := by
    intro c d h
    apply Subtype.ext
    exact cutSet_injective k (congrArg Subtype.val h)
  calc
    _ ≤ Nat.card {S : Finset (Fin k) // S.card=C} := Nat.card_le_card_of_injective f hf
    _ = _ := by simp only [Nat.card_eq_fintype_card,Fintype.card_finset_len,Fintype.card_fin]

end EllipsoidFitting.Graph.FiniteCompositionCount

end

/-! ## `allocation_composition_count` -/

section

/-! # Positive-support allocations have a pair of literal subset codes

Record the positive support in its physical order and the corresponding
positive values as a composition. These recover every original allocation
entry, with zero outside its support. No partition or noncrossing premise
is used in the resulting pair of binomial bounds.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteAllocationCount

noncomputable def positiveSupport {k : ℕ} (f : Fin k → ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => 0< f i)

theorem mem_positiveSupport {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    i∈positiveSupport f ↔ 0< f i := by
  simp only [positiveSupport,Finset.mem_filter,Finset.mem_univ,true_and]

abbrev Allocation (k C : ℕ) :=
  {f : Fin k → ℕ // (∑ i,f i)=k ∧ (positiveSupport f).card=C}

theorem sum_positiveSupport {k : ℕ} (f : Fin k → ℕ) :
    (∑ i∈positiveSupport f,f i)=∑ i,f i := by
  classical
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hz := not_congr (mem_positiveSupport f i)
  have hnot : ¬0< f i := hz.mp hi
  omega

/-- The positive allocation values in the actual support's increasing
physical order. -/
noncomputable def allocationComposition {k C : ℕ} (a : Allocation k C) : Composition k where
  blocks := List.ofFn (fun i : Fin C =>
    a.val ((positiveSupport a.val).orderEmbOfFin a.property.2 i))
  blocks_pos := by
    intro n hn
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
    exact (mem_positiveSupport a.val _).mp
      ((positiveSupport a.val).orderEmbOfFin_mem a.property.2 i)
  blocks_sum := by
    rw [List.sum_ofFn]
    calc
      _=∑ i : positiveSupport a.val,a.val i :=
        ((positiveSupport a.val).orderIsoOfFin a.property.2).toEquiv.sum_comp
          (fun i : positiveSupport a.val => a.val i)
      _=∑ i∈positiveSupport a.val,a.val i := Finset.sum_coe_sort _ _
      _=∑ i : Fin k,a.val i := sum_positiveSupport a.val
      _=k := a.property.1

@[simp] theorem allocationComposition_length {k C : ℕ} (a : Allocation k C) :
    (allocationComposition a).length=C := by
  simp only [Composition.length,allocationComposition,List.length_ofFn]

noncomputable def allocationCode {k C : ℕ} (a : Allocation k C) :
    {S : Finset (Fin k) // S.card=C} × {c : Composition k // c.length=C} :=
  (⟨positiveSupport a.val,a.property.2⟩,
    ⟨allocationComposition a,allocationComposition_length a⟩)

/-- The support and ordered positive values recover all physical entries,
including those outside the support. -/
theorem allocationCode_injective (k C : ℕ) :
    Function.Injective (allocationCode (k := k) (C := C)) := by
  classical
  intro a b h
  have hs : positiveSupport a.val=positiveSupport b.val :=
    congrArg (fun z => z.1.val) h
  have hc : (allocationComposition a).blocks=(allocationComposition b).blocks :=
    congrArg (fun z => z.2.val.blocks) h
  change List.ofFn (fun i : Fin C =>
      a.val ((positiveSupport a.val).orderEmbOfFin a.property.2 i))=
    List.ofFn (fun i : Fin C =>
      b.val ((positiveSupport b.val).orderEmbOfFin b.property.2 i)) at hc
  have hfun := List.ofFn_injective hc
  have henum : (positiveSupport a.val).orderEmbOfFin a.property.2=
      (positiveSupport b.val).orderEmbOfFin b.property.2 := by
    apply Finset.orderEmbOfFin_unique' b.property.2
    intro i
    exact (Finset.ext_iff.mp hs _).mp
      ((positiveSupport a.val).orderEmbOfFin_mem a.property.2 i)
  have hvalues (i : Fin C) :
      a.val ((positiveSupport a.val).orderEmbOfFin a.property.2 i)=
        b.val ((positiveSupport a.val).orderEmbOfFin a.property.2 i) := by
    have hh := congrFun hfun i
    rw [←henum] at hh
    exact hh
  apply Subtype.ext
  funext x
  by_cases hx : x∈positiveSupport a.val
  · obtain ⟨i,hi⟩ :=
      ((positiveSupport a.val).orderIsoOfFin a.property.2).surjective ⟨x,hx⟩
    have he : (positiveSupport a.val).orderEmbOfFin a.property.2 i=x :=
      congrArg Subtype.val hi
    simpa only [he] using hvalues i
  · have hxb : x∉positiveSupport b.val := by
      intro hmem
      exact hx ((Finset.ext_iff.mp hs _).mpr hmem)
    have hza : a.val x=0 := by
      have hh := (not_congr (mem_positiveSupport a.val x)).mp hx
      omega
    have hzb : b.val x=0 := by
      have hh := (not_congr (mem_positiveSupport b.val x)).mp hxb
      omega
    rw [hza,hzb]

instance allocationFinite (k C : ℕ) : Finite (Allocation k C) :=
  Finite.of_injective (allocationCode (k := k) (C := C)) (allocationCode_injective k C)

noncomputable instance allocationFintype (k C : ℕ) : Fintype (Allocation k C) :=
  Fintype.ofFinite _

/-- The relaxed bound handles empty allocations and compositions as well
as positive trace orders. -/
theorem allocation_natCard_le (k C : ℕ) :
    Nat.card (Allocation k C)≤(k.choose C)^2 := by
  calc
    _≤ Nat.card ({S : Finset (Fin k) // S.card=C} ×
        {c : Composition k // c.length=C}) :=
      Nat.card_le_card_of_injective _ (allocationCode_injective k C)
    _=Nat.card {S : Finset (Fin k) // S.card=C} *
        Nat.card {c : Composition k // c.length=C} := Nat.card_prod _ _
    _≤ k.choose C*k.choose C := by
      apply Nat.mul_le_mul
      · exact le_of_eq (by simp only [Nat.card_eq_fintype_card,
          Fintype.card_finset_len,Fintype.card_fin])
      · exact FiniteCompositionCount.fixedLengthComposition_natCard_le k C
    _=(k.choose C)^2 := (pow_two _).symm

end EllipsoidFitting.Graph.FiniteAllocationCount

end
