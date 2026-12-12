import graph.partial_matching_contraction
import graph.unpaired
import graph.vertical.initial.trace.moment
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cyclic bipartite incidence count

This module collects the following parts, each in its own section:

- `canonical_matching_contraction`: The actual canonical coefficient-position partition
- `cyclic_bipartite_incidence_count`: The finite incidence bound for a genuine cyclic bipartite word
-/

/-! ## `canonical_matching_contraction` -/

section

/-!
# The actual canonical coefficient-position partition

The first-reuse matching of one fixed reference overlap gives an explicit
equivalence from its good pairs and unpaired positions to all positions.
The coefficient contraction below sums arbitrary coefficient words while
holding this reference position partition fixed. It does not identify those
words' overlaps with the reference overlap or factor their actual moments.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

noncomputable def canonicalPairedPosition {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (x : goodFirstPositions ts p × Fin 2) : Fin k :=
  if x.2 = 0 then x.1.val else firstReuseReceiver ts d p h x.1.val

private theorem canonicalPairedPosition_injective {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) : Function.Injective (canonicalPairedPosition ts d p h) := by
  classical
  have hd := goodFirstPositions_disjoint_pairedLastPositions ts d p h
  rintro ⟨a, r⟩ ⟨b, s⟩ hab
  fin_cases r <;> fin_cases s
  · have hh : (a : Fin k) = (b : Fin k) := by simpa [canonicalPairedPosition] using hab
    exact Prod.ext (Subtype.ext hh) rfl
  · have hh : (a : Fin k) = firstReuseReceiver ts d p h b.val := by
      simpa [canonicalPairedPosition] using hab
    have hm : (a : Fin k) ∈ pairedLastPositions ts d p h := by
      rw [hh]
      exact Finset.mem_image.mpr ⟨b.val, b.property, rfl⟩
    exact False.elim ((Finset.disjoint_left.mp hd) a.property hm)
  · have hh : firstReuseReceiver ts d p h a.val = (b : Fin k) := by
      simpa [canonicalPairedPosition] using hab
    have hm : (b : Fin k) ∈ pairedLastPositions ts d p h := by
      rw [← hh]
      exact Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩
    exact False.elim ((Finset.disjoint_left.mp hd) b.property hm)
  · have hh : firstReuseReceiver ts d p h a.val = firstReuseReceiver ts d p h b.val := by
      simpa [canonicalPairedPosition] using hab
    obtain ⟨hF, hg⟩ := (mem_goodFirstPositions ts p a.val).mp a.property
    obtain ⟨hF', hg'⟩ := (mem_goodFirstPositions ts p b.val).mp b.property
    have hi := nonexceptional_firstReuseReceiver_injective ts d p h a.val b.val
      hF hF' hg hg' hh
    exact Prod.ext (Subtype.ext hi) rfl

/-- All position data are obtained from the actual reference overlap. No
matching or partition is supplied as an additional hypothesis. -/
noncomputable def canonicalCoefficientPositionEquiv {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (goodFirstPositions ts p × Fin 2) ⊕ unpairedCoefficientPositions ts d p h ≃ Fin k := by
  classical
  apply sumEquivOfInjectionsCover (canonicalPairedPosition ts d p h)
    (fun a : unpairedCoefficientPositions ts d p h => a.val)
    (canonicalPairedPosition_injective ts d p h) Subtype.val_injective
  · rintro ⟨a, r⟩ u hEq
    have hn := (Finset.mem_sdiff.mp u.property).2
    fin_cases r
    · have hh : (a : Fin k) = u.val := by simpa [canonicalPairedPosition] using hEq
      have ha : u.val ∈ goodFirstPositions ts p := hh ▸ a.property
      exact hn (Finset.mem_union_left _ ha)
    · have hh : firstReuseReceiver ts d p h a.val = u.val := by
        simpa [canonicalPairedPosition] using hEq
      have ha : u.val ∈ pairedLastPositions ts d p h := by
        rw [← hh]
        exact Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩
      exact hn (Finset.mem_union_right _ ha)
  · intro i
    by_cases hg : i ∈ goodFirstPositions ts p
    · exact Or.inl ⟨(⟨i, hg⟩, 0), by simp [canonicalPairedPosition]⟩
    by_cases hp : i ∈ pairedLastPositions ts d p h
    · obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hp
      exact Or.inl ⟨(⟨a, ha⟩, 1), by simpa [canonicalPairedPosition] using hEq⟩
    · refine Or.inr ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
      intro hi
      exact (Finset.mem_union.mp hi).elim hg hp

@[simp] theorem canonicalCoefficientPositionEquiv_zero {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : goodFirstPositions ts p) :
    canonicalCoefficientPositionEquiv ts d p h (.inl (i, 0)) = i.val := by
  change canonicalPairedPosition ts d p h (i, 0) = i.val
  simp [canonicalPairedPosition]

@[simp] theorem canonicalCoefficientPositionEquiv_one {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : goodFirstPositions ts p) :
    canonicalCoefficientPositionEquiv ts d p h (.inl (i, 1)) =
      firstReuseReceiver ts d p h i.val := by
  change canonicalPairedPosition ts d p h (i, 1) = firstReuseReceiver ts d p h i.val
  simp [canonicalPairedPosition]

@[simp] theorem canonicalCoefficientPositionEquiv_unpaired {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : unpairedCoefficientPositions ts d p h) :
    canonicalCoefficientPositionEquiv ts d p h (.inr i) = i.val := rfl

/-- The reference pairs have the same actual variance graph class. -/
theorem canonicalCoefficientPositionEquiv_graphClass {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i : goodFirstPositions ts p) :
    Cactus.graphClass (ts (canonicalCoefficientPositionEquiv ts d p h (.inl (i, 0)))) =
      Cactus.graphClass (ts (canonicalCoefficientPositionEquiv ts d p h (.inl (i, 1)))) := by
  rw [canonicalCoefficientPositionEquiv_zero, canonicalCoefficientPositionEquiv_one]
  obtain ⟨hF, hg⟩ := (mem_goodFirstPositions ts p i.val).mp i.property
  exact (nonexceptional_firstReuseReceiver_spec ts d p h i.val hF hg).2.2

/-- Exact coefficient algebra for the FIXED position partition of a reference
overlap. The summed words vary independently; their own overlap weights are
not asserted to factor into this displayed product of covariance kernels. -/
theorem sum_abs_coefficient_canonical_matching_variance {k : ℕ}
    (reference : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (reference i)).toShape))
    (h : overlapMoment d p ≠ 0) (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (hf : NonnegativeMoments.Separated f) :
    (∑ word : Fin k → f.support, (∏ i, |f (word i).val|) *
      ∏ i : goodFirstPositions reference p,
        Cactus.leadingCovariance γ (word i.val).val
          (word (firstReuseReceiver reference d p h i.val)).val) =
      leadingVariance γ f ^ (goodFirstPositions reference p).card *
        finiteCoefficientL1 f ^ (unpairedCoefficientPositions reference d p h).card := by
  classical
  have hh := sum_abs_coefficient_partial_matching_variance
    (canonicalCoefficientPositionEquiv reference d p h) γ f hf
  simp only [canonicalCoefficientPositionEquiv_zero, canonicalCoefficientPositionEquiv_one,
    Fintype.card_coe] at hh
  convert hh using 1
  congr!

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `cyclic_bipartite_incidence_count` -/

section

/-! # The finite incidence bound for a genuine cyclic bipartite word

The chronological walk itself proves connectedness. If every distinct
row-coordinate incidence is represented by two different original factors,
its incidence graph has at most half as many edges as original factors.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph
open OriginalEstimatesProof InitialWrapHermite

 theorem two_mul_card_le_of_fiber_pair {A B : Type*} [Fintype A] [Fintype B]
    (f : A→ B) (h : ∀b,∃a a',a≠a' ∧ f a=b ∧ f a'=b) :
    2*Fintype.card B≤ Fintype.card A:=by
  classical
  have hf (b : B) : 2≤ Fintype.card {a : A // f a=b}:=by
    obtain ⟨a,a',hne,ha,ha'⟩:=h b
    have hne' : (⟨a,ha⟩ : {a : A // f a=b})≠⟨a',ha'⟩:=by
      intro he;exact hne (congrArg Subtype.val he)
    have hc : 1 < (Finset.univ : Finset {a : A // f a=b}).card:=
      Finset.one_lt_card.mpr
        ⟨⟨a,ha⟩,Finset.mem_univ _,⟨a',ha'⟩,Finset.mem_univ _,hne'⟩
    rw [Finset.card_univ] at hc
    omega
  calc
    _=∑_b : B,(2 : ℕ):=by simp [Nat.mul_comm]
    _≤∑b : B,Fintype.card {a : A // f a=b}:=Finset.sum_le_sum (fun b _=>hf b)
    _=Fintype.card A:=by
      rw [←Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

abbrev CyclicFactor (k : ℕ):=Fin k×Fin 2

def cyclicFactorCircle {k : ℕ} (x : CyclicFactor k) : Fin k:=
  if x.2.val=0 then x.1 else nextIndex x.1

def cyclicIncidence {k : ℕ} {R C : Type*} (r : Fin k→ R) (c : Fin k→ C)
    (x : CyclicFactor k) : R×C:=(r x.1,c (cyclicFactorCircle x))

def cyclicBipartiteGraph {k : ℕ} {R C : Type*} (r : Fin k→ R) (c : Fin k→ C) :
    SimpleGraph (R⊕C) where
  Adj u v:=match u,v with
    | .inl a,.inr b=>∃x : CyclicFactor k,cyclicIncidence r c x=(a,b)
    | .inr b,.inl a=>∃x : CyclicFactor k,cyclicIncidence r c x=(a,b)
    | _,_=>False
  symm:=⟨by intro u v h;cases u <;> cases v <;> exact h⟩
  loopless:=⟨by intro u;cases u <;> exact id⟩

 theorem cyclicBipartiteGraph_factor_adj {k : ℕ} {R C : Type*}
    (r : Fin k→ R) (c : Fin k→ C) (x : CyclicFactor k) :
    (cyclicBipartiteGraph r c).Adj (.inl (r x.1)) (.inr (c (cyclicFactorCircle x))):=
  ⟨x,rfl⟩

 theorem cyclicBipartiteGraph_connected {k : ℕ} {R C : Type*}
    (r : Fin k→ R) (c : Fin k→ C) (hr : Function.Surjective r)
    (hc : Function.Surjective c) (hk : 0 < k) :
    (cyclicBipartiteGraph r c).Connected:=by
  let G:=cyclicBipartiteGraph r c
  have hleft (b : Fin k) : G.Adj (.inl (r b)) (.inr (c b)):=by
    simpa only [cyclicFactorCircle,Fin.val_zero,ite_true] using
      cyclicBipartiteGraph_factor_adj r c (b,0)
  have hright (b : Fin k) : G.Adj (.inl (r b)) (.inr (c (nextIndex b))):=by
    simpa only [cyclicFactorCircle,Fin.val_one,show ¬(1 : ℕ)=0 from by omega,ite_false] using
      cyclicBipartiteGraph_factor_adj r c (b,1)
  let z : Fin k:=⟨0,hk⟩
  have hcircle : ∀n (hn : n < k),G.Reachable (.inr (c z)) (.inr (c ⟨n,hn⟩)):=by
    intro n
    induction n with
    | zero=>intro hn;exact .refl _
    | succ n ih=>
      intro hn
      have hn' : n < k:=by omega
      have hnext : nextIndex (⟨n,hn'⟩ : Fin k)=⟨n+1,hn⟩:=by
        apply Fin.ext
        change (n+1)%k=n+1
        exact Nat.mod_eq_of_lt hn
      have hs: G.Reachable (.inr (c ⟨n,hn'⟩)) (.inr (c (nextIndex ⟨n,hn'⟩))):=
        (hleft ⟨n,hn'⟩).reachable.symm.trans (hright ⟨n,hn'⟩).reachable
      rw [hnext] at hs
      exact (ih hn').trans hs
  have hroot (x : R⊕C) : G.Reachable (.inr (c z)) x:=by
    cases x with
    | inl a=>
      obtain ⟨b,rfl⟩:=hr a
      exact (hcircle b.val b.isLt).trans (hleft b).reachable.symm
    | inr a=>
      obtain ⟨b,rfl⟩:=hc a
      exact hcircle b.val b.isLt
  exact {preconnected:=fun u v=>(hroot u).symm.trans (hroot v)
         nonempty:=⟨.inr (c z)⟩}

noncomputable def cyclicIncidenceEdgeEquiv {k : ℕ} {R C : Type*}
    (r : Fin k→ R) (c : Fin k→ C) :
    Set.range (cyclicIncidence r c) ≃ (cyclicBipartiteGraph r c).edgeSet:=by
  classical
  let f : Set.range (cyclicIncidence r c)→(cyclicBipartiteGraph r c).edgeSet:=
    fun x=>⟨s(.inl x.val.1,.inr x.val.2),x.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have he:=congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨hab,_⟩
    · exact Subtype.ext (Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb))
    · cases hab
  · rintro ⟨⟨a|a,b|b⟩,h⟩
    · contradiction
    · exact ⟨⟨(a,b),h⟩,rfl⟩
    · refine ⟨⟨(b,a),h⟩,?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    · contradiction

 theorem cyclic_incidence_vertex_bound {k : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    (r : Fin k→ R) (c : Fin k→ C) (hr : Function.Surjective r)
    (hc : Function.Surjective c) (hk : 0 < k)
    (hpair : ∀x : CyclicFactor k,∃y,y≠x ∧ cyclicIncidence r c y=cyclicIncidence r c x) :
    Fintype.card R+Fintype.card C≤ k+1:=by
  classical
  let I:=Set.range (cyclicIncidence r c)
  let f : CyclicFactor k→ I:=fun x=>⟨cyclicIncidence r c x,⟨x,rfl⟩⟩
  have hf (b : I) : ∃a a',a≠a' ∧ f a=b ∧ f a'=b:=by
    obtain ⟨a,ha⟩:=b.property
    obtain ⟨a',hne,he⟩:=hpair a
    refine ⟨a',a,hne,?_,?_⟩
    · exact Subtype.ext (he.trans ha)
    · exact Subtype.ext ha
  have hhalf:=two_mul_card_le_of_fiber_pair f hf
  have hI : Fintype.card I≤ k:=by
    have hfac : Fintype.card (CyclicFactor k)=2*k:=by simp [CyclicFactor,Nat.mul_comm]
    rw [hfac] at hhalf
    omega
  have hconn:=(cyclicBipartiteGraph_connected r c hr hc hk).card_vert_le_card_edgeSet_add_one
  rw [←Nat.card_congr (cyclicIncidenceEdgeEquiv r c)] at hconn
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum] at hconn
  exact hconn.trans (Nat.add_le_add_right hI 1)

end EllipsoidFitting.Graph

end
