import Mathlib.Tactic
import graph.offdiag.gram.sample.block_incidence
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Incidence tree

This module collects the following parts, each in its own section:

- `block_sample_phases`: A finite projected chronology has exactly one block-to-sample phase
- `incidence_tree`: The genuine zero-deficit incidence tree
-/

/-! ## `block_sample_phases` -/

section

/-! # A finite projected chronology has exactly one block-to-sample phase

A projected step is stationary or goes from a core block to a core sample.
A sequence beginning at a block and ending at a sample therefore has one
unique switching index, with constant actual labels on either side.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

 def GramBlockSamplePhaseStep {S B : Type*} (x y : S ⊕ B) : Prop :=
  x = y ∨ ∃ (b : B) (s : S), x = Sum.inr b ∧ y = Sum.inl s

 theorem GramBlockSamplePhaseStep.refl {S B : Type*} (x : S ⊕ B) :
    GramBlockSamplePhaseStep x x := Or.inl rfl

 theorem GramBlockSamplePhaseStep.trans {S B : Type*} {x y z : S ⊕ B}
    (hxy : GramBlockSamplePhaseStep x y) (hyz : GramBlockSamplePhaseStep y z) :
    GramBlockSamplePhaseStep x z := by
  rcases hxy with he|⟨b,s,hx,hy⟩
  · subst y
    exact hyz
  · rcases hyz with he|⟨b',s',hy',hz⟩
    · exact he ▸ Or.inr ⟨b,s,hx,hy⟩
    · have hbad : (Sum.inl s : S ⊕ B) = Sum.inr b' := hy.symm.trans hy'
      cases hbad

 theorem gramBlockSamplePhaseStep_from_sample {S B : Type*} (s : S) (y : S ⊕ B)
    (h : GramBlockSamplePhaseStep (Sum.inl s) y) : y = Sum.inl s := by
  rcases h with he|⟨b,s',hb,_⟩
  · exact he.symm
  · cases hb

 theorem gramBlockSamplePhaseStep_chain {S B : Type*} (F : ℕ → S ⊕ B) (n : ℕ)
    (hstep : ∀ t : ℕ, t < n → GramBlockSamplePhaseStep (F t) (F (t+1)))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) : GramBlockSamplePhaseStep (F a) (F b) := by
  have hs (t : ℕ) : a+t ≤ n → GramBlockSamplePhaseStep (F a) (F (a+t)) := by
    induction t with
    | zero => intro _; exact GramBlockSamplePhaseStep.refl _
    | succ t ih =>
      intro ht
      exact (ih (by omega)).trans (hstep (a+t) (by omega))
  simpa only [Nat.add_sub_of_le hab] using hs (b-a) (by omega)

 def GramBlockSamplePhaseCut {S B : Type*} (F : ℕ → S ⊕ B)
    (n : ℕ) (b : B) (s : S) (β : ℕ) : Prop :=
  0 < β ∧ β ≤ n ∧ (∀ t : ℕ, t < β → F t = Sum.inr b) ∧
    (∀ t : ℕ, β ≤ t → t ≤ n → F t = Sum.inl s)

 theorem gramBlockSamplePhaseCut_unique {S B : Type*} (F : ℕ → S ⊕ B)
    (n : ℕ) (b : B) (s : S) {β β' : ℕ}
    (hβ : GramBlockSamplePhaseCut F n b s β)
    (hβ' : GramBlockSamplePhaseCut F n b s β') : β = β' := by
  rcases lt_trichotomy β β' with hh|hh|hh
  · have hs := hβ.2.2.2 β le_rfl hβ.2.1
    have hb := hβ'.2.2.1 β hh
    have hbad := hs.symm.trans hb
    cases hbad
  · exact hh
  · have hs := hβ'.2.2.2 β' le_rfl hβ'.2.1
    have hb := hβ.2.2.1 β' hh
    have hbad := hs.symm.trans hb
    cases hbad

 theorem exists_unique_gramBlockSamplePhaseCut {S B : Type*} (F : ℕ → S ⊕ B)
    (n : ℕ) (b : B) (s : S) (hzero : F 0 = Sum.inr b) (hend : F n = Sum.inl s)
    (hstep : ∀ t : ℕ, t < n → GramBlockSamplePhaseStep (F t) (F (t+1))) :
    ∃! β : ℕ, GramBlockSamplePhaseCut F n b s β := by
  classical
  have hex : ∃ t : ℕ, ∃ s' : S, F t = Sum.inl s' := ⟨n,s,hend⟩
  let β := Nat.find hex
  have hβn : β ≤ n := Nat.find_min' hex ⟨s,hend⟩
  obtain ⟨sβ,hβs⟩ : ∃ s' : S, F β = Sum.inl s' := Nat.find_spec hex
  have hβpos : 0 < β := by
    by_contra hn
    have hz : β = 0 := by omega
    rw [hz,hzero] at hβs
    cases hβs
  have hβlast : F β = Sum.inl s := by
    have hc := gramBlockSamplePhaseStep_chain F n hstep β n hβn le_rfl
    rw [hβs] at hc
    have he := gramBlockSamplePhaseStep_from_sample sβ (F n) hc
    have hs : sβ = s := Sum.inl_injective (he.symm.trans hend)
    simpa only [hs] using hβs
  have hprefix (t : ℕ) (ht : t < β) : F t = Sum.inr b := by
    have hc := gramBlockSamplePhaseStep_chain F n hstep 0 t (Nat.zero_le _) (by omega)
    rw [hzero] at hc
    rcases hc with he|⟨b',s',_,hs⟩
    · exact he.symm
    · have hfind : β ≤ t := Nat.find_min' hex ⟨s',hs⟩
      omega
  have hsuffix (t : ℕ) (ht : β ≤ t) (htn : t ≤ n) : F t = Sum.inl s := by
    have hc := gramBlockSamplePhaseStep_chain F n hstep β t ht htn
    rw [hβlast] at hc
    exact gramBlockSamplePhaseStep_from_sample s (F t) hc
  have hcut : GramBlockSamplePhaseCut F n b s β := ⟨hβpos,hβn,hprefix,hsuffix⟩
  exact ⟨β,hcut,fun β' hβ' => gramBlockSamplePhaseCut_unique F n b s hβ' hcut⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `incidence_tree` -/

section

/-! # The genuine zero-deficit incidence tree

The simple graph has the literal sample/block incidences as its edges.
Its edge equivalence, actual cyclic connectedness, and exact Euler count
prove it is a tree. No noncrossing or contour premise is supplied.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance incidenceTreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The actual sample/block bipartite graph. -/
def gramIncidenceGraph {k : ℕ} (p : GramWickPattern k) :
    SimpleGraph (GramBlockVertex p) where
  Adj u v := match u,v with
    | .inl S,.inr b => S∈gramBlockSamples p b
    | .inr b,.inl S => S∈gramBlockSamples p b
    | _,_ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u; cases u <;> exact id⟩

@[simp] theorem gramIncidenceGraph_adj {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (b : GramBlockIndex p) :
    (gramIncidenceGraph p).Adj (.inl S) (.inr b) ↔ S∈gramBlockSamples p b := Iff.rfl

/-- Every unoriented graph edge is exactly one literal block/sample incidence. -/
noncomputable def gramIncidenceEdgeEquiv {k : ℕ} (p : GramWickPattern k) :
    GramBlockIncidence p ≃ (gramIncidenceGraph p).edgeSet := by
  classical
  let f : GramBlockIncidence p → (gramIncidenceGraph p).edgeSet :=
    fun x => ⟨s(.inl x.2.val,.inr x.1),x.2.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨b,⟨S,hS⟩⟩ ⟨c,⟨T,hT⟩⟩ h
    have he := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with ⟨hST,hbc⟩|⟨hbad,_⟩
    · have hbc' := Sum.inr.inj hbc
      have hST' := Sum.inl.inj hST
      change b=c at hbc'
      change S=T at hST'
      subst c
      subst T
      rfl
    · cases hbad
  · rintro ⟨⟨u|u,v|v⟩,h⟩
    · contradiction
    · exact ⟨⟨v,⟨u,h⟩⟩,rfl⟩
    · refine ⟨⟨u,⟨v,h⟩⟩,?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    · contradiction

theorem gramIncidenceGraph_edge_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    Nat.card (gramIncidenceGraph p).edgeSet=k := by
  rw [←Nat.card_congr (gramIncidenceEdgeEquiv p)]
  exact gramBlockIncidence_card p W hk hz

/-- The generated incidence relation gives actual graph walks. -/
theorem gramBlock_related_reachable {k : ℕ} (p : GramWickPattern k)
    {u v : GramBlockVertex p} (h : (gramBlockSetoid p).r u v) :
    (gramIncidenceGraph p).Reachable u v := by
  change Relation.EqvGen (GramBlockIncidenceStep p) u v at h
  induction h with
  | rel a b h =>
    cases h with
    | incident S b hS =>
      exact (show (gramIncidenceGraph p).Adj (.inl S) (.inr b) from hS).reachable
  | refl a => exact .refl a
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem gramIncidenceGraph_connected {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    (gramIncidenceGraph p).Connected where
  preconnected u v := gramBlock_related_reachable p (gramBlock_connected p W hk hz u v)
  nonempty := ⟨.inl (gramRootSampleClass p hk)⟩

/-- The original zero-deficit Wick configuration determines a genuine
finite incidence tree. -/
theorem gramIncidenceGraph_isTree {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    (gramIncidenceGraph p).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨gramIncidenceGraph_connected p W hk hz,?_⟩
  rw [gramIncidenceGraph_edge_card p W hk hz,gramBlockVertex_card p hk]

/-- Removing a literal sample/block incidence disconnects its endpoints. -/
theorem gramIncidenceGraph_incidence_isBridge {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0)
    (S : Quotient p.sample) (b : GramBlockIndex p) (hS : S∈gramBlockSamples p b) :
    (gramIncidenceGraph p).IsBridge s(.inl S,.inr b) :=
  SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
    (gramIncidenceGraph_isTree p W hk hz).isAcyclic hS

end EllipsoidFitting.Graph.CompressedLiftGram

end
