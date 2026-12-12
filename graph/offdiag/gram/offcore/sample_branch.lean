import graph.offdiag.gram.sample.bridge
import graph.offdiag.gram.intrinsic.tagged_core_ports
import Mathlib.Tactic.Push

/-! # The actual next branch at a nonterminal offcore sample -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance offcoreSampleQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- A sample attached to a retained core block either has degree one, or
an actual other incidence starts a whole clean leading branch. -/
 theorem exists_gramIntrinsicOffcoreSampleBranch {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (S : Quotient p.sample) (B : GramIntrinsicDamagedBlock p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl S) (.inr B))
    (hB : GramIntrinsicBridgeCore p (.inr B))
    (hS : ¬GramIntrinsicBridgeCore p (.inl S))
    (hdeg : (gramIntrinsicDamagedGraph p).degree (.inl S)≠1) :
    ∃ y : GramIntrinsicDamagedVertex p,
      (gramIntrinsicDamagedGraph p).Adj (.inl S) y ∧ y≠.inr B ∧
      (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl S,y) ∧
      ∀v,GramIntrinsicFarComponent p (.inl S) y v → ¬GramIntrinsicBridgeCore p v := by
  classical
  have hex : ∃y,(gramIntrinsicDamagedGraph p).Adj (.inl S) y ∧ y≠.inr B := by
    by_contra hn
    push Not at hn
    apply hdeg
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    exact ⟨.inr B,hSB,fun y hy => hn y hy⟩
  obtain ⟨y,hSy,hyB⟩ := hex
  refine ⟨y,hSy,hyB,?_,?_⟩
  · simpa only [Sym2.eq_swap] using
      gramIntrinsicCore_boundary_isBridge p y (.inl S) hSy.symm hS
  · exact gramIntrinsicOffcoreBranchFar_not_core p hk (.inl S) (.inr B) y hSB hB hS hSy hyB

end EllipsoidFitting.Graph.CompressedLiftGram
