import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Incidence

This module collects the following parts, each in its own section:

- `gradient_rank`: The exact rank of a finite incidence gradient
- `dual_euler`: Euler's cardinal bound for two actual orthogonal incidence gradients
- `leaf_bound`: Exact finite multigraph leaf and branch capacity
- `connected_loops`: Literal loops in a nontrivial connected finite multigraph
-/

/-! ## `gradient_rank` -/

section

/-! # The exact rank of a finite incidence gradient

The kernel consists exactly of functions on the actual generated vertex
components. This is the linear algebra ingredient for the three-matching
Euler inequality, over arbitrary fields including characteristic two.
-/

open Matrix Module
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteIncidence
variable {V E K : Type*} [Fintype V] [Fintype E] [Field K]

inductive EdgeStep (left right : E→ V) : V→ V→ Prop
  | edge (e : E) : EdgeStep left right (left e) (right e)

def componentSetoid (left right : E→ V) : Setoid V :=
  Relation.EqvGen.setoid (EdgeStep left right)

noncomputable instance componentFintype (left right : E→ V) :
    Fintype (Quotient (componentSetoid left right)) := Fintype.ofFinite _

omit [Fintype V] [Fintype E] in
noncomputable def gradient (left right : E→ V) : (V→ K) →ₗ[K] (E→ K) where
  toFun f e := f (left e)-f (right e)
  map_add' f g := by funext e;simp;ring
  map_smul' a f := by funext e;simp;ring

 omit [Fintype V] [Fintype E] in
 theorem mem_gradient_ker_iff (left right : E→ V) (f : V→ K) :
    f∈LinearMap.ker (gradient left right) ↔ ∀e,f (left e)=f (right e) := by
  simp only [LinearMap.mem_ker,gradient,LinearMap.coe_mk,AddHom.coe_mk,
    funext_iff,Pi.zero_apply,sub_eq_zero]

 omit [Fintype V] [Fintype E] in
 theorem gradient_ker_preserves_components (left right : E→ V) (f : V→ K)
    (hf : f∈LinearMap.ker (gradient left right)) :
    componentSetoid left right ≤ Setoid.ker f := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge e => exact (mem_gradient_ker_iff left right f).mp hf e

noncomputable def kernelComponentEquiv (left right : E→ V) :
    (Quotient (componentSetoid left right)→ K) ≃ₗ[K] LinearMap.ker (gradient (K := K) left right) where
  toFun g := ⟨fun v=>g (Quotient.mk _ v),by
    apply (mem_gradient_ker_iff left right _).mpr
    intro e
    exact congrArg g (Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge e)))⟩
  invFun f := Quotient.lift f.val (fun _ _ h=>gradient_ker_preserves_components left right f.val f.property h)
  left_inv g := by
    funext q
    induction q using Quotient.inductionOn with
    | h v => rfl
  right_inv f := by apply Subtype.ext;funext v;rfl
  map_add' f g := by apply Subtype.ext;funext v;rfl
  map_smul' a f := by apply Subtype.ext;funext v;rfl

 omit [Fintype E] in
 theorem finrank_gradient_ker (left right : E→ V) :
    finrank K (LinearMap.ker (gradient (K := K) left right))=
      Fintype.card (Quotient (componentSetoid left right)) := by
  rw [←(kernelComponentEquiv (K := K) left right).finrank_eq]
  exact finrank_fintype_fun_eq_card K

 omit [Fintype E] in
 theorem finrank_gradient_range_add_components (left right : E→ V) :
    finrank K (LinearMap.range (gradient (K := K) left right))+
      Fintype.card (Quotient (componentSetoid left right))=Fintype.card V := by
  rw [←finrank_gradient_ker (K := K) left right,
    LinearMap.finrank_range_add_finrank_ker,finrank_fintype_fun_eq_card]

noncomputable def gradientMatrix (left right : E→ V) : Matrix E V K :=
  LinearMap.toMatrix' (gradient left right)

 omit [Fintype E] in
 theorem gradientMatrix_rank_add_components (left right : E→ V) :
    (gradientMatrix (K := K) left right).rank+
      Fintype.card (Quotient (componentSetoid left right))=Fintype.card V := by
  have hmap : (gradientMatrix (K := K) left right).mulVecLin=gradient left right := by
    rw [←Matrix.toLin'_apply',gradientMatrix,Matrix.toLin'_toMatrix']
  rw [Matrix.rank,hmap]
  exact finrank_gradient_range_add_components left right

end EllipsoidFitting.Graph.FiniteIncidence

end

/-! ## `dual_euler` -/

section

/-! # Euler's cardinal bound for two actual orthogonal incidence gradients

The proof uses exact ranks of the two generated component relations and
rank-nullity on their common literal edge space.
-/

open Matrix
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteIncidence
variable {V F E K : Type*} [Fintype V] [Fintype F] [Fintype E] [Field K]

 theorem dual_euler_bound (left right : E→ V) (front back : E→ F)
    (hboundary : (gradientMatrix (K := K) left right).transpose*
      gradientMatrix (K := K) front back=0) :
    Fintype.card V+Fintype.card F ≤ Fintype.card E+
      Fintype.card (Quotient (componentSetoid left right))+
      Fintype.card (Quotient (componentSetoid front back)) := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hboundary
  rw [Matrix.rank_transpose] at h
  have hp := gradientMatrix_rank_add_components (K := K) left right
  have hd := gradientMatrix_rank_add_components (K := K) front back
  omega

end EllipsoidFitting.Graph.FiniteIncidence

end

/-! ## `leaf_bound` -/

section

/-! # Exact finite multigraph leaf and branch capacity

Edges retain their original two endpoints, including loops and parallel
edges. The genuine incidence component quotient gives the vertex/edge
inequality; the exact endpoint count then pays all leaves by branching
excess and two ends per component.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteIncidence
variable {V E : Type*} [Fintype V] [Fintype E]

 theorem vertices_le_edges_add_components (left right : E → V) :
    Nat.card V≤ Nat.card E+Nat.card (Quotient (componentSetoid left right)) := by
  have h:=gradientMatrix_rank_add_components (K:=ZMod 2) left right
  have hr:=(gradientMatrix (K:=ZMod 2) left right).rank_le_card_height
  simp only [←Nat.card_eq_fintype_card] at h hr
  omega

noncomputable def incidenceDegree (left right : E → V) (v : V) : ℕ:=
  Nat.card {e : E // left e=v}+Nat.card {e : E // right e=v}

 theorem sum_incidenceDegree (left right : E → V) :
    (∑v : V,incidenceDegree left right v)=2*Nat.card E := by
  have hl : (∑v : V,Nat.card {e : E // left e=v})=Nat.card E:=by
    simpa only [Nat.card_sigma] using Nat.card_congr (Equiv.sigmaFiberEquiv left)
  have hr : (∑v : V,Nat.card {e : E // right e=v})=Nat.card E:=by
    simpa only [Nat.card_sigma] using Nat.card_congr (Equiv.sigmaFiberEquiv right)
  simp only [incidenceDegree,Finset.sum_add_distrib,hl,hr]
  omega

noncomputable def leafVertices (left right : E → V) : Finset V:=
  Finset.univ.filter (fun v => incidenceDegree left right v=1)

noncomputable def isolatedVertices (left right : E → V) : Finset V:=
  Finset.univ.filter (fun v => incidenceDegree left right v=0)

noncomputable def incidenceBranchCost (left right : E → V) : ℕ:=
  ∑v : V,(incidenceDegree left right v-2)

 theorem incidenceDegree_ledger (left right : E → V) :
    incidenceBranchCost left right+2*Nat.card V=
      2*Nat.card E+(leafVertices left right).card+2*(isolatedVertices left right).card := by
  have hpoint (v : V) : (incidenceDegree left right v-2)+2=
      incidenceDegree left right v+(if incidenceDegree left right v=1 then 1 else 0)+
        (if incidenceDegree left right v=0 then 2 else 0) := by
    split_ifs <;> omega
  have hL : (∑v : V,if incidenceDegree left right v=1 then 1 else 0)=
      (leafVertices left right).card := by
    simp only [leafVertices,Finset.card_filter]
  have hI : (∑v : V,if incidenceDegree left right v=0 then 2 else 0)=
      2*(isolatedVertices left right).card := by
    simp only [isolatedVertices,Finset.card_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> rfl
  have hs:=Finset.sum_congr rfl (fun v (_ : v∈(Finset.univ : Finset V)) => hpoint v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_id] at hs
  rw [sum_incidenceDegree,hL,hI] at hs
  change incidenceBranchCost left right+Fintype.card V*2=_ at hs
  simpa only [←Nat.card_eq_fintype_card,Nat.mul_comm] using hs

 theorem leaf_count_le_branch_cost_add_components (left right : E → V) :
    (leafVertices left right).card+2*(isolatedVertices left right).card≤
      incidenceBranchCost left right+2*Nat.card (Quotient (componentSetoid left right)) := by
  have hv:=vertices_le_edges_add_components left right
  have hd:=incidenceDegree_ledger left right
  omega

end EllipsoidFitting.Graph.FiniteIncidence

end

/-! ## `connected_loops` -/

section

/-! # Literal loops in a nontrivial connected finite multigraph

Every vertex meets an actual nonloop edge. Each loop consumes two of its
endpoint incidences, so its loop count fits the true branching excess.
All loops retain original edge identities; no simplified graph is used.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteIncidence
variable {V E : Type*} [Fintype V] [Fintype E]

 theorem exists_nonloop_incident_of_connected (left right : E → V)
    (hc : ∀u v,(componentSetoid left right).r u v) (hv : 2 ≤ Nat.card V) (v : V) :
    ∃e : E,left e≠right e ∧(left e=v ∨right e=v) := by
  classical
  by_contra hn
  have hle : componentSetoid left right  ≤  Setoid.ker (fun w : V => w=v):=by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge e =>
      apply propext
      constructor
      · intro hl
        by_contra hr
        exact hn ⟨e,(fun he => hr (he.symm.trans hl)),Or.inl hl⟩
      · intro hr
        by_contra hl
        exact hn ⟨e,(fun he => hl (he.trans hr)),Or.inr hr⟩
  have hcard : 1<(Finset.univ : Finset V).card:=by
    have hv' : 1< Nat.card V:=by omega
    simpa only [Finset.card_univ,←Nat.card_eq_fintype_card] using hv'
  obtain ⟨w,_,hw⟩:=Finset.exists_mem_ne hcard v
  have he:=hle (hc w v)
  exact hw ((iff_of_eq he).mpr rfl)

noncomputable def loopEdges (left right : E → V) : Finset E:=
  Finset.univ.filter (fun e => left e=right e)

noncomputable def loopsAt (left right : E → V) (v : V) : Finset E:=
  Finset.univ.filter (fun e => left e=v ∧right e=v)

 theorem loopsAt_card_le_branch (left right : E → V)
    (hc : ∀u v,(componentSetoid left right).r u v) (hv : 2 ≤ Nat.card V) (v : V) :
    (loopsAt left right v).card ≤ incidenceDegree left right v-2 := by
  classical
  let A:=Finset.univ.filter (fun e : E => left e=v)
  let B:=Finset.univ.filter (fun e : E => right e=v)
  let L:=loopsAt left right v
  have hLA : L⊆A:=by intro e he;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
  have hLB : L⊆B:=by intro e he;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.2⟩
  have hA:=Finset.card_le_card hLA
  have hB:=Finset.card_le_card hLB
  obtain ⟨e,hne,he⟩:=exists_nonloop_incident_of_connected left right hc hv v
  have hn : e∉L:=by intro h;obtain ⟨hl,hr⟩:=(Finset.mem_filter.mp h).2;exact hne (hl.trans hr.symm)
  have hplus : 2*L.card+1 ≤ A.card+B.card:=by
    rcases he with he|he
    · have hsub : insert e L⊆A:=by
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl|hf
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
        · exact hLA hf
      have h:=Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hn] at h
      omega
    · have hsub : insert e L⊆B:=by
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl|hf
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
        · exact hLB hf
      have h:=Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hn] at h
      omega
  have hd : incidenceDegree left right v=A.card+B.card:=by
    simp only [incidenceDegree,Nat.card_eq_fintype_card,Fintype.card_subtype,A,B]
  change L.card ≤ _
  rw [hd]
  omega

 theorem sum_loopsAt_card (left right : E → V) :
    (∑v : V,(loopsAt left right v).card)=(loopEdges left right).card := by
  have h:=Finset.sum_card_fiberwise_eq_card_filter (loopEdges left right)
    (Finset.univ : Finset V) left
  simp only [Finset.mem_univ,Finset.filter_true] at h
  have hf (v : V) : (loopEdges left right).filter (fun e => left e=v)=loopsAt left right v:=by
    ext e
    simp only [loopEdges,loopsAt,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h,hl⟩;exact ⟨hl,h.symm.trans hl⟩
    · rintro ⟨hl,hr⟩;exact ⟨hl.trans hr.symm,hl⟩
  simpa only [hf] using h

 theorem loopEdges_card_le_branchCost_of_connected (left right : E → V)
    (hc : ∀u v,(componentSetoid left right).r u v) (hv : 2 ≤ Nat.card V) :
    (loopEdges left right).card ≤ incidenceBranchCost left right := by
  rw [←sum_loopsAt_card]
  exact Finset.sum_le_sum (fun v _ => loopsAt_card_le_branch left right hc hv v)

end EllipsoidFitting.Graph.FiniteIncidence

end
