import graph.polynomial.horizontal.profile_asymptotics

/-! # Exceptional vertices meeting each of the four native source groups -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision CorePhysical HorizontalPins
open scoped Classical BigOperators
/-- A source or tail cannot have only ordinary quotient labels if its two
trace interfaces meet two different neighboring groups. -/
theorem chain_group_has_exception_of_two_neighbors {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (u v z : Fin c × Bool)
    (huv : u≠v) (huz : u≠z) (hvz : v≠z)
    (x y : ChainGroupVertex (p:=p) flip u) (hx : v∈chainVertexGroups flip x.val) (hy : z∈chainVertexGroups flip y.val) :
    ∃e : ChainGroupVertex (p:=p) flip u, 3≤(chainVertexGroups flip e.val).card := by
  by_contra! small
  have hc (a : ChainGroupVertex (p:=p) flip u) : (chainVertexGroups flip a.val).card≤2 := by have := small a;omega
  obtain ⟨r,hr⟩ := chainGroup_connected (p:=p) flip u
  have same (a : ChainGroupVertex (p:=p) flip u) : chainVertexGroups flip r.val=chainVertexGroups flip a.val := by
    have path := hr a
    induction path with
    | refl => rfl
    | tail _ adj ih =>
       obtain ⟨slot,_,edge⟩ := adj
       exact ih.trans (chain_component_same_groups h W (Relation.ReflTransGen.single ⟨hc _,hc _,slot,edge⟩))
  have hy' : z∈chainVertexGroups flip x.val := by rw [←same x,same y];exact hy
  have sub : ({u,v,z} : Finset (Fin c × Bool))⊆chainVertexGroups flip x.val :=
    Finset.insert_subset x.property (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy'))
  have hcard := (Finset.card_le_card sub).trans (hc x)
  simp [huv,huz,hvz] at hcard

private theorem boundary_occurrence_neighbor {k n : ℕ} {ts : Fin (k*(n+2)) → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (flip : Fin k → Bool) (a : Fin (k*(n+2))) :
    let c : ChainVertex p := Sum.inr (Quotient.mk p.circle ⟨a,(Shapes ts a).right⟩)
    horizontalChainGroup flip a∈chainVertexGroups flip c ∧
      horizontalChainGroup flip (nextIndex a)∈chainVertexGroups flip c := by
  intro c
  constructor
  · exact (mem_vertexGroups ..).mpr ⟨_,rfl,rfl⟩
  · apply (mem_vertexGroups ..).mpr
    exact ⟨⟨nextIndex a,(Shapes ts (nextIndex a)).left⟩,(Quotient.sound (p.trace_boundary a)).symm,rfl⟩

private theorem group_at_last_next (n : ℕ) (a : Fin 4) :
    nextIndex (finProdFinEquiv (a,Fin.last (n+1)))=finProdFinEquiv (nextIndex a,(0 : Fin (n+2))) := by
  apply Fin.ext
  change (n+1+(n+2)*a.val+1)%(4*(n+2)) = 0+(n+2)*((a.val+1)%4)
  rw [zero_add,show n+1+(n+2)*a.val+1=(n+2)*(a.val+1) by ring,
    Nat.mul_comm 4 (n+2),Nat.mul_mod_mul_left]

private theorem group_at_source_boundary {n : ℕ} (flip : Fin 4 → Bool) (a : Fin 4) :
    ∃k l r : Fin (4*(n+2)),nextIndex l=k ∧ nextIndex k=r ∧
      horizontalChainGroup flip k=(a,true) ∧
      horizontalChainGroup flip l≠(a,true) ∧ horizontalChainGroup flip r≠(a,true) ∧
      horizontalChainGroup flip l≠horizontalChainGroup flip r := by
  let last := Fin.last (n+1)
  let pred : Fin 4 := ⟨(a.val+3)%4,Nat.mod_lt _ (by decide)⟩
  have hn : nextIndex pred=a := by
    apply Fin.ext
    change ((a.val+3)%4+1)%4=a.val
    omega
  have hp : pred≠a := by
    intro he
    have H := congrArg Fin.val he
    change (a.val+3)%4=a.val at H
    omega
  have hnext : nextIndex a≠a := by
    intro he
    have H := congrArg Fin.val he
    change (a.val+1)%4=a.val at H
    omega
  have grp (i : Fin 4) (j : Fin (n+2)) : horizontalChainGroup flip (finProdFinEquiv (i,j))=
      (i,decide (j=(if flip i then (0 : Fin (n+2)).rev else 0))) := by
    unfold horizontalChainGroup
    simp only [Equiv.symm_apply_apply]
    cases flip i <;> simp [Fin.rev_eq_iff]
  cases h : flip a
  · let one : Fin (n+2) := ⟨1,by omega⟩
    have h₁ : nextIndex (finProdFinEquiv (a,(0:Fin (n+2)))) = finProdFinEquiv (a,one) :=
      successor_in_copy a _ (by dsimp;omega)
    refine ⟨_,_,_,(group_at_last_next n pred).trans (by rw [hn]),h₁,?_,?_,?_,?_⟩
    · simp [grp,h]
    · exact fun he => hp (congrArg Prod.fst (by simpa only [grp] using he))
    · simp [grp,h,one,Fin.ext_iff]
    · exact fun he => hp (congrArg Prod.fst (by simpa only [grp] using he))
  · let before : Fin (n+2) := ⟨n,by omega⟩
    have h₁ : nextIndex (finProdFinEquiv (a,before))=finProdFinEquiv (a,last) :=
      successor_in_copy a _ (by dsimp [before];omega)
    refine ⟨_,_,_,h₁,group_at_last_next n a,?_,?_,?_,?_⟩
    · simp [grp,h,last]
    · simp [grp,h,before,Fin.ext_iff]
    · exact fun he => hnext (congrArg Prod.fst (by simpa only [grp] using he))
    · exact fun he => hnext (congrArg Prod.fst (by simpa only [grp] using he.symm))

/-- Every one of the four original sources meets at least one exceptional
row or column. Its two trace neighbors are the tail of the same copy and
a group from the adjacent copy. -/
theorem each_source_has_exception {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (i : Fin 4) :
    ∃e : ChainGroupVertex (p:=p) flip (i,true),3≤(chainVertexGroups flip e.val).card := by
  obtain ⟨k,l,r,hl,hr,hk,hL,hR,hLR⟩ := group_at_source_boundary (n:=n) flip i
  let col (a : Fin (4*(n+2))) : ChainVertex p := Sum.inr (Quotient.mk p.circle ⟨a,(Shapes ts a).right⟩)
  obtain ⟨hx,hx'⟩ := boundary_occurrence_neighbor p flip l
  obtain ⟨hy,hy'⟩ := boundary_occurrence_neighbor p flip k
  rw [hl,hk] at hx'
  rw [hk] at hy
  rw [hr] at hy'
  exact chain_group_has_exception_of_two_neighbors h W (i,true) _ _ hL.symm hR.symm hLR
    ⟨col l,hx'⟩ ⟨col k,hy⟩ hx hy'

/-- A source always contributes at least one incidence to the native
exceptional pin inventory, independently of its tree cost. -/
theorem native_source_pin_positive {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (i : Fin 4) :
    let M := nativePinMembership (p:=p) flip
    1≤ rowCount M (i,true)+colCount M (i,true) := by
  intro M
  obtain ⟨⟨q,hu⟩,he⟩ := each_source_has_exception h W i
  cases q with
  | inl r =>
    obtain ⟨t,ht⟩ := (numberedClasses_range (nativeRowGroups (p:=p) flip) r).mpr he
    have mem : (i,true)∈M.rows t := by change (i,true)∈nativeRowGroups flip (numberedClasses _ t);rw [ht];exact hu
    have : 0< rowCount M (i,true) := Fintype.card_pos_iff.mpr ⟨⟨t,mem⟩⟩
    omega
  | inr c =>
    obtain ⟨t,ht⟩ := (numberedClasses_range (nativeColGroups (p:=p) flip) c).mpr he
    have mem : (i,true)∈M.cols t := by change (i,true)∈nativeColGroups flip (numberedClasses _ t);rw [ht];exact hu
    have : 0< colCount M (i,true) := Fintype.card_pos_iff.mpr ⟨⟨t,mem⟩⟩
    omega

end EllipsoidFitting.Graph.OriginalEstimatesProof
