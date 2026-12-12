import graph.vertical.root.pair.three_uncut_h2_rows
import graph.vertical.root.pair.source.collision_expansion

/-! # The actual protected rows that carry at most one H₂ factor

A proper original old row has at most one H₂ incidence. In a nonzero
root-pair sector exactly one of the two marked H₂ factors is active, so
the anchored root also has at most one. The zero sector has two marked
factors at its root and is deliberately excluded from the second fact.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem oldSourceRow_hasSingleH2Factor (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (b : B) (hshape : ProperHorizontalShape (τ b)) (q : Fin (τ b).squares) :
    HasSingleH2FactorAtRow τ l k (Sum.inl ⟨b,q⟩) := by
  intro f g hf hg hfr hgr
  let zf : GlobalSlots (productDegree τ k l):=⟨f,⟨0,by omega⟩⟩
  let zg : GlobalSlots (productDegree τ k l):=⟨g,⟨0,by omega⟩⟩
  obtain ⟨u,hu⟩:=sourceSlot_covers_physical_row τ k l b q zf hfr
  obtain ⟨v,hv⟩:=sourceSlot_covers_physical_row τ k l b q zg hgr
  have hfu : (sourceSlot τ k l b q u).1=f:=congrArg Sigma.fst hu
  have hgv : (sourceSlot τ k l b q v).1=g:=congrArg Sigma.fst hv
  have hu2 : (τ b).edge q u.1=2:=by
    change productDegree τ k l (sourceSlot τ k l b q u).1=2
    rw [hfu]
    exact hf
  have hv2 : (τ b).edge q v.1=2:=by
    change productDegree τ k l (sourceSlot τ k l b q v).1=2
    rw [hgv]
    exact hg
  have hc:=source_two_h2_circles_row_eq_forces_circle_eq hshape q u.1 v.1 hu2 hv2
  exact hfu.symm.trans ((congrArg (fun c=> (⟨b,Sum.inl (Sum.inl (q,c))⟩ : ProductFactor τ l)) hc).trans hgv)

 omit [Fintype B] in
 theorem nonzeroRoot_degree_two_factor_eq_activeMark
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) (b : B) (hk : k b≠0)
    (f : ProductFactor τ l) (hf : productDegree τ k l f=2)
    (hr : factorRow τ l f=Sum.inr ⟨b,Fin.last (l b)⟩) :
    f=NormalMarkedGram.markFactor τ l b (activeMarkedPort k b) := by
  have hb:=congrArg (physicalRowCopy τ l) hr
  rw [physicalRowCopy_factorRow] at hb
  rcases f with ⟨a,f⟩
  change a=b at hb
  subst a
  cases f with
  | inr f=>change (1 : ℕ)=2 at hf;omega
  | inl f=>cases f with
    | inl f=>cases hr
    | inr u=>
      generalize hkb : k b=t at hf hk ⊢
      fin_cases t
      · exact (hk rfl).elim
      · fin_cases u <;> simp [productDegree,degree,VerticalRootPairWick.degree,VerticalRootPairWick.extraDegree,hkb,
          activeMarkedPort,NormalMarkedGram.markFactor] at hf ⊢
      · fin_cases u <;> simp [productDegree,degree,VerticalRootPairWick.degree,VerticalRootPairWick.extraDegree,hkb,
          activeMarkedPort,NormalMarkedGram.markFactor] at hf ⊢

 omit [Fintype B] in
 theorem nonzeroRoot_hasSingleH2Factor (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (b : B) (hk : k b≠0) :
    HasSingleH2FactorAtRow τ l k (Sum.inr ⟨b,Fin.last (l b)⟩) := by
  intro f g hf hg hfr hgr
  exact (nonzeroRoot_degree_two_factor_eq_activeMark τ l k b hk f hf hfr).trans
    (nonzeroRoot_degree_two_factor_eq_activeMark τ l k b hk g hg hgr).symm

 omit [Fintype B] in
 theorem protectedRow_hasSingleH2Factor_of_nonzero_copy
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) (b : B)
    (hshape : ProperHorizontalShape (τ b)) (hk : k b≠0) (a : Fin ((τ b).squares+1)) :
    HasSingleH2FactorAtRow τ l k (protectedSourcePhysicalRow τ l b a) := by
  induction a using Fin.cases with
  | zero=>exact nonzeroRoot_hasSingleH2Factor τ l k b hk
  | succ q=>exact oldSourceRow_hasSingleH2Factor τ l k b hshape q

end EllipsoidFitting.Graph.VerticalRootPairGramWick
