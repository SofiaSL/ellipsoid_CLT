import graph.multi.walk.clean.ends
import graph.offdiag.schur.gram.chronological_exit
import graph.finite.marked_gap_orientation_fibers
import graph.finite.row_slot_substitution_no_return

/-!
# Stopped last

This module collects the following parts, each in its own section:

- `continuation`: Chronological continuation from actual full row fibers and actual absence of row returns. The retained source is arbitrary and every source slot is still quantified by the no-return condition.
- `strand_relation`: The actual paired-strand component relation. A step is a literal chronological neighbor across a genuine R2/no-return end. The original partner involution preserves these components, each component st
- `strand_intervals`: Canonical chronological coordinates of actual paired strands. Every coordinate enumerates a genuine original Gram edge, consecutive coordinates have an actual permitted continuation, and the partner i
- `strand_directional`: The two chronological incidences at a shared physical row describe the same actual continuation guard. Thus the genuine undirected strand path can always be read in either chronological direction.
- `strand_distinct`: An actual paired strand cannot be its own partner. The proof uses its computed chronological interval and the actual mate involution; it neither assumes acyclicity nor discards a returning endpoint.
- `strand_extremal`: Canonical last and penultimate ORIGINAL cells of an actual maximal strand. The last cell has no enabled forward continuation; positive excess length supplies the genuine guarded penultimate-to-last st
- `stopped_last`: A genuine stop at the positive chronological end is the actual last member of its computed strand. This is the converse needed by the canonical unit reader, not an assumed endpoint certificate.
-/

/-! ## `continuation` -/

section

/-! Chronological continuation from actual full row fibers and actual
absence of row returns. The retained source is arbitrary and every source
slot is still quantified by the no-return condition. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor
  gramChronologicalNeighbor_spec gramChronologicalNeighbor_ne)
variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype R] [Fintype I] in
theorem chronologicalNeighbor_endpointRow (l : I → ℕ) (a b : Edge l) (t : Fin 2)
    (h : gramChronologicalNeighbor l a t=some b) :
    (endpointRow l a t : Row R I l)=endpointRow l b t.rev := by
  have hs:=gramChronologicalNeighbor_spec l a b t h
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  have hc : j=i:=hs.1
  subst j
  apply congrArg (fun x : Fin (l i+1) => (Sum.inr (⟨i,x⟩ : WalkRow l) : Row R I l))
  apply Fin.ext
  have hi:=hs.2
  fin_cases t
  · change b.val+1=a.val at hi
    exact hi.symm
  · change b.val=a.val+1 at hi
    exact hi.symm

omit [Fintype R] [Fintype I] in
theorem endpointRow_eq_other_edge (l : I → ℕ) (a b : Edge l) (t z : Fin 2)
    (h : (endpointRow l a t : Row R I l)=endpointRow l b z) (hne : a≠b) :
    gramChronologicalNeighbor l a t=some b ∧ z=t.rev := by
  have hc:=congrArg (fun x : Row R I l => match x with
    | .inl _ => none | .inr w => some w.1) h
  have hc' : a.1=b.1:=Option.some.inj hc
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change i=j at hc'
  subst j
  have hn : a.val≠b.val:=fun he => hne (congrArg (Sigma.mk i) (Fin.ext he))
  have hv:=congrArg (fun x : Row R I l => match x with
    | .inl _ => 0 | .inr w => w.2.val) h
  fin_cases t <;> fin_cases z
  · change a.val=b.val at hv
    exact (hn hv).elim
  · change a.val=b.val+1 at hv
    have hp : 0< a.val:=by omega
    refine ⟨?_,rfl⟩
    change gramChronologicalNeighbor l (⟨i,a⟩ : Edge l) (0 : Fin 2)=some ⟨i,b⟩
    simp only [gramChronologicalNeighbor,ite_true,dite_eq_left hp]
    congr 1
    exact congrArg (fun x : Fin (l i) => (⟨i,x⟩ : Edge l)) (Fin.ext (by change a.val-1=b.val;omega))
  · change a.val+1=b.val at hv
    have hp : a.val+1< l i:=by have hb:=b.isLt;omega
    refine ⟨?_,rfl⟩
    change gramChronologicalNeighbor l (⟨i,a⟩ : Edge l) (1 : Fin 2)=some ⟨i,b⟩
    simp only [gramChronologicalNeighbor,show (1 : Fin 2)≠0 by decide,ite_false,dite_eq_left hp]
    congr 1
    exact congrArg (fun x : Fin (l i) => (⟨i,x⟩ : Edge l)) (Fin.ext hv)
  · change a.val+1=b.val+1 at hv
    exact (hn (by omega)).elim

section Continuation
variable (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)

def CleanCellEndNoReturn (z : CleanCellEnd r l P) : Prop :=
  ∀ w : GlobalSlots (degree r l),factorRow α l w.1=cleanCellEndRow (R:=R) r l P z →
    factorRow α l (P.val w).1≠cleanCellEndRow (R:=R) r l P z

theorem clean_cell_neighbor_partners (a b : CleanEdge r l P) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a.val t=some b.val)
    (hR : CleanCellEndRegular r α l P (a,t))
    (hreturn : CleanCellEndNoReturn r α l P (a,t)) :
    gramChronologicalNeighbor l (cleanMate r l P a).val
        ((cleanCellData r l P a).2 t)=some (cleanMate r l P b).val ∧
      (cleanCellData r l P b).2 t.rev=((cleanCellData r l P a).2 t).rev := by
  let A:=cleanMate r l P a
  let B:=cleanMate r l P b
  let ta:=(cleanCellData r l P a).2 t
  let tb:=(cleanCellData r l P b).2 t.rev
  have hrow : (endpointRow l b.val t.rev : Row R I l)=cleanCellEndRow (R:=R) r l P (a,t):=
    (chronologicalNeighbor_endpointRow l a.val b.val t hn).symm
  have hg:=rowSetoid_mate r α l P (gramSlot r l b.val 0 t.rev)
  rw [cleanCellData_mates,gramSlot_row,gramSlot_row] at hg
  change (rowSetoid r α l P).r (endpointRow l B.val tb) (endpointRow l b.val t.rev) at hg
  rw [hrow] at hg
  have hm : endpointRow l B.val tb ∈ quotientPhysicalSupport (rowSetoid r α l P)
      (Quotient.mk _ (cleanCellEndRow (R:=R) r l P (a,t))):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hg⟩
  rw [cleanCellEnd_support_pair r α l P (a,t) hR] at hm
  have hnot : endpointRow l B.val tb≠cleanCellEndRow (R:=R) r l P (a,t) := by
    have hh:=hreturn (gramSlot r l b.val 0 t.rev) ((gramSlot_row r α l b.val 0 t.rev).trans hrow)
    rw [cleanCellData_mates,gramSlot_row] at hh
    exact hh
  have he : (endpointRow l B.val tb : Row R I l)=endpointRow l A.val ta := by
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hm) with he|he
    · exact (hnot he).elim
    · exact he
  have hba : b.val≠a.val:=gramChronologicalNeighbor_ne l a.val b.val t hn
  have hBA : B.val≠A.val:=by
    intro h
    apply hba
    have he : B=A:=Subtype.ext h
    have hi:=(cleanMate_involutive r l P).injective he
    exact congrArg Subtype.val hi
  exact endpointRow_eq_other_edge l A.val B.val ta tb he.symm hBA.symm
end Continuation
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `strand_relation` -/

section

/-! The actual paired-strand component relation. A step is a literal
chronological neighbor across a genuine R2/no-return end. The original
partner involution preserves these components, each component stays in
one original walk, and its relative endpoint permutation is constant.
No maximal-run coverage or independent stream family is assumed here. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec gramChronologicalNeighbor_ne)
variable {F R I : Type} [Fintype R] [Fintype I]

private theorem finTwo_eq_or_rev (u v : Fin 2) : u=v ∨ u=v.rev := by
  fin_cases u <;> fin_cases v <;> decide
private theorem finTwo_eq_rev_of_ne (u v : Fin 2) (h : u≠v) : u=v.rev := by
  fin_cases u <;> fin_cases v <;> simp_all
private theorem finTwoPerm_rev (e : Equiv.Perm (Fin 2)) (t : Fin 2) : e t.rev=(e t).rev := by
  apply finTwo_eq_rev_of_ne
  intro h
  have he:=e.injective h
  fin_cases t <;> norm_num at he
private theorem finTwoPerm_eq_of_apply_eq (e f : Equiv.Perm (Fin 2)) (t : Fin 2) (h : e t=f t) : e=f := by
  apply Equiv.ext
  intro u
  rcases finTwo_eq_or_rev u t with rfl|rfl
  · exact h
  · rw [finTwoPerm_rev,finTwoPerm_rev,h]

section Strand
variable (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)

def CleanGoodEnd (z : CleanCellEnd r l P) : Prop :=
  CleanCellEndRegular r α l P z ∧ CleanCellEndNoReturn r α l P z ∧
    CleanCellEndNoReturn r α l P (cleanCellEndMate r l P z)

theorem cleanGoodEnd_mate_iff (z : CleanCellEnd r l P) :
    CleanGoodEnd r α l P (cleanCellEndMate r l P z)↔CleanGoodEnd r α l P z := by
  unfold CleanGoodEnd
  rw [cleanCellEndRegular_mate_iff,cleanCellEndMate_involutive]
  constructor <;> rintro ⟨hR,h1,h2⟩ <;> exact ⟨hR,h2,h1⟩

def CleanDirectedStep (a b : CleanEdge r l P) : Prop :=
  ∃t : Fin 2,CleanGoodEnd r α l P (a,t) ∧ gramChronologicalNeighbor l a.val t=some b.val

def CleanStrandStep (a b : CleanEdge r l P) : Prop :=
  CleanDirectedStep r α l P a b ∨ CleanDirectedStep r α l P b a

theorem cleanDirectedStep_mate {a b : CleanEdge r l P}
    (h : CleanDirectedStep r α l P a b) :
    CleanDirectedStep r α l P (cleanMate r l P a) (cleanMate r l P b) := by
  obtain ⟨t,hG,hn⟩:=h
  have hc:=clean_cell_neighbor_partners r α l P a b t hn hG.1 hG.2.1
  refine ⟨(cleanCellData r l P a).2 t,?_,hc.1⟩
  exact (cleanGoodEnd_mate_iff r α l P (a,t)).mpr hG

theorem cleanStrandStep_mate {a b : CleanEdge r l P}
    (h : CleanStrandStep r α l P a b) :
    CleanStrandStep r α l P (cleanMate r l P a) (cleanMate r l P b) := by
  rcases h with h|h
  · exact Or.inl (cleanDirectedStep_mate r α l P h)
  · exact Or.inr (cleanDirectedStep_mate r α l P h)

theorem cleanStrandStep_symm {a b : CleanEdge r l P}
    (h : CleanStrandStep r α l P a b) : CleanStrandStep r α l P b a :=h.symm

private theorem directedStep_direction {a b : CleanEdge r l P}
    (h : CleanDirectedStep r α l P a b) :
    (cleanCellData r l P b).2=(cleanCellData r l P a).2 := by
  obtain ⟨t,hG,hn⟩:=h
  have hc:=clean_cell_neighbor_partners r α l P a b t hn hG.1 hG.2.1
  apply finTwoPerm_eq_of_apply_eq _ _ t.rev
  exact hc.2.trans (finTwoPerm_rev (cleanCellData r l P a).2 t).symm

theorem cleanStrandStep_copy {a b : CleanEdge r l P}
    (h : CleanStrandStep r α l P a b) : a.val.1=b.val.1 := by
  rcases h with ⟨t,hG,hn⟩|⟨t,hG,hn⟩
  · exact (gramChronologicalNeighbor_spec l a.val b.val t hn).1.symm
  · exact (gramChronologicalNeighbor_spec l b.val a.val t hn).1

theorem cleanStrandStep_direction {a b : CleanEdge r l P}
    (h : CleanStrandStep r α l P a b) :
    (cleanCellData r l P a).2=(cleanCellData r l P b).2 := by
  rcases h with h|h
  · exact (directedStep_direction r α l P h).symm
  · exact directedStep_direction r α l P h

def cleanStrandSetoid : Setoid (CleanEdge r l P) :=
  Relation.EqvGen.setoid (CleanStrandStep r α l P)

theorem cleanStrand_related_mate {a b : CleanEdge r l P}
    (h : (cleanStrandSetoid r α l P).r a b) :
    (cleanStrandSetoid r α l P).r (cleanMate r l P a) (cleanMate r l P b) := by
  have hle : cleanStrandSetoid r α l P≤
      Setoid.comap (cleanMate r l P) (cleanStrandSetoid r α l P) := by
    apply Setoid.eqvGen_le
    intro x y hxy
    exact Relation.EqvGen.rel _ _ (cleanStrandStep_mate r α l P hxy)
  exact hle h

theorem cleanStrand_related_copy {a b : CleanEdge r l P}
    (h : (cleanStrandSetoid r α l P).r a b) : a.val.1=b.val.1 := by
  have hle : cleanStrandSetoid r α l P≤ Setoid.ker (fun a : CleanEdge r l P=>a.val.1) := by
    apply Setoid.eqvGen_le
    intro x y hxy
    exact cleanStrandStep_copy r α l P hxy
  exact hle h

theorem cleanStrand_related_direction {a b : CleanEdge r l P}
    (h : (cleanStrandSetoid r α l P).r a b) :
    (cleanCellData r l P a).2=(cleanCellData r l P b).2 := by
  have hle : cleanStrandSetoid r α l P≤ Setoid.ker
      (fun a : CleanEdge r l P=>(cleanCellData r l P a).2) := by
    apply Setoid.eqvGen_le
    intro x y hxy
    exact cleanStrandStep_direction r α l P hxy
  exact hle h

noncomputable def cleanStrandMate : Quotient (cleanStrandSetoid r α l P)→
    Quotient (cleanStrandSetoid r α l P) :=
  Quotient.map (cleanMate r l P) (fun _ _ h=>cleanStrand_related_mate r α l P h)

theorem cleanStrandMate_involutive : Function.Involutive (cleanStrandMate r α l P) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  change Quotient.mk _ (cleanMate r l P (cleanMate r l P a))=Quotient.mk _ a
  rw [cleanMate_involutive]
end Strand
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `strand_intervals` -/

section

/-! Canonical chronological coordinates of actual paired strands.
Every coordinate enumerates a genuine original Gram edge, consecutive
coordinates have an actual permitted continuation, and the partner
involution gives a literal equivalence of the two components. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec gramChronologicalNeighbor_ne)
variable {F R I : Type} [Fintype R] [Fintype I]
section Intervals
variable (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)
noncomputable local instance : Fintype (CleanEdge r l P):=Fintype.ofFinite _

def cleanStrandPosition (a : CleanEdge r l P) : ℕ:=a.val.2.val

abbrev CleanStrandComponent (a : CleanEdge r l P):=
  AdjacentComponent.Component (CleanStrandStep r α l P) a

theorem cleanStrandStep_position {a b : CleanEdge r l P}
    (h : CleanStrandStep r α l P a b) :
    cleanStrandPosition r l P a+1=cleanStrandPosition r l P b ∨
      cleanStrandPosition r l P b+1=cleanStrandPosition r l P a := by
  rcases h with ⟨t,hG,hn⟩|⟨t,hG,hn⟩
  · have hh:=(gramChronologicalNeighbor_spec l a.val b.val t hn).2
    by_cases ht : t=0
    · right
      change b.val.2.val+1=a.val.2.val
      simpa only [ht,ite_true] using hh
    · left
      change a.val.2.val+1=b.val.2.val
      symm
      simpa only [ht,ite_false] using hh
  · have hh:=(gramChronologicalNeighbor_spec l b.val a.val t hn).2
    by_cases ht : t=0
    · left
      change a.val.2.val+1=b.val.2.val
      simpa only [ht,ite_true] using hh
    · right
      change b.val.2.val+1=a.val.2.val
      symm
      simpa only [ht,ite_false] using hh

omit [Fintype I] in
private theorem originalEdge_eq_of_copy_index {a b : Edge l}
    (hc : a.1=b.1) (hi : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨i,e⟩
  rcases b with ⟨j,f⟩
  change i=j at hc
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hi)

theorem cleanStrandPosition_component_injective (a : CleanEdge r l P) :
    Function.Injective (fun z : CleanStrandComponent r α l P a=>
      cleanStrandPosition r l P z.val) := by
  intro z w he
  apply Subtype.ext
  apply Subtype.ext
  apply originalEdge_eq_of_copy_index l
  · exact (cleanStrand_related_copy r α l P z.property).symm.trans
      (cleanStrand_related_copy r α l P w.property)
  · exact he

noncomputable def cleanStrandLength (a : CleanEdge r l P) : ℕ:=
  AdjacentComponent.intervalLength (CleanStrandStep r α l P)
    (cleanStrandPosition r l P) a

noncomputable def cleanStrandFirstPosition (a : CleanEdge r l P) : ℕ:=
  AdjacentComponent.lowerPosition (CleanStrandStep r α l P)
    (cleanStrandPosition r l P) a

theorem cleanStrandLength_pos (a : CleanEdge r l P) :
    0< cleanStrandLength r α l P a:=
  AdjacentComponent.intervalLength_pos _ _ _

noncomputable def cleanStrandIntervalEquiv (a : CleanEdge r l P) :
    CleanStrandComponent r α l P a≃Fin (cleanStrandLength r α l P a):=
  AdjacentComponent.componentIntervalEquiv (CleanStrandStep r α l P)
    (cleanStrandPosition r l P) (fun _ _ h=>cleanStrandStep_position r α l P h) a
    (cleanStrandPosition_component_injective r α l P a)

theorem cleanStrandIntervalEquiv_symm_position (a : CleanEdge r l P)
    (j : Fin (cleanStrandLength r α l P a)) :
    ((cleanStrandIntervalEquiv r α l P a).symm j).val.val.2.val=
      cleanStrandFirstPosition r α l P a+j.val:=
  AdjacentComponent.componentIntervalEquiv_symm_position
    (CleanStrandStep r α l P) (cleanStrandPosition r l P)
    (fun _ _ h=>cleanStrandStep_position r α l P h) a
    (cleanStrandPosition_component_injective r α l P a) j

theorem cleanStrandIntervalEquiv_symm_copy (a : CleanEdge r l P)
    (j : Fin (cleanStrandLength r α l P a)) :
    ((cleanStrandIntervalEquiv r α l P a).symm j).val.val.1=a.val.1:=
  (cleanStrand_related_copy r α l P
    ((cleanStrandIntervalEquiv r α l P a).symm j).property).symm

theorem cleanStrandIntervalEquiv_symm_step (a : CleanEdge r l P)
    (i j : Fin (cleanStrandLength r α l P a)) (hij : i.val+1=j.val) :
    CleanStrandStep r α l P ((cleanStrandIntervalEquiv r α l P a).symm i).val
      ((cleanStrandIntervalEquiv r α l P a).symm j).val := by
  have h:=AdjacentComponent.componentIntervalEquiv_symm_step
    (CleanStrandStep r α l P) (cleanStrandPosition r l P)
    (fun _ _ h=>cleanStrandStep_position r α l P h) a
    (cleanStrandPosition_component_injective r α l P a) i j hij
  exact h.elim id (cleanStrandStep_symm r α l P)

theorem cleanStrandComponent_card (a : CleanEdge r l P) :
    Nat.card (CleanStrandComponent r α l P a)=cleanStrandLength r α l P a:=
  (Nat.card_congr (cleanStrandIntervalEquiv r α l P a)).trans (Nat.card_fin _)

theorem cleanStrandLength_le (a : CleanEdge r l P) :
    cleanStrandLength r α l P a≤ l a.val.1 := by
  let z:=AdjacentComponent.upperVertex (CleanStrandStep r α l P)
    (cleanStrandPosition r l P) a
  have hc:=cleanStrand_related_copy r α l P z.property
  have hz:=z.val.val.2.isLt
  have hz' : z.val.val.2.val< l a.val.1:=lt_of_lt_of_eq hz (congrArg l hc).symm
  have hlo:=AdjacentComponent.lowerPosition_le_upperPosition
    (CleanStrandStep r α l P) (cleanStrandPosition r l P) a
  change cleanStrandFirstPosition r α l P a≤ z.val.val.2.val at hlo
  change z.val.val.2.val-cleanStrandFirstPosition r α l P a+1≤ l a.val.1
  omega

noncomputable def cleanStrandComponentMateEquiv (a : CleanEdge r l P) :
    CleanStrandComponent r α l P a≃
      CleanStrandComponent r α l P (cleanMate r l P a) where
  toFun z:=⟨cleanMate r l P z.val,cleanStrand_related_mate r α l P z.property⟩
  invFun z:=⟨cleanMate r l P z.val,by
    have h:=cleanStrand_related_mate r α l P z.property
    rw [cleanMate_involutive] at h
    exact h⟩
  left_inv z:=Subtype.ext (cleanMate_involutive r l P z.val)
  right_inv z:=Subtype.ext (cleanMate_involutive r l P z.val)

theorem cleanStrandLength_mate (a : CleanEdge r l P) :
    cleanStrandLength r α l P (cleanMate r l P a)=
      cleanStrandLength r α l P a := by
  rw [←cleanStrandComponent_card r α l P,←cleanStrandComponent_card r α l P]
  exact (Nat.card_congr (cleanStrandComponentMateEquiv r α l P a)).symm
end Intervals
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `strand_directional` -/

section

/-! The two chronological incidences at a shared physical row describe
the same actual continuation guard. Thus the genuine undirected strand
path can always be read in either chronological direction. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec gramChronologicalNeighbor_ne)
variable {F R I : Type} [Fintype R] [Fintype I]
section Directions
variable (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)

theorem cleanGoodEnd_row_congr {z w : CleanCellEnd r l P}
    (hrow : cleanCellEndRow (R:=R) r l P z=cleanCellEndRow (R:=R) r l P w)
    (hmate : cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P z)=
      cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P w)) :
    CleanGoodEnd r α l P z↔CleanGoodEnd r α l P w := by
  unfold CleanGoodEnd CleanCellEndRegular CleanCellEndNoReturn
  rw [hrow,hmate]

theorem cleanGoodEnd_neighbor {a b : CleanEdge r l P} (t : Fin 2)
    (hn : gramChronologicalNeighbor l a.val t=some b.val)
    (hG : CleanGoodEnd r α l P (a,t)) : CleanGoodEnd r α l P (b,t.rev) := by
  have hc:=clean_cell_neighbor_partners r α l P a b t hn hG.1 hG.2.1
  have he:=chronologicalNeighbor_endpointRow (R:=R) l a.val b.val t hn
  have hm:=chronologicalNeighbor_endpointRow (R:=R) l
    (cleanMate r l P a).val (cleanMate r l P b).val
    ((cleanCellData r l P a).2 t) hc.1
  have heM : cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P (a,t))=
      cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P (b,t.rev)) := by
    change endpointRow l (cleanMate r l P a).val
      ((cleanCellData r l P a).2 t)=
        endpointRow l (cleanMate r l P b).val
          ((cleanCellData r l P b).2 t.rev)
    rw [hc.2]
    exact hm
  exact (cleanGoodEnd_row_congr r α l P (z:=(a,t)) (w:=(b,t.rev)) he heM).mp hG

omit [Fintype I] in
theorem chronologicalNeighbor_symm (l : I → ℕ) (a b : Edge l) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a t=some b) :
    gramChronologicalNeighbor l b t.rev=some a := by
  have he:=chronologicalNeighbor_endpointRow (R:=Empty) l a b t hn
  exact (endpointRow_eq_other_edge l b a t.rev t he.symm
    (gramChronologicalNeighbor_ne l a b t hn)).1

theorem cleanDirectedStep_symm {a b : CleanEdge r l P}
    (h : CleanDirectedStep r α l P a b) : CleanDirectedStep r α l P b a := by
  obtain ⟨t,hG,hn⟩:=h
  exact ⟨t.rev,cleanGoodEnd_neighbor r α l P t hn hG,
    chronologicalNeighbor_symm l a.val b.val t hn⟩

theorem cleanStrandStep_directed {a b : CleanEdge r l P}
    (h : CleanStrandStep r α l P a b) : CleanDirectedStep r α l P a b :=
  h.elim id (cleanDirectedStep_symm r α l P)

theorem cleanStrandStep_forward {a b : CleanEdge r l P}
    (h : CleanStrandStep r α l P a b) (hpos : a.val.2.val+1=b.val.2.val) :
    CleanGoodEnd r α l P (a,1) ∧gramChronologicalNeighbor l a.val 1=some b.val := by
  obtain ⟨t,hG,hn⟩:=cleanStrandStep_directed r α l P h
  have hs:=(gramChronologicalNeighbor_spec l a.val b.val t hn).2
  have htn : t≠0 := by
    intro ht
    have hh : b.val.2.val+1=a.val.2.val:=by simpa only [ht,ite_true] using hs
    omega
  have ht : t=1:=by fin_cases t <;> simp_all
  subst t
  exact ⟨hG,hn⟩
end Directions
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `strand_distinct` -/

section

/-! An actual paired strand cannot be its own partner. The proof uses
its computed chronological interval and the actual mate involution;
it neither assumes acyclicity nor discards a returning endpoint. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec gramChronologicalNeighbor_ne)
variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype I] in
private theorem gramChronologicalNeighbor_return_side (l : I→ℕ)
    (a b : Edge l) (t r : Fin 2)
    (h : gramChronologicalNeighbor l a t=some b)
    (h' : gramChronologicalNeighbor l b r=some a) : r=t.rev := by
  have hs:=(gramChronologicalNeighbor_spec l a b t h).2
  have hs':=(gramChronologicalNeighbor_spec l b a r h').2
  fin_cases t <;> fin_cases r
  · have h1 : b.2.val+1=a.2.val:=by simpa using hs
    have h2 : a.2.val+1=b.2.val:=by simpa using hs'
    omega
  · rfl
  · rfl
  · have h1 : b.2.val=a.2.val+1:=by simpa using hs
    have h2 : a.2.val=b.2.val+1:=by simpa using hs'
    omega

section NoSelf
variable (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)

theorem cleanDirectedStep_not_mate {a b : CleanEdge r l P}
    (h : CleanDirectedStep r α l P a b) : b≠cleanMate r l P a := by
  intro he
  subst b
  obtain ⟨t,hG,hn⟩:=h
  have hc:=clean_cell_neighbor_partners r α l P a (cleanMate r l P a) t hn hG.1 hG.2.1
  rw [cleanMate_involutive] at hc
  have hs:=gramChronologicalNeighbor_return_side l a.val (cleanMate r l P a).val t
    ((cleanCellData r l P a).2 t) hn hc.1
  apply hG.1.2
  change endpointRow l (cleanMate r l P a).val
    ((cleanCellData r l P a).2 t)=endpointRow l a.val t
  rw [hs]
  exact (chronologicalNeighbor_endpointRow (R:=R) l a.val (cleanMate r l P a).val t hn).symm

theorem cleanStrandStep_not_mate {a b : CleanEdge r l P}
    (h : CleanStrandStep r α l P a b) : b≠cleanMate r l P a := by
  rcases h with h|h
  · exact cleanDirectedStep_not_mate r α l P h
  · intro he
    have hh:=cleanDirectedStep_not_mate r α l P h
    apply hh
    rw [he,cleanMate_involutive]

theorem cleanStrand_not_related_mate (a : CleanEdge r l P) :
    ¬(cleanStrandSetoid r α l P).r a (cleanMate r l P a) := by
  intro ha
  let M : CleanStrandComponent r α l P a≃CleanStrandComponent r α l P a :=
    { toFun:=fun z=>⟨cleanMate r l P z.val,
        Relation.EqvGen.trans _ _ _ ha (cleanStrand_related_mate r α l P z.property)⟩
      invFun:=fun z=>⟨cleanMate r l P z.val,
        Relation.EqvGen.trans _ _ _ ha (cleanStrand_related_mate r α l P z.property)⟩
      left_inv:=fun z=>Subtype.ext (cleanMate_involutive r l P z.val)
      right_inv:=fun z=>Subtype.ext (cleanMate_involutive r l P z.val) }
  let E:=cleanStrandIntervalEquiv r α l P a
  let f : Fin (cleanStrandLength r α l P a)→ Fin (cleanStrandLength r α l P a):=
    fun i=>E (M (E.symm i))
  have hf : Function.Involutive f := by
    intro i
    change E (M (E.symm (E (M (E.symm i)))))=i
    rw [Equiv.symm_apply_apply]
    have hh : M (M (E.symm i))=E.symm i:=Subtype.ext (cleanMate_involutive r l P _)
    rw [hh,Equiv.apply_symm_apply]
  have hpos (i : Fin (cleanStrandLength r α l P a)) :
      (cleanMate r l P (E.symm i).val).val.2.val=
        cleanStrandFirstPosition r α l P a+(f i).val := by
    have hh:=cleanStrandIntervalEquiv_symm_position r α l P a (f i)
    have he : E.symm (f i)=M (E.symm i):=E.symm_apply_apply _
    change (E.symm (f i)).val.val.2.val=_ at hh
    rw [he] at hh
    exact hh
  have hstep (i j : Fin (cleanStrandLength r α l P a)) (hij : i.val+1=j.val) :
      (f i).val+1=(f j).val ∨ (f j).val+1=(f i).val := by
    have hh:=cleanStrandStep_mate r α l P
      (cleanStrandIntervalEquiv_symm_step r α l P a i j hij)
    have hp:=cleanStrandStep_position r α l P hh
    change (cleanMate r l P (E.symm i).val).val.2.val+1=
        (cleanMate r l P (E.symm j).val).val.2.val ∨
      (cleanMate r l P (E.symm j).val).val.2.val+1=
        (cleanMate r l P (E.symm i).val).val.2.val at hp
    rw [hpos i,hpos j] at hp
    omega
  have hor:=FiniteLinearInvolution.monotone_or_antitone_of_injective_neighbors f hf.injective hstep
  apply FiniteLinearInvolution.not_involutive_without_fixed_or_neighbor
    (cleanStrandLength_pos r α l P a) f hf hor
  · intro i hi
    have he:=congrArg E.symm hi
    change E.symm (E (M (E.symm i)))=E.symm i at he
    rw [Equiv.symm_apply_apply] at he
    exact cleanMate_ne r l P (E.symm i).val (congrArg Subtype.val he)
  · intro i j hij hfi
    have he:=congrArg E.symm hfi
    change E.symm (E (M (E.symm i)))=E.symm j at he
    rw [Equiv.symm_apply_apply] at he
    exact cleanStrandStep_not_mate r α l P
      (cleanStrandIntervalEquiv_symm_step r α l P a i j hij) (congrArg Subtype.val he).symm

theorem cleanStrandMate_ne (q : Quotient (cleanStrandSetoid r α l P)) :
    cleanStrandMate r α l P q≠q := by
  refine Quotient.inductionOn q ?_
  intro a he
  apply cleanStrand_not_related_mate r α l P a
  exact Relation.EqvGen.symm _ _ (Quotient.exact he)
end NoSelf
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `strand_extremal` -/

section

/-! Canonical last and penultimate ORIGINAL cells of an actual maximal
strand. The last cell has no enabled forward continuation; positive
excess length supplies the genuine guarded penultimate-to-last step. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec gramChronologicalNeighbor_ne)
variable {F R I : Type} [Fintype R] [Fintype I]
section Extremal
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)

noncomputable def cleanStrandLast (a : CleanEdge r l P) : CleanStrandComponent r α l P a:=
  (cleanStrandIntervalEquiv r α l P a).symm
    ⟨cleanStrandLength r α l P a-1,by have h:=cleanStrandLength_pos r α l P a;omega⟩

theorem cleanStrandLast_position (a : CleanEdge r l P) :
    (cleanStrandLast r α l P a).val.val.2.val=
      cleanStrandFirstPosition r α l P a+(cleanStrandLength r α l P a-1):=
  cleanStrandIntervalEquiv_symm_position r α l P a _

theorem cleanStrand_position_le_last (a : CleanEdge r l P)
    (z : CleanStrandComponent r α l P a) : z.val.val.2.val≤(cleanStrandLast r α l P a).val.val.2.val := by
  have hz:=cleanStrandIntervalEquiv_symm_position r α l P a
    (cleanStrandIntervalEquiv r α l P a z)
  rw [Equiv.symm_apply_apply] at hz
  have hj:=(cleanStrandIntervalEquiv r α l P a z).isLt
  have hl:=cleanStrandLast_position r α l P a
  omega

/-- This is the exact terminal condition; the guard itself need not fail. -/
theorem cleanStrandLast_no_enabled_forward (a b : CleanEdge r l P)
    (hG : CleanGoodEnd r α l P ((cleanStrandLast r α l P a).val,1)) :
    gramChronologicalNeighbor l (cleanStrandLast r α l P a).val.val 1≠some b.val := by
  intro hn
  have hs : CleanStrandStep r α l P (cleanStrandLast r α l P a).val b:=Or.inl ⟨1,hG,hn⟩
  let w : CleanStrandComponent r α l P a:=⟨b,Relation.EqvGen.trans _ _ _
    (cleanStrandLast r α l P a).property (Relation.EqvGen.rel _ _ hs)⟩
  have hb:=cleanStrand_position_le_last r α l P a w
  have he:=(gramChronologicalNeighbor_spec l (cleanStrandLast r α l P a).val.val b.val 1 hn).2
  change b.val.2.val≤(cleanStrandLast r α l P a).val.val.2.val at hb
  have hi : b.val.2.val=(cleanStrandLast r α l P a).val.val.2.val+1:=by simpa only [show (1 : Fin 2)≠0 by decide,ite_false] using he
  omega

theorem cleanStrandLast_mate_no_enabled (a b : CleanEdge r l P)
    (hG : CleanGoodEnd r α l P
      (cleanMate r l P (cleanStrandLast r α l P a).val,
        (cleanCellData r l P (cleanStrandLast r α l P a).val).2 1)) :
    gramChronologicalNeighbor l (cleanMate r l P (cleanStrandLast r α l P a).val).val
      ((cleanCellData r l P (cleanStrandLast r α l P a).val).2 1)≠some b.val := by
  intro hn
  let x:=(cleanStrandLast r α l P a).val
  have hc:=clean_cell_neighbor_partners r α l P (cleanMate r l P x) b
    ((cleanCellData r l P x).2 1) hn hG.1 hG.2.1
  have hgood : CleanGoodEnd r α l P (x,1):=
    (cleanGoodEnd_mate_iff r α l P (x,1)).mp hG
  apply cleanStrandLast_no_enabled_forward r α l P a (cleanMate r l P b) hgood
  have h:=hc.1
  rw [cleanMate_involutive,(cleanCellData_reverse r l P x).2,Equiv.symm_apply_apply] at h
  exact h

noncomputable def cleanStrandPenultimate (a : CleanEdge r l P)
    (hl : 1< cleanStrandLength r α l P a) : CleanStrandComponent r α l P a:=
  (cleanStrandIntervalEquiv r α l P a).symm ⟨cleanStrandLength r α l P a-2,by omega⟩

theorem cleanStrandPenultimate_position (a : CleanEdge r l P)
    (hl : 1< cleanStrandLength r α l P a) :
    (cleanStrandPenultimate r α l P a hl).val.val.2.val=
      cleanStrandFirstPosition r α l P a+(cleanStrandLength r α l P a-2):=
  cleanStrandIntervalEquiv_symm_position r α l P a _

theorem cleanStrandPenultimate_last_step (a : CleanEdge r l P)
    (hl : 1< cleanStrandLength r α l P a) :
    CleanGoodEnd r α l P ((cleanStrandPenultimate r α l P a hl).val,1) ∧
      gramChronologicalNeighbor l (cleanStrandPenultimate r α l P a hl).val.val 1=
        some (cleanStrandLast r α l P a).val.val := by
  apply cleanStrandStep_forward r α l P
  · exact cleanStrandIntervalEquiv_symm_step r α l P a
      ⟨cleanStrandLength r α l P a-2,by omega⟩
      ⟨cleanStrandLength r α l P a-1,by omega⟩ (by change (cleanStrandLength r α l P a-2)+1=cleanStrandLength r α l P a-1;omega)
  · have hp:=cleanStrandPenultimate_position r α l P a hl
    have hlast:=cleanStrandLast_position r α l P a
    omega
theorem cleanStrandComponent_ne_mate (a : CleanEdge r l P)
    (x y : CleanStrandComponent r α l P a) : x.val≠cleanMate r l P y.val := by
  intro he
  have hr : Relation.EqvGen (CleanStrandStep r α l P) y.val x.val:=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ y.property) x.property
  rw [he] at hr
  exact cleanStrand_not_related_mate r α l P y.val hr

theorem cleanStrandPenultimate_not_last_pair (a : CleanEdge r l P)
    (hl : 1< cleanStrandLength r α l P a) :
    (cleanStrandPenultimate r α l P a hl).val≠(cleanStrandLast r α l P a).val ∧
    (cleanStrandPenultimate r α l P a hl).val≠cleanMate r l P (cleanStrandLast r α l P a).val ∧
    cleanMate r l P (cleanStrandPenultimate r α l P a hl).val≠(cleanStrandLast r α l P a).val ∧
    cleanMate r l P (cleanStrandPenultimate r α l P a hl).val≠
      cleanMate r l P (cleanStrandLast r α l P a).val := by
  have hstep:=cleanStrandPenultimate_last_step r α l P a hl
  have hne : (cleanStrandPenultimate r α l P a hl).val≠(cleanStrandLast r α l P a).val:=by
    intro he
    exact gramChronologicalNeighbor_ne l (cleanStrandPenultimate r α l P a hl).val.val
      (cleanStrandLast r α l P a).val.val 1 hstep.2 (congrArg Subtype.val he).symm
  exact ⟨hne,cleanStrandComponent_ne_mate r α l P a _ _,
    (cleanStrandComponent_ne_mate r α l P a
      (cleanStrandLast r α l P a) (cleanStrandPenultimate r α l P a hl)).symm,
    fun he=>hne ((cleanMate_involutive r l P).injective he)⟩


/-- The last original cell depends only on its true generated strand,
not on the representative used to enumerate that component. -/
theorem cleanStrandLast_eq_of_related (a b : CleanEdge r l P)
    (hab : (cleanStrandSetoid r α l P).r a b) :
    (cleanStrandLast r α l P a).val=(cleanStrandLast r α l P b).val := by
  let y : CleanStrandComponent r α l P a:=⟨(cleanStrandLast r α l P b).val,
    (cleanStrandSetoid r α l P).trans hab (cleanStrandLast r α l P b).property⟩
  let z : CleanStrandComponent r α l P b:=⟨(cleanStrandLast r α l P a).val,
    (cleanStrandSetoid r α l P).trans ((cleanStrandSetoid r α l P).symm hab)
      (cleanStrandLast r α l P a).property⟩
  have h1:=cleanStrand_position_le_last r α l P a y
  have h2:=cleanStrand_position_le_last r α l P b z
  have hpos : cleanStrandPosition r l P (cleanStrandLast r α l P a).val=
      cleanStrandPosition r l P y.val:=Nat.le_antisymm h2 h1
  exact congrArg Subtype.val (cleanStrandPosition_component_injective r α l P a hpos)
end Extremal
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `stopped_last` -/

section

/-! A genuine stop at the positive chronological end is the actual
last member of its computed strand. This is the converse needed by the
canonical unit reader, not an assumed endpoint certificate. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
variable {F R I : Type} [Fintype R] [Fintype I]

theorem cleanStrandLast_eq_of_stopped (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (a : CleanEdge r l P)
    (hstop : ∀b : CleanEdge r l P,¬(CleanGoodEnd r α l P (a,1) ∧
      gramChronologicalNeighbor l a.val 1=some b.val)) :
    (cleanStrandLast r α l P a).val=a := by
  let E:=cleanStrandIntervalEquiv r α l P a
  let z : CleanStrandComponent r α l P a:=⟨a,(cleanStrandSetoid r α l P).refl _⟩
  let k:=E z
  have hr : E.symm k=z:=E.symm_apply_apply z
  by_contra hne
  have hk : k.val+1< cleanStrandLength r α l P a:=by
    by_contra hn
    have hlast : k=⟨cleanStrandLength r α l P a-1,
        by have hp:=cleanStrandLength_pos r α l P a;omega⟩:=by
      apply Fin.ext
      change k.val=cleanStrandLength r α l P a-1
      have hi:=k.isLt
      omega
    have he:=congrArg (fun j=>(E.symm j).val) hlast
    rw [hr] at he
    exact hne he.symm
  let j : Fin (cleanStrandLength r α l P a):=⟨k.val+1,hk⟩
  have hs:=cleanStrandIntervalEquiv_symm_step r α l P a k j rfl
  have hp0:=cleanStrandIntervalEquiv_symm_position r α l P a k
  have hp1:=cleanStrandIntervalEquiv_symm_position r α l P a j
  rw [hr] at hs hp0
  have hpos : a.val.2.val+1=(E.symm j).val.val.2.val:=by
    change (E.symm j).val.val.2.val=cleanStrandFirstPosition r α l P a+j.val at hp1
    change a.val.2.val=cleanStrandFirstPosition r α l P a+k.val at hp0
    have hj : j.val=k.val+1:=rfl
    omega
  exact hstop (E.symm j).val (cleanStrandStep_forward r α l P hs hpos)
end EllipsoidFitting.Graph.MultiWalkSource

end
