import graph.offdiag.schur.clean.partner_transport
import graph.offdiag.schur.gram.chronological_exit
import graph.offdiag.schur.free.row_slots
import graph.offdiag.schur.multi_walk_clean_chart
import graph.finite.marked_gap_orientation_fibers
import graph.finite.row_slot_substitution_no_return

/-!
# Strand distinct

This module collects the following parts, each in its own section:

- `cell_continuation`: Actual chronological continuation of two paired strands. A genuine two-row endpoint fiber and the actual absence of an internal row mate force the adjacent cell's receiver to be the other chronologica
- `cell_no_shared_end`: A clean cell cannot have its two selected endpoints at the same physical row in an actual nonsingleton-row word. Such a row is interior; its four literal slots are mate-closed, so its generated class 
- `strand_relation`: The actual paired-strand component relation. A step is a literal chronological neighbor across a genuine R2/no-return end. The original partner involution preserves these components, each component st
- `strand_intervals`: Canonical chronological coordinates of actual paired strands. Every coordinate enumerates a genuine original Gram edge, consecutive coordinates have an actual permitted continuation, and the partner i
- `strand_directional`: The two chronological incidences at a shared physical row describe the same actual continuation guard. Thus the genuine undirected strand path can always be read in either chronological direction.
- `strand_distinct`: An actual paired strand cannot be its own partner. The proof uses its computed chronological interval and the actual mate involution; it neither assumes acyclicity nor discards a returning endpoint.
-/

/-! ## `cell_continuation` -/

section

/-! Actual chronological continuation of two paired strands. A genuine
two-row endpoint fiber and the actual absence of an internal row mate
force the adjacent cell's receiver to be the other chronological
neighbor, with the same strand direction. No continuation decoder or
component acyclicity is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem gramChronologicalNeighbor_endpointRow (τ : I→ FramedShape) (l : I→ℕ)
    (a b : OriginalGramEdge l) (t : Fin 2) (h : gramChronologicalNeighbor l a t=some b) :
    gramEdgeEndpointRow τ l a t=gramEdgeEndpointRow τ l b t.rev := by
  have hs:=gramChronologicalNeighbor_spec l a b t h
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  have hc : j=i:=hs.1
  subst j
  apply congrArg (fun x : Fin (l i+1)=>(Sum.inr (⟨i,x⟩ : VerticalRootPairGramWick.WalkRows l) : Row τ l))
  apply Fin.ext
  have hi:=hs.2
  fin_cases t
  · change b.val+1=a.val at hi
    exact hi.symm
  · change b.val=a.val+1 at hi
    exact hi.symm

omit [Fintype I] in
/-- Two different chronological edges sharing a literal physical row
are exactly opposite incidences of the actual neighbor pair. -/
theorem gramEndpointRow_eq_other_edge (τ : I→ FramedShape) (l : I→ℕ)
    (a b : OriginalGramEdge l) (t r : Fin 2)
    (h : gramEdgeEndpointRow τ l a t=gramEdgeEndpointRow τ l b r) (hne : a≠b) :
    gramChronologicalNeighbor l a t=some b ∧ r=t.rev := by
  have hc:=congrArg (rowCopy τ l) h
  change a.1=b.1 at hc
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change i=j at hc
  subst j
  have hn : a.val≠b.val:=fun he=>hne (congrArg (Sigma.mk i) (Fin.ext he))
  have hv:=congrArg (fun z : Row τ l=>match z with | .inl _=>0 | .inr w=>w.2.val) h
  fin_cases t <;> fin_cases r
  · change a.val=b.val at hv
    exact (hn hv).elim
  · change a.val=b.val+1 at hv
    have hp : 0< a.val:=by omega
    refine ⟨?_,rfl⟩
    change gramChronologicalNeighbor l (⟨i,a⟩ : OriginalGramEdge l) (0 : Fin 2)=some ⟨i,b⟩
    simp only [gramChronologicalNeighbor,ite_true,dite_eq_left hp]
    congr 1
    exact congrArg (fun x : Fin (l i)=>(⟨i,x⟩ : OriginalGramEdge l)) (Fin.ext (by change a.val-1=b.val; omega))
  · change a.val+1=b.val at hv
    have hp : a.val+1< l i:=by have hb:=b.isLt;omega
    refine ⟨?_,rfl⟩
    change gramChronologicalNeighbor l (⟨i,a⟩ : OriginalGramEdge l) (1 : Fin 2)=some ⟨i,b⟩
    simp only [gramChronologicalNeighbor,show (1 : Fin 2)≠0 by decide,ite_false,dite_eq_left hp]
    congr 1
    exact congrArg (fun x : Fin (l i)=>(⟨i,x⟩ : OriginalGramEdge l)) (Fin.ext hv)
  · change a.val+1=b.val+1 at hv
    exact (hn (by omega)).elim

section Continuation
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)

/-- This is an actual local row-return predicate on original mates. -/
def CleanGramCellEndNoReturn (z : CleanGramCellEnd τ l s P) : Prop :=
  ∀w : GlobalSlots (sectorDegree τ l s),factorRow τ l w.1=cleanGramCellEndRow τ l s P z→
    factorRow τ l (P.val w).1≠cleanGramCellEndRow τ l s P z

theorem clean_cell_neighbor_partners (a b : CleanGramEdge τ l s P) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a.val t=some b.val)
    (hR : CleanGramCellEndRegular τ l s P (a,t))
    (hreturn : CleanGramCellEndNoReturn τ l s P (a,t)) :
    gramChronologicalNeighbor l (cleanGramEdgeMate τ l s P a).val
        ((cleanGramCellData τ l s P a).2 t)=some (cleanGramEdgeMate τ l s P b).val ∧
      (cleanGramCellData τ l s P b).2 t.rev=((cleanGramCellData τ l s P a).2 t).rev := by
  let A:=cleanGramEdgeMate τ l s P a
  let B:=cleanGramEdgeMate τ l s P b
  let ta:=(cleanGramCellData τ l s P a).2 t
  let tb:=(cleanGramCellData τ l s P b).2 t.rev
  have hrow : gramEdgeEndpointRow τ l b.val t.rev=cleanGramCellEndRow τ l s P (a,t):=
    (gramChronologicalNeighbor_endpointRow τ l a.val b.val t hn).symm
  have hg:=rowSetoid_mate τ l s P (gramEdgeSlot τ l s b.val 0 t.rev)
  rw [cleanGramCellData_spec] at hg
  simp only [gramEdgeSlot,gramCircleSlot_row] at hg
  change (rowSetoid τ l s P).r (gramEdgeEndpointRow τ l B.val tb)
    (gramEdgeEndpointRow τ l b.val t.rev) at hg
  rw [hrow] at hg
  have hm : gramEdgeEndpointRow τ l B.val tb∈
      quotientPhysicalSupport (rowSetoid τ l s P) (Quotient.mk _ (cleanGramCellEndRow τ l s P (a,t))):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hg⟩
  rw [cleanGramCellEnd_support_pair τ l s P (a,t) hR] at hm
  have hnot : gramEdgeEndpointRow τ l B.val tb≠cleanGramCellEndRow τ l s P (a,t) := by
    have hh:=hreturn (gramEdgeSlot τ l s b.val 0 t.rev) (by
      by_cases hc : t.rev=0
      all_goals
        simpa only [gramEdgeEndpointRow,gramEdgeSlot,gramCircleSlot_row,hc,ite_true,ite_false] using hrow)
    rw [cleanGramCellData_spec] at hh
    by_cases hc : (cleanGramCellData τ l s P b).2 t.rev=0
    all_goals
      simpa only [B,tb,gramEdgeEndpointRow,gramEdgeSlot,gramCircleSlot_row,hc,ite_true,ite_false] using hh
  have he : gramEdgeEndpointRow τ l B.val tb=gramEdgeEndpointRow τ l A.val ta := by
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hm) with he|he
    · exact (hnot he).elim
    · exact he
  have hba : b.val≠a.val:=gramChronologicalNeighbor_ne l a.val b.val t hn
  have hBA : B.val≠A.val:=by
    intro h
    apply hba
    have he : B=A:=Subtype.ext h
    have hi:=(cleanGramEdgeMate_involutive τ l s P).injective he
    exact congrArg Subtype.val hi
  exact gramEndpointRow_eq_other_edge τ l A.val B.val ta tb he.symm hBA.symm
end Continuation
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `cell_no_shared_end` -/

section

/-! A clean cell cannot have its two selected endpoints at the same
physical row in an actual nonsingleton-row word. Such a row is interior;
its four literal slots are mate-closed, so its generated class is a singleton. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type} [Fintype I]

 omit [Fintype I] in
 theorem rowSetoid_singleton_of_mate_closed (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (v : Row τ l)
    (hc : ∀z : GlobalSlots (sectorDegree τ l s),factorRow τ l z.1=v→
      factorRow τ l (P.val z).1=v) : ∀w,(rowSetoid τ l s P).r w v→ w=v := by
  let f : Row τ l→ Prop:=fun w=>w=v
  have hle : rowSetoid τ l s P≤ Setoid.ker f := by
    apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z=>
      apply propext
      constructor
      · intro hz
        have hh:=hc (P.val z) hz
        simpa only [P.property.1] using hh
      · exact hc z
  intro w hw
  have he : (w=v)=(v=v):=hle hw
  exact Eq.mp he.symm rfl

 omit [Fintype I] in
 theorem adjacent_gram_cell_singleton (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) (e f : Fin (l b)) (hef : e.val+1=f.val)
    (π : Equiv.Perm (Fin 2))
    (hm : ∀u : Fin 2,P.val (gramEdgeSlot τ l s ⟨b,e⟩ u 1)=gramEdgeSlot τ l s ⟨b,f⟩ (π u) 0) :
    ∀w,(rowSetoid τ l s P).r w (.inr ⟨b,e.succ⟩)→ w=.inr ⟨b,e.succ⟩ := by
  have hq : e.val+1≠l b:=by have hf:=f.isLt;omega
  have hrv (u : Fin 2) : P.val (gramEdgeSlot τ l s ⟨b,f⟩ u 0)=
      gramEdgeSlot τ l s ⟨b,e⟩ (π.symm u) 1 := by
    have hh:=congrArg P.val (hm (π.symm u))
    rw [P.property.1,Equiv.apply_symm_apply] at hh
    exact hh.symm
  have hrow : gramEdgeEndpointRow τ l ⟨b,f⟩ 0=(.inr ⟨b,e.succ⟩ : Row τ l):=by
    apply congrArg (fun i : Fin (l b+1)=>(Sum.inr (⟨b,i⟩ : VerticalRootPairGramWick.WalkRows l) : Row τ l))
    exact Fin.ext hef.symm
  have hout (u : Fin 2) : freeRowSlot τ l s b e ⟨u.val+2,by have hu:=u.isLt;omega⟩=
      gramEdgeSlot τ l s ⟨b,f⟩ u 0 := by
    apply freeSlot_ext
    · dsimp only [freeRowSlot,gramEdgeSlot,gramCircleSlot]
      dsimp only [freeRowFactor]
      rw [dite_eq_right (by have hu:=u.isLt;omega),dite_eq_right hq]
      have hf : (⟨e.val+1,by have hf:=f.isLt;omega⟩ : Fin (l b))=f:=Fin.ext hef
      rw [hf]
      simp only [show u.val+2-2=u.val by omega]
      rfl
    · rfl
  apply rowSetoid_singleton_of_mate_closed τ l s P (.inr ⟨b,e.succ⟩)
  intro z hz
  obtain ⟨u,rfl⟩:=freeRowSlot_covers τ l s b e z hz
  fin_cases u
  · change factorRow τ l (P.val (gramEdgeSlot τ l s ⟨b,e⟩ 0 1)).1=_
    rw [hm,gramEdgeSlot,gramCircleSlot_row]
    exact hrow
  · change factorRow τ l (P.val (gramEdgeSlot τ l s ⟨b,e⟩ 1 1)).1=_
    rw [hm,gramEdgeSlot,gramCircleSlot_row]
    exact hrow
  · change factorRow τ l (P.val (freeRowSlot τ l s b e (2 : Fin 4))).1=_
    have hh:=hout (0 : Fin 2)
    change freeRowSlot τ l s b e (2 : Fin 4)=_ at hh
    rw [hh,hrv,gramEdgeSlot,gramCircleSlot_row]
    rfl
  · change factorRow τ l (P.val (freeRowSlot τ l s b e (3 : Fin 4))).1=_
    have hh:=hout (1 : Fin 2)
    change freeRowSlot τ l s b e (3 : Fin 4)=_ at hh
    rw [hh,hrv,gramEdgeSlot,gramCircleSlot_row]
    rfl

 omit [Fintype I] in
 theorem cleanGramCellEnd_shared_row_singleton (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (z : CleanGramCellEnd τ l s P)
    (he : cleanGramCellEndRow τ l s P z=cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P z)) :
    ∀w,(rowSetoid τ l s P).r w (cleanGramCellEndRow τ l s P z)→ w=cleanGramCellEndRow τ l s P z := by
  let A:=z.1.val
  let B:=(cleanGramEdgeMate τ l s P z.1).val
  let π:=(cleanGramCellData τ l s P z.1).1
  let η:=(cleanGramCellData τ l s P z.1).2
  have hAB : A≠B:=(cleanGramEdgeMate_relation τ l s P z.1).1
  have hrow : gramEdgeEndpointRow τ l A z.2=gramEdgeEndpointRow τ l B (η z.2):=he
  have hn:=gramEndpointRow_eq_other_edge τ l A B z.2 (η z.2) hrow hAB
  have hs:=gramChronologicalNeighbor_spec l A B z.2 hn.1
  have hm (u t : Fin 2) : P.val (gramEdgeSlot τ l s A u t)=gramEdgeSlot τ l s B (π u) (η t):=
    cleanGramCellData_spec τ l s P z.1 u t
  rcases hA : A with ⟨i,a⟩
  rcases hB : B with ⟨j,b⟩
  rw [hA,hB] at hs hm
  have hc : j=i:=hs.1
  subst j
  by_cases ht : z.2=0
  · have hη : η 0=1:=by
      have hh : η 0=(0 : Fin 2).rev:=by simpa only [ht] using hn.2
      exact hh.trans (by decide)
    have hab : b.val+1=a.val:=by simpa only [ht,ite_true] using hs.2
    have hrev (u : Fin 2) : P.val (gramEdgeSlot τ l s ⟨i,b⟩ u 1)=
        gramEdgeSlot τ l s ⟨i,a⟩ (π.symm u) 0 := by
      have hh:=congrArg P.val (hm (π.symm u) 0)
      rw [hη,Equiv.apply_symm_apply,P.property.1] at hh
      exact hh.symm
    have hv : cleanGramCellEndRow τ l s P z=(.inr ⟨i,b.succ⟩ : Row τ l):=by
      change gramEdgeEndpointRow τ l A z.2=_
      rw [ht,hA]
      apply congrArg (fun q : Fin (l i+1)=>(Sum.inr (⟨i,q⟩ : VerticalRootPairGramWick.WalkRows l) : Row τ l))
      exact Fin.ext hab.symm
    rw [hv]
    exact adjacent_gram_cell_singleton τ l s P i b a hab π.symm hrev
  · have ht1 : z.2=1:=by
      apply Fin.ext
      have hn0 : z.2.val≠0:=fun hv=>ht (Fin.ext hv)
      have hz:=z.2.isLt
      change z.2.val=1
      omega
    have hη : η 1=0:=by
      have hh : η 1=(1 : Fin 2).rev:=by simpa only [ht1] using hn.2
      exact hh.trans (by decide)
    have hab : a.val+1=b.val:=by
      have hh : b.val=a.val+1:=by simpa only [ht1,show (1 : Fin 2)≠0 by decide,ite_false] using hs.2
      exact hh.symm
    have hfor (u : Fin 2) : P.val (gramEdgeSlot τ l s ⟨i,a⟩ u 1)=
        gramEdgeSlot τ l s ⟨i,b⟩ (π u) 0 := by simpa only [hη] using hm u 1
    have hv : cleanGramCellEndRow τ l s P z=(.inr ⟨i,a.succ⟩ : Row τ l):=by
      change gramEdgeEndpointRow τ l A z.2=_
      rw [ht1,hA]
      rfl
    rw [hv]
    exact adjacent_gram_cell_singleton τ l s P i a b hab π hfor

 omit [Fintype I] in
 theorem cleanGramCellEndRow_mate_ne_of_noSingleton (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (hrows : NoSingletonPhysicalRows τ l s P) (z : CleanGramCellEnd τ l s P) :
    cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P z)≠cleanGramCellEndRow τ l s P z := by
  intro he
  obtain ⟨w,hw,hr⟩:=hrows (cleanGramCellEndRow τ l s P z)
  exact hw (cleanGramCellEnd_shared_row_singleton τ l s P z he.symm w hr)
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `strand_relation` -/

section

/-! The actual paired-strand component relation. A step is a literal
chronological neighbor across a genuine R2/no-return end. The original
partner involution preserves these components, each component stays in
one original walk, and its relative endpoint permutation is constant.
No maximal-run coverage or independent stream family is assumed here. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type} [Fintype I]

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
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)

def CleanGramGoodEnd (z : CleanGramCellEnd τ l s P) : Prop :=
  CleanGramCellEndRegular τ l s P z ∧ CleanGramCellEndNoReturn τ l s P z ∧
    CleanGramCellEndNoReturn τ l s P (cleanGramCellEndMate τ l s P z)

theorem cleanGramGoodEnd_mate_iff (z : CleanGramCellEnd τ l s P) :
    CleanGramGoodEnd τ l s P (cleanGramCellEndMate τ l s P z)↔CleanGramGoodEnd τ l s P z := by
  unfold CleanGramGoodEnd
  rw [cleanGramCellEndRegular_mate_iff,cleanGramCellEndMate_involutive]
  constructor <;> rintro ⟨hR,h1,h2⟩ <;> exact ⟨hR,h2,h1⟩

def CleanGramDirectedStep (a b : CleanGramEdge τ l s P) : Prop :=
  ∃t : Fin 2,CleanGramGoodEnd τ l s P (a,t) ∧ gramChronologicalNeighbor l a.val t=some b.val

def CleanGramStrandStep (a b : CleanGramEdge τ l s P) : Prop :=
  CleanGramDirectedStep τ l s P a b ∨ CleanGramDirectedStep τ l s P b a

theorem cleanGramDirectedStep_mate {a b : CleanGramEdge τ l s P}
    (h : CleanGramDirectedStep τ l s P a b) :
    CleanGramDirectedStep τ l s P (cleanGramEdgeMate τ l s P a) (cleanGramEdgeMate τ l s P b) := by
  obtain ⟨t,hG,hn⟩:=h
  have hc:=clean_cell_neighbor_partners τ l s P a b t hn hG.1 hG.2.1
  refine ⟨(cleanGramCellData τ l s P a).2 t,?_,hc.1⟩
  exact (cleanGramGoodEnd_mate_iff τ l s P (a,t)).mpr hG

theorem cleanGramStrandStep_mate {a b : CleanGramEdge τ l s P}
    (h : CleanGramStrandStep τ l s P a b) :
    CleanGramStrandStep τ l s P (cleanGramEdgeMate τ l s P a) (cleanGramEdgeMate τ l s P b) := by
  rcases h with h|h
  · exact Or.inl (cleanGramDirectedStep_mate τ l s P h)
  · exact Or.inr (cleanGramDirectedStep_mate τ l s P h)

theorem cleanGramStrandStep_symm {a b : CleanGramEdge τ l s P}
    (h : CleanGramStrandStep τ l s P a b) : CleanGramStrandStep τ l s P b a :=h.symm

private theorem directedStep_direction {a b : CleanGramEdge τ l s P}
    (h : CleanGramDirectedStep τ l s P a b) :
    (cleanGramCellData τ l s P b).2=(cleanGramCellData τ l s P a).2 := by
  obtain ⟨t,hG,hn⟩:=h
  have hc:=clean_cell_neighbor_partners τ l s P a b t hn hG.1 hG.2.1
  apply finTwoPerm_eq_of_apply_eq _ _ t.rev
  exact hc.2.trans (finTwoPerm_rev (cleanGramCellData τ l s P a).2 t).symm

theorem cleanGramStrandStep_copy {a b : CleanGramEdge τ l s P}
    (h : CleanGramStrandStep τ l s P a b) : a.val.1=b.val.1 := by
  rcases h with ⟨t,hG,hn⟩|⟨t,hG,hn⟩
  · exact (gramChronologicalNeighbor_spec l a.val b.val t hn).1.symm
  · exact (gramChronologicalNeighbor_spec l b.val a.val t hn).1

theorem cleanGramStrandStep_direction {a b : CleanGramEdge τ l s P}
    (h : CleanGramStrandStep τ l s P a b) :
    (cleanGramCellData τ l s P a).2=(cleanGramCellData τ l s P b).2 := by
  rcases h with h|h
  · exact (directedStep_direction τ l s P h).symm
  · exact directedStep_direction τ l s P h

def cleanGramStrandSetoid : Setoid (CleanGramEdge τ l s P) :=
  Relation.EqvGen.setoid (CleanGramStrandStep τ l s P)

theorem cleanGramStrand_related_mate {a b : CleanGramEdge τ l s P}
    (h : (cleanGramStrandSetoid τ l s P).r a b) :
    (cleanGramStrandSetoid τ l s P).r (cleanGramEdgeMate τ l s P a) (cleanGramEdgeMate τ l s P b) := by
  have hle : cleanGramStrandSetoid τ l s P≤
      Setoid.comap (cleanGramEdgeMate τ l s P) (cleanGramStrandSetoid τ l s P) := by
    apply Setoid.eqvGen_le
    intro x y hxy
    exact Relation.EqvGen.rel _ _ (cleanGramStrandStep_mate τ l s P hxy)
  exact hle h

theorem cleanGramStrand_related_copy {a b : CleanGramEdge τ l s P}
    (h : (cleanGramStrandSetoid τ l s P).r a b) : a.val.1=b.val.1 := by
  have hle : cleanGramStrandSetoid τ l s P≤ Setoid.ker (fun a : CleanGramEdge τ l s P=>a.val.1) := by
    apply Setoid.eqvGen_le
    intro x y hxy
    exact cleanGramStrandStep_copy τ l s P hxy
  exact hle h

theorem cleanGramStrand_related_direction {a b : CleanGramEdge τ l s P}
    (h : (cleanGramStrandSetoid τ l s P).r a b) :
    (cleanGramCellData τ l s P a).2=(cleanGramCellData τ l s P b).2 := by
  have hle : cleanGramStrandSetoid τ l s P≤ Setoid.ker
      (fun a : CleanGramEdge τ l s P=>(cleanGramCellData τ l s P a).2) := by
    apply Setoid.eqvGen_le
    intro x y hxy
    exact cleanGramStrandStep_direction τ l s P hxy
  exact hle h

noncomputable def cleanGramStrandMate : Quotient (cleanGramStrandSetoid τ l s P)→
    Quotient (cleanGramStrandSetoid τ l s P) :=
  Quotient.map (cleanGramEdgeMate τ l s P) (fun _ _ h=>cleanGramStrand_related_mate τ l s P h)

theorem cleanGramStrandMate_involutive : Function.Involutive (cleanGramStrandMate τ l s P) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  change Quotient.mk _ (cleanGramEdgeMate τ l s P (cleanGramEdgeMate τ l s P a))=Quotient.mk _ a
  rw [cleanGramEdgeMate_involutive]
end Strand
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `strand_intervals` -/

section

/-! Canonical chronological coordinates of actual paired strands.
Every coordinate enumerates a genuine original Gram edge, consecutive
coordinates have an actual permitted continuation, and the partner
involution gives a literal equivalence of the two components. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type} [Fintype I]
section Intervals
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
noncomputable local instance : Fintype (CleanGramEdge τ l s P):=Fintype.ofFinite _

def cleanGramStrandPosition (a : CleanGramEdge τ l s P) : ℕ:=a.val.2.val

abbrev CleanGramStrandComponent (a : CleanGramEdge τ l s P):=
  AdjacentComponent.Component (CleanGramStrandStep τ l s P) a

theorem cleanGramStrandStep_position {a b : CleanGramEdge τ l s P}
    (h : CleanGramStrandStep τ l s P a b) :
    cleanGramStrandPosition τ l s P a+1=cleanGramStrandPosition τ l s P b ∨
      cleanGramStrandPosition τ l s P b+1=cleanGramStrandPosition τ l s P a := by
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
private theorem originalEdge_eq_of_copy_index {a b : OriginalGramEdge l}
    (hc : a.1=b.1) (hi : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨i,e⟩
  rcases b with ⟨j,f⟩
  change i=j at hc
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hi)

theorem cleanGramStrandPosition_component_injective (a : CleanGramEdge τ l s P) :
    Function.Injective (fun z : CleanGramStrandComponent τ l s P a=>
      cleanGramStrandPosition τ l s P z.val) := by
  intro z w he
  apply Subtype.ext
  apply Subtype.ext
  apply originalEdge_eq_of_copy_index l
  · exact (cleanGramStrand_related_copy τ l s P z.property).symm.trans
      (cleanGramStrand_related_copy τ l s P w.property)
  · exact he

noncomputable def cleanGramStrandLength (a : CleanGramEdge τ l s P) : ℕ:=
  AdjacentComponent.intervalLength (CleanGramStrandStep τ l s P)
    (cleanGramStrandPosition τ l s P) a

noncomputable def cleanGramStrandFirstPosition (a : CleanGramEdge τ l s P) : ℕ:=
  AdjacentComponent.lowerPosition (CleanGramStrandStep τ l s P)
    (cleanGramStrandPosition τ l s P) a

theorem cleanGramStrandLength_pos (a : CleanGramEdge τ l s P) :
    0< cleanGramStrandLength τ l s P a:=
  AdjacentComponent.intervalLength_pos _ _ _

noncomputable def cleanGramStrandIntervalEquiv (a : CleanGramEdge τ l s P) :
    CleanGramStrandComponent τ l s P a≃Fin (cleanGramStrandLength τ l s P a):=
  AdjacentComponent.componentIntervalEquiv (CleanGramStrandStep τ l s P)
    (cleanGramStrandPosition τ l s P) (fun _ _ h=>cleanGramStrandStep_position τ l s P h) a
    (cleanGramStrandPosition_component_injective τ l s P a)

theorem cleanGramStrandIntervalEquiv_symm_position (a : CleanGramEdge τ l s P)
    (j : Fin (cleanGramStrandLength τ l s P a)) :
    ((cleanGramStrandIntervalEquiv τ l s P a).symm j).val.val.2.val=
      cleanGramStrandFirstPosition τ l s P a+j.val:=
  AdjacentComponent.componentIntervalEquiv_symm_position
    (CleanGramStrandStep τ l s P) (cleanGramStrandPosition τ l s P)
    (fun _ _ h=>cleanGramStrandStep_position τ l s P h) a
    (cleanGramStrandPosition_component_injective τ l s P a) j

theorem cleanGramStrandIntervalEquiv_symm_copy (a : CleanGramEdge τ l s P)
    (j : Fin (cleanGramStrandLength τ l s P a)) :
    ((cleanGramStrandIntervalEquiv τ l s P a).symm j).val.val.1=a.val.1:=
  (cleanGramStrand_related_copy τ l s P
    ((cleanGramStrandIntervalEquiv τ l s P a).symm j).property).symm

theorem cleanGramStrandIntervalEquiv_symm_step (a : CleanGramEdge τ l s P)
    (i j : Fin (cleanGramStrandLength τ l s P a)) (hij : i.val+1=j.val) :
    CleanGramStrandStep τ l s P ((cleanGramStrandIntervalEquiv τ l s P a).symm i).val
      ((cleanGramStrandIntervalEquiv τ l s P a).symm j).val := by
  have h:=AdjacentComponent.componentIntervalEquiv_symm_step
    (CleanGramStrandStep τ l s P) (cleanGramStrandPosition τ l s P)
    (fun _ _ h=>cleanGramStrandStep_position τ l s P h) a
    (cleanGramStrandPosition_component_injective τ l s P a) i j hij
  exact h.elim id (cleanGramStrandStep_symm τ l s P)

theorem cleanGramStrandComponent_card (a : CleanGramEdge τ l s P) :
    Nat.card (CleanGramStrandComponent τ l s P a)=cleanGramStrandLength τ l s P a:=
  (Nat.card_congr (cleanGramStrandIntervalEquiv τ l s P a)).trans (Nat.card_fin _)

theorem cleanGramStrandLength_le (a : CleanGramEdge τ l s P) :
    cleanGramStrandLength τ l s P a≤ l a.val.1 := by
  let z:=AdjacentComponent.upperVertex (CleanGramStrandStep τ l s P)
    (cleanGramStrandPosition τ l s P) a
  have hc:=cleanGramStrand_related_copy τ l s P z.property
  have hz:=z.val.val.2.isLt
  have hz' : z.val.val.2.val< l a.val.1:=lt_of_lt_of_eq hz (congrArg l hc).symm
  have hlo:=AdjacentComponent.lowerPosition_le_upperPosition
    (CleanGramStrandStep τ l s P) (cleanGramStrandPosition τ l s P) a
  change cleanGramStrandFirstPosition τ l s P a≤ z.val.val.2.val at hlo
  change z.val.val.2.val-cleanGramStrandFirstPosition τ l s P a+1≤ l a.val.1
  omega

noncomputable def cleanGramStrandComponentMateEquiv (a : CleanGramEdge τ l s P) :
    CleanGramStrandComponent τ l s P a≃
      CleanGramStrandComponent τ l s P (cleanGramEdgeMate τ l s P a) where
  toFun z:=⟨cleanGramEdgeMate τ l s P z.val,cleanGramStrand_related_mate τ l s P z.property⟩
  invFun z:=⟨cleanGramEdgeMate τ l s P z.val,by
    have h:=cleanGramStrand_related_mate τ l s P z.property
    rw [cleanGramEdgeMate_involutive] at h
    exact h⟩
  left_inv z:=Subtype.ext (cleanGramEdgeMate_involutive τ l s P z.val)
  right_inv z:=Subtype.ext (cleanGramEdgeMate_involutive τ l s P z.val)

theorem cleanGramStrandLength_mate (a : CleanGramEdge τ l s P) :
    cleanGramStrandLength τ l s P (cleanGramEdgeMate τ l s P a)=
      cleanGramStrandLength τ l s P a := by
  rw [←cleanGramStrandComponent_card τ l s P,←cleanGramStrandComponent_card τ l s P]
  exact (Nat.card_congr (cleanGramStrandComponentMateEquiv τ l s P a)).symm
end Intervals
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `strand_directional` -/

section

/-! The two chronological incidences at a shared physical row describe
the same actual continuation guard. Thus the genuine undirected strand
path can always be read in either chronological direction. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type} [Fintype I]
section Directions
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)

theorem cleanGramGoodEnd_row_congr {z w : CleanGramCellEnd τ l s P}
    (hrow : cleanGramCellEndRow τ l s P z=cleanGramCellEndRow τ l s P w)
    (hmate : cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P z)=
      cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P w)) :
    CleanGramGoodEnd τ l s P z↔CleanGramGoodEnd τ l s P w := by
  unfold CleanGramGoodEnd CleanGramCellEndRegular CleanGramCellEndNoReturn
  rw [hrow,hmate]

theorem cleanGramGoodEnd_neighbor {a b : CleanGramEdge τ l s P} (t : Fin 2)
    (hn : gramChronologicalNeighbor l a.val t=some b.val)
    (hG : CleanGramGoodEnd τ l s P (a,t)) : CleanGramGoodEnd τ l s P (b,t.rev) := by
  have hc:=clean_cell_neighbor_partners τ l s P a b t hn hG.1 hG.2.1
  have he:=gramChronologicalNeighbor_endpointRow τ l a.val b.val t hn
  have hm:=gramChronologicalNeighbor_endpointRow τ l
    (cleanGramEdgeMate τ l s P a).val (cleanGramEdgeMate τ l s P b).val
    ((cleanGramCellData τ l s P a).2 t) hc.1
  have heM : cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P (a,t))=
      cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P (b,t.rev)) := by
    change gramEdgeEndpointRow τ l (cleanGramEdgeMate τ l s P a).val
      ((cleanGramCellData τ l s P a).2 t)=
        gramEdgeEndpointRow τ l (cleanGramEdgeMate τ l s P b).val
          ((cleanGramCellData τ l s P b).2 t.rev)
    rw [hc.2]
    exact hm
  exact (cleanGramGoodEnd_row_congr τ l s P (z:=(a,t)) (w:=(b,t.rev)) he heM).mp hG

include τ in
omit [Fintype I] in
theorem gramChronologicalNeighbor_symm (a b : OriginalGramEdge l) (t : Fin 2)
    (hn : gramChronologicalNeighbor l a t=some b) :
    gramChronologicalNeighbor l b t.rev=some a := by
  have he:=gramChronologicalNeighbor_endpointRow τ l a b t hn
  exact (gramEndpointRow_eq_other_edge τ l b a t.rev t he.symm
    (gramChronologicalNeighbor_ne l a b t hn)).1

theorem cleanGramDirectedStep_symm {a b : CleanGramEdge τ l s P}
    (h : CleanGramDirectedStep τ l s P a b) : CleanGramDirectedStep τ l s P b a := by
  obtain ⟨t,hG,hn⟩:=h
  exact ⟨t.rev,cleanGramGoodEnd_neighbor τ l s P t hn hG,
    gramChronologicalNeighbor_symm τ l a.val b.val t hn⟩

theorem cleanGramStrandStep_directed {a b : CleanGramEdge τ l s P}
    (h : CleanGramStrandStep τ l s P a b) : CleanGramDirectedStep τ l s P a b :=
  h.elim id (cleanGramDirectedStep_symm τ l s P)

theorem cleanGramStrandStep_forward {a b : CleanGramEdge τ l s P}
    (h : CleanGramStrandStep τ l s P a b) (hpos : a.val.2.val+1=b.val.2.val) :
    CleanGramGoodEnd τ l s P (a,1) ∧gramChronologicalNeighbor l a.val 1=some b.val := by
  obtain ⟨t,hG,hn⟩:=cleanGramStrandStep_directed τ l s P h
  have hs:=(gramChronologicalNeighbor_spec l a.val b.val t hn).2
  have htn : t≠0 := by
    intro ht
    have hh : b.val.2.val+1=a.val.2.val:=by simpa only [ht,ite_true] using hs
    omega
  have ht : t=1:=by fin_cases t <;> simp_all
  subst t
  exact ⟨hG,hn⟩
end Directions
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `strand_distinct` -/

section

/-! An actual paired strand cannot be its own partner. The proof uses
its computed chronological interval and the actual mate involution;
it neither assumes acyclicity nor discards a returning endpoint. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type} [Fintype I]

omit [Fintype I] in
private theorem gramChronologicalNeighbor_return_side (l : I→ℕ)
    (a b : OriginalGramEdge l) (t r : Fin 2)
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
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)

theorem cleanGramDirectedStep_not_mate {a b : CleanGramEdge τ l s P}
    (h : CleanGramDirectedStep τ l s P a b) : b≠cleanGramEdgeMate τ l s P a := by
  intro he
  subst b
  obtain ⟨t,hG,hn⟩:=h
  have hc:=clean_cell_neighbor_partners τ l s P a (cleanGramEdgeMate τ l s P a) t hn hG.1 hG.2.1
  rw [cleanGramEdgeMate_involutive] at hc
  have hs:=gramChronologicalNeighbor_return_side l a.val (cleanGramEdgeMate τ l s P a).val t
    ((cleanGramCellData τ l s P a).2 t) hn hc.1
  apply hG.1.2
  change gramEdgeEndpointRow τ l (cleanGramEdgeMate τ l s P a).val
    ((cleanGramCellData τ l s P a).2 t)=gramEdgeEndpointRow τ l a.val t
  rw [hs]
  exact (gramChronologicalNeighbor_endpointRow τ l a.val (cleanGramEdgeMate τ l s P a).val t hn).symm

theorem cleanGramStrandStep_not_mate {a b : CleanGramEdge τ l s P}
    (h : CleanGramStrandStep τ l s P a b) : b≠cleanGramEdgeMate τ l s P a := by
  rcases h with h|h
  · exact cleanGramDirectedStep_not_mate τ l s P h
  · intro he
    have hh:=cleanGramDirectedStep_not_mate τ l s P h
    apply hh
    rw [he,cleanGramEdgeMate_involutive]

theorem cleanGramStrand_not_related_mate (a : CleanGramEdge τ l s P) :
    ¬(cleanGramStrandSetoid τ l s P).r a (cleanGramEdgeMate τ l s P a) := by
  intro ha
  let M : CleanGramStrandComponent τ l s P a≃CleanGramStrandComponent τ l s P a :=
    { toFun:=fun z=>⟨cleanGramEdgeMate τ l s P z.val,
        Relation.EqvGen.trans _ _ _ ha (cleanGramStrand_related_mate τ l s P z.property)⟩
      invFun:=fun z=>⟨cleanGramEdgeMate τ l s P z.val,
        Relation.EqvGen.trans _ _ _ ha (cleanGramStrand_related_mate τ l s P z.property)⟩
      left_inv:=fun z=>Subtype.ext (cleanGramEdgeMate_involutive τ l s P z.val)
      right_inv:=fun z=>Subtype.ext (cleanGramEdgeMate_involutive τ l s P z.val) }
  let E:=cleanGramStrandIntervalEquiv τ l s P a
  let f : Fin (cleanGramStrandLength τ l s P a)→ Fin (cleanGramStrandLength τ l s P a):=
    fun i=>E (M (E.symm i))
  have hf : Function.Involutive f := by
    intro i
    change E (M (E.symm (E (M (E.symm i)))))=i
    rw [Equiv.symm_apply_apply]
    have hh : M (M (E.symm i))=E.symm i:=Subtype.ext (cleanGramEdgeMate_involutive τ l s P _)
    rw [hh,Equiv.apply_symm_apply]
  have hpos (i : Fin (cleanGramStrandLength τ l s P a)) :
      (cleanGramEdgeMate τ l s P (E.symm i).val).val.2.val=
        cleanGramStrandFirstPosition τ l s P a+(f i).val := by
    have hh:=cleanGramStrandIntervalEquiv_symm_position τ l s P a (f i)
    have he : E.symm (f i)=M (E.symm i):=E.symm_apply_apply _
    change (E.symm (f i)).val.val.2.val=_ at hh
    rw [he] at hh
    exact hh
  have hstep (i j : Fin (cleanGramStrandLength τ l s P a)) (hij : i.val+1=j.val) :
      (f i).val+1=(f j).val ∨ (f j).val+1=(f i).val := by
    have hh:=cleanGramStrandStep_mate τ l s P
      (cleanGramStrandIntervalEquiv_symm_step τ l s P a i j hij)
    have hp:=cleanGramStrandStep_position τ l s P hh
    change (cleanGramEdgeMate τ l s P (E.symm i).val).val.2.val+1=
        (cleanGramEdgeMate τ l s P (E.symm j).val).val.2.val ∨
      (cleanGramEdgeMate τ l s P (E.symm j).val).val.2.val+1=
        (cleanGramEdgeMate τ l s P (E.symm i).val).val.2.val at hp
    rw [hpos i,hpos j] at hp
    omega
  have hor:=FiniteLinearInvolution.monotone_or_antitone_of_injective_neighbors f hf.injective hstep
  apply FiniteLinearInvolution.not_involutive_without_fixed_or_neighbor
    (cleanGramStrandLength_pos τ l s P a) f hf hor
  · intro i hi
    have he:=congrArg E.symm hi
    change E.symm (E (M (E.symm i)))=E.symm i at he
    rw [Equiv.symm_apply_apply] at he
    exact cleanGramEdgeMate_ne τ l s P (E.symm i).val (congrArg Subtype.val he)
  · intro i j hij hfi
    have he:=congrArg E.symm hfi
    change E.symm (E (M (E.symm i)))=E.symm j at he
    rw [Equiv.symm_apply_apply] at he
    exact cleanGramStrandStep_not_mate τ l s P
      (cleanGramStrandIntervalEquiv_symm_step τ l s P a i j hij) (congrArg Subtype.val he).symm

theorem cleanGramStrandMate_ne (q : Quotient (cleanGramStrandSetoid τ l s P)) :
    cleanGramStrandMate τ l s P q≠q := by
  refine Quotient.inductionOn q ?_
  intro a he
  apply cleanGramStrand_not_related_mate τ l s P a
  exact Relation.EqvGen.symm _ _ (Quotient.exact he)
end NoSelf
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
