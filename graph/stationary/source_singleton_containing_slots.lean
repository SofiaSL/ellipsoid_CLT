import graph.stationary.source_leading_interval_hereditary
import graph.stationary.source_singleton_circle_kernel
import graph.stationary.source_leading
import graph.stationary.source_singleton
import graph.offdiag.gram.ordered.fresh_slot_chart

/-!
# Source singleton containing slots

This module collects the following parts, each in its own section:

- `source_maximal_forest_raw`: The complete retained original raw word of a stationary maximal leading forest. The increasing chronology is computed from the actual removed edge set; all retained source factors and ordinals survive
- `source_terminal_singleton_leading_reflection`: Terminal singleton smoothing reflects genuine leading intervals. Every old Gram factor is retained literally and the extra edge lies outside every old interval, including an interval ending at the old
- `source_singleton_disjoint_intervals`: Literal interval transport away from an internal singleton edge. Every old interval wholly before or wholly after the split has the same local original matching and the same leading deficit.
- `source_singleton_containing_slots`: A containing interval sees exactly the genuine ordered fresh Gram insertion. This is an identity of original Gaussian slots, including both endpoints of the split edge.
-/

/-! ## `source_maximal_forest_raw` -/

section

/-! The complete retained original raw word of a stationary maximal
leading forest. The increasing chronology is computed from the actual
removed edge set; all retained source factors and ordinals survive. -/

open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval VerticalRootPairGramWick.FreeLinearInterval
variable {F C : Type} {n : ℕ}
private theorem rawOriginalSlot_ext {dgr : F → ℕ} {L : ℕ} (z w : GlobalSlots (degree dgr L))
    (hf : z.1=w.1) (ho : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨f,a⟩
  rcases w with ⟨g,b⟩
  change f=g at hf
  subst g
  have he : a=b:=Fin.ext ho
  subst b
  rfl

section Actual
variable (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (P : RawPairing dgr n) (hp : GramProper dgr fc V P)

/-- The actual residual contains no positive mate-closed zero-defect
Gram interval. This is tested on every literal site. -/
def NoLeading : Prop:=∀I : Site n,¬Leading dgr fc V I P hp

abbrev MaximalSite := {I : Site n // MaximalLeading dgr fc V P hp I}

def Removed (z : GlobalSlots (degree dgr n)) : Prop:=
  ∃I : MaximalSite dgr fc V P hp,On dgr I.val z

 theorem on_gramSlot_iff (I : Site n) (e : Fin n) (u : Fin 4) :
    On dgr I (gramSlot dgr e u) ↔ I.start ≤ e.val ∧ e.val < I.stop:=by
  constructor
  · intro h
    obtain ⟨f,v,hf,hs,ht⟩:=(on_iff dgr I _).mp h
    have he:=congrArg (fun z : Fin n×Fin 4=>z.1) (Sum.inr.inj (congrArg Sigma.fst hf))
    change f=e at he
    subst f
    exact ⟨hs,ht⟩
  · intro h
    exact (on_iff dgr I _).mpr ⟨e,u,rfl,h⟩

 theorem removed_gramSlot_iff (e : Fin n) (u : Fin 4) :
    Removed dgr fc V P hp (gramSlot dgr e u) ↔ 
      ∃I : MaximalSite dgr fc V P hp,I.val.start ≤ e.val ∧ e.val < I.val.stop:=by
  constructor
  · rintro ⟨I,hI⟩
    exact ⟨I,(on_gramSlot_iff dgr I.val e u).mp hI⟩
  · rintro ⟨I,hI⟩
    exact ⟨I,(on_gramSlot_iff dgr I.val e u).mpr hI⟩

 theorem removed_gramSlot_port_iff (e : Fin n) (u v : Fin 4) :
    Removed dgr fc V P hp (gramSlot dgr e u) ↔ Removed dgr fc V P hp (gramSlot dgr e v):=by
  rw [removed_gramSlot_iff,removed_gramSlot_iff]

 theorem source_not_removed (f : F) (a : Fin (dgr f)) :
    ¬Removed dgr fc V P hp ⟨.inl f,a⟩:=by
  rintro ⟨I,w,hw⟩
  have hh:=congrArg Sigma.fst hw
  change Sum.inr (edge I.val w.1.1,w.1.2)=Sum.inl f at hh
  cases hh

 theorem removed_mate (z : GlobalSlots (degree dgr n)) (h : Removed dgr fc V P hp z) :
    Removed dgr fc V P hp (P.val z):=by
  obtain ⟨I,hw⟩:=h
  obtain ⟨hc,_⟩:=I.property.1
  exact ⟨I,Closed.on dgr I.val P hc hw⟩

 theorem removed_mate_iff (z : GlobalSlots (degree dgr n)) :
    Removed dgr fc V P hp (P.val z) ↔ Removed dgr fc V P hp z:=by
  constructor
  · intro h
    have hh:=removed_mate dgr fc V P hp (P.val z) h
    rwa [P.property.1] at hh
  · exact removed_mate dgr fc V P hp z

noncomputable def forestRemovedEdges : Finset (Fin n):=
  Finset.univ.filter (fun e=>Removed dgr fc V P hp (gramSlot dgr e 0))

noncomputable def forestRetainedEdges : Finset (Fin n):=Finset.univ\forestRemovedEdges dgr fc V P hp

noncomputable def forestResidualLength : ℕ:=(forestRetainedEdges dgr fc V P hp).card

noncomputable def forestRetainedEmbedding : Fin (forestResidualLength dgr fc V P hp) ↪o Fin n:=
  (forestRetainedEdges dgr fc V P hp).orderEmbOfFin rfl

 theorem forestRetainedEmbedding_range : Set.range (forestRetainedEmbedding dgr fc V P hp)=
    (forestRetainedEdges dgr fc V P hp : Set (Fin n)):=
  (forestRetainedEdges dgr fc V P hp).range_orderEmbOfFin rfl

 theorem forestRetainedEmbedding_range_iff (e : Fin n) :
    e∈Set.range (forestRetainedEmbedding dgr fc V P hp) ↔ ¬Removed dgr fc V P hp (gramSlot dgr e 0):=by
  rw [forestRetainedEmbedding_range]
  simp only [Finset.mem_coe,forestRetainedEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,
    forestRemovedEdges,Finset.mem_filter,true_and]

noncomputable def forestFactorMap : Factor F (forestResidualLength dgr fc V P hp) → Factor F n:=
  Sum.map id (fun z=>(forestRetainedEmbedding dgr fc V P hp z.1,z.2))

 theorem forestFactorMap_injective : Function.Injective (forestFactorMap dgr fc V P hp):=by
  intro x y h
  cases x with
  | inl f=>
    cases y with
    | inl g=>exact congrArg Sum.inl (Sum.inl.inj h)
    | inr z=>cases h
  | inr x=>
    cases y with
    | inl f=>cases h
    | inr y=>
      have hh:=Sum.inr.inj h
      apply congrArg Sum.inr
      apply Prod.ext
      · exact (forestRetainedEmbedding dgr fc V P hp).injective (congrArg Prod.fst hh)
      · exact congrArg (fun z : Fin n×Fin 4=>z.2) hh

 theorem forestFactorMap_degree (f : Factor F (forestResidualLength dgr fc V P hp)) :
    degree dgr n (forestFactorMap dgr fc V P hp f)=degree dgr (forestResidualLength dgr fc V P hp) f:=by
  cases f <;> rfl

noncomputable def forestRetainedSlotMap :
    GlobalSlots (degree dgr (forestResidualLength dgr fc V P hp)) ↪ GlobalSlots (degree dgr n) where
  toFun z:=⟨forestFactorMap dgr fc V P hp z.1,Fin.cast (forestFactorMap_degree dgr fc V P hp z.1).symm z.2⟩
  inj' := by
    rintro ⟨f,a⟩ ⟨g,b⟩ h
    have hf : f=g:=forestFactorMap_injective dgr fc V P hp (congrArg Sigma.fst h)
    subst g
    have ho:=congrArg (fun z : GlobalSlots (degree dgr n)=>z.2.val) h
    change a.val=b.val at ho
    have he : a=b:=Fin.ext ho
    subst b
    rfl

 theorem forestRetainedSlotMap_range_iff (z : GlobalSlots (degree dgr n)) :
    z∈Set.range (forestRetainedSlotMap dgr fc V P hp) ↔ ¬Removed dgr fc V P hp z:=by
  rcases z with ⟨f,a⟩
  cases f with
  | inl f=>
    constructor
    · intro _
      exact source_not_removed dgr fc V P hp f a
    · intro _
      exact ⟨⟨.inl f,a⟩,rfl⟩
  | inr f=>
    rcases f with ⟨e,u⟩
    have hz : (⟨.inr (e,u),a⟩ : GlobalSlots (degree dgr n))=gramSlot dgr e u:=by
      apply rawOriginalSlot_ext
      · rfl
      · have ha:=a.isLt
        change a.val < 1 at ha
        change a.val=0
        omega
    rw [hz]
    constructor
    · rintro ⟨⟨f,v⟩,hf⟩
      cases f with
      | inl f=>have h:=congrArg Sigma.fst hf;cases h
      | inr f=>
        rcases f with ⟨i,w⟩
        have he : forestRetainedEmbedding dgr fc V P hp i=e:=
          congrArg Prod.fst (Sum.inr.inj (congrArg Sigma.fst hf))
        have hn:=(forestRetainedEmbedding_range_iff dgr fc V P hp e).mp ⟨i,he⟩
        exact fun h=>hn ((removed_gramSlot_port_iff dgr fc V P hp e u 0).mp h)
    · intro h
      have hn : ¬Removed dgr fc V P hp (gramSlot dgr e 0):=
        fun hh=>h ((removed_gramSlot_port_iff dgr fc V P hp e 0 u).mp hh)
      obtain ⟨i,hi⟩:=(forestRetainedEmbedding_range_iff dgr fc V P hp e).mpr hn
      refine ⟨gramSlot dgr i u,?_⟩
      apply rawOriginalSlot_ext
      · change Sum.inr (forestRetainedEmbedding dgr fc V P hp i,u)=Sum.inr (e,u)
        rw [hi]
      · rfl

 theorem forestRetainedSlotMap_mate_range_iff (z : GlobalSlots (degree dgr n)) :
    P.val z∈Set.range (forestRetainedSlotMap dgr fc V P hp) ↔ z∈Set.range (forestRetainedSlotMap dgr fc V P hp):=by
  rw [forestRetainedSlotMap_range_iff,forestRetainedSlotMap_range_iff]
  exact not_congr (removed_mate_iff dgr fc V P hp z)

noncomputable def forestResidualMate (z : GlobalSlots (degree dgr (forestResidualLength dgr fc V P hp))) :
    GlobalSlots (degree dgr (forestResidualLength dgr fc V P hp)):=
  Classical.choose ((forestRetainedSlotMap_mate_range_iff dgr fc V P hp
    (forestRetainedSlotMap dgr fc V P hp z)).mpr ⟨z,rfl⟩)

 theorem forestResidualMate_original (z : GlobalSlots (degree dgr (forestResidualLength dgr fc V P hp))) :
    forestRetainedSlotMap dgr fc V P hp (forestResidualMate dgr fc V P hp z)=
      P.val (forestRetainedSlotMap dgr fc V P hp z):=
  Classical.choose_spec ((forestRetainedSlotMap_mate_range_iff dgr fc V P hp
    (forestRetainedSlotMap dgr fc V P hp z)).mpr ⟨z,rfl⟩)

 theorem forestResidualMate_involutive : Function.Involutive (forestResidualMate dgr fc V P hp):=by
  intro z
  apply (forestRetainedSlotMap dgr fc V P hp).injective
  rw [forestResidualMate_original,forestResidualMate_original,P.property.1]

noncomputable def forestResidualRaw : RawPairing dgr (forestResidualLength dgr fc V P hp):=by
  let f:=forestResidualMate dgr fc V P hp
  have hf : Function.Involutive f:=forestResidualMate_involutive dgr fc V P hp
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro z he
  have hh:=congrArg (forestFactorMap dgr fc V P hp) he
  change (forestRetainedSlotMap dgr fc V P hp (f z)).1=(forestRetainedSlotMap dgr fc V P hp z).1 at hh
  rw [forestResidualMate_original] at hh
  exact P.property.2 _ hh

 theorem forestResidualRaw_original (z : GlobalSlots (degree dgr (forestResidualLength dgr fc V P hp))) :
    P.val (forestRetainedSlotMap dgr fc V P hp z)=
      forestRetainedSlotMap dgr fc V P hp ((forestResidualRaw dgr fc V P hp).val z):=
  (forestResidualMate_original dgr fc V P hp z).symm

 theorem forestSlot_partition (z : GlobalSlots (degree dgr n)) :
    (∃w,forestRetainedSlotMap dgr fc V P hp w=z)∨
      ∃I : MaximalSite dgr fc V P hp,∃w,slot dgr I.val w=z:=by
  by_cases hz : Removed dgr fc V P hp z
  · exact Or.inr hz
  · exact Or.inl ((forestRetainedSlotMap_range_iff dgr fc V P hp z).mpr hz)

noncomputable def maximalClosed (I : MaximalSite dgr fc V P hp) : Closed dgr I.val P:=
  Classical.choose I.property.1

noncomputable def maximalLocalLeading (I : MaximalSite dgr fc V P hp) : GramZeroDefectSlice I.val.length:=
  localLeading dgr fc V I.val P hp (maximalClosed dgr fc V P hp I) (Classical.choose_spec I.property.1)

noncomputable def forestCircleMap : PhysicalCircle C (forestResidualLength dgr fc V P hp) → PhysicalCircle C n:=
  Sum.map id (fun z=>(forestRetainedEmbedding dgr fc V P hp z.1,z.2))

 theorem forestFactorMap_circle (f : Factor F (forestResidualLength dgr fc V P hp)) :
    factorCircle fc n (forestFactorMap dgr fc V P hp f)=
      forestCircleMap dgr fc V P hp (factorCircle fc (forestResidualLength dgr fc V P hp) f):=by
  cases f with
  | inl f=>rfl
  | inr z=>rcases z with ⟨e,u⟩;rfl

 theorem forestResidualCoordinate_le :
    circleSetoid dgr fc (forestResidualLength dgr fc V P hp) V (forestResidualRaw dgr fc V P hp) ≤ 
      Setoid.comap (forestCircleMap dgr fc V P hp) (circleSetoid dgr fc n V P):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hh:=circleSetoid_mate dgr fc n V P (forestRetainedSlotMap dgr fc V P hp z)
    rw [forestResidualRaw_original] at hh
    change (circleSetoid dgr fc n V P).r
      (factorCircle fc n (forestFactorMap dgr fc V P hp ((forestResidualRaw dgr fc V P hp).val z).1))
      (factorCircle fc n (forestFactorMap dgr fc V P hp z.1)) at hh
    rw [forestFactorMap_circle,forestFactorMap_circle] at hh
    exact hh
  | retained c e h=>exact circleSetoid_retained dgr fc n V P c e h

 theorem forestResidualRaw_gramProper : GramProper dgr fc V (forestResidualRaw dgr fc V P hp):=by
  intro e he
  exact hp (forestRetainedEmbedding dgr fc V P hp e) (forestResidualCoordinate_le dgr fc V P hp he)

end Actual
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_terminal_singleton_leading_reflection` -/

section

/-! Terminal singleton smoothing reflects genuine leading intervals.
Every old Gram factor is retained literally and the extra edge lies
outside every old interval, including an interval ending at the old
right endpoint. All length transports preserve original slots. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
variable {F C : Type} {n : ℕ}

theorem terminalIntervalSlot_ext {r : F→ℕ} {k : ℕ}
    (z w : GlobalSlots (degree r k)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  have hu : u=v:=Fin.ext hv
  subst v
  rfl

noncomputable def terminalRetainedSite (I : Site n) : Site (n+1):=
  beforeGraftSite (t:=1) I (Fin.last n) (by
    have h:=I.2.val.2.isLt
    change I.stop< n+1 at h
    change I.stop≤ n
    omega)

 theorem terminalRetainedSite_length (I : Site n) : (terminalRetainedSite I).length=I.length:=rfl

 theorem terminalRetainedSite_slot (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (I : Site n) (z : GramWickSlot (terminalRetainedSite I).length) :
    slot r (terminalRetainedSite I) z=terminalSlotEquiv r b hb π
      (.inl (slot r I (gramWickSlotLengthCast (terminalRetainedSite_length I) z))):=by
  let E:=gramWickSlotLengthCast (terminalRetainedSite_length I)
  apply terminalIntervalSlot_ext
  · rw [terminalSlotEquiv_factor]
    change Sum.inr (edge (terminalRetainedSite I) z.1.1,z.1.2)=
      terminalFactorEquiv b π (.inl (.inr (edge I (E z).1.1,(E z).1.2)))
    rw [terminalFactorEquiv_old_gram]
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      change I.start+z.1.1.val=I.start+(E z).1.1.val
      exact congrArg (I.start+·) (gramWickSlotLengthCast_edge_val (terminalRetainedSite_length I) z).symm
    · exact (gramWickSlotLengthCast_port (terminalRetainedSite_length I) z).symm
  · rfl

 theorem terminalRetainedSite_closed_iff (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (I : Site n) (P : RawPairing r n) :
    Closed r (terminalRetainedSite I) (terminalRawInsert r b hb π P)↔Closed r I P:=by
  let E:=gramWickSlotLengthCast (terminalRetainedSite_length I)
  let G:=terminalSlotEquiv (n:=n) r b hb π
  have hE (z : GramWickSlot (terminalRetainedSite I).length) :
      slot r (terminalRetainedSite I) z=G (.inl (slot r I (E z))):=
    terminalRetainedSite_slot r b hb π I z
  constructor
  · intro h z
    obtain ⟨w,hw⟩:=h (E.symm z)
    refine ⟨E w,?_⟩
    rw [hE,hE,terminalRawInsert_old] at hw
    have he:=Sum.inl.inj (G.injective hw)
    simpa only [E.apply_symm_apply] using he
  · intro h z
    obtain ⟨w,hw⟩:=h (E z)
    refine ⟨E.symm w,?_⟩
    rw [hE,hE,terminalRawInsert_old]
    simpa only [E.apply_symm_apply] using congrArg (fun v=>G (.inl v)) hw

 theorem terminalRetainedSite_raw (r : F→ℕ) (b : Fin 2↪F) (hb : ∀u,r (b u)=1)
    (π : Equiv.Perm (Fin 2)) (I : Site n) (P : RawPairing r n)
    (h : Closed r I P) (h' : Closed r (terminalRetainedSite I) (terminalRawInsert r b hb π P)) :
    gramRawLengthCast (terminalRetainedSite_length I)
      (raw r (terminalRetainedSite I) (terminalRawInsert r b hb π P) h')=raw r I P h:=by
  let E:=gramWickSlotLengthCast (terminalRetainedSite_length I)
  let G:=terminalSlotEquiv (n:=n) r b hb π
  have hE (z : GramWickSlot (terminalRetainedSite I).length) :
      slot r (terminalRetainedSite I) z=G (.inl (slot r I (E z))):=
    terminalRetainedSite_slot r b hb π I z
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩:=E.surjective z
  have hu:=raw_original r (terminalRetainedSite I) (terminalRawInsert r b hb π P) h' w
  rw [hE,hE,terminalRawInsert_old] at hu
  have he:=Sum.inl.inj (G.injective hu)
  rw [gramRawLengthCast_mate]
  exact slot_injective r I (he.trans (raw_original r I P h (E w)).symm)

 theorem terminalRetainedSite_leading_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (b : Fin 2↪F) (hb : ∀u,r (b u)=1) (π : Equiv.Perm (Fin 2)) (I : Site n) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (terminalRawInsert r b hb π P)) :
    Leading r fc U (terminalRetainedSite I) (terminalRawInsert r b hb π P) hp'↔Leading r fc U I P hp:=by
  have hc:=terminalRetainedSite_closed_iff r b hb π I P
  have hd (h : Closed r I P)
      (h' : Closed r (terminalRetainedSite I) (terminalRawInsert r b hb π P)) :
      gramDimensionDeficit (pattern r fc U (terminalRetainedSite I) _ hp' h')=
        gramDimensionDeficit (pattern r fc U I P hp h):=by
    have hr : HEq (raw r (terminalRetainedSite I) _ h') (raw r I P h):=
      (gramRawLengthCast_heq (terminalRetainedSite_length I) _).trans
        (heq_of_eq (terminalRetainedSite_raw r b hb π I P h h'))
    exact gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern r fc U (terminalRetainedSite I) _ hp' h') (pattern r fc U I P hp h)
      (pairing r fc U (terminalRetainedSite I) _ hp' h') (pairing r fc U I P hp h)
      (minimal r fc U (terminalRetainedSite I) _ hp' h') (minimal r fc U I P hp h)
      (terminalRetainedSite_length I) hr
  constructor
  · rintro ⟨h',hδ⟩
    exact ⟨hc.mp h',(hd (hc.mp h') h').symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(hd h (hc.mpr h)).trans hδ⟩
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_disjoint_intervals` -/

section

/-! Literal interval transport away from an internal singleton edge.
Every old interval wholly before or wholly after the split has the same
local original matching and the same leading deficit. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n : ℕ}

 theorem singletonSlotEquiv_old_gram_of_ne (r : F→ℕ) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (j : Fin n) (hj : j≠e) (u : Fin 4) :
    singletonSlotEquiv r e π (.inl (EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramFactorSlot (j,u))))=
      EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramFactorSlot (oldEdge (t:=1) e.succ j,u)):=by
  apply terminalIntervalSlot_ext
  · rw [singletonSlotEquiv_factor]
    change singletonFactorEquiv e π (.inl (.inr (j,u)))=Sum.inr (oldEdge (t:=1) e.succ j,u)
    fin_cases u
    · exact singletonFactorEquiv_old_outgoing e π j 0
    · exact singletonFactorEquiv_old_outgoing e π j 1
    · exact singletonFactorEquiv_old_incoming_other e π j hj 0
    · exact singletonFactorEquiv_old_incoming_other e π j hj 1
  · rfl

/-- A local retained chart transfers actual mate closure in both directions. -/
 theorem singletonRetained_closed_iff (r : F→ℕ) (I : Site n) (J : Site (n+1)) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (E : GramWickSlot J.length≃GramWickSlot I.length)
    (hE : ∀w,slot r J w=singletonSlotEquiv r e π (.inl (slot r I (E w)))) :
    Closed r J (singletonRawInsert r e π P)↔Closed r I P:=by
  let G:=singletonSlotEquiv r e π
  constructor
  · intro h w
    obtain ⟨v,hv⟩:=h (E.symm w)
    refine ⟨E v,?_⟩
    rw [hE,hE,singletonRawInsert_old] at hv
    have he:=Sum.inl.inj (G.injective hv)
    simpa only [E.apply_symm_apply] using he
  · intro h w
    obtain ⟨v,hv⟩:=h (E w)
    refine ⟨E.symm v,?_⟩
    rw [hE,hE,singletonRawInsert_old]
    simpa only [E.apply_symm_apply] using congrArg (fun z=>G (.inl z)) hv

 theorem singletonRetained_raw (r : F→ℕ) (I : Site n) (J : Site (n+1)) (e : Fin n)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r n) (hL : J.length=I.length)
    (hE : ∀w,slot r J w=singletonSlotEquiv r e π
      (.inl (slot r I (gramWickSlotLengthCast hL w))))
    (h : Closed r I P) (h' : Closed r J (singletonRawInsert r e π P)) :
    gramRawLengthCast hL (raw r J (singletonRawInsert r e π P) h')=raw r I P h:=by
  let E:=gramWickSlotLengthCast hL
  let G:=singletonSlotEquiv r e π
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩:=E.surjective z
  have hh:=raw_original r J (singletonRawInsert r e π P) h' w
  rw [hE,hE,singletonRawInsert_old] at hh
  have he:=Sum.inl.inj (G.injective hh)
  rw [gramRawLengthCast_mate]
  exact slot_injective r I (he.trans (raw_original r I P h (E w)).symm)

 theorem singletonRetained_leading_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I : Site n) (J : Site (n+1)) (e : Fin n) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hL : J.length=I.length)
    (hE : ∀w,slot r J w=singletonSlotEquiv r e π
      (.inl (slot r I (gramWickSlotLengthCast hL w))))
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (singletonRawInsert r e π P)) :
    Leading r fc U J (singletonRawInsert r e π P) hp'↔Leading r fc U I P hp:=by
  have hc:=singletonRetained_closed_iff r I J e π P (gramWickSlotLengthCast hL) hE
  have hd (h : Closed r I P) (h' : Closed r J (singletonRawInsert r e π P)) :
      gramDimensionDeficit (pattern r fc U J _ hp' h')=gramDimensionDeficit (pattern r fc U I P hp h):=by
    have hr : HEq (raw r J _ h') (raw r I P h):=
      (gramRawLengthCast_heq hL _).trans (heq_of_eq (singletonRetained_raw r I J e π P hL hE h h'))
    exact gramDimensionDeficit_eq_of_minimal_raw_heq
      (pattern r fc U J _ hp' h') (pattern r fc U I P hp h)
      (pairing r fc U J _ hp' h') (pairing r fc U I P hp h)
      (minimal r fc U J _ hp' h') (minimal r fc U I P hp h) hL hr
  constructor
  · rintro ⟨h',hδ⟩
    exact ⟨hc.mp h',(hd (hc.mp h') h').symm.trans hδ⟩
  · rintro ⟨h,hδ⟩
    exact ⟨hc.mpr h,(hd h (hc.mpr h)).trans hδ⟩

 theorem singletonBefore_slot (r : F→ℕ) (I : Site n) (e : Fin n) (hbefore : I.stop≤ e.val)
    (π : Equiv.Perm (Fin 2)) (w : GramWickSlot (beforeGraftSite (t:=1) I e.succ (by change I.stop≤ e.val+1;omega)).length) :
    slot r (beforeGraftSite (t:=1) I e.succ (by change I.stop≤ e.val+1;omega)) w=
      singletonSlotEquiv r e π (.inl (slot r I
        (gramWickSlotLengthCast (beforeGraftSite_length (t:=1) I e.succ (by change I.stop≤ e.val+1;omega)) w))):=by
  let hL:=beforeGraftSite_length (t:=1) I e.succ (by change I.stop≤ e.val+1;omega)
  let z:=gramWickSlotLengthCast hL w
  have hj : edge I z.1.1≠e:=by
    intro h
    have hh:=congrArg (fun j : Fin n=>j.val) h
    have hz:=z.1.1.isLt
    have hs:=start_add_length I
    change I.start+z.1.1.val=e.val at hh
    omega
  change EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramFactorSlot (edge (beforeGraftSite (t:=1) I e.succ (by change I.stop≤ e.val+1;omega)) w.1.1,w.1.2))=
    singletonSlotEquiv r e π (.inl (EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramFactorSlot (edge I z.1.1,z.1.2))))
  rw [singletonSlotEquiv_old_gram_of_ne r e π _ hj]
  have he : oldEdge (t:=1) e.succ (edge I z.1.1)=edge (beforeGraftSite (t:=1) I e.succ (by change I.stop≤ e.val+1;omega)) w.1.1:=by
    apply Fin.ext
    have hz:=z.1.1.isLt
    have hs:=start_add_length I
    have hw:=gramWickSlotLengthCast_edge_val hL w
    change (if I.start+z.1.1.val< e.val+1 then I.start+z.1.1.val else I.start+z.1.1.val+1)=I.start+w.1.1.val
    rw [ite_eq_left (by omega)]
    exact congrArg (I.start+·) hw
  rw [he]
  have hp:=gramWickSlotLengthCast_port hL w
  rw [hp]

 theorem singletonBefore_leading_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I : Site n) (e : Fin n) (hbefore : I.stop≤ e.val) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (singletonRawInsert r e π P)) :
    Leading r fc U (beforeGraftSite (t:=1) I e.succ (by change I.stop≤ e.val+1;omega)) (singletonRawInsert r e π P) hp'↔
      Leading r fc U I P hp:=
  singletonRetained_leading_iff r fc U I _ e π P (beforeGraftSite_length I e.succ (by change I.stop≤ e.val+1;omega))
    (singletonBefore_slot r I e hbefore π) hp hp'

 theorem singletonAfter_slot (r : F→ℕ) (I : Site n) (e : Fin n) (hafter : e.val< I.start)
    (π : Equiv.Perm (Fin 2)) (w : GramWickSlot (afterGraftSite (t:=1) I e.succ (by change e.val+1≤ I.start;omega)).length) :
    slot r (afterGraftSite (t:=1) I e.succ (by change e.val+1≤ I.start;omega)) w=
      singletonSlotEquiv r e π (.inl (slot r I
        (gramWickSlotLengthCast (afterGraftSite_length (t:=1) I e.succ (by change e.val+1≤ I.start;omega)) w))):=by
  let hL:=afterGraftSite_length (t:=1) I e.succ (by change e.val+1≤ I.start;omega)
  let z:=gramWickSlotLengthCast hL w
  have hj : edge I z.1.1≠e:=by
    intro h
    have hh:=congrArg (fun j : Fin n=>j.val) h
    change I.start+z.1.1.val=e.val at hh
    omega
  change EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramFactorSlot (edge (afterGraftSite (t:=1) I e.succ (by change e.val+1≤ I.start;omega)) w.1.1,w.1.2))=
    singletonSlotEquiv r e π (.inl (EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramFactorSlot (edge I z.1.1,z.1.2))))
  rw [singletonSlotEquiv_old_gram_of_ne r e π _ hj]
  have he : oldEdge (t:=1) e.succ (edge I z.1.1)=edge (afterGraftSite (t:=1) I e.succ (by change e.val+1≤ I.start;omega)) w.1.1:=by
    apply Fin.ext
    have hw:=gramWickSlotLengthCast_edge_val hL w
    change (if I.start+z.1.1.val< e.val+1 then I.start+z.1.1.val else I.start+z.1.1.val+1)=I.start+1+w.1.1.val
    rw [ite_eq_right (by omega)]
    change z.1.1.val=w.1.1.val at hw
    omega
  rw [he]
  have hp:=gramWickSlotLengthCast_port hL w
  rw [hp]

 theorem singletonAfter_leading_iff (r : F→ℕ) (fc : F→ C) (U : Setoid C)
    (I : Site n) (e : Fin n) (hafter : e.val< I.start) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n)
    (hp : GramProper r fc U P) (hp' : GramProper r fc U (singletonRawInsert r e π P)) :
    Leading r fc U (afterGraftSite (t:=1) I e.succ (by change e.val+1≤ I.start;omega)) (singletonRawInsert r e π P) hp'↔
      Leading r fc U I P hp:=
  singletonRetained_leading_iff r fc U I _ e π P (afterGraftSite_length I e.succ (by change e.val+1≤ I.start;omega))
    (singletonAfter_slot r I e hafter π) hp hp'
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_singleton_containing_slots` -/

section

/-! A containing interval sees exactly the genuine ordered fresh Gram
insertion. This is an identity of original Gaussian slots, including
both endpoints of the split edge. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F : Type} {n k : ℕ}

 theorem slotLengthCast_outgoing (r : F → ℕ) (J : Site n) (h : J.length=k)
    (a : Fin k) (u : Fin 2) :
    slot r J (gramWickSlotLengthCast h.symm (gramOutgoingSlot a u))=
      EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramOutgoingSlot (edge J (Fin.cast h.symm a)) u) := by
  cases h
  fin_cases u <;> rfl

 theorem slotLengthCast_incoming (r : F → ℕ) (J : Site n) (h : J.length=k)
    (a : Fin k) (u : Fin 2) :
    slot r J (gramWickSlotLengthCast h.symm (gramIncomingSlot a u))=
      EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramIncomingSlot (edge J (Fin.cast h.symm a)) u) := by
  cases h
  fin_cases u <;> rfl

 theorem slotLengthCast_apply_outgoing {a b : ℕ} (h : a=b) (j : Fin a) (u : Fin 2) :
    gramWickSlotLengthCast h (gramOutgoingSlot j u)=gramOutgoingSlot (Fin.cast h j) u := by
  cases h
  rfl

 theorem slotLengthCast_apply_incoming {a b : ℕ} (h : a=b) (j : Fin a) (u : Fin 2) :
    gramWickSlotLengthCast h (gramIncomingSlot j u)=gramIncomingSlot (Fin.cast h j) u := by
  cases h
  rfl

 def singletonAroundEdge (I : Site n) (e : Fin n) (hl : I.start ≤ e.val) (hr : e.val < I.stop)
    (hL : I.length=k+1) : Fin (k+1) :=
  ⟨e.val-I.start,by have h:=start_add_length I;omega⟩

 theorem singletonAround_length (I : Site n) (hL : I.length=k+1) :
    (aroundGraftSite (t:=1) I).length=k+2 :=
  (aroundGraftSite_length I).trans (by omega)

noncomputable def singletonAroundSlotEquiv (I : Site n) (e : Fin n)
    (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1) (π : Equiv.Perm (Fin 2)) :
    GramWickSlot I.length ⊕ GramWickSlot 1 ≃ GramWickSlot (aroundGraftSite (t:=1) I).length :=
  (Equiv.sumCongr (gramWickSlotLengthCast hL) (Equiv.refl _)).trans
    ((gramOrderedFreshSlotEquiv (singletonAroundEdge I e hl hr hL) π).trans
      (gramWickSlotLengthCast (singletonAround_length I hL).symm))

private theorem singletonAround_retained_edge (I : Site n) (e : Fin n)
    (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1) (j : Fin I.length) :
    edge (aroundGraftSite (t:=1) I)
      (Fin.cast (singletonAround_length I hL).symm
        (gramOrderedFreshRetainedEdge (singletonAroundEdge I e hl hr hL) (Fin.cast hL j)))=
      oldEdge (t:=1) e.succ (edge I j) := by
  apply Fin.ext
  change I.start+(gramOrderedFreshRetainedEdge _ _).val=
    (if I.start+j.val < e.val+1 then I.start+j.val else I.start+j.val+1)
  rw [gramOrderedFreshRetainedEdge_val]
  change I.start+(if j.val ≤ e.val-I.start then j.val else j.val+1)=_
  split_ifs <;> omega

private theorem singletonAround_new_edge (I : Site n) (e : Fin n)
    (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1) :
    edge (aroundGraftSite (t:=1) I)
      (Fin.cast (singletonAround_length I hL).symm
        (gramOrderedFreshPosition (singletonAroundEdge I e hl hr hL)))=e.succ := by
  apply Fin.ext
  change I.start+((e.val-I.start)+1)=e.val+1
  omega

private theorem singletonAround_split_edge (I : Site n) (e : Fin n)
    (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1) :
    edge (aroundGraftSite (t:=1) I)
      (Fin.cast (singletonAround_length I hL).symm
        (gramOrderedFreshRetainedEdge (singletonAroundEdge I e hl hr hL)
          (singletonAroundEdge I e hl hr hL)))=e.castSucc := by
  apply Fin.ext
  change I.start+(gramOrderedFreshRetainedEdge _ _).val=e.val
  rw [gramOrderedFreshRetainedEdge_val,ite_eq_left (le_refl _)]
  change I.start+(e.val-I.start)=e.val
  omega

 theorem singletonAroundSlot_old_outgoing (r : F → ℕ) (I : Site n) (e : Fin n)
    (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1)
    (π : Equiv.Perm (Fin 2)) (j : Fin I.length) (u : Fin 2) :
    slot r (aroundGraftSite (t:=1) I) (singletonAroundSlotEquiv I e hl hr hL π (.inl (gramOutgoingSlot j u)))=
      singletonSlotEquiv r e π (.inl (slot r I (gramOutgoingSlot j u))) := by
  change slot r (aroundGraftSite (t:=1) I)
    (gramWickSlotLengthCast (singletonAround_length I hL).symm
      (gramOrderedFreshSlotEquiv _ π (.inl (gramWickSlotLengthCast hL (gramOutgoingSlot j u)))))=_
  rw [slotLengthCast_apply_outgoing hL,gramOrderedFreshSlotEquiv_old_outgoing,
    slotLengthCast_outgoing r (aroundGraftSite (t:=1) I) (singletonAround_length I hL),singletonAround_retained_edge]
  change _=singletonSlotEquiv r e π (.inl (EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramOutgoingSlot (edge I j) u)))
  rw [singletonSlotEquiv_old_outgoing]

 theorem singletonAroundSlot_old_incoming (r : F → ℕ) (I : Site n) (e : Fin n)
    (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1)
    (π : Equiv.Perm (Fin 2)) (j : Fin I.length) (u : Fin 2) :
    slot r (aroundGraftSite (t:=1) I) (singletonAroundSlotEquiv I e hl hr hL π (.inl (gramIncomingSlot j u)))=
      singletonSlotEquiv r e π (.inl (slot r I (gramIncomingSlot j u))) := by
  change slot r (aroundGraftSite (t:=1) I)
    (gramWickSlotLengthCast (singletonAround_length I hL).symm
      (gramOrderedFreshSlotEquiv _ π (.inl (gramWickSlotLengthCast hL (gramIncomingSlot j u)))))=_
  rw [slotLengthCast_apply_incoming hL]
  by_cases he : edge I j=e
  · have hj : Fin.cast hL j=singletonAroundEdge I e hl hr hL := by
      apply Fin.ext
      have hh:=congrArg (fun a : Fin n=>a.val) he
      change I.start+j.val=e.val at hh
      change j.val=e.val-I.start
      omega
    rw [hj,gramOrderedFreshSlotEquiv_old_incoming_split,slotLengthCast_incoming r (aroundGraftSite (t:=1) I) (singletonAround_length I hL),singletonAround_new_edge]
    change _=singletonSlotEquiv r e π (.inl (EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramIncomingSlot (edge I j) u)))
    rw [he,singletonSlotEquiv_old_incoming_split]
  · have hj : Fin.cast hL j≠singletonAroundEdge I e hl hr hL := by
      intro hh
      apply he
      apply Fin.ext
      have hv:=congrArg (fun a : Fin (k+1)=>a.val) hh
      change j.val=e.val-I.start at hv
      change I.start+j.val=e.val
      omega
    rw [gramOrderedFreshSlotEquiv_old_incoming_other _ _ hj,slotLengthCast_incoming r (aroundGraftSite (t:=1) I) (singletonAround_length I hL),singletonAround_retained_edge]
    change _=singletonSlotEquiv r e π (.inl (EllipsoidFitting.Graph.StationaryGramSource.gramSlot r (gramIncomingSlot (edge I j) u)))
    exact (singletonSlotEquiv_old_gram_of_ne r e π (edge I j) he (gramIncomingSlot j u).1.2).symm

 theorem singletonAroundSlot_old (r : F → ℕ) (I : Site n) (e : Fin n)
    (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1)
    (π : Equiv.Perm (Fin 2)) (z : GramWickSlot I.length) :
    slot r (aroundGraftSite (t:=1) I) (singletonAroundSlotEquiv I e hl hr hL π (.inl z))=
      singletonSlotEquiv r e π (.inl (slot r I z)) := by
  rcases z with ⟨⟨j,u⟩,v⟩
  have hv : v=0 := Subsingleton.elim _ _
  subst v
  fin_cases u
  · exact singletonAroundSlot_old_outgoing r I e hl hr hL π j 0
  · exact singletonAroundSlot_old_outgoing r I e hl hr hL π j 1
  · exact singletonAroundSlot_old_incoming r I e hl hr hL π j 0
  · exact singletonAroundSlot_old_incoming r I e hl hr hL π j 1

 theorem singletonAroundSlot_new (r : F → ℕ) (I : Site n) (e : Fin n)
    (hl : I.start ≤ e.val) (hr : e.val < I.stop) (hL : I.length=k+1)
    (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    slot r (aroundGraftSite (t:=1) I) (singletonAroundSlotEquiv I e hl hr hL π (.inr z))=
      singletonSlotEquiv r e π (.inr z) := by
  have ho (u : Fin 2) : slot r (aroundGraftSite (t:=1) I)
      (singletonAroundSlotEquiv I e hl hr hL π (.inr (gramOutgoingSlot 0 u)))=
      singletonSlotEquiv r e π (.inr (gramOutgoingSlot 0 u)) := by
    change slot r (aroundGraftSite (t:=1) I)
      (gramWickSlotLengthCast (singletonAround_length I hL).symm
        (gramOrderedFreshSlotEquiv _ π (.inr (gramOutgoingSlot 0 u))))=_
    rw [gramOrderedFreshSlotEquiv_new_outgoing,slotLengthCast_outgoing r (aroundGraftSite (t:=1) I) (singletonAround_length I hL),singletonAround_new_edge,
      singletonSlotEquiv_new_outgoing]
  have hi (u : Fin 2) : slot r (aroundGraftSite (t:=1) I)
      (singletonAroundSlotEquiv I e hl hr hL π (.inr (gramIncomingSlot 0 u)))=
      singletonSlotEquiv r e π (.inr (gramIncomingSlot 0 u)) := by
    change slot r (aroundGraftSite (t:=1) I)
      (gramWickSlotLengthCast (singletonAround_length I hL).symm
        (gramOrderedFreshSlotEquiv _ π (.inr (gramIncomingSlot 0 u))))=_
    rw [gramOrderedFreshSlotEquiv_new_incoming,slotLengthCast_incoming r (aroundGraftSite (t:=1) I) (singletonAround_length I hL),singletonAround_split_edge,
      singletonSlotEquiv_new_incoming]
  rcases z with ⟨⟨j,u⟩,v⟩
  have hj : j=0 := Subsingleton.elim _ _
  have hv : v=0 := Subsingleton.elim _ _
  subst j
  subst v
  fin_cases u
  · exact ho 0
  · exact ho 1
  · exact hi 0
  · exact hi 1
end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end
