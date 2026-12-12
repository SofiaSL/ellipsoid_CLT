import graph.vertical.root.pair.compact.source
import graph.finite.collision.untouched_append_mass_factor

/-!
# Ordered source pairs

This module collects the following parts, each in its own section:

- `retained_source_codes`: Actual ordered retained source-pair families. The upper retained list is the literal old-physical image of the chosen lower source list, in the SAME order. The full lower Code and its terminal numeric
- `ordered_source_pairs`: The actual ordered source list is a retained lower prefix followed by exactly the fresh-to-old exclusions within each ORIGINAL source copy. Fresh source coordinate ports are handled by the actual comp
-/

/-! ## `retained_source_codes` -/

section

/-! Actual ordered retained source-pair families. The upper retained
list is the literal old-physical image of the chosen lower source list,
in the SAME order. The full lower Code and its terminal numerical label
maps are recovered; fresh classes are derived to remain untouched. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles
open InitialWrapHermite CompressedLiftGram FiniteCollision
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {B Z : Type} [Fintype B] {n k : ℕ}

noncomputable def cleanRetainedSourceRowPairs (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (e : Fin n) (f : Fin k) :=
  (sourceRowForbiddenAt σ (setLengths L b c n k)).map (fun z=>
    (cleanOldRow σ L b c hbc e f z.1,cleanOldRow σ L b c hbc e f z.2))

noncomputable def cleanRetainedSourceCirclePairs (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1)) :=
  (sourceCircleForbiddenAt σ (setLengths L b c n k)).map (fun z=>
    (cleanOldCircle σ L b c hbc p q z.1,cleanOldCircle σ L b c hbc p q z.2))

section Family
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (e : Fin n) (f : Fin k)
  (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) e f side P)
  (next : B→ B)
local notation "D"=>MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c
local notation "lo"=>setLengths L b c n k
local notation "up"=>setLengths L b c (n+1) (k+1)
local notation "p"=>StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q"=>StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀"=>MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n k P
local notation "Q"=>MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert D p q side π P)
local notation "Rlo"=>MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) lo P₀
local notation "Rup"=>MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) up Q
local notation "Clo"=>circleSetoidAt σ κ lo next P₀
local notation "Cup"=>circleSetoidAt σ κ up next Q
local notation "ER"=>insertedRowQuotientEquiv σ κ L b c hbc e f side π P hP
local notation "EC"=>insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P

theorem cleanRetainedSourceRowPairs_match :
    List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding ER))
      (sourceRowForbiddenAt σ lo) (cleanRetainedSourceRowPairs σ L b c hbc e f):=by
  unfold cleanRetainedSourceRowPairs
  induction sourceRowForbiddenAt σ lo with
  | nil=>exact .nil
  | cons z zs ih=>
    refine .cons ⟨?_,?_⟩ ih
    · change (ER).symm (.inl (Quotient.mk _ z.1))=Quotient.mk _ (cleanOldRow σ L b c hbc e f z.1)
      apply (ER).injective
      rw [Equiv.apply_symm_apply,insertedRowQuotientEquiv_old]
    · change (ER).symm (.inl (Quotient.mk _ z.2))=Quotient.mk _ (cleanOldRow σ L b c hbc e f z.2)
      apply (ER).injective
      rw [Equiv.apply_symm_apply,insertedRowQuotientEquiv_old]

theorem cleanRetainedSourceCirclePairs_match :
    List.Forall₂ (embeddedEndpointsMatch (oldQuotientEmbedding EC))
      (sourceCircleForbiddenAt σ lo) (cleanRetainedSourceCirclePairs σ L b c hbc p q):=by
  unfold cleanRetainedSourceCirclePairs
  induction sourceCircleForbiddenAt σ lo with
  | nil=>exact .nil
  | cons z zs ih=>
    refine .cons ⟨?_,?_⟩ ih
    · change (EC).symm (.inl (Quotient.mk _ z.1))=Quotient.mk _ (cleanOldCircle σ L b c hbc p q z.1)
      apply (EC).injective
      rw [Equiv.apply_symm_apply,insertedCircleQuotientEquiv_old]
    · change (EC).symm (.inl (Quotient.mk _ z.2))=Quotient.mk _ (cleanOldCircle σ L b c hbc p q z.2)
      apply (EC).injective
      rw [Equiv.apply_symm_apply,insertedCircleQuotientEquiv_old]

noncomputable def cleanSourceRowCodeFamily :=
  oldFreshCodeFamily ER (cleanRetainedSourceRowPairs_match σ κ L b c hbc e f side π P hP)
noncomputable def cleanSourceCircleCodeFamily :=
  oldFreshCodeFamily EC (cleanRetainedSourceCirclePairs_match σ κ L b c hbc e f side π P next)

local notation "FR"=>cleanSourceRowCodeFamily σ κ L b c hbc e f side π P hP
local notation "FC"=>cleanSourceCircleCodeFamily σ κ L b c hbc e f side π P next

theorem cleanSourceRowCodeFamily_rank
    (rc : Code _ Rlo (sourceRowForbiddenAt σ lo)) : rank ((FR).equiv rc)=rank rc:=
  (FR).rank_eq rc

theorem cleanSourceCircleCodeFamily_rank
    (cc : Code _ Clo (sourceCircleForbiddenAt σ lo)) : rank ((FC).equiv cc)=rank cc:=
  (FC).rank_eq cc

noncomputable def cleanSourceRowTerminalLabelsEquiv
    (rc : Code _ Rlo (sourceRowForbiddenAt σ lo)) (Z : Type) :
    (Quotient (terminal ((FR).equiv rc))→ Z)≃(Quotient (terminal rc)→ Z)×(Fin 1→ Z):=
  oldFreshTerminalLabelsEquiv ER
    (cleanRetainedSourceRowPairs_match σ κ L b c hbc e f side π P hP) rc Z

noncomputable def cleanSourceCircleTerminalLabelsEquiv
    (cc : Code _ Clo (sourceCircleForbiddenAt σ lo)) (Z : Type) :
    (Quotient (terminal ((FC).equiv cc))→ Z)≃(Quotient (terminal cc)→ Z)×(Fin 2→ Z):=
  oldFreshTerminalLabelsEquiv EC
    (cleanRetainedSourceCirclePairs_match σ κ L b c hbc e f side π P next) cc Z

theorem cleanSourceRowTerminalLabels_old
    (rc : Code _ Rlo (sourceRowForbiddenAt σ lo)) (F : Quotient (terminal ((FR).equiv rc))→ Z)
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) lo) :
    (cleanSourceRowTerminalLabelsEquiv σ κ L b c hbc e f side π P hP rc Z F).1
        (classMap rc (Quotient.mk _ x))=
      F (classMap ((FR).equiv rc) (Quotient.mk _ (cleanOldRow σ L b c hbc e f x))):=by
  have hh:=oldFreshTerminalLabelsEquiv_old ER
    (cleanRetainedSourceRowPairs_match σ κ L b c hbc e f side π P hP) rc F (Quotient.mk _ x)
  have he : (ER).symm (.inl (Quotient.mk _ x))=
      Quotient.mk _ (cleanOldRow σ L b c hbc e f x):=by
    apply (ER).injective
    rw [Equiv.apply_symm_apply,insertedRowQuotientEquiv_old]
  exact hh.trans (congrArg (fun z=>F (classMap ((FR).equiv rc) z)) he)

theorem cleanSourceRowTerminalLabels_fresh
    (rc : Code _ Rlo (sourceRowForbiddenAt σ lo)) (F : Quotient (terminal ((FR).equiv rc))→ Z)
    (j : Fin 2) :
    (cleanSourceRowTerminalLabelsEquiv σ κ L b c hbc e f side π P hP rc Z F).2 0=
      F (classMap ((FR).equiv rc) (Quotient.mk _ (cleanFreshRow σ L b c hbc e f j))):=by
  have hh:=oldFreshTerminalLabelsEquiv_fresh ER
    (cleanRetainedSourceRowPairs_match σ κ L b c hbc e f side π P hP) rc F (0 : Fin 1)
  have he : (ER).symm (.inr 0)=Quotient.mk _ (cleanFreshRow σ L b c hbc e f j):=by
    apply (ER).injective
    rw [Equiv.apply_symm_apply,insertedRowQuotientEquiv_fresh]
  exact hh.trans (congrArg (fun z=>F (classMap ((FR).equiv rc) z)) he)

theorem cleanSourceCircleTerminalLabels_old
    (cc : Code _ Clo (sourceCircleForbiddenAt σ lo)) (F : Quotient (terminal ((FC).equiv cc))→ Z)
    (x : CircleAt σ lo) :
    (cleanSourceCircleTerminalLabelsEquiv σ κ L b c hbc e f side π P next cc Z F).1
        (classMap cc (Quotient.mk _ x))=
      F (classMap ((FC).equiv cc) (Quotient.mk _ (cleanOldCircle σ L b c hbc p q x))):=by
  have hh:=oldFreshTerminalLabelsEquiv_old EC
    (cleanRetainedSourceCirclePairs_match σ κ L b c hbc e f side π P next) cc F (Quotient.mk _ x)
  have he : (EC).symm (.inl (Quotient.mk _ x))=
      Quotient.mk _ (cleanOldCircle σ L b c hbc p q x):=by
    apply (EC).injective
    rw [Equiv.apply_symm_apply,insertedCircleQuotientEquiv_old]
  exact hh.trans (congrArg (fun z=>F (classMap ((FC).equiv cc) z)) he)

theorem cleanSourceCircleTerminalLabels_fresh
    (cc : Code _ Clo (sourceCircleForbiddenAt σ lo)) (F : Quotient (terminal ((FC).equiv cc))→ Z)
    (j u : Fin 2) :
    (cleanSourceCircleTerminalLabelsEquiv σ κ L b c hbc e f side π P next cc Z F).2
        (gramCorePathNewCoordinateLabel π (j,u))=
      F (classMap ((FC).equiv cc) (Quotient.mk _ (cleanFreshCircle σ L b c hbc p q j u))):=by
  have hh:=oldFreshTerminalLabelsEquiv_fresh EC
    (cleanRetainedSourceCirclePairs_match σ κ L b c hbc e f side π P next) cc F
      (gramCorePathNewCoordinateLabel π (j,u))
  have he : (EC).symm (.inr (gramCorePathNewCoordinateLabel π (j,u)))=
      Quotient.mk _ (cleanFreshCircle σ L b c hbc p q j u):=by
    apply (EC).injective
    rw [Equiv.apply_symm_apply,insertedCircleQuotientEquiv_fresh]
  exact hh.trans (congrArg (fun z=>F (classMap ((FC).equiv cc) z)) he)

end Family
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles

end

/-! ## `ordered_source_pairs` -/

section

/-! The actual ordered source list is a retained lower prefix followed
by exactly the fresh-to-old exclusions within each ORIGINAL source
copy. Fresh source coordinate ports are handled by the actual compact
properness kernel, rather than a contracted source-injection premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles
open InitialWrapHermite CompressedLiftGram FiniteCollision
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left)
variable {B Z : Type} [Fintype B] {n k : ℕ}

abbrev CleanExternalSourceRowIndex (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (n k : ℕ):=
  Σa : B,{z : MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLengths L b c n k)×Fin 2 //
    sourceRowCopyAt σ (setLengths L b c n k) z.1=some a∧
    sourceWalkCopy (if z.2=0 then b else c)=some a}
abbrev CleanExternalSourceCircleIndex (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (n k : ℕ):=
  Σa : B,{z : CircleAt σ (setLengths L b c n k)×(Fin 2×Fin 2) //
    sourceCircleCopyAt σ (setLengths L b c n k) z.1=some a∧
    sourceWalkCopy (if z.2.1=0 then b else c)=some a}

noncomputable def cleanExternalSourceRowPairs (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (e : Fin n) (f : Fin k):=
  indexedEdges (fun z : CleanExternalSourceRowIndex σ L b c n k=>
    (cleanOldRow σ L b c hbc e f z.2.val.1,cleanFreshRow σ L b c hbc e f z.2.val.2))
noncomputable def cleanExternalSourceCirclePairs (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1)):=
  indexedEdges (fun z : CleanExternalSourceCircleIndex σ L b c n k=>
    (cleanOldCircle σ L b c hbc p q z.2.val.1,
      cleanFreshCircle σ L b c hbc p q z.2.val.2.1 z.2.val.2.2))

noncomputable abbrev cleanOrderedSourceRowPairs (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (e : Fin n) (f : Fin k):=
  cleanRetainedSourceRowPairs σ L b c hbc e f++cleanExternalSourceRowPairs σ L b c hbc e f
noncomputable abbrev cleanOrderedSourceCirclePairs (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1)):=
  cleanRetainedSourceCirclePairs σ L b c hbc p q++cleanExternalSourceCirclePairs σ L b c hbc p q

private theorem avoids_append_source {A V : Type*} (r : Setoid A) (es fs : List (A×A))
    (f : Quotient r→ V) : Avoids r (es++fs) f↔Avoids r es f∧Avoids r fs f:=by
  constructor
  · intro h
    exact ⟨fun z hz=>h z (List.mem_append.mpr (.inl hz)),
      fun z hz=>h z (List.mem_append.mpr (.inr hz))⟩
  · rintro ⟨he,hf⟩ z hz
    exact (List.mem_append.mp hz).elim (he z) (hf z)

private theorem exists_source_index_of_mem {A I : Type*} [Fintype I]
    (ends : I→ A×A) (z : A×A) (hz : z∈indexedEdges ends) : ∃i,ends i=z:=by
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hz
  exact ⟨(Fintype.equivFin I).symm i,hi⟩

section Ordered
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (e : Fin n) (f : Fin k)
  (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) e f side P)
  (next : B→ B)
local notation "D"=>MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c
local notation "lo"=>setLengths L b c n k
local notation "up"=>setLengths L b c (n+1) (k+1)
local notation "p"=>StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q"=>StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀"=>MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n k P
local notation "Q"=>MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc (n+1) (k+1)
  (StationaryTwoWalkSource.rawInsert D p q side π P)
local notation "Rlo"=>MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) lo P₀
local notation "Rup"=>MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) up Q
local notation "Clo"=>circleSetoidAt σ κ lo next P₀
local notation "Cup"=>circleSetoidAt σ κ up next Q

theorem cleanExternalSourceRowPairs_endpoint_chart
    (z : MultiWalkSource.Row (SourceRows σ) (B⊕B) up×MultiWalkSource.Row (SourceRows σ) (B⊕B) up)
    (hz : z∈cleanExternalSourceRowPairs σ L b c hbc e f) :
    ∃v : Quotient Rlo,∃j : Fin 1,
      insertedRowQuotientEquiv σ κ L b c hbc e f side π P hP (Quotient.mk _ z.1)=.inl v∧
      insertedRowQuotientEquiv σ κ L b c hbc e f side π P hP (Quotient.mk _ z.2)=.inr j:=by
  unfold cleanExternalSourceRowPairs at hz
  obtain ⟨w,rfl⟩:=exists_source_index_of_mem _ _ hz
  exact ⟨Quotient.mk _ w.2.val.1,0,
    insertedRowQuotientEquiv_old σ κ L b c hbc e f side π P hP w.2.val.1,
    insertedRowQuotientEquiv_fresh σ κ L b c hbc e f side π P hP w.2.val.2⟩

theorem cleanExternalSourceCirclePairs_endpoint_chart
    (z : CircleAt σ up×CircleAt σ up)
    (hz : z∈cleanExternalSourceCirclePairs σ L b c hbc p q) :
    ∃v : Quotient Clo,∃j : Fin 2,
      insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P (Quotient.mk _ z.1)=.inl v∧
      insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P (Quotient.mk _ z.2)=.inr j:=by
  unfold cleanExternalSourceCirclePairs at hz
  obtain ⟨w,rfl⟩:=exists_source_index_of_mem _ _ hz
  exact ⟨Quotient.mk _ w.2.val.1,gramCorePathNewCoordinateLabel π w.2.val.2,
    insertedCircleQuotientEquiv_old σ κ L b c hbc next p q side π P w.2.val.1,
    insertedCircleQuotientEquiv_fresh σ κ L b c hbc next p q side π P w.2.val.2.1 w.2.val.2.2⟩

theorem cleanRetainedSourceRowPairs_avoids_iff (F : Quotient Rup→ Z) :
    Avoids Rup (cleanRetainedSourceRowPairs σ L b c hbc e f) F↔
      SourceRowLabelsInjectiveAt σ κ lo P₀ (cleanSourceOldRowLabels σ κ L b c hbc e f side π P hP F):=by
  rw [←sourceRowForbiddenAt_avoids_iff]
  constructor
  · intro h z hz
    have hh:=h _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    change F (Quotient.mk _ (cleanOldRow σ L b c hbc e f z.1))≠
      F (Quotient.mk _ (cleanOldRow σ L b c hbc e f z.2)) at hh
    rwa [cleanSourceOldRowLabels_eval σ κ L b c hbc e f side π P hP F,
      cleanSourceOldRowLabels_eval σ κ L b c hbc e f side π P hP F] at hh
  · intro h z hz
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
    change F (Quotient.mk _ (cleanOldRow σ L b c hbc e f w.1))≠
      F (Quotient.mk _ (cleanOldRow σ L b c hbc e f w.2))
    rw [cleanSourceOldRowLabels_eval σ κ L b c hbc e f side π P hP F,
      cleanSourceOldRowLabels_eval σ κ L b c hbc e f side π P hP F]
    exact h w hw

theorem cleanRetainedSourceCirclePairs_avoids_iff (F : Quotient Cup→ Z) :
    Avoids Cup (cleanRetainedSourceCirclePairs σ L b c hbc p q) F↔
      SourceCircleLabelsInjectiveAt σ κ lo next P₀ (cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next F):=by
  rw [←sourceCircleForbiddenAt_avoids_iff]
  constructor
  · intro h z hz
    have hh:=h _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    change F (Quotient.mk _ (cleanOldCircle σ L b c hbc p q z.1))≠
      F (Quotient.mk _ (cleanOldCircle σ L b c hbc p q z.2)) at hh
    rwa [cleanSourceOldCircleLabels_eval σ κ L b c hbc e f side π P next F,
      cleanSourceOldCircleLabels_eval σ κ L b c hbc e f side π P next F] at hh
  · intro h z hz
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
    change F (Quotient.mk _ (cleanOldCircle σ L b c hbc p q w.1))≠
      F (Quotient.mk _ (cleanOldCircle σ L b c hbc p q w.2))
    rw [cleanSourceOldCircleLabels_eval σ κ L b c hbc e f side π P next F,
      cleanSourceOldCircleLabels_eval σ κ L b c hbc e f side π P next F]
    exact h w hw

theorem cleanExternalSourceRowPairs_avoids_iff (F : Quotient Rup→ Z) :
    Avoids Rup (cleanExternalSourceRowPairs σ L b c hbc e f) F↔
      CleanSourceExternalRows σ κ L b c hbc e f side π P hP F:=by
  rw [cleanExternalSourceRowPairs,avoids_indexedEdges_iff]
  constructor
  · intro h a x j hx hj
    have hh:=h ⟨a,⟨(x,j),hx,hj⟩⟩
    change F (Quotient.mk _ (cleanOldRow σ L b c hbc e f x))≠
      F (Quotient.mk _ (cleanFreshRow σ L b c hbc e f j)) at hh
    rwa [cleanSourceOldRowLabels_eval σ κ L b c hbc e f side π P hP F,
      cleanSourceFreshRowLabel_eval σ κ L b c hbc e f side π P hP F] at hh
  · intro h z
    rcases z with ⟨a,⟨⟨x,j⟩,hx,hj⟩⟩
    change F (Quotient.mk _ (cleanOldRow σ L b c hbc e f x))≠
      F (Quotient.mk _ (cleanFreshRow σ L b c hbc e f j))
    rw [cleanSourceOldRowLabels_eval σ κ L b c hbc e f side π P hP F,
      cleanSourceFreshRowLabel_eval σ κ L b c hbc e f side π P hP F]
    exact h a x j hx hj

theorem cleanExternalSourceCirclePairs_avoids_iff (F : Quotient Cup→ Z) :
    Avoids Cup (cleanExternalSourceCirclePairs σ L b c hbc p q) F↔
      CleanSourceExternalCircles σ κ L b c hbc e f side π P next F:=by
  rw [cleanExternalSourceCirclePairs,avoids_indexedEdges_iff]
  constructor
  · intro h a x z hx hz
    have hh:=h ⟨a,⟨(x,z),hx,hz⟩⟩
    change F (Quotient.mk _ (cleanOldCircle σ L b c hbc p q x))≠
      F (Quotient.mk _ (cleanFreshCircle σ L b c hbc p q z.1 z.2)) at hh
    rwa [cleanSourceOldCircleLabels_eval σ κ L b c hbc e f side π P next F,
      cleanSourceFreshCircleLabels_eval σ κ L b c hbc e f side π P next F] at hh
  · intro h z
    rcases z with ⟨a,⟨⟨x,z⟩,hx,hz⟩⟩
    change F (Quotient.mk _ (cleanOldCircle σ L b c hbc p q x))≠
      F (Quotient.mk _ (cleanFreshCircle σ L b c hbc p q z.1 z.2))
    rw [cleanSourceOldCircleLabels_eval σ κ L b c hbc e f side π P next F,
      cleanSourceFreshCircleLabels_eval σ κ L b c hbc e f side π P next F]
    exact h a x z hx hz

include hP in
theorem cleanOrderedSourceRowPairs_avoids_iff (F : Quotient Rup→ Z) :
    Avoids Rup (cleanOrderedSourceRowPairs σ L b c hbc e f) F↔SourceRowLabelsInjectiveAt σ κ up Q F:=by
  rw [avoids_append_source,
    cleanRetainedSourceRowPairs_avoids_iff σ κ L b c hbc e f side π P hP F,
    cleanExternalSourceRowPairs_avoids_iff σ κ L b c hbc e f side π P hP F]
  exact (clean_source_row_numeric_split σ κ L b c hbc e f side π P hP F).symm

theorem cleanOrderedSourceCirclePairs_avoids_iff (F : Quotient Cup→ Z)
    (hfresh : Function.Injective (cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F)) :
    Avoids Cup (cleanOrderedSourceCirclePairs σ L b c hbc p q) F↔SourceCircleLabelsInjectiveAt σ κ up next Q F:=by
  rw [avoids_append_source,
    cleanRetainedSourceCirclePairs_avoids_iff σ κ L b c hbc e f side π P next F,
    cleanExternalSourceCirclePairs_avoids_iff σ κ L b c hbc e f side π P next F]
  exact (clean_source_circle_numeric_split σ κ L b c hbc e f side π P next F hfresh).symm

omit [Fintype B] in
/-- The actual fresh Gram edge supplies two unequal coordinate labels.
No numerical injection of the contracted source is supplied. -/
theorem cleanSourceFreshCircleLabels_injective_of_compactPortProper {d : ℕ}
    (F : Quotient Cup→ Fin d) (h : CompactPortProperAt σ κ up next Q F) :
    Function.Injective (cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F):=by
  let pe : Fin (up b):=⟨(p).val,by
    simpa only [setLengths_left L b c hbc (n+1) (k+1)] using (p).isLt⟩
  have hp:=h.2 b pe
  change F (Quotient.mk _ (cleanFreshCircle σ L b c hbc p q 0 0))≠
    F (Quotient.mk _ (cleanFreshCircle σ L b c hbc p q 0 1)) at hp
  have h0:=cleanSourceFreshCircleLabels_eval σ κ L b c hbc e f side π P next F 0 0
  have h1:=cleanSourceFreshCircleLabels_eval σ κ L b c hbc e f side π P next F 0 1
  change F (Quotient.mk _ (cleanFreshCircle σ L b c hbc p q 0 0))=
    cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F 0 at h0
  change F (Quotient.mk _ (cleanFreshCircle σ L b c hbc p q 0 1))=
    cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F 1 at h1
  have hn : cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F 0≠
      cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next F 1:=by
    intro he
    exact hp (h0.trans (he.trans h1.symm))
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all

include hP in
theorem clean_source_ordered_domain_iff {d m : ℕ}
    (FR : Quotient Rup→ Fin m) (FC : Quotient Cup→ Fin d) :
    (SourceRowLabelsInjectiveAt σ κ up Q FR∧SourceCircleLabelsInjectiveAt σ κ up next Q FC∧
      CompactPortProperAt σ κ up next Q FC)↔
    (Avoids Rup (cleanOrderedSourceRowPairs σ L b c hbc e f) FR∧
      Avoids Cup (cleanOrderedSourceCirclePairs σ L b c hbc p q) FC∧
      CompactPortProperAt σ κ up next Q FC):=by
  constructor
  · rintro ⟨hr,hc,hp⟩
    exact ⟨(cleanOrderedSourceRowPairs_avoids_iff σ κ L b c hbc e f side π P hP FR).mpr hr,
      (cleanOrderedSourceCirclePairs_avoids_iff σ κ L b c hbc e f side π P next FC
        (cleanSourceFreshCircleLabels_injective_of_compactPortProper σ κ L b c hbc e f side π P next FC hp)).mpr hc,hp⟩
  · rintro ⟨hr,hc,hp⟩
    exact ⟨(cleanOrderedSourceRowPairs_avoids_iff σ κ L b c hbc e f side π P hP FR).mp hr,
      (cleanOrderedSourceCirclePairs_avoids_iff σ κ L b c hbc e f side π P next FC
        (cleanSourceFreshCircleLabels_injective_of_compactPortProper σ κ L b c hbc e f side π P next FC hp)).mp hc,hp⟩

include hP in
/-- The identity holds for every signed numerical kernel value w.
Original constraints and same numerical labels remain inside it. -/
theorem clean_source_ordered_indicator {d m : ℕ}
    (FR : Quotient Rup→ Fin m) (FC : Quotient Cup→ Fin d) (w : ℝ) :
    (if SourceRowLabelsInjectiveAt σ κ up Q FR∧SourceCircleLabelsInjectiveAt σ κ up next Q FC∧
        CompactPortProperAt σ κ up next Q FC then w else 0)=
      if Avoids Rup (cleanOrderedSourceRowPairs σ L b c hbc e f) FR∧
        Avoids Cup (cleanOrderedSourceCirclePairs σ L b c hbc p q) FC∧
        CompactPortProperAt σ κ up next Q FC then w else 0:=by
  simp only [clean_source_ordered_domain_iff σ κ L b c hbc e f side π P hP next FR FC]

end Ordered
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles

end
