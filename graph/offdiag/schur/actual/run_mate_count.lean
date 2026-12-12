import graph.offdiag.schur.barecycle_physical_pointing

/-! # Actual seeded normal-run mate data has the original2^N alphabet

Numerical source embeddings, free labels and projected-root coordinates
may all vary. The record below requires their genuine two-fibers and an
actual entering Wick edge. Only the realized ORIGINAL mate vector is
counted. The proved rooted ladder map is a faithful code for that vector;
no target-matching or normal-decoder hypothesis is supplied.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload
open VerticalRootPairGramWick (literalStemRunRow literalStemRunCircle normalFiberPartner normalFiberPartner_spec)
variable {I : Type*} [Fintype I]

abbrev SourceRunMateVector (σ : I→ FramedShape) (r l : I→ℕ) (b : I)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1):=
  ∀a : Fin (n+1),VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget a)→
    GlobalSlots (sectorDegree (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun _=>0))

/-- Every datum in this realization is literal numerical or original Wick
information. Normality and the entering edge are actual properties. -/
structure SeededNormalRunRealization (σ : I→ FramedShape) (r l : I→ℕ) (d m : ℕ) (b : I)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1)
    (u0 : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget ⟨0,by omega⟩))
    (z0 : GlobalSlots (sectorDegree (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun _=>0))) where
  sourceRows : ∀j,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r j).squares ↪ Fin m
  sourceCircles : ∀j,Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r j).interior+2)↪Fin d
  walkRows : ∀j,Fin (l j+1)→ Fin m
  gramCircles : ∀j,Fin (l j)→ Fin d×Fin d
  rootCircle : I→ Fin d
  gram_distinct : ∀j e,(gramCircles j e).1≠(gramCircles j e).2
  pairing : SchurSourceProductPairing (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l sourceRows sourceCircles walkRows gramCircles
    (fun j=>(0,rootCircle j))
  rows_four : ∀j (q : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r j).squares),
    ∑c : Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r j).interior+2),(EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r j).edge q c=4
  row_normal : ∀a : Fin (n+1),Nat.card {Y : Row (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l //
    rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l sourceRows walkRows Y=
      sourceRows b (literalStemRunRow σ r b offset n hbudget a)}=2
  row_unprotected : ∀a : Fin (n+1),sourceRows b (literalStemRunRow σ r b offset n hbudget a)
    ∉protectedSourceSampleLabels σ r l sourceRows walkRows
  circle_normal : ∀c : Fin (2*(n+1)+2),Nat.card {t : Circle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l //
    circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l sourceCircles gramCircles (fun j=>(0,rootCircle j)) t=
      sourceCircles b (literalStemRunCircle σ r b offset n hbudget c)}=2
  circle_boundary_cut : ∀(c : Fin (2*(n+1)+2))(j : I)(u : Fin 2),
    sourceCircles b (literalStemRunCircle σ r b offset n hbudget c)≠
      sourceCircles j ⟨u.val,by have hu:=u.isLt;omega⟩
  seed : pairing.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun j=>(0,rootCircle j)) b
    (literalStemRunRow σ r b offset n hbudget ⟨0,by omega⟩) u0)=z0

def SeededNormalRunRealization.mates
    {σ : I→ FramedShape} {r l : I→ℕ} {d m : ℕ} {b : I} {offset n : ℕ}
    {hbudget : offset+(n+1)≤ r b+1}
    {u0 : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget ⟨0,by omega⟩)}
    {z0 : GlobalSlots (sectorDegree (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun _=>0))}
    (X : SeededNormalRunRealization σ r l d m b offset n hbudget u0 z0) :
    SourceRunMateVector σ r l b offset n hbudget:=
  fun a u=>X.pairing.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun j=>(0,X.rootCircle j)) b
    (literalStemRunRow σ r b offset n hbudget a) u)

abbrev ActualSeededNormalRunMateData (σ : I→ FramedShape) (r l : I→ℕ) (d m : ℕ) (b : I)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1)
    (u0 : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget ⟨0,by omega⟩))
    (z0 : GlobalSlots (sectorDegree (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun _=>0))):=
  {M : SourceRunMateVector σ r l b offset n hbudget //
    ∃X : SeededNormalRunRealization σ r l d m b offset n hbudget u0 z0,X.mates=M}

omit [Fintype I] in
/-- The full source row chart lies in the literal run circle chart,
including both end pairs. No selected-support premise is needed. -/
theorem literal_source_run_slot_circle_covers (σ : I→ FramedShape) (r : I→ℕ)
    (b : I) (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin (n+1))
    (u : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget a)) :
    ∃c : Fin (2*(n+1)+2),literalStemRunCircle σ r b offset n hbudget c=u.1:=by
  let av : Fin (r b+1):=⟨offset+a.val,by have ha:=a.isLt;omega⟩
  obtain ⟨v,hv⟩:=(VerticalRootPairGramWick.backboneSourceSlotsEquiv (σ b) (r b) av).surjective u
  let c : Fin (2*(n+1)+2):=⟨2*a.val+v.val,by have ha:=a.isLt;have hv:=v.isLt;omega⟩
  refine ⟨c,?_⟩
  apply Fin.ext
  have hh:=congrArg (fun z : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget a)=>z.1.val) hv
  change 2*(offset+a.val)+v.val=u.1.val at hh
  change 2*offset+(2*a.val+v.val)=u.1.val
  omega

section Count
variable (σ : I→ FramedShape) (r l : I→ℕ) (d m : ℕ) (b : I)
  (offset n : ℕ) (hN : 2≤ n+1) (hbudget : offset+(n+1)≤ r b+1)
  (u0 : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget ⟨0,by omega⟩))
  (hu0 : u0.1=literalStemRunCircle σ r b offset n hbudget ⟨0,by omega⟩)
  (T : I⊕I) (a0 : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T)) (c0 : Fin (2*EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T+2))
  (z0 : GlobalSlots (sectorDegree (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun _=>0)))
  (hzr : factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z0.1=stemReceiverPhysical σ r l (receiverLadderRow r l T a0))
  (hzc : factorCircle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z0.1=receiverLadderCircle σ r l T c0)

include hu0 hzr hzc

theorem actualSeededNormalRunMateData_card_le :
    Nat.card (ActualSeededNormalRunMateData σ r l d m b offset n hbudget u0 z0)≤2^(n+1):=by
  have hcode (M : ActualSeededNormalRunMateData σ r l d m b offset n hbudget u0 z0) :
      ∃e : RootedLadderMaps (n+1) (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T) hN a0 c0,
        (∀a u,factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (M.val a u).1=
          stemReceiverPhysical σ r l (receiverLadderRow r l T (e.val.1 a))) ∧
        (∀a u (c : Fin (2*(n+1)+2)),literalStemRunCircle σ r b offset n hbudget c=u.1→
          factorCircle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (M.val a u).1=receiverLadderCircle σ r l T (e.val.2 c)):=by
    obtain ⟨X,hX⟩:=M.property
    obtain ⟨e,hR,hE,hW⟩:=exists_actual_seeded_normal_run_ladder σ r l X.sourceRows X.sourceCircles X.walkRows
      X.gramCircles (fun j=>(0,X.rootCircle j)) X.pairing X.rows_four b offset n hN hbudget
      X.row_normal X.row_unprotected X.circle_normal X.circle_boundary_cut u0 hu0 T a0 c0 z0 hzr hzc X.seed
    refine ⟨e,?_,?_⟩
    · intro a u
      rw [←hX]
      exact hW a u
    · intro a u c hc
      rw [←hX]
      have hp:=normalFiberPartner_spec
        (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l X.sourceCircles X.gramCircles (fun j=>(0,X.rootCircle j)))
        (.inl ⟨b,literalStemRunCircle σ r b offset n hbudget c⟩) (X.circle_normal c)
      have ht : TwoCircleFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l X.sourceCircles X.gramCircles (fun j=>(0,X.rootCircle j))
          (.inl ⟨b,u.1⟩) (receiverLadderCircle σ r l T (e.val.2 c)):=by
        rw [←hc,hE c]
        exact ⟨hp.1.symm,Ne.symm hp.2.1,hp.2.2⟩
      have hu2 : 2≤ u.1.val:=by
        rw [←hc]
        by_contra h
        have hv : (literalStemRunCircle σ r b offset n hbudget c).val<2:=by omega
        exact X.circle_boundary_cut c b ⟨_,hv⟩ rfl
      exact source_interior_circle_mate_of_twoFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l X.sourceRows X.sourceCircles X.walkRows
        X.gramCircles (fun j=>(0,X.rootCircle j)) X.pairing b
        (literalStemRunRow σ r b offset n hbudget a) u hu2 _ ht
  choose code hcode using hcode
  have hinj : Function.Injective code:=by
    intro M M' he
    apply Subtype.ext
    funext a u
    obtain ⟨c,hc⟩:=literal_source_run_slot_circle_covers σ r b offset n hbudget a u
    have hr':=(hcode M').1 a u
    have hc':=(hcode M').2 a u c hc
    rw [←he] at hr' hc'
    exact receiver_actual_slot_eq_of_row_circle σ r l (fun _=>0) T ((code M).val.1 a)
      (M.val a u) (M'.val a u) ((hcode M).1 a u) hr' (((hcode M).2 a u c hc).trans hc'.symm)
  exact (Nat.card_le_card_of_injective code hinj).trans
    (rootedLadderMaps_card_le (n+1) (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T) hN a0 c0)

/-- The actual original normal-row label factor γ/2 per row combines
with the proved realizable mate alphabet; no independent root factor occurs. -/
theorem actualSeededNormalRunMateData_mass_le {γ : ℝ} (hγ : 0≤γ) :
    (Nat.card (ActualSeededNormalRunMateData σ r l d m b offset n hbudget u0 z0) : ℝ)*(γ/2)^(n+1)
      ≤γ^(n+1):=by
  have hc : (Nat.card (ActualSeededNormalRunMateData σ r l d m b offset n hbudget u0 z0) : ℝ)≤(2 : ℝ)^(n+1):=by
    exact_mod_cast actualSeededNormalRunMateData_card_le σ r l d m b offset n hN hbudget u0 hu0 T a0 c0 z0 hzr hzc
  calc
    _≤(2 : ℝ)^(n+1)*(γ/2)^(n+1):=mul_le_mul_of_nonneg_right hc (pow_nonneg (by positivity) _)
    _=γ^(n+1):=by rw [←mul_pow];congr 1;ring

end Count
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
