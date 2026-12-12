import graph.vertical.root.pair.clean.ordered_source_pairs
import graph.vertical.root.pair.clean.compact_port_transport
import graph.finite.collision.untouched_append_mass_factor
import Mathlib.Data.Fintype.CardEmbedding

/-! Complete genuine untouched ORIGINAL-source collision families have
an exact local numerical factor. Every external sign and the arbitrary
COUPLED retained row/circle kernel are preserved before absolute values.
Only the internal fresh coordinate pair is required to be injective. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles
open InitialWrapHermite CompressedLiftGram FiniteCollision
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {B : Type} [Fintype B] {n k d m : ℕ}

private theorem clean_injective_pair_mass (d : ℕ) [DecidableEq (Fin 2)] :
    (∑g : Fin 2→ Fin d,if Function.Injective g then (1 : ℝ) else 0)=(d.descFactorial 2 : ℝ):=by
  let E : {g : Fin 2→ Fin d //Function.Injective g}≃(Fin 2↪Fin d):={
    toFun:=fun g=>⟨g.val,g.property⟩
    invFun:=fun g=>⟨g,g.injective⟩
    left_inv:=fun g=>by apply Subtype.ext;rfl
    right_inv:=fun g=>by apply Function.Embedding.ext;intro i;rfl }
  calc
    _=∑g : {g : Fin 2→ Fin d //Function.Injective g},(1 : ℝ):=by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter Function.Injective)
        (fun g=>by simp) (fun _=>(1 : ℝ))
    _=∑g : Fin 2↪Fin d,(1 : ℝ):=E.sum_comp (fun _=>(1 : ℝ))
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_embedding_eq,Fintype.card_fin,mul_one]

section Factor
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
local notation "extraR"=>cleanExternalSourceRowPairs σ L b c hbc e f
local notation "extraC"=>cleanExternalSourceCirclePairs σ L b c hbc p q
local notation "oldR"=>cleanSourceOldRowLabels σ κ L b c hbc e f side π P hP
local notation "oldC"=>cleanSourceOldCircleLabels σ κ L b c hbc e f side π P next

/-- Actual source-pair suffixes are mixed old/fresh in the true quotient. -/
theorem cleanExternalSourceRowPairs_mixed : ∀z∈extraR,MixedOldFresh ER z:=by
  intro z hz
  exact Or.inl (cleanExternalSourceRowPairs_endpoint_chart σ κ L b c hbc e f side π P hP z hz)

theorem cleanExternalSourceCirclePairs_mixed : ∀z∈extraC,MixedOldFresh EC z:=by
  intro z hz
  exact Or.inl (cleanExternalSourceCirclePairs_endpoint_chart σ κ L b c hbc e f side π P next z hz)

/-- Literal split of the actual compact properness/source-root kernel.
W may depend jointly and with arbitrary signs on BOTH old label maps. -/
theorem clean_source_circle_kernel_split
    (W : (Quotient Rlo→ Fin m)→(Quotient Clo→ Fin d)→ℝ) (FR : Quotient Rup→ Fin m) :
    (fun FC : Quotient Cup→ Fin d=>if CompactPortProperAt σ κ up next Q FC then
      W (oldR FR) (oldC FC) else 0)=
    oldFreshSplitKernel EC
      (fun FC=>if CompactPortProperAt σ κ lo next P₀ FC then W (oldR FR) FC else 0)
      (fun g : Fin 2→ Fin d=>if Function.Injective g then 1 else 0):=by
  funext FC
  have hp:=clean_compact_port_proper_iff σ κ L b c hbc e f side π P next FC
  change (if CompactPortProperAt σ κ up next Q FC then W (oldR FR) (oldC FC) else 0)=
    (if CompactPortProperAt σ κ lo next P₀ (oldC FC) then W (oldR FR) (oldC FC) else 0)*
      (if Function.Injective (cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next FC) then 1 else 0)
  by_cases hl : CompactPortProperAt σ κ lo next P₀ (oldC FC)
  · by_cases hf : Function.Injective (cleanSourceFreshCircleLabels σ κ L b c hbc e f side π P next FC)
    · simp only [ite_eq_left (hp.mpr ⟨hl,hf⟩),ite_eq_left hl,ite_eq_left hf,mul_one]
    · have hu : ¬CompactPortProperAt σ κ up next Q FC:=fun h=>hf (hp.mp h).2
      simp only [ite_eq_right hu,ite_eq_left hl,ite_eq_right hf,mul_zero]
  · have hu : ¬CompactPortProperAt σ κ up next Q FC:=fun h=>hl (hp.mp h).1
    simp only [ite_eq_right hu,ite_eq_right hl,zero_mul]

/-- COMPLETE upper row and circle codes on the real untouched domain
factor to the COMPLETE actual lower codes. Every code sign is summed
before abs. Original source injections are represented by the explicit
ordered source lists, not asserted of individual contracted labels. -/
theorem clean_untouched_source_signed_factor
    (W : (Quotient Rlo→ Fin m)→(Quotient Clo→ Fin d)→ℝ) :
    (∑rc : UntouchedFreshCode ER (cleanOrderedSourceRowPairs σ L b c hbc e f),
      signedTerm (fun FR=>
        ∑cc : UntouchedFreshCode EC (cleanOrderedSourceCirclePairs σ L b c hbc p q),
          signedTerm (fun FC=>if CompactPortProperAt σ κ up next Q FC then
            W (oldR FR) (oldC FC) else 0) cc.val) rc.val)=
      ((m : ℝ)*(d.descFactorial 2 : ℝ))*
        ∑rc : Code _ Rlo (sourceRowForbiddenAt σ lo),signedTerm (fun FR=>
          ∑cc : Code _ Clo (sourceCircleForbiddenAt σ lo),signedTerm
            (fun FC=>if CompactPortProperAt σ κ lo next P₀ FC then W FR FC else 0) cc) rc:=by
  let A (FR : Quotient Rup→ Fin m) : ℝ:=
    ∑cc : UntouchedFreshCode EC (cleanOrderedSourceCirclePairs σ L b c hbc p q),
      signedTerm (fun FC=>if CompactPortProperAt σ κ up next Q FC then W (oldR FR) (oldC FC) else 0) cc.val
  let oldMass (FR : Quotient Rlo→ Fin m) : ℝ:=
    ∑cc : Code _ Clo (sourceCircleForbiddenAt σ lo),signedTerm
      (fun FC=>if CompactPortProperAt σ κ lo next P₀ FC then W FR FC else 0) cc
  have hc (FR : Quotient Rup→ Fin m) : A FR=oldMass (oldR FR)*(d.descFactorial 2 : ℝ):=by
    dsimp only [A]
    rw [clean_source_circle_kernel_split σ κ L b c hbc e f side π P hP next W FR]
    have hh:=sum_signedTerm_untouchedAppend_eval
      (A:=CircleAt σ lo) (B:=CircleAt σ up) (r:=Clo) (s:=Cup)
      (J:=Fin 2) (C:=Fin d) EC
      (cleanRetainedSourceCirclePairs_match σ κ L b c hbc e f side π P next)
      extraC (cleanExternalSourceCirclePairs_mixed σ κ L b c hbc e f side π P next)
      (fun FC=>if CompactPortProperAt σ κ lo next P₀ FC then W (oldR FR) FC else 0)
      (fun g : Fin 2→ Fin d=>if Function.Injective g then 1 else 0)
      (d.descFactorial 2 : ℝ)
      (@clean_injective_pair_mass d (fun a b=>Classical.propDecidable (a=b)))
    refine Eq.trans ?_ (hh.trans ?_)
    · exact Finset.sum_congr (by ext cc; simp) (fun _ _ => rfl)
    · rfl
  have hrow : A=oldFreshSplitKernel ER oldMass (fun _ : Fin 1→ Fin m=>(d.descFactorial 2 : ℝ)):=by
    funext FR
    exact hc FR
  change (∑rc : UntouchedFreshCode ER (cleanOrderedSourceRowPairs σ L b c hbc e f),signedTerm A rc.val)=
    ((m : ℝ)*(d.descFactorial 2 : ℝ))*∑rc : Code _ Rlo (sourceRowForbiddenAt σ lo),signedTerm oldMass rc
  rw [hrow]
  have hh:=sum_signedTerm_untouchedAppend_eval_left
    (A:=MultiWalkSource.Row (SourceRows σ) (B⊕B) lo)
    (B:=MultiWalkSource.Row (SourceRows σ) (B⊕B) up)
    (r:=Rlo) (s:=Rup) (J:=Fin 1) (C:=Fin m) ER
    (cleanRetainedSourceRowPairs_match σ κ L b c hbc e f side π P hP)
    extraR (cleanExternalSourceRowPairs_mixed σ κ L b c hbc e f side π P hP) oldMass
    (fun _ : Fin 1→ Fin m=>(d.descFactorial 2 : ℝ))
    ((m : ℝ)*(d.descFactorial 2 : ℝ)) (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_one,nsmul_eq_mul])
  refine Eq.trans ?_ (hh.trans ?_)
  · exact Finset.sum_congr (by ext cc; simp) (fun _ _ => rfl)
  · rfl

end Factor
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles
