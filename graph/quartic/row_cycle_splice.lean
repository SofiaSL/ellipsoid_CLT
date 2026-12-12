import graph.quartic.paired_cover_code_injective
import graph.local_group_support_code
import Mathlib.Data.Vector.Basic
import graph.seeded_quartic_row_map_count

/-!
# Row cycle splice

This module collects the following parts, each in its own section:

- `paired_cover_code_budget`: Exact paired-bit and genuine component-seed budgets
- `paired_cover_count`: The paired original-slot cover count
- `row_cycle_splice`: Literal contraction of one entered row in a quartic mate cycle
-/

/-! ## `paired_cover_code_budget` -/

section

/-! # Exact paired-bit and genuine component-seed budgets

Bits are counted once for each two-row extension. Seeds are charged to a
new physical Q component, computed from the original circle matching.
No orientation or component-count word is supplied independently.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
variable {X R : Type*} [Fintype X] [Fintype R]
namespace QuarticPairedCoverData
variable (D : QuarticPairedCoverData X R)

 theorem exploreCode_bit_length (n : ℕ) (P : D.Pairing) (U : Finset R)
    (hB : D.badRows⊆U) (hUP : D.MateClosed P.val U) (hsize : (Finset.univ\U).card≤ n) :
    2*(D.exploreCode n P U).bits.length+U.card=Fintype.card R:=by
  classical
  induction n generalizing U with
  | zero=>
    have hfull : U=Finset.univ:=by
      apply Finset.eq_univ_of_forall
      intro r
      by_contra hr
      have hm : r∈Finset.univ\U:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hr⟩
      have hp:=Finset.card_pos.mpr ⟨r,hm⟩
      omega
    simp only [exploreCode_zero,PairedCoverCode.empty,List.length_nil,mul_zero,zero_add,hfull,Finset.card_univ]
  | succ n ih=>
    by_cases hU : U=Finset.univ
    · rw [hU,D.exploreCode_succ_full]
      simp only [PairedCoverCode.empty,List.length_nil,mul_zero,zero_add,Finset.card_univ]
    · let x:=D.enteringSlot U hB hU
      let V:=D.extendRows P U x
      have hx:=D.enteringSlot_not_visited U hB hU
      have hBV : D.badRows⊆V:=by
        intro r hr
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB hr))
      have hV : D.MateClosed P.val V:=D.extendRows_mateClosed P U hB hUP x hx
      have hcard : V.card=U.card+2:=D.extendRows_card P U hB hUP x hx
      have hpartU:=(Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U))
      have hpartV:=(Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V))
      have hsizeV : (Finset.univ\V).card≤ n:=by
        simp only [Finset.card_univ] at hpartU hpartV
        omega
      have ht:=ih V hBV hV hsizeV
      have hb:=congrArg (fun c : PairedCoverCode X=>c.bits.length)
        (D.exploreCode_succ_step n P U hB hU)
      change (D.exploreCode (n+1) P U).bits.length=(D.exploreCode n P V).bits.length+1 at hb
      omega

 theorem pairedCoverCode_bit_length (P : D.Pairing) :
    (D.pairedCoverCode P).bits.length=(Fintype.card R-D.badRows.card)/2:=by
  have hsize : (Finset.univ\D.badRows).card≤ Fintype.card R:=by
    have h:=Finset.card_le_card (Finset.sdiff_subset : Finset.univ\D.badRows⊆Finset.univ)
    simpa only [Finset.card_univ] using h
  have h:=D.exploreCode_bit_length (Fintype.card R) P D.badRows (Finset.Subset.refl _)
    (D.badRows_mateClosed P) hsize
  change 2*(D.pairedCoverCode P).bits.length+D.badRows.card=Fintype.card R at h
  omega

 theorem exploreCode_seed_budget (n : ℕ) (P : D.Pairing) (U : Finset R) (hB : D.badRows⊆U) :
    (D.exploreCode n P U).seeds.length+(visitedRowCircleComponents D.circle D.row U).card≤
      Nat.card (Quotient (MatchingFiber.imageSetoid D.circle D.row)):=by
  classical
  induction n generalizing U with
  | zero=>
    simpa only [exploreCode_zero,PairedCoverCode.empty,List.length_nil,zero_add] using
      visitedRowCircleComponents_card_le D.circle D.row U
  | succ n ih=>
    by_cases hU : U=Finset.univ
    · rw [hU,D.exploreCode_succ_full]
      simpa only [PairedCoverCode.empty,List.length_nil,zero_add] using
        visitedRowCircleComponents_card_le D.circle D.row (Finset.univ : Finset R)
    · let x:=D.enteringSlot U hB hU
      let V:=D.extendRows P U x
      have hUV : U⊆V:=by
        intro r hr
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)
      have hBV : D.badRows⊆V:=hB.trans hUV
      have ht:=ih V hBV
      have hmono : visitedRowCircleComponents D.circle D.row U⊆
          visitedRowCircleComponents D.circle D.row V:=Finset.image_mono _ hUV
      have hcard:=Finset.card_le_card hmono
      have hstep:=congrArg (fun c : PairedCoverCode X=>c.seeds.length)
        (D.exploreCode_succ_step n P U hB hU)
      by_cases hf : rowCircleFrontier D.circle D.row U=∅
      · have hn:=D.entering_new_component_of_no_frontier U hB hU hf
        have hm : Quotient.mk (MatchingFiber.imageSetoid D.circle D.row) (D.row x)∈
            visitedRowCircleComponents D.circle D.row V:=by
          exact Finset.mem_image.mpr ⟨D.row x,Finset.mem_insert_self _ _,rfl⟩
        have hsub : insert (Quotient.mk (MatchingFiber.imageSetoid D.circle D.row) (D.row x))
            (visitedRowCircleComponents D.circle D.row U)⊆
              visitedRowCircleComponents D.circle D.row V:=by
          intro q hq
          rcases Finset.mem_insert.mp hq with hq|hq
          · rw [hq]
            exact hm
          · exact hmono hq
        have hstrict:=Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hn] at hstrict
        simp only [ite_eq_left hf,List.length_cons] at hstep
        change (D.exploreCode (n+1) P U).seeds.length=(D.exploreCode n P V).seeds.length+1 at hstep
        omega
      · simp only [ite_eq_right hf] at hstep
        change (D.exploreCode (n+1) P U).seeds.length=(D.exploreCode n P V).seeds.length at hstep
        omega

 theorem pairedCoverCode_seed_length (P : D.Pairing) :
    (D.pairedCoverCode P).seeds.length≤
      Nat.card (Quotient (MatchingFiber.imageSetoid D.circle D.row)):=by
  have h:=D.exploreCode_seed_budget (Fintype.card R) P D.badRows (Finset.Subset.refl _)
  change (D.pairedCoverCode P).seeds.length+_≤_ at h
  omega

 theorem pairedCoverCode_seed_length_refined (P : D.Pairing) :
    (D.pairedCoverCode P).seeds.length≤
      Nat.card (Quotient (MatchingFiber.imageSetoid D.circle D.row))-
        (visitedRowCircleComponents D.circle D.row D.badRows).card:=by
  have h:=D.exploreCode_seed_budget (Fintype.card R) P D.badRows (Finset.Subset.refl _)
  change (D.pairedCoverCode P).seeds.length+_≤_ at h
  omega

end QuarticPairedCoverData
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `paired_cover_count` -/

section

/-! # The paired original-slot cover count

The actual involution injects into its computed component seeds and one
bit per true pair of good physical rows. Known bad-row mate data is fixed
in the literal input data. No global address is recorded per normal row.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
open OriginalEstimatesProof.LocalSupport
variable {X R : Type*} [Fintype X] [Fintype R]
namespace QuarticPairedCoverData
variable (D : QuarticPairedCoverData X R)

noncomputable def finiteCode (P : D.Pairing) :
    BoundedWord X (Nat.card (Quotient (MatchingFiber.imageSetoid D.circle D.row))-
      (visitedRowCircleComponents D.circle D.row D.badRows).card) ×
      List.Vector (Fin 2) ((Fintype.card R-D.badRows.card)/2):=
  (⟨(D.pairedCoverCode P).seeds,D.pairedCoverCode_seed_length_refined P⟩,
    ⟨(D.pairedCoverCode P).bits,D.pairedCoverCode_bit_length P⟩)

 theorem finiteCode_injective : Function.Injective D.finiteCode:=by
  intro P G h
  apply D.pairedCoverCode_injective
  apply PairedCoverCode.ext
  · exact congrArg (fun z=>z.1.val) h
  · exact congrArg (fun z=>z.2.val) h

 theorem pairing_card_le_refined :
    Nat.card D.Pairing≤
      (Nat.card X+1)^(Nat.card (Quotient (MatchingFiber.imageSetoid D.circle D.row))-
        (visitedRowCircleComponents D.circle D.row D.badRows).card)*
        2^((Fintype.card R-D.badRows.card)/2):=by
  let c:=Nat.card (Quotient (MatchingFiber.imageSetoid D.circle D.row))-
    (visitedRowCircleComponents D.circle D.row D.badRows).card
  let b:=(Fintype.card R-D.badRows.card)/2
  have h:=Nat.card_le_card_of_injective D.finiteCode D.finiteCode_injective
  have hv : Nat.card (List.Vector (Fin 2) b)=2^b:=by
    rw [Nat.card_congr (Equiv.vectorEquivFin (Fin 2) b),Nat.card_fun,Nat.card_fin,Nat.card_fin]
  change Nat.card D.Pairing≤(Nat.card X+1)^c*2^b
  calc
    Nat.card D.Pairing≤ Nat.card (BoundedWord X c)*Nat.card (List.Vector (Fin 2) b):=by
      simpa only [Nat.card_prod] using h
    _≤(Nat.card X+1)^c*Nat.card (List.Vector (Fin 2) b):=
      Nat.mul_le_mul_right _ (boundedWord_card_le X c)
    _=(Nat.card X+1)^c*2^b:=by rw [hv]

 theorem pairing_card_le :
    Nat.card D.Pairing≤
      (Nat.card X+1)^(Nat.card (Quotient (MatchingFiber.imageSetoid D.circle D.row)))*
        2^((Fintype.card R-D.badRows.card)/2):=by
  exact D.pairing_card_le_refined.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega : 0< Nat.card X+1) (Nat.sub_le _ _)))

 theorem pairing_card_le_of_initial_components
    (h : (visitedRowCircleComponents D.circle D.row D.badRows).card=
      Nat.card (Quotient (MatchingFiber.imageSetoid D.circle D.row))) :
    Nat.card D.Pairing≤2^((Fintype.card R-D.badRows.card)/2):=by
  have hc:=D.pairing_card_le_refined
  simpa only [h,Nat.sub_self,pow_zero,one_mul] using hc

end QuarticPairedCoverData
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `row_cycle_splice` -/

section

/-! # Literal contraction of one entered row in a quartic mate cycle

An entire angular pair is swapped with the known entering pair. The
conjugated matching isolates the visited quartic row and joins its two
outside neighbors. The original matching is recovered by the SAME swap;
there is no chosen residual matching or whole-row-transport premise.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
namespace QuarticCycle
variable {R : Type*}

abbrev Slot (R : Type*) := (R×Fin 2)×Fin 2
abbrev Pairing (R : Type*) := Wick.Pairing (id : Slot R→ Slot R)

def flip (z : Slot R) : Slot R:=(z.1,z.2.rev)

 theorem flip_involutive : Function.Involutive (@flip R):=by
  rintro ⟨a,u⟩
  fin_cases u <;> rfl

noncomputable def angleSwap (a b : R×Fin 2) : Equiv.Perm (Slot R):=
  Equiv.prodCongr (Equiv.swap a b) (Equiv.refl (Fin 2))

 theorem angleSwap_involutive (a b : R×Fin 2) : Function.Involutive (angleSwap a b):=by
  rintro ⟨c,u⟩
  change (Equiv.swap a b (Equiv.swap a b c),u)=(c,u)
  rw [Equiv.swap_apply_self]

 theorem angleSwap_flip (a b : R×Fin 2) (z : Slot R) :
    angleSwap a b (flip z)=flip (angleSwap a b z):=rfl

noncomputable def conjugate (P : Pairing R) (a b : R×Fin 2) : Pairing R:=by
  let S:=angleSwap a b
  refine ⟨(S.trans P.val).trans S,?_,?_⟩
  · intro z
    change S (P.val (S (S (P.val (S z)))))=z
    rw [angleSwap_involutive,P.property.1,angleSwap_involutive]
  · intro z h
    change S (P.val (S z))=z at h
    have hh:=congrArg S h
    change angleSwap a b (angleSwap a b (P.val (angleSwap a b z)))=angleSwap a b z at hh
    rw [angleSwap_involutive] at hh
    exact P.property.2 (S z) hh

 theorem conjugate_apply (P : Pairing R) (a b : R×Fin 2) (z : Slot R) :
    (conjugate P a b).val z=angleSwap a b (P.val (angleSwap a b z)):=rfl

 theorem conjugate_twice (P : Pairing R) (a b : R×Fin 2) :
    conjugate (conjugate P a b) a b=P:=by
  apply Wick.Pairing.ext
  intro z
  simp only [conjugate_apply]
  rw [angleSwap_involutive,angleSwap_involutive]

 theorem conjugate_injective (a b : R×Fin 2) : Function.Injective (fun P : Pairing R=>conjugate P a b):=by
  intro P Q h
  exact (conjugate_twice P a b).symm.trans ((congrArg (fun A=>conjugate A a b) h).trans (conjugate_twice Q a b))

 theorem conjugate_commutes (P : Pairing R) (a b : R×Fin 2)
    (hc : ∀z,P.val (flip z)=flip (P.val z)) (z : Slot R) :
    (conjugate P a b).val (flip z)=flip ((conjugate P a b).val z):=by
  simp only [conjugate_apply,angleSwap_flip,hc]

 theorem conjugate_no_common (P : Pairing R) (a b : R×Fin 2)
    (hn : ∀z,P.val z≠flip z) (z : Slot R) :
    (conjugate P a b).val z≠flip z:=by
  intro h
  have hh:=congrArg (angleSwap a b) h
  have hp : P.val (angleSwap a b z)=flip (angleSwap a b z):=by
    change angleSwap a b (angleSwap a b (P.val (angleSwap a b z)))=angleSwap a b (flip z) at hh
    rw [angleSwap_involutive,angleSwap_flip] at hh
    exact hh
  exact hn _ hp

private theorem rev_ne (e : Fin 2) : e.rev≠e:=by fin_cases e <;> decide

 theorem entered_angle_fixed (r s : R) (hrs : r≠s) (e u : Fin 2) :
    angleSwap (r,0) (s,e.rev) ((s,e),u)=((s,e),u):=by
  have ha : (s,e)≠(r,0):=fun h=>hrs (congrArg Prod.fst h).symm
  have hb : (s,e)≠(s,e.rev):=fun h=>rev_ne e (congrArg Prod.snd h).symm
  change (Equiv.swap (r,0) (s,e.rev) (s,e),u)=((s,e),u)
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

 theorem entering_swap (r s : R) (e : Fin 2) :
    angleSwap (r,0) (s,e.rev) ((r,0),0)=((s,e.rev),0):=by
  change (Equiv.swap (r,0) (s,e.rev) (r,0),0)=((s,e.rev),0)
  rw [Equiv.swap_apply_left]

 theorem outgoing_swap (r s : R) (e : Fin 2) :
    angleSwap (r,0) (s,e.rev) ((s,e.rev),0)=((r,0),0):=by
  change (Equiv.swap (r,0) (s,e.rev) (s,e.rev),0)=((r,0),0)
  rw [Equiv.swap_apply_right]

 theorem splice_entered (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) :
    (conjugate P (r,0) (s,e.rev)).val ((s,e),u)=((s,e.rev),0):=by
  have hp : P.val ((s,e),u)=((r,0),0):=by
    rw [←hseed]
    exact P.property.1 _
  rw [conjugate_apply,entered_angle_fixed r s hrs,hp,entering_swap]

 theorem splice_outgoing (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) :
    (conjugate P (r,0) (s,e.rev)).val ((s,e.rev),0)=((s,e),u):=by
  have h:=splice_entered P r s hrs e u hseed
  rw [←h]
  exact (conjugate P (r,0) (s,e.rev)).property.1 _

 theorem splice_entered_flip (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z)) :
    (conjugate P (r,0) (s,e.rev)).val (flip ((s,e),u))=flip ((s,e.rev),0):=
  (conjugate_commutes P _ _ hc _).trans (congrArg flip (splice_entered P r s hrs e u hseed))

 theorem splice_outgoing_flip (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z)) :
    (conjugate P (r,0) (s,e.rev)).val (flip ((s,e.rev),0))=flip ((s,e),u):=
  (conjugate_commutes P _ _ hc _).trans (congrArg flip (splice_outgoing P r s hrs e u hseed))

private theorem angleSwap_fixed_of_four_ne (a b : R×Fin 2) (z : Slot R)
    (ha0 : z≠(a,0)) (ha1 : z≠(a,1)) (hb0 : z≠(b,0)) (hb1 : z≠(b,1)) :
    angleSwap a b z=z:=by
  have ha : z.1≠a:=by
    rcases z with ⟨c,u⟩
    intro h
    change c=a at h
    subst c
    fin_cases u
    · exact ha0 rfl
    · exact ha1 rfl
  have hb : z.1≠b:=by
    rcases z with ⟨c,u⟩
    intro h
    change c=b at h
    subst c
    fin_cases u
    · exact hb0 rfl
    · exact hb1 rfl
  change (Equiv.swap a b z.1,z.2)=z
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

 theorem splice_new_entering_mate (P : Pairing R) (r s : R) (_hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u))
    (hc : ∀z,P.val (flip z)=flip (P.val z)) (hn : ∀z,P.val z≠flip z) :
    (conjugate P (r,0) (s,e.rev)).val ((r,0),0)=P.val ((s,e.rev),0):=by
  let x : Slot R:=((r,0),0)
  let y : Slot R:=((s,e),u)
  let v : Slot R:=((s,e.rev),0)
  have hseed' : P.val x=y:=hseed
  have hp : P.val y=x:=(congrArg P.val hseed').symm.trans (P.property.1 x)
  have hne : v≠y:=by intro h;exact rev_ne e (congrArg (fun z : Slot R=>z.1.2) h)
  have hne' : v≠flip y:=by intro h;exact rev_ne e (congrArg (fun z : Slot R=>z.1.2) h)
  have hx : P.val v≠x:=fun h=>hne (P.val.injective (h.trans hp.symm))
  have hx' : P.val v≠flip x:=by
    intro h
    have hh : P.val v=P.val (flip y):=h.trans ((hc y).trans (congrArg flip hp)).symm
    exact hne' (P.val.injective hh)
  have hv : P.val v≠v:=P.property.2 v
  have hv' : P.val v≠flip v:=hn v
  have hfix : angleSwap (r,0) (s,e.rev) (P.val v)=P.val v:=by
    apply angleSwap_fixed_of_four_ne
    · exact hx
    · change P.val v≠((r,0),1) at hx'
      exact hx'
    · exact hv
    · change P.val v≠((s,e.rev),1) at hv'
      exact hv'
  rw [conjugate_apply,entering_swap]
  exact hfix

 theorem splice_deleted_row_closed (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z))
    (z : Slot R) (hz : z.1.1=s) :
    ((conjugate P (r,0) (s,e.rev)).val z).1.1=s:=by
  have hpoints : z=((s,e),u) ∨ z=flip ((s,e),u) ∨ z=((s,e.rev),0) ∨ z=flip ((s,e.rev),0):=by
    rcases z with ⟨⟨t,a⟩,w⟩
    change t=s at hz
    subst t
    fin_cases e <;> fin_cases u <;> fin_cases a <;> fin_cases w <;> simp [flip]
  rcases hpoints with rfl|rfl|rfl|rfl
  · rw [splice_entered P r s hrs e u hseed]
  · rw [splice_entered_flip P r s hrs e u hseed hc]
    rfl
  · rw [splice_outgoing P r s hrs e u hseed]
  · rw [splice_outgoing_flip P r s hrs e u hseed hc]
    rfl

 theorem splice_original_recovered (P : Pairing R) (r s : R) (e : Fin 2) :
    conjugate (conjugate P (r,0) (s,e.rev)) (r,0) (s,e.rev)=P:=
  conjugate_twice P _ _

end QuarticCycle
end EllipsoidFitting.Graph.MatchingEdges

end
