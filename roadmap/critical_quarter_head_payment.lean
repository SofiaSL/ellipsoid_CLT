import roadmap.critical_fixed_head_saturation
import roadmap.critical_fixed_head_reversal
import roadmap.critical_escape_head_surplus

/-! # Local head payments in the uncentered word sum

A head with variable row partners, or with a pinned row, pays three
incidences from its own cubic moment and the row incidences of its copy.
The remaining heads have a single partner on every row. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof ActualMixedCollision CorePhysical HorizontalPins
open private head_group seedSlot tail_row_pin_of_head_row_only from roadmap.critical_quarter_cyclic_geometry

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

/-- If a head cannot pay three incidences locally, its entire tree has a single
foreign row partner. Here foreign means distinct from the head group itself. -/
theorem head_payment_or_fixed_rows (h : recoveredPatternSector ts C (alternatingFlip 2) p)
    (W : OverlapWickWitness p) (i : Fin 4) :
    3 ≤ headPayment (nativePinMembership (p:=p) (alternatingFlip 2)) i ∨
    ∃ v : ProfileGroup, v ≠ (i,true) ∧
      ∀ r : Fin (Shapes ts (nativeHeadBlock (alternatingFlip 2) i)).squares,
        nativeRowGroups (alternatingFlip 2) (Quotient.mk p.square ⟨nativeHeadBlock (alternatingFlip 2) i,r⟩) = {(i,true),v} := by
  let flip := alternatingFlip 2
  let k := nativeHeadBlock (n:=n) flip i
  let M := nativePinMembership (p:=p) flip
  by_cases hpay : 3 ≤ headPayment M i
  · exact .inl hpay
  right
  have hd := hpay
  change ¬3 ≤ min 3 (rowCount M (i,true)+colCount M (i,true)) + (rowCount M (i,true)+rowCount M (i,false)) at hd
  have hrow : rowCount M (i,true) = 0 := by
    by_contra hr
    by_cases hc : colCount M (i,true) = 0
    · have ht := tail_row_pin_of_head_row_only h W i (Nat.pos_of_ne_zero hr) hc
      change 0 < rowCount M (i,false) at ht
      omega
    · omega
  have hreg := regular_rows_of_no_head_row_pin (p:=p) i hrow
  have hsame (r s : Fin (Shapes ts k).squares) : treeRowPartner flip W k r = treeRowPartner flip W k s := by
    by_contra hne
    have hc := three_head_columns_of_partner_change h W i hreg ⟨r,s,hne⟩
    change 3 ≤ colCount M (i,true) at hc
    omega
  obtain ⟨r,_⟩ := Cactus.encode_circle_not_isolated (ts k) (Shapes ts k).left
  let v := treeRowPartner flip W k r
  have hg : horizontalChainGroup flip k = (i,true) := head_group ..
  refine ⟨v,?_,?_⟩
  · rw [←hg]
    exact recoveredPatternSector_mate_group_ne h W (seedSlot k r)
  · intro a
    have he := chainSlot_regular_groups h W (seedSlot k a) _ (Or.inl rfl) (hreg a)
    change nativeRowGroups flip (Quotient.mk p.square ⟨k,a⟩) =
      {horizontalChainGroup flip k,treeRowPartner flip W k a} at he
    rwa [hg,hsame a r] at he

/-- Each uncentered copy supplies its full payment, using the multiplicity of
its nonfresh contact whenever its head has a single partner. -/
theorem uncentered_head_surplus_paid (h : recoveredPatternSector ts C (alternatingFlip 2) p)
    (W : OverlapWickWitness p) (i : Fin 4) (hc : C i = false) :
    HeadSurplusPaid (nativePinMembership (p:=p) (alternatingFlip 2)) i := by
  rcases head_payment_or_fixed_rows h W i with high | ⟨v,hv,hpair⟩
  · exact Or.inl high
  have htail := fixed_head_partner_ne_own_tail h W i hc hpair
  obtain ⟨a,ha,hat⟩ := fixed_head_nonfresh_contact h i hc v htail hpair
  have hfour := fixed_head_nonfresh_column_four h W i v hv htail hpair a ha hat
  have htwo := fixed_head_two_column_pins h W i hc v hv htail hpair
  apply headSurplusPaid_of_column _ (fixed_head_column_partner h W i v hpair a).1 hat hfour
  unfold headPayment
  omega

/-- The incidence exponent of every uncentered pattern is at most fourteen
at deficit two. The same dimension identity gives the bound at each deficit. -/
theorem uncentered_tailNeighborExponent_le {z : ℕ}
    (h : recoveredPatternSector ts (fun _ => false) (alternatingFlip 2) p)
    (W : OverlapWickWitness p) (hz : dimensionDeficit ts p = z) :
    tailNeighborExponent p (alternatingFlip 2) ≤ 6*z+2 :=
  tailNeighborExponent_le_of_head_surplus h W hz fun i => uncentered_head_surplus_paid h W i rfl

end EllipsoidFitting.Roadmap.ProfileEscape
