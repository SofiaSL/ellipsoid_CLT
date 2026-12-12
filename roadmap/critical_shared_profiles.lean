import roadmap.critical_native_joint_tables
import graph.polynomial.horizontal.profile

/-! # Jointly supported exceptional profiles of the physical fourth trace

The common physical rectangle records each positive cell once. The original
Gaussian Wick witness realizes a table in the resulting reduced inventory. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision

/-- View the dependent exceptional table as its full numbered rectangle.
A group with no incidence at one of the two addresses contributes zero. -/
noncomputable def jointDigits {r c : ℕ} (M : PinMembership r c) (T : ExceptionalTables M)
    (j : Fin c) (i : Fin r) (u : ProfileGroup) : Fin 3 :=
  if hr : u∈M.rows i then
    if hc : u∈M.cols j then (T u ⟨j,hc⟩).val ⟨i,hr⟩ else 0
  else 0

private theorem jointDigits_injective {r c : ℕ} (M : PinMembership r c) :
    Function.Injective (jointDigits M) := by
  intro T U h
  funext g j
  apply Subtype.ext
  funext i
  have he := congrFun (congrFun (congrFun h j.val) i.val) g
  simpa only [jointDigits,dite_eq_left i.property,dite_eq_left j.property] using he

/-- Only the symbolic exceptional rectangles simultaneously realized
by a joint Wick support need to be counted. -/
abbrev SharedExceptional {r c : ℕ} (M : PinMembership r c) :=
  {T : ExceptionalTables M // LiveTable M.rows M.cols (jointDigits M T)}

/-- The projected native inventory at fixed group incidences is bounded
using the smaller of the row and column address counts. -/
theorem shared_exceptional_card {r c : ℕ} (M : PinMembership r c) :
    Nat.card (SharedExceptional M) ≤ min ((1+r*6561)^(∑j,(M.cols j).card))
      ((1+c*6561)^(2*∑i,(M.rows i).card)) := by
  let f (T : SharedExceptional M) : {A : Fin c → Fin r → ProfileGroup → Fin 3 // LiveTable M.rows M.cols A} :=
    ⟨jointDigits M T.val,T.property⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (jointDigits_injective M (congrArg Subtype.val h))
  apply (Nat.card_le_card_of_injective f hi).trans
  simpa only [show Fintype.card ProfileGroup=8 by decide,Fintype.card_fin,show 3^8=6561 by decide] using
    live_table_inventory M.rows M.cols

theorem native_joint_digits {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} {centered flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p) {r c : ℕ}
    (rows : Fin r ↪ Quotient p.square) (cols : Fin c ↪ Quotient p.circle)
    (M : PinMembership r c)
    (hR : ∀i,M.rows i=chainVertexGroups flip (.inl (rows i) : ChainVertex p))
    (hC : ∀j,M.cols j=chainVertexGroups flip (.inr (cols j) : ChainVertex p)) :
    LiveTable M.rows M.cols (jointDigits M (nativeExceptionalTables h M rows cols)) := by
  let full := fun j i u => (⟨chainTableDegree flip (rows i,cols j) u,Nat.lt_succ_of_le (chainTableDegree_le_two h _ _)⟩ : Fin 3)
  have eq : jointDigits M (nativeExceptionalTables h M rows cols)=full := by
    funext j i u
    unfold jointDigits
    split_ifs with hr hc
    · rfl
    · apply Fin.ext
      apply Eq.symm
      apply Nat.eq_zero_of_not_pos
      intro hp
      exact hc ((hC j).symm ▸ (shared_native_cell_members hp).2)
    · apply Fin.ext
      apply Eq.symm
      apply Nat.eq_zero_of_not_pos
      intro hp
      exact hr ((hR i).symm ▸ (shared_native_cell_members hp).1)
  rw [eq,funext hR,funext hC]
  exact native_exceptional_table_live h W rows cols

end EllipsoidFitting.Graph.HorizontalPins
