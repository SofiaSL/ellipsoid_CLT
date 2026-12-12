import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import graph.finite.paired

/-!
# Involution

This module collects the following parts, each in its own section:

- `pair_split`: A finite fixed-point-free involution has a computed two-port split. The representative is the lesser original vertex in an injective rank. The split reads the actual involution, and its second port re
- `all_tags`: Exact multiplicity of all oriented labels of actual paired objects. The split is computed from the original fixed-point-free involution. All commuting labels are counted; the chosen representative ord
- `indexed_tags`: Index every genuine pair by a finite ordinal without restricting its orientation. The pair count and split are computed from the original involution; every commuting ordinal label is included in the e
- `tag_transport`: Every oriented label is transported by the actual involution conjugacy. No preferred representative, extra orientation, or split is introduced; forward and reverse evaluation retain the full label.
-/

/-! ## `pair_split` -/

section

/-! A finite fixed-point-free involution has a computed two-port split.
The representative is the lesser original vertex in an injective rank.
The split reads the actual involution, and its second port reverses
under that same involution; no orbit reader is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FinitePairedInvolution
variable {V : Type*}

abbrev Primary (f : V→ V) (rank : V↪ℕ) := {x : V // rank x< rank (f x)}

private theorem rank_ne (f : V→ V) (rank : V↪ℕ) (hfix : ∀x,f x≠x) (x : V) :
    rank x≠rank (f x) := fun h=>hfix x (rank.injective h).symm

private theorem mate_primary (f : V→ V) (rank : V↪ℕ) (hf : Function.Involutive f)
    (hfix : ∀x,f x≠x) (x : V) (hx : ¬rank x< rank (f x)) :
    rank (f x)< rank (f (f x)) := by
  rw [hf]
  have hn:=rank_ne f rank hfix x
  omega

noncomputable def pairSplit (f : V→ V) (rank : V↪ℕ) (hf : Function.Involutive f)
    (hfix : ∀x,f x≠x) : V≃Primary f rank×Fin 2 where
  toFun x:=if hx : rank x< rank (f x) then (⟨x,hx⟩,0)
    else (⟨f x,mate_primary f rank hf hfix x hx⟩,1)
  invFun z:=if z.2=0 then z.1.val else f z.1.val
  left_inv x:=by
    by_cases hx : rank x< rank (f x)
    · simp only [dite_eq_left hx,ite_true]
    · simp only [dite_eq_right hx,show (1 : Fin 2)≠0 by decide,ite_false,hf x]
  right_inv z:=by
    rcases z with ⟨x,t⟩
    fin_cases t
    · simp [x.property]
    · have hn : ¬rank (f x.val)< rank (f (f x.val)):=by
        rw [hf]
        exact not_lt_of_ge (Nat.le_of_lt x.property)
      simp [hf x.val,not_lt.mpr (Nat.le_of_lt x.property)]

@[simp] theorem pairSplit_inverse_zero (f : V→ V) (rank : V↪ℕ) (hf : Function.Involutive f)
    (hfix : ∀x,f x≠x) (x : Primary f rank) :
    (pairSplit f rank hf hfix).symm (x,0)=x.val := rfl

@[simp] theorem pairSplit_inverse_one (f : V→ V) (rank : V↪ℕ) (hf : Function.Involutive f)
    (hfix : ∀x,f x≠x) (x : Primary f rank) :
    (pairSplit f rank hf hfix).symm (x,1)=f x.val := rfl

@[simp] theorem pairSplit_mate (f : V→ V) (rank : V↪ℕ) (hf : Function.Involutive f)
    (hfix : ∀x,f x≠x) (x : V) :
    pairSplit f rank hf hfix (f x)=
      ((pairSplit f rank hf hfix x).1,(pairSplit f rank hf hfix x).2.rev) := by
  by_cases hx : rank x< rank (f x)
  · have hn : ¬rank (f x)< rank (f (f x)):=by
      rw [hf]
      omega
    have hn' : ¬rank (f x)< rank x:=not_lt.mpr (Nat.le_of_lt hx)
    simp only [pairSplit,Equiv.coe_fn_mk,hf x,dite_eq_right hn',dite_eq_left hx]
    rfl
  · have hp:=mate_primary f rank hf hfix x hx
    simp only [pairSplit,Equiv.coe_fn_mk,dite_eq_left hp,dite_eq_right hx]
    rfl

theorem card_eq_twice_primary [Finite V] (f : V→ V) (rank : V↪ℕ)
    (hf : Function.Involutive f) (hfix : ∀x,f x≠x) :
    Nat.card V=2*Nat.card (Primary f rank) := by
  rw [Nat.card_congr (pairSplit f rank hf hfix),Nat.card_prod,Nat.card_fin]
  omega

noncomputable def finiteRank [Fintype V] : V↪ℕ :=
  (Fintype.equivFin V).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

end EllipsoidFitting.Graph.FinitePairedInvolution

end

/-! ## `all_tags` -/

section

/-! Exact multiplicity of all oriented labels of actual paired objects.
The split is computed from the original fixed-point-free involution.
All commuting labels are counted; the chosen representative ordering
does not restrict the label family or enter its multiplicity. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FinitePairedInvolution
variable {V S : Type*}

abbrev InvolutionTag (f : V→ V) (S : Type*) := {E : V≃S×Fin 2 //
  ∀x,E (f x)=((E x).1,(E x).2.rev)}

noncomputable def involutionTagEquiv (f : V→ V) (split : V≃S×Fin 2)
    (hsplit : ∀x,split (f x)=((split x).1,(split x).2.rev)) :
    InvolutionTag f S≃PairTag S := by
  have hsymm (z : S×Fin 2) : split.symm (z.1,z.2.rev)=f (split.symm z):=by
    apply split.injective
    rw [Equiv.apply_symm_apply,hsplit,Equiv.apply_symm_apply]
  refine {
    toFun:=fun E=>⟨split.symm.trans E.val,?_⟩
    invFun:=fun E=>⟨split.trans E.val,?_⟩
    left_inv:=?_
    right_inv:=?_ }
  · intro i t
    change E.val (split.symm (i,t.rev))=
      ((E.val (split.symm (i,t))).1,(E.val (split.symm (i,t))).2.rev)
    rw [hsymm (i,t),E.property]
  · intro x
    change E.val (split (f x))=((E.val (split x)).1,(E.val (split x)).2.rev)
    rw [hsplit,E.property]
  · intro E
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change E.val (split.symm (split x))=E.val x
    rw [Equiv.symm_apply_apply]
  · intro E
    apply Subtype.ext
    apply Equiv.ext
    intro z
    change E.val (split (split.symm z))=E.val z
    rw [Equiv.apply_symm_apply]

theorem involutionTag_card [Fintype S] (f : V→ V) (split : V≃S×Fin 2)
    (hsplit : ∀x,split (f x)=((split x).1,(split x).2.rev)) :
    Nat.card (InvolutionTag f S)=2^(Fintype.card S)*(Fintype.card S).factorial :=by
  rw [Nat.card_congr (involutionTagEquiv f split hsplit),pairTag_card]

theorem actual_involutionTag_card [Fintype V] (f : V→ V) (rank : V↪ℕ)
    (hf : Function.Involutive f) (hfix : ∀x,f x≠x) :
    Nat.card (InvolutionTag f (Primary f rank))=
      2^(Fintype.card (Primary f rank))*(Fintype.card (Primary f rank)).factorial :=by
  exact involutionTag_card f (pairSplit f rank hf hfix) (pairSplit_mate f rank hf hfix)

end EllipsoidFitting.Graph.FinitePairedInvolution

end

/-! ## `indexed_tags` -/

section

/-! Index every genuine pair by a finite ordinal without restricting
its orientation. The pair count and split are computed from the original
involution; every commuting ordinal label is included in the exact count. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FinitePairedInvolution
variable {V : Type*} [Fintype V]

noncomputable def indexedPairCount (f : V→ V) (rank : V↪ℕ) : ℕ:=
  Fintype.card (Primary f rank)

noncomputable def indexedPairSplit (f : V→ V) (rank : V↪ℕ) (hf : Function.Involutive f)
    (hfix : ∀x,f x≠x) : V≃Fin (indexedPairCount f rank)×Fin 2 :=
  (pairSplit f rank hf hfix).trans (Equiv.prodCongr (Fintype.equivFin (Primary f rank)) (Equiv.refl _))

@[simp] theorem indexedPairSplit_mate (f : V→ V) (rank : V↪ℕ) (hf : Function.Involutive f)
    (hfix : ∀x,f x≠x) (x : V) : indexedPairSplit f rank hf hfix (f x)=
      ((indexedPairSplit f rank hf hfix x).1,(indexedPairSplit f rank hf hfix x).2.rev) :=by
  simp only [indexedPairSplit,Equiv.trans_apply,pairSplit_mate
    ]
  rfl

theorem indexedPairCount_twice (f : V→ V) (rank : V↪ℕ) (hf : Function.Involutive f)
    (hfix : ∀x,f x≠x) : Fintype.card V=2*indexedPairCount f rank :=by
  simpa only [Nat.card_eq_fintype_card,indexedPairCount] using card_eq_twice_primary f rank hf hfix

theorem indexedInvolutionTag_card (f : V→ V) (rank : V↪ℕ) (hf : Function.Involutive f)
    (hfix : ∀x,f x≠x) :
    Nat.card (InvolutionTag f (Fin (indexedPairCount f rank)))=
      2^(indexedPairCount f rank)*(indexedPairCount f rank).factorial :=by
  simpa only [Fintype.card_fin] using
    involutionTag_card f (indexedPairSplit f rank hf hfix) (indexedPairSplit_mate f rank hf hfix)

end EllipsoidFitting.Graph.FinitePairedInvolution

end

/-! ## `tag_transport` -/

section

/-! Every oriented label is transported by the actual involution
conjugacy. No preferred representative, extra orientation, or split is
introduced; forward and reverse evaluation retain the full label. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FinitePairedInvolution
variable {V W S : Type*}

noncomputable def involutionTagTransportEquiv (f : V→ V) (g : W→ W) (C : V≃W)
    (hC : ∀v,C (f v)=g (C v)) : InvolutionTag f S≃InvolutionTag g S:=by
  have hs (w : W) : C.symm (g w)=f (C.symm w):=by
    apply C.injective
    rw [Equiv.apply_symm_apply,hC,Equiv.apply_symm_apply]
  refine {
    toFun:=fun E=>⟨C.symm.trans E.val,?_⟩
    invFun:=fun E=>⟨C.trans E.val,?_⟩
    left_inv:=?_
    right_inv:=?_ }
  · intro w
    change E.val (C.symm (g w))=((E.val (C.symm w)).1,(E.val (C.symm w)).2.rev)
    rw [hs,E.property]
  · intro v
    change E.val (C (f v))=((E.val (C v)).1,(E.val (C v)).2.rev)
    rw [hC,E.property]
  · intro E
    apply Subtype.ext
    apply Equiv.ext
    intro v
    change E.val (C.symm (C v))=E.val v
    rw [Equiv.symm_apply_apply]
  · intro E
    apply Subtype.ext
    apply Equiv.ext
    intro w
    change E.val (C (C.symm w))=E.val w
    rw [Equiv.apply_symm_apply]

@[simp] theorem involutionTagTransportEquiv_apply (f : V→ V) (g : W→ W) (C : V≃W)
    (hC : ∀v,C (f v)=g (C v)) (E : InvolutionTag f S) (w : W) :
    (involutionTagTransportEquiv f g C hC E).val w=E.val (C.symm w):=rfl

@[simp] theorem involutionTagTransportEquiv_symm_apply (f : V→ V) (g : W→ W) (C : V≃W)
    (hC : ∀v,C (f v)=g (C v)) (E : InvolutionTag g S) (v : V) :
    ((involutionTagTransportEquiv f g C hC).symm E).val v=E.val (C v):=rfl

theorem involutionTag_card_congr (f : V→ V) (g : W→ W) (C : V≃W)
    (hC : ∀v,C (f v)=g (C v)) : Nat.card (InvolutionTag f S)=Nat.card (InvolutionTag g S):=
  Nat.card_congr (involutionTagTransportEquiv f g C hC)
end EllipsoidFitting.Graph.FinitePairedInvolution

end
