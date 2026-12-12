import graph.vertical.initial.normal.component_trace_seed
import graph.vertical.initial.target_tape_count

/-!
# Single row seed

This module collects the following parts, each in its own section:

- `pointwise_internal_row_code`: One internal local-code cell supplies an actual mate for free
- `single_row_seed`: One canonical target address reconstructs a whole original row
-/

/-! ## `pointwise_internal_row_code` -/

section

/-! # One internal local-code cell supplies an actual mate for free

A zero row tag at ONE input determines that input's literal physical-row
mate, even when the other row of its class has no known address. No fully
internal-row hypothesis, entering seed, or regular-circle premise is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

/-- Both row tags are zero, so the unknown partner row drops out of the
literal original-slot identity. -/
theorem fullRowMateCode_pointwise_internal_mate
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : RowOccurrence τ) (hp : TwoPhysicalRowClass p a b) (n m : Fin 4)
    (hcell : (fullRowMateCode p W hshape a b hp).val (0,n)=(0,m)) :
    W.val.val (fullRowSlot τ hshape a n)=fullRowSlot τ hshape a m := by
  have hh := fullRowMateCode_spec p W hshape a b hp (0,n)
  rw [hcell] at hh
  exact hh

/-- Only the row tag is required; the finite port index is read directly
from the same existing 105-valued local matching. -/
theorem fullRowMateCode_pointwise_internal_mate_of_tag_zero
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : RowOccurrence τ) (hp : TwoPhysicalRowClass p a b) (n : Fin 4)
    (htag : ((fullRowMateCode p W hshape a b hp).val (0,n)).1=0) :
    W.val.val (fullRowSlot τ hshape a n)=fullRowSlot τ hshape a
      ((fullRowMateCode p W hshape a b hp).val (0,n)).2 := by
  apply fullRowMateCode_pointwise_internal_mate p W hshape a b hp n
  exact Prod.ext htag rfl

/-- A single internal cell is faithful across DIFFERENT quotient patterns
and potentially different unknown partner rows. It needs no entering mate. -/
theorem fullRowMateCode_pointwise_internal_mates_eq
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a bW bV : RowOccurrence τ)
    (hp : TwoPhysicalRowClass p a bW) (hq : TwoPhysicalRowClass q a bV) (n : Fin 4)
    (hcode : fullRowMateCode p W hshape a bW hp=fullRowMateCode q V hshape a bV hq)
    (htag : ((fullRowMateCode p W hshape a bW hp).val (0,n)).1=0) :
    W.val.val (fullRowSlot τ hshape a n)=V.val.val (fullRowSlot τ hshape a n) := by
  have hW := fullRowMateCode_pointwise_internal_mate_of_tag_zero p W hshape a bW hp n htag
  have hV := fullRowMateCode_pointwise_internal_mate_of_tag_zero q V hshape a bV hq n
    (by rw [←hcode];exact htag)
  rw [←hcode] at hV
  exact hW.trans hV.symm

namespace CompletedTrace

/-- The actual canonical normal-row code has the same one-cell lookup;
first/last repetition can come from the ORIGINAL marked sector pairing. -/
theorem normalComponentCode_pointwise_internal_mate
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) (a : R) (n : Fin 4)
    (htag : ((normalComponentCode p W hshape hrepeat R hR a).val (0,n)).1=0) :
    W.val.val (fullRowSlot τ hshape a.val n)=fullRowSlot τ hshape a.val
      ((normalComponentCode p W hshape hrepeat R hR a).val (0,n)).2 :=
  fullRowMateCode_pointwise_internal_mate_of_tag_zero p W hshape a.val
    (normalRowPartner p hrepeat R hR a) (normalRowPartner_spec p hrepeat R hR a) n htag

/-- Equal true local symbols give the SAME original mate at this one
internal input, without identifying either ambient partner row. -/
theorem normalComponentCode_pointwise_internal_mates_eq
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    (R : Finset (RowOccurrence τ)) (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (a : R) (n : Fin 4)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp a=
      normalComponentCode q V hshape hqRepeat R hRq a)
    (htag : ((normalComponentCode p W hshape hpRepeat R hRp a).val (0,n)).1=0) :
    W.val.val (fullRowSlot τ hshape a.val n)=V.val.val (fullRowSlot τ hshape a.val n) :=
  fullRowMateCode_pointwise_internal_mates_eq p q W V hshape a.val
    (normalRowPartner p hpRepeat R hRp a) (normalRowPartner q hqRepeat R hRq a)
    (normalRowPartner_spec p hpRepeat R hRp a) (normalRowPartner_spec q hqRepeat R hRq a)
    n hcode htag

end CompletedTrace
end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `single_row_seed` -/

section

/-! # One canonical target address reconstructs a whole original row

The entering slot is selected from the finite local matching itself. If
there is a cross-row cell, its target is the single required address; if
all cells stay in the same row, no target is needed. This applies to fresh
roots with internal contractions and differing unknown partner rows.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

def HasCrossRowCell (F : FullRowMateCode) : Prop :=
  ∃ n : Fin 4,(F.val (0,n)).1=1

noncomputable def rowCrossPort (F : FullRowMateCode) : Fin 4 :=
  if h : HasCrossRowCell F then Classical.choose h else 0

theorem rowCrossPort_tag_one (F : FullRowMateCode) (h : HasCrossRowCell F) :
    (F.val (0,rowCrossPort F)).1=1 := by
  unfold rowCrossPort
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem rowMateCode_tags_zero_of_no_cross (F : FullRowMateCode)
    (h : ¬HasCrossRowCell F) (n : Fin 4) : (F.val (0,n)).1=0 := by
  have hn : (F.val (0,n)).1≠1 := fun hn => h ⟨n,hn⟩
  apply Fin.ext
  have ht := (F.val (0,n)).1.isLt
  have hnv : (F.val (0,n)).1.val≠1 := by
    intro he
    exact hn (Fin.ext he)
  omega

/-- A canonical cross tag really is an original cross-row mate; the
partner's literal address is not needed to select the entering input. -/
theorem rowCrossPort_actual_cross {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : RowOccurrence τ) (hp : TwoPhysicalRowClass p a b)
    (h : HasCrossRowCell (fullRowMateCode p W hshape a b hp)) :
    factorRow τ (W.val.val (fullRowSlot τ hshape a
      (rowCrossPort (fullRowMateCode p W hshape a b hp)))).1≠a := by
  let F := fullRowMateCode p W hshape a b hp
  have htag := rowCrossPort_tag_one F h
  have hm := fullRowMateCode_spec p W hshape a b hp (0,rowCrossPort F)
  have hrow : factorRow τ
      (W.val.val (fullRowSlot τ hshape a (rowCrossPort F))).1=b := by
    change W.val.val (fullRowClassSlot τ hshape a b (0,rowCrossPort F))=
      fullRowClassSlot τ hshape a b (F.val (0,rowCrossPort F)) at hm
    have hr := congrArg (fun z : FullSlots τ => factorRow τ z.1) hm
    simpa only [fullRowClassSlot,fullRowSlot_row,fullRowClassRow,htag,
      Fin.val_zero,Fin.val_one,one_ne_zero,ite_true,ite_false] using hr
  rw [hrow]
  exact Ne.symm hp.distinct

/-- One canonical target is enough if there is a cross cell. The premise
is vacuous for a wholly internal row, whose mates come from local symbols. -/
theorem fullRowMateCode_determines_row_from_canonical_seed
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a bW bV : RowOccurrence τ)
    (hp : TwoPhysicalRowClass p a bW) (hq : TwoPhysicalRowClass q a bV)
    (hc : fullRowMateCode p W hshape a bW hp=fullRowMateCode q V hshape a bV hq)
    (hs : HasCrossRowCell (fullRowMateCode p W hshape a bW hp) →
      W.val.val (fullRowSlot τ hshape a
        (rowCrossPort (fullRowMateCode p W hshape a bW hp)))=
      V.val.val (fullRowSlot τ hshape a
        (rowCrossPort (fullRowMateCode p W hshape a bW hp)))) :
    ∀ n : Fin 4,W.val.val (fullRowSlot τ hshape a n)=
      V.val.val (fullRowSlot τ hshape a n) := by
  by_cases h : HasCrossRowCell (fullRowMateCode p W hshape a bW hp)
  · exact (fullRowMateCode_determines_mates_from_cross_enter p q W V hshape
      a bW bV hp hq _ (hs h) (rowCrossPort_actual_cross p W hshape a bW hp h) hc).2
  · exact fullRowMateCode_determines_internal_row_without_seed p q W V hshape
      a bW bV hp hq hc (rowMateCode_tags_zero_of_no_cross _ h)

end EllipsoidFitting.Graph.InitialRootedWick

end
