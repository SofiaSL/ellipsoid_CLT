import graph.vertical.initial.full.row_slot_coordinates
import graph.unrestricted_wick_pairing_count
import graph.vertical.initial.rooted.positive_deficit

/-! # Complete local decoding for two original physical rows

The completed positive root has four slots, just as every proper source
row does. A class avoiding the actual middle/duplicate role support contains
exactly two such physical rows. Fresh roots may have internal contractions,
so the local code retains the entire eight-slot matching, without assuming
that it is a row-to-row bijection. Its alphabet is a fixed finite constant.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

theorem fullRowSlot_of_row {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (z : FullSlots τ)
    (a : RowOccurrence τ) (ha : factorRow τ z.1=a) :
    z=fullRowSlot τ hshape a (fullRowSlotCoordinates τ hshape z).2 := by
  have hz := fullRowSlot_coordinates τ hshape z
  rw [fullRowSlotCoordinates_row,ha] at hz
  exact hz.symm

structure TwoPhysicalRowClass {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a b : RowOccurrence τ) : Prop where
  distinct : a≠b
  classifies : ∀ z : RowOccurrence τ,p.square.r z a ↔ z=a ∨ z=b

abbrev FullRowClassSlot := Fin 2 × Fin 4
abbrev FullRowMateCode := Wick.Pairing (fun x : FullRowClassSlot => x)

theorem fullRowMateCode_card : Nat.card FullRowMateCode=105 := by
  have hh := Wick.pairing_card_of_injective_color 4 FullRowClassSlot FullRowClassSlot
    (by simp [FullRowClassSlot]) (fun x => x) Function.injective_id
  simpa [FullRowMateCode,Wick.unrestrictedPairingCount,Nat.doubleFactorial] using hh

def fullRowClassRow {K : ℕ} {τ : Fin K → FramedShape}
    (a b : RowOccurrence τ) (u : Fin 2) : RowOccurrence τ :=
  if u.val=0 then a else b

noncomputable def fullRowClassSlot {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a b : RowOccurrence τ)
    (z : FullRowClassSlot) : FullSlots τ :=
  fullRowSlot τ hshape (fullRowClassRow a b z.1) z.2

theorem fullRowClassSlot_injective {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a b : RowOccurrence τ) (hab : a≠b) :
    Function.Injective (fullRowClassSlot τ hshape a b) := by
  rintro ⟨u,s⟩ ⟨v,t⟩ he
  change (fullRowSlotCoordinates τ hshape).symm (fullRowClassRow a b u,s)=
    (fullRowSlotCoordinates τ hshape).symm (fullRowClassRow a b v,t) at he
  have hh := (fullRowSlotCoordinates τ hshape).symm.injective he
  have hrows := congrArg Prod.fst hh
  have hslots := congrArg Prod.snd hh
  have huv : u=v := by
    fin_cases u <;> fin_cases v
    · rfl
    · exact False.elim (hab hrows)
    · exact False.elim (hab hrows.symm)
    · rfl
  exact Prod.ext huv hslots

private theorem full_row_mate_in_class {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : RowOccurrence τ) (h : TwoPhysicalRowClass p a b) (x : FullRowClassSlot) :
    ∃ y : FullRowClassSlot,W.val.val (fullRowClassSlot τ hshape a b x)=
      fullRowClassSlot τ hshape a b y := by
  rcases x with ⟨u,s⟩
  let z := W.val.val (fullRowClassSlot τ hshape a b (u,s))
  have hr := congrArg Prod.fst (W.property (fullRowClassSlot τ hshape a b (u,s)))
  have hsource : p.square.r (fullRowClassRow a b u) a := by
    apply (h.classifies _).mpr
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmate : p.square.r (factorRow τ z.1) a := by
    apply p.square.trans (Quotient.exact hr)
    simpa only [fullRowClassSlot,fullRowSlot_row] using hsource
  rcases (h.classifies _).mp hmate with hz | hz
  · exact ⟨(0,(fullRowSlotCoordinates τ hshape z).2),
      fullRowSlot_of_row τ hshape z a hz⟩
  · exact ⟨(1,(fullRowSlotCoordinates τ hshape z).2),
      fullRowSlot_of_row τ hshape z b hz⟩

/-- A constant-sized whole-class code allows internal root contractions. -/
noncomputable def fullRowMateMap {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : RowOccurrence τ) (h : TwoPhysicalRowClass p a b) : FullRowClassSlot → FullRowClassSlot :=
  fun x => Classical.choose (full_row_mate_in_class p W hshape a b h x)

theorem fullRowMateMap_spec {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : RowOccurrence τ) (h : TwoPhysicalRowClass p a b) (x : FullRowClassSlot) :
    W.val.val (fullRowClassSlot τ hshape a b x)=
      fullRowClassSlot τ hshape a b (fullRowMateMap p W hshape a b h x) :=
  Classical.choose_spec (full_row_mate_in_class p W hshape a b h x)

theorem fullRowMateMap_involutive {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : RowOccurrence τ) (h : TwoPhysicalRowClass p a b) (x : FullRowClassSlot) :
    fullRowMateMap p W hshape a b h (fullRowMateMap p W hshape a b h x)=x := by
  apply fullRowClassSlot_injective τ hshape a b h.distinct
  rw [←fullRowMateMap_spec p W hshape a b h (fullRowMateMap p W hshape a b h x),
    ←fullRowMateMap_spec p W hshape a b h x]
  exact W.val.property.1 _

/-- The code is an actual matching on eight fixed local slots, with exactly
105 possibilities, including every permitted internal root contraction. -/
noncomputable def fullRowMateCode {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : RowOccurrence τ) (h : TwoPhysicalRowClass p a b) : FullRowMateCode := by
  let f := fullRowMateMap p W hshape a b h
  have hi : ∀ x,f (f x)=x := fullRowMateMap_involutive p W hshape a b h
  refine ⟨⟨f,f,hi,hi⟩,hi,?_⟩
  intro x hx
  have hh := fullRowMateMap_spec p W hshape a b h x
  change fullRowMateMap p W hshape a b h x=x at hx
  rw [hx] at hh
  exact W.val.property.2 (fullRowClassSlot τ hshape a b x) (congrArg Sigma.fst hh)

theorem fullRowMateCode_spec {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a b : RowOccurrence τ) (h : TwoPhysicalRowClass p a b) (x : FullRowClassSlot) :
    W.val.val (fullRowClassSlot τ hshape a b x)=
      fullRowClassSlot τ hshape a b ((fullRowMateCode p W hshape a b h).val x) :=
  fullRowMateMap_spec p W hshape a b h x

theorem fullRowMateCode_determines_class_mates {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a b : RowOccurrence τ)
    (hp : TwoPhysicalRowClass p a b) (hq : TwoPhysicalRowClass q a b)
    (hc : fullRowMateCode p W hshape a b hp=fullRowMateCode q V hshape a b hq) :
    ∀ x : FullRowClassSlot,W.val.val (fullRowClassSlot τ hshape a b x)=
      V.val.val (fullRowClassSlot τ hshape a b x) := by
  intro x
  rw [fullRowMateCode_spec p W hshape a b hp x,
    fullRowMateCode_spec q V hshape a b hq x,hc]

/-- The actual known CROSS entering mate identifies the other physical row.
There is no separate global target-row address in the local code. -/
theorem fullRowMateCode_determines_mates_from_cross_enter {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a bW bV : RowOccurrence τ)
    (hp : TwoPhysicalRowClass p a bW) (hq : TwoPhysicalRowClass q a bV)
    (enter : Fin 4)
    (he : W.val.val (fullRowSlot τ hshape a enter)=
      V.val.val (fullRowSlot τ hshape a enter))
    (hcross : factorRow τ (W.val.val (fullRowSlot τ hshape a enter)).1≠a)
    (hc : fullRowMateCode p W hshape a bW hp=fullRowMateCode q V hshape a bV hq) :
    bW=bV ∧ ∀ s : Fin 4,
      W.val.val (fullRowSlot τ hshape a s)=
        V.val.val (fullRowSlot τ hshape a s) := by
  have hrowW : factorRow τ (W.val.val (fullRowSlot τ hshape a enter)).1=bW := by
    apply ((hp.classifies _).mp _).resolve_left hcross
    have hr := congrArg Prod.fst (W.property (fullRowSlot τ hshape a enter))
    change Quotient.mk p.square (factorRow τ (W.val.val (fullRowSlot τ hshape a enter)).1)=
      Quotient.mk p.square (factorRow τ (fullRowSlot τ hshape a enter).1) at hr
    rw [fullRowSlot_row] at hr
    exact Quotient.exact hr
  have hrowV : factorRow τ (V.val.val (fullRowSlot τ hshape a enter)).1=bV := by
    apply ((hq.classifies _).mp _).resolve_left (by simpa only [←he] using hcross)
    have hr := congrArg Prod.fst (V.property (fullRowSlot τ hshape a enter))
    change Quotient.mk q.square (factorRow τ (V.val.val (fullRowSlot τ hshape a enter)).1)=
      Quotient.mk q.square (factorRow τ (fullRowSlot τ hshape a enter).1) at hr
    rw [fullRowSlot_row] at hr
    exact Quotient.exact hr
  have hb : bW=bV := hrowW.symm.trans ((congrArg (fun z : FullSlots τ => factorRow τ z.1) he).trans hrowV)
  cases hb
  refine ⟨rfl,?_⟩
  intro s
  exact fullRowMateCode_determines_class_mates p q W V hshape a bW hp hq hc (0,s)

/-- Exact two-row exclusivity is a consequence of the actual role support;
fresh roots are allowed, and duplicate roots are already known tokens. -/
theorem twoPhysicalRowClass_of_role_support_absent {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (a : RowOccurrence τ)
    (habsent : ∀ x∈rootedRowRoleSupport p,
      Quotient.mk p.square x≠Quotient.mk p.square a) :
    ∃ b : RowOccurrence τ,TwoPhysicalRowClass p a b := by
  obtain ⟨x,y,hne,hclass⟩ := rowRoleSupport_absent_class_two_rows p hrepeat
    (Quotient.mk p.square a) habsent
  rcases (hclass a).mp rfl with ha | ha
  · subst x
    refine ⟨y,⟨hne,?_⟩⟩
    intro z
    constructor
    · intro hz
      exact (hclass z).mp (Quotient.sound hz)
    · intro hz
      exact Quotient.exact ((hclass z).mpr hz)
  · subst y
    refine ⟨x,⟨Ne.symm hne,?_⟩⟩
    intro z
    constructor
    · intro hz
      exact Or.symm ((hclass z).mp (Quotient.sound hz))
    · intro hz
      exact Quotient.exact ((hclass z).mpr (Or.symm hz))

/-- The first/last repetition premise is itself a proved consequence of
original colored Wick survival, not an added estimate assumption. -/
theorem twoPhysicalRowClass_of_actual_roles {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (a : RowOccurrence τ)
    (habsent : ∀ x∈rootedRowRoleSupport p,
      Quotient.mk p.square x≠Quotient.mk p.square a) :
    ∃ b : RowOccurrence τ,TwoPhysicalRowClass p a b :=
  twoPhysicalRowClass_of_role_support_absent p
    (rowFirst_lt_rowLast p k W hshape hm) a habsent

end EllipsoidFitting.Graph.InitialRootedWick
