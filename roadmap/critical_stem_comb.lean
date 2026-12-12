import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The four-copy Wick count for a word of bare stems

A word has `j+1` successive stems with `k+1` squares apiece. Each
vertical link carries two column slots, and each horizontal link carries
one. When the two squares of a link have different Wick partner copies,
each shared column occurs in at least three of the four copies.

The component isomorphism and slot counts are combined in
`WickPairing.four_copy_count`. Summing over the deficit and assigning
physical column labels yields `WickPairing.labeled_four_copy_count`.
This module proves the finite combinatorial estimate used for the
second moment of the normalized squared Frobenius norm.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.StemComb

abbrev Square (j k : ℕ) := Fin (j+1) × Fin (k+1)
abbrev Column (j k : ℕ) :=
  Fin (j+2) ⊕ ((Fin (j+1) × Fin k × Bool) ⊕ Fin (j+1))
abbrev Occ (j k : ℕ) := Fin 4 × Column j k

private def consecutive (a b : ℕ) := a+1=b ∨ b+1=a

inductive Incident {j k : ℕ} : Square j k → Column j k → Prop
  | left (i : Fin (j+1)) : Incident (i,0) (.inl i.castSucc)
  | right (i : Fin (j+1)) : Incident (i,0) (.inl i.succ)
  | upper (i : Fin (j+1)) (h : Fin k) (b : Bool) :
      Incident (i,h.castSucc) (.inr (.inl (i,h,b)))
  | lower (i : Fin (j+1)) (h : Fin k) (b : Bool) :
      Incident (i,h.succ) (.inr (.inl (i,h,b)))
  | terminal (i : Fin (j+1)) : Incident (i,Fin.last k) (.inr (.inr i))

theorem column_incident {j k : ℕ} (v : Column j k) : ∃ a, Incident a v := by
  rcases v with v | ⟨i,h,b⟩ | i
  · refine Fin.cases ?_ (fun i => ⟨_,Incident.right i⟩) v
    exact ⟨_,Incident.left 0⟩
  · exact ⟨_,Incident.upper i h b⟩
  · exact ⟨_,Incident.terminal i⟩

/-- The physical or abstract column labels of four words, together with
the partner copy of every square. Slot matching requires the column label
at a square to reappear in its partner copy. -/
structure Labels (j k d : ℕ) where
  col : Fin 4 → Column j k ↪ Fin d
  partner : Fin 4 → Square j k → Fin 4
  other : ∀ c a, partner c a ≠ c
  matched : ∀ c a v, Incident a v → ∃ w, col (partner c a) w = col c v

namespace Labels
variable {j k d : ℕ} (P : Labels j k d)

def value (x : Occ j k) := P.col x.1 x.2
noncomputable def used : Finset (Fin d) := Finset.univ.image P.value
def switches (x : Occ j k) : Prop :=
  ∃ a b, Incident a x.2 ∧ Incident b x.2 ∧ P.partner x.1 a ≠ P.partner x.1 b

noncomputable def verticalCuts : Finset (Fin 4 × Fin (j+1) × Fin k) :=
  Finset.univ.filter fun x => P.partner x.1 (x.2.1,x.2.2.castSucc) ≠ P.partner x.1 (x.2.1,x.2.2.succ)

noncomputable def horizontalCuts : Finset (Fin 4 × Fin j) :=
  Finset.univ.filter fun x => P.partner x.1 (x.2.castSucc,0) ≠ P.partner x.1 (x.2.succ,0)

private noncomputable def switched : Finset (Occ j k) := Finset.univ.filter P.switches
private noncomputable def fiber (i : Fin d) : Finset (Occ j k) := Finset.univ.filter (P.value · = i)

private theorem two {i : Fin d} (hi : i∈P.used) : 2≤(P.fiber i).card := by
  obtain ⟨⟨c,v⟩,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨a,ha⟩ := column_incident v
  obtain ⟨w,hw⟩ := P.matched c a v ha
  have hn : (c,v) ≠ (P.partner c a,w) := fun h => P.other c a (congrArg Prod.fst h).symm
  have hsub : {(c,v),(P.partner c a,w)} ⊆ P.fiber (P.value (c,v)) := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
  simpa [hn] using Finset.card_le_card hsub

private theorem three (x : Occ j k) (h : P.switches x) : 3≤(P.fiber (P.value x)).card := by
  rcases x with ⟨c,v⟩
  obtain ⟨a,b,ha,hb,hab⟩ := h
  obtain ⟨w,hw⟩ := P.matched c a v ha
  obtain ⟨y,hy⟩ := P.matched c b v hb
  have h₁ : (c,v) ≠ (P.partner c a,w) := fun h => P.other c a (congrArg Prod.fst h).symm
  have h₂ : (c,v) ≠ (P.partner c b,y) := fun h => P.other c b (congrArg Prod.fst h).symm
  have h₃ : (P.partner c a,w) ≠ (P.partner c b,y) := fun h => hab (congrArg Prod.fst h)
  have hsub : {(c,v),(P.partner c a,w),(P.partner c b,y)} ⊆ P.fiber (P.value (c,v)) := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  simpa [h₁,h₂,h₃] using Finset.card_le_card hsub

private theorem cut_slots : 2*P.verticalCuts.card+P.horizontalCuts.card ≤ P.switched.card := by
  let Vert := {x // x∈P.verticalCuts}
  let Horiz := {x // x∈P.horizontalCuts}
  let F : (Vert × Bool) ⊕ Horiz → {x // x∈P.switched} := fun p => match p with
    | .inl ⟨a,b⟩ => ⟨(a.val.1,.inr (.inl (a.val.2.1,a.val.2.2,b))),Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,_,_,Incident.upper _ _ _,Incident.lower _ _ _,(Finset.mem_filter.mp a.property).2⟩⟩
    | .inr a => ⟨(a.val.1,.inl a.val.2.castSucc.succ),Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,_,_,Incident.right _,Incident.left a.val.2.succ,(Finset.mem_filter.mp a.property).2⟩⟩
  have hinj : Function.Injective F := by
    rintro (⟨⟨⟨c,i,h⟩,hc⟩,b⟩ | ⟨⟨c,i⟩,hc⟩) (⟨⟨⟨e,l,t⟩,he⟩,v⟩ | ⟨⟨e,l⟩,he⟩) hEq
    all_goals have hh := congrArg Subtype.val hEq
    all_goals simp [F] at hh
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := hh
      rfl
    · obtain ⟨rfl,rfl⟩ := hh
      rfl
  have hh := Fintype.card_le_of_injective F hinj
  simpa [Vert,Horiz,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm] using hh

private theorem used_le : P.used.card≤4*((j+1)*(k+1))+2 := by
  have hs : ∑ _∈P.used, 2 ≤ ∑ i∈P.used,(P.fiber i).card := Finset.sum_le_sum fun i hi => P.two hi
  have he : (Finset.univ : Finset (Occ j k)).card=∑ i∈P.used,(P.fiber i).card :=
    Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  rw [←he,Finset.sum_const] at hs
  change P.used.card*2 ≤ Fintype.card (Occ j k) at hs
  have ht : Fintype.card (Occ j k)=4*(2*((j+1)*(k+1))+1) := by
    simp [Occ,Column,Fintype.card_sum,Fintype.card_prod]
    ring
  rw [ht] at hs
  omega

/-- A switch of partner between two successive squares of a stem costs
two occurrences in multiply visited column classes. If `z` labels have
been lost relative to a complete pairing of four words, the weighted
number of cut links is at most `6z`. -/
theorem switch_deficit (z : ℕ) (hz : P.used.card+z=4*((j+1)*(k+1))+2) :
    2*P.verticalCuts.card + P.horizontalCuts.card ≤ 6*z := by
  have hsplit (s : Finset (Occ j k)) : s.card = ∑ i∈P.used,(s.filter (P.value · = i)).card :=
    Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  have hf (i : Fin d) (hi : i∈P.used) :
      (P.switched.filter (P.value · = i)).card + 6 ≤ 3*(P.fiber i).card := by
    by_cases hn : (P.switched.filter (P.value · = i)).Nonempty
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hx
      have h3 := P.three x (Finset.mem_filter.mp hs).2
      rw [he] at h3
      have hsub : P.switched.filter (P.value · = i) ⊆ P.fiber i :=
        fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
      have hc := Finset.card_le_card hsub
      omega
    · have hh := P.two hi
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
      omega
  have hsum := Finset.sum_le_sum hf
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum,←hsplit P.switched] at hsum
  have htotal := hsplit (Finset.univ : Finset (Occ j k))
  change _ = ∑ i∈P.used,(P.fiber i).card at htotal
  rw [←htotal] at hsum
  have hcard : (Finset.univ : Finset (Occ j k)).card = 4*(2*((j+1)*(k+1))+1) := by
    simp [Occ,Column,Fintype.card_sum,Fintype.card_prod]
    ring
  rw [hcard] at hsum
  simp only [nsmul_eq_mul] at hsum
  change P.switched.card + P.used.card*6 ≤ 3*(4*(2*((j+1)*(k+1))+1)) at hsum
  have hc := P.cut_slots
  omega

end Labels

/-- An occurrence of a tensor square in the four copies of the trace. -/
abbrev Row (j k : ℕ) := Fin 4 × Square j k
abbrev Slot {j k : ℕ} (r : Row j k) := {v : Column j k // Incident r.2 v}
abbrev RawPairing (j k : ℕ) :=
  (p : Equiv.Perm (Row j k)) × (∀ r, Slot r ≃ Slot (p r))

/-- The distinguished Hermite-square column of a terminal row. -/
def tagged {j k : ℕ} : Column j k → Bool
  | .inr (.inr _) => true
  | _ => false

/-- A Gaussian Wick pairing of tensor rows, with the associated slot
bijections. The distinguished column of a terminal row must be preserved. -/
def WickPairing (j k : ℕ) := {p : RawPairing j k //
  ∀ r, (p.1 r).1≠r.1 ∧ p.1 (p.1 r)=r ∧ ∀ x : Slot r,
    tagged (p.2 r x).val=tagged x.val ∧ (p.2 (p.1 r) (p.2 r x)).val=x.val}

instance (j k : ℕ) : Finite (WickPairing j k) := by
  unfold WickPairing RawPairing
  infer_instance

namespace WickPairing
variable {j k : ℕ} (W : WickPairing j k)

def tracePartner (c : Fin 4) : Fin 4 :=
  if c=0 then 1 else if c=1 then 0 else if c=2 then 3 else 2
def outside (right : Bool) : Fin (j+2) := if right then Fin.last (j+1) else 0

/-- Equality constraints of the four-copy diagram, including both
ends of each of the two closed traces. -/
inductive Join : Occ j k → Occ j k → Prop
  | matched (r : Row j k) (x : Slot r) :
      Join (r.1,x.val) ((W.val.1 r).1,(W.val.2 r x).val)
  | boundary (c : Fin 4) (right : Bool) :
      Join (c,.inl (outside right)) (tracePartner c,.inl (outside right))

abbrev Class := Quot (Join W)
private noncomputable instance : Fintype W.Class := Fintype.ofFinite _
def classOf (x : Occ j k) : W.Class := Quot.mk _ x

/-- An abstract diagram is discarded if its mandatory identifications
collide two distinct column slots of one copy. -/
def Valid : Prop := ∀ c : Fin 4, Function.Injective (fun v : Column j k => W.classOf (c,v))

private noncomputable def numbered : W.Class ≃ Fin (Nat.card W.Class) :=
  Fintype.equivFinOfCardEq (by rw [Nat.card_eq_fintype_card])

noncomputable def labels (hv : W.Valid) : Labels j k (Nat.card W.Class) where
  col c := ⟨fun v => W.numbered (W.classOf (c,v)),W.numbered.injective.comp (hv c)⟩
  partner c a := (W.val.1 (c,a)).1
  other c a := (W.property (c,a)).1
  matched c a v h := by
    let x : Slot (c,a) := ⟨v,h⟩
    refine ⟨(W.val.2 (c,a) x).val,?_⟩
    exact congrArg W.numbered (Quot.sound (Join.matched (W:=W) (c,a) x)).symm

private theorem used_all (hv : W.Valid) : (W.labels hv).used=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro q
  obtain ⟨c,hc⟩ := W.numbered.surjective q
  obtain ⟨x,rfl⟩ := Quot.exists_rep c
  exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hc⟩

/-- The weighted cut bound for a concrete slot Wick diagram, with the
deficit computed from its mandatory trace and covariance identifications. -/
theorem switch_deficit (hv : W.Valid) (z : ℕ)
    (hz : Nat.card W.Class+z=4*((j+1)*(k+1))+2) :
    2*(W.labels hv).verticalCuts.card+(W.labels hv).horizontalCuts.card≤6*z := by
  apply (W.labels hv).switch_deficit
  simpa only [W.used_all hv,Finset.card_univ,Fintype.card_fin] using hz

theorem class_le (hv : W.Valid) : Nat.card W.Class≤4*((j+1)*(k+1))+2 := by
  simpa only [W.used_all hv,Finset.card_univ,Fintype.card_fin] using (W.labels hv).used_le

/-- Labelings of the quotient are precisely the assignments of physical
column labels that satisfy every matched slot and trace-end constraint. -/
def labelEquiv (d : ℕ) : (W.Class → Fin d) ≃
    {f : Occ j k → Fin d // ∀ x y, W.Join x y → f x=f y} where
  toFun f := ⟨fun x => f (W.classOf x),fun _ _ h => congrArg f (Quot.sound h)⟩
  invFun f := Quot.lift f.val f.property
  left_inv _ := funext fun q => Quot.inductionOn q fun _ => rfl
  right_inv _ := rfl

/-- Columns shared by two squares of a single comb. -/
noncomputable def shared (a b : Square j k) : Finset (Column j k) :=
  Finset.univ.filter fun v => Incident a v ∧ Incident b v

theorem horizontal_slot (a : Square j k) (v : Fin (j+2)) :
    Incident a (.inl v) ↔ a.2=0 ∧ (a.1.val=v.val ∨ a.1.val+1=v.val) := by
  rcases a with ⟨i,h⟩
  constructor
  · intro ht
    cases ht <;> simp
  · rintro ⟨rfl,hv | hv⟩
    · have he : i.castSucc=v := Fin.ext hv
      exact he ▸ Incident.left i
    · have he : i.succ=v := Fin.ext hv
      exact he ▸ Incident.right i

theorem vertical_slot (a : Square j k) (i : Fin (j+1)) (h : Fin k) (b : Bool) :
    Incident a (.inr (.inl (i,h,b))) ↔ a.1=i ∧ (a.2.val=h.val ∨ a.2.val=h.val+1) := by
  rcases a with ⟨u,t⟩
  constructor
  · intro ht
    cases ht <;> simp
  · rintro ⟨rfl,ht | ht⟩
    · have he : t=h.castSucc := Fin.ext ht
      exact he ▸ Incident.upper _ _ _
    · have he : t=h.succ := Fin.ext ht
      exact he ▸ Incident.lower _ _ _

theorem terminal_slot (a : Square j k) (i : Fin (j+1)) :
    Incident a (.inr (.inr i)) ↔ a=(i,Fin.last k) := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Incident.terminal _

private theorem mem_shared (a b : Square j k) (v : Column j k) :
    v∈shared a b ↔ Incident a v ∧ Incident b v := by simp [shared]

private theorem shared_symm (a b : Square j k) : shared a b=shared b a := by
  ext v
  simp only [mem_shared,and_comm]

theorem shared_horizontal (e : Fin j) :
    shared (k:=k) (e.castSucc,0) (e.succ,0)={.inl e.castSucc.succ} := by
  ext v
  rcases v with v | ⟨i,h,b⟩ | i
  · simp only [mem_shared,horizontal_slot,true_and,Finset.mem_singleton,Sum.inl.injEq,
      Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega
  · simp only [mem_shared,vertical_slot,Finset.mem_singleton,reduceCtorEq,iff_false,
      Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega
  · simp only [mem_shared,terminal_slot,Finset.mem_singleton,reduceCtorEq,iff_false,
      Prod.mk.injEq,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega

theorem shared_vertical (i : Fin (j+1)) (e : Fin k) :
    shared (i,e.castSucc) (i,e.succ)={.inr (.inl (i,e,false)),.inr (.inl (i,e,true))} := by
  ext v
  rcases v with v | ⟨l,h,b⟩ | l
  · constructor
    · intro hv
      have h := ((horizontal_slot _ _).1 ((mem_shared _ _ _).1 hv).2).1
      exact False.elim (Fin.succ_ne_zero e h)
    · simp
  · cases b <;>
      simp only [mem_shared,vertical_slot,Finset.mem_insert,Finset.mem_singleton,Sum.inr.injEq,
        Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc,
        reduceCtorEq,and_false,and_true,false_or,or_false] <;> omega
  · simp only [mem_shared,terminal_slot,Finset.mem_insert,Finset.mem_singleton,Sum.inr.injEq,
      reduceCtorEq,or_self,iff_false,Prod.mk.injEq,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega

private def unordered {α : Type*} (a b u v : α) := (a=u ∧ b=v) ∨ (a=v ∧ b=u)

def Horizontal (a b : Square j k) : Prop :=
  ∃ e : Fin j, unordered a b (e.castSucc,0) (e.succ,0)

def Vertical (a b : Square j k) : Prop :=
  ∃ i : Fin (j+1), ∃ e : Fin k, unordered a b (i,e.castSucc) (i,e.succ)

private theorem top_next {i l : Fin (j+1)} (hi : i.val+1=l.val) :
    Horizontal (k:=k) (i,0) (l,0) := by
  let e : Fin j := ⟨i.val,by have := l.isLt; omega⟩
  exact ⟨e,Or.inl ⟨Prod.ext (Fin.ext rfl) rfl,Prod.ext (Fin.ext hi.symm) rfl⟩⟩

private theorem arm_next (i : Fin (j+1)) {h t : Fin (k+1)} (he : h.val+1=t.val) :
    Vertical (i,h) (i,t) := by
  let e : Fin k := ⟨h.val,by have := t.isLt; omega⟩
  exact ⟨i,e,Or.inl ⟨Prod.ext rfl (Fin.ext rfl),Prod.ext rfl (Fin.ext he.symm)⟩⟩

theorem horizontal_coords (a b : Square j k) :
    Horizontal a b ↔ a.2.val=0 ∧ b.2.val=0 ∧ consecutive a.1.val b.1.val := by
  constructor
  · rintro ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    exacts [⟨rfl,rfl,Or.inl rfl⟩,⟨rfl,rfl,Or.inr rfl⟩]
  · rcases a with ⟨i,t⟩
    rcases b with ⟨l,u⟩
    rintro ⟨ht,hu,h | h⟩
    all_goals
      have ht' : t=0 := Fin.ext ht
      have hu' : u=0 := Fin.ext hu
      subst t
      subst u
    · exact top_next h
    · obtain ⟨e,he | he⟩ := top_next (k:=k) h
      exacts [⟨e,Or.inr he.symm⟩,⟨e,Or.inl he.symm⟩]

theorem vertical_coords (a b : Square j k) :
    Vertical a b ↔ a.1.val=b.1.val ∧ consecutive a.2.val b.2.val := by
  constructor
  · rintro ⟨i,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    exacts [⟨rfl,Or.inl rfl⟩,⟨rfl,Or.inr rfl⟩]
  · rcases a with ⟨i,t⟩
    rcases b with ⟨l,u⟩
    rintro ⟨he,h | h⟩
    all_goals
      have hil : i=l := Fin.ext he
      subst l
    · exact arm_next i h
    · obtain ⟨i',e,h' | h'⟩ := arm_next i h
      exacts [⟨i',e,Or.inr h'.symm⟩,⟨i',e,Or.inl h'.symm⟩]

private theorem touching {a b : Square j k} (hne : a≠b) (h : (shared a b).Nonempty) :
    Horizontal a b ∨ Vertical a b := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨ha,hb⟩ := (mem_shared a b v).1 hv
  rcases a with ⟨i,t⟩
  rcases b with ⟨l,u⟩
  rcases v with v | ⟨p,q,o⟩ | p
  · obtain ⟨ht,h₁⟩ := (horizontal_slot _ _).1 ha
    obtain ⟨hu,h₂⟩ := (horizontal_slot _ _).1 hb
    change t=0 at ht
    change u=0 at hu
    subst t
    subst u
    have hn : i.val≠l.val := fun he => hne (Prod.ext (Fin.ext he) rfl)
    change i.val=v.val ∨ i.val+1=v.val at h₁
    change l.val=v.val ∨ l.val+1=v.val at h₂
    rcases (show i.val+1=l.val ∨ l.val+1=i.val by omega) with he | he
    · exact Or.inl (top_next he)
    · obtain ⟨e,h' | h'⟩ := top_next (k:=k) he
      exacts [Or.inl ⟨e,Or.inr h'.symm⟩,Or.inl ⟨e,Or.inl h'.symm⟩]
  · obtain ⟨ht,h₁⟩ := (vertical_slot _ _ _ _).1 ha
    obtain ⟨hu,h₂⟩ := (vertical_slot _ _ _ _).1 hb
    change i=p at ht
    change l=p at hu
    subst i
    subst l
    have hn : t.val≠u.val := fun he => hne (Prod.ext rfl (Fin.ext he))
    change t.val=q.val ∨ t.val=q.val+1 at h₁
    change u.val=q.val ∨ u.val=q.val+1 at h₂
    rcases (show t.val+1=u.val ∨ u.val+1=t.val by omega) with he | he
    · exact Or.inr (arm_next p he)
    · obtain ⟨p',e,h' | h'⟩ := arm_next p he
      exacts [Or.inr ⟨p',e,Or.inr h'.symm⟩,Or.inr ⟨p',e,Or.inl h'.symm⟩]
  · exact False.elim (hne (((terminal_slot _ _).1 ha).trans ((terminal_slot _ _).1 hb).symm))

private theorem hcard {a b : Square j k} (hh : Horizontal a b) : (shared a b).card=1 := by
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := hh
  · rw [shared_horizontal,Finset.card_singleton]
  · rw [shared_symm,shared_horizontal,Finset.card_singleton]

private theorem vcard {a b : Square j k} (hh : Vertical a b) : (shared a b).card=2 := by
  obtain ⟨i,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := hh
  · simp [shared_vertical]
  · rw [shared_symm]
    simp [shared_vertical]

theorem shared_card_one {a b : Square j k} (hne : a≠b) :
    (shared a b).card=1 ↔ Horizontal a b := by
  refine ⟨fun h => ?_,hcard⟩
  rcases touching hne (Finset.card_pos.mp (by omega)) with hh | hv
  · exact hh
  · have := vcard hv
    omega

theorem shared_card_two {a b : Square j k} (hne : a≠b) :
    (shared a b).card=2 ↔ Vertical a b := by
  refine ⟨fun h => ?_,vcard⟩
  rcases touching hne (Finset.card_pos.mp (by omega)) with hh | hv
  · have := hcard hh
    omega
  · exact hv

private noncomputable def rowClasses (r : Row j k) : Finset W.Class :=
  Finset.univ.image fun x : Slot r => W.classOf (r.1,x.val)

private theorem mate_classes (r : Row j k) : W.rowClasses (W.val.1 r)=W.rowClasses r := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨x,rfl⟩ := (W.val.2 r).surjective y
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,Quot.sound (Join.matched r x)⟩
  · intro hc
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨W.val.2 r x,Finset.mem_univ _,(Quot.sound (Join.matched r x)).symm⟩

private theorem overlap_card (hv : W.Valid) (c : Fin 4) (a b : Square j k) :
    (W.rowClasses (c,a) ∩ W.rowClasses (c,b)).card=(shared a b).card := by
  classical
  have he : W.rowClasses (c,a) ∩ W.rowClasses (c,b) =
      (shared a b).image (fun v => W.classOf (c,v)) := by
    ext t
    constructor
    · intro ht
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp ht
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hb
      have hxy : y.val=x.val := hv c hy
      exact Finset.mem_image.mpr ⟨x.val,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,x.property,hxy ▸ y.property⟩,rfl⟩
    · intro ht
      obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hv').2
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨⟨v,ha⟩,Finset.mem_univ _,rfl⟩,
        Finset.mem_image.mpr ⟨⟨v,hb⟩,Finset.mem_univ _,rfl⟩⟩
  rw [he,Finset.card_image_of_injective _ (hv c)]

/-- If two squares of a copy have the same partner copy, the two matched
squares have exactly the same number of shared column slots. -/
theorem matched_shared_card (hv : W.Valid) (c : Fin 4) (a b : Square j k)
    (h : (W.val.1 (c,a)).1=(W.val.1 (c,b)).1) :
    (shared (W.val.1 (c,a)).2 (W.val.1 (c,b)).2).card=(shared a b).card := by
  have ha := W.mate_classes (c,a)
  have hb := W.mate_classes (c,b)
  cases hxa : W.val.1 (c,a) with | mk ca x =>
   cases hya : W.val.1 (c,b) with | mk cb y =>
    rw [hxa,hya] at h
    rw [hxa] at ha
    rw [hya] at hb
    change ca=cb at h
    subst cb
    rw [←W.overlap_card hv ca x y,ha,hb,W.overlap_card hv]

/-- A column shared by two squares going to the same partner copy has
one target column, independent of which matched square is used. -/
theorem shared_slot_agrees (hv : W.Valid) (r s : Row j k) (hc : r.1=s.1)
    (hp : (W.val.1 r).1=(W.val.1 s).1) (x : Slot r) (y : Slot s) (hxy : x.val=y.val) :
    (W.val.2 r x).val=(W.val.2 s y).val := by
  have h₁ := Quot.sound (Join.matched (W:=W) r x)
  have h₂ := Quot.sound (Join.matched (W:=W) s y)
  have h₃ : W.classOf (r.1,x.val)=W.classOf (s.1,y.val) := congrArg W.classOf (Prod.ext hc hxy)
  apply hv (W.val.1 r).1
  exact h₁.symm.trans (h₃.trans (h₂.trans (congrArg (fun c => W.classOf (c,(W.val.2 s y).val)) hp.symm)))

private noncomputable def commonMap (hv : W.Valid) (c : Fin 4) (a b : Square j k)
    (hp : (W.val.1 (c,a)).1=(W.val.1 (c,b)).1) :
    ↑(shared a b) → ↑(shared (W.val.1 (c,a)).2 (W.val.1 (c,b)).2) := fun x =>
  let z : Slot (c,a) := ⟨x.val,((mem_shared a b _).1 x.property).1⟩
  let t : Slot (c,b) := ⟨x.val,((mem_shared a b _).1 x.property).2⟩
  ⟨(W.val.2 (c,a) z).val,(mem_shared _ _ _).2 ⟨(W.val.2 _ z).property,
    (W.shared_slot_agrees hv (c,a) (c,b) rfl hp z t rfl).symm ▸ (W.val.2 _ t).property⟩⟩

/-- The actual slot data on an uncut vertical link is a bijection of its
two-element common-column sets. On an uncut horizontal link the same
bijection is unique. -/
noncomputable def sharedEquiv (hv : W.Valid) (c : Fin 4) (a b : Square j k)
    (hp : (W.val.1 (c,a)).1=(W.val.1 (c,b)).1) :
    ↑(shared a b) ≃ ↑(shared (W.val.1 (c,a)).2 (W.val.1 (c,b)).2) :=
  Equiv.ofBijective (W.commonMap hv c a b hp) ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
    intro x y he
    have he' := congrArg Subtype.val he
    let u : Slot (c,a) := ⟨x.val,((mem_shared _ _ _).1 x.property).1⟩
    let v : Slot (c,a) := ⟨y.val,((mem_shared _ _ _).1 y.property).1⟩
    exact Subtype.ext (congrArg (fun q : Slot (c,a) => q.val)
      ((W.val.2 _).injective (Subtype.ext he' : W.val.2 _ u=W.val.2 _ v))),
    by simpa only [Fintype.card_coe] using (W.matched_shared_card hv c a b hp).symm⟩)

theorem sharedEquiv_apply (hv : W.Valid) (c : Fin 4) (a b : Square j k)
    (hp : (W.val.1 (c,a)).1=(W.val.1 (c,b)).1) (x : ↑(shared a b)) :
    (W.sharedEquiv hv c a b hp x).val=
      (W.val.2 (c,a) ⟨x.val,((mem_shared _ _ _).1 x.property).1⟩).val := rfl

private def candidate (a : Square j k) (p : Bool×Bool) : Column j k :=
  if p.1 then
    if ht : a.2.val< k then .inr (.inl (a.1,⟨a.2.val,ht⟩,p.2)) else .inr (.inr a.1)
  else if ht : a.2.val=0 then
    .inl (if p.2 then a.1.succ else a.1.castSucc)
  else .inr (.inl (a.1,⟨a.2.val-1,by have := a.2.isLt; omega⟩,p.2))

private theorem candidate_covers {a : Square j k} {v : Column j k} (h : Incident a v) :
    ∃ p, candidate a p=v := by
  cases h with
  | left i => exact ⟨(false,false),by simp [candidate]⟩
  | right i => exact ⟨(false,true),by simp [candidate]⟩
  | upper i h b => exact ⟨(true,b),by simp [candidate,h.isLt]⟩
  | lower i h b => exact ⟨(false,b),by simp [candidate]⟩
  | terminal i => exact ⟨(true,false),by simp [candidate]⟩

private theorem candidate_incident (a : Square j k) (q : Bool×Bool) : Incident a (candidate a q) := by
  rcases a with ⟨i,t⟩
  rcases q with ⟨b,o⟩
  cases b
  · by_cases ht : t.val=0
    · have he : t=0 := Fin.ext ht
      subst t
      cases o
      exacts [Incident.left i,Incident.right i]
    · let e : Fin k := ⟨t.val-1,by have := t.isLt; omega⟩
      have he : e.succ=t := Fin.ext (by change t.val-1+1=t.val; omega)
      simpa [candidate,ht,e] using (show Incident (i,t) (.inr (.inl (i,e,o))) from
        he ▸ Incident.lower i e o)
  · by_cases ht : t.val< k
    · let e : Fin k := ⟨t.val,ht⟩
      have he : e.castSucc=t := Fin.ext rfl
      simpa [candidate,ht,e] using (show Incident (i,t) (.inr (.inl (i,e,o))) from
        he ▸ Incident.upper i e o)
    · have he : t=Fin.last k := Fin.ext (by change t.val=k; have := t.isLt; omega)
      subst t
      simpa [candidate] using Incident.terminal (k:=k) i

private theorem candidate_different (a : Square j k) (o b : Bool) :
    candidate a (false,o)≠candidate a (true,b) := by
  rcases a with ⟨i,t⟩
  intro he
  cases o <;> simp only [candidate,Bool.false_eq_true,ite_false,ite_true] at he <;>
    split_ifs at he <;>
    simp only [reduceCtorEq,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff] at he <;> omega

theorem slot_card_ge_three (r : Row j k) : 3≤ Fintype.card (Slot r) := by
  classical
  let a := r.2
  have he : candidate a (false,false)≠candidate a (false,true) := by
    by_cases h : a.2.val=0 <;> simp [candidate,h,Fin.ext_iff]
  have h₁ := candidate_different a false false
  have h₂ := candidate_different a true false
  let S : Finset (Column j k) := {candidate a (false,false),candidate a (false,true),candidate a (true,false)}
  have hS : S.card=3 := by simp [S,he,h₁,h₂]
  have hs : S⊆Finset.univ.filter (Incident r.2) := by
    intro t ht
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,candidate_incident _ _⟩
  rw [Fintype.card_subtype,←hS]
  exact Finset.card_le_card hs

theorem slot_card_le_four (r : Row j k) : Fintype.card (Slot r)≤4 := by
  classical
  rw [Fintype.card_subtype]
  have hs : Finset.univ.filter (Incident r.2)⊆Finset.univ.image (candidate r.2) := by
    intro v hv
    obtain ⟨p,hp⟩ := candidate_covers (Finset.mem_filter.mp hv).2
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp⟩
  exact (Finset.card_le_card hs).trans ((Finset.card_image_le).trans (by decide))

theorem slot_card_exact (r : Row j k) :
    Fintype.card (Slot r)=if r.2.2=Fin.last k then 3 else 4 := by
  classical
  let a := r.2
  have hi : candidate a (false,false)≠candidate a (false,true) := by
    by_cases h : a.2.val=0 <;> simp [candidate,h,Fin.ext_iff]
  have hx := candidate_different a
  by_cases h : r.2.2=Fin.last k
  · rw [ite_eq_left h]
    apply Nat.le_antisymm _ (slot_card_ge_three r)
    let S : Finset (Column j k) := {candidate a (false,false),candidate a (false,true),candidate a (true,false)}
    have hs : S.card=3 := by simp [S,hi,hx]
    have hn : ¬a.2.val< k := by change ¬r.2.2.val< k; rw [h]; exact lt_irrefl k
    have he : candidate a (true,true)=candidate a (true,false) := by simp [candidate,hn]
    rw [Fintype.card_subtype,←hs]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨⟨b,o⟩,rfl⟩ := candidate_covers (Finset.mem_filter.mp hv).2
    change candidate a (b,o)∈S
    cases b <;> cases o <;> simp [S,he]
  · rw [ite_eq_right h]
    apply Nat.le_antisymm (slot_card_le_four r)
    have ht : a.2.val< k := by
      have hn : a.2.val≠k := fun hh => h (Fin.ext hh)
      have he := a.2.isLt
      omega
    have ho : candidate a (true,false)≠candidate a (true,true) := by simp [candidate,ht]
    let S : Finset (Column j k) :=
      {candidate a (false,false),candidate a (false,true),candidate a (true,false),candidate a (true,true)}
    have hs : S.card=4 := by simp [S,hi,hx,ho]
    rw [Fintype.card_subtype]
    apply hs.ge.trans
    apply Finset.card_le_card
    intro v hv
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,candidate_incident _ _⟩

private theorem equiv_card_le {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (h : Fintype.card α≤ n) : Nat.card (α ≃ β) ≤ n.factorial := by
  classical
  by_cases he : Nonempty (α ≃ β)
  · let e := Classical.choice he
    let f : (α ≃ β) ↪ Equiv.Perm α := ⟨fun q => q.trans e.symm,fun x y he => Equiv.ext fun t =>
      e.symm.injective (congrArg (fun q : Equiv.Perm α => q t) he)⟩
    calc _ ≤ Nat.card (Equiv.Perm α) := Nat.card_le_card_of_injective _ f.injective
         _ = (Fintype.card α).factorial := by rw [Nat.card_eq_fintype_card,Fintype.card_perm]
         _ ≤ _ := Nat.factorial_le h
  · let : IsEmpty (α ≃ β) := not_nonempty_iff.mp he
    simp

theorem slot_equiv_count (r s : Row j k) : Nat.card (Slot r ≃ Slot s)≤24 :=
  equiv_card_le (n:=4) (slot_card_le_four r)

end WickPairing

/-- The permutation of *all* components fits the cut-position budget.
Using the full factorial avoids choosing one member of each reciprocal
pair of components. -/
private theorem shifted_factorial (L : ℕ) :
    (L+4).factorial ≤ 24*5^L*L.factorial := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [show L+1+4=(L+4)+1 by omega,Nat.factorial_succ (L+4),pow_succ,Nat.factorial_succ L]
    calc _ ≤ (5*(L+1))*(24*5^L*L.factorial) :=
          Nat.mul_le_mul (by omega) ih
         _ = _ := by ring

private theorem cut_permutation_count (R J D Q : ℕ) :
    (4*R).choose D * (4*J).choose Q * (D+Q+4).factorial ≤
      24*40^(D+Q)*R^D*J^Q := by
  have hF : (D+Q).factorial = (D+Q).choose D * D.factorial * Q.factorial := by
    simpa only [Nat.add_sub_cancel_left] using
      (Nat.choose_mul_factorial_mul_factorial (show D≤ D+Q by omega)).symm
  have hD : D.factorial*(4*R).choose D ≤ (4*R)^D := by
    rw [←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have hQ : Q.factorial*(4*J).choose Q ≤ (4*J)^Q := by
    rw [←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have hf := shifted_factorial (D+Q)
  rw [hF] at hf
  calc _ ≤ (4*R).choose D*(4*J).choose Q*
          (24*5^(D+Q)*((D+Q).choose D*D.factorial*Q.factorial)) :=
            Nat.mul_le_mul_left _ hf
       _ = 24*5^(D+Q)*((D+Q).choose D*(D.factorial*(4*R).choose D)*(Q.factorial*(4*J).choose Q)) := by ring
       _ ≤ 24*5^(D+Q)*(2^(D+Q)*(4*R)^D*(4*J)^Q) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) hD) hQ)
       _ = _ := by
         rw [show (40:ℕ)=5*2*4 by decide]
         simp only [mul_pow,pow_add]
         ring

theorem cut_positions_at_deficit {R J D Q z : ℕ} (hR : 0< R) (hJ : J^2≤ R)
    (hz : 2*D+Q≤6*z) :
    (4*R).choose D*(4*J).choose Q*(D+Q+4).factorial ≤ 24*40^(D+Q)*R^(3*z) := by
  have hsq : (R^D*J^Q)^2 ≤ (R^(3*z))^2 := by
    calc _ = R^(2*D)*(J^2)^Q := by simp only [mul_pow,←pow_mul,Nat.mul_comm D 2,Nat.mul_comm Q 2]
         _ ≤ R^(2*D)*R^Q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hJ _)
         _ ≤ _ := by
           rw [←pow_add,←pow_mul]
           apply Nat.pow_le_pow_right hR
           omega
  have h' : R^D*J^Q ≤ R^(3*z) := by
    by_contra! hh
    have he := Nat.pow_lt_pow_left hh (by decide : 2≠0)
    omega
  exact (cut_permutation_count R J D Q).trans ((show 24*40^(D+Q)*R^D*J^Q =
    24*40^(D+Q)*(R^D*J^Q) by ring).le.trans (Nat.mul_le_mul_left _ h'))

/-- An injective walk with unit steps on an integer interval cannot turn. -/
private theorem line_walk {n : ℕ} (a : ℕ → ℕ)
    (step : ∀ i, i< n → consecutive (a i) (a (i+1)))
    (noback : ∀ i, i+2≤ n → a i ≠ a (i+2)) :
    (∀ i, i≤ n → a i = a 0+i) ∨ (∀ i, i≤ n → a i+i = a 0) := by
  by_cases hn : n=0
  · subst n
    exact Or.inl fun i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; simp
  have s0 := step 0 (by omega)
  rcases s0 with h | h
  · have hs (i : ℕ) (hi : i< n) : a i+1=a (i+1) := by
      induction i with
      | zero => exact h
      | succ i ih =>
        have hp := ih (by omega)
        rcases step (i+1) hi with hh | hh
        · exact hh
        · have he := noback i (by omega)
          change a (i+2)+1=a (i+1) at hh
          omega
    left
    intro i hi
    induction i with
    | zero => simp
    | succ i ih => have hp := hs i (by omega); have he := ih (by omega); omega
  · have hs (i : ℕ) (hi : i< n) : a (i+1)+1=a i := by
      induction i with
      | zero => exact h
      | succ i ih =>
        have hp := ih (by omega)
        rcases step (i+1) hi with hh | hh
        · have he := noback i (by omega)
          change a (i+1)+1=a (i+2) at hh
          omega
        · exact hh
    right
    intro i hi
    induction i with
    | zero => simp
    | succ i ih => have hp := hs i (by omega); have he := ih (by omega); omega

private theorem line_walk_onto {n m : ℕ} (a : ℕ → ℕ)
    (step : ∀ i, i< n → consecutive (a i) (a (i+1)))
    (noback : ∀ i, i+2≤ n → a i ≠ a (i+2))
    (range : ∀ i, i≤ n → a i≤ m)
    (onto : ∀ t, t≤ m → ∃ i, i≤ n ∧ a i=t) :
    (∀ i, i≤ n → a i=i) ∨ (∀ i, i≤ n → a i+i=m) := by
  rcases line_walk a step noback with up | down
  · obtain ⟨i,hi,he⟩ := onto 0 (Nat.zero_le _)
    have h := up i hi
    exact Or.inl fun t ht => by have hh := up t ht; omega
  · obtain ⟨i,hi,he⟩ := onto m le_rfl
    have h := down i hi
    have h0 := range 0 (Nat.zero_le _)
    exact Or.inr fun t ht => by have hh := down t ht; omega

/-- A connected component of a cut comb, after indexing its horizontal
interval from zero and each successive vertical arm from its lower end.
Width zero covers a detached segment of one stem as well. -/
structure Piece where
  width : ℕ
  height : ℕ → ℕ

namespace Piece

abbrev Node (P : Piece) := {p : ℕ×ℕ // p.1≤ P.width ∧ p.2≤ P.height p.1}
def horizontal {P : Piece} (x y : P.Node) : Prop :=
  x.val.2=0 ∧ y.val.2=0 ∧ consecutive x.val.1 y.val.1
def vertical {P : Piece} (x y : P.Node) : Prop :=
  x.val.1=y.val.1 ∧ consecutive x.val.2 y.val.2
def spine (P : Piece) (i : ℕ) (hi : i≤ P.width) : P.Node := ⟨(i,0),hi,Nat.zero_le _⟩

structure Iso (P Q : Piece) where
  map : P.Node ≃ Q.Node
  hor : ∀ x y, horizontal (map x) (map y) ↔ horizontal x y
  vert : ∀ x y, vertical (map x) (map y) ↔ vertical x y

namespace Iso
variable {P Q : Piece} (F : Iso P Q)

def inverse : Iso Q P where
  map := F.map.symm
  hor x y := by simpa only [Equiv.apply_symm_apply] using (F.hor (F.map.symm x) (F.map.symm y)).symm
  vert x y := by simpa only [Equiv.apply_symm_apply] using (F.vert (F.map.symm x) (F.map.symm y)).symm

private theorem spine_neighbor (hP : 0< P.width) (i : ℕ) (hi : i≤ P.width) :
    ∃ y, horizontal (P.spine i hi) y := by
  cases i with
  | zero => exact ⟨P.spine 1 hP,rfl,rfl,Or.inl rfl⟩
  | succ i => exact ⟨P.spine i (by omega),rfl,rfl,Or.inr rfl⟩

private theorem spine_image (hP : 0< P.width) (i : ℕ) (hi : i≤ P.width) :
    (F.map (P.spine i hi)).val.2=0 := by
  obtain ⟨y,hy⟩ := spine_neighbor hP i hi
  exact ((F.hor _ _).mpr hy).1

include F in
private theorem positive_width (hP : 0< P.width) : 0< Q.width := by
  obtain ⟨y,hy⟩ := spine_neighbor hP 0 (Nat.zero_le _)
  let x := P.spine 0 (Nat.zero_le _)
  have he := ((F.hor x y).mpr hy).2.2
  have h₁ := (F.map x).property.1
  have h₂ := (F.map y).property.1
  rcases he with h | h <;> omega

private def spineX (i : ℕ) := if hi : i≤ P.width then (F.map (P.spine i hi)).val.1 else 0

private theorem spine_walk (hP : 0< P.width) :
    (∀ i, i≤ P.width → F.spineX i=i) ∨
    (∀ i, i≤ P.width → F.spineX i+i=Q.width) := by
  apply line_walk_onto
  · intro i hi
    have hi' : i≤ P.width := hi.le
    have hs : i+1≤ P.width := hi
    simpa only [spineX,dite_eq_left hi',dite_eq_left hs] using
      ((F.hor (P.spine i hi') (P.spine (i+1) hs)).mpr ⟨rfl,rfl,Or.inl rfl⟩).2.2
  · intro i hi he
    have hi' : i≤ P.width := by omega
    simp only [spineX,dite_eq_left hi',dite_eq_left hi] at he
    have hx := F.map.injective (Subtype.ext (Prod.ext he
      ((F.spine_image hP i hi').trans (F.spine_image hP (i+2) hi).symm)))
    have hx' := congrArg (fun x : P.Node => x.val.1) hx
    change i=i+2 at hx'
    omega
  · intro i hi
    rw [spineX,dite_eq_left hi]
    exact (F.map _).property.1
  · intro t ht
    let v := Q.spine t ht
    let x := F.map.symm v
    have hy : x.val.2=0 := F.inverse.spine_image (F.positive_width hP) t ht
    have hx : P.spine x.val.1 x.property.1=x := Subtype.ext (Prod.ext rfl hy.symm)
    refine ⟨x.val.1,x.property.1,?_⟩
    rw [spineX,dite_eq_left x.property.1,hx]
    change (F.map (F.map.symm v)).val.1=t
    rw [Equiv.apply_symm_apply]
    rfl

private def armPoint (i : ℕ) (hi : i≤ P.width) (t : ℕ) : P.Node :=
  if ht : t≤ P.height i then ⟨(i,t),hi,ht⟩ else P.spine i hi

private theorem arm_step (i : ℕ) (hi : i≤ P.width) (t : ℕ) (ht : t< P.height i) :
    vertical (F.map (armPoint i hi t)) (F.map (armPoint i hi (t+1))) := by
  apply (F.vert _ _).mpr
  simp only [armPoint,dite_eq_left ht.le,dite_eq_left (show t+1≤ P.height i from ht)]
  exact ⟨rfl,Or.inl rfl⟩

private theorem arm_x (i : ℕ) (hi : i≤ P.width) (t : ℕ) (ht : t≤ P.height i) :
    (F.map (armPoint i hi t)).val.1 = F.spineX i := by
  induction t with
  | zero => simp [armPoint,spineX,hi,spine]
  | succ t ih =>
    exact (F.arm_step i hi t ht).1.symm.trans (ih (by omega))

private theorem arm_noback (i : ℕ) (hi : i≤ P.width) (t : ℕ) (ht : t+2≤ P.height i) :
    (F.map (armPoint i hi t)).val.2 ≠ (F.map (armPoint i hi (t+2))).val.2 := by
  intro he
  have hx := (F.arm_x i hi t (by omega)).trans (F.arm_x i hi (t+2) ht).symm
  have hv := F.map.injective (Subtype.ext (Prod.ext hx he))
  have hh := congrArg (fun x : P.Node => x.val.2) hv
  simp only [armPoint,dite_eq_left (show t≤ P.height i by omega),dite_eq_left ht] at hh
  omega

private theorem height_image (hP : 0< P.width) (i : ℕ) (hi : i≤ P.width) (t : ℕ) (ht : t≤ P.height i) :
    (F.map (armPoint i hi t)).val.2 = t := by
  let a := fun r => (F.map (armPoint i hi r)).val.2
  have ha : a 0=0 := by simpa [a,armPoint,spine] using F.spine_image hP i hi
  rcases line_walk a (fun r hr => (F.arm_step i hi r hr).2) (F.arm_noback i hi) with h | h
  · exact (h t ht).trans (by rw [ha,zero_add])
  · have hh := h t ht
    change a t=t
    omega

include F in
private theorem width_zero (hP : P.width=0) : Q.width=0 := by
  by_contra! h
  have hh := F.inverse.positive_width (Nat.pos_of_ne_zero h)
  omega

private theorem single_arm (hP : P.width=0) :
    let a := fun t => (F.map (armPoint (P:=P) 0 (Nat.zero_le _) t)).val.2
    (∀ t, t≤ P.height 0 → a t=t) ∨ (∀ t, t≤ P.height 0 → a t+t=Q.height 0) := by
  intro a
  have hQ := F.width_zero hP
  have hz (x : Q.Node) : x.val.1=0 := by have h := x.property.1; omega
  apply line_walk_onto a (fun _ h => (F.arm_step 0 (Nat.zero_le _) _ h).2) (F.arm_noback 0 (Nat.zero_le _))
  · intro t _
    exact (F.map _).property.2.trans_eq (congrArg Q.height (hz _))
  · intro t ht
    let y : Q.Node := ⟨(0,t),Nat.zero_le _,ht⟩
    let x := F.map.symm y
    have hx : x.val.1=0 := by have h := x.property.1; omega
    have hbound : x.val.2≤ P.height 0 := x.property.2.trans_eq (congrArg P.height hx)
    refine ⟨x.val.2,hbound,?_⟩
    have he : armPoint (P:=P) 0 (Nat.zero_le _) x.val.2=x := by
      rw [armPoint,dite_eq_left hbound]
      exact Subtype.ext (Prod.ext hx.symm rfl)
    change (F.map (armPoint (P:=P) 0 (Nat.zero_le _) x.val.2)).val.2=t
    rw [he,show F.map x=y from F.map.apply_symm_apply y]

private def chart (P Q : Piece) (b : Bool) (x : P.Node) (y : Q.Node) : Prop :=
  if P.width=0 then y.val.1=0 ∧ (if b then y.val.2=x.val.2 else y.val.2+x.val.2=Q.height 0)
  else y.val.2=x.val.2 ∧ (if b then y.val.1=x.val.1 else y.val.1+x.val.1=Q.width)

private theorem classified : ∃ b, ∀ x, chart P Q b x (F.map x) := by
  by_cases hP : P.width=0
  · have hQ := F.width_zero hP
    rcases F.single_arm hP with h | h
    all_goals first | refine ⟨true,?_⟩; guard_hyp h : ∀ t, t≤ P.height 0 →
                          (F.map (armPoint 0 (Nat.zero_le _) t)).val.2=t
                    | refine ⟨false,?_⟩
    all_goals
      intro x
      have hx : x.val.1=0 := by have h := x.property.1; omega
      have hxy : (F.map x).val.1=0 := by have h := (F.map x).property.1; omega
      have ht := x.property.2.trans_eq (congrArg P.height hx)
      have he : armPoint (P:=P) 0 (Nat.zero_le _) x.val.2=x := by
        rw [armPoint,dite_eq_left ht]
        exact Subtype.ext (Prod.ext hx.symm rfl)
      have hh := h x.val.2 ht
      dsimp only at hh
      rw [he] at hh
      simpa only [chart,ite_eq_left hP,Bool.false_eq_true,ite_false,ite_true] using And.intro hxy hh
  · have hp := Nat.pos_of_ne_zero hP
    rcases F.spine_walk hp with h | h
    all_goals first | refine ⟨true,?_⟩; guard_hyp h : ∀ t, t≤ P.width → F.spineX t=t
                    | refine ⟨false,?_⟩
    all_goals
      intro x
      have he : armPoint x.val.1 x.property.1 x.val.2=x := by
        rw [armPoint,dite_eq_left x.property.2]
      have hy := F.height_image hp x.val.1 x.property.1 x.val.2 x.property.2
      have hx := F.arm_x x.val.1 x.property.1 x.val.2 x.property.2
      rw [he] at hx hy
      have hh := h x.val.1 x.property.1
      rw [←hx] at hh
      simpa only [chart,ite_eq_right hP,Bool.false_eq_true,ite_false,ite_true] using And.intro hy hh

private noncomputable def orientation := Classical.choose F.classified

private theorem orientation_injective : Function.Injective (orientation (P:=P) (Q:=Q)) := by
  intro F G he
  have hm : F.map=G.map := by
    apply Equiv.ext
    intro x
    have hf := (Classical.choose_spec F.classified) x
    have hg := (Classical.choose_spec G.classified) x
    change chart P Q F.orientation x (F.map x) at hf
    change chart P Q G.orientation x (G.map x) at hg
    rw [←he] at hg
    apply Subtype.ext
    apply Prod.ext
    all_goals
      cases hb : F.orientation <;> by_cases hp : P.width=0 <;>
        simp only [chart,hb,hp,Bool.false_eq_true,ite_false,ite_true] at hf hg <;> omega
  cases F
  cases G
  cases hm
  rfl

/-- A matched connected component, with its uncut horizontal and vertical
links distinguished, has at most two possible isomorphisms to its target.
This includes components detached inside a single stem. -/
theorem card_le_two (P Q : Piece) : Nat.card (Iso P Q) ≤ 2 := by
  simpa using Nat.card_le_card_of_injective orientation (orientation_injective (P:=P) (Q:=Q))

instance (P Q : Piece) : Finite (Iso P Q) :=
  Finite.of_injective orientation (orientation_injective (P:=P) (Q:=Q))

end Iso
end Piece

namespace Fragment

noncomputable def start (cut : ℕ → Prop) (i : ℕ) :=
  Nat.findGreatest cut i

private noncomputable def stop (cut : ℕ → Prop) (n r : ℕ) :=
  Nat.findGreatest (fun t => start cut t=r) n

private theorem interval {cut : ℕ → Prop} {n r : ℕ} (hr : r≤ n)
    (hfix : start cut r=r) {t : ℕ} (ht : t≤ n) :
    start cut t=r ↔ r≤ t ∧ t≤ stop cut n r := by
  classical
  have he : start cut (stop cut n r)=r :=
    Nat.findGreatest_spec (P:=fun t => start cut t=r) hr hfix
  constructor
  · intro h
    exact ⟨h ▸ Nat.findGreatest_le t,Nat.le_findGreatest ht h⟩
  · rintro ⟨ha,hb⟩
    have h₁ := Nat.findGreatest_mono_right cut ha
    have h₂ := Nat.findGreatest_mono_right cut hb
    change start cut r≤ start cut t at h₁
    change start cut t≤ start cut (stop cut n r) at h₂
    omega

/-- For each comb, cuts are indexed by the coordinate of the child of
the cut link. The value at coordinate zero never affects a component. -/
structure Cuts where
  horizontal : ℕ → Prop
  vertical : ℕ → ℕ → Prop

namespace Cuts
variable (C : Cuts) {j k : ℕ}

/-- Component anchor, found by following the stem towards its top and,
if the top is reached, the horizontal spine towards its left endpoint. -/
noncomputable def anchor (i h : ℕ) : ℕ×ℕ :=
  let v := start (C.vertical i) h
  if v=0 then (start C.horizontal i,0) else (i,v)

private theorem spine_mem (i h s : ℕ) :
    C.anchor i h=(s,0) ↔ start C.horizontal i=s ∧ start (C.vertical i) h=0 := by
  by_cases hv : start (C.vertical i) h=0 <;> simp [anchor,hv]

private theorem detached_mem (i h s t : ℕ) (ht : 0< t) :
    C.anchor i h=(s,t) ↔ i=s ∧ start (C.vertical i) h=t := by
  by_cases hv : start (C.vertical i) h=0 <;> simp [anchor,hv,Ne.symm ht.ne']

private theorem zero_start (cut : ℕ → Prop) : start cut 0=0 := by simp [start]

abbrev Fiber (j k s t : ℕ) := {a : Square j k // C.anchor a.1.val a.2.val=(s,t)}

noncomputable def spinePiece (j k s : ℕ) : Piece where
  width := stop C.horizontal j s-s
  height i := stop (C.vertical (s+i)) k 0

noncomputable def detachedPiece (k s t : ℕ) : Piece where
  width := 0
  height _ := stop (C.vertical s) k t-t

/-- The actual fiber of the anchor on the uncut horizontal spine is an
interval with one vertical interval attached at each of its vertices. -/
noncomputable def spineEquiv {s : ℕ} (hs : s≤ j) (hf : start C.horizontal s=s) :
    C.Fiber j k s 0 ≃ (C.spinePiece j k s).Node where
  toFun x := ⟨(x.val.1.val-s,x.val.2.val),by
    obtain ⟨hx,hy⟩ := (C.spine_mem _ _ s).1 x.property
    obtain ⟨h₁,h₂⟩ := (interval hs hf (Nat.le_of_lt_succ x.val.1.isLt)).1 hx
    obtain ⟨_,h₃⟩ := (interval (Nat.zero_le k) (zero_start _) (Nat.le_of_lt_succ x.val.2.isLt)).1 hy
    refine ⟨Nat.sub_le_sub_right h₂ s,?_⟩
    change x.val.2.val≤ stop (C.vertical (s+(x.val.1.val-s))) k 0
    rwa [Nat.add_sub_of_le h₁]⟩
  invFun x := by
    have hx := x.property.1
    have hy := x.property.2
    change x.val.1≤ stop C.horizontal j s-s at hx
    change x.val.2≤ stop (C.vertical (s+x.val.1)) k 0 at hy
    have he : s≤ stop C.horizontal j s := Nat.le_findGreatest hs hf
    have h₁ : stop C.horizontal j s≤ j := Nat.findGreatest_le _
    have h₂ : stop (C.vertical (s+x.val.1)) k 0≤ k := Nat.findGreatest_le _
    refine ⟨(⟨s+x.val.1,by omega⟩,⟨x.val.2,by omega⟩),(C.spine_mem _ _ _).2 ⟨?_,?_⟩⟩
    · exact (interval (t:=s+x.val.1) hs hf (by omega)).2 ⟨by omega,by omega⟩
    · exact (interval (Nat.zero_le k) (zero_start _) (by omega)).2 ⟨Nat.zero_le _,hy⟩
  left_inv x := by
    have h := ((interval hs hf (Nat.le_of_lt_succ x.val.1.isLt)).1
      ((C.spine_mem _ _ _).1 x.property).1).1
    apply Subtype.ext
    exact Prod.ext (Fin.ext (Nat.add_sub_of_le h)) rfl
  right_inv x := Subtype.ext (Prod.ext (Nat.add_sub_cancel_left s x.val.1) rfl)

/-- The actual fiber of a positive-height anchor is an interval of one
stem, including when that interval consists of a single square. -/
noncomputable def detachedEquiv {s t : ℕ} (hs : s≤ j) (ht : t≤ k) (hp : 0< t)
    (hf : start (C.vertical s) t=t) :
    C.Fiber j k s t ≃ (C.detachedPiece k s t).Node where
  toFun x := ⟨(0,x.val.2.val-t),by
    obtain ⟨he,hh⟩ := (C.detached_mem _ _ _ _ hp).1 x.property
    rw [he] at hh
    have hz := ((interval ht hf (Nat.le_of_lt_succ x.val.2.isLt)).1 hh).2
    exact ⟨le_rfl,Nat.sub_le_sub_right hz t⟩⟩
  invFun x := by
    have hx := x.property.2
    change x.val.2≤ stop (C.vertical s) k t-t at hx
    have he : t≤ stop (C.vertical s) k t := Nat.le_findGreatest ht hf
    have hy : stop (C.vertical s) k t≤ k := Nat.findGreatest_le _
    refine ⟨(⟨s,by omega⟩,⟨t+x.val.2,by omega⟩),(C.detached_mem _ _ _ _ hp).2 ⟨rfl,?_⟩⟩
    exact (interval (t:=t+x.val.2) ht hf (by omega)).2 ⟨by omega,by omega⟩
  left_inv x := by
    obtain ⟨he,hh⟩ := (C.detached_mem _ _ _ _ hp).1 x.property
    rw [he] at hh
    have hz := ((interval ht hf (Nat.le_of_lt_succ x.val.2.isLt)).1 hh).1
    exact Subtype.ext (Prod.ext (Fin.ext he.symm) (Fin.ext (Nat.add_sub_of_le hz)))
  right_inv x := by
    have hx : x.val.1=0 := Nat.eq_zero_of_le_zero x.property.1
    exact Subtype.ext (Prod.ext hx.symm (Nat.add_sub_cancel_left t x.val.2))

/-- Coordinates preserve both link relations on an anchored component. -/
structure Model (j k s t : ℕ) where
  piece : Piece
  coord : C.Fiber j k s t ≃ piece.Node
  horizontal : ∀ x y, Piece.horizontal (coord x) (coord y) ↔ WickPairing.Horizontal x.val y.val
  vertical : ∀ x y, Piece.vertical (coord x) (coord y) ↔ WickPairing.Vertical x.val y.val

noncomputable def spineModel {s : ℕ} (hs : s≤ j) (hf : start C.horizontal s=s) :
    C.Model j k s 0 where
  piece := C.spinePiece j k s
  coord := C.spineEquiv hs hf
  horizontal x y := by
    rw [WickPairing.horizontal_coords]
    have h₁ := ((interval hs hf (Nat.le_of_lt_succ x.val.1.isLt)).1
      ((C.spine_mem _ _ _).1 x.property).1).1
    have h₂ := ((interval hs hf (Nat.le_of_lt_succ y.val.1.isLt)).1
      ((C.spine_mem _ _ _).1 y.property).1).1
    change (x.val.2.val=0 ∧ y.val.2.val=0 ∧ consecutive (x.val.1.val-s) (y.val.1.val-s)) ↔
      (x.val.2.val=0 ∧ y.val.2.val=0 ∧ consecutive x.val.1.val y.val.1.val)
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    change s≤ x.val.1.val at h₁
    change s≤ y.val.1.val at h₂
    unfold consecutive
    omega
  vertical x y := by
    rw [WickPairing.vertical_coords]
    have h₁ := ((interval hs hf (Nat.le_of_lt_succ x.val.1.isLt)).1
      ((C.spine_mem _ _ _).1 x.property).1).1
    have h₂ := ((interval hs hf (Nat.le_of_lt_succ y.val.1.isLt)).1
      ((C.spine_mem _ _ _).1 y.property).1).1
    change (x.val.1.val-s=y.val.1.val-s ∧ consecutive x.val.2.val y.val.2.val) ↔
      (x.val.1.val=y.val.1.val ∧ consecutive x.val.2.val y.val.2.val)
    change s≤ x.val.1.val at h₁
    change s≤ y.val.1.val at h₂
    constructor
    · rintro ⟨he,hy⟩
      exact ⟨(Nat.add_sub_of_le h₁).symm.trans ((congrArg (s+·) he).trans (Nat.add_sub_of_le h₂)),hy⟩
    · rintro ⟨he,hy⟩
      exact ⟨congrArg (·-s) he,hy⟩

noncomputable def detachedModel {s t : ℕ} (hs : s≤ j) (ht : t≤ k) (hp : 0< t)
    (hf : start (C.vertical s) t=t) : C.Model j k s t where
  piece := C.detachedPiece k s t
  coord := C.detachedEquiv hs ht hp hf
  horizontal x y := by
    rw [WickPairing.horizontal_coords]
    obtain ⟨hx,hv⟩ := (C.detached_mem _ _ _ _ hp).1 x.property
    rw [hx] at hv
    have h₁ := ((interval ht hf (Nat.le_of_lt_succ x.val.2.isLt)).1 hv).1
    change (_ ∧ _ ∧ consecutive 0 0) ↔ _
    unfold consecutive
    omega
  vertical x y := by
    rw [WickPairing.vertical_coords]
    obtain ⟨hx,hv⟩ := (C.detached_mem _ _ _ _ hp).1 x.property
    obtain ⟨hy,hw⟩ := (C.detached_mem _ _ _ _ hp).1 y.property
    rw [hx] at hv
    rw [hy] at hw
    have h₁ := ((interval ht hf (Nat.le_of_lt_succ x.val.2.isLt)).1 hv).1
    have h₂ := ((interval ht hf (Nat.le_of_lt_succ y.val.2.isLt)).1 hw).1
    change (0=0 ∧ consecutive (x.val.2.val-t) (y.val.2.val-t)) ↔ _
    unfold consecutive
    omega

/-- Every occupied fiber admits a comb model. -/
noncomputable def model {s t : ℕ} (x : C.Fiber j k s t) : C.Model j k s t := by
  by_cases ht : t=0
  · subst t
    have he := ((C.spine_mem _ _ _).1 x.property).1
    have hs : s≤ x.val.1.val := he.ge.trans (Nat.findGreatest_le _)
    have hfix : start C.horizontal s=s := by
      by_cases hz : s=0
      · subst s
        exact zero_start _
      · exact Nat.findGreatest_eq (Nat.findGreatest_of_ne_zero he hz)
    exact C.spineModel (hs.trans (Nat.le_of_lt_succ x.val.1.isLt)) hfix
  · obtain ⟨hx,he⟩ := (C.detached_mem _ _ _ _ (Nat.pos_of_ne_zero ht)).1 x.property
    rw [hx] at he
    have hu : t≤ x.val.2.val := he.ge.trans (Nat.findGreatest_le _)
    exact C.detachedModel (hx.ge.trans (Nat.le_of_lt_succ x.val.1.isLt))
      (hu.trans (Nat.le_of_lt_succ x.val.2.isLt)) (Nat.pos_of_ne_zero ht)
      (Nat.findGreatest_eq (Nat.findGreatest_of_ne_zero he ht))

end Cuts

/-- A cut at a vertical or horizontal link is recorded at the child
vertex of that link. -/
def layout {j k : ℕ} (V : Finset (Fin 4×Fin (j+1)×Fin k))
    (H : Finset (Fin 4×Fin j)) (c : Fin 4) : Cuts where
  horizontal u := ∃ e : Fin j, (c,e)∈H ∧ (e.val+1)=u
  vertical i u := ∃ b : Fin (j+1), ∃ e : Fin k, (c,b,e)∈V ∧ b.val=i ∧ e.val+1=u

noncomputable def anchorOf {j k : ℕ} (V : Finset (Fin 4×Fin (j+1)×Fin k))
    (H : Finset (Fin 4×Fin j)) (r : Row j k) :=
  (r.1,(layout V H r.1).anchor r.2.1.val r.2.2.val)

section Connected
variable {j k : ℕ} (V : Finset (Fin 4×Fin (j+1)×Fin k)) (H : Finset (Fin 4×Fin j))

inductive Step : Row j k → Row j k → Prop
  | horizontal (c : Fin 4) (e : Fin j) (_ : (c,e)∉H) :
      Step (c,e.castSucc,0) (c,e.succ,0)
  | vertical (c : Fin 4) (i : Fin (j+1)) (e : Fin k) (_ : (c,i,e)∉V) :
      Step (c,i,e.castSucc) (c,i,e.succ)

private theorem hcut (c : Fin 4) (e : Fin j) :
    (layout V H c).horizontal (e.val+1) ↔ (c,e)∈H := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact (show f=e from Fin.ext (by omega)) ▸ hf
  · intro h
    exact ⟨e,h,rfl⟩

private theorem vcut (c : Fin 4) (i : Fin (j+1)) (e : Fin k) :
    (layout V H c).vertical i.val (e.val+1) ↔ (c,i,e)∈V := by
  constructor
  · rintro ⟨b,f,h,hi,he⟩
    exact (Fin.ext hi : b=i) ▸ (show f=e from Fin.ext (by omega)) ▸ h
  · intro h
    exact ⟨i,e,h,rfl,rfl⟩

private theorem same_step {r s : Row j k} (h : Step V H r s) :
    anchorOf V H r=anchorOf V H s := by
  cases h with
  | horizontal c e h =>
    have hn := (hcut V H c e).not.mpr h
    have he : start (layout V H c).horizontal (e.val+1)=start (layout V H c).horizontal e.val :=
      Nat.findGreatest_of_not hn
    simp [anchorOf,Cuts.anchor,Cuts.zero_start,he]
  | vertical c i e h =>
    have hn := (vcut V H c i e).not.mpr h
    have he : start ((layout V H c).vertical i.val) (e.val+1)=
        start ((layout V H c).vertical i.val) e.val := Nat.findGreatest_of_not hn
    simp [anchorOf,Cuts.anchor,he]

private def loc (r : Row j k) : Fin 4×ℕ×ℕ := (r.1,r.2.1.val,r.2.2.val)

private theorem reach_anchor (r : Row j k) :
    ∃ s, Relation.EqvGen (Step V H) r s ∧ loc s=anchorOf V H r := by
  rcases r with ⟨c,i,h⟩
  induction h using Fin.induction with
  | zero =>
    induction i using Fin.induction with
    | zero => exact ⟨_,.refl _,by simp [loc,anchorOf,Cuts.anchor,Cuts.zero_start]⟩
    | succ e ih =>
      by_cases hc : (c,e)∈H
      · have he : start (layout V H c).horizontal (e.val+1)=e.val+1 :=
          Nat.findGreatest_eq ((hcut V H c e).2 hc)
        exact ⟨_,.refl _,by simp [loc,anchorOf,Cuts.anchor,Cuts.zero_start,he]⟩
      · obtain ⟨s,hs,ha⟩ := ih
        have hstep : Step V H (c,e.castSucc,0) (c,e.succ,0) := .horizontal c e hc
        exact ⟨s,.trans _ _ _ (.symm _ _ (.rel _ _ hstep)) hs,ha.trans (same_step V H hstep)⟩
  | succ e ih =>
    by_cases hc : (c,i,e)∈V
    · have he : start ((layout V H c).vertical i.val) (e.val+1)=e.val+1 :=
        Nat.findGreatest_eq ((vcut V H c i e).2 hc)
      exact ⟨_,.refl _,by simp [loc,anchorOf,Cuts.anchor,he]⟩
    · obtain ⟨s,hs,ha⟩ := ih
      have hstep : Step V H (c,i,e.castSucc) (c,i,e.succ) := .vertical c i e hc
      exact ⟨s,.trans _ _ _ (.symm _ _ (.rel _ _ hstep)) hs,ha.trans (same_step V H hstep)⟩

/-- Two actual four-copy square occurrences are connected through uncut
links exactly when their calculated anchors agree. -/
theorem connected_iff (r s : Row j k) :
    Relation.EqvGen (Step V H) r s ↔ anchorOf V H r=anchorOf V H s := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact same_step V H h
    | refl => rfl
    | symm a b h ih => exact ih.symm
    | trans a b c h g ih ig => exact ih.trans ig
  · intro h
    obtain ⟨a,ha,ea⟩ := reach_anchor V H r
    obtain ⟨b,hb,eb⟩ := reach_anchor V H s
    have he := ea.trans (h.trans eb.symm)
    have hab : a=b := Prod.ext (congrArg (fun z : Fin 4×ℕ×ℕ => z.1) he)
      (Prod.ext (Fin.ext (congrArg (fun z : Fin 4×ℕ×ℕ => z.2.1) he))
        (Fin.ext (congrArg (fun z : Fin 4×ℕ×ℕ => z.2.2) he)))
    subst b
    exact .trans _ _ _ ha (.symm _ _ hb)
end Connected

private def baseAnchor (c : Fin 4) : Fin 4×ℕ×ℕ := (c,0,0)
private def horizontalAnchor {j : ℕ} (e : Fin 4×Fin j) : Fin 4×ℕ×ℕ :=
  (e.1,e.2.val+1,0)
private def verticalAnchor {j k : ℕ} (e : Fin 4×Fin (j+1)×Fin k) : Fin 4×ℕ×ℕ :=
  (e.1,e.2.1.val,e.2.2.val+1)

/-- Cutting `D` vertical and `Q` horizontal links in four words leaves
exactly `4+D+Q` distinct component anchors. -/
theorem anchor_count {j k : ℕ} (V : Finset (Fin 4×Fin (j+1)×Fin k))
    (H : Finset (Fin 4×Fin j)) :
    (Finset.univ.image (anchorOf V H)).card=4+V.card+H.card := by
  classical
  let I := Fin 4 ⊕ ({e // e∈V} ⊕ {e // e∈H})
  let enc : I → Fin 4×ℕ×ℕ := Sum.elim baseAnchor
    (Sum.elim (fun e => verticalAnchor e.val) (fun e => horizontalAnchor e.val))
  have hinj : Function.Injective enc := by
    rintro (c | ⟨⟨a,b,e⟩,ha⟩ | ⟨⟨a,e⟩,ha⟩) (d | ⟨⟨f,g,t⟩,hf⟩ | ⟨⟨f,t⟩,hf⟩) h
    all_goals simp [enc,baseAnchor,verticalAnchor,horizontalAnchor] at h
    · cases h
      rfl
    · rcases h with ⟨rfl,h₁,h₂⟩
      cases Fin.ext h₁
      cases Fin.ext h₂
      rfl
    · rcases h with ⟨rfl,h₁⟩
      cases Fin.ext h₁
      rfl
  have he : Finset.univ.image (anchorOf V H)=Finset.univ.image enc := by
    ext x
    constructor
    · rintro hx
      obtain ⟨⟨c,i,h⟩,_,rfl⟩ := Finset.mem_image.mp hx
      let C := layout V H c
      by_cases hv : start (C.vertical i.val) h.val=0
      · by_cases hh : start C.horizontal i.val=0
        · exact Finset.mem_image.mpr ⟨.inl c,Finset.mem_univ _,by
            change (c,0,0)=(c,C.anchor i.val h.val)
            simp [Cuts.anchor,hv,hh]⟩
        · obtain ⟨e,he,hs⟩ := Nat.findGreatest_of_ne_zero
            (P:=C.horizontal) (n:=i.val) rfl hh
          change e.val+1=start C.horizontal i.val at hs
          exact Finset.mem_image.mpr ⟨.inr (.inr ⟨(c,e),he⟩),Finset.mem_univ _,by
            change (c,e.val+1,0)=(c,C.anchor i.val h.val)
            simp [Cuts.anchor,hv,hs]⟩
      · obtain ⟨b,e,he,hi,hs⟩ := Nat.findGreatest_of_ne_zero
          (P:=C.vertical i.val) (n:=h.val) rfl hv
        change e.val+1=start (C.vertical i.val) h.val at hs
        exact Finset.mem_image.mpr ⟨.inr (.inl ⟨(c,b,e),he⟩),Finset.mem_univ _,by
          change (c,b.val,e.val+1)=(c,C.anchor i.val h.val)
          simp [Cuts.anchor,hv,hi,hs]⟩
    · rintro hx
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
      rcases p with c | ⟨⟨c,i,e⟩,he⟩ | ⟨⟨c,e⟩,he⟩
      · exact Finset.mem_image.mpr ⟨(c,0,0),Finset.mem_univ _,by
          change (c,(layout V H c).anchor 0 0)=(c,0,0)
          simp [Cuts.anchor,Cuts.zero_start]⟩
      · let C := layout V H c
        have hc : C.vertical i.val (e.val+1) := ⟨i,e,he,rfl,rfl⟩
        have hfix : start (C.vertical i.val) (e.val+1)=e.val+1 := Nat.findGreatest_eq hc
        exact Finset.mem_image.mpr ⟨(c,i,e.succ),Finset.mem_univ _,by
          change (c,C.anchor i.val (e.val+1))=(c,i.val,e.val+1)
          simp [Cuts.anchor,hfix]⟩
      · let C := layout V H c
        have hc : C.horizontal (e.val+1) := ⟨e,he,rfl⟩
        have hfix : start C.horizontal (e.val+1)=e.val+1 := Nat.findGreatest_eq hc
        exact Finset.mem_image.mpr ⟨(c,e.succ,0),Finset.mem_univ _,by
          change (c,C.anchor (e.val+1) 0)=(c,e.val+1,0)
          simp [Cuts.anchor,Cuts.zero_start,hfix]⟩
  rw [he,Finset.card_image_of_injective _ hinj]
  simp [I,Fintype.card_sum,Nat.add_assoc]

section Coordinates
variable {j k : ℕ} (V : Finset (Fin 4×Fin (j+1)×Fin k)) (H : Finset (Fin 4×Fin j))

noncomputable abbrev Anchor := ↑(Finset.univ.image (anchorOf V H))
abbrev Vertices (u : Anchor V H) := {r : Row j k // anchorOf V H r=u.val}

noncomputable def component (r : Row j k) : Anchor V H :=
  ⟨anchorOf V H r,Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩⟩

private noncomputable def sample (u : Anchor V H) : Vertices V H u := by
  have hx := Finset.mem_image.mp u.property
  exact ⟨Classical.choose hx,(Classical.choose_spec hx).2⟩

private noncomputable def squareChart (u : Anchor V H) : Vertices V H u ≃
    (layout V H u.val.1).Fiber j k u.val.2.1 u.val.2.2 where
  toFun x := ⟨x.val.2,by
    have h₁ := congrArg (fun p : Fin 4×ℕ×ℕ => p.1) x.property
    have h₂ := congrArg (fun p : Fin 4×ℕ×ℕ => p.2) x.property
    change x.val.1=u.val.1 at h₁
    change (layout V H x.val.1).anchor x.val.2.1.val x.val.2.2.val=u.val.2 at h₂
    rwa [←h₁]⟩
  invFun x := ⟨(u.val.1,x.val),Prod.ext rfl x.property⟩
  left_inv x := Subtype.ext (Prod.ext (congrArg (fun p : Fin 4×ℕ×ℕ => p.1) x.property).symm rfl)
  right_inv _ := rfl

private noncomputable def componentModel (u : Anchor V H) :=
  (layout V H u.val.1).model ((squareChart V H u) (sample V H u))

noncomputable abbrev shape (u : Anchor V H) := (componentModel V H u).piece
noncomputable def coords (u : Anchor V H) : Vertices V H u ≃ (shape V H u).Node :=
  (squareChart V H u).trans (componentModel V H u).coord

theorem coords_horizontal (u : Anchor V H) (x y : Vertices V H u) :
    Piece.horizontal (coords V H u x) (coords V H u y) ↔ WickPairing.Horizontal x.val.2 y.val.2 :=
  (componentModel V H u).horizontal _ _

theorem coords_vertical (u : Anchor V H) (x y : Vertices V H u) :
    Piece.vertical (coords V H u x) (coords V H u y) ↔ WickPairing.Vertical x.val.2 y.val.2 :=
  (componentModel V H u).vertical _ _

/-- The complete square-position data: a permutation of components and
one link-preserving isomorphism on each component. -/
noncomputable abbrev Motions :=
  (p : Equiv.Perm (Anchor V H)) × (∀ u, Piece.Iso (shape V H u) (shape V H (p u)))

noncomputable def position (m : Motions V H) (r : Row j k) : Row j k :=
  let u := component V H r
  let x : Vertices V H u := ⟨r,rfl⟩
  ((coords V H (m.1 u)).symm ((m.2 u).map (coords V H u x))).val

private noncomputable def encodeMotion : Motions V H → Equiv.Perm (Anchor V H) × (Anchor V H → Bool) :=
  fun f => (f.1,fun u => (f.2 u).orientation)

private theorem encodeMotion_injective : Function.Injective (encodeMotion V H) := by
  rintro ⟨p,f⟩ ⟨q,g⟩ he
  have hp : p=q := congrArg Prod.fst he
  subst q
  have hh := congrArg Prod.snd he
  have he' : f=g := funext fun u => Piece.Iso.orientation_injective (congrFun hh u)
  subst g
  rfl

noncomputable instance : Finite (Motions V H) := Finite.of_injective _ (encodeMotion_injective V H)

theorem motion_count : Nat.card (Motions V H) ≤
    (4+V.card+H.card).factorial*2^(4+V.card+H.card) := by
  classical
  have hc := Nat.card_le_card_of_injective _ (encodeMotion_injective V H)
  have ht : Fintype.card (Anchor V H)=4+V.card+H.card := by
    simpa only [Anchor,Fintype.card_coe] using anchor_count V H
  apply hc.trans_eq
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_bool,ht]

end Coordinates
end Fragment

namespace WickPairing
variable {j k : ℕ} (W : WickPairing j k) (hv : W.Valid)

private noncomputable abbrev vc := (W.labels hv).verticalCuts
private noncomputable abbrev hc := (W.labels hv).horizontalCuts
private abbrev joined := Relation.EqvGen (Fragment.Step (W.vc hv) (W.hc hv))

private theorem joined_of_link (r s : Row j k) (hcopy : r.1=s.1)
    (hpartner : (W.val.1 r).1=(W.val.1 s).1)
    (hadj : Horizontal r.2 s.2 ∨ Vertical r.2 s.2) : W.joined hv r s := by
  rcases r with ⟨c,a⟩
  rcases s with ⟨d,b⟩
  change c=d at hcopy
  subst d
  rcases hadj with ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨i,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact .rel _ _ (.horizontal c e (fun h => (Finset.mem_filter.mp h).2 hpartner))
  · exact .symm _ _ (.rel _ _ (.horizontal c e (fun h => (Finset.mem_filter.mp h).2 hpartner.symm)))
  · exact .rel _ _ (.vertical c i e (fun h => (Finset.mem_filter.mp h).2 hpartner))
  · exact .symm _ _ (.rel _ _ (.vertical c i e (fun h => (Finset.mem_filter.mp h).2 hpartner.symm)))

private theorem mates_join (c : Fin 4) (a b : Square j k) (h : a≠b)
    (hp : (W.val.1 (c,a)).1=(W.val.1 (c,b)).1)
    (hadj : Horizontal a b ∨ Vertical a b) :
    W.joined hv (W.val.1 (c,a)) (W.val.1 (c,b)) := by
  have hn : (W.val.1 (c,a)).2≠(W.val.1 (c,b)).2 := by
    intro he
    exact h (congrArg Prod.snd (W.val.1.injective (Prod.ext hp he)))
  apply W.joined_of_link hv _ _ hp
  · rw [(W.property (c,a)).2.1,(W.property (c,b)).2.1]
  · have he := W.matched_shared_card hv c a b hp
    rcases hadj with hh | hh
    · exact Or.inl ((shared_card_one hn).1 (he.trans (hcard hh)))
    · exact Or.inr ((shared_card_two hn).1 (he.trans (vcard hh)))

private theorem mate_step {r s : Row j k} (h : Fragment.Step (W.vc hv) (W.hc hv) r s) :
    W.joined hv (W.val.1 r) (W.val.1 s) := by
  cases h with
  | horizontal c e h =>
    have hp : (W.val.1 (c,e.castSucc,0)).1=(W.val.1 (c,e.succ,0)).1 :=
      Classical.not_not.mp (fun hn => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    apply W.mates_join hv c _ _ _ hp (Or.inl ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
    intro he
    have hh := congrArg (fun a : Square j k => a.1.val) he
    change e.val=e.val+1 at hh
    omega
  | vertical c i e h =>
    have hp : (W.val.1 (c,i,e.castSucc)).1=(W.val.1 (c,i,e.succ)).1 :=
      Classical.not_not.mp (fun hn => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    apply W.mates_join hv c _ _ _ hp (Or.inr ⟨i,e,Or.inl ⟨rfl,rfl⟩⟩)
    intro he
    have hh := congrArg (fun a : Square j k => a.2.val) he
    change e.val=e.val+1 at hh
    omega

noncomputable abbrev anchor := Fragment.anchorOf (W.vc hv) (W.hc hv)

/-- A valid square matching carries connected components bijectively to
connected components, in both directions of the actual cut layout. -/
theorem mate_components (r s : Row j k) :
    W.anchor hv (W.val.1 r)=W.anchor hv (W.val.1 s) ↔ W.anchor hv r=W.anchor hv s := by
  have forward (a b : Row j k) (he : W.anchor hv a=W.anchor hv b) :
      W.anchor hv (W.val.1 a)=W.anchor hv (W.val.1 b) := by
    apply (Fragment.connected_iff _ _ _ _).mp
    have hj := (Fragment.connected_iff _ _ _ _).mpr he
    clear he
    induction hj with
    | rel a b h => exact W.mate_step hv h
    | refl => exact .refl _
    | symm a b h ih => exact .symm _ _ ih
    | trans a b c h g ih ig => exact .trans _ _ _ ih ig
  refine ⟨fun h => ?_,forward r s⟩
  simpa only [(W.property r).2.1,(W.property s).2.1] using forward _ _ h

private noncomputable def mapAnchor (u : Fragment.Anchor (W.vc hv) (W.hc hv)) :
    Fragment.Anchor (W.vc hv) (W.hc hv) :=
  Fragment.component (W.vc hv) (W.hc hv) (W.val.1 (Fragment.sample _ _ u).val)

private theorem mapAnchor_at {u : Fragment.Anchor (W.vc hv) (W.hc hv)}
    (x : Fragment.Vertices _ _ u) :
    W.mapAnchor hv u=Fragment.component (W.vc hv) (W.hc hv) (W.val.1 x.val) := by
  apply Subtype.ext
  exact (W.mate_components _ _ _).2 ((Fragment.sample _ _ u).property.trans x.property.symm)

private theorem mapAnchor_twice (u : Fragment.Anchor (W.vc hv) (W.hc hv)) :
    W.mapAnchor hv (W.mapAnchor hv u)=u := by
  let x := Fragment.sample _ _ u
  let y : Fragment.Vertices (W.vc hv) (W.hc hv) (W.mapAnchor hv u) := ⟨W.val.1 x.val,rfl⟩
  rw [W.mapAnchor_at hv y]
  apply Subtype.ext
  change W.anchor hv (W.val.1 (W.val.1 x.val))=u.val
  rw [(W.property x.val).2.1]
  exact x.property

private noncomputable def componentPerm : Equiv.Perm (Fragment.Anchor (W.vc hv) (W.hc hv)) where
  toFun := W.mapAnchor hv
  invFun := W.mapAnchor hv
  left_inv := W.mapAnchor_twice hv
  right_inv := W.mapAnchor_twice hv

private noncomputable def componentEquiv (u : Fragment.Anchor (W.vc hv) (W.hc hv)) :
    Fragment.Vertices _ _ u ≃ Fragment.Vertices _ _ (W.componentPerm hv u) where
  toFun x := ⟨W.val.1 x.val,(congrArg Subtype.val (W.mapAnchor_at hv x)).symm⟩
  invFun y := ⟨W.val.1 y.val,(congrArg Subtype.val ((W.mapAnchor_at hv y).symm.trans (W.mapAnchor_twice hv u)))⟩
  left_inv x := Subtype.ext (W.property x.val).2.1
  right_inv x := Subtype.ext (W.property x.val).2.1

include hv in
private theorem mate_adjacency (r s : Row j k) (hc : r.1=s.1)
    (hp : (W.val.1 r).1=(W.val.1 s).1) :
    (Horizontal (W.val.1 r).2 (W.val.1 s).2 ↔ Horizontal r.2 s.2) ∧
    (Vertical (W.val.1 r).2 (W.val.1 s).2 ↔ Vertical r.2 s.2) := by
  rcases r with ⟨c,a⟩
  rcases s with ⟨d,b⟩
  change c=d at hc
  subst d
  by_cases he : a=b
  · subst b
    simp [horizontal_coords,vertical_coords,consecutive]
  · have hne : (W.val.1 (c,a)).2≠(W.val.1 (c,b)).2 := fun h =>
      he (congrArg Prod.snd (W.val.1.injective (Prod.ext hp h)))
    have hcard := W.matched_shared_card hv c a b hp
    exact ⟨by rw [←shared_card_one hne,←shared_card_one he,hcard],
      by rw [←shared_card_two hne,←shared_card_two he,hcard]⟩

private theorem fiber_adjacency (u : Fragment.Anchor (W.vc hv) (W.hc hv))
    (x y : Fragment.Vertices _ _ u) :
    let E := W.componentEquiv hv u
    (Horizontal (E x).val.2 (E y).val.2 ↔ Horizontal x.val.2 y.val.2) ∧
    (Vertical (E x).val.2 (E y).val.2 ↔ Vertical x.val.2 y.val.2) :=
  W.mate_adjacency hv x.val y.val
    (congrArg (fun p : Fin 4×ℕ×ℕ => p.1) (x.property.trans y.property.symm))
    (congrArg (fun p : Fin 4×ℕ×ℕ => p.1)
      (((W.componentEquiv hv u) x).property.trans ((W.componentEquiv hv u) y).property.symm))

/-- The square permutation of a valid Wick diagram is represented by a
permutation of its anchors and isomorphisms of the concrete comb pieces. -/
noncomputable def motion : Fragment.Motions (W.vc hv) (W.hc hv) :=
  ⟨W.componentPerm hv,fun u => by
    let A := Fragment.coords (W.vc hv) (W.hc hv) u
    let B := Fragment.coords (W.vc hv) (W.hc hv) (W.componentPerm hv u)
    let f := W.componentEquiv hv u
    refine ⟨A.symm.trans (f.trans B),?_,?_⟩
    · intro x y
      have h := (W.fiber_adjacency hv u (A.symm x) (A.symm y)).1
      apply (Fragment.coords_horizontal _ _ _ (f (A.symm x)) (f (A.symm y))).trans
      apply h.trans
      simpa only [Equiv.apply_symm_apply] using
        (show Piece.horizontal (A (A.symm x)) (A (A.symm y)) ↔ _ from
          Fragment.coords_horizontal _ _ _ _ _).symm
    · intro x y
      have h := (W.fiber_adjacency hv u (A.symm x) (A.symm y)).2
      apply (Fragment.coords_vertical _ _ _ (f (A.symm x)) (f (A.symm y))).trans
      apply h.trans
      simpa only [Equiv.apply_symm_apply] using
        (show Piece.vertical (A (A.symm x)) (A (A.symm y)) ↔ _ from
          Fragment.coords_vertical _ _ _ _ _).symm⟩

theorem position_motion (r : Row j k) :
    Fragment.position _ _ (W.motion hv) r=W.val.1 r := by
  let u := Fragment.component (W.vc hv) (W.hc hv) r
  let x : Fragment.Vertices _ _ u := ⟨r,rfl⟩
  let A := Fragment.coords (W.vc hv) (W.hc hv) u
  let B := Fragment.coords (W.vc hv) (W.hc hv) (W.componentPerm hv u)
  let f := W.componentEquiv hv u
  change (B.symm (B (f (A.symm (A x))))).val=W.val.1 r
  simp only [Equiv.symm_apply_apply]
  rfl

/-- At fixed cut positions, count the square permutations that occur in
valid Wick diagrams. The component factorial absorbs the choice of all
matched targets, and every connected piece contributes at most one bit. -/
theorem square_matchings_count (V : Finset (Fin 4×Fin (j+1)×Fin k)) (H : Finset (Fin 4×Fin j)) :
    Nat.card {p : Equiv.Perm (Row j k) // ∃ W : WickPairing j k, ∃ hv : W.Valid,
      (W.labels hv).verticalCuts=V ∧ (W.labels hv).horizontalCuts=H ∧ W.val.1=p} ≤
    (4+V.card+H.card).factorial*2^(4+V.card+H.card) := by
  classical
  let T := {p : Equiv.Perm (Row j k) // ∃ W : WickPairing j k, ∃ hv : W.Valid,
    (W.labels hv).verticalCuts=V ∧ (W.labels hv).horizontalCuts=H ∧ W.val.1=p}
  have hex (p : T) : ∃ m : Fragment.Motions V H, ∀ r, Fragment.position V H m r=p.val r := by
    rcases p with ⟨p,W,hv,rfl,rfl,rfl⟩
    exact ⟨W.motion hv,W.position_motion hv⟩
  let enc : T → Fragment.Motions V H := fun p => Classical.choose (hex p)
  have hi : Function.Injective enc := by
    intro p q he
    apply Subtype.ext
    apply Equiv.ext
    intro r
    exact ((Classical.choose_spec (hex p)) r).symm.trans
      ((congrArg (fun m => Fragment.position V H m r) he).trans ((Classical.choose_spec (hex q)) r))
  exact (Nat.card_le_card_of_injective enc hi).trans (Fragment.motion_count V H)

end WickPairing

/-! ## Slot systems at a fixed permutation of square positions -/
namespace SlotCount
variable {j k : ℕ}
abbrev VLink (j k : ℕ) := Fin 4×Fin (j+1)×Fin k
abbrev HLink (j : ℕ) := Fin 4×Fin j
private def upper (e : VLink j k) : Row j k := (e.1,e.2.1,e.2.2.castSucc)
private def lower (e : VLink j k) : Row j k := (e.1,e.2.1,e.2.2.succ)
private def left (e : HLink j) : Row j k := (e.1,e.2.castSucc,0)
private def right (e : HLink j) : Row j k := (e.1,e.2.succ,0)

variable (p : Equiv.Perm (Row j k))

def System := {f : (∀ r : Row j k, Slot r ≃ Slot (p r)) //
  ∃ h, WickPairing.Valid (⟨⟨p,f⟩,h⟩ : WickPairing j k)}

instance : Finite (System p) := by unfold System; infer_instance

private noncomputable def diagram (f : System p) : WickPairing j k :=
  ⟨⟨p,f.val⟩,Classical.choose f.property⟩
private theorem valid (f : System p) : (diagram p f).Valid := Classical.choose_spec f.property

noncomputable def vCuts : Finset (VLink j k) :=
  Finset.univ.filter fun e => (p (upper e)).1≠(p (lower e)).1
noncomputable def hCuts : Finset (HLink j) :=
  Finset.univ.filter fun e => (p (left e)).1≠(p (right e)).1

private noncomputable def badRows : Finset (Row j k) :=
  ((vCuts p).image upper ∪ (vCuts p).image lower) ∪
  ((hCuts p).image left ∪ (hCuts p).image right) ∪
  ((Finset.univ.image fun c : Fin 4 => (c,0,0)) ∪
    (Finset.univ.image fun c : Fin 4 => (c,Fin.last j,0)))

private theorem bad_card : (badRows p).card≤2*((vCuts p).card+(hCuts p).card)+8 := by
  have h (T : Finset (Row j k)) (U : Finset (Row j k)) := Finset.card_union_le T U
  have hV := (h ((vCuts p).image upper) ((vCuts p).image lower)).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hH := (h ((hCuts p).image left) ((hCuts p).image right)).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have he := (h (Finset.univ.image fun c : Fin 4 => (c,0,0))
      (Finset.univ.image fun c : Fin 4 => (c,Fin.last j,0))).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  simp only [Finset.card_univ,Fintype.card_fin] at he
  unfold badRows
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add (Finset.card_union_le _ _) he).trans
  omega

private def preferred (side : Bool) (r : Row j k) : Prop :=
  if side then r.1<(p r).1 else (p r).1< r.1

private noncomputable def chosen (side : Bool) : Finset (VLink j k) :=
  Finset.univ.filter fun e => (p (upper e)).1=(p (lower e)).1 ∧ preferred p side (upper e)

private noncomputable def side := decide ((chosen p true).card≤(chosen p false).card)

private theorem chosen_card : (chosen p (side p)).card ≤ 2*((j+1)*k) := by
  have hd : Disjoint (chosen p true) (chosen p false) := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    have hh := (Finset.mem_filter.mp h₁).2.2
    have ht := (Finset.mem_filter.mp h₂).2.2
    exact (not_lt_of_gt (show e.1<(p (upper e)).1 from hh)) ht
  have hu := Finset.card_le_univ (chosen p true ∪ chosen p false)
  rw [Finset.card_union_of_disjoint hd] at hu
  simp only [VLink,Fintype.card_prod,Fintype.card_fin] at hu
  by_cases h : (chosen p true).card≤(chosen p false).card
  · simp [side,h]
    omega
  · simp [side,h]
    omega

private theorem bad_v {e : VLink j k} (h : e∈vCuts p) :
    upper e∈badRows p ∧ lower e∈badRows p := by
  have h₁ := Finset.mem_image_of_mem upper h
  have h₂ := Finset.mem_image_of_mem lower h
  simp only [badRows,Finset.mem_union]
  exact ⟨Or.inl (Or.inl (Or.inl h₁)),Or.inl (Or.inl (Or.inr h₂))⟩

private theorem bad_h {e : HLink j} (h : e∈hCuts p) :
    left (k:=k) e∈badRows p ∧ right (k:=k) e∈badRows p := by
  have h₁ := Finset.mem_image_of_mem (left (k:=k)) h
  have h₂ := Finset.mem_image_of_mem (right (k:=k)) h
  simp only [badRows,Finset.mem_union]
  exact ⟨Or.inl (Or.inr (Or.inl h₁)),Or.inl (Or.inr (Or.inr h₂))⟩

private theorem bad_end (c : Fin 4) : (c,0,0)∈badRows p ∧ (c,Fin.last j,0)∈badRows p := by
  simp only [badRows,Finset.mem_union]
  exact ⟨Or.inr (Or.inl (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩)),
    Or.inr (Or.inr (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩))⟩

private noncomputable abbrev SharedAt (r s : Row j k) := ↑(WickPairing.shared r.2 s.2)
private noncomputable abbrev Code :=
  (∀ r : ↑(badRows p), Slot r.val ≃ Slot (p r.val)) ×
  (∀ e : ↑(chosen p (side p)), SharedAt (upper e.val) (lower e.val) ≃
    SharedAt (p (upper e.val)) (p (lower e.val)))

private noncomputable def encode (f : System p) : Code p :=
  (fun r => f.val r.val,fun e => (diagram p f).sharedEquiv (valid p f)
    e.val.1 (upper e.val).2 (lower e.val).2 (Finset.mem_filter.mp e.property).2.1)

private theorem forced_horizontal (f g : System p) (c : Fin 4) (a b : Square j k)
    (h : (p (c,a)).1=(p (c,b)).1) (hadj : WickPairing.Horizontal a b)
    (v : Column j k) (ha : Incident a v) (hb : Incident b v) :
    (f.val (c,a) ⟨v,ha⟩).val=(g.val (c,a) ⟨v,ha⟩).val := by
  let z : ↑(WickPairing.shared a b) := ⟨v,(WickPairing.mem_shared _ _ _).2 ⟨ha,hb⟩⟩
  let sf := (diagram p f).sharedEquiv (valid p f) c a b h
  let sg := (diagram p g).sharedEquiv (valid p g) c a b h
  have hc := ((diagram p f).matched_shared_card (valid p f) c a b h).trans (WickPairing.hcard hadj)
  exact Finset.card_le_one_iff.mp hc.le (sf z).property (sg z).property

private theorem vert_slots (f g : System p) (he : encode p f=encode p g) (e : VLink j k)
    (hh : e∈chosen p (side p)) (b : Bool) :
    let v : Column j k := .inr (.inl (e.2.1,e.2.2,b))
    let u : Slot (upper e) := ⟨v,Incident.upper _ _ _⟩
    let l : Slot (lower e) := ⟨v,Incident.lower _ _ _⟩
    (f.val (upper e) u).val=(g.val (upper e) u).val ∧
      (f.val (lower e) l).val=(g.val (lower e) l).val := by
  intro v u l
  let z : SharedAt (upper e) (lower e) := ⟨v,(WickPairing.mem_shared _ _ _).2 ⟨u.property,l.property⟩⟩
  have hu := congrArg (fun C : Code p => (C.2 ⟨e,hh⟩ z).val) he
  change (f.val (upper e) u).val=(g.val (upper e) u).val at hu
  have hp := (Finset.mem_filter.mp hh).2.1
  have hf := (diagram p f).shared_slot_agrees (valid p f) (upper e) (lower e) rfl hp u l rfl
  have hg := (diagram p g).shared_slot_agrees (valid p g) (upper e) (lower e) rfl hp u l rfl
  exact ⟨hu,hf.symm.trans (hu.trans hg)⟩

private theorem tag_unique {r : Row j k} (x y : Slot r) (hx : tagged x.val=true)
    (hy : tagged y.val=true) : x.val=y.val := by
  obtain ⟨x,hx'⟩ := x
  obtain ⟨y,hy'⟩ := y
  rcases x with x | x | x <;> rcases y with y | y | y <;> try contradiction
  have he := ((WickPairing.terminal_slot _ _).1 hx').symm.trans ((WickPairing.terminal_slot _ _).1 hy')
  exact congrArg (fun i => Sum.inr (Sum.inr i)) (congrArg Prod.fst he)

private theorem preferred_agrees (f g : System p) (he : encode p f=encode p g)
    (r : Row j k) (hr : preferred p (side p) r) (x : Slot r) :
    (f.val r x).val=(g.val r x).val := by
  by_cases hbad : r∈badRows p
  · exact congrArg (fun C : Code p => (C.1 ⟨r,hbad⟩ x).val) he
  rcases r with ⟨c,a⟩
  rcases x with ⟨v,hx⟩
  cases hx with
  | left i =>
    induction i using Fin.cases with
    | zero => exact False.elim (hbad (bad_end p c).1)
    | succ e =>
      have hn : (c,e)∉hCuts p := fun h => hbad (bad_h p h).2
      have hp : (p (left (c,e))).1=(p (right (c,e))).1 :=
        Classical.not_not.mp (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      exact forced_horizontal p f g c _ _ hp.symm ⟨e,Or.inr ⟨rfl,rfl⟩⟩ _
        (Incident.left e.succ) (Incident.right e.castSucc)
  | right i =>
    induction i using Fin.lastCases with
    | last => exact False.elim (hbad (bad_end p c).2)
    | cast e =>
      have hn : (c,e)∉hCuts p := fun h => hbad (bad_h p h).1
      have hp : (p (left (c,e))).1=(p (right (c,e))).1 :=
        Classical.not_not.mp (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      exact forced_horizontal p f g c _ _ hp ⟨e,Or.inl ⟨rfl,rfl⟩⟩ _
        (Incident.right e.castSucc) (Incident.left e.succ)
  | upper i e b =>
    have hn : (c,i,e)∉vCuts p := fun h => hbad (bad_v p h).1
    have hp : (p (upper (c,i,e))).1=(p (lower (c,i,e))).1 :=
      Classical.not_not.mp (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    exact (vert_slots p f g he (c,i,e) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hr⟩) b).1
  | lower i e b =>
    have hn : (c,i,e)∉vCuts p := fun h => hbad (bad_v p h).2
    have hp : (p (upper (c,i,e))).1=(p (lower (c,i,e))).1 :=
      Classical.not_not.mp (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hs : preferred p (side p) (upper (c,i,e)) := by
      unfold preferred
      rw [hp]
      exact hr
    exact (vert_slots p f g he (c,i,e) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hs⟩) b).2
  | terminal i =>
    exact tag_unique _ _ (((diagram p f).property _).2.2 ⟨_,Incident.terminal i⟩).1
      (((diagram p g).property _).2.2 ⟨_,Incident.terminal i⟩).1

private theorem encode_injective : Function.Injective (encode p) := by
  intro f g he
  apply Subtype.ext
  funext r
  apply Equiv.ext
  intro x
  apply Subtype.ext
  by_cases hr : preferred p (side p) r
  · exact preferred_agrees p f g he r hr x
  · have invol : p (p r)=r := ((diagram p f).property r).2.1
    have hn : (p r).1≠r.1 := ((diagram p f).property r).1
    have hpr : preferred p (side p) (p r) := by
      unfold preferred at hr ⊢
      rw [invol]
      cases hside : side p <;> simp [hside] at hr ⊢
      · exact lt_of_le_of_ne hr (Ne.symm hn)
      · exact lt_of_le_of_ne hr hn
    have hh := preferred_agrees p f g he (p r) hpr (f.val r x)
    have h₁ := (((diagram p f).property r).2.2 x).2
    have h₂ := (((diagram p g).property r).2.2 x).2
    apply congrArg Subtype.val
    apply (g.val (p r)).injective
    exact Subtype.ext (hh.symm.trans (h₁.trans h₂.symm))

/-- At fixed square matching, the interior vertical slot swaps cost at
most one bit per preferred uncut link. Only squares at a cut or an
external endpoint need their whole slot permutations recorded. -/
theorem system_count :
    Nat.card (System p) ≤ 2^(2*((j+1)*k))*24^(2*((vCuts p).card+(hCuts p).card)+8) := by
  classical
  apply (Nat.card_le_card_of_injective _ (encode_injective p)).trans
  rw [Code,Nat.card_prod,Nat.card_pi,Nat.card_pi]
  have hb : (∏ r : ↑(badRows p), Nat.card (Slot r.val ≃ Slot (p r.val))) ≤
      24^(badRows p).card := by
    calc _ ≤ ∏ _ : ↑(badRows p), (24 : ℕ) := Finset.prod_le_prod fun r _ => WickPairing.slot_equiv_count _ _
         _ = _ := by simp
  have hc : (∏ e : ↑(chosen p (side p)), Nat.card (SharedAt (upper e.val) (lower e.val) ≃
      SharedAt (p (upper e.val)) (p (lower e.val)))) ≤ 2^(chosen p (side p)).card := by
    calc _ ≤ ∏ _ : ↑(chosen p (side p)), (2 : ℕ) := by
           apply Finset.prod_le_prod
           intro e _
           apply WickPairing.equiv_card_le (n:=2)
           rw [Fintype.card_coe]
           exact (WickPairing.vcard ⟨e.val.2.1,e.val.2.2,Or.inl ⟨rfl,rfl⟩⟩).le
         _ = _ := by simp
  rw [Nat.mul_comm (2^_)]
  exact Nat.mul_le_mul (hb.trans (Nat.pow_le_pow_right (by decide) (bad_card p)))
    (hc.trans (Nat.pow_le_pow_right (by decide) (chosen_card p)))

end SlotCount

/-- Storage at a fixed pair of cut counts. Alongside the two finite cut
sets this stores a permutation of components, their orientations, the
swaps of interior column pairs, and at most one four-slot permutation
per square incident with a cut or external endpoint. -/
noncomputable abbrev CutCode (R J D Q : ℕ) :=
  (↑((Finset.univ : Finset (Fin (4*R))).powersetCard D)) ×
  (↑((Finset.univ : Finset (Fin (4*J))).powersetCard Q)) ×
  Equiv.Perm (Fin (D+Q+4)) ×
  (Fin (D+Q+4) → Bool) × (Fin (2*(R-J)) → Bool) ×
  (Fin (2*(D+Q)+8) → Equiv.Perm (Fin 4))

def baseCount := 24*2^4*24^8
def stepCount := 40*2*24^2

theorem cut_code_count {R J D Q z : ℕ} (hR : 0< R) (hJ : J^2≤ R) (hz : 2*D+Q≤6*z) :
    Nat.card (CutCode R J D Q) ≤
      2^(2*(R-J))*(baseCount*(stepCount^6)^z)*R^(3*z) := by
  classical
  have hc := cut_positions_at_deficit hR hJ hz
  have he : Nat.card (CutCode R J D Q) =
      ((4*R).choose D*(4*J).choose Q*(D+Q+4).factorial)*
        (2^(D+Q+4)*2^(2*(R-J))*24^(2*(D+Q)+8)) := by
    simp [CutCode,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_perm,
      Nat.mul_assoc,show Nat.factorial 4=24 from rfl]
  rw [he]
  calc _ ≤ (24*40^(D+Q)*R^(3*z))*(2^(D+Q+4)*2^(2*(R-J))*24^(2*(D+Q)+8)) :=
          Nat.mul_le_mul_right _ hc
       _ = 2^(2*(R-J))*(baseCount*stepCount^(D+Q))*R^(3*z) := by
          simp only [baseCount,stepCount,mul_pow,pow_add,pow_mul]
          ring
       _ ≤ _ := by
          rw [←pow_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by decide : 0< stepCount) (by omega))))

private theorem sigma_bound {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Finite (β a)]
    (M : ℕ) (h : ∀ a, Nat.card (β a)≤ M) :
    Nat.card (Σ a, β a) ≤ Fintype.card α*M := by
  classical
  rw [Nat.card_sigma]
  calc _ ≤ ∑ _ : α, M := Finset.sum_le_sum fun a _ => h a
       _ = _ := by simp

namespace WickPairing
variable {j k : ℕ}

abbrev AtCuts (j k D Q : ℕ) := {W : WickPairing j k // W.Valid ∧
  (SlotCount.vCuts W.val.1).card=D ∧ (SlotCount.hCuts W.val.1).card=Q}

private noncomputable abbrev CutPair (j k D Q : ℕ) :=
  (↑((Finset.univ : Finset (SlotCount.VLink j k)).powersetCard D)) ×
    (↑((Finset.univ : Finset (SlotCount.HLink j)).powersetCard Q))

private abbrev Positions {D Q : ℕ} (C : CutPair j k D Q) := {p : Equiv.Perm (Row j k) //
  ∃ W : WickPairing j k, ∃ hv : W.Valid, (W.labels hv).verticalCuts=C.1.val ∧
    (W.labels hv).horizontalCuts=C.2.val ∧ W.val.1=p}

private noncomputable abbrev CompleteCode (j k D Q : ℕ) :=
  (C : CutPair j k D Q) × (p : Positions C) × SlotCount.System p.val

private noncomputable def completeEncode {D Q : ℕ} (w : AtCuts j k D Q) : CompleteCode j k D Q :=
  let W := w.val
  let C : CutPair j k D Q :=
    (⟨SlotCount.vCuts W.val.1,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,w.property.2.1⟩⟩,
    ⟨SlotCount.hCuts W.val.1,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,w.property.2.2⟩⟩)
  let p : Positions C := ⟨W.val.1,W,w.property.1,rfl,rfl,rfl⟩
  ⟨C,p,⟨W.val.2,W.property,w.property.1⟩⟩

private theorem completeEncode_injective {D Q : ℕ} : Function.Injective (completeEncode (j:=j) (k:=k) (D:=D) (Q:=Q)) := by
  intro v w he
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun C : CompleteCode j k D Q => (⟨C.2.1.val,C.2.2.val⟩ : RawPairing j k)) he

/-- Complete diagram count at fixed numbers of vertical and horizontal
cuts, before assigning any of the physical column labels. -/
theorem fixed_cut_count (D Q : ℕ) :
    Nat.card (AtCuts j k D Q) ≤ Nat.card (CutCode ((j+1)*(k+1)) (j+1) D Q) := by
  classical
  let R := (j+1)*(k+1)
  let J := j+1
  let M := 2^(2*((j+1)*k))*24^(2*(D+Q)+8)
  let N := (4+D+Q).factorial*2^(4+D+Q)
  have hslots (C : CutPair j k D Q) (p : Positions C) : Nat.card (SlotCount.System p.val)≤ M := by
    obtain ⟨W,hv,hV,hH,hp⟩ := p.property
    have he : SlotCount.vCuts p.val=C.1.val := hp ▸ hV
    have hf : SlotCount.hCuts p.val=C.2.val := hp ▸ hH
    simpa only [he,hf,(Finset.mem_powersetCard.mp C.1.property).2,
      (Finset.mem_powersetCard.mp C.2.property).2,M] using SlotCount.system_count p.val
  have hrows (C : CutPair j k D Q) : Fintype.card (Positions C)≤ N := by
    rw [←Nat.card_eq_fintype_card]
    simpa only [N,(Finset.mem_powersetCard.mp C.1.property).2,(Finset.mem_powersetCard.mp C.2.property).2] using
      square_matchings_count C.1.val C.2.val
  have hcount (C : CutPair j k D Q) : Nat.card ((p : Positions C) × SlotCount.System p.val)≤ N*M :=
    (sigma_bound M (hslots C)).trans (Nat.mul_le_mul_right M (hrows C))
  have hC : Fintype.card (CutPair j k D Q) ≤ (4*R).choose D*(4*J).choose Q := by
    simp only [CutPair,Fintype.card_prod,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,
      SlotCount.VLink,SlotCount.HLink,Fintype.card_fin,Fintype.card_prod]
    exact Nat.mul_le_mul (Nat.choose_le_choose D (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.le_succ _))))
      (Nat.choose_le_choose Q (Nat.mul_le_mul_left 4 (Nat.le_succ j)))
  have hx := (Nat.card_le_card_of_injective _ (completeEncode_injective (j:=j) (k:=k) (D:=D) (Q:=Q))).trans
    ((sigma_bound (N*M) hcount).trans (Nat.mul_le_mul_right _ hC))
  apply hx.trans_eq
  have hdiff : (j+1)*(k+1)-(j+1)=(j+1)*k := by rw [Nat.mul_succ,Nat.add_sub_cancel]
  simp [CutCode,Nat.card_eq_fintype_card,Fintype.card_perm,N,M,R,J,hdiff,show Nat.factorial 4=24 from rfl]
  ac_rfl

/-- Four-copy Wick diagrams with exactly `z` mandatory column
identifications beyond the completely paired count. -/
abbrev AtDeficit (j k z : ℕ) := {W : WickPairing j k // W.Valid ∧
  Nat.card W.Class+z=4*((j+1)*(k+1))+2}

private theorem linear_le_seven_pow (n : ℕ) : 6*n+1≤7^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- Uniform four-copy diagram bound. The explicit constants are
absolute. After the interior slot swaps are removed, each lost column
costs at most three powers of the number of squares in one word. -/
theorem four_copy_count (z : ℕ) (hJ : (j+1)^2≤(j+1)*(k+1)) :
    Nat.card (AtDeficit j k z) ≤
      2^(2*((j+1)*(k+1)-(j+1)))*baseCount*(49*stepCount^6)^z*((j+1)*(k+1))^(3*z) := by
  classical
  let R := (j+1)*(k+1)
  let J := j+1
  let B := 2^(2*(R-J))*(baseCount*(stepCount^6)^z)*R^(3*z)
  let Tag := Fin (6*z+1) × Fin (6*z+1)
  let fiber := fun t : Tag => {w : AtCuts j k t.1.val t.2.val // 2*t.1.val+t.2.val≤6*z}
  have hf (t : Tag) : Nat.card (fiber t)≤ B := by
    by_cases h : 2*t.1.val+t.2.val≤6*z
    · have h₁ : Nat.card (fiber t)≤ Nat.card (AtCuts j k t.1.val t.2.val) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      exact h₁.trans ((fixed_cut_count _ _).trans
        (cut_code_count (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hJ h))
    · let : IsEmpty (fiber t) := ⟨fun w => h w.property⟩
      simp
  let f : AtDeficit j k z → (t : Tag) × fiber t := fun w => by
    let W := w.val
    let D := (SlotCount.vCuts W.val.1).card
    let Q := (SlotCount.hCuts W.val.1).card
    have he : 2*D+Q≤6*z := W.switch_deficit w.property.1 z w.property.2
    exact ⟨(⟨D,by omega⟩,⟨Q,by omega⟩),⟨⟨W,w.property.1,rfl,rfl⟩,he⟩⟩
  have hi : Function.Injective f := fun v w hw =>
    Subtype.ext (congrArg (fun q : (t : Tag) × fiber t => q.2.val.val) hw)
  have he := (Nat.card_le_card_of_injective f hi).trans (sigma_bound B hf)
  have ht : Fintype.card Tag≤49^z := by
    have hh := Nat.mul_le_mul (linear_le_seven_pow z) (linear_le_seven_pow z)
    simpa only [Tag,Fintype.card_prod,Fintype.card_fin,←mul_pow,show 7*7=49 by decide] using hh
  apply he.trans ((Nat.mul_le_mul_right B ht).trans_eq ?_)
  simp only [B,J,R,mul_pow]
  ring

private theorem geometric_convolution (b d n : ℕ) (hd : 2*b≤ d) :
    ∑ z∈Finset.range (n+1), b^z*d^(n-z)≤2*d^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right,pow_zero,one_mul,Nat.sub_zero,pow_succ b]
    calc _ = b*(∑ z∈Finset.range (n+1), b^z*d^(n-z))+d^(n+1) := by
           rw [Finset.mul_sum]
           congr 1
           apply Finset.sum_congr rfl
           intro z _
           ring
         _ ≤ b*(2*d^n)+d^(n+1) := Nat.add_le_add_right (Nat.mul_le_mul_left b ih) _
         _ = (2*b)*d^n+d^(n+1) := by ring
         _ ≤ d*d^n+d^(n+1) := Nat.add_le_add_right (Nat.mul_le_mul_right (d^n) hd) _
         _ = 2*d^(n+1) := by ring

abbrev Labeled (j k d : ℕ) := (w : {W : WickPairing j k // W.Valid}) × (w.val.Class → Fin d)

/-- Total number of valid four-copy diagrams with physical column
assignments satisfying the slot and boundary constraints. Allowing
additional equalities among the assigned labels gives an upper bound
for the column-injective word sum. -/
theorem labeled_four_copy_count (d : ℕ) (hJ : (j+1)^2≤(j+1)*(k+1))
    (hd : 2*((49*stepCount^6)*((j+1)*(k+1))^3)≤ d) :
    Nat.card (Labeled j k d) ≤
      2*baseCount*2^(2*((j+1)*(k+1)-(j+1)))*d^(4*((j+1)*(k+1))+2) := by
  classical
  let R := (j+1)*(k+1)
  let J := j+1
  let n := 4*R+2
  let b := (49*stepCount^6)*R^3
  let A := 2^(2*(R-J))*baseCount
  let F := fun z : Fin (n+1) => (w : AtDeficit j k z.val) × (w.val.Class → Fin d)
  let f : Labeled j k d → (z : Fin (n+1)) × F z := fun x => by
    let z := n-Nat.card x.1.val.Class
    have hc : Nat.card x.1.val.Class≤ n := x.1.val.class_le x.1.property
    exact ⟨⟨z,by dsimp [z]; omega⟩,⟨x.1.val,x.1.property,by dsimp [z]; omega⟩,x.2⟩
  have hi : Function.Injective f := by
    intro x y he
    exact congrArg (fun q : (z : Fin (n+1)) × F z =>
      (⟨⟨q.2.1.val,q.2.1.property.1⟩,q.2.2⟩ : Labeled j k d)) he
  have hF (z : Fin (n+1)) : Nat.card (F z)≤ A*(b^z.val*d^(n-z.val)) := by
    let : Fintype (AtDeficit j k z.val) := Fintype.ofFinite _
    have hc (w : AtDeficit j k z.val) : Nat.card (w.val.Class → Fin d)≤ d^(n-z.val) := by
      have hz : Nat.card w.val.Class+z.val=n := w.property.2
      have hnum : Nat.card w.val.Class=n-z.val := by omega
      rw [Nat.card_fun,Nat.card_fin,hnum]
    have hs := sigma_bound (d^(n-z.val)) hc
    rw [←Nat.card_eq_fintype_card] at hs
    apply hs.trans ((Nat.mul_le_mul_right (d^(n-z.val)) (four_copy_count z.val hJ)).trans_eq ?_)
    simp only [A,b,R,J,mul_pow,←pow_mul]
    ring
  apply (Nat.card_le_card_of_injective f hi).trans
  rw [Nat.card_sigma]
  calc _ ≤ ∑ z : Fin (n+1), A*(b^z.val*d^(n-z.val)) := Finset.sum_le_sum fun z _ => hF z
       _ = A*(∑ z∈Finset.range (n+1), b^z*d^(n-z)) := by
         rw [←Finset.mul_sum]
         exact congrArg (A*·) (Fin.sum_univ_eq_sum_range (fun z => b^z*d^(n-z)) _)
       _ ≤ A*(2*d^n) := Nat.mul_le_mul_left A (geometric_convolution b d n hd)
       _ = _ := by dsimp [A,n,R,J]; ring

end WickPairing

namespace TwoCopy
variable {j k d : ℕ}

/-- The physical Gaussian row type, given by its ordinary columns and
the distinguished doubled column when present. -/
noncomputable def tensorType (f : Column j k ↪ Fin d) (a : Square j k) : Finset (Fin d×Bool) :=
  Finset.univ.image fun x : Slot (0,a) => (f x.val,tagged x.val)

/-- A physical column occurs with at most one tag in any row type. -/
theorem tensorType_column_unique (f : Column j k ↪ Fin d) (a : Square j k) {i : Fin d} {u v : Bool}
    (hu : (i,u)∈tensorType f a) (hv : (i,v)∈tensorType f a) : u=v := by
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hu
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hv
  have he : x.val=y.val := f.injective ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm)
  exact (congrArg Prod.snd hx).symm.trans ((congrArg tagged he).trans (congrArg Prod.snd hy))

private theorem double_set (f : Column j k ↪ Fin d) (a : Square j k) :
    (tensorType f a).filter (fun x => x.2=true)=
      if a.2=Fin.last k then {(f (.inr (.inr a.1)),true)} else ∅ := by
  classical
  ext q
  constructor
  · intro h
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨v,hv⟩,_,rfl⟩ := Finset.mem_image.mp hm
    rcases v with v | v | i <;> try contradiction
    have hh := (WickPairing.terminal_slot _ _).mp hv
    change a=(i,Fin.last k) at hh
    subst a
    simp [tagged]
  · intro h
    split_ifs at h with he
    · have hq := Finset.mem_singleton.mp h
      subst q
      let x : Slot (0,a) := ⟨.inr (.inr a.1),(WickPairing.terminal_slot _ _).2 (Prod.ext rfl he)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,rfl⟩
    · exact False.elim (Finset.notMem_empty _ h)

/-- Ordinary and doubled physical coordinates in each native tensor
row. A terminal row has two ordinary and one doubled coordinate. A
wrapping row has four ordinary coordinates. -/
theorem tensorType_tag_counts (f : Column j k ↪ Fin d) (a : Square j k) :
    ((tensorType f a).filter (fun q => q.2=false)).card=(if a.2=Fin.last k then 2 else 4) ∧
    ((tensorType f a).filter (fun q => q.2=true)).card=(if a.2=Fin.last k then 1 else 0) := by
  classical
  have hc : (tensorType f a).card=Fintype.card (Slot (0,a)) := by
    unfold tensorType
    rw [Finset.card_image_of_injective,Finset.card_univ]
    exact fun x y he => Subtype.ext (f.injective (congrArg Prod.fst he))
  have hn : ((tensorType f a).filter (fun q => ¬q.2=true))=(tensorType f a).filter (fun q => q.2=false) := by
    ext q
    cases h : q.2 <;> simp [h]
  have hs := Finset.card_filter_add_card_filter_not (s:=tensorType f a) (fun q => q.2=true)
  rw [hn,double_set,hc,WickPairing.slot_card_exact] at hs
  rw [double_set]
  change _+_=(if a.2=Fin.last k then 3 else 4) at hs
  by_cases h : a.2=Fin.last k <;> simp [h] at hs ⊢ <;> omega

theorem tensorType_degree_sum (f : Column j k ↪ Fin d) (a : Square j k) :
    ∑ q∈tensorType f a, (if q.2 then 2 else 1 : ℕ)=4 := by
  classical
  have he := tensorType_tag_counts f a
  have hn : ((tensorType f a).filter (fun q => ¬q.2=true))=(tensorType f a).filter (fun q => q.2=false) := by
    ext q
    cases h : q.2 <;> simp [h]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,hn,nsmul_eq_mul,he.1,he.2]
  split_ifs <;> decide

/-- Counting the physical indices carrying a flag gives the same count
as filtering the tensor type itself. This form applies to products over
all `Fin d` coordinates. -/
theorem tensorType_index_count (f : Column j k ↪ Fin d) (a : Square j k) (o : Bool) :
    (Finset.univ.filter (fun i : Fin d => (i,o)∈tensorType f a)).card=
    ((tensorType f a).filter (fun q => q.2=o)).card := by
  classical
  let S := tensorType f a
  let T := Finset.univ.filter (fun i : Fin d => (i,o)∈S)
  have he : T.image (fun i => (i,o))=S.filter (fun q => q.2=o) := by
    ext q
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,rfl⟩
    · intro h
      obtain ⟨hq,ho⟩ := Finset.mem_filter.mp h
      have hpair : (q.1,o)=q := Prod.ext rfl ho.symm
      exact Finset.mem_image.mpr ⟨q.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpair.symm ▸ hq⟩,hpair⟩
  change T.card=(S.filter _).card
  rw [←he,Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]

/-- A word has exactly one doubled row per stem and `k` ordinary rows
above it. This product identity applies directly to their individual
Gaussian normalizing constants. -/
theorem prod_by_terminal {M : Type*} [CommMonoid M] (j k : ℕ) (terminal ordinary : M) :
    (∏ a : Square j k, if a.2=Fin.last k then terminal else ordinary) =
      terminal^(j+1)*ordinary^((j+1)*k) := by
  have h : (∏ t : Fin (k+1), if t=Fin.last k then terminal else ordinary) = ordinary^k*terminal := by
    rw [Fin.prod_univ_castSucc]
    simp
  rw [Fintype.prod_prod_type]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,←pow_mul]
  rw [Nat.mul_comm k (j+1),mul_comm]

private noncomputable def typeEquiv (f : Column j k ↪ Fin d) (a : Square j k) :
    Slot (0,a) ≃ ↑(tensorType f a) :=
  Equiv.ofBijective (fun x => ⟨(f x.val,tagged x.val),Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun x y he => Subtype.ext (f.injective (congrArg (fun v : ↑(tensorType f a) => v.val.1) he)),by
      rintro ⟨t,ht⟩
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨x,rfl⟩⟩

/-- Equality of physical row types is equivalent to the existence of a
label- and tag-preserving slot bijection. Physical injectivity makes the
slot bijection unique. -/
theorem tensorType_eq_iff (f g : Column j k ↪ Fin d) (a b : Square j k) :
    tensorType f a=tensorType g b ↔ ∃ e : Slot (0,a) ≃ Slot (0,b),
      ∀ x, tagged (e x).val=tagged x.val ∧ g (e x).val=f x.val := by
  constructor
  · intro he
    let h : ↑(tensorType f a) ≃ ↑(tensorType g b) :=
      ⟨fun x => ⟨x.val,he ▸ x.property⟩,fun x => ⟨x.val,he.symm ▸ x.property⟩,fun _ => rfl,fun _ => rfl⟩
    let e := (typeEquiv f a).trans (h.trans (typeEquiv g b).symm)
    refine ⟨e,fun x => ?_⟩
    have hv := congrArg Subtype.val ((typeEquiv g b).apply_symm_apply (h (typeEquiv f a x)))
    exact ⟨congrArg Prod.snd hv,congrArg Prod.fst hv⟩
  · rintro ⟨e,he⟩
    ext v
    constructor
    · intro hv
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨e x,Finset.mem_univ _,Prod.ext (he x).2 (he x).1⟩
    · intro hv
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨x,rfl⟩ := e.surjective y
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,Prod.ext (he x).2.symm (he x).1.symm⟩

theorem tensorType_injective (f : Column j k ↪ Fin d) : Function.Injective (tensorType f) := by
  intro a b he
  by_contra hn
  obtain ⟨e,he⟩ := (tensorType_eq_iff f f a b).1 he
  let emb : Slot (0,a) ↪ ↑(WickPairing.shared a b) :=
    ⟨fun x => ⟨x.val,(WickPairing.mem_shared _ _ _).2
      ⟨x.property,(f.injective (he x).2) ▸ (e x).property⟩⟩,fun x y h =>
        Subtype.ext (congrArg (fun q : ↑(WickPairing.shared a b) => q.val) h)⟩
  have hc := (WickPairing.slot_card_ge_three (0,a)).trans (Fintype.card_le_of_injective emb emb.injective)
  rw [Fintype.card_coe] at hc
  obtain hh | hv := WickPairing.touching hn (Finset.card_pos.mp (by omega))
  · have h := WickPairing.hcard hh
    omega
  · have h := WickPairing.vcard hv
    omega

abbrev Bits (j k : ℕ) := Fin (j+1)×Fin k → Bool

private def flip (b : Bits j k) : Column j k → Column j k
  | .inl v => .inl v
  | .inr (.inl (i,t,o)) => .inr (.inl (i,t,if b (i,t) then !o else o))
  | .inr (.inr i) => .inr (.inr i)

private theorem flip_twice (b : Bits j k) (v : Column j k) : flip b (flip b v)=v := by
  rcases v with v | ⟨i,t,o⟩ | i
  · rfl
  · cases h : b (i,t) <;> simp [flip,h]
  · rfl

def swaps (b : Bits j k) : Equiv.Perm (Column j k) where
  toFun := flip b
  invFun := flip b
  left_inv := flip_twice b
  right_inv := flip_twice b

private theorem incident_flip (b : Bits j k) {a : Square j k} {v : Column j k} (h : Incident a v) :
    Incident a (swaps b v) := by
  cases h with
  | left i => exact Incident.left _
  | right i => exact Incident.right _
  | upper i e o => exact Incident.upper _ _ _
  | lower i e o => exact Incident.lower _ _ _
  | terminal i => exact Incident.terminal _

private theorem tag_flip (b : Bits j k) (v : Column j k) : tagged (swaps b v)=tagged v := by
  rcases v with v | ⟨i,t,o⟩ | i <;> rfl

/-- An ordered pair of physical labelings contributing one identity
row pairing to the second moment. Their two external columns agree,
and at every square a tag-preserving bijection identifies its columns. -/
def Paired (j k d : ℕ) := {p : (Column j k ↪ Fin d) × (Column j k ↪ Fin d) //
  (∀ o : Bool, p.1 (.inl (WickPairing.outside o))=p.2 (.inl (WickPairing.outside o))) ∧
  ∀ a : Square j k, ∃ e : Equiv.Perm (Slot (0,a)), ∀ x, tagged (e x).val=tagged x.val ∧
    p.1 x.val=p.2 (e x).val}

instance : Finite (Paired j k d) := by unfold Paired; infer_instance

private def paired (b : Bits j k) (f : Column j k ↪ Fin d) : Paired j k d := by
  refine ⟨(f,(swaps b).toEmbedding.trans f),fun _ => rfl,fun a => ?_⟩
  let e : Equiv.Perm (Slot (0,a)) :=
    ⟨fun x => ⟨swaps b x.val,incident_flip b x.property⟩,
     fun x => ⟨swaps b x.val,incident_flip b x.property⟩,
     fun x => Subtype.ext (flip_twice b x.val),fun x => Subtype.ext (flip_twice b x.val)⟩
  exact ⟨e,fun x => ⟨tag_flip b x.val,congrArg f (flip_twice b x.val).symm⟩⟩

/-- Count the diagonal Gaussian contractions, including the independent
swaps of the two columns between every successive pair of stem rows. -/
theorem paired_count : d.descFactorial (2*((j+1)*(k+1))+1)*2^((j+1)*k) ≤
    Nat.card (Paired j k d) := by
  classical
  let enc : (Column j k ↪ Fin d) × Bits j k → Paired j k d := fun x => paired x.2 x.1
  have hi : Function.Injective enc := by
    rintro ⟨f,b⟩ ⟨g,c⟩ he
    have hfg : f=g := congrArg (fun x : Paired j k d => x.val.1) he
    subst g
    have hbc : b=c := by
      funext e
      rcases e with ⟨i,t⟩
      let v : Column j k := .inr (.inl (i,t,false))
      have hh := congrArg (fun x : Paired j k d => x.val.2 v) he
      have he' : flip b v=flip c v := f.injective hh
      cases hb : b (i,t) <;> cases hc : c (i,t) <;> simp [v,flip,hb,hc] at he' ⊢
    subst c
    rfl
  have hc : Fintype.card (Column j k)=2*((j+1)*(k+1))+1 := by
    simp [Column,Fintype.card_sum,Fintype.card_prod]
    ring
  have hh := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_embedding_eq,hc,
    Fintype.card_fin,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_prod] using hh

end TwoCopy

namespace FourCopy
variable {j k d : ℕ}

/-- A term of the Gaussian Wick expansion: four column-injective words
with the two trace identifications, and a fixed-point-free pairing of
all rows that matches their physical Gaussian types. -/
def Contraction (j k d : ℕ) :=
  {t : (Fin 4 → Column j k ↪ Fin d) × Equiv.Perm (Row j k) //
    (∀ c o, t.1 c (.inl (WickPairing.outside o))=
        t.1 (WickPairing.tracePartner c) (.inl (WickPairing.outside o))) ∧
    ∀ r, t.2 r≠r ∧ t.2 (t.2 r)=r ∧
      TwoCopy.tensorType (t.1 r.1) r.2=TwoCopy.tensorType (t.1 (t.2 r).1) (t.2 r).2}

variable (t : Contraction j k d)
private abbrev cols := t.val.1
private abbrev mate := t.val.2

private noncomputable def slotMap (r : Row j k) : Slot r ≃ Slot (mate t r) :=
  Classical.choose ((TwoCopy.tensorType_eq_iff _ _ _ _).1 (t.property.2 r).2.2)

private theorem slotMap_spec (r : Row j k) (x : Slot r) :
    tagged (slotMap t r x).val=tagged x.val ∧ cols t (mate t r).1 (slotMap t r x).val=cols t r.1 x.val :=
  Classical.choose_spec ((TwoCopy.tensorType_eq_iff _ _ _ _).1 (t.property.2 r).2.2) x

private theorem different_copy (r : Row j k) : (mate t r).1≠r.1 := by
  intro he
  have htype := (t.property.2 r).2.2
  change TwoCopy.tensorType (cols t r.1) r.2=TwoCopy.tensorType (cols t (mate t r).1) (mate t r).2 at htype
  rw [he] at htype
  exact (t.property.2 r).1 (Prod.ext he ((TwoCopy.tensorType_injective _ htype).symm))

private noncomputable def diagram : WickPairing j k := by
  refine ⟨⟨mate t,slotMap t⟩,fun r => ⟨different_copy t r,(t.property.2 r).2.1,fun x => ⟨(slotMap_spec t r x).1,?_⟩⟩⟩
  let y := slotMap t (mate t r) (slotMap t r x)
  have hc := congrArg Prod.fst (t.property.2 r).2.1
  have he := congrArg (fun c => cols t c y.val) hc
  exact (cols t r.1).injective (he.symm.trans ((slotMap_spec t (mate t r) _).2.trans (slotMap_spec t r x).2))

private noncomputable def physical : (diagram t).Class → Fin d :=
  Quot.lift (fun x : Occ j k => cols t x.1 x.2) (by
    intro x y h
    cases h with
    | matched r x => exact (slotMap_spec t r x).2.symm
    | boundary c o => exact t.property.1 c o)

private theorem diagram_valid : (diagram t).Valid :=
  fun c _ _ h => (cols t c).injective (congrArg (physical t) h)

private noncomputable def labeled : WickPairing.Labeled j k d :=
  ⟨⟨diagram t,diagram_valid t⟩,physical t⟩

private theorem labeled_injective : Function.Injective (labeled (j:=j) (k:=k) (d:=d)) := by
  intro t u he
  apply Subtype.ext
  apply Prod.ext
  · funext c
    apply Function.Embedding.ext
    intro v
    exact congrArg (fun w : WickPairing.Labeled j k d => w.2 (w.1.val.classOf (c,v))) he
  · exact congrArg (fun w : WickPairing.Labeled j k d => w.1.val.val.1) he

/-- Bound on the full physical fourth-moment Wick sum, including
all choices of four injective labelings and compatible Gaussian
pairings. The `2^(2(R−J)) d^(4R+2)` factor is the exact
normalization for the squared normalized Frobenius trace. -/
theorem contraction_count (d : ℕ) (hJ : (j+1)^2≤(j+1)*(k+1))
    (hd : 2*((49*stepCount^6)*((j+1)*(k+1))^3)≤ d) :
    Nat.card (Contraction j k d) ≤
      2*baseCount*2^(2*((j+1)*(k+1)-(j+1)))*d^(4*((j+1)*(k+1))+2) :=
  (Nat.card_le_card_of_injective _ labeled_injective).trans (WickPairing.labeled_four_copy_count d hJ hd)

end FourCopy

end EllipsoidFitting.Roadmap.StemComb
