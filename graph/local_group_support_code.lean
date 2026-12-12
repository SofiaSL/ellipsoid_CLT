import Mathlib
import Mathlib.Tactic

/-!
# Local group support code

This module collects the following parts, each in its own section:

- `four_slot_count`: Local multiplicity at a degree-four Fourier vertex
- `gram_strip_length_normal_form`: Canonical terminal physical lengths of actual strip peeling
- `local_group_support_code`: Local support lists with no global address per token
-/

/-! ## `four_slot_count` -/

section

/-!
# Local multiplicity at a degree-four Fourier vertex

The two Boolean coordinates identify four distinct half-edge slots. The first
coordinate records an unordered partition into two pairs; the second only
labels the two slots within each pair. Fixing the image of an entering slot
leaves at most two pair-preserving local bijections, and at most six arbitrary
local bijections. Repeated Hermite incidences still have distinct slots here.

This is a local cardinality result. It makes no assumption or conclusion about
which pair partitions a cut cactus isomorphism preserves.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.FourSlot

abbrev Slot := Bool × Bool

/-- Exchange the two half-edge slots in one pair. -/
def mate (s : Slot) : Slot := (s.1, !s.2)

/-- Choose the corresponding slot in the other pair. -/
def other (s : Slot) : Slot := (!s.1, s.2)

@[simp] theorem mate_ne (s : Slot) : mate s ≠ s := by
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;> decide

@[simp] theorem other_fst_ne (s : Slot) : (other s).1 ≠ s.1 := by
  rcases s with ⟨a, b⟩
  cases a <;> simp [other]

/-- An unordered pair partition is preserved even when its two pairs swap. -/
def PreservesPairs (e : Slot ≃ Slot) : Prop :=
  ∀ s t, (e s).1 = (e t).1 ↔ s.1 = t.1

private theorem eq_mate_of_fst_eq_of_ne {s t : Slot}
    (hf : s.1 = t.1) (hne : s ≠ t) : s = mate t := by
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [mate]

private theorem bool_eq_of_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Preserving the unordered partition is equivalent, in the needed direction,
to preserving the intrinsic mate of every individual slot. -/
theorem map_mate (e : Slot ≃ Slot) (he : PreservesPairs e) (s : Slot) :
    e (mate s) = mate (e s) := by
  apply eq_mate_of_fst_eq_of_ne
  · exact (he (mate s) s).mpr rfl
  · exact fun h => mate_ne s (e.injective h)

private theorem slot_cases (s t : Slot) :
    t = s ∨ t = mate s ∨ t = other s ∨ t = mate (other s) := by
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- All local bijections sending the chosen entering slot to its chosen image. -/
abbrev Rooted (s t : Slot) := {e : Slot ≃ Slot // e s = t}

/-- Local bijections also preserving the two-pair partition. -/
abbrev RootedPair (s t : Slot) := {e : Rooted s t // PreservesPairs e.val}

private def orientation (s t : Slot) (e : RootedPair s t) : Bool :=
  (e.val.val (other s)).2

private theorem orientation_injective (s t : Slot) :
    Function.Injective (orientation s t) := by
  intro e f h
  have he : e.val.val s = t := e.val.property
  have hf : f.val.val s = t := f.val.property
  have hef : (e.val.val s).1 = t.1 := congrArg Prod.fst he
  have hff : (f.val.val s).1 = t.1 := congrArg Prod.fst hf
  have heo : (e.val.val (other s)).1 ≠ t.1 := by
    intro h'
    exact other_fst_ne s ((e.property (other s) s).mp (h'.trans hef.symm))
  have hfo : (f.val.val (other s)).1 ≠ t.1 := by
    intro h'
    exact other_fst_ne s ((f.property (other s) s).mp (h'.trans hff.symm))
  have ho : e.val.val (other s) = f.val.val (other s) :=
    Prod.ext (bool_eq_of_ne heo hfo) h
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro u
  rcases slot_cases s u with rfl | rfl | rfl | rfl
  · exact he.trans hf.symm
  · rw [map_mate e.val.val e.property, map_mate f.val.val f.property, he, hf]
  · exact ho
  · rw [map_mate e.val.val e.property, map_mate f.val.val f.property, ho]

/-- There are at most two regular star maps after the entering slot is fixed. -/
theorem card_rootedPair_le_two (s t : Slot) :
    Fintype.card (RootedPair s t) ≤ 2 := by
  classical
  simpa using Fintype.card_le_of_injective (orientation s t)
    (orientation_injective s t)

private def complement (s t : Slot) (e : Rooted s t) :
    {u : Slot // u ≠ s} ≃ {u : Slot // u ≠ t} :=
  e.val.subtypeEquiv (fun u => by
    constructor
    · intro hu h
      exact hu (e.val.injective (h.trans e.property.symm))
    · intro hu h
      exact hu (h ▸ e.property))

private theorem complement_injective (s t : Slot) :
    Function.Injective (complement s t) := by
  intro e f h
  apply Subtype.ext
  apply Equiv.ext
  intro u
  by_cases hu : u = s
  · subst u
    exact e.property.trans f.property.symm
  · exact congrArg Subtype.val (Equiv.congr_fun h ⟨u, hu⟩)

private theorem card_complement (s : Slot) : Fintype.card {u : Slot // u ≠ s} = 3 := by
  classical
  rw [Fintype.card_subtype_compl (fun u : Slot => u = s)]
  simp [Slot]

/-- Even a star where the cycle partition is unavailable has only six maps
after the entering slot is fixed. -/
theorem card_rooted_le_six (s t : Slot) : Fintype.card (Rooted s t) ≤ 6 := by
  classical
  have he : (Equiv.swap s t) s = t := Equiv.swap_apply_left s t
  have hc : Fintype.card ({u : Slot // u ≠ s} ≃ {u : Slot // u ≠ t}) = 6 := by
    rw [Fintype.card_equiv (complement s t ⟨Equiv.swap s t, he⟩), card_complement]
    norm_num
  exact (Fintype.card_le_of_injective (complement s t)
    (complement_injective s t)).trans_eq hc

end EllipsoidFitting.Graph.FourSlot

end

/-! ## `gram_strip_length_normal_form` -/

section

/-! # Canonical terminal physical lengths of actual strip peeling

A peel removes two physical incidences only from a length above four.
Consequently lengths one and two are frozen, while lengths three and
four have independent nonnegative extensions. This numerical normal
form has a proved inverse; the terminal mask is not an extra choice.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

structure GramCanonicalStripLength where
  base : Fin 4
  units : ℕ
  frozen : base.val < 2 → units=0

 def GramCanonicalStripLength.decode (L : GramCanonicalStripLength) : ℕ:=
  L.base.val+1+2*L.units

 theorem GramCanonicalStripLength.decode_pos (L : GramCanonicalStripLength) :
    0 < L.decode:=by unfold decode;omega

 theorem GramCanonicalStripLength.decode_injective :
    Function.Injective GramCanonicalStripLength.decode:=by
  intro L R h
  rcases L with ⟨a,u,hu⟩
  rcases R with ⟨b,v,hv⟩
  change a.val+1+2*u=b.val+1+2*v at h
  have ha:=a.isLt
  have hb:=b.isLt
  have hab : a=b:=by
    apply Fin.ext
    by_cases hau : a.val < 2
    · have huu:=hu hau
      by_cases hbv : b.val < 2
      · have hvv:=hv hbv;omega
      · omega
    · by_cases hbv : b.val < 2
      · have hvv:=hv hbv;omega
      · omega
  subst b
  have huv : u=v:=by omega
  subst v
  rfl

 def gramCanonicalStripLengthOf (l : ℕ) (hl : 0 < l) : GramCanonicalStripLength:=
  if h : l ≤ 2 then
    ⟨⟨l-1,by omega⟩,0,by intro _;rfl⟩
  else
    ⟨⟨2+(l+1)%2,by omega⟩,(l-3)/2,by intro h;change 2+(l+1)%2 < 2 at h;omega⟩

 theorem gramCanonicalStripLengthOf_decode (l : ℕ) (hl : 0 < l) :
    (gramCanonicalStripLengthOf l hl).decode=l:=by
  unfold gramCanonicalStripLengthOf
  split_ifs with h
  · simp only [GramCanonicalStripLength.decode];omega
  · simp only [GramCanonicalStripLength.decode]
    omega

 theorem gramCanonicalStripLengthOf_decode_inverse (L : GramCanonicalStripLength) :
    gramCanonicalStripLengthOf L.decode L.decode_pos=L:=
  GramCanonicalStripLength.decode_injective (gramCanonicalStripLengthOf_decode _ _)

 def gramCanonicalStripLengthEquiv : GramCanonicalStripLength ≃ {l : ℕ // 0 < l} where
  toFun L:=⟨L.decode,L.decode_pos⟩
  invFun l:=gramCanonicalStripLengthOf l.val l.property
  left_inv:=gramCanonicalStripLengthOf_decode_inverse
  right_inv _l:=Subtype.ext (gramCanonicalStripLengthOf_decode _ _)

 theorem gramCanonicalStripLengthOf_base_small (l : ℕ) (hl : 0 < l) (h : l ≤ 2) :
    (gramCanonicalStripLengthOf l hl).base.val+1=l ∧
      (gramCanonicalStripLengthOf l hl).units=0:=by
  simp only [gramCanonicalStripLengthOf,dite_eq_left h]
  exact ⟨by omega,trivial⟩

 theorem gramCanonicalStripLengthOf_base_large (l : ℕ) (hl : 0 < l) (h : 2 < l) :
    (gramCanonicalStripLengthOf l hl).base.val+1=3+(l+1)%2 ∧
      3 ≤ (gramCanonicalStripLengthOf l hl).base.val+1:=by
  simp only [gramCanonicalStripLengthOf,dite_eq_right (by omega : ¬l ≤ 2)]
  omega

 theorem gramCanonicalStripLengthOf_add_two (l : ℕ) (hl : 0 < l) (h : 2 < l) :
    (gramCanonicalStripLengthOf (l+2) (by omega)).base=(gramCanonicalStripLengthOf l hl).base ∧
      (gramCanonicalStripLengthOf (l+2) (by omega)).units=(gramCanonicalStripLengthOf l hl).units+1:=by
  simp only [gramCanonicalStripLengthOf,dite_eq_right (by omega : ¬l ≤ 2),
    dite_eq_right (by omega : ¬l+2 ≤ 2)]
  constructor
  · apply Fin.ext
    change 2+(l+2+1)%2=2+(l+1)%2
    omega
  · change (l+2-3)/2=(l-3)/2+1
    omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `local_group_support_code` -/

section

/-!
# Local support lists with no global address per token

The groups are ordered by the already known S-block positions. A separator
starts each group; local tokens then have one fixed local alphabet. The
flattened word has exactly groupcount+tokencount cells. Padding it with a
separate empty symbol injects all such data into a fixed finite vector.
The resulting bound has only local alphabet powers, never a global q factor.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.LocalSupport

def decodeGroups {A : Type*} : List (Option A) → List A × List (List A)
  | [] => ([],[])
  | none::xs => ([],(decodeGroups xs).1::(decodeGroups xs).2)
  | some a::xs => (a::(decodeGroups xs).1,(decodeGroups xs).2)

def encodeGroups {A : Type*} : List (List A) → List (Option A)
  | [] => []
  | xs::xss => none::(xs.map some ++ encodeGroups xss)

private theorem decode_some_prefix {A : Type*} (xs : List A) (ys : List (Option A)) :
    decodeGroups (xs.map some ++ ys) = (xs ++ (decodeGroups ys).1,(decodeGroups ys).2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.cons_append,decodeGroups,ih,List.cons_append]

theorem decode_encode {A : Type*} (xss : List (List A)) : decodeGroups (encodeGroups xss) = ([],xss) := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [encodeGroups,decodeGroups,decode_some_prefix,ih,List.append_nil]

theorem encodeGroups_injective {A : Type*} : Function.Injective (@encodeGroups A) := by
  intro xs ys h
  have hh := congrArg decodeGroups h
  rw [decode_encode,decode_encode] at hh
  exact congrArg Prod.snd hh

theorem encodeGroups_length {A : Type*} (xss : List (List A)) :
    (encodeGroups xss).length = xss.length + (xss.map List.length).sum := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [encodeGroups,List.length_cons,List.length_append,List.length_map,ih,List.map_cons,List.sum_cons]
    omega

private theorem card_option_finite (A : Type*) [Finite A] :
    Nat.card (Option A) = Nat.card A+1 := by
  let : Fintype A := Fintype.ofFinite A
  simp only [Nat.card_eq_fintype_card,Fintype.card_option]

abbrev BoundedWord (A : Type*) (L : ℕ) := {xs : List A // xs.length ≤ L}

def padWord {A : Type*} {L : ℕ} (xs : BoundedWord A L) : Fin L → Option A :=
  fun n => xs.val[n.val]?

theorem padWord_injective {A : Type*} (L : ℕ) : Function.Injective (@padWord A L) := by
  intro xs ys h
  apply Subtype.ext
  apply List.ext_getElem?
  intro n
  by_cases hn : n < L
  · exact congrFun h ⟨n,hn⟩
  · have hx : xs.val.length ≤ n := le_trans xs.property (Nat.le_of_not_gt hn)
    have hy : ys.val.length ≤ n := le_trans ys.property (Nat.le_of_not_gt hn)
    simp only [List.getElem?_eq_none hx,List.getElem?_eq_none hy]

instance boundedWordFinite (A : Type*) [Finite A] (L : ℕ) : Finite (BoundedWord A L) :=
  Finite.of_injective padWord (padWord_injective L)

theorem boundedWord_card_le (A : Type*) [Finite A] (L : ℕ) :
    Nat.card (BoundedWord A L) ≤ (Nat.card A+1)^L := by
  have hh := Nat.card_le_card_of_injective (@padWord A L) (padWord_injective L)
  simpa only [Nat.card_fun,card_option_finite,Nat.card_fin] using hh

abbrev GroupSupport (A : Type*) (s L : ℕ) :=
  {xs : List (List A) // xs.length = s ∧ (xs.map List.length).sum ≤ L}

def groupedWord {A : Type*} {s L : ℕ} (xs : GroupSupport A s L) : BoundedWord (Option A) (s+L) :=
  ⟨encodeGroups xs.val,by rw [encodeGroups_length,xs.property.1]; omega⟩

theorem groupedWord_injective (A : Type*) (s L : ℕ) : Function.Injective (@groupedWord A s L) := by
  intro xs ys h
  apply Subtype.ext
  exact encodeGroups_injective (congrArg Subtype.val h)

instance groupSupportFinite (A : Type*) [Finite A] (s L : ℕ) : Finite (GroupSupport A s L) :=
  Finite.of_injective groupedWord (groupedWord_injective A s L)

/-- Separators are literal local metadata, so the alphabet exponent grows
with total local support, not with S times maximum local support. -/
theorem groupSupport_card_le (A : Type*) [Finite A] (s L : ℕ) :
    Nat.card (GroupSupport A s L) ≤ (Nat.card A+2)^(s+L) := by
  apply (Nat.card_le_card_of_injective (@groupedWord A s L) (groupedWord_injective A s L)).trans
  simpa only [card_option_finite,Nat.add_assoc] using boundedWord_card_le (Option A) (s+L)

end EllipsoidFitting.Graph.OriginalEstimatesProof.LocalSupport

end
