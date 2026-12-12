import graph.finite.exceptional_count
import Mathlib.Data.Fintype.Sets
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Count
import Mathlib.Tactic
import Mathlib.Data.Fintype.Vector
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Marked gap orientation fibers

This module collects the following parts, each in its own section:

- `generated_component_interval`: Canonical original-position coordinates for an actual generated finite component. Its interval length, endpoints and inverse positions are computed from the component; no cardinal or convexity is supp
- `interval_involution_fixed_or_neighbor`: An interval involution preserving or reversing chronological order must fix an original index or exchange two adjacent original indices. This is the finite obstruction to a paired clean strand being i
- `marked_word_gaps`: A literal chronological marked-word parser. Each marked letter is retained together with the following unmarked gap; the initial gap is kept separately. These concrete list operations will be applied 
- `marked_gap_orientation_fibers`: Complete literal orientation fibers of a fixed marked-gap shape. The equivalence retains the initial gap, every marked letter, and every following gap as explicit tuples. Only these literal uniform sc
-/

/-! ## `generated_component_interval` -/

section

/-! Canonical original-position coordinates for an actual generated
finite component. Its interval length, endpoints and inverse positions
are computed from the component; no cardinal or convexity is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.AdjacentComponent
variable {V : Type*} [Fintype V] (R : V→ V→ Prop)

abbrev Component (a : V) := {z : V//Relation.EqvGen R a z}
noncomputable local instance componentFintype (a : V) : Fintype (Component R a):=Fintype.ofFinite _

noncomputable def lowerVertex (pos : V→ℕ) (a : V) : Component R a:=
  Classical.choose (Finset.exists_min_image (Finset.univ : Finset (Component R a))
    (fun z=>pos z.val) ⟨⟨a,Relation.EqvGen.refl a⟩,Finset.mem_univ _⟩)
noncomputable def upperVertex (pos : V→ℕ) (a : V) : Component R a:=
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Component R a))
    (fun z=>pos z.val) ⟨⟨a,Relation.EqvGen.refl a⟩,Finset.mem_univ _⟩)
noncomputable def lowerPosition (pos : V→ℕ) (a : V) : ℕ:=pos (lowerVertex R pos a).val
noncomputable def upperPosition (pos : V→ℕ) (a : V) : ℕ:=pos (upperVertex R pos a).val
noncomputable def intervalLength (pos : V→ℕ) (a : V) : ℕ:=upperPosition R pos a-lowerPosition R pos a+1

theorem lowerPosition_le (pos : V→ℕ) (a : V) (z : Component R a) : lowerPosition R pos a≤ pos z.val:=
  (Classical.choose_spec (Finset.exists_min_image (Finset.univ : Finset (Component R a))
    (fun z=>pos z.val) ⟨⟨a,Relation.EqvGen.refl a⟩,Finset.mem_univ _⟩)).2 z (Finset.mem_univ _)
theorem le_upperPosition (pos : V→ℕ) (a : V) (z : Component R a) : pos z.val≤ upperPosition R pos a:=
  (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Component R a))
    (fun z=>pos z.val) ⟨⟨a,Relation.EqvGen.refl a⟩,Finset.mem_univ _⟩)).2 z (Finset.mem_univ _)
theorem lowerPosition_le_upperPosition (pos : V→ℕ) (a : V) : lowerPosition R pos a≤ upperPosition R pos a:=
  lowerPosition_le R pos a (upperVertex R pos a)

theorem intervalLength_pos (pos : V→ℕ) (a : V) : 0 < intervalLength R pos a:=Nat.succ_pos _

noncomputable def positionIndex (pos : V→ℕ) (a : V) (z : Component R a) : Fin (intervalLength R pos a):=
  ⟨pos z.val-lowerPosition R pos a,by
    have hlo:=lowerPosition_le R pos a z
    have hhi:=le_upperPosition R pos a z
    unfold intervalLength
    omega⟩

theorem positionIndex_injective (pos : V→ℕ) (a : V)
    (hinj : Function.Injective (fun z : Component R a=>pos z.val)) :
    Function.Injective (positionIndex R pos a) := by
  intro z w he
  apply hinj
  change pos z.val=pos w.val
  have hz:=lowerPosition_le R pos a z
  have hw:=lowerPosition_le R pos a w
  have hh:=congrArg Fin.val he
  change pos z.val-lowerPosition R pos a=pos w.val-lowerPosition R pos a at hh
  omega

theorem positionIndex_surjective (pos : V→ℕ)
    (hstep : ∀x y,R x y→ pos x+1=pos y ∨ pos y+1=pos x) (a : V) :
    Function.Surjective (positionIndex R pos a) := by
  intro j
  let lo:=lowerVertex R pos a
  let hi:=upperVertex R pos a
  have hconn : Relation.EqvGen R lo.val hi.val:=
    Relation.EqvGen.trans lo.val a hi.val (Relation.EqvGen.symm a lo.val lo.property) hi.property
  have hlow : pos lo.val=lowerPosition R pos a:=rfl
  have hhigh : pos hi.val=upperPosition R pos a:=rfl
  have hle:=lowerPosition_le_upperPosition R pos a
  have hj:=j.isLt
  unfold intervalLength at hj
  obtain ⟨z,hz,hr⟩:=exists_position_of_eqvGen pos hstep hconn (lowerPosition R pos a+j.val)
    (by rw [hlow,hhigh];omega) (by rw [hlow,hhigh];omega)
  refine ⟨⟨z,Relation.EqvGen.trans a lo.val z lo.property hr⟩,?_⟩
  apply Fin.ext
  change pos z-lowerPosition R pos a=j.val
  rw [hz]
  omega

noncomputable def componentIntervalEquiv (pos : V→ℕ)
    (hstep : ∀x y,R x y→ pos x+1=pos y ∨ pos y+1=pos x) (a : V)
    (hinj : Function.Injective (fun z : Component R a=>pos z.val)) :
    Component R a≃Fin (intervalLength R pos a):=
  Equiv.ofBijective (positionIndex R pos a)
    ⟨positionIndex_injective R pos a hinj,positionIndex_surjective R pos hstep a⟩

theorem componentIntervalEquiv_val (pos : V→ℕ)
    (hstep : ∀x y,R x y→ pos x+1=pos y ∨ pos y+1=pos x) (a : V)
    (hinj : Function.Injective (fun z : Component R a=>pos z.val)) (z : Component R a) :
    (componentIntervalEquiv R pos hstep a hinj z).val=pos z.val-lowerPosition R pos a:=rfl

theorem componentIntervalEquiv_symm_position (pos : V→ℕ)
    (hstep : ∀x y,R x y→ pos x+1=pos y ∨ pos y+1=pos x) (a : V)
    (hinj : Function.Injective (fun z : Component R a=>pos z.val)) (j : Fin (intervalLength R pos a)) :
    pos ((componentIntervalEquiv R pos hstep a hinj).symm j).val=lowerPosition R pos a+j.val := by
  have hh:=congrArg Fin.val ((componentIntervalEquiv R pos hstep a hinj).apply_symm_apply j)
  rw [componentIntervalEquiv_val] at hh
  have hlo:=lowerPosition_le R pos a ((componentIntervalEquiv R pos hstep a hinj).symm j)
  omega

theorem component_card_eq_intervalLength (pos : V→ℕ)
    (hstep : ∀x y,R x y→ pos x+1=pos y ∨ pos y+1=pos x) (a : V)
    (hinj : Function.Injective (fun z : Component R a=>pos z.val)) :
    Nat.card (Component R a)=intervalLength R pos a := by
  rw [Nat.card_congr (componentIntervalEquiv R pos hstep a hinj),Nat.card_fin]

theorem componentIntervalEquiv_symm_step (pos : V→ℕ)
    (hstep : ∀x y,R x y→ pos x+1=pos y ∨ pos y+1=pos x) (a : V)
    (hinj : Function.Injective (fun z : Component R a=>pos z.val))
    (i j : Fin (intervalLength R pos a)) (hij : i.val+1=j.val) :
    R ((componentIntervalEquiv R pos hstep a hinj).symm i).val
        ((componentIntervalEquiv R pos hstep a hinj).symm j).val ∨
      R ((componentIntervalEquiv R pos hstep a hinj).symm j).val
        ((componentIntervalEquiv R pos hstep a hinj).symm i).val := by
  let x:=(componentIntervalEquiv R pos hstep a hinj).symm i
  let y:=(componentIntervalEquiv R pos hstep a hinj).symm j
  have hx : pos x.val=lowerPosition R pos a+i.val:=componentIntervalEquiv_symm_position R pos hstep a hinj i
  have hy : pos y.val=lowerPosition R pos a+j.val:=componentIntervalEquiv_symm_position R pos hstep a hinj j
  have hnext : pos x.val+1=pos y.val:=by omega
  have hxy : Relation.EqvGen R x.val y.val:=
    Relation.EqvGen.trans x.val a y.val (Relation.EqvGen.symm a x.val x.property) y.property
  obtain ⟨u,v,hu,hv,hr,hxu,hxv⟩:=exists_generator_crossing_of_eqvGen pos hstep hxy (pos x.val)
    (Or.inl ⟨le_rfl,by omega⟩)
  let U : Component R a:=⟨u,Relation.EqvGen.trans a x.val u x.property hxu⟩
  let W : Component R a:=⟨v,Relation.EqvGen.trans a x.val v x.property hxv⟩
  have heU : U=x:=hinj (by change pos u=pos x.val;exact hu)
  have heW : W=y:=hinj (by change pos v=pos y.val;exact hv.trans hnext)
  have heu : u=x.val:=congrArg Subtype.val heU
  have hew : v=y.val:=congrArg Subtype.val heW
  simpa only [heu,hew] using hr

end EllipsoidFitting.Graph.AdjacentComponent

end

/-! ## `interval_involution_fixed_or_neighbor` -/

section

/-! An interval involution preserving or reversing chronological order
must fix an original index or exchange two adjacent original indices.
This is the finite obstruction to a paired clean strand being its own
partner, once actual no-return excludes the adjacent exchange. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteLinearInvolution

theorem monotone_involutive_eq_self {A : Type*} [LinearOrder A] (f : A→ A)
    (hf : Function.Involutive f) (hm : Monotone f) (a : A) : f a=a := by
  rcases le_total a (f a) with ha|ha
  · have hh:=hm ha
    rw [hf a] at hh
    exact le_antisymm hh ha
  · have hh:=hm ha
    rw [hf a] at hh
    exact le_antisymm ha hh

theorem antitone_involutive_fixed_or_neighbor {N : ℕ} (hN : 0 < N)
    (f : Fin N→ Fin N) (hf : Function.Involutive f) (hm : Antitone f) :
    (∃a,f a=a) ∨ ∃a b,a.val+1=b.val ∧ f a=b ∧ f b=a := by
  classical
  let S : Finset (Fin N):=Finset.univ.filter (fun a=>a≤ f a)
  have hS : S.Nonempty:=by
    refine ⟨⟨0,hN⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact Nat.zero_le _
  obtain ⟨a,ha,hmax⟩:=Finset.exists_max_image S (fun a=>a.val) hS
  have haf : a≤ f a:=(Finset.mem_filter.mp ha).2
  by_cases hfix : f a=a
  · exact Or.inl ⟨a,hfix⟩
  · have hlt : a< f a:=lt_of_le_of_ne haf (Ne.symm hfix)
    let b : Fin N:=⟨a.val+1,by have hb:=(f a).isLt;change a.val<(f a).val at hlt;omega⟩
    have hbS : b∉S:=by
      intro hb
      have hh:=hmax b hb
      change a.val+1≤ a.val at hh
      omega
    have hfb : f b< b:=lt_of_not_ge (fun h=>hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hbf : b≤ f a:=by
      change a.val+1≤(f a).val
      change a.val<(f a).val at hlt
      omega
    have hlarge:=hm hbf
    rw [hf a] at hlarge
    have hfba : f b=a:=by
      apply Fin.ext
      have hlo : a.val≤(f b).val:=hlarge
      have hhi : (f b).val< b.val:=hfb
      change (f b).val< a.val+1 at hhi
      omega
    have hfab : f a=b:=by
      have hh:=congrArg f hfba
      rw [hf b] at hh
      exact hh.symm
    exact Or.inr ⟨a,b,rfl,hfab,hfba⟩

theorem involutive_fixed_or_neighbor {N : ℕ} (hN : 0 < N)
    (f : Fin N→ Fin N) (hf : Function.Involutive f) (hm : Monotone f ∨ Antitone f) :
    (∃a,f a=a) ∨ ∃a b,a.val+1=b.val ∧ f a=b ∧ f b=a := by
  rcases hm with hm|hm
  · exact Or.inl ⟨⟨0,hN⟩,monotone_involutive_eq_self f hf hm _⟩
  · exact antitone_involutive_fixed_or_neighbor hN f hf hm

theorem not_involutive_without_fixed_or_neighbor {N : ℕ} (hN : 0 < N)
    (f : Fin N→ Fin N) (hf : Function.Involutive f) (hm : Monotone f ∨ Antitone f)
    (hfix : ∀a,f a≠a) (hadj : ∀a b : Fin N,a.val+1=b.val→ f a≠b) : False := by
  rcases involutive_fixed_or_neighbor hN f hf hm with ⟨a,ha⟩|⟨a,b,hab,hfa,_⟩
  · exact hfix a ha
  · exact hadj a b hab hfa
end EllipsoidFitting.Graph.FiniteLinearInvolution

end

/-! ## `marked_word_gaps` -/

section

/-! A literal chronological marked-word parser. Each marked letter is
retained together with the following unmarked gap; the initial gap is
kept separately. These concrete list operations will be applied to the
actual orientation words of the clean-stream codec. -/
namespace EllipsoidFitting.Graph.MarkedWordGaps
variable {A : Type*}

abbrev Gaps (A : Type*) := List A × List (A × List A)

def unmarked (w : List A) : List (A × Bool) := w.map (fun a => (a,false))

def writeTail : List (A × List A) → List (A × Bool)
  | [] => []
  | (a,g) :: q => (a,true) :: (unmarked g ++ writeTail q)

def write (d : Gaps A) : List (A × Bool) := unmarked d.1 ++ writeTail d.2

def parse : List (A × Bool) → Gaps A
  | [] => ([],[])
  | (a,false) :: w => (a :: (parse w).1,(parse w).2)
  | (a,true) :: w => ([],(a,(parse w).1) :: (parse w).2)

@[simp] theorem parse_unmarked_append (g : List A) (w : List (A × Bool)) :
    parse (unmarked g ++ w) = (g ++ (parse w).1,(parse w).2) := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    change (a :: (parse (unmarked g ++ w)).1,(parse (unmarked g ++ w)).2)=
      (a :: (g ++ (parse w).1),(parse w).2)
    rw [ih]

@[simp] theorem parse_write (d : Gaps A) : parse (write d) = d := by
  rcases d with ⟨g,q⟩
  induction q generalizing g with
  | nil =>
    simpa only [write,writeTail,parse,List.append_nil] using parse_unmarked_append g ([] : List (A × Bool))
  | cons p q ih =>
    rcases p with ⟨a,h⟩
    change parse (unmarked g ++ (a,true) :: write (h,q)) = (g,(a,h) :: q)
    rw [parse_unmarked_append]
    simp only [parse,ih,List.append_nil]

@[simp] theorem write_parse (w : List (A × Bool)) : write (parse w) = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    cases b
    · simpa only [parse,write,unmarked,List.map_cons,List.cons_append] using congrArg (List.cons (a,false)) ih
    · simpa only [parse,write,unmarked,List.map_nil,List.nil_append,writeTail] using congrArg (List.cons (a,true)) ih

/-- Full marked letters and every literal gap are recovered, with no
ordering label or choice of positions supplied by the caller. -/
def wordGapEquiv (A : Type*) : List (A × Bool) ≃ Gaps A where
  toFun := parse
  invFun := write
  left_inv := write_parse
  right_inv := parse_write

def markedLetters : List (A × Bool) → List A
  | [] => []
  | (_a,false) :: w => markedLetters w
  | (a,true) :: w => a :: markedLetters w

@[simp] theorem markedLetters_append (v w : List (A × Bool)) :
    markedLetters (v ++ w) = markedLetters v ++ markedLetters w := by
  induction v with
  | nil => rfl
  | cons p v ih => rcases p with ⟨a,b⟩; cases b <;> simp only [List.cons_append,markedLetters,ih,List.cons_append]

@[simp] theorem markedLetters_unmarked (g : List A) : markedLetters (unmarked g) = [] := by
  induction g with
  | nil => rfl
  | cons a g ih => exact ih

@[simp] theorem markedLetters_write (d : Gaps A) : markedLetters (write d) = d.2.map Prod.fst := by
  rcases d with ⟨g,q⟩
  induction q generalizing g with
  | nil => simp only [write,writeTail,markedLetters_append,markedLetters_unmarked,markedLetters,List.nil_append,List.map_nil]
  | cons p q ih =>
    rcases p with ⟨a,h⟩
    change markedLetters (unmarked g ++ (a,true) :: write (h,q)) = a :: q.map Prod.fst
    rw [markedLetters_append,markedLetters_unmarked]
    simp only [List.nil_append,markedLetters,ih]

theorem parse_markedLetters (w : List (A × Bool)) : (parse w).2.map Prod.fst = markedLetters w := by
  have h := markedLetters_write (parse w)
  rw [write_parse] at h
  exact h.symm

def unmarkedLength (d : Gaps A) : ℕ := d.1.length + (d.2.map (fun p => p.2.length)).sum

@[simp] theorem write_length (d : Gaps A) : (write d).length = d.2.length + unmarkedLength d := by
  rcases d with ⟨g,q⟩
  induction q generalizing g with
  | nil => simp [write,writeTail,unmarked,unmarkedLength]
  | cons p q ih =>
    rcases p with ⟨a,h⟩
    change (unmarked g ++ (a,true) :: write (h,q)).length = _
    rw [List.length_append,List.length_cons,ih]
    simp only [unmarked,List.length_map,unmarkedLength,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem parse_length (w : List (A × Bool)) :
    w.length = (parse w).2.length + unmarkedLength (parse w) := by
  have h := write_length (parse w)
  rwa [write_parse] at h

end EllipsoidFitting.Graph.MarkedWordGaps

end

/-! ## `marked_gap_orientation_fibers` -/

section

/-! Complete literal orientation fibers of a fixed marked-gap shape.
The equivalence retains the initial gap, every marked letter, and every
following gap as explicit tuples. Only these literal uniform scalar
weights are summed here; numerical kernel independence is not assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MarkedWordGaps
universe u
variable {A : Type u}

abbrev Shape := ℕ × List ℕ
abbrev OrientationFiber (A : Type*) (s : Shape) :=
  {g : Gaps A // g.1.length=s.1 ∧ g.2.map (fun p=>p.2.length)=s.2}
abbrev TailFiber (A : Type*) (ns : List ℕ) :=
  {q : List (A × List A) // q.map (fun p=>p.2.length)=ns}

def TailLetters (A : Type u) : List ℕ→ Type u
  | [] => PUnit
  | n :: ns => (A × (Fin n→ A)) × TailLetters A ns

abbrev OrientationLetters (A : Type*) (s : Shape) :=
  (Fin s.1→ A) × TailLetters A s.2

private def tailConsEquiv (A : Type*) (n : ℕ) (ns : List ℕ) :
    TailFiber A (n::ns) ≃ (A × List.Vector A n) × TailFiber A ns where
  toFun q := by
    rcases q with ⟨q,hq⟩
    cases q with
    | nil => simp at hq
    | cons p q =>
      exact ((p.1,⟨p.2,(List.cons.inj hq).1⟩),⟨q,(List.cons.inj hq).2⟩)
  invFun z := ⟨(z.1.1,z.1.2.val)::z.2.val,by
    simp only [List.map_cons,z.1.2.property,z.2.property]⟩
  left_inv := by
    rintro ⟨q,hq⟩
    cases q with
    | nil => simp at hq
    | cons p q => rfl
  right_inv := by
    rintro ⟨⟨a,⟨g,hg⟩⟩,⟨q,hq⟩⟩
    rfl

noncomputable def tailOrientationFiberEquiv (A : Type*) :
    (ns : List ℕ)→ TailFiber A ns ≃ TailLetters A ns
  | [] =>
    {toFun := fun _=>PUnit.unit
     invFun := fun _=>⟨[],rfl⟩
     left_inv := by
       rintro ⟨q,hq⟩
       apply Subtype.ext
       exact (List.map_eq_nil_iff.mp hq).symm
     right_inv := by intro u; cases u; rfl}
  | n::ns => (tailConsEquiv A n ns).trans
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl A) (Equiv.vectorEquivFin A n))
      (tailOrientationFiberEquiv A ns))

private def splitOrientationFiber (A : Type*) (s : Shape) :
    OrientationFiber A s ≃ List.Vector A s.1 × TailFiber A s.2 where
  toFun g := (⟨g.val.1,g.property.1⟩,⟨g.val.2,g.property.2⟩)
  invFun z := ⟨(z.1.val,z.2.val),⟨z.1.property,z.2.property⟩⟩
  left_inv := by rintro ⟨⟨g,q⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨g,hg⟩,⟨q,hq⟩⟩; rfl

/-- A genuine complete inverse for the literal marked-word shape fiber.
No orientations are discarded, including those at the marked letters. -/
noncomputable def orientationFiberEquiv (A : Type*) (s : Shape) :
    OrientationFiber A s ≃ OrientationLetters A s :=
  (splitOrientationFiber A s).trans
    (Equiv.prodCongr (Equiv.vectorEquivFin A s.1) (tailOrientationFiberEquiv A s.2))

theorem orientationFiberEquiv_initial (s : Shape) (g : OrientationFiber A s) (k : Fin s.1) :
    (orientationFiberEquiv A s g).1 k=
      List.Vector.get (⟨g.val.1,g.property.1⟩ : List.Vector A s.1) k := rfl

theorem tailOrientationFiberEquiv_cons (n : ℕ) (ns : List ℕ) (a : A)
    (g : List.Vector A n) (q : TailFiber A ns) :
    tailOrientationFiberEquiv A (n::ns)
      ⟨(a,g.val)::q.val,by simp only [List.map_cons,g.property,q.property]⟩=
      ((a,(Equiv.vectorEquivFin A n) g),tailOrientationFiberEquiv A ns q) := rfl

theorem orientationFiberEquiv_symm_initial (s : Shape) (x : OrientationLetters A s) :
    ((orientationFiberEquiv A s).symm x).val.1=List.ofFn x.1 := by
  exact List.Vector.toList_ofFn x.1

def tailLetterCount : List ℕ→ℕ
  | [] => 0
  | n::ns => 1+n+tailLetterCount ns

def orientationLetterCount (s : Shape) : ℕ := s.1+tailLetterCount s.2

theorem tailLetterCount_eq (ns : List ℕ) : tailLetterCount ns=ns.length+ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [tailLetterCount,List.length_cons,List.sum_cons,ih]; omega

theorem orientationLetterCount_eq (s : Shape) :
    orientationLetterCount s=s.2.length+(s.1+s.2.sum) := by
  rw [orientationLetterCount,tailLetterCount_eq]
  omega

theorem orientationFiber_marked_length (s : Shape) (g : OrientationFiber A s) :
    g.val.2.length=s.2.length := by
  have h:=congrArg List.length g.property.2
  simpa only [List.length_map] using h

theorem orientationFiber_write_length (s : Shape) (g : OrientationFiber A s) :
    (write g.val).length=orientationLetterCount s := by
  rw [write_length,unmarkedLength,g.property.1,g.property.2,
    orientationFiber_marked_length,orientationLetterCount_eq]

noncomputable instance tailLettersFintype [Fintype A] (ns : List ℕ) : Fintype (TailLetters A ns) := by
  induction ns with
  | nil => exact inferInstanceAs (Fintype PUnit)
  | cons n ns ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((A × (Fin n→ A)) × TailLetters A ns))

noncomputable instance orientationFiberFintype [Fintype A] (s : Shape) :
    Fintype (OrientationFiber A s) :=
  Fintype.ofEquiv (OrientationLetters A s) (orientationFiberEquiv A s).symm

theorem tailLetters_card [Fintype A] (ns : List ℕ) :
    Fintype.card (TailLetters A ns)=Fintype.card A ^ tailLetterCount ns := by
  induction ns with
  | nil =>
    simp only [TailLetters,tailLetterCount,pow_zero]
    exact Fintype.card_unique
  | cons n ns ih =>
    change Fintype.card ((A × (Fin n→ A)) × TailLetters A ns)=_
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ih]
    simp only [tailLetterCount,pow_add,pow_one]

theorem orientationFiber_card [Fintype A] (s : Shape) :
    Fintype.card (OrientationFiber A s)=Fintype.card A ^ orientationLetterCount s := by
  rw [Fintype.card_congr (orientationFiberEquiv A s)]
  change Fintype.card ((Fin s.1→ A) × TailLetters A s.2)=_
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,tailLetters_card]
  exact (pow_add _ _ _).symm

/-- An exact signed uniform scalar sum on the complete fiber. -/
theorem orientationFiber_scalar_sum [Fintype A] (s : Shape) (c : ℝ) :
    (∑_g : OrientationFiber A s,c ^ orientationLetterCount s)=
      (Fintype.card A : ℝ) ^ orientationLetterCount s * c ^ orientationLetterCount s := by
  rw [Finset.sum_const,Finset.card_univ,orientationFiber_card,nsmul_eq_mul,Nat.cast_pow]

/-- Every marked and unmarked two-port orientation is counted once. -/
theorem orientationFiber_two_port_card (s : Shape) :
    Fintype.card (OrientationFiber (Equiv.Perm (Fin 2)) s)=
      2 ^ (s.2.length+(s.1+s.2.sum)) := by
  rw [orientationFiber_card,orientationLetterCount_eq,Fintype.card_perm,Fintype.card_fin]
  rfl

/-- The whole genuine orientation fiber is summed before absolute values.
No sign assumption on the physical scalar is needed. -/
theorem orientationFiber_two_port_signed_sum (s : Shape) (a : ℝ) :
    (∑_g : OrientationFiber (Equiv.Perm (Fin 2)) s,(a/2) ^ orientationLetterCount s)=
      a ^ orientationLetterCount s := by
  rw [orientationFiber_scalar_sum,Fintype.card_perm,Fintype.card_fin]
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat]
  rw [←mul_pow]
  congr 1
  ring

theorem orientationFiber_two_port_signed_factor (s : Shape) (a K : ℝ) :
    (∑_g : OrientationFiber (Equiv.Perm (Fin 2)) s,K*(a/2) ^ orientationLetterCount s)=
      K*a ^ orientationLetterCount s := by
  rw [←Finset.mul_sum,orientationFiber_two_port_signed_sum]

end EllipsoidFitting.Graph.MarkedWordGaps

end
