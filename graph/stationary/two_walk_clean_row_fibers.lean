import graph.stationary.two_walk_clean
import graph.finite.row_slot_substitution_no_return

/-!
# Two walk clean row fibers

This module collects the following parts, each in its own section:

- `two_walk_clean_rows`: Literal row geometry of a clean unit between distinct walks.  The selected old endpoint in each walk is separated into one new interior physical row.  Every other physical row has a literal injective 
- `two_walk_clean_row_kernel`: The two fresh physical rows form one genuinely new generated class. The only boundary hypothesis specifies literal old endpoint mates in the opposite walk.  Both inclusions of the generated row kernel
- `two_walk_clean_no_return`: Actual no-return preservation for the literal two-walk clean insertion. The proof instantiates the finite slot-replacement lemma with the checked original-slot and physical-row formulas.
- `two_walk_clean_row_fibers`: The generated row coproduct preserves the complete physical support of every old class.  The one new class has exactly two physical rows.
-/

/-! ## `two_walk_clean_rows` -/

section

/-! Literal row geometry of a clean unit between distinct walks.  The
selected old endpoint in each walk is separated into one new interior
physical row.  Every other physical row has a literal injective image. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n m : ℕ}

abbrev PhysicalRow (R : Type) (n m : ℕ) := R ⊕ (Fin (n+1) ⊕ Fin (m+1))

def walkEndpoint (n m : ℕ) (j s : Fin 2) : Fin (n+1) ⊕ Fin (m+1) :=
  if j=0 then .inl (if s=0 then 0 else Fin.last n)
  else .inr (if s=0 then 0 else Fin.last m)

def endpointIndex {k : ℕ} (e : Fin k) (s : Fin 2) : Fin (k+1) :=
  if s=0 then e.castSucc else e.succ

def factorRow (a : F→ R ⊕ (Fin 2×Fin 2)) (n m : ℕ) : Factor F n m→ PhysicalRow R n m
  | .inl f=>Sum.map id (fun z=>walkEndpoint n m z.1 z.2) (a f)
  | .inr (.inl e,u)=>.inr (.inl (if u.val<2 then e.castSucc else e.succ))
  | .inr (.inr e,u)=>.inr (.inr (if u.val<2 then e.castSucc else e.succ))

def endpointSlot (r : F→ℕ) (ed : Edge n m) (s u : Fin 2) : GlobalSlots (degree r n m) :=
  ⟨.inr (ed,⟨2*s.val+u.val,by have hs:=s.isLt;have hu:=u.isLt;omega⟩),⟨0,by change 0<1;omega⟩⟩

 theorem factorRow_endpoint (a : F→ R ⊕ (Fin 2×Fin 2)) (r : F→ℕ)
    (ed : Edge n m) (s u : Fin 2) :
    factorRow a n m (endpointSlot r ed s u).1=
      .inr (Sum.map (fun e=>endpointIndex e s) (fun e=>endpointIndex e s) ed) := by
  cases ed <;> fin_cases s <;> fin_cases u <;> rfl

/-- The new physical row is always the position between the selected
old edge's two endpoints, independent of which endpoint was selected. -/
def freshIndex {k : ℕ} (e : Fin k) : Fin (k+2) := e.succ.castSucc

def oldPosition {k : ℕ} (e : Fin k) (i : Fin (k+1)) : Fin (k+2) :=
  (freshIndex e).succAbove i

 theorem oldPosition_zero {k : ℕ} (e : Fin k) : oldPosition e 0=0 := by
  apply Fin.ext
  simp [oldPosition,freshIndex,Fin.succAbove]

 theorem oldPosition_last {k : ℕ} (e : Fin k) : oldPosition e (Fin.last k)=Fin.last (k+1) := by
  apply Fin.ext
  have he:=e.isLt
  simp only [oldPosition,freshIndex,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,
    Fin.val_succ,Fin.val_last]
  split_ifs <;> simp_all only [Fin.val_castSucc,Fin.val_succ,Fin.val_last]
  omega

 theorem oldPosition_injective {k : ℕ} (e : Fin k) : Function.Injective (oldPosition e) :=
  Fin.succAbove_right_injective

 theorem oldPosition_ne_fresh {k : ℕ} (e : Fin k) (i : Fin (k+1)) :
    oldPosition e i≠freshIndex e := Fin.succAbove_ne _ _

 theorem inserted_endpointIndex {k : ℕ} (e f : Fin k) (s t : Fin 2) :
    endpointIndex ((endpointIndex e s).succAbove f) t=
      if f=e ∧ t=s then freshIndex e else oldPosition e (endpointIndex f t) := by
  by_cases hf : f=e
  · subst f
    fin_cases s <;> fin_cases t
    all_goals
      apply Fin.ext
      simp [endpointIndex,oldPosition,freshIndex,Fin.succAbove,Fin.lt_def]
  · have hv : f.val≠e.val:=fun h=>hf (Fin.ext h)
    fin_cases s <;> fin_cases t
    all_goals
      apply Fin.ext
      simp only [endpointIndex,Fin.zero_eta,Fin.isValue,ite_true,
        ite_false,hf,false_and,ite_false,oldPosition,freshIndex,Fin.succAbove,Fin.lt_def,
        Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> simp_all only [Fin.val_castSucc,Fin.val_succ,not_true_eq_false]
      all_goals omega

 theorem new_endpointIndex {k : ℕ} (e : Fin k) (s t : Fin 2) :
    endpointIndex (endpointIndex e s) (gramCorePathSidePerm s t)=
      if t=0 then oldPosition e (endpointIndex e s) else freshIndex e := by
  fin_cases s <;> fin_cases t
  all_goals
    apply Fin.ext
    simp [endpointIndex,gramCorePathSidePerm,oldPosition,freshIndex,Fin.succAbove,Fin.lt_def]

noncomputable def rowForward (e : Fin n) (f : Fin m) :
    PhysicalRow R n m ⊕ Fin 2→ PhysicalRow R (n+1) (m+1)
  | .inl (.inl v)=>.inl v
  | .inl (.inr (.inl i))=>.inr (.inl (oldPosition e i))
  | .inl (.inr (.inr i))=>.inr (.inr (oldPosition f i))
  | .inr j=>if j=0 then .inr (.inl (freshIndex e)) else .inr (.inr (freshIndex f))

 theorem rowForward_injective (e : Fin n) (f : Fin m) : Function.Injective (rowForward (R:=R) e f) := by
  intro x y h
  cases x with
  | inl x=>
    cases x with
    | inl v=>cases y with
      | inl y=>cases y with
        | inl w=>exact congrArg (fun z:R=>(Sum.inl (Sum.inl z):PhysicalRow R n m ⊕ Fin 2)) (Sum.inl.inj h)
        | inr w=>cases w <;> cases h
      | inr j=>fin_cases j <;> cases h
    | inr x=>
      cases x with
      | inl i=>
        cases y with
        | inl y=>cases y with
          | inl w=>cases h
          | inr y=>cases y with
            | inl j=>
              exact congrArg (fun z:Fin (n+1)=>(Sum.inl (.inr (.inl z)):PhysicalRow R n m ⊕ Fin 2))
                (oldPosition_injective e (Sum.inl.inj (Sum.inr.inj h)))
            | inr j=>cases Sum.inr.inj h
        | inr j=>
          fin_cases j
          · exact False.elim (oldPosition_ne_fresh e i (Sum.inl.inj (Sum.inr.inj h)))
          · cases Sum.inr.inj h
      | inr i=>
        cases y with
        | inl y=>cases y with
          | inl w=>cases h
          | inr y=>cases y with
            | inl j=>cases Sum.inr.inj h
            | inr j=>
              exact congrArg (fun z:Fin (m+1)=>(Sum.inl (.inr (.inr z)):PhysicalRow R n m ⊕ Fin 2))
                (oldPosition_injective f (Sum.inr.inj (Sum.inr.inj h)))
        | inr j=>
          fin_cases j
          · cases Sum.inr.inj h
          · exact False.elim (oldPosition_ne_fresh f i (Sum.inr.inj (Sum.inr.inj h)))
  | inr i=>
    cases y with
    | inl y=>
      cases y with
      | inl w=>fin_cases i <;> cases h
      | inr y=>cases y with
        | inl j=>
          fin_cases i
          · exact False.elim (oldPosition_ne_fresh e j (Sum.inl.inj (Sum.inr.inj h.symm)))
          · cases Sum.inr.inj h
        | inr j=>
          fin_cases i
          · cases Sum.inr.inj h
          · exact False.elim (oldPosition_ne_fresh f j (Sum.inr.inj (Sum.inr.inj h.symm)))
    | inr j=>fin_cases i <;> fin_cases j <;> simp [rowForward] at h ⊢

 theorem rowForward_surjective (e : Fin n) (f : Fin m) : Function.Surjective (rowForward (R:=R) e f) := by
  intro x
  cases x with
  | inl v=>exact ⟨.inl (.inl v),rfl⟩
  | inr x=>
    cases x with
    | inl i=>
      by_cases hi : i=freshIndex e
      · subst i;exact ⟨.inr 0,rfl⟩
      · obtain ⟨j,hj⟩:=Fin.exists_succAbove_eq hi
        exact ⟨.inl (.inr (.inl j)),congrArg (fun z=>Sum.inr (Sum.inl z)) hj⟩
    | inr i=>
      by_cases hi : i=freshIndex f
      · subst i;exact ⟨.inr 1,rfl⟩
      · obtain ⟨j,hj⟩:=Fin.exists_succAbove_eq hi
        exact ⟨.inl (.inr (.inr j)),congrArg (fun z=>Sum.inr (Sum.inr z)) hj⟩

noncomputable def rowEquiv (e : Fin n) (f : Fin m) :
    PhysicalRow R n m ⊕ Fin 2≃PhysicalRow R (n+1) (m+1) :=
  Equiv.ofBijective (rowForward e f) ⟨rowForward_injective e f,rowForward_surjective e f⟩

noncomputable def selectedSlot (r : F→ℕ) (e : Fin n) (f : Fin m)
    (side : Fin 2→ Fin 2) (j u : Fin 2) : GlobalSlots (degree r n m) :=
  endpointSlot r (if j=0 then .inl e else .inr f) (side j) u

def Selected (r : F→ℕ) (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (z : GlobalSlots (degree r n m)) : Prop := ∃j u,selectedSlot r e f side j u=z

inductive RowStep (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (n m : ℕ) (P : RawPairing r n m) :
    PhysicalRow R n m→ PhysicalRow R n m→ Prop
  | mate (z : GlobalSlots (degree r n m)) : RowStep r a n m P
      (factorRow a n m (P.val z).1) (factorRow a n m z.1)

def rowSetoid (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (n m : ℕ) (P : RawPairing r n m) :
    Setoid (PhysicalRow R n m) := Relation.EqvGen.setoid (RowStep r a n m P)

 theorem rowSetoid_mate (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (n m : ℕ) (P : RawPairing r n m)
    (z : GlobalSlots (degree r n m)) :
    (rowSetoid r a n m P).r (factorRow a n m (P.val z).1) (factorRow a n m z.1) :=
  Relation.EqvGen.rel _ _ (RowStep.mate z)

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_row_kernel` -/

section

/-! The two fresh physical rows form one genuinely new generated class.
The only boundary hypothesis specifies literal old endpoint mates in the
opposite walk.  Both inclusions of the generated row kernel are proved. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n m : ℕ}

private theorem two_cases (j : Fin 2) : j=0 ∨ j=1 := by
  have hj:=j.isLt
  by_cases h:j.val=0
  · exact Or.inl (Fin.ext h)
  · right;apply Fin.ext;change j.val=1;omega

@[simp] theorem rowEquiv_old_source (e : Fin n) (f : Fin m) (v : R) :
    rowEquiv e f (.inl (.inl v))=.inl v := rfl
@[simp] theorem rowEquiv_old_left (e : Fin n) (f : Fin m) (i : Fin (n+1)) :
    rowEquiv (R:=R) e f (.inl (.inr (.inl i)))=.inr (.inl (oldPosition e i)) := rfl
@[simp] theorem rowEquiv_old_right (e : Fin n) (f : Fin m) (i : Fin (m+1)) :
    rowEquiv (R:=R) e f (.inl (.inr (.inr i)))=.inr (.inr (oldPosition f i)) := rfl
@[simp] theorem rowEquiv_fresh_zero (e : Fin n) (f : Fin m) :
    rowEquiv (R:=R) e f (.inr 0)=.inr (.inl (freshIndex e)) := rfl
@[simp] theorem rowEquiv_fresh_one (e : Fin n) (f : Fin m) :
    rowEquiv (R:=R) e f (.inr 1)=.inr (.inr (freshIndex f)) := rfl

/-- A literal selected endpoint in either walk has its actual original
mate in the selected endpoint of the other walk. -/
def CrossMates (r : F→ℕ) (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (P : RawPairing r n m) : Prop := ∀j u,∃v,
  P.val (selectedSlot r e f side j u)=selectedSlot r e f side (if j=0 then 1 else 0) v

 theorem endpointSlot_injective_port (r : F→ℕ) (ed : Edge n m) (s : Fin 2) :
    Function.Injective (endpointSlot r ed s) := by
  intro u v h
  have hh:=congrArg Sigma.fst h
  have hp:=congrArg (fun z:Edge n m×Fin 4=>z.2.val) (Sum.inr.inj hh)
  change 2*s.val+u.val=2*s.val+v.val at hp
  exact Fin.ext (by omega)

 theorem selectedSlot_injective_port (r : F→ℕ) (e : Fin n) (f : Fin m)
    (side : Fin 2→ Fin 2) (j : Fin 2) : Function.Injective (selectedSlot r e f side j) :=
  endpointSlot_injective_port r _ _

/-- Specifying the two mates from the first endpoint already forces the
reverse endpoint cover by the actual involution and finite port count. -/
 theorem crossMates_of_left (r : F→ℕ) (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (P : RawPairing r n m)
    (h : ∀u,∃v,P.val (selectedSlot r e f side 0 u)=selectedSlot r e f side 1 v) :
    CrossMates r e f side P := by
  choose v hv using h
  have hi : Function.Injective v := by
    intro u w huw
    apply selectedSlot_injective_port r e f side 0
    apply P.val.injective
    rw [hv u,hv w,huw]
  have hs : Function.Surjective v:=Finite.surjective_of_injective hi
  intro j u
  rcases two_cases j with rfl|rfl
  · exact ⟨v u,hv u⟩
  · obtain ⟨w,rfl⟩:=hs u
    refine ⟨w,?_⟩
    have he:=congrArg P.val (hv w)
    rw [P.property.1] at he
    exact he.symm

 theorem selected_mate_iff (r : F→ℕ) (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (P : RawPairing r n m) (hP : CrossMates r e f side P)
    (z : GlobalSlots (degree r n m)) : Selected r e f side (P.val z)↔Selected r e f side z := by
  have hf : ∀x,Selected r e f side x→ Selected r e f side (P.val x) := by
    intro x hx
    obtain ⟨j,u,rfl⟩:=hx
    obtain ⟨v,hv⟩:=hP j u
    exact ⟨_,v,hv.symm⟩
  constructor
  · intro h
    simpa only [P.property.1] using hf (P.val z) h
  · exact hf z

 theorem slotRow_old_endpoint_left (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (e d : Fin n) (f : Fin m) (side : Fin 2→ Fin 2) (t u : Fin 2) :
    factorRow a (n+1) (m+1)
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
        (.inl (endpointSlot r (.inl d) t u))).1=
      if d=e ∧ t=side 0 then rowEquiv e f (.inr 0)
      else rowEquiv e f (.inl (factorRow a n m (endpointSlot r (.inl d) t u).1)) := by
  rw [slotEquiv_old_factor]
  have he : factorEquiv (F:=F) (endpointIndex e (side 0)) (endpointIndex f (side 1))
      (.inl (endpointSlot r (.inl d) t u).1)=
      (endpointSlot r (.inl ((endpointIndex e (side 0)).succAbove d)) t u).1 := rfl
  rw [he,factorRow_endpoint,factorRow_endpoint]
  change Sum.inr (Sum.inl (endpointIndex ((endpointIndex e (side 0)).succAbove d) t))=_
  rw [inserted_endpointIndex]
  split_ifs <;> rfl

 theorem slotRow_old_endpoint_right (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (e : Fin n) (f d : Fin m) (side : Fin 2→ Fin 2) (t u : Fin 2) :
    factorRow a (n+1) (m+1)
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
        (.inl (endpointSlot r (.inr d) t u))).1=
      if d=f ∧ t=side 1 then rowEquiv e f (.inr 1)
      else rowEquiv e f (.inl (factorRow a n m (endpointSlot r (.inr d) t u).1)) := by
  rw [slotEquiv_old_factor]
  have he : factorEquiv (F:=F) (endpointIndex e (side 0)) (endpointIndex f (side 1))
      (.inl (endpointSlot r (.inr d) t u).1)=
      (endpointSlot r (.inr ((endpointIndex f (side 1)).succAbove d)) t u).1 := rfl
  rw [he,factorRow_endpoint,factorRow_endpoint]
  change Sum.inr (Sum.inr (endpointIndex ((endpointIndex f (side 1)).succAbove d) t))=_
  rw [inserted_endpointIndex]
  split_ifs <;> rfl

 theorem slotRow_old_selected (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2) (j u : Fin 2) :
    factorRow a (n+1) (m+1)
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
        (.inl (selectedSlot r e f side j u))).1=rowEquiv e f (.inr j) := by
  rcases two_cases j with rfl|rfl
  · simpa [selectedSlot] using slotRow_old_endpoint_left r a e e f side (side 0) u
  · simpa [selectedSlot] using slotRow_old_endpoint_right r a e f f side (side 1) u

 theorem slotRow_old_not_selected (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2)
    (z : GlobalSlots (degree r n m)) (hz : ¬Selected r e f side z) :
    factorRow a (n+1) (m+1)
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inl z)).1=
      rowEquiv e f (.inl (factorRow a n m z.1)) := by
  rcases z with ⟨g,v⟩
  cases g with
  | inl g=>
    rw [slotEquiv_old_factor,factorEquiv_source]
    cases hg : a g with
    | inl x=>simp only [factorRow,hg,Sum.map_inl,id_eq,rowEquiv_old_source]
    | inr x=>
      rcases x with ⟨j,t⟩
      rcases two_cases j with rfl|rfl <;> fin_cases t
      all_goals simp [factorRow,hg,walkEndpoint,oldPosition_zero,oldPosition_last]
  | inr g=>
    have hv : v=⟨0,by change 0<1;omega⟩:=by
      apply Fin.ext
      change v.val=0
      have hv:=v.isLt
      change v.val<1 at hv
      omega
    subst v
    rcases g with ⟨ed,w⟩
    have hw : ∃t u : Fin 2,w.val=2*t.val+u.val := by
      fin_cases w
      · exact ⟨0,0,rfl⟩
      · exact ⟨0,1,rfl⟩
      · exact ⟨1,0,rfl⟩
      · exact ⟨1,1,rfl⟩
    obtain ⟨t,u,hw⟩:=hw
    have hw' : w=⟨2*t.val+u.val,by have ht:=t.isLt;have hu:=u.isLt;omega⟩:=Fin.ext hw
    have hz' : (⟨.inr (ed,w),⟨0,by change 0<1;omega⟩⟩ : GlobalSlots (degree r n m))=
        endpointSlot r ed t u := by
      refine Sigma.ext (congrArg (fun z:Fin 4=>(Sum.inr (ed,z):Factor F n m)) hw') ?_
      rfl
    rw [hz'] at hz ⊢
    cases ed with
    | inl d=>
      change factorRow _ _ _ (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inl (endpointSlot r (.inl d) t u))).1=_
      have hn : ¬(d=e ∧ t=side 0) := by
        rintro ⟨rfl,rfl⟩
        exact hz ⟨0,u,rfl⟩
      rw [slotRow_old_endpoint_left,ite_eq_right hn]
    | inr d=>
      change factorRow _ _ _ (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inl (endpointSlot r (.inr d) t u))).1=_
      have hn : ¬(d=f ∧ t=side 1) := by
        rintro ⟨rfl,rfl⟩
        exact hz ⟨1,u,rfl⟩
      rw [slotRow_old_endpoint_right,ite_eq_right hn]

 theorem slotRow_new_endpoint (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (p : Fin (n+1)) (q : Fin (m+1)) (j s u : Fin 2) :
    factorRow a (n+1) (m+1) (slotEquiv r p q (.inr (gramEndpointSlot (j,s) u))).1=
      .inr (if j=0 then .inl (endpointIndex p s) else .inr (endpointIndex q s)) := by
  rcases two_cases j with rfl|rfl <;> fin_cases s <;> fin_cases u <;> rfl

 theorem slotRow_new_state (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    factorRow a (n+1) (m+1)
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
        (.inr (gramCorePathNewSlotEquiv side ((j,t),u)))).1=
      if t=0 then rowEquiv e f (.inl (factorRow a n m (selectedSlot r e f side j u).1))
      else rowEquiv e f (.inr j) := by
  rw [gramCorePathNewSlotEquiv_apply,slotRow_new_endpoint]
  rcases two_cases j with rfl|rfl
  · simp only [selectedSlot]
    rw [factorRow_endpoint,new_endpointIndex]
    split_ifs <;> rfl
  · simp only [selectedSlot,ite_eq_right (by decide : (1:Fin 2)≠0)]
    rw [factorRow_endpoint,new_endpointIndex]
    split_ifs <;> rfl

section Kernel
variable (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (e : Fin n) (f : Fin m)
  (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)
  (hP : CrossMates r e f side P)

noncomputable def quotientRowLabel (v : PhysicalRow R (n+1) (m+1)) :
    Quotient (rowSetoid r a n m P) ⊕ Fin 1 :=
  Sum.map (Quotient.mk _) (fun _=>0) ((rowEquiv e f).symm v)

 theorem quotientRowLabel_old (v : PhysicalRow R n m) :
    quotientRowLabel r a e f P (rowEquiv e f (.inl v))=.inl (Quotient.mk _ v) := by
  simp only [quotientRowLabel,Equiv.symm_apply_apply,Sum.map_inl]

 theorem quotientRowLabel_fresh (j : Fin 2) :
    quotientRowLabel r a e f P (rowEquiv e f (.inr j))=.inr 0 := by
  simp only [quotientRowLabel,Equiv.symm_apply_apply,Sum.map_inr]

 theorem quotientRowLabel_old_slot (z : GlobalSlots (degree r n m)) :
    quotientRowLabel r a e f P (factorRow a (n+1) (m+1)
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inl z)).1)=
      if Selected r e f side z then .inr 0 else .inl (Quotient.mk _ (factorRow a n m z.1)) := by
  by_cases hz : Selected r e f side z
  · rw [ite_eq_left hz]
    obtain ⟨j,u,rfl⟩:=hz
    rw [slotRow_old_selected,quotientRowLabel_fresh]
  · rw [ite_eq_right hz,slotRow_old_not_selected r a e f side z hz,quotientRowLabel_old]

include hP in
 theorem selected_rows_related (j k u v : Fin 2) :
    (rowSetoid r a n m P).r (factorRow a n m (selectedSlot r e f side j u).1)
      (factorRow a n m (selectedSlot r e f side k v).1) := by
  have hsame : ∀j u v,factorRow a n m (selectedSlot r e f side j u).1=
      factorRow a n m (selectedSlot r e f side j v).1 := by
    intro j u v
    rcases two_cases j with rfl|rfl <;> simp [selectedSlot,factorRow_endpoint]
  by_cases hjk : j=k
  · subst k
    rw [hsame j u v]
  · obtain ⟨w,hw⟩:=hP j u
    have hg:=rowSetoid_mate r a n m P (selectedSlot r e f side j u)
    rw [hw] at hg
    have hi : (if j=0 then 1 else 0)=k := by rcases two_cases j with rfl|rfl <;> rcases two_cases k with rfl|rfl <;> simp_all
    rw [hi,hsame k w v] at hg
    exact (rowSetoid _ _ _ _ _).symm hg

include hP in
 theorem rowSetoid_le_label :
    rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P) ≤
      Setoid.ker (quotientRowLabel r a e f P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨z,rfl⟩:=(slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))).surjective z
    cases z with
    | inl z=>
      change quotientRowLabel r a e f P (factorRow a _ _
        ((rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P).val (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inl z))).1)=_
      rw [rawInsert_old,quotientRowLabel_old_slot,quotientRowLabel_old_slot]
      by_cases hz : Selected r e f side z
      · rw [ite_eq_left hz,ite_eq_left ((selected_mate_iff r e f side P hP z).mpr hz)]
      · rw [ite_eq_right hz,ite_eq_right (fun h=>hz ((selected_mate_iff r e f side P hP z).mp h))]
        exact congrArg Sum.inl (Quotient.sound (rowSetoid_mate r a n m P z))
    | inr z=>
      obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv side).surjective z
      change quotientRowLabel r a e f P (factorRow a _ _
        ((rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P).val (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inr (gramCorePathNewSlotEquiv side ((j,t),u))))).1)=_
      rw [rawInsert_new,gramCorePathNewRawPairing_apply]
      rcases two_cases j with rfl|rfl
      all_goals
        simp only [gramCorePathNewMate,ite_eq_right (by decide : (1:Fin 2)≠0),ite_true]
        rw [slotRow_new_state,slotRow_new_state]
        by_cases ht : t=0
        · rw [ite_eq_left ht,ite_eq_left ht,quotientRowLabel_old,quotientRowLabel_old]
          exact congrArg Sum.inl (Quotient.sound (selected_rows_related r a e f side P hP _ _ _ _))
        · rw [ite_eq_right ht,ite_eq_right ht,quotientRowLabel_fresh,quotientRowLabel_fresh]

 theorem fresh_rows_related (j k : Fin 2) :
    (rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)).r
      (rowEquiv e f (.inr j)) (rowEquiv e f (.inr k)) := by
  by_cases hjk : j=k
  · subst k;exact (rowSetoid _ _ _ _ _).refl _
  · have hg:=rowSetoid_mate r a (n+1) (m+1) (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inr (gramCorePathNewSlotEquiv side ((0,1),0))))
    rw [rawInsert_new,gramCorePathNewRawPairing_apply] at hg
    simp only [gramCorePathNewMate,ite_true] at hg
    rw [slotRow_new_state,slotRow_new_state] at hg
    simp only [show (1:Fin 2)≠0 by decide,ite_false] at hg
    rcases two_cases j with rfl|rfl <;> rcases two_cases k with rfl|rfl <;> first | exact hg | exact (rowSetoid _ _ _ _ _).symm hg | contradiction

 theorem old_selected_rows_related (j k u v : Fin 2) :
    (rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)).r
      (rowEquiv e f (.inl (factorRow a n m (selectedSlot r e f side j u).1)))
      (rowEquiv e f (.inl (factorRow a n m (selectedSlot r e f side k v).1))) := by
  have hsame : ∀j u v,factorRow a n m (selectedSlot r e f side j u).1=
      factorRow a n m (selectedSlot r e f side j v).1 := by
    intro j u v
    rcases two_cases j with rfl|rfl <;> simp [selectedSlot,factorRow_endpoint]
  by_cases hjk : j=k
  · subst k
    rw [hsame j u v]
  · have hg:=rowSetoid_mate r a (n+1) (m+1) (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inr (gramCorePathNewSlotEquiv side ((0,0),0))))
    rw [rawInsert_new,gramCorePathNewRawPairing_apply] at hg
    simp only [gramCorePathNewMate,ite_true] at hg
    rw [slotRow_new_state,slotRow_new_state] at hg
    simp only [ite_true] at hg
    rcases two_cases j with rfl|rfl <;> rcases two_cases k with rfl|rfl
    · contradiction
    · simpa only [hsame 0 u 0,hsame 1 v (π 0)] using (rowSetoid _ _ _ _ _).symm hg
    · simpa only [hsame 1 u (π 0),hsame 0 v 0] using hg
    · contradiction

include hP in
 theorem rowSetoid_old_lift : rowSetoid r a n m P≤ Setoid.comap
    (fun v=>rowEquiv e f (.inl v))
    (rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    by_cases hz : Selected r e f side z
    · obtain ⟨j,u,hz⟩:=hz
      obtain ⟨k,v,hv⟩:=(selected_mate_iff r e f side P hP z).mpr ⟨j,u,hz⟩
      rw [←hv,←hz]
      exact old_selected_rows_related r a e f side π P k j v u
    · have hm : ¬Selected r e f side (P.val z):=fun h=>hz ((selected_mate_iff r e f side P hP z).mp h)
      have hg:=rowSetoid_mate r a (n+1) (m+1) (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P) (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1)) (.inl z))
      rw [rawInsert_old,slotRow_old_not_selected r a e f side (P.val z) hm,
        slotRow_old_not_selected r a e f side z hz] at hg
      exact hg

include hP in
 theorem quotientRowLabel_kernel_le : Setoid.ker (quotientRowLabel r a e f P)≤
    rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P) := by
  intro x y h
  obtain ⟨x,rfl⟩:=(rowEquiv e f).surjective x
  obtain ⟨y,rfl⟩:=(rowEquiv e f).surjective y
  cases x with
  | inl x=>
    cases y with
    | inl y=>
      change quotientRowLabel r a e f P (rowEquiv e f (.inl x))=quotientRowLabel r a e f P (rowEquiv e f (.inl y)) at h
      rw [quotientRowLabel_old,quotientRowLabel_old] at h
      exact rowSetoid_old_lift r a e f side π P hP (Quotient.exact (Sum.inl.inj h))
    | inr y=>
      change quotientRowLabel r a e f P (rowEquiv e f (.inl x))=quotientRowLabel r a e f P (rowEquiv e f (.inr y)) at h
      rw [quotientRowLabel_old,quotientRowLabel_fresh] at h
      cases h
  | inr x=>
    cases y with
    | inl y=>
      change quotientRowLabel r a e f P (rowEquiv e f (.inr x))=quotientRowLabel r a e f P (rowEquiv e f (.inl y)) at h
      rw [quotientRowLabel_fresh,quotientRowLabel_old] at h
      cases h
    | inr y=>exact fresh_rows_related r a e f side π P x y

noncomputable def rowQuotientMap :
    Quotient (rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P))→
      Quotient (rowSetoid r a n m P)⊕Fin 1 :=
  Quotient.lift (quotientRowLabel r a e f P) (fun _ _ h=>rowSetoid_le_label r a e f side π P hP h)

noncomputable def rowQuotientEquiv :
    Quotient (rowSetoid r a (n+1) (m+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P))≃
      Quotient (rowSetoid r a n m P)⊕Fin 1 := by
  apply Equiv.ofBijective (rowQuotientMap r a e f side π P hP)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x=>
      induction y using Quotient.inductionOn with
      | h y=>intro h;exact Quotient.sound (quotientRowLabel_kernel_le r a e f side π P hP h)
  · intro x
    cases x with
    | inl x=>
      induction x using Quotient.inductionOn with
      | h x=>exact ⟨Quotient.mk _ (rowEquiv e f (.inl x)),quotientRowLabel_old r a e f P x⟩
    | inr j=>
      have hj : j=0:=Subsingleton.elim _ _
      subst j
      exact ⟨Quotient.mk _ (rowEquiv e f (.inr 0)),quotientRowLabel_fresh r a e f P 0⟩
end Kernel

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_no_return` -/

section

/-! Actual no-return preservation for the literal two-walk clean
insertion. The proof instantiates the finite slot-replacement lemma
with the checked original-slot and physical-row formulas. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open InitialWrapHermite CompressedLiftGram
variable {F R : Type} {n k : ℕ}

private theorem selected_row_port (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (j u v : Fin 2) :
    factorRow a n k (selectedSlot r e f side j u).1=
      factorRow a n k (selectedSlot r e f side j v).1 := by
  unfold selectedSlot
  rw [factorRow_endpoint,factorRow_endpoint]

noncomputable def selectedRowEmbedding (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) : Fin 2↪PhysicalRow R n k where
  toFun j:=factorRow a n k (selectedSlot r e f side j 0).1
  inj' := by
    intro j i he
    fin_cases j <;> fin_cases i
    · rfl
    · simp [selectedSlot,factorRow_endpoint] at he
    · simp [selectedSlot,factorRow_endpoint] at he
    · rfl

theorem clean_noReturn_old_iff_and_fresh (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2))
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r n k) (hP : CrossMates r e f side P) :
    (∀v,RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r (n+1) (k+1))=>
        factorRow a (n+1) (k+1) z.1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P).val
        (rowEquiv e f (.inl v))↔
      RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r n k)=>factorRow a n k z.1) P.val v) ∧
      ∀j,RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r (n+1) (k+1))=>
        factorRow a (n+1) (k+1) z.1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P).val
        (rowEquiv e f (.inr j)) := by
  let E : GlobalSlots (degree r n k)⊕((Fin 2×Fin 2)×Fin 2)≃GlobalSlots (degree r (n+1) (k+1)):=
    (Equiv.sumCongr (Equiv.refl _) (gramCorePathNewSlotEquiv side)).trans
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1)))
  apply RowSlotSubstitution.noReturn_old_iff_and_fresh P.val
    (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P).val
    E (rowEquiv e f) (fun z=>factorRow a n k z.1) (fun z=>factorRow a (n+1) (k+1) z.1)
    (selectedSlot r e f side) (selectedRowEmbedding r a e f side)
  · exact P.property.1
  · intro j u
    obtain ⟨v,hv⟩:=hP j u
    refine ⟨v,?_⟩
    fin_cases j <;> simpa using hv
  · intro j u
    exact selected_row_port r a e f side j u 0
  · intro z
    exact rawInsert_old r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P z
  · intro j t u
    fin_cases j
    · refine ⟨π u,?_⟩
      change (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P).val
        (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
          (.inr (gramCorePathNewSlotEquiv side ((0,t),u))))=_
      rw [rawInsert_new,gramCorePathNewRawPairing_apply]
      change slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
        (.inr (gramCorePathNewSlotEquiv side (gramCorePathNewMate π ((0,t),u))))=
          slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
            (.inr (gramCorePathNewSlotEquiv side ((1,t),π u)))
      simp only [gramCorePathNewMate,ite_true]
    · refine ⟨π.symm u,?_⟩
      change (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P).val
        (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
          (.inr (gramCorePathNewSlotEquiv side ((1,t),u))))=_
      rw [rawInsert_new,gramCorePathNewRawPairing_apply]
      change slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
        (.inr (gramCorePathNewSlotEquiv side (gramCorePathNewMate π ((1,t),u))))=
          slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
            (.inr (gramCorePathNewSlotEquiv side ((0,t),π.symm u)))
      simp only [gramCorePathNewMate,show (1 : Fin 2)≠0 by decide,ite_false]
  · intro j u
    exact slotRow_old_selected r a e f side j u
  · intro z hz
    exact slotRow_old_not_selected r a e f side z hz
  · intro j t u
    change factorRow a (n+1) (k+1)
      (slotEquiv r (endpointIndex e (side 0)) (endpointIndex f (side 1))
        (.inr (gramCorePathNewSlotEquiv side ((j,t),u)))).1=_
    rw [slotRow_new_state]
    by_cases ht : t=0
    · simp only [ht,ite_true]
      exact congrArg (fun v=>rowEquiv e f (.inl v)) (selected_row_port r a e f side j u 0)
    · simp only [ht,ite_false]
end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_row_fibers` -/

section

/-! The generated row coproduct preserves the complete physical support
of every old class.  The one new class has exactly two physical rows. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
variable {F R : Type} {n m : ℕ}

abbrev RowFiber (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (P : RawPairing r n m)
    (v : PhysicalRow R n m) := {w : PhysicalRow R n m // (rowSetoid r a n m P).r w v}

section Fibers
variable (r : F→ℕ) (a : F→ R ⊕ (Fin 2×Fin 2)) (e : Fin n) (f : Fin m)
  (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : RawPairing r n m)
  (hP : CrossMates r e f side P)
include hP

@[simp] theorem rowQuotientEquiv_old (v : PhysicalRow R n m) :
    rowQuotientEquiv r a e f side π P hP (Quotient.mk _ (rowEquiv e f (.inl v)))=
      .inl (Quotient.mk _ v) := quotientRowLabel_old r a e f P v

@[simp] theorem rowQuotientEquiv_fresh (j : Fin 2) :
    rowQuotientEquiv r a e f side π P hP (Quotient.mk _ (rowEquiv e f (.inr j)))=
      .inr 0 := quotientRowLabel_fresh r a e f P j

noncomputable def oldRowFiberMap (v : PhysicalRow R n m) :
    RowFiber r a P v→ RowFiber r a
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)
      (rowEquiv e f (.inl v)) := fun w=>
  ⟨rowEquiv e f (.inl w.val),rowSetoid_old_lift r a e f side π P hP w.property⟩

 theorem oldRowFiberMap_injective (v : PhysicalRow R n m) :
    Function.Injective (oldRowFiberMap r a e f side π P hP v) := by
  intro x y h
  exact Subtype.ext (Sum.inl.inj ((rowEquiv e f).injective (congrArg Subtype.val h)))

 theorem oldRowFiberMap_surjective (v : PhysicalRow R n m) :
    Function.Surjective (oldRowFiberMap r a e f side π P hP v) := by
  intro w
  obtain ⟨z,hz⟩:=(rowEquiv e f).surjective w.val
  have he:=congrArg (rowQuotientEquiv r a e f side π P hP) (Quotient.sound w.property)
  rw [←hz,rowQuotientEquiv_old] at he
  cases z with
  | inl z=>
    rw [rowQuotientEquiv_old] at he
    exact ⟨⟨z,Quotient.exact (Sum.inl.inj he)⟩,Subtype.ext hz⟩
  | inr z=>
    rw [rowQuotientEquiv_fresh] at he
    cases he

noncomputable def oldRowFiberEquiv (v : PhysicalRow R n m) :
    RowFiber r a P v≃RowFiber r a
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)
      (rowEquiv e f (.inl v)) :=
  Equiv.ofBijective (oldRowFiberMap r a e f side π P hP v)
    ⟨oldRowFiberMap_injective r a e f side π P hP v,
      oldRowFiberMap_surjective r a e f side π P hP v⟩

noncomputable def freshRowFiberMap (k : Fin 2) : Fin 2→ RowFiber r a
    (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)
    (rowEquiv e f (.inr k)) := fun j=>
  ⟨rowEquiv e f (.inr j),fresh_rows_related r a e f side π P j k⟩

 theorem freshRowFiberMap_injective (k : Fin 2) :
    Function.Injective (freshRowFiberMap r a e f side π P k) := by
  intro x y h
  exact Sum.inr.inj ((rowEquiv e f).injective (congrArg Subtype.val h))

 theorem freshRowFiberMap_surjective (k : Fin 2) :
    Function.Surjective (freshRowFiberMap r a e f side π P k) := by
  intro w
  obtain ⟨z,hz⟩:=(rowEquiv e f).surjective w.val
  have he:=congrArg (rowQuotientEquiv r a e f side π P hP) (Quotient.sound w.property)
  rw [←hz,rowQuotientEquiv_fresh] at he
  cases z with
  | inl z=>
    rw [rowQuotientEquiv_old] at he
    cases he
  | inr z=>exact ⟨z,Subtype.ext hz⟩

noncomputable def freshRowFiberEquiv (k : Fin 2) : Fin 2≃RowFiber r a
    (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)
    (rowEquiv e f (.inr k)) :=
  Equiv.ofBijective (freshRowFiberMap r a e f side π P k)
    ⟨freshRowFiberMap_injective r a e f side π P hP k,
      freshRowFiberMap_surjective r a e f side π P hP k⟩

 theorem oldRowFiber_card (v : PhysicalRow R n m) :
    Nat.card (RowFiber r a
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)
      (rowEquiv e f (.inl v)))=Nat.card (RowFiber r a P v) :=
  Nat.card_congr (oldRowFiberEquiv r a e f side π P hP v).symm

 theorem freshRowFiber_card (k : Fin 2) : Nat.card (RowFiber r a
    (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)
    (rowEquiv e f (.inr k)))=2 := by
  rw [←Nat.card_congr (freshRowFiberEquiv r a e f side π P hP k),Nat.card_fin]
end Fibers

end EllipsoidFitting.Graph.StationaryTwoWalkSource

end
