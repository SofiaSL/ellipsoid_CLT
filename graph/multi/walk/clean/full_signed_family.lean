import graph.multi.walk.clean.hit_index
import graph.multi.walk.clean.unit_equiv
import Mathlib.Order.Preorder.Finite
import graph.finite.strip
import graph.multi.walk.clean.open_writer_boundary

/-!
# Full signed family

This module collects the following parts, each in its own section:

- `intrinsic_writer_indices`
- `primary_ordinal_transport`
- `strip_system`: The actual intrinsic local unit bijections instantiate the complete finite-stream decoder. No history or commutation law is assumed.
- `stream_equiv`: Actual intrinsic raw states have a canonical complete finite-stream codec. This is the nonsingleton raw domain; original source eligibility and NoLeading restrictions require separate preservation pro
- `stream_metadata`: Every original source/target pair survives the actual whole stream codec. This also transports any predicate of those original pairs.
- `stream_lengths`: The actual stream codec preserves the full original copy-length profile. A same-copy unit contributes both incidences to that copy.
- `stream_profile`: Exact joint copy profiles of the actual intrinsic stream codec. A single stream contributes at both of its original endpoint copies; all copy-length restrictions are therefore imposed jointly.
- `stream_base`: The terminal of the computed stream codec is the actual original clean affine base. Thus its resource size is measured on the original word, rather than on an auxiliary contraction history.
- `stream_fixed_fiber`: Finite original length fibers and exact arbitrary signed-kernel reindexing through the actual coupled clean-stream codec. No Gaussian weight factorization or source eligibility is inferred from this r
- `state_signed_multiplicity`: Exact signed mass of the complete actual oriented-label fiber at one original copy profile and run count. All 2^N*N! labels are included.
- `full_signed_family`: Complete signed raw-family reindex on the true nonsingleton-row subdomain, retaining all run counts, all labels and the original joint copy profile. Actual source/collision kernels stay inside the sig
-/

/-! ## `intrinsic_writer_indices` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F → ℕ} {α : F → Attachment R I} {N : ℕ}

noncomputable def unitWritten (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) : RawCleanUnitState r α N :=
  ((unitEquiv i) (π,X)).val

theorem unitWritten_units (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (j : Fin N) :
    (unitWritten X i π).units j=X.units j+if i=j then 1 else 0 :=
  unitEquiv_units i π X j

noncomputable def writeOldUnit (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    IntrinsicUnit X → IntrinsicUnit (unitWritten X i π) := fun z =>
  ⟨z.1,⟨z.2.val,by
    have hz:=z.2.isLt
    rw [unitWritten_units]
    omega⟩⟩

noncomputable def writeNewUnit (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    IntrinsicUnit (unitWritten X i π) :=
  ⟨i,⟨X.units i,by
    rw [unitWritten_units,ite_eq_left rfl]
    omega⟩⟩

@[simp] theorem writeOldUnit_fst (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (z : IntrinsicUnit X) :
    (writeOldUnit X i π z).1=z.1 := rfl

@[simp] theorem writeOldUnit_val (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (z : IntrinsicUnit X) :
    (writeOldUnit X i π z).2.val=z.2.val := rfl

@[simp] theorem writeNewUnit_fst (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    (writeNewUnit X i π).1=i := rfl

@[simp] theorem writeNewUnit_val (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    (writeNewUnit X i π).2.val=X.units i := rfl

theorem writeOldUnit_injective (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    Function.Injective (writeOldUnit X i π) := by
  rintro ⟨j,k⟩ ⟨j',k'⟩ he
  have hj : j=j' := congrArg Sigma.fst he
  subst j'
  apply congrArg (Sigma.mk j)
  apply Fin.ext
  exact congrArg (fun z : IntrinsicUnit (unitWritten X i π) => z.2.val) he

theorem writeOldUnit_ne_new (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (z : IntrinsicUnit X) :
    writeOldUnit X i π z≠writeNewUnit X i π := by
  intro he
  rcases z with ⟨j,k⟩
  have hj : j=i := congrArg Sigma.fst he
  subst j
  have hk := congrArg (fun z : IntrinsicUnit (unitWritten X i π) => z.2.val) he
  change k.val=X.units i at hk
  have hb:=k.isLt
  omega

theorem writeUnit_cases (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2))
    (z : IntrinsicUnit (unitWritten X i π)) :
    (∃w : IntrinsicUnit X,writeOldUnit X i π w=z) ∨ writeNewUnit X i π=z := by
  rcases z with ⟨j,k⟩
  by_cases hk : k.val< X.units j
  · left
    exact ⟨⟨j,⟨k.val,hk⟩⟩,rfl⟩
  · right
    have hb : k.val< X.units j+if i=j then 1 else 0 :=
      lt_of_lt_of_eq k.isLt (unitWritten_units X i π j)
    have hj : j=i := by
      by_contra hji
      have hij : i≠j := Ne.symm hji
      rw [ite_eq_right hij] at hb
      omega
    subst j
    have hv : k.val=X.units i := by
      rw [ite_eq_left rfl] at hb
      omega
    apply congrArg (Sigma.mk i)
    exact Fin.ext hv.symm

noncomputable def writeUnitEquiv (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    IntrinsicUnit X ⊕ Fin 1 ≃ IntrinsicUnit (unitWritten X i π) :=
  Equiv.ofBijective (Sum.elim (writeOldUnit X i π) (fun _ => writeNewUnit X i π)) (by
    constructor
    · intro a b he
      cases a with
      | inl z => cases b with
        | inl w => exact congrArg Sum.inl (writeOldUnit_injective X i π he)
        | inr w => exact (writeOldUnit_ne_new X i π z he).elim
      | inr z => cases b with
        | inl w => exact (writeOldUnit_ne_new X i π w he.symm).elim
        | inr w => exact congrArg Sum.inr (Subsingleton.elim z w)
    · intro z
      rcases writeUnit_cases X i π z with ⟨w,hw⟩ | hw
      · exact ⟨.inl w,hw⟩
      · exact ⟨.inr 0,hw⟩)

@[simp] theorem writeUnitEquiv_old (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (z : IntrinsicUnit X) :
    writeUnitEquiv X i π (.inl z)=writeOldUnit X i π z := rfl

@[simp] theorem writeUnitEquiv_fresh (X : RawCleanUnitState r α N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (j : Fin 1) :
    writeUnitEquiv X i π (.inr j)=writeNewUnit X i π := rfl

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `primary_ordinal_transport` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F → ℕ} {α : F → Attachment R I} {N : ℕ}

noncomputable def primaryCell (X : RawCleanUnitState r α N) (j : Fin N)
    (q : Fin (X.units j+1)) : CleanEdge r X.length X.raw :=
  ((cleanStrandIntervalEquiv r α X.length X.raw (unitRepresentative X j)).symm
    (Fin.cast (unitRepresentative_length X j).symm q)).val

theorem primaryCell_label (X : RawCleanUnitState r α N) (j : Fin N)
    (q : Fin (X.units j+1)) :
    X.labels.val (Quotient.mk _ (primaryCell X j q))=(j,0) := by
  let E:=cleanStrandIntervalEquiv r α X.length X.raw (unitRepresentative X j)
  have hh:=(E.symm (Fin.cast (unitRepresentative_length X j).symm q)).property
  have hc : Quotient.mk (cleanStrandSetoid r α X.length X.raw) (primaryCell X j q)=
      cleanLabeledStrand r α X.length X.raw X.labels j 0 :=
    (Quotient.sound ((cleanStrandSetoid r α X.length X.raw).symm hh)).trans
      (cleanLabeledRepresentative_class r α X.length X.raw X.labels j 0)
  exact (congrArg X.labels.val hc).trans (X.labels.val.apply_symm_apply (j,0))

theorem primaryCell_position (X : RawCleanUnitState r α N) (j : Fin N)
    (q : Fin (X.units j+1)) :
    (primaryCell X j q).val.2.val=
      cleanStrandFirstPosition r α X.length X.raw (unitRepresentative X j)+q.val :=
  cleanStrandIntervalEquiv_symm_position r α X.length X.raw (unitRepresentative X j)
    (Fin.cast (unitRepresentative_length X j).symm q)

theorem primaryCell_copy (X : RawCleanUnitState r α N) (j : Fin N)
    (q : Fin (X.units j+1)) :
    (primaryCell X j q).val.1=(unitRepresentative X j).val.1 :=
  cleanStrandIntervalEquiv_symm_copy r α X.length X.raw (unitRepresentative X j)
    (Fin.cast (unitRepresentative_length X j).symm q)

theorem primaryCell_last (X : RawCleanUnitState r α N) (j : Fin N) :
    primaryCell X j (Fin.last (X.units j))=X.last j := by
  change ((cleanStrandIntervalEquiv r α X.length X.raw (unitRepresentative X j)).symm _).val=
    ((cleanStrandIntervalEquiv r α X.length X.raw (unitRepresentative X j)).symm _).val
  apply congrArg (fun q => ((cleanStrandIntervalEquiv r α X.length X.raw
    (unitRepresentative X j)).symm q).val)
  apply Fin.ext
  have h:=unitRepresentative_length X j
  change X.units j=cleanStrandLength r α X.length X.raw (unitRepresentative X j)-1
  omega

theorem primaryCell_unit (X : RawCleanUnitState r α N) (z : IntrinsicUnit X) :
    primaryCell X z.1 ⟨z.2.val+1,by have h:=z.2.isLt;omega⟩=unitCell X z := by
  change ((cleanStrandIntervalEquiv r α X.length X.raw (unitRepresentative X z.1)).symm _).val=
    ((cleanStrandIntervalEquiv r α X.length X.raw (unitRepresentative X z.1)).symm _).val
  apply congrArg (fun q => ((cleanStrandIntervalEquiv r α X.length X.raw
    (unitRepresentative X z.1)).symm q).val)
  exact Fin.ext rfl

private theorem strictMono_fin_end_val {n : ℕ} (f : Fin n → Fin n)
    (hf : StrictMono f) (q : Fin n) : (f q).val=q.val :=
  congrArg Fin.val (congrFun hf.eq_id q)

private theorem strictMono_fin_avoid_last_val {n : ℕ}
    (f : Fin n → Fin (n+1)) (hf : StrictMono f)
    (hlast : ∀q,f q≠Fin.last n) (q : Fin n) : (f q).val=q.val := by
  let g : Fin n → Fin n := fun a => ⟨(f a).val,by
    have hb:=(f a).isLt
    have hn : (f a).val≠n := fun h => hlast a (Fin.ext h)
    omega⟩
  have hg : StrictMono g := by
    intro a b hab
    exact hf hab
  exact strictMono_fin_end_val g hg q

/-- A finite chronological ordinal theorem. Graph uses prove the label,
strict order and fresh-last exclusion from their ACTUAL old-edge writer.
No class decomposition or numerical condition is assumed. -/
theorem primaryCell_transport_of_order
    (X Y : RawCleanUnitState r α N) (i : Fin N)
    (f : CleanEdge r X.length X.raw → CleanEdge r Y.length Y.raw)
    (hu : ∀j,Y.units j=X.units j+if i=j then 1 else 0)
    (hl : ∀a,Y.labels.val (Quotient.mk _ (f a))=X.labels.val (Quotient.mk _ a))
    (hm : ∀a b,a.val.1=b.val.1→ a.val.2.val< b.val.2.val→
      (f a).val.2.val<(f b).val.2.val)
    (hn : ∀a,f a≠Y.last i) (j : Fin N) (q : Fin (X.units j+1)) :
    f (primaryCell X j q)=primaryCell Y j ⟨q.val,by
      have hq:=q.isLt
      rw [hu]
      omega⟩ := by
  let E:=cleanStrandIntervalEquiv r α Y.length Y.raw (unitRepresentative Y j)
  have hr (w : Fin (X.units j+1)) :
      (cleanStrandSetoid r α Y.length Y.raw).r
        (unitRepresentative Y j) (f (primaryCell X j w)) := by
    apply Quotient.exact
    apply Y.labels.val.injective
    have hrep : Y.labels.val (Quotient.mk _ (unitRepresentative Y j))=(j,0) :=
      (congrArg Y.labels.val (cleanLabeledRepresentative_class r α Y.length Y.raw
        Y.labels j 0)).trans (Y.labels.val.apply_symm_apply (j,0))
    exact hrep.trans ((hl (primaryCell X j w)).trans (primaryCell_label X j w)).symm
  let phi : Fin (X.units j+1) → Fin (Y.units j+1) := fun w =>
    Fin.cast (unitRepresentative_length Y j) (E ⟨f (primaryCell X j w),hr w⟩)
  have he (w : Fin (X.units j+1)) : primaryCell Y j (phi w)=f (primaryCell X j w) := by
    have hc : Fin.cast (unitRepresentative_length Y j).symm (phi w)=
        E ⟨f (primaryCell X j w),hr w⟩ := Fin.ext rfl
    change (E.symm (Fin.cast (unitRepresentative_length Y j).symm (phi w))).val=_
    rw [hc,Equiv.symm_apply_apply]
  have hmono : StrictMono phi := by
    intro w z hwz
    have hw:=primaryCell_position X j w
    have hz:=primaryCell_position X j z
    have hc : (primaryCell X j w).val.1=(primaryCell X j z).val.1 :=
      (primaryCell_copy X j w).trans (primaryCell_copy X j z).symm
    have hpos : (primaryCell X j w).val.2.val<(primaryCell X j z).val.2.val := by
      change w.val< z.val at hwz
      omega
    have hf:=hm (primaryCell X j w) (primaryCell X j z) hc hpos
    have hyw:=primaryCell_position Y j (phi w)
    have hyz:=primaryCell_position Y j (phi z)
    rw [he] at hyw hyz
    change (phi w).val<(phi z).val
    omega
  have hval (w : Fin (X.units j+1)) : (phi w).val=w.val := by
    by_cases hji : j=i
    · subst j
      have hui : Y.units i=X.units i+1 := by rw [hu,ite_eq_left rfl]
      let g : Fin (X.units i+1) → Fin ((X.units i+1)+1) := fun w =>
        Fin.cast (by omega) (phi w)
      have hg : StrictMono g := by intro a b hab;exact hmono hab
      have hlast (a : Fin (X.units i+1)) : g a≠Fin.last (X.units i+1) := by
        intro hh
        have hv : (phi a).val=X.units i+1 := congrArg Fin.val hh
        have hp : phi a=Fin.last (Y.units i) := Fin.ext (hv.trans hui.symm)
        have hbad : f (primaryCell X i a)=Y.last i := by
          rw [←he,hp,primaryCell_last]
        exact hn (primaryCell X i a) hbad
      exact strictMono_fin_avoid_last_val g hg hlast w
    · have hui : Y.units j=X.units j := by rw [hu,ite_eq_right (Ne.symm hji),Nat.add_zero]
      let g : Fin (X.units j+1) → Fin (X.units j+1) := fun w =>
        Fin.cast (congrArg (fun n : ℕ => n+1) hui) (phi w)
      have hg : StrictMono g := by intro a b hab;exact hmono hab
      exact strictMono_fin_end_val g hg w
  have hphi : phi q=⟨q.val,by have hq:=q.isLt;rw [hu];omega⟩ := Fin.ext (hval q)
  rw [←hphi]
  exact (he q).symm

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `strip_system` -/

section

/-! The actual intrinsic local unit bijections instantiate the complete
finite-stream decoder. No history or commutation law is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

private noncomputable def trueStateEquiv :
    {_X : RawCleanUnitState r α N // True}≃RawCleanUnitState r α N where
  toFun:=Subtype.val
  invFun:=fun X=>⟨X,trivial⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl

noncomputable def cleanStripSystem :
    FiniteStripSystem (RawCleanUnitState r α N) (Equiv.Perm (Fin 2)) N where
  units:=RawCleanUnitState.units
  allowed:=fun _ _=>True
  step:=fun i=>(Equiv.prodCongr (Equiv.refl _) trueStateEquiv).trans (unitEquiv i)
  units_step:=by
    intro i π X j
    exact unitEquiv_units i π X.val j
  allowed_step:=by
    intro i π X j
    rfl

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `stream_equiv` -/

section

/-! Actual intrinsic raw states have a canonical complete finite-stream
codec. This is the nonsingleton raw domain; original source eligibility
and NoLeading restrictions require separate preservation proofs. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
local notation "State" => RawCleanUnitState r α N

private noncomputable def cleanCodeProduct :
    (cleanStripSystem (r:=r) (α:=α) (N:=N)).Code≃
      ({X : State // ∀i,X.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))) where
  toFun:=fun c=>(c.1,c.2.val)
  invFun:=fun x=>⟨x.1,x.2,by intro i h;exact False.elim (h trivial)⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl

noncomputable def cleanStreamEquiv : State≃
    ({X : State // ∀i,X.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))):=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv.trans cleanCodeProduct

theorem cleanStreamEquiv_units (X : State) (i : Fin N) :
    X.units i=((cleanStreamEquiv X).2 i).length:=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv_units X i

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `stream_metadata` -/

section

/-! Every original source/target pair survives the actual whole stream
codec. This also transports any predicate of those original pairs. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem cleanStreamEquiv_source (X : RawCleanUnitState r α N) (j : Fin N) :
    X.source j=(cleanStreamEquiv X).1.val.source j:=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv_invariant (fun X=>X.source j)
    (fun i π a=>unitEquiv_source i π a.val j) X

theorem cleanStreamEquiv_target (X : RawCleanUnitState r α N) (j : Fin N) :
    X.target j=(cleanStreamEquiv X).1.val.target j:=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv_invariant (fun X=>X.target j)
    (fun i π a=>unitEquiv_target i π a.val j) X

theorem cleanStreamEquiv_pair_predicate (X : RawCleanUnitState r α N) (P : I→ I→ Prop) :
    (∀j,P (X.source j) (X.target j))↔
      ∀j,P ((cleanStreamEquiv X).1.val.source j) ((cleanStreamEquiv X).1.val.target j):=by
  apply forall_congr'
  intro j
  rw [cleanStreamEquiv_source X j,cleanStreamEquiv_target X j]

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `stream_lengths` -/

section

/-! The actual stream codec preserves the full original copy-length
profile. A same-copy unit contributes both incidences to that copy. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem unitEquiv_length (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : RawCleanUnitState r α N) (b : I) :
    ((unitEquiv i) (π,X)).val.length b=X.length b+
      (if X.source i=b then 1 else 0)+(if X.target i=b then 1 else 0):=by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    change CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths X.length
      (distinctSource X i) (distinctTarget X i) (X.length (distinctSource X i)+1)
      (X.length (distinctTarget X i)+1) b=_
    have hs : distinctSource X i=X.source i:=X.last_source i
    have ht : distinctTarget X i=X.target i:=X.mate_target i
    rw [hs,ht]
    by_cases hb : b=X.source i <;> by_cases hc : b=X.target i
    all_goals simp_all [CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths,DistinctAt,eq_comm]
  · have hs : X.source i=X.target i:=not_not.mp h
    rw [unitEquiv_apply_same i π X hs]
    change CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length
      (openWriterCopy X i) (X.length (openWriterCopy X i)+2) b=_
    rw [openWriterCopy_source,←hs]
    by_cases hb : b=X.source i
    · subst b
      rw [CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_same]
      simp only [ite_true]
    · rw [CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_other _ _ _ _ hb]
      simp only [ite_eq_right (Ne.symm hb),Nat.add_zero]

theorem cleanStreamEquiv_length (X : RawCleanUnitState r α N) (b : I) :
    X.length b=(cleanStreamEquiv X).1.val.length b+
      ∑j,((if (cleanStreamEquiv X).1.val.source j=b then 1 else 0)+
        (if (cleanStreamEquiv X).1.val.target j=b then 1 else 0))*((cleanStreamEquiv X).2 j).length:=by
  let S:=cleanStripSystem (r:=r) (α:=α) (N:=N)
  apply (S.encodeEquiv_relation X).degree (fun X=>X.length b)
    (fun X j=>(if X.source j=b then 1 else 0)+(if X.target j=b then 1 else 0))
  · intro i π a
    exact (unitEquiv_length i π a.val b).trans (Nat.add_assoc _ _ _)
  · intro i π a j
    have hs : ((S.step i) (π,a)).val.source j=a.val.source j:=unitEquiv_source i π a.val j
    have ht : ((S.step i) (π,a)).val.target j=a.val.target j:=unitEquiv_target i π a.val j
    rw [hs,ht]

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `stream_profile` -/

section

/-! Exact joint copy profiles of the actual intrinsic stream codec.
A single stream contributes at both of its original endpoint copies;
all copy-length restrictions are therefore imposed jointly. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

abbrev CleanStreamCode (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ):=
  {X : RawCleanUnitState r α N // ∀i,X.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))

noncomputable def cleanStreamProfile (c : CleanStreamCode r α N) (b : I) : ℕ:=
  c.1.val.length b+∑j,((if c.1.val.source j=b then 1 else 0)+
    (if c.1.val.target j=b then 1 else 0))*(c.2 j).length

theorem cleanStreamEquiv_profile (X : RawCleanUnitState r α N) :
    cleanStreamProfile (cleanStreamEquiv X)=X.length:=by
  funext b
  exact (cleanStreamEquiv_length X b).symm

theorem cleanStreamProfile_decode (c : CleanStreamCode r α N) :
    (cleanStreamEquiv.symm c).length=cleanStreamProfile c:=by
  have h:=cleanStreamEquiv_profile (cleanStreamEquiv.symm c)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Any restriction on the entire actual copy profile transports through
    the proved codec, retaining the same stream at both endpoint copies. -/
noncomputable def cleanStreamEquiv_jointLengths (Q : (I→ℕ)→ Prop) :
    {X : RawCleanUnitState r α N // Q X.length}≃
      {c : CleanStreamCode r α N // Q (cleanStreamProfile c)}:=
  cleanStreamEquiv.subtypeEquiv (fun X=>by rw [cleanStreamEquiv_profile])

theorem cleanStreamEquiv_jointLengths_apply (Q : (I→ℕ)→ Prop)
    (X : {X : RawCleanUnitState r α N // Q X.length}) :
    (cleanStreamEquiv_jointLengths Q X).val=cleanStreamEquiv X.val:=rfl

/-- The original exact length fiber is one joint affine constraint. -/
noncomputable def cleanStreamEquiv_fixedLength (l : I→ℕ) :
    {X : RawCleanUnitState r α N // X.length=l}≃
      {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=
  cleanStreamEquiv_jointLengths (fun L=>L=l)

theorem cleanStreamEquiv_total_length (X : RawCleanUnitState r α N) :
    (∑b,X.length b)=(∑b,(cleanStreamEquiv X).1.val.length b)+
      2*∑j,((cleanStreamEquiv X).2 j).length:=by
  simp_rw [cleanStreamEquiv_length X]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  simp_rw [add_mul,Finset.sum_add_distrib]
  simp [Finset.mul_sum,eq_comm,two_mul,Finset.sum_add_distrib]

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `stream_base` -/

section

/-! The terminal of the computed stream codec is the actual original
clean affine base. Thus its resource size is measured on the original
word, rather than on an auxiliary contraction history. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteUniformAverage
variable {E V : Type*} [Fintype E] [Fintype V]

omit [Fintype V] in
theorem incidentMode_eq_full_sum (src tgt : E→ V) (base : V→ℕ)
    (v : V) (u : E→ℕ) :
    incidentMode src tgt base v (fun e=>u e)=
      base v+∑e,incidentMultiplicity src tgt v e*u e:=by
  unfold incidentMode
  congr 1
  rw [Finset.sum_coe_sort (incidentCoordinates src tgt v)
    (fun e : E=>incidentMultiplicity src tgt v e*u e)]
  unfold incidentCoordinates
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : src e=v <;> by_cases ht : tgt e=v <;>
    simp [incidentMultiplicity,hs,ht]

end EllipsoidFitting.Graph.FiniteUniformAverage
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open FiniteUniformAverage
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem cleanStreamEquiv_terminal_length (X : RawCleanUnitState r α N) (b : I) :
    (cleanStreamEquiv X).1.val.length b=
      cleanCopyBase r α X.length X.raw X.labels b:=by
  have hb:=original_length_eq_incidentMode r α X.length X.raw X.labels b
  rw [incidentMode_eq_full_sum] at hb
  have hc:=cleanStreamEquiv_length X b
  have hs (j : Fin N) : (cleanStreamEquiv X).1.val.source j=X.source j:=
    (cleanStreamEquiv_source X j).symm
  have ht (j : Fin N) : (cleanStreamEquiv X).1.val.target j=X.target j:=
    (cleanStreamEquiv_target X j).symm
  have hu (j : Fin N) : ((cleanStreamEquiv X).2 j).length=X.units j:=
    (cleanStreamEquiv_units X j).symm
  simp_rw [hs,ht,hu] at hc
  change X.length b=cleanCopyBase r α X.length X.raw X.labels b+
    ∑j,((if X.source j=b then 1 else 0)+(if X.target j=b then 1 else 0))*X.units j at hb
  omega

theorem cleanStreamEquiv_terminal_total (X : RawCleanUnitState r α N) :
    (∑b,(cleanStreamEquiv X).1.val.length b)=Nat.card (DirtyEdge r X.length X.raw)+2*N:=by
  simp_rw [cleanStreamEquiv_terminal_length]
  exact cleanCopyBase_total r α X.length X.raw X.labels

theorem cleanStreamEquiv_dirty_copy (X : RawCleanUnitState r α N) (b : I) :
    dirtyCopyLength r (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw b=
      dirtyCopyLength r X.length X.raw b:=by
  have h:=cleanStreamEquiv_terminal_length X b
  have ht:=original_length_eq_incidentMode r α (cleanStreamEquiv X).1.val.length
    (cleanStreamEquiv X).1.val.raw (cleanStreamEquiv X).1.val.labels b
  have hz (j : Fin N) : (cleanStreamEquiv X).1.val.units j=0:=(cleanStreamEquiv X).1.property j
  change (cleanStreamEquiv X).1.val.length b=
    incidentMode ((cleanStreamEquiv X).1.val.source) ((cleanStreamEquiv X).1.val.target)
      (cleanCopyBase r α (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw
        (cleanStreamEquiv X).1.val.labels) b (fun e=>(cleanStreamEquiv X).1.val.units e) at ht
  simp only [incidentMode,hz,Nat.mul_zero,Finset.sum_const_zero,Nat.add_zero] at ht
  rw [ht] at h
  unfold cleanCopyBase at h
  have hs : (cleanStreamEquiv X).1.val.source=X.source:=
    funext (fun j=>(cleanStreamEquiv_source X j).symm)
  have hh : (cleanStreamEquiv X).1.val.target=X.target:=
    funext (fun j=>(cleanStreamEquiv_target X j).symm)
  change dirtyCopyLength r (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw b+
      (∑j,incidentMultiplicity (cleanStreamEquiv X).1.val.source (cleanStreamEquiv X).1.val.target b j)=
    dirtyCopyLength r X.length X.raw b+∑j,incidentMultiplicity X.source X.target b j at h
  rw [hs,hh] at h
  omega

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `stream_fixed_fiber` -/

section

/-! Finite original length fibers and exact arbitrary signed-kernel
reindexing through the actual coupled clean-stream codec. No Gaussian
weight factorization or source eligibility is inferred from this reindex. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

noncomputable def fixedLengthDataEquiv (l : I→ℕ) :
    {X : RawCleanUnitState r α N // X.length=l}≃
      (ΣP : RawPairing r l,{_E : CleanRunLabels r α l P N // NoSingletonRows r α l P}) where
  toFun:=by
    rintro ⟨⟨k,P,E,hrows⟩,hk⟩
    cases hk
    exact ⟨P,E,hrows⟩
  invFun:=fun ⟨P,E,hrows⟩=>⟨⟨l,P,E,hrows⟩,rfl⟩
  left_inv:=by
    rintro ⟨⟨k,P,E,hrows⟩,hk⟩
    cases hk
    rfl
  right_inv:=by
    rintro ⟨P,E,hrows⟩
    rfl

instance fixedLengthState_finite (l : I→ℕ) :
    Finite {X : RawCleanUnitState r α N // X.length=l}:=
  Finite.of_injective (fixedLengthDataEquiv l) (fixedLengthDataEquiv l).injective

instance fixedLengthStreamCode_finite (l : I→ℕ) :
    Finite {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=
  Finite.of_injective (cleanStreamEquiv_fixedLength l).symm
    (cleanStreamEquiv_fixedLength l).symm.injective

noncomputable local instance (l : I→ℕ) :
    Fintype {X : RawCleanUnitState r α N // X.length=l}:=Fintype.ofFinite _
noncomputable local instance (l : I→ℕ) :
    Fintype {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=Fintype.ofFinite _

/-- All signed values are reindexed before taking any absolute value. -/
theorem sum_fixedLength_cleanStreams {A : Type*} [AddCommMonoid A]
    (l : I→ℕ) (f : {X : RawCleanUnitState r α N // X.length=l}→ A) :
    (∑X,f X)=∑c,f ((cleanStreamEquiv_fixedLength l).symm c):=by
  simpa only [Equiv.symm_apply_apply] using
    (cleanStreamEquiv_fixedLength l).sum_comp (fun c=>f ((cleanStreamEquiv_fixedLength l).symm c))

/-- An arbitrary original raw-domain selector stays inside the same sum. -/
theorem sum_fixedLength_filtered_cleanStreams {A : Type*} [AddCommMonoid A]
    (l : I→ℕ) (P : RawCleanUnitState r α N→ Prop)
    (f : {X : RawCleanUnitState r α N // X.length=l}→ A) :
    (∑X,if P X.val then f X else 0)=
      ∑c,if P ((cleanStreamEquiv_fixedLength l).symm c).val
        then f ((cleanStreamEquiv_fixedLength l).symm c) else 0:=
  sum_fixedLength_cleanStreams l (fun X=>if P X.val then f X else 0)

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `state_signed_multiplicity` -/

section

/-! Exact signed mass of the complete actual oriented-label fiber at
one original copy profile and run count. All 2^N*N! labels are included. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
noncomputable local instance (l : I→ℕ) : Fintype (RawPairing r l):=Fintype.ofFinite _
noncomputable local instance (l : I→ℕ) (P : RawPairing r l) :
    Fintype (CleanRunLabels r α l P N):=Fintype.ofFinite _
noncomputable local instance (l : I→ℕ) :
    Fintype {X : RawCleanUnitState r α N // X.length=l}:=Fintype.ofFinite _

noncomputable local instance (l : I→ℕ) :
    Fintype {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=Fintype.ofFinite _

noncomputable def fixedLengthRaw (l : I→ℕ)
    (X : {X : RawCleanUnitState r α N // X.length=l}) : RawPairing r l:=
  (fixedLengthDataEquiv l X).1

omit [Fintype F] in
private theorem cleanRowsLabel_card (l : I→ℕ) (P : RawPairing r l) :
    Nat.card {_E : CleanRunLabels r α l P N // NoSingletonRows r α l P}=
      if NoSingletonRows r α l P then Nat.card (CleanRunLabels r α l P N) else 0:=by
  by_cases h : NoSingletonRows r α l P
  · have e : {E : CleanRunLabels r α l P N // NoSingletonRows r α l P}≃
        CleanRunLabels r α l P N:=
      ⟨Subtype.val,fun E=>⟨E,h⟩,fun _=>rfl,fun _=>rfl⟩
    simpa only [h,ite_true] using Nat.card_congr e
  · let : IsEmpty {E : CleanRunLabels r α l P N // NoSingletonRows r α l P}:=
      ⟨fun E=>h E.property⟩
    simp only [h,ite_false,Nat.card_of_isEmpty]

theorem sum_fixedLengthRaw_labels (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑X : {X : RawCleanUnitState r α N // X.length=l},f (fixedLengthRaw l X))=
      ((2^N*N.factorial : ℕ) : ℝ)*∑P : RawPairing r l,
        if NoSingletonRows r α l P ∧cleanRunCount r α l P=N then f P else 0:=by
  have hsum : (∑X : {X : RawCleanUnitState r α N // X.length=l},f (fixedLengthRaw l X))=
      ∑P : RawPairing r l,∑E : {E : CleanRunLabels r α l P N // NoSingletonRows r α l P},f P:=by
    calc
      _=∑z : (ΣP : RawPairing r l,{E : CleanRunLabels r α l P N // NoSingletonRows r α l P}),f z.1:=by
        simpa only [fixedLengthRaw,Equiv.apply_symm_apply] using
          ((fixedLengthDataEquiv l).symm.sum_comp
            (fun X : {X : RawCleanUnitState r α N // X.length=l}=>f (fixedLengthRaw l X))).symm
      _=_:=Fintype.sum_sigma _
  rw [hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    cleanRowsLabel_card,cleanRunLabels_card_at]
  by_cases hr : NoSingletonRows r α l P <;>
    by_cases hN : N=cleanRunCount r α l P <;>
      simp [hr,hN,eq_comm]

/-- Exact complete signed stream mass on the original joint length fiber. -/
theorem sum_fixedLengthRaw_cleanStreams (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑c : {c : CleanStreamCode r α N // cleanStreamProfile c=l},
      f (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c)))=
      ((2^N*N.factorial : ℕ) : ℝ)*∑P : RawPairing r l,
        if NoSingletonRows r α l P ∧cleanRunCount r α l P=N then f P else 0:=
  (sum_fixedLength_cleanStreams l (fun X=>f (fixedLengthRaw l X))).symm.trans
    (sum_fixedLengthRaw_labels l f)

theorem normalized_sum_fixedLengthRaw_cleanStreams (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑c : {c : CleanStreamCode r α N // cleanStreamProfile c=l},
      f (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c)))/
      ((2^N*N.factorial : ℕ) : ℝ)=
      ∑P : RawPairing r l,if NoSingletonRows r α l P ∧cleanRunCount r α l P=N then f P else 0:=by
  have hf : (((2^N*N.factorial : ℕ) : ℝ))≠0:=by
    exact_mod_cast (Nat.mul_pos (pow_pos (by decide : 0<(2 : ℕ)) N) (Nat.factorial_pos N)).ne'
  rw [sum_fixedLengthRaw_cleanStreams]
  exact mul_div_cancel_left₀ _ hf

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `full_signed_family` -/

section

/-! Complete signed raw-family reindex on the true nonsingleton-row
subdomain, retaining all run counts, all labels and the original joint
copy profile. Actual source/collision kernels stay inside the signed sum. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I}
noncomputable local instance (l : I→ℕ) : Fintype (RawPairing r l):=Fintype.ofFinite _
noncomputable local instance (N : ℕ) (l : I→ℕ) :
    Fintype {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=Fintype.ofFinite _

theorem sum_raw_rows_eq_count_slices (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑P : RawPairing r l,if NoSingletonRows r α l P then f P else 0)=
      ∑n : Fin ((∑b,l b)+1),∑P : RawPairing r l,
        if NoSingletonRows r α l P ∧cleanRunCount r α l P=n.val then f P else 0:=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P _
  have hb:=twice_cleanRunCount_le_original_length r α l P
  let n0 : Fin ((∑b,l b)+1):=⟨cleanRunCount r α l P,by omega⟩
  have hn (n : Fin ((∑b,l b)+1)) : cleanRunCount r α l P=n.val ↔n=n0:=by
    constructor
    · intro h
      exact Fin.ext h.symm
    · intro h
      subst n
      rfl
  simp_rw [hn]
  by_cases hr : NoSingletonRows r α l P <;> simp [hr]

/-- Every actual labeled stream family is summed before the complete
    original signed raw kernel is compared to an analytic bound. -/
theorem sum_raw_rows_eq_complete_cleanStreams (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑P : RawPairing r l,if NoSingletonRows r α l P then f P else 0)=
      ∑n : Fin ((∑b,l b)+1),
        (∑c : {c : CleanStreamCode r α n.val // cleanStreamProfile c=l},
          f (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c)))/
          ((2^n.val*n.val.factorial : ℕ) : ℝ):=by
  simp_rw [normalized_sum_fixedLengthRaw_cleanStreams]
  exact sum_raw_rows_eq_count_slices l f

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
