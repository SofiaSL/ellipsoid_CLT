import graph.finite.marked_gap_orientation_fibers
import graph.multi.walk.clean.hit_index
import graph.multi.walk.clean.full_signed_family
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Marked

This module collects the following parts, each in its own section:

- `marked_streams`: A complete marked-word reindex of the actual clean-stream family. The marks are the original IntrinsicUnit finite set. Literal orientation words are split into marked letters and every intervening gap
- `marked_stream_hit_order`: The retained letters of the true marked clean stream are indexed by the increasing original hit order. Absolute unhit positions disappear without changing any marked orientation, strand or shared copy
- `marked_stream_fixed_profile`: The complete marked-letter/gap family has the exact original joint copy profile. Restricting that profile gives a genuine finite bijection and an arbitrary signed family sum before absolute values or 
- `marked_gap_skeleton`: The actual marked clean-stream family, with the orientations erased only after its complete fixed-profile fiber has been decomposed. Each unit still contributes at both original endpoint-copy incidenc
-/

/-! ## `marked_streams` -/

section

/-! A complete marked-word reindex of the actual clean-stream family.
The marks are the original IntrinsicUnit finite set. Literal orientation
words are split into marked letters and every intervening gap; the same
unit continues to contribute to both actual endpoint-copy lengths. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

private def piSigmaTuple {J A : Type*} :
    (J→Σn : ℕ,Fin n→ A) ≃ (Σn : J→ℕ,∀j,Fin (n j)→ A) where
  toFun f := ⟨fun j=>(f j).1,fun j=>(f j).2⟩
  invFun f := fun j=>⟨f.1 j,f.2 j⟩
  left_inv f := by funext j; rfl
  right_inv f := by rcases f with ⟨n,g⟩; rfl

private def listsTupleEquiv (J A : Type*) :
    (J→ List A) ≃ (Σn : J→ℕ,∀j,Fin (n j)→ A) :=
  (Equiv.piCongrRight (fun _ : J=>List.equivSigmaTuple)).trans piSigmaTuple

private noncomputable def maskTupleEquiv {J A : Type*} [Fintype J] (n : J→ℕ) :
    ((∀j,Fin (n j)→ A) × Finset (Σj,Fin (n j))) ≃ (∀j,Fin (n j)→ A×Bool) where
  toFun z := fun j k=>(z.1 j k,decide ((⟨j,k⟩ : Σj,Fin (n j))∈z.2))
  invFun g := (fun j k=>(g j k).1,Finset.univ.filter (fun z=>(g z.1 z.2).2))
  left_inv z := by
    rcases z with ⟨f,H⟩
    refine Prod.ext ?_ ?_
    · rfl
    · ext z
      simp
  right_inv g := by
    funext j k
    refine Prod.ext ?_ ?_
    · rfl
    · simp

private def regroupTupleMask {J A : Type*} :
    (Σv : (Σn : J→ℕ,∀j,Fin (n j)→ A),Finset (Σj,Fin (v.1 j))) ≃
      (Σn : J→ℕ,(∀j,Fin (n j)→ A) × Finset (Σj,Fin (n j))) where
  toFun z := ⟨z.1.1,(z.1.2,z.2)⟩
  invFun z := ⟨⟨z.1,z.2.1⟩,z.2.2⟩
  left_inv z := by rcases z with ⟨⟨n,f⟩,H⟩; rfl
  right_inv z := by rcases z with ⟨n,f,H⟩; rfl

private noncomputable def maskListsEquiv (J A : Type*) [Fintype J] :
    (Σw : J→ List A,Finset (Σj,Fin ((w j).length))) ≃ (J→ List (A×Bool)) :=
  (Equiv.sigmaCongr (listsTupleEquiv J A) (fun _=>Equiv.refl _)).trans
    (regroupTupleMask.trans
      ((Equiv.sigmaCongrRight (fun n=>maskTupleEquiv n)).trans
        (listsTupleEquiv J (A×Bool)).symm))

private theorem maskListsEquiv_apply (J A : Type*) [Fintype J]
    (w : J→ List A) (H : Finset (Σj,Fin ((w j).length))) (j : J) :
    maskListsEquiv J A ⟨w,H⟩ j=
      List.ofFn (fun k : Fin ((w j).length)=>( (w j).get k,decide ((⟨j,k⟩ : Σj,Fin ((w j).length))∈H))) := by
  rfl

private noncomputable def terminalMaskListsEquiv (T J A : Type*) [Fintype J] :
    (Σc : T×(J→ List A),Finset (Σj,Fin ((c.2 j).length))) ≃ T×(J→ List (A×Bool)) :=
  ({toFun := fun z=>(z.1.1,⟨z.1.2,z.2⟩)
    invFun := fun z=>⟨(z.1,z.2.1),z.2.2⟩
    left_inv := by rintro ⟨⟨t,w⟩,H⟩; rfl
    right_inv := by rintro ⟨t,w,H⟩; rfl} :
      (Σc : T×(J→ List A),Finset (Σj,Fin ((c.2 j).length))) ≃
        T×(Σw : J→ List A,Finset (Σj,Fin ((w j).length)))).trans
          (Equiv.prodCongr (Equiv.refl _) (maskListsEquiv J A))

private def reverseWordEquiv (A : Type*) : List A ≃ List A where
  toFun := List.reverse
  invFun := List.reverse
  left_inv := List.reverse_reverse
  right_inv := List.reverse_reverse

/-- The codec stores each newest last-writer letter at the head. Reverse
its actual lists to index letters by increasing intrinsic unit ordinal. -/
noncomputable def chronologicalCleanStreamEquiv :
    RawCleanUnitState r α N ≃ CleanStreamCode r α N :=
  cleanStreamEquiv.trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.piCongrRight (fun _ : Fin N=>reverseWordEquiv (Equiv.Perm (Fin 2)))))

@[simp] theorem chronologicalCleanStreamEquiv_terminal (X : RawCleanUnitState r α N) :
    (chronologicalCleanStreamEquiv X).1=(cleanStreamEquiv X).1 := rfl

@[simp] theorem chronologicalCleanStreamEquiv_word (X : RawCleanUnitState r α N) (i : Fin N) :
    (chronologicalCleanStreamEquiv X).2 i=((cleanStreamEquiv X).2 i).reverse := rfl

@[simp] theorem chronologicalCleanStreamEquiv_units (X : RawCleanUnitState r α N) (i : Fin N) :
    X.units i=((chronologicalCleanStreamEquiv X).2 i).length := by
  rw [chronologicalCleanStreamEquiv_word,List.length_reverse]
  exact cleanStreamEquiv_units X i

theorem chronologicalCleanStreamEquiv_length (X : RawCleanUnitState r α N) (b : I) :
    X.length b=(chronologicalCleanStreamEquiv X).1.val.length b+
      ∑j,((if (chronologicalCleanStreamEquiv X).1.val.source j=b then 1 else 0)+
        (if (chronologicalCleanStreamEquiv X).1.val.target j=b then 1 else 0))*
          ((chronologicalCleanStreamEquiv X).2 j).length := by
  refine (cleanStreamEquiv_length X b).trans ?_
  rw [chronologicalCleanStreamEquiv_terminal]
  congr 1
  refine Finset.sum_congr (by ext j; simp) ?_
  intro j _
  rw [chronologicalCleanStreamEquiv_word,List.length_reverse]

/-- Actual intrinsic ordinals identify exactly the original letter
positions in the complete clean-stream codec. -/
noncomputable def streamUnitIndexEquiv (X : RawCleanUnitState r α N) :
    IntrinsicUnit X ≃ (Σi : Fin N,Fin (((chronologicalCleanStreamEquiv X).2 i).length)) :=
  Equiv.sigmaCongrRight (fun i=>finCongr (chronologicalCleanStreamEquiv_units X i))

abbrev MarkedCleanState (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) :=
  ΣX : RawCleanUnitState r α N,Finset (IntrinsicUnit X)

abbrev MarkedCleanGapCode (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) :=
  {t : RawCleanUnitState r α N // ∀i,t.units i=0} ×
    (Fin N→ MarkedWordGaps.Gaps (Equiv.Perm (Fin 2)))

noncomputable def cleanMarkedGapEquiv : MarkedCleanState r α N ≃ MarkedCleanGapCode r α N :=
  (Equiv.sigmaCongr chronologicalCleanStreamEquiv
    (fun X=>Equiv.finsetCongr (streamUnitIndexEquiv X))).trans
      ((terminalMaskListsEquiv _ (Fin N) (Equiv.Perm (Fin 2))).trans
        (Equiv.prodCongr (Equiv.refl _)
          (Equiv.piCongrRight (fun _ : Fin N=>MarkedWordGaps.wordGapEquiv _))))

noncomputable def actualMarkedStream (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) : List (Equiv.Perm (Fin 2)×Bool) :=
  List.ofFn (fun k : Fin (((chronologicalCleanStreamEquiv X).2 i).length)=>
    (((chronologicalCleanStreamEquiv X).2 i).get k,
      decide ((⟨i,k⟩ : Σj,Fin (((chronologicalCleanStreamEquiv X).2 j).length))∈
        (Equiv.finsetCongr (streamUnitIndexEquiv X)) H)))

@[simp] theorem cleanMarkedGapEquiv_terminal (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) :
    (cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).1=(chronologicalCleanStreamEquiv X).1 := rfl

private theorem sigmaCongr_eval {A B : Type*} {β : A→ Type*} {γ : B→ Type*}
    (e : A≃B) (f : ∀a,β a≃γ (e a)) (a : A) (b : β a) :
    (Equiv.sigmaCongr e f) ⟨a,b⟩=⟨e a,f a b⟩ := rfl

theorem cleanMarkedGapEquiv_parse (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) :
    (cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).2 i=
      MarkedWordGaps.parse (actualMarkedStream X H i) := by
  unfold cleanMarkedGapEquiv
  erw [Equiv.trans_apply,Equiv.trans_apply]
  rw [sigmaCongr_eval]
  apply congrArg MarkedWordGaps.parse
  refine (maskListsEquiv_apply (Fin N) (Equiv.Perm (Fin 2)) (chronologicalCleanStreamEquiv X).2
    ((Equiv.finsetCongr (streamUnitIndexEquiv X)) H) i).trans ?_
  unfold actualMarkedStream
  apply congrArg List.ofFn
  funext k
  refine Prod.ext ?_ ?_
  · rfl
  · exact decide_eq_decide.mpr Iff.rfl

/-- The concrete flattened gaps give the ENTIRE original marked word. -/
theorem cleanMarkedGapEquiv_word (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) :
    MarkedWordGaps.write ((cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).2 i)=
      actualMarkedStream X H i := by
  rw [cleanMarkedGapEquiv_parse]
  exact MarkedWordGaps.write_parse (actualMarkedStream X H i)

theorem cleanMarkedGapEquiv_letters (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) :
    (MarkedWordGaps.write ((cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).2 i)).map Prod.fst=
      (chronologicalCleanStreamEquiv X).2 i := by
  rw [cleanMarkedGapEquiv_word]
  simpa only [actualMarkedStream,List.map_ofFn,Function.comp_def] using
    List.ofFn_get ((chronologicalCleanStreamEquiv X).2 i)

theorem cleanMarkedGapEquiv_units (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) :
    X.units i=((cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).2 i).2.length+
      MarkedWordGaps.unmarkedLength ((cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).2 i) := by
  have h:=congrArg List.length (cleanMarkedGapEquiv_letters X H i)
  rw [List.length_map,MarkedWordGaps.write_length] at h
  exact (chronologicalCleanStreamEquiv_units X i).trans h.symm

/-- One gap unit remains shared by its true source and target copies;
OPEN contributes twice to that copy, with no independent endpoint list. -/
theorem cleanMarkedGapEquiv_joint_profile (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (b : I) :
    X.length b=(chronologicalCleanStreamEquiv X).1.val.length b+
      ∑i : Fin N,((if (chronologicalCleanStreamEquiv X).1.val.source i=b then 1 else 0)+
        (if (chronologicalCleanStreamEquiv X).1.val.target i=b then 1 else 0))*
          (((cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).2 i).2.length+
            MarkedWordGaps.unmarkedLength ((cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).2 i)) := by
  rw [chronologicalCleanStreamEquiv_length X b]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←chronologicalCleanStreamEquiv_units X i,cleanMarkedGapEquiv_units X H i]

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_stream_hit_order` -/

section

/-! The retained letters of the true marked clean stream are indexed
by the increasing original hit order. Absolute unhit positions disappear
without changing any marked orientation, strand or shared copy profile. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

noncomputable def streamUnitLetter (X : RawCleanUnitState r α N) (z : IntrinsicUnit X) :
    Equiv.Perm (Fin 2) :=
  ((chronologicalCleanStreamEquiv X).2 z.1).get
    (finCongr (chronologicalCleanStreamEquiv_units X z.1) z.2)

private theorem markedLetters_map_tag {J A : Type*} (w : List J) (f : J→ A) (p : J→ Bool) :
    MarkedWordGaps.markedLetters (w.map (fun j=>(f j,p j)))=(w.filter p).map f := by
  induction w with
  | nil => rfl
  | cons j w ih => cases h : p j <;> simp [h,MarkedWordGaps.markedLetters,ih]

private theorem stream_mark_mem (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) (k : Fin (X.units i)) :
    (⟨i,finCongr (chronologicalCleanStreamEquiv_units X i) k⟩ :
      Σj : Fin N,Fin (((chronologicalCleanStreamEquiv X).2 j).length))∈
        (Equiv.finsetCongr (streamUnitIndexEquiv X)) H ↔ (⟨i,k⟩ : IntrinsicUnit X)∈H := by
  change (streamUnitIndexEquiv X) ⟨i,k⟩∈H.map (streamUnitIndexEquiv X).toEmbedding ↔ _
  exact Finset.mem_map' _

theorem actualMarkedStream_units (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) :
    actualMarkedStream X H i=List.ofFn (fun k : Fin (X.units i)=>
      (streamUnitLetter X ⟨i,k⟩,decide ((⟨i,k⟩ : IntrinsicUnit X)∈H))) := by
  let f := fun k : Fin (((chronologicalCleanStreamEquiv X).2 i).length)=>
    (((chronologicalCleanStreamEquiv X).2 i).get k,
      decide ((⟨i,k⟩ : Σj : Fin N,Fin (((chronologicalCleanStreamEquiv X).2 j).length))∈
        (Equiv.finsetCongr (streamUnitIndexEquiv X)) H))
  change List.ofFn f=_
  refine (List.ofFn_congr (chronologicalCleanStreamEquiv_units X i).symm f).trans ?_
  apply congrArg List.ofFn
  funext k
  refine Prod.ext ?_ ?_
  · rfl
  · exact decide_eq_decide.mpr (stream_mark_mem X H i k)

private theorem hit_positions_sort (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) :
    (hitUnitPositions X H i).sort=
      (List.finRange (X.units i)).filter (fun k=>decide ((⟨i,k⟩ : IntrinsicUnit X)∈H)) := by
  apply (hitUnitPositions X H i).sortedLT_sort.eq_of_mem_iff
    ((List.Pairwise.filter _ (List.sortedLT_finRange (X.units i)).pairwise).sortedLT)
  intro k
  simp [hitUnitPositions]

private theorem hit_positions_ofFn (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) :
    List.ofFn (fun k : Fin (hitUnitCount X H i)=>(hitUnitIndexEquiv X H ⟨i,k⟩).val.2)=
      (hitUnitPositions X H i).sort := by
  change List.ofFn ((hitUnitPositions X H i).orderEmbOfFin rfl)=_
  rw [List.ofFn_eq_map]
  exact Finset.listMap_orderEmbOfFin_finRange _ rfl

/-- Every retained orientation is the original letter at its genuine
increasing hit index; no ordering choices or extra permutation occur. -/
theorem cleanMarkedGapEquiv_marked_increasing (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) :
    (((cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).2 i).2.map Prod.fst)=
      List.ofFn (fun k : Fin (hitUnitCount X H i)=>
        streamUnitLetter X (hitUnitIndexEquiv X H ⟨i,k⟩).val) := by
  have hp:=MarkedWordGaps.parse_markedLetters (actualMarkedStream X H i)
  rw [←cleanMarkedGapEquiv_parse X H i] at hp
  rw [hp,actualMarkedStream_units,List.ofFn_eq_map,markedLetters_map_tag]
  rw [←hit_positions_sort,←hit_positions_ofFn]
  erw [List.map_ofFn]
  rfl

theorem cleanMarkedGapEquiv_hit_count (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) (i : Fin N) :
    ((cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).2 i).2.length=hitUnitCount X H i := by
  have h:=congrArg List.length (cleanMarkedGapEquiv_marked_increasing X H i)
  simpa only [List.length_map,List.length_ofFn] using h

theorem cleanMarkedGapEquiv_total_marks (X : RawCleanUnitState r α N)
    (H : Finset (IntrinsicUnit X)) :
    ∑i : Fin N,((cleanMarkedGapEquiv (r:=r) (α:=α) ⟨X,H⟩).2 i).2.length=H.card := by
  simp_rw [cleanMarkedGapEquiv_hit_count]
  exact hitUnitCount_sum X H

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_stream_fixed_profile` -/

section

/-! The complete marked-letter/gap family has the exact original joint
copy profile. Restricting that profile gives a genuine finite bijection
and an arbitrary signed family sum before absolute values or estimates. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

noncomputable def markedGapProfile (c : MarkedCleanGapCode r α N) (b : I) : ℕ :=
  c.1.val.length b+∑i : Fin N,
    ((if c.1.val.source i=b then 1 else 0)+(if c.1.val.target i=b then 1 else 0))*
      ((c.2 i).2.length+MarkedWordGaps.unmarkedLength (c.2 i))

omit [Fintype F] in
theorem cleanMarkedGapEquiv_profile (x : MarkedCleanState r α N) :
    markedGapProfile (cleanMarkedGapEquiv x)=x.1.length := by
  rcases x with ⟨X,H⟩
  funext b
  symm
  refine (cleanMarkedGapEquiv_joint_profile X H b).trans ?_
  unfold markedGapProfile
  rw [cleanMarkedGapEquiv_terminal]
  all_goals
    by_cases hs : (chronologicalCleanStreamEquiv X).1.val.source i=b <;>
      by_cases ht : (chronologicalCleanStreamEquiv X).1.val.target i=b <;> simp [hs,ht]

noncomputable def cleanMarkedGapEquiv_fixedLength (l : I→ℕ) :
    {x : MarkedCleanState r α N // x.1.length=l} ≃
      {c : MarkedCleanGapCode r α N // markedGapProfile c=l} :=
  cleanMarkedGapEquiv.subtypeEquiv (fun x=>by rw [cleanMarkedGapEquiv_profile])

omit [Fintype F] in
@[simp] theorem cleanMarkedGapEquiv_fixedLength_apply (l : I→ℕ)
    (x : {x : MarkedCleanState r α N // x.1.length=l}) :
    (cleanMarkedGapEquiv_fixedLength l x).val=cleanMarkedGapEquiv x.val := rfl

private noncomputable def markedFixedLengthDataEquiv (l : I→ℕ) :
    {x : MarkedCleanState r α N // x.1.length=l} ≃
      (ΣX : {X : RawCleanUnitState r α N // X.length=l},Finset (IntrinsicUnit X.val)) where
  toFun := fun x=>⟨⟨x.val.1,x.property⟩,x.val.2⟩
  invFun := fun x=>⟨⟨x.1.val,x.2⟩,x.1.property⟩
  left_inv := by rintro ⟨⟨X,H⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨X,h⟩,H⟩; rfl

instance markedFixedLengthState_finite (l : I→ℕ) :
    Finite {x : MarkedCleanState r α N // x.1.length=l} :=
  Finite.of_injective (markedFixedLengthDataEquiv l) (markedFixedLengthDataEquiv l).injective

instance markedFixedLengthGapCode_finite (l : I→ℕ) :
    Finite {c : MarkedCleanGapCode r α N // markedGapProfile c=l} :=
  Finite.of_injective (cleanMarkedGapEquiv_fixedLength l).symm
    (cleanMarkedGapEquiv_fixedLength l).symm.injective

noncomputable local instance unique_multi_walk_clean_marked_stream_fixed_profile_1 (l : I→ℕ) :
    Fintype {x : MarkedCleanState r α N // x.1.length=l} := Fintype.ofFinite _
noncomputable local instance unique_multi_walk_clean_marked_stream_fixed_profile_2 (l : I→ℕ) :
    Fintype {c : MarkedCleanGapCode r α N // markedGapProfile c=l} := Fintype.ofFinite _

/-- Every original marked state and every orientation word occur
exactly once in the actual shared-profile marked-gap family. -/
theorem sum_fixedLength_markedGapStreams {A : Type*} [AddCommMonoid A]
    (l : I→ℕ) (f : {x : MarkedCleanState r α N // x.1.length=l}→ A) :
    (∑x,f x)=∑c,f ((cleanMarkedGapEquiv_fixedLength l).symm c) := by
  simpa only [Equiv.symm_apply_apply] using
    (cleanMarkedGapEquiv_fixedLength l).sum_comp
      (fun c=>f ((cleanMarkedGapEquiv_fixedLength l).symm c))

/-- Any genuine original-domain or collision selector remains inside
the same complete signed sum; no independence is inferred. -/
theorem sum_fixedLength_filtered_markedGapStreams {A : Type*} [AddCommMonoid A]
    (l : I→ℕ) (P : MarkedCleanState r α N→ Prop)
    (f : {x : MarkedCleanState r α N // x.1.length=l}→ A) :
    (∑x,if P x.val then f x else 0)=
      ∑c,if P ((cleanMarkedGapEquiv_fixedLength l).symm c).val then
        f ((cleanMarkedGapEquiv_fixedLength l).symm c) else 0 :=
  sum_fixedLength_markedGapStreams l (fun x=>if P x.val then f x else 0)

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_gap_skeleton` -/

section

/-! The actual marked clean-stream family, with the orientations erased
only after its complete fixed-profile fiber has been decomposed. Each
unit still contributes at both original endpoint-copy incidences. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

abbrev MarkedGapTerminal (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) :=
  {t : RawCleanUnitState r α N // ∀i,t.units i=0}

abbrev MarkedGapSkeleton (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ) :=
  MarkedGapTerminal r α N × (Fin N→ MarkedWordGaps.Shape)

def literalGapShape {A : Type*} (g : MarkedWordGaps.Gaps A) : MarkedWordGaps.Shape :=
  (g.1.length,g.2.map (fun p=>p.2.length))

noncomputable def eraseMarkedGapCode (c : MarkedCleanGapCode r α N) : MarkedGapSkeleton r α N :=
  (c.1,fun i=>literalGapShape (c.2 i))

abbrev SkeletonOrientations (s : MarkedGapSkeleton r α N) :=
  ∀i : Fin N,MarkedWordGaps.OrientationFiber (Equiv.Perm (Fin 2)) (s.2 i)

noncomputable def markedSkeletonCode (s : MarkedGapSkeleton r α N)
    (v : SkeletonOrientations s) : MarkedCleanGapCode r α N :=
  (s.1,fun i=>(v i).val)

omit [Fintype F] in
theorem erase_markedSkeletonCode (s : MarkedGapSkeleton r α N) (v : SkeletonOrientations s) :
    eraseMarkedGapCode (markedSkeletonCode s v)=s := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext i
    exact Prod.ext (v i).property.1 (v i).property.2

noncomputable def markedGapSkeletonProfile (s : MarkedGapSkeleton r α N) (b : I) : ℕ :=
  s.1.val.length b+∑i : Fin N,
    ((if s.1.val.source i=b then 1 else 0)+(if s.1.val.target i=b then 1 else 0))*
      MarkedWordGaps.orientationLetterCount (s.2 i)

omit [Fintype F] in
theorem markedGapProfile_eq_skeletonProfile (c : MarkedCleanGapCode r α N) :
    markedGapProfile c=markedGapSkeletonProfile (eraseMarkedGapCode c) := by
  funext b
  simp only [markedGapProfile,markedGapSkeletonProfile,eraseMarkedGapCode,
    literalGapShape,MarkedWordGaps.orientationLetterCount_eq,MarkedWordGaps.unmarkedLength,
    List.length_map]
  apply congrArg (fun n : ℕ=>c.1.val.length b+n)
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hs : c.1.val.source i=b <;> by_cases ht : c.1.val.target i=b <;>
    simp only [hs,ht,ite_true,ite_false]

omit [Fintype F] in
theorem markedSkeletonCode_profile (s : MarkedGapSkeleton r α N) (v : SkeletonOrientations s) :
    markedGapProfile (markedSkeletonCode s v)=markedGapSkeletonProfile s := by
  rw [markedGapProfile_eq_skeletonProfile,erase_markedSkeletonCode]

private noncomputable def markedGapCodeFiberEquiv (s : MarkedGapSkeleton r α N) :
    {c : MarkedCleanGapCode r α N // eraseMarkedGapCode c=s} ≃ SkeletonOrientations s where
  toFun c i := ⟨c.val.2 i,by
    have h:=congrArg (fun z : MarkedGapSkeleton r α N=>z.2 i) c.property
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  invFun v := ⟨markedSkeletonCode s v,erase_markedSkeletonCode s v⟩
  left_inv c := by
    apply Subtype.ext
    exact Prod.ext (congrArg Prod.fst c.property).symm rfl
  right_inv v := by
    funext i
    apply Subtype.ext
    rfl

/-- The actual fixed-profile family is the complete dependent product
of literal orientation fibers over its erased terminal-and-shape data. -/
noncomputable def markedGapSkeletonEquiv_fixedProfile (l : I→ℕ) :
    {c : MarkedCleanGapCode r α N // markedGapProfile c=l} ≃
      (Σs : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=l},
        SkeletonOrientations s.val) :=
  (Equiv.sigmaSubtypeFiberEquivSubtype eraseMarkedGapCode
    (p:=fun c=>markedGapProfile c=l)
    (q:=fun s=>markedGapSkeletonProfile s=l)
    (fun c=>by rw [markedGapProfile_eq_skeletonProfile])).symm.trans
      (Equiv.sigmaCongrRight (fun s=>markedGapCodeFiberEquiv s.val))

omit [Fintype F] in
theorem markedGapSkeletonEquiv_fixedProfile_symm_val (l : I→ℕ)
    (s : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=l})
    (v : SkeletonOrientations s.val) :
    ((markedGapSkeletonEquiv_fixedProfile l).symm ⟨s,v⟩).val=
      markedSkeletonCode s.val v := rfl

omit [Fintype F] in
theorem markedGapSkeletonEquiv_fixedProfile_symm_erase (l : I→ℕ)
    (s : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=l})
    (v : SkeletonOrientations s.val) :
    eraseMarkedGapCode ((markedGapSkeletonEquiv_fixedProfile l).symm ⟨s,v⟩).val=s.val := by
  rw [markedGapSkeletonEquiv_fixedProfile_symm_val,erase_markedSkeletonCode]

private def allIdGap (s : MarkedWordGaps.Shape) :
    MarkedWordGaps.OrientationFiber (Equiv.Perm (Fin 2)) s :=
  ⟨(List.replicate s.1 (Equiv.refl _),
    s.2.map (fun n=>(Equiv.refl _,List.replicate n (Equiv.refl _)))),by
    constructor
    · exact List.length_replicate
    · simp only [List.map_map,List.length_replicate,Function.comp_def]
      exact List.map_id s.2⟩

private noncomputable def markedSkeletonSection (l : I→ℕ)
    (s : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=l}) :
    {c : MarkedCleanGapCode r α N // markedGapProfile c=l} :=
  ⟨markedSkeletonCode s.val (fun i=>allIdGap (s.val.2 i)),
    (markedSkeletonCode_profile _ _).trans s.property⟩

omit [Fintype F] in
private theorem markedSkeletonSection_injective (l : I→ℕ) :
    Function.Injective (markedSkeletonSection (r:=r) (α:=α) (N:=N) l) := by
  intro s t h
  apply Subtype.ext
  have he:=congrArg (fun c : {c : MarkedCleanGapCode r α N // markedGapProfile c=l}=>
    eraseMarkedGapCode c.val) h
  simpa only [markedSkeletonSection,erase_markedSkeletonCode] using he

/-- Finiteness is inherited from the genuine actual profile fiber by
the literal all-identity orientation section, without a counting premise. -/
instance markedFixedProfileSkeleton_finite (l : I→ℕ) :
    Finite {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=l} :=
  Finite.of_injective (markedSkeletonSection l) (markedSkeletonSection_injective l)

noncomputable local instance unique_multi_walk_clean_marked_gap_skeleton_1 (l : I→ℕ) :
    Fintype {c : MarkedCleanGapCode r α N // markedGapProfile c=l} := Fintype.ofFinite _
noncomputable local instance unique_multi_walk_clean_marked_gap_skeleton_2 (l : I→ℕ) :
    Fintype {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=l} := Fintype.ofFinite _

def markedSkeletonHitProfile (s : MarkedGapSkeleton r α N) : Fin N→ℕ :=
  fun i=>(s.2 i).2.length

def markedSkeletonHitCount (s : MarkedGapSkeleton r α N) : ℕ :=
  ∑i : Fin N,markedSkeletonHitProfile s i

def markedSkeletonFreshCount (s : MarkedGapSkeleton r α N) : ℕ :=
  ∑i : Fin N,((s.2 i).1+(s.2 i).2.sum)

omit [Fintype F] in
theorem skeletonOrientations_card (s : MarkedGapSkeleton r α N) :
    Fintype.card (SkeletonOrientations s)=
      2^(markedSkeletonHitCount s+markedSkeletonFreshCount s) := by
  rw [Fintype.card_pi]
  simp only [MarkedWordGaps.orientationFiber_two_port_card]
  rw [Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib]
  rfl

/-- An exact complete signed reindex, retaining every original letter. -/
theorem sum_fixedProfile_markedGapSkeleton {A : Type*} [AddCommMonoid A]
    (l : I→ℕ) (f : {c : MarkedCleanGapCode r α N // markedGapProfile c=l}→ A) :
    (∑c,f c)=∑s : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=l},
      ∑v : SkeletonOrientations s.val,f ((markedGapSkeletonEquiv_fixedProfile l).symm ⟨s,v⟩) := by
  calc
    (∑c,f c)=∑z,f ((markedGapSkeletonEquiv_fixedProfile l).symm z) := by
      simpa only [Equiv.symm_apply_apply] using
        (markedGapSkeletonEquiv_fixedProfile l).sum_comp
          (fun z=>f ((markedGapSkeletonEquiv_fixedProfile l).symm z))
    _=_:=Fintype.sum_sigma _

/-- Every two-port marked and fresh orientation is summed in the true
actual profile fiber. The scalar kernel is evaluated at terminal and
hit profile only; this statement makes no kernel independence claim. -/
theorem sum_fixedProfile_markedGap_orientations (l : I→ℕ)
    (C : MarkedGapTerminal r α N→(Fin N→ℕ)→ℝ) (k : ℝ) :
    (∑c : {c : MarkedCleanGapCode r α N // markedGapProfile c=l},
      C (eraseMarkedGapCode c.val).1 (markedSkeletonHitProfile (eraseMarkedGapCode c.val))*
        k^markedSkeletonFreshCount (eraseMarkedGapCode c.val))=
    ∑s : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=l},
      2^markedSkeletonHitCount s.val*C s.val.1 (markedSkeletonHitProfile s.val)*
        (2*k)^markedSkeletonFreshCount s.val := by
  rw [sum_fixedProfile_markedGapSkeleton]
  refine Finset.sum_congr rfl ?_
  intro s _
  simp only [markedGapSkeletonEquiv_fixedProfile_symm_erase]
  rw [Finset.sum_const,Finset.card_univ,skeletonOrientations_card,nsmul_eq_mul,Nat.cast_pow]
  rw [pow_add,mul_pow]
  ring

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
