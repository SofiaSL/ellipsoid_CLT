import graph.vertical.root.pair.singleton.unified_flags
import graph.vertical.root.pair.stationary.singleton_raw
import graph.offdiag.schur.singleton.profile
import graph.vertical.root.pair.no_leading_unit_invariant
import graph.vertical.root.pair.free.pruning_all_row_support

/-!
# Profile signed weight

This module collects the following parts, each in its own section:

- `normalized_primitive`: The genuine all-position singleton primitive with a fixed selected length parameter. Both inverses retain every actual original factor and label; the initial boundary and the zero-length lower word ar
- `profile_writer`: The actual Fin3 chronological writer: None retains a genuine non-singleton free row; Some stores one independent permutation/sample label. The full proper original word and all root labels are retaine
- `profile_families`: The two actual chronological parser branches retain the whole Fin3 word and all its labels. A true singleton consumes a genuine independent token; a true non-singleton advances the protected original-
- `profile_equiv`: The complete original-word singleton-strip codec. The actual reader scans physical chronology: a true singleton consumes one independent token, while a true non-singleton protects the next row. The me
- `profile_metadata`: Exact actual NoLeading, original-label and signed-weight metadata for all chronological singleton strips. No labels or sectors are removed.
- `profile_signed_weight`: Exact signed pointwise weight of the full original singleton writer. The weight may be any function of the actual retained original data.
-/

/-! ## `normalized_primitive` -/

section

/-! The genuine all-position singleton primitive with a fixed selected
length parameter. Both inverses retain every actual original factor and
label; the initial boundary and the zero-length lower word are included. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B] {d m : ℕ}
namespace SingletonStrip

abbrev WordAt (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (b : B) (n : ℕ) :=
  Word τ k next d m (setLength l b n)

def freeIndex (l : B→ℕ) (b : B) {n : ℕ} (q : Fin n) : Fin (setLength l b n b):=
  ⟨q.val,by simpa only [setLength_same] using q.isLt⟩

def actualPosition (l : B→ℕ) (b : B) {n : ℕ} (p : Fin (n+1)) : Fin (setLength l b n b+1):=
  ⟨p.val,by simpa only [setLength_same] using p.isLt⟩

def FreeFlag (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (b : B)
    {n : ℕ} (X : WordAt τ k l next b n (d:=d) (m:=m)) (q : Fin n) : Prop:=
  GeneratedFreeSingleton τ k (setLength l b n) X.1 b (freeIndex l b q)

omit [Fintype B] in
noncomputable def wordLengthEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l L : B→ℕ} (h : l=L) : Word τ k next d m l≃Word τ k next d m L:=
  Equiv.cast (congrArg (Word τ k next d m) h)

 omit [Fintype B] in
 theorem wordLengthEquiv_apply (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l L : B→ℕ} (h : l=L) (X : Word τ k next d m l) :
    wordLengthEquiv τ k next h X=wordCast τ k next h X:=rfl

noncomputable def normalizedOutputEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) {n : ℕ} (p : Fin (n+1)) :
    Output τ k (setLength l b n) next b (actualPosition l b p) (d:=d) (m:=m)≃
      {Y : WordAt τ k l next b (n+1) (d:=d) (m:=m) // FreeFlag τ k l next b Y p}:=
  Equiv.subtypeEquiv (wordLengthEquiv τ k next (Stationary.singletonChartLength l b n)) (fun Y=>by
    have h:=wordCast_squeezeSingleton τ k next (Stationary.singletonChartLength l b n) Y b
      (freePosition (setLength l b n) b (actualPosition l b p))
    have hq : Fin.cast (congrFun (Stationary.singletonChartLength l b n) b)
        (freePosition (setLength l b n) b (actualPosition l b p))=freeIndex l b p:=Fin.ext rfl
    rw [hq] at h
    exact h.symm)

noncomputable def normalizedEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) {n : ℕ} (p : Fin (n+1)) :
    (Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m))≃
      {Y : WordAt τ k l next b (n+1) (d:=d) (m:=m) // FreeFlag τ k l next b Y p}:=
  (unifiedEquiv τ k (setLength l b n) next b (actualPosition l b p)).trans
    (normalizedOutputEquiv τ k l next b p)

noncomputable def normalizedWord (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) {n : ℕ} (p : Fin (n+1))
    (x : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)) :
    WordAt τ k l next b (n+1) (d:=d) (m:=m):=(normalizedEquiv τ k l next b p x).val

 theorem normalizedWord_eq (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) {n : ℕ} (p : Fin (n+1))
    (x : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)) :
    normalizedWord τ k l next b p x=
      wordCast τ k next (Stationary.singletonChartLength l b n)
        (unifiedWord τ k (setLength l b n) next b (actualPosition l b p) x):=rfl

 theorem normalizedWord_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) {n : ℕ} (p : Fin (n+1)) :
    Function.Injective (normalizedWord τ k l next b p (d:=d) (m:=m)):=by
  intro x y h
  exact (normalizedEquiv τ k l next b p).injective (Subtype.ext h)

 theorem normalizedWord_singleton (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) {n : ℕ} (p : Fin (n+1))
    (x : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)) :
    FreeFlag τ k l next b (normalizedWord τ k l next b p x) p:=
  (normalizedEquiv τ k l next b p x).property

 theorem normalizedWord_old_singleton_iff (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) {n : ℕ} (p : Fin (n+1))
    (x : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)) (q : Fin n) :
    FreeFlag τ k l next b (normalizedWord τ k l next b p x) (p.succAbove q)↔
      FreeFlag τ k l next b x.2.1 q:=by
  let L:=setLength l b n
  let a:=actualPosition l b p
  let v:=freeIndex l b q
  have h:=unifiedWord_old_singleton_iff τ k L next b a x b v
  have hc:=wordCast_squeezeSingleton τ k next (Stationary.singletonChartLength l b n)
    (unifiedWord τ k L next b a x) b (retainedFreeIndex L b a b v)
  have hq : Fin.cast (congrFun (Stationary.singletonChartLength l b n) b)
      (retainedFreeIndex L b a b v)=freeIndex l b (p.succAbove q):=by
    apply Fin.ext
    have hv:=retainedFreeIndex_selected L b a v
    have hi : (a.succAbove v).val=(p.succAbove q).val:=by
      simp only [a,v,actualPosition,freeIndex,Fin.succAbove,Fin.lt_def,
        Fin.val_castSucc]
      split_ifs <;> rfl
    exact hv.trans hi
  rw [hq] at hc
  change GeneratedFreeSingleton τ k _ (normalizedWord τ k l next b p x).1 b _↔_
  rw [normalizedWord_eq]
  exact hc.trans h

 theorem normalizedWord_originalData (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) {n : ℕ} (p : Fin (n+1))
    (x : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)) :
    originalData τ k next (normalizedWord τ k l next b p x)=originalData τ k next x.2.1:=by
  rw [normalizedWord_eq,wordCast_originalData]
  exact unifiedWord_originalData τ k (setLength l b n) next b (actualPosition l b p) x

 theorem normalizedWord_deficit (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (b : B) {n : ℕ} (p : Fin (n+1))
    (x : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)) :
    generatedClassDeficit τ k (setLength l b (n+1)) next (normalizedWord τ k l next b p x).1=
      generatedClassDeficit τ k (setLength l b n) next x.2.1.1:=by
  rw [normalizedWord_eq,wordCast_deficit]
  exact unifiedWord_deficit τ k (setLength l b n) next b (actualPosition l b p) x

end SingletonStrip
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `profile_writer` -/

section

/-! The actual Fin3 chronological writer: None retains a genuine
non-singleton free row; Some stores one independent permutation/sample
label. The full proper original word and all root labels are retained. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar
variable {B : Type} [Fintype B] {d m : ℕ}
namespace SingletonStrip

abbrev Token (m : ℕ):=Equiv.Perm (Fin 2)×Fin m
abbrev ProfileToken (m : ℕ):=Option (Token m)
abbrev profileBase (i : ℕ) (xs : List (ProfileToken m)) : ℕ:=
  CompressedLiftGram.SchurSourcePhysical.Stationary.singletonProfileBase i xs
abbrev profileLength (i : ℕ) (xs : List (ProfileToken m)) : ℕ:=
  CompressedLiftGram.SchurSourcePhysical.Stationary.singletonProfileLength i xs

 theorem profileLength_eq (i : ℕ) (xs : List (ProfileToken m)) :
    profileLength i xs=i+xs.length:=
  CompressedLiftGram.SchurSourcePhysical.Stationary.singletonProfileLength_eq i xs

 theorem profileLength_ge (i : ℕ) (xs : List (ProfileToken m)) : i ≤ profileLength i xs:=
  CompressedLiftGram.SchurSourcePhysical.Stationary.singletonProfileLength_ge i xs

section Writer
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (b : B)

def NoLaterSingleton {n : ℕ} (X : WordAt τ k l next b n (d:=d) (m:=m)) : Prop:=
  ∀q : Fin n,¬FreeFlag τ k l next b X q

abbrev ReducedWordAt (n : ℕ):=
  {X : WordAt τ k l next b n (d:=d) (m:=m) // NoLaterSingleton τ k l next b X}

def ProtectedPrefix {n : ℕ} (i : ℕ) (X : WordAt τ k l next b n (d:=d) (m:=m)) : Prop:=
  ∀q : Fin n,q.val < i→¬FreeFlag τ k l next b X q

noncomputable def profileWriter : (i : ℕ)→(xs : List (ProfileToken m))→
    ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i xs)→
      WordAt τ k l next b (profileLength i xs) (d:=d) (m:=m)
  | _,[],X=>X.val
  | i,none::xs,X=>profileWriter (i+1) xs X
  | i,some t::xs,X=>normalizedWord τ k l next b
      (⟨i,by have h:=profileLength_ge i xs;omega⟩ : Fin (profileLength i xs+1))
      (t.1,(profileWriter i xs X,t.2))

 theorem profileWriter_prefix (i : ℕ) (xs : List (ProfileToken m)) :
    ∀X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i xs),
      ProtectedPrefix τ k l next b i (profileWriter τ k l next b i xs X):=by
  induction xs generalizing i with
  | nil=>intro X q hq;exact X.property q
  | cons t xs ih=>
    cases t with
    | none=>intro X q hq;exact ih (i+1) X q (by omega)
    | some t=>
      intro X q hq hs
      let N:=profileLength i xs
      have hN : i ≤ N:=profileLength_ge i xs
      let a : Fin (N+1):=⟨i,by omega⟩
      let Y:=profileWriter τ k l next b i xs X
      let j : Fin N:=⟨q.val,by omega⟩
      have hj : a.succAbove j=q:=by
        rw [Fin.succAbove_of_castSucc_lt a j (by change q.val < i;exact hq)]
        exact Fin.ext rfl
      have hu : FreeFlag τ k l next b (normalizedWord τ k l next b a (t.1,(Y,t.2))) (a.succAbove j):=by
        rw [hj]
        exact hs
      have hl:=(normalizedWord_old_singleton_iff τ k l next b a (t.1,(Y,t.2)) j).mp hu
      exact ih i X j (by change q.val < i;exact hq) hl

noncomputable def profileNextIndex (i : ℕ) (xs : List (ProfileToken m)) (hne : xs≠[]) :
    Fin (profileLength i xs):=
  ⟨i,by
    have hL:=profileLength_eq i xs
    have hx : 0 < xs.length:=by cases xs with
      | nil=>exact False.elim (hne rfl)
      | cons x xs=>simp
    omega⟩

 theorem profileWriter_some_singleton (i : ℕ) (t : Token m) (xs : List (ProfileToken m))
    (X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i (some t::xs))) :
    FreeFlag τ k l next b (profileWriter τ k l next b i (some t::xs) X)
      (profileNextIndex i (some t::xs) (by simp)):=by
  exact normalizedWord_singleton τ k l next b
    (⟨i,by have h:=profileLength_ge i xs;omega⟩ : Fin (profileLength i xs+1))
    (t.1,(profileWriter τ k l next b i xs X,t.2))

 theorem profileWriter_none_nonsingleton (i : ℕ) (xs : List (ProfileToken m))
    (X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i (none::xs))) :
    ¬FreeFlag τ k l next b (profileWriter τ k l next b i (none::xs) X)
      (profileNextIndex i (none::xs) (by simp)):=by
  exact profileWriter_prefix τ k l next b (i+1) xs X
    (profileNextIndex i (none::xs) (by simp)) (by change i < i+1;omega)
end Writer
end SingletonStrip
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `profile_families` -/

section

/-! The two actual chronological parser branches retain the whole Fin3
word and all its labels. A true singleton consumes a genuine independent
token; a true non-singleton advances the protected original-row prefix. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar
variable {B : Type} [Fintype B] {d m : ℕ}
namespace SingletonStrip
section Families
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (b : B)

abbrev PrefixFamily (i : ℕ):=
  Σn : ℕ,{X : WordAt τ k l next b n (d:=d) (m:=m) //i ≤ n ∧ ProtectedPrefix τ k l next b i X}
abbrev ProfileFamily (i : ℕ):=
  Σxs : List (ProfileToken m),ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i xs)

noncomputable def profileFamilyWriter (i : ℕ) (X : ProfileFamily τ k l next b i (d:=d) (m:=m)) :
    PrefixFamily τ k l next b i (d:=d) (m:=m):=
  ⟨profileLength i X.1,⟨profileWriter τ k l next b i X.1 X.2,
    profileLength_ge i X.1,profileWriter_prefix τ k l next b i X.1 X.2⟩⟩

 theorem normalizedWord_prefix_iff {n : ℕ} (a : Fin (n+1))
    (X : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)) :
    ProtectedPrefix τ k l next b a.val (normalizedWord τ k l next b a X)↔
      ProtectedPrefix τ k l next b a.val X.2.1:=by
  constructor
  · intro h q hq hs
    have hr : a.succAbove q=q.castSucc:=
      Fin.succAbove_of_castSucc_lt a q hq
    have hu:=(normalizedWord_old_singleton_iff τ k l next b a X q).mpr hs
    rw [hr] at hu
    exact h q.castSucc hq hu
  · intro h q hq hs
    have ha : a.val ≤ n:=by have h:=a.isLt;omega
    let j : Fin n:=⟨q.val,by omega⟩
    have hr : a.succAbove j=q:=by
      rw [Fin.succAbove_of_castSucc_lt a j (by change q.val < a.val;exact hq)]
      exact Fin.ext rfl
    have hu : FreeFlag τ k l next b (normalizedWord τ k l next b a X) (a.succAbove j):=by
      rw [hr]
      exact hs
    exact h j hq ((normalizedWord_old_singleton_iff τ k l next b a X j).mp hu)

noncomputable def prefixGrow (i : ℕ) (X : Token m×PrefixFamily τ k l next b i (d:=d) (m:=m)) :
    PrefixFamily τ k l next b i (d:=d) (m:=m):=by
  let a : Fin (X.2.1+1):=⟨i,by have h:=X.2.2.property.1;omega⟩
  let Z : Equiv.Perm (Fin 2)×(WordAt τ k l next b X.2.1 (d:=d) (m:=m)×Fin m):=
    (X.1.1,(X.2.2.val,X.1.2))
  exact ⟨X.2.1+1,⟨normalizedWord τ k l next b a Z,by have h:=X.2.2.property.1;omega,
    (normalizedWord_prefix_iff τ k l next b a Z).mpr X.2.2.property.2⟩⟩

 theorem prefixGrow_injective (i : ℕ) :
    Function.Injective (prefixGrow τ k l next b i (d:=d) (m:=m)):=by
  rintro ⟨t,⟨n,X⟩⟩ ⟨u,⟨N,Y⟩⟩ h
  have hn:=congrArg Sigma.fst h
  change n+1=N+1 at hn
  have hn' : n=N:=by omega
  subst N
  have hw:=congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  let a : Fin (n+1):=⟨i,by have h:=X.property.1;omega⟩
  change normalizedWord τ k l next b a (t.1,(X.val,t.2))=
    normalizedWord τ k l next b a (u.1,(Y.val,u.2)) at hw
  have he:=normalizedWord_injective τ k l next b a hw
  have hπ:=congrArg Prod.fst he
  have hv:=congrArg (fun Z : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)=>Z.2.2) he
  have hX:=congrArg (fun Z : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)=>Z.2.1) he
  apply Prod.ext (Prod.ext hπ hv)
  change (⟨n,X⟩ : PrefixFamily τ k l next b i)=⟨n,Y⟩
  exact congrArg (fun Z : {V : WordAt τ k l next b n (d:=d) (m:=m) //i ≤ n ∧ ProtectedPrefix τ k l next b i V}=>
    (⟨n,Z⟩ : PrefixFamily τ k l next b i)) (Subtype.ext hX)

omit [Fintype B] in
noncomputable def prefixForget (i : ℕ) (X : PrefixFamily τ k l next b (i+1) (d:=d) (m:=m)) :
    PrefixFamily τ k l next b i (d:=d) (m:=m):=
  ⟨X.1,⟨X.2.val,Nat.le_trans (by omega) X.2.property.1,fun q hq=>X.2.property.2 q (by omega)⟩⟩

 omit [Fintype B] in
 theorem prefixForget_injective (i : ℕ) :
    Function.Injective (prefixForget τ k l next b i (d:=d) (m:=m)):=by
  rintro ⟨n,X⟩ ⟨N,Y⟩ h
  have hn:=congrArg Sigma.fst h
  change n=N at hn
  subst N
  have hx:=congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  exact congrArg (fun Z : {V : WordAt τ k l next b n (d:=d) (m:=m) //i+1 ≤ n ∧ ProtectedPrefix τ k l next b (i+1) V}=>
    (⟨n,Z⟩ : PrefixFamily τ k l next b (i+1))) (Subtype.ext hx)

def PrefixHasNext (i : ℕ) (X : PrefixFamily τ k l next b i (d:=d) (m:=m)) : Prop:=
  ∃q : Fin X.1,q.val=i ∧ FreeFlag τ k l next b X.2.val q

 theorem prefixGrow_hasNext (i : ℕ) (X : Token m×PrefixFamily τ k l next b i (d:=d) (m:=m)) :
    PrefixHasNext τ k l next b i (prefixGrow τ k l next b i X):=by
  let a : Fin (X.2.1+1):=⟨i,by have h:=X.2.2.property.1;omega⟩
  exact ⟨a,rfl,normalizedWord_singleton τ k l next b a (X.1.1,(X.2.2.val,X.1.2))⟩

noncomputable def profileSome (i : ℕ) (t : Token m) (X : ProfileFamily τ k l next b i (d:=d) (m:=m)) :
    ProfileFamily τ k l next b i (d:=d) (m:=m):=⟨some t::X.1,X.2⟩
noncomputable def profileNone (i : ℕ) (X : ProfileFamily τ k l next b (i+1) (d:=d) (m:=m)) :
    ProfileFamily τ k l next b i (d:=d) (m:=m):=⟨none::X.1,X.2⟩

 theorem profileFamilyWriter_some (i : ℕ) (t : Token m) (X : ProfileFamily τ k l next b i (d:=d) (m:=m)) :
    profileFamilyWriter τ k l next b i (profileSome τ k l next b i t X)=
      prefixGrow τ k l next b i (t,profileFamilyWriter τ k l next b i X):=by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Subtype.ext
  rfl

 theorem profileFamilyWriter_none (i : ℕ) (X : ProfileFamily τ k l next b (i+1) (d:=d) (m:=m)) :
    profileFamilyWriter τ k l next b i (profileNone τ k l next b i X)=
      prefixForget τ k l next b i (profileFamilyWriter τ k l next b (i+1) X):=rfl

 theorem profileFamilyWriter_none_noNext (i : ℕ) (xs : List (ProfileToken m))
    (X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i (none::xs))) :
    ¬PrefixHasNext τ k l next b i (profileFamilyWriter τ k l next b i ⟨none::xs,X⟩):=by
  rintro ⟨q,hq,hs⟩
  have hn:=profileWriter_none_nonsingleton τ k l next b i xs X
  have hr : profileNextIndex i (none::xs) (by simp)=q:=Fin.ext hq.symm
  rw [hr] at hn
  exact hn hs
end Families
end SingletonStrip
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `profile_equiv` -/

section

/-! The complete original-word singleton-strip codec. The actual reader
scans physical chronology: a true singleton consumes one independent
token, while a true non-singleton protects the next row. The measure
`length - protectedPrefix` decreases, and both full writer/reader laws
are proved. No raw reconstruction, kernel or count law is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SingletonStrip
open InitialWrapHermite
variable {B : Type} [Fintype B] {d m : ℕ}
abbrev ProfileWord (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (n d m : ℕ):=WordAt τ k l next b n (d:=d) (m:=m)
abbrev NormalizedInput (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) {n d m : ℕ}:=Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)

section Codec
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (b : B)

private theorem profileFamilyWriter_injective_aux (xs : List (ProfileToken m)) :
    ∀(i : ℕ) (X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i xs))
      (Y : ProfileFamily τ k l next b i (d:=d) (m:=m)),
    profileFamilyWriter τ k l next b i ⟨xs,X⟩=profileFamilyWriter τ k l next b i Y → ⟨xs,X⟩=Y:=by
  induction xs with
  | nil=>
    rintro i X ⟨ys,Y⟩ h
    cases ys with
    | nil=>
      have hw:=congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      exact congrArg (fun Z : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i []) =>
        (⟨[],Z⟩ : ProfileFamily τ k l next b i)) (Subtype.ext hw)
    | cons y ys=>
      have hn:=congrArg Sigma.fst h
      change i=profileLength i (y::ys) at hn
      rw [profileLength_eq] at hn
      simp only [List.length_cons] at hn
      omega
  | cons x xs ih=>
    rintro i X ⟨ys,Y⟩ h
    cases ys with
    | nil=>
      have hn:=congrArg Sigma.fst h
      change profileLength i (x::xs)=i at hn
      rw [profileLength_eq] at hn
      simp only [List.length_cons] at hn
      omega
    | cons y ys=>
      cases x with
      | none=>
        cases y with
        | none=>
          change profileFamilyWriter τ k l next b i (profileNone τ k l next b i ⟨xs,X⟩)=
            profileFamilyWriter τ k l next b i (profileNone τ k l next b i ⟨ys,Y⟩) at h
          rw [profileFamilyWriter_none,profileFamilyWriter_none] at h
          have ht:=prefixForget_injective τ k l next b i h
          exact congrArg (profileNone τ k l next b i) (ih (i+1) X ⟨ys,Y⟩ ht)
        | some u=>
          have hN:=profileFamilyWriter_none_noNext τ k l next b i xs X
          have hS : PrefixHasNext τ k l next b i
              (profileFamilyWriter τ k l next b i ⟨some u::ys,Y⟩):=by
            change PrefixHasNext τ k l next b i
              (profileFamilyWriter τ k l next b i (profileSome τ k l next b i u ⟨ys,Y⟩))
            rw [profileFamilyWriter_some]
            exact prefixGrow_hasNext τ k l next b i _
          exact False.elim (hN (h.symm ▸ hS))
      | some t=>
        cases y with
        | none=>
          have hN:=profileFamilyWriter_none_noNext τ k l next b i ys Y
          have hS : PrefixHasNext τ k l next b i
              (profileFamilyWriter τ k l next b i ⟨some t::xs,X⟩):=by
            change PrefixHasNext τ k l next b i
              (profileFamilyWriter τ k l next b i (profileSome τ k l next b i t ⟨xs,X⟩))
            rw [profileFamilyWriter_some]
            exact prefixGrow_hasNext τ k l next b i _
          exact False.elim (hN (h ▸ hS))
        | some u=>
          change profileFamilyWriter τ k l next b i (profileSome τ k l next b i t ⟨xs,X⟩)=
            profileFamilyWriter τ k l next b i (profileSome τ k l next b i u ⟨ys,Y⟩) at h
          rw [profileFamilyWriter_some,profileFamilyWriter_some] at h
          have hr:=prefixGrow_injective τ k l next b i h
          have ht:=congrArg Prod.fst hr
          have hw:=congrArg Prod.snd hr
          change t=u at ht
          subst u
          exact congrArg (profileSome τ k l next b i t) (ih i X ⟨ys,Y⟩ hw)

 theorem profileFamilyWriter_injective (i : ℕ) :
    Function.Injective (profileFamilyWriter τ k l next b i (d:=d) (m:=m)):=by
  rintro ⟨xs,X⟩ Y h
  exact profileFamilyWriter_injective_aux τ k l next b xs i X Y h

private theorem profileFamilyWriter_surjective_aux (remaining : ℕ) :
    ∀(i : ℕ) (Y : PrefixFamily τ k l next b i (d:=d) (m:=m)),Y.1-i=remaining → ∃X,profileFamilyWriter τ k l next b i X=Y:=by
  induction remaining with
  | zero=>
    rintro i ⟨N,Y⟩ h
    change N-i=0 at h
    have hN : N=i:=by have hi:=Y.property.1;omega
    subst N
    let X : ReducedWordAt τ k l next b (d:=d) (m:=m) i:=
      ⟨Y.val,fun q=>Y.property.2 q q.isLt⟩
    refine ⟨⟨[],X⟩,?_⟩
    rfl
  | succ remaining ih=>
    rintro i ⟨N,Y⟩ h
    change N-i=remaining+1 at h
    have hi : i < N:=by have hi:=Y.property.1;omega
    cases N with
    | zero=>omega
    | succ N=>
      let a : Fin (N+1):=⟨i,hi⟩
      by_cases hs : FreeFlag τ k l next b Y.val a
      · let Z:=(normalizedEquiv τ k l next b a).symm ⟨Y.val,hs⟩
        have hZ : normalizedWord τ k l next b a Z=Y.val:=
          congrArg Subtype.val ((normalizedEquiv τ k l next b a).apply_symm_apply ⟨Y.val,hs⟩)
        have hp : ProtectedPrefix τ k l next b i Z.2.1:=by
          apply (normalizedWord_prefix_iff τ k l next b a Z).mp
          rw [hZ]
          exact Y.property.2
        let L : PrefixFamily τ k l next b i (d:=d) (m:=m):=
          ⟨N,⟨Z.2.1,by omega,hp⟩⟩
        have hL : L.1-i=remaining:=by change N-i=remaining;omega
        obtain ⟨X,hX⟩:=ih i L hL
        let t : Token m:=(Z.1,Z.2.2)
        have hg : prefixGrow τ k l next b i (t,L)=⟨N+1,Y⟩:=by
          exact congrArg (fun V : {V : ProfileWord τ k l next b (N+1) d m //
            i ≤ N+1 ∧ ProtectedPrefix τ k l next b i V} =>
              (⟨N+1,V⟩ : PrefixFamily τ k l next b i)) (Subtype.ext hZ)
        refine ⟨profileSome τ k l next b i t X,?_⟩
        rw [profileFamilyWriter_some,hX]
        exact hg
      · have hp : ProtectedPrefix τ k l next b (i+1) Y.val:=by
          intro q hq
          by_cases hqi : q.val < i
          · exact Y.property.2 q hqi
          · have hqa : q=a:=Fin.ext (by change q.val=i;omega)
            subst q
            exact hs
        let L : PrefixFamily τ k l next b (i+1) (d:=d) (m:=m):=
          ⟨N+1,⟨Y.val,by omega,hp⟩⟩
        have hL : L.1-(i+1)=remaining:=by change (N+1)-(i+1)=remaining;omega
        obtain ⟨X,hX⟩:=ih (i+1) L hL
        refine ⟨profileNone τ k l next b i X,?_⟩
        rw [profileFamilyWriter_none,hX]
        rfl

 theorem profileFamilyWriter_surjective (i : ℕ) :
    Function.Surjective (profileFamilyWriter τ k l next b i (d:=d) (m:=m)):=by
  intro Y
  exact profileFamilyWriter_surjective_aux τ k l next b (Y.1-i) i Y rfl

noncomputable def profileEquiv (i : ℕ) :
    ProfileFamily τ k l next b i (d:=d) (m:=m)≃PrefixFamily τ k l next b i (d:=d) (m:=m):=
  Equiv.ofBijective (profileFamilyWriter τ k l next b i)
    ⟨profileFamilyWriter_injective τ k l next b i,profileFamilyWriter_surjective τ k l next b i⟩

noncomputable def prefixZeroEquiv : PrefixFamily τ k l next b 0 (d:=d) (m:=m)≃
    (Σn : ℕ,ProfileWord τ k l next b n d m) where
  toFun X:=⟨X.1,X.2.val⟩
  invFun X:=⟨X.1,⟨X.2,Nat.zero_le _,by intro q h;omega⟩⟩
  left_inv X:=by rcases X with ⟨n,X⟩;rfl
  right_inv X:=by rcases X with ⟨n,X⟩;rfl

noncomputable def completeStripEquiv :
    ProfileFamily τ k l next b 0 (d:=d) (m:=m)≃(Σn : ℕ,ProfileWord τ k l next b n d m):=
  (profileEquiv τ k l next b 0).trans (prefixZeroEquiv τ k l next b)

 theorem completeStripEquiv_index (X : ProfileFamily τ k l next b 0 (d:=d) (m:=m)) :
    (completeStripEquiv τ k l next b X).1=X.1.length:=by
  change profileLength 0 X.1=X.1.length
  rw [profileLength_eq,Nat.zero_add]
end Codec
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SingletonStrip

end

/-! ## `profile_metadata` -/

section

/-! Exact actual NoLeading, original-label and signed-weight metadata for
all chronological singleton strips. No labels or sectors are removed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar FreeLinearInterval
variable {B : Type} [Fintype B] {d m : ℕ}
namespace SingletonStrip

 omit [Fintype B] in
 theorem wordCast_noLeading_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l L : B→ℕ} (h : l=L) (X : Word τ k next d m l) :
    NoLeadingWord τ k next (wordCast τ k next h X)↔NoLeadingWord τ k next X :=by
  cases h
  rfl

 theorem unifiedWord_noLeading_iff (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (p : Fin (l b+1)) (x : Input τ k l next (d:=d) (m:=m)) :
    NoLeadingWord τ k next (unifiedWord τ k l next b p x)↔NoLeadingWord τ k next x.2.1 :=by
  by_cases hp:p.val=0
  · rw [unifiedWord_boundary τ k l next b p hp x]
    exact FreeBoundary.primitiveWord_noLeading_iff τ k l next b x
  · rw [unifiedWord_interior τ k l next b p hp x]
    exact FreeSqueeze.rawInsert_noLeadingWord_iff τ k next l b (interiorIndex l b p hp)
      x.1 x.2.1.1 x.2.1.2
      (FreeSqueeze.insertNumericLabels τ k l next b (interiorIndex l b p hp)
        x.1 x.2.1.1 x.2.1.2 x.2.2)

def NoFreeOn (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} (R : Finset B) (X : Word τ k next d m l) : Prop :=
  ∀c ∈ R,∀q : Fin (l c),¬GeneratedFreeSingleton τ k l X.1 c q

omit [Fintype B] in
noncomputable def noFreeIndicator (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} (R : Finset B) (X : Word τ k next d m l) : ℝ :=
  if NoFreeOn τ k next R X then 1 else 0

 omit [Fintype B] in
 theorem wordCast_noFreeOn_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l L : B→ℕ} (h : l=L) (R : Finset B) (X : Word τ k next d m l) :
    NoFreeOn τ k next R (wordCast τ k next h X)↔NoFreeOn τ k next R X :=by
  cases h
  rfl

 theorem unifiedWord_otherFree_iff (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (p : Fin (l b+1)) (x : Input τ k l next (d:=d) (m:=m)) (c : B) (hc : c≠b) :
    (∀q : Fin (FreeLoop.growLength l b c),¬GeneratedFreeSingleton τ k (FreeLoop.growLength l b)
      (unifiedWord τ k l next b p x).1 c q)↔
    (∀q : Fin (l c),¬GeneratedFreeSingleton τ k l x.2.1.1 c q) :=by
  constructor
  · intro h q hq
    exact h (retainedFreeIndex l b p c q)
      ((unifiedWord_old_singleton_iff τ k l next b p x c q).mpr hq)
  · intro h q hq
    let j : Fin (l c):=Fin.cast (FreeLoop.growLength_other l b c hc) q
    have he : retainedFreeIndex l b p c j=q :=by
      apply Fin.ext
      exact (retainedFreeIndex_other l b p c hc j).trans rfl
    have hh : GeneratedFreeSingleton τ k (FreeLoop.growLength l b)
        (unifiedWord τ k l next b p x).1 c (retainedFreeIndex l b p c j):=he.symm ▸ hq
    exact h j ((unifiedWord_old_singleton_iff τ k l next b p x c j).mp hh)

 theorem unifiedWord_noFreeOn_iff (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (b : B) (p : Fin (l b+1)) (x : Input τ k l next (d:=d) (m:=m))
    (R : Finset B) (hb : b∉R) :
    NoFreeOn τ k next R (unifiedWord τ k l next b p x)↔NoFreeOn τ k next R x.2.1 :=by
  have hcb (c : B) (hc : c∈R) : c≠b :=by intro h;subst c;exact hb hc
  constructor
  · intro h c hc
    exact (unifiedWord_otherFree_iff τ k l next b p x c (hcb c hc)).mp (h c hc)
  · intro h c hc
    exact (unifiedWord_otherFree_iff τ k l next b p x c (hcb c hc)).mpr (h c hc)

section Profile
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (b : B)

 theorem normalizedWord_noLeading_iff {n : ℕ} (p : Fin (n+1))
    (x : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)) :
    NoLeadingWord τ k next (normalizedWord τ k l next b p x)↔NoLeadingWord τ k next x.2.1 :=by
  rw [normalizedWord_eq,wordCast_noLeading_iff,unifiedWord_noLeading_iff]

 theorem profileWriter_noLeading_iff (i : ℕ) (xs : List (ProfileToken m))
    (X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i xs)) :
    NoLeadingWord τ k next (profileWriter τ k l next b i xs X)↔NoLeadingWord τ k next X.val :=by
  induction xs generalizing i with
  | nil=>rfl
  | cons t xs ih=>cases t with
    | none=>exact ih (i+1) X
    | some t=>exact (normalizedWord_noLeading_iff τ k l next b _ _).trans (ih i X)

 theorem profileWriter_originalData (i : ℕ) (xs : List (ProfileToken m))
    (X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i xs)) :
    originalData τ k next (profileWriter τ k l next b i xs X)=originalData τ k next X.val :=by
  induction xs generalizing i with
  | nil=>rfl
  | cons t xs ih=>cases t with
    | none=>exact ih (i+1) X
    | some t=>exact (normalizedWord_originalData τ k l next b _ _).trans (ih i X)

 theorem profileWriter_deficit (i : ℕ) (xs : List (ProfileToken m))
    (X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i xs)) :
    generatedClassDeficit τ k (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength l b (profileLength i xs)) next
      (profileWriter τ k l next b i xs X).1=
    generatedClassDeficit τ k (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength l b (profileBase i xs)) next X.val.1 :=by
  induction xs generalizing i with
  | nil=>rfl
  | cons t xs ih=>cases t with
    | none=>exact ih (i+1) X
    | some t=>exact (normalizedWord_deficit τ k l next b _ _).trans (ih i X)

 theorem normalizedWord_noFreeOn_iff {n : ℕ} (p : Fin (n+1))
    (x : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m))
    (R : Finset B) (hb : b∉R) :
    NoFreeOn τ k next R (normalizedWord τ k l next b p x)↔NoFreeOn τ k next R x.2.1 :=by
  rw [normalizedWord_eq,wordCast_noFreeOn_iff]
  exact unifiedWord_noFreeOn_iff τ k _ next b (actualPosition l b p) x R hb

 theorem profileWriter_noFreeOn_iff (i : ℕ) (xs : List (ProfileToken m))
    (X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i xs))
    (R : Finset B) (hb : b∉R) :
    NoFreeOn τ k next R (profileWriter τ k l next b i xs X)↔NoFreeOn τ k next R X.val :=by
  induction xs generalizing i with
  | nil=>rfl
  | cons t xs ih=>cases t with
    | none=>exact ih (i+1) X
    | some t=>exact (normalizedWord_noFreeOn_iff τ k l next b _ _ R hb).trans (ih i X)

 theorem profileWriter_selection (i : ℕ) (xs : List (ProfileToken m))
    (X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i xs))
    (R : Finset B) (hb : b∉R) :
    noFreeIndicator τ k next R (profileWriter τ k l next b i xs X)=noFreeIndicator τ k next R X.val :=by
  unfold noFreeIndicator
  rw [propext (profileWriter_noFreeOn_iff τ k l next b i xs X R hb)]

abbrev NoLeadingProfileFamily :=
  {X : ProfileFamily τ k l next b 0 (d:=d) (m:=m) //NoLeadingWord τ k next X.2.val}
abbrev NoLeadingWordFamily :=
  {Y : (Σn : ℕ,WordAt τ k l next b n (d:=d) (m:=m)) //NoLeadingWord τ k next Y.2}

noncomputable def noLeadingCompleteStripEquiv :
    NoLeadingProfileFamily τ k l next b (d:=d) (m:=m)≃NoLeadingWordFamily τ k l next b (d:=d) (m:=m) :=
  Equiv.subtypeEquiv (completeStripEquiv τ k l next b)
    (fun X=>(profileWriter_noLeading_iff τ k l next b 0 X.1 X.2).symm)

 theorem noLeadingCompleteStripEquiv_index (X : NoLeadingProfileFamily τ k l next b (d:=d) (m:=m)) :
    (noLeadingCompleteStripEquiv τ k l next b X).val.1=X.val.1.length :=
  completeStripEquiv_index τ k l next b X.val

end Profile
end SingletonStrip
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `profile_signed_weight` -/

section

/-! Exact signed pointwise weight of the full original singleton writer.
The weight may be any function of the actual retained original data. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SingletonStrip
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar FreeLinearInterval
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {B : Type} [Fintype B] {d m : ℕ}

def retainedCount : List (ProfileToken m)→ℕ
  | []=>0
  | none::xs=>retainedCount xs+1
  | some _::xs=>retainedCount xs

def insertedCount : List (ProfileToken m)→ℕ
  | []=>0
  | none::xs=>insertedCount xs
  | some _::xs=>insertedCount xs+1

 theorem profileBase_eq_retained (i : ℕ) (xs : List (ProfileToken m)) :
    profileBase i xs=i+retainedCount xs :=by
  induction xs generalizing i with
  | nil=>rfl
  | cons t xs ih=>cases t with
    | none=>
      change profileBase (i+1) xs=i+(retainedCount xs+1)
      rw [ih]
      omega
    | some t=>exact ih i

 theorem profile_counts (xs : List (ProfileToken m)) :
    retainedCount xs+insertedCount xs=xs.length :=by
  induction xs with
  | nil=>rfl
  | cons t xs ih=>cases t with
    | none=>simp only [retainedCount,insertedCount,List.length_cons];omega
    | some t=>simp only [retainedCount,insertedCount,List.length_cons];omega

section Weight
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (b : B)
  (w : OriginalData τ d m→ℝ)

noncomputable def wordSignedWeight {n : ℕ} (X : WordAt τ k l next b n (d:=d) (m:=m)) : ℝ :=
  w (originalData τ k next X)*(d : ℝ)⁻¹^(2*generatedClassEdgeCount τ (setLength l b n))

 theorem edgeCount_step (n : ℕ) :
    generatedClassEdgeCount τ (setLength l b (n+1))=generatedClassEdgeCount τ (setLength l b n)+1 :=by
  exact (congrArg (generatedClassEdgeCount τ) (Stationary.singletonChartLength l b n)).symm.trans
    (loop_edgeCount τ (setLength l b n) b)

 theorem normalizedWord_signed_weight {n : ℕ} (p : Fin (n+1))
    (x : Equiv.Perm (Fin 2)×(WordAt τ k l next b n (d:=d) (m:=m)×Fin m)) :
    wordSignedWeight τ k l next b w (normalizedWord τ k l next b p x)=
      (d : ℝ)⁻¹^2*wordSignedWeight τ k l next b w x.2.1 :=by
  unfold wordSignedWeight
  rw [normalizedWord_originalData,edgeCount_step]
  rw [show 2*(generatedClassEdgeCount τ (setLength l b n)+1)=
    2+2*generatedClassEdgeCount τ (setLength l b n) by omega,pow_add]
  ring

 theorem profileWriter_signed_weight (i : ℕ) (xs : List (ProfileToken m))
    (X : ReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase i xs)) :
    wordSignedWeight τ k l next b w (profileWriter τ k l next b i xs X)=
      (d : ℝ)⁻¹^(2*insertedCount xs)*wordSignedWeight τ k l next b w X.val :=by
  induction xs generalizing i with
  | nil=>
    simp only [profileWriter,insertedCount,Nat.mul_zero,pow_zero,one_mul]
    rfl
  | cons t xs ih=>cases t with
    | none=>exact ih (i+1) X
    | some t=>
      change wordSignedWeight τ k l next b w (normalizedWord τ k l next b _ _)=_
      rw [normalizedWord_signed_weight]
      change (d : ℝ)⁻¹^2*wordSignedWeight τ k l next b w (profileWriter τ k l next b i xs X)=
        (d : ℝ)⁻¹^(2*(insertedCount xs+1))*wordSignedWeight τ k l next b w X.val
      rw [ih i X,show 2*(insertedCount xs+1)=2+2*insertedCount xs by omega,pow_add]
      ring_nf
      rfl

 theorem noLeadingCompleteStripEquiv_signed_weight
    (X : NoLeadingProfileFamily τ k l next b (d:=d) (m:=m)) :
    wordSignedWeight τ k l next b w (noLeadingCompleteStripEquiv τ k l next b X).val.2=
      (d : ℝ)⁻¹^(2*insertedCount X.val.1)*wordSignedWeight τ k l next b w X.val.2.val :=
  profileWriter_signed_weight τ k l next b w 0 X.val.1 X.val.2

 theorem token_card : Fintype.card (Token m)=2*m :=by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  norm_num
end Weight
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SingletonStrip

end
