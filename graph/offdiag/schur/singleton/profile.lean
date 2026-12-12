import graph.offdiag.schur.singleton.run

/-!
# Profile

This module collects the following parts, each in its own section:

- `profile_writer`: A complete chronological profile writer. `none` is an actual retained non-singleton row and `some` is one independent orientation/sample token. Both length functions recurse definitionally, so source 
- `profile_families`: Original profile families and the actual two parser branches. A true singleton consumes an independent token; a true non-singleton protects the next physical row. All branch maps retain the entire pro
- `profile_equiv`: The complete original-word singleton-strip codec. The actual reader scans physical chronology: a true singleton consumes one independent token, while a true non-singleton protects the next row. The me
-/

/-! ## `profile_writer` -/

section

/-! A complete chronological profile writer. `none` is an actual retained
non-singleton row and `some` is one independent orientation/sample token.
Both length functions recurse definitionally, so source factors and the
actual proper word are transported without internal length-cast oracles.
The writer proves its genuine first-row and protected-prefix statuses. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

abbrev SingletonProfileToken (m : ℕ):=Option (SingletonToken m)

def singletonProfileBase : ℕ → List (SingletonProfileToken m) → ℕ
  | i,[]=>i
  | i,none::xs=>singletonProfileBase (i+1) xs
  | i,some _::xs=>singletonProfileBase i xs

def singletonProfileLength : ℕ → List (SingletonProfileToken m) → ℕ
  | i,[]=>i
  | i,none::xs=>singletonProfileLength (i+1) xs
  | i,some _::xs=>singletonProfileLength i xs+1

 theorem singletonProfileLength_eq (i : ℕ) (xs : List (SingletonProfileToken m)) :
    singletonProfileLength i xs=i+xs.length:=by
  induction xs generalizing i with
  | nil=>rfl
  | cons x xs ih=>
    cases x with
    | none=>simpa only [singletonProfileLength,List.length_cons] using (ih (i+1)).trans (by omega)
    | some x=>rw [singletonProfileLength,ih,List.length_cons];omega

 theorem singletonProfileBase_ge (i : ℕ) (xs : List (SingletonProfileToken m)) :
    i ≤ singletonProfileBase i xs:=by
  induction xs generalizing i with
  | nil=>exact Nat.le_refl i
  | cons x xs ih=>cases x with
    | none=>exact Nat.le_trans (show i ≤ i+1 by omega) (ih (i+1))
    | some x=>exact ih i

 theorem singletonProfileLength_ge (i : ℕ) (xs : List (SingletonProfileToken m)) :
    i ≤ singletonProfileLength i xs:=by rw [singletonProfileLength_eq];omega

section Writer
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

def NoLaterSingleton {n : ℕ} (X : ProperChartWord τ l s b n d m) : Prop:=
  ∀q : Fin n,¬StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
    (retainedAttachment τ l b) X.1 (.inr q.succ)

abbrev ReducedProperChartWord (n : ℕ):={X : ProperChartWord τ l s b n d m //NoLaterSingleton τ l s b X}

def SingletonProtectedPrefix {n : ℕ} (i : ℕ) (X : ProperChartWord τ l s b n d m) : Prop:=
  ∀q : Fin n,q.val < i → ¬StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
    (retainedAttachment τ l b) X.1 (.inr q.succ)

noncomputable def singletonProfileWriter :
    (i : ℕ) → (xs : List (SingletonProfileToken m)) → ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs) → ProperChartWord τ l s b (singletonProfileLength i xs) d m
  | _,[],X=>X.val
  | i,none::xs,X=>singletonProfileWriter (i+1) xs X
  | i,some t::xs,X=>unifiedSingletonWord τ l s b
      (⟨i,by have h:=singletonProfileLength_ge i xs;omega⟩ : Fin (singletonProfileLength i xs+1))
      (t.1,(singletonProfileWriter i xs X,t.2))

 omit [Fintype I] in
 theorem singletonProfileWriter_prefix (i : ℕ) (xs : List (SingletonProfileToken m)) :
    ∀X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs),
    SingletonProtectedPrefix τ l s b i (singletonProfileWriter τ l s b i xs X):=by
  induction xs generalizing i with
  | nil=>intro X q hq;exact X.property q
  | cons t xs ih=>
    cases t with
    | none=>
      intro X q hq
      exact ih (i+1) X q (by omega)
    | some t=>
      intro X q hq hs
      let N:=singletonProfileLength i xs
      let a : Fin (N+1):=⟨i,by have h:=singletonProfileLength_ge i xs;omega⟩
      let Y:=singletonProfileWriter τ l s b i xs X
      let Z : SingletonPrimitiveInput τ l s b (n:=N) (d:=d) (m:=m):=(t.1,(Y,t.2))
      have hN : i ≤ N:=singletonProfileLength_ge i xs
      let j : Fin N:=⟨q.val,by omega⟩
      have hr : singletonRetainedRow τ l b a (.inr j.succ)=.inr q.succ:=by
        apply congrArg Sum.inr
        apply Fin.ext
        change (if i < q.val+1 then (q.val+1)+1 else q.val+1)=q.val+1
        rw [ite_eq_right (by omega)]
      have hu : StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
          (retainedAttachment τ l b) (unifiedSingletonWord τ l s b a Z).1
          (singletonRetainedRow τ l b a (.inr j.succ)):=by
        rw [hr]
        exact hs
      have hl:=(unifiedSingletonWord_old_singleton_iff τ l s b a Z (.inr j.succ)).mp hu
      exact ih i X j (by change q.val < i;exact hq) hl

noncomputable def singletonProfileNextRow (i : ℕ) (xs : List (SingletonProfileToken m)) (hne : xs≠[]) :
    StationaryGramSource.PhysicalRow (RetainedRow τ l b) (singletonProfileLength i xs):=
  .inr ⟨i+1,by
    have hL:=singletonProfileLength_eq i xs
    have hx : 0 < xs.length := by
      cases xs with
      | nil => exact False.elim (hne rfl)
      | cons x xs => simp
    omega⟩

 omit [Fintype I] in
 theorem singletonProfileWriter_some_singleton (i : ℕ) (t : SingletonToken m)
    (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i (some t::xs))) :
    StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b) (retainedAttachment τ l b)
      (singletonProfileWriter τ l s b i (some t::xs) X).1
      (singletonProfileNextRow τ l b i (some t::xs) (by simp)):=by
  let a : Fin (singletonProfileLength i xs+1):=⟨i,by have h:=singletonProfileLength_ge i xs;omega⟩
  have hr : singletonProfileNextRow τ l b i (some t::xs) (by simp)=singletonSiteRow τ l b a:=by
    apply congrArg Sum.inr
    apply Fin.ext
    rfl
  rw [hr]
  exact unifiedSingletonWord_singleton τ l s b a (t.1,(singletonProfileWriter τ l s b i xs X,t.2))

 omit [Fintype I] in
 theorem singletonProfileWriter_none_nonsingleton (i : ℕ) (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i (none::xs))) :
    ¬StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b) (retainedAttachment τ l b)
      (singletonProfileWriter τ l s b i (none::xs) X).1
      (singletonProfileNextRow τ l b i (none::xs) (by simp)):=by
  let q : Fin (singletonProfileLength (i+1) xs):=⟨i,by
    have h:=singletonProfileLength_ge (i+1) xs;omega⟩
  have hr : singletonProfileNextRow τ l b i (none::xs) (by simp)=.inr q.succ:=by
    apply congrArg Sum.inr
    apply Fin.ext
    rfl
  rw [hr]
  exact singletonProfileWriter_prefix τ l s b (i+1) xs X q (by change i < i+1;omega)
end Writer
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `profile_families` -/

section

/-! Original profile families and the actual two parser branches.
A true singleton consumes an independent token; a true non-singleton
protects the next physical row. All branch maps retain the entire proper
raw word and all labels. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}
section Families
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

abbrev SingletonPrefixFamily (i : ℕ):=
  Σn : ℕ,{X : ProperChartWord τ l s b n d m //i ≤ n ∧SingletonProtectedPrefix τ l s b i X}

abbrev SingletonProfileFamily (i : ℕ):=
  Σxs : List (SingletonProfileToken m),ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs)

noncomputable def singletonProfileFamilyWriter (i : ℕ)
    (X : SingletonProfileFamily τ l s b i (d:=d) (m:=m)) : SingletonPrefixFamily τ l s b i (d:=d) (m:=m):=
  ⟨singletonProfileLength i X.1,⟨singletonProfileWriter τ l s b i X.1 X.2,
    singletonProfileLength_ge i X.1,singletonProfileWriter_prefix τ l s b i X.1 X.2⟩⟩

 omit [Fintype I] in
 theorem unifiedSingletonWord_prefix_iff {n : ℕ} (a : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    SingletonProtectedPrefix τ l s b a.val (unifiedSingletonWord τ l s b a X)↔
      SingletonProtectedPrefix τ l s b a.val X.2.1:=by
  constructor
  · intro h q hq hs
    have hr : singletonRetainedRow τ l b a (.inr q.succ)=.inr q.castSucc.succ:=by
      apply congrArg Sum.inr
      apply Fin.ext
      change (if a.val < q.val+1 then q.val+1+1 else q.val+1)=q.val+1
      rw [ite_eq_right (by omega)]
    have hu:=(unifiedSingletonWord_old_singleton_iff τ l s b a X (.inr q.succ)).mpr hs
    rw [hr] at hu
    exact h q.castSucc hq hu
  · intro h q hq hs
    have ha : a.val ≤ n:=by have h:=a.isLt;omega
    let j : Fin n:=⟨q.val,by omega⟩
    have hr : singletonRetainedRow τ l b a (.inr j.succ)=.inr q.succ:=by
      apply congrArg Sum.inr
      apply Fin.ext
      change (if a.val < q.val+1 then q.val+1+1 else q.val+1)=q.val+1
      rw [ite_eq_right (by omega)]
    have hu : StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
        (retainedAttachment τ l b) (unifiedSingletonWord τ l s b a X).1
        (singletonRetainedRow τ l b a (.inr j.succ)):=by rw [hr];exact hs
    exact h j hq ((unifiedSingletonWord_old_singleton_iff τ l s b a X _).mp hu)

noncomputable def singletonPrefixGrow (i : ℕ)
    (X : SingletonToken m×SingletonPrefixFamily τ l s b i (d:=d) (m:=m)) :
    SingletonPrefixFamily τ l s b i (d:=d) (m:=m):=by
  let a : Fin (X.2.1+1):=⟨i,by have h:=X.2.2.property.1;omega⟩
  let Z : SingletonPrimitiveInput τ l s b (n:=X.2.1) (d:=d) (m:=m):=(X.1.1,(X.2.2.val,X.1.2))
  exact ⟨X.2.1+1,⟨unifiedSingletonWord τ l s b a Z,by have h:=X.2.2.property.1;omega,
    (unifiedSingletonWord_prefix_iff τ l s b a Z).mpr X.2.2.property.2⟩⟩

 omit [Fintype I] in
 theorem singletonPrefixGrow_injective (i : ℕ) :
    Function.Injective (singletonPrefixGrow τ l s b i (d:=d) (m:=m)):=by
  rintro ⟨t,⟨n,X⟩⟩ ⟨u,⟨N,Y⟩⟩ h
  have hn:=congrArg Sigma.fst h
  change n+1=N+1 at hn
  have hn' : n=N:=by omega
  subst N
  have hw:=congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  let a : Fin (n+1):=⟨i,by have h:=X.property.1;omega⟩
  change unifiedSingletonWord τ l s b a (t.1,(X.val,t.2))=
    unifiedSingletonWord τ l s b a (u.1,(Y.val,u.2)) at hw
  have he:=unifiedSingletonWord_injective τ l s b a hw
  have hπ:=congrArg Prod.fst he
  have hv:=congrArg (fun Z : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)=>Z.2.2) he
  have hX:=congrArg (fun Z : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)=>Z.2.1) he
  apply Prod.ext (Prod.ext hπ hv)
  change (⟨n,X⟩ : SingletonPrefixFamily τ l s b i)=⟨n,Y⟩
  exact congrArg (fun Z : {V : ProperChartWord τ l s b n d m // i ≤ n ∧ SingletonProtectedPrefix τ l s b i V} =>
    (⟨n,Z⟩ : SingletonPrefixFamily τ l s b i)) (Subtype.ext hX)

omit [Fintype I] in
noncomputable def singletonPrefixForget (i : ℕ)
    (X : SingletonPrefixFamily τ l s b (i+1) (d:=d) (m:=m)) :
    SingletonPrefixFamily τ l s b i (d:=d) (m:=m):=
  ⟨X.1,⟨X.2.val,Nat.le_trans (by omega) X.2.property.1,
    fun q hq=>X.2.property.2 q (by omega)⟩⟩

 omit [Fintype I] in
 theorem singletonPrefixForget_injective (i : ℕ) :
    Function.Injective (singletonPrefixForget τ l s b i (d:=d) (m:=m)):=by
  rintro ⟨n,X⟩ ⟨N,Y⟩ h
  have hn:=congrArg Sigma.fst h
  change n=N at hn
  subst N
  have hx:=congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  exact congrArg (fun Z : {V : ProperChartWord τ l s b n d m // i+1 ≤ n ∧ SingletonProtectedPrefix τ l s b (i+1) V} =>
    (⟨n,Z⟩ : SingletonPrefixFamily τ l s b (i+1))) (Subtype.ext hx)

def SingletonPrefixHasNext (i : ℕ) (X : SingletonPrefixFamily τ l s b i (d:=d) (m:=m)) : Prop:=
  ∃q : Fin X.1,q.val=i ∧StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
    (retainedAttachment τ l b) X.2.val.1 (.inr q.succ)

 omit [Fintype I] in
 theorem singletonPrefixGrow_hasNext (i : ℕ)
    (X : SingletonToken m×SingletonPrefixFamily τ l s b i (d:=d) (m:=m)) :
    SingletonPrefixHasNext τ l s b i (singletonPrefixGrow τ l s b i X):=by
  let a : Fin (X.2.1+1):=⟨i,by have h:=X.2.2.property.1;omega⟩
  refine ⟨a,rfl,?_⟩
  exact unifiedSingletonWord_singleton τ l s b a (X.1.1,(X.2.2.val,X.1.2))

noncomputable def singletonProfileSome (i : ℕ) (t : SingletonToken m)
    (X : SingletonProfileFamily τ l s b i (d:=d) (m:=m)) : SingletonProfileFamily τ l s b i (d:=d) (m:=m):=
  ⟨some t::X.1,X.2⟩

noncomputable def singletonProfileNone (i : ℕ)
    (X : SingletonProfileFamily τ l s b (i+1) (d:=d) (m:=m)) : SingletonProfileFamily τ l s b i (d:=d) (m:=m):=
  ⟨none::X.1,X.2⟩

 omit [Fintype I] in
 theorem singletonProfileFamilyWriter_some (i : ℕ) (t : SingletonToken m)
    (X : SingletonProfileFamily τ l s b i (d:=d) (m:=m)) :
    singletonProfileFamilyWriter τ l s b i (singletonProfileSome τ l s b i t X)=
      singletonPrefixGrow τ l s b i (t,singletonProfileFamilyWriter τ l s b i X):=by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Subtype.ext
  rfl

 omit [Fintype I] in
 theorem singletonProfileFamilyWriter_none (i : ℕ)
    (X : SingletonProfileFamily τ l s b (i+1) (d:=d) (m:=m)) :
    singletonProfileFamilyWriter τ l s b i (singletonProfileNone τ l s b i X)=
      singletonPrefixForget τ l s b i (singletonProfileFamilyWriter τ l s b (i+1) X):=rfl

 omit [Fintype I] in
 theorem singletonProfileFamilyWriter_none_noNext (i : ℕ)
    (xs : List (SingletonProfileToken m))
    (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i (none::xs))) :
    ¬SingletonPrefixHasNext τ l s b i (singletonProfileFamilyWriter τ l s b i ⟨none::xs,X⟩):=by
  rintro ⟨q,hq,hs⟩
  have hn:=singletonProfileWriter_none_nonsingleton τ l s b i xs X
  have hr : singletonProfileNextRow τ l b i (none::xs) (by simp)=.inr q.succ:=by
    apply congrArg Sum.inr
    apply Fin.ext
    change i+1=q.val+1
    rw [hq]
  apply hn
  rw [hr]
  exact hs
end Families
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `profile_equiv` -/

section

/-! The complete original-word singleton-strip codec. The actual reader
scans physical chronology: a true singleton consumes one independent
token, while a true non-singleton protects the next row. The measure
`length - protectedPrefix` decreases, and both full writer/reader laws
are proved. No raw reconstruction, kernel or count law is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}
section Codec
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

omit [Fintype I] in
private theorem singletonProfileFamilyWriter_injective_aux (xs : List (SingletonProfileToken m)) :
    ∀(i : ℕ) (X : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i xs))
      (Y : SingletonProfileFamily τ l s b i (d:=d) (m:=m)),
    singletonProfileFamilyWriter τ l s b i ⟨xs,X⟩=singletonProfileFamilyWriter τ l s b i Y → ⟨xs,X⟩=Y:=by
  induction xs with
  | nil=>
    rintro i X ⟨ys,Y⟩ h
    cases ys with
    | nil=>
      have hw:=congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      exact congrArg (fun Z : ReducedProperChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase i []) =>
        (⟨[],Z⟩ : SingletonProfileFamily τ l s b i)) (Subtype.ext hw)
    | cons y ys=>
      have hn:=congrArg Sigma.fst h
      change i=singletonProfileLength i (y::ys) at hn
      rw [singletonProfileLength_eq] at hn
      simp only [List.length_cons] at hn
      omega
  | cons x xs ih=>
    rintro i X ⟨ys,Y⟩ h
    cases ys with
    | nil=>
      have hn:=congrArg Sigma.fst h
      change singletonProfileLength i (x::xs)=i at hn
      rw [singletonProfileLength_eq] at hn
      simp only [List.length_cons] at hn
      omega
    | cons y ys=>
      cases x with
      | none=>
        cases y with
        | none=>
          change singletonProfileFamilyWriter τ l s b i (singletonProfileNone τ l s b i ⟨xs,X⟩)=
            singletonProfileFamilyWriter τ l s b i (singletonProfileNone τ l s b i ⟨ys,Y⟩) at h
          rw [singletonProfileFamilyWriter_none,singletonProfileFamilyWriter_none] at h
          have ht:=singletonPrefixForget_injective τ l s b i h
          exact congrArg (singletonProfileNone τ l s b i) (ih (i+1) X ⟨ys,Y⟩ ht)
        | some u=>
          have hN:=singletonProfileFamilyWriter_none_noNext τ l s b i xs X
          have hS : SingletonPrefixHasNext τ l s b i
              (singletonProfileFamilyWriter τ l s b i ⟨some u::ys,Y⟩):=by
            change SingletonPrefixHasNext τ l s b i
              (singletonProfileFamilyWriter τ l s b i (singletonProfileSome τ l s b i u ⟨ys,Y⟩))
            rw [singletonProfileFamilyWriter_some]
            exact singletonPrefixGrow_hasNext τ l s b i _
          exact False.elim (hN (h.symm ▸ hS))
      | some t=>
        cases y with
        | none=>
          have hN:=singletonProfileFamilyWriter_none_noNext τ l s b i ys Y
          have hS : SingletonPrefixHasNext τ l s b i
              (singletonProfileFamilyWriter τ l s b i ⟨some t::xs,X⟩):=by
            change SingletonPrefixHasNext τ l s b i
              (singletonProfileFamilyWriter τ l s b i (singletonProfileSome τ l s b i t ⟨xs,X⟩))
            rw [singletonProfileFamilyWriter_some]
            exact singletonPrefixGrow_hasNext τ l s b i _
          exact False.elim (hN (h ▸ hS))
        | some u=>
          change singletonProfileFamilyWriter τ l s b i (singletonProfileSome τ l s b i t ⟨xs,X⟩)=
            singletonProfileFamilyWriter τ l s b i (singletonProfileSome τ l s b i u ⟨ys,Y⟩) at h
          rw [singletonProfileFamilyWriter_some,singletonProfileFamilyWriter_some] at h
          have hr:=singletonPrefixGrow_injective τ l s b i h
          have ht:=congrArg Prod.fst hr
          have hw:=congrArg Prod.snd hr
          change t=u at ht
          subst u
          exact congrArg (singletonProfileSome τ l s b i t) (ih i X ⟨ys,Y⟩ hw)

 omit [Fintype I] in
 theorem singletonProfileFamilyWriter_injective (i : ℕ) :
    Function.Injective (singletonProfileFamilyWriter τ l s b i (d:=d) (m:=m)):=by
  rintro ⟨xs,X⟩ Y h
  exact singletonProfileFamilyWriter_injective_aux τ l s b xs i X Y h

omit [Fintype I] in
private theorem singletonProfileFamilyWriter_surjective_aux (k : ℕ) :
    ∀(i : ℕ) (Y : SingletonPrefixFamily τ l s b i (d:=d) (m:=m)),Y.1-i=k → ∃X,singletonProfileFamilyWriter τ l s b i X=Y:=by
  induction k with
  | zero=>
    rintro i ⟨N,Y⟩ h
    change N-i=0 at h
    have hN : N=i:=by have hi:=Y.property.1;omega
    subst N
    let X : ReducedProperChartWord τ l s b (d:=d) (m:=m) i:=
      ⟨Y.val,fun q=>Y.property.2 q q.isLt⟩
    refine ⟨⟨[],X⟩,?_⟩
    rfl
  | succ k ih=>
    rintro i ⟨N,Y⟩ h
    change N-i=k+1 at h
    have hi : i < N:=by have hi:=Y.property.1;omega
    cases N with
    | zero=>omega
    | succ N=>
      let a : Fin (N+1):=⟨i,hi⟩
      by_cases hs : StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
          (retainedAttachment τ l b) Y.val.1 (.inr a.succ)
      · let Z:=(unifiedSingletonEquiv τ l s b a).symm ⟨Y.val,hs⟩
        have hZ : unifiedSingletonWord τ l s b a Z=Y.val:=
          congrArg Subtype.val ((unifiedSingletonEquiv τ l s b a).apply_symm_apply ⟨Y.val,hs⟩)
        have hp : SingletonProtectedPrefix τ l s b i Z.2.1:=by
          apply (unifiedSingletonWord_prefix_iff τ l s b a Z).mp
          rw [hZ]
          exact Y.property.2
        let L : SingletonPrefixFamily τ l s b i (d:=d) (m:=m):=
          ⟨N,⟨Z.2.1,by omega,hp⟩⟩
        have hL : L.1-i=k:=by change N-i=k;omega
        obtain ⟨X,hX⟩:=ih i L hL
        let t : SingletonToken m:=(Z.1,Z.2.2)
        have hg : singletonPrefixGrow τ l s b i (t,L)=⟨N+1,Y⟩:=by
          exact congrArg (fun V : {V : ProperChartWord τ l s b (N+1) d m //
            i ≤ N+1 ∧ SingletonProtectedPrefix τ l s b i V} =>
              (⟨N+1,V⟩ : SingletonPrefixFamily τ l s b i)) (Subtype.ext hZ)
        refine ⟨singletonProfileSome τ l s b i t X,?_⟩
        rw [singletonProfileFamilyWriter_some,hX]
        exact hg
      · have hp : SingletonProtectedPrefix τ l s b (i+1) Y.val:=by
          intro q hq
          by_cases hqi : q.val < i
          · exact Y.property.2 q hqi
          · have hqa : q=a:=Fin.ext (by change q.val=i;omega)
            subst q
            exact hs
        let L : SingletonPrefixFamily τ l s b (i+1) (d:=d) (m:=m):=
          ⟨N+1,⟨Y.val,by omega,hp⟩⟩
        have hL : L.1-(i+1)=k:=by change (N+1)-(i+1)=k;omega
        obtain ⟨X,hX⟩:=ih (i+1) L hL
        refine ⟨singletonProfileNone τ l s b i X,?_⟩
        rw [singletonProfileFamilyWriter_none,hX]
        rfl

 omit [Fintype I] in
 theorem singletonProfileFamilyWriter_surjective (i : ℕ) :
    Function.Surjective (singletonProfileFamilyWriter τ l s b i (d:=d) (m:=m)):=by
  intro Y
  exact singletonProfileFamilyWriter_surjective_aux τ l s b (Y.1-i) i Y rfl

noncomputable def singletonProfileEquiv (i : ℕ) :
    SingletonProfileFamily τ l s b i (d:=d) (m:=m)≃SingletonPrefixFamily τ l s b i (d:=d) (m:=m):=
  Equiv.ofBijective (singletonProfileFamilyWriter τ l s b i)
    ⟨singletonProfileFamilyWriter_injective τ l s b i,singletonProfileFamilyWriter_surjective τ l s b i⟩

noncomputable def singletonPrefixZeroEquiv : SingletonPrefixFamily τ l s b 0 (d:=d) (m:=m)≃
    (Σn : ℕ,ProperChartWord τ l s b n d m) where
  toFun X:=⟨X.1,X.2.val⟩
  invFun X:=⟨X.1,⟨X.2,Nat.zero_le _,by intro q h;omega⟩⟩
  left_inv X:=by rcases X with ⟨n,X⟩;rfl
  right_inv X:=by rcases X with ⟨n,X⟩;rfl

noncomputable def singletonCompleteStripEquiv :
    SingletonProfileFamily τ l s b 0 (d:=d) (m:=m)≃(Σn : ℕ,ProperChartWord τ l s b n d m):=
  (singletonProfileEquiv τ l s b 0).trans (singletonPrefixZeroEquiv τ l s b)

 omit [Fintype I] in
 theorem singletonCompleteStripEquiv_index (X : SingletonProfileFamily τ l s b 0 (d:=d) (m:=m)) :
    (singletonCompleteStripEquiv τ l s b X).1=X.1.length:=by
  change singletonProfileLength 0 X.1=X.1.length
  rw [singletonProfileLength_eq,Nat.zero_add]
end Codec
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
