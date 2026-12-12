import graph.offdiag.gram.two.trace_other_copy_singleton_transport

/-! INERT76, UNCOMPILED. COMPLETE actual one-held H1 Option codec.
The actual reader branches on generated physical singleton status, scanning
rows1..n INCLUDING last. Row0 is held. Lower length may be zero. There is
no framed domain, no sample injection, and no supplied count/decoder field.
Proof bodies below are instantiated copies of the checked chronological
reader/writer argument, using the actual H1 numerical primitive. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof
variable {n ell d m : ℕ}
private theorem oneHeldProtectedSlot_chart (u : Fin 4) :
    slotChart (ell:=ell) (Fin.last n) (protectedSourceSlot ell n u)=.inl ⟨(Fin.last n,u),0⟩ :=
  slotChart_protected _ u 0
private theorem oneHeldRightSlot_chart (z : GramWickSlot ell) :
    slotChart (ell:=ell) (Fin.last n) (nativeRightSlot ell n z)=.inr z := by
  rcases z with ⟨f,v⟩
  exact slotChart_copy1 _ f v

abbrev CurrentWord (ell n d m : ℕ) := OneHeldWord n ell d m
abbrev OneHeldSiteInput (ell : ℕ) {n d m : ℕ} := TerminalPrimitiveInput n ell d m

abbrev OneHeldProfileToken (m : ℕ):=Option (OneHeldToken m)

def oneHeldProfileBase : ℕ  →  List (OneHeldProfileToken m)  →  ℕ
  | i,[]=>i
  | i,none::xs=>oneHeldProfileBase (i+1) xs
  | i,some _::xs=>oneHeldProfileBase i xs

def oneHeldProfileLength : ℕ  →  List (OneHeldProfileToken m)  →  ℕ
  | i,[]=>i
  | i,none::xs=>oneHeldProfileLength (i+1) xs
  | i,some _::xs=>oneHeldProfileLength i xs+1

theorem oneHeldProfileLength_eq (i : ℕ) (xs : List (OneHeldProfileToken m)) :
    oneHeldProfileLength i xs=i+xs.length:=by
  induction xs generalizing i with
  | nil=>rfl
  | cons x xs ih=>
    cases x with
    | none=>simpa only [oneHeldProfileLength,List.length_cons] using (ih (i+1)).trans (by omega)
    | some x=>rw [oneHeldProfileLength,ih,List.length_cons];omega

theorem oneHeldProfileBase_ge (i : ℕ) (xs : List (OneHeldProfileToken m)) :
    i  ≤  oneHeldProfileBase i xs:=by
  induction xs generalizing i with
  | nil=>exact Nat.le_refl i
  | cons x xs ih=>cases x with
    | none=>exact Nat.le_trans (show i  ≤  i+1 by omega) (ih (i+1))
    | some x=>exact ih i

theorem oneHeldProfileLength_ge (i : ℕ) (xs : List (OneHeldProfileToken m)) :
    i  ≤  oneHeldProfileLength i xs:=by rw [oneHeldProfileLength_eq];omega


def OneHeldNoLaterSingleton {n : ℕ} (X : CurrentWord ell n d m) : Prop:=
  ∀q : Fin n,¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
    (retainedAttachment ell) X.1 (.inr q.succ)

abbrev ReducedOneHeldWord (n : ℕ):={X : CurrentWord ell n d m //OneHeldNoLaterSingleton (ell:=ell) X}

def OneHeldProtectedPrefix {n : ℕ} (i : ℕ) (X : CurrentWord ell n d m) : Prop:=
  ∀q : Fin n,q.val < i  →  ¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
    (retainedAttachment ell) X.1 (.inr q.succ)

noncomputable def oneHeldProfileWriter :
    (i : ℕ)  →  (xs : List (OneHeldProfileToken m))  →  ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs)  →  CurrentWord ell (oneHeldProfileLength i xs) d m
  | _,[],X=>X.val
  | i,none::xs,X=>oneHeldProfileWriter (i+1) xs X
  | i,some t::xs,X=>oneHeldSiteWord
      (⟨i,by have h:=oneHeldProfileLength_ge i xs;omega⟩ : Fin (oneHeldProfileLength i xs+1))
      (t.1,(oneHeldProfileWriter i xs X,t.2))

theorem oneHeldProfileWriter_prefix (i : ℕ) (xs : List (OneHeldProfileToken m)) :
    ∀X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs),
    OneHeldProtectedPrefix (ell:=ell) i (oneHeldProfileWriter i xs X):=by
  induction xs generalizing i with
  | nil=>intro X q hq;exact X.property q
  | cons t xs ih=>
    cases t with
    | none=>
      intro X q hq
      exact ih (i+1) X q (by omega)
    | some t=>
      intro X q hq hs
      let N:=oneHeldProfileLength i xs
      let a : Fin (N+1):=⟨i,by have h:=oneHeldProfileLength_ge i xs;omega⟩
      let Y:=oneHeldProfileWriter i xs X
      let Z : OneHeldSiteInput ell (n:=N) (d:=d) (m:=m):=(t.1,(Y,t.2))
      have hN : i  ≤  N:=oneHeldProfileLength_ge i xs
      let j : Fin N:=⟨q.val,by omega⟩
      have hr : oneHeldRetainedRow (ell:=ell) a (.inr j.succ)=.inr q.succ:=by
        apply congrArg Sum.inr
        apply Fin.ext
        change (if i < q.val+1 then (q.val+1)+1 else q.val+1)=q.val+1
        rw [ite_eq_right (by omega)]
      have hu : StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
          (retainedAttachment ell) (oneHeldSiteWord a Z).1
          (oneHeldRetainedRow (ell:=ell) a (.inr j.succ)):=by
        rw [hr]
        exact hs
      have hl:=(oneHeldSiteWord_old_singleton_iff a Z (.inr j.succ)).mp hu
      exact ih i X j (by change q.val < i;exact hq) hl

noncomputable def oneHeldProfileNextRow (i : ℕ) (xs : List (OneHeldProfileToken m)) (hne : xs ≠ []) :
    StationaryGramSource.PhysicalRow (RetainedRow ell) (oneHeldProfileLength i xs):=
  .inr ⟨i+1,by
    have hL:=oneHeldProfileLength_eq i xs
    have hx : 0 < xs.length := by
      cases xs with
      | nil => exact False.elim (hne rfl)
      | cons x xs => simp
    omega⟩

theorem oneHeldProfileWriter_some_singleton (i : ℕ) (t : OneHeldToken m)
    (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i (some t::xs))) :
    StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell)
      (oneHeldProfileWriter i (some t::xs) X).1
      (oneHeldProfileNextRow i (some t::xs) (by simp)):=by
  let a : Fin (oneHeldProfileLength i xs+1):=⟨i,by have h:=oneHeldProfileLength_ge i xs;omega⟩
  have hr : oneHeldProfileNextRow (ell:=ell) i (some t::xs) (by simp)=oneHeldSiteRow (ell:=ell) a:=by
    apply congrArg Sum.inr
    apply Fin.ext
    rfl
  rw [hr]
  exact oneHeldSiteWord_singleton a (t.1,(oneHeldProfileWriter i xs X,t.2))

theorem oneHeldProfileWriter_none_nonsingleton (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i (none::xs))) :
    ¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell)
      (oneHeldProfileWriter i (none::xs) X).1
      (oneHeldProfileNextRow i (none::xs) (by simp)):=by
  let q : Fin (oneHeldProfileLength (i+1) xs):=⟨i,by
    have h:=oneHeldProfileLength_ge (i+1) xs;omega⟩
  have hr : oneHeldProfileNextRow (ell:=ell) i (none::xs) (by simp)=.inr q.succ:=by
    apply congrArg Sum.inr
    apply Fin.ext
    rfl
  rw [hr]
  exact oneHeldProfileWriter_prefix (i+1) xs X q (by change i < i+1;omega)


abbrev OneHeldPrefixFamily (i : ℕ):=
  Σn : ℕ,{X : CurrentWord ell n d m //i  ≤  n ∧OneHeldProtectedPrefix (ell:=ell) i X}

abbrev OneHeldProfileFamily (i : ℕ):=
  Σxs : List (OneHeldProfileToken m),ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs)

noncomputable def oneHeldProfileFamilyWriter (i : ℕ)
    (X : OneHeldProfileFamily (ell:=ell) i (d:=d) (m:=m)) : OneHeldPrefixFamily (ell:=ell) i (d:=d) (m:=m):=
  ⟨oneHeldProfileLength i X.1,⟨oneHeldProfileWriter i X.1 X.2,
    oneHeldProfileLength_ge i X.1,oneHeldProfileWriter_prefix i X.1 X.2⟩⟩

theorem oneHeldSiteWord_prefix_iff {n : ℕ} (a : Fin (n+1))
    (X : OneHeldSiteInput ell (n:=n) (d:=d) (m:=m)) :
    OneHeldProtectedPrefix (ell:=ell) a.val (oneHeldSiteWord a X) ↔ 
      OneHeldProtectedPrefix (ell:=ell) a.val X.2.1:=by
  constructor
  · intro h q hq hs
    have hr : oneHeldRetainedRow (ell:=ell) a (.inr q.succ)=.inr q.castSucc.succ:=by
      apply congrArg Sum.inr
      apply Fin.ext
      change (if a.val < q.val+1 then q.val+1+1 else q.val+1)=q.val+1
      rw [ite_eq_right (by omega)]
    have hu:=(oneHeldSiteWord_old_singleton_iff a X (.inr q.succ)).mpr hs
    rw [hr] at hu
    exact h q.castSucc hq hu
  · intro h q hq hs
    have ha : a.val  ≤  n:=by have h:=a.isLt;omega
    let j : Fin n:=⟨q.val,by omega⟩
    have hr : oneHeldRetainedRow (ell:=ell) a (.inr j.succ)=.inr q.succ:=by
      apply congrArg Sum.inr
      apply Fin.ext
      change (if a.val < q.val+1 then q.val+1+1 else q.val+1)=q.val+1
      rw [ite_eq_right (by omega)]
    have hu : StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
        (retainedAttachment ell) (oneHeldSiteWord a X).1
        (oneHeldRetainedRow (ell:=ell) a (.inr j.succ)):=by rw [hr];exact hs
    exact h j hq ((oneHeldSiteWord_old_singleton_iff a X _).mp hu)

noncomputable def oneHeldPrefixGrow (i : ℕ)
    (X : OneHeldToken m×OneHeldPrefixFamily (ell:=ell) i (d:=d) (m:=m)) :
    OneHeldPrefixFamily (ell:=ell) i (d:=d) (m:=m):=by
  let a : Fin (X.2.1+1):=⟨i,by have h:=X.2.2.property.1;omega⟩
  let Z : OneHeldSiteInput ell (n:=X.2.1) (d:=d) (m:=m):=(X.1.1,(X.2.2.val,X.1.2))
  exact ⟨X.2.1+1,⟨oneHeldSiteWord a Z,by have h:=X.2.2.property.1;omega,
    (oneHeldSiteWord_prefix_iff a Z).mpr X.2.2.property.2⟩⟩

theorem oneHeldPrefixGrow_injective (i : ℕ) :
    Function.Injective (oneHeldPrefixGrow (ell:=ell) i (d:=d) (m:=m)):=by
  rintro ⟨t,⟨n,X⟩⟩ ⟨u,⟨N,Y⟩⟩ h
  have hn:=congrArg Sigma.fst h
  change n+1=N+1 at hn
  have hn' : n=N:=by omega
  subst N
  have hw:=congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  let a : Fin (n+1):=⟨i,by have h:=X.property.1;omega⟩
  change oneHeldSiteWord a (t.1,(X.val,t.2))=
    oneHeldSiteWord a (u.1,(Y.val,u.2)) at hw
  have he:=oneHeldSiteWord_injective a hw
  have hπ:=congrArg Prod.fst he
  have hv:=congrArg (fun Z : OneHeldSiteInput ell (n:=n) (d:=d) (m:=m)=>Z.2.2) he
  have hX:=congrArg (fun Z : OneHeldSiteInput ell (n:=n) (d:=d) (m:=m)=>Z.2.1) he
  apply Prod.ext (Prod.ext hπ hv)
  change (⟨n,X⟩ : OneHeldPrefixFamily (ell:=ell) i)=⟨n,Y⟩
  exact congrArg (fun Z : {V : CurrentWord ell n d m // i  ≤  n ∧ OneHeldProtectedPrefix (ell:=ell) i V} =>
    (⟨n,Z⟩ : OneHeldPrefixFamily (ell:=ell) i)) (Subtype.ext hX)

noncomputable def oneHeldPrefixForget (i : ℕ)
    (X : OneHeldPrefixFamily (ell:=ell) (i+1) (d:=d) (m:=m)) :
    OneHeldPrefixFamily (ell:=ell) i (d:=d) (m:=m):=
  ⟨X.1,⟨X.2.val,Nat.le_trans (by omega) X.2.property.1,
    fun q hq=>X.2.property.2 q (by omega)⟩⟩

theorem oneHeldPrefixForget_injective (i : ℕ) :
    Function.Injective (oneHeldPrefixForget (ell:=ell) i (d:=d) (m:=m)):=by
  rintro ⟨n,X⟩ ⟨N,Y⟩ h
  have hn:=congrArg Sigma.fst h
  change n=N at hn
  subst N
  have hx:=congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  exact congrArg (fun Z : {V : CurrentWord ell n d m // i+1  ≤  n ∧ OneHeldProtectedPrefix (ell:=ell) (i+1) V} =>
    (⟨n,Z⟩ : OneHeldPrefixFamily (ell:=ell) (i+1))) (Subtype.ext hx)

def OneHeldPrefixHasNext (i : ℕ) (X : OneHeldPrefixFamily (ell:=ell) i (d:=d) (m:=m)) : Prop:=
  ∃q : Fin X.1,q.val=i ∧StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
    (retainedAttachment ell) X.2.val.1 (.inr q.succ)

theorem oneHeldPrefixGrow_hasNext (i : ℕ)
    (X : OneHeldToken m×OneHeldPrefixFamily (ell:=ell) i (d:=d) (m:=m)) :
    OneHeldPrefixHasNext i (oneHeldPrefixGrow i X):=by
  let a : Fin (X.2.1+1):=⟨i,by have h:=X.2.2.property.1;omega⟩
  refine ⟨a,rfl,?_⟩
  exact oneHeldSiteWord_singleton a (X.1.1,(X.2.2.val,X.1.2))

noncomputable def oneHeldProfileSome (i : ℕ) (t : OneHeldToken m)
    (X : OneHeldProfileFamily (ell:=ell) i (d:=d) (m:=m)) : OneHeldProfileFamily (ell:=ell) i (d:=d) (m:=m):=
  ⟨some t::X.1,X.2⟩

noncomputable def oneHeldProfileNone (i : ℕ)
    (X : OneHeldProfileFamily (ell:=ell) (i+1) (d:=d) (m:=m)) : OneHeldProfileFamily (ell:=ell) i (d:=d) (m:=m):=
  ⟨none::X.1,X.2⟩

theorem oneHeldProfileFamilyWriter_some (i : ℕ) (t : OneHeldToken m)
    (X : OneHeldProfileFamily (ell:=ell) i (d:=d) (m:=m)) :
    oneHeldProfileFamilyWriter i (oneHeldProfileSome i t X)=
      oneHeldPrefixGrow i (t,oneHeldProfileFamilyWriter i X):=by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Subtype.ext
  rfl

theorem oneHeldProfileFamilyWriter_none (i : ℕ)
    (X : OneHeldProfileFamily (ell:=ell) (i+1) (d:=d) (m:=m)) :
    oneHeldProfileFamilyWriter i (oneHeldProfileNone i X)=
      oneHeldPrefixForget i (oneHeldProfileFamilyWriter (i+1) X):=rfl

theorem oneHeldProfileFamilyWriter_none_noNext (i : ℕ)
    (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i (none::xs))) :
    ¬OneHeldPrefixHasNext i (oneHeldProfileFamilyWriter i ⟨none::xs,X⟩):=by
  rintro ⟨q,hq,hs⟩
  have hn:=oneHeldProfileWriter_none_nonsingleton i xs X
  have hr : oneHeldProfileNextRow (ell:=ell) i (none::xs) (by simp)=.inr q.succ:=by
    apply congrArg Sum.inr
    apply Fin.ext
    change i+1=q.val+1
    rw [hq]
  apply hn
  rw [hr]
  exact hs


private theorem oneHeldProfileFamilyWriter_injective_aux (xs : List (OneHeldProfileToken m)) :
    ∀(i : ℕ) (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs))
      (Y : OneHeldProfileFamily (ell:=ell) i (d:=d) (m:=m)),
    oneHeldProfileFamilyWriter i ⟨xs,X⟩=oneHeldProfileFamilyWriter i Y  →  ⟨xs,X⟩=Y:=by
  induction xs with
  | nil=>
    rintro i X ⟨ys,Y⟩ h
    cases ys with
    | nil=>
      have hw:=congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      exact congrArg (fun Z : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i []) =>
        (⟨[],Z⟩ : OneHeldProfileFamily (ell:=ell) i)) (Subtype.ext hw)
    | cons y ys=>
      have hn:=congrArg Sigma.fst h
      change i=oneHeldProfileLength i (y::ys) at hn
      rw [oneHeldProfileLength_eq] at hn
      simp only [List.length_cons] at hn
      omega
  | cons x xs ih=>
    rintro i X ⟨ys,Y⟩ h
    cases ys with
    | nil=>
      have hn:=congrArg Sigma.fst h
      change oneHeldProfileLength i (x::xs)=i at hn
      rw [oneHeldProfileLength_eq] at hn
      simp only [List.length_cons] at hn
      omega
    | cons y ys=>
      cases x with
      | none=>
        cases y with
        | none=>
          change oneHeldProfileFamilyWriter i (oneHeldProfileNone i ⟨xs,X⟩)=
            oneHeldProfileFamilyWriter i (oneHeldProfileNone i ⟨ys,Y⟩) at h
          rw [oneHeldProfileFamilyWriter_none,oneHeldProfileFamilyWriter_none] at h
          have ht:=oneHeldPrefixForget_injective i h
          exact congrArg (oneHeldProfileNone i) (ih (i+1) X ⟨ys,Y⟩ ht)
        | some u=>
          have hN:=oneHeldProfileFamilyWriter_none_noNext i xs X
          have hS : OneHeldPrefixHasNext i
              (oneHeldProfileFamilyWriter i ⟨some u::ys,Y⟩):=by
            change OneHeldPrefixHasNext i
              (oneHeldProfileFamilyWriter i (oneHeldProfileSome i u ⟨ys,Y⟩))
            rw [oneHeldProfileFamilyWriter_some]
            exact oneHeldPrefixGrow_hasNext i _
          exact False.elim (hN (h.symm ▸ hS))
      | some t=>
        cases y with
        | none=>
          have hN:=oneHeldProfileFamilyWriter_none_noNext i ys Y
          have hS : OneHeldPrefixHasNext i
              (oneHeldProfileFamilyWriter i ⟨some t::xs,X⟩):=by
            change OneHeldPrefixHasNext i
              (oneHeldProfileFamilyWriter i (oneHeldProfileSome i t ⟨xs,X⟩))
            rw [oneHeldProfileFamilyWriter_some]
            exact oneHeldPrefixGrow_hasNext i _
          exact False.elim (hN (h ▸ hS))
        | some u=>
          change oneHeldProfileFamilyWriter i (oneHeldProfileSome i t ⟨xs,X⟩)=
            oneHeldProfileFamilyWriter i (oneHeldProfileSome i u ⟨ys,Y⟩) at h
          rw [oneHeldProfileFamilyWriter_some,oneHeldProfileFamilyWriter_some] at h
          have hr:=oneHeldPrefixGrow_injective i h
          have ht:=congrArg Prod.fst hr
          have hw:=congrArg Prod.snd hr
          change t=u at ht
          subst u
          exact congrArg (oneHeldProfileSome i t) (ih i X ⟨ys,Y⟩ hw)

theorem oneHeldProfileFamilyWriter_injective (i : ℕ) :
    Function.Injective (oneHeldProfileFamilyWriter (ell:=ell) i (d:=d) (m:=m)):=by
  rintro ⟨xs,X⟩ Y h
  exact oneHeldProfileFamilyWriter_injective_aux xs i X Y h

private theorem oneHeldProfileFamilyWriter_surjective_aux (k : ℕ) :
    ∀(i : ℕ) (Y : OneHeldPrefixFamily (ell:=ell) i (d:=d) (m:=m)),Y.1-i=k  →  ∃X,oneHeldProfileFamilyWriter i X=Y:=by
  induction k with
  | zero=>
    rintro i ⟨N,Y⟩ h
    change N-i=0 at h
    have hN : N=i:=by have hi:=Y.property.1;omega
    subst N
    let X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) i:=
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
      by_cases hs : StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
          (retainedAttachment ell) Y.val.1 (.inr a.succ)
      · let Z:=(oneHeldSiteEquiv a).symm ⟨Y.val,hs⟩
        have hZ : oneHeldSiteWord a Z=Y.val:=
          congrArg Subtype.val ((oneHeldSiteEquiv a).apply_symm_apply ⟨Y.val,hs⟩)
        have hp : OneHeldProtectedPrefix (ell:=ell) i Z.2.1:=by
          apply (oneHeldSiteWord_prefix_iff a Z).mp
          rw [hZ]
          exact Y.property.2
        let L : OneHeldPrefixFamily (ell:=ell) i (d:=d) (m:=m):=
          ⟨N,⟨Z.2.1,by omega,hp⟩⟩
        have hL : L.1-i=k:=by change N-i=k;omega
        obtain ⟨X,hX⟩:=ih i L hL
        let t : OneHeldToken m:=(Z.1,Z.2.2)
        have hg : oneHeldPrefixGrow i (t,L)=⟨N+1,Y⟩:=by
          exact congrArg (fun V : {V : CurrentWord ell (N+1) d m //
            i  ≤  N+1 ∧ OneHeldProtectedPrefix (ell:=ell) i V} =>
              (⟨N+1,V⟩ : OneHeldPrefixFamily (ell:=ell) i)) (Subtype.ext hZ)
        refine ⟨oneHeldProfileSome i t X,?_⟩
        rw [oneHeldProfileFamilyWriter_some,hX]
        exact hg
      · have hp : OneHeldProtectedPrefix (ell:=ell) (i+1) Y.val:=by
          intro q hq
          by_cases hqi : q.val < i
          · exact Y.property.2 q hqi
          · have hqa : q=a:=Fin.ext (by change q.val=i;omega)
            subst q
            exact hs
        let L : OneHeldPrefixFamily (ell:=ell) (i+1) (d:=d) (m:=m):=
          ⟨N+1,⟨Y.val,by omega,hp⟩⟩
        have hL : L.1-(i+1)=k:=by change (N+1)-(i+1)=k;omega
        obtain ⟨X,hX⟩:=ih (i+1) L hL
        refine ⟨oneHeldProfileNone i X,?_⟩
        rw [oneHeldProfileFamilyWriter_none,hX]
        rfl

theorem oneHeldProfileFamilyWriter_surjective (i : ℕ) :
    Function.Surjective (oneHeldProfileFamilyWriter (ell:=ell) i (d:=d) (m:=m)):=by
  intro Y
  exact oneHeldProfileFamilyWriter_surjective_aux (Y.1-i) i Y rfl

noncomputable def oneHeldProfileEquiv (i : ℕ) :
    OneHeldProfileFamily (ell:=ell) i (d:=d) (m:=m)≃OneHeldPrefixFamily (ell:=ell) i (d:=d) (m:=m):=
  Equiv.ofBijective (oneHeldProfileFamilyWriter i)
    ⟨oneHeldProfileFamilyWriter_injective i,oneHeldProfileFamilyWriter_surjective i⟩

noncomputable def oneHeldPrefixZeroEquiv : OneHeldPrefixFamily (ell:=ell) 0 (d:=d) (m:=m)≃
    (Σn : ℕ,CurrentWord ell n d m) where
  toFun X:=⟨X.1,X.2.val⟩
  invFun X:=⟨X.1,⟨X.2,Nat.zero_le _,by intro q h;omega⟩⟩
  left_inv X:=by rcases X with ⟨n,X⟩;rfl
  right_inv X:=by rcases X with ⟨n,X⟩;rfl

noncomputable def oneHeldCompleteStripEquiv :
    OneHeldProfileFamily (ell:=ell) 0 (d:=d) (m:=m)≃(Σn : ℕ,CurrentWord ell n d m):=
  (oneHeldProfileEquiv 0).trans (oneHeldPrefixZeroEquiv)

theorem oneHeldCompleteStripEquiv_index (X : OneHeldProfileFamily (ell:=ell) 0 (d:=d) (m:=m)) :
    (oneHeldCompleteStripEquiv X).1=X.1.length:=by
  change oneHeldProfileLength 0 X.1=X.1.length
  rw [oneHeldProfileLength_eq,Nat.zero_add]


/-- Exact residual length, including the zero residual path. -/
def oneHeldNoneCount : List (OneHeldProfileToken m) → ℕ
  | []=>0
  | none::xs=>oneHeldNoneCount xs+1
  | some _::xs=>oneHeldNoneCount xs

def oneHeldSomeCount : List (OneHeldProfileToken m) → ℕ
  | []=>0
  | none::xs=>oneHeldSomeCount xs
  | some _::xs=>oneHeldSomeCount xs+1

theorem oneHeldProfileBase_eq (i : ℕ) (xs : List (OneHeldProfileToken m)) :
    oneHeldProfileBase i xs=i+oneHeldNoneCount xs := by
  induction xs generalizing i with
  | nil=>rfl
  | cons x xs ih=>cases x with
    | none=>rw [oneHeldProfileBase,ih,oneHeldNoneCount];omega
    | some x=>exact ih i

theorem oneHeldProfile_counts (xs : List (OneHeldProfileToken m)) :
    oneHeldNoneCount xs+oneHeldSomeCount xs=xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases x <;> simp only [oneHeldNoneCount,oneHeldSomeCount,List.length_cons] <;> omega

theorem oneHeldProfileWriter_noLeading_iff (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs)) :
    OneHeldNoLeading (oneHeldProfileWriter i xs X) ↔ OneHeldNoLeading X.val := by
  induction xs generalizing i with
  | nil=>rfl
  | cons x xs ih=>cases x with
    | none=>exact ih (i+1) X
    | some x=>exact (oneHeldSiteWord_noLeading_iff _ _).trans (ih i X)

theorem oneHeldProfileWriter_anchor_iff (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs))
    (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    heldAnchor (oneHeldProfileWriter i xs X) u z ↔ heldAnchor X.val u z := by
  induction xs generalizing i with
  | nil=>rfl
  | cons x xs ih=>cases x with
    | none=>exact ih (i+1) X
    | some x=>exact (oneHeldSiteWord_anchor_iff _ _ u hu z).trans (ih i X)

/-- This gate contains the actual fixed crossing mate, not merely A>0.
Consequently the held original root cannot disappear during the codec. -/
def OneHeldGate {n : ℕ} (u : Fin 4) (z : GramWickSlot ell) (W : OneHeldWord n ell d m) : Prop :=
  heldAnchor W u z ∧OneHeldNoLeading W

theorem oneHeldProfileWriter_gate_iff (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs))
    (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    OneHeldGate u z (oneHeldProfileWriter i xs X) ↔ OneHeldGate u z X.val :=
  and_congr (oneHeldProfileWriter_anchor_iff i xs X u hu z) (oneHeldProfileWriter_noLeading_iff i xs X)

/-- The FULL actual first-root-held H1 strip family, with both its true
crossing mate and true numerical NoLeading predicate retained. No hrows
premise occurs on either side. N=0 is included, with empty token list. -/
noncomputable def oneHeldGatedCompleteStripEquiv (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    {X : OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //OneHeldGate u z X.2.val}≃
      {Y : (Σn : ℕ,OneHeldWord n ell d m) //OneHeldGate u z Y.2} :=
  oneHeldCompleteStripEquiv.subtypeEquiv (fun X=>
    (oneHeldProfileWriter_gate_iff 0 X.1 X.2 u hu z).symm)

/-- The held row has a genuine external ORIGINAL sample mate. This
requires no injectivity of numerical sample labels and holds at n=0. -/
theorem heldAnchor_root_not_singleton (W : OneHeldWord n ell d m) (u : Fin 4)
    (hu : 2  ≤  u.val) (z : GramWickSlot ell) (h : heldAnchor W u z) :
    ¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell) W.1
      (.inr (0 : Fin (n+1))) := by
  intro hs
  have hr:=StationaryGramSource.rowSetoid_mate (retainedDegree ell) (retainedAttachment ell) n W.1
    (protectedSourceSlot ell n u)
  change W.1.val (protectedSourceSlot ell n u)=nativeRightSlot ell n z at h
  rw [h] at hr
  change (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n W.1).r
    (.inl (gramFactorSample z.1))
    (.inr (StationaryGramSource.endpoint n (if u.val < 2 then 1 else 0))) at hr
  rw [ite_eq_right (by omega)] at hr
  change (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n W.1).r
    (.inl (gramFactorSample z.1)) (.inr (0 : Fin (n+1))) at hr
  have hc:=hs _ hr
  cases hc

/-- At the returned residual EVERY selected-copy physical row is
nonsingleton. Other-copy rows remain an explicit later iteration. -/
theorem reducedOneHeld_selected_rows (W : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) n)
    (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) (h : heldAnchor W.val u z)
    (q : Fin (n+1)) :
    ¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell) (retainedAttachment ell) W.val.1 (.inr q) := by
  refine Fin.cases ?_ (fun a=>?_) q
  · exact heldAnchor_root_not_singleton W.val u hu z h
  · exact W.property a

theorem oneHeldToken_card : Fintype.card (OneHeldToken m)=2*m := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  norm_num

/-- Exact orientation-and-sample token mass. The same original Gaussian
normalizer loses two inverse powers of d per erased edge. d=0 is allowed
as an algebraic equality; actual nonempty proper label fibers imply d>0. -/
theorem oneHeldToken_normalized_mass (d m : ℕ) :
    (Fintype.card (OneHeldToken m) : ℝ)*(d : ℝ)⁻¹^2=2*(m : ℝ)/(d : ℝ)^2 := by
  rw [oneHeldToken_card]
  push_cast
  rw [div_eq_mul_inv,inv_pow]

theorem oneHeld_full_gaussian_normalizer (a c ell d : ℕ) :
    (d : ℝ)⁻¹^(2*(a+c+1+ell))=
      (d : ℝ)⁻¹^(2*(a+1+ell))*((d : ℝ)⁻¹^2)^c := by
  have he : 2*(a+c+1+ell)=2*(a+1+ell)+2*c := by omega
  rw [he,pow_add]
  exact congrArg (fun x : ℝ=>(d : ℝ)⁻¹^(2*(a+1+ell))*x) (pow_mul ((d : ℝ)⁻¹) 2 c)



theorem oneHeldProfileWriter_other_noLeading_iff (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs)) (hEll : 0 < ell) :
    OneHeldOtherCyclicNoLeading hEll (oneHeldProfileWriter i xs X) ↔ OneHeldOtherCyclicNoLeading hEll X.val := by
  induction xs generalizing i with
  | nil=>rfl
  | cons x xs ih=>cases x with
    | none=>exact ih (i+1) X
    | some x=>exact (oneHeldSiteWord_other_noLeading_iff _ _ hEll).trans (ih i X)


/-- Previously reduced rows of the opposite original copy are genuine
retained physical rows, not an assumed new State field. -/
def OneHeldOtherRowsReduced (W : OneHeldWord n ell d m) : Prop :=
  ∀r : Fin ell,¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
    (retainedAttachment ell) W.1 (.inl r)

theorem oneHeldSiteWord_other_rows_iff (i : Fin (n+1)) (X : TerminalPrimitiveInput n ell d m) :
    OneHeldOtherRowsReduced (oneHeldSiteWord i X) ↔ OneHeldOtherRowsReduced X.2.1 := by
  have hr (r : Fin ell) :
      StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
        (retainedAttachment ell) (oneHeldSiteWord i X).1 (.inl r) ↔ 
      StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
        (retainedAttachment ell) X.2.1.1 (.inl r) := by
    simpa only [oneHeldRetainedRow] using oneHeldSiteWord_old_singleton_iff i X (.inl r)
  exact forall_congr' (fun r=>not_congr (hr r))

theorem oneHeldProfileWriter_other_rows_iff (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs)) :
    OneHeldOtherRowsReduced (oneHeldProfileWriter i xs X) ↔ OneHeldOtherRowsReduced X.val := by
  induction xs generalizing i with
  | nil=>rfl
  | cons x xs ih=>cases x with
    | none=>exact ih (i+1) X
    | some t=>exact (oneHeldSiteWord_other_rows_iff _ _).trans (ih i X)

/-- The final two-copy row condition is DERIVED once the other-copy
iteration has already supplied its actual retained-row reduction. The
held row is handled by its original crossing mate, even at n=0. -/
theorem reducedOneHeld_all_rows
    (W : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) n)
    (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell)
    (ha : heldAnchor W.val u z) (ho : OneHeldOtherRowsReduced W.val) :
    ∀q : NativeRow n ell,¬StationaryGramSource.PhysicalRowSingleton (retainedDegree ell)
      (retainedAttachment ell) W.val.1 q := by
  intro q
  cases q with
  | inl r=>exact ho r
  | inr r=>exact reducedOneHeld_selected_rows W u hu z ha r

private theorem anchor_other_pos (z : GramWickSlot ell) : 0 < ell := by
  have h:=z.1.1.isLt
  omega

/-- Complete BOTH-copy original NoLeading domain. The first component
uses its SAME proper numeric certificate; the other uses actual cyclic
intervals in the unchanged opposite copy. -/
def OneHeldFullGate {n : ℕ} (u : Fin 4) (z : GramWickSlot ell) (W : OneHeldWord n ell d m) : Prop :=
  heldAnchor W u z ∧OneHeldNoLeading W ∧OneHeldOtherCyclicNoLeading (anchor_other_pos z) W

theorem oneHeldProfileWriter_full_gate_iff (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs))
    (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    OneHeldFullGate u z (oneHeldProfileWriter i xs X) ↔ OneHeldFullGate u z X.val :=
  and_congr (oneHeldProfileWriter_anchor_iff i xs X u hu z)
    (and_congr (oneHeldProfileWriter_noLeading_iff i xs X)
      (oneHeldProfileWriter_other_noLeading_iff i xs X (anchor_other_pos z)))

noncomputable def oneHeldGlobalCompleteStripEquiv (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    {X : OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //OneHeldFullGate u z X.2.val}≃
      {Y : (Σn : ℕ,OneHeldWord n ell d m) //OneHeldFullGate u z Y.2} :=
  oneHeldCompleteStripEquiv.subtypeEquiv (fun X=>
    (oneHeldProfileWriter_full_gate_iff 0 X.1 X.2 u hu z).symm)

/-- The native first-copy predicate is EXACTLY all original positive
cyclic intervals, under the actual held source mate. -/
theorem oneHeldNoLeading_iff_original_cyclic (W : OneHeldWord n ell d m)
    (u : Fin 4) (z : GramWickSlot ell) (h : heldAnchor W u z) :
    OneHeldNoLeading W ↔ CyclicNoLeading (Nat.zero_lt_succ n) (rawEquiv (Fin.last n) W.1) := by
  let L : NumericLabels (rawEquiv (Fin.last n) W.1) d m := (numericLabelsEquiv (Fin.last n) W.1).symm W.2
  have hm:=rawEquiv_mate (Fin.last n) W.1 (protectedSourceSlot ell n u)
  change W.1.val (protectedSourceSlot ell n u)=nativeRightSlot ell n z at h
  rw [oneHeldProtectedSlot_chart,h,oneHeldRightSlot_chart] at hm
  have hz : Crossing (rawEquiv (Fin.last n) W.1) (.inl ⟨(Fin.last n,u),0⟩) := by
    change copy ((rawEquiv (Fin.last n) W.1).val (.inl ⟨(Fin.last n,u),0⟩)) ≠ 0
    rw [hm]
    change (1 : Fin 2) ≠ 0
    decide
  exact (cyclicNoLeading_iff_actualProper (Fin.last n) W.1 L u hz).symm

/-- Thus the explicit gate is the literal original BOTH-trace predicate,
not a weaker raw deficit classifier replacing actual admissibility. -/
theorem oneHeldFullGate_iff_original (W : OneHeldWord n ell d m) (u : Fin 4) (z : GramWickSlot ell) :
    OneHeldFullGate u z W ↔ heldAnchor W u z ∧
      CyclicNoLeading (Nat.zero_lt_succ n) (rawEquiv (Fin.last n) W.1) ∧
      CyclicNoLeading (anchor_other_pos z) (rawSwap (rawEquiv (Fin.last n) W.1)) := by
  constructor
  · rintro ⟨ha,hn,ho⟩
    exact ⟨ha,(oneHeldNoLeading_iff_original_cyclic W u z ha).mp hn,ho⟩
  · rintro ⟨ha,hn,ho⟩
    exact ⟨ha,(oneHeldNoLeading_iff_original_cyclic W u z ha).mpr hn,ho⟩

private def sigmaWordFixedEquiv (N : ℕ) :
    {Y : (Σn : ℕ,OneHeldWord n ell d m) //Y.1=N}≃OneHeldWord N ell d m where
  toFun Y:=Y.property ▸ Y.val.2
  invFun W:=⟨⟨N,W⟩,rfl⟩
  left_inv Y:=by rcases Y with ⟨⟨n,W⟩,h⟩;dsimp only at h;subst n;rfl
  right_inv W:=rfl

/-- Exact fixed original path length. The token vector has length N,
and the residual length is literally its number of none entries. -/
noncomputable def oneHeldFixedStripEquiv (N : ℕ) :
    {X : OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //X.1.length=N}≃OneHeldWord N ell d m :=
  (oneHeldCompleteStripEquiv.subtypeEquiv (fun X=>by rw [oneHeldCompleteStripEquiv_index])).trans
    (sigmaWordFixedEquiv N)

theorem oneHeldFixedStripEquiv_full_gate_iff (N : ℕ)
    (X : {X : OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //X.1.length=N})
    (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    OneHeldFullGate u z (oneHeldFixedStripEquiv N X) ↔ OneHeldFullGate u z X.val.2.val := by
  have hL : oneHeldProfileLength 0 X.val.1=N :=
    (oneHeldProfileLength_eq 0 X.val.1).trans (by simpa only [Nat.zero_add] using X.property)
  change OneHeldFullGate u z (hL ▸ oneHeldProfileWriter 0 X.val.1 X.val.2) ↔ _
  have hcast {a b : ℕ} (h : a=b) (W : OneHeldWord a ell d m) :
      OneHeldFullGate u z (h ▸ W) ↔ OneHeldFullGate u z W := by
    cases h
    rfl
  exact (hcast hL _).trans (oneHeldProfileWriter_full_gate_iff 0 X.val.1 X.val.2 u hu z)

private def fixedGateFlattenEquiv (N : ℕ) (u : Fin 4) (z : GramWickSlot ell) :
    {X : {X : OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //X.1.length=N} //
      OneHeldFullGate u z X.val.2.val}≃
    {X : OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //X.1.length=N ∧OneHeldFullGate u z X.2.val} where
  toFun X:=⟨X.val.val,X.val.property,X.property⟩
  invFun X:=⟨⟨X.val,X.property.1⟩,X.property.2⟩
  left_inv X:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv X:=by apply Subtype.ext;rfl

/-- Full fixed-length actual-family equivalence, including n=0 and
ALL original proper labels, both true NoLeading gates and the held mate. -/
noncomputable def oneHeldFixedGlobalStripEquiv (N : ℕ) (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    {X : OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //X.1.length=N ∧OneHeldFullGate u z X.2.val}≃
      {W : OneHeldWord N ell d m //OneHeldFullGate u z W} :=
  (fixedGateFlattenEquiv N u z).symm.trans
    ((oneHeldFixedStripEquiv N).subtypeEquiv (fun X=>
      (oneHeldFixedStripEquiv_full_gate_iff N X u hu z).symm))



/-- A counts ORIGINAL copy-0 slots whose mates lie in copy1. It is not
replaced by a guessed terminal or skeleton count. -/
noncomputable def oneHeldCrossingCount (W : OneHeldWord n ell d m) : ℕ :=
  leftCrossingCount (rawEquiv (Fin.last n) W.1)

theorem oneHeldSiteWord_crossingCount (i : Fin (n+1)) (X : TerminalPrimitiveInput n ell d m) :
    oneHeldCrossingCount (oneHeldSiteWord i X)=oneHeldCrossingCount X.2.1 := by
  unfold oneHeldCrossingCount
  rw [oneHeldSiteWord_raw]
  by_cases hi : i.val < n
  · simp only [nativeSiteRawInsert,dite_eq_left hi]
    exact singleton_leftCrossingCount (⟨i.val,hi⟩ : Fin n) X.1 X.2.1.1
      (Fin.last n) (Fin.last (n+1))
  · simp only [nativeSiteRawInsert,dite_eq_right hi]
    exact terminal_leftCrossingCount X.1 X.2.1.1 (Fin.last n) (Fin.last (n+1))

theorem oneHeldProfileWriter_crossingCount (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs)) :
    oneHeldCrossingCount (oneHeldProfileWriter i xs X)=oneHeldCrossingCount X.val := by
  induction xs generalizing i with
  | nil=>rfl
  | cons x xs ih=>cases x with
    | none=>exact ih (i+1) X
    | some t=>exact (oneHeldSiteWord_crossingCount _ _).trans (ih i X)

/-- The ACTUAL held source mate gives a nonempty original crossing
fiber, including the zero-length native path. Thus the reciprocal
integral exponent never uses a fictitious zero terminal count. -/
theorem heldAnchor_crossingCount_pos (W : OneHeldWord n ell d m)
    (u : Fin 4) (z : GramWickSlot ell) (h : heldAnchor W u z) :
    0 < oneHeldCrossingCount W := by
  apply (leftCrossingCount_pos_iff _).mpr
  refine ⟨⟨⟨(Fin.last n,u),0⟩,(mem_leftCrossingSlots _ _).mpr ?_⟩⟩
  have hm:=rawEquiv_mate (Fin.last n) W.1 (protectedSourceSlot ell n u)
  change W.1.val (protectedSourceSlot ell n u)=nativeRightSlot ell n z at h
  rw [oneHeldProtectedSlot_chart,h,oneHeldRightSlot_chart] at hm
  change copy ((rawEquiv (Fin.last n) W.1).val (.inl ⟨(Fin.last n,u),0⟩))=1
  rw [hm]
  rfl

theorem oneHeldProfileWriter_reciprocal (i : ℕ) (xs : List (OneHeldProfileToken m))
    (X : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase i xs)) :
    (oneHeldCrossingCount (oneHeldProfileWriter i xs X) : ℝ)⁻¹=
      (oneHeldCrossingCount X.val : ℝ)⁻¹ :=
  congrArg (fun a : ℕ=>(a : ℝ)⁻¹) (oneHeldProfileWriter_crossingCount i xs X)


noncomputable local instance oneHeldWordFiniteEnumeration (n ell d m : ℕ) :
    Fintype (OneHeldWord n ell d m) := Fintype.ofFinite _

private theorem oneHeld_sum_fintype_transport {X Y : Type*}
    {FX GX : Fintype X} {FY GY : Fintype Y} (f : X→ℝ) (g : Y→ℝ)
    (h : (∑x∈@Finset.univ X FX,f x)=∑y∈@Finset.univ Y FY,g y) :
    (∑x∈@Finset.univ X GX,f x)=∑y∈@Finset.univ Y GY,g y := by
  have hx : FX=GX := Subsingleton.elim _ _
  have hy : FY=GY := Subsingleton.elim _ _
  cases hx
  cases hy
  exact h

/-- Exact per-physical-singleton signed elimination. The kernel is evaluated
on the actual inverse reader's lower word; its true held mate and BOTH
original NoLeading selectors are transported, never dropped. The FULL
pi and free sample sum is performed before this equality. -/
theorem oneHeldSite_signed_normalized_mass (i : Fin (n+1)) (u : Fin 4) (hu : 2  ≤  u.val)
    (z : GramWickSlot ell) (K : OneHeldWord n ell d m → ℝ) :
    (∑U : OneHeldSiteOutput i (d:=d) (m:=m),
      if OneHeldFullGate u z U.val then K ((oneHeldSiteEquiv i).symm U).2.1 else 0)*
        (d : ℝ)⁻¹^(2*((n+1)+1+ell))=
    (2*(m : ℝ)/(d : ℝ)^2)*
      ((∑W : OneHeldWord n ell d m,if OneHeldFullGate u z W then K W else 0)*
        (d : ℝ)⁻¹^(2*(n+1+ell))) := by
  have hg (X : TerminalPrimitiveInput n ell d m) :
      OneHeldFullGate u z (oneHeldSiteWord i X) ↔ OneHeldFullGate u z X.2.1 := by
    exact and_congr (oneHeldSiteWord_anchor_iff i X u hu z)
      (and_congr (oneHeldSiteWord_noLeading_iff i X)
        (oneHeldSiteWord_other_noLeading_iff i X (anchor_other_pos z)))
  have he :
      (∑U : OneHeldSiteOutput i (d:=d) (m:=m),
        if OneHeldFullGate u z U.val then K ((oneHeldSiteEquiv i).symm U).2.1 else 0)=
      (2*(m : ℝ))*(∑W : OneHeldWord n ell d m,if OneHeldFullGate u z W then K W else 0) := by
    calc
      _=∑X : TerminalPrimitiveInput n ell d m,
          if OneHeldFullGate u z (oneHeldSiteWord i X) then K X.2.1 else 0 := by
        symm
        have h:=(oneHeldSiteEquiv i).sum_comp (fun U : OneHeldSiteOutput i (d:=d) (m:=m)=>
          if OneHeldFullGate u z U.val then K ((oneHeldSiteEquiv i).symm U).2.1 else 0)
        simp only [Equiv.symm_apply_apply] at h
        exact oneHeld_sum_fintype_transport _ _ h
      _=∑X : TerminalPrimitiveInput n ell d m,
          if OneHeldFullGate u z X.2.1 then K X.2.1 else 0 := by
        apply Finset.sum_congr rfl
        intro X _
        by_cases hX : OneHeldFullGate u z X.2.1
        · rw [ite_eq_left ((hg X).mpr hX),ite_eq_left hX]
        · rw [ite_eq_right (fun hU=>hX ((hg X).mp hU)),ite_eq_right hX]
      _=_ := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,
          Fintype.card_perm,Finset.mul_sum]
        norm_num
        ring_nf
  rw [he]
  have hn : (d : ℝ)⁻¹^(2*((n+1)+1+ell))=
      (d : ℝ)⁻¹^(2*(n+1+ell))*(d : ℝ)⁻¹^2 := by
    simpa only [Nat.add_comm n 1,pow_one] using oneHeld_full_gaussian_normalizer n 1 ell d
  rw [hn,div_eq_mul_inv,inv_pow]
  ring


end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
