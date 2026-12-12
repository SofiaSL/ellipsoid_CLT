import graph.offdiag.schur.endpoint.singleton

/-! Complete protected strict-interior singleton codec.
All word values are complete actual numerical words. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
variable {j n d m : ℕ}
abbrev ProtectedSingletonToken (m : ℕ) := Equiv.Perm (Fin 2)×Fin m
abbrev ProtectedSingletonProfileToken (m : ℕ) := Option (ProtectedSingletonToken m)

def protectedProfileNoneCount : List (ProtectedSingletonProfileToken m)→ℕ
  | []=> 0
  | none::xs=> protectedProfileNoneCount xs+1
  | some _::xs=> protectedProfileNoneCount xs

def protectedProfileInsertedCount : List (ProtectedSingletonProfileToken m)→ℕ
  | []=> 0
  | none::xs=> protectedProfileInsertedCount xs
  | some _::xs=> protectedProfileInsertedCount xs+1

def protectedProfileBase : ℕ→ List (ProtectedSingletonProfileToken m)→ℕ
  | i,[]=> i+1
  | i,none::xs=> protectedProfileBase (i+1) xs
  | i,some _::xs=> protectedProfileBase i xs

def protectedProfileLength : ℕ→ List (ProtectedSingletonProfileToken m)→ℕ
  | i,[]=> i+1
  | i,none::xs=> protectedProfileLength (i+1) xs
  | i,some _::xs=> protectedProfileLength i xs+1

theorem protectedProfileLength_eq (i : ℕ) (xs : List (ProtectedSingletonProfileToken m)) :
    protectedProfileLength i xs=i+1+xs.length := by
  induction xs generalizing i with
  | nil=> rfl
  | cons t xs ih=> cases t with
    | none=> rw [protectedProfileLength,ih,List.length_cons];omega
    | some t=> rw [protectedProfileLength,ih,List.length_cons];omega

theorem protectedProfileBase_eq (i : ℕ) (xs : List (ProtectedSingletonProfileToken m)) :
    protectedProfileBase i xs=i+1+protectedProfileNoneCount xs := by
  induction xs generalizing i with
  | nil=> rfl
  | cons t xs ih=> cases t with
    | none=> rw [protectedProfileBase,ih,protectedProfileNoneCount];omega
    | some t=> exact ih i

theorem protectedProfile_counts (xs : List (ProtectedSingletonProfileToken m)) :
    protectedProfileNoneCount xs+protectedProfileInsertedCount xs=xs.length := by
  induction xs with
  | nil=> rfl
  | cons t xs ih=> cases t with
    | none=> simp only [protectedProfileNoneCount,protectedProfileInsertedCount,List.length_cons];omega
    | some t=> simp only [protectedProfileNoneCount,protectedProfileInsertedCount,List.length_cons];omega

theorem protectedProfileBase_pos (i : ℕ) (xs : List (ProtectedSingletonProfileToken m)) :
    0 < protectedProfileBase i xs := by rw [protectedProfileBase_eq];omega

theorem protectedProfileBase_le_length (i : ℕ) (xs : List (ProtectedSingletonProfileToken m)) :
    protectedProfileBase i xs ≤ protectedProfileLength i xs := by
  rw [protectedProfileBase_eq,protectedProfileLength_eq]
  have h:=protectedProfile_counts xs
  omega

theorem protectedProfile_token_card : Fintype.card (ProtectedSingletonToken m)=2*m := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  norm_num

section ProtectedWord
variable (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j))

abbrev ProtectedEndpointWord (k d m : ℕ) :=
  {X : EndpointNumericWord (setLength l b k) S d m //LeadingFreeCentered _ X.1}

private def protectedSingletonOutputEquiv (e : Fin n) :
    {Y : EndpointNumericWord (setLength l b (n+1)) S d m //
      PhysicalSingletonAt l b e Y.1 ∧LeadingFreeCentered _ Y.1}≃
    {Y : ProtectedEndpointWord l b S (n+1) d m //PhysicalSingletonAt l b e Y.val.1} where
  toFun Y := ⟨⟨Y.val,Y.property.2⟩,Y.property.1⟩
  invFun Y := ⟨Y.val.val,⟨Y.property,Y.val.property⟩⟩
  left_inv Y := by apply Subtype.ext;rfl
  right_inv Y := by apply Subtype.ext;apply Subtype.ext;rfl

noncomputable def protectedSingletonEquiv (e : Fin n) :
    (Equiv.Perm (Fin 2)×(ProtectedEndpointWord l b S n d m×Fin m))≃
      {Y : ProtectedEndpointWord l b S (n+1) d m //PhysicalSingletonAt l b e Y.val.1} :=
  (endpointLeadingFreeSingletonPrimitiveEquiv l b S e).trans
    (protectedSingletonOutputEquiv l b S e)

noncomputable def protectedSingletonWord (e : Fin n)
    (X : Equiv.Perm (Fin 2)×(ProtectedEndpointWord l b S n d m×Fin m)) :
    ProtectedEndpointWord l b S (n+1) d m := (protectedSingletonEquiv l b S e X).val

theorem protectedSingletonWord_raw (e : Fin n)
    (X : Equiv.Perm (Fin 2)×(ProtectedEndpointWord l b S n d m×Fin m)) :
    (protectedSingletonWord l b S e X).val.1=
      EndpointInterior.rawInsert l b e X.1 X.2.1.val.1 := by rfl

theorem protectedSingletonWord_injective (e : Fin n) :
    Function.Injective (protectedSingletonWord l b S e (d:=d) (m:=m)) := by
  intro X Y h
  apply (protectedSingletonEquiv l b S e).injective
  apply Subtype.ext
  exact h

theorem protectedSingletonWord_singleton (e : Fin n)
    (X : Equiv.Perm (Fin 2)×(ProtectedEndpointWord l b S n d m×Fin m)) :
    PhysicalRowIsSingleton (protectedSingletonWord l b S e X).val.1
      (selectedPhysicalRow l b (n+1) (⟨e.val+1,by have he:=e.isLt;omega⟩ : Fin (n+2))) := by
  have h := (protectedSingletonEquiv l b S e X).property
  change PhysicalRowIsSingleton (protectedSingletonWord l b S e X).val.1
    (singletonPhysicalRow l b e) at h
  rw [singletonPhysicalRow_eq_selected] at h
  exact h

theorem protectedSingletonWord_old_singleton_iff (e : Fin n)
    (X : Equiv.Perm (Fin 2)×(ProtectedEndpointWord l b S n d m×Fin m))
    (a : Row (setLength l b n)) :
    PhysicalRowIsSingleton (protectedSingletonWord l b S e X).val.1
      (singletonActualOldRow l b e a) ↔PhysicalRowIsSingleton X.2.1.val.1 a := by
  rw [protectedSingletonWord_raw]
  exact singletonActualOldRow_singleton_iff l b e X.1 X.2.1.val.1 a

def ProtectedPrefix {k : ℕ} (i : ℕ) (X : ProtectedEndpointWord l b S k d m) : Prop :=
  ∀q : Fin k,q.val < i→¬PhysicalRowIsSingleton X.val.1 (selectedPhysicalRow l b k q.succ)

def NoStrictInteriorSingleton {k : ℕ} (X : ProtectedEndpointWord l b S k d m) : Prop :=
  ∀q : Fin k,q.val+1 < k→¬PhysicalRowIsSingleton X.val.1 (selectedPhysicalRow l b k q.succ)

abbrev ReducedProtectedEndpointWord (k : ℕ) :=
  {X : ProtectedEndpointWord l b S k d m //NoStrictInteriorSingleton l b S X}

/-- EXACT processed-row preservation. The old-row map is chronological
and fixes each protected row because its coordinate is at most e.val. -/
theorem protectedSingletonWord_prefix_iff (e : Fin n)
    (X : Equiv.Perm (Fin 2)×(ProtectedEndpointWord l b S n d m×Fin m)) :
    ProtectedPrefix l b S e.val (protectedSingletonWord l b S e X) ↔
      ProtectedPrefix l b S e.val X.2.1 := by
  constructor
  · intro h q hq hs
    have hr : singletonActualOldRow l b e (selectedPhysicalRow l b n q.succ)=
        selectedPhysicalRow l b (n+1) q.castSucc.succ := by
      rw [singletonActualOldRow_selected]
      apply congrArg (selectedPhysicalRow l b (n+1))
      apply Fin.ext
      change (if e.val < q.val+1 then q.val+1+1 else q.val+1)=q.val+1
      rw [ite_eq_right (by omega)]
    have hu := (protectedSingletonWord_old_singleton_iff l b S e X
      (selectedPhysicalRow l b n q.succ)).mpr hs
    rw [hr] at hu
    exact h q.castSucc hq hu
  · intro h q hq hs
    let a : Fin n := ⟨q.val,by have he:=e.isLt;omega⟩
    have hr : singletonActualOldRow l b e (selectedPhysicalRow l b n a.succ)=
        selectedPhysicalRow l b (n+1) q.succ := by
      rw [singletonActualOldRow_selected]
      apply congrArg (selectedPhysicalRow l b (n+1))
      apply Fin.ext
      change (if e.val < a.val+1 then a.val+1+1 else a.val+1)=q.val+1
      rw [ite_eq_right (by change ¬e.val < q.val+1;omega)]
    have hu : PhysicalRowIsSingleton (protectedSingletonWord l b S e X).val.1
        (singletonActualOldRow l b e (selectedPhysicalRow l b n a.succ)) := by rw [hr];exact hs
    exact h a hq ((protectedSingletonWord_old_singleton_iff l b S e X _).mp hu)

theorem protectedProfileLength_ge (i : ℕ) (xs : List (ProtectedSingletonProfileToken m)) :
    i+1 ≤ protectedProfileLength i xs := by rw [protectedProfileLength_eq];omega

theorem protectedProfileBase_ge (i : ℕ) (xs : List (ProtectedSingletonProfileToken m)) :
    i+1 ≤ protectedProfileBase i xs := by rw [protectedProfileBase_eq];omega

noncomputable def protectedProfileWriter :
    (i : ℕ)→(xs : List (ProtectedSingletonProfileToken m))→
      ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase i xs)→
      ProtectedEndpointWord l b S (protectedProfileLength i xs) d m
  | _,[],X=> X.val
  | i,none::xs,X=> protectedProfileWriter (i+1) xs X
  | i,some t::xs,X=> protectedSingletonWord l b S
      (⟨i,by have h:=protectedProfileLength_ge i xs;omega⟩ : Fin (protectedProfileLength i xs))
      (t.1,(protectedProfileWriter i xs X,t.2))

theorem protectedProfileWriter_prefix (i : ℕ) (xs : List (ProtectedSingletonProfileToken m)) :
    ∀X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase i xs),
      ProtectedPrefix l b S i (protectedProfileWriter l b S i xs X) := by
  induction xs generalizing i with
  | nil=> intro X q hq;exact X.property q (by change q.val+1 < i+1;omega)
  | cons t xs ih=> cases t with
    | none=> intro X q hq;exact ih (i+1) X q (by omega)
    | some t=> 
      intro X
      let e : Fin (protectedProfileLength i xs) := ⟨i,by have h:=protectedProfileLength_ge i xs;omega⟩
      change ProtectedPrefix l b S e.val
        (protectedSingletonWord l b S e (t.1,(protectedProfileWriter l b S i xs X,t.2)))
      exact (protectedSingletonWord_prefix_iff l b S e _).mpr (ih i X)

noncomputable def protectedProfileNextRow (i : ℕ) (xs : List (ProtectedSingletonProfileToken m)) :
    Row (setLength l b (protectedProfileLength i xs)) :=
  selectedPhysicalRow l b (protectedProfileLength i xs)
    ⟨i+1,by have h:=protectedProfileLength_ge i xs;omega⟩

theorem protectedProfileWriter_some_singleton (i : ℕ) (t : ProtectedSingletonToken m)
    (xs : List (ProtectedSingletonProfileToken m))
    (X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase i (some t::xs))) :
    PhysicalRowIsSingleton (protectedProfileWriter l b S i (some t::xs) X).val.1
      (protectedProfileNextRow l b i (some t::xs)) := by
  exact protectedSingletonWord_singleton l b S
    (⟨i,by have h:=protectedProfileLength_ge i xs;omega⟩ : Fin (protectedProfileLength i xs))
    (t.1,(protectedProfileWriter l b S i xs X,t.2))

theorem protectedProfileWriter_none_nonsingleton (i : ℕ)
    (xs : List (ProtectedSingletonProfileToken m))
    (X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase i (none::xs))) :
    ¬PhysicalRowIsSingleton (protectedProfileWriter l b S i (none::xs) X).val.1
      (protectedProfileNextRow l b i (none::xs)) := by
  let q : Fin (protectedProfileLength (i+1) xs) :=
    ⟨i,by have h:=protectedProfileLength_ge (i+1) xs;omega⟩
  exact protectedProfileWriter_prefix l b S (i+1) xs X q (by change i < i+1;omega)

abbrev ProtectedPrefixFamily (i : ℕ) :=
  Σk : ℕ,{X : ProtectedEndpointWord l b S k d m //i+1 ≤ k ∧ProtectedPrefix l b S i X}

abbrev ProtectedProfileFamily (i : ℕ) :=
  Σxs : List (ProtectedSingletonProfileToken m),
    ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase i xs)

noncomputable def protectedProfileFamilyWriter (i : ℕ)
    (X : ProtectedProfileFamily l b S i (d:=d) (m:=m)) :
    ProtectedPrefixFamily l b S i (d:=d) (m:=m) :=
  ⟨protectedProfileLength i X.1,⟨protectedProfileWriter l b S i X.1 X.2,
    protectedProfileLength_ge i X.1,protectedProfileWriter_prefix l b S i X.1 X.2⟩⟩

noncomputable def protectedPrefixGrow (i : ℕ)
    (X : ProtectedSingletonToken m×ProtectedPrefixFamily l b S i (d:=d) (m:=m)) :
    ProtectedPrefixFamily l b S i (d:=d) (m:=m) := by
  let e : Fin X.2.1 := ⟨i,by have h:=X.2.2.property.1;omega⟩
  let Z := (X.1.1,(X.2.2.val,X.1.2))
  exact ⟨X.2.1+1,⟨protectedSingletonWord l b S e Z,
    by have h:=X.2.2.property.1;omega,
    (protectedSingletonWord_prefix_iff l b S e Z).mpr X.2.2.property.2⟩⟩

theorem protectedPrefixGrow_injective (i : ℕ) :
    Function.Injective (protectedPrefixGrow l b S i (d:=d) (m:=m)) := by
  rintro ⟨t,⟨k,X⟩⟩ ⟨u,⟨K,Y⟩⟩ h
  have hk := congrArg Sigma.fst h
  change k+1=K+1 at hk
  have hk' : k=K := by omega
  subst K
  have hw := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  let e : Fin k := ⟨i,by have h:=X.property.1;omega⟩
  change protectedSingletonWord l b S e (t.1,(X.val,t.2))=
    protectedSingletonWord l b S e (u.1,(Y.val,u.2)) at hw
  have he := protectedSingletonWord_injective l b S e hw
  have hπ := congrArg Prod.fst he
  have hv := congrArg (fun Z : Equiv.Perm (Fin 2)×(ProtectedEndpointWord l b S k d m×Fin m)=> Z.2.2) he
  have hX := congrArg (fun Z : Equiv.Perm (Fin 2)×(ProtectedEndpointWord l b S k d m×Fin m)=> Z.2.1) he
  apply Prod.ext (Prod.ext hπ hv)
  change (⟨k,X⟩ : ProtectedPrefixFamily l b S i)=⟨k,Y⟩
  exact congrArg (fun Z : {V : ProtectedEndpointWord l b S k d m //i+1 ≤ k ∧ProtectedPrefix l b S i V}=> 
    (⟨k,Z⟩ : ProtectedPrefixFamily l b S i)) (Subtype.ext hX)

noncomputable def protectedPrefixForget (i : ℕ)
    (X : ProtectedPrefixFamily l b S (i+1) (d:=d) (m:=m)) :
    ProtectedPrefixFamily l b S i (d:=d) (m:=m) :=
  ⟨X.1,⟨X.2.val,by have h:=X.2.property.1;omega,
    fun q hq=> X.2.property.2 q (by omega)⟩⟩

theorem protectedPrefixForget_injective (i : ℕ) :
    Function.Injective (protectedPrefixForget l b S i (d:=d) (m:=m)) := by
  rintro ⟨k,X⟩ ⟨K,Y⟩ h
  have hk := congrArg Sigma.fst h
  change k=K at hk
  subst K
  have hx := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  exact congrArg (fun Z : {V : ProtectedEndpointWord l b S k d m //
    i+1+1 ≤ k ∧ProtectedPrefix l b S (i+1) V}=> 
    (⟨k,Z⟩ : ProtectedPrefixFamily l b S (i+1))) (Subtype.ext hx)

/-- The inspected row is explicitly STRICT interior. The endpoint row
can never be a has-next witness, including at the scanner's stop. -/
def ProtectedPrefixHasNext (i : ℕ)
    (X : ProtectedPrefixFamily l b S i (d:=d) (m:=m)) : Prop :=
  ∃q : Fin X.1,q.val=i ∧q.val+1 < X.1 ∧
    PhysicalRowIsSingleton X.2.val.val.1 (selectedPhysicalRow l b X.1 q.succ)

theorem protectedPrefixGrow_hasNext (i : ℕ)
    (X : ProtectedSingletonToken m×ProtectedPrefixFamily l b S i (d:=d) (m:=m)) :
    ProtectedPrefixHasNext l b S i (protectedPrefixGrow l b S i X) := by
  let e : Fin X.2.1 := ⟨i,by have h:=X.2.2.property.1;omega⟩
  refine ⟨e.castSucc,rfl,?_,?_⟩
  · change i+1 < X.2.1+1
    exact Nat.lt_succ_of_le X.2.2.property.1
  · exact protectedSingletonWord_singleton l b S e (X.1.1,(X.2.2.val,X.1.2))

noncomputable def protectedProfileSome (i : ℕ) (t : ProtectedSingletonToken m)
    (X : ProtectedProfileFamily l b S i (d:=d) (m:=m)) :
    ProtectedProfileFamily l b S i (d:=d) (m:=m) := ⟨some t::X.1,X.2⟩

noncomputable def protectedProfileNone (i : ℕ)
    (X : ProtectedProfileFamily l b S (i+1) (d:=d) (m:=m)) :
    ProtectedProfileFamily l b S i (d:=d) (m:=m) := ⟨none::X.1,X.2⟩

theorem protectedProfileFamilyWriter_some (i : ℕ) (t : ProtectedSingletonToken m)
    (X : ProtectedProfileFamily l b S i (d:=d) (m:=m)) :
    protectedProfileFamilyWriter l b S i (protectedProfileSome l b S i t X)=
      protectedPrefixGrow l b S i (t,protectedProfileFamilyWriter l b S i X) := by
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Subtype.ext
  rfl

theorem protectedProfileFamilyWriter_none (i : ℕ)
    (X : ProtectedProfileFamily l b S (i+1) (d:=d) (m:=m)) :
    protectedProfileFamilyWriter l b S i (protectedProfileNone l b S i X)=
      protectedPrefixForget l b S i (protectedProfileFamilyWriter l b S (i+1) X) := by rfl

theorem protectedProfileFamilyWriter_none_noNext (i : ℕ)
    (xs : List (ProtectedSingletonProfileToken m))
    (X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase i (none::xs))) :
    ¬ProtectedPrefixHasNext l b S i (protectedProfileFamilyWriter l b S i ⟨none::xs,X⟩) := by
  rintro ⟨q,hq,hstrict,hs⟩
  have hn := protectedProfileWriter_none_nonsingleton l b S i xs X
  have hr : protectedProfileNextRow l b i (none::xs)=
      selectedPhysicalRow l b (protectedProfileLength i (none::xs)) q.succ := by
    apply congrArg (selectedPhysicalRow l b _)
    apply Fin.ext
    change i+1=q.val+1
    rw [hq]
  apply hn
  rw [hr]
  exact hs

private theorem protectedProfileFamilyWriter_injective_aux
    (xs : List (ProtectedSingletonProfileToken m)) :
    ∀(i : ℕ) (X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase i xs))
      (Y : ProtectedProfileFamily l b S i (d:=d) (m:=m)),
      protectedProfileFamilyWriter l b S i ⟨xs,X⟩=protectedProfileFamilyWriter l b S i Y→⟨xs,X⟩=Y := by
  induction xs with
  | nil=> 
    rintro i X ⟨ys,Y⟩ h
    cases ys with
    | nil=> 
      have hw := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      exact congrArg (fun Z : ReducedProtectedEndpointWord l b S (d:=d) (m:=m)
        (protectedProfileBase i [])=> (⟨[],Z⟩ : ProtectedProfileFamily l b S i)) (Subtype.ext hw)
    | cons y ys=> 
      have hn := congrArg Sigma.fst h
      change i+1=protectedProfileLength i (y::ys) at hn
      rw [protectedProfileLength_eq] at hn
      simp only [List.length_cons] at hn
      omega
  | cons x xs ih=> 
    rintro i X ⟨ys,Y⟩ h
    cases ys with
    | nil=> 
      have hn := congrArg Sigma.fst h
      change protectedProfileLength i (x::xs)=i+1 at hn
      rw [protectedProfileLength_eq] at hn
      simp only [List.length_cons] at hn
      omega
    | cons y ys=> cases x with
      | none=> cases y with
        | none=> 
          change protectedProfileFamilyWriter l b S i (protectedProfileNone l b S i ⟨xs,X⟩)=
            protectedProfileFamilyWriter l b S i (protectedProfileNone l b S i ⟨ys,Y⟩) at h
          rw [protectedProfileFamilyWriter_none,protectedProfileFamilyWriter_none] at h
          have ht := protectedPrefixForget_injective l b S i h
          exact congrArg (protectedProfileNone l b S i) (ih (i+1) X ⟨ys,Y⟩ ht)
        | some u=> 
          have hN := protectedProfileFamilyWriter_none_noNext l b S i xs X
          have hS : ProtectedPrefixHasNext l b S i
              (protectedProfileFamilyWriter l b S i ⟨some u::ys,Y⟩) := by
            change ProtectedPrefixHasNext l b S i
              (protectedProfileFamilyWriter l b S i (protectedProfileSome l b S i u ⟨ys,Y⟩))
            rw [protectedProfileFamilyWriter_some]
            exact protectedPrefixGrow_hasNext l b S i _
          exact False.elim (hN (h.symm ▸ hS))
      | some t=> cases y with
        | none=> 
          have hN := protectedProfileFamilyWriter_none_noNext l b S i ys Y
          have hS : ProtectedPrefixHasNext l b S i
              (protectedProfileFamilyWriter l b S i ⟨some t::xs,X⟩) := by
            change ProtectedPrefixHasNext l b S i
              (protectedProfileFamilyWriter l b S i (protectedProfileSome l b S i t ⟨xs,X⟩))
            rw [protectedProfileFamilyWriter_some]
            exact protectedPrefixGrow_hasNext l b S i _
          exact False.elim (hN (h ▸ hS))
        | some u=> 
          change protectedProfileFamilyWriter l b S i (protectedProfileSome l b S i t ⟨xs,X⟩)=
            protectedProfileFamilyWriter l b S i (protectedProfileSome l b S i u ⟨ys,Y⟩) at h
          rw [protectedProfileFamilyWriter_some,protectedProfileFamilyWriter_some] at h
          have hr := protectedPrefixGrow_injective l b S i h
          have ht := congrArg Prod.fst hr
          have hw := congrArg Prod.snd hr
          change t=u at ht
          subst u
          exact congrArg (protectedProfileSome l b S i t) (ih i X ⟨ys,Y⟩ hw)

theorem protectedProfileFamilyWriter_injective (i : ℕ) :
    Function.Injective (protectedProfileFamilyWriter l b S i (d:=d) (m:=m)) := by
  rintro ⟨xs,X⟩ Y h
  exact protectedProfileFamilyWriter_injective_aux l b S xs i X Y h

private theorem protectedProfileFamilyWriter_surjective_aux (k : ℕ) :
    ∀(i : ℕ) (Y : ProtectedPrefixFamily l b S i (d:=d) (m:=m)),
      Y.1-(i+1)=k→∃X,protectedProfileFamilyWriter l b S i X=Y := by
  induction k with
  | zero=> 
    rintro i ⟨K,Y⟩ h
    change K-(i+1)=0 at h
    have hK : K=i+1 := by have hi:=Y.property.1;omega
    subst K
    let X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (i+1) :=
      ⟨Y.val,fun q hq=> Y.property.2 q (by omega)⟩
    refine ⟨⟨[],X⟩,?_⟩
    rfl
  | succ k ih=> 
    rintro i ⟨K,Y⟩ h
    change K-(i+1)=k+1 at h
    have hi : i+1 < K := by have hi:=Y.property.1;omega
    cases K with
    | zero=> omega
    | succ K=> 
      let e : Fin K := ⟨i,by omega⟩
      by_cases hs : PhysicalSingletonAt l b e Y.val.val.1
      · let Z := (protectedSingletonEquiv l b S e).symm ⟨Y.val,hs⟩
        have hZ : protectedSingletonWord l b S e Z=Y.val :=
          congrArg Subtype.val ((protectedSingletonEquiv l b S e).apply_symm_apply ⟨Y.val,hs⟩)
        have hp : ProtectedPrefix l b S i Z.2.1 := by
          apply (protectedSingletonWord_prefix_iff l b S e Z).mp
          rw [hZ]
          exact Y.property.2
        let L : ProtectedPrefixFamily l b S i (d:=d) (m:=m) :=
          ⟨K,⟨Z.2.1,by omega,hp⟩⟩
        have hL : L.1-(i+1)=k := by change K-(i+1)=k;omega
        obtain ⟨X,hX⟩ := ih i L hL
        let t : ProtectedSingletonToken m := (Z.1,Z.2.2)
        have hg : protectedPrefixGrow l b S i (t,L)=⟨K+1,Y⟩ := by
          exact congrArg (fun V : {V : ProtectedEndpointWord l b S (K+1) d m //
            i+1 ≤ K+1 ∧ProtectedPrefix l b S i V}=> 
            (⟨K+1,V⟩ : ProtectedPrefixFamily l b S i)) (Subtype.ext hZ)
        refine ⟨protectedProfileSome l b S i t X,?_⟩
        rw [protectedProfileFamilyWriter_some,hX]
        exact hg
      · have hp : ProtectedPrefix l b S (i+1) Y.val := by
          intro q hq
          by_cases hqi : q.val < i
          · exact Y.property.2 q hqi
          · have hqe : q=e.castSucc := Fin.ext (by change q.val=i;omega)
            subst q
            intro hr
            apply hs
            change PhysicalRowIsSingleton Y.val.val.1 (singletonPhysicalRow l b e)
            rw [singletonPhysicalRow_eq_selected]
            exact hr
        let L : ProtectedPrefixFamily l b S (i+1) (d:=d) (m:=m) :=
          ⟨K+1,⟨Y.val,by omega,hp⟩⟩
        have hL : L.1-(i+1+1)=k := by change (K+1)-(i+1+1)=k;omega
        obtain ⟨X,hX⟩ := ih (i+1) L hL
        refine ⟨protectedProfileNone l b S i X,?_⟩
        rw [protectedProfileFamilyWriter_none,hX]
        rfl

theorem protectedProfileFamilyWriter_surjective (i : ℕ) :
    Function.Surjective (protectedProfileFamilyWriter l b S i (d:=d) (m:=m)) := by
  intro Y
  exact protectedProfileFamilyWriter_surjective_aux l b S (Y.1-(i+1)) i Y rfl

noncomputable def protectedProfileEquiv (i : ℕ) :
    ProtectedProfileFamily l b S i (d:=d) (m:=m)≃ProtectedPrefixFamily l b S i (d:=d) (m:=m) :=
  Equiv.ofBijective (protectedProfileFamilyWriter l b S i)
    ⟨protectedProfileFamilyWriter_injective l b S i,protectedProfileFamilyWriter_surjective l b S i⟩

noncomputable def protectedPrefixZeroEquiv :
    ProtectedPrefixFamily l b S 0 (d:=d) (m:=m)≃
      (Σk : ℕ,{_X : ProtectedEndpointWord l b S k d m //0 < k}) where
  toFun X := ⟨X.1,⟨X.2.val,by have h:=X.2.property.1;omega⟩⟩
  invFun X := ⟨X.1,⟨X.2.val,by have h:=X.2.property;omega,by intro q h;omega⟩⟩
  left_inv X := by rcases X with ⟨k,X⟩;rfl
  right_inv X := by rcases X with ⟨k,X⟩;rfl

noncomputable def protectedCompleteStripEquiv :
    ProtectedProfileFamily l b S 0 (d:=d) (m:=m)≃
      (Σk : ℕ,{_X : ProtectedEndpointWord l b S k d m //0 < k}) :=
  (protectedProfileEquiv l b S 0).trans (protectedPrefixZeroEquiv l b S)

theorem protectedCompleteStripEquiv_index
    (X : ProtectedProfileFamily l b S 0 (d:=d) (m:=m)) :
    (protectedCompleteStripEquiv l b S X).1=1+X.1.length := by
  change protectedProfileLength 0 X.1=1+X.1.length
  rw [protectedProfileLength_eq,Nat.zero_add]

/-- The zero-length sector is separate and contains no interior index. -/
noncomputable def protectedZeroReducedWordEquiv :
    ProtectedEndpointWord l b S 0 d m≃ReducedProtectedEndpointWord l b S (d:=d) (m:=m) 0 where
  toFun X := ⟨X,by intro q;exact Fin.elim0 q⟩
  invFun X := X.val
  left_inv X := rfl
  right_inv X := by apply Subtype.ext;rfl

end ProtectedWord
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
