import graph.vertical.root.pair.singleton.profile_signed_weight
import graph.finite.row_slot_substitution_no_return
import graph.offdiag.schur.singleton.fixed_degree_equiv
import Mathlib.Data.List.OfFn
import graph.vertical.root.pair.single.edge_mate_exclusion
import graph.vertical.root.pair.compact.dirty_cover

/-!
# Circle selfmates

This module collects the following parts, each in its own section:

- `independent_vectors`: Fixed-length independent Option vectors for the complete actual Fin3 singleton strip. The external datum is the full original word.
- `signed_binomial`: Complete signed singleton resummation at fixed original length. The actual original raw/all-label family is reindexed by the proved independent strip codec before the exact Option-word coefficient is 
- `circle_selfmates`: A literal singleton Gram circle forces its two original slots to be mates. Unless there is an actual retained or angular fault, both circles of that edge then close into the genuine one-edge leading i
-/

/-! ## `independent_vectors` -/

section

/-! Fixed-length independent Option vectors for the complete actual
Fin3 singleton strip. The external datum is the full original word. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SingletonStrip
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar FreeLinearInterval
open CompressedLiftGram.SchurSourcePhysical.Stationary (singletonSigmaFiberEquiv singletonSigmaFiberValue)
variable {B : Type} [Fintype B] {d m : ℕ}

 theorem retainedCount_ofFn {N : ℕ} (f : Fin N→ ProfileToken m) :
    retainedCount (List.ofFn f)=FiniteOptionWord.noneCount f :=by
  induction N with
  | zero=>simp only [List.ofFn_zero,retainedCount,FiniteOptionWord.noneCount,Fin.sum_univ_zero]
  | succ N ih=>
    rw [List.ofFn_succ]
    unfold FiniteOptionWord.noneCount
    rw [Fin.sum_univ_succ]
    have hh:=ih (fun j=>f j.succ)
    unfold FiniteOptionWord.noneCount at hh
    cases hf:f 0 with
    | none=>
      simp only [retainedCount,FiniteOptionWord.noneDegree]
      simp only [FiniteOptionWord.noneDegree] at hh
      omega
    | some t=>simpa only [hf,retainedCount,FiniteOptionWord.noneDegree,Nat.zero_add] using hh

 theorem profileBase_ofFn {N : ℕ} (f : Fin N→ ProfileToken m) :
    profileBase 0 (List.ofFn f)=FiniteOptionWord.noneCount f :=by
  rw [profileBase_eq_retained,Nat.zero_add,retainedCount_ofFn]

 theorem insertedCount_ofFn {N : ℕ} (f : Fin N→ ProfileToken m) :
    insertedCount (List.ofFn f)=N-FiniteOptionWord.noneCount f :=by
  have h:=profile_counts (List.ofFn f)
  rw [retainedCount_ofFn,List.length_ofFn] at h
  omega

 theorem noneCount_le {N : ℕ} (f : Fin N→ ProfileToken m) :
    FiniteOptionWord.noneCount f ≤ N :=by
  have h:=profile_counts (List.ofFn f)
  rw [retainedCount_ofFn,List.length_ofFn] at h
  omega

section Fixed
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (b : B)

 omit [Fintype B] in
 theorem noLaterSingleton_iff_freeOn {n : ℕ}
    (X : WordAt τ k l next b n (d:=d) (m:=m)) :
    NoLaterSingleton τ k l next b X↔NoFreeOn τ k next {b} X :=by
  constructor
  · intro h c hc q hq
    have hcb : c=b :=by simpa only [Finset.mem_singleton] using hc
    subst c
    let j : Fin n:=⟨q.val,by simpa only [SchurSourcePhysical.Stationary.setLength_same] using q.isLt⟩
    have he : freeIndex l b j=q :=Fin.ext rfl
    apply h j
    change GeneratedFreeSingleton τ k (SchurSourcePhysical.Stationary.setLength l b n) X.1 b (freeIndex l b j)
    rw [he]
    exact hq
  · intro h q
    exact h b (Finset.mem_singleton_self b) (freeIndex l b q)

 omit [Fintype B] in
 theorem noFreeOn_insert {n : ℕ} (X : WordAt τ k l next b n (d:=d) (m:=m)) (R : Finset B) :
    NoFreeOn τ k next (insert b R) X↔NoLaterSingleton τ k l next b X ∧ NoFreeOn τ k next R X :=by
  constructor
  · intro h
    have hs : NoFreeOn τ k next {b} X :=by
      intro c hc
      have hcb : c=b :=by simpa only [Finset.mem_singleton] using hc
      subst c
      exact h b (Finset.mem_insert_self b R)
    exact ⟨(noLaterSingleton_iff_freeOn τ k l next b X).mpr hs,
      fun c hc=>h c (Finset.mem_insert_of_mem hc)⟩
  · rintro ⟨hs,hR⟩ c hc
    rcases Finset.mem_insert.mp hc with hcb|hc
    · subst c
      exact (noLaterSingleton_iff_freeOn τ k l next b X).mp hs b (Finset.mem_singleton_self b)
    · exact hR c hc

abbrev NoLeadingWordAt (n : ℕ):=
  {X : WordAt τ k l next b n (d:=d) (m:=m) //NoLeadingWord τ k next X}
abbrev NoLeadingReducedWordAt (n : ℕ):=
  {X : ReducedWordAt τ k l next b (d:=d) (m:=m) n //NoLeadingWord τ k next X.val}
abbrev NoLeadingProfilesAt (N : ℕ):=
  {X : NoLeadingProfileFamily τ k l next b (d:=d) (m:=m) //X.val.1.length=N}

noncomputable def noLeadingWordSigmaEquiv : NoLeadingWordFamily τ k l next b (d:=d) (m:=m)≃
    (Σn,NoLeadingWordAt τ k l next b (d:=d) (m:=m) n) where
  toFun X:=⟨X.val.1,⟨X.val.2,X.property⟩⟩
  invFun X:=⟨⟨X.1,X.2.val⟩,X.2.property⟩
  left_inv X:=by rcases X with ⟨⟨n,X⟩,h⟩;rfl
  right_inv X:=by rcases X with ⟨n,X,h⟩;rfl

noncomputable def noLeadingTotalEquiv : NoLeadingProfileFamily τ k l next b (d:=d) (m:=m)≃
    (Σn,NoLeadingWordAt τ k l next b (d:=d) (m:=m) n):=
  (noLeadingCompleteStripEquiv τ k l next b).trans (noLeadingWordSigmaEquiv τ k l next b)

 theorem noLeadingTotalEquiv_index (X : NoLeadingProfileFamily τ k l next b (d:=d) (m:=m)) :
    (noLeadingTotalEquiv τ k l next b X).1=X.val.1.length :=
  noLeadingCompleteStripEquiv_index τ k l next b X

noncomputable def noLeadingIndexEquiv (N : ℕ) :
    NoLeadingProfilesAt τ k l next b (d:=d) (m:=m) N≃
      {Y : (Σn,NoLeadingWordAt τ k l next b (d:=d) (m:=m) n) //Y.1=N}:=
  Equiv.subtypeEquiv (noLeadingTotalEquiv τ k l next b) (fun X=>by rw [noLeadingTotalEquiv_index])

noncomputable def noLeadingAtEquiv (N : ℕ) :
    NoLeadingProfilesAt τ k l next b (d:=d) (m:=m) N≃NoLeadingWordAt τ k l next b (d:=d) (m:=m) N:=
  (noLeadingIndexEquiv τ k l next b N).trans
    (singletonSigmaFiberEquiv (NoLeadingWordAt τ k l next b (d:=d) (m:=m)) N)

 theorem noLeadingAtEquiv_signed_weight (w : OriginalData τ d m→ℝ) (N : ℕ)
    (X : NoLeadingProfilesAt τ k l next b (d:=d) (m:=m) N) :
    wordSignedWeight τ k l next b w (noLeadingAtEquiv τ k l next b N X).val=
      (d : ℝ)⁻¹^(2*insertedCount X.val.val.1)*wordSignedWeight τ k l next b w X.val.val.2.val :=by
  have hf:=singletonSigmaFiberValue (NoLeadingWordAt τ k l next b (d:=d) (m:=m))
    (fun n X=>wordSignedWeight τ k l next b w X.val) N (noLeadingIndexEquiv τ k l next b N X)
  change wordSignedWeight τ k l next b w (noLeadingAtEquiv τ k l next b N X).val=
    wordSignedWeight τ k l next b w (noLeadingCompleteStripEquiv τ k l next b X.val).val.2 at hf
  exact hf.trans (noLeadingCompleteStripEquiv_signed_weight τ k l next b w X.val)

abbrev VectorFamily (N : ℕ):=Σf : Fin N→ ProfileToken m,
  NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase 0 (List.ofFn f))

noncomputable def reducedProfilePresentation :
    (Σxs : List (ProfileToken m),NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase 0 xs))≃
      NoLeadingProfileFamily τ k l next b (d:=d) (m:=m) where
  toFun X:=⟨⟨X.1,X.2.val⟩,X.2.property⟩
  invFun X:=⟨X.val.1,⟨X.val.2,X.property⟩⟩
  left_inv X:=by rcases X with ⟨xs,X,h⟩;rfl
  right_inv X:=by rcases X with ⟨⟨xs,X⟩,h⟩;rfl

noncomputable def vectorsProfileEquiv : (ΣN,VectorFamily τ k l next b (d:=d) (m:=m) N)≃
    NoLeadingProfileFamily τ k l next b (d:=d) (m:=m):=
  (Equiv.sigmaAssoc (fun (N : ℕ) (f : Fin N→ ProfileToken m)=>
    NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase 0 (List.ofFn f)))).symm.trans
      ((Equiv.sigmaCongrLeft (β:=fun xs : List (ProfileToken m)=>
        NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase 0 xs))
          (List.equivSigmaTuple).symm).trans (reducedProfilePresentation τ k l next b))

 omit [Fintype B] in
 theorem vectorsProfileEquiv_list (N : ℕ) (X : VectorFamily τ k l next b (d:=d) (m:=m) N) :
    (vectorsProfileEquiv τ k l next b ⟨N,X⟩).val.1=List.ofFn X.1 :=rfl

 omit [Fintype B] in
 theorem vectorsProfileEquiv_index (X : (ΣN,VectorFamily τ k l next b (d:=d) (m:=m) N)) :
    (vectorsProfileEquiv τ k l next b X).val.1.length=X.1 :=by
  rcases X with ⟨N,X⟩
  rw [vectorsProfileEquiv_list,List.length_ofFn]

noncomputable def vectorProfileAtEquiv (N : ℕ) :
    VectorFamily τ k l next b (d:=d) (m:=m) N≃NoLeadingProfilesAt τ k l next b (d:=d) (m:=m) N:=
  (singletonSigmaFiberEquiv (VectorFamily τ k l next b (d:=d) (m:=m)) N).symm.trans
    (Equiv.subtypeEquiv (vectorsProfileEquiv τ k l next b) (fun X=>by rw [vectorsProfileEquiv_index]))

noncomputable def independentVectorEquiv (N : ℕ) :
    VectorFamily τ k l next b (d:=d) (m:=m) N≃NoLeadingWordAt τ k l next b (d:=d) (m:=m) N:=
  (vectorProfileAtEquiv τ k l next b N).trans (noLeadingAtEquiv τ k l next b N)

 theorem independentVectorEquiv_signed_weight (w : OriginalData τ d m→ℝ) (N : ℕ)
    (X : VectorFamily τ k l next b (d:=d) (m:=m) N) :
    wordSignedWeight τ k l next b w (independentVectorEquiv τ k l next b N X).val=
      (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount X.1))*wordSignedWeight τ k l next b w X.2.val.val :=by
  have h:=noLeadingAtEquiv_signed_weight τ k l next b w N (vectorProfileAtEquiv τ k l next b N X)
  change wordSignedWeight τ k l next b w (independentVectorEquiv τ k l next b N X).val=
    (d : ℝ)⁻¹^(2*insertedCount (List.ofFn X.1))*wordSignedWeight τ k l next b w X.2.val.val at h
  rw [insertedCount_ofFn] at h
  exact h

 theorem noLeadingAtEquiv_selection (N : ℕ)
    (X : NoLeadingProfilesAt τ k l next b (d:=d) (m:=m) N) (R : Finset B) (hb : b∉R) :
    noFreeIndicator τ k next R (noLeadingAtEquiv τ k l next b N X).val=
      noFreeIndicator τ k next R X.val.val.2.val :=by
  have hf:=singletonSigmaFiberValue (NoLeadingWordAt τ k l next b (d:=d) (m:=m))
    (fun n X=>noFreeIndicator τ k next R X.val) N (noLeadingIndexEquiv τ k l next b N X)
  change noFreeIndicator τ k next R (noLeadingAtEquiv τ k l next b N X).val=
    noFreeIndicator τ k next R (profileWriter τ k l next b 0 X.val.val.1 X.val.val.2) at hf
  exact hf.trans (profileWriter_selection τ k l next b 0 X.val.val.1 X.val.val.2 R hb)

 theorem independentVectorEquiv_selection (N : ℕ)
    (X : VectorFamily τ k l next b (d:=d) (m:=m) N) (R : Finset B) (hb : b∉R) :
    noFreeIndicator τ k next R (independentVectorEquiv τ k l next b N X).val=
      noFreeIndicator τ k next R X.2.val.val :=
  noLeadingAtEquiv_selection τ k l next b N (vectorProfileAtEquiv τ k l next b N X) R hb
end Fixed
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SingletonStrip

end

/-! ## `signed_binomial` -/

section

/-! Complete signed singleton resummation at fixed original length.
The actual original raw/all-label family is reindexed by the proved
independent strip codec before the exact Option-word coefficient is
used. The same NoLeading reduced word remains inside every summand. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SingletonStrip
open InitialWrapHermite CompressedLiftGram ProtectedFreeEar FreeLinearInterval
variable {B : Type} [Fintype B] {d m : ℕ}

private theorem wordWeight_const (z : ℝ) {N : ℕ} (f : Fin N → ProfileToken m) :
    FiniteOptionWord.wordWeight (fun _ : Token m=>z) f=z^(N-FiniteOptionWord.noneCount f) := by
  induction N with
  | zero => simp [FiniteOptionWord.wordWeight,FiniteOptionWord.noneCount]
  | succ N ih =>
    have hc : FiniteOptionWord.noneCount f=FiniteOptionWord.noneDegree (f 0)+
        FiniteOptionWord.noneCount (fun j=>f j.succ) := by
      exact Fin.sum_univ_succ _
    rw [FiniteOptionWord.wordWeight,Fin.prod_univ_succ]
    change FiniteOptionWord.tokenWeight (fun _ : Token m=>z) (f 0)*
      FiniteOptionWord.wordWeight (fun _ : Token m=>z) (fun j=>f j.succ)=_
    rw [ih,hc]
    have hn:=noneCount_le (fun j=>f j.succ)
    cases hf : f 0 with
    | none => simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,one_mul];congr 1;omega
    | some t =>
      simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,Nat.zero_add]
      rw [show N+1-FiniteOptionWord.noneCount (fun j=>f j.succ)=
        (N-FiniteOptionWord.noneCount (fun j=>f j.succ))+1 by omega,pow_succ]
      ring

private theorem weightedWord_group (w : Token m → ℝ) (N : ℕ) (h : ℕ → ℝ) :
    (∑f : Fin N → ProfileToken m,FiniteOptionWord.wordWeight w f*h (FiniteOptionWord.noneCount f))=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*(∑a : Token m,w a)^(N-n.val)*h n.val := by
  have hsplit (f : Fin N → ProfileToken m) :
      FiniteOptionWord.wordWeight w f*h (FiniteOptionWord.noneCount f)=
        ∑n : Fin (N+1),if FiniteOptionWord.noneCount f=n.val then FiniteOptionWord.wordWeight w f*h n.val else 0 := by
    let j : Fin (N+1) := ⟨FiniteOptionWord.noneCount f,by have hn:=noneCount_le f;omega⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro n _ hnj
      rw [ite_eq_right (by intro he;exact hnj (Fin.ext he.symm))]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  have hs := FiniteOptionWord.signed_word_coefficient w N n.val
  rw [←hs,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> simp_all

section Signed
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (b : B)
  (w : OriginalData τ d m→ℝ)

noncomputable local instance singletonUpperWordFintype (n : ℕ) :
    Fintype (NoLeadingWordAt τ k l next b (d:=d) (m:=m) n) := Fintype.ofFinite _
noncomputable local instance singletonReducedWordFintype (n : ℕ) :
    Fintype (NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) n) := by
  let f : NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) n → NoLeadingWordAt τ k l next b (d:=d) (m:=m) n :=
    fun X=>⟨X.val.val,X.property⟩
  have hf : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Z : NoLeadingWordAt τ k l next b (d:=d) (m:=m) n => Z.val) h
  letI : Finite (NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) n) := Finite.of_injective f hf
  exact Fintype.ofFinite _

noncomputable def noLeadingSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingWordAt τ k l next b (d:=d) (m:=m) n,wordSignedWeight τ k l next b w X.val

noncomputable def reducedNoLeadingSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) n,wordSignedWeight τ k l next b w X.val.val

 theorem signed_vector_reindex (N : ℕ) :
    noLeadingSignedMass (m:=m) τ k l next b w N=
      ∑f : Fin N → ProfileToken m,(d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f))*
        reducedNoLeadingSignedMass (m:=m) τ k l next b w (FiniteOptionWord.noneCount f) := by
  let E := independentVectorEquiv τ k l next b (d:=d) (m:=m) N
  have he := E.sum_comp (fun X=>wordSignedWeight τ k l next b w X.val)
  change (∑X : VectorFamily τ k l next b (d:=d) (m:=m) N,
    wordSignedWeight τ k l next b w (independentVectorEquiv τ k l next b N X).val)=
      noLeadingSignedMass (m:=m) τ k l next b w N at he
  rw [←he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [independentVectorEquiv_signed_weight τ k l next b w N]
  rw [←Finset.mul_sum]
  change _*(reducedNoLeadingSignedMass (m:=m) τ k l next b w (profileBase 0 (List.ofFn f)))=_
  rw [profileBase_ofFn]

 theorem noLeadingSignedMass_binomial (N : ℕ) :
    noLeadingSignedMass (m:=m) τ k l next b w N=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(N-n.val)*
        reducedNoLeadingSignedMass (m:=m) τ k l next b w n.val := by
  rw [signed_vector_reindex τ k l next b w N]
  have hs := weightedWord_group (fun _ : Token m=>(d : ℝ)⁻¹^2) N
    (reducedNoLeadingSignedMass (m:=m) τ k l next b w)
  have hweight (f : Fin N → ProfileToken m) :
      FiniteOptionWord.wordWeight (fun _ : Token m=>(d : ℝ)⁻¹^2) f=
        (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f)) := by
    rw [wordWeight_const,←pow_mul]
  simp_rw [hweight] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro n _
  have hc : (∑a : Token m,(d : ℝ)⁻¹^2)=2*(m : ℝ)*(d : ℝ)⁻¹^2 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,token_card,Nat.cast_mul,Nat.cast_ofNat]
  rw [hc]

 theorem noLeadingSignedMass_binomial_eq_gamma (γ : ℝ) (hd : 0 < d)
    (hcal : 2*(m : ℝ)=γ*(d : ℝ)^2) (N : ℕ) :
    noLeadingSignedMass (m:=m) τ k l next b w N=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*γ^(N-n.val)*reducedNoLeadingSignedMass (m:=m) τ k l next b w n.val := by
  rw [noLeadingSignedMass_binomial τ k l next b w N]
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hf : 2*(m : ℝ)*(d : ℝ)⁻¹^2=γ := by rw [hcal];field_simp [hd0]
  simp_rw [hf]

section Selected
variable (R : Finset B) (hb : b∉R)

noncomputable def selectedNoLeadingSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingWordAt τ k l next b (d:=d) (m:=m) n,
    noFreeIndicator τ k next R X.val*wordSignedWeight τ k l next b w X.val

noncomputable def selectedReducedNoLeadingSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) n,
    noFreeIndicator τ k next R X.val.val*wordSignedWeight τ k l next b w X.val.val

include hb in
 theorem selectedSigned_vector_reindex (N : ℕ) :
    selectedNoLeadingSignedMass (m:=m) τ k l next b w R N=
      ∑f : Fin N→ ProfileToken m,(d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f))*
        selectedReducedNoLeadingSignedMass (m:=m) τ k l next b w R (FiniteOptionWord.noneCount f) :=by
  let E:=independentVectorEquiv τ k l next b (d:=d) (m:=m) N
  have he:=E.sum_comp (fun X=>noFreeIndicator τ k next R X.val*wordSignedWeight τ k l next b w X.val)
  change (∑X : VectorFamily τ k l next b (d:=d) (m:=m) N,
    noFreeIndicator τ k next R (E X).val*wordSignedWeight τ k l next b w (E X).val)=
      selectedNoLeadingSignedMass (m:=m) τ k l next b w R N at he
  rw [←he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  have hp (X : NoLeadingReducedWordAt τ k l next b (d:=d) (m:=m) (profileBase 0 (List.ofFn f))) :
      noFreeIndicator τ k next R (E ⟨f,X⟩).val*wordSignedWeight τ k l next b w (E ⟨f,X⟩).val=
        (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f))*
          (noFreeIndicator τ k next R X.val.val*wordSignedWeight τ k l next b w X.val.val) :=by
    rw [independentVectorEquiv_selection τ k l next b N _ R hb,
      independentVectorEquiv_signed_weight τ k l next b w N]
    ring
  simp_rw [hp]
  rw [←Finset.mul_sum]
  change _*selectedReducedNoLeadingSignedMass (m:=m) τ k l next b w R (profileBase 0 (List.ofFn f))=_
  rw [profileBase_ofFn]

include hb in
 theorem selectedNoLeadingSignedMass_binomial (N : ℕ) :
    selectedNoLeadingSignedMass (m:=m) τ k l next b w R N=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(N-n.val)*
        selectedReducedNoLeadingSignedMass (m:=m) τ k l next b w R n.val :=by
  rw [selectedSigned_vector_reindex τ k l next b w R hb N]
  have hs:=weightedWord_group (fun _ : Token m=>(d : ℝ)⁻¹^2) N
    (selectedReducedNoLeadingSignedMass (m:=m) τ k l next b w R)
  have hweight (f : Fin N→ ProfileToken m) :
      FiniteOptionWord.wordWeight (fun _ : Token m=>(d : ℝ)⁻¹^2) f=
        (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f)) :=by
    rw [wordWeight_const,←pow_mul]
  simp_rw [hweight] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro n _
  have hc : (∑a : Token m,(d : ℝ)⁻¹^2)=2*(m : ℝ)*(d : ℝ)⁻¹^2 :=by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,token_card,Nat.cast_mul,Nat.cast_ofNat]
  rw [hc]

include hb in
 theorem selectedNoLeadingSignedMass_binomial_eq_gamma (γ : ℝ) (hd : 0 < d)
    (hcal : 2*(m : ℝ)=γ*(d : ℝ)^2) (N : ℕ) :
    selectedNoLeadingSignedMass (m:=m) τ k l next b w R N=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*γ^(N-n.val)*
        selectedReducedNoLeadingSignedMass (m:=m) τ k l next b w R n.val :=by
  rw [selectedNoLeadingSignedMass_binomial τ k l next b w R hb N]
  have hd0 : (d : ℝ)≠0 :=by exact_mod_cast (Nat.ne_of_gt hd)
  have hf : 2*(m : ℝ)*(d : ℝ)⁻¹^2=γ :=by rw [hcal];field_simp [hd0]
  simp_rw [hf]
end Selected
end Signed
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SingletonStrip

end

/-! ## `circle_selfmates` -/

section

/-! A literal singleton Gram circle forces its two original slots to be
mates. Unless there is an actual retained or angular fault, both circles
of that edge then close into the genuine one-edge leading interval. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
variable {B : Type} [Fintype B]
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (next : B→ B)
variable (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)

 theorem singletonGramCircle_mates_self (a : MultiWalkSource.Edge L) (u t : Fin 2)
    (hC : (quotientPhysicalSupport (circleSetoidAt σ κ L next P)
      (Quotient.mk _ (gramCircleAt σ L a u))).card=1) :
    P.val (gramSlot (retainedDegree σ κ) L a u t)=
      gramSlot (retainedDegree σ κ) L a u t.rev := by
  let R:=circleSetoidAt σ κ L next P
  have hr : R.r (factorCircleAt σ L (P.val (gramSlot (retainedDegree σ κ) L a u t)).1)
      (gramCircleAt σ L a u) := by
    have hh : R.r (factorCircleAt σ L (P.val (gramSlot (retainedDegree σ κ) L a u t)).1)
        (factorCircleAt σ L (gramSlot (retainedDegree σ κ) L a u t).1):=
      Relation.EqvGen.rel _ _ (CircleStepAt.mate (gramSlot (retainedDegree σ κ) L a u t))
    rw [gramSlot_circleAt] at hh
    exact hh
  have hc : factorCircleAt σ L (P.val (gramSlot (retainedDegree σ κ) L a u t)).1=
      gramCircleAt σ L a u:=
    (quotientPhysicalSupport_card_one_iff R (gramCircleAt σ L a u)).mp hC _ hr
  obtain ⟨v,hv⟩:=gramCircle_slots_cover σ κ L a u _ hc
  have hne : v≠t := by
    intro he
    subst v
    exact P.property.2 _ (congrArg Sigma.fst hv)
  have hrev : v=t.rev := by
    fin_cases v <;> fin_cases t <;> simp_all
  exact hv.trans (congrArg (gramSlot (retainedDegree σ κ) L a u) hrev)

omit [Fintype B] in
private theorem entered_mate_is_gram (a : MultiWalkSource.Edge L)
    (hn : ¬EnteredRetained σ κ L P a) :
    ∃b : MultiWalkSource.Edge L,∃v t : Fin 2,
      P.val (gramSlot (retainedDegree σ κ) L a 0 0)=gramSlot (retainedDegree σ κ) L b v t := by
  let z:=P.val (gramSlot (retainedDegree σ κ) L a 0 0)
  rcases hz : z with ⟨f,h⟩
  cases f with
  | inl f=>
    apply False.elim
    apply hn
    change edgeOfFactor L z.1=none
    rw [hz]
    rfl
  | inr f=>
    rcases f with ⟨j,e,w⟩
    let v : Fin 2:=⟨w.val%2,Nat.mod_lt _ (by omega)⟩
    let t : Fin 2:=⟨w.val/2,by have hw:=w.isLt;omega⟩
    refine ⟨⟨j,e⟩,v,t,?_⟩
    change z=gramSlot (retainedDegree σ κ) L (⟨j,e⟩ : MultiWalkSource.Edge L) v t
    rw [hz]
    have hf : (Sum.inr ⟨j,(e,w)⟩ : MultiWalkSource.Factor (RetainedFactor σ) (B⊕B) L)=
        (gramSlot (retainedDegree σ κ) L (⟨j,e⟩ : MultiWalkSource.Edge L) v t).1:=by
      apply congrArg Sum.inr
      apply congrArg (Sigma.mk j)
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change w.val=w.val%2+2*(w.val/2)
        omega
    apply Sigma.ext hf
    apply (Fin.heq_ext_iff (congrArg (MultiWalkSource.degree (retainedDegree σ κ) L) hf)).mpr
    have hh : h.val<1:=h.isLt
    change h.val=0
    omega

 theorem singletonGramCircle_no_fault_selfmates (a : MultiWalkSource.Edge L) (u : Fin 2)
    (hC : (quotientPhysicalSupport (circleSetoidAt σ κ L next P)
      (Quotient.mk _ (gramCircleAt σ L a u))).card=1)
    (hr : ¬EnteredRetained σ κ L P a) (ha : ¬EnteredAngularFailure σ κ L P a) :
    ∀v t : Fin 2,P.val (gramSlot (retainedDegree σ κ) L a v t)=
      gramSlot (retainedDegree σ κ) L a v t.rev := by
  obtain ⟨b,v,t,hm⟩:=entered_mate_is_gram σ κ L P a hr
  have hflip : P.val (gramSlot (retainedDegree σ κ) L a 1 0)=
      gramSlot (retainedDegree σ κ) L b v.rev t := by
    by_contra hn
    exact ha ⟨b,v,t,hm,hn⟩
  have hf : ∀w : Fin 2,P.val (gramSlot (retainedDegree σ κ) L a w 0)=
      gramSlot (retainedDegree σ κ) L a w 1 := by
    by_cases hu : u=0
    · subst u
      have h0:=singletonGramCircle_mates_self σ κ L next P a 0 0 hC
      change P.val (gramSlot (retainedDegree σ κ) L a 0 0)=
        gramSlot (retainedDegree σ κ) L a 0 1 at h0
      have he:=gramSlot_injective (retainedDegree σ κ) L (hm.symm.trans h0)
      obtain ⟨hb,hv,ht⟩:=he
      subst b
      subst v
      subst t
      intro w
      fin_cases w
      · exact h0
      · exact hflip
    · have hu1 : u=1:=by fin_cases u <;> simp_all
      subst u
      have h1:=singletonGramCircle_mates_self σ κ L next P a 1 0 hC
      change P.val (gramSlot (retainedDegree σ κ) L a 1 0)=
        gramSlot (retainedDegree σ κ) L a 1 1 at h1
      have he:=gramSlot_injective (retainedDegree σ κ) L (hflip.symm.trans h1)
      obtain ⟨hb,hv,ht⟩:=he
      have hv0 : v=0:=by fin_cases v <;> simp_all
      subst b
      subst v
      subst t
      intro w
      fin_cases w
      · exact hm
      · exact h1
  intro w s
  fin_cases s
  · change P.val (gramSlot (retainedDegree σ κ) L a w 0)=
      gramSlot (retainedDegree σ κ) L a w 1
    exact hf w
  · change P.val (gramSlot (retainedDegree σ κ) L a w 1)=
      gramSlot (retainedDegree σ κ) L a w 0
    have hh:=congrArg P.val (hf w)
    rw [P.property.1] at hh
    exact hh.symm

 theorem singletonGramCircle_forces_entered_fault
    (hs : StructurallyAdmissibleAt σ κ L next P)
    (hn : AllNoLeading (retainedDegree σ κ) L P) (a : MultiWalkSource.Edge L) (u : Fin 2)
    (hC : (quotientPhysicalSupport (circleSetoidAt σ κ L next P)
      (Quotient.mk _ (gramCircleAt σ L a u))).card=1) :
    EnteredRetained σ κ L P a ∨EnteredAngularFailure σ κ L P a := by
  by_cases hr : EnteredRetained σ κ L P a
  · exact Or.inl hr
  · by_cases ha : EnteredAngularFailure σ κ L P a
    · exact Or.inr ha
    · exact False.elim (allNoLeading_no_self_gram_edge σ κ L next P hs hn a
        (singletonGramCircle_no_fault_selfmates σ κ L next P a u hC hr ha))
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
