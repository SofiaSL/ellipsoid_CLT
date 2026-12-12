import graph.offdiag.schur.endpoint.protected_singleton_profile
import graph.finite.row_slot_substitution_no_return
import Mathlib.Data.List.OfFn
import graph.offdiag.schur.endpoint.whole_copy_quotient

/-!
# Protected

This module collects the following parts, each in its own section:

- `protected_singleton_signed_binomial`: Exact positive-length fiber and signed binomial formula on the actual complete protected numerical strip codec.
- `protected_other_copy_rows`: INERT70. Previously reduced copies are preserved by the TRUE old-row map of a selected singleton, and the complete terminal interior condition implies physical NoSingletonRows only with an actual nume
- `protected_partial_family`: INERT71. Restrict the EXISTING protected strict-interior profile codec to the actual previously reduced original copies. Both zero-length and positive-length fibers retain global NoLeading and the act
-/

/-! ## `protected_singleton_signed_binomial` -/

section

/-! Exact positive-length fiber and signed binomial formula on the actual complete protected numerical strip codec. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
variable {j d m : ℕ}

private def protectedSigmaFiberEquiv {A : Type*} (B : A→ Type*) (a : A) :
    {x : Sigma B //x.1=a}≃B a where
  toFun x := x.property ▸ x.val.2
  invFun x := ⟨⟨a,x⟩,rfl⟩
  left_inv x := by rcases x with ⟨⟨b,x⟩,h⟩;cases h;rfl
  right_inv x := rfl

private def protectedConstantSubtypeEquiv (A : Type*) {p : Prop} (hp : p) :
    {_x : A //p}≃A where
  toFun x := x.val
  invFun x := ⟨x,hp⟩
  left_inv x := by apply Subtype.ext;rfl
  right_inv x := rfl

theorem protectedProfileNoneCount_ofFn {N : ℕ}
    (f : Fin N→ ProtectedSingletonProfileToken m) :
    protectedProfileNoneCount (List.ofFn f)=FiniteOptionWord.noneCount f := by
  induction N with
  | zero=>simp only [List.ofFn_zero,protectedProfileNoneCount,FiniteOptionWord.noneCount,Fin.sum_univ_zero]
  | succ N ih=>
    rw [List.ofFn_succ]
    unfold FiniteOptionWord.noneCount
    rw [Fin.sum_univ_succ]
    have hh := ih (fun a=>f a.succ)
    unfold FiniteOptionWord.noneCount at hh
    cases hf : f 0 with
    | none=>
      simp only [protectedProfileNoneCount,FiniteOptionWord.noneDegree]
      simp only [FiniteOptionWord.noneDegree] at hh
      omega
    | some t=>simpa only [hf,protectedProfileNoneCount,FiniteOptionWord.noneDegree,Nat.zero_add] using hh

theorem protectedProfileBase_ofFn {N : ℕ}
    (f : Fin N→ ProtectedSingletonProfileToken m) :
    protectedProfileBase 0 (List.ofFn f)=1+FiniteOptionWord.noneCount f := by
  rw [protectedProfileBase_eq,Nat.zero_add,protectedProfileNoneCount_ofFn]

theorem protectedProfileInserted_ofFn {N : ℕ}
    (f : Fin N→ ProtectedSingletonProfileToken m) :
    protectedProfileInsertedCount (List.ofFn f)=N-FiniteOptionWord.noneCount f := by
  have h := protectedProfile_counts (List.ofFn f)
  rw [protectedProfileNoneCount_ofFn,List.length_ofFn] at h
  omega

theorem protectedNoneCount_le {N : ℕ} (f : Fin N→ ProtectedSingletonProfileToken m) :
    FiniteOptionWord.noneCount f ≤ N := by
  have h := protectedProfile_counts (List.ofFn f)
  rw [protectedProfileNoneCount_ofFn,List.length_ofFn] at h
  omega

section Fibers
variable (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j))

abbrev ProtectedVectorFamily (N : ℕ) :=
  Σf : Fin N→ ProtectedSingletonProfileToken m,
    ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase 0 (List.ofFn f))

noncomputable def protectedVectorsProfileEquiv :
    (ΣN : ℕ,ProtectedVectorFamily l b S (d:=d) (m:=m) N)≃
      ProtectedProfileFamily l b S 0 (d:=d) (m:=m) :=
  (Equiv.sigmaAssoc (fun (N : ℕ) (f : Fin N→ ProtectedSingletonProfileToken m)=>
    ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase 0 (List.ofFn f)))).symm.trans
    (Equiv.sigmaCongrLeft (β:=fun xs : List (ProtectedSingletonProfileToken m)=>
      ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase 0 xs))
        (List.equivSigmaTuple).symm)

theorem protectedVectorsProfileEquiv_list (N : ℕ)
    (X : ProtectedVectorFamily l b S (d:=d) (m:=m) N) :
    (protectedVectorsProfileEquiv l b S ⟨N,X⟩).1=List.ofFn X.1 := rfl

theorem protectedVectorsProfileEquiv_index
    (X : ΣN : ℕ,ProtectedVectorFamily l b S (d:=d) (m:=m) N) :
    (protectedVectorsProfileEquiv l b S X).1.length=X.1 := by
  rcases X with ⟨N,X⟩
  rw [protectedVectorsProfileEquiv_list,List.length_ofFn]

noncomputable def protectedVectorProfileAtEquiv (N : ℕ) :
    ProtectedVectorFamily l b S (d:=d) (m:=m) N≃
      {X : ProtectedProfileFamily l b S 0 (d:=d) (m:=m) //X.1.length=N} :=
  (protectedSigmaFiberEquiv (ProtectedVectorFamily l b S (d:=d) (m:=m)) N).symm.trans
    (Equiv.subtypeEquiv (protectedVectorsProfileEquiv l b S)
      (fun X=>by rw [protectedVectorsProfileEquiv_index]))

noncomputable def protectedStripAtEquiv (N : ℕ) :
    {X : ProtectedProfileFamily l b S 0 (d:=d) (m:=m) //X.1.length=N}≃
      ProtectedEndpointWord l b S (N+1) d m :=
  (Equiv.subtypeEquiv (protectedCompleteStripEquiv l b S)
    (fun X=>by rw [protectedCompleteStripEquiv_index];omega)).trans
      ((protectedSigmaFiberEquiv
        (fun k : ℕ=>{X : ProtectedEndpointWord l b S k d m //0 < k}) (N+1)).trans
        (protectedConstantSubtypeEquiv _ (by omega)))

/-- The complete finite actual positive-length fiber. Its length is N+1;
its lower base is 1+noneCount, never zero or a terminal insertion. -/
noncomputable def protectedIndependentVectorEquiv (N : ℕ) :
    ProtectedVectorFamily l b S (d:=d) (m:=m) N≃ProtectedEndpointWord l b S (N+1) d m :=
  (protectedVectorProfileAtEquiv l b S N).trans (protectedStripAtEquiv l b S N)

noncomputable local instance protectedUpperFintype (k : ℕ) :
    Fintype (ProtectedEndpointWord l b S k d m) := Fintype.ofFinite _
noncomputable local instance protectedReducedFintype (k : ℕ) :
    Fintype (ReducedProtectedEndpointWord l b S (d:=d) (m:=m) k) := Fintype.ofFinite _

/-- Includes the original SIGNED projector sector multiplier. -/
noncomputable def protectedWordNormalizer (k : ℕ) : ℝ :=
  (-(d : ℝ)⁻¹)^(j-S.card)*(d : ℝ)⁻¹^(2*((∑a,setLength l b k a)+j))

noncomputable def protectedSignedWordMass (k : ℕ) : ℝ :=
  protectedWordNormalizer l b S (d:=d) k *
    (Nat.card (ProtectedEndpointWord l b S k d m) : ℝ)

noncomputable def protectedReducedSignedWordMass (k : ℕ) : ℝ :=
  protectedWordNormalizer l b S (d:=d) k *
    (Nat.card (ReducedProtectedEndpointWord l b S (d:=d) (m:=m) k) : ℝ)

theorem protectedWordNormalizer_succ (k : ℕ) :
    protectedWordNormalizer l b S (d:=d) (k+1)=
      (d : ℝ)⁻¹^2*protectedWordNormalizer l b S (d:=d) k := by
  unfold protectedWordNormalizer
  rw [singleton_sum_length_succ]
  rw [show 2*((∑a,setLength l b k a)+1+j)=2+2*((∑a,setLength l b k a)+j) by omega,pow_add]
  ring

theorem protectedWordNormalizer_profile (i : ℕ) (xs : List (ProtectedSingletonProfileToken m)) :
    protectedWordNormalizer l b S (d:=d) (protectedProfileLength i xs)=
      (d : ℝ)⁻¹^(2*protectedProfileInsertedCount xs)*
        protectedWordNormalizer l b S (d:=d) (protectedProfileBase i xs) := by
  induction xs generalizing i with
  | nil=>simp only [protectedProfileLength,protectedProfileBase,protectedProfileInsertedCount,Nat.mul_zero,pow_zero,one_mul]
  | cons t xs ih=>cases t with
    | none=>exact ih (i+1)
    | some t=>
      change protectedWordNormalizer l b S (d:=d) (protectedProfileLength i xs+1)=_
      rw [protectedWordNormalizer_succ,ih i]
      simp only [protectedProfileBase]
      rw [protectedProfileInsertedCount,show 2*(protectedProfileInsertedCount xs+1)=
        2+2*protectedProfileInsertedCount xs by omega,pow_add]
      ring

theorem protectedWordWeight_const (z : ℝ) {N : ℕ}
    (f : Fin N→ ProtectedSingletonProfileToken m) :
    FiniteOptionWord.wordWeight (fun _ : ProtectedSingletonToken m=>z) f=
      z^(N-FiniteOptionWord.noneCount f) := by
  induction N with
  | zero=>simp [FiniteOptionWord.wordWeight,FiniteOptionWord.noneCount]
  | succ N ih=>
    have hc : FiniteOptionWord.noneCount f=FiniteOptionWord.noneDegree (f 0)+
        FiniteOptionWord.noneCount (fun a=>f a.succ) := Fin.sum_univ_succ _
    rw [FiniteOptionWord.wordWeight,Fin.prod_univ_succ]
    change FiniteOptionWord.tokenWeight (fun _ : ProtectedSingletonToken m=>z) (f 0)*
      FiniteOptionWord.wordWeight (fun _ : ProtectedSingletonToken m=>z) (fun a=>f a.succ)=_
    rw [ih,hc]
    have hn := protectedNoneCount_le (fun a=>f a.succ)
    cases hf : f 0 with
    | none=>simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,one_mul];congr 1;omega
    | some t=>
      simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,Nat.zero_add]
      rw [show N+1-FiniteOptionWord.noneCount (fun a=>f a.succ)=
        (N-FiniteOptionWord.noneCount (fun a=>f a.succ))+1 by omega,pow_succ]
      ring

theorem protectedSignedWordMass_vector (N : ℕ) :
    protectedSignedWordMass l b S (d:=d) (m:=m) (N+1)=
      ∑f : Fin N→ ProtectedSingletonProfileToken m,
        FiniteOptionWord.wordWeight (fun _ : ProtectedSingletonToken m=>(d : ℝ)⁻¹^2) f*
          protectedReducedSignedWordMass l b S (d:=d) (m:=m) (1+FiniteOptionWord.noneCount f) := by
  let : Fintype (Fin N→ ProtectedSingletonProfileToken m) := inferInstance
  have hc := Nat.card_congr (protectedIndependentVectorEquiv l b S (d:=d) (m:=m) N)
  rw [Nat.card_sigma] at hc
  unfold protectedSignedWordMass
  rw [←hc]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have hw := protectedWordNormalizer_profile l b S (d:=d) 0 (List.ofFn f)
  rw [protectedProfileLength_eq,List.length_ofFn,Nat.zero_add,
    protectedProfileInserted_ofFn] at hw
  rw [Nat.add_comm 1 N] at hw
  have hz : ((d : ℝ)⁻¹^2)^(N-FiniteOptionWord.noneCount f)=
      (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f)) :=
    (pow_mul (d : ℝ)⁻¹ 2 (N-FiniteOptionWord.noneCount f)).symm
  rw [hw,protectedWordWeight_const,hz]
  rw [protectedProfileBase_ofFn]
  unfold protectedReducedSignedWordMass
  ring

theorem protectedWeightedWord_group (w : ProtectedSingletonToken m→ℝ)
    (N : ℕ) (H : ℕ→ℝ) :
    (∑f : Fin N→ ProtectedSingletonProfileToken m,
      FiniteOptionWord.wordWeight w f*H (FiniteOptionWord.noneCount f))=
      ∑k : Fin (N+1),(N.choose k.val : ℝ)*(∑a : ProtectedSingletonToken m,w a)^(N-k.val)*H k.val := by
  have hsplit (f : Fin N→ ProtectedSingletonProfileToken m) :
      FiniteOptionWord.wordWeight w f*H (FiniteOptionWord.noneCount f)=
        ∑k : Fin (N+1),if FiniteOptionWord.noneCount f=k.val then
          FiniteOptionWord.wordWeight w f*H k.val else 0 := by
    let a : Fin (N+1) := ⟨FiniteOptionWord.noneCount f,by have hn:=protectedNoneCount_le f;omega⟩
    rw [Finset.sum_eq_single a]
    · simp [a]
    · intro k _ hka
      rw [ite_eq_right (by intro he;exact hka (Fin.ext he.symm))]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hs := FiniteOptionWord.signed_word_coefficient w N k.val
  rw [←hs,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> simp_all

/-- Complete signed finite profile coefficient. Every source/Gram label
is part of an ACTUAL word; only the genuine codec precedes regrouping. -/
theorem protectedSignedWordMass_binomial_succ (N : ℕ) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    protectedSignedWordMass l b S (d:=d) (m:=m) (N+1)=
      ∑k : Fin (N+1),(N.choose k.val : ℝ)*γ^(N-k.val)*
        protectedReducedSignedWordMass l b S (d:=d) (m:=m) (k.val+1) := by
  rw [protectedSignedWordMass_vector]
  have hs : (∑a : ProtectedSingletonToken m,(d : ℝ)⁻¹^2)=γ := by
    rw [Finset.sum_const,Finset.card_univ,protectedProfile_token_card,nsmul_eq_mul]
    rw [←hcal]
    push_cast
    simp only [div_eq_mul_inv,inv_pow]
    ring
  have hg := protectedWeightedWord_group (m:=m)
    (fun _ : ProtectedSingletonToken m=>(d : ℝ)⁻¹^2) N
    (fun k=>protectedReducedSignedWordMass l b S (d:=d) (m:=m) (1+k))
  rw [hs] at hg
  simpa only [Nat.add_comm 1] using hg

theorem protectedSignedWordMass_binomial (L : ℕ) (hL : 0 < L) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    protectedSignedWordMass l b S (d:=d) (m:=m) L=
      ∑k : Fin L,((L-1).choose k.val : ℝ)*γ^(L-(k.val+1))*
        protectedReducedSignedWordMass l b S (d:=d) (m:=m) (k.val+1) := by
  cases L with
  | zero=>omega
  | succ N=>simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.add_sub_add_right] using
      protectedSignedWordMass_binomial_succ l b S N hcal

/-- The zero-length sector is separate, with no actual interior site. -/
theorem protectedSignedWordMass_zero :
    protectedSignedWordMass l b S (d:=d) (m:=m) 0=
      protectedReducedSignedWordMass l b S (d:=d) (m:=m) 0 := by
  unfold protectedSignedWordMass protectedReducedSignedWordMass
  rw [Nat.card_congr (protectedZeroReducedWordEquiv l b S (d:=d) (m:=m))]

noncomputable local instance protectedRawFintype (k : ℕ) :
    Fintype (SchurEndpointRawPairing (setLength l b k)) := Fintype.ofFinite _

/-- The raw selector still names only actual strict interior rows. -/
def StrictInteriorReducedRaw (k : ℕ) (P : SchurEndpointRawPairing (setLength l b k)) : Prop :=
  ∀q : Fin k,q.val+1 < k→¬PhysicalRowIsSingleton P (selectedPhysicalRow l b k q.succ)

noncomputable def protectedSelectedSignedRawMass (k : ℕ) : ℝ :=
  ∑P : SchurEndpointRawPairing (setLength l b k),
    if LeadingFreeCentered _ P then signedEndpointSectorKernel P S d m else 0

noncomputable def protectedReducedSignedRawMass (k : ℕ) : ℝ :=
  ∑P : SchurEndpointRawPairing (setLength l b k),
    if LeadingFreeCentered _ P ∧StrictInteriorReducedRaw l b k P then signedEndpointSectorKernel P S d m else 0

theorem protectedSelectedSignedRawMass_eq_words (k : ℕ) :
    protectedSelectedSignedRawMass l b S (d:=d) (m:=m) k=
      protectedSignedWordMass l b S (d:=d) (m:=m) k := by
  simpa only [protectedSelectedSignedRawMass,protectedSignedWordMass,
    protectedWordNormalizer,ProtectedEndpointWord] using
    (sum_signedEndpointSectorKernel_eq_word_card (d:=d) (m:=m) (setLength l b k) S
      (LeadingFreeCentered (setLength l b k)))

private def protectedReducedWordSelectorEquiv (k : ℕ) :
    ReducedProtectedEndpointWord l b S (d:=d) (m:=m) k≃
      {X : EndpointNumericWord (setLength l b k) S d m //
        LeadingFreeCentered _ X.1 ∧StrictInteriorReducedRaw l b k X.1} where
  toFun X := ⟨X.val.val,⟨X.val.property,X.property⟩⟩
  invFun X := ⟨⟨X.val,X.property.1⟩,X.property.2⟩
  left_inv X := by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv X := by apply Subtype.ext;rfl

theorem protectedReducedSignedRawMass_eq_words (k : ℕ) :
    protectedReducedSignedRawMass l b S (d:=d) (m:=m) k=
      protectedReducedSignedWordMass l b S (d:=d) (m:=m) k := by
  have h := sum_signedEndpointSectorKernel_eq_word_card (d:=d) (m:=m) (setLength l b k) S
    (fun P=>LeadingFreeCentered _ P ∧StrictInteriorReducedRaw l b k P)
  rw [←Nat.card_congr (protectedReducedWordSelectorEquiv l b S (d:=d) (m:=m) k)] at h
  simpa only [protectedReducedSignedRawMass,protectedReducedSignedWordMass,
    protectedWordNormalizer] using h

theorem protectedSelectedSignedRawMass_binomial (L : ℕ) (hL : 0 < L) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    protectedSelectedSignedRawMass l b S (d:=d) (m:=m) L=
      ∑k : Fin L,((L-1).choose k.val : ℝ)*γ^(L-(k.val+1))*
        protectedReducedSignedRawMass l b S (d:=d) (m:=m) (k.val+1) := by
  rw [protectedSelectedSignedRawMass_eq_words,protectedSignedWordMass_binomial l b S L hL hcal]
  apply Finset.sum_congr rfl
  intro k _
  rw [protectedReducedSignedRawMass_eq_words]

theorem protectedSelectedSignedRawMass_zero :
    protectedSelectedSignedRawMass l b S (d:=d) (m:=m) 0=
      protectedReducedSignedRawMass l b S (d:=d) (m:=m) 0 := by
  rw [protectedSelectedSignedRawMass_eq_words,protectedReducedSignedRawMass_eq_words,
    protectedSignedWordMass_zero]

end Fibers
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `protected_other_copy_rows` -/

section

/-! INERT70. Previously reduced copies are preserved by the TRUE old-row
map of a selected singleton, and the complete terminal interior condition
implies physical NoSingletonRows only with an actual numeric witness and
EveryCross. No property is inferred from bare centered crossing. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength setLength_other)
variable {j n d m : ℕ}

/-- The exact original strict-interior rows of one actual copy. -/
def CopyInteriorReduced (L : Fin j→ℕ) (c : Fin j) (P : SchurEndpointRawPairing L) : Prop :=
  ∀q : Fin (L c),q.val+1 < L c→¬PhysicalRowIsSingleton P ⟨c,q.succ⟩

private noncomputable def nativeOtherPhysicalRow (l : Fin j→ℕ) (b c : Fin j)
    (hc : c≠b) (k : ℕ) (q : Fin (l c+1)) : Row (setLength l b k) :=
  ⟨c,⟨q.val,by simpa only [setLength_other l b c k hc] using q.isLt⟩⟩

theorem singletonActualOldRow_other (l : Fin j→ℕ) (b c : Fin j) (hc : c≠b)
    (e : Fin n) (q : Fin (l c+1)) :
    singletonActualOldRow l b e (nativeOtherPhysicalRow l b c hc n q)=
      nativeOtherPhysicalRow l b c hc (n+1) q := by
  let a : RetainedRow l b := .inr ⟨⟨c,hc⟩,q⟩
  have hlo : rowEquiv l b n (.inl a)=nativeOtherPhysicalRow l b c hc n q := rfl
  rw [←hlo]
  unfold singletonActualOldRow
  rw [Equiv.symm_apply_apply]
  change rowEquiv l b (n+1)
    (StationaryGramSource.rowEquiv (t:=1) e.castSucc (.inl (.inl a)))=_
  rw [StationaryGramSource.rowEquiv_source]
  rfl

/-- Actual old-row stability, not a newly supplied row-class invariant. -/
theorem singleton_other_row_singleton_iff (l : Fin j→ℕ) (b c : Fin j) (hc : c≠b)
    (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : SchurEndpointRawPairing (setLength l b n)) (q : Fin (l c+1)) :
    PhysicalRowIsSingleton (EndpointInterior.rawInsert l b e π P)
      (nativeOtherPhysicalRow l b c hc (n+1) q) ↔
      PhysicalRowIsSingleton P (nativeOtherPhysicalRow l b c hc n q) := by
  rw [←singletonActualOldRow_other l b c hc e q]
  exact singletonActualOldRow_singleton_iff l b e π P _

theorem singleton_other_copyInteriorReduced_iff (l : Fin j→ℕ) (b c : Fin j) (hc : c≠b)
    (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : SchurEndpointRawPairing (setLength l b n)) :
    CopyInteriorReduced (setLength l b (n+1)) c (EndpointInterior.rawInsert l b e π P) ↔
      CopyInteriorReduced (setLength l b n) c P := by
  have hlo := setLength_other l b c n hc
  have hup := setLength_other l b c (n+1) hc
  constructor <;> intro h q hq
  · let a : Fin (l c) := Fin.cast hlo q
    let au : Fin (setLength l b (n+1) c) := Fin.cast hup.symm a
    have hu := h au (by simpa only [au,a,hup,hlo,Fin.val_cast] using hq)
    have hh := singleton_other_row_singleton_iff l b c hc e π P a.succ
    have hL : nativeOtherPhysicalRow l b c hc n a.succ=
        (⟨c,q.succ⟩ : Row (setLength l b n)) := by
      apply Sigma.ext rfl
      apply heq_of_eq
      exact Fin.ext (by simp only [nativeOtherPhysicalRow,a,Fin.val_succ,Fin.val_cast])
    have hU : nativeOtherPhysicalRow l b c hc (n+1) a.succ=
        (⟨c,au.succ⟩ : Row (setLength l b (n+1))) := by
      apply Sigma.ext rfl
      apply heq_of_eq
      exact Fin.ext (by simp only [nativeOtherPhysicalRow,Fin.val_succ])
    have hr := (not_congr hh).mp (by rw [hU];exact hu)
    rw [hL] at hr
    exact hr
  · let a : Fin (l c) := Fin.cast hup q
    let al : Fin (setLength l b n c) := Fin.cast hlo.symm a
    have hl := h al (by simpa only [al,a,hup,hlo,Fin.val_cast] using hq)
    have hh := singleton_other_row_singleton_iff l b c hc e π P a.succ
    have hL : nativeOtherPhysicalRow l b c hc n a.succ=
        (⟨c,al.succ⟩ : Row (setLength l b n)) := by
      apply Sigma.ext rfl
      apply heq_of_eq
      exact Fin.ext (by simp only [nativeOtherPhysicalRow,Fin.val_succ])
    have hU : nativeOtherPhysicalRow l b c hc (n+1) a.succ=
        (⟨c,q.succ⟩ : Row (setLength l b (n+1))) := by
      apply Sigma.ext rfl
      apply heq_of_eq
      exact Fin.ext (by simp only [nativeOtherPhysicalRow,a,Fin.val_succ,Fin.val_cast])
    have hr := (not_congr hh).mpr (by rw [hL];exact hl)
    rw [hU] at hr
    exact hr

/-- Full physical-row regularity follows only at the ALL-copy terminal,
using the actual original numerical labels to discharge endpoint rows. -/
theorem allCopyInteriorReduced_physicalRows (L : Fin j→ℕ)
    (P : SchurEndpointRawPairing L) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hc : EverySchurEndpointGroupCrosses P)
    (hr : ∀c,CopyInteriorReduced L c P) :
    ∀a : Row L,∃v : Row L,v≠a ∧rowSetoid P v a := by
  apply (all_rows_have_other_iff_strict_interior L X.samples X.gram X.root P
    X.preserving X.gram_distinct hc).mpr
  intro c q h0 hq
  let a : Fin (L c) := ⟨q.val-1,by omega⟩
  have he : a.succ=q := Fin.ext (by dsimp only [a,Fin.val_succ];omega)
  have hn := hr c a (by dsimp only [a];omega)
  rw [he] at hn
  unfold PhysicalRowIsSingleton at hn
  push Not at hn
  obtain ⟨v,hrel,hne⟩ := hn
  exact ⟨v,hne,hrel⟩

theorem allCopyInteriorReduced_multiWalkRows (L : Fin j→ℕ)
    (P : SchurEndpointRawPairing L) (S : Finset (Fin j))
    (X : NumericSectorLabels P S d m) (hc : EverySchurEndpointGroupCrosses P)
    (hr : ∀c,CopyInteriorReduced L c P) :
    MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j)
      L (multiWalkRawEquiv L P) :=
  (multiWalk_noSingletonRows_iff L P).mpr
    (allCopyInteriorReduced_physicalRows L P S X hc hr)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `protected_partial_family` -/

section

/-! INERT71. Restrict the EXISTING protected strict-interior profile
codec to the actual previously reduced original copies. Both zero-length
and positive-length fibers retain global NoLeading and the actual
centered numerical word. No new parser or supplied invariant. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength setLength_same)
variable {j d m : ℕ}

abbrev CopyReducedOn (R : Finset (Fin j)) (L : Fin j→ℕ)
    (P : SchurEndpointRawPairing L) := ∀c∈R,CopyInteriorReduced L c P

abbrev PartialProtectedEndpointWord (S R : Finset (Fin j)) (L : Fin j→ℕ) :=
  {X : EndpointNumericWord L S d m //LeadingFreeCentered L X.1 ∧CopyReducedOn R L X.1}

private def partialProtectedWordSigmaFiberEquiv {A : Type*} (B : A→ Type*) (a : A) :
    {X : Sigma B //X.1=a}≃B a where
  toFun X:=X.property ▸ X.val.2
  invFun X:=⟨⟨a,X⟩,rfl⟩
  left_inv X:=by rcases X with ⟨⟨b,X⟩,h⟩;cases h;rfl
  right_inv X:=rfl

private def partialProtectedConstantSubtypeEquiv (A : Type*) {p : Prop} (hp : p) :
    {X : A //p}≃A where
  toFun X:=X.val
  invFun X:=⟨X,hp⟩
  left_inv X:=by apply Subtype.ext;rfl
  right_inv X:=rfl

private theorem selectedPhysicalRow_original (l : Fin j→ℕ) (b : Fin j) (k : ℕ)
    (q : Fin (k+1)) :
    selectedPhysicalRow l b k q=
      (⟨b,⟨q.val,by simpa only [setLength_same] using q.isLt⟩⟩ : Row (setLength l b k)) := rfl

/-- The strict68 predicate is precisely the actual original copy rows;
only the genuine selected-length equality casts are needed. -/
theorem copyInteriorReduced_selected_iff (l : Fin j→ℕ) (b : Fin j) (k : ℕ)
    (P : SchurEndpointRawPairing (setLength l b k)) :
    CopyInteriorReduced (setLength l b k) b P ↔StrictInteriorReducedRaw l b k P := by
  let h := setLength_same l b k
  constructor
  · intro hr q hq
    let a : Fin (setLength l b k b) := Fin.cast h.symm q
    have ha := hr a (by simpa only [a,h,Fin.val_cast] using hq)
    have he : (⟨b,a.succ⟩ : Row (setLength l b k))=selectedPhysicalRow l b k q.succ := by
      rw [selectedPhysicalRow_original]
      apply Sigma.ext rfl
      apply heq_of_eq
      apply Fin.ext
      rfl
    simpa only [he] using ha
  · intro hr q hq
    let a : Fin k := Fin.cast h q
    have ha := hr a (by simpa only [a,h,Fin.val_cast] using hq)
    have he : selectedPhysicalRow l b k a.succ=(⟨b,q.succ⟩ : Row (setLength l b k)) := by
      rw [selectedPhysicalRow_original]
      apply Sigma.ext rfl
      apply heq_of_eq
      apply Fin.ext
      rfl
    simpa only [he] using ha

section PartialProfile
variable (l : Fin j→ℕ) (b : Fin j) (S R : Finset (Fin j)) (hb : b∉R)

/-- The writer's original old-row map transports EVERY earlier copy,
including all its strict-interior rows and their exact singleton status. -/
theorem protectedProfileWriter_other_reduced_iff (c : Fin j) (hc : c≠b)
    (i : ℕ) (xs : List (ProtectedSingletonProfileToken m))
    (X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase i xs)) :
    CopyInteriorReduced (setLength l b (protectedProfileLength i xs)) c
      (protectedProfileWriter l b S i xs X).val.1 ↔
      CopyInteriorReduced (setLength l b (protectedProfileBase i xs)) c X.val.val.1 := by
  induction xs generalizing i with
  | nil=>rfl
  | cons t xs ih=>cases t with
    | none=>exact ih (i+1) X
    | some t=>
      let e : Fin (protectedProfileLength i xs) :=
        ⟨i,by have he:=protectedProfileLength_ge i xs;omega⟩
      change CopyInteriorReduced (setLength l b (protectedProfileLength i xs+1)) c
        (protectedSingletonWord l b S e (t.1,(protectedProfileWriter l b S i xs X,t.2))).val.1 ↔_
      rw [protectedSingletonWord_raw]
      exact (singleton_other_copyInteriorReduced_iff l b c hc e t.1
        (protectedProfileWriter l b S i xs X).val.1).trans (ih i X)

include hb in
theorem protectedProfileWriter_reducedOn_iff
    (i : ℕ) (xs : List (ProtectedSingletonProfileToken m))
    (X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase i xs)) :
    CopyReducedOn R (setLength l b (protectedProfileLength i xs))
      (protectedProfileWriter l b S i xs X).val.1 ↔
      CopyReducedOn R (setLength l b (protectedProfileBase i xs)) X.val.val.1 := by
  constructor <;> intro h c hc
  · have hcb : c≠b := by intro he;subst c;exact hb hc
    exact (protectedProfileWriter_other_reduced_iff l b S c hcb i xs X).mp (h c hc)
  · have hcb : c≠b := by intro he;subst c;exact hb hc
    exact (protectedProfileWriter_other_reduced_iff l b S c hcb i xs X).mpr (h c hc)

abbrev PartialProtectedProfileFamily (i : ℕ) :=
  Σxs : List (ProtectedSingletonProfileToken m),
    {X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase i xs) //
      CopyReducedOn R (setLength l b (protectedProfileBase i xs)) X.val.val.1}

private noncomputable def partialProtectedProfileSubtypeEquiv (i : ℕ) :
    PartialProtectedProfileFamily l b S R (d:=d) (m:=m) i≃
      {X : ProtectedProfileFamily l b S i (d:=d) (m:=m) //
        CopyReducedOn R (setLength l b (protectedProfileBase i X.1)) X.2.val.val.1} where
  toFun X:=⟨⟨X.1,X.2.val⟩,X.2.property⟩
  invFun X:=⟨X.val.1,⟨X.val.2,X.property⟩⟩
  left_inv X:=by rcases X with ⟨xs,⟨X,h⟩⟩;rfl
  right_inv X:=by rcases X with ⟨⟨xs,X⟩,h⟩;rfl

private noncomputable def partialProtectedPositiveSubtypeEquiv :
    {Y : (Σk : ℕ,{X : ProtectedEndpointWord l b S k d m //0 < k}) //
      CopyReducedOn R (setLength l b Y.1) Y.2.val.val.1}≃
    (Σk : ℕ,{X : PartialProtectedEndpointWord (d:=d) (m:=m) S R (setLength l b k) //0 < k}) where
  toFun Y:=⟨Y.val.1,⟨⟨Y.val.2.val.val,Y.val.2.val.property,Y.property⟩,Y.val.2.property⟩⟩
  invFun Y:=⟨⟨Y.1,⟨⟨Y.2.val.val,Y.2.val.property.1⟩,Y.2.property⟩⟩,Y.2.val.property.2⟩
  left_inv Y:=by rcases Y with ⟨⟨k,⟨⟨X,hL⟩,hk⟩⟩,hR⟩;rfl
  right_inv Y:=by rcases Y with ⟨k,⟨⟨X,hL,hR⟩,hk⟩⟩;rfl

/-- This reuses the complete strict68 scanner/reader, merely restricting
its genuine domain and codomain through the proved old-row iff. -/
noncomputable def partialProtectedCompleteStripEquiv :
    PartialProtectedProfileFamily l b S R (d:=d) (m:=m) 0≃
      (Σk : ℕ,{X : PartialProtectedEndpointWord (d:=d) (m:=m) S R (setLength l b k) //0 < k}) :=
  (partialProtectedProfileSubtypeEquiv l b S R 0).trans
    (((protectedCompleteStripEquiv l b S).subtypeEquiv
      (fun X=>(protectedProfileWriter_reducedOn_iff l b S R hb 0 X.1 X.2).symm)).trans
        (partialProtectedPositiveSubtypeEquiv l b S R))

theorem partialProtectedCompleteStripEquiv_index
    (X : PartialProtectedProfileFamily l b S R (d:=d) (m:=m) 0) :
    (partialProtectedCompleteStripEquiv l b S R hb X).1=1+X.1.length :=
  protectedCompleteStripEquiv_index l b S ⟨X.1,X.2.val⟩

abbrev PartialProtectedVectorFamily (N : ℕ) :=
  Σf : Fin N→ ProtectedSingletonProfileToken m,
    {X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m)
        (protectedProfileBase 0 (List.ofFn f)) //
      CopyReducedOn R (setLength l b (protectedProfileBase 0 (List.ofFn f))) X.val.val.1}

noncomputable def partialProtectedVectorsProfileEquiv :
    (ΣN : ℕ,PartialProtectedVectorFamily l b S R (d:=d) (m:=m) N)≃
      PartialProtectedProfileFamily l b S R (d:=d) (m:=m) 0 :=
  (Equiv.sigmaAssoc (fun (N : ℕ) (f : Fin N→ ProtectedSingletonProfileToken m)=>
    {X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase 0 (List.ofFn f)) //
      CopyReducedOn R (setLength l b (protectedProfileBase 0 (List.ofFn f))) X.val.val.1})).symm.trans
        (Equiv.sigmaCongrLeft (β:=fun xs : List (ProtectedSingletonProfileToken m)=>
          {X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) (protectedProfileBase 0 xs) //
            CopyReducedOn R (setLength l b (protectedProfileBase 0 xs)) X.val.val.1})
          (List.equivSigmaTuple).symm)

theorem partialProtectedVectorsProfileEquiv_index
    (X : ΣN : ℕ,PartialProtectedVectorFamily l b S R (d:=d) (m:=m) N) :
    (partialProtectedVectorsProfileEquiv l b S R X).1.length=X.1 := by
  rcases X with ⟨N,f,Y⟩
  change (List.ofFn f).length=N
  exact List.length_ofFn

noncomputable def partialProtectedVectorProfileAtEquiv (N : ℕ) :
    PartialProtectedVectorFamily l b S R (d:=d) (m:=m) N≃
      {X : PartialProtectedProfileFamily l b S R (d:=d) (m:=m) 0 //X.1.length=N} :=
  (partialProtectedWordSigmaFiberEquiv (PartialProtectedVectorFamily l b S R (d:=d) (m:=m)) N).symm.trans
    ((partialProtectedVectorsProfileEquiv l b S R).subtypeEquiv
      (fun X=>by rw [partialProtectedVectorsProfileEquiv_index]))

noncomputable def partialProtectedStripAtEquiv (N : ℕ) :
    {X : PartialProtectedProfileFamily l b S R (d:=d) (m:=m) 0 //X.1.length=N}≃
      PartialProtectedEndpointWord (d:=d) (m:=m) S R (setLength l b (N+1)) :=
  ((partialProtectedCompleteStripEquiv l b S R hb).subtypeEquiv
    (fun X=>by rw [partialProtectedCompleteStripEquiv_index];omega)).trans
      ((partialProtectedWordSigmaFiberEquiv
        (fun k : ℕ=>{X : PartialProtectedEndpointWord (d:=d) (m:=m) S R (setLength l b k) //0 < k})
          (N+1)).trans (partialProtectedConstantSubtypeEquiv _ (by omega)))

omit hb in
/-- Own selected strict-interior reduction and the previous-copy rows
are exactly insert b R; all numerical labels are kept unchanged. -/
noncomputable def partialProtectedReducedWordEquiv (k : ℕ) :
    {X : ReducedProtectedEndpointWord l b S (d:=d) (m:=m) k //
      CopyReducedOn R (setLength l b k) X.val.val.1}≃
      PartialProtectedEndpointWord (d:=d) (m:=m) S (insert b R) (setLength l b k) where
  toFun X:=⟨X.val.val.val,X.val.val.property,by
    intro c hc
    rcases Finset.mem_insert.mp hc with hcb|hc
    · subst c
      exact (copyInteriorReduced_selected_iff l b k X.val.val.val.1).mpr X.val.property
    · exact X.property c hc⟩
  invFun X:=⟨⟨⟨X.val,X.property.1⟩,
    (copyInteriorReduced_selected_iff l b k X.val.1).mp
      (X.property.2 b (Finset.mem_insert_self _ _))⟩,
        fun c hc=>X.property.2 c (Finset.mem_insert_of_mem hc)⟩
  left_inv X:=by apply Subtype.ext;apply Subtype.ext;apply Subtype.ext;rfl
  right_inv X:=by apply Subtype.ext;rfl

/-- Positive-length actual fixed fiber: exactly N profile positions,
base 1+noneCount, only strict-interior Some insertions. -/
noncomputable def partialProtectedIndependentVectorEquiv (N : ℕ) :
    (Σf : Fin N→ ProtectedSingletonProfileToken m,
      PartialProtectedEndpointWord (d:=d) (m:=m) S (insert b R)
        (setLength l b (protectedProfileBase 0 (List.ofFn f))))≃
      PartialProtectedEndpointWord (d:=d) (m:=m) S R (setLength l b (N+1)) :=
  (Equiv.sigmaCongrRight (fun f=>(partialProtectedReducedWordEquiv l b S R
    (protectedProfileBase 0 (List.ofFn f))).symm)).trans
      ((partialProtectedVectorProfileAtEquiv l b S R N).trans
        (partialProtectedStripAtEquiv l b S R hb N))

omit hb in
/-- Zero length contains NO interior scanner position and NO token. -/
noncomputable def partialProtectedZeroEquiv :
    (Σ_ : Unit,PartialProtectedEndpointWord (d:=d) (m:=m) S (insert b R) (setLength l b 0))≃
      PartialProtectedEndpointWord (d:=d) (m:=m) S R (setLength l b 0) where
  toFun X:=⟨X.2.val,X.2.property.1,fun c hc=>X.2.property.2 c (Finset.mem_insert_of_mem hc)⟩
  invFun X:=⟨(),⟨X.val,X.property.1,by
    intro c hc
    rcases Finset.mem_insert.mp hc with hcb|hc
    · subst c
      apply (copyInteriorReduced_selected_iff l b 0 X.val.1).mpr
      intro q
      exact Fin.elim0 q
    · exact X.property.2 c hc⟩⟩
  left_inv X:=by rcases X with ⟨⟨⟩,X⟩;apply Sigma.ext rfl;apply heq_of_eq;apply Subtype.ext;rfl
  right_inv X:=by apply Subtype.ext;rfl
end PartialProfile

/-- The actual profile carrier makes the protected L=0 sector explicit. -/
def ProtectedFixedProfile (m : ℕ) : ℕ→ Type
  | 0=>Unit
  | N+1=>Fin N→ ProtectedSingletonProfileToken m

def protectedFixedLowerLength : (n : ℕ)→ ProtectedFixedProfile m n→ℕ
  | 0,_=>0
  | N+1,f=>protectedProfileBase 0 (List.ofFn f)

theorem protectedFixedLowerLength_le (n : ℕ) (f : ProtectedFixedProfile m n) :
    protectedFixedLowerLength n f ≤ n := by
  cases n with
  | zero=>exact Nat.le_refl _
  | succ N=>
    change Fin N→ ProtectedSingletonProfileToken m at f
    change protectedProfileBase 0 (List.ofFn f) ≤ N+1
    have h := protectedProfileBase_le_length 0 (List.ofFn f)
    have hlen : (List.ofFn f).length=N := List.length_ofFn
    rw [protectedProfileLength_eq,hlen] at h
    omega

noncomputable def partialProtectedFixedLengthEquiv (l : Fin j→ℕ) (b : Fin j)
    (S R : Finset (Fin j)) (hb : b∉R) : (n : ℕ)→
    (Σf : ProtectedFixedProfile m n,
      PartialProtectedEndpointWord (d:=d) (m:=m) S (insert b R)
        (setLength l b (protectedFixedLowerLength n f)))≃
      PartialProtectedEndpointWord (d:=d) (m:=m) S R (setLength l b n)
  | 0=>by
    change (Σ_ : Unit,PartialProtectedEndpointWord (d:=d) (m:=m) S (insert b R)
      (setLength l b 0))≃PartialProtectedEndpointWord (d:=d) (m:=m) S R (setLength l b 0)
    exact partialProtectedZeroEquiv l b S R
  | N+1=>partialProtectedIndependentVectorEquiv l b S R hb N

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end
