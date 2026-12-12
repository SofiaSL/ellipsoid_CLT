import graph.offdiag.schur.endpoint.protected_root_gap_composition
import graph.offdiag.schur.endpoint.native_all_copy_signed_mass
import graph.finite.row_slot_substitution_no_return
import graph.finite.native
import graph.mp.series_coefficient_support

/-!
# Root response matrix product

This module collects the following parts, each in its own section:

- `protected_signed_iteration`: INERT71. Normalized SIGNED protected profile mass on the genuine ReducedOn R family. The local equivalence, not a repeated R=empty rule, justifies every later copy. Zero length and positive binomial s
- `root_response_box`: INERT71. Actual native/protected scalar transforms on ONE literal finite polynomial degree box. The matrices have exact lower triangular support, so the ambient box creates no new profile or cutoff fa
- `root_response_matrix_product`: INERT71. Exact local matrix product of the genuine leading forest and protected strict-interior singleton transforms. The k=0 column is the actual root-tree T. All coefficients remain signed.
-/

/-! ## `protected_signed_iteration` -/

section

/-! INERT71. Normalized SIGNED protected profile mass on the genuine
ReducedOn R family. The local equivalence, not a repeated R=empty rule,
justifies every later copy. Zero length and positive binomial sectors
are kept separate, with the original projector sign unchanged. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
variable {j d m : ℕ}

noncomputable local instance partialProtectedMassWordFintype
    (S R : Finset (Fin j)) (L : Fin j→ℕ) :
    Fintype (PartialProtectedEndpointWord (d:=d) (m:=m) S R L) := Fintype.ofFinite _
noncomputable local instance partialProtectedMassRawFintype (L : Fin j→ℕ) :
    Fintype (SchurEndpointRawPairing L) := Fintype.ofFinite _

noncomputable def protectedPartialSignedMass (S R : Finset (Fin j)) (L : Fin j→ℕ) : ℝ :=
  ((-(d : ℝ)⁻¹)^(j-S.card)*(d : ℝ)⁻¹^(2*((∑b,L b)+j)))*
    (Nat.card (PartialProtectedEndpointWord (d:=d) (m:=m) S R L) : ℝ)

noncomputable def protectedPartialSignedRawMass (S R : Finset (Fin j)) (L : Fin j→ℕ) : ℝ :=
  ∑P : SchurEndpointRawPairing L,
    if LeadingFreeCentered L P ∧CopyReducedOn R L P then signedEndpointSectorKernel P S d m else 0

theorem protectedPartialSignedRawMass_eq_words (S R : Finset (Fin j)) (L : Fin j→ℕ) :
    protectedPartialSignedRawMass (d:=d) (m:=m) S R L=
      protectedPartialSignedMass (d:=d) (m:=m) S R L := by
  simpa only [protectedPartialSignedRawMass,protectedPartialSignedMass,PartialProtectedEndpointWord] using
    (sum_signedEndpointSectorKernel_eq_word_card (d:=d) (m:=m) L S
      (fun P=>LeadingFreeCentered L P ∧CopyReducedOn R L P))

section Step
variable (l : Fin j→ℕ) (b : Fin j) (S R : Finset (Fin j)) (hb : b∉R)

include hb in
/-- Exact actual complete finite normalized profile fiber with all prior
copy reductions retained. d=0 or m=0 does not require a separate premise. -/
theorem protectedPartialSignedMass_vector (N : ℕ) :
    protectedPartialSignedMass (d:=d) (m:=m) S R (setLength l b (N+1))=
      ∑f : Fin N→ ProtectedSingletonProfileToken m,
        FiniteOptionWord.wordWeight (fun _ : ProtectedSingletonToken m=>(d : ℝ)⁻¹^2) f*
          protectedPartialSignedMass (d:=d) (m:=m) S (insert b R)
            (setLength l b (1+FiniteOptionWord.noneCount f)) := by
  have hc := Nat.card_congr (partialProtectedIndependentVectorEquiv l b S R hb
    (d:=d) (m:=m) N)
  rw [Nat.card_sigma] at hc
  unfold protectedPartialSignedMass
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
  change protectedWordNormalizer l b S (d:=d) (N+1)*
    (Nat.card (PartialProtectedEndpointWord (d:=d) (m:=m) S (insert b R)
      (setLength l b (protectedProfileBase 0 (List.ofFn f)))) : ℝ)=_
  rw [hw,protectedWordWeight_const,hz,protectedProfileBase_ofFn]
  unfold protectedWordNormalizer
  ring

include hb in
/-- True ReducedOn R -> insert b R binomial mass, not the R=empty rule
repeated without preserving earlier-copy row constraints. -/
theorem protectedPartialSignedMass_binomial_succ (N : ℕ) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    protectedPartialSignedMass (d:=d) (m:=m) S R (setLength l b (N+1))=
      ∑k : Fin (N+1),(N.choose k.val : ℝ)*γ^(N-k.val)*
        protectedPartialSignedMass (d:=d) (m:=m) S (insert b R) (setLength l b (k.val+1)) := by
  rw [protectedPartialSignedMass_vector l b S R hb]
  have hs : (∑a : ProtectedSingletonToken m,(d : ℝ)⁻¹^2)=γ := by
    rw [Finset.sum_const,Finset.card_univ,protectedProfile_token_card,nsmul_eq_mul]
    rw [←hcal]
    push_cast
    simp only [div_eq_mul_inv,inv_pow]
    ring
  have hg := protectedWeightedWord_group (m:=m)
    (fun _ : ProtectedSingletonToken m=>(d : ℝ)⁻¹^2) N
    (fun k=>protectedPartialSignedMass (d:=d) (m:=m) S (insert b R) (setLength l b (1+k)))
  rw [hs] at hg
  simpa only [Nat.add_comm 1] using hg

/-- Separate true zero-length sector, with no profile coordinate or
singleton token. Its actual row reduction at b is vacuous. -/
theorem protectedPartialSignedMass_zero :
    protectedPartialSignedMass (d:=d) (m:=m) S R (setLength l b 0)=
      protectedPartialSignedMass (d:=d) (m:=m) S (insert b R) (setLength l b 0) := by
  have hc := Nat.card_congr (partialProtectedZeroEquiv l b S R (d:=d) (m:=m))
  simp only [Nat.card_sigma,Fintype.sum_unique] at hc
  unfold protectedPartialSignedMass
  rw [hc]
end Step

/-- The exact protected finite scalar transform. Positive L has k>=1;
L=0 has the single unchanged reduced0 term. -/
noncomputable def protectedActualTransform (γ : ℝ) (b : Fin j)
    (f : (Fin j→ℕ)→ℝ) (L : Fin j→ℕ) : ℝ :=
  match L b with
  | 0=>f L
  | N+1=>∑k : Fin (N+1),(N.choose k.val : ℝ)*γ^(N-k.val)*f (setLength L b (k.val+1))

noncomputable def protectedActualIterate (γ : ℝ) :
    List (Fin j)→((Fin j→ℕ)→ℝ)→(Fin j→ℕ)→ℝ
  | [],f,L=>f L
  | b::bs,f,L=>protectedActualTransform γ b (protectedActualIterate γ bs f) L

theorem protectedPartialSignedMass_step (S R : Finset (Fin j)) (L : Fin j→ℕ)
    (b : Fin j) (hb : b∉R) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    protectedPartialSignedMass (d:=d) (m:=m) S R L=
      protectedActualTransform γ b (protectedPartialSignedMass (d:=d) (m:=m) S (insert b R)) L := by
  cases hn : L b with
  | zero=>
    have he : setLength L b 0=L := by rw [←hn];exact SchurSourcePhysical.Stationary.setLength_restore L b
    simpa only [protectedActualTransform,hn,he] using
      (protectedPartialSignedMass_zero L b S R (d:=d) (m:=m))
  | succ N=>
    have he : setLength L b (N+1)=L := by rw [←hn];exact SchurSourcePhysical.Stationary.setLength_restore L b
    simpa only [protectedActualTransform,hn,he] using
      (protectedPartialSignedMass_binomial_succ L b S R hb (d:=d) (m:=m) N hcal)

/-- Complete actual signed all-copy protected iteration. All original
proper labels, source signs and profile selectors are still coupled. -/
theorem protectedPartialSignedMass_iterate (S R : Finset (Fin j))
    (bs : List (Fin j)) (hbs : bs.Nodup) (hR : ∀b∈bs,b∉R) (L : Fin j→ℕ)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    protectedPartialSignedMass (d:=d) (m:=m) S R L=
      protectedActualIterate γ bs
        (protectedPartialSignedMass (d:=d) (m:=m) S (R∪bs.toFinset)) L := by
  induction bs generalizing R L with
  | nil=>simp only [List.toFinset_nil,Finset.union_empty,protectedActualIterate]
  | cons b bs ih=>
    have hn := List.nodup_cons.mp hbs
    have hb : b∉R := hR b List.mem_cons_self
    have ht : ∀c∈bs,c∉insert b R := by
      intro c hc hi
      rcases Finset.mem_insert.mp hi with he|hR'
      · subst c;exact hn.1 hc
      · exact hR c (List.mem_cons_of_mem _ hc) hR'
    have he : insert b R∪bs.toFinset=R∪(b::bs).toFinset := by
      ext c
      simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
      tauto
    rw [protectedPartialSignedMass_step S R L b hb hcal]
    change protectedActualTransform γ b _ L=protectedActualTransform γ b _ L
    unfold protectedActualTransform
    cases hL : L b with
    | zero=>simpa only [he] using ih (insert b R) hn.2 ht L
    | succ N=>
      apply Finset.sum_congr rfl
      intro k _
      rw [ih (insert b R) hn.2 ht (setLength L b (k.val+1)),he]

private noncomputable def nativeUnivProtectedEmptyWordEquiv (S : Finset (Fin j)) (L : Fin j→ℕ) :
    NativePartialWord (d:=d) (m:=m) S Finset.univ L≃
      PartialProtectedEndpointWord (d:=d) (m:=m) S ∅ L where
  toFun X:=⟨X.val,⟨X.property.1,fun c=>X.property.2 c (Finset.mem_univ c)⟩,
    by intro c hc;exact False.elim (Finset.notMem_empty c hc)⟩
  invFun X:=⟨X.val,X.property.1.1,fun c _=>X.property.1.2 c⟩
  left_inv X:=by apply Subtype.ext;rfl
  right_inv X:=by apply Subtype.ext;rfl

theorem nativePartialSignedMass_univ_eq_protectedEmpty (S : Finset (Fin j)) (L : Fin j→ℕ) :
    nativePartialSignedMass (d:=d) (m:=m) S Finset.univ L=
      protectedPartialSignedMass (d:=d) (m:=m) S ∅ L := by
  unfold nativePartialSignedMass protectedPartialSignedMass
  rw [Nat.card_congr (nativeUnivProtectedEmptyWordEquiv S L)]

/-- Complete actual signed original centered sector: ALL-copy numerical
forests first, ALL-copy protected profiles second. The final mass is the
full globally leading-free, all-copy strict-interior-reduced numerical
family, whose actual hrows was derived by the true terminal codec.
No polynomial coefficient functional or absolute value has yet been taken. -/
theorem sum_centered_signedKernel_eq_forests_protected (S : Finset (Fin j))
    (L : Fin j→ℕ) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑P : SchurEndpointRawPairing L,
      if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0)=
      nativeActualForestIterate (gramLocalTreeWeightSeries d m) (List.ofFn id)
        (protectedActualIterate γ (List.ofFn id)
          (protectedPartialSignedMass (d:=d) (m:=m) S Finset.univ)) L := by
  rw [sum_centered_signedEndpointSectorKernel_eq_all_native_forests]
  have hall : (List.ofFn (id : Fin j→ Fin j)).toFinset=Finset.univ := by
    ext b
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact List.mem_ofFn.mpr ⟨b,rfl⟩
  have hf : (nativePartialSignedMass (d:=d) (m:=m) S Finset.univ)=
      protectedActualIterate γ (List.ofFn id)
        (protectedPartialSignedMass (d:=d) (m:=m) S Finset.univ) := by
    funext K
    rw [nativePartialSignedMass_univ_eq_protectedEmpty,
      protectedPartialSignedMass_iterate S ∅ (List.ofFn id)
        (List.nodup_ofFn_ofInjective Function.injective_id) (by simp) K hcal,
      Finset.empty_union,hall]
  rw [hf]

abbrev FullReducedEndpointNumericWord (S : Finset (Fin j)) (L : Fin j→ℕ) :=
  {X : EndpointNumericWord L S d m //LeadingFreeCentered L X.1 ∧physicalNoSingletonRows L X.1}

/-- Exact NUMERICAL domain equivalence. A bare raw-selector equivalence
would be false without the actual numerical endpoint witness; this one
uses that SAME word witness and keeps every label unchanged. -/
noncomputable def protectedUnivFullReducedWordEquiv (S : Finset (Fin j)) (L : Fin j→ℕ) :
    PartialProtectedEndpointWord (d:=d) (m:=m) S Finset.univ L≃
      FullReducedEndpointNumericWord (d:=d) (m:=m) S L where
  toFun X:=⟨X.val,X.property.1,
    allCopyInteriorReduced_physicalRows L X.val.1 S X.val.2 X.property.1.1
      (fun c=>X.property.2 c (Finset.mem_univ c))⟩
  invFun X:=⟨X.val,X.property.1,by
    intro c _ q _ hs
    obtain ⟨v,hne,hrel⟩ := X.property.2 (⟨c,q.succ⟩ : Row L)
    exact hne (hs v hrel)⟩
  left_inv X:=by apply Subtype.ext;rfl
  right_inv X:=by apply Subtype.ext;rfl

noncomputable def fullReducedEndpointSignedRawMass (S : Finset (Fin j)) (L : Fin j→ℕ) : ℝ :=
  ∑P : SchurEndpointRawPairing L,
    if LeadingFreeCentered L P ∧physicalNoSingletonRows L P
      then signedEndpointSectorKernel P S d m else 0

/-- Complete actual signed mass on the full physical-row parser domain.
Empty improper numerical fibers remain zero automatically. No raw proper
or sample-injection premise has been added to the domain. -/
theorem protectedPartialSignedMass_univ_eq_fullReducedRaw
    (S : Finset (Fin j)) (L : Fin j→ℕ) :
    protectedPartialSignedMass (d:=d) (m:=m) S Finset.univ L=
      fullReducedEndpointSignedRawMass (d:=d) (m:=m) S L := by
  have h := sum_signedEndpointSectorKernel_eq_word_card (d:=d) (m:=m) L S
    (fun P=>LeadingFreeCentered L P ∧physicalNoSingletonRows L P)
  rw [←Nat.card_congr (protectedUnivFullReducedWordEquiv S L)] at h
  simpa only [protectedPartialSignedMass,fullReducedEndpointSignedRawMass] using h.symm

/-- The true signed raw branch now ends on the SAME complete physical
row domain used by the checked endpoint decoder. No count is invoked
inside this family identity, and all response coefficients stay signed. -/
theorem sum_centered_signedKernel_eq_fullReduced_forests_protected
    (S : Finset (Fin j)) (L : Fin j→ℕ) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑P : SchurEndpointRawPairing L,
      if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0)=
      nativeActualForestIterate (gramLocalTreeWeightSeries d m) (List.ofFn id)
        (protectedActualIterate γ (List.ofFn id)
          (fullReducedEndpointSignedRawMass (d:=d) (m:=m) S)) L := by
  rw [sum_centered_signedKernel_eq_forests_protected S L hcal]
  have hf : protectedPartialSignedMass (d:=d) (m:=m) S Finset.univ=
      fullReducedEndpointSignedRawMass (d:=d) (m:=m) S := by
    funext K
    exact protectedPartialSignedMass_univ_eq_fullReducedRaw S K
  rw [hf]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `root_response_box` -/

section

/-! INERT71. Actual native/protected scalar transforms on ONE literal
finite polynomial degree box. The matrices have exact lower triangular
support, so the ambient box creates no new profile or cutoff factor. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength setLength_same setLength_restore nativeBoxKernel)
open FiniteCoordinateAdjoint
variable {j : ℕ}

noncomputable local instance responseBoxRawFintype (L : Fin j→ℕ) :
    Fintype (SchurEndpointRawPairing L) := Fintype.ofFinite _

def protectedLengthKernel (γ : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    match n,k with
    | 0,0=>1
    | 0,_+1=>0
    | _+1,0=>0
    | N+1,K+1=>(N.choose K : ℝ)*γ^(N-K)
  else 0

@[simp] theorem protectedLengthKernel_above (γ : ℝ) {n k : ℕ} (h : n < k) :
    protectedLengthKernel γ n k=0 := by
  unfold protectedLengthKernel
  rw [ite_eq_right (Nat.not_le.mpr h)]

@[simp] theorem protectedLengthKernel_zero (γ : ℝ) (n : ℕ) :
    protectedLengthKernel γ n 0=if n=0 then 1 else 0 := by
  cases n <;> simp [protectedLengthKernel]

theorem protectedLengthKernel_positive (γ : ℝ) (N K : ℕ) (h : K ≤ N) :
    protectedLengthKernel γ (N+1) (K+1)=(N.choose K : ℝ)*γ^(N-K) := by
  rw [protectedLengthKernel,ite_eq_left (by omega)]

noncomputable def protectedBoxKernel (γ : ℝ) (D : Fin j→ℕ) (b : Fin j)
    (n k : Fin (D b+1)) : ℝ := protectedLengthKernel γ n.val k.val

/-- The already checked native transform is exactly our Fin-indexed
actual-family transform; no forest or numerical classification is added. -/
theorem nativeActualForestTransform_eq_range (T : PowerSeries ℝ) (b : Fin j)
    (F : (Fin j→ℕ)→ℝ) (L : Fin j→ℕ) :
    nativeActualForestTransform T b F L=
      SchurSourcePhysical.Stationary.nativeForestTransform T b F L := by
  unfold nativeActualForestTransform SchurSourcePhysical.Stationary.nativeForestTransform
  exact Fin.sum_univ_eq_sum_range
    (fun q : ℕ=>F (setLength L b q)*PowerSeries.coeff (L b-q) (T^(q+1))) (L b+1)

theorem nativeActualForestIterate_eq_range (T : PowerSeries ℝ) (bs : List (Fin j))
    (F : (Fin j→ℕ)→ℝ) (L : Fin j→ℕ) :
    nativeActualForestIterate T bs F L=
      SchurSourcePhysical.Stationary.nativeForestIterate T bs F L := by
  induction bs generalizing L with
  | nil=>rfl
  | cons b bs ih=>
    change nativeActualForestTransform T b _ L=_
    have hf : nativeActualForestIterate T bs F=
        SchurSourcePhysical.Stationary.nativeForestIterate T bs F := funext ih
    rw [hf,nativeActualForestTransform_eq_range]
    rfl

theorem coordinateIterate_eq_nativeActualForestIterate (T : PowerSeries ℝ)
    (D : Fin j→ℕ) (bs : List (Fin j)) (F : (Fin j→ℕ)→ℝ)
    (x : (b : Fin j)→ Fin (D b+1)) :
    coordinateIterate (nativeBoxKernel T D) bs (fun y=>F (fun b=>(y b).val)) x=
      nativeActualForestIterate T bs F (fun b=>(x b).val) := by
  rw [SchurSourcePhysical.Stationary.coordinateIterate_eq_nativeForestIterate,
    nativeActualForestIterate_eq_range]

/-- Every summation term above the current length is literally zero.
The original proper-profile bound has not been enlarged in the operator. -/
theorem coordinateTransform_eq_protectedActualTransform (γ : ℝ) (D : Fin j→ℕ)
    (b : Fin j) (F : (Fin j→ℕ)→ℝ) (x : (c : Fin j)→ Fin (D c+1)) :
    coordinateTransform b (protectedBoxKernel γ D b)
      (fun y=>F (fun c=>(y c).val)) x=
      protectedActualTransform γ b F (fun c=>(x c).val) := by
  let L : Fin j→ℕ := fun c=>(x c).val
  calc
    _=∑k : Fin (D b+1),F (setLength L b k.val)*protectedLengthKernel γ (x b).val k.val := by
      unfold coordinateTransform protectedBoxKernel
      apply Finset.sum_congr rfl
      intro k _
      have hupdate:=SchurSourcePhysical.Stationary.nativeBox_update_values D x b k
      exact congrArg (fun v : Fin j→ℕ=>F v*protectedLengthKernel γ (x b).val k.val) hupdate
    _=∑k∈Finset.range (D b+1),F (setLength L b k)*protectedLengthKernel γ (x b).val k :=
      Fin.sum_univ_eq_sum_range
        (fun k : ℕ=>F (setLength L b k)*protectedLengthKernel γ (x b).val k) (D b+1)
    _=∑k∈Finset.range ((x b).val+1),F (setLength L b k)*protectedLengthKernel γ (x b).val k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by have hx:=(x b).isLt;omega))
      intro k _ hk
      have hgt : (x b).val < k := by
        have hh : ¬k < (x b).val+1 := fun h=>hk (Finset.mem_range.mpr h)
        omega
      rw [protectedLengthKernel_above γ hgt,mul_zero]
    _=_ := by
      change (∑k∈Finset.range (L b+1),F (setLength L b k)*protectedLengthKernel γ (L b) k)=
        protectedActualTransform γ b F L
      cases hn : L b with
      | zero=>
        have he : setLength L b 0=L := by
          rw [←hn]
          exact setLength_restore L b
        unfold protectedActualTransform
        rw [hn,Finset.sum_range_one]
        simp only [protectedLengthKernel,Nat.le_refl,ite_true,mul_one,he]
      | succ N=>
        unfold protectedActualTransform
        rw [hn,←Fin.sum_univ_eq_sum_range
          (fun k : ℕ=>F (setLength L b k)*protectedLengthKernel γ (N+1) k) (N+1+1),
          Fin.sum_univ_succ]
        simp only [Fin.val_zero,protectedLengthKernel_zero,Nat.succ_ne_zero,ite_false,mul_zero,zero_add]
        apply Finset.sum_congr rfl
        intro k _
        change F (setLength L b (k.val+1))*protectedLengthKernel γ (N+1) (k.val+1)=
          (N.choose k.val : ℝ)*γ^(N-k.val)*F (setLength L b (k.val+1))
        rw [protectedLengthKernel_positive γ N k.val (by have hk:=k.isLt;omega)]
        ring

theorem coordinateIterate_eq_protectedActualIterate (γ : ℝ) (D : Fin j→ℕ)
    (bs : List (Fin j)) (F : (Fin j→ℕ)→ℝ)
    (x : (b : Fin j)→ Fin (D b+1)) :
    coordinateIterate (protectedBoxKernel γ D) bs (fun y=>F (fun b=>(y b).val)) x=
      protectedActualIterate γ bs F (fun b=>(x b).val) := by
  induction bs generalizing x with
  | nil=>rfl
  | cons b bs ih=>
    change coordinateTransform b (protectedBoxKernel γ D b)
      (coordinateIterate (protectedBoxKernel γ D) bs (fun y=>F (fun b=>(y b).val))) x=_
    have hf : coordinateIterate (protectedBoxKernel γ D) bs (fun y=>F (fun b=>(y b).val))=
        fun y=>protectedActualIterate γ bs F (fun b=>(y b).val) := funext ih
    rw [hf,coordinateTransform_eq_protectedActualTransform]
    rfl

/-- Exact actual complete centered signed sector on the same finite box.
The complete forest and protected profile sums remain inside this formula. -/
theorem sum_centered_signedKernel_eq_doubleCoordinateIterate {d m : ℕ}
    (S : Finset (Fin j)) (D : Fin j→ℕ) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (x : (b : Fin j)→ Fin (D b+1)) :
    (∑P : SchurEndpointRawPairing (fun b=>(x b).val),
      if EverySchurEndpointGroupCrosses P then signedEndpointSectorKernel P S d m else 0)=
      coordinateIterate (nativeBoxKernel (gramLocalTreeWeightSeries d m) D) (List.ofFn id)
        (coordinateIterate (protectedBoxKernel γ D) (List.ofFn id)
          (fun y=>fullReducedEndpointSignedRawMass (d:=d) (m:=m) S (fun b=>(y b).val))) x := by
  rw [sum_centered_signedKernel_eq_fullReduced_forests_protected S _ hcal]
  have hf : coordinateIterate (protectedBoxKernel γ D) (List.ofFn id)
      (fun y=>fullReducedEndpointSignedRawMass (d:=d) (m:=m) S (fun b=>(y b).val))=
      fun y=>protectedActualIterate γ (List.ofFn id)
        (fullReducedEndpointSignedRawMass (d:=d) (m:=m) S) (fun b=>(y b).val) := by
    funext y
    exact coordinateIterate_eq_protectedActualIterate γ D _ _ y
  rw [hf,coordinateIterate_eq_nativeActualForestIterate]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `root_response_matrix_product` -/

section

/-! INERT71. Exact local matrix product of the genuine leading forest and
protected strict-interior singleton transforms. The k=0 column is the
actual root-tree T. All coefficients remain signed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open SchurSourcePhysical.Stationary (nativeBoxKernel)
variable {j : ℕ}

/-- Testing the genuine positive-length binomial transform against a
coordinate delta recovers its literal lower-triangular matrix. -/
theorem protectedRootBinomialSequence_delta (d m n k : ℕ) :
    protectedRootBinomialSequence d m (fun q=>if q=k then 1 else 0) n=
      protectedLengthKernel (2*(m : ℝ)*(d : ℝ)⁻¹^2) n k := by
  cases n with
  | zero=>cases k <;> simp [protectedRootBinomialSequence,protectedLengthKernel]
  | succ N=>
    cases k with
    | zero=>simp [protectedRootBinomialSequence,protectedLengthKernel]
    | succ K=>
      by_cases h : K ≤ N
      · let z : Fin (N+1):=⟨K,by omega⟩
        rw [protectedLengthKernel_positive _ N K h]
        unfold protectedRootBinomialSequence
        dsimp only
        rw [Finset.sum_eq_single z]
        · simp only [z,ite_true,mul_one]
        · intro q _ hq
          have hqk : q.val≠K := by
            intro he
            apply hq
            exact Fin.ext he
          simp only [Nat.add_right_cancel_iff,ite_eq_right hqk,mul_zero]
        · intro hz
          exact False.elim (hz (Finset.mem_univ z))
      · rw [protectedLengthKernel_above _ (by omega)]
        unfold protectedRootBinomialSequence
        apply Finset.sum_eq_zero
        intro q _
        have hqk : q.val≠K := by have hq:=q.isLt;omega
        simp only [Nat.add_right_cancel_iff,ite_eq_right hqk,mul_zero]

/-- The scalar finite triangle is tested on one actual retained length.
This simultaneously handles k=0 and the true high-order zero columns. -/
theorem native_protected_length_convolution (d m N k : ℕ) :
    (∑q : Fin (N+1),
      PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1))*
        protectedLengthKernel (2*(m : ℝ)*(d : ℝ)⁻¹^2) q.val k)=
      PowerSeries.coeff N (gramLocalTreeWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^k) := by
  have hs:=protectedRoot_finite_coefficient_composition d m N
    (fun q=>if q=k then 1 else 0)
  simp_rw [protectedRootBinomialSequence_delta] at hs
  have hleft :
      (∑q : Fin (N+1),protectedLengthKernel (2*(m : ℝ)*(d : ℝ)⁻¹^2) q.val k*
        PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)))=
      ∑q : Fin (N+1),PowerSeries.coeff (N-q.val)
        ((gramLocalTreeWeightSeries d m)^(q.val+1))*
          protectedLengthKernel (2*(m : ℝ)*(d : ℝ)⁻¹^2) q.val k := by
    apply Finset.sum_congr rfl
    intro q _
    exact mul_comm _ _
  rw [hleft] at hs
  rw [hs]
  by_cases hk : k ≤ N
  · let z : Fin (N+1):=⟨k,by omega⟩
    rw [Finset.sum_eq_single z]
    · simp only [z,ite_true,one_mul]
    · intro q _ hq
      have hqk : q.val≠k := by intro he;exact hq (Fin.ext he)
      simp only [ite_eq_right hqk,zero_mul]
    · intro hz
      exact False.elim (hz (Finset.mem_univ z))
  · rw [protectedRoot_response_coeff,ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro q _
    have hqk : q.val≠k := by have hq:=q.isLt;omega
    simp only [ite_eq_right hqk,zero_mul]

/-- The actual finite degree box adds only zero terms above the original
length. Its matrix product is exactly T*(XG)^k, without a new envelope. -/
theorem nativeBoxKernel_mul_protectedBoxKernel (d m : ℕ) (D : Fin j→ℕ)
    (b : Fin j) (n k : Fin (D b+1)) :
    (∑q : Fin (D b+1),
      nativeBoxKernel (gramLocalTreeWeightSeries d m) D b n q*
        protectedBoxKernel (2*(m : ℝ)*(d : ℝ)⁻¹^2) D b q k)=
      PowerSeries.coeff n.val (gramLocalTreeWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^k.val) := by
  unfold nativeBoxKernel protectedBoxKernel
  calc
    _=∑q∈Finset.range (D b+1),
      PowerSeries.coeff n.val (PowerSeries.X^q*(gramLocalTreeWeightSeries d m)^(q+1))*
        protectedLengthKernel (2*(m : ℝ)*(d : ℝ)⁻¹^2) q k.val :=
      Fin.sum_univ_eq_sum_range _ _
    _=∑q∈Finset.range (n.val+1),
      PowerSeries.coeff n.val (PowerSeries.X^q*(gramLocalTreeWeightSeries d m)^(q+1))*
        protectedLengthKernel (2*(m : ℝ)*(d : ℝ)⁻¹^2) q k.val := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by have hn:=n.isLt;omega))
      intro q _ hq
      have hqn : ¬q ≤ n.val := by
        have hh : ¬q < n.val+1 := fun h=>hq (Finset.mem_range.mpr h)
        omega
      rw [PowerSeries.coeff_X_pow_mul',ite_eq_right hqn,zero_mul]
    _=∑q : Fin (n.val+1),
      PowerSeries.coeff (n.val-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1))*
        protectedLengthKernel (2*(m : ℝ)*(d : ℝ)⁻¹^2) q.val k.val := by
      rw [←Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro q _
      rw [PowerSeries.coeff_X_pow_mul',ite_eq_left (by have hq:=q.isLt;omega)]
    _=_ := native_protected_length_convolution d m n.val k.val

/-- Arbitrary polynomial coefficients can now be contracted against the
complete local response, after the actual two family transforms. -/
theorem polynomial_native_protected_adjoint (d m : ℕ) (D : Fin j→ℕ)
    (b : Fin j) (p : Polynomial ℝ) (hD : D b=p.natDegree) (k : Fin (D b+1)) :
    (∑q : Fin (D b+1),
      (∑a : Fin (D b+1),p.coeff a.val*
        nativeBoxKernel (gramLocalTreeWeightSeries d m) D b a q)*
          protectedBoxKernel (2*(m : ℝ)*(d : ℝ)⁻¹^2) D b q k)=
      MPInverse.mpSeriesCoefficientFunctional p (gramLocalTreeWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^k.val) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _=∑a : Fin (D b+1),p.coeff a.val*
      (∑q : Fin (D b+1),
        nativeBoxKernel (gramLocalTreeWeightSeries d m) D b a q*
          protectedBoxKernel (2*(m : ℝ)*(d : ℝ)⁻¹^2) D b q k) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _=∑a : Fin (D b+1),p.coeff a.val*PowerSeries.coeff a.val
      (gramLocalTreeWeightSeries d m*
        (PowerSeries.X*gramIndependentGapWeightSeries d m)^k.val) := by
      simp_rw [nativeBoxKernel_mul_protectedBoxKernel]
    _=_ := by
      unfold MPInverse.mpSeriesCoefficientFunctional
      let f : ℕ→ℝ:=fun a=>p.coeff a*PowerSeries.coeff a
        (gramLocalTreeWeightSeries d m*
          (PowerSeries.X*gramIndependentGapWeightSeries d m)^k.val)
      have hs : (∑a : Fin (D b+1),f a.val)=∑a∈Finset.range (D b+1),f a :=
        Fin.sum_univ_eq_sum_range f (D b+1)
      exact hs.trans (congrArg (fun n : ℕ=>∑a∈Finset.range (n+1),f a) hD)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end
