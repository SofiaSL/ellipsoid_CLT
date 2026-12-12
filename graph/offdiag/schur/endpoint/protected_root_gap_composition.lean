import graph.offdiag.schur.endpoint.protected
import Mathlib.Data.List.FinRange
import graph.offdiag.schur.singleton.row_exclusion

/-!
# Protected root gap composition

This module collects the following parts, each in its own section:

- `protected_all_copy_family`: INERT71. Actual ALL-copy protected singleton family. Every step uses an existing strict-interior fixed-length codec, keeping the full original numerical word, global NoLeading, centered crossing and a
- `protected_root_gap_kernel`: Protected endpoints leave a leading-tree root factor T. For a positive retained length k the whole kernel is T*(X*G)^k, where T is the actual finite-feature local-tree series and G is the actual indep
- `protected_root_gap_composition`: Finite actual protected-profile composition. B(L) is the true globally leading-free centered numerical mass, R(k) is its actual strict-interior-reduced mass. L=0 is kept separately. The only reindex i
-/

/-! ## `protected_all_copy_family` -/

section

/-! INERT71. Actual ALL-copy protected singleton family. Every step uses
an existing strict-interior fixed-length codec, keeping the full original
numerical word, global NoLeading, centered crossing and all earlier copy
row reductions. The terminal physical rows are DERIVED, including L=0. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
variable {j d m : ℕ}

noncomputable def partialProtectedWordLengthEquiv (S R : Finset (Fin j))
    {L K : Fin j→ℕ} (h : L=K) :
    PartialProtectedEndpointWord (d:=d) (m:=m) S R L≃
      PartialProtectedEndpointWord (d:=d) (m:=m) S R K := by
  cases h
  exact Equiv.refl _

private theorem protectedTailAvoid {b : Fin j} {bs : List (Fin j)}
    (hn : (b::bs).Nodup) (R : Finset (Fin j)) (hr : ∀c∈b::bs,c∉R) :
    ∀c∈bs,c∉insert b R := by
  intro c hc hi
  rcases Finset.mem_insert.mp hi with he|hcR
  · subst c
    exact (List.nodup_cons.mp hn).1 hc
  · exact hr c (List.mem_cons_of_mem _ hc) hcR

/-- Complete recursive codec. The local metadata is zero-length Unit or
one true Option token per strict-interior scan position. The actual old
word is REPLACED by the tail codec, never counted a second time. -/
noncomputable def allCopyProtectedCodec (S : Finset (Fin j)) :
    (bs : List (Fin j))→(hn : bs.Nodup)→(R : Finset (Fin j))→
      (∀c∈bs,c∉R)→(L : Fin j→ℕ)→
        ΣA : Type,A≃PartialProtectedEndpointWord (d:=d) (m:=m) S R L
  | [],_,R,_,L=>⟨PartialProtectedEndpointWord (d:=d) (m:=m) S R L,Equiv.refl _⟩
  | b::bs,hn,R,hr,L=>
    let D (f : ProtectedFixedProfile m (L b)) :=
      allCopyProtectedCodec S bs (List.nodup_cons.mp hn).2 (insert b R)
        (protectedTailAvoid hn R hr) (setLength L b (protectedFixedLowerLength (L b) f))
    let A := Σf : ProtectedFixedProfile m (L b),(D f).1
    let E : A≃(Σf : ProtectedFixedProfile m (L b),
        PartialProtectedEndpointWord (d:=d) (m:=m) S (insert b R)
          (setLength L b (protectedFixedLowerLength (L b) f))) :=
      Equiv.sigmaCongrRight (fun f=>(D f).2)
    let F := E.trans (partialProtectedFixedLengthEquiv L b S R
      (hr b List.mem_cons_self) (L b))
    ⟨A,F.trans (partialProtectedWordLengthEquiv S R
      (SchurSourcePhysical.Stationary.setLength_restore L b))⟩

abbrev AllCopyProtectedFamily (S : Finset (Fin j)) (bs : List (Fin j))
    (hn : bs.Nodup) (R : Finset (Fin j)) (hr : ∀c∈bs,c∉R) (L : Fin j→ℕ) :=
  (allCopyProtectedCodec (d:=d) (m:=m) S bs hn R hr L).1

noncomputable def allCopyProtectedWordEquiv (S : Finset (Fin j)) (bs : List (Fin j))
    (hn : bs.Nodup) (R : Finset (Fin j)) (hr : ∀c∈bs,c∉R) (L : Fin j→ℕ) :
    AllCopyProtectedFamily (d:=d) (m:=m) S bs hn R hr L≃
      PartialProtectedEndpointWord (d:=d) (m:=m) S R L :=
  (allCopyProtectedCodec S bs hn R hr L).2

/-- The terminal contains its SAME actual numeric witness, global
NoLeading and EveryCross. No new numerical labels or terminal predicate
are supplied during this projection. -/
noncomputable def allCopyProtectedTerminal (S : Finset (Fin j)) :
    (bs : List (Fin j))→(hn : bs.Nodup)→(R : Finset (Fin j))→
      (hr : ∀c∈bs,c∉R)→(L : Fin j→ℕ)→
        AllCopyProtectedFamily (d:=d) (m:=m) S bs hn R hr L→
          ΣK : Fin j→ℕ,{X : EndpointNumericWord K S d m //LeadingFreeCentered K X.1}
  | [],_,_R,_,L,X=>⟨L,⟨X.val,X.property.1⟩⟩
  | b::bs,hn,R,hr,L,X=>allCopyProtectedTerminal S bs (List.nodup_cons.mp hn).2
      (insert b R) (protectedTailAvoid hn R hr)
        (setLength L b (protectedFixedLowerLength (L b) X.1)) X.2

/-- Every original copy already reduced or processed by the actual
codec has all true strict interior rows nonsingleton at the terminal. -/
theorem allCopyProtectedTerminal_reducedOn (S : Finset (Fin j))
    (bs : List (Fin j)) (hn : bs.Nodup) (R : Finset (Fin j))
    (hr : ∀c∈bs,c∉R) (L : Fin j→ℕ)
    (X : AllCopyProtectedFamily (d:=d) (m:=m) S bs hn R hr L) :
    CopyReducedOn (R∪bs.toFinset) (allCopyProtectedTerminal S bs hn R hr L X).1
      (allCopyProtectedTerminal S bs hn R hr L X).2.val.1 := by
  induction bs generalizing R L with
  | nil=>
    change CopyReducedOn (R∪([] : List (Fin j)).toFinset) L X.val.1
    simpa only [List.toFinset_nil,Finset.union_empty] using X.property.2
  | cons b bs ih=>
    have ht := ih (List.nodup_cons.mp hn).2 (insert b R) (protectedTailAvoid hn R hr)
      (setLength L b (protectedFixedLowerLength (L b) X.1)) X.2
    have he : insert b R∪bs.toFinset=R∪(b::bs).toFinset := by
      ext c
      simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
      tauto
    change CopyReducedOn (R∪(b::bs).toFinset)
      (allCopyProtectedTerminal S bs (List.nodup_cons.mp hn).2 (insert b R)
        (protectedTailAvoid hn R hr)
          (setLength L b (protectedFixedLowerLength (L b) X.1)) X.2).1
      (allCopyProtectedTerminal S bs (List.nodup_cons.mp hn).2 (insert b R)
        (protectedTailAvoid hn R hr)
          (setLength L b (protectedFixedLowerLength (L b) X.1)) X.2).2.val.1
    simpa only [he] using ht

theorem allCopyProtectedTerminal_length_le (S : Finset (Fin j))
    (bs : List (Fin j)) (hn : bs.Nodup) (R : Finset (Fin j))
    (hr : ∀c∈bs,c∉R) (L : Fin j→ℕ)
    (X : AllCopyProtectedFamily (d:=d) (m:=m) S bs hn R hr L) :
    ∀c,(allCopyProtectedTerminal S bs hn R hr L X).1 c ≤ L c := by
  induction bs generalizing R L with
  | nil=>intro c;exact Nat.le_refl _
  | cons b bs ih=>
    intro c
    have ht := ih (List.nodup_cons.mp hn).2 (insert b R) (protectedTailAvoid hn R hr)
      (setLength L b (protectedFixedLowerLength (L b) X.1)) X.2 c
    apply ht.trans
    by_cases hc : c=b
    · subst c
      simpa only [SchurSourcePhysical.Stationary.setLength_same] using
        (protectedFixedLowerLength_le (L b) X.1)
    · simp only [SchurSourcePhysical.Stationary.setLength_other L b c _ hc]
      exact Nat.le_refl _

private theorem allCopyProtectedAllListNodup (j : ℕ) :
    (List.ofFn (id : Fin j→ Fin j)).Nodup :=
  List.nodup_ofFn_ofInjective Function.injective_id

private theorem allCopyProtectedEmptyAvoid (bs : List (Fin j)) : ∀c∈bs,c∉(∅ : Finset (Fin j)) := by
  simp

abbrev AllOriginalCopyProtectedFamily (S : Finset (Fin j)) (L : Fin j→ℕ) :=
  AllCopyProtectedFamily (d:=d) (m:=m) S (List.ofFn id) (allCopyProtectedAllListNodup j)
    ∅ (allCopyProtectedEmptyAvoid _) L

private noncomputable def partialProtectedEmptyWordEquiv (S : Finset (Fin j)) (L : Fin j→ℕ) :
    PartialProtectedEndpointWord (d:=d) (m:=m) S ∅ L≃
      {X : EndpointNumericWord L S d m //LeadingFreeCentered L X.1} where
  toFun X:=⟨X.val,X.property.1⟩
  invFun X:=⟨X.val,X.property,by intro c hc;exact False.elim (Finset.notMem_empty c hc)⟩
  left_inv X:=by apply Subtype.ext;rfl
  right_inv X:=by apply Subtype.ext;rfl

/-- Complete actual all-copy protected family, including every original
L=0 copy without a token position. Its inverse is built from the SAME
strict68 writer/readers and actual full numerical singleton primitive. -/
noncomputable def allOriginalCopyProtectedWordEquiv (S : Finset (Fin j)) (L : Fin j→ℕ) :
    AllOriginalCopyProtectedFamily (d:=d) (m:=m) S L≃
      {X : EndpointNumericWord L S d m //LeadingFreeCentered L X.1} :=
  (allCopyProtectedWordEquiv S (List.ofFn id) (allCopyProtectedAllListNodup j)
    ∅ (allCopyProtectedEmptyAvoid _) L).trans (partialProtectedEmptyWordEquiv S L)

noncomputable def allOriginalCopyProtectedTerminal (S : Finset (Fin j)) (L : Fin j→ℕ)
    (X : AllOriginalCopyProtectedFamily (d:=d) (m:=m) S L) :
    ΣK : Fin j→ℕ,{Y : EndpointNumericWord K S d m //LeadingFreeCentered K Y.1} :=
  allCopyProtectedTerminal S (List.ofFn id) (allCopyProtectedAllListNodup j)
    ∅ (allCopyProtectedEmptyAvoid _) L X

/-- ALL original terminal rows have another generated row. This uses
actual Numeric+EveryCross at both endpoint rows, including zero length;
no physical-row oracle is supplied to the original word or codec. -/
theorem allOriginalCopyProtectedTerminal_physicalRows (S : Finset (Fin j)) (L : Fin j→ℕ)
    (X : AllOriginalCopyProtectedFamily (d:=d) (m:=m) S L) :
    physicalNoSingletonRows (allOriginalCopyProtectedTerminal S L X).1
      (allOriginalCopyProtectedTerminal S L X).2.val.1 := by
  let Z := allOriginalCopyProtectedTerminal S L X
  have hr := allCopyProtectedTerminal_reducedOn S (List.ofFn id)
    (allCopyProtectedAllListNodup j) ∅ (allCopyProtectedEmptyAvoid _) L X
  have hall : (List.ofFn (id : Fin j→ Fin j)).toFinset=Finset.univ := by
    ext c
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact List.mem_ofFn.mpr ⟨c,rfl⟩
  rw [Finset.empty_union,hall] at hr
  exact allCopyInteriorReduced_physicalRows Z.1 Z.2.val.1 S Z.2.val.2 Z.2.property.1
    (fun c=>hr c (Finset.mem_univ c))

/-- The exact clean-stream parser domain, not merely one selected copy. -/
theorem allOriginalCopyProtectedTerminal_multiWalkRows (S : Finset (Fin j)) (L : Fin j→ℕ)
    (X : AllOriginalCopyProtectedFamily (d:=d) (m:=m) S L) :
    MultiWalkSource.NoSingletonRows (endpointSourceDegree j) (endpointSourceAttachment j)
      (allOriginalCopyProtectedTerminal S L X).1
        (multiWalkRawEquiv _ (allOriginalCopyProtectedTerminal S L X).2.val.1) :=
  (multiWalk_noSingletonRows_iff _ _).mpr
    (allOriginalCopyProtectedTerminal_physicalRows S L X)

noncomputable local instance allOriginalProtectedWordFintype (S : Finset (Fin j)) (L : Fin j→ℕ) :
    Fintype {X : EndpointNumericWord L S d m //LeadingFreeCentered L X.1} := Fintype.ofFinite _
noncomputable local instance allOriginalProtectedFamilyFintype (S : Finset (Fin j)) (L : Fin j→ℕ) :
    Fintype (AllOriginalCopyProtectedFamily (d:=d) (m:=m) S L) := by
  letI : Finite (AllOriginalCopyProtectedFamily (d:=d) (m:=m) S L) :=
    Finite.of_equiv {X : EndpointNumericWord L S d m //LeadingFreeCentered L X.1}
      (allOriginalCopyProtectedWordEquiv S L).symm
  exact Fintype.ofFinite _

/-- Exact whole fixed-original-profile signed family reindex. Every
original label, copy length and selector remains coupled; no absolute
value or dimension estimate is taken. -/
theorem sum_globalLeadingEndpointWords_eq_allProtected (S : Finset (Fin j)) (L : Fin j→ℕ)
    (f : EndpointNumericWord L S d m→ℝ) :
    (∑X : {X : EndpointNumericWord L S d m //LeadingFreeCentered L X.1},f X.val)=
      ∑Z : AllOriginalCopyProtectedFamily (d:=d) (m:=m) S L,
        f (allOriginalCopyProtectedWordEquiv S L Z).val :=
  ((allOriginalCopyProtectedWordEquiv S L).sum_comp (fun X=>f X.val)).symm

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `protected_root_gap_kernel` -/

section

/-! Protected endpoints leave a leading-tree root factor T.
For a positive retained length k the whole kernel is T*(X*G)^k,
where T is the actual finite-feature local-tree series and G is the
actual independent-gap series. The k=0 coefficient is T, not G. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem protectedRoot_power_coeff_zero (T : PowerSeries ℝ) (γ : ℝ)
    (n r : ℕ) (hnr : n < r) :
    PowerSeries.coeff n ((PowerSeries.C γ*PowerSeries.X*T)^r)=0 := by
  have he : (PowerSeries.C γ*PowerSeries.X*T)^r=
      PowerSeries.X^r*(PowerSeries.C γ*T)^r := by rw [←mul_pow];congr 1;ring
  rw [he,PowerSeries.coeff_X_pow_mul',ite_eq_right (by omega)]

private theorem protectedRoot_subst_coeff (T F : PowerSeries ℝ) (γ : ℝ)
    (n L : ℕ) (hn : n ≤ L) :
    PowerSeries.coeff n (F.subst (PowerSeries.C γ*PowerSeries.X*T))=
      ∑r ∈ Finset.range (L+1),PowerSeries.coeff r F*
        PowerSeries.coeff n ((PowerSeries.C γ*PowerSeries.X*T)^r) := by
  have hA : PowerSeries.constantCoeff (PowerSeries.C γ*PowerSeries.X*T)=0 := by simp
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hA)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro r hr
  by_contra hnot
  have hnr : n < r := by
    have hL : ¬r < L+1 := fun hh=>hnot (Finset.mem_range.mpr hh)
    omega
  apply hr
  change PowerSeries.coeff r F*PowerSeries.coeff n ((PowerSeries.C γ*PowerSeries.X*T)^r)=0
  rw [protectedRoot_power_coeff_zero T γ n r hnr,mul_zero]

private theorem protectedRoot_mul_subst_coeff (T B F : PowerSeries ℝ) (γ : ℝ) (n : ℕ) :
    PowerSeries.coeff n (B*F.subst (PowerSeries.C γ*PowerSeries.X*T))=
      ∑r ∈ Finset.range (n+1),PowerSeries.coeff r F*
        PowerSeries.coeff n (B*(PowerSeries.C γ*PowerSeries.X*T)^r) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _=∑a ∈ Finset.range (n+1),∑r ∈ Finset.range (n+1),
      PowerSeries.coeff r F*(PowerSeries.coeff a B*
        PowerSeries.coeff (n-a) ((PowerSeries.C γ*PowerSeries.X*T)^r)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [protectedRoot_subst_coeff T F γ (n-a) n (Nat.sub_le n a),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _=∑r ∈ Finset.range (n+1),∑a ∈ Finset.range (n+1),
      PowerSeries.coeff r F*(PowerSeries.coeff a B*
        PowerSeries.coeff (n-a) ((PowerSeries.C γ*PowerSeries.X*T)^r)) := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]

/-- The positive retained-length kernel has its genuine extra root T. -/
theorem protectedRoot_gap_kernel_identity (d m k : ℕ) (hk : 0 < k) :
    gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^k=
      (gramLocalTreeWeightSeries d m)^(k+1)*
        (PowerSeries.mk (fun r=>(Nat.choose (k+r-1) (k-1) : ℝ))).subst
          (PowerSeries.C (2*(m : ℝ)*(d : ℝ)⁻¹^2)*PowerSeries.X*gramLocalTreeWeightSeries d m) := by
  have h := singletonForest_gap_power_identity d m (k-1)
  have he : k-1+1=k := by omega
  rw [he] at h
  have hchoose : (fun r=>(Nat.choose (k-1+r) (k-1) : ℝ))=
      (fun r=>(Nat.choose (k+r-1) (k-1) : ℝ)) := by
    funext r
    have hi : k-1+r=k+r-1 := by omega
    rw [hi]
  rw [hchoose] at h
  rw [h,pow_succ]
  ring

/-- Exact protected singleton/leading-tree convolution, positive k only.
Its binomial index is choose(k+r-1,k-1), corresponding to length L=k+r. -/
theorem protectedRoot_gap_kernel_coeff (d m k n : ℕ) (hk : 0 < k) :
    PowerSeries.coeff n (gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^k)=
      ∑r ∈ Finset.range (n+1),(Nat.choose (k+r-1) (k-1) : ℝ)*
        (2*(m : ℝ)*(d : ℝ)⁻¹^2)^r*
          PowerSeries.coeff (n-r) ((gramLocalTreeWeightSeries d m)^(k+r+1)) := by
  rw [protectedRoot_gap_kernel_identity d m k hk,protectedRoot_mul_subst_coeff]
  apply Finset.sum_congr rfl
  intro r hr
  rw [PowerSeries.coeff_mk]
  have hrn : r ≤ n := by have hh:=Finset.mem_range.mp hr;omega
  let T := gramLocalTreeWeightSeries d m
  let γ := 2*(m : ℝ)*(d : ℝ)⁻¹^2
  have he : T^(k+1)*(PowerSeries.C γ*PowerSeries.X*T)^r=
      PowerSeries.C (γ^r)*(PowerSeries.X^r*T^(k+r+1)) := by
    rw [mul_pow,mul_pow,show (PowerSeries.C γ)^r=PowerSeries.C (γ^r)
      from (map_pow PowerSeries.C γ r).symm]
    rw [show k+r+1=(k+1)+r by omega,pow_add]
    ring
  change _*PowerSeries.coeff n (T^(k+1)*(PowerSeries.C γ*PowerSeries.X*T)^r)=_
  rw [he,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',ite_eq_left hrn]
  ring

/-- Zero retained length still has a root tree. There is no terminal
singleton token and no extra independent G factor. -/
theorem protectedRoot_gap_kernel_zero (d m n : ℕ) :
    PowerSeries.coeff n (gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^0)=
      PowerSeries.coeff n (gramLocalTreeWeightSeries d m) := by simp

/-- This is the exact series seen by the existing root-response Bessel
bound: the original retained k edges supply the X^k shift. -/
theorem protectedRoot_response_coeff (d m N k : ℕ) :
    PowerSeries.coeff N (gramLocalTreeWeightSeries d m*
      (PowerSeries.X*gramIndependentGapWeightSeries d m)^k)=
      if k ≤ N then PowerSeries.coeff (N-k)
        (gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^k) else 0 := by
  rw [mul_pow]
  have he : gramLocalTreeWeightSeries d m*
      (PowerSeries.X^k*(gramIndependentGapWeightSeries d m)^k)=
        PowerSeries.X^k*(gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^k) := by ring
  rw [he,PowerSeries.coeff_X_pow_mul']

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `protected_root_gap_composition` -/

section

/-! Finite actual protected-profile composition. B(L) is the
true globally leading-free centered numerical mass, R(k) is its actual
strict-interior-reduced mass. L=0 is kept separately. The only reindex
is a genuine finite triangle Equiv; no analytic or count hypothesis. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
variable {j d m : ℕ}

private def protectedRootTriangleEquiv (N : ℕ) :
    (ΣL : Fin N,Fin (L.val+1))≃(Σk : Fin N,Fin (N-k.val)) where
  toFun X:=⟨⟨X.2.val,by have hL:=X.1.isLt;have hk:=X.2.isLt;omega⟩,
    ⟨X.1.val-X.2.val,by
      change X.1.val-X.2.val< N-X.2.val
      have hL:=X.1.isLt
      have hk:=X.2.isLt
      omega⟩⟩
  invFun X:=⟨⟨X.1.val+X.2.val,by have hk:=X.1.isLt;have hr:=X.2.isLt;omega⟩,
    ⟨X.1.val,by change X.1.val< X.1.val+X.2.val+1;omega⟩⟩
  left_inv X:=by
    rcases X with ⟨L,k⟩
    apply Sigma.ext
    · apply Fin.ext;dsimp only;have hk:=k.isLt;omega
    · apply (Fin.heq_ext_iff (by dsimp only;have hk:=k.isLt;omega)).mpr
      rfl
  right_inv X:=by
    rcases X with ⟨k,r⟩
    apply Sigma.ext
    · rfl
    · apply (Fin.heq_ext_iff rfl).mpr
      dsimp only
      omega

private theorem protectedRoot_positive_coeff (d m N : ℕ) (k : Fin N) :
    PowerSeries.coeff (N-(k.val+1))
      (gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^(k.val+1))=
      ∑r : Fin (N-k.val),(Nat.choose (k.val+1+r.val-1) k.val : ℝ)*
        (2*(m : ℝ)*(d : ℝ)⁻¹^2)^r.val*
          PowerSeries.coeff (N-(k.val+1)-r.val)
            ((gramLocalTreeWeightSeries d m)^(k.val+1+r.val+1)) := by
  have h := protectedRoot_gap_kernel_coeff d m (k.val+1) (N-(k.val+1)) (by omega)
  have he : N-(k.val+1)+1=N-k.val := by have hk:=k.isLt;omega
  rw [←Fin.sum_univ_eq_sum_range,he] at h
  simpa only [Nat.add_sub_cancel] using h

/-- The genuine protected-site transform on an arbitrary signed sequence.
Zero length has no singleton site; positive length L+1 has L sites. -/
noncomputable def protectedRootBinomialSequence (d m : ℕ) (f : ℕ→ℝ) : ℕ→ℝ
  | 0=>f 0
  | L+1=>∑k : Fin (L+1),(L.choose k.val : ℝ)*
      (2*(m : ℝ)*(d : ℝ)⁻¹^2)^(L-k.val)*f (k.val+1)

/-- Exact finite scalar composition for ANY sequence. The actual family
identities supply this sequence separately; no family identity is assumed
here. Both protected endpoint incidences and the k=0 root are retained. -/
theorem protectedRoot_finite_coefficient_composition (d m N : ℕ) (f : ℕ→ℝ) :
    (∑L : Fin (N+1),protectedRootBinomialSequence d m f L.val*
      PowerSeries.coeff (N-L.val) ((gramLocalTreeWeightSeries d m)^(L.val+1)))=
      ∑k : Fin (N+1),f k.val*PowerSeries.coeff N
        (gramLocalTreeWeightSeries d m*
          (PowerSeries.X*gramIndependentGapWeightSeries d m)^k.val) := by
  let T:=gramLocalTreeWeightSeries d m
  let γ : ℝ:=2*(m : ℝ)*(d : ℝ)⁻¹^2
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.sub_zero,Nat.zero_add,pow_one,pow_zero,mul_one,
    protectedRootBinomialSequence,Fin.val_succ]
  apply congrArg (fun x : ℝ=>f 0*PowerSeries.coeff N T+x)
  have hsource :
      (∑L : Fin N,(∑k : Fin (L.val+1),(L.val.choose k.val : ℝ)*
        γ^(L.val-k.val)*f (k.val+1))*
          PowerSeries.coeff (N-(L.val+1)) (T^(L.val+2)))=
      ∑X : (ΣL : Fin N,Fin (L.val+1)),
        (X.1.val.choose X.2.val : ℝ)*γ^(X.1.val-X.2.val)*f (X.2.val+1)*
          PowerSeries.coeff (N-(X.1.val+1)) (T^(X.1.val+2)) := by
    simp_rw [Finset.sum_mul]
    exact (Fintype.sum_sigma
      (fun X : (ΣL : Fin N,Fin (L.val+1))=>
        (X.1.val.choose X.2.val : ℝ)*γ^(X.1.val-X.2.val)*f (X.2.val+1)*
          PowerSeries.coeff (N-(X.1.val+1)) (T^(X.1.val+2)))).symm
  change (∑L : Fin N,(∑k : Fin (L.val+1),(L.val.choose k.val : ℝ)*
    γ^(L.val-k.val)*f (k.val+1))*
      PowerSeries.coeff (N-(L.val+1)) (T^(L.val+2)))=_
  rw [hsource]
  let K : (Σk : Fin N,Fin (N-k.val))→ℝ:=fun X=>
    (Nat.choose (X.1.val+1+X.2.val-1) X.1.val : ℝ)*γ^X.2.val*f (X.1.val+1)*
      PowerSeries.coeff (N-(X.1.val+1)-X.2.val) (T^(X.1.val+1+X.2.val+1))
  calc
    _=∑X : (ΣL : Fin N,Fin (L.val+1)),K (protectedRootTriangleEquiv N X) := by
      apply Finset.sum_congr rfl
      intro X _
      rcases X with ⟨L,k⟩
      have hk:=k.isLt
      have h1 : k.val+1+(L.val-k.val)-1=L.val := by omega
      have h2 : N-(k.val+1)-(L.val-k.val)=N-(L.val+1) := by omega
      have h3 : k.val+1+(L.val-k.val)+1=L.val+2 := by omega
      change (L.val.choose k.val : ℝ)*γ^(L.val-k.val)*f (k.val+1)*
        PowerSeries.coeff (N-(L.val+1)) (T^(L.val+2))=
          (Nat.choose (k.val+1+(L.val-k.val)-1) k.val : ℝ)*
            γ^(L.val-k.val)*f (k.val+1)*
              PowerSeries.coeff (N-(k.val+1)-(L.val-k.val))
                (T^(k.val+1+(L.val-k.val)+1))
      rw [h1,h2,h3]
    _=∑X : (Σk : Fin N,Fin (N-k.val)),K X :=
      (protectedRootTriangleEquiv N).sum_comp K
    _=_ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [protectedRoot_response_coeff,ite_eq_left (by have hk:=k.isLt;omega),
        protectedRoot_positive_coeff,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [K,γ,T]
      ring

noncomputable def protectedNativeForestConvolutionMass
    (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j)) (N : ℕ) : ℝ :=
  ∑L : Fin (N+1),protectedSelectedSignedRawMass l b S (d:=d) (m:=m) L.val*
    PowerSeries.coeff (N-L.val) ((gramLocalTreeWeightSeries d m)^(L.val+1))

/-- Exact complete finite signed composition, with the zero residual
term explicit. The input masses are ACTUAL global-leading-free centered
word fibers, not a hypothetical scalar family. No lengthwise abs occurs. -/
theorem protectedNativeForestConvolutionMass_eq_root_gap
    (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j)) (N : ℕ) :
    protectedNativeForestConvolutionMass l b S (d:=d) (m:=m) N=
      protectedReducedSignedRawMass l b S (d:=d) (m:=m) 0*
        PowerSeries.coeff N (gramLocalTreeWeightSeries d m)+
      ∑k : Fin N,protectedReducedSignedRawMass l b S (d:=d) (m:=m) (k.val+1)*
        PowerSeries.coeff (N-(k.val+1))
          (gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^(k.val+1)) := by
  let R : ℕ→ℝ := protectedReducedSignedRawMass l b S (d:=d) (m:=m)
  let T := gramLocalTreeWeightSeries d m
  let γ : ℝ := 2*(m : ℝ)*(d : ℝ)⁻¹^2
  have hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ := by
    dsimp only [γ]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  unfold protectedNativeForestConvolutionMass
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.sub_zero,Nat.zero_add,pow_one,
    protectedSelectedSignedRawMass_zero,Fin.val_succ]
  apply congrArg (fun x : ℝ=>R 0*PowerSeries.coeff N T+x)
  have hprofile (L : Fin N) :
      protectedSelectedSignedRawMass l b S (d:=d) (m:=m) (L.val+1)=
        ∑k : Fin (L.val+1),(L.val.choose k.val : ℝ)*γ^(L.val-k.val)*R (k.val+1) := by
    have h := protectedSelectedSignedRawMass_binomial l b S (L.val+1) (by omega) hcal
    simpa only [Nat.add_sub_cancel,Nat.add_sub_add_right] using h
  -- The input is the strict ACTUAL raw-mass identity, including its true
  -- global leading-free/centering filter and original numerical S-sector.
  have hsource :
      (∑L : Fin N,protectedSelectedSignedRawMass l b S (d:=d) (m:=m) (L.val+1)*
        PowerSeries.coeff (N-(L.val+1)) (T^(L.val+2)))=
      ∑X : (ΣL : Fin N,Fin (L.val+1)),
        (X.1.val.choose X.2.val : ℝ)*γ^(X.1.val-X.2.val)*R (X.2.val+1)*
          PowerSeries.coeff (N-(X.1.val+1)) (T^(X.1.val+2)) := by
    simp_rw [hprofile,Finset.sum_mul]
    exact (Fintype.sum_sigma
      (fun X : (ΣL : Fin N,Fin (L.val+1))=>
        (X.1.val.choose X.2.val : ℝ)*γ^(X.1.val-X.2.val)*R (X.2.val+1)*
          PowerSeries.coeff (N-(X.1.val+1)) (T^(X.1.val+2)))).symm
  rw [hsource]
  let f : (Σk : Fin N,Fin (N-k.val))→ℝ := fun X=>
    (Nat.choose (X.1.val+1+X.2.val-1) X.1.val : ℝ)*γ^X.2.val*R (X.1.val+1)*
      PowerSeries.coeff (N-(X.1.val+1)-X.2.val) (T^(X.1.val+1+X.2.val+1))
  calc
    _=∑X : (ΣL : Fin N,Fin (L.val+1)),f (protectedRootTriangleEquiv N X) := by
      apply Finset.sum_congr rfl
      intro X _
      rcases X with ⟨L,k⟩
      have hk := k.isLt
      have h1 : k.val+1+(L.val-k.val)-1=L.val := by omega
      have h2 : N-(k.val+1)-(L.val-k.val)=N-(L.val+1) := by omega
      have h3 : k.val+1+(L.val-k.val)+1=L.val+2 := by omega
      change (L.val.choose k.val : ℝ)*γ^(L.val-k.val)*R (k.val+1)*
        PowerSeries.coeff (N-(L.val+1)) (T^(L.val+2))=
          (Nat.choose (k.val+1+(L.val-k.val)-1) k.val : ℝ)*
            γ^(L.val-k.val)*R (k.val+1)*
              PowerSeries.coeff (N-(k.val+1)-(L.val-k.val))
                (T^(k.val+1+(L.val-k.val)+1))
      rw [h1,h2,h3]
    _=∑X : (Σk : Fin N,Fin (N-k.val)),f X :=
      (protectedRootTriangleEquiv N).sum_comp f
    _=_ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [protectedRoot_positive_coeff,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [f,γ,T,R]
      ring

/-- The polynomial/source functional sees the exact root response kernel.
This is an algebraic finite coefficient identity, before any estimate. -/
theorem protectedNativeForestConvolutionMass_eq_response_coeff
    (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j)) (N : ℕ) :
    protectedNativeForestConvolutionMass l b S (d:=d) (m:=m) N=
      protectedReducedSignedRawMass l b S (d:=d) (m:=m) 0*
        PowerSeries.coeff N (gramLocalTreeWeightSeries d m)+
      ∑k : Fin N,protectedReducedSignedRawMass l b S (d:=d) (m:=m) (k.val+1)*
        PowerSeries.coeff N (gramLocalTreeWeightSeries d m*
          (PowerSeries.X*gramIndependentGapWeightSeries d m)^(k.val+1)) := by
  rw [protectedNativeForestConvolutionMass_eq_root_gap]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [protectedRoot_response_coeff,ite_eq_left (by have hk:=k.isLt;omega)]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end
