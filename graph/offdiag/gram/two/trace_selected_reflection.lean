import graph.offdiag.gram.two.trace_one_held_option_codec
import graph.finite.row_slot_substitution_no_return
import Mathlib.Data.List.OfFn
import graph.offdiag.gram.two.trace_cross_anchor_rotation
import graph.offdiag.gram.trace.reflection
import graph.offdiag.gram.two.trace_other_copy_singleton_transport

/-!
# Trace selected reflection

This module collects the following parts, each in its own section:

- `trace_one_held_signed_binomial`: INERT76, UNCOMPILED. Exact complete one-held H1 signed numerical profile transform. ALL original proper labels and held/both-NoLeading selectors remain. The weight K(A) may be signed, reciprocal or in
- `trace_selected_reflection`
-/

/-! ## `trace_one_held_signed_binomial` -/

section

/-! INERT76, UNCOMPILED. Exact complete one-held H1 signed numerical
profile transform. ALL original proper labels and held/both-NoLeading
selectors remain. The weight K(A) may be signed, reciprocal or integral
monomial; it is pulled through only by the proved actual A invariance.
This is choose(N,k), including k=0, NOT the H2 strict-interior transform. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof
variable {ell d m : ℕ}

private def oneHeldSigmaIndexFiberEquiv {A : Type*} (B : A → Type*) (a : A) :
    {x : Sigma B //x.1=a}≃B a where
  toFun x:=x.property ▸ x.val.2
  invFun x:=⟨⟨a,x⟩,rfl⟩
  left_inv x:=by rcases x with ⟨⟨b,x⟩,h⟩;cases h;rfl
  right_inv x:=rfl

theorem oneHeldNoneCount_ofFn {N : ℕ} (f : Fin N → OneHeldProfileToken m) :
    oneHeldNoneCount (List.ofFn f)=FiniteOptionWord.noneCount f := by
  induction N with
  | zero=>simp only [List.ofFn_zero,oneHeldNoneCount,FiniteOptionWord.noneCount,Fin.sum_univ_zero]
  | succ N ih=>
    rw [List.ofFn_succ]
    unfold FiniteOptionWord.noneCount
    rw [Fin.sum_univ_succ]
    have hh:=ih (fun a=>f a.succ)
    unfold FiniteOptionWord.noneCount at hh
    cases hf : f 0 with
    | none=>
      simp only [oneHeldNoneCount,FiniteOptionWord.noneDegree]
      simp only [FiniteOptionWord.noneDegree] at hh
      omega
    | some t=>simpa only [hf,oneHeldNoneCount,FiniteOptionWord.noneDegree,Nat.zero_add] using hh

theorem oneHeldBase_ofFn {N : ℕ} (f : Fin N → OneHeldProfileToken m) :
    oneHeldProfileBase 0 (List.ofFn f)=FiniteOptionWord.noneCount f := by
  rw [oneHeldProfileBase_eq,Nat.zero_add,oneHeldNoneCount_ofFn]

theorem oneHeldSomeCount_ofFn {N : ℕ} (f : Fin N → OneHeldProfileToken m) :
    oneHeldSomeCount (List.ofFn f)=N-FiniteOptionWord.noneCount f := by
  have h:=oneHeldProfile_counts (List.ofFn f)
  rw [oneHeldNoneCount_ofFn,List.length_ofFn] at h
  omega

theorem oneHeldFiniteNoneCount_le {N : ℕ} (f : Fin N → OneHeldProfileToken m) :
    FiniteOptionWord.noneCount f  ≤  N := by
  have h:=oneHeldProfile_counts (List.ofFn f)
  rw [oneHeldNoneCount_ofFn,List.length_ofFn] at h
  omega

abbrev OneHeldVectorFamily (N : ℕ) :=
  Σf : Fin N → OneHeldProfileToken m,
    ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase 0 (List.ofFn f))

noncomputable def oneHeldVectorsProfileEquiv :
    (ΣN : ℕ,OneHeldVectorFamily (ell:=ell) (d:=d) (m:=m) N)≃
      OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 :=
  (Equiv.sigmaAssoc (fun (N : ℕ) (f : Fin N → OneHeldProfileToken m)=>
    ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m)
      (oneHeldProfileBase 0 (List.ofFn f)))).symm.trans
    (Equiv.sigmaCongrLeft (β:=fun xs : List (OneHeldProfileToken m)=>
      ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase 0 xs))
        List.equivSigmaTuple.symm)

theorem oneHeldVectorsProfileEquiv_index
    (X : ΣN : ℕ,OneHeldVectorFamily (ell:=ell) (d:=d) (m:=m) N) :
    (oneHeldVectorsProfileEquiv X).1.length=X.1 := by
  rcases X with ⟨N,f,W⟩
  change (List.ofFn f).length=N
  exact List.length_ofFn

noncomputable def oneHeldVectorProfileAtEquiv (N : ℕ) :
    OneHeldVectorFamily (ell:=ell) (d:=d) (m:=m) N≃
      {X : OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //X.1.length=N} :=
  (oneHeldSigmaIndexFiberEquiv (OneHeldVectorFamily (ell:=ell) (d:=d) (m:=m)) N).symm.trans
    (oneHeldVectorsProfileEquiv.subtypeEquiv (fun X=>by rw [oneHeldVectorsProfileEquiv_index]))

noncomputable def oneHeldIndependentVectorEquiv (N : ℕ) :
    OneHeldVectorFamily (ell:=ell) (d:=d) (m:=m) N≃OneHeldWord N ell d m :=
  (oneHeldVectorProfileAtEquiv N).trans (oneHeldFixedStripEquiv N)

theorem oneHeldIndependentVectorEquiv_gate (N : ℕ)
    (X : OneHeldVectorFamily (ell:=ell) (d:=d) (m:=m) N)
    (u : Fin 4) (hu : 2  ≤  u.val) (z : GramWickSlot ell) :
    OneHeldFullGate u z (oneHeldIndependentVectorEquiv N X) ↔ OneHeldFullGate u z X.2.val := by
  exact oneHeldFixedStripEquiv_full_gate_iff N (oneHeldVectorProfileAtEquiv N X) u hu z

private theorem oneHeldFixedStripEquiv_crossingCount (N : ℕ)
    (X : {X : OneHeldProfileFamily (ell:=ell) (d:=d) (m:=m) 0 //X.1.length=N}) :
    oneHeldCrossingCount (oneHeldFixedStripEquiv N X)=oneHeldCrossingCount X.val.2.val := by
  have hL : oneHeldProfileLength 0 X.val.1=N :=
    (oneHeldProfileLength_eq 0 X.val.1).trans (by simpa only [Nat.zero_add] using X.property)
  have heq : oneHeldFixedStripEquiv N X =
      (hL ▸ oneHeldProfileWriter 0 X.val.1 X.val.2) := by
    rfl
  rw [heq]
  have hcast {a b : ℕ} (h : a=b) (W : OneHeldWord a ell d m) :
      oneHeldCrossingCount (h ▸ W)=oneHeldCrossingCount W := by
    cases h
    rfl
  exact (hcast hL _).trans (oneHeldProfileWriter_crossingCount 0 X.val.1 X.val.2)

theorem oneHeldIndependentVectorEquiv_crossingCount (N : ℕ)
    (X : OneHeldVectorFamily (ell:=ell) (d:=d) (m:=m) N) :
    oneHeldCrossingCount (oneHeldIndependentVectorEquiv N X)=oneHeldCrossingCount X.2.val :=
  oneHeldFixedStripEquiv_crossingCount N (oneHeldVectorProfileAtEquiv N X)

noncomputable local instance oneHeldFiniteWordEnumeration (N : ℕ) :
    Fintype (OneHeldWord N ell d m) := Fintype.ofFinite _
noncomputable local instance oneHeldFiniteReducedEnumeration (N : ℕ) :
    Fintype (ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) N) := Fintype.ofFinite _

noncomputable def oneHeldGaussianNormalizer (N : ℕ) : ℝ :=
  (d : ℝ)⁻¹^(2*(N+1+ell))

noncomputable def oneHeldSignedGatedMass (u : Fin 4) (z : GramWickSlot ell)
    (K : ℕ → ℝ) (N : ℕ) : ℝ :=
  oneHeldGaussianNormalizer (ell:=ell) (d:=d) N*
    ∑W : OneHeldWord N ell d m,if OneHeldFullGate u z W then K (oneHeldCrossingCount W) else 0

noncomputable def oneHeldReducedSignedGatedMass (u : Fin 4) (z : GramWickSlot ell)
    (K : ℕ → ℝ) (N : ℕ) : ℝ :=
  oneHeldGaussianNormalizer (ell:=ell) (d:=d) N*
    ∑W : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) N,
      if OneHeldFullGate u z W.val then K (oneHeldCrossingCount W.val) else 0

private theorem oneHeldWordWeight_const (a : ℝ) {N : ℕ}
    (f : Fin N → OneHeldProfileToken m) :
    FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>a) f=
      a^(N-FiniteOptionWord.noneCount f) := by
  induction N with
  | zero=>simp [FiniteOptionWord.wordWeight,FiniteOptionWord.noneCount]
  | succ N ih=>
    have hc : FiniteOptionWord.noneCount f=FiniteOptionWord.noneDegree (f 0)+
      FiniteOptionWord.noneCount (fun i=>f i.succ) := Fin.sum_univ_succ _
    rw [FiniteOptionWord.wordWeight,Fin.prod_univ_succ]
    change FiniteOptionWord.tokenWeight (fun _ : OneHeldToken m=>a) (f 0)*
      FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>a) (fun i=>f i.succ)=_
    rw [ih,hc]
    have hn:=oneHeldFiniteNoneCount_le (fun i=>f i.succ)
    cases hf : f 0 with
    | none=>simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,one_mul];congr 1;omega
    | some t=>
      simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,Nat.zero_add]
      rw [show N+1-FiniteOptionWord.noneCount (fun i=>f i.succ)=
        N-FiniteOptionWord.noneCount (fun i=>f i.succ)+1 by omega,pow_succ]
      ring

theorem oneHeldSignedGatedMass_vector (N : ℕ) (u : Fin 4) (hu : 2  ≤  u.val)
    (z : GramWickSlot ell) (K : ℕ → ℝ) :
    oneHeldSignedGatedMass (d:=d) (m:=m) u z K N=
      ∑f : Fin N → OneHeldProfileToken m,
        FiniteOptionWord.wordWeight (fun _ : OneHeldToken m=>(d : ℝ)⁻¹^2) f*
          oneHeldReducedSignedGatedMass (d:=d) (m:=m) u z K (FiniteOptionWord.noneCount f) := by
  have he:=(oneHeldIndependentVectorEquiv (ell:=ell) (d:=d) (m:=m) N).sum_comp
    (fun W=>if OneHeldFullGate u z W then K (oneHeldCrossingCount W) else 0)
  unfold oneHeldSignedGatedMass
  rw [←he,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have ht :
      (∑W : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase 0 (List.ofFn f)),
        if OneHeldFullGate u z (oneHeldIndependentVectorEquiv N ⟨f,W⟩) then
          K (oneHeldCrossingCount (oneHeldIndependentVectorEquiv N ⟨f,W⟩)) else 0)=
      ∑W : ReducedOneHeldWord (ell:=ell) (d:=d) (m:=m) (oneHeldProfileBase 0 (List.ofFn f)),
        if OneHeldFullGate u z W.val then K (oneHeldCrossingCount W.val) else 0 := by
    apply Finset.sum_congr rfl
    intro W _
    rw [oneHeldIndependentVectorEquiv_crossingCount]
    by_cases h : OneHeldFullGate u z W.val
    · rw [ite_eq_left ((oneHeldIndependentVectorEquiv_gate N ⟨f,W⟩ u hu z).mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun h'=>h ((oneHeldIndependentVectorEquiv_gate N ⟨f,W⟩ u hu z).mp h')),ite_eq_right h]
  rw [ht,oneHeldBase_ofFn,oneHeldWordWeight_const]
  have hnone:=oneHeldFiniteNoneCount_le f
  have hn:=oneHeld_full_gaussian_normalizer (FiniteOptionWord.noneCount f)
    (N-FiniteOptionWord.noneCount f) ell d
  have hN : FiniteOptionWord.noneCount f+(N-FiniteOptionWord.noneCount f)=N := by omega
  rw [hN] at hn
  unfold oneHeldReducedSignedGatedMass oneHeldGaussianNormalizer
  rw [hn]
  ring

private theorem oneHeldWeightedWord_group (w : OneHeldToken m → ℝ) (N : ℕ) (H : ℕ → ℝ) :
    (∑f : Fin N → OneHeldProfileToken m,FiniteOptionWord.wordWeight w f*H (FiniteOptionWord.noneCount f))=
      ∑k : Fin (N+1),(N.choose k.val : ℝ)*(∑a : OneHeldToken m,w a)^(N-k.val)*H k.val := by
  have hsplit (f : Fin N → OneHeldProfileToken m) :
      FiniteOptionWord.wordWeight w f*H (FiniteOptionWord.noneCount f)=
        ∑k : Fin (N+1),if FiniteOptionWord.noneCount f=k.val then
          FiniteOptionWord.wordWeight w f*H k.val else 0 := by
    let a : Fin (N+1):=⟨FiniteOptionWord.noneCount f,by have h:=oneHeldFiniteNoneCount_le f;omega⟩
    rw [Finset.sum_eq_single a]
    · simp [a]
    · intro k _ hka;rw [ite_eq_right (by intro he;exact hka (Fin.ext he.symm))]
    · intro ha;exact False.elim (ha (Finset.mem_univ a))
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hs:=FiniteOptionWord.signed_word_coefficient w N k.val
  rw [←hs,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> simp_all

/-- Exact complete actual-family binomial identity. The original native
path length N can be zero; the k=0 response is retained, not omitted. -/
theorem oneHeldSignedGatedMass_binomial (N : ℕ) (u : Fin 4) (hu : 2  ≤  u.val)
    (z : GramWickSlot ell) (K : ℕ → ℝ) {γ : ℝ}
    (hcal : 2*(m : ℝ)/(d : ℝ)^2=γ) :
    oneHeldSignedGatedMass (d:=d) (m:=m) u z K N=
      ∑k : Fin (N+1),(N.choose k.val : ℝ)*γ^(N-k.val)*
        oneHeldReducedSignedGatedMass (d:=d) (m:=m) u z K k.val := by
  rw [oneHeldSignedGatedMass_vector N u hu z K]
  have hs : (∑a : OneHeldToken m,(d : ℝ)⁻¹^2)=γ := by
    rw [Finset.sum_const,Finset.card_univ,oneHeldToken_card,nsmul_eq_mul]
    rw [←hcal]
    push_cast
    rw [div_eq_mul_inv,inv_pow]
  have hg:=oneHeldWeightedWord_group (m:=m) (fun _ : OneHeldToken m=>(d : ℝ)⁻¹^2) N
    (fun k=>oneHeldReducedSignedGatedMass (d:=d) (m:=m) u z K k)
  rwa [hs] at hg

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end

/-! ## `trace_selected_reflection` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof
variable {k ell d m : ℕ}

def leftFactorReflection : Equiv.Perm (Factors k ell) :=
  Equiv.sumCongr (gramFactorReflection k) (Equiv.refl _)

def leftSlotReflection : Equiv.Perm (Slots k ell) :=
  Equiv.sumCongr (gramSlotReflection k) (Equiv.refl _)

@[simp] theorem leftSlotReflection_color (z : Slots k ell) :
    color (leftSlotReflection z) = leftFactorReflection (color z) := by
  cases z <;> rfl

@[simp] theorem leftSlotReflection_copy (z : Slots k ell) :
    copy (leftSlotReflection z) = copy z := by cases z <;> rfl

@[simp] theorem leftSlotReflection_twice (z : Slots k ell) :
    leftSlotReflection (leftSlotReflection z) = z := by
  cases z with
  | inl z => exact congrArg Sum.inl (gramSlotReflection_twice z)
  | inr z => rfl

@[simp] theorem leftSlotReflection_symm :
    (leftSlotReflection (k:=k) (ell:=ell)).symm = leftSlotReflection := by
  apply Equiv.ext
  intro z
  apply (leftSlotReflection (k:=k) (ell:=ell)).injective
  rw [Equiv.apply_symm_apply, leftSlotReflection_twice]

noncomputable def rawLeftReflect (P : Raw k ell) : Raw k ell := by
  let E := leftSlotReflection (k:=k) (ell:=ell)
  refine ⟨E.trans (P.val.trans E.symm), ?_, ?_⟩
  · intro z
    change E.symm (P.val (E (E.symm (P.val (E z))))) = z
    rw [Equiv.apply_symm_apply, P.property.1, Equiv.symm_apply_apply]
  · intro z hz
    have hh := congrArg (leftFactorReflection (k:=k) (ell:=ell)) hz
    have hE (w : Slots k ell) : leftFactorReflection (color (E.symm w)) = color w := by
      rw [← leftSlotReflection_color, Equiv.apply_symm_apply]
    change leftFactorReflection (color (E.symm (P.val (E z)))) =
      leftFactorReflection (color z) at hh
    rw [hE, ← leftSlotReflection_color] at hh
    exact P.property.2 (E z) hh

@[simp] theorem rawLeftReflect_apply (P : Raw k ell) (z : Slots k ell) :
    (rawLeftReflect P).val z = leftSlotReflection.symm (P.val (leftSlotReflection z)) := rfl

theorem rawLeftReflect_mate (P : Raw k ell) (z : Slots k ell) :
    leftSlotReflection ((rawLeftReflect P).val z) = P.val (leftSlotReflection z) :=
  Equiv.apply_symm_apply _ _

@[simp] theorem rawLeftReflect_twice (P : Raw k ell) : rawLeftReflect (rawLeftReflect P) = P := by
  apply Wick.Pairing.ext
  intro z
  simp only [rawLeftReflect_apply, leftSlotReflection_symm, leftSlotReflection_twice]

theorem leftCrossingSlots_leftReflect_iff (P : Raw k ell) (z : GramWickSlot k) :
    z ∈ leftCrossingSlots (rawLeftReflect P)  ↔  gramSlotReflection k z ∈ leftCrossingSlots P := by
  have h := congrArg copy (rawLeftReflect_mate P (.inl z))
  rw [leftSlotReflection_copy] at h
  change copy ((rawLeftReflect P).val (.inl z)) =
    copy (P.val (.inl (gramSlotReflection k z))) at h
  simp only [mem_leftCrossingSlots, h]

noncomputable def leftCrossAnchorReflectionEquiv (P : Raw k ell) :
    LeftCrossAnchor (rawLeftReflect P) ≃ LeftCrossAnchor P where
  toFun z := ⟨gramSlotReflection k z.val, (leftCrossingSlots_leftReflect_iff P z.val).mp z.property⟩
  invFun z := ⟨gramSlotReflection k z.val, by
    apply (leftCrossingSlots_leftReflect_iff P _).mpr
    simpa only [gramSlotReflection_twice] using z.property⟩
  left_inv z := by apply Subtype.ext; exact gramSlotReflection_twice z.val
  right_inv z := by apply Subtype.ext; exact gramSlotReflection_twice z.val

@[simp] theorem leftCrossingCount_leftReflect (P : Raw k ell) :
    leftCrossingCount (rawLeftReflect P) = leftCrossingCount P := by
  rw [leftCrossingCount_eq_card_anchor, leftCrossingCount_eq_card_anchor]
  exact Nat.card_congr (leftCrossAnchorReflectionEquiv P)

theorem rawLeftReflect_crossing_iff (P : Raw k ell) (z : Slots k ell) :
    Crossing (rawLeftReflect P) (leftSlotReflection z)  ↔  Crossing P z := by
  have hm : (rawLeftReflect P).val (leftSlotReflection z) =
      leftSlotReflection (P.val z) := by
    simp only [rawLeftReflect_apply,leftSlotReflection_twice,leftSlotReflection_symm]
  simp only [Crossing,hm,leftSlotReflection_copy]

/-- The original held crossing leg and its original mate, not just A. -/
theorem rawLeftReflect_held_mate_iff (P : Raw k ell) (e : Fin k) (u : Fin 4)
    (z : GramWickSlot ell) :
    (rawLeftReflect P).val (.inl (gramFactorSlot (Fin.rev e, gramReflectionFactorFlip u))) = .inr z  ↔ 
      P.val (.inl (gramFactorSlot (e,u))) = .inr z := by
  have hs : gramSlotReflection k (gramFactorSlot (e,u)) =
      gramFactorSlot (Fin.rev e, gramReflectionFactorFlip u) := rfl
  have he : leftSlotReflection (.inl (gramFactorSlot (Fin.rev e,gramReflectionFactorFlip u))) =
      (.inl (gramFactorSlot (e,u)) : Slots k ell) := by
    change Sum.inl (gramSlotReflection k (gramFactorSlot (Fin.rev e,gramReflectionFactorFlip u))) = _
    rw [← hs,gramSlotReflection_twice]
  have hm := rawLeftReflect_mate P (.inl (gramFactorSlot (Fin.rev e,gramReflectionFactorFlip u)))
  rw [he] at hm
  have hr : leftSlotReflection (.inr z : Slots k ell) = .inr z := rfl
  constructor
  · intro h
    exact hm.symm.trans ((congrArg leftSlotReflection h).trans hr)
  · intro h
    apply (leftSlotReflection (k:=k) (ell:=ell)).injective
    exact hm.trans (h.trans hr.symm)

/-- Copy0 labels reflect physically; copy1 is not touched. -/
def labelReflect (X : GramWickLabeling k d m) : GramWickLabeling k d m where
  sample i := X.sample (gramSampleReflection k i)
  coordinate c := X.coordinate (gramCoordinateReflection k c)
  coordinate_distinct i := X.coordinate_distinct (Fin.rev i)

@[simp] theorem labelReflect_twice (X : GramWickLabeling k d m) :
    labelReflect (labelReflect X) = X := by
  apply GramWickLabeling.ext
  · funext i; exact congrArg X.sample (gramSampleReflection_twice i)
  · funext c; exact congrArg X.coordinate (gramCoordinateReflection_twice c)

theorem labelReflect_numericCoordinate (X : GramWickLabeling k d m) (z : GramWickSlot k) :
    (labelReflect X).numericCoordinate z.1 = X.numericCoordinate (gramSlotReflection k z).1 := by
  apply Prod.ext
  · exact congrArg X.sample (gramFactorReflection_sample z.1).symm
  · exact congrArg X.coordinate (gramFactorReflection_coordinate z.1).symm

theorem numericCoordinate_leftReflect (L : PairLabels k ell d m) (z : Slots k ell) :
    numericCoordinate (labelReflect L.1) L.2 z =
      numericCoordinate L.1 L.2 (leftSlotReflection z) := by
  cases z with
  | inl z => exact labelReflect_numericCoordinate L.1 z
  | inr z => rfl

noncomputable def wordLeftReflect (W : ProtectedPath.ActualNumericWord k ell d m) :
    ProtectedPath.ActualNumericWord k ell d m := by
  refine ⟨rawLeftReflect W.1, ⟨(labelReflect W.2.val.1,W.2.val.2), ?_⟩⟩
  intro z
  rw [numericCoordinate_leftReflect, numericCoordinate_leftReflect, rawLeftReflect_mate]
  exact W.2.property (leftSlotReflection z)

@[simp] theorem wordLeftReflect_raw (W : ProtectedPath.ActualNumericWord k ell d m) :
    (wordLeftReflect W).1 = rawLeftReflect W.1 := rfl

@[simp] theorem wordLeftReflect_twice (W : ProtectedPath.ActualNumericWord k ell d m) :
    wordLeftReflect (wordLeftReflect W) = W := by
  apply numericWordData_injective
  apply Prod.ext
  · exact rawLeftReflect_twice W.1
  · apply Prod.ext
    · exact labelReflect_twice W.2.val.1
    · rfl

noncomputable def actualNumericWordLeftReflectionEquiv :
    ProtectedPath.ActualNumericWord k ell d m ≃ ProtectedPath.ActualNumericWord k ell d m where
  toFun := wordLeftReflect
  invFun := wordLeftReflect
  left_inv := wordLeftReflect_twice
  right_inv := wordLeftReflect_twice

section OtherCopy
variable (hell : 0 < ell) (P : Raw k ell)

private def otherReflection : Equiv.Perm (Slots ell k) :=
  Equiv.sumCongr (Equiv.refl (GramWickSlot ell)) (gramSlotReflection k)

private theorem otherReflection_swap (z : Slots k ell) :
    otherReflection (k:=k) (ell:=ell) (Sum.swap z) = Sum.swap (leftSlotReflection z) := by
  cases z <;> rfl

private theorem swap_otherReflection (z : Slots ell k) :
    Sum.swap (otherReflection z) = leftSlotReflection (Sum.swap z) := by cases z <;> rfl

private theorem otherReflection_mate (z : Slots ell k) :
    otherReflection ((rawSwap (rawLeftReflect P)).val z) =
      (rawSwap P).val (otherReflection z) := by
  rw [rawSwap_apply,otherReflection_swap,rawLeftReflect_mate,rawSwap_apply,swap_otherReflection]

private theorem otherReflection_local {q : ℕ} (a : Fin ell) (hq : q  ≤  ell) (z : GramWickSlot q) :
    otherReflection (localSlot (ell:=k) hell a hq z) = localSlot hell a hq z := rfl

private theorem other_reflection_closed_iff (J : CyclicSite ell) :
    J.Closed hell (rawSwap (rawLeftReflect P))  ↔  J.Closed hell (rawSwap P) := by
  constructor
  · intro h z hz
    obtain ⟨v,rfl⟩ := (localSlot_range_iff hell J.start J.bound z).mpr hz
    obtain ⟨w,hw⟩ := (localSlot_range_iff hell J.start J.bound _).mpr
      (h _ ((localSlot_range_iff hell J.start J.bound _).mp ⟨v,rfl⟩))
    have hh := otherReflection_mate P (localSlot hell J.start J.bound v)
    rw [← hw,otherReflection_local,otherReflection_local] at hh
    exact (localSlot_range_iff hell J.start J.bound _).mp ⟨w,hh⟩
  · intro h z hz
    obtain ⟨v,rfl⟩ := (localSlot_range_iff hell J.start J.bound z).mpr hz
    obtain ⟨w,hw⟩ := (localSlot_range_iff hell J.start J.bound _).mpr
      (h _ ((localSlot_range_iff hell J.start J.bound _).mp ⟨v,rfl⟩))
    have hh := otherReflection_mate P (localSlot hell J.start J.bound v)
    rw [otherReflection_local,← hw] at hh
    have he : (rawSwap (rawLeftReflect P)).val (localSlot hell J.start J.bound v) =
        localSlot hell J.start J.bound w :=
      otherReflection.injective (hh.trans (otherReflection_local hell J.start J.bound w).symm)
    exact (localSlot_range_iff hell J.start J.bound _).mp ⟨w,he.symm⟩

private theorem other_reflection_localRaw (J : CyclicSite ell)
    (h : J.Closed hell (rawSwap (rawLeftReflect P))) (h' : J.Closed hell (rawSwap P)) :
    localRaw hell J.start J.bound (rawSwap (rawLeftReflect P)) h =
      localRaw hell J.start J.bound (rawSwap P) h' := by
  exact cyclic_local_raw_embedding (rawSwap (rawLeftReflect P)) (rawSwap P)
    (otherReflection (k:=k) (ell:=ell)).toEmbedding (fun _ => rfl)
    (fun z => (otherReflection_mate P z).symm) hell J h h'

/-- Reflection of copy0 changes no whole original copy1 leading interval. -/
theorem cyclicNoLeading_other_leftReflect_iff :
    CyclicNoLeading hell (rawSwap (rawLeftReflect P))  ↔  CyclicNoLeading hell (rawSwap P) := by
  have hc (J : CyclicSite ell) := other_reflection_closed_iff hell P J
  have hl (J : CyclicSite ell) :
      J.Leading hell (rawSwap (rawLeftReflect P))  ↔  J.Leading hell (rawSwap P) := by
    constructor
    · rintro ⟨h,hδ⟩
      refine ⟨(hc J).mp h,?_⟩
      rw [← other_reflection_localRaw hell P J h ((hc J).mp h)]
      exact hδ
    · rintro ⟨h,hδ⟩
      refine ⟨(hc J).mpr h,?_⟩
      rw [other_reflection_localRaw hell P J ((hc J).mpr h) h]
      exact hδ
  constructor <;> intro h J hJ
  · exact h J ((hl J).mpr hJ)
  · exact h J ((hl J).mp hJ)

end OtherCopy

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end
