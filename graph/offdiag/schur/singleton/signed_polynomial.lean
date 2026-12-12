import graph.offdiag.schur.singleton.fixed_degree_equiv
import graph.finite.row_slot_substitution_no_return
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Signed polynomial

This module collects the following parts, each in its own section:

- `independent_vectors`: Independent fixed-length Option vectors for the genuine strip family. The lower degree is the computed number of retained positions; all token choices remain independent and all true raw/label inverse
- `signed_binomial`: Complete signed singleton resummation at fixed original length. The actual original raw/all-label family is reindexed by the proved independent strip codec before the exact Option-word coefficient is 
- `signed_polynomial`: Whole signed finite polynomial regrouping of the genuine singleton strips. The complete token sum is evaluated before coefficients are combined: it is exactly the translation p(X+gamma), with the same
-/

/-! ## `independent_vectors` -/

section

/-! Independent fixed-length Option vectors for the genuine strip
family. The lower degree is the computed number of retained positions;
all token choices remain independent and all true raw/label inverses
come from the proved complete strip codec. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

 theorem singletonProfileRetainedCount_ofFn {N : ℕ} (f : Fin N → SingletonProfileToken m) :
    singletonProfileRetainedCount (List.ofFn f)=FiniteOptionWord.noneCount f := by
  induction N with
  | zero => simp only [List.ofFn_zero,singletonProfileRetainedCount,FiniteOptionWord.noneCount,Fin.sum_univ_zero]
  | succ N ih =>
    rw [List.ofFn_succ]
    unfold FiniteOptionWord.noneCount
    rw [Fin.sum_univ_succ]
    have hh := ih (fun j=>f j.succ)
    unfold FiniteOptionWord.noneCount at hh
    cases hf : f 0 with
    | none =>
      simp only [singletonProfileRetainedCount,FiniteOptionWord.noneDegree]
      simp only [FiniteOptionWord.noneDegree] at hh
      omega
    | some t => simpa only [hf,singletonProfileRetainedCount,FiniteOptionWord.noneDegree,Nat.zero_add] using hh

 theorem singletonProfileBase_ofFn {N : ℕ} (f : Fin N → SingletonProfileToken m) :
    singletonProfileBase 0 (List.ofFn f)=FiniteOptionWord.noneCount f := by
  rw [singletonProfileBase_eq_retained,Nat.zero_add,singletonProfileRetainedCount_ofFn]

 theorem singletonProfileInsertedCount_ofFn {N : ℕ} (f : Fin N → SingletonProfileToken m) :
    singletonProfileInsertedCount (List.ofFn f)=N-FiniteOptionWord.noneCount f := by
  have h:=singletonProfile_counts (List.ofFn f)
  rw [singletonProfileRetainedCount_ofFn,List.length_ofFn] at h
  omega

 theorem singletonProfileNoneCount_le {N : ℕ} (f : Fin N → SingletonProfileToken m) :
    FiniteOptionWord.noneCount f ≤ N := by
  have h:=singletonProfile_counts (List.ofFn f)
  rw [singletonProfileRetainedCount_ofFn,List.length_ofFn] at h
  omega

section Vectors
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

abbrev NoLeadingReducedChartWord (n : ℕ) :=
  {X : ReducedProperChartWord τ l s b (d:=d) (m:=m) n // ProperChartNoLeading τ l s b X.val}

abbrev SingletonVectorFamily (N : ℕ) :=
  Σf : Fin N → SingletonProfileToken m,
    NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase 0 (List.ofFn f))

noncomputable def singletonReducedProfilePresentation :
    (Σxs : List (SingletonProfileToken m),NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase 0 xs)) ≃
      NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m) where
  toFun X := ⟨⟨X.1,X.2.val⟩,X.2.property⟩
  invFun X := ⟨X.val.1,⟨X.val.2,X.property⟩⟩
  left_inv X := by rcases X with ⟨xs,X,h⟩;rfl
  right_inv X := by rcases X with ⟨⟨xs,X⟩,h⟩;rfl

noncomputable def singletonVectorsProfileEquiv :
    (ΣN,SingletonVectorFamily τ l s b (d:=d) (m:=m) N) ≃ NoLeadingSingletonProfileFamily τ l s b (d:=d) (m:=m) :=
  (Equiv.sigmaAssoc (fun (N : ℕ) (f : Fin N → SingletonProfileToken m)=>
    NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase 0 (List.ofFn f)))).symm.trans
    ((Equiv.sigmaCongrLeft (β:=fun xs : List (SingletonProfileToken m)=>
      NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) (singletonProfileBase 0 xs))
        (List.equivSigmaTuple).symm).trans (singletonReducedProfilePresentation τ l s b))

 omit [Fintype I] in
 theorem singletonVectorsProfileEquiv_list (N : ℕ) (X : SingletonVectorFamily τ l s b (d:=d) (m:=m) N) :
    (singletonVectorsProfileEquiv τ l s b ⟨N,X⟩).val.1=List.ofFn X.1 := rfl

 omit [Fintype I] in
 theorem singletonVectorsProfileEquiv_index (X : (ΣN,SingletonVectorFamily τ l s b (d:=d) (m:=m) N)) :
    (singletonVectorsProfileEquiv τ l s b X).val.1.length=X.1 := by
  rcases X with ⟨N,X⟩
  rw [singletonVectorsProfileEquiv_list,List.length_ofFn]

noncomputable def singletonVectorProfileAtEquiv (N : ℕ) :
    SingletonVectorFamily τ l s b (d:=d) (m:=m) N ≃ NoLeadingSingletonProfilesAt τ l s b (d:=d) (m:=m) N :=
  (singletonSigmaFiberEquiv (SingletonVectorFamily τ l s b (d:=d) (m:=m)) N).symm.trans
    (Equiv.subtypeEquiv (singletonVectorsProfileEquiv τ l s b)
      (fun X=>by rw [singletonVectorsProfileEquiv_index]))

noncomputable def singletonIndependentVectorEquiv (N : ℕ) :
    SingletonVectorFamily τ l s b (d:=d) (m:=m) N ≃ NoLeadingProperChartWord τ l s b (d:=d) (m:=m) N :=
  (singletonVectorProfileAtEquiv τ l s b N).trans (singletonNoLeadingAtEquiv τ l s b N)

 theorem singletonIndependentVectorEquiv_signed_weight (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (N : ℕ) (X : SingletonVectorFamily τ l s b (d:=d) (m:=m) N) :
    properChartSignedWeight τ l s b kind (singletonIndependentVectorEquiv τ l s b N X).val=
      (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount X.1))*properChartSignedWeight τ l s b kind X.2.val.val := by
  have h:=singletonNoLeadingAtEquiv_signed_weight τ l s b kind N (singletonVectorProfileAtEquiv τ l s b N X)
  change properChartSignedWeight τ l s b kind (singletonIndependentVectorEquiv τ l s b N X).val=
    (d : ℝ)⁻¹^(2*singletonProfileInsertedCount (List.ofFn X.1))*properChartSignedWeight τ l s b kind X.2.val.val at h
  rw [singletonProfileInsertedCount_ofFn] at h
  exact h
end Vectors
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `signed_binomial` -/

section

/-! Complete signed singleton resummation at fixed original length.
The actual original raw/all-label family is reindexed by the proved
independent strip codec before the exact Option-word coefficient is
used. The same NoLeading reduced word remains inside every summand. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

theorem singletonWordWeight_const (z : ℝ) {N : ℕ} (f : Fin N → SingletonProfileToken m) :
    FiniteOptionWord.wordWeight (fun _ : SingletonToken m=>z) f=z^(N-FiniteOptionWord.noneCount f) := by
  induction N with
  | zero => simp [FiniteOptionWord.wordWeight,FiniteOptionWord.noneCount]
  | succ N ih =>
    have hc : FiniteOptionWord.noneCount f=FiniteOptionWord.noneDegree (f 0)+
        FiniteOptionWord.noneCount (fun j=>f j.succ) := by
      exact Fin.sum_univ_succ _
    rw [FiniteOptionWord.wordWeight,Fin.prod_univ_succ]
    change FiniteOptionWord.tokenWeight (fun _ : SingletonToken m=>z) (f 0)*
      FiniteOptionWord.wordWeight (fun _ : SingletonToken m=>z) (fun j=>f j.succ)=_
    rw [ih,hc]
    have hn:=singletonProfileNoneCount_le (fun j=>f j.succ)
    cases hf : f 0 with
    | none => simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,one_mul];congr 1;omega
    | some t =>
      simp only [FiniteOptionWord.tokenWeight,FiniteOptionWord.noneDegree,Nat.zero_add]
      rw [show N+1-FiniteOptionWord.noneCount (fun j=>f j.succ)=
        (N-FiniteOptionWord.noneCount (fun j=>f j.succ))+1 by omega,pow_succ]
      ring

theorem singletonWeightedWord_group (w : SingletonToken m → ℝ) (N : ℕ) (h : ℕ → ℝ) :
    (∑f : Fin N → SingletonProfileToken m,FiniteOptionWord.wordWeight w f*h (FiniteOptionWord.noneCount f))=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*(∑a : SingletonToken m,w a)^(N-n.val)*h n.val := by
  have hsplit (f : Fin N → SingletonProfileToken m) :
      FiniteOptionWord.wordWeight w f*h (FiniteOptionWord.noneCount f)=
        ∑n : Fin (N+1),if FiniteOptionWord.noneCount f=n.val then FiniteOptionWord.wordWeight w f*h n.val else 0 := by
    let j : Fin (N+1) := ⟨FiniteOptionWord.noneCount f,by have hn:=singletonProfileNoneCount_le f;omega⟩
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
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)
  (kind : I → VerticalDiagonalMixedRootWick.RootKind d)

noncomputable local instance singletonUpperWordFintype (n : ℕ) :
    Fintype (NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n) := Fintype.ofFinite _
noncomputable local instance singletonReducedWordFintype (n : ℕ) :
    Fintype (NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n) := by
  let f : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n → NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n :=
    fun X=>⟨X.val.val,X.property⟩
  have hf : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun Z : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n => Z.val) h
  letI : Finite (NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n) := Finite.of_injective f hf
  exact Fintype.ofFinite _

noncomputable def singletonNoLeadingSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n,properChartSignedWeight τ l s b kind X.val

noncomputable def singletonReducedNoLeadingSignedMass (n : ℕ) : ℝ :=
  ∑X : NoLeadingReducedChartWord τ l s b (d:=d) (m:=m) n,properChartSignedWeight τ l s b kind X.val.val

 theorem singletonSigned_vector_reindex (N : ℕ) :
    singletonNoLeadingSignedMass (m:=m) τ l s b kind N=
      ∑f : Fin N → SingletonProfileToken m,(d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f))*
        singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind (FiniteOptionWord.noneCount f) := by
  let E := singletonIndependentVectorEquiv τ l s b (d:=d) (m:=m) N
  have he := E.sum_comp (fun X=>properChartSignedWeight τ l s b kind X.val)
  change (∑X : SingletonVectorFamily τ l s b (d:=d) (m:=m) N,
    properChartSignedWeight τ l s b kind (singletonIndependentVectorEquiv τ l s b N X).val)=
      singletonNoLeadingSignedMass (m:=m) τ l s b kind N at he
  rw [←he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [singletonIndependentVectorEquiv_signed_weight τ l s b kind N]
  rw [←Finset.mul_sum]
  change _*(singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind (singletonProfileBase 0 (List.ofFn f)))=_
  rw [singletonProfileBase_ofFn]

 theorem singletonNoLeadingSignedMass_binomial (N : ℕ) :
    singletonNoLeadingSignedMass (m:=m) τ l s b kind N=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(N-n.val)*
        singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind n.val := by
  rw [singletonSigned_vector_reindex τ l s b kind N]
  have hs := singletonWeightedWord_group (fun _ : SingletonToken m=>(d : ℝ)⁻¹^2) N
    (singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind)
  have hweight (f : Fin N → SingletonProfileToken m) :
      FiniteOptionWord.wordWeight (fun _ : SingletonToken m=>(d : ℝ)⁻¹^2) f=
        (d : ℝ)⁻¹^(2*(N-FiniteOptionWord.noneCount f)) := by
    rw [singletonWordWeight_const,←pow_mul]
  simp_rw [hweight] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro n _
  have hc : (∑a : SingletonToken m,(d : ℝ)⁻¹^2)=2*(m : ℝ)*(d : ℝ)⁻¹^2 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,singletonToken_card,Nat.cast_mul,Nat.cast_ofNat]
  rw [hc]

 theorem singletonNoLeadingSignedMass_binomial_eq_gamma (γ : ℝ) (hd : 0 < d)
    (hcal : 2*(m : ℝ)=γ*(d : ℝ)^2) (N : ℕ) :
    singletonNoLeadingSignedMass (m:=m) τ l s b kind N=
      ∑n : Fin (N+1),(N.choose n.val : ℝ)*γ^(N-n.val)*singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind n.val := by
  rw [singletonNoLeadingSignedMass_binomial τ l s b kind N]
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hf : 2*(m : ℝ)*(d : ℝ)⁻¹^2=γ := by rw [hcal];field_simp [hd0]
  simp_rw [hf]
end Signed
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `signed_polynomial` -/

section

/-! Whole signed finite polynomial regrouping of the genuine singleton
strips. The complete token sum is evaluated before coefficients are
combined: it is exactly the translation p(X+gamma), with the same true
NoLeading/non-singleton residual signed masses. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite Polynomial
variable {I : Type} [Fintype I] {d m : ℕ}

private theorem singletonTranslatedPolynomial_coeff (p : ℝ[X]) (γ : ℝ) (n : ℕ) :
    (p.comp (X+C γ)).coeff n=
      ∑N ∈ p.support,p.coeff N*(N.choose n : ℝ)*γ^(N-n) := by
  have h := congrArg (fun q : ℝ[X] => (q.comp (X+C γ)).coeff n) (Polynomial.sum_C_mul_X_pow_eq p)
  simp only [Polynomial.sum,Polynomial.sum_comp,Polynomial.mul_comp,Polynomial.C_comp,
    Polynomial.pow_comp,Polynomial.X_comp,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro N _
  ring

section Polynomial
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)
  (kind : I → VerticalDiagonalMixedRootWick.RootKind d)

noncomputable def singletonNoLeadingSignedPolynomial (p : ℝ[X]) : ℝ :=
  ∑N ∈ p.support,p.coeff N*singletonNoLeadingSignedMass (m:=m) τ l s b kind N

 theorem singletonNoLeadingSignedPolynomial_eq_translated (γ : ℝ) (hd : 0 < d)
    (hcal : 2*(m : ℝ)=γ*(d : ℝ)^2) (p : ℝ[X]) :
    singletonNoLeadingSignedPolynomial (m:=m) τ l s b kind p=
      ∑n ∈ Finset.range (p.natDegree+1),(p.comp (X+C γ)).coeff n*
        singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind n := by
  have hbin (N : ℕ) : singletonNoLeadingSignedMass (m:=m) τ l s b kind N=
      ∑n ∈ Finset.range (N+1),(N.choose n : ℝ)*γ^(N-n)*singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind n := by
    rw [singletonNoLeadingSignedMass_binomial_eq_gamma τ l s b kind γ hd hcal N]
    exact Fin.sum_univ_eq_sum_range
      (fun n : ℕ => (N.choose n : ℝ)*γ^(N-n)*singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind n) (N+1)
  unfold singletonNoLeadingSignedPolynomial
  simp_rw [hbin]
  have hext (N : ℕ) (hN : N ∈ p.support) :
      (∑n ∈ Finset.range (N+1),(N.choose n : ℝ)*γ^(N-n)*singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind n)=
      ∑n ∈ Finset.range (p.natDegree+1),(N.choose n : ℝ)*γ^(N-n)*singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind n := by
    have hND : N ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hN)
    apply Finset.sum_subset (Finset.range_mono (by omega : N+1 ≤ p.natDegree+1))
    intro n _ hn
    have hNn : N < n := by simp only [Finset.mem_range,not_lt] at hn;omega
    rw [Nat.choose_eq_zero_of_lt hNn,Nat.cast_zero,zero_mul,zero_mul]
  have hsum : (∑N ∈ p.support,p.coeff N*
      ∑n ∈ Finset.range (N+1),(N.choose n : ℝ)*γ^(N-n)*singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind n)=
      ∑N ∈ p.support,∑n ∈ Finset.range (p.natDegree+1),
        (p.coeff N*(N.choose n : ℝ)*γ^(N-n))*singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind n := by
    apply Finset.sum_congr rfl
    intro N hN
    rw [hext N hN,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [singletonTranslatedPolynomial_coeff,Finset.sum_mul]
end Polynomial
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
