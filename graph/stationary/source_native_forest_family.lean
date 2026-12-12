import graph.stationary.source_native_graft_residual_length

/-!
# Source native forest family

This module collects the following parts, each in its own section:

- `source_native_array_residual_length`: The complete original residual length is recovered from a stationary native array. Empty words use literal length transport; each positive head uses its genuine computed maximal-component frontier.
- `source_native_forest_family`: The complete native maximal leading-forest raw family of an arbitrary stationary source. Independent arrays and genuine no-leading residuals are in bijection with all proper original raw words.
-/

/-! ## `source_native_array_residual_length` -/

section

/-! The complete original residual length is recovered from a stationary
native array. Empty words use literal length transport; each positive
head uses its genuine computed maximal-component frontier. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n n' : ℕ}

 theorem rawLengthCast_forestResidualLength (dgr : F→ℕ) (fc : F→ C) (V : Setoid C)
    (h : n=n') (P : RawPairing dgr n) (hp : GramProper dgr fc V P)
    (hp' : GramProper dgr fc V (rawLengthCast dgr h P)) :
    forestResidualLength dgr fc V (rawLengthCast dgr h P) hp'=forestResidualLength dgr fc V P hp:=by
  cases h
  rfl

 theorem leadingRawGraft_forestResidualLength (dgr : F→ℕ) (fc : F→ C) (V : Setoid C)
    (p : Fin (n+1)) (t : ℕ) (Q : GramRootedLeadingWord t) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P) (hp' : GramProper dgr fc V (leadingRawGraft dgr n p t Q P))
    (hf : LeadingStartLowerBound dgr fc V P hp (p.val+1)) :
    forestResidualLength dgr fc V (leadingRawGraft dgr n p t Q P) hp'=forestResidualLength dgr fc V P hp:=by
  cases t with
  | zero=>exact rawLengthCast_forestResidualLength dgr fc V (Nat.add_zero n).symm P hp hp'
  | succ t=>exact native_graft_forestResidualLength dgr fc V p (by omega) Q P hp hp' hf

 theorem leadingRawGapArrayInsert_forestResidualLength (dgr : F→ℕ) (fc : F→ C) (V : Setoid C)
    (g total n : ℕ) (hg : g≤ n+1) (A : IndependentLeadingGapArray g total) (P : RawPairing dgr n)
    (hp : GramProper dgr fc V P)
    (hp' : GramProper dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P))
    (hf : LeadingStartLowerBound dgr fc V P hp g) :
    forestResidualLength dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P) hp'=
      forestResidualLength dgr fc V P hp:=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>exact rawLengthCast_forestResidualLength dgr fc V (Nat.add_zero n).symm P hp hp'
    | succ total=>exact Empty.elim A
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let Q:=leadingRawGraft dgr n p A.1.val A.2.1 P
    let hpQ : GramProper dgr fc V Q:=
      (leadingRawGraft_gramProper_iff dgr fc V n p A.1.val A.2.1 P).mpr hp
    have hQ:=leadingRawGraft_forestResidualLength dgr fc V p A.1.val A.2.1 P hp hpQ hf
    have hfQ:=leadingRawGraft_startLowerBound dgr fc V p A.1.val A.2.1 P hp hpQ hf
    let hg' : g≤ n+A.1.val+1:=by omega
    let R:=leadingRawGapArrayInsert dgr g (total-A.1.val) (n+A.1.val) hg' A.2.2 Q
    let hpR : GramProper dgr fc V R:=
      (leadingRawGapArrayInsert_gramProper_iff dgr fc V g (total-A.1.val) (n+A.1.val) hg' A.2.2 Q).mpr hpQ
    have hR:=ih (total-A.1.val) (n+A.1.val) hg' A.2.2 Q hpQ hpR hfQ
    let h:=length_comp n total A.1.val (by have ha:=A.1.isLt;omega)
    exact (rawLengthCast_forestResidualLength dgr fc V h R hpR hp').trans (hR.trans hQ)

 theorem leadingRawGapArrayInsert_recovers_residual_length (dgr : F→ℕ) (fc : F→ C)
    (V : Setoid C) (g total n : ℕ) (hg : g≤ n+1) (A : IndependentLeadingGapArray g total)
    (P : RawPairing dgr n) (hp : GramProper dgr fc V P)
    (hp' : GramProper dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P))
    (hNo : NoLeading dgr fc V P hp) :
    forestResidualLength dgr fc V (leadingRawGapArrayInsert dgr g total n hg A P) hp'=n:=by
  have hf : LeadingStartLowerBound dgr fc V P hp g:=fun I hI=>False.elim (hNo I hI)
  exact (leadingRawGapArrayInsert_forestResidualLength dgr fc V g total n hg A P hp hp' hf).trans
    (forestResidualLength_of_noLeading dgr fc V P hp hNo)

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_native_forest_family` -/

section

/-! The complete native maximal leading-forest raw family of an arbitrary
stationary source. Independent arrays and genuine no-leading residuals
are in bijection with all proper original raw words. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
namespace LeadingInterval
open VerticalRootPairGramWick.FreeInterval
variable {F C : Type} {n : ℕ}

abbrev NativeRawForestFamily (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (n : ℕ) :=
  Σq : Fin (n+1),IndependentLeadingGapArray (q.val+1) (n-q.val) ×
    {P : ProperRaw dgr fc V q.val // NoLeading dgr fc V P.val P.property}

 theorem nativeRawForestLengthEq (n : ℕ) (q : Fin (n+1)) : q.val+(n-q.val)=n:=by have h:=q.isLt;omega

noncomputable def nativeRawForestDecode (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (Z : NativeRawForestFamily dgr fc V n) : ProperRaw dgr fc V n:=
  let q:=Z.1
  let A:=Z.2.1
  let P:=Z.2.2.val
  let R:=leadingRawGapArrayInsert dgr (q.val+1) (n-q.val) q.val le_rfl A P.val
  let hpR : GramProper dgr fc V R:=
    (leadingRawGapArrayInsert_gramProper_iff dgr fc V (q.val+1) (n-q.val) q.val le_rfl A P.val).mpr P.property
  ⟨rawLengthCast dgr (nativeRawForestLengthEq n q) R,
    (gramProper_rawLengthCast_iff dgr fc V (nativeRawForestLengthEq n q) R).mpr hpR⟩

 theorem nativeRawForestDecode_residual_length (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (Z : NativeRawForestFamily dgr fc V n) :
    forestResidualLength dgr fc V (nativeRawForestDecode dgr fc V Z).val (nativeRawForestDecode dgr fc V Z).property=Z.1.val:=by
  rcases Z with ⟨q,A,⟨⟨P,hp⟩,hno⟩⟩
  let R:=leadingRawGapArrayInsert dgr (q.val+1) (n-q.val) q.val le_rfl A P
  let hpR : GramProper dgr fc V R:=
    (leadingRawGapArrayInsert_gramProper_iff dgr fc V (q.val+1) (n-q.val) q.val le_rfl A P).mpr hp
  exact (rawLengthCast_forestResidualLength dgr fc V (nativeRawForestLengthEq n q) R hpR _).trans
    (leadingRawGapArrayInsert_recovers_residual_length dgr fc V (q.val+1) (n-q.val) q.val le_rfl A P hp hpR hno)

 theorem nativeRawForestDecode_injective (dgr : F → ℕ) (fc : F → C) (V : Setoid C) :
    Function.Injective (nativeRawForestDecode (n:=n) dgr fc V):=by
  rintro ⟨q,A,⟨⟨P,hp⟩,hno⟩⟩ ⟨r,B,⟨⟨Q,hq⟩,hnoQ⟩⟩ he
  have hlen:=congrArg (fun Z : ProperRaw dgr fc V n=>forestResidualLength dgr fc V Z.val Z.property) he
  have hl:=nativeRawForestDecode_residual_length dgr fc V (⟨q,A,⟨⟨P,hp⟩,hno⟩⟩ : NativeRawForestFamily dgr fc V n)
  have hr:=nativeRawForestDecode_residual_length dgr fc V (⟨r,B,⟨⟨Q,hq⟩,hnoQ⟩⟩ : NativeRawForestFamily dgr fc V n)
  have hqr : q=r:=Fin.ext (hl.symm.trans (hlen.trans hr))
  subst r
  have hraw:=congrArg Subtype.val he
  have hf : LeadingStartLowerBound dgr fc V P hp (q.val+1):=fun I hI=>False.elim (hno I hI)
  have hg : LeadingStartLowerBound dgr fc V Q hq (q.val+1):=fun I hI=>False.elim (hnoQ I hI)
  have hpair : (⟨A,⟨⟨P,hp⟩,hf⟩⟩ : NativeRawFrontierInput dgr fc V (q.val+1) (n-q.val) q.val)=
      ⟨B,⟨⟨Q,hq⟩,hg⟩⟩:=nativeRawFrontierDecode_injective dgr fc V (q.val+1) (n-q.val) q.val le_rfl
        (rawLengthCast_injective dgr (nativeRawForestLengthEq n q) hraw)
  have hAB : A=B:=congrArg Sigma.fst hpair
  have hpq : P=Q:=congrArg (fun Z : NativeRawFrontierInput dgr fc V (q.val+1) (n-q.val) q.val=>Z.2.val.val) hpair
  cases hAB
  cases hpq
  rfl

noncomputable def nativeRawForestEncode (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (X : ProperRaw dgr fc V n) : NativeRawForestFamily dgr fc V n:=
  ⟨⟨forestResidualLength dgr fc V X.val X.property,by have h:=forestResidualLength_le dgr fc V X.val X.property;omega⟩,
    forestNativeGapArray dgr fc V X.val X.property,
    ⟨⟨forestResidualRaw dgr fc V X.val X.property,forestResidualRaw_gramProper dgr fc V X.val X.property⟩,
      forestResidualRaw_noLeading dgr fc V X.val X.property⟩⟩

 theorem nativeRawForestDecode_encode (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (X : ProperRaw dgr fc V n) : nativeRawForestDecode dgr fc V (nativeRawForestEncode dgr fc V X)=X:=by
  apply Subtype.ext
  exact forestNativeRaw_eq dgr fc V X.val X.property

noncomputable def nativeRawForestEquiv (dgr : F → ℕ) (fc : F → C) (V : Setoid C) (n : ℕ) :
    NativeRawForestFamily dgr fc V n≃ProperRaw dgr fc V n:=
  Equiv.ofBijective (nativeRawForestDecode dgr fc V)
    ⟨nativeRawForestDecode_injective dgr fc V,fun X=>⟨nativeRawForestEncode dgr fc V X,nativeRawForestDecode_encode dgr fc V X⟩⟩

 theorem nativeRawForestEquiv_symm_eq_encode (dgr : F → ℕ) (fc : F → C) (V : Setoid C)
    (X : ProperRaw dgr fc V n) : (nativeRawForestEquiv dgr fc V n).symm X=nativeRawForestEncode dgr fc V X:=by
  apply (nativeRawForestEquiv dgr fc V n).injective
  exact ((nativeRawForestEquiv dgr fc V n).apply_symm_apply X).trans (nativeRawForestDecode_encode dgr fc V X).symm

end LeadingInterval
end EllipsoidFitting.Graph.StationaryGramSource

end
