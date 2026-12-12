import graph.stationary.source_maximal_forest_gap_arrays
import graph.offdiag.schur.stationary.right_boundary
import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.native.leading_label_weights

/-!
# Gap

This module collects the following parts, each in its own section:

- `gap_label_product`: A fixed actual stationary native forest has exactly the independent root-removed leading label product. All retained Schur source/output labels remain literal, including inactive output coordinates.
- `gap_signed_sum`: Exact signed numerical mass for each actual stationary native array. Every source injection, inactive output circle and projected root weight is retained. Only complete genuine leading local-label fib
-/

/-! ## `gap_label_product` -/

section

/-! A fixed actual stationary native forest has exactly the independent
root-removed leading label product. All retained Schur source/output
labels remain literal, including inactive output coordinates. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray LeadingWordLabels IndependentLeadingGapLabels)
open StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ}

omit [Fintype I] in
noncomputable def rawLengthCastGeneratedLabelsEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) {n n' : ℕ} (h : n=n')
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    GeneratedLabels τ (setLength l b n') s
      (rawPairingEquiv τ l s b n' (rawLengthCast (retainedDegree τ l s b) h P)) d m≃
    GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m:=by
  cases h
  exact Equiv.refl _

 omit [Fintype I] in
 theorem rawLengthCastGeneratedLabels_output_circle (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) {n n' : ℕ} (h : n=n')
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (X : GeneratedLabels τ (setLength l b n') s
      (rawPairingEquiv τ l s b n' (rawLengthCast (retainedDegree τ l s b) h P)) d m) (c : I) :
    (rawLengthCastGeneratedLabelsEquiv τ l s b h P X).circle (Quotient.mk _ (.inr (.inr c)))=
      X.circle (Quotient.mk _ (.inr (.inr c))):=by
  cases h
  rfl

noncomputable def leadingRawGraftGeneratedLabelsEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (n : ℕ) (p : Fin (n+1)) :
    (t : ℕ) → (Q : GramRootedLeadingWord t) →
      (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) →
    GeneratedLabels τ (setLength l b (n+t)) s
      (rawPairingEquiv τ l s b (n+t) (leadingRawGraft (retainedDegree τ l s b) n p t Q P)) d m≃
    GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m×LeadingWordLabels d m t Q
  | 0,Q,P=>by
    let E:=rawLengthCastGeneratedLabelsEquiv (d:=d) (m:=m) τ l s b (Nat.add_zero n).symm P
    exact E.trans {
      toFun:=fun X=>(X,())
      invFun:=Prod.fst
      left_inv:=fun _=>rfl
      right_inv:=fun X=>Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _) }
  | t+1,Q,P=>graftIndependentLabelsEquiv τ l s b p Q.val.1 Q.val.2.val (by omega) Q.property P

 omit [Fintype I] in
 theorem leadingRawGraftGeneratedLabels_output_circle (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (n : ℕ) (p : Fin (n+1)) (t : ℕ)
    (Q : GramRootedLeadingWord t)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (X : GeneratedLabels τ (setLength l b (n+t)) s
      (rawPairingEquiv τ l s b (n+t) (leadingRawGraft (retainedDegree τ l s b) n p t Q P)) d m) (c : I) :
    (leadingRawGraftGeneratedLabelsEquiv τ l s b n p t Q P X).1.circle
      (Quotient.mk _ (.inr (.inr c)))=X.circle (Quotient.mk _ (.inr (.inr c))):=by
  cases t with
  | zero=>exact rawLengthCastGeneratedLabels_output_circle τ l s b (Nat.add_zero n).symm P X c
  | succ t=>
    exact graftIndependentLabels_output_circle τ l s b p Q.val.1 Q.val.2.val
      (by omega) Q.property P X c

noncomputable def nativeGapGeneratedLabelsEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) :
    (g total n : ℕ) → (hg : g≤ n+1) → (Q : IndependentLeadingGapArray g total) →
      (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) →
    GeneratedLabels τ (setLength l b (n+total)) s
      (rawPairingEquiv τ l s b (n+total)
        (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg Q P)) d m≃
    GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m×
      IndependentLeadingGapLabels d m g total Q
  | 0,0,n,_,Q,P=>by
    let E:=rawLengthCastGeneratedLabelsEquiv (d:=d) (m:=m) τ l s b (Nat.add_zero n).symm P
    exact E.trans {
      toFun:=fun X=>(X,())
      invFun:=Prod.fst
      left_inv:=fun _=>rfl
      right_inv:=fun X=>Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _) }
  | 0,total+1,_,_,Q,_=>nomatch Q
  | g+1,total,n,hg,Q,P=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let R:=leadingRawGraft (retainedDegree τ l s b) n p Q.1.val Q.2.1 P
    let hg' : g≤ n+Q.1.val+1:=by omega
    let A:=leadingRawGapArrayInsert (retainedDegree τ l s b) g (total-Q.1.val) (n+Q.1.val) hg' Q.2.2 R
    let E:=rawLengthCastGeneratedLabelsEquiv (d:=d) (m:=m) τ l s b
      (length_comp n total Q.1.val (by have h:=Q.1.isLt;omega)) A
    E.trans ((nativeGapGeneratedLabelsEquiv τ l s b g (total-Q.1.val) (n+Q.1.val) hg' Q.2.2 R).trans
      ((Equiv.prodCongr (leadingRawGraftGeneratedLabelsEquiv τ l s b n p Q.1.val Q.2.1 P)
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

 omit [Fintype I] in
 theorem nativeGapGeneratedLabels_output_circle (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (g total n : ℕ) (hg : g≤ n+1)
    (Q : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (X : GeneratedLabels τ (setLength l b (n+total)) s
      (rawPairingEquiv τ l s b (n+total)
        (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg Q P)) d m) (c : I) :
    (nativeGapGeneratedLabelsEquiv τ l s b g total n hg Q P X).1.circle
      (Quotient.mk _ (.inr (.inr c)))=X.circle (Quotient.mk _ (.inr (.inr c))):=by
  induction g generalizing total n with
  | zero=>
    cases total with
    | zero=>exact rawLengthCastGeneratedLabels_output_circle τ l s b (Nat.add_zero n).symm P X c
    | succ total=>exact Empty.elim Q
  | succ g ih=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let R:=leadingRawGraft (retainedDegree τ l s b) n p Q.1.val Q.2.1 P
    let hg' : g≤ n+Q.1.val+1:=by omega
    let A:=leadingRawGapArrayInsert (retainedDegree τ l s b) g (total-Q.1.val) (n+Q.1.val) hg' Q.2.2 R
    let h:=length_comp n total Q.1.val (by have h:=Q.1.isLt;omega)
    let Z:=rawLengthCastGeneratedLabelsEquiv τ l s b h A X
    let Y:=nativeGapGeneratedLabelsEquiv τ l s b g (total-Q.1.val) (n+Q.1.val) hg' Q.2.2 R Z
    change (leadingRawGraftGeneratedLabelsEquiv τ l s b n p Q.1.val Q.2.1 P Y.1).1.circle
      (Quotient.mk _ (.inr (.inr c)))=X.circle (Quotient.mk _ (.inr (.inr c)))
    exact (leadingRawGraftGeneratedLabels_output_circle τ l s b n p Q.1.val Q.2.1 P Y.1 c).trans
      ((ih (total-Q.1.val) (n+Q.1.val) hg' Q.2.2 R Z).trans
        (rawLengthCastGeneratedLabels_output_circle τ l s b h A X c))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `gap_signed_sum` -/

section

/-! Exact signed numerical mass for each actual stationary native array.
Every source injection, inactive output circle and projected root weight
is retained. Only complete genuine leading local-label fibers factor. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
open VerticalRootPairGramWick.FreeInterval (IndependentLeadingGapArray)
open StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable def nativeSignedRootMass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (N n : ℕ) (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) : ℝ:=
  (∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
    ∏c : I,schurSourceProjectedRootWeight (kind c) (s c)
      (X.circle (Quotient.mk _ (.inr (.inr c)))))*(d : ℝ)⁻¹^(2*(N+n))

 theorem signed_root_label_sum_of_product (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (n n' : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (P' : StationaryGramSource.RawPairing (retainedDegree τ l s b) n')
    (A : Type) [Fintype A]
    (E : GeneratedLabels τ (setLength l b n') s (rawPairingEquiv τ l s b n' P') d m≃
      GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m×A)
    (hE : ∀X c,(E X).1.circle (Quotient.mk _ (.inr (.inr c)))=
      X.circle (Quotient.mk _ (.inr (.inr c))))
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    (∑X : GeneratedLabels τ (setLength l b n') s (rawPairingEquiv τ l s b n' P') d m,
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))=
    (Nat.card A : ℝ)*(∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))):=by
  let f : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m×A→ℝ:=
    fun X=>∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.1.circle (Quotient.mk _ (.inr (.inr c))))
  have he:=E.sum_comp f
  have hp (X : GeneratedLabels τ (setLength l b n') s (rawPairingEquiv τ l s b n' P') d m) :
      f (E X)=∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))):=by
    apply Finset.prod_congr rfl
    intro c _
    rw [hE]
  simp_rw [hp] at he
  rw [he,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  simp only [f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]

 theorem nativeSignedRootMass_physical_normalization (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P kind=
      (∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c)
          (X.circle (Quotient.mk _ (.inr (.inr c)))))*
            (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b n))):=by
  have hc : Nat.card (Row τ (setLength l b n))=Nat.card (RetainedRow τ l b)+(n+1):=by
    rw [←Nat.card_congr (rowEquiv τ l b n),Nat.card_sum,Nat.card_fin]
  simp only [nativeSignedRootMass,hc,Nat.add_assoc,Nat.add_comm 1 n]

 theorem nativeSignedRootMass_lengthCast (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (N : ℕ) {n n' : ℕ} (h : n=n')
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    nativeSignedRootMass (m:=m) τ l s b N n' (StationaryGramSource.LeadingInterval.rawLengthCast
      (retainedDegree τ l s b) h P) kind=nativeSignedRootMass (m:=m) τ l s b N n P kind:=by
  cases h
  rfl

 theorem leadingRawGraft_nativeSignedRootMass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (N n : ℕ) (p : Fin (n+1)) (t : ℕ) (Q : GramRootedLeadingWord t)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    nativeSignedRootMass (m:=m) τ l s b N (n+t)
      (leadingRawGraft (retainedDegree τ l s b) n p t Q P) kind=
    gramRootedLeadingWordWeight d m t Q*nativeSignedRootMass (m:=m) τ l s b N n P kind:=by
  let R:=leadingRawGraft (retainedDegree τ l s b) n p t Q P
  let E:=leadingRawGraftGeneratedLabelsEquiv (d:=d) (m:=m) τ l s b n p t Q P
  have he:=signed_root_label_sum_of_product τ l s b n (n+t) P R
    (VerticalRootPairGramWick.FreeInterval.LeadingWordLabels d m t Q) E
    (leadingRawGraftGeneratedLabels_output_circle τ l s b n p t Q P) kind
  unfold nativeSignedRootMass
  rw [he]
  have hpow : 2*(N+(n+t))=2*t+2*(N+n):=by omega
  rw [hpow,pow_add]
  have hw:=VerticalRootPairGramWick.FreeInterval.leadingWordLabels_normalized_card d m t Q
  calc
    _=((Nat.card (VerticalRootPairGramWick.FreeInterval.LeadingWordLabels d m t Q) : ℝ)*
        (d : ℝ)⁻¹^(2*t))*
        ((∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
          ∏c : I,schurSourceProjectedRootWeight (kind c) (s c)
            (X.circle (Quotient.mk _ (.inr (.inr c)))))*(d : ℝ)⁻¹^(2*(N+n))):=by ring
    _=_:=congrArg (fun z : ℝ=>z*_) hw

 theorem leadingRawGapArrayInsert_nativeSignedRootMass (τ : I→ FramedShape)
    (l : I→ℕ) (s : I→ Fin 2) (b : I) (N g total n : ℕ) (hg : g≤ n+1)
    (Q : IndependentLeadingGapArray g total)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    nativeSignedRootMass (m:=m) τ l s b N (n+total)
      (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg Q P) kind=
    gramRestrictedGapArrayWeight d m g total (fun _=>false) Q*
      nativeSignedRootMass (m:=m) τ l s b N n P kind:=by
  let R:=leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg Q P
  let E:=nativeGapGeneratedLabelsEquiv (d:=d) (m:=m) τ l s b g total n hg Q P
  have he:=signed_root_label_sum_of_product τ l s b n (n+total) P R
    (VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapLabels d m g total Q) E
    (nativeGapGeneratedLabels_output_circle τ l s b g total n hg Q P) kind
  unfold nativeSignedRootMass
  rw [he]
  have hpow : 2*(N+(n+total))=2*total+2*(N+n):=by omega
  rw [hpow,pow_add]
  have hw:=VerticalRootPairGramWick.FreeInterval.independentLeadingGapLabels_normalized_card d m g total Q
  calc
    _=((Nat.card (VerticalRootPairGramWick.FreeInterval.IndependentLeadingGapLabels d m g total Q) : ℝ)*
        (d : ℝ)⁻¹^(2*total))*
        ((∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
          ∏c : I,schurSourceProjectedRootWeight (kind c) (s c)
            (X.circle (Quotient.mk _ (.inr (.inr c)))))*(d : ℝ)⁻¹^(2*(N+n))):=by ring
    _=_:=congrArg (fun z : ℝ=>z*_) hw

 theorem sum_native_gap_signed_mass_eq_coeff (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (N g total n : ℕ) (hg : g≤ n+1)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    (∑Q : IndependentLeadingGapArray g total,nativeSignedRootMass (m:=m) τ l s b N (n+total)
      (leadingRawGapArrayInsert (retainedDegree τ l s b) g total n hg Q P) kind)=
      PowerSeries.coeff total ((gramLocalTreeWeightSeries d m)^g)*
        nativeSignedRootMass (m:=m) τ l s b N n P kind:=by
  simp_rw [leadingRawGapArrayInsert_nativeSignedRootMass]
  rw [←Finset.sum_mul]
  congr 1
  have h:=gramRestrictedGapArrayCoefficient_eq_coeff_product g total d m (fun _=>false)
  simp_rw [gramRestrictedGapWeightSeries_false] at h
  simpa only [gramRestrictedGapArrayCoefficient,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] using h

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
