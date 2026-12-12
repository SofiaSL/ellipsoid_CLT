import graph.offdiag.schur.singleton.signed_polynomial
import graph.offdiag.schur.native.forest
import graph.offdiag.schur.singleton.row_exclusion

/-!
# Forest signed sum

This module collects the following parts, each in its own section:

- `native_mass`: The genuine singleton word sum is exactly the original same-raw Schur generated-label mass with its physical normalization. All raw properness and output signs are retained in the finite equivalence.
- `forest_signed_sum`: Exact same-original-word signed summation after BOTH genuine leading forests and singleton strips have been parsed. Their complete finite convolution is the MP gap kernel of the same true reduced base
-/

/-! ## `native_mass` -/

section

/-! The genuine singleton word sum is exactly the original same-raw
Schur generated-label mass with its physical normalization. All raw
properness and output signs are retained in the finite equivalence. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ}
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

noncomputable local instance singletonNativeRawFintype (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) := by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

abbrev SingletonNativeNoLeadingRaw (n : ℕ) :=
  {P : ProperRaw (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ n //
    NoLeading (retainedDegree τ l s b) (retainedFactorCircle τ l b) ⊥ P.val P.property}

noncomputable def singletonNativeNoLeadingWordEquiv (n : ℕ) :
    (ΣP : SingletonNativeNoLeadingRaw τ l s b n,
      GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val) d m) ≃
      NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n where
  toFun Z := ⟨⟨Z.1.val.val,(generatedLabelsChartEquiv τ l s b n Z.1.val.val) Z.2⟩,Z.1.property⟩
  invFun X := ⟨⟨⟨X.val.1,properChartWord_gramProper τ l s b X.val⟩,X.property⟩,
    (generatedLabelsChartEquiv τ l s b n X.val.1).symm X.val.2⟩
  left_inv Z := by
    rcases Z with ⟨⟨⟨P,hp⟩,hn⟩,Y⟩
    change (⟨⟨⟨P,hp⟩,hn⟩,(generatedLabelsChartEquiv τ l s b n P).symm
      ((generatedLabelsChartEquiv τ l s b n P) Y)⟩ :
      ΣP : SingletonNativeNoLeadingRaw τ l s b n,
        GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val) d m)=⟨⟨⟨P,hp⟩,hn⟩,Y⟩
    exact congrArg (fun Z : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m=>
      (⟨⟨⟨P,hp⟩,hn⟩,Z⟩ : ΣP : SingletonNativeNoLeadingRaw τ l s b n,
        GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val) d m))
      ((generatedLabelsChartEquiv τ l s b n P).symm_apply_apply Y)
  right_inv X := by
    rcases X with ⟨⟨P,Y⟩,hn⟩
    apply Subtype.ext
    change (⟨P,(generatedLabelsChartEquiv τ l s b n P)
      ((generatedLabelsChartEquiv τ l s b n P).symm Y)⟩ : ProperChartWord τ l s b n d m)=⟨P,Y⟩
    exact congrArg (fun Z : {Y : StationaryGramSource.NumericalLabels (retainedDegree τ l s b)
      (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ n P d m // ChartAdmissible τ l s b n P Y}=>
      (⟨P,Z⟩ : ProperChartWord τ l s b n d m))
      ((generatedLabelsChartEquiv τ l s b n P).apply_symm_apply Y)

 omit [Fintype I] in
 theorem singletonNativeNoLeadingWordEquiv_output (n : ℕ)
    (Z : ΣP : SingletonNativeNoLeadingRaw τ l s b n,
      GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P.val.val) d m) (c : I) :
    properChartOutput τ l s b (singletonNativeNoLeadingWordEquiv τ l s b n Z).val c=
      Z.2.circle (Quotient.mk _ (.inr (.inr c))) := rfl

noncomputable local instance singletonNativeUpperWordFintype (n : ℕ) :
    Fintype (NoLeadingProperChartWord τ l s b (d:=d) (m:=m) n) := Fintype.ofFinite _

 theorem singletonNoLeadingSignedMass_eq_native (n : ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    singletonNoLeadingSignedMass (m:=m) τ l s b kind n=
      ∑P : SingletonNativeNoLeadingRaw τ l s b n,
        nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) n P.val.val kind := by
  let E:=singletonNativeNoLeadingWordEquiv τ l s b (d:=d) (m:=m) n
  have he:=E.sum_comp (fun X=>properChartSignedWeight τ l s b kind X.val)
  change (∑Z,properChartSignedWeight τ l s b kind (E Z).val)=
    singletonNoLeadingSignedMass (m:=m) τ l s b kind n at he
  rw [←he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P hP
  rw [nativeSignedRootMass_physical_normalization]
  unfold properChartSignedWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro Y hY
  apply congrArg (fun a : ℝ=>a*(d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b n))))
  apply Finset.prod_congr rfl
  intro c hc
  exact congrArg (schurSourceProjectedRootWeight (kind c) (s c))
    (singletonNativeNoLeadingWordEquiv_output τ l s b n ⟨P,Y⟩ c)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `forest_signed_sum` -/

section

/-! Exact same-original-word signed summation after BOTH genuine
leading forests and singleton strips have been parsed. Their complete
finite convolution is the MP gap kernel of the same true reduced base. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram

private def singletonForestTriangleEquiv (N : ℕ) :
    (Σq : Fin (N+1),Fin (q.val+1)) ≃ (Σn : Fin (N+1),Fin (N-n.val+1)) where
  toFun Z:=by
    let n : Fin (N+1):=⟨Z.2.val,by have hq:=Z.1.isLt;have hn:=Z.2.isLt;omega⟩
    refine ⟨n,⟨Z.1.val-Z.2.val,?_⟩⟩
    change Z.1.val-Z.2.val < N-Z.2.val+1
    have hq:=Z.1.isLt
    omega
  invFun Z:=by
    let q : Fin (N+1):=⟨Z.1.val+Z.2.val,by have hn:=Z.1.isLt;have hr:=Z.2.isLt;omega⟩
    refine ⟨q,⟨Z.1.val,?_⟩⟩
    change Z.1.val < Z.1.val+Z.2.val+1
    omega
  left_inv Z:=by
    rcases Z with ⟨q,n⟩
    have he : (⟨n.val+(q.val-n.val),by have hq:=q.isLt;have hn:=n.isLt;omega⟩ : Fin (N+1))=q := by
      apply Fin.ext
      change n.val+(q.val-n.val)=q.val
      have hn:=n.isLt
      omega
    apply Sigma.ext he
    apply (Fin.heq_ext_iff (congrArg (fun q : Fin (N+1)=>q.val+1) he)).mpr
    rfl
  right_inv Z:=by
    rcases Z with ⟨n,r⟩
    have he : (⟨n.val,by have hn:=n.isLt;omega⟩ : Fin (N+1))=n := Fin.ext rfl
    apply Sigma.ext he
    apply (Fin.heq_ext_iff (congrArg (fun n : Fin (N+1)=>N-n.val+1) he)).mpr
    dsimp only
    omega

private theorem singletonForest_triangle_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑q : Fin (N+1),∑n : Fin (q.val+1),f q.val n.val)=
      ∑n : Fin (N+1),∑r : Fin (N-n.val+1),f (n.val+r.val) n.val := by
  rw [←Fintype.sum_sigma' (fun (q : Fin (N+1)) (n : Fin (q.val+1))=>f q.val n.val),
    ←Fintype.sum_sigma' (fun (n : Fin (N+1)) (r : Fin (N-n.val+1))=>f (n.val+r.val) n.val)]
  exact ((singletonForestTriangleEquiv N).symm.sum_comp (fun Z=>f Z.1.val Z.2.val)).symm

/-- No signs or retained-base weights are discarded in this finite
composition of the two actual length grammars. -/
theorem singletonForest_binomial_convolution (d m N : ℕ) (h : ℕ → ℝ) :
    (∑q : Fin (N+1),
      (∑n : Fin (q.val+1),(q.val.choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(q.val-n.val)*h n.val)*
        PowerSeries.coeff (N-q.val) ((gramLocalTreeWeightSeries d m)^(q.val+1)))=
      ∑n : Fin (N+1),h n.val*
        PowerSeries.coeff (N-n.val) ((gramIndependentGapWeightSeries d m)^(n.val+1)) := by
  simp_rw [Finset.sum_mul]
  let f : ℕ → ℕ → ℝ:=fun q n=>(q.choose n : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(q-n)*h n*
    PowerSeries.coeff (N-q) ((gramLocalTreeWeightSeries d m)^(q+1))
  change (∑q : Fin (N+1),∑n : Fin (q.val+1),f q.val n.val)=_
  rw [singletonForest_triangle_sum N f]
  dsimp only [f]
  apply Finset.sum_congr rfl
  intro n hn
  rw [singletonForest_gap_power_coeff,Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ=>
    ((n.val+r).choose n.val : ℝ)*(2*(m : ℝ)*(d : ℝ)⁻¹^2)^(n.val+r-n.val)*h n.val*
      PowerSeries.coeff (N-(n.val+r)) ((gramLocalTreeWeightSeries d m)^(n.val+r+1))) (N-n.val+1)]
  apply Finset.sum_congr rfl
  intro r hr
  have hnN : n.val ≤ N := by have hh:=n.isLt;omega
  have hrN : r ≤ N-n.val := by have hh:=Finset.mem_range.mp hr;omega
  rw [show n.val+r-n.val=r by omega,show N-(n.val+r)=(N-n.val)-r by omega]
  ring

namespace SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {d m : ℕ}

noncomputable local instance singletonForestRawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (n : ℕ) :
    Fintype (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) := by
  letI : Finite (StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :=
    Finite.of_equiv (RawPairing τ (setLength l b n) s) (rawPairingEquiv τ l s b n).symm
  exact Fintype.ofFinite _

 theorem sum_raw_nativeSignedRootMass_eq_singleton_forest (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (b : I) (N : ℕ) (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∑P : StationaryGramSource.RawPairing (retainedDegree τ l s b) N,
      nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) N P kind)=
      ∑n : Fin (N+1),singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind n.val*
        PowerSeries.coeff (N-n.val) ((gramIndependentGapWeightSeries d m)^(n.val+1)) := by
  rw [sum_raw_nativeSignedRootMass_eq_native_forest]
  have hs (q : Fin (N+1)) :
      (∑P : SingletonNativeNoLeadingRaw τ l s b q.val,
        nativeSignedRootMass (m:=m) τ l s b (Nat.card (RetainedRow τ l b)+1) q.val P.val.val kind)=
        singletonNoLeadingSignedMass (m:=m) τ l s b kind q.val :=
    (singletonNoLeadingSignedMass_eq_native τ l s b q.val kind).symm
  simp_rw [hs,singletonNoLeadingSignedMass_binomial]
  exact singletonForest_binomial_convolution d m N (singletonReducedNoLeadingSignedMass (m:=m) τ l s b kind)

end SchurSourcePhysical.Stationary
end EllipsoidFitting.Graph.CompressedLiftGram

end
