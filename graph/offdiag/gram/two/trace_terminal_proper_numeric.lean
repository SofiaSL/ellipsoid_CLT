import graph.offdiag.gram.two.trace_cross_anchor_rotation
import graph.offdiag.gram.two.trace_native_crossing_count
import graph.stationary.source_gram
import graph.vertical.root.pair.native.leading_label_weights
import graph.offdiag.gram.two.trace_one_held_root_kernel
import graph.offdiag.gram.two.trace_flat
import graph.multi.walk.clean.length_profile
import graph.stationary.one_walk_clean_raw

/-!
# Trace terminal proper numeric

This module collects the following parts, each in its own section:

- `trace_native_forest_numeric_family`
- `trace_original_derivative_shift`
- `trace_original_row_transport`
- `trace_terminal_proper_numeric`: INERT75, UNCOMPILED. Proper numerical terminal primitive for the actual protected H1 chart. Only the proper-pair portion of the old framed terminal admissibility proof is reused; there are NO source s
-/

/-! ## `trace_native_forest_numeric_family` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite
open StationaryGramSource.LeadingInterval
open VerticalRootPairGramWick.FreeInterval
  (IndependentLeadingGapArray LeadingWordLabels IndependentLeadingGapLabels
    RootedIntervalLabels oldEdge newEdge edgeEquiv)
variable {n t ell d m : ℕ}

section LeadingProduct
variable (p : Fin (n+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0 < t) (hdelta : gramDimensionDeficit g=0) (P : NativeRaw n ell)

/-- The original proper pairs split by the ACTUAL old/new edge cover. -/
theorem leadingSplit_chartProper_iff
    (X : ChartLabels (StationaryGramSource.rawInsert (retainedDegree ell) p W.val P) d m) :
    ChartCircleProper _ X.2  ↔ 
      ChartCircleProper P
        (StationaryGramSource.splitNumericalLabels (retainedDegree ell)
          (retainedAttachment ell) (retainedFactorCircle ell) ⊥
          p g W ht hdelta P X).old.2 ∧
      ∀e : Fin t,
        (StationaryGramSource.splitNumericalLabels (retainedDegree ell)
          (retainedAttachment ell) (retainedFactorCircle ell) ⊥
          p g W ht hdelta P X).circle (Quotient.mk _ (e,0))  ≠ 
        (StationaryGramSource.splitNumericalLabels (retainedDegree ell)
          (retainedAttachment ell) (retainedFactorCircle ell) ⊥
          p g W ht hdelta P X).circle (Quotient.mk _ (e,1)) := by
  let Y := StationaryGramSource.splitNumericalLabels (retainedDegree ell)
    (retainedAttachment ell) (retainedFactorCircle ell) ⊥ p g W ht hdelta P X
  have hret (c : RetainedCircle ell) :
      Y.old.2 (Quotient.mk _ (.inl c))=X.2 (Quotient.mk _ (.inl c)) :=
    StationaryGramSource.splitNumericalLabels_old_circle _ _ _ _ p g W ht hdelta P X (.inl c)
  have hold (e : Fin n) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inr (e,u)))=
        X.2 (Quotient.mk _ (.inr (oldEdge (t:=t) p e,u))) :=
    StationaryGramSource.splitNumericalLabels_old_circle _ _ _ _ p g W ht hdelta P X (.inr (e,u))
  have hnew (e : Fin t) (u : Fin 2) :
      Y.circle (Quotient.mk _ (e,u))=
        X.2 (Quotient.mk _ (.inr (newEdge (t:=t) p e,u))) :=
    StationaryGramSource.splitNumericalLabels_interval_circle _ _ _ _ p g W ht hdelta P X (e,u)
  change ChartCircleProper _ X.2  ↔ 
    ChartCircleProper P Y.old.2 ∧
      ∀e : Fin t,Y.circle (Quotient.mk _ (e,0))  ≠  Y.circle (Quotient.mk _ (e,1))
  constructor
  · intro hX
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro he
      exact hX.1 ((hret (.inl 0)).symm.trans (he.trans (hret (.inl 1))))
    · intro e he
      exact hX.2.1 e ((hret (.inr (e,0))).symm.trans (he.trans (hret (.inr (e,1)))))
    · intro e he
      exact hX.2.2 (oldEdge (t:=t) p e) ((hold e 0).symm.trans (he.trans (hold e 1)))
    · intro e he
      exact hX.2.2 (newEdge (t:=t) p e) ((hnew e 0).symm.trans (he.trans (hnew e 1)))
  · rintro ⟨hO,hL⟩
    refine ⟨?_,?_,?_⟩
    · intro he
      exact hO.1 ((hret (.inl 0)).trans (he.trans (hret (.inl 1)).symm))
    · intro e he
      exact hO.2.1 e ((hret (.inr (e,0))).trans (he.trans (hret (.inr (e,1))).symm))
    · intro e he
      obtain ⟨z,rfl⟩ := (edgeEquiv (t:=t) p).surjective e
      cases z with
      | inl e =>
        exact hO.2.2 e ((hold e 0).trans (he.trans (hold e 1).symm))
      | inr e =>
        exact hL e ((hnew e 0).trans (he.trans (hnew e 1).symm))

abbrev LeadingProperLabels :=
  {Y : StationaryGramSource.LeadingNumericalLabels (retainedDegree ell)
    (retainedAttachment ell) (retainedFactorCircle ell) ⊥ p g W ht P (d:=d) (m:=m) //
    ChartCircleProper P Y.old.2 ∧
      ∀e : Fin t,Y.circle (Quotient.mk _ (e,0))  ≠  Y.circle (Quotient.mk _ (e,1))}

/-- The shared local root is read from the SAME old row label. -/
noncomputable def leadingProperRootedEquiv :
    LeadingProperLabels p g W ht P (d:=d) (m:=m) ≃
      {O : ChartLabels P d m //ChartCircleProper P O.2} ×
        RootedIntervalLabels g W ht d m where
  toFun Y := (⟨Y.val.old,Y.property.1⟩,
    (fun q=>Y.val.row q.val,⟨Y.val.circle,Y.property.2⟩))
  invFun D := ⟨{
    old:=D.1.val
    row:=fun q=>if h : q=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht then
      D.1.val.1 (StationaryGramSource.oldRowRoot (retainedDegree ell)
        (retainedAttachment ell) p P) else D.2.1 ⟨q,h⟩
    circle:=D.2.2.val
    root:=by simp },D.1.property,D.2.2.property⟩
  left_inv Y := by
    apply Subtype.ext
    apply StationaryGramSource.LeadingNumericalLabels.ext
    · rfl
    · funext q
      change (if h : q=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht then
        Y.val.old.1 (StationaryGramSource.oldRowRoot (retainedDegree ell)
          (retainedAttachment ell) p P) else Y.val.row q)=Y.val.row q
      by_cases hq : q=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht
      · subst q
        simp only [dite_eq_ite,ite_true]
        exact Y.val.root
      · simp only [dite_eq_right hq]
    · rfl
  right_inv D := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext q
        change (if h : q.val=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht then
          D.1.val.1 (StationaryGramSource.oldRowRoot (retainedDegree ell)
            (retainedAttachment ell) p P) else D.2.1 ⟨q.val,h⟩)=D.2.1 q
        have hq : q.val  ≠  EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht := by
          simpa only [EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot,
            VerticalRootPairGramWick.FreeInterval.localRowRoot] using q.property
        simp only [dite_eq_right hq]
      · rfl

/-- Full actual numerical fiber. Source injection is not part of either side. -/
noncomputable def leadingActualNumericLabelsEquiv :
    NumericLabels (rawEquiv (Fin.last (n+t))
      (StationaryGramSource.rawInsert (retainedDegree ell) p W.val P)) d m ≃
      NumericLabels (rawEquiv (Fin.last n) P) d m × RootedIntervalLabels g W ht d m :=
  (numericLabelsEquiv (Fin.last (n+t)) _).trans
    (((StationaryGramSource.leadingNumericalLabelsEquiv (retainedDegree ell)
      (retainedAttachment ell) (retainedFactorCircle ell) ⊥ p g W ht hdelta P).subtypeEquiv
        (fun X=>leadingSplit_chartProper_iff p g W ht hdelta P X)).trans
      ((leadingProperRootedEquiv p g W ht P).trans
        (Equiv.prodCongr (numericLabelsEquiv (Fin.last n) P).symm (Equiv.refl _))))
end LeadingProduct

noncomputable def nativeRawCastNumericEquiv {n n' : ℕ} (h : n=n') (P : NativeRaw n ell) :
    NumericLabels (rawEquiv (Fin.last n') (rawLengthCast (retainedDegree ell) h P)) d m ≃
      NumericLabels (rawEquiv (Fin.last n) P) d m := by cases h;exact Equiv.refl _

noncomputable def leadingRawWordNumericEquiv (n : ℕ) (p : Fin (n+1)) :
    (t : ℕ) → (Q : GramRootedLeadingWord t) → (P : NativeRaw n ell) → 
    NumericLabels (rawEquiv (Fin.last (n+t))
      (leadingRawGraft (retainedDegree ell) n p t Q P)) d m ≃
      NumericLabels (rawEquiv (Fin.last n) P) d m × LeadingWordLabels d m t Q
  | 0,Q,P=>
    (nativeRawCastNumericEquiv (d:=d) (m:=m) (Nat.add_zero n).symm P).trans {
      toFun:=fun X=>(X,())
      invFun:=Prod.fst
      left_inv:=fun _=>rfl
      right_inv:=fun X=>Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _) }
  | t+1,Q,P=>leadingActualNumericLabelsEquiv p Q.val.1 Q.val.2.val (by omega) Q.property P

/-- All gaps vary independently while sharing their literal old roots. -/
noncomputable def nativeGapActualNumericLabelsEquiv :
    (g total n : ℕ) → (hg : g  ≤  n+1) → (A : IndependentLeadingGapArray g total) → 
      (P : NativeRaw n ell) → 
    NumericLabels (rawEquiv (Fin.last (n+total))
      (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P)) d m ≃
      NumericLabels (rawEquiv (Fin.last n) P) d m ×
        IndependentLeadingGapLabels d m g total A
  | 0,0,n,_,A,P=>
    (nativeRawCastNumericEquiv (d:=d) (m:=m) (Nat.add_zero n).symm P).trans {
      toFun:=fun X=>(X,())
      invFun:=Prod.fst
      left_inv:=fun _=>rfl
      right_inv:=fun X=>Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _) }
  | 0,total+1,_,_,A,_=>nomatch A
  | g+1,total,n,hg,A,P=>
    let p : Fin (n+1):=⟨g,by omega⟩
    let R:=leadingRawGraft (retainedDegree ell) n p A.1.val A.2.1 P
    let hg' : g  ≤  n+A.1.val+1:=by omega
    let R':=leadingRawGapArrayInsert (retainedDegree ell) g (total-A.1.val)
      (n+A.1.val) hg' A.2.2 R
    (nativeRawCastNumericEquiv (d:=d) (m:=m)
      (length_comp n total A.1.val (by have h:=A.1.isLt;omega)) R').trans
      ((nativeGapActualNumericLabelsEquiv g (total-A.1.val) (n+A.1.val) hg' A.2.2 R).trans
        ((Equiv.prodCongr (leadingRawWordNumericEquiv n p A.1.val A.2.1 P)
          (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

abbrev NativeH1Forest (N ell : ℕ) :=
  NativeRawForestFamily (retainedDegree ell) (retainedFactorCircle ell) ⊥ N

abbrev FactoredNativeH1ForestWord (N ell d m : ℕ) :=
  ΣZ : NativeH1Forest N ell,
    NumericLabels (rawEquiv (Fin.last Z.1.val) Z.2.2.val.val) d m ×
      IndependentLeadingGapLabels d m (Z.1.val+1) (N-Z.1.val) Z.2.1

noncomputable def nativeH1ForestFiberEquiv (N : ℕ) (Z : NativeH1Forest N ell) :
    NumericLabels (rawEquiv (Fin.last N)
      (nativeRawForestDecode (retainedDegree ell) (retainedFactorCircle ell) ⊥ Z).val) d m ≃
      NumericLabels (rawEquiv (Fin.last Z.1.val) Z.2.2.val.val) d m ×
        IndependentLeadingGapLabels d m (Z.1.val+1) (N-Z.1.val) Z.2.1 :=
  (nativeRawCastNumericEquiv (d:=d) (m:=m) (nativeRawForestLengthEq N Z.1)
    (leadingRawGapArrayInsert (retainedDegree ell) (Z.1.val+1) (N-Z.1.val)
      Z.1.val le_rfl Z.2.1 Z.2.2.val.val)).trans
        (nativeGapActualNumericLabelsEquiv (Z.1.val+1) (N-Z.1.val)
          Z.1.val le_rfl Z.2.1 Z.2.2.val.val)

/-- COMPLETE original raw+numerical family, not a selected-image estimate. -/
noncomputable def factoredNativeH1ForestWordEquiv (N : ℕ) :
    FactoredNativeH1ForestWord N ell d m ≃ ActualNumericWord (N+1) ell d m :=
  (Equiv.sigmaCongrRight (fun Z=>(nativeH1ForestFiberEquiv (d:=d) (m:=m) N Z).symm)).trans
    ((Equiv.sigmaCongr (nativeRawForestEquiv (retainedDegree ell)
      (retainedFactorCircle ell) ⊥ N) (fun _=>Equiv.refl _)).trans
        (actualNativeWordEquiv (d:=d) (m:=m) (ell:=ell) (Fin.last N)).symm)

theorem factoredNativeH1ForestWordEquiv_raw (N : ℕ)
    (X : FactoredNativeH1ForestWord N ell d m) :
    (factoredNativeH1ForestWordEquiv N X).1=
      rawEquiv (Fin.last N)
        (nativeRawForestDecode (retainedDegree ell) (retainedFactorCircle ell) ⊥ X.1).val := rfl

abbrev AnchoredNativeH1ForestWord (N ell d m : ℕ) (u : Fin 4) (f : GramTraceFactor ell) :=
  {X : FactoredNativeH1ForestWord N ell d m //SourceAnchor X.1.2.2.val.val u f}

noncomputable def anchoredNativeH1ForestWordEquiv (N : ℕ) (u : Fin 4) (f : GramTraceFactor ell) :
    AnchoredNativeH1ForestWord N ell d m u f ≃
      {X : ActualNumericWord (N+1) ell d m //
        X.1.val (.inl ⟨(Fin.last N,u),0⟩)=.inr ⟨f,0⟩} :=
  (factoredNativeH1ForestWordEquiv (d:=d) (m:=m) N).subtypeEquiv (fun X=>by
    rw [factoredNativeH1ForestWordEquiv_raw,
      ←sourceAnchor_iff_original (Fin.last N)]
    exact (nativeRawForestDecode_sourceAnchor_iff N X.1 u f).symm)

/-- The numerical lift changes no raw anchor count; reciprocal1/A stays. -/
theorem factoredNativeH1ForestWordEquiv_crossingCount (N : ℕ)
    (X : FactoredNativeH1ForestWord N ell d m) :
    leftCrossingCount (factoredNativeH1ForestWordEquiv N X).1=
      leftCrossingCount (rawEquiv (Fin.last X.1.1.val) X.1.2.2.val.val) := by
  rw [factoredNativeH1ForestWordEquiv_raw]
  exact nativeRawForestDecode_leftCrossingCount N (Fin.last N) X.1

noncomputable local instance nativeH1OriginalWordFintype (N ell d m : ℕ) :
    Fintype (ActualNumericWord (N+1) ell d m) := Fintype.ofFinite _
noncomputable local instance nativeH1FactoredWordFintype (N ell d m : ℕ) :
    Fintype (FactoredNativeH1ForestWord N ell d m) := by
  letI : Finite (FactoredNativeH1ForestWord N ell d m) :=
    Finite.of_equiv (ActualNumericWord (N+1) ell d m) (factoredNativeH1ForestWordEquiv N).symm
  exact Fintype.ofFinite _

/-- Arbitrary signed original numerical weight is pulled back exactly. -/
theorem sum_original_eq_nativeH1Forest (N : ℕ)
    (F : ActualNumericWord (N+1) ell d m → ℝ) :
    (∑X,F X)=∑Z : FactoredNativeH1ForestWord N ell d m,
      F (factoredNativeH1ForestWordEquiv N Z) :=
  ((factoredNativeH1ForestWordEquiv N).sum_comp F).symm

/-- Actual original reciprocal pointing survives the complete reindex. -/
theorem sum_reciprocal_original_eq_nativeH1Forest (N : ℕ)
    (F : ActualNumericWord (N+1) ell d m → ℝ) :
    (∑X : ActualNumericWord (N+1) ell d m,F X/(leftCrossingCount X.1 : ℝ))=
      ∑Z : FactoredNativeH1ForestWord N ell d m,
        F (factoredNativeH1ForestWordEquiv N Z)/
          (leftCrossingCount (rawEquiv (Fin.last Z.1.1.val) Z.1.2.2.val.val) : ℝ) := by
  rw [sum_original_eq_nativeH1Forest N]
  apply Finset.sum_congr rfl
  intro Z hZ
  rw [factoredNativeH1ForestWordEquiv_crossingCount]

/-- The signed-independent local factor is exactly a complete rooted T
coefficient. This theorem has no count/factorization premise. -/
theorem sum_nativeGap_numeric_normalized (g total n : ℕ) (hg : g  ≤  n+1)
    (P : NativeRaw n ell) :
    (∑A : IndependentLeadingGapArray g total,
      (Nat.card (NumericLabels (rawEquiv (Fin.last (n+total))
        (leadingRawGapArrayInsert (retainedDegree ell) g total n hg A P)) d m) : ℝ)*
          (d : ℝ)⁻¹^(2*(n+total+1+ell)))=
      PowerSeries.coeff total ((gramLocalTreeWeightSeries d m)^g)*
        ((Nat.card (NumericLabels (rawEquiv (Fin.last n) P) d m) : ℝ)*
          (d : ℝ)⁻¹^(2*(n+1+ell))) := by
  have hc (A : IndependentLeadingGapArray g total) :=
    Nat.card_congr (nativeGapActualNumericLabelsEquiv (d:=d) (m:=m) g total n hg A P)
  simp_rw [hc,Nat.card_prod,Nat.cast_mul]
  rw [show 2*(n+total+1+ell)=2*(n+1+ell)+2*total by omega,pow_add]
  calc
    _=(∑A : IndependentLeadingGapArray g total,
      (Nat.card (IndependentLeadingGapLabels d m g total A) : ℝ)*(d : ℝ)⁻¹^(2*total))*
        ((Nat.card (NumericLabels (rawEquiv (Fin.last n) P) d m) : ℝ)*
          (d : ℝ)⁻¹^(2*(n+1+ell))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A hA
      ring
    _=_ := by
      rw [VerticalRootPairGramWick.FreeInterval.independentLeadingGapLabels_normalized_sum]

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end

/-! ## `trace_original_derivative_shift` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open MPInverse

/-- Original length k is pointed k times, and the remaining path has
length k-1. The zero original length has its literal zero multiplier. -/
theorem original_coefficient_pointing_shift (p : Polynomial ℝ) (f : ℕ  →  ℝ) :
    (∑a : Fin (p.natDegree+1),(a.val : ℝ)*p.coeff a.val*f (a.val-1))=
      ∑n : Fin (p.derivative.natDegree+1),p.derivative.coeff n.val*f n.val := by
  have hh:=mpSeriesCoefficientFunctional_derivative_eq_root_X p (PowerSeries.mk f)
  unfold mpSeriesCoefficientFunctional mpSeriesRootFunctional at hh
  have hx (n : ℕ) : (n : ℝ)*p.coeff n*
      PowerSeries.coeff n (PowerSeries.X*PowerSeries.mk f)=
        (n : ℝ)*p.coeff n*f (n-1) := by
    cases n with
    | zero=>simp only [Nat.cast_zero,zero_mul]
    | succ n=>
      have hc : PowerSeries.coeff (n+1) (PowerSeries.X*PowerSeries.mk f)=f n := by
        simpa only [pow_one,PowerSeries.coeff_mk] using
          PowerSeries.coeff_X_pow_mul (PowerSeries.mk f) 1 n
      rw [hc,show n+1-1=n by omega]
  simp_rw [PowerSeries.coeff_mk,hx] at hh
  calc
    _ = ∑a∈Finset.range (p.natDegree+1),(a : ℝ)*p.coeff a*f (a-1) :=
      Fin.sum_univ_eq_sum_range (fun a : ℕ=>(a : ℝ)*p.coeff a*f (a-1)) _
    _ = ∑n∈Finset.range (p.derivative.natDegree+1),p.derivative.coeff n*f n := hh.symm
    _ = _ := (Fin.sum_univ_eq_sum_range (fun n : ℕ=>p.derivative.coeff n*f n) _).symm

/-- Both exact pointing shifts commute through a full finite signed box.
No derivative ROOT functional is introduced: these are ordinary p' and q'. -/
theorem original_double_coefficient_pointing_shift
    (p q : Polynomial ℝ) (H : ℕ  →  ℕ  →  ℝ) :
    (∑a : Fin (p.natDegree+1),∑b : Fin (q.natDegree+1),
      (p.coeff a.val*q.coeff b.val)*
        (if a.val=0 ∨ b.val=0 then 0 else
          ((a.val*b.val : ℕ) : ℝ)*H (a.val-1) (b.val-1)))=
    ∑n : Fin (p.derivative.natDegree+1),∑r : Fin (q.derivative.natDegree+1),
      (p.derivative.coeff n.val*q.derivative.coeff r.val)*H n.val r.val := by
  have he (a b : ℕ) :
      (p.coeff a*q.coeff b)*(if a=0 ∨ b=0 then 0 else ((a*b : ℕ) : ℝ)*H (a-1) (b-1))=
      ((a : ℝ)*p.coeff a)*(((b : ℝ)*q.coeff b)*H (a-1) (b-1)) := by
    by_cases ha : a=0
    · simp only [ha,true_or,ite_true,mul_zero,Nat.cast_zero,zero_mul]
    · by_cases hb : b=0
      · simp only [hb,or_true,ite_true,mul_zero,Nat.cast_zero,zero_mul]
      · rw [ite_eq_right (not_or.mpr ⟨ha,hb⟩),Nat.cast_mul]
        ring
  simp_rw [he]
  have hf (a : Fin (p.natDegree+1)) :
      (∑b : Fin (q.natDegree+1),((a.val : ℝ)*p.coeff a.val)*
        (((b.val : ℝ)*q.coeff b.val)*H (a.val-1) (b.val-1)))=
      (a.val : ℝ)*p.coeff a.val*
        (∑b : Fin (q.natDegree+1),(b.val : ℝ)*q.coeff b.val*H (a.val-1) (b.val-1)) := by
    rw [Finset.mul_sum]
  simp_rw [hf]
  rw [original_coefficient_pointing_shift p (fun a =>
    ∑b : Fin (q.natDegree+1),(b.val : ℝ)*q.coeff b.val*H a (b.val-1))]
  apply Finset.sum_congr rfl
  intro n _
  rw [original_coefficient_pointing_shift q (fun b => H n.val b),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end

/-! ## `trace_original_row_transport` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof
variable {k ell n : ℕ}

def originalFactorRow : Factors k ell  →  Fin k ⊕ Fin ell :=
  Sum.elim (Sum.inl ∘ gramFactorSample) (Sum.inr ∘ gramFactorSample)

inductive OriginalRowStep (P : Raw k ell) : (Fin k ⊕ Fin ell)  →  (Fin k ⊕ Fin ell)  →  Prop
  | mate (z : Slots k ell) : OriginalRowStep P
      (originalFactorRow (color (P.val z))) (originalFactorRow (color z))

def originalRowSetoid (P : Raw k ell) : Setoid (Fin k ⊕ Fin ell) :=
  Relation.EqvGen.setoid (OriginalRowStep P)

theorem originalRowSetoid_mate (P : Raw k ell) (z : Slots k ell) :
    (originalRowSetoid P).r
      (originalFactorRow (color (P.val z))) (originalFactorRow (color z)) :=
  Relation.EqvGen.rel _ _ (OriginalRowStep.mate z)

namespace ProtectedPath

theorem originalRowSetoid_forward_le (e0 : Fin (n+1)) (P : NativeRaw n ell) :
    StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n P  ≤ 
    Setoid.comap (rowChart e0) (originalRowSetoid (rawEquiv e0 P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have hh:=originalRowSetoid_mate (rawEquiv e0 P) (slotChart e0 z)
    rw [rawEquiv_mate,slotChart_color,slotChart_color] at hh
    change (originalRowSetoid (rawEquiv e0 P)).r
      (rowChart e0 (StationaryGramSource.factorRow (retainedAttachment ell) n (P.val z).1))
      (rowChart e0 (StationaryGramSource.factorRow (retainedAttachment ell) n z.1))
    simpa only [factorChart_row,actualFactorRow,originalFactorRow] using hh

theorem originalRowSetoid_backward_le (e0 : Fin (n+1)) (P : NativeRaw n ell) :
    originalRowSetoid (rawEquiv e0 P)  ≤ 
    Setoid.comap (rowChart e0).symm
      (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    obtain ⟨z,rfl⟩:=(slotChart e0).surjective z
    change (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n P).r
      ((rowChart e0).symm (originalFactorRow (color ((rawEquiv e0 P).val (slotChart e0 z)))))
      ((rowChart e0).symm (originalFactorRow (color (slotChart e0 z))))
    rw [rawEquiv_mate,slotChart_color,slotChart_color]
    change (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n P).r
      ((rowChart e0).symm (actualFactorRow (factorChart e0 (P.val z).1)))
      ((rowChart e0).symm (actualFactorRow (factorChart e0 z.1)))
    rw [←factorChart_row,←factorChart_row,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact StationaryGramSource.rowSetoid_mate _ _ _ P z

theorem originalRowSetoid_chart_iff (e0 : Fin (n+1)) (P : NativeRaw n ell)
    (a b : NativeRow n ell) :
    (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n P).r a b  ↔ 
    (originalRowSetoid (rawEquiv e0 P)).r (rowChart e0 a) (rowChart e0 b) := by
  constructor
  · intro h
    have hh:=originalRowSetoid_forward_le e0 P h
    change (originalRowSetoid (rawEquiv e0 P)).r (rowChart e0 a) (rowChart e0 b) at hh
    exact hh
  · intro h
    have hh:=originalRowSetoid_backward_le e0 P h
    change (StationaryGramSource.rowSetoid (retainedDegree ell) (retainedAttachment ell) n P).r
      ((rowChart e0).symm (rowChart e0 a)) ((rowChart e0).symm (rowChart e0 b)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

end ProtectedPath
namespace FlatTwoPath

def originalSumRows (l : Fin 2  →  ℕ) : ActualRow l ≃ Fin (l 0+1) ⊕ Fin (l 1+1) where
  toFun a := Fin.cases
    (motive:=fun b : Fin 2=>Fin (l b+1)  →  Fin (l 0+1) ⊕ Fin (l 1+1))
    (fun x=>.inl x)
    (fun i=>by have hi : i=(0 : Fin 1):=Subsingleton.elim _ _;subst i;exact fun x=>.inr x)
    a.1 a.2
  invFun a := match a with | .inl a => ⟨0,a⟩ | .inr a => ⟨1,a⟩
  left_inv a := by rcases a with ⟨b,a⟩;fin_cases b <;> rfl
  right_inv a := by cases a <;> rfl

def originalRowChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeRow l ≃ Fin (l 0+1) ⊕ Fin (l 1+1) :=
  (rowChart l e0).trans (originalSumRows l)

noncomputable def originalSlots (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) :
    NativeSlots l ≃ Slots (l 0+1) (l 1+1) :=
  (slotChart l e0).trans (sumSlotChart l)

theorem originalSlots_mate (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) (z : NativeSlots l) :
    (rawSumChart l e0 P).val (originalSlots l e0 z)=originalSlots l e0 (P.val z) := by
  change (actualRawSumEquiv l (rawChart l e0 P)).val
    (sumSlotChart l (slotChart l e0 z))=_
  rw [actualRawSumEquiv_mate,rawChart_mate]
  rfl

private theorem originalSumRows_factor (l : Fin 2  →  ℕ) (f : ActualFactor l) :
    originalSumRows l (actualFactorRow l f)=originalFactorRow (sumFactorChart l f) := by
  rcases f with ⟨b,a,u⟩
  fin_cases b <;> rfl

theorem originalSlots_row (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (z : NativeSlots l) :
    originalRowChart l e0 (MultiWalkSource.factorRow sourceAttachment l z.1)=
      originalFactorRow (color (originalSlots l e0 z)) := by
  change originalSumRows l (rowChart l e0 (MultiWalkSource.factorRow sourceAttachment l z.1))=
    originalFactorRow (color (sumSlotChart l (slotChart l e0 z)))
  rw [factorChart_row,sumSlotChart_color,slotChart_factor]
  exact originalSumRows_factor l (factorChart l e0 z.1)

theorem originalRowSetoid_forward_le (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) :
    MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P  ≤ 
    Setoid.comap (originalRowChart l e0) (originalRowSetoid (rawSumChart l e0 P)) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    have hh:=originalRowSetoid_mate (rawSumChart l e0 P) (originalSlots l e0 z)
    rw [originalSlots_mate,←originalSlots_row,←originalSlots_row] at hh
    exact hh

theorem originalRowSetoid_backward_le (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) :
    originalRowSetoid (rawSumChart l e0 P)  ≤ 
    Setoid.comap (originalRowChart l e0).symm
      (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z =>
    obtain ⟨z,rfl⟩:=(originalSlots l e0).surjective z
    change (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P).r
      ((originalRowChart l e0).symm (originalFactorRow (color ((rawSumChart l e0 P).val (originalSlots l e0 z)))))
      ((originalRowChart l e0).symm (originalFactorRow (color (originalSlots l e0 z))))
    rw [originalSlots_mate,←originalSlots_row,←originalSlots_row,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact MultiWalkSource.rowSetoid_mate _ _ _ P z

theorem originalRowSetoid_chart_iff (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) (a b : NativeRow l) :
    (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P).r a b  ↔ 
    (originalRowSetoid (rawSumChart l e0 P)).r
      (originalRowChart l e0 a) (originalRowChart l e0 b) := by
  constructor
  · intro h
    have hh:=originalRowSetoid_forward_le l e0 P h
    change (originalRowSetoid (rawSumChart l e0 P)).r
      (originalRowChart l e0 a) (originalRowChart l e0 b) at hh
    exact hh
  · intro h
    have hh:=originalRowSetoid_backward_le l e0 P h
    change (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P).r
      ((originalRowChart l e0).symm (originalRowChart l e0 a))
      ((originalRowChart l e0).symm (originalRowChart l e0 b)) at hh
    simpa only [Equiv.symm_apply_apply] using hh

/-- Both original copy reductions cover ALL physical rows of the flat source. -/
theorem noSingletonRows_iff_original_rows (l : Fin 2  →  ℕ)
    (e0 : ∀b,Fin (l b+1)) (P : NativeRaw l) :
    MultiWalkSource.NoSingletonRows sourceDegree sourceAttachment l P  ↔ 
      ∀a : Fin (l 0+1) ⊕ Fin (l 1+1),∃b,
        b ≠ a ∧ (originalRowSetoid (rawSumChart l e0 P)).r b a := by
  constructor
  · intro h a
    obtain ⟨b,hba,hrel⟩:=h ((originalRowChart l e0).symm a)
    refine ⟨originalRowChart l e0 b,?_,?_⟩
    · intro he
      apply hba
      exact (originalRowChart l e0).injective (he.trans ((originalRowChart l e0).apply_symm_apply a).symm)
    · have hh:=(originalRowSetoid_chart_iff l e0 P b ((originalRowChart l e0).symm a)).mp hrel
      simpa only [Equiv.apply_symm_apply] using hh
  · intro h a
    obtain ⟨b,hba,hrel⟩:=h (originalRowChart l e0 a)
    refine ⟨(originalRowChart l e0).symm b,?_,?_⟩
    · intro he
      apply hba
      exact ((originalRowChart l e0).apply_symm_apply b).symm.trans (congrArg (originalRowChart l e0) he)
    · apply (originalRowSetoid_chart_iff l e0 P _ a).mpr
      simpa only [Equiv.apply_symm_apply] using hrel

end FlatTwoPath
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end

/-! ## `trace_terminal_proper_numeric` -/

section

/-! INERT75, UNCOMPILED. Proper numerical terminal primitive for the
actual protected H1 chart. Only the proper-pair portion of the old
framed terminal admissibility proof is reused; there are NO source
sample/coordinate injection hypotheses. No whole scanner is asserted. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath
open InitialWrapHermite OriginalEstimatesProof
variable {n ell d m : ℕ}

theorem terminalBoundary_attachment (u : Fin 2) :
    retainedAttachment ell (terminalBoundary ell u)=.inr (1 : Fin 2) := by
  fin_cases u <;> rfl

theorem terminalBoundary_exhaustive (f : RetainedFactor ell)
    (hf : retainedAttachment ell f=.inr (1 : Fin 2)) : f∈Set.range (terminalBoundary ell) := by
  cases f with
  | inr f=>cases hf
  | inl w=>
    have hw : w.val < 2 := by
      by_contra hn
      simp only [retainedAttachment,ite_eq_right hn] at hf
      cases hf
    exact ⟨⟨w.val,hw⟩,congrArg Sum.inl (Fin.ext rfl)⟩

private theorem terminalBoundary_circle (u : Fin 2) :
    retainedFactorCircle ell (terminalBoundary ell u)=.inl u := by
  fin_cases u <;> rfl

section ProperLabels
variable (π : Equiv.Perm (Fin 2)) (P : NativeRaw n ell)

abbrev TerminalUpperLabels := ChartLabels (StationaryGramSource.terminalRawInsert
  (retainedDegree ell) (terminalBoundary ell) (fun _ => rfl) π P) d m

noncomputable def terminalProperSplit (X : TerminalUpperLabels π P (d:=d) (m:=m)) :
    ChartLabels P d m×Fin m :=
  StationaryGramSource.terminalLabelsSplit (retainedDegree ell) (retainedAttachment ell)
    (retainedFactorCircle ell) ⊥ (terminalBoundary ell) (fun _ => rfl)
      terminalBoundary_attachment terminalBoundary_exhaustive π P X

noncomputable def terminalProperMerge (Y : ChartLabels P d m×Fin m) :
    TerminalUpperLabels π P (d:=d) (m:=m) :=
  StationaryGramSource.terminalLabelsMerge (retainedDegree ell) (retainedAttachment ell)
    (retainedFactorCircle ell) ⊥ (terminalBoundary ell) (fun _ => rfl)
      terminalBoundary_attachment terminalBoundary_exhaustive π P Y

private theorem terminalProperSplit_circle (X : TerminalUpperLabels π P (d:=d) (m:=m))
    (c : NativeCircle n ell) :
    (terminalProperSplit π P X).1.2 (Quotient.mk _ c)=
      X.2 (Quotient.mk _ (StationaryGramSource.terminalCircleSection (RetainedCircle ell) n c)) :=
  StationaryGramSource.terminalLabelsSplit_old_circle _ _ _ _ _ (fun _ => rfl)
    terminalBoundary_attachment terminalBoundary_exhaustive π P X c

/-- Every old proper pair remains literal; no source injection is used. -/
theorem terminalProperSplit_proper (X : TerminalUpperLabels π P (d:=d) (m:=m))
    (hX : ChartCircleProper _ X.2) : ChartCircleProper P (terminalProperSplit π P X).1.2 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [terminalProperSplit_circle,StationaryGramSource.terminalCircleSection_source] using hX.1
  · intro e
    simpa only [terminalProperSplit_circle,StationaryGramSource.terminalCircleSection_source] using hX.2.1 e
  · intro e
    rw [terminalProperSplit_circle,terminalProperSplit_circle,
      StationaryGramSource.terminalCircleSection_gram,StationaryGramSource.terminalCircleSection_gram]
    exact hX.2.2 e.castSucc

private theorem protectedBoundary_values_injective (Y : ChartLabels P d m)
    (hY : ChartCircleProper P Y.2) :
    Function.Injective (fun u : Fin 2=>Y.2 (Quotient.mk _
      (.inl (retainedFactorCircle ell (terminalBoundary ell u))))) := by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (hY.1 h)
  · exact False.elim (hY.1 h.symm)
  · rfl

theorem terminalProperMerge_proper (Y : ChartLabels P d m)
    (hY : ChartCircleProper P Y.2) (x : Fin m) :
    ChartCircleProper _ (terminalProperMerge π P (Y,x)).2 := by
  have hc (c : NativeCircle (n+1) ell) :
      (terminalProperMerge π P (Y,x)).2 (Quotient.mk _ c)=
        Y.2 (Quotient.mk _ (StationaryGramSource.terminalCircleCollapse
          (retainedFactorCircle ell) (terminalBoundary ell) π c)) := rfl
  refine ⟨?_,?_,?_⟩
  · simpa only [hc,StationaryGramSource.terminalCircleCollapse_source] using hY.1
  · intro e
    simpa only [hc,StationaryGramSource.terminalCircleCollapse_source] using hY.2.1 e
  · intro e
    rw [hc,hc]
    by_cases he : e.val < n
    · let a : Fin n:=⟨e.val,he⟩
      have ha : e=a.castSucc := Fin.ext rfl
      rw [ha,StationaryGramSource.terminalCircleCollapse_old,
        StationaryGramSource.terminalCircleCollapse_old]
      exact hY.2.2 a
    · have ha : e=Fin.last n := by
        apply Fin.ext
        change e.val=n
        have hi:=e.isLt
        omega
      rw [ha,StationaryGramSource.terminalCircleCollapse_new,
        StationaryGramSource.terminalCircleCollapse_new]
      intro h
      have hport:=protectedBoundary_values_injective P Y hY h
      exact (by decide : (0 : Fin 2) ≠ 1) (π.symm.injective hport)

/-- Fixed actual orientation: ALL proper upper numerical labels are
exactly ALL proper lower labels and ONE arbitrary sample value. -/
noncomputable def terminalProperNumericalLabelsEquiv :
    {X : TerminalUpperLabels π P (d:=d) (m:=m) // ChartCircleProper _ X.2}≃
      {Y : ChartLabels P d m // ChartCircleProper P Y.2}×Fin m where
  toFun X:=(⟨(terminalProperSplit π P X.val).1,terminalProperSplit_proper π P X.val X.property⟩,
    (terminalProperSplit π P X.val).2)
  invFun Y:=⟨terminalProperMerge π P (Y.1.val,Y.2),terminalProperMerge_proper π P Y.1.val Y.1.property Y.2⟩
  left_inv X:=by
    apply Subtype.ext
    exact StationaryGramSource.terminalLabelsMerge_split _ _ _ _ _ (fun _ => rfl)
      terminalBoundary_attachment terminalBoundary_exhaustive π P X.val
  right_inv Y:=by
    have h : terminalProperSplit π P (terminalProperMerge π P (Y.1.val,Y.2))=(Y.1.val,Y.2) :=
      StationaryGramSource.terminalLabelsSplit_merge _ _ _ _ _ (fun _ => rfl)
        terminalBoundary_attachment terminalBoundary_exhaustive π P (Y.1.val,Y.2)
    apply Prod.ext
    · apply Subtype.ext
      change (terminalProperSplit π P (terminalProperMerge π P (Y.1.val,Y.2))).1=Y.1.val
      exact congrArg (fun Z : ChartLabels P d m×Fin m=>Z.1) h
    · change (terminalProperSplit π P (terminalProperMerge π P (Y.1.val,Y.2))).2=Y.2
      exact congrArg (fun Z : ChartLabels P d m×Fin m=>Z.2) h

/-- Actual original H1 words at arbitrary lower/upper rotations, not
merely quotient labels on a supplied chart or a framed source family. -/
noncomputable def terminalActualNumericLabelsEquiv (e0 : Fin (n+1)) (e1 : Fin (n+2)) :
    NumericLabels (rawEquiv e1 (StationaryGramSource.terminalRawInsert
      (retainedDegree ell) (terminalBoundary ell) (fun _ => rfl) π P)) d m≃
      NumericLabels (rawEquiv e0 P) d m×Fin m :=
  (numericLabelsEquiv e1 _).trans ((terminalProperNumericalLabelsEquiv π P).trans
    (Equiv.prodCongr (numericLabelsEquiv e0 P).symm (Equiv.refl _)))

end ProperLabels
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.ProtectedPath

end
