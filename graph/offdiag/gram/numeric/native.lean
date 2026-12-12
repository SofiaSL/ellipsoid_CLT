import graph.offdiag.gram.numeric.native_input
import graph.offdiag.gram.actual.numeric_core_functional
import graph.offdiag.gram.numeric.native_degree_fibers
import graph.offdiag.gram.actual.independent_strip_detector_bound

/-!
# Native

This module collects the following parts, each in its own section:

- `native_global_input_equiv`: The entire genuine native input family equals actual defect states
- `native_stream_kernel`: The exact independent kernel through the native terminal bridge
-/

/-! ## `native_global_input_equiv` -/

section

/-! # The entire genuine native input family equals actual defect states

The fixed-index input equivalence retains the actual raw word and every
rooted label. Eliminating its literal index fiber changes no state or
carrier; the inverse chooses the state's own original index. This is a
structural family equivalence, with no supplied decoder or count premise.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramNumericAllCoreIndexSigmaEquiv (δ : ℕ) :
    (Σn : ℕ,GramNumericAllCoreInput δ n) ≃ GramNumericActualStripDefectState δ where
  toFun X:=⟨X.2.1,⟨X.2.2.val,X.2.2.property.2⟩⟩
  invFun X:=⟨X.2.val.index,X.1,⟨X.2.val,rfl,X.2.property⟩⟩
  left_inv:=by
    rintro ⟨n,L,⟨X,hn,hd⟩⟩
    subst n
    rfl
  right_inv:=by
    rintro ⟨L,⟨X,hd⟩⟩
    rfl

/-- The global carrier is determined by the actual native labels; the
numeric original word is precisely the fixed-index input word. -/
noncomputable def gramActualLabeledAllCoreGlobalNumericEquiv (δ : ℕ) :
    (Σn : ℕ,GramActualLabeledAllCoreConfiguration δ n) ≃
      GramNumericActualStripDefectState δ :=
  (Equiv.sigmaCongrRight (fun n=>gramActualLabeledAllCoreNumericEquiv δ n)).trans
    (gramNumericAllCoreIndexSigmaEquiv δ)

@[simp] theorem gramActualLabeledAllCoreGlobalNumericEquiv_carrier {δ n : ℕ}
    (X : GramActualLabeledAllCoreConfiguration δ n) :
    (gramActualLabeledAllCoreGlobalNumericEquiv δ ⟨n,X⟩).1=
      (gramActualLabeledAllCoreNumericEquiv δ n X).1 := rfl

@[simp] theorem gramActualLabeledAllCoreGlobalNumericEquiv_state {δ n : ℕ}
    (X : GramActualLabeledAllCoreConfiguration δ n) :
    (gramActualLabeledAllCoreGlobalNumericEquiv δ ⟨n,X⟩).2.val=
      (gramActualLabeledAllCoreNumericEquiv δ n X).2.val := rfl

 theorem gramActualLabeledAllCoreGlobalNumericEquiv_index {δ : ℕ}
    (X : Σn : ℕ,GramActualLabeledAllCoreConfiguration δ n) :
    (gramActualLabeledAllCoreGlobalNumericEquiv δ X).2.val.index=X.1 :=
  gramActualLabeledAllCoreNumericEquiv_index X.2

 theorem gramActualLabeledAllCoreGlobalNumericEquiv_length {δ : ℕ}
    (X : Σn : ℕ,GramActualLabeledAllCoreConfiguration δ n) :
    (gramActualLabeledAllCoreGlobalNumericEquiv δ X).2.val.index+1=X.1+1 :=
  gramActualLabeledAllCoreNumericEquiv_length X.2

 theorem gramActualLabeledAllCoreGlobalNumericEquiv_weight {δ : ℕ}
    (X : Σn : ℕ,GramActualLabeledAllCoreConfiguration δ n) (d m : ℕ) :
    gramMinimalColorWeight (gramActualLabeledAllCoreGlobalNumericEquiv δ X).2.val.word.val.1 d m=
      gramMinimalColorWeight X.2.val.1.1 d m :=
  gramActualLabeledAllCoreNumericEquiv_weight X.2 d m

 theorem gramActualLabeledAllCoreGlobalNumericEquiv_raw_heq {δ : ℕ}
    (X : Σn : ℕ,GramActualLabeledAllCoreConfiguration δ n) :
    HEq (gramMinimalConfigurationRaw
        (gramActualLabeledAllCoreGlobalNumericEquiv δ X).2.val.word.val.1)
      (gramMinimalConfigurationRaw X.2.val.1.1) :=
  gramActualLabeledAllCoreNumericEquiv_raw_heq X.2

/-- Composition with the proved actual graph codec yields the complete
independent native terminal/stream family. -/
noncomputable def gramActualLabeledAllCoreStripFamilyEquiv (δ : ℕ) :
    (Σn : ℕ,GramActualLabeledAllCoreConfiguration δ n) ≃
      GramActualLabeledStripFamily δ :=
  (gramActualLabeledAllCoreGlobalNumericEquiv δ).trans (gramNumericActualStripNativeEquiv δ)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_stream_kernel` -/

section

/-! # The exact independent kernel through the native terminal bridge

This transports a proved independent family, preserving literal source
counts, original numeric stream masks and every orientation list. It does
not identify the kernel with a raw-word sum before the actual graph codec
and local finite-weight/count metadata have been instantiated.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramNumericAllShortTerminalEquiv_cleanSources {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) :
    (gramNumericAllShortTerminalEquiv δ X).core.cleanSources=
      (gramIntrinsicCoveredEdges X.2.val.pattern).card:=rfl

 theorem gramNumericAllShortTerminalEquiv_dirtySources {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) :
    (gramNumericAllShortTerminalEquiv δ X).core.dirtySources=
      X.2.val.index+1-(gramIntrinsicCoveredEdges X.2.val.pattern).card:=rfl

noncomputable def gramNumericIndependentStripKernel {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (d m : ℕ) (γ : ℝ)
    (u : GramNumericShortTerminalStreams X) : PowerSeries ℝ:=
  PowerSeries.X^(X.2.val.index+1)*
    (gramIndependentGapWeightSeries d m)^(gramIntrinsicCoveredEdges X.2.val.pattern).card*
    (gramLocalTreeWeightSeries d m)^(X.2.val.index+1-(gramIntrinsicCoveredEdges X.2.val.pattern).card)*
      ∏i : Fin (X.1+1),
        (PowerSeries.C ((if gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
          (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i))
          then γ else gramFiniteFeatureScale d*γ)/2)*
        (if gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
          (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i))
          then PowerSeries.X*gramLocalTreeWeightSeries d m else
            PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2))^(u.orientations i).length

 theorem gramNumericShortTerminalStreamsEquiv_kernel {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (d m : ℕ) (γ : ℝ)
    (u : GramNumericShortTerminalStreams X) :
    gramActualIndependentStripKernel (gramNumericAllShortTerminalEquiv δ X) d m γ
      (gramNumericShortTerminalStreamsEquiv X u)=gramNumericIndependentStripKernel X d m γ u:=by
  unfold gramActualIndependentStripKernel gramNumericIndependentStripKernel
  refine congrArg₂ (fun a b : PowerSeries ℝ=>a*b) ?_ ?_
  · have hq:=congrArg (fun k : ℕ=>(PowerSeries.X : PowerSeries ℝ)^k)
      (gramNumericAllShortTerminalEquiv_length X)
    have hc:=congrArg (fun k : ℕ=>(gramIndependentGapWeightSeries d m)^k)
      (gramNumericAllShortTerminalEquiv_cleanSources X)
    have hb:=congrArg (fun k : ℕ=>(gramLocalTreeWeightSeries d m)^k)
      (gramNumericAllShortTerminalEquiv_dirtySources X)
    exact congrArg₂ (fun a b : PowerSeries ℝ=>a*b)
      (congrArg₂ (fun a b : PowerSeries ℝ=>a*b) hq hc) hb
  · rw [←(gramNumericAllShortTerminalLabelCarrier X).prod_comp]
    apply Finset.prod_congr rfl
    intro i _
    rw [gramNumericShortTerminalStreamsEquiv_orientation]
    unfold GramActualLabeledShortCoreScheme.streamAspect GramActualLabeledShortCoreScheme.streamGaps
    have hd:=gramNumericAllShortTerminalEquiv_dirty_iff X i
    by_cases h:gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
        (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i))
    · simp only [ite_eq_left h,ite_eq_left (hd.mpr h)]
    · simp only [ite_eq_right h,ite_eq_right (fun hn=>h (hd.mp hn))]
end EllipsoidFitting.Graph.CompressedLiftGram

end
