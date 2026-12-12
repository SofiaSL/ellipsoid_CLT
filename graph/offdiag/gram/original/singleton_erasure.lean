import graph.offdiag.gram.cyclic.unit_chart

/-! # Actual singleton erasure for any original length at least two

The retained raw word, original orientation, and inverse cyclic chart
recover the original matching. The variable-length interface permits
canonical intervals to use this exact operation directly.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hk : 2≤ k) (i : Fin k) (hsingle : ∀j,p.sample.r i j → j=i)

noncomputable def gramOriginalSingletonErasedRaw : GramRawPairing (k-1) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => exact gramCyclicSingletonErasedRaw p W i hsingle

noncomputable def gramOriginalSingletonErasedPattern : GramWickPattern (k-1) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => exact gramCyclicSingletonErasedPattern p W i hsingle

noncomputable def gramOriginalSingletonErasedPairing :
    GramPatternPairing (gramOriginalSingletonErasedPattern p W hk i hsingle) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => exact gramCyclicSingletonErasedPairing p W i hsingle

noncomputable def gramOriginalSingletonOrientation : Equiv.Perm (Fin 2) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => exact gramCyclicSingletonErasureOrientation p W i hsingle

 theorem gramOriginalSingletonErasedPairing_raw :
    (gramOriginalSingletonErasedPairing p W hk i hsingle).val=
      gramOriginalSingletonErasedRaw p W hk i hsingle := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => rfl

 theorem gramOriginalSingletonErasedPairing_minimal :
    gramMinimalPattern (gramOriginalSingletonErasedPairing p W hk i hsingle)=
      gramOriginalSingletonErasedPattern p W hk i hsingle := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => rfl

 theorem gramOriginalSingletonErasedPattern_deficit (hmin : gramMinimalPattern W=p) :
    gramDimensionDeficit p=
      gramDimensionDeficit (gramOriginalSingletonErasedPattern p W hk i hsingle) := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => exact gramCyclicSingletonErasedPattern_deficit p W i hsingle hmin

 theorem gramOriginalSingletonErased_weight (hmin : gramMinimalPattern W=p) (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*
        gramGeneratedColorWeight (gramOriginalSingletonErasedRaw p W hk i hsingle) d m := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => exact gramCyclicSingletonErased_weight p W i hsingle hmin d m

end

noncomputable def gramOriginalSingletonReinsert {k : ℕ} (hk : 2≤ k) (i : Fin k)
    (π : Equiv.Perm (Fin 2)) (P : GramRawPairing (k-1)) : GramRawPairing k := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => exact gramRawPairingReindex (gramFreshInsert n π P) (gramSingletonRotation i).symm

 theorem gramOriginalSingletonErasedRaw_reinsert {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 2≤ k)
    (i : Fin k) (hsingle : ∀j,p.sample.r i j → j=i) :
    gramOriginalSingletonReinsert hk i (gramOriginalSingletonOrientation p W hk i hsingle)
      (gramOriginalSingletonErasedRaw p W hk i hsingle)=W.val := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n => exact gramCyclicSingletonErasedRaw_reinsert p W i hsingle

end EllipsoidFitting.Graph.CompressedLiftGram
