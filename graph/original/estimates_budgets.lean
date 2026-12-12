import graph.tuple_chain_boundary_links
import graph.horizontal.terminal_norm
import definitions
import graph.coefficient_bounds
import graph.mp.long_cap_label_room

/-!
# Estimates budgets

This module collects the following parts, each in its own section:

- `backtrack_scalar_bridge`: Actual compensated first-backtrack scalars in original factor coordinates
- `estimates_budgets`: Shared budgets for the original graph estimates
-/

/-! ## `backtrack_scalar_bridge` -/

section

/-!
# Actual compensated first-backtrack scalars in original factor coordinates

The old join-first representation and the original full-chain representation
are related by an explicit right-label transport. Concrete embedding naturality
identifies both the actual sector and its compensated scalar; every remaining
original tail factor is retained pointwise.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainGeometry

/-- Transport the actual right labels through an equality of framed shapes;
finite vertex values are preserved, including coincident outer indices. -/
noncomputable def PairLabeling.castRightShape {σ ρ ρ' : FramedShape} {d m : ℕ}
    (h : ρ=ρ') (L : PairLabeling σ ρ d m) : PairLabeling σ ρ' d m where
  leftSquare := L.leftSquare
  rightSquare := (finCongr (congrArg FramedShape.squares h).symm).toEmbedding.trans L.rightSquare
  leftCircle := L.leftCircle
  rightCircle := (finCongr (congrArg (fun t : FramedShape => t.toShape.circles) h).symm).toEmbedding.trans
    L.rightCircle
  glue := by
    change L.leftCircle σ.toShape.right=
      L.rightCircle (Fin.cast (congrArg (fun t : FramedShape => t.toShape.circles) h).symm ρ'.toShape.left)
    have he : Fin.cast (congrArg (fun t : FramedShape => t.toShape.circles) h).symm ρ'.toShape.left=
        ρ.toShape.left := by
      apply Fin.ext
      rfl
    rw [he]
    exact L.glue

@[simp] theorem PairLabeling.castRightShape_rfl {σ ρ : FramedShape} {d m : ℕ}
    (L : PairLabeling σ ρ d m) : L.castRightShape rfl=L := by
  apply PairLabeling.ext <;> rfl

noncomputable def pairLabelingCastRightEquiv {σ ρ ρ' : FramedShape} {d m : ℕ}
    (h : ρ=ρ') : PairLabeling σ ρ d m ≃ PairLabeling σ ρ' d m where
  toFun L := L.castRightShape h
  invFun L := L.castRightShape h.symm
  left_inv L := by
    cases h
    change (L.castRightShape rfl).castRightShape rfl=L
    rw [PairLabeling.castRightShape_rfl,PairLabeling.castRightShape_rfl]
  right_inv L := by
    cases h
    change (L.castRightShape rfl).castRightShape rfl=L
    rw [PairLabeling.castRightShape_rfl,PairLabeling.castRightShape_rfl]

theorem PairLabeling.castRightShape_fresh_iff {σ ρ ρ' : FramedShape} {d m : ℕ}
    (h : ρ=ρ') (L : PairLabeling σ ρ d m) :
    (L.castRightShape h).Fresh ↔ L.Fresh := by
  cases h
  rw [PairLabeling.castRightShape_rfl]

noncomputable def PairLabeling.originalTerminalChain {d m : ℕ} {σ μ : FramedShape}
    (L : PairLabeling σ μ d m) :
    PairLabeling σ (chain (List.ofFn (fun _ : Fin 1 => μ))) d m :=
  L.castRightShape (chain_one_eq μ).symm

theorem PairLabeling.originalTerminalChain_headSquare {d m : ℕ} {σ μ : FramedShape}
    (L : PairLabeling σ μ d m) (a : Fin μ.toShape.squares) :
    chainSquareLabels 1 (fun _ : Fin 1 => μ) L.originalTerminalChain.rightSquare 0 a=
      L.rightSquare a := by
  change L.rightSquare (Fin.cast (congrArg (fun t : FramedShape => t.toShape.squares) (chain_one_eq μ))
    ((actualEmbedding 1 (fun _ : Fin 1 => μ) 0).square a))=_
  apply congrArg L.rightSquare
  apply Fin.ext
  exact actualEmbedding_one_square_val (fun _ : Fin 1 => μ) a

theorem PairLabeling.originalTerminalChain_headCircle {d m : ℕ} {σ μ : FramedShape}
    (L : PairLabeling σ μ d m) (a : Fin μ.toShape.circles) :
    chainCircleLabels 1 (fun _ : Fin 1 => μ) L.originalTerminalChain.rightCircle 0 a=
      L.rightCircle a := by
  change L.rightCircle (Fin.cast (congrArg (fun t : FramedShape => t.toShape.circles) (chain_one_eq μ))
    ((actualEmbedding 1 (fun _ : Fin 1 => μ) 0).circle a))=_
  apply congrArg L.rightCircle
  apply Fin.ext
  exact actualEmbedding_one_circle_val (fun _ : Fin 1 => μ) a

theorem PairLabeling.originalTerminalChain_backtracksHead_iff {d m : ℕ} {σ μ : FramedShape}
    (L : PairLabeling σ μ d m) :
    L.originalTerminalChain.BacktracksHead ↔ L.Backtracks := by
  unfold PairLabeling.BacktracksHead PairLabeling.Backtracks
  simp only [L.originalTerminalChain_headSquare,L.originalTerminalChain_headCircle]
  rfl

noncomputable def PairLabeling.originalChain {n d m : ℕ} {σ μ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (join μ (chain (List.ofFn τ))) d m) :
    PairLabeling σ (chain (List.ofFn (Fin.cons μ τ))) d m :=
  L.castRightShape (chain_cons_eq n μ τ).symm

theorem PairLabeling.originalChain_headSquare {n d m : ℕ} {σ μ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (join μ (chain (List.ofFn τ))) d m)
    (a : Fin μ.toShape.squares) :
    chainSquareLabels (n+2) (Fin.cons μ τ) L.originalChain.rightSquare 0 a=
      L.rightSquare ((joinLeftEmbedding μ (chain (List.ofFn τ))).square a) := by
  change L.rightSquare (Fin.cast (congrArg (fun t : FramedShape => t.toShape.squares) (chain_cons_eq n μ τ))
    ((actualEmbedding (n+2) (Fin.cons μ τ) 0).square a))=_
  apply congrArg L.rightSquare
  apply Fin.ext
  convert actualEmbedding_zero_square_val n (Fin.cons μ τ) a using 1 <;> rfl

theorem PairLabeling.originalChain_headCircle {n d m : ℕ} {σ μ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (join μ (chain (List.ofFn τ))) d m)
    (a : Fin μ.toShape.circles) :
    chainCircleLabels (n+2) (Fin.cons μ τ) L.originalChain.rightCircle 0 a=
      L.rightCircle ((joinLeftEmbedding μ (chain (List.ofFn τ))).circle a) := by
  change L.rightCircle (Fin.cast (congrArg (fun t : FramedShape => t.toShape.circles) (chain_cons_eq n μ τ))
    ((actualEmbedding (n+2) (Fin.cons μ τ) 0).circle a))=_
  apply congrArg L.rightCircle
  apply Fin.ext
  convert actualEmbedding_zero_circle_val n (Fin.cons μ τ) a using 1 <;> rfl

theorem PairLabeling.originalChain_tailSquare {n d m : ℕ} {σ μ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (join μ (chain (List.ofFn τ))) d m)
    (i : Fin (n+1)) (a : Fin (τ i).toShape.squares) :
    chainSquareLabels (n+2) (Fin.cons μ τ) L.originalChain.rightSquare i.succ a=
      L.rightSquare ((joinRightEmbedding μ (chain (List.ofFn τ))).square
        ((actualEmbedding (n+1) τ i).square a)) := by
  change L.rightSquare (Fin.cast (congrArg (fun t : FramedShape => t.toShape.squares) (chain_cons_eq n μ τ))
    ((actualEmbedding (n+2) (Fin.cons μ τ) i.succ).square a))=_
  apply congrArg L.rightSquare
  apply Fin.ext
  convert actualEmbedding_succ_square_val n (Fin.cons μ τ) i a using 1 <;> rfl

theorem PairLabeling.originalChain_tailCircle {n d m : ℕ} {σ μ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (join μ (chain (List.ofFn τ))) d m)
    (i : Fin (n+1)) (a : Fin (τ i).toShape.circles) :
    chainCircleLabels (n+2) (Fin.cons μ τ) L.originalChain.rightCircle i.succ a=
      L.rightCircle ((joinRightEmbedding μ (chain (List.ofFn τ))).circle
        ((actualEmbedding (n+1) τ i).circle a)) := by
  change L.rightCircle (Fin.cast (congrArg (fun t : FramedShape => t.toShape.circles) (chain_cons_eq n μ τ))
    ((actualEmbedding (n+2) (Fin.cons μ τ) i.succ).circle a))=_
  apply congrArg L.rightCircle
  apply Fin.ext
  convert actualEmbedding_succ_circle_val n (Fin.cons μ τ) i a using 1 <;> rfl

/-- The actual old compensated sector is exactly the original first-factor
backtrack sector; no isomorphism or label compatibility is assumed. -/
theorem PairLabeling.originalChain_backtracksHead_iff {n d m : ℕ} {σ μ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (join μ (chain (List.ofFn τ))) d m) :
    L.originalChain.BacktracksHead ↔ L.BacktracksFirst := by
  constructor
  · rintro ⟨e,hs,hc⟩
    refine ⟨e,?_,?_⟩
    · intro a
      exact (hs a).trans (L.originalChain_headSquare (e.square a))
    · intro b
      exact (hc b).trans (L.originalChain_headCircle (e.circle b))
  · rintro ⟨e,hs,hc⟩
    refine ⟨e,?_,?_⟩
    · intro a
      exact (hs a).trans (L.originalChain_headSquare (e.square a)).symm
    · intro b
      exact (hc b).trans (L.originalChain_headCircle (e.circle b)).symm

/-- The actual backtrackFirstCentered polynomial is the centered square of
its original first factor times all other original tail-factor monomials. -/
theorem PairLabeling.backtrackFirstCentered_eq_original_factor_product
    {n d m : ℕ} {σ μ : FramedShape} {τ : Fin (n+1) → FramedShape}
    (L : PairLabeling σ (join μ (chain (List.ofFn τ))) d m)
    (v : Fin m → Fin d → ℝ) :
    L.backtrackFirstCentered v=
      ((μ.toShape.labelingWeight v
        (chainSquareLabels (n+2) (Fin.cons μ τ) L.originalChain.rightSquare 0)
        (chainCircleLabels (n+2) (Fin.cons μ τ) L.originalChain.rightCircle 0))^2-
          μ.toShape.hermiteNorm d) *
      ∏ i,(τ i).toShape.labelingWeight v
        (chainSquareLabels (n+2) (Fin.cons μ τ) L.originalChain.rightSquare i.succ)
        (chainCircleLabels (n+2) (Fin.cons μ τ) L.originalChain.rightCircle i.succ) := by
  have hs : chainSquareLabels (n+2) (Fin.cons μ τ) L.originalChain.rightSquare 0=
      (joinLeftEmbedding μ (chain (List.ofFn τ))).square.trans L.rightSquare :=
    Function.Embedding.ext (L.originalChain_headSquare)
  have hc : chainCircleLabels (n+2) (Fin.cons μ τ) L.originalChain.rightCircle 0=
      (joinLeftEmbedding μ (chain (List.ofFn τ))).circle.trans L.rightCircle :=
    Function.Embedding.ext (L.originalChain_headCircle)
  rw [hs,hc]
  unfold PairLabeling.backtrackFirstCentered
  rw [labelingWeight_actualChain]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hsi : chainSquareLabels (n+2) (Fin.cons μ τ) L.originalChain.rightSquare i.succ=
      (actualEmbedding (n+1) τ i).square.trans
        ((joinRightEmbedding μ (chain (List.ofFn τ))).square.trans L.rightSquare) :=
    Function.Embedding.ext (L.originalChain_tailSquare i)
  have hci : chainCircleLabels (n+2) (Fin.cons μ τ) L.originalChain.rightCircle i.succ=
      (actualEmbedding (n+1) τ i).circle.trans
        ((joinRightEmbedding μ (chain (List.ofFn τ))).circle.trans L.rightCircle) :=
    Function.Embedding.ext (L.originalChain_tailCircle i)
  rw [hsi,hci]

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `estimates_budgets` -/

section

/-!
# Shared budgets for the original graph estimates

These definitions state the calibrated families and their quantitative radii.
They do not import the comparison proofs, which live in `proof/`.
-/

open MeasureTheory Matrix Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion VerticalRawEvaluation

def ProperBudget (f : DerivationTree →₀ ℝ) (Dv : ℕ) (A : ℝ) : Prop :=
  (∀ t ∈ f.support, Cactus.Proper t) ∧
  (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) ∧
  finiteCoefficientL1 f ≤ A

def HorizontalBudget (H : FramedCombination) (Dv : ℕ) (A : ℝ) : Prop :=
  H ∈ horizontalSpace ∧
  (∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv) ∧ finiteCoefficientL1 H ≤ A

/-- Calibration is essential: the Gaussian law and the leading variance cannot have
independently chosen aspect ratios. Work in a fixed window around the threshold `γ = 1/2`;
the SC target need not hold for sample sizes with `γ → 0`. Exceptional dimensions are
handled by coarse envelopes. -/
structure AdmissibleFamily (ε : ℝ) (a : ℕ) (m : ℕ → ℕ) (γ : ℕ → ℝ) : Prop where
  epsilon_nonneg : 0 ≤ ε
  multiplier_pos : 0 < a
  calibrated : ∀ᶠ d in atTop, γ d = aspect d (m d)
  aspect_range : ∀ᶠ d in atTop, 1 / 4 ≤ γ d ∧ γ d ≤ 3 / 4

/-- The threshold applications can discharge the window from convergence to `1/2`. -/
theorem admissibleFamily_of_tendsto_half_nonneg {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (hε : 0 ≤ ε) (ha : 0 < a) (hcal : ∀ᶠ d in atTop, γ d = aspect d (m d))
    (hγ : Tendsto γ atTop (𝓝 (1 / 2 : ℝ))) : AdmissibleFamily ε a m γ := by
  refine ⟨hε, ha, hcal, ?_⟩
  filter_upwards [hγ.eventually (Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4))] with d hd
  exact ⟨hd.1.le, hd.2.le⟩

theorem admissibleFamily_of_tendsto_half {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hcal : ∀ᶠ d in atTop, γ d = aspect d (m d))
    (hγ : Tendsto γ atTop (𝓝 (1 / 2 : ℝ))) : AdmissibleFamily ε a m γ :=
  admissibleFamily_of_tendsto_half_nonneg hε.le ha hcal hγ

noncomputable def arityCap (ε : ℝ) (a d : ℕ) : ℕ :=
  12 * scaledDegree ε a 0 d + 2

noncomputable def graphNoise (d q Dv : ℕ) (A : ℝ) : ℝ :=
  (d : ℝ) ^ (-1 / 2 : ℝ) * coefficientMomentFactor (max 1 A) (q : ℝ) Dv

noncomputable def rawGraphNoise (d q N Dv : ℕ) (A : ℝ) : ℝ :=
  (d : ℝ) ^ (-1 / 2 : ℝ) * coefficientMomentFactor
    (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv)

noncomputable def tailEnvelope (r : ℝ) (N : ℕ) : ℝ := (N + 1 : ℝ) * r ^ N

noncomputable def smallFailure (d : ℕ) : ENNReal :=
  ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ))


def diagPart {d : ℕ} (X : Mat d) : Mat d := Matrix.diagonal fun i => X i i
def offDiagPart {d : ℕ} (X : Mat d) : Mat d := X - diagPart X

def VerticalLongBounds (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (κ C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    ∃ V : (Fin (m d) → Fin d → ℝ) → Mat d,
      gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧ ¬ (
        QFBound (V v + corrPrimal v (γ d) (evaluateFramed v H))
          (C * (1 + RH) * (d : ℝ) ^ (-2 : ℝ)) ∧
        QFBound (rawVerticalLeading v (γ d) (MPInverse.mpLongInverseCap κ d N) H - V v)
          (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
            (1 + RH) * tailEnvelope r N)))} ≤ smallFailure d

def SeedLongBounds (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (κ C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ N : ℕ,
    (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
    ∃ First Second : (Fin (m d) → Fin d → ℝ) → Mat d,
      gaussianSample d (m d) {v | ¬ (
        QFBound (First v + Second v - calR v)
          (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N 0 1 + tailEnvelope r N)) ∧
        QFBound (offDiagPart (First v) - rawSeedLeading v (γ d) (MPInverse.mpLongInverseCap κ d N))
          (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N 0 1 + tailEnvelope r N)) ∧
        QFBound (diagPart (First v) + Second v)
          (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N 0 1 + tailEnvelope r N)))} ≤
        smallFailure d

def VerticalMiddleBounds (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (κ C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧ ¬ QFBound
      (rawVerticalLeading v (γ d) N H - rawVerticalLeading v (γ d) (MPInverse.mpLongInverseCap κ d N) H)
      (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
        (1 + RH) * tailEnvelope r N))} ≤ smallFailure d

def SeedMiddleBounds (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (κ C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ N : ℕ,
    (rawVertexBudget N 0 : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | ¬ QFBound
      (rawSeedLeading v (γ d) N - rawSeedLeading v (γ d) (MPInverse.mpLongInverseCap κ d N))
      (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N 0 1 + tailEnvelope r N))} ≤ smallFailure d


end EllipsoidFitting.Graph.OriginalEstimatesProof

end
