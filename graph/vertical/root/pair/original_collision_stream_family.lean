import graph.vertical.root.pair.residual.state_original_domain
import graph.vertical.root.pair.actual.independent_gap
import graph.vertical.root.pair.structural.collision_extension
import graph.vertical.root.pair.fixed.source
import graph.vertical.root.pair.clean.terminal_source_resources

/-!
# Original collision stream family

This module collects the following parts, each in its own section:

- `common_box_collision_moment`: The original complete signed Gaussian polynomial trace, with every true residual source-injection filter retained by its exact collision expansion. All sectors and the coupled copy-response product st
- `original_residual_stream_family`: The actual original residual selector, including source injections, free flags and the complete no-leading condition, is precisely the compact clean-stream domain. Kernels remain arbitrary signed func
- `original_collision_stream_family`: Actual complete source-collision numerical kernels are transported to the eligible terminal/stream family before absolute values. Empty original label fibers retain their exact signed cancellation; no
-/

/-! ## `common_box_collision_moment` -/

section

/-! The original complete signed Gaussian polynomial trace, with every
true residual source-injection filter retained by its exact collision
expansion. All sectors and the coupled copy-response product stay inside
the finite sum. This is a reindexing equality, not a collision-term bound. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram MPInverse
open SourceCollision ActualIndependentGap
variable {B : Type} [Fintype B]
noncomputable local instance boxCollisionRawFintype
    (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) :
    Fintype (RawPairing τ κ l):=Fintype.ofFinite _
noncomputable local instance boxCollisionNoLeadingFintype
    (τ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) (d m : ℕ) (l : B→ℕ) :
    Fintype (NoLeadingWords τ κ next d m l):=Fintype.ofFinite _

namespace SourceCollision

/-- Arbitrary signed kernels extend to the structural domain only after
summing every collision code at the original raw word. -/
theorem residual_kernel_sum_eq_structural_collision
    (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) (next : B→ B) (d m : ℕ) (R : Finset B)
    (F : ∀P : RawPairing τ κ l,RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑X : NoLeadingWords τ κ next d m l,
      SingletonStrip.noFreeIndicator τ κ next R X.val*
        F X.val.1 X.val.2.rowClassLabels X.val.2.circleClassLabels)=
      ∑P : StructuralRaw τ κ l next,∑c : RowCodes τ κ l P.val,
        sourceCollisionTerm τ κ l next P.val d m
          (fun f g=>rawResidualIndicator τ κ l next R P.val*F P.val f g) c:=by
  rw [residual_kernel_sum_eq_eligible_collision]
  exact eligible_collision_sum_eq_structural_collision τ κ l next d m
    (fun P f g=>rawResidualIndicator τ κ l next R P*F P f g)

theorem noLeadingFreeSignedMass_one_eq_structural_collision
    (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) (next : B→ B) (d m : ℕ) (R : Finset B) :
    noLeadingFreeSignedMass τ κ next d m R l (fun _=>1)=
      ∑P : StructuralRaw τ κ l next,∑c : RowCodes τ κ l P.val,
        sourceCollisionTerm τ κ l next P.val d m
          (fun _ _=>rawResidualIndicator τ κ l next R P.val*
            (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l)) c:=by
  rw [noLeadingFreeSignedMass_one_eq_eligible_collision]
  exact eligible_collision_sum_eq_structural_collision τ κ l next d m
    (fun P _ _=>rawResidualIndicator τ κ l next R P*
      (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l))

end SourceCollision
namespace FreeInterval

theorem integral_rootPair_polynomial_responses_trace_eq_common_box_source_collisions
    {K d m : ℕ} (τ : Fin K→ FramedShape) (p : Fin K→ℝ[X]) (hK : 0< K)
    (L : ℕ) (hL : ∀b,(p b).natDegree≤ L)
    (hrows : ∀b (a : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge a c=4) :
    (∫v : Fin m→ Fin d→ℝ,
      (List.ofFn (fun b=>aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
        (VerticalRepeatedRowSplit.rootPairRemainder (τ b) v))).prod.trace ∂gaussianSample d m)=
      ∑k : Fin K→ Fin 3,∑q : Fin K→ Fin (L+1),
        (∑P : StructuralRaw τ k (fun b=>(q b).val) nextIndex,
          ∑c : RowCodes τ k (fun b=>(q b).val) P.val,
            sourceCollisionTerm τ k (fun b=>(q b).val) nextIndex P.val d m
              (fun _ _=>rawResidualIndicator τ k (fun b=>(q b).val) nextIndex Finset.univ P.val*
                (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ (fun b=>(q b).val))) c)*
          ∏b : Fin K,mpSeriesCoefficientFunctional (p b)
            (gramIndependentGapWeightSeries d m*
              (PowerSeries.X*gramIndependentGapWeightSeries d m)^(q b).val):=by
  rw [integral_rootPair_polynomial_responses_trace_eq_common_box τ p hK L hL hrows]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  rw [noLeadingFreeSignedMass_one_eq_structural_collision]

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `original_residual_stream_family` -/

section

/-! The actual original residual selector, including source injections,
free flags and the complete no-leading condition, is precisely the compact
clean-stream domain. Kernels remain arbitrary signed functions of the
original raw matching; no numerical factorization is asserted. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite HorizontalSpaceSupport SourceCollision
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]
variable (σ : B → FramedShape) (r : B → ℕ) (κ : B → Fin 3) (l : B → ℕ)
variable (hσ : ∀ b, ProperHorizontalShape (σ b)) (next : B → B)
local notation "r₀" => retainedDegree σ κ
local notation "α₀" => retainedAttachment σ
local notation "L₀" => walkLength r l

 theorem originalResidual_iff_compact
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (hs : StructurallyAdmissibleAt σ κ (walkLength r l) next P) :
    (RawNoLeading (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) ∧
      RawNoFree (stemFamily σ r) κ l Finset.univ (rawPairingEquiv σ r κ l hσ P)) ↔
      MultiWalkSource.NoSingletonRows r₀ α₀ L₀ P ∧ MultiWalkSource.AllNoLeading r₀ L₀ P := by
  let Q := rawPairingEquiv σ r κ l hσ P
  have hQ : StructurallyAdmissible (stemFamily σ r) κ l next Q :=
    (structurallyAdmissibleAt_iff_original σ r κ l hσ next P).mp hs
  let Y := canonicalStructuralNumeric (stemFamily σ r) κ l next Q hQ
  have hlead : RawNoLeading (stemFamily σ r) κ l next Q ↔ MultiWalkSource.AllNoLeading r₀ L₀ P :=
    (rawNoLeading_iff (stemFamily σ r) κ l next Q Y).trans
      (allNoLeading_iff_original σ r κ l hσ next P Y).symm
  have hfree : RawNoFree (stemFamily σ r) κ l Finset.univ Q ↔
      MultiWalkSource.NoSingletonRows r₀ α₀ L₀ P := by
    simpa only [RawNoFree, Finset.mem_univ, forall_true_left] using
      (noSingletonRows_iff_original_freeFlags σ r κ l hσ next P Y).symm
  exact (and_congr hlead hfree).trans and_comm

 theorem originalResidualSelector_eq_compact
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) (w : ℝ) :
    (if StructurallyAdmissible (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P)
      then rawResidualIndicator (stemFamily σ r) κ l next Finset.univ
        (rawPairingEquiv σ r κ l hσ P) * w else 0) =
      if MultiWalkSource.NoSingletonRows r₀ α₀ L₀ P ∧
        ResidualRawAdmissible σ κ next L₀ P then w else 0 := by
  by_cases hs : StructurallyAdmissibleAt σ κ L₀ next P
  · have ho := (structurallyAdmissibleAt_iff_original σ r κ l hσ next P).mp hs
    rw [ite_eq_left ho]
    unfold rawResidualIndicator
    simp only [originalResidual_iff_compact σ r κ l hσ next P hs]
    by_cases hr : MultiWalkSource.NoSingletonRows r₀ α₀ L₀ P <;>
      by_cases hl : MultiWalkSource.AllNoLeading r₀ L₀ P <;>
        simp [ResidualRawAdmissible, hs, hr, hl]
  · have ho : ¬ StructurallyAdmissible (stemFamily σ r) κ l next
        (rawPairingEquiv σ r κ l hσ P) :=
      fun h => hs ((structurallyAdmissibleAt_iff_original σ r κ l hσ next P).mpr h)
    simp [ho, ResidualRawAdmissible, hs]

noncomputable local instance unique_vertical_root_pair_original_residual_stream_family_1  : Fintype (RawPairing (stemFamily σ r) κ l) := Fintype.ofFinite _
noncomputable local instance unique_vertical_root_pair_original_residual_stream_family_2  : Fintype (MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l)) :=
  Fintype.ofFinite _
noncomputable local instance unique_vertical_root_pair_original_residual_stream_family_3  (N : ℕ) :
    Fintype {c : CleanStreamCode r₀ α₀ N // cleanStreamProfile c = L₀} := Fintype.ofFinite _

 theorem sum_original_residual_eq_complete_cleanStreams
    (f : RawPairing (stemFamily σ r) κ l → ℝ) :
    (∑ Q : RawPairing (stemFamily σ r) κ l,
      if StructurallyAdmissible (stemFamily σ r) κ l next Q
      then rawResidualIndicator (stemFamily σ r) κ l next Finset.univ Q * f Q else 0) =
    ∑ n : Fin ((∑ b, L₀ b) + 1),
      (∑ c : {c : CleanStreamCode r₀ α₀ n.val // cleanStreamProfile c = L₀},
        if ResidualAdmissibleState σ κ next c.val.1.val then
          f (rawPairingEquiv σ r κ l hσ
            (fixedLengthRaw L₀ ((cleanStreamEquiv_fixedLength L₀).symm c))) else 0) /
        ((2 ^ n.val * n.val.factorial : ℕ) : ℝ) := by
  calc
    _ = ∑ P : MultiWalkSource.RawPairing r₀ L₀,
        if StructurallyAdmissible (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P)
        then rawResidualIndicator (stemFamily σ r) κ l next Finset.univ
          (rawPairingEquiv σ r κ l hσ P) * f (rawPairingEquiv σ r κ l hσ P) else 0 :=
      ((rawPairingEquiv σ r κ l hσ).sum_comp _).symm
    _ = ∑ P : MultiWalkSource.RawPairing r₀ L₀,
        if MultiWalkSource.NoSingletonRows r₀ α₀ L₀ P ∧ ResidualRawAdmissible σ κ next L₀ P
        then f (rawPairingEquiv σ r κ l hσ P) else 0 := by
      apply Finset.sum_congr rfl
      intro P _
      exact originalResidualSelector_eq_compact σ r κ l hσ next P _
    _ = _ := sum_residual_raw_eq_complete_cleanStreams σ κ next L₀
      (fun P => f (rawPairingEquiv σ r κ l hσ P))

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `original_collision_stream_family` -/

section

/-! Actual complete source-collision numerical kernels are transported to
the eligible terminal/stream family before absolute values. Empty original
label fibers retain their exact signed cancellation; no termwise bound or
independence of the coupled original numerical labels is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B]
namespace SourceCollision
 theorem complete_source_collision_sum_scalar (τ : B → FramedShape) (κ : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ κ l) (d m : ℕ) (a : ℝ)
    (F : RowLabels τ κ l P m → CircleLabels τ κ l next P d → ℝ) :
    (∑ c : RowCodes τ κ l P, sourceCollisionTerm τ κ l next P d m (fun f g => a * F f g) c) =
      a * ∑ c : RowCodes τ κ l P, sourceCollisionTerm τ κ l next P d m F c := by
  rw [← generated_source_collision_expansion, ← generated_source_collision_expansion, Finset.mul_sum]
end SourceCollision
namespace FixedSourceWalk
open SourceCollision MultiWalkSource.RawCleanUnitState
variable (σ : B → FramedShape) (r : B → ℕ) (κ : B → Fin 3) (l : B → ℕ)
variable (hσ : ∀ b, ProperHorizontalShape (σ b)) (next : B → B)
local notation "r₀" => retainedDegree σ κ
local notation "α₀" => retainedAttachment σ
local notation "L₀" => walkLength r l
noncomputable local instance unique_vertical_root_pair_original_collision_stream_family_1  : Fintype (RawPairing (stemFamily σ r) κ l) := Fintype.ofFinite _
noncomputable local instance unique_vertical_root_pair_original_collision_stream_family_2  (N : ℕ) :
    Fintype {c : CleanStreamCode r₀ α₀ N // cleanStreamProfile c = L₀} := Fintype.ofFinite _

noncomputable def originalCollisionStreamMass (d m : ℕ)
    (F : ∀ Q : RawPairing (stemFamily σ r) κ l,
      RowLabels (stemFamily σ r) κ l Q m → CircleLabels (stemFamily σ r) κ l next Q d → ℝ) : ℝ :=
  ∑ n : Fin ((∑ b, L₀ b) + 1),
      (∑ s : {s : CleanStreamCode r₀ α₀ n.val // cleanStreamProfile s = L₀},
        if ResidualAdmissibleState σ κ next s.val.1.val then
          (∑ c : RowCodes (stemFamily σ r) κ l
            (rawPairingEquiv σ r κ l hσ (fixedLengthRaw L₀ ((cleanStreamEquiv_fixedLength L₀).symm s))),
            sourceCollisionTerm (stemFamily σ r) κ l next
              (rawPairingEquiv σ r κ l hσ (fixedLengthRaw L₀ ((cleanStreamEquiv_fixedLength L₀).symm s))) d m
              (F (rawPairingEquiv σ r κ l hσ (fixedLengthRaw L₀ ((cleanStreamEquiv_fixedLength L₀).symm s)))) c)
        else 0) / ((2 ^ n.val * n.val.factorial : ℕ) : ℝ)

 theorem sum_original_source_collisions_eq_complete_cleanStreams (d m : ℕ)
    (F : ∀ Q : RawPairing (stemFamily σ r) κ l,
      RowLabels (stemFamily σ r) κ l Q m → CircleLabels (stemFamily σ r) κ l next Q d → ℝ) :
    (∑ Q : StructuralRaw (stemFamily σ r) κ l next,
      ∑ c : RowCodes (stemFamily σ r) κ l Q.val,
        sourceCollisionTerm (stemFamily σ r) κ l next Q.val d m
          (fun f g => rawResidualIndicator (stemFamily σ r) κ l next Finset.univ Q.val * F Q.val f g) c) =
    originalCollisionStreamMass σ r κ l hσ next d m F := by
  let f (Q : RawPairing (stemFamily σ r) κ l) :=
    ∑ c : RowCodes (stemFamily σ r) κ l Q, sourceCollisionTerm (stemFamily σ r) κ l next Q d m (F Q) c
  calc
    _ = ∑ Q : StructuralRaw (stemFamily σ r) κ l next,
        rawResidualIndicator (stemFamily σ r) κ l next Finset.univ Q.val * f Q.val := by
      apply Finset.sum_congr rfl
      intro Q _
      exact complete_source_collision_sum_scalar (stemFamily σ r) κ l next Q.val d m _ (F Q.val)
    _ = ∑ Q : RawPairing (stemFamily σ r) κ l,
        if StructurallyAdmissible (stemFamily σ r) κ l next Q then
          rawResidualIndicator (stemFamily σ r) κ l next Finset.univ Q * f Q else 0 := by
      symm
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype
        (Finset.univ.filter (fun Q : RawPairing (stemFamily σ r) κ l =>
          StructurallyAdmissible (stemFamily σ r) κ l next Q)) (fun Q => by simp)
        (fun Q => rawResidualIndicator (stemFamily σ r) κ l next Finset.univ Q * f Q)
    _ = _ := sum_original_residual_eq_complete_cleanStreams σ r κ l hσ next f
end FixedSourceWalk
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
