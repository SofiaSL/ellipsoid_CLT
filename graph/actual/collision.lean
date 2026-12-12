import graph.actual.wick_finite_label_realization
import graph.recovered
import graph.supported_wick_deficit_partition
import Mathlib.Data.List.OfFn
import graph.oriented.sector_eventual_mass

/-!
# Collision

This module collects the following parts, each in its own section:

- `collision_level_wick_bound`: Actual collision-level products transfer to the counted original Wick inputs
- `collision_norm_trace`: Alternating actual collision copies dominate their operator norm moment
- `collision_level_moment`: Sharp actual fourth moments of both random collision sectors
-/

/-! ## `collision_level_wick_bound` -/

section

/-! # Actual collision-level products transfer to the counted original Wick inputs -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision
open Quantitative CorePhysical
open _root_.EllipsoidFitting.Graph.HorizontalJoin

/-- The actual reversed copies are a bijection of the entire supported
word before any absolute coefficient or pattern estimate is used. -/
theorem integral_trace_randomCollisionLevel_product_eq_original_words {c n d m : ℕ}
    (f : DerivationTree →₀ ℝ) (centered flip : Fin c → Bool) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i : Fin c => orientedMatrix (randomCollisionLevel f n (centered i) v) (flip i))).prod.trace
        ∂gaussianSample d m) =
      ∑ word : Fin (c*(n+2)) → f.support, (∏ j,f (word j).val) *
        (∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun i : Fin c => orientedMatrix
            (headCollisionSectorMatrix (Cactus.encode (recoveredSource (fun a => (word a).val) flip i))
              (fun a => Cactus.encode (recoveredTail (fun a => (word a).val) flip i a))
                (centered i) v) (flip i))).prod.trace ∂gaussianSample d m) := by
  rw [integral_trace_randomCollisionLevel_product]
  apply Fintype.sum_equiv (orientedWordEquiv flip)
  intro word
  change (∏ i,∏ j,f (word i j).val)*_ = (∏ a,f (flattenOriented flip word a).val)*_
  rw [prod_flattenOriented flip word (fun a => f a.val)]
  congr 1
  have hrec (i : Fin c) (j : Fin (n+2)) :
      unflattenOriented flip (fun a => (flattenOriented flip word a).val) i j=(word i j).val := by
    change (flattenOriented flip word (finProdFinEquiv (i,if flip i then j.rev else j))).val=(word i j).val
    rw [flattenOriented_place]
    cases hf : flip i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]
  simp only [orientedWordEquiv,Equiv.coe_fn_mk,recoveredSource,recoveredTail,hrec]

/-- This is a bound on the actual matrix product, with one original Wick
input counted for each surviving witness. Its only structural premise is
membership in the specified concrete family of original inputs. -/
theorem integral_trace_randomCollisionLevel_product_le_supported_mass {c n d m : ℕ}
    (f : DerivationTree →₀ ℝ) (centered flip : Fin c → Bool) (hK : 0 < c*(n+2))
    (P : SupportedOriginalWickInput f (c*(n+2)) → Prop)
    (hP : ∀ X : SupportedOriginalWickInput f (c*(n+2)),
      recoveredPatternSector X.trees centered flip X.pattern →
      Disjoint (uniformBlockMarks (fun i => if centered i then {none} else ∅))
        (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) X.witness) → actualWickLabelFactor X.trees d m X.pattern ≠ 0 → P X) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i : Fin c => orientedMatrix (randomCollisionLevel f n (centered i) v) (flip i))).prod.trace
        ∂gaussianSample d m) ≤
      ∑ X : SupportedOriginalWickInput f (c*(n+2)), if P X then supportedOriginalWickWeight d m X else 0 := by
  rw [integral_trace_randomCollisionLevel_product_eq_original_words]
  simp_rw [integral_trace_recovered_mixed_sectors _ centered flip hK]
  apply le_trans _ (weighted_partialCentered_patterns_le_supported_property_of_nonzero f
    (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i)))
    (uniformBlockMarks (fun i => if centered i then {none} else ∅))
    (fun ts => recoveredPatternSector ts centered flip) P hP)
  apply Finset.sum_le_sum
  intro word _
  have hw : 0 ≤ ∑ p ∈ (Finset.univ : Finset (TraceOverlapPattern
      (Shapes (fun a => (word a).val)))).filter
        (recoveredPatternSector (fun a => (word a).val) centered flip),
      partiallyCenteredOverlapWeight d m
        (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i)))
        (uniformBlockMarks (fun i => if centered i then {none} else ∅)) p := by
    apply Finset.sum_nonneg
    intro p _
    rw [partiallyCenteredOverlapWeight_eq_actual_surviving_wicks]
    apply Finset.sum_nonneg
    intro W _
    split_ifs
    · exact actualWickLabelFactor_nonneg _ _ _ _
    · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ hw
  rw [← Finset.abs_prod]
  exact le_abs_self _

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

end

/-! ## `collision_norm_trace` -/

section

/-! # Alternating actual collision copies dominate their operator norm moment -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision
open Quantitative HorizontalChainMoments

 def alternatingFlip (r : ℕ) (i : Fin (2*r)) : Bool := decide (i.val % 2 = 1)

 theorem product_alternatingMatrix {d : ℕ} (A : Mat d) (r : ℕ) :
    (List.ofFn (fun i : Fin (2*r) => orientedMatrix A (alternatingFlip r i))).prod =
      (A*A.transpose)^r := by
  rw [List.ofFn_mul',List.prod_flatten,List.map_ofFn]
  have he (i : Fin r) :
      (List.ofFn (fun j : Fin 2 => orientedMatrix A
        (alternatingFlip r ⟨2*i.val+j.val,by omega⟩))).prod = A*A.transpose := by
    simp [List.ofFn_succ,orientedMatrix,alternatingFlip,Nat.add_mod]
  simp only [Function.comp_def,he,List.ofFn_const,List.prod_replicate]

/-- The actual nonsymmetric level is controlled through its genuine CC*
product; no symmetry assumption on either random collision sector is used. -/
theorem integral_randomCollisionLevel_norm_four_le_product {d m n q : ℕ}
    (f : DerivationTree →₀ ℝ) (centered : Bool) (hq : 0 < q) :
    (∫ v : Fin m → Fin d → ℝ, ‖randomCollisionLevel f n centered v‖^(4*q)
      ∂gaussianSample d m) ≤
      (∫ v : Fin m → Fin d → ℝ,
        (List.ofFn (fun i : Fin (2*(2*q)) => orientedMatrix
          (randomCollisionLevel f n centered v) (alternatingFlip (2*q) i))).prod.trace
            ∂gaussianSample d m) := by
  have hp := randomCollisionLevel_isPolyFn (d := d) (m := m) (n := n) f centered
  have hprod (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (randomCollisionLevel f n centered v*(randomCollisionLevel f n centered v).transpose) i j) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ (fun a _ => (hp i a).mul (hp j a))
  simp_rw [product_alternatingMatrix]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun v => pow_nonneg (norm_nonneg _) _))
    (IsPolyFn.trace_pow hprod (2*q)).integrable
    (Filter.Eventually.of_forall (fun v => norm_four_mul_le_trace_mul_transpose _ hq))

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

end

/-! ## `collision_level_moment` -/

section

/-! # Sharp actual fourth moments of both random collision sectors -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision NonnegativeMoments CorePhysical
open MinimalMarkedWick ActualOrientedIntervals
open _root_.EllipsoidFitting.Graph.HorizontalJoin

/-- Both actual random sectors satisfy the required norm fourth moment.
Every native label, original Wick witness, mark and low/high deficit is
included in the proved finite count; no graph moment assumption remains. -/
theorem exists_eventually_actual_random_sector_norm_moments_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ (m D n : ℕ) (γ A : ℝ) (f : DerivationTree →₀ ℝ),
      n+2 ≤ W.cap d → (D : ℝ) ≤ Real.log (d : ℝ) →
      (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 3/4 → Separated f → leadingVariance γ f=1 →
      (∀ t ∈ f.support,Cactus.Proper t) →
      (∀ t ∈ f.support,(Cactus.encode t).toShape.vertexCount ≤ D) →
      finiteCoefficientL1 f ≤ A → ∀ centered : Bool,
      (∫ v, ‖randomCollisionLevel f n centered v‖^(4*sharpenedTraceOrder ε d) ∂gaussianSample d m) ≤
        ((d : ℝ)+1)*(C*(2 : ℝ)^(n+1)*((d : ℝ)^(-1/2 : ℝ)*
          coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) D))^(4*sharpenedTraceOrder ε d) := by
  obtain ⟨C,hC,hcount⟩ := exists_eventually_supported_oriented_sector_graph_noise_bound_at_window ε W
  refine ⟨C,hC,?_⟩
  filter_upwards [hcount,eventually_sharpenedTraceOrder ε] with d hmass ho
  intro m D n γ A f hn hD hcal hγ hγ1 hf hvar hproper hsize hA centered
  have hfn : f.support.Nonempty := by
    by_contra hn
    have hfzero : f=0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hn)
    simp [hfzero,leadingVariance] at hvar
  let fallback : DerivationTree := hfn.choose
  have hDpos : 1 ≤ D := by
    obtain ⟨t,ht⟩ := hfn
    have hs := hsize t ht
    rw [Cactus.encode_vertexCount] at hs
    omega
  have hcost : ∀ t ∈ f.support,t.cost ≤ D/3 := by
    intro t ht
    have hs := hsize t ht
    rw [Cactus.encode_vertexCount] at hs
    omega
  let q := sharpenedTraceOrder ε d
  have hq : 0 < q := ho.2.1
  let Q := 2*q
  let flip : Fin (2*Q) → Bool := alternatingFlip Q
  let centers : Fin (2*Q) → Bool := fun _ => centered
  let marks := fun code : Fin (2*Q) → LiteralIntervalMarkCode (n+1) D => rectangularEndpointMarkFamily (n := n) flip code
  let P : SupportedOriginalWickInput f (2*Q*(n+2)) → Prop := fun X =>
    recoveredPatternSector X.trees centers flip X.pattern ∧
      Disjoint (uniformBlockMarks (fun i => if centers i then {none} else ∅))
        (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) X.witness) ∧
      actualWickLabelFactor X.trees d m X.pattern ≠ 0
  have hstruct (X : SupportedOriginalWickInput f (2*Q*(n+2))) (hX : P X)
      (δ : ℕ) (hδ : dimensionDeficit X.trees X.pattern=(δ : ℤ)) :
      OrientedReferenceMarkedSurvivorProperty (d := d) (δ := δ) (flip := flip) marks X := by
    exact recoveredPatternSector_survivor_property f ho.1 X centers flip hX.1 hX.2.1 hX.2.2 hδ
      (fun i => hsize (X.1 i).val (X.1 i).property)
  have hbound := hmass m n D (D/3) (n+1) γ A f hn hD hDpos (by omega) (by omega)
    hcal hγ hγ1 hf hvar hproper hsize hcost hA fallback flip marks P hstruct
  have hK : 0 < 2*Q*(n+2) := by dsimp only [Q]; positivity
  have hprod := integral_trace_randomCollisionLevel_product_le_supported_mass
    (d := d) (m := m) (n := n) f centers flip hK P (fun X hs hW hlabels => ⟨hs,hW,hlabels⟩)
  have hnorm := integral_randomCollisionLevel_norm_four_le_product
    (d := d) (m := m) (n := n) (q := q) f centered ho.2.1
  have hresult := hnorm.trans (hprod.trans hbound)
  apply hresult.trans
  apply mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) ≤ (d : ℝ)+1)
  exact pow_nonneg (by
    have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    unfold coefficientMomentFactor
    positivity) _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
