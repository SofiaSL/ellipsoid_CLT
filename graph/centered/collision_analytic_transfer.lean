import graph.centered.copy_identification_loss
import graph.dimension_deficit
import graph.semicircle.convolution_moment_transfer
import graph.semicircle.coarse_moment_transfer
import graph.semicircle.window
import graph.matrix_polynomial_insertion

/-!
# Collision analytic transfer

This module collects the following parts, each in its own section:

- `backtrack_identification_loss`: Actual dimension loss for fully backtracked residual copies
- `collision_analytic_transfer`: Final analytic transfer of the actual collision and coarse moments
-/

/-! ## `backtrack_identification_loss` -/

section

/-!
# Actual dimension loss for fully backtracked residual copies

The hypotheses here are geometric properties of diagonal full-backtrack
records: every local vertex has a representative in one original block of
its copy, and the copies share the trace-root circle. They do not assert a
moment estimate or a charged-deficit conclusion. Actual original-slot mates
then turn the exact no-isolated-copy condition into square-label loss.

This handles the pure full-backtracking sector. It does not cover arbitrary
local-collision pieces or replace their compensated expansion.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance backtrackSquareClassFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance backtrackCircleClassFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- Full backtracking collapses every row in a copy to one representative
original block. The representative remains injective by the actual pattern. -/
theorem centered_backtrack_square_identification_loss
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    {C : Type*} [Fintype C] (copy : Fin k → C) (rep : C → Fin k)
    (hrep : ∀ a : SquareOccurrence τ,
      ∃ b : Fin (τ (rep (copy a.1))).squares,
        Quotient.mk p.square ⟨rep (copy a.1), b⟩ = Quotient.mk p.square a)
    (W : OverlapWickWitness p)
    (hcenter : centeredWickCopyCoefficient copy W ≠ 0) :
    (Fintype.card C : ℤ) + 2 * (Nat.card (Quotient p.square) : ℤ) ≤
      2 * (∑ c : C, (τ (rep c)).squares : ℕ) := by
  classical
  let I := Σ c : C, Fin (τ (rep c)).squares
  let classOf : I → Quotient p.square :=
    fun a => Quotient.mk p.square ⟨rep a.1, a.2⟩
  have hinj : ∀ a b : I,
      a.1 = b.1 → classOf a = classOf b → a = b := by
    rintro ⟨c, a⟩ ⟨c', b⟩ hcc hab
    change c = c' at hcc
    subst c'
    have hr := p.square_injective (rep c) a b (Quotient.exact hab)
    subst b
    rfl
  have hsurj : Function.Surjective classOf := by
    intro q
    refine Quotient.inductionOn q ?_
    intro a
    obtain ⟨b, hb⟩ := hrep a
    exact ⟨⟨copy a.1, b⟩, hb⟩
  have hcross : ∀ c : C, ∃ a b : I,
      a.1 = c ∧ b.1 ≠ c ∧ classOf a = classOf b := by
    intro c
    obtain ⟨s, hs, hm⟩ :=
      crossing_slot_of_centeredWickCopyCoefficient_ne_zero copy W hcenter c
    obtain ⟨a, ha⟩ := hrep ⟨s.1.1, s.1.2.1⟩
    obtain ⟨b, hb⟩ := hrep ⟨(W.mate s).1.1, (W.mate s).1.2.1⟩
    refine ⟨⟨copy s.1.1, a⟩, ⟨copy (W.mate s).1.1, b⟩, hs, hm, ?_⟩
    exact ha.trans ((W.mate_square_class s).symm.trans hb.symm)
  have hc := card_copies_le_twice_vertex_identification_loss_int
    (fun a : I => a.1) classOf hinj hsurj hcross
  have hc' : (Fintype.card C : ℤ) ≤
      2 * ((∑ c : C, (τ (rep c)).squares : ℕ) -
        (Nat.card (Quotient p.square) : ℤ)) := by
    simpa only [I, Fintype.card_sigma, Fintype.card_fin,
      Nat.card_eq_fintype_card] using hc
  omega

/-- All nonroot circle classes can be represented by a nonleft circle of one
representative block. The root is counted once, rather than once per copy. -/
theorem backtrack_circle_class_card_le
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    {C : Type*} [Fintype C] (rep : C → Fin k)
    (root : Quotient p.circle)
    (hroot : ∀ c : C,
      Quotient.mk p.circle ⟨rep c, (τ (rep c)).left⟩ = root)
    (hcover : ∀ q : Quotient p.circle, ∃ c : C, ∃ e : Fin (τ (rep c)).circles,
      Quotient.mk p.circle ⟨rep c, e⟩ = q) :
    Nat.card (Quotient p.circle) ≤
      1 + ∑ c : C, ((τ (rep c)).circles - 1) := by
  classical
  let other : C → Finset (Quotient p.circle) := fun c =>
    ((Finset.univ : Finset (Fin (τ (rep c)).circles)).erase
      (τ (rep c)).left).image (fun e => Quotient.mk p.circle ⟨rep c, e⟩)
  have hsub : (Finset.univ : Finset (Quotient p.circle)) ⊆
      {root} ∪ Finset.univ.biUnion other := by
    intro q _
    obtain ⟨c, e, he⟩ := hcover q
    by_cases hel : e = (τ (rep c)).left
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_singleton.mpr
      exact he.symm.trans (by simpa only [hel] using hroot c)
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_biUnion.mpr
      refine ⟨c, Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_erase.mpr
        ⟨hel, Finset.mem_univ _⟩, he⟩
  calc
    Nat.card (Quotient p.circle) =
        (Finset.univ : Finset (Quotient p.circle)).card := by
      rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ ({root} ∪ Finset.univ.biUnion other).card := Finset.card_le_card hsub
    _ ≤ ({root} : Finset (Quotient p.circle)).card +
        (Finset.univ.biUnion other).card := Finset.card_union_le _ _
    _ ≤ 1 + ∑ c : C, (other c).card := by
      simpa only [Finset.card_singleton] using
        Nat.add_le_add_left (Finset.card_biUnion_le
          (s := (Finset.univ : Finset C)) (t := other)) 1
    _ ≤ 1 + ∑ c : C, ((τ (rep c)).circles - 1) := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro c _
      calc
        (other c).card ≤
            ((Finset.univ : Finset (Fin (τ (rep c)).circles)).erase
              (τ (rep c)).left).card := Finset.card_image_le
        _ = (τ (rep c)).circles - 1 := by simp

/-- Actual pure-backtracking diagrams with no isolated residual copy have
at least one full integer deficit per copy. In a `2q`-copy trace this is
stronger than the required deficit `q`.

`hcost`, `hrepSquare`, `hrepCircle`, and `hroot` are the exact vertex data of
full backtracking; deriving them from a compensated residual expansion is a
separate task. No statement is made for a general nonbacktracking collision. -/
theorem centered_backtrack_dimensionDeficit_ge_copies
    {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    {C : Type*} [Fintype C] (copy : Fin k → C) (rep : C → Fin k)
    (hcost : (∑ i : Fin k, (ts i).cost) = 2 * ∑ c : C, (ts (rep c)).cost)
    (hrepSquare : ∀ a : SquareOccurrence (fun i => (Cactus.encode (ts i)).toShape),
      ∃ b : Fin ((Cactus.encode (ts (rep (copy a.1)))).toShape).squares,
        Quotient.mk p.square ⟨rep (copy a.1), b⟩ = Quotient.mk p.square a)
    (hrepCircle : ∀ a : CircleOccurrence (fun i => (Cactus.encode (ts i)).toShape),
      ∃ e : Fin ((Cactus.encode (ts (rep (copy a.1)))).toShape).circles,
        Quotient.mk p.circle ⟨rep (copy a.1), e⟩ = Quotient.mk p.circle a)
    (root : Quotient p.circle)
    (hroot : ∀ c : C,
      Quotient.mk p.circle
        ⟨rep c, ((Cactus.encode (ts (rep c))).toShape).left⟩ = root)
    (W : OverlapWickWitness p)
    (hcenter : centeredWickCopyCoefficient copy W ≠ 0) :
    (Fintype.card C : ℤ) ≤ dimensionDeficit ts p := by
  have hs := centered_backtrack_square_identification_loss p copy rep hrepSquare W hcenter
  simp only [FramedShape.toShape_squares, Cactus.encode_squares] at hs
  have hc := backtrack_circle_class_card_le p rep root hroot (by
    intro q
    refine Quotient.inductionOn q ?_
    intro a
    obtain ⟨e, he⟩ := hrepCircle a
    exact ⟨copy a.1, e, he⟩)
  simp only [Cactus.encode_circles,
    Nat.add_sub_cancel, ← Finset.mul_sum] at hc
  have hc' : (Nat.card (Quotient p.circle) : ℤ) ≤
      1 + 2 * (∑ c : C, (ts (rep c)).cost : ℕ) := by exact_mod_cast hc
  unfold dimensionDeficit
  rw [hcost]
  push_cast at hs hc' ⊢
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `collision_analytic_transfer` -/

section

/-! # Final analytic transfer of the actual collision and coarse moments -/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion HorizontalJoin

/-- The three actual compensated sectors contribute the sum of their
operator norm moment radii. -/
theorem semicircleCollision_norm_moment_of_sector_bounds {d m p s : ℕ}
    (f : DerivationTree →₀ ℝ) (hp : 0 < p) (hs : 0 < s)
    {R : ℝ} (hR : 0 < R)
    (hI : ∀ r : Fin 3, Integrable (fun v : Fin m → Fin d → ℝ =>
      ‖compensatedCollisionSector f s r v‖^p) (gaussianSample d m))
    (hM : ∀ r : Fin 3,
      (∫ v : Fin m → Fin d → ℝ, ‖compensatedCollisionSector f s r v‖^p
        ∂gaussianSample d m) ≤ ((d : ℝ)+1)*R^p) :
    (∫ v : Fin m → Fin d → ℝ, ‖semicircleCollision f s v‖^p
      ∂gaussianSample d m) ≤ ((d : ℝ)+1)*(3*R)^p := by
  have hb := integral_norm_sum_pow_le_of_radii (Finset.univ : Finset (Fin 3))
    (compensatedCollisionSector f s) (fun _ => R) hp (fun _ _ => hR)
    (fun r _ => hI r) (fun r _ => hM r)
  simpa only [sum_compensatedCollisionSector f hs, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using hb

/-- Actual collision fourth moments and actual prefix fourth moments
transfer through the complete convolution and its deterministic bias. -/
theorem centeredSemicircle_trace_moment_of_small_noise_bounds {d m q j : ℕ}
    (f : DerivationTree →₀ ℝ) (hq : 0 < q) (hj : 0 < j)
    {ζ C : ℝ} (hζ : 0 < ζ) (hC : 0 < C)
    (hdim : (d : ℝ)+1 ≤ (2 : ℝ)^(2*q))
    (hbias : QFBound (semicircleBias d m f j) (20*(2 : ℝ)^j*ζ))
    (hprefix : ∀ n : ℕ, n ≤ j →
      (∫ v, ‖aeval (evaluate v f) (varianceChebyshev 1 n)‖^(4*q)
        ∂gaussianSample d m) ≤ ((d : ℝ)+1)*((n+1 : ℕ) : ℝ)^(4*q))
    (hcollision : ∀ s ∈ Finset.Ico 1 j,
      (∫ v, ‖semicircleCollision f s v‖^(4*q) ∂gaussianSample d m) ≤
        ((d : ℝ)+1)*(C*ζ*(2 : ℝ)^s)^(4*q)) :
    (∫ v, (centeredSemicircleError f j v^(2*q)).trace ∂gaussianSample d m) ≤
      (d : ℝ)*((16*C+80)*(2 : ℝ)^j*ζ)^(2*q) := by
  have hm := semicircleError_trace_moment_of_collision_bounds f hq hj
    (mul_pos hC hζ) hdim hprefix hcollision
  have hb := centeredSemicircle_trace_moment_of_uncentered f j hq
    (by positivity : 0 ≤ 4*(C*ζ)*(2 : ℝ)^j) (by positivity : 0 ≤ 20*(2 : ℝ)^j*ζ)
    hdim hbias hm
  convert hb using 1
  congr 1
  congr 1
  ring

/-- In the large noise regime the two actual coarse moments suffice.
The universal radius includes the already proved actual bias constant. -/
theorem centeredSemicircle_trace_moment_of_large_noise_bounds {d m q j : ℕ}
    (f : DerivationTree →₀ ℝ) (hq : 0 < q) {ζ : ℝ} (hζ : 0 < ζ)
    (hdim : (d : ℝ)+1 ≤ (2 : ℝ)^(2*q))
    (hbias : QFBound (semicircleBias d m f j) (20*(2 : ℝ)^j*ζ))
    (hP : (∫ v, ‖aeval (evaluate v f) (varianceChebyshev 1 j)‖^(2*q)
      ∂gaussianSample d m) ≤ ((d : ℝ)+1)*ζ^(2*q))
    (hH : (∫ v, ‖evaluateFramed v (properHorizontalChain f j)‖^(2*q)
      ∂gaussianSample d m) ≤ ((d : ℝ)+1)*ζ^(2*q)) :
    (∫ v, (centeredSemicircleError f j v^(2*q)).trace ∂gaussianSample d m) ≤
      (d : ℝ)*(96*(2 : ℝ)^j*ζ)^(2*q) := by
  have hn := semicircleError_norm_moment_of_polynomial_chain f hq hζ hP hH
  have ht := semicircleError_trace_moment_of_norm_radius f (by positivity : 0 ≤ 2*ζ) hdim hn
  have hb := centeredSemicircle_trace_moment_of_uncentered f j hq
    (by positivity : 0 ≤ 2*(2*ζ)) (by positivity : 0 ≤ 20*(2 : ℝ)^j*ζ) hdim hbias ht
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  apply pow_le_pow_left₀ (by positivity)
  have hj : (1 : ℝ) ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  have hz := mul_le_mul_of_nonneg_right hj hζ.le
  nlinarith

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
