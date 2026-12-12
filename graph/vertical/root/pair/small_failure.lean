import graph.vertical.root.pair.outer.transfer_original_record
import graph.vertical.root.pair.singleton.row_exclusion
import graph.vertical.root.pair.raw.combination_probability
import graph.middle.tail_comparison

/-!
# Small failure

This module collects the following parts, each in its own section:

- `paired_copy_component_bound`: Literal two-port copy pairs occupy a complete outer component
- `zero_sector_core_gap`: The genuine full-pair sector gap after singleton reductions
- `small_failure`: The genuine root-pair norm moment and its original radius leave a smaller failure budget once the dimension is large. No new graph or coefficient budget is introduced.
-/

/-! ## `paired_copy_component_bound` -/

section

/-! # Literal two-port copy pairs occupy a complete outer component

An actual two-port matching permutation exhausts both ports of its partner
copy by involutivity. Its computed copy component is consequently exactly
the two original copies. A finite family of such copies has at most twice
the number of genuine outer-copy components; no free action is required.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.OuterTransfer
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick.RootSkeleton
variable {B : Type} [Fintype B]
noncomputable local instance pairedCopyComponentsFintype (M : PlainMatching (B×Fin 2)) :
    Fintype (Quotient (outerCopySetoid M)):=Fintype.ofFinite _

 omit [Fintype B] in
 theorem outerCopy_paired_component_cover (M : PlainMatching (B×Fin 2))
    (b g : B) (_hgb : g≠b) (π : Equiv.Perm (Fin 2))
    (hp : ∀u,M.val (b,u)=(g,π u)) (x : B)
    (hx : (outerCopySetoid M).r x b) : x=b ∨ x=g := by
  have hr (v : Fin 2) : M.val (g,v)=(b,π.symm v):=by
    have h:=congrArg M.val (hp (π.symm v))
    rw [M.property.1,π.apply_symm_apply] at h
    exact h.symm
  have hclosed (r : B×Fin 2) (h : r.1=b ∨ r.1=g) : (M.val r).1=b ∨ (M.val r).1=g:=by
    rcases r with ⟨a,u⟩
    rcases h with h|h
    · change a=b at h
      subst a
      rw [hp]
      exact Or.inr rfl
    · change a=g at h
      subst a
      rw [hr]
      exact Or.inl rfl
  have hle : outerCopySetoid M≤ Setoid.ker (fun a : B=>a=b ∨ a=g):=by
    apply Setoid.eqvGen_le
    intro a c h
    cases h with
    | mate r=>
      apply propext
      constructor
      · intro h
        have hh:=hclosed (M.val r) h
        rw [M.property.1] at hh
        exact hh
      · exact hclosed r
  exact (Iff.of_eq (hle hx)).mpr (Or.inl rfl)

 theorem pairedCopies_card_le_two_mul_outerComponents (M : PlainMatching (B×Fin 2))
    (G : Finset B)
    (hp : ∀b∈G,∃g : B,g≠b ∧∃π : Equiv.Perm (Fin 2),∀u,M.val (b,u)=(g,π u)) :
    G.card≤2*Nat.card (Quotient (outerCopySetoid M)) := by
  let F:=Quotient.mk (outerCopySetoid M)
  have hpoint (K : Quotient (outerCopySetoid M)) : (G.filter (fun b=>F b=K)).card≤2:=by
    by_cases he : (G.filter (fun b=>F b=K)).Nonempty
    · obtain ⟨b,hb⟩:=he
      obtain ⟨g,hgb,π,hπ⟩:=hp b (Finset.mem_filter.mp hb).1
      have hs : G.filter (fun b=>F b=K)⊆({b,g} : Finset B):=by
        intro x hx
        have hrel : (outerCopySetoid M).r x b:=Quotient.exact
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hb).2.symm)
        have hcases:=outerCopy_paired_component_cover M b g hgb π hπ x hrel
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hcases
      have h:=Finset.card_le_card hs
      rw [Finset.card_pair hgb.symm] at h
      exact h
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
      omega
  have hs:=Finset.sum_le_sum (fun K (_ : K∈(Finset.univ : Finset (Quotient (outerCopySetoid M))))=>hpoint K)
  have hG:=Finset.sum_card_fiberwise_eq_card_filter G
    (Finset.univ : Finset (Quotient (outerCopySetoid M))) F
  simp only [Finset.mem_univ,Finset.filter_true] at hG
  rw [hG] at hs
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card,mul_comm] using hs

end EllipsoidFitting.Graph.VerticalRootPairGramWick.OuterTransfer

end

/-! ## `zero_sector_core_gap` -/

section

/-! # The genuine full-pair sector gap after singleton reductions

With literal singleton sample rows and singleton Gram-circle supports
removed, all source circles in sector zero have another physical mate.
The exact continuation ledger then proves a trace-order gap directly.
No weighted source Euler estimate is supplied as a premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof OuterTransfer
variable {q d m : ℕ}

 theorem zero_sector_core_deficit_ge_traceOrder_add_one
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 3) (l : Fin (2*q) → ℕ)
    (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
    (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
    (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
    (i j : Fin (2*q) → Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))
    (hτ : ∀ b, ProperHorizontalShape (τ b))
    (hrows : ∀ b (r : Fin (τ b).squares), 0 < ∑ c : Fin ((τ b).interior+2), (τ b).edge r c)
    (hij : ∀ b, i b ≠ j b) (hD : ∀ b e, (D b e).1 ≠ (D b e).2)
    (hk : ∀ b, k b=0)
    (hRow : ∀ b (r : Fin (l b)), ¬ GeneratedFreeSingleton τ k l W.val b r)
    (hGram : ∀ g : GramCircles l,
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
        (Quotient.mk _ (Sum.inr (Sum.inr g)))).card ≠ 1) :
    (q : ℤ)+1 ≤ generatedClassDeficit τ k l nextIndex W.val := by
  have hr := generatedSingletonRows_eq_empty_of_no_free_singleton τ k l S C A D i j W hrows hij hD hRow
  have hc := pretraceSingletonCircles_eq_empty_of_zero_sectors τ k l S C A D i j W hτ hGram hk
  have he := generatedPretraceDeficit_continuation_identity τ k l W.val hτ
  simp only [hr,hc,Finset.card_empty,Fintype.card_fin] at he
  push_cast at he
  have hpre : (q : ℤ)+1 ≤ generatedPretraceDeficit τ k l W.val := by omega
  rw [generatedClassDeficit_pretrace_merge]
  have hm : (0 : ℤ) ≤ (actualTraceMergeLoss τ k l nextIndex W.val : ℤ) := Int.natCast_nonneg _
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `small_failure` -/

section

/-! The genuine root-pair norm moment and its original radius leave a
smaller failure budget once the dimension is large. No new graph or
coefficient budget is introduced. -/
open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalSourceMoments
open OriginalEstimatesProof Quantitative

end EllipsoidFitting.Graph.HorizontalSourceMoments

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open ProperRecursion OriginalEstimatesProof Quantitative FixedSourceWalk

theorem eventually_rawRootPairCombination_failure_le_one_thirtytwo (ε k : ℝ) (hk : 0  ≤  k) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      (H∈horizontalSpace ∧ (∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv) ∧ finiteCoefficientL1 H  ≤  A) → 0  ≤  A →
      (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ) →
      M  ≤  MPInverse.mpLongInverseCap k d N →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | ¬QFBound (rawRootPairCombination H γ M v)
        ((4*rawRootPairGaussianTraceRadius)*rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A)}  ≤ 
          ENNReal.ofReal (1/(32*(d : ℝ)^2)) := by
  filter_upwards [eventually_rawRootPairCombination_norm_moment ε k hk,
    MiddleTailSourceVariance.eventually_source_Markov_ratio32 ε,
    eventually_sharpenedTraceOrder ε]
    with d hs hr hq H N Dv M A hH hA hbudget hM m γ hm hcal hγ hγ1
  have hnoise : 0  ≤  rawRootPairOriginalNoise d (sharpenedTraceOrder ε d) N Dv A := by
    unfold rawRootPairOriginalNoise
    apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    exact coefficientMomentFactor_nonneg (by unfold rawCoefficientBudget;positivity) _
  have hp:=HorizontalSourceMoments.qfBound_failure_le_quarter_moment_radius
    (fun v : Fin m→ Fin d→ℝ=>rawRootPairCombination H γ M v)
    (rawRootPairCombination_isPolyFn H γ M) (rawRootPairCombination_isSymm H γ M)
    (show 0 < 2*sharpenedTraceOrder ε d by have hh:=hq.2.1;omega)
    (mul_nonneg rawRootPairGaussianTraceRadius_pos.le hnoise)
    (hs H N Dv M A hH hA hbudget hM m γ hm hcal hγ hγ1)
  simpa only [mul_assoc] using hp.trans (ENNReal.ofReal_le_ofReal hr)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end
