import graph.offdiag.gram.marked.tagged_trace_kernel
import graph.root.pair_coordinate_sum

/-!
# Tagged

This module collects the following parts, each in its own section:

- `tagged_trace_kernel`: A genuine last-rooted tagged family for strip decoding
- `tagged_labeled_trace_kernel`: Exact all-labeling lift of the actual marked signed moment
-/

/-! ## `tagged_trace_kernel` -/

section

/-! # A genuine last-rooted tagged family for strip decoding

One fixed cyclic equivalence changes the root convention from zero to the
literal last original edge. Its fiber retains the actual S/B attachment
tag and endpoint side. No rotation address is added to a strip record.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 abbrev GramActualTaggedLastRootConfiguration (n : ℕ) :=
  ΣA : GramMinimalConfiguration (n+1),
    {z : GramIntrinsicTaggedCorePort A.1 // (gramIntrinsicTaggedCorePort_original z).1=Fin.last n}

 noncomputable instance gramActualTaggedLastRootPortFiberFintype (n : ℕ)
    (A : GramMinimalConfiguration (n+1)) :
    Fintype {z : GramIntrinsicTaggedCorePort A.1 //
      (gramIntrinsicTaggedCorePort_original z).1=Fin.last n}:=Fintype.ofFinite _

 noncomputable instance gramActualTaggedLastRootConfigurationFintype (n : ℕ) :
    Fintype (GramActualTaggedLastRootConfiguration n):=
  inferInstanceAs (Fintype (ΣA : GramMinimalConfiguration (n+1),
    {z : GramIntrinsicTaggedCorePort A.1 // (gramIntrinsicTaggedCorePort_original z).1=Fin.last n}))

 noncomputable def gramActualTaggedLastRootEquiv (n : ℕ) :
    GramActualTaggedLastRootConfiguration n ≃ GramActualTaggedRootConfiguration (n+1) :=
  Equiv.sigmaCongr (gramMinimalRotate (Fin.last n)) (fun A=>by
    let e:=finCycle (Fin.last n)
    let E:=gramIntrinsicTaggedCorePortCyclicEquiv A.1 A.2.val e (finCycle_nextIndex (Fin.last n))
    exact Equiv.subtypeEquiv E.symm (fun z=>by
      have he:=congrArg Prod.fst
        (gramIntrinsicTaggedCorePortCyclicEquiv_original A.1 A.2.val e
          (finCycle_nextIndex (Fin.last n)) (E.symm z))
      change (gramIntrinsicTaggedCorePort_original (E (E.symm z))).1=
        e (gramIntrinsicTaggedCorePort_original (E.symm z)).1 at he
      rw [Equiv.apply_symm_apply] at he
      have hzero : e (0 : Fin (n+1))=Fin.last n:=by simp only [e,finCycle_apply,zero_add]
      constructor
      · intro hz
        apply e.injective
        exact he.symm.trans (hz.trans hzero.symm)
      · intro hz
        exact he.trans ((congrArg e hz).trans hzero)))

 theorem gramActualTaggedLastRoot_sum (n : ℕ) (w : GramMinimalConfiguration (n+1) → ℝ)
    (hw : ∀(A : GramMinimalConfiguration (n+1)) (s : Fin (n+1)),w (gramMinimalRotate s A)=w A) :
    (∑X : GramActualTaggedLastRootConfiguration n,w X.1)=
      ∑X : GramActualTaggedRootConfiguration (n+1),w X.1 := by
  calc
    _=∑X : GramActualTaggedLastRootConfiguration n,w (gramMinimalRotate (Fin.last n) X.1):=by
      apply Finset.sum_congr rfl
      intro X _
      exact (hw X.1 (Fin.last n)).symm
    _=_:=(gramActualTaggedLastRootEquiv n).sum_comp
      (fun X : GramActualTaggedRootConfiguration (n+1)=>w X.1)

 theorem gramActualMarkedLowPolynomialMoment_eq_last_tagged_core_kernels (d m D : ℕ) (p : ℝ[X]) :
    gramActualMarkedLowPolynomialMoment d m D p=
      ∑r∈Finset.range p.natDegree,∑X : GramActualTaggedLastRootConfiguration r,
        gramActualMarkedCoreKernelWeight (r+1) d m (gramLowDefectMultiplier D) p X.1/
          (Nat.card (GramIntrinsicTaggedCorePort X.1.1) : ℝ) := by
  rw [gramActualMarkedLowPolynomialMoment_eq_tagged_core_kernels]
  apply Finset.sum_congr rfl
  intro r _
  symm
  apply gramActualTaggedLastRoot_sum r
    (fun A : GramMinimalConfiguration (r+1)=>
      gramActualMarkedCoreKernelWeight (r+1) d m (gramLowDefectMultiplier D) p A/
        (Nat.card (GramIntrinsicTaggedCorePort A.1) : ℝ))
  intro A s
  rw [gramActualMarkedCoreKernelWeight_rotate,gramIntrinsicTaggedCorePort_card_rotate]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `tagged_labeled_trace_kernel` -/

section

/-! # Exact all-labeling lift of the actual marked signed moment

Every actual last-rooted tagged word carries every bijection of its
actual tag set with label zero at the surviving root. The factorial
multiplicity is divided out exactly before any strip resummation.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 abbrev GramActualLabeledLastRootConfiguration (n : ℕ) :=
  ΣX : GramActualTaggedLastRootConfiguration n,
    RootFixedFiniteLabels (GramIntrinsicTaggedCorePort X.1.1) X.2.val

 noncomputable instance gramActualLabeledLastRootConfigurationFintype (n : ℕ) :
    Fintype (GramActualLabeledLastRootConfiguration n):=
  inferInstanceAs (Fintype (ΣX : GramActualTaggedLastRootConfiguration n,
    RootFixedFiniteLabels (GramIntrinsicTaggedCorePort X.1.1) X.2.val))

 theorem gramActualLastTagged_sum_eq_labeled_sum (n : ℕ)
    (w : GramActualTaggedLastRootConfiguration n → ℝ) :
    (∑X : GramActualTaggedLastRootConfiguration n,w X)=
      ∑Y : GramActualLabeledLastRootConfiguration n,
        w Y.1/((Nat.card (GramIntrinsicTaggedCorePort Y.1.1.1)-1).factorial : ℝ) := by
  conv_rhs => rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro X _
  exact (rootFixedFiniteLabels_weighted_average X.2.val (w X)).symm

 theorem gramActualMarkedLowPolynomialMoment_eq_labeled_last_core_kernels
    (d m D : ℕ) (p : ℝ[X]) :
    gramActualMarkedLowPolynomialMoment d m D p=
      ∑r∈Finset.range p.natDegree,∑Y : GramActualLabeledLastRootConfiguration r,
        (gramActualMarkedCoreKernelWeight (r+1) d m (gramLowDefectMultiplier D) p Y.1.1/
          (Nat.card (GramIntrinsicTaggedCorePort Y.1.1.1) : ℝ))/
            ((Nat.card (GramIntrinsicTaggedCorePort Y.1.1.1)-1).factorial : ℝ) := by
  rw [gramActualMarkedLowPolynomialMoment_eq_last_tagged_core_kernels]
  apply Finset.sum_congr rfl
  intro r _
  exact gramActualLastTagged_sum_eq_labeled_sum r
    (fun X=>gramActualMarkedCoreKernelWeight (r+1) d m (gramLowDefectMultiplier D) p X.1/
      (Nat.card (GramIntrinsicTaggedCorePort X.1.1) : ℝ))

end EllipsoidFitting.Graph.CompressedLiftGram

end
