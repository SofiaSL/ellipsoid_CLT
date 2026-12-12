import graph.offdiag.gram.target_aligned_sample_unit
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import graph.offdiag.gram.core.path_graph_iso
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.intrinsic.reflected
import graph.offdiag.gram.fresh.intrinsic_incidence

/-!
# Strip source counts

This module collects the following parts, each in its own section:

- `list_stream_resummation`: The actual unbounded list family has the signed resolvent sum
- `strip_unit_weights`: Actual finite-color primitive weights are half the strip aspects
- `strip_source_counts`: Actual clean and dirty original source counts
-/

/-! ## `list_stream_resummation` -/

section

/-! # The actual unbounded list family has the signed resolvent sum

The same original orientation lists used in the independent strip family
are coefficientwise summable: only lists of length at most n can affect
coefficient n. Thus the finite-by-length calculation retains the actual
whole list family, rather than an assumed generating-function identity.
-/

open scoped BigOperators Classical PowerSeries.WithPiTopology
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramOrientationLists_summable (F : PowerSeries ℝ)
    (hF : PowerSeries.constantCoeff F=0) :
    Summable (fun l : List (Equiv.Perm (Fin 2))=>F^l.length):=by
  apply (PowerSeries.WithPiTopology.summable_iff_summable_coeff ℝ).mpr
  intro n
  apply summable_of_hasFiniteSupport
  apply (List.finite_length_le (Equiv.Perm (Fin 2)) n).subset
  intro l hl
  by_contra h
  have hn : n < l.length:=by simpa only [Set.mem_ofPred_eq,not_le] using h
  have hz : PowerSeries.coeff n (F^l.length)=0:=
    PowerSeries.coeff_of_lt_order n ((show (n : ℕ∞) < l.length from by exact_mod_cast hn).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero l.length hF))
  exact hl hz

theorem gramOrientationLists_hasSum (w : ℝ) (T : PowerSeries ℝ)
    (hT : PowerSeries.constantCoeff T=0) :
    HasSum (fun l : List (Equiv.Perm (Fin 2))=>(PowerSeries.C (w/2)*T)^l.length)
      ((1-PowerSeries.C w*T)⁻¹):=by
  let F:=PowerSeries.C (w/2)*T
  have hF : PowerSeries.constantCoeff F=0:=by
    dsimp only [F]
    rw [map_mul,hT,mul_zero]
  have hs:=gramOrientationLists_summable F hF
  let E:=Equiv.sigmaFiberEquiv (List.length : List (Equiv.Perm (Fin 2))→ℕ)
  have ha : HasSum (fun v : Σr : ℕ,GramOrientationWord r=>F^v.2.val.length)
      (∑'l : List (Equiv.Perm (Fin 2)),F^l.length):=by
    exact E.hasSum_iff.mpr hs.hasSum
  have hf : ∀r : ℕ,HasSum (fun u : GramOrientationWord r=>F^u.val.length)
      (∑_u : GramOrientationWord r,F^r):=by
    intro r
    convert hasSum_fintype (fun _u : GramOrientationWord r=>F^r) using 1
    funext u
    rw [u.property]
  have hout:=ha.sigma hf
  have he:=hout.unique (gramOrientationStream_hasSum w T hT)
  exact he ▸ hs.hasSum

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `strip_unit_weights` -/

section

/-! # Actual finite-color primitive weights are half the strip aspects

The genuine clean and dirty readers each retain exactly two orientation
symbols. Their original finite d,m weights, including the clean unequal
coordinate pair, give the precise finite-scale resolvent parameters.
-/

open scoped BigOperators Classical PowerSeries.WithPiTopology
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramActualCleanStripUnitWeight {d m : ℕ} (hd : 1 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4=gramFiniteFeatureScale d*γ/2:=by
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast (by omega : d≠0)
  have h2 : (d.descFactorial 2 : ℝ)=(d : ℝ)*((d : ℝ)-1):=by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.mul_one,Nat.sub_zero,
      Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    ring
  rw [h2,←hcal]
  unfold gramFiniteFeatureScale
  field_simp [hd0]

theorem gramActualDirtyStripUnitWeight {d m : ℕ} (hd : 0 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (m : ℝ)*(d : ℝ)⁻¹^2=γ/2:=by
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast hd.ne'
  rw [←hcal]
  field_simp [hd0]

theorem gramActualCleanStripOrientationStream_hasSum {d m : ℕ} (hd : 1 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    HasSum (fun r : ℕ=>∑_u : GramOrientationWord r,
      (PowerSeries.C ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        (PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2))^r)
      ((1-PowerSeries.C (gramFiniteFeatureScale d*γ)*PowerSeries.X^2*
        (gramIndependentGapWeightSeries d m)^2)⁻¹):=by
  rw [gramActualCleanStripUnitWeight hd hcal]
  exact gramCleanOrientationStream_hasSum d m γ

theorem gramActualDirtyStripOrientationStream_hasSum {d m : ℕ} (hd : 0 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    HasSum (fun r : ℕ=>∑_u : GramOrientationWord r,
      (PowerSeries.C ((m : ℝ)*(d : ℝ)⁻¹^2)*
        (PowerSeries.X*gramLocalTreeWeightSeries d m))^r)
      ((1-PowerSeries.C γ*PowerSeries.X*gramLocalTreeWeightSeries d m)⁻¹):=by
  rw [gramActualDirtyStripUnitWeight hd hcal]
  exact gramDirtyOrientationStream_hasSum d m γ

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `strip_source_counts` -/

section

/-! # Actual clean and dirty original source counts

Counts are read from literal original-edge coverage. Cyclic presentation
and reflection preserve them. A clean stretch adds two covered sources;
a dirty singleton insertion adds one dirty source. No count array is
supplied as part of a strip scheme or reconstruction record.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramIntrinsicDirtyOriginalEdges_card_add_covered {k : ℕ} (p : GramWickPattern k) :
    (gramIntrinsicDirtyOriginalEdges p).card+(gramIntrinsicCoveredEdges p).card=k:=by
  simpa only [gramIntrinsicDirtyOriginalEdges,Finset.card_univ,Fintype.card_fin] using
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (gramIntrinsicCoveredEdges p))

 theorem gramIntrinsicCoveredEdges_card_cyclic {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    (gramIntrinsicCoveredEdges (p.cyclicReindex e)).card=(gramIntrinsicCoveredEdges p).card:=by
  let E : ↥(gramIntrinsicCoveredEdges (p.cyclicReindex e)) ≃ ↥(gramIntrinsicCoveredEdges p):=
    Equiv.subtypeEquiv e (gramIntrinsicCoveredEdges_cyclic_mem p e he)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr E

 theorem gramIntrinsicDirtyOriginalEdges_card_cyclic {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i)) :
    (gramIntrinsicDirtyOriginalEdges (p.cyclicReindex e)).card=(gramIntrinsicDirtyOriginalEdges p).card:=by
  have h:=gramIntrinsicCoveredEdges_card_cyclic p e he
  have hn:=gramIntrinsicDirtyOriginalEdges_card_add_covered (p.cyclicReindex e)
  have ho:=gramIntrinsicDirtyOriginalEdges_card_add_covered p
  omega

 theorem gramIntrinsicCoveredEdges_card_reflected {k : ℕ} (p : GramWickPattern k) :
    (gramIntrinsicCoveredEdges p.reflected).card=(gramIntrinsicCoveredEdges p).card:=by
  let r : Equiv.Perm (Fin k):=⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  let E : ↥(gramIntrinsicCoveredEdges p.reflected) ≃ ↥(gramIntrinsicCoveredEdges p):=
    Equiv.subtypeEquiv r (gramIntrinsicCoveredEdges_reflected_mem p)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr E

 theorem gramIntrinsicDirtyOriginalEdges_card_reflected {k : ℕ} (p : GramWickPattern k) :
    (gramIntrinsicDirtyOriginalEdges p.reflected).card=(gramIntrinsicDirtyOriginalEdges p).card:=by
  have h:=gramIntrinsicCoveredEdges_card_reflected p
  have hn:=gramIntrinsicDirtyOriginalEdges_card_add_covered p.reflected
  have ho:=gramIntrinsicDirtyOriginalEdges_card_add_covered p
  omega

section Clean
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

 theorem gramCorePathDirtyOriginalEdges_card :
    (gramIntrinsicDirtyOriginalEdges (gramCorePathInsertedPattern p W B S A π)).card=
      (gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)).card:=by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    (Nat.card_congr (gramCorePathDirtyEdgeEquiv p W B S A π)).symm

 theorem gramCorePathCoveredEdges_card :
    (gramIntrinsicCoveredEdges (gramCorePathInsertedPattern p W B S A π)).card=
      (gramIntrinsicCoveredEdges (gramMinimalPattern W)).card+2:=by
  have h:=gramCorePathDirtyOriginalEdges_card p W B S A π
  have hn:=gramIntrinsicDirtyOriginalEdges_card_add_covered (gramCorePathInsertedPattern p W B S A π)
  have ho:=gramIntrinsicDirtyOriginalEdges_card_add_covered (gramMinimalPattern W)
  omega
end Clean

section Dirty
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
include hd

noncomputable def gramFreshDirtyCoveredEdgeEquiv :
    ↥(gramIntrinsicCoveredEdges (gramMinimalPattern W)) ≃
      ↥(gramIntrinsicCoveredEdges (gramFreshInsertedPattern p W π)):=by
  apply Equiv.ofBijective (fun e=>
    (⟨e.val.castSucc,(gramFreshCoveredEdge_old_iff p W π e.val).mpr e.property⟩ :
      ↥(gramIntrinsicCoveredEdges (gramFreshInsertedPattern p W π))))
  constructor
  · intro e f h
    exact Subtype.ext (Fin.castSucc_injective (n+1) (congrArg Subtype.val h))
  · intro e
    have hlast : e.val≠Fin.last (n+1):=by
      intro h
      have hn:=(gramFreshCoveredEdge_new_iff p W π).mp (h ▸ e.property)
      exact (Finset.mem_sdiff.mp hd).2 hn
    obtain ⟨j,hj⟩:=Fin.exists_castSucc_eq.mpr hlast
    refine ⟨⟨j,(gramFreshCoveredEdge_old_iff p W π j).mp (hj.symm ▸ e.property)⟩,Subtype.ext hj⟩

 theorem gramFreshDirtyCoveredEdges_card :
    (gramIntrinsicCoveredEdges (gramFreshInsertedPattern p W π)).card=
      (gramIntrinsicCoveredEdges (gramMinimalPattern W)).card:=by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    (Nat.card_congr (gramFreshDirtyCoveredEdgeEquiv p W π hd)).symm

 theorem gramFreshDirtyOriginalEdges_card :
    (gramIntrinsicDirtyOriginalEdges (gramFreshInsertedPattern p W π)).card=
      (gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)).card+1:=by
  have h:=gramFreshDirtyCoveredEdges_card p W π hd
  have hn:=gramIntrinsicDirtyOriginalEdges_card_add_covered (gramFreshInsertedPattern p W π)
  have ho:=gramIntrinsicDirtyOriginalEdges_card_add_covered (gramMinimalPattern W)
  omega
end Dirty

end EllipsoidFitting.Graph.CompressedLiftGram

end
