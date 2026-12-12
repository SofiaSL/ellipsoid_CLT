import graph.offdiag.gram.pairing_fiber_uniqueness
import graph.offdiag.gram.wick.branching_capacity
import graph.offdiag.gram.minimal
import graph.offdiag.gram.zero.deficit
import Mathlib.Data.Nat.Factorial.Cast
import graph.offdiag.gram.active_sample_support

/-!
# Deficit minimal

This module collects the following parts, each in its own section:

- `deficit_pairing_uniqueness`: The actual zero-deficit Gram pattern has no Wick matching entropy
- `deficit_class_colors`: Exact zero-defect coordinate colors are independent unequal pairs
- `deficit_minimal`: Zero-deficit actual Gram patterns are already generated minima
-/

/-! ## `deficit_pairing_uniqueness` -/

section

/-! # The actual zero-deficit Gram pattern has no Wick matching entropy

The proved global branching capacity is zero at genuine zero deficit.
Thus each nonempty literal sample-coordinate fiber has exactly its forced
pair, and any two admissible original colored Wick involutions coincide.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance zeroPairingQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

/-- No sample-coordinate factor fiber has more than its first pair when
 the genuine Gram dimension deficit vanishes. -/
theorem gram_factorFiber_card_le_two_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (S : Quotient p.sample) (C : Quotient p.coordinate) :
    Nat.card (GramCoordinateSampleFactorFiber p S C)≤2 := by
  have hcap := gram_slot_fiber_branching_capacity_le_deficit p W hk
  rw [hz] at hcap
  have hS := Finset.single_le_sum
    (f := fun S : Quotient p.sample => ∑ C : Quotient p.coordinate,
      (Nat.card {x : GramWickSlot k // gramPatternCoordinate p x.1=(S,C)}-2))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ S)
  have hC := Finset.single_le_sum
    (f := fun C : Quotient p.coordinate =>
      (Nat.card {x : GramWickSlot k // gramPatternCoordinate p x.1=(S,C)}-2))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ C)
  have hslot : Nat.card {x : GramWickSlot k // gramPatternCoordinate p x.1=(S,C)}≤2 := by
    simp only [Int.toNat_zero,mul_zero] at hcap
    omega
  rw [Nat.card_congr (gramCoordinateSampleSlotFiberEquiv p S C)] at hslot
  exact hslot

/-- Empty and two-member fibers are the only possibilities; actual
existence of a Wick pairing supplies their even cardinality. -/
theorem gram_factorFiber_card_eq_zero_or_two_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (S : Quotient p.sample) (C : Quotient p.coordinate) :
    Nat.card (GramCoordinateSampleFactorFiber p S C)=0 ∨
      Nat.card (GramCoordinateSampleFactorFiber p S C)=2 := by
  have hle := gram_factorFiber_card_le_two_of_zero_deficit p W hk hz S C
  obtain ⟨n,hn⟩ := gramCoordinateSampleFactor_even p W S C
  omega

/-- Each actual coordinate block is two-regular on its active sample
classes, with loops counted twice by the original incidence definition. -/
theorem gramSampleDegree_eq_zero_or_two_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (S : Quotient p.sample) (C : Quotient p.coordinate) :
    gramSampleDegree p (coordinateEdgeSupport p C) S=0 ∨
      gramSampleDegree p (coordinateEdgeSupport p C) S=2 := by
  have h := gram_factorFiber_card_eq_zero_or_two_of_zero_deficit p W hk hz S C
  simpa only [gramCoordinateSampleFactor_card] using h

theorem gramSampleDegree_eq_two_of_zero_deficit_of_pos {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) (S : Quotient p.sample) (C : Quotient p.coordinate)
    (hpos : 0< gramSampleDegree p (coordinateEdgeSupport p C) S) :
    gramSampleDegree p (coordinateEdgeSupport p C) S=2 := by
  rcases gramSampleDegree_eq_zero_or_two_of_zero_deficit p W hk hz S C with h|h
  · omega
  · exact h

theorem gramPatternPairing_subsingleton_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    Subsingleton (GramPatternPairing p) := by
  refine ⟨?_⟩
  intro W V
  exact @Subsingleton.elim _
    (gramPatternPairing_subsingleton_of_factorFiber_card_le_two p
      (gram_factorFiber_card_le_two_of_zero_deficit p W hk hz)) W V

theorem gramPatternPairing_card_le_one_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    Nat.card (GramPatternPairing p)≤1 :=
  Finite.card_le_one_iff_subsingleton.mpr
    (gramPatternPairing_subsingleton_of_zero_deficit p hk hz)

/-- Once an actual zero-deficit Wick configuration exists, the matching
multiplicity on that fixed full pattern is exactly one. -/
theorem gramPatternPairing_card_eq_one_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (hz : gramDimensionDeficit p=0) : Nat.card (GramPatternPairing p)=1 := by
  have hle := gramPatternPairing_card_le_one_of_zero_deficit p hk hz
  have hpos : 0< Nat.card (GramPatternPairing p) := Finite.card_pos_iff.mpr ⟨W⟩
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `deficit_class_colors` -/

section

/-! # Exact zero-defect coordinate colors are independent unequal pairs

The actual non-tree anchor bijection lists all coordinate classes. The
proved twin-capacity theorem says every original edge sees precisely one
pair from this list, possibly in reversed order. Arbitrary coalescence
between different pairs is allowed throughout.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNonTreeEdges {k : ℕ} (p : GramWickPattern k) :=
  {e : Fin k // e∉gramDiscoveryTreeEdges p}

noncomputable def gramZeroCoordinateBlockEquiv {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hz : gramDimensionDeficit p=0) :
    Quotient p.coordinate ≃ GramNonTreeEdges p × Fin 2 :=
  (gramZeroDeficitAnchorEquiv p W hk hz).trans (gramNonTreeCoordinateOccurrenceEquiv p)

theorem gramZeroCoordinateBlockEquiv_mk {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hz : gramDimensionDeficit p=0) (e : GramNonTreeEdges p) (u : Fin 2) :
    gramZeroCoordinateBlockEquiv p W hk hz (Quotient.mk p.coordinate (e.val,u))=(e,u) := by
  change gramNonTreeCoordinateOccurrenceEquiv p
    (gramNonTreeCoordinateAnchor p W (Quotient.mk p.coordinate (e.val,u)))=(e,u)
  rw [gramNonTreeCoordinateAnchor_class_right_inverse_of_zero_deficit p W hk hz
    (⟨(e.val,u),e.property⟩ : GramNonTreeCoordinateOccurrence p)]
  rfl

def gramClassColorsToPairs {k d : ℕ} {p : GramWickPattern k}
    (L : GramCoordinateClassLabels p d) : GramNonTreeEdges p → (Fin 2 ↪ Fin d) :=
  fun e => ⟨fun u => L.val (Quotient.mk p.coordinate (e.val,u)),by
    intro u v huv
    fin_cases u <;> fin_cases v
    · rfl
    · exact False.elim (L.property e.val huv)
    · exact False.elim (L.property e.val huv.symm)
    · rfl⟩

noncomputable def gramPairColorsToClasses {k d : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hz : gramDimensionDeficit p=0)
    (F : GramNonTreeEdges p → (Fin 2 ↪ Fin d)) : GramCoordinateClassLabels p d := by
  let E := gramZeroCoordinateBlockEquiv p W hk hz
  let c : Quotient p.coordinate → Fin d := fun C => F (E C).1 (E C).2
  refine ⟨c,?_⟩
  intro b hsame
  obtain ⟨e,he,hb⟩ := coordinateEdgeSupport_nonTree_cover_of_zero_deficit p W hk hz b
  have hpair := coordinateEdgeSupport_twin_capacity_of_zero_deficit p W hk hz e he b hb
  have h0 : Quotient.mk p.coordinate (b,0)=Quotient.mk p.coordinate (e,0) ∨
      Quotient.mk p.coordinate (b,0)=Quotient.mk p.coordinate (e,1) := by
    have hm : Quotient.mk p.coordinate (b,0)∈
        ({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} :
          Finset (Quotient p.coordinate)) := by
      rw [←hpair]
      exact Finset.mem_insert_self _ _
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have h1 : Quotient.mk p.coordinate (b,1)=Quotient.mk p.coordinate (e,0) ∨
      Quotient.mk p.coordinate (b,1)=Quotient.mk p.coordinate (e,1) := by
    have hm : Quotient.mk p.coordinate (b,1)∈
        ({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} :
          Finset (Quotient p.coordinate)) := by
      rw [←hpair]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hne : Quotient.mk p.coordinate (b,0)≠Quotient.mk p.coordinate (b,1) :=
    fun h => p.coordinate_distinct b (Quotient.exact h)
  have hE (u : Fin 2) : E (Quotient.mk p.coordinate (e,u))=
      ((⟨e,he⟩ : GramNonTreeEdges p),u) := gramZeroCoordinateBlockEquiv_mk p W hk hz ⟨e,he⟩ u
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1
  · exact hne (h0.trans h1.symm)
  · change F (E (Quotient.mk p.coordinate (b,0))).1
      (E (Quotient.mk p.coordinate (b,0))).2=
      F (E (Quotient.mk p.coordinate (b,1))).1
      (E (Quotient.mk p.coordinate (b,1))).2 at hsame
    rw [h0,h1,hE 0,hE 1] at hsame
    have h := (F ⟨e,he⟩).injective hsame
    norm_num at h
  · change F (E (Quotient.mk p.coordinate (b,0))).1
      (E (Quotient.mk p.coordinate (b,0))).2=
      F (E (Quotient.mk p.coordinate (b,1))).1
      (E (Quotient.mk p.coordinate (b,1))).2 at hsame
    rw [h0,h1,hE 1,hE 0] at hsame
    have h := (F ⟨e,he⟩).injective hsame
    norm_num at h
  · exact hne (h0.trans h1.symm)

/-- Every non-tree block has an independent ordered pair of distinct
numerical labels. Different blocks may use coinciding labels. -/
noncomputable def gramZeroDeficitCoordinateColorEquiv {k d : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hz : gramDimensionDeficit p=0) :
    GramCoordinateClassLabels p d ≃ (GramNonTreeEdges p → (Fin 2 ↪ Fin d)) where
  toFun := gramClassColorsToPairs
  invFun := gramPairColorsToClasses p W hk hz
  left_inv L := by
    apply Subtype.ext
    funext C
    change L.val (Quotient.mk p.coordinate (gramNonTreeCoordinateAnchor p W C).val)=L.val C
    rw [gramNonTreeCoordinateAnchor_class p W C]
  right_inv F := by
    funext e
    apply Function.Embedding.ext
    intro u
    change F (gramZeroCoordinateBlockEquiv p W hk hz
      (Quotient.mk p.coordinate (e.val,u))).1
      (gramZeroCoordinateBlockEquiv p W hk hz
        (Quotient.mk p.coordinate (e.val,u))).2=F e u
    rw [gramZeroCoordinateBlockEquiv_mk]

theorem gramNonTreeEdges_card {k : ℕ} (p : GramWickPattern k) :
    Nat.card (GramNonTreeEdges p)=k-(gramDiscoveryTreeEdges p).card := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl
    (fun e : Fin k => e∈gramDiscoveryTreeEdges p)]
  simp only [Fintype.card_fin,Fintype.card_coe]

theorem gramCoordinateClassLabels_card_zero_deficit {k d : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hz : gramDimensionDeficit p=0) :
    Nat.card (GramCoordinateClassLabels p d)=
      (d.descFactorial 2)^(k+1-Nat.card (Quotient p.sample)) := by
  have ht := gramDiscoveryTree_card p hk
  have hc : Nat.card (GramNonTreeEdges p)=k+1-Nat.card (Quotient p.sample) := by
    rw [gramNonTreeEdges_card]
    omega
  rw [Nat.card_congr (gramZeroDeficitCoordinateColorEquiv p W hk hz),Nat.card_fun,hc]
  congr 1
  simp only [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin]

theorem gramCoordinateClassLabels_real_card_zero_deficit {k d : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hz : gramDimensionDeficit p=0) :
    (Nat.card (GramCoordinateClassLabels p d) : ℝ)=
      ((d : ℝ)*((d : ℝ)-1))^(k+1-Nat.card (Quotient p.sample)) := by
  rw [gramCoordinateClassLabels_card_zero_deficit p W hk hz,Nat.cast_pow,Nat.cast_descFactorial_two]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `deficit_minimal` -/

section

/-! # Zero-deficit actual Gram patterns are already generated minima

An actual matching's generated kernels refine the full pattern. Any strict
finite sample or coordinate coarsening raises the signed deficit. Its
nonnegative generated deficit therefore forces equality when the full
actual pattern has deficit zero. No minimality premise is required.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem finiteSetoid_eq_of_le_of_quotient_card {A : Type*} [Finite A]
    (r s : Setoid A) (hrs : r ≤ s)
    (hcard : Nat.card (Quotient r)=Nat.card (Quotient s)) : r=s := by
  have hinj := ((Nat.bijective_iff_surjective_and_card
    (MinimalMarkedWick.quotientProjection hrs)).mpr
      ⟨MinimalMarkedWick.quotientProjection_surjective hrs,hcard⟩).1
  apply le_antisymm hrs
  intro a b hab
  apply Quotient.exact
  apply hinj
  exact Quotient.sound hab

/-- The original colored Wick matching generates both full kernels as soon
as this actual positive-length pattern has zero signed deficit. -/
theorem gramMinimalPattern_eq_of_zero_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hδ : gramDimensionDeficit p=0) :
    gramMinimalPattern W=p := by
  let p0 := gramMinimalPattern W
  have hs : p0.sample ≤ p.sample := gramSampleSetoid_le W
  have hc : p0.coordinate ≤ p.coordinate := gramCoordinateSetoid_le W
  have hS := MinimalMarkedWick.quotient_card_antitone hs
  have hC := MinimalMarkedWick.quotient_card_antitone hc
  have h0 : 0 ≤ gramDimensionDeficit p0 :=
    gram_dimension_deficit_nonneg p0 (gramMinimalPairing W) hk
  unfold gramDimensionDeficit at hδ h0
  have hSeq : Nat.card (Quotient p0.sample)=Nat.card (Quotient p.sample) := by omega
  have hCeq : Nat.card (Quotient p0.coordinate)=Nat.card (Quotient p.coordinate) := by omega
  apply GramWickPattern.ext
  · exact finiteSetoid_eq_of_le_of_quotient_card p0.sample p.sample hs hSeq
  · exact finiteSetoid_eq_of_le_of_quotient_card p0.coordinate p.coordinate hc hCeq

/-- An actual zero-deficit closed restriction consequently yields a genuine
minimal configuration with precisely the same original restricted mates. -/
def gramMinimalConfigurationOfZeroDeficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (hδ : gramDimensionDeficit p=0) :
    GramMinimalConfiguration k :=
  ⟨p,W,gramMinimalPattern_eq_of_zero_deficit p W hk hδ⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end
