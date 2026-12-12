import graph.overlap.wick_witness
import Mathlib.Data.Nat.Choose.Sum
import graph.block.closure

/-!
# Copy identification loss

This module collects the following parts, each in its own section:

- `wick_copy_cancellation`: Finite centering cancellation on actual original-slot Wick witnesses
- `wick_crossing_pairs`: Actual crossing pairs surviving copy centering
- `copy_identification_loss`: Copy coverage forces actual vertex identifications
-/

/-! ## `wick_copy_cancellation` -/

section

/-!
# Finite centering cancellation on actual original-slot Wick witnesses

Original graph blocks may be grouped into residual copies. For a fixed actual
Wick witness, a copy can be replaced by its own mean only when all its mates
stay inside that copy. The finite alternating sum over such mean selections
is exactly zero if there is any isolated copy, and exactly one otherwise.

These lemmas prove the complete finite cancellation identity on the genuine
slot involutions. Identifying the expanded centered residual with this sum
still requires the exact colored graph-product expansion; no such expansion
or high-moment deficit bound is assumed or asserted here.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance centeredCopyWickWitnessFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- Isolation concerns actual Wick mates, rather than shared numeric labels.
Every original Fourier slot belonging to this copy has its mate in the copy. -/
def WickCopyIsolated {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} (copy : Fin k → C)
    (W : OverlapWickWitness p) (c : C) : Prop :=
  ∀ a : FourierSlotOccurrence τ, copy a.1.1 = c → copy (W.mate a).1.1 = c

/-- The actual copies which can independently be replaced by their means
inside this fixed full pairing. Copies with no slots are also isolated. -/
noncomputable def wickIsolatedCopies {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} [Fintype C]
    (copy : Fin k → C) (W : OverlapWickWitness p) : Finset C :=
  Finset.univ.filter (WickCopyIsolated copy W)

/-- Every mean-selected copy is internally paired in the actual witness. -/
def WickCenteringAllowed {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*}
    (copy : Fin k → C) (W : OverlapWickWitness p) (selected : Finset C) : Prop :=
  ∀ c ∈ selected, WickCopyIsolated copy W c

theorem wickCenteringAllowed_iff_subset {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} [Fintype C]
    (copy : Fin k → C) (W : OverlapWickWitness p) (selected : Finset C) :
    WickCenteringAllowed copy W selected ↔ selected ⊆ wickIsolatedCopies copy W := by
  classical
  constructor
  · intro h c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h c hc⟩
  · intro h c hc
    exact (Finset.mem_filter.mp (h hc)).2

private theorem centering_univ_powerset_filter_subset {C : Type*} [Fintype C]
    (I : Finset C) :
    Finset.univ.powerset.filter (fun s : Finset C => s ⊆ I) = I.powerset := by
  classical
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Finset.subset_univ _, h⟩

private theorem centering_alternating_powerset {C : Type*} (I : Finset C) :
    (∑ s ∈ I.powerset, (-1 : ℝ) ^ s.card) = if I = ∅ then 1 else 0 := by
  classical
  by_cases hI : I = ∅
  · subst I
    simp
  · have hZ := Finset.sum_powerset_neg_one_pow_card_of_nonempty
      (Finset.nonempty_iff_ne_empty.mpr hI)
    have hR : (∑ s ∈ I.powerset, (-1 : ℝ) ^ s.card) = 0 := by
      exact_mod_cast hZ
    simpa only [hI, ite_false] using hR

/-- The exact coefficient of an actual witness after summing the finite
centering signs over all compatible selections of means. -/
noncomputable def centeredWickCopyCoefficient {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} [Fintype C]
    (copy : Fin k → C) (W : OverlapWickWitness p) : ℝ :=
  ∑ selected ∈ (Finset.univ : Finset C).powerset,
    if WickCenteringAllowed copy W selected then (-1 : ℝ) ^ selected.card else 0

/-- Every isolated copy cancels exactly. A witness without an isolated copy
has the single surviving coefficient one. -/
theorem centeredWickCopyCoefficient_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} [Fintype C]
    (copy : Fin k → C) (W : OverlapWickWitness p) :
    centeredWickCopyCoefficient copy W =
      if wickIsolatedCopies copy W = ∅ then 1 else 0 := by
  classical
  unfold centeredWickCopyCoefficient
  simp_rw [wickCenteringAllowed_iff_subset]
  rw [← Finset.sum_filter, centering_univ_powerset_filter_subset]
  exact centering_alternating_powerset _

theorem centeredWickCopyCoefficient_zero_of_isolated {k : ℕ}
    {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    {C : Type*} [Fintype C] (copy : Fin k → C) (W : OverlapWickWitness p)
    (c : C) (hc : WickCopyIsolated copy W c) : centeredWickCopyCoefficient copy W = 0 := by
  classical
  have hmem : c ∈ wickIsolatedCopies copy W :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  have hne : wickIsolatedCopies copy W ≠ ∅ := by
    intro he
    rw [he] at hmem
    simp at hmem
  rw [centeredWickCopyCoefficient_eq, ite_eq_right hne]

/-- Each surviving residual copy has an actual original Fourier slot with a
mate in another copy. An input-label coincidence alone is not this witness. -/
theorem crossing_slot_of_centeredWickCopyCoefficient_ne_zero {k : ℕ}
    {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    {C : Type*} [Fintype C] (copy : Fin k → C) (W : OverlapWickWitness p)
    (h : centeredWickCopyCoefficient copy W ≠ 0) (c : C) :
    ∃ a : FourierSlotOccurrence τ,
      copy a.1.1 = c ∧ copy (W.mate a).1.1 ≠ c := by
  classical
  by_contra hn
  have hiso : WickCopyIsolated copy W c := by
    intro a hac
    by_contra hneq
    exact hn ⟨a, hac, hneq⟩
  exact h (centeredWickCopyCoefficient_zero_of_isolated copy W c hiso)

/-- A fixed witness's arbitrary signed weight is retained once or canceled
completely by the centering selection sum. -/
theorem centeredWickCopy_weight_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} [Fintype C]
    (copy : Fin k → C) (W : OverlapWickWitness p) (weight : ℝ) :
    (∑ selected ∈ (Finset.univ : Finset C).powerset,
      (-1 : ℝ) ^ selected.card *
        (if WickCenteringAllowed copy W selected then weight else 0)) =
      if wickIsolatedCopies copy W = ∅ then weight else 0 := by
  classical
  calc
    _ = centeredWickCopyCoefficient copy W * weight := by
      unfold centeredWickCopyCoefficient
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro selected _
      by_cases hs : WickCenteringAllowed copy W selected <;> simp only [hs, ite_true,
        ite_false, mul_zero, zero_mul]
    _ = _ := by
      rw [centeredWickCopyCoefficient_eq]
      split_ifs <;> simp

/-- Exact finite isolated-copy cancellation for the full actual Wick witness
family of one overlap. Weights may already include signed graph coefficients
and finite label factors. No positivity or dimension-loss premise is needed. -/
theorem centeredWickCopy_sum_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) {C : Type*} [Fintype C]
    (copy : Fin k → C) (weight : OverlapWickWitness p → ℝ) :
    (∑ selected ∈ (Finset.univ : Finset C).powerset,
      (-1 : ℝ) ^ selected.card *
        ∑ W : OverlapWickWitness p,
          if WickCenteringAllowed copy W selected then weight W else 0) =
      ∑ W : OverlapWickWitness p,
        if wickIsolatedCopies copy W = ∅ then weight W else 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W _
  exact centeredWickCopy_weight_eq copy W (weight W)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `wick_crossing_pairs` -/

section

/-!
# Actual crossing pairs surviving copy centering

Every surviving copy has a slot mated to another copy. An unordered Wick
pair can touch at most two copy colors, so `2q` surviving copies require at
least `q` distinct actual crossing pairs. This counts pairs of original
Fourier slots; it asserts no dimension-deficit bound for arbitrary diagrams.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable def wickCrossingPairs {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} [Fintype C]
    (copy : Fin k → C) (W : OverlapWickWitness p) :
    Finset (Finset (FourierSlotOccurrence τ)) :=
  (Finset.univ.filter fun a : FourierSlotOccurrence τ =>
    copy a.1.1 ≠ copy (W.mate a).1.1).image fun a => {a,W.mate a}

theorem wickCrossingPairs_card_pair {k : ℕ} {τ : Fin k → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} [Fintype C]
    (copy : Fin k → C) (W : OverlapWickWitness p)
    (e : Finset (FourierSlotOccurrence τ)) (he : e ∈ wickCrossingPairs copy W) :
    e.card = 2 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
  exact Finset.card_pair (W.mate_ne a).symm

/-- This is an exact capacity-two count on genuine original-slot mates.
The subsequent collision argument must still relate these pairs to loss. -/
theorem card_copies_le_twice_wickCrossingPairs {k : ℕ}
    {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    {C : Type*} [Fintype C] (copy : Fin k → C) (W : OverlapWickWitness p)
    (h : centeredWickCopyCoefficient copy W ≠ 0) :
    Fintype.card C ≤ 2*(wickCrossingPairs copy W).card := by
  let tag : FourierSlotOccurrence τ → C := fun a => copy a.1.1
  have hcover : (Finset.univ : Finset C) ⊆
      (wickCrossingPairs copy W).biUnion (fun e => e.image tag) := by
    intro c _
    obtain ⟨a,ha,hcross⟩ := crossing_slot_of_centeredWickCopyCoefficient_ne_zero copy W h c
    have hp : {a,W.mate a} ∈ wickCrossingPairs copy W := by
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa only [ha] using hcross.symm⟩,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨_,hp,Finset.mem_image.mpr
      ⟨a,by simp,ha⟩⟩
  calc
    Fintype.card C = (Finset.univ : Finset C).card := (Finset.card_univ).symm
    _ ≤ ((wickCrossingPairs copy W).biUnion (fun e => e.image tag)).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ e ∈ wickCrossingPairs copy W, (e.image tag).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ wickCrossingPairs copy W, 2 := by
      apply Finset.sum_le_sum
      intro e he
      exact Finset.card_image_le.trans_eq (wickCrossingPairs_card_pair copy W e he)
    _ = 2*(wickCrossingPairs copy W).card := by simp [Nat.mul_comm]

theorem wickCrossingPairs_card_ge_half_trace_order {k q : ℕ}
    {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (copy : Fin k → Fin (2*q)) (W : OverlapWickWitness p)
    (h : centeredWickCopyCoefficient copy W ≠ 0) :
    q ≤ (wickCrossingPairs copy W).card := by
  have hc := card_copies_le_twice_wickCrossingPairs copy W h
  simp only [Fintype.card_fin] at hc
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `copy_identification_loss` -/

section

/-!
# Copy coverage forces actual vertex identifications

A shared class containing `r` different copies costs `r - 1` vertex labels,
regardless of how many Wick pairs use that class. If every copy meets such a
class, at least half as many labels are lost as there are copies. The fiber
identity below uses actual within-copy injectivity; it does not identify this
loss with the dimension deficit of an arbitrary original graph word.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- A class with `r` copy colors has exactly `r - 1` identification losses. -/
noncomputable def copySupportIdentificationLoss {C Q : Type*} [Fintype Q]
    (E : Q → Finset C) : ℕ :=
  ∑ q, ((E q).card - 1)

/-- Covering each copy by a class which meets another copy pays at most two
copy witnesses per actual identification. No pairwise crossing count occurs. -/
theorem card_copies_le_twice_support_identification_loss
    {C Q : Type*} [Fintype C] [Fintype Q] (E : Q → Finset C)
    (hcover : ∀ c : C, ∃ q : Q, c ∈ E q ∧ 2 ≤ (E q).card) :
    Fintype.card C ≤ 2 * copySupportIdentificationLoss E := by
  classical
  let shared : Q → Finset C := fun q => if 2 ≤ (E q).card then E q else ∅
  have hc : (Finset.univ : Finset C) ⊆ Finset.univ.biUnion shared := by
    intro c _
    obtain ⟨q, hmem, htwo⟩ := hcover c
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by
      simpa only [shared, ite_eq_left htwo] using hmem⟩
  calc
    Fintype.card C = (Finset.univ : Finset C).card := Finset.card_univ.symm
    _ ≤ (Finset.univ.biUnion shared).card := Finset.card_le_card hc
    _ ≤ ∑ q : Q, (shared q).card := Finset.card_biUnion_le
    _ ≤ ∑ q : Q, 2 * ((E q).card - 1) := by
      apply Finset.sum_le_sum
      intro q _
      by_cases hq : 2 ≤ (E q).card
      · simp only [shared, ite_eq_left hq]
        omega
      · simp only [shared, ite_eq_right hq, Finset.card_empty]
        omega
    _ = 2 * copySupportIdentificationLoss E := by
      rw [copySupportIdentificationLoss, Finset.mul_sum]

/-- The copy colors actually occurring in one vertex class. -/
noncomputable def vertexClassCopySupport {I C Q : Type*} [Fintype I]
    (copy : I → C) (classOf : I → Q) (q : Q) : Finset C :=
  (Finset.univ.filter (fun a => classOf a = q)).image copy

theorem mem_vertexClassCopySupport {I C Q : Type*} [Fintype I]
    (copy : I → C) (classOf : I → Q) (c : C) (q : Q) :
    c ∈ vertexClassCopySupport copy classOf q ↔
      ∃ a : I, copy a = c ∧ classOf a = q := by
  classical
  simp only [vertexClassCopySupport, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, hc⟩
    exact ⟨a, hc, ha⟩
  · rintro ⟨a, hc, ha⟩
    exact ⟨a, ha, hc⟩

/-- Within-copy injectivity makes the support cardinal equal the number of
actual local vertices in this class. -/
theorem vertexClassCopySupport_card {I C Q : Type*} [Fintype I]
    (copy : I → C) (classOf : I → Q)
    (hinj : ∀ a b : I, copy a = copy b → classOf a = classOf b → a = b)
    (q : Q) :
    (vertexClassCopySupport copy classOf q).card =
      (Finset.univ.filter (fun a => classOf a = q)).card := by
  classical
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact hinj a b hab ((Finset.mem_filter.mp ha).2.trans
    (Finset.mem_filter.mp hb).2.symm)

/-- Exact finite fiber counting: after collapsing each copy internally, the
support excess is precisely local vertices minus global vertex classes. -/
theorem copy_support_identification_loss_eq
    {I C Q : Type*} [Fintype I] [Fintype Q]
    (copy : I → C) (classOf : I → Q)
    (hinj : ∀ a b : I, copy a = copy b → classOf a = classOf b → a = b)
    (hsurj : Function.Surjective classOf) :
    copySupportIdentificationLoss (vertexClassCopySupport copy classOf) =
      Fintype.card I - Fintype.card Q := by
  classical
  have hnonempty (q : Q) : 1 ≤ (vertexClassCopySupport copy classOf q).card := by
    obtain ⟨a, ha⟩ := hsurj q
    exact Finset.one_le_card.mpr ⟨copy a,
      (mem_vertexClassCopySupport copy classOf (copy a) q).mpr ⟨a, rfl, ha⟩⟩
  have hsum : (∑ q : Q, (vertexClassCopySupport copy classOf q).card) =
      Fintype.card I := by
    simp_rw [vertexClassCopySupport_card copy classOf hinj]
    exact (Finset.card_eq_sum_card_fiberwise (f := classOf)
      (s := Finset.univ) (t := Finset.univ) (by intro a _; simp)).symm
  have hsplit : copySupportIdentificationLoss (vertexClassCopySupport copy classOf) +
      Fintype.card Q = Fintype.card I := by
    calc
      _ = ∑ q : Q, ((vertexClassCopySupport copy classOf q).card - 1 + 1) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          smul_eq_mul, mul_one, copySupportIdentificationLoss]
      _ = ∑ q : Q, (vertexClassCopySupport copy classOf q).card := by
        apply Finset.sum_congr rfl
        intro q _
        exact Nat.sub_add_cancel (hnonempty q)
      _ = _ := hsum
  omega

/-- A crossing at the level of actual identified vertices gives a true
half-copy loss, provided no two local vertices of one copy were merged. -/
theorem card_copies_le_twice_vertex_identification_loss
    {I C Q : Type*} [Fintype I] [Fintype C] [Fintype Q]
    (copy : I → C) (classOf : I → Q)
    (hinj : ∀ a b : I, copy a = copy b → classOf a = classOf b → a = b)
    (hsurj : Function.Surjective classOf)
    (hcross : ∀ c : C, ∃ a b : I,
      copy a = c ∧ copy b ≠ c ∧ classOf a = classOf b) :
    Fintype.card C ≤ 2 * (Fintype.card I - Fintype.card Q) := by
  classical
  have hc := card_copies_le_twice_support_identification_loss
    (vertexClassCopySupport copy classOf) (by
      intro c
      obtain ⟨a, b, ha, hb, hab⟩ := hcross c
      refine ⟨classOf a, ?_, ?_⟩
      · exact (mem_vertexClassCopySupport copy classOf c (classOf a)).mpr
          ⟨a, ha, rfl⟩
      · exact two_le_card_of_mem_ne
          ((mem_vertexClassCopySupport copy classOf c (classOf a)).mpr ⟨a, ha, rfl⟩)
          ((mem_vertexClassCopySupport copy classOf (copy b) (classOf a)).mpr
            ⟨b, rfl, hab.symm⟩) (Ne.symm hb))
  rwa [copy_support_identification_loss_eq copy classOf hinj hsurj] at hc

/-- Integer form, retaining the actual signed dimension loss. -/
theorem card_copies_le_twice_vertex_identification_loss_int
    {I C Q : Type*} [Fintype I] [Fintype C] [Fintype Q]
    (copy : I → C) (classOf : I → Q)
    (hinj : ∀ a b : I, copy a = copy b → classOf a = classOf b → a = b)
    (hsurj : Function.Surjective classOf)
    (hcross : ∀ c : C, ∃ a b : I,
      copy a = c ∧ copy b ≠ c ∧ classOf a = classOf b) :
    (Fintype.card C : ℤ) ≤ 2 * ((Fintype.card I : ℤ) - Fintype.card Q) := by
  have hc := card_copies_le_twice_vertex_identification_loss
    copy classOf hinj hsurj hcross
  have hcard : Fintype.card Q ≤ Fintype.card I :=
    Fintype.card_le_of_surjective classOf hsurj
  zify [hcard] at hc
  exact hc

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
