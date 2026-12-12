import graph.offdiag.gram.core.source_normalization_exists

/-!
# Cycle root slices

This module collects the following parts, each in its own section:

- `core_source_size`: Canonical actual bare-core length from original source ports
- `cycle_root_slices`: Exact nonfree cyclic rooting on each actual pure-core source slice
-/

/-! ## `core_source_size` -/

section

/-! # Canonical actual bare-core length from original source ports

The full-image normalization theorem proves that every positive-deficit
attachment-free input has 2ell actual original source ports, ell at least
two. Thus the bare length is an invariant of the actual configuration,
independent of a chosen reconstruction history or original cyclic root.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 noncomputable def gramPureCoreLength {k : ℕ} (p : GramWickPattern k) : ℕ :=
  (gramIntrinsicCoreSourcePorts p).card / 2

 theorem exists_gramPureCore_source_size {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W = p)
    (hk : 0 < k) (hA : gramIntrinsicCoreAttachments p = ∅) (hδ : 0 < gramDimensionDeficit p) :
    ∃ ell : ℕ, 2 ≤ ell ∧ (gramIntrinsicCoreSourcePorts p).card = 2*ell := by
  obtain ⟨R,_,hports⟩ := exists_gramCoreSourceNormalizationCode k p W hmin hk hA hδ
  refine ⟨R.baseEll,R.baseEll_ge_two,?_⟩
  rw [hports,Finset.card_image_of_injective _ R.terminalSourceEmbedding.injective]
  simp only [Finset.card_univ,Fintype.card_fin]
  omega

 theorem gramPureCoreLength_ge_two {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W = p)
    (hk : 0 < k) (hA : gramIntrinsicCoreAttachments p = ∅) (hδ : 0 < gramDimensionDeficit p) :
    2 ≤ gramPureCoreLength p := by
  obtain ⟨ell,hell,hcard⟩ := exists_gramPureCore_source_size p W hmin hk hA hδ
  unfold gramPureCoreLength
  rw [hcard]
  omega

 theorem gramPureCore_source_card {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W = p)
    (hk : 0 < k) (hA : gramIntrinsicCoreAttachments p = ∅) (hδ : 0 < gramDimensionDeficit p) :
    (gramIntrinsicCoreSourcePorts p).card = 2*gramPureCoreLength p := by
  obtain ⟨ell,_,hcard⟩ := exists_gramPureCore_source_size p W hmin hk hA hδ
  unfold gramPureCoreLength
  rw [hcard]
  omega

 theorem gramNormalization_baseEll_eq_pureCoreLength {k : ℕ}
    (p : GramWickPattern k) (R : GramCoreSourceNormalizationCode k)
    (hports : gramIntrinsicCoreSourcePorts p = Finset.univ.image R.terminalSourceEmbedding) :
    R.baseEll = gramPureCoreLength p := by
  unfold gramPureCoreLength
  rw [hports,Finset.card_image_of_injective _ R.terminalSourceEmbedding.injective]
  simp only [Finset.card_univ,Fintype.card_fin]
  omega

 theorem gramIntrinsicCoreSourcePorts_cyclic_image {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (e : Equiv.Perm (Fin k)) (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    (gramIntrinsicCoreSourcePorts (p.cyclicReindex e)).image e = gramIntrinsicCoreSourcePorts p := by
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
    exact hji ▸ (gramIntrinsicCoreSourcePorts_cyclic_mem p W e he j).mp hj
  · intro hi
    refine Finset.mem_image.mpr ⟨e.symm i,?_,e.apply_symm_apply i⟩
    apply (gramIntrinsicCoreSourcePorts_cyclic_mem p W e he (e.symm i)).mpr
    simpa only [e.apply_symm_apply] using hi

 theorem gramIntrinsicCoreSourcePorts_cyclic_card {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (e : Equiv.Perm (Fin k)) (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    (gramIntrinsicCoreSourcePorts (p.cyclicReindex e)).card = (gramIntrinsicCoreSourcePorts p).card := by
  rw [←gramIntrinsicCoreSourcePorts_cyclic_image p W e he,
    Finset.card_image_of_injective _ e.injective]

 theorem gramPureCoreLength_cyclic {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (e : Equiv.Perm (Fin k)) (he : ∀ i, e (nextIndex i) = nextIndex (e i)) :
    gramPureCoreLength (p.cyclicReindex e) = gramPureCoreLength p := by
  unfold gramPureCoreLength
  rw [gramIntrinsicCoreSourcePorts_cyclic_card p W e he]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_root_slices` -/

section

/-! # Exact nonfree cyclic rooting on each actual pure-core source slice

The slice uses the actual empty enriched attachment set and actual 2ell
original source ports. Literal cyclic covariance and weighted double
counting yield the exact k/(2ell) factor, including periodic original
configurations. No independent gap-family count is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 def GramPureCoreSourceSlice {k : ℕ} (ell : ℕ) (p : GramWickPattern k) : Prop :=
  gramIntrinsicCoreAttachments p = ∅ ∧ (gramIntrinsicCoreSourcePorts p).card = 2*ell

 theorem gramPureCoreSourceSlice_deficit_eq_two {k : ℕ} (ell : ℕ)
    (A : GramMinimalConfiguration k) (hell : 0 < ell) (hP : GramPureCoreSourceSlice ell A.1) :
    gramDimensionDeficit A.1 = 2 := by
  have hp : 0 < (gramIntrinsicCoreSourcePorts A.1).card := by rw [hP.2];omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let v : GramIntrinsicCoreVertex A.1 :=
    ⟨Sum.inl (Quotient.mk A.1.sample i),(mem_gramIntrinsicCoreSourcePorts A.1 i).mp hi |>.1⟩
  exact gramPureCore_dimensionDeficit_eq_two A.1 A.2.val
    (congrArg GramWickPattern.coordinate A.2.property) hk hP.1 v

/-- A slice has a genuine complete-source normalization with this exact
canonical bare half-length, not just an arbitrary reconstruction history. -/
 theorem exists_gramPureCoreSliceNormalization {k : ℕ} (ell : ℕ)
    (A : GramMinimalConfiguration k) (hell : 0 < ell) (hP : GramPureCoreSourceSlice ell A.1) :
    ∃ R : GramCoreSourceNormalizationCode k,
      R.decodeRaw = gramMinimalConfigurationRaw A ∧
        gramIntrinsicCoreSourcePorts A.1 = Finset.univ.image R.terminalSourceEmbedding ∧
          R.baseEll = ell := by
  have hp : 0 < (gramIntrinsicCoreSourcePorts A.1).card := by rw [hP.2];omega
  obtain ⟨i,_hi⟩ := Finset.card_pos.mp hp
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hδ := gramPureCoreSourceSlice_deficit_eq_two ell A hell hP
  obtain ⟨R,hraw,hports⟩ := exists_gramCoreSourceNormalizationCode k A.1 A.2.val A.2.property
    hk hP.1 (by omega)
  have hc : (gramIntrinsicCoreSourcePorts A.1).card = 2*R.baseEll := by
    rw [hports,Finset.card_image_of_injective _ R.terminalSourceEmbedding.injective]
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  exact ⟨R,hraw,hports,by have hh := hP.2;omega⟩

 theorem gramPureCoreSourceSlice_cyclic {k : ℕ} (ell : ℕ)
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i) = nextIndex (e i)) :
    GramPureCoreSourceSlice ell (p.cyclicReindex e) ↔ GramPureCoreSourceSlice ell p := by
  have hc : (gramIntrinsicCoreAttachments (p.cyclicReindex e)).card =
      (gramIntrinsicCoreAttachments p).card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      Nat.card_congr (gramIntrinsicCoreAttachmentCyclicEquiv p e he)
  have hEmpty : gramIntrinsicCoreAttachments (p.cyclicReindex e) = ∅ ↔
      gramIntrinsicCoreAttachments p = ∅ := by
    simp only [←Finset.card_eq_zero,hc]
  unfold GramPureCoreSourceSlice
  rw [gramIntrinsicCoreSourcePorts_cyclic_card p W e he]
  exact and_congr hEmpty Iff.rfl

 noncomputable def gramPureCoreSliceSourceMarks {k : ℕ} (ell : ℕ)
    (A : GramMinimalConfiguration k) : Finset (Fin k) :=
  if GramPureCoreSourceSlice ell A.1 then gramIntrinsicCoreSourcePorts A.1 else ∅

 theorem gramPureCoreSliceSourceMarks_cyclic {k : ℕ} [NeZero k] (ell : ℕ) :
    GramCyclicMarks (gramPureCoreSliceSourceMarks (k := k) ell) := by
  intro A s
  have hP : GramPureCoreSourceSlice ell (gramMinimalRotate s A).1 ↔
      GramPureCoreSourceSlice ell A.1 := by
    change GramPureCoreSourceSlice ell (A.1.cyclicReindex (finCycle s)) ↔ _
    exact gramPureCoreSourceSlice_cyclic ell A.1 A.2.val (finCycle s) (finCycle_nextIndex s)
  by_cases h : GramPureCoreSourceSlice ell A.1
  · simp only [gramPureCoreSliceSourceMarks,ite_eq_left h,ite_eq_left (hP.mpr h)]
    exact gramIntrinsicCoreSourcePorts_rotate A s
  · simp only [gramPureCoreSliceSourceMarks,ite_eq_right h,ite_eq_right (fun h' => h (hP.mp h')),
      Finset.notMem_empty]

 theorem gramPureCoreSlice_exact_root_count {k : ℕ} [NeZero k] (ell d m : ℕ) :
    ((2*ell : ℕ) : ℝ) * (∑ A : GramMinimalConfiguration k,
      if GramPureCoreSourceSlice ell A.1 then gramMinimalColorWeight A d m else 0) =
      (k : ℝ) * (∑ A : GramMinimalConfiguration k,
        if GramPureCoreSourceSlice ell A.1 ∧ (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1
        then gramMinimalColorWeight A d m else 0) := by
  have h := gram_actual_cyclic_weighted_root_count (k := k) (gramPureCoreSliceSourceMarks (k := k) ell)
    (gramPureCoreSliceSourceMarks_cyclic (k := k) ell) d m
  calc
    _ = ∑ A : GramMinimalConfiguration k,
        (gramPureCoreSliceSourceMarks ell A).card*gramMinimalColorWeight A d m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : GramPureCoreSourceSlice ell A.1
      · simp only [gramPureCoreSliceSourceMarks,ite_eq_left hA,hA.2]
      · simp only [gramPureCoreSliceSourceMarks,ite_eq_right hA,Finset.card_empty,
          Nat.cast_zero,zero_mul,mul_zero]
    _ = _ := by
      rw [h]
      congr 1
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : GramPureCoreSourceSlice ell A.1 <;>
        simp [gramPureCoreSliceSourceMarks,hA]

 theorem gramPureCoreSlice_weight_eq_rooted {k : ℕ} [NeZero k]
    (ell d m : ℕ) (hell : 0 < ell) :
    (∑ A : GramMinimalConfiguration k,
      if GramPureCoreSourceSlice ell A.1 then gramMinimalColorWeight A d m else 0) =
      ((k : ℝ)/((2*ell : ℕ) : ℝ)) * (∑ A : GramMinimalConfiguration k,
        if GramPureCoreSourceSlice ell A.1 ∧ (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1
        then gramMinimalColorWeight A d m else 0) := by
  have hden : ((2*ell : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2*ell ≠ 0)
  apply mul_left_cancel₀ hden
  calc
    _ = (k : ℝ) * (∑ A : GramMinimalConfiguration k,
        if GramPureCoreSourceSlice ell A.1 ∧ (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1
        then gramMinimalColorWeight A d m else 0) := gramPureCoreSlice_exact_root_count ell d m
    _ = _ := by field_simp [hden]

end EllipsoidFitting.Graph.CompressedLiftGram

end
