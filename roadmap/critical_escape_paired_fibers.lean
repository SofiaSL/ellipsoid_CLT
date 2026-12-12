import roadmap.critical_escape_paired_rows

/-! # Fourier rows at the top of the fifth deficit

In the two remaining row-free inventories each quotient row occurs in two
groups. The Wick matching identifies those groups' entire Fourier degree
rows, even on exceptional columns. Every other group has degree zero on
that row. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C flip : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

/-- Two distinct groups share a Fourier row. Each has the same degree at
every column of that row and every other group's entries vanish. -/
def PairedFourierRow (flip : Fin 4 → Bool) (s : Quotient p.square) (u v : ProfileGroup) : Prop :=
  u ≠ v ∧ nativeRowGroups flip s = {u,v} ∧
    (∀ t, chainTableDegree flip (s,t) u = chainTableDegree flip (s,t) v) ∧
    ∀ w, w ≠ u → w ≠ v → ∀ t, chainTableDegree flip (s,t) w = 0

private theorem row_regular_of_no_pins (hr : (tripleGroupClasses (nativeRowGroups (p:=p) flip)).card = 0)
    (s : Quotient p.square) : (nativeRowGroups flip s).card ≤ 2 := by
  by_contra! hbig
  obtain ⟨i,_⟩ := (numberedClasses_range (nativeRowGroups (p:=p) flip) s).mpr hbig
  exact Fin.elim0 (Fin.cast hr i)

/-- Absence of exceptional rows pairs each quotient row as a whole. The two
groups are fixed by the mate of any original slot in that row. -/
theorem paired_fourier_rows_of_no_row_pins (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (hr : (tripleGroupClasses (nativeRowGroups (p:=p) flip)).card = 0) (s : Quotient p.square) :
    ∃ u v, PairedFourierRow flip s u v := by
  have hreg := row_regular_of_no_pins hr s
  obtain ⟨b,hb⟩ := Quotient.exists_rep s
  let a := squareSeed ts b
  have ha : chainRow (p:=p) a = s := (congrArg (Quotient.mk p.square) (slotSquare_squareSeed ts b)).trans hb
  let u := chainSlotGroup flip a
  let v := chainSlotGroup flip (W.mate a)
  have hpair := chainSlot_regular_groups h W a (.inl s) (Or.inl (congrArg Sum.inl ha.symm)) hreg
  refine ⟨u,v,(recoveredPatternSector_mate_group_ne h W a).symm,hpair,?_,?_⟩
  · intro t
    exact Nat.card_congr (((chainTableSlotEquiv flip (s,t) u).trans
      (chain_coordinate_slot_equiv h W u v s t hpair)).trans (chainTableSlotEquiv flip (s,t) v).symm)
  · intro w hwu hwv t
    apply Nat.eq_zero_of_not_pos
    intro hw
    have hm := (shared_native_cell_members hw).1
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim hwu hwv

/-- The same pair carries the whole row of the labeled Fourier tables at all
physical columns, including the columns outside the label embedding. -/
theorem PairedFourierRow.physical {m d : ℕ} {u v : ProfileGroup} {s : Quotient p.square}
    (H : PairedFourierRow flip s u v) (h : recoveredPatternSector ts C flip p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    physicalTable h u rs cs (rs s) = physicalTable h v rs cs (rs s) ∧
    ∀ w, w≠u → w≠v → physicalTable h w rs cs (rs s) = 0 := by
  constructor
  · funext c
    by_cases hc : c ∈ Set.range cs
    · obtain ⟨t,rfl⟩ := hc
      exact Fin.ext (((physicalTable_on ..).trans (H.2.2.1 t)).trans (physicalTable_on ..).symm)
    · rw [physicalTable_off h u rs cs (Or.inr hc),physicalTable_off h v rs cs (Or.inr hc)]
  · intro w hwu hwv
    funext c
    by_cases hc : c ∈ Set.range cs
    · obtain ⟨t,rfl⟩ := hc
      exact Fin.ext ((physicalTable_on ..).trans (H.2.2.2 w hwu hwv t))
    · exact physicalTable_off h w rs cs (Or.inr hc)

/-- A product of normalized row factors therefore uses only the two paired
groups. Both factors are evaluated at precisely the same degree vector. -/
theorem PairedFourierRow.prod {R : Type*} [CommMonoid R] {u v : ProfileGroup} {s : Quotient p.square}
    (H : PairedFourierRow flip s u v) (F : ProfileGroup → (Quotient p.circle → ℕ) → R) (hF : ∀w,F w 0=1) :
    (∏ w, F w (fun t => chainTableDegree flip (s,t) w)) =
      F u (fun t => chainTableDegree flip (s,t) u) * F v (fun t => chainTableDegree flip (s,t) u) := by
  rw [Finset.prod_eq_mul_of_mem u v (Finset.mem_univ _) (Finset.mem_univ _) H.1]
  · rw [funext (H.2.2.1)]
  · rintro w _ ⟨hwu,hwv⟩
    rw [show (fun t => chainTableDegree flip (s,t) w) = 0 from funext (H.2.2.2 w hwu hwv)]
    exact hF w

/-- Exact Wick normalization follows by multiplying the per-coordinate
squared factorial identities and transporting the tables to physical labels. -/
theorem wick_factorial_of_coordinate_squares {m d : ℕ}
    (hq : ∀ q : OverlapCoordinate p, (overlapCoordinateContractions p q)^2 =
      ∏ u, (chainTableDegree flip q u).factorial)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    (overlapContractionCount p : ℝ) =
      ∏ u, Real.sqrt (∏ x, ((labeledChainTable flip u rs cs x).factorial:ℝ)) := by
  let L (u : ProfileGroup) := ∏ x, (labeledChainTable flip u rs cs x).factorial
  have hsq : (overlapContractionCount p)^2 = ∏ u,L u := calc
    _ = ∏ q : OverlapCoordinate p,(overlapCoordinateContractions p q)^2 := (Finset.prod_pow ..).symm
    _ = ∏ q : OverlapCoordinate p,∏ u,(chainTableDegree flip q u).factorial := Finset.prod_congr rfl
      (fun q _ => hq q)
    _ = ∏ u, ∏ q : OverlapCoordinate p,(chainTableDegree flip q u).factorial := Finset.prod_comm
    _ = _ := Finset.prod_congr rfl (fun u _ => (labeledChainTable_factorial_product flip u rs cs).symm)
  have hreal : (overlapContractionCount p : ℝ)^2 = ∏ u,(L u:ℝ) := by exact_mod_cast hsq
  have heq : (overlapContractionCount p : ℝ) = ∏ u,Real.sqrt (L u:ℝ) := by
    apply (sq_eq_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
    simpa only [←Finset.prod_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using hreal
  simpa only [L,Nat.cast_prod] using heq

/-- Every coordinate has a regular row, so the entire Wick multiplicity
of the pattern is exactly the geometric mean of the eight labeled table
factorials, including at columns occupied by three or more groups. -/
theorem row_free_wick_factorial {m d : ℕ} (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (hr : (tripleGroupClasses (nativeRowGroups (p:=p) flip)).card = 0)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    (overlapContractionCount p : ℝ) =
      ∏ u, Real.sqrt (∏ x, ((labeledChainTable flip u rs cs x).factorial:ℝ)) := by
  apply wick_factorial_of_coordinate_squares _ rs cs
  exact fun q => chain_regular_coordinate_factorial h W q (Or.inl (row_regular_of_no_pins hr q.1))

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision
  OriginalEstimatesProof.CorePhysical HorizontalPins

/-- Above forty effective incidences at deficit five, the whole Fourier
row is paired for every quotient row of the original overlap pattern. -/
theorem high_fifth_paired_fourier_rows {d m n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = 5)
    (hi : 40 < profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)))
    (s : Quotient X.pattern.square) : ∃ u v, PairedFourierRow (alternatingFlip 2) s u v := by
  have hsect : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,h])
  have hr := (live_upper_paired_inventory (z:=5) C X hlive (by simpa using hz) hi).1
  exact paired_fourier_rows_of_no_row_pins hsect X.witness hr s

/-- At high fifth deficit the complete original Wick labeling incurs the exact
factorial price, for every choice of physical labels. -/
theorem high_fifth_wick_factorial {d m n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = 5)
    (hi : 40 < profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)))
    (rs : Quotient X.pattern.square ↪ Fin m) (cs : Quotient X.pattern.circle ↪ Fin d) :
    (overlapContractionCount X.pattern : ℝ) =
      ∏ u, Real.sqrt (∏ x, ((labeledChainTable (alternatingFlip 2) u rs cs x).factorial:ℝ)) := by
  have hsect : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,h])
  exact row_free_wick_factorial hsect X.witness
    (live_upper_paired_inventory (z:=5) C X hlive (by simpa using hz) hi).1 rs cs

end EllipsoidFitting.Roadmap.ProfileEscape
