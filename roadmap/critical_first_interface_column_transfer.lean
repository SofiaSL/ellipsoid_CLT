import roadmap.critical_first_excess_interface_rows

/-! # Row-extension costs beyond the first positive deficit

At deficit five plus j the fixed-deficit row records cost at most five
plus j powers of tree size. Every positive j absorbs all these powers
in the nine powers already present in the discounted column series.
Only the first stratum needs a separate bound on the number of rows per
column relation. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape

private abbrev Pos := Fin 16
private abbrev PropOnPatterns := ∀ {ts : Pos → DerivationTree}, TraceOverlapPattern (Shapes ts) → Prop

/-- A base row exponent on the exact deficit-five stratum propagates over
every higher gap using the existing column-series ratio. -/
theorem first_row_extensions_from_five (a : ℕ) (P : PropOnPatterns)
    (live : ∀ {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)), P p →
      Nonempty (OverlapWickWitness p) ∧ 5 ≤ dimensionDeficit ts p)
    (five : ∃ H : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes fun i => (w i).val))),
      (∀ p ∈ F, P p ∧ dimensionDeficit (fun i => (w i).val) p=5) →
      F.card ≤ H*(1+∑ i,(w i).val.cost)^a*(F.image TraceOverlapPattern.circle).card) :
    ∃ K : ℕ, ∀ (j : ℕ) {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes fun i => (w i).val))),
      (∀ p ∈ F, P p ∧ dimensionDeficit (fun i => (w i).val) p ≤ (5+j : ℕ)) →
      let X := 1+∑ i,(w i).val.cost
      F.card ≤ K*X^a*(16^3*X^9)^j*(F.image TraceOverlapPattern.circle).card := by
  obtain ⟨H,hH⟩ := five
  let k (j : ℕ) := (first_excess_patterns_le_root_pair_column_count (5+j)).choose
  let K := max H (max (16^36) ((Finset.range 40).sup k))
  refine ⟨K,?_⟩
  intro j f w F hF
  let X := 1+∑ i,(w i).val.cost
  have hX : 0 < X := Nat.add_pos_left (by decide) _
  change _ ≤ K*X^a*(16^3*X^9)^j*_
  have full (p) (hp : p ∈ F) := (live p (hF p hp).1).1
  by_cases zero : j=0
  · subst j
    simp only [pow_zero,mul_one]
    have est := hH w F (fun p hp => ⟨(hF p hp).1,by
      have hi := (hF p hp).2
      have lo := (live p (hF p hp).1).2
      omega⟩)
    exact est.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..)))
  by_cases small : j < 40
  · have est := (first_excess_patterns_le_root_pair_column_count (5+j)).choose_spec w F
      (fun p hp => ⟨full _ hp,(hF p hp).2⟩)
    change _ ≤ k j*X^(5+j)*_ at est
    apply est.trans (Nat.mul_le_mul_right _ ?_)
    have hk : k j ≤ K := (Finset.le_sup (f:=k) (Finset.mem_range.mpr small)).trans
      ((le_max_right ..).trans (le_max_right ..))
    calc
      _ ≤ K*X^(a+9*j) := Nat.mul_le_mul hk (Nat.pow_le_pow_right hX (by omega))
      _ = K*X^a*(X^9)^j := by rw [pow_add,pow_mul,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _)
  · have est := first_excess_patterns_le_uniform_circle_count (5+j) w F (fun p hp => ⟨full _ hp,(hF p hp).2⟩)
    change _ ≤ 16^(3*(5+j+7))*X^(8*(5+j))*_ at est
    apply est.trans (Nat.mul_le_mul_right _ ?_)
    calc
      _ ≤ 16^(3*(5+j+7))*X^(a+9*j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by omega))
      _ = 16^36*X^a*(16^3*X^9)^j := by
        rw [show 3*(5+j+7)=36+3*j by omega,pow_add,pow_mul,pow_add,pow_mul,mul_pow]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((le_max_left ..).trans (le_max_right ..)))

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision ProperRecursion
open private calibrated_transfer_of_row_extensions from roadmap.critical_first_excess_circle_series
open private nonrootMiddle from roadmap.critical_first_excess_root_rows
private abbrev Pos := Fin 16
private abbrev Pat (ts : Pos → DerivationTree) := TraceOverlapPattern (Shapes ts)

/-- On the whole tail starting at deficit six the geometric column discount
pays for every row extension, with a dimension-independent multiplicative constant. -/
theorem calibrated_first_higher_excess_circle_transfer {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ S : FirstExcessSelector f,
        (∀ w p, p ∈ S w → Nonempty (OverlapWickWitness p) ∧ 6 ≤ dimensionDeficit (fun i => (w i).val) p) →
        firstSelectedExcessCount d f S ≤ A*firstSelectedExcessCircleCount d f S := by
  let P {ts : Pos → DerivationTree} (p : Pat ts) := Nonempty (OverlapWickWitness p) ∧ 6 ≤ dimensionDeficit ts p
  have extn := first_row_extensions_from_five 0 (fun {_} => P) (fun _ h => ⟨h.1,by dsimp [P] at h; omega⟩)
    ⟨0,fun w F hF => by
      have empty := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by
        obtain ⟨⟨_,hi⟩,lo⟩ := hF p hp
        omega)
      simp only [empty,Finset.card_empty,Nat.zero_le]⟩
  simpa only [Nat.cast_zero,zero_mul,Real.rpow_zero,mul_one] using
    calibrated_transfer_of_row_extensions (fun {_} => P) 0 extn hε hu fam

/-- Four base powers throughout the series when the deficit-five patterns
either have at most two nonroot shared copies or three nonroot middle rows. -/
theorem calibrated_first_four_interface_circle_transfer {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ S : FirstExcessSelector f,
        (∀ w p, p ∈ S w → Nonempty (OverlapWickWitness p) ∧ 5 ≤ dimensionDeficit (fun i => (w i).val) p ∧
          (dimensionDeficit (fun i => (w i).val) p = 5 →
            recoveredPatternSector (fun i => (w i).val) (fun _ : Fin 8 => false) (alternatingFlip 4) p ∧
            ((Finset.univ.filter (fun e => (firstNonrootSharedRows p e).Nonempty)).card ≤ 2 ∨ 3 ≤ (nonrootMiddle p).card))) →
        firstSelectedExcessCount d f S ≤ A*(d:ℝ)^(4*exponent ε)*firstSelectedExcessCircleCount d f S := by
  let P {ts : Pos → DerivationTree} (p : Pat ts) := Nonempty (OverlapWickWitness p) ∧ 5 ≤ dimensionDeficit ts p ∧
    (dimensionDeficit ts p=5 → recoveredPatternSector (c:=8) (n:=0) ts (fun _ : Fin 8 => false) (alternatingFlip 4) p ∧
      ((Finset.univ.filter (fun e => (firstNonrootSharedRows p e).Nonempty)).card ≤ 2 ∨ 3 ≤ (nonrootMiddle p).card))
  obtain ⟨K,hK⟩ := first_deficit_five_four_row_extensions
  have extn := first_row_extensions_from_five 4 (fun {_} => P) (fun _ h => ⟨h.1,h.2.1⟩)
    ⟨K,fun w F hF => hK w F (fun p hp => ⟨(hF p hp).1.1,(hF p hp).2,(hF p hp).1.2.2 (hF p hp).2⟩)⟩
  exact calibrated_transfer_of_row_extensions (fun {_} => P) 4 extn hε hu fam

end EllipsoidFitting.Roadmap.ProfileEscape
