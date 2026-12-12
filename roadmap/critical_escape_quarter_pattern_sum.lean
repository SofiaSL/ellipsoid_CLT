import roadmap.critical_minimum_wick_factorial
import roadmap.critical_escape_quarter_incidence_horizon

/-! # A pattern sum for the signed minimum-deficit remainder

At fourth order a surviving minimum-deficit pattern has two equal native table
degrees at every occupied coordinate. Those degrees are one or two. Each
coordinate with degree two gives two choices of Wick pairing, and every other
coordinate gives one. Thus the signed sum can be evaluated over words and
overlap patterns with an explicit power of two as the entire Wick multiplicity.
-/

open Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private coordColor coord_group_iff from graph.polynomial.horizontal.chain_factorials

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}

/-- At each occupied cell two distinct source or complete-tail groups have the same
positive degree and the other six groups have degree zero. Empty cells are allowed. -/
def HasPairedDegrees (p : TraceOverlapPattern (Shapes ts)) : Prop :=
  ∀ x : OverlapCoordinate p, ∃ u v : ProfileGroup, u ≠ v ∧
    chainTableDegree (alternatingFlip 2) x v = chainTableDegree (alternatingFlip 2) x u ∧
    ∀ w, w ≠ u → w ≠ v → chainTableDegree (alternatingFlip 2) x w = 0

/-- Number of quotient coordinates carrying a degree-two Hermite factor. -/
noncomputable def doubleDegreeCells (p : TraceOverlapPattern (Shapes ts)) : ℕ :=
  (Finset.univ.filter fun x : OverlapCoordinate p => ∃ u, chainTableDegree (alternatingFlip 2) x u = 2).card

/-- The degree test suffices to count the pairings, even when the input consists
only of a pattern, without a preselected witness. -/
theorem paired_degree_contraction_count {p : TraceOverlapPattern (Shapes ts)} {C : Fin 4 → Bool}
    (hsector : recoveredPatternSector ts C (alternatingFlip 2) p) (H : HasPairedDegrees p) :
    overlapContractionCount p = 2 ^ doubleDegreeCells p := by
  classical
  let flip := alternatingFlip 2
  have hcell (x : OverlapCoordinate p) : overlapCoordinateContractions p x =
      if ∃ w, chainTableDegree flip x w = 2 then 2 else 1 := by
    obtain ⟨u,v,huv,he,hs⟩ := H x
    let color := coordColor flip x
    let A := fun w => {a : CoordinateSlots p x.1 x.2 // color a = w}
    have hcover (a : CoordinateSlots p x.1 x.2) : color a = u ∨ color a = v := by
      by_contra! hn
      have hzero := hs (color a) hn.1 hn.2
      have hpos : 0 < Nat.card (A (color a)) :=
        Nat.card_pos_iff.mpr ⟨⟨⟨a,rfl⟩⟩,inferInstance⟩
      exact (Nat.ne_of_gt hpos) hzero
    let E := (Wick.recolorEquiv (fun a : CoordinateSlots p x.1 x.2 => a.1) color
      (coord_group_iff hsector x)).trans (Wick.twoFiberPairingEquiv color u v huv hcover)
    let e : A u ≃ A v := Fintype.equivOfCardEq (by
      rw [←Nat.card_eq_fintype_card, ←Nat.card_eq_fintype_card]; exact he.symm)
    have hfac : overlapCoordinateContractions p x = (chainTableDegree flip x u).factorial :=
      (Nat.card_congr (E.trans (Equiv.equivCongr (Equiv.refl (A u)) e.symm))).trans Nat.card_perm
    have htwo : (∃ w, chainTableDegree flip x w = 2) ↔ chainTableDegree flip x u = 2 := by
      constructor
      · rintro ⟨w,hw⟩
        by_cases hu : w = u
        · exact hu ▸ hw
        by_cases hv : w = v
        · exact (he.symm.trans (hv ▸ hw))
        exact (by have hz := hs w hu hv; change chainTableDegree flip x w = 0 at hz; omega : False).elim
      · exact fun h => ⟨u,h⟩
    rw [hfac, if_congr htwo rfl rfl]
    have hb := chainTableDegree_le_two hsector x u
    change chainTableDegree flip x u ≤ 2 at hb
    have small (a : ℕ) (ha : a ≤ 2) : a.factorial = if a = 2 then 2 else 1 := by
      interval_cases a <;> decide
    exact small _ hb
  unfold overlapContractionCount doubleDegreeCells
  calc
    _ = ∏ x : OverlapCoordinate p, (if ∃ w, chainTableDegree flip x w = 2 then 2 else 1 : ℕ) :=
      Finset.prod_congr rfl fun x _ => hcell x
    _ = _ := by rw [← Finset.prod_filter, Finset.prod_const]

private theorem live_has_paired_degrees {m d : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m (fun _ => false) X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern = 2) : HasPairedDegrees X.pattern := by
  intro x
  obtain ⟨u,v,huv,_,he,hs⟩ := minimum_paired_fourier_coordinate hd _ X hlive hz x
  exact ⟨u,v,huv,he,hs⟩

/-- Exact signed pattern expansion for any word and pattern restrictions supported
at deficit two. The Wick witnesses are summed within the uncentered sector. -/
theorem uncentered_minimum_fourth_eq_pattern_sum {m d : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (P : ∀ w : Fin (4*(n+2)) → f.support, TraceOverlapPattern (Shapes (fun i => (w i).val)) → Prop)
    (hP : ∀ w p, P w p → (dimensionDeficit (fun i => (w i).val) p).toNat = 2) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if P X.1 X.pattern then collisionFourthTerm d m (fun _ => false) X else 0) =
    ∑ w : Fin (4*(n+2)) → f.support, ∑ p : TraceOverlapPattern (Shapes (fun i => (w i).val)),
      if P w p ∧ recoveredPatternSector (fun i => (w i).val) (fun _ => false) (alternatingFlip 2) p ∧
          HasPairedDegrees p then
        (∏ i, f (w i).val) * actualWickLabelFactor (fun i => (w i).val) d m p * (2:ℝ) ^ doubleDegreeCells p
      else 0 := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hkeep : P w p ∧ recoveredPatternSector (fun i => (w i).val) (fun _ => false) (alternatingFlip 2) p
  · by_cases hbal : HasPairedDegrees p
    · simp only [hkeep.1, hkeep.2, hbal, and_self, ite_true,
        SupportedOriginalWickInput.pattern, SupportedOriginalWickInput.trees, collisionFourthTerm_uncentered]
      change (∑ _ : OverlapWickWitness p, (∏ i, f (w i).val) *
        actualWickLabelFactor (fun i => (w i).val) d m p) = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        overlapWickWitness_card, paired_degree_contraction_count hkeep.2 hbal]
      push_cast
      ring
    · rw [ite_eq_right (fun h => hbal h.2.2)]
      apply Finset.sum_eq_zero
      intro W _
      let X : SupportedOriginalWickInput f (4*(n+2)) := ⟨w,p,W⟩
      change (if P w p then collisionFourthTerm d m (fun _ => false) X else 0) = 0
      rw [ite_eq_left hkeep.1]
      by_contra hne
      have hz := hP w p hkeep.1
      exact hbal (live_has_paired_degrees hd X hne (by
        change dimensionDeficit (fun i => (w i).val) p = 2
        omega))
  · rw [ite_eq_right (fun h => hkeep ⟨h.1,h.2.1⟩)]
    apply Finset.sum_eq_zero
    intro W _
    rw [collisionFourthTerm_uncentered]
    split_ifs <;> simp_all [SupportedOriginalWickInput.pattern]

/-- Exact signed pattern expansion for any word and pattern restrictions supported
at deficit two. All Wick witnesses and the sixteen centering sectors have been summed. -/
theorem minimum_fourth_eq_pattern_sum {m d : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (P : ∀ w : Fin (4*(n+2)) → f.support, TraceOverlapPattern (Shapes (fun i => (w i).val)) → Prop)
    (hP : ∀ w p, P w p → (dimensionDeficit (fun i => (w i).val) p).toNat = 2) :
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if P X.1 X.pattern then collisionFourthTerm d m C X else 0) =
    ∑ w : Fin (4*(n+2)) → f.support, ∑ p : TraceOverlapPattern (Shapes (fun i => (w i).val)),
      if P w p ∧ recoveredPatternSector (fun i => (w i).val) (fun _ => false) (alternatingFlip 2) p ∧
          HasPairedDegrees p then
        (∏ i, f (w i).val) * actualWickLabelFactor (fun i => (w i).val) d m p * (2:ℝ) ^ doubleDegreeCells p
      else 0 := by
  rw [minimum_fourth_masked_eq_uncentered hd (fun X => P X.1 X.pattern) (fun X => hP X.1 X.pattern)]
  exact uncentered_minimum_fourth_eq_pattern_sum hd f P hP

/-- Total multiplicity and label weight of the allowed overlap patterns of one
chronological word. This depends only on the word and the physical parameters. -/
noncomputable def quarterWordPatternMass (δ : ℕ → ℝ) (T d m s : ℕ)
    (ts : Fin (4*((s-2+1)+2)) → DerivationTree) : ℝ :=
  ∑ p : TraceOverlapPattern (Shapes ts),
    if quarterIncidenceHorizonFits δ T d s p ∧
        recoveredPatternSector ts (fun _ => false) (alternatingFlip 2) p ∧ HasPairedDegrees p then
      actualWickLabelFactor ts d m p * (2:ℝ) ^ doubleDegreeCells p
    else 0

theorem quarterWordPatternMass_nonneg (δ : ℕ → ℝ) (T d m s : ℕ)
    (ts : Fin (4*((s-2+1)+2)) → DerivationTree) : 0 ≤ quarterWordPatternMass δ T d m s ts := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact mul_nonneg (actualWickLabelFactor_nonneg ts d m p) (by positivity)
  · exact le_rfl

/-- In the late remainder the sign comes entirely from the product of the
tree coefficients. All accepted patterns of the same word have positive or zero weight. -/
noncomputable def quarterPatternSum (δ : ℕ → ℝ) (T d m s : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Fin (4*((s-2+1)+2)) → f.support,
    (∏ i, f (w i).val) * quarterWordPatternMass δ T d m s (fun i => (w i).val)

/-- The pattern sum equals the signed Wick sum at the physical cutoff, with the
same coefficients and exact labels on each word. -/
theorem quarterIncidenceHorizonStratum_eq_pattern_sum (δ : ℕ → ℝ) (T d m s : ℕ) (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) : quarterIncidenceHorizonStratum δ T d m s f = quarterPatternSum δ T d m s f := by
  let P := fun (w : Fin (4*((s-2+1)+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val))) =>
    quarterIncidenceHorizonFits δ T d s p
  have hP (w p) (h : P w p) : (dimensionDeficit (fun i => (w i).val) p).toNat = 2 := h.1.1
  have hw := uncentered_minimum_fourth_eq_pattern_sum (n:=s-2+1) (m:=m) hd f P hP
  unfold quarterIncidenceHorizonStratum quarterPatternSum
  convert hw using 1
  · apply Finset.sum_congr rfl
    intro X _
    split_ifs <;> simp_all only [P]
  · apply Finset.sum_congr rfl
    intro w _
    rw [quarterWordPatternMass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp_all only [P, mul_zero, mul_assoc]

/-- A summable fourth-root upper bound on the explicit pattern sum proves the
full quarter-schedule horizontal escape estimate. -/
theorem calibrated_quarter_escape_of_pattern_sum {α β : ℝ} (hα : 0 ≤ α) (hα' : 57*α < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1/28) (δ : ℕ → ℝ)
    (hδ : ∀ k ∈ Finset.Icc 16 22, 0 ≤ δ k ∧ 96*δ k + (k:ℝ) < 24)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), 0 ≤ b d s ∧
      quarterPatternSum δ ⌊(d:ℝ)^α⌋₊ d (m d) s
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d : ℕ => ∑ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), b d s)
      atTop (𝓝 0)) :
    RandomEscapeGood (1/4) m c (witness (ε:=1/4) (by norm_num) (by norm_num)).size := by
  apply calibrated_quarter_escape_of_incidence_horizons hα hα' hβ hβ' δ hδ fam b _ hlim
  filter_upwards [hb, eventually_gt_atTop (0:ℕ)] with d h hd
  simpa only [quarterIncidenceHorizonStratum_eq_pattern_sum δ _ d _ _ hd] using h

end EllipsoidFitting.Roadmap.ProfileEscape
