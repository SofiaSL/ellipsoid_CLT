import roadmap.critical_first_unmarked_ideal_mass

/-! # Ideal refinements of arbitrary first-location patterns

A pattern admits a zero-deficit unmarked Wick quotient exactly when its
relations contain an ideal overlap's relations. Coarsenings of ideal overlaps
also have a direct physical estimate on the full positive-excess sector. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision MinimalMarkedWick VerticalTailVariance
open private noMarks noMarks_realized from roadmap.critical_nonback_deficit_mass
open private ideals ideals_card ideal_cover from roadmap.critical_first_unmarked_ideal_mass
open private calibrated_merge_scale scale from roadmap.critical_first_excess_coarsening_mass
open private calibrated_duplicate_ratio from roadmap.critical_first_primitive_excess_count
open private old_le_costed from roadmap.critical_first_costed_excess_matchings
private abbrev Trees := Fin 16 → DerivationTree
private abbrev Pat (ts : Trees) := TraceOverlapPattern (Shapes ts)
private noncomputable abbrev slack := sevenFourthsMomentSlack (201/100)

private theorem lift_mates {ts : Trees} {b p : Pat ts} (ref : FirstPatternRefines b p) (V : OverlapWickWitness b) :
    ∃ W : OverlapWickWitness p, ∀ a, W.mate a = V.mate a := by
  let M := (overlapWickGlobalPairingEquiv b V).val
  have ok : Wick.PreservesPartition (fun a : FourierSlotOccurrence (Shapes ts) => overlapCoordinateOf p a.1) M := by
    intro a
    dsimp only [M]
    rw [overlapWickGlobalPairingEquiv_mate]
    exact Prod.ext (Quotient.sound (ref.1 (Quotient.exact (V.mate_square_class a))))
      (Quotient.sound (ref.2 (Quotient.exact (V.mate_circle_class a))))
  let W := (overlapWickGlobalPairingEquiv p).symm ⟨M,ok⟩
  refine ⟨W,fun a => ?_⟩
  have h := congrArg (fun z : {P : Wick.Pairing (fun a : FourierSlotOccurrence (Shapes ts) => a.1) //
       Wick.PreservesPartition (fun a => overlapCoordinateOf p a.1) P} => z.val.val a)
    ((overlapWickGlobalPairingEquiv p).apply_symm_apply ⟨M,ok⟩)
  change (overlapWickGlobalPairingEquiv p W).val.val a = (overlapWickGlobalPairingEquiv b V).val.val a at h
  simpa only [overlapWickGlobalPairingEquiv_mate] using h

/-- Every ideal refinement is the actual unmarked quotient of a witness on
the coarser pattern. There is no additional compatibility condition on the
original choice of witness. -/
theorem first_admits_ideal_iff_refines {ts : Trees} (p : Pat ts) :
    FirstAdmitsIdealWick p ↔ ∃ b : IdealOverlap ts 1, FirstPatternRefines b.val p := by
  constructor
  · intro h
    obtain ⟨W,hw⟩ := ideal_cover h
    exact ⟨⟨_,(Finset.mem_filter.mp hw).2⟩,pattern_le_original W (noMarks ts) (noMarks_realized ts p)⟩
  · rintro ⟨b,ref⟩
    obtain ⟨V⟩ := nonempty_overlapWickWitness_of_moment_ne_zero 1 _ b.property.1
    obtain ⟨W,hw⟩ := lift_mates ref V
    let q := firstUnmarkedWickQuotient W
    have hqb : FirstPatternRefines q b.val := pattern_le_of_generators W (noMarks ts) (noMarks_realized ts p) b.val
      (fun a => hw a ▸ Quotient.exact (V.mate_square_class a))
      (fun a => hw a ▸ Quotient.exact (V.mate_circle_class a)) (noMarks_realized ts b.val)
    have live : OverlapWickWitness q := MinimalMarkedWick.witness W (noMarks ts) (noMarks_realized ts p)
    have nonneg := dimensionDeficit_nonneg ts 1 q (overlapMoment_ne_zero_of_witness ts (by decide) q live)
    have eq : q=b.val := first_pattern_eq_of_refines_deficit hqb (b.property.2.trans_le nonneg)
    exact ⟨W,(congrArg (dimensionDeficit ts) eq).trans b.property.2⟩

/-- Direct count of all positive excess patterns admitting an ideal witness,
including those outside the coarsenings of intrinsically minimal ideal generators. -/
theorem first_ideal_coarsenings_card (ts : Trees) (j : ℕ) (F : Finset (Pat ts))
    (all : ∀ p ∈ F, FirstAdmitsIdealWick p) :
    (F.filter (fun p => dimensionDeficit ts p ≤ (5+j:ℕ))).card ≤
      2^16*firstMatchingBudget ts*(scale ts)^(2*(5+j)) := by
  let G (b : Pat ts) := Finset.univ.filter fun p : Pat ts =>
    b.square ≤ p.square ∧ b.circle ≤ p.circle ∧ dimensionDeficit ts p ≤ dimensionDeficit ts b+(5+j:ℕ)
  have sub : F.filter (fun p => dimensionDeficit ts p ≤ (5+j:ℕ)) ⊆ (ideals ts).biUnion G := by
    intro p hp
    obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hp
    obtain ⟨b,hr,hc⟩ := (first_admits_ideal_iff_refines p).mp (all p hp)
    exact Finset.mem_biUnion.mpr ⟨b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.property⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,hc,by simpa only [b.property.2,zero_add] using hz⟩⟩
  apply ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans
  calc
    _ ≤ ∑ _b ∈ ideals ts, (scale ts)^(2*(5+j)) :=
      Finset.sum_le_sum (fun b _ => first_pattern_coarsenings_card ts b (5+j))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (ideals_card ts)

/-- All positive physical patterns above any ideal refinement, with all their
Wick multiplicities, have mass at most O(d^(-4+10κ)). -/
theorem calibrated_first_ideal_refinements {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns slack d T w) →
      (∀ w p, p ∈ P w → FirstAdmitsIdealWick p) →
      |firstSelectedExcess slack d (m d) T f P| ≤ B*(d:ℝ)^(-(1519/480:ℝ)) := by
  let power : ℝ := 1519/480
  obtain ⟨C,hC,size⟩ := calibrated_merge_scale 10 hε hu fam
  let M : ℝ := 2*(2^16)*C
  have hm : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨B,hB,pay⟩ := calibrated_first_excess_costed_matching_budget hε hu fam power M hm
  refine ⟨B,hB,?_⟩
  filter_upwards [pay,size,calibrated_duplicate_ratio hε hu fam] with d pay size ratio f₀ keep _ f T P live cover
  apply pay keep T P live
  intro w
  let ts := fun i => (w i).val
  let X := scale ts
  let cap := firstMatchingBudget ts
  have available (i) : ts i ∈ f₀.support := (Finset.mem_filter.mp (w i).property).1
  have st := size ts available
  have ratio' := ratio ts available
  have price : 10*exponent slack = 4-power := by norm_num [exponent,slack,sevenFourthsMomentSlack,min_def,power]
  change (X:ℝ)^10 ≤ C*(d:ℝ)^(10*exponent slack) at st
  rw [price] at st
  have geometry := first_excess_geometric_word_price d ts (2^16*cap*X^10) (X^2) (P w)
  apply (geometry ?_ ?_ (by simpa only [Nat.cast_pow,X,scale] using ratio')).trans
  · have hcap : (cap:ℝ) ≤ firstCostedExcessMatchingBudget ts := by
      exact_mod_cast (Nat.le_add_right (firstMatchingBudget ts) (firstStemMatchingBudget ts)).trans (old_le_costed ts)
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    calc
      2*((2:ℝ)^16*cap*X^10) ≤ 2*((2:ℝ)^16*cap*(C*(d:ℝ)^(4-power))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left st (by positivity)) (by norm_num)
      _ = M*(d:ℝ)^(4-power)*cap := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap (mul_nonneg hm (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro p hp
    have hh := live w hp
    simp only [firstUnpaidExcessPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at hh
    obtain ⟨_,W,hW⟩ := hh
    exact hW.2.1
  · intro j
    apply (first_ideal_coarsenings_card ts j (P w) (cover w)).trans_eq
    change 2^16*cap*X^(2*(5+j)) = _
    rw [Nat.mul_add,pow_add,pow_mul]
    ring

end EllipsoidFitting.Roadmap.ProfileEscape
