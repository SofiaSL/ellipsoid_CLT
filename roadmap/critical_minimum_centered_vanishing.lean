import roadmap.critical_first_copy_orientation
import roadmap.critical_survivor_middle_count

/-!
At trace order `2*q` and dimension deficit `z`, at most `2*(z-q)` copies can be centered.
Backtracking repeats every positive head coordinate in the adjacent first tail block.
Centering forces a mate outside that pair, so one of its blocks contains both a middle row
and a middle column. Summing the excess incidence cost gives the count at every tail length.
At minimum deficit the all-uncentered sector is the only one that contributes.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin HorizontalChainMoments BipartiteShape

/-- The trace boundary budget is saturated at minimum deficit for every tail length. -/
theorem minimum_survivor_saturated {q n d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ)) :
    2*q*(n+2) + middleStepCount X.pattern = weightedMiddleTotal X.pattern + 2 := by
  have hs := (minimum_survivor_geometry hd C X hterm hz).2.1
  have hp := overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness
  have hw := weightedMiddleTotal_eq_deficit X.trees d X.pattern hp
  rw [hz] at hw
  rw [hs]
  zify
  push_cast at hw ⊢
  linarith

section Transport
variable {K k : ℕ} (α : Fin K → BipartiteShape) {τ : Fin k → BipartiteShape}
  (p : TraceOverlapPattern τ) (place : Fin K → Fin k) (b : Bool)
  (R : ∀ j, Iso (orientedShapes α b j) (τ (place j)))

private noncomputable def placedRow (u : SquareOccurrence α) : SquareOccurrence τ :=
  let v := orientedSquareEquiv α b u
  ⟨place v.1, (R v.1).square v.2⟩

private noncomputable def placedColumn (u : CircleOccurrence α) : CircleOccurrence τ :=
  let v := orientedCircleEquiv α b u
  ⟨place v.1, (R v.1).circle v.2⟩

/-- Read active coordinates in native factor order, including on a reversed copy. -/
private theorem active_iff_native (j : Fin K) (s : Quotient p.square) (c : Quotient p.circle) :
    ActiveCoordinateAt p s c (place (if b then j.rev else j)) ↔
      ∃ a e, 0 < (α j).index a e ∧
        Quotient.mk p.square (placedRow α place b R ⟨j, a⟩) = s ∧
        Quotient.mk p.circle (placedColumn α place b R ⟨j, e⟩) = c := by
  cases b
  · change ActiveCoordinateAt p s c (place j) ↔ ∃ a e, 0 < (α j).index a e ∧
      Quotient.mk p.square ⟨place j, (R j).square a⟩ = s ∧
      Quotient.mk p.circle ⟨place j, (R j).circle e⟩ = c
    constructor
    · rintro ⟨a, e, h, hs, hc⟩
      refine ⟨(R j).square.symm a, (R j).circle.symm e, ?_, ?_, ?_⟩
      · have he := (R j).edge ((R j).square.symm a) ((R j).circle.symm e)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
        exact h.trans_eq he
      · simpa using hs
      · simpa using hc
    · rintro ⟨a, e, h, hs, hc⟩
      exact ⟨_, _, h.trans_eq ((R j).edge a e).symm, hs, hc⟩
  · obtain ⟨l, rfl⟩ := Fin.rev_involutive.surjective j
    have hr (a : Fin (α l.rev).squares) :
        orientedSquareEquiv α true ⟨l.rev, a⟩ = ⟨l, a⟩ :=
      ((reindexSquareOccurrence α Fin.revPerm).symm_apply_eq).mpr rfl
    have hc (e : Fin (α l.rev).circles) :
        orientedCircleEquiv α true ⟨l.rev, e⟩ = ⟨l, e⟩ :=
      ((reindexCircleOccurrence α Fin.revPerm).symm_apply_eq).mpr rfl
    have hrow (a : Fin (α l.rev).squares) :
        placedRow α place true R ⟨l.rev, a⟩ = ⟨place l, (R l).square a⟩ :=
      congrArg (fun z : SquareOccurrence (orientedShapes α true) =>
        (⟨place z.1, (R z.1).square z.2⟩ : SquareOccurrence τ)) (hr a)
    have hcol (e : Fin (α l.rev).circles) :
        placedColumn α place true R ⟨l.rev, e⟩ = ⟨place l, (R l).circle e⟩ :=
      congrArg (fun z : CircleOccurrence (orientedShapes α true) =>
        (⟨place z.1, (R z.1).circle z.2⟩ : CircleOccurrence τ)) (hc e)
    simp only [ite_true, Fin.rev_rev, hrow, hcol]
    constructor
    · rintro ⟨a, e, h, hs, ht⟩
      refine ⟨(R l).square.symm a, (R l).circle.symm e, ?_, ?_, ?_⟩
      · have he := (R l).edge ((R l).square.symm a) ((R l).circle.symm e)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
        exact h.trans_eq he
      · simpa using hs
      · simpa using ht
    · rintro ⟨a, e, h, hs, ht⟩
      exact ⟨_, _, h.trans_eq ((R l).edge a e).symm, hs, ht⟩

end Transport


open private atPos atPos_inj from roadmap.critical_remainder_first_centering

/-- The backtracking relation identifies the active Fourier coordinates of the original
head and the first tail tree, including when the chronological copy is reversed. -/
theorem centered_pair_same_active {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip C : Fin c → Bool) (p : TraceOverlapPattern (Shapes ts))
    (hsec : recoveredPatternSector ts C flip p) (i : Fin c) (hi : C i = true)
    (s : Quotient p.square) (t : Quotient p.circle) :
    ActiveCoordinateAt p s t (atPos flip i 0) ↔
      ActiveCoordinateAt p s t (atPos flip i 1) := by
  let α := headOriginalShapes (horizontalSourceShape ts flip i) (horizontalTailShapes ts flip i)
  let place := fun j : Fin (n+2) => finProdFinEquiv (i, j)
  let R := recoveredFactorIso ts flip i
  have h := (hsec i).2
  rw [ite_eq_left hi] at h
  obtain ⟨E, hs, hc⟩ := h
  rw [show atPos flip i 0 = place (if flip i then (0 : Fin (n+2)).rev else 0) from rfl,
    show atPos flip i 1 = place (if flip i then (1 : Fin (n+2)).rev else 1) from rfl,
    active_iff_native α p place (flip i) R, active_iff_native α p place (flip i) R]
  constructor
  · rintro ⟨a, e, hpos, ha, he⟩
    exact ⟨E.square a, E.circle e, hpos.trans_eq (E.edge a e).symm,
      (Quotient.sound (hs a)).symm.trans ha, (Quotient.sound (hc e)).symm.trans he⟩
  · rintro ⟨a, e, hpos, ha, he⟩
    let u := E.square.symm a
    let v := E.circle.symm e
    have hu : E.square u = a := E.square.apply_symm_apply a
    have hv : E.circle v = e := E.circle.apply_symm_apply e
    have hdeg := E.edge u v
    rw [hu, hv] at hdeg
    have hrow := hs u
    have hcol := hc v
    rw [hu] at hrow
    rw [hv] at hcol
    exact ⟨u, v, hpos.trans_eq hdeg, (Quotient.sound hrow).trans ha, (Quotient.sound hcol).trans he⟩

/-- In a surviving centered copy, one of its two paired blocks contains a middle
row and a middle column from the same coordinate. -/
private theorem centered_heavy_block {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (C flip : Fin c → Bool) (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p)
    (hsec : recoveredPatternSector ts C flip p)
    (hdisj : Disjoint (uniformBlockMarks (fun i => if C i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) W))
    (i : Fin c) (hi : C i = true) :
    ∃ j, (finProdFinEquiv.symm j).1 = i ∧
      3 ≤ 2 * (middleSquares p j).card + (middleCircles p j).card := by
  obtain ⟨a, ha, hm₀, hm₁⟩ := oriented_centered_pair_crossing_slot W C flip hdisj i hi
  let s := Quotient.mk p.square ⟨a.1.1, a.1.2.1⟩
  let t := Quotient.mk p.circle ⟨a.1.1, a.1.2.2⟩
  let x := (W.mate a).1.1
  let P := atPos (n:=n) flip i
  have ha' : ActiveCoordinateAt p s t a.1.1 := ⟨_, _, a.2.pos, rfl, rfl⟩
  have hm : ActiveCoordinateAt p s t x :=
    ⟨_, _, (W.mate a).2.pos, W.mate_square_class a, W.mate_circle_class a⟩
  have he := centered_pair_same_active ts flip C p hsec i hi s t
  obtain ⟨h₀, h₁⟩ : ActiveCoordinateAt p s t (P 0) ∧ ActiveCoordinateAt p s t (P 1) := by
    rcases ha with h | h
    · rw [h] at ha'
      exact ⟨ha', he.mp ha'⟩
    · rw [h] at ha'
      exact ⟨he.mpr ha', ha'⟩
  have hpos (j : Fin (n+2)) : (finProdFinEquiv.symm (P j)).1 = i := by
    simp [P, atPos]
  have hne₀ : x.val ≠ (P 0).val := fun h => hm₀ (Fin.ext h)
  have hne₁ : x.val ≠ (P 1).val := fun h => hm₁ (Fin.ext h)
  have hadj : (P 0).val + 1 = (P 1).val ∨ (P 1).val + 1 = (P 0).val := by
    cases hflip : flip i
    · left
      simp only [P, atPos, orientedPairPosition, hflip, Bool.false_eq_true, ite_false]
      change 0 + (n+2)*i.val + 1 = 1 + (n+2)*i.val
      omega
    · right
      simp only [P, atPos, orientedPairPosition, hflip, ite_true]
      change (n+2-(1+1)) + (n+2)*i.val + 1 = (n+2-(0+1)) + (n+2)*i.val
      omega
  rcases hadj with h | h
  · have h01 : P 0 < P 1 := Fin.lt_def.mpr (by omega)
    by_cases hx : x < P 0
    · exact ⟨_, hpos 0, active_three_block_weight ts p s t hx h01 hm h₀ h₁⟩
    · have h1x : P 1 < x := Fin.lt_def.mpr (by simp only [Fin.lt_def] at hx; omega)
      exact ⟨_, hpos 1, active_three_block_weight ts p s t h01 h1x h₀ h₁ hm⟩
  · have h10 : P 1 < P 0 := Fin.lt_def.mpr (by omega)
    by_cases hx : x < P 1
    · exact ⟨_, hpos 1, active_three_block_weight ts p s t hx h10 hm h₁ h₀⟩
    · have h0x : P 0 < x := Fin.lt_def.mpr (by simp only [Fin.lt_def] at hx; omega)
      exact ⟨_, hpos 0, active_three_block_weight ts p s t h10 h0x h₁ h₀ hm⟩

open private boundary_index_sum from roadmap.critical_first_copy_orientation
open private deficit_of_nonzero from roadmap.critical_minimum_deficit

/-- Each centered copy uses one additional unit of weighted middle incidence, beyond
the baseline for the actual middle steps. -/
theorem centered_count_add_middle_le_twice_deficit {q n d m : ℕ} (hd : 0 < d)
    {f : DerivationTree →₀ ℝ} (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) :
    (((Finset.univ.filter (fun i => C i = true)).card + middleStepCount X.pattern : ℕ) : ℤ)
      ≤ 2 * dimensionDeficit X.trees X.pattern := by
  classical
  let k := 2*q*(n+2)
  let p := X.pattern
  let I := Finset.univ.filter (fun i => C i = true)
  have hp := overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness
  have hw := weightedMiddleTotal_eq_deficit X.trees d X.pattern hp
  by_cases hk : 0 < k
  · dsimp only [signedCollisionTerm] at hterm
    split_ifs at hterm with hkeep
    case neg => exact (hterm rfl).elim
    let T := Finset.univ.filter (fun j : Fin k => 3 ≤ 2*(middleSquares p j).card + (middleCircles p j).card)
    have hcard : I.card ≤ T.card := by
      apply (Finset.card_le_card (show I ⊆ T.image (fun j => (finProdFinEquiv.symm j).1) from ?_)).trans
        (Finset.card_image_le)
      intro i hi
      obtain ⟨j, hj, hweight⟩ := centered_heavy_block X.trees C _ p X.witness hkeep.1 hkeep.2 i
        (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hweight⟩, hj⟩
    have hpoint (j : Fin k) :
        (if j ∈ T then 1 else 0) + (1 + (if MiddleBlockStep p j then 1 else 0)) ≤
        2 * (middleSquares p j).card + (middleCircles p j).card + (if j.val=0 then 1 else 0) +
          (if j.val+1=k then 1 else 0) := by
      by_cases hj : j ∈ T
      · have h := (Finset.mem_filter.mp hj).2
        simp only [hj, ite_true]
        split_ifs <;> omega
      · simpa only [hj, ite_false, zero_add] using block_baseline_le_weight X.trees p hp j
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpoint j)
    obtain ⟨h0,h1⟩ := boundary_index_sum hk
    simp only [Finset.sum_add_distrib, h0, h1, Finset.sum_boole, Finset.sum_const, Nat.cast_id,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at hsum
    rw [← Finset.sum_add_distrib] at hsum
    change T.card + (k + middleStepCount p) ≤ weightedMiddleTotal p + 1 + 1 at hsum
    change ((I.card + middleStepCount p : ℕ) : ℤ) ≤ _
    change (weightedMiddleTotal p : ℤ) = (k : ℤ) - 2 + _ at hw
    omega
  · have hq : q = 0 := by
      by_contra h
      have : 0 < 2*q*(n+2) := by positivity
      exact hk this
    subst q
    let _ : IsEmpty (Fin k) := ⟨fun j => hk (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
    have hmid : middleStepCount p = 0 := by simp [middleStepCount]
    change ((I.card + middleStepCount p : ℕ) : ℤ) ≤ _
    have hI : I.card = 0 := by simp [I]
    rw [hI, hmid]
    have hz := deficit_of_nonzero hd f C X hterm
    omega

/-- At trace order `q` and deficit `z`, at most `2(z-q)` copies can be centered. -/
theorem centered_count_le_twice_excess {q n d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) :
    ((Finset.univ.filter (fun i => C i = true)).card : ℤ) ≤
      2 * (dimensionDeficit X.trees X.pattern - (q : ℤ)) := by
  have h := centered_count_add_middle_le_twice_deficit hd C X hterm
  have hm := twice_order_le_survivor_middleStepCount hd C X hterm
  omega

/-- Every nonzero minimum-deficit term comes from the sector with all copies uncentered,
at every trace order and every positive tail length. -/
theorem minimum_sector_eq_false {q n d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ)) :
    C = fun _ => false := by
  classical
  have h := centered_count_le_twice_excess hd C X hterm
  rw [hz, sub_self, mul_zero] at h
  have hempty : (Finset.univ.filter (fun i => C i = true)) = ∅ := Finset.card_eq_zero.mp (by omega)
  funext i
  cases hi : C i with
  | false => rfl
  | true =>
    have hmem : i ∈ Finset.univ.filter (fun j => C j = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hempty] at hmem
    exact (Finset.notMem_empty i hmem).elim

end EllipsoidFitting.Roadmap.ShortCollision
