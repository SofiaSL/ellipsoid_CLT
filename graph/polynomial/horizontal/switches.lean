import graph.polynomial.critical_mass
import graph.polynomial.collision.critical_fourth
import graph.polynomial.horizontal.chain_pairs
import graph.supported_wick_deficit_partition
import quantitative.polynomial
import graph.defect_port_cut
import graph.critical.repeated_circle_completion

/-!
# Switches

This module collects the following parts, each in its own section:

- `short`: Operator concentration for the horizontal collision with short individual trees
- `long`: Removing all short-tree collisions from the horizontal probability estimate
- `switches`: Changes of partner along an internal circle
-/

/-! ## `short` -/

section

/-! # Operator concentration for the horizontal collision with short individual trees

The number of factors in each word ranges over the full polynomial horizon.
The four-copy expansion and the marked count sum all dimension deficits. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision ActualOrientedIntervals MinimalMarkedWick HorizontalJoin VerticalTailVariance

local notation "J" => polynomialEscapeLength polynomialDegree
local notation "T" => horizontalLogCutoff
local notation "K" => polynomialDegree

set_option maxHeartbeats 1200000 in
private theorem short_sector_le {d m n : ℕ} (hd : 0 < d) {γ : ℝ}
    (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (hg : 1/4 ≤ γ) (hu : γ ≤ 3/4)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T d) (hV : orderedMass γ f ≤ 1)
    (C : Fin 4 → Bool) (hn : n ≤ J d) (hb : horizontalLogCountBase d ≤ (d:ℝ)^(1/3:ℝ))
    (hhalf : (d:ℝ)^(-(2/3):ℝ) ≤ 1/2) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)), collisionFourthTerm d m C X) ≤
      2*(d:ℝ)^(-(1/3):ℝ) := by
  classical
  let V := 3*T d+1
  let flip := alternatingFlip 2
  let marks := fun code : Fin 4 → LiteralIntervalMarkCode (n+1) V => rectangularEndpointMarkFamily (n:=n) flip code
  let P := fun X : SupportedOriginalWickInput f (4*(n+2)) => collisionFourthTerm d m C X ≠ 0
  have hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ V := by
    intro t ht
    rw [Cactus.encode_vertexCount]
    dsimp only [V]
    have := hcost t ht
    omega
  have hP (X) (hx : P X) : 0 ≤ dimensionDeficit X.trees X.pattern ∧
      2 ≤ (dimensionDeficit X.trees X.pattern).toNat := by
    have hz := collisionFourthTerm_deficit hd C X hx
    omega
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hpt (z : ℕ) (hz : 2 ≤ z) :
      (∑ X : SupportedOriginalWickInput f (4*(n+2)), @ite ℝ (P X ∧ dimensionDeficit X.trees X.pattern=(z:ℤ)) (Classical.propDecidable _)
        (supportedOriginalWickWeight d m X) 0) ≤
      (d:ℝ)^(-(1/3):ℝ) * (1/2:ℝ)^(z-2) := by
    have hmarked := @supportedWick_ite_sum_le_property f (4*(n+2)) d m
      (fun X => P X ∧ dimensionDeficit X.trees X.pattern=(z:ℤ))
      (OrientedReferenceMarkedSurvivorProperty (q:=2) (n:=n) (flip:=flip) (d:=d) (δ:=z) marks)
      (orientedReferenceMarkedSurvivorInputFintype f 2 n d z (flip:=flip) marks) (by
        rintro X ⟨hx,he⟩
        dsimp only [P,collisionFourthTerm] at hx
        split_ifs at hx with hs
        · exact recoveredPatternSector_survivor_property (q:=2) (n:=n) (Dv:=V) (δ:=z) f hd X C flip hs.1 hs.2
            (right_ne_zero_of_mul hx) he (fun i => hvertex _ (X.1 i).property)
        · exact (hx rfl).elim)
    have hm := orientedReferenceLiteralMarkedSurvivor_mass_le_ordered (q:=2) (n:=n) («T»:=T d) (Dv:=V) (flip:=flip)
      hd hf (by decide : 0<2) hz (by dsimp [V]; omega) (by omega : n+1 ≤ n+2)
      hvertex hcost (.node 0 []) hcal hg hu hV marks
    apply (hmarked.trans hm).trans
    apply horizontal_stratum_le (j:=J d) (t:=28*T d) hd hz hn le_rfl _ hhalf
    have hVcast : (V:ℝ)+1 = 3*(T d:ℝ)+2 := by dsimp [V]; push_cast; ring
    rw [hVcast]
    exact hb
  calc
    _ ≤ ∑ X : SupportedOriginalWickInput f (4*(n+2)), @ite ℝ (P X) (Classical.propDecidable _) (supportedOriginalWickWeight d m X) 0 := by
      apply Finset.sum_le_sum
      intro X _
      by_cases hp : P X
      · simpa only [ite_eq_left hp] using (le_abs_self _).trans (collisionFourthTerm_abs_le f C X)
      · simp only [ite_eq_right hp]
        exact le_of_eq (not_ne_iff.mp hp)
    _ = _ := supportedWick_property_mass_eq_deficit_partition (d:=d) (m:=m) hcost P hP
    _ ≤ _ := by
      apply finite_low_excess_mass_le (Real.rpow_nonneg hd0.le _) 2 _ (fun _ h => (Finset.mem_Ico.mp h).1)
      intro z hz
      apply le_trans _ (hpt z (Finset.mem_Ico.mp hz).1)
      apply Finset.sum_le_sum
      intro X _
      split_ifs <;> exact le_rfl

/-- Finite fourth-moment bound for short trees at the whole horizontal horizon. -/
theorem horizontal_short_fourth {m : ℕ → ℕ} {γ : ℕ → ℝ} (f : ℕ → DerivationTree →₀ ℝ)
    (hcal : ∀ᶠ d in atTop, (m d:ℝ)/(d:ℝ)^2 = γ d/2 ∧ 1/4 ≤ γ d ∧ γ d ≤ 3/4)
    (hf : ∀ᶠ d in atTop, ∀ t ∈ (f d).support, Cactus.Proper t ∧ t.cost ≤ T d)
    (hm : ∀ᶠ d in atTop, orderedMass (γ d) (f d) ≤ 1) :
    ∀ᶠ d in atTop, randomCollisionFourthMoment d (m d) (J d) (f d) ≤
      32*(J d:ℝ)*(d:ℝ)^(-(1/3):ℝ) := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ), hcal,hf,hm,horizontal_log_budget,
    ht.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with d hd hc hF hM hB hhalf
  unfold randomCollisionFourthMoment
  calc
    _ ≤ ∑ _s ∈ Finset.Ico 1 (J d), 32*(d:ℝ)^(-(1/3):ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      have he := collision_fourth_eq_wick_sum (d:=d) (m:=m d) (f d) (s-1)
      dsimp only at he
      rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hs).1] at he
      rw [he]
      apply (Finset.sum_le_sum (fun C _ => short_sector_le hd hc.1 hc.2.1 hc.2.2 _ (fun t h => (hF t h).1)
        (fun t h => (hF t h).2) hM C (show s-1 ≤ J d by have := (Finset.mem_Ico.mp hs).2; omega) hB.1 hhalf)).trans_eq
      simp [Fintype.card_pi, Finset.prod_const]
      ring
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
      have hJ : ((J d-1:ℕ):ℝ) ≤ J d := by exact_mod_cast Nat.sub_le (J d) 1
      calc
        _ ≤ (J d:ℝ)*(32*(d:ℝ)^(-(1/3):ℝ)) := mul_le_mul_of_nonneg_right hJ (by positivity)
        _ = _ := by ring

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `long` -/

section

/-! # Removing all short-tree collisions from the horizontal probability estimate -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalJoin VerticalTailVariance
local notation "K" => polynomialDegree
local notation "J" => polynomialEscapeLength polynomialDegree

/-- The same coefficients restricted by the individual tree cost. -/
noncomputable def horizontalShortTrees (d : ℕ) (f : DerivationTree →₀ ℝ) : DerivationTree →₀ ℝ :=
  f.filter (fun t => t.cost ≤ horizontalLogCutoff d)

/-- This difference retains words with at least one tree above the cutoff. -/
noncomputable def largeTreeCollision {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  randomCollisionPart f s v - randomCollisionPart (horizontalShortTrees d f) s v

/-- The short part is smaller than the required collision radius by a factor of order K. -/
theorem horizontal_short_collision_probability (m : ℕ → ℕ) {γ : ℕ → ℝ} (f : ℕ → DerivationTree →₀ ℝ)
    (hcal : ∀ᶠ d in atTop, (m d:ℝ)/(d:ℝ)^2 = γ d/2 ∧ 1/4 ≤ γ d ∧ γ d ≤ 3/4)
    (hf : ∀ᶠ d in atTop, ∀ t ∈ (f d).support, Cactus.Proper t)
    (hm : ∀ᶠ d in atTop, orderedMass (γ d) (f d) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      1/(K d:ℝ)^6 < ‖randomCollisionPart (horizontalShortTrees d (f d)) s v‖}) atTop (𝓝 0) := by
  let g := fun d => horizontalShortTrees d (f d)
  have hg : ∀ᶠ d in atTop, ∀ t ∈ (g d).support, Cactus.Proper t ∧ t.cost ≤ horizontalLogCutoff d := by
    filter_upwards [hf] with d h t ht
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp ht
    exact ⟨h t hs,hc⟩
  have hmass : ∀ᶠ d in atTop, orderedMass (γ d) (g d) ≤ 1 := by
    filter_upwards [hm,hcal] with d hv hc
    apply le_trans _ hv
    unfold orderedMass
    calc
      _ = ∑ t ∈ (g d).support, (γ d)^t.cost * ((f d) t)^2 := by
        apply Finset.sum_congr rfl
        intro t ht
        dsimp only [g,horizontalShortTrees]
        rw [Finsupp.filter_apply, ite_eq_left (show t.cost ≤ horizontalLogCutoff d from (Finset.mem_filter.mp ht).2)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ =>
        mul_nonneg (pow_nonneg (by linarith only [hc.2.1]) _) (sq_nonneg _))
  have hfour := horizontal_short_fourth g hcal hg hmass
  have hdec := (tendsto_rpow_neg_atTop longDecay_pos).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := hdec.const_mul (32*2048^24 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_gt_atTop (0:ℕ), polynomialDegree.tendsto_degree.eventually_gt_atTop 0,
    horizontal_log_budget,hfour] with d hd hk hJ hfour
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hk0 : (0:ℝ)< K d := by exact_mod_cast hk
  apply (randomCollision_failure_le_fourth d (m d) (J d) (g d) (by positivity : 0 < 1/(K d:ℝ)^6)).trans
  apply ENNReal.ofReal_le_ofReal
  have hj : (J d:ℝ) ≤ (d:ℝ)^levelExponent := by linarith only [hJ.2]
  calc
    _ = randomCollisionFourthMoment d (m d) (J d) (g d) * (K d:ℝ)^24 := by
      rw [one_div,inv_pow,←pow_mul,div_inv_eq_mul]
    _ ≤ (32*(d:ℝ)^levelExponent*(d:ℝ)^(-(1/3):ℝ)) * (2048*(d:ℝ)^polynomialExponent)^24 := by
      apply mul_le_mul (hfour.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num))
          (Real.rpow_nonneg hd0.le _))) (pow_le_pow_left₀ (Nat.cast_nonneg _) (polynomialDegree.bounds hd).2 _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow,←Real.rpow_natCast ((d:ℝ)^polynomialExponent),←Real.rpow_mul hd0.le]
      have he : (d:ℝ)^levelExponent*(d:ℝ)^(-(1/3):ℝ)*(d:ℝ)^(polynomialExponent*(24:ℕ)) =
          (d:ℝ)^(-longDecay) := by
        rw [←Real.rpow_add hd0,←Real.rpow_add hd0]; congr 1; unfold longDecay; push_cast; ring
      change _ = _ * (d:ℝ)^(-longDecay)
      rw [←he]
      ring

/-- The large-tree part is the remaining horizontal event for the actual witness. -/
theorem horizontal_collision_of_large_tree_remainder (m : ℕ → ℕ) {γ : ℕ → ℝ}
    (f : ℕ → DerivationTree →₀ ℝ)
    (hcal : ∀ᶠ d in atTop, (m d:ℝ)/(d:ℝ)^2 = γ d/2 ∧ 1/4 ≤ γ d ∧ γ d ≤ 3/4)
    (hf : ∀ᶠ d in atTop, ∀ t ∈ (f d).support, Cactus.Proper t)
    (hm : ∀ᶠ d in atTop, orderedMass (γ d) (f d) ≤ 1)
    (hlarge : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      polynomialCollisionRadius K d/2 - 1/(K d:ℝ)^6 < ‖largeTreeCollision (f d) s v‖}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      polynomialCollisionRadius K d/2 < ‖randomCollisionPart (f d) s v‖}) atTop (𝓝 0) := by
  apply failure_tendsto_zero_of_le_add hlarge (horizontal_short_collision_probability m f hcal hf hm)
  apply Eventually.of_forall
  intro d
  apply (measure_mono ?_).trans (measure_union_le _ _)
  rintro v ⟨s,hs,hbad⟩
  by_cases h : polynomialCollisionRadius K d/2 - 1/(K d:ℝ)^6 < ‖largeTreeCollision (f d) s v‖
  · exact Or.inl ⟨s,hs,h⟩
  · right
    refine ⟨s,hs,?_⟩
    have ht := norm_add_le (largeTreeCollision (f d) s v) (randomCollisionPart (horizontalShortTrees d (f d)) s v)
    simp only [largeTreeCollision,sub_add_cancel] at ht
    change ¬ _ < ‖randomCollisionPart (f d) s v - randomCollisionPart (horizontalShortTrees d (f d)) s v‖ at h
    linarith only [ht,le_of_not_gt h,hbad]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `switches` -/

section

/-! # Changes of partner along an internal circle

A circle class with at least three interior appearances spends dimension
deficit, even if it also meets the trace boundary many times. A change
between two different regular row partners must spend this budget or
meet the root of one of the partner trees. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative CorePhysical

variable {k : ℕ} {τ : Fin k → BipartiteShape}

/-- A circle occurrence away from both trace boundaries of its own block. -/
abbrev InteriorOccurrence (τ : Fin k → BipartiteShape) :=
  {a : CircleOccurrence τ // a.2 ≠ (τ a.1).left ∧ a.2 ≠ (τ a.1).right}

private abbrev intRel (p : TraceOverlapPattern τ) : Setoid (InteriorOccurrence τ) :=
  p.circle.comap Subtype.val

private abbrev intBlock (a : InteriorOccurrence τ) : Fin k := a.val.1

/-- Interior occurrences whose class contains at least three interior blocks. -/
noncomputable def interiorTripleOccurrences (p : TraceOverlapPattern τ) :=
  exceptionalOccurrences (intRel p) intBlock

private theorem interior_blocks_subset (p : TraceOverlapPattern τ) (a : InteriorOccurrence τ) :
    appearanceBlocks (intRel p) intBlock (Quotient.mk _ a) ⊆
      appearanceBlocks p.circle Sigma.fst (Quotient.mk _ a.val) := by
  intro i hi
  obtain ⟨b,hb,he⟩ := (mem_appearanceBlocks_iff ..).mp hi
  exact (mem_appearanceBlocks_iff ..).mpr ⟨b.val,hb,Quotient.sound (Quotient.exact he : (intRel p).r b a)⟩

/-- The number of such occurrences is at most twelve times the dimension
deficit, independently of the level and of individual tree sizes. -/
theorem interiorTripleOccurrences_card {ts : Fin k → DerivationTree} (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (hm : overlapMoment d p ≠ 0) :
    ((interiorTripleOccurrences p).card : ℤ) ≤ 12 * dimensionDeficit ts p := by
  let r := intRel p
  let g := @intBlock k (Shapes ts)
  have hinj (a b : InteriorOccurrence (Shapes ts)) (he : g a = g b) (hr : r.r a b) : a=b := by
    rcases a with ⟨⟨i,c⟩,h⟩
    rcases b with ⟨⟨j,e⟩,h'⟩
    change i=j at he
    subst j
    have := p.circle_injective i c e hr
    subst e
    rfl
  have hmap (a : middleOccurrences r g) : a.val.val ∈ middleStepCircleOccurrences p := by
    let x := a.val
    let C := Quotient.mk r x
    have hx := (Finset.mem_filter.mp a.property).2
    change firstAppearance r g C < g x ∧ g x < lastAppearance r g C at hx
    have hsub := interior_blocks_subset p x
    have hf := hsub (Finset.min'_mem (appearanceBlocks r g C) (appearanceBlocks_nonempty ..))
    have hl := hsub (Finset.max'_mem (appearanceBlocks r g C) (appearanceBlocks_nonempty ..))
    have hm' : BlockMiddleCircle p x.val.1 x.val.2 := ⟨(Finset.min'_le _ _ hf).trans_lt hx.1,
      hx.2.trans_le (Finset.le_max' _ _ hl)⟩
    by_contra ha
    rcases (middleCircle_not_middleStep_iff_backbone p x.val.1 x.val.2 hm').mp ha with h | h
    · exact x.property.1 h.2
    · exact x.property.2 h.2
  have he : (middleOccurrences r g).card ≤ (middleStepCircleOccurrences p).card := by
    let f (a : middleOccurrences r g) : middleStepCircleOccurrences p := ⟨a.val.val,hmap a⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hv : a.val.val = b.val.val := congrArg (fun z : middleStepCircleOccurrences p => z.val) hab
      exact Subtype.ext (Subtype.ext hv)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hb := exceptionalOccurrences_card_le_three_middle r g hinj
  change (interiorTripleOccurrences p).card ≤ 3*(middleOccurrences r g).card at hb
  have h := middleStepCircleOccurrences_card_le_four_deficit ts d p hm
  omega

/-- Distinct target blocks for the two sides of an internal circle force
a triple interior appearance or a partner incident at its root. -/
theorem partner_switch_triple_or_root {ts : Fin k → DerivationTree} (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (hm : overlapMoment d p ≠ 0)
    {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (a b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (hi : c ≠ (Shapes ts i).left ∧ c ≠ (Shapes ts i).right)
    (ha : 0 < (Shapes ts i).index a c) (hb : 0 < (Shapes ts i).index b c)
    (ap : appearanceBlocks p.square Sigma.fst (Quotient.mk _ ⟨i,a⟩) = {i,j})
    (bp : appearanceBlocks p.square Sigma.fst (Quotient.mk _ ⟨i,b⟩) = {i,l}) :
    (⟨⟨i,c⟩,hi⟩ : InteriorOccurrence (Shapes ts)) ∈ interiorTripleOccurrences p ∨
      Quotient.mk p.square ⟨j,encodedRootRow ts j⟩ = Quotient.mk _ ⟨i,a⟩ ∨
      Quotient.mk p.square ⟨l,encodedRootRow ts l⟩ = Quotient.mk _ ⟨i,b⟩ := by
  classical
  let x : InteriorOccurrence (Shapes ts) := ⟨⟨i,c⟩,hi⟩
  let r := intRel p
  let g := @intBlock k (Shapes ts)
  let A := appearanceBlocks r g (Quotient.mk r x)
  have occurrence (j : Fin k) (a : Fin (Shapes ts i).squares) (hij : i ≠ j)
      (ha : 0 < (Shapes ts i).index a c)
      (hp : appearanceBlocks p.square Sigma.fst (Quotient.mk _ ⟨i,a⟩) = {i,j}) :
      j ∈ A ∨ Quotient.mk p.square ⟨j,encodedRootRow ts j⟩ = Quotient.mk _ ⟨i,a⟩ := by
    obtain ⟨u,hu,_⟩ := square_partner_exists_of_appearance_pair p i j a hp
    obtain ⟨v,hv,he⟩ := twoBlock_square_incidence_partner d p (fun q => Cactus.encode_index_le_two (ts q))
      hm i j hij a u hu (square_class_exclusive_of_appearance_pair p i j a hp) c ha
    by_cases h : v = (Shapes ts j).left ∨ v = (Shapes ts j).right
    · right
      rw [encoded_boundary_circle_index ts j v h u] at he
      split_ifs at he with hrow
      · rwa [←hrow]
      · omega
    · left
      exact (mem_appearanceBlocks_iff ..).mpr ⟨⟨⟨j,v⟩,not_or.mp h⟩,rfl,
        Quotient.sound (show p.circle.r ⟨j,v⟩ ⟨i,c⟩ from Quotient.exact hv)⟩
  rcases occurrence j a hij ha ap with hja | hr
  · rcases occurrence l b hil hb bp with hla | hr
    · left
      have hia : i ∈ A := (mem_appearanceBlocks_iff ..).mpr ⟨x,rfl,rfl⟩
      have hsub : ({i,j,l} : Finset (Fin k)) ⊆ A := by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub
      have h3 : 3 ≤ A.card := by simpa [hij,hil,hjl] using hcard
      simpa only [interiorTripleOccurrences, exceptionalOccurrences, exceptionalClasses, Finset.mem_filter,
        Finset.mem_univ, true_and] using h3
    · exact Or.inr (Or.inr hr)
  · exact Or.inr (Or.inl hr)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
