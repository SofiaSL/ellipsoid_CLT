import roadmap.critical_first_excess_bound
import roadmap.critical_first_stem_matchings

/-! # Matching estimates for the first positive excess

A deficit-five pattern has one more inverse power of the dimension than a
minimum pattern. We use the extra power to sum more patterns for each
pairing of full trees or of trees with their root stems removed. Higher deficits have an additional geometric discount. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision
  VerticalTailVariance

open private symmetricWeight from roadmap.critical_first_minimum_matchings
open private stem_all_pair_mass from roadmap.critical_first_stem_matchings
open private excess_fiber_le unpaidExcessMask price_from_five mul_price_div from roadmap.critical_first_excess_bound
open private supportedIsoCount_pos from roadmap.critical_saturated_leaf_pairs
open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words

private noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private abbrev Pos := Fin (2*4*(0+2))

private theorem cost_scale {γ ρ : ℝ} (hg : 1/4 ≤ γ) {a r z : ℕ} (hr : r ≤ 2*z)
    (hργ : ρ*2 = γ) :
    ρ^a ≤ (2:ℝ)^(4*z)*(Real.sqrt γ)^(2*a+r)/(Real.sqrt 2)^(2*a+r) := by
  have hγ : 0 ≤ γ := by linarith
  have hcmp : Real.sqrt 2 ≤ 4*Real.sqrt γ := by
    have h₁ : (1/2:ℝ) ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by linarith)
    have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    linarith only [h₁,h₂]
  have hrem : (Real.sqrt 2)^r ≤ (2:ℝ)^(4*z)*(Real.sqrt γ)^r := by
    apply (pow_le_pow_left₀ (Real.sqrt_nonneg _) hcmp r).trans
    rw [mul_pow,show (4:ℝ) = 2^2 by norm_num,←pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hcost : ρ^a * (Real.sqrt 2)^(2*a) = (Real.sqrt γ)^(2*a) := by
    rw [pow_mul,Real.sq_sqrt (by norm_num),pow_mul,Real.sq_sqrt hγ,←mul_pow,hργ]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [pow_add,pow_add,←mul_assoc,hcost]
  exact (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq (by ring)

private theorem price_five {d z : ℕ} (hd : 0 < d) (hz : 5 ≤ z) :
    (2:ℝ)^(68*z+1)*(d:ℝ)^(1-(z:ℝ)) =
      ((2:ℝ)^341/(d:ℝ)^4)*((2:ℝ)^68/d)^(z-5) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hz
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [Nat.add_sub_cancel_left,show 68*(5+j)+1=341+68*j by omega,pow_add,pow_mul (2:ℝ) 68 j,div_pow]
  push_cast
  rw [show 1-(5+(j:ℝ))=-(4:ℝ)-(j:ℝ) by ring,Real.rpow_sub hd',Real.rpow_neg hd'.le,
    Real.rpow_ofNat,Real.rpow_natCast]
  generalize (2:ℝ)^341=u
  ring

set_option maxHeartbeats 700000 in
private theorem word_price {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
    {p : TraceOverlapPattern (Shapes (fun i => (w i).val))} (W : OverlapWickWitness p)
    (hz5 : 5 ≤ (dimensionDeficit (fun i => (w i).val) p).toNat) :
    |∏ i, f (w i).val| *((Nat.card (OverlapWickWitness p):ℝ)*actualWickLabelFactor (fun i => (w i).val) d m p) ≤
      ((2:ℝ)^341/(d:ℝ)^4)*symmetricWeight (aspect d m) w *
        ((2:ℝ)^68/d)^((dimensionDeficit (fun i => (w i).val) p).toNat-5) := by
  let ts := fun i => (w i).val
  let z := (dimensionDeficit ts p).toNat
  let R := ∑ i, (ts i).cost
  let L := ∑ i, (ts i).leafCount
  let a := Nat.card (Quotient p.square)
  let ρ := (m:ℝ)/(d:ℝ)^2
  let γ := aspect d m
  let N := (Nat.card (OverlapWickWitness p):ℝ)
  let l := actualWickLabelFactor ts d m p
  let G := |∏ i, f (ts i)|
  have hp := overlapMoment_ne_zero_of_witness ts hd p W
  have hbal := aspect_square_cost_balance ts d p hp
  have hr := middleSquares_total_le_twice_deficit ts d p hp
  have hscale : ρ^a ≤ (2:ℝ)^(4*z)*(Real.sqrt γ)^R/(Real.sqrt 2)^R := by
    dsimp only [R]
    rw [hbal]
    have hrows : ∑ i, (middleSquares p i).card ≤ 2*z := by dsimp only [z]; omega
    refine cost_scale ?_ hrows ?_
    · unfold γ aspect
      apply (le_div_iff₀ (by positivity : (0:ℝ)<(d:ℝ)^2)).mpr
      have h : (d:ℝ)^2 ≤ 8*(m:ℝ) := by exact_mod_cast hm
      linarith
    · unfold γ aspect ρ
      ring
  have hw0 : (2:ℝ)^(L/2)*N ≤ (2:ℝ)^(64*z+L) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (Nat.cast_le (α:=ℝ).mpr (first_wick_leaf_price ts hp W))
  have hw : N ≤ (2:ℝ)^(64*z+1)*2^(L/2) := by
    apply (le_of_mul_le_mul_left ?_ (pow_pos (by norm_num : (0:ℝ)<2) (L/2)))
    apply hw0.trans
    rw [←mul_assoc,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hx := actualWickLabelFactor_le_actual_aspect (m:=m) ts hd p W
  have hz : (dimensionDeficit ts p : ℝ) = (z:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (dimensionDeficit_nonneg ts d p hp)).symm
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [hz] at hx
  have hl : l ≤ ρ^a*(d:ℝ)^(1-(z:ℝ)) := by
    apply hx.trans_eq
    rw [sub_eq_add_neg,Real.rpow_add hd',Real.rpow_one]
    ring
  have he : (2:ℝ)^(64*z+1)*(2:ℝ)^(4*z)*(d:ℝ)^(1-(z:ℝ)) =
      ((2:ℝ)^341/(d:ℝ)^4)*((2:ℝ)^68/d)^(z-5) := by
    rw [←pow_add,show 64*z+1+4*z=68*z+1 by omega,price_five hd hz5]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul hw (hl.trans
    (mul_le_mul_of_nonneg_right hscale (by positivity))) (actualWickLabelFactor_nonneg ..) (by positivity)) (abs_nonneg (∏ i, f (ts i)))
  apply h.trans_eq
  change _ = ((2:ℝ)^341/(d:ℝ)^4)*((Real.sqrt γ)^R*G*(2^(L/2)/(Real.sqrt 2)^R))*((2:ℝ)^68/d)^(z-5)
  change G*((2^(64*z+1)*2^(L/2))*(2^(4*z)*(Real.sqrt γ)^R/(Real.sqrt 2)^R*(d:ℝ)^(1-(z:ℝ)))) = _
  generalize (2:ℝ)^341=u at *
  linear_combination G*2^(L/2)*(Real.sqrt γ)^R/(Real.sqrt 2)^R*he

/-- A selection of bare positive-excess patterns for every supported word. -/
abbrev FirstExcessSelector (f : DerivationTree →₀ ℝ) := ∀ w : Fin (2*4*(0+2)) → f.support,
  Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))

/-- Each unit of deficit above five discounts the cost of one bare pattern. -/
noncomputable def firstExcessMatchingWeight (d : ℕ) (ts : Fin (2*4*(0+2)) → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) : ℝ := ((2:ℝ)^68/d)^((dimensionDeficit ts p).toNat-5)

private noncomputable def excessFiber (ε : ℝ) (d m T : ℕ) {f : DerivationTree →₀ ℝ}
    (w : Pos → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val))) : ℝ :=
  ∑ W : OverlapWickWitness p,
    let X : SupportedOriginalWickInput f (2*4*(0+2)) := ⟨w,⟨p,W⟩⟩
    if unpaidExcessMask ε d T X then signedCollisionTerm d m (fun _ : Fin (2*4) => false) X else 0

/-- Signed physical contribution of a bare-pattern selector, with all its Wick witnesses. -/
noncomputable def firstSelectedExcess (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ)
    (P : FirstExcessSelector f) : ℝ := ∑ w, ∑ p ∈ P w, excessFiber ε d m T w p

/-- The weighted number of chosen patterns can use all full-tree and root-stripped pairings of the sixteen trees. -/
theorem firstSelectedExcess_le_matchings {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (P : FirstExcessSelector f) (hP : ∀ w, P w ⊆ firstUnpaidExcessPatterns ε d T w)
    (b : ℝ) (hb : 0 ≤ b) (hbudget : ∀ w, ∑ p ∈ P w, firstExcessMatchingWeight d (fun i => (w i).val) p ≤
      b*(firstMatchingBudget (fun i => (w i).val) + firstStemMatchingBudget (fun i => (w i).val) : ℕ)) :
    |firstSelectedExcess ε d m T f P| ≤ ((2:ℝ)^341/d^4)*b*((Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)*(orderedMass (aspect d m) f)^8) := by
  let H := (2:ℝ)^341/d^4
  let γ := aspect d m
  have hH : 0 ≤ H := by dsimp [H]; positivity
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (stem_all_pair_mass γ (by unfold γ aspect; positivity) hf) (mul_nonneg hH hb))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  let A := symmetricWeight γ w
  have hA : 0 ≤ A := by dsimp [A,symmetricWeight]; positivity
  have h := mul_le_mul_of_nonneg_left (hbudget w) (mul_nonneg hH hA)
  change _ ≤ (H*b)*(A*_)
  apply (Finset.abs_sum_le_sum_abs _ _).trans (le_trans _ (h.trans_eq (mul_mul_mul_comm ..)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := hP w hp
  have hF := excess_fiber_le ε d m T f w p
  dsimp only at hF
  rw [ite_eq_left hp'] at hF
  obtain ⟨W,hW⟩ := (Finset.mem_filter.mp hp').2.2
  have hz : 4 < dimensionDeficit (fun i => (w i).val) p := hW.2.1
  exact hF.trans (word_price hd hm w W (by omega))

private theorem weighted_capacity {α β : Type*} [LinearOrder β] (s : Finset α) (q : α → ℝ)
    (score : Finset α → β) (K : ℝ) (hK : 0 ≤ K) :
    ∃ U ⊆ s, (∑ x ∈ U, q x) ≤ K ∧
      ∀ V ⊆ s, (∑ x ∈ V, q x) ≤ K → score V ≤ score U := by
  let A := s.powerset.filter (fun V => (∑ x ∈ V, q x) ≤ K)
  obtain ⟨U,hU,hmax⟩ := A.exists_max_image score ⟨∅,by simpa [A] using hK⟩
  obtain ⟨hs,hq⟩ := Finset.mem_filter.mp hU
  exact ⟨U,Finset.mem_powerset.mp hs,hq,fun V hv hV => hmax V
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hv,hV⟩)⟩

private abbrev capacity {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T b : ℕ) (w : Pos → f.support) :=
  weighted_capacity (firstUnpaidExcessPatterns ε d T w) (firstExcessMatchingWeight d (fun i => (w i).val))
    Finset.card ((b:ℝ)*(firstMatchingBudget (fun i => (w i).val) + firstStemMatchingBudget (fun i => (w i).val) : ℕ)) (by positivity)

private noncomputable def covered {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T b : ℕ) : FirstExcessSelector f :=
  fun w => (capacity ε d T b w).choose

/-- Remaining patterns after removing as many as possible at the specified discounted budget. -/
noncomputable def firstExcessMatchingResidual {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T b : ℕ) :
    FirstExcessSelector f := fun w => firstUnpaidExcessPatterns ε d T w \ covered ε d T b w

/-- Every eligible subset gives a lower bound for the number of patterns removed.
In particular, an entire word disappears whenever its discounted count fits. -/
theorem firstExcessMatchingResidual_card {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T b : ℕ)
    (w : Fin (2*4*(0+2)) → f.support) (V : Finset _) (hV : V ⊆ firstUnpaidExcessPatterns ε d T w)
    (hcost : ∑ x ∈ V, firstExcessMatchingWeight d (fun i => (w i).val) x ≤ b*(firstMatchingBudget (fun i => (w i).val) + firstStemMatchingBudget (fun i => (w i).val) : ℕ)) :
    (firstExcessMatchingResidual ε d T b w).card ≤ (firstUnpaidExcessPatterns ε d T w).card - V.card := by
  have h := (capacity ε d T b w).choose_spec
  unfold firstExcessMatchingResidual covered
  rw [Finset.card_sdiff_of_subset h.1]
  exact Nat.sub_le_sub_left (h.2.2 V hV hcost) _

/-- At large dimensions the selector removes at least one full undiscounted
reserve per matching, even when all the patterns have deficit five. -/
theorem firstExcessMatchingResidual_card_sub {f : DerivationTree →₀ ℝ} (ε : ℝ) {d : ℕ} (hd : 2^68 ≤ d)
    (T b : ℕ) (w : Fin (2*4*(0+2)) → f.support) :
    (firstExcessMatchingResidual ε d T b w).card ≤
      (firstUnpaidExcessPatterns ε d T w).card - b*(firstMatchingBudget (fun i => (w i).val) + firstStemMatchingBudget (fun i => (w i).val) : ℕ) := by
  let S := firstUnpaidExcessPatterns ε d T w
  let n := b*(firstMatchingBudget (fun i => (w i).val) + firstStemMatchingBudget (fun i => (w i).val) : ℕ)
  obtain ⟨V,hV,hcard⟩ := Finset.exists_subset_card_eq (s:=S) (n:=min S.card n) (min_le_left _ _)
  have hb : (2:ℝ)^68/d ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < d by omega))).mpr (by exact_mod_cast hd)
  have hcost : (∑ x ∈ V, firstExcessMatchingWeight d (fun i => (w i).val) x) ≤ n := by
    apply (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => pow_le_one₀ (by positivity) hb)).trans
    simpa only [Finset.sum_const, nsmul_eq_mul,mul_one] using
      (Nat.cast_le (α:=ℝ).mpr (hcard.le.trans (min_le_right _ _)))
  have h := firstExcessMatchingResidual_card ε d T b w V hV (by exact_mod_cast hcost)
  change _ ≤ S.card-n
  change _ ≤ S.card-V.card at h
  omega

/-- For a group of patterns with deficits at least five plus j, each matching
can cover b times (d / 2^68)^j patterns. -/
theorem firstExcessMatchingResidual_high_deficit {f : DerivationTree →₀ ℝ} (ε : ℝ) {d : ℕ}
    (hd : 2^68 ≤ d) (T b j : ℕ) (w : Fin (2*4*(0+2)) → f.support)
    (V : Finset _) (hV : V ⊆ firstUnpaidExcessPatterns ε d T w)
    (hz : ∀ p ∈ V, 5+j ≤ (dimensionDeficit (fun i => (w i).val) p).toNat)
    (hcard : (V.card:ℝ) ≤ b*(firstMatchingBudget (fun i => (w i).val) + firstStemMatchingBudget (fun i => (w i).val) : ℕ)*((d:ℝ)/2^68)^j) :
    (firstExcessMatchingResidual ε d T b w).card ≤ (firstUnpaidExcessPatterns ε d T w).card - V.card := by
  apply firstExcessMatchingResidual_card ε d T b w V hV
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : (2:ℝ)^68/d ≤ 1 := (div_le_one hd').mpr (by exact_mod_cast hd)
  apply (Finset.sum_le_sum (g:=fun _ => ((2:ℝ)^68/d)^j) (fun p hp => ?_)).trans
  · rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
    rw [mul_assoc,←mul_pow,div_mul_div_cancel₀ (by norm_num),div_self hd'.ne',one_pow,mul_one]
  · apply pow_le_pow_of_le_one (by positivity) hb
    have h := hz p hp
    omega

/-- Per-word orbit count of a bare-pattern set with the geometric deficit discount. -/
noncomputable def firstExcessOrbitMass {f : DerivationTree →₀ ℝ} (d : ℕ) (w : Pos → f.support)
    (S : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))) : ℝ :=
  ∑ p ∈ S, ((2:ℝ)^66/d)^((dimensionDeficit (fun i => (w i).val) p).toNat-5)

private abbrev orbitCapacity {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T b : ℕ) (w : Pos → f.support) :=
  weighted_capacity (firstUnpaidExcessPatterns ε d T w) (firstExcessMatchingWeight d (fun i => (w i).val))
    (firstExcessOrbitMass d w)
    ((b:ℝ)*(firstMatchingBudget (fun i => (w i).val) + firstStemMatchingBudget (fun i => (w i).val) : ℕ)) (by positivity)

/-- The remaining patterns after maximizing the orbit mass removed within each word's matching budget. -/
noncomputable def firstExcessOrbitResidual {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T b : ℕ) :
    FirstExcessSelector f := fun w => firstUnpaidExcessPatterns ε d T w \ (orbitCapacity ε d T b w).choose

/-- Every affordable competitor bounds the discounted residual mass from above. -/
theorem firstExcessOrbitResidual_mass_le {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T b : ℕ)
    (w : Fin (2*4*(0+2)) → f.support) (V : Finset _) (hV : V ⊆ firstUnpaidExcessPatterns ε d T w)
    (hcost : ∑ x ∈ V, firstExcessMatchingWeight d (fun i => (w i).val) x ≤
      b*(firstMatchingBudget (fun i => (w i).val) + firstStemMatchingBudget (fun i => (w i).val) : ℕ)) :
    firstExcessOrbitMass d w (firstExcessOrbitResidual ε d T b w) ≤
      firstExcessOrbitMass d w (firstUnpaidExcessPatterns ε d T w) - firstExcessOrbitMass d w V := by
  have h := (orbitCapacity ε d T b w).choose_spec
  have hsum : firstExcessOrbitMass d w (firstExcessOrbitResidual ε d T b w) +
      firstExcessOrbitMass d w (orbitCapacity ε d T b w).choose =
      firstExcessOrbitMass d w (firstUnpaidExcessPatterns ε d T w) := Finset.sum_sdiff h.1
  exact (le_sub_iff_add_le).mpr ((add_le_add (le_refl _) (h.2.2 V hV hcost)).trans hsum.le)

/-- Deficit five has unit cost and unit orbit mass. The matching budget
therefore saves at least the smaller of its capacity and the entire deficit-five count. -/
theorem firstExcessOrbitResidual_mass_le_sub_five {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T b : ℕ)
    (w : Fin (2*4*(0+2)) → f.support) :
    let ts := fun i => (w i).val
    let S := firstUnpaidExcessPatterns ε d T w
    let N₅ := (S.filter fun p => (dimensionDeficit ts p).toNat = 5).card
    firstExcessOrbitMass d w (firstExcessOrbitResidual ε d T b w) ≤
      firstExcessOrbitMass d w S - (min N₅ (b*(firstMatchingBudget ts + firstStemMatchingBudget ts)):ℕ) := by
  let ts := fun i => (w i).val
  let S := firstUnpaidExcessPatterns ε d T w
  let A := S.filter (fun p => (dimensionDeficit ts p).toNat = 5)
  let n := b*(firstMatchingBudget ts + firstStemMatchingBudget ts)
  obtain ⟨V,hV,hcard⟩ := Finset.exists_subset_card_eq (s:=A) (n:=min A.card n) (min_le_left _ _)
  have hz (p) (hp : p ∈ V) : (dimensionDeficit ts p).toNat = 5 := (Finset.mem_filter.mp (hV hp)).2
  have unit_sum (C : ℝ) : (∑ p ∈ V, (C/d)^((dimensionDeficit ts p).toNat-5)) = V.card := by
    calc
      _ = ∑ _ ∈ V, (1:ℝ) := Finset.sum_congr rfl fun p hp => by simp [hz p hp]
      _ = _ := by simp
  have hc : (∑ x ∈ V, firstExcessMatchingWeight d ts x) ≤ n :=
    (unit_sum ((2:ℝ)^68)).le.trans (Nat.cast_le.mpr (hcard.le.trans (min_le_right _ _)))
  have h := firstExcessOrbitResidual_mass_le ε d T b w V (hV.trans (Finset.filter_subset _ _)) (by exact_mod_cast hc)
  change firstExcessOrbitMass d w _ ≤ firstExcessOrbitMass d w S - (min A.card n : ℕ)
  exact h.trans_eq (congrArg (firstExcessOrbitMass d w S - ·)
    ((unit_sum ((2:ℝ)^66)).trans (congrArg Nat.cast hcard)))

private theorem excess_all (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) :
    firstUnpaidExcessEighthWords ε d m T f =
      firstSelectedExcess ε d m T f (firstUnpaidExcessPatterns ε d T) := by
  unfold firstUnpaidExcessEighthWords firstSelectedExcess
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_sigma]
  apply Eq.trans _ (Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => ?_)).symm
  · apply Finset.sum_congr rfl
    intro p _
    unfold excessFiber
    apply Finset.sum_congr rfl
    intro W _
    by_cases hx : unpaidExcessMask ε d T (⟨w,⟨p,W⟩⟩ : SupportedOriginalWickInput f (2*4*(0+2)))
    · rw [ite_eq_left hx]; exact ite_eq_left hx
    · rw [ite_eq_right hx]; exact ite_eq_right hx
  · apply abs_nonpos_iff.mp
    exact (excess_fiber_le ε d m T f w p).trans_eq (ite_eq_right hp)

private theorem calibrated_excess_sub_affordable {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (p : ℝ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstExcessSelector f), (∀ w, P w ⊆ firstUnpaidExcessPatterns ε d T w) →
        (∀ w, ∑ x ∈ P w, firstExcessMatchingWeight d (fun i => (w i).val) x ≤
          (⌊(d:ℝ)^(4-p)⌋₊:ℝ)*(firstMatchingBudget (fun i => (w i).val) + firstStemMatchingBudget (fun i => (w i).val) : ℕ)) →
        |firstUnpaidExcessEighthWords ε d (m d) T f -
          firstSelectedExcess ε d (m d) T f (fun w => firstUnpaidExcessPatterns ε d T w \ P w)| ≤
          ((2:ℝ)^341*(Nat.factorial 16:ℝ)*(1+(8:ℝ)^8))*(d:ℝ)^(-p) := by
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hc f₀ keep _ f T P hsub hprice
  let b := ⌊(d:ℝ)^(4-p)⌋₊
  have hprop (t) (ht : t ∈ f.support) := hc.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have hm := (orderedMass_filter_le (aspect d (m d)) (by unfold aspect; positivity) f₀ keep).trans hc.2.2.2.2.2.1
  have e : firstUnpaidExcessEighthWords ε d (m d) T f -
      firstSelectedExcess ε d (m d) T f (fun w => firstUnpaidExcessPatterns ε d T w \ P w) =
      firstSelectedExcess ε d (m d) T f P := by
    rw [excess_all]
    unfold firstSelectedExcess
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [←Finset.sum_sdiff (hsub w) (f:=excessFiber ε d (m d) T w), add_sub_cancel_left]
  rw [e]
  have h := firstSelectedExcess_le_matchings hc.1 hc.2.1 ε T f hprop P hsub b (Nat.cast_nonneg _) hprice
  have hd : (0:ℝ) < d := by exact_mod_cast hc.1
  have hb : (b:ℝ) ≤ (d:ℝ)^(4-p) := Nat.floor_le (Real.rpow_nonneg hd.le _)
  have hM : (orderedMass (aspect d (m d)) f)^8 ≤ 1 := pow_le_one₀ (Finset.sum_nonneg
    (fun _ _ => mul_nonneg (pow_nonneg (by unfold aspect; positivity) _) (sq_nonneg _))) hm
  have hS := mul_le_of_le_one_right (show 0 ≤ (Nat.factorial 16:ℝ)*(1+(8:ℝ)^8) by positivity) hM
  apply h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hS (by unfold orderedMass; positivity) (by positivity)).trans_eq ?_)
  generalize (2:ℝ)^341 = K
  rw [Real.rpow_sub hd,Real.rpow_ofNat,Real.rpow_neg hd.le]
  field_simp [ne_of_gt hd,ne_of_gt (Real.rpow_pos_of_pos hd p)]

/-- At any target power, the full excess sum differs from the explicit residual
by a term of that order, uniformly on both calibrated samples and support filters. -/
theorem calibrated_first_excess_sub_matchingResidual_power {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (p : ℝ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T : ℕ, |firstUnpaidExcessEighthWords ε d (m d) T f -
        firstSelectedExcess ε d (m d) T f (firstExcessMatchingResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊)| ≤
        ((2:ℝ)^341*(Nat.factorial 16:ℝ)*(1+(8:ℝ)^8))*(d:ℝ)^(-p) := by
  filter_upwards [calibrated_excess_sub_affordable hε hu fam p] with d h f₀ keep _ f T
  exact h keep T (covered ε d T _) (fun w => (capacity ε d T _ w).choose_spec.1)
    (fun w => (capacity ε d T _ w).choose_spec.2.1)

/-- The orbit-mass minimizing residual also accounts for the full signed excess up to target order. -/
theorem calibrated_first_excess_sub_orbitResidual_power {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (p : ℝ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T : ℕ, |firstUnpaidExcessEighthWords ε d (m d) T f -
        firstSelectedExcess ε d (m d) T f (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊)| ≤
        ((2:ℝ)^341*(Nat.factorial 16:ℝ)*(1+(8:ℝ)^8))*(d:ℝ)^(-p) := by
  filter_upwards [calibrated_excess_sub_affordable hε hu fam p] with d h f₀ keep _ f T
  exact h keep T (fun w => (orbitCapacity ε d T _ w).choose) (fun w => (orbitCapacity ε d T _ w).choose_spec.1)
    (fun w => (orbitCapacity ε d T _ w).choose_spec.2.1)

/-- The unsigned count for a selected excess family uses the sharper orbit
price after removing the patterns already covered by matchings. -/
noncomputable def firstSelectedExcessCount (d : ℕ) (f : DerivationTree →₀ ℝ)
    (P : FirstExcessSelector f) : ℝ :=
  ∑ w, let ts := fun i => (w i).val
       |∏ i, f (ts i)| / ((∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2)) *
         ∑ p ∈ P w, ((2:ℝ)^66/d)^((dimensionDeficit ts p).toNat-5)

/-- After summing the word estimates, the optimized unsigned count saves at least
the coefficient-weighted number of deficit-five patterns purchased by the matching budget. -/
theorem firstExcessOrbitResidual_count_le_sub_five (ε : ℝ) (d T b : ℕ) (f : DerivationTree →₀ ℝ) :
    firstSelectedExcessCount d f (firstExcessOrbitResidual ε d T b) ≤
      firstUnpaidExcessCount ε d T f -
        ∑ w : Fin (2*4*(0+2)) → f.support,
          let ts := fun i => (w i).val
          let N₅ := ((firstUnpaidExcessPatterns ε d T w).filter fun p => (dimensionDeficit ts p).toNat = 5).card
          (|∏ i, f (ts i)| / ((∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2))) *
            (min N₅ (b*(firstMatchingBudget ts + firstStemMatchingBudget ts)):ℕ) := by
  unfold firstSelectedExcessCount firstUnpaidExcessCount
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro w _
  dsimp only
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left (firstExcessOrbitResidual_mass_le_sub_five ε d T b w) (by positivity)

/-- The actual signed excess over the surviving patterns is bounded by
their unsigned, geometrically discounted orbit count. -/
theorem calibrated_first_selected_excess_count {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (P : FirstExcessSelector f),
        (∀ w, P w ⊆ firstUnpaidExcessPatterns ε d T w) →
        |firstSelectedExcess ε d (m d) T f P| ≤
          ((2:ℝ)^330*Real.exp 1/(d:ℝ)^4) * firstSelectedExcessCount d f P := by
  filter_upwards [calibrated_first_orbit_price_at_deficit hε hu fam,eventually_gt_atTop (0:ℕ)]
    with d hprice hd f₀ f hsub T P hP
  let H := (2:ℝ)^330*Real.exp 1/(d:ℝ)^4
  unfold firstSelectedExcess firstSelectedExcessCount
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro w _
  let ts := fun i => (w i).val
  let a := (∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2)
  let G := |∏ i, f (ts i)|
  let D := fun p : TraceOverlapPattern (Shapes ts) => ((2:ℝ)^66/d)^((dimensionDeficit ts p).toNat-5)
  have ha : 0 < a := mul_pos (Finset.prod_pos fun i _ => by exact_mod_cast supportedIsoCount_pos f (w i))
    (pow_pos (by norm_num) _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  change _ ≤ H*(G/a*∑ p ∈ P w, D p)
  rw [←mul_assoc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hs := hP w hp
  have hfiber := excess_fiber_le ε d (m d) T f w p
  dsimp only at hfiber
  rw [ite_eq_left hs] at hfiber
  apply hfiber.trans
  obtain ⟨W,hW⟩ := (Finset.mem_filter.mp hs).2.2
  have hz : 4 < dimensionDeficit ts p := hW.2.1
  have h := (hprice f hsub w p W).trans_eq (price_from_five hd (show 5 ≤ (dimensionDeficit ts p).toNat by omega))
  change a*(Nat.card (OverlapWickWitness p):ℝ)*actualWickLabelFactor ts d (m d) p ≤ H*D p at h
  rw [mul_assoc] at h
  have hh := (le_div_iff₀ ha).mpr ((mul_comm _ a).le.trans h)
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (mul_price_div G H (D p) a)

end EllipsoidFitting.Roadmap.ProfileEscape
