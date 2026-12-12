import roadmap.critical_saturated_leaf_pairs

/-! # Physical label and Wick budgets above the minimum at the first collision

For a pattern on sixteen trees the exceptional rows cost a fixed constant per
dimension deficit. All remaining Wick multiplicities and supported tree
isomorphisms fit inside the row-label factor. Summing the resulting bound
prices each excess pattern without enumerating its individual Wick witnesses. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision

private noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- The intrinsic leaf factorials account for all but a fixed constant per
deficit in the complete Wick multiplicity of a sixteen-tree overlap. -/
theorem first_wick_leaf_price {d : ℕ} (ts : Fin (2*4*(0+2)) → DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hp : overlapMoment d p ≠ 0) (W : OverlapWickWitness p) :
    2^((∑ i, (ts i).leafCount)/2) * Nat.card (OverlapWickWitness p) ≤
      2^(64*(dimensionDeficit ts p).toNat + ∑ i, (ts i).leafCount) := by
  let z := (dimensionDeficit ts p).toNat
  let L := ∑ i, (ts i).leafCount
  have hb := exceptionalSquareContractionPayload_le_sharp_arity_cap ts d p hp (K:=16) (by decide) (by decide)
  change exceptionalSquareContractionPayload p ≤ 2^(48*z)*16^(4*z) at hb
  rw [show (16:ℕ) = 2^4 by decide,←pow_mul,←pow_add,show 48*z+4*(4*z)=64*z by omega] at hb
  have hpos : 0 < ∏ s ∈ exceptionalSquares p, ∏ a ∈ squareClassOccurrenceSet p s, rowFactor ts a :=
    Finset.prod_pos fun s _ => Finset.prod_pos fun a _ => Finset.prod_pos fun c _ => Nat.factorial_pos _
  have he := (Nat.le_mul_of_pos_right _ hpos).trans_eq (wick_multiplicity_square_identity ts hp W)
  have hw : (Nat.card (OverlapWickWitness p))^2 ≤ 2^(64*z*2+L) :=
    he.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2)).trans_eq (by rw [←pow_mul,←pow_add]))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,←pow_mul,←pow_mul]
  apply (Nat.mul_le_mul_left _ hw).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by dsimp only [L,z] at *; omega)

/-- At every deficit, the sum of Wick label weights over a single pattern
pays the supported shape multiplicities and an additional leaf-pair factor.
The remaining cost depends only on the deficit and calibrated aspect. -/
theorem first_orbit_price_at_deficit {d m : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (ts : Fin (2*4*(0+2)) → DerivationTree) {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    let z := (dimensionDeficit ts p).toNat
    (∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2) *
      (Nat.card (OverlapWickWitness p):ℝ) * actualWickLabelFactor ts d m p ≤
      (2:ℝ)^(66*z) * (4*((m:ℝ)/(d:ℝ)^2))^Nat.card (Quotient p.square) * (d:ℝ)^(1-(z:ℝ)) := by
  let z := (dimensionDeficit ts p).toNat
  let L := ∑ i, (ts i).leafCount
  let R := ∑ i, (ts i).cost
  let a := Nat.card (Quotient p.square)
  let ρ := (m:ℝ)/(d:ℝ)^2
  let I := ∏ i, (supportedIsoCount f (ts i):ℝ)
  let w := (Nat.card (OverlapWickWitness p):ℝ)
  let l := actualWickLabelFactor ts d m p
  have hp := overlapMoment_ne_zero_of_witness ts hd p W
  have hbal := aspect_square_cost_balance ts d p hp
  have hrows := middleSquares_total_le_twice_deficit ts d p hp
  have hR : R ≤ 2*a+2*z := by dsimp only [R,a,z]; omega
  have hw : (2:ℝ)^(L/2)*w ≤ (2:ℝ)^(64*z+L) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (Nat.cast_le (α:=ℝ).mpr (first_wick_leaf_price ts hp W))
  have horb (i) : (supportedIsoCount f (ts i):ℝ)*(2:ℝ)^(ts i).leafCount ≤ (2:ℝ)^(ts i).cost := by
    exact_mod_cast Cactus.proper_family_iso_count (ts i) (fun u : f.support => u.val)
      Subtype.val_injective (fun u => hf u.val u.property)
  have hi := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => (by positivity :
    (0:ℝ) ≤ (supportedIsoCount f (ts i):ℝ)*2^(ts i).leafCount)) (fun i _ => horb i)
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum] at hi
  change I*(2:ℝ)^L ≤ 2^R at hi
  have hl := actualWickLabelFactor_le_actual_aspect (m:=m) ts hd p W
  have hz : (dimensionDeficit ts p : ℝ) = (z:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (dimensionDeficit_nonneg ts d p hp)).symm
  rw [hz] at hl
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hx : l ≤ ρ^a*(d:ℝ)^(1-(z:ℝ)) := by
    apply hl.trans_eq
    rw [sub_eq_add_neg,Real.rpow_add hd0,Real.rpow_one]
    ring
  have hI : 0 ≤ I := Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have hprice : I*2^(L/2)*w ≤ (2:ℝ)^(66*z)*4^a := by
    calc
      _ = I*(2^(L/2)*w) := by ring
      _ ≤ I*2^(64*z+L) := mul_le_mul_of_nonneg_left hw hI
      _ = (I*2^L)*2^(64*z) := by rw [pow_add]; ring
      _ ≤ 2^R*2^(64*z) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ ≤ 2^(2*a+2*z)*2^(64*z) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hR) (by positivity)
      _ = (2:ℝ)^(66*z)*4^a := by
        rw [←pow_add,show 2*a+2*z+64*z=66*z+2*a by omega,pow_add,pow_mul (2:ℝ) 2 a]; norm_num
  apply (mul_le_mul hprice hx (actualWickLabelFactor_nonneg ..) (by positivity)).trans_eq
  dsimp only [ρ,a,z]
  rw [mul_pow]
  ring

/-- All physical label sets and all Wick witnesses of an individual pattern
obey the same bound on both calibrated samples, even after a support filter. -/
theorem calibrated_first_orbit_price_at_deficit {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (w : Fin (2*4*(0+2)) → f.support)
        (p : TraceOverlapPattern (Shapes (fun i => (w i).val))), OverlapWickWitness p →
        let ts := fun i => (w i).val
        let z := (dimensionDeficit ts p).toNat
        (∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2) *
          (Nat.card (OverlapWickWitness p):ℝ) * actualWickLabelFactor ts d (m d) p ≤
          (2:ℝ)^(66*z) * Real.exp 1 * (d:ℝ)^(1-(z:ℝ)) := by
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_first_aspect_power hε hu fam]
    with d ⟨hd,_,_,hf,hs,_,_⟩ hρ f₀ f hsub w p W
  let ts := fun i => (w i).val
  have hR : (∑ i, (ts i).cost) ≤ 16*(witness hε hu).size d :=
    (Finset.sum_le_sum fun i _ => hs (ts i) (hsub (w i).property)).trans_eq (by simp)
  have hb := aspect_square_cost_balance ts d p (overlapMoment_ne_zero_of_witness ts hd p W)
  exact (first_orbit_price_at_deficit (m:=m d) hd f (fun t ht => hf t (hsub ht)) ts W).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρ _ (by omega)) (by positivity)) (by positivity))

private abbrev firstLength := 2*4*(0+2)

private def unpaidExcessMask (ε : ℝ) (d T : ℕ) {f : DerivationTree →₀ ℝ}
    (X : SupportedOriginalWickInput f firstLength) : Prop :=
  activationCopiesFit ε d (some T) X.trees ∧ 4 < dimensionDeficit X.trees X.pattern ∧
    ¬ fixedCostPaid d firstLength 4 (∑ i, (X.trees i).cost) (dimensionDeficit X.trees X.pattern).toNat ∧
    X ∉ activationPairedDiagrams f d 0

/-- Bare native overlap patterns admitting at least one surviving positive-excess
witness for the specified sixteen-tree word. -/
noncomputable def firstUnpaidExcessPatterns (ε : ℝ) (d T : ℕ) {f : DerivationTree →₀ ℝ}
    (w : Fin (2*4*(0+2)) → f.support) :=
  (Finset.univ : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))).filter (fun p =>
    recoveredPatternSector (fun i => (w i).val) (fun _ : Fin (2*4) => false) (alternatingFlip 4) p ∧
    ∃ W : OverlapWickWitness p, unpaidExcessMask ε d T (⟨w,⟨p,W⟩⟩ : SupportedOriginalWickInput f firstLength))

/-- The positive-excess count uses coefficient magnitudes, supported
isomorphisms, and unlabelled patterns. Every deficit unit beyond five
discounts the bare pattern by a further factor 2^66/d. -/
noncomputable def firstUnpaidExcessCount (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Fin firstLength → f.support,
    let ts := fun i => (w i).val
    |∏ i, f (ts i)| / ((∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2)) *
      ∑ p ∈ firstUnpaidExcessPatterns ε d T w, ((2:ℝ)^66/d)^((dimensionDeficit ts p).toNat-5)

private theorem price_from_five {d z : ℕ} (hd : 0 < d) (hz : 5 ≤ z) :
    (2:ℝ)^(66*z)*Real.exp 1*(d:ℝ)^(1-(z:ℝ)) =
      ((2:ℝ)^330*Real.exp 1/(d:ℝ)^4)*((2:ℝ)^66/d)^(z-5) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hz
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [Nat.add_sub_cancel_left, Nat.mul_add, pow_add, pow_mul (2:ℝ) 66 j,div_pow]
  push_cast
  rw [show 1-(5+(j:ℝ))=-(4:ℝ)-(j:ℝ) by ring,Real.rpow_sub hd',Real.rpow_neg hd'.le,
    Real.rpow_ofNat,Real.rpow_natCast]
  change (2:ℝ)^330*((2:ℝ)^66)^j*_ * _ = _
  generalize (2:ℝ)^330=u
  ring

private theorem excess_fiber_le (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ)
    (w : Fin firstLength → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val))) :
    let ts := fun i => (w i).val
    let C := fun _ : Fin (2*4) => false
    |∑ W : OverlapWickWitness p,
      let X : SupportedOriginalWickInput f firstLength := ⟨w,⟨p,W⟩⟩
      if unpaidExcessMask ε d T X then signedCollisionTerm d m C X else 0| ≤
      if p ∈ firstUnpaidExcessPatterns ε d T w then
        |∏ i, f (ts i)| *((Nat.card (OverlapWickWitness p):ℝ)*actualWickLabelFactor ts d m p)
      else 0 := by
  let ts := fun i => (w i).val
  let C := fun _ : Fin (2*4) => false
  let I := SupportedOriginalWickInput f firstLength
  let X := fun W : OverlapWickWitness p => (⟨w,⟨p,W⟩⟩ : I)
  let G := |∏ i, f (ts i)|
  let l := actualWickLabelFactor ts d m p
  have hn : 0 ≤ G*l := mul_nonneg (abs_nonneg _) (actualWickLabelFactor_nonneg ..)
  have hb W : |signedCollisionTerm d m C (X W)| ≤ G*l := by
    simpa only [supportedOriginalWickWeight,←Finset.abs_prod] using signedCollisionTerm_abs_le f C (X W)
  change |∑ W, if unpaidExcessMask ε d T (X W) then signedCollisionTerm d m C (X W) else 0| ≤
    if p ∈ firstUnpaidExcessPatterns ε d T w then G*((Nat.card (OverlapWickWitness p):ℝ)*l) else 0
  split_ifs with h
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (g:=fun _ => G*l) (fun W _ => ?_)).trans_eq
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
      ring
    · split_ifs
      · exact hb W
      · exact abs_zero.le.trans hn
  · rw [Finset.sum_eq_zero (fun W _ => ?_),abs_zero]
    by_cases ht : unpaidExcessMask ε d T (X W)
    · rw [ite_eq_left ht]
      dsimp only [signedCollisionTerm]
      rw [ite_eq_right_iff]
      intro hs
      exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs.1,⟨W,ht⟩⟩))
    · exact ite_eq_right ht

private theorem mul_price_div (G H t a : ℝ) : G * (H*t/a) = H*(G/a)*t := by ring

open private supportedIsoCount_pos from roadmap.critical_saturated_leaf_pairs

/-- After summing out both physical labels and Wick witnesses, the absolute
positive-excess contribution is bounded by a fourth inverse dimension power
times the explicit weighted bare-pattern count, uniformly over support filters. -/
theorem calibrated_first_unpaid_excess_count {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ,
        |firstUnpaidExcessEighthWords ε d (m d) T f| ≤
          ((2:ℝ)^330*Real.exp 1/(d:ℝ)^4) * firstUnpaidExcessCount ε d T f := by
  filter_upwards [calibrated_first_orbit_price_at_deficit hε hu fam,eventually_gt_atTop (0:ℕ)]
    with d hprice hd f₀ f hsub T
  let H := (2:ℝ)^330*Real.exp 1/(d:ℝ)^4
  let C := fun _ : Fin (2*4) => false
  unfold firstUnpaidExcessEighthWords firstUnpaidExcessCount
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro w _
  let ts := fun i => (w i).val
  let a := (∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2)
  let G := |∏ i, f (ts i)|
  let s := firstUnpaidExcessPatterns ε d T w
  let D := fun p : TraceOverlapPattern (Shapes ts) => ((2:ℝ)^66/d)^((dimensionDeficit ts p).toNat-5)
  have ha : 0 < a := mul_pos (Finset.prod_pos fun i _ => by exact_mod_cast supportedIsoCount_pos f (w i))
      (pow_pos (by norm_num) _)
  rw [Fintype.sum_sigma]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  change _ ≤ H*(G/a*∑ p ∈ s, D p)
  rw [←mul_assoc,Finset.mul_sum,show s = Finset.univ.filter (fun p => p ∈ s) by simp,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p _
  have hfiber := excess_fiber_le ε d (m d) T f w p
  refine le_trans ?_ (hfiber.trans ?_)
  · apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro W _
    by_cases hx : unpaidExcessMask ε d T (⟨w,⟨p,W⟩⟩ : SupportedOriginalWickInput f firstLength)
    · rw [ite_eq_left hx]; exact ite_eq_left hx
    · rw [ite_eq_right hx]; exact ite_eq_right hx
  change (if p ∈ s then G*((Nat.card (OverlapWickWitness p):ℝ)*actualWickLabelFactor ts d (m d) p) else 0) ≤ _
  change _ ≤ if _ then H*(G/a)*D p else 0
  split_ifs with hs
  · obtain ⟨W,hW⟩ := (Finset.mem_filter.mp hs).2.2
    have hz : 5 ≤ (dimensionDeficit ts p).toNat := by
      have hz : 4 < dimensionDeficit ts p := hW.2.1
      omega
    have hp := (hprice f hsub w p W).trans_eq (price_from_five hd hz)
    change a*(Nat.card (OverlapWickWitness p):ℝ)*actualWickLabelFactor ts d (m d) p ≤ H*D p at hp
    rw [mul_assoc] at hp
    have hh := (le_div_iff₀ ha).mpr ((mul_comm _ a).le.trans hp)
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (mul_price_div G H (D p) a)
  · rfl

end EllipsoidFitting.Roadmap.ProfileEscape
