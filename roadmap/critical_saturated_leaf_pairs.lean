import roadmap.critical_activation_wick_moments
import roadmap.critical_remainder_first_centering
import roadmap.critical_first_eighth_words

/-! # Wick multiplicity of a saturated pattern

An occupied coordinate of a saturated overlap has two original Hermite
factors of equal degree. Its Wick multiplicity is their common factorial.
Multiplying over coordinates computes the Wick count from the total leaf
count, including patterns with square separators. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.square) := Fintype.ofFinite _

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (Quotient p.circle) := Fintype.ofFinite _

private def factorSlots {ι : Type*} (N : ι → ℕ) (i : ι) :
    {a : (Σ j, Fin (N j)) // a.1 = i} ≃ Fin (N i) where
  toFun a := a.2 ▸ a.1.2
  invFun x := ⟨⟨i,x⟩,rfl⟩
  left_inv := by rintro ⟨⟨j,x⟩,rfl⟩; rfl
  right_inv _ := rfl

private theorem coordinate_factorial {ι : Type*} [Fintype ι] (N : ι → ℕ)
    (W : Wick.Pairing (fun a : Σ i, Fin (N i) => a.1))
    (cover : ∀ i j l, 0 < N i → 0 < N j → 0 < N l → i ≠ j → i ≠ l → j ≠ l → False) :
    (Nat.card (Wick.Pairing (fun a : Σ i, Fin (N i) => a.1)))^2 = ∏ i, (N i).factorial := by
  classical
  let S := Σ i, Fin (N i)
  let color := fun a : S => a.1
  cases isEmpty_or_nonempty S with
  | inl h =>
    let : IsEmpty S := h
    have hz (i : ι) : N i = 0 := by
      by_contra! hn
      exact h.false ⟨i,⟨0,Nat.pos_of_ne_zero hn⟩⟩
    have hsub : Subsingleton (Wick.Pairing color) := ⟨fun a b => Subtype.ext (Equiv.ext fun s => h.elim s)⟩
    let : Nonempty (Wick.Pairing color) := ⟨W⟩
    simp only [hz,Nat.factorial_zero,Finset.prod_const_one]
    change (Nat.card (Wick.Pairing color))^2 = 1
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub,inferInstance⟩]
    decide
  | inr h =>
    obtain ⟨a⟩ := h
    let b := W.val a
    let i := color a
    let j := color b
    have hi : 0 < N i := Nat.zero_lt_of_lt a.2.isLt
    have hj : 0 < N j := Nat.zero_lt_of_lt b.2.isLt
    have hij : i ≠ j := fun e => W.property.2 a e.symm
    have hc (x : S) : color x = i ∨ color x = j := by
      by_contra! h
      exact cover i j (color x) hi hj (Nat.zero_lt_of_lt x.2.isLt) hij h.1.symm h.2.symm
    let E := Wick.twoFiberPairingEquiv color i j hij hc
    let F := E W
    have he : N j = N i := by
      simpa using Nat.card_congr (((factorSlots N j).symm.trans F.symm).trans (factorSlots N i))
    have count : Nat.card (Wick.Pairing color) = (N i).factorial := by
      have hcount := (Nat.card_congr (E.trans (Equiv.equivCongr (Equiv.refl _) F.symm))).trans Nat.card_perm
      have hcard := Nat.card_congr (factorSlots N i)
      exact hcount.trans (congrArg Nat.factorial (hcard.trans (Nat.card_fin _)))
    change (Nat.card (Wick.Pairing color))^2 = _
    rw [count,Finset.prod_eq_mul_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij,he,pow_two]
    intro l _ hl
    have hz : N l = 0 := by
      by_contra! hn
      exact cover i j l hi hj (Nat.pos_of_ne_zero hn) hij hl.1.symm hl.2.symm
    rw [hz,Nat.factorial_zero]

private theorem saturated_coordinate_factorial {k d : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (hk : 0 < k)
    (hsat : k + middleStepCount p = weightedMiddleTotal p + 2) (Q : OverlapCoordinate p) :
    (overlapCoordinateContractions p Q)^2 = ∏ a, (overlapCoordinateDegree p Q a).factorial := by
  apply coordinate_factorial _ (W Q)
  have hcoord (a : OverlapIncidence (Shapes ts)) (ha : 0 < overlapCoordinateDegree p Q a) :
      overlapCoordinateOf p a = Q ∧ ActiveCoordinateAt p Q.1 Q.2 a.1 := by
    unfold overlapCoordinateDegree at ha
    split_ifs at ha with hh
    · exact ⟨hh,_,_,ha,(Prod.ext_iff.mp hh).1,(Prod.ext_iff.mp hh).2⟩
    · omega
  have inj (a b : OverlapIncidence (Shapes ts)) (ha : overlapCoordinateOf p a = Q)
      (hb : overlapCoordinateOf p b = Q) (he : a.1 = b.1) : a = b := by
    obtain ⟨i,r,c⟩ := a
    obtain ⟨_,s,e⟩ := b
    cases he
    have h := Prod.ext_iff.mp (ha.trans hb.symm)
    congr 2
    · exact p.square_injective i r s (Quotient.exact h.1)
    · exact p.circle_injective i c e (Quotient.exact h.2)
  intro a b c ha hb hc hab hac hbc
  obtain ⟨ea,aa⟩ := hcoord a ha
  obtain ⟨eb,ab⟩ := hcoord b hb
  obtain ⟨ec,ac⟩ := hcoord c hc
  exact saturated_coordinate_not_three' ts p hp hk hsat Q.1 Q.2
    (fun e => hab (inj a b ea eb e)) (fun e => hac (inj a c ea ec e)) (fun e => hbc (inj b c eb ec e)) aa ab ac

open private cleanPair_encoded_factorial_product from graph.clean.block_inverse_payload

/-- All square-separator fibers have the same leaf-pair normalization as
the circle-only fiber, at every positive trace order. -/
theorem saturated_wick_leaf_pairs {k d : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (hk : 0 < k)
    (hsat : k + middleStepCount p = weightedMiddleTotal p + 2) :
    Even (∑ i, (ts i).leafCount) ∧ Nat.card (OverlapWickWitness p) = 2^((∑ i, (ts i).leafCount)/2) := by
  classical
  have hr : (Nat.card (OverlapWickWitness p))^2 = 2^(∑ i, (ts i).leafCount) := by
    rw [overlapWickWitness_card,overlapContractionCount,←Finset.prod_pow]
    simp_rw [saturated_coordinate_factorial ts p hp W hk hsat]
    rw [Finset.prod_comm]
    have hterm (a : OverlapIncidence (Shapes ts)) :
        (∏ Q : OverlapCoordinate p, (overlapCoordinateDegree p Q a).factorial) =
        ((Shapes ts a.1).index a.2.1 a.2.2).factorial := by
      rw [Finset.prod_eq_single (overlapCoordinateOf p a)]
      · simp [overlapCoordinateDegree]
      · intro q _ hq
        simp [overlapCoordinateDegree,Ne.symm hq]
      · simp
    simp_rw [hterm]
    rw [Fintype.prod_sigma]
    simp_rw [Fintype.prod_prod_type,cleanPair_encoded_factorial_product]
    exact Finset.prod_pow_eq_pow_sum ..
  let L := ∑ i, (ts i).leafCount
  change _ = 2^L at hr
  have hfact := congrArg (fun n : ℕ => n.factorization 2) hr
  simp only [Nat.factorization_pow,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two,mul_one] at hfact
  have hdiv : 2*(L/2)=L := by omega
  refine ⟨⟨L/2,by omega⟩,?_⟩
  calc
    _ = (2^L).sqrt := by rw [←hr,Nat.sqrt_eq']
    _ = 2^(L/2) := by conv_lhs => rw [←hdiv,mul_comm,pow_mul,Nat.sqrt_eq']

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalChainMoments
  ShortCollision

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- Overlap patterns of one tree word that enter the minimum stratum. A
pattern is counted once, without choosing Wick mates or physical labels. -/
noncomputable def minimumNativePatterns {q n : ℕ} (ts : Fin (2*q*(n+2)) → DerivationTree) :
    Finset (TraceOverlapPattern (Shapes ts)) :=
  Finset.univ.filter fun p => dimensionDeficit ts p = (q:ℤ) ∧ middleStepCount p = 2*q ∧
    recoveredPatternSector ts (fun _ => false) (alternatingFlip q) p ∧ Nonempty (OverlapWickWitness p)

/-- Summing out every Wick pairing at minimum deficit leaves only the
original tree coefficients and the explicit label factors of the native
patterns. The leaf-pair factor is common to every pattern of a fixed word. -/
theorem marked_minimum_sum_eq_filtered_patterns {q n d m : ℕ} (hd : 0 < d) (hq : 0 < q) (ε : ℝ)
    (T : Option ℕ) (f : DerivationTree →₀ ℝ)
    (P : ∀ ts : Fin (2*q*(n+2)) → DerivationTree, TraceOverlapPattern (Shapes ts) → Prop) :
    (∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
      if activationCopiesFit ε d T X.trees ∧ dimensionDeficit X.trees X.pattern = (q:ℤ) ∧ P X.trees X.pattern
      then signedCollisionTerm d m (fun _ : Fin (2*q) => false) X else 0) =
    ∑ w : Fin (2*q*(n+2)) → f.support,
      let ts := fun i => (w i).val
      if activationCopiesFit ε d T ts then
        (∏ i, f (ts i)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2) *
          ∑ p ∈ (minimumNativePatterns ts).filter (P ts), minimumFiberLabel d m q
            ((∑ i, (ts i).cost),(squareSeparatorBlocks p).card)
      else 0 := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  let ts := fun i => (w i).val
  let C := fun _ : Fin (2*q) => false
  rw [Fintype.sum_sigma]
  by_cases hfit : activationCopiesFit ε d T ts
  · change _ = ite (activationCopiesFit ε d T ts) _ _
    rw [ite_eq_left hfit,Finset.mul_sum,Finset.sum_filter,minimumNativePatterns,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    change (∑ W : OverlapWickWitness p, if activationCopiesFit ε d T ts ∧ dimensionDeficit ts p = (q:ℤ) ∧ P ts p then
      signedCollisionTerm d m C (⟨w,⟨p,W⟩⟩ : SupportedOriginalWickInput f (2*q*(n+2))) else 0) = _
    by_cases hP : P ts p
    · simp only [hP,and_true]
      by_cases h : dimensionDeficit ts p = (q:ℤ) ∧ middleStepCount p = 2*q ∧
          recoveredPatternSector ts C (alternatingFlip q) p ∧ Nonempty (OverlapWickWitness p)
      · obtain ⟨hz,hm,hsect,⟨W⟩⟩ := h
        rw [ite_eq_left ⟨hz,hm,hsect,⟨W⟩⟩]
        have hp := overlapMoment_ne_zero_of_witness ts hd p W
        have hs : 2*q*(n+2) + middleStepCount p = weightedMiddleTotal p + 2 := by
          have hw := weightedMiddleTotal_eq_deficit ts d p hp
          rw [hz] at hw
          rw [hm]
          zify
          push_cast at hw ⊢
          linarith
        have hcnt := (saturated_wick_leaf_pairs ts p hp W (by positivity) hs).2
        have hlabel : actualWickLabelFactor ts d m p = minimumFiberLabel d m q
            ((∑ i, (ts i).cost),(squareSeparatorBlocks p).card) := by
          obtain ⟨ha,hb⟩ := minimum_class_counts ts p hp hm hz
          unfold actualWickLabelFactor minimumFiberLabel
          rw [ha,hb]
        have he (W' : OverlapWickWitness p) :
            signedCollisionTerm d m C (⟨w,⟨p,W'⟩⟩ : SupportedOriginalWickInput f (2*q*(n+2))) =
              (∏ i, f (ts i))*actualWickLabelFactor ts d m p := by
          unfold signedCollisionTerm
          rw [ite_eq_left]
          exact ⟨hsect,by simp [C,uniformBlockMarks]⟩
        change (∑ W' : OverlapWickWitness p, if activationCopiesFit ε d T ts ∧ dimensionDeficit ts p = (q:ℤ)
          then signedCollisionTerm d m C (⟨w,⟨p,W'⟩⟩ : SupportedOriginalWickInput f (2*q*(n+2))) else 0) = _
        simp only [hfit,hz,and_self,ite_true,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ←Nat.card_eq_fintype_card,hlabel]
        change (Nat.card (OverlapWickWitness p):ℝ) * _ = _
        rw [hcnt, Nat.cast_pow,Nat.cast_ofNat,ite_eq_left hP]
        dsimp only [ts]
        ring
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro W _
        by_cases hz : dimensionDeficit ts p = (q:ℤ)
        · rw [ite_eq_left ⟨hfit,hz⟩]
          by_contra hnon
          have hgeom := minimum_survivor_geometry hd C (⟨w,⟨p,W⟩⟩ : SupportedOriginalWickInput f (2*q*(n+2))) hnon hz
          have hsect : recoveredPatternSector ts C (alternatingFlip q) p := by
            by_contra hN
            apply hnon
            unfold signedCollisionTerm
            exact ite_eq_right (fun hh => hN hh.1)
          exact h ⟨hz,hgeom.2.1,hsect,⟨W⟩⟩
        · exact ite_eq_right (fun hh => hz hh.2)
    · have hPw : ¬ P (fun i => (w i).val) p := hP
      simp [hP,hPw]
  · change _ = ite (activationCopiesFit ε d T ts) _ _
    rw [ite_eq_right hfit]
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro W _
    exact ite_eq_right (fun hh => hfit hh.1)

/-- The full minimum stratum with the Wick witnesses summed out. -/
theorem marked_minimum_sum_eq_patterns {q n d m : ℕ} (hd : 0 < d) (hq : 0 < q) (ε : ℝ)
    (T : Option ℕ) (f : DerivationTree →₀ ℝ) :
    (∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
      if activationCopiesFit ε d T X.trees ∧ dimensionDeficit X.trees X.pattern = (q:ℤ)
      then signedCollisionTerm d m (fun _ : Fin (2*q) => false) X else 0) =
    ∑ w : Fin (2*q*(n+2)) → f.support,
      let ts := fun i => (w i).val
      if activationCopiesFit ε d T ts then
        (∏ i, f (ts i)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2) *
          ∑ p ∈ minimumNativePatterns ts, minimumFiberLabel d m q
            ((∑ i, (ts i).cost),(squareSeparatorBlocks p).card)
      else 0 := by
  simpa using marked_minimum_sum_eq_filtered_patterns hd hq ε T f (fun _ _ => True)

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision

/-- Number of ordered supported realizations of one encoded shape, counted
with their concrete rooted isomorphisms. -/
noncomputable def supportedIsoCount (f : DerivationTree →₀ ℝ) (t : DerivationTree) : ℕ :=
  ∑ u : f.support, Fintype.card (BipartiteShape.Iso (Cactus.encode u.val).toShape (Cactus.encode t).toShape)

/-- The row-aspect power pays for every ordered isomorphic realization and
two copies of the remaining Wick multiplicity at deficit four. The only
excess power of two is one per square separator, at most eight. -/
theorem eighth_minimum_orbit_price {d m n : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (ts : Fin (2*4*(n+2)) → DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hp : p ∈ minimumNativePatterns (q:=4) ts) :
    (∏ i, (supportedIsoCount f (ts i):ℝ)) * (Nat.card (OverlapWickWitness p):ℝ)^2 *
      actualWickLabelFactor ts d m p ≤
    256*(4*((m:ℝ)/(d:ℝ)^2))^Nat.card (Quotient p.square)/(d:ℝ)^3 := by
  obtain ⟨hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  let R := ∑ i, (ts i).cost
  let L := ∑ i, (ts i).leafCount
  let a := Nat.card (Quotient p.square)
  let r := (squareSeparatorBlocks p).card
  let ρ := (m:ℝ)/(d:ℝ)^2
  have hM := overlapMoment_ne_zero_of_witness ts hd p W
  have hsat : 2*4*(n+2) + middleStepCount p = weightedMiddleTotal p + 2 := by
    have hw := weightedMiddleTotal_eq_deficit ts d p hM
    rw [hz] at hw
    rw [hm]
    omega
  have hbal : R = 2*a+r := by
    have h := aspect_square_cost_balance ts d p hM
    rw [←exceptionalExcess_middle_occurrence_card,middle_rows_eq_separator_roots ts p hM (by rw [hz,hm]; norm_num),
      rootRowSupport_card] at h
    exact h
  have hr : r ≤ 8 := by
    apply (Finset.card_le_card (t:=Finset.univ.filter (MiddleBlockStep p)) ?_).trans hm.le
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  obtain ⟨even,hwick⟩ := saturated_wick_leaf_pairs ts p hM W (by positivity) hsat
  have hev : L/2*2=L := Nat.div_mul_cancel even.two_dvd
  have hwk : (Nat.card (OverlapWickWitness p):ℝ)^2 = (2:ℝ)^L := by
    rw [hwick,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    exact congrArg _ hev
  have horb (i) : (supportedIsoCount f (ts i):ℝ)*(2:ℝ)^(ts i).leafCount ≤ (2:ℝ)^(ts i).cost := by
    exact_mod_cast Cactus.proper_family_iso_count (ts i) (fun u : f.support => u.val)
      Subtype.val_injective (fun u => hf u.val u.property)
  have hall := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => (by positivity :
    (0:ℝ) ≤ (supportedIsoCount f (ts i):ℝ)*2^(ts i).leafCount)) (fun i _ => horb i)
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum] at hall
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hlabel : actualWickLabelFactor ts d m p ≤ ρ^a/(d:ℝ)^3 := by
    have h := actualWickLabelFactor_le_actual_aspect (m:=m) ts hd p W
    rw [hz] at h
    apply h.trans_eq
    change (d:ℝ)*ρ^a*(d:ℝ)^(-((4:ℕ):ℝ)) = _
    rw [Real.rpow_neg hdR.le,Real.rpow_natCast]
    field_simp
  rw [hwk]
  apply (mul_le_mul hall hlabel (actualWickLabelFactor_nonneg ..) (by positivity)).trans
  change (2:ℝ)^R * (ρ^a / (d:ℝ)^3) ≤ 256*(4*ρ)^a/(d:ℝ)^3
  rw [hbal,pow_add,pow_mul,mul_pow,show (2:ℝ)^2=4 by norm_num]
  have hpow : (2:ℝ)^r ≤ 256 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hr).trans_eq (by norm_num)
  calc
    _ = (2:ℝ)^r * ((4:ℝ)^a*ρ^a/(d:ℝ)^3) := by ring
    _ ≤ 256 * ((4:ℝ)^a*ρ^a/(d:ℝ)^3) := mul_le_mul_of_nonneg_right hpow (by dsimp [ρ]; positivity)
    _ = _ := by ring

end EllipsoidFitting.Roadmap.ProfileEscape

open Filter Topology
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision

/-- The label ratio to the power of an entire first-location word is
uniformly bounded on both calibrated samples, including the upper sample.
The relative excess over one is O(K⁻³), while a word costs only O(K). -/
theorem calibrated_first_aspect_power {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ a : ℕ, a ≤ 16*(witness hε hu).size d →
      (4*((m d:ℝ)/(d:ℝ)^2))^a ≤ Real.exp 1 := by
  let P := witness hε hu
  let K := degree ε
  let δ := inverseDegreeCube K
  have hw0 : 0 ≤ P.width := by
    dsimp [P]
    rw [witness_width hε hu]
    norm_num [activationWindowConstant]
  have hm : ∀ᶠ d : ℕ in atTop, (m d:ℝ) ≤ (1+P.width*δ d)*(d:ℝ)^2/4 := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · filter_upwards [P.parameters] with d h
      have hminus : (P.sampleMinus d:ℝ) ≤ (d:ℝ)^2/4 := h.2.2.2.1
      have hδ0 : 0 ≤ δ d := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hprod := mul_nonneg (mul_nonneg hw0 hδ0) (sq_nonneg (d:ℝ))
      exact hminus.trans (by linarith only [hprod])
    · exact P.parameters.mono fun _ h => h.2.2.2.2.1
  have hK := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (degree_tendsto hu)
  filter_upwards [hm,hK.eventually_ge_atTop (16*(witnessCutoff+1)*P.width),
    (degree_tendsto hu).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with d hm hk h1 hd a ha
  let k := (K d:ℝ)
  have hk1 : 1 ≤ k := by dsimp [k,K]; exact_mod_cast h1
  have hkk : 16*(witnessCutoff+1)*P.width ≤ k := hk
  have hkpos : 0 < k := by linarith
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hδ : δ d = (k^3)⁻¹ := by
    dsimp only [δ,inverseDegreeCube,k]
    rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat]
  have hρ : 4*((m d:ℝ)/(d:ℝ)^2) ≤ 1+P.width*δ d := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hdpos)).mpr
    linarith
  have hcount : (a:ℝ) ≤ 16*(witnessCutoff+1)*k := by
    have hc : (a:ℝ) ≤ 16*(P.size d:ℝ) := by exact_mod_cast ha
    exact hc.trans ((mul_le_mul_of_nonneg_left (witness_size_le hε hu d) (by norm_num : (0:ℝ)≤16)).trans_eq (by ring))
  have hprod : (a:ℝ)*P.width ≤ k^3 := by
    have hh := (mul_le_mul_of_nonneg_right hcount hw0).trans_eq
      (by ring : 16*(witnessCutoff+1)*k*P.width = (16*(witnessCutoff+1)*P.width)*k)
    exact (hh.trans (mul_le_mul_of_nonneg_right hkk hkpos.le)).trans
      (by nlinarith only [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hk1)])
  apply (pow_le_pow_left₀ (by positivity) (hρ.trans ((by linarith only [Real.add_one_le_exp (P.width*δ d)]) :
    1+P.width*δ d ≤ Real.exp (P.width*δ d))) a).trans
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [hδ,←mul_assoc,←div_eq_mul_inv]
  exact (div_le_one (pow_pos hkpos _)).mpr hprod

/-- Uniform eighth-order bound for one minimum overlap, including all
isomorphic tree realizations. One additional leaf-pair factor is available
for summing the residual pattern types. -/
theorem calibrated_first_minimum_orbit_price_of_support_subset {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (w : Fin (2*4*(0+2)) → f.support)
        (p : TraceOverlapPattern (Shapes (fun i => (w i).val))), p ∈ minimumNativePatterns (q:=4) (n:=0) _ →
        (∏ i, (supportedIsoCount f (w i).val:ℝ)) * (Nat.card (OverlapWickWitness p):ℝ)^2 *
          actualWickLabelFactor (fun i => (w i).val) d (m d) p ≤ 256*Real.exp 1/(d:ℝ)^3 := by
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_first_aspect_power hε hu fam]
    with d ⟨hd,_,_,hf,hs,_,_⟩ hρ f₀ f hsub w p hp
  let ts := fun i => (w i).val
  have hR : (∑ i, (ts i).cost) ≤ 16*(witness hε hu).size d := by
    exact (Finset.sum_le_sum fun i _ => hs (ts i) (hsub (w i).property)).trans_eq (by simp)
  obtain ⟨hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  have hb := aspect_square_cost_balance ts d p (overlapMoment_ne_zero_of_witness ts hd p W)
  have hbound := eighth_minimum_orbit_price (m:=m d) hd f (fun t ht => hf t (hsub ht)) ts hp
  exact hbound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hρ _ (by omega)) (by norm_num)) (by positivity))

/-- The full retained input also satisfies the calibrated price. -/
theorem calibrated_first_minimum_orbit_price {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ (w : Fin (2*4*(0+2)) → f.support)
        (p : TraceOverlapPattern (Shapes (fun i => (w i).val))), p ∈ minimumNativePatterns (q:=4) (n:=0) _ →
        (∏ i, (supportedIsoCount f (w i).val:ℝ)) * (Nat.card (OverlapWickWitness p):ℝ)^2 *
          actualWickLabelFactor (fun i => (w i).val) d (m d) p ≤ 256*Real.exp 1/(d:ℝ)^3 := by
  filter_upwards [calibrated_first_minimum_orbit_price_of_support_subset hε hu fam] with d h f
  exact h f (fun _ ht => ht)

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision ActualOrientedIntervals MinimalMarkedWick HorizontalJoin VerticalTailVariance
open private momentMarks from roadmap.critical_remainder_backtrack
open private embedInput embedInput_term from roadmap.critical_remainder_first_mean

/-- The tree bound and the clean unpaired cost on the original overlap
pattern. The deficit-minimum encoder leaves this pattern intact. -/
def minimumPatternControlled {k : ℕ} (d q T L : ℕ) (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) : Prop :=
  (∀ i, (ts i).cost ≤ T) ∧ ∃ hp : overlapMoment d p ≠ 0,
    ∑ i ∈ cleanUnpairedPositions ts d p hp, (ts i).cost ≤ L*q

/-- On every contributing minimum diagram, the paid/unpaid partition is
independent of the Wick witness and can be read from the original pattern. -/
theorem controlledDiagrams_at_minimum_iff {q n d m T L : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (C : Fin (2*q) → Bool)
    (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (hx : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern=(q:ℤ)) :
    X ∈ controlledDiagrams f d n q T L ↔ minimumPatternControlled d q T L X.trees X.pattern := by
  classical
  constructor
  · intro h
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hd',z,hp,hcost⟩ := (Finset.mem_filter.mp hY).2
    have he : z=q := by exact_mod_cast hp.deficit.symm.trans hz
    subst z
    rw [markedSurvivorUnpairedCost_at_minimum hd' ⟨Y,hp⟩] at hcost
    exact ⟨fun i => (Finset.mem_filter.mp (Y.1 i).property).2,hp.nonzero,hcost⟩
  · rintro ⟨hT,hp,hcost⟩
    obtain ⟨w,p,W⟩ := X
    let v : Fin (2*q*(n+2)) → (shortInput T f).support :=
      fun i => ⟨(w i).val,Finset.mem_filter.mpr ⟨(w i).property,hT i⟩⟩
    let Y : SupportedOriginalWickInput (shortInput T f) (2*q*(n+2)) := ⟨v,⟨p,W⟩⟩
    have hlive : signedCollisionTerm d m C Y ≠ 0 := by
      rwa [←embedInput_term (T:=T) f C Y]
    have vertex (i) : (Shapes Y.trees i).vertexCount ≤ 3*T+1 := by
      change (Cactus.encode (w i).val).toShape.vertexCount ≤ _
      rw [Cactus.encode_vertexCount]
      have hit : (w i).val.cost ≤ T := hT i
      omega
    have hsurv : OrientedReferenceMarkedSurvivorProperty
        (q:=q) (n:=n) (flip:=alternatingFlip q) (d:=d) (δ:=q) (momentMarks q n T) Y := by
      dsimp only [signedCollisionTerm] at hlive
      split_ifs at hlive with hs
      · exact recoveredPatternSector_survivor_property _ hd Y C (alternatingFlip q) hs.1 hs.2
          (right_ne_zero_of_mul hlive) hz vertex
      · exact (hlive rfl).elim
    refine Finset.mem_image.mpr ⟨Y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,q,hsurv,?_⟩,rfl⟩
    rw [markedSurvivorUnpairedCost_at_minimum hd ⟨Y,hsurv⟩]
    exact hcost

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision

/-- Exact signed sum of the unpaid minimum stratum. An arbitrary additional
pattern cutoff can be retained, including the fixed-cost deficit test. -/
theorem marked_unpaid_minimum_sum_eq_patterns {q n d m T L : ℕ} (hd : 0 < d) (hq : 0 < q)
    (ε : ℝ) (headCutoff : Option ℕ) (f : DerivationTree →₀ ℝ)
    (Q : ∀ ts : Fin (2*q*(n+2)) → DerivationTree, TraceOverlapPattern (Shapes ts) → Prop) :
    (∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
      if activationCopiesFit ε d headCutoff X.trees ∧ dimensionDeficit X.trees X.pattern = (q:ℤ) ∧
          Q X.trees X.pattern ∧ X ∉ controlledDiagrams f d n q T L
      then signedCollisionTerm d m (fun _ : Fin (2*q) => false) X else 0) =
    ∑ w : Fin (2*q*(n+2)) → f.support,
      let ts := fun i => (w i).val
      if activationCopiesFit ε d headCutoff ts then
        (∏ i, f (ts i)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2) *
          ∑ p ∈ (minimumNativePatterns ts).filter
            (fun p => Q ts p ∧ ¬ minimumPatternControlled d q T L ts p),
            minimumFiberLabel d m q ((∑ i, (ts i).cost),(squareSeparatorBlocks p).card)
      else 0 := by
  have he := marked_minimum_sum_eq_filtered_patterns (m:=m) hd hq ε headCutoff f
    (fun ts p => Q ts p ∧ ¬ minimumPatternControlled d q T L ts p)
  refine Eq.trans ?_ (he.trans ?_)
  swap
  · apply Finset.sum_congr rfl
    intro w _
    dsimp only
    split_ifs
    · congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p
      simp
    · rfl
  apply Finset.sum_congr rfl
  intro X _
  by_cases hx : signedCollisionTerm d m (fun _ : Fin (2*q) => false) X = 0
  · simp [hx]
  by_cases hz : dimensionDeficit X.trees X.pattern = (q:ℤ)
  · have hmem := controlledDiagrams_at_minimum_iff (T:=T) (L:=L) hd f _ X hx hz
    by_cases hm : X ∈ controlledDiagrams f d n q T L
    · simp [hm,hmem.mp hm]
    · have hp : ¬ minimumPatternControlled d q T L X.trees X.pattern := fun h => hm (hmem.mpr h)
      simp [hm,hp]
  · simp [hz]

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision
open private deficit_of_nonzero from roadmap.critical_minimum_deficit

/-- Native minimum patterns left after removing the paid diagrams. -/
noncomputable def firstUnpaidBarePatterns (d : ℕ) (ts : Fin (2*4*(0+2)) → DerivationTree) :=
  (minimumNativePatterns ts).filter
    (fun p => ¬ minimumPatternControlled d 4 ⌊(d:ℝ)^(1/512:ℝ)⌋₊ ⌊Real.log d/16⌋₊ ts p)

/-- The minimum part of the unpaid first eighth moment, on sixteen
supported trees and bare native overlap patterns. -/
noncomputable def firstUnpaidMinimumPatterns (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Fin (2*4*(0+2)) → f.support,
    let ts := fun i => (w i).val
    if activationCopiesFit ε d (some T) ts then
      (∏ i, f (ts i)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2) *
        ∑ p ∈ firstUnpaidBarePatterns d ts,
          minimumFiberLabel d m 4 ((∑ i, (ts i).cost),(squareSeparatorBlocks p).card)
    else 0

/-- Unpaid diagrams with at least one excess unit of dimension deficit. -/
noncomputable def firstUnpaidExcessEighthWords (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X : SupportedOriginalWickInput f (2*4*(0+2)),
    if activationCopiesFit ε d (some T) X.trees ∧ 4 < dimensionDeficit X.trees X.pattern ∧
        ¬ fixedCostPaid d (2*4*(0+2)) 4 (∑ i, (X.trees i).cost) (dimensionDeficit X.trees X.pattern).toNat ∧
        X ∉ activationPairedDiagrams f d 0
    then signedCollisionTerm d m (fun _ : Fin (2*4) => false) X else 0

private theorem fixedCost_unpaid_at_four (d : ℕ) (ts : Fin (2*4*(0+2)) → DerivationTree) :
    ¬ fixedCostPaid d (2*4*(0+2)) 4 (∑ i, (ts i).cost) 4 := by
  let R := ∑ i, (ts i).cost
  have hR : 0 < R := (ts 0).cost_pos.trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le (ts i).cost)
    (Finset.mem_univ 0))
  have h1 : 1 < (240*2^12*(4*(2*4*(0+2)))^4)^R :=
    one_lt_pow₀ (by decide) (by omega)
  have h2 : 0 < (4*R+1)^(R/2+4) := by positivity
  intro h
  have hle : (240*2^12*(4*(2*4*(0+2)))^4)^R * (4*R+1)^(R/2+4) ≤ 1 := by
    simpa only [Nat.sub_self,pow_zero] using h.2
  exact (not_lt_of_ge hle) (h1.trans_le (Nat.le_mul_of_pos_right _ h2))

/-- Exact minimum/excess split of the residual that enters the 7/4
criterion. The first summand uses no Wick witnesses or chosen quotients. -/
theorem firstUnpaidEighthWords_eq_minimum_add_excess {d : ℕ} (hd : 0 < d) (ε : ℝ) (m T : ℕ)
    (f : DerivationTree →₀ ℝ) :
    firstUnpaidEighthWords ε d m T f =
      firstUnpaidMinimumPatterns ε d m T f + firstUnpaidExcessEighthWords ε d m T f := by
  let A := ⌊(d:ℝ)^(1/512:ℝ)⌋₊
  let B := ⌊Real.log d/16⌋₊
  let M := ∑ X : SupportedOriginalWickInput f (2*4*(0+2)),
    if activationCopiesFit ε d (some T) X.trees ∧ dimensionDeficit X.trees X.pattern = (4:ℤ) ∧
        X ∉ activationPairedDiagrams f d 0 then signedCollisionTerm d m (fun _ : Fin (2*4) => false) X else 0
  have hM : M = firstUnpaidMinimumPatterns ε d m T f := by
    have he := marked_unpaid_minimum_sum_eq_patterns (q:=4) (n:=0) (T:=A) (L:=B) (m:=m) hd
        (by decide) ε (some T) f (fun _ _ => True)
    simp only [M,firstUnpaidMinimumPatterns,firstUnpaidBarePatterns,activationPairedDiagrams,A,B,true_and,Nat.cast_ofNat,Finset.sum_filter] at he ⊢
    exact he
  rw [← hM]
  unfold firstUnpaidEighthWords firstUnpaidExcessEighthWords M
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  let C := fun _ : Fin (2*4) => false
  by_cases hx : signedCollisionTerm d m C X = 0
  · dsimp only [C] at hx
    simp [hx]
  have hlow := deficit_of_nonzero hd f C X hx
  rcases hlow.eq_or_lt with hm | he
  · change (4:ℤ) = _ at hm
    simp [hm.symm,fixedCost_unpaid_at_four d X.trees]
  · change (4:ℤ) < _ at he
    have hne : ¬ dimensionDeficit X.trees X.pattern = (4:ℤ) := by omega
    simp [he,hne]

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision

/-- Absolute coefficient sum weighted by the number of unpaid bare patterns,
divided by the supported shape multiplicities and the remaining leaf-pair
factor. All physical labels have been eliminated. -/
noncomputable def firstUnpaidMinimumCount (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Fin (2*4*(0+2)) → f.support,
    let ts := fun i => (w i).val
    if activationCopiesFit ε d (some T) ts then
      |∏ i, f (ts i)| * (firstUnpaidBarePatterns d ts).card /
        ((∏ i, (supportedIsoCount f (ts i):ℝ)) * (2:ℝ)^((∑ i, (ts i).leafCount)/2))
    else 0

private theorem supportedIsoCount_pos (f : DerivationTree →₀ ℝ) (u : f.support) :
    0 < supportedIsoCount f u.val := by
  have h : 0 < Fintype.card (BipartiteShape.Iso (Cactus.encode u.val).toShape (Cactus.encode u.val).toShape) :=
    Fintype.card_pos_iff.mpr ⟨BipartiteShape.Iso.refl _⟩
  exact h.trans_le (Finset.single_le_sum
    (fun (v : f.support) _ => Nat.zero_le (Fintype.card (BipartiteShape.Iso (Cactus.encode v.val).toShape
      (Cactus.encode u.val).toShape))) (Finset.mem_univ u))

/-- A purely combinatorial weighted count bounds the entire unpaid minimum
sum. It may grow as d^(3-p) when the desired eighth-moment power is p. -/
theorem calibrated_first_unpaid_minimum_count {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ, |firstUnpaidMinimumPatterns ε d (m d) T f| ≤
        256*Real.exp 1/(d:ℝ)^3 * firstUnpaidMinimumCount ε d T f := by
  filter_upwards [calibrated_first_minimum_orbit_price_of_support_subset hε hu fam,
    eventually_gt_atTop (0:ℕ)] with d hprice hd f₀ f hsub T
  let H := 256*Real.exp 1/(d:ℝ)^3
  unfold firstUnpaidMinimumPatterns firstUnpaidMinimumCount
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro w _
  let ts := fun i => (w i).val
  let s := firstUnpaidBarePatterns d ts
  let b := (2:ℝ)^((∑ i, (ts i).leafCount)/2)
  let a := ∏ i, (supportedIsoCount f (ts i):ℝ)
  let G := ∏ i, f (ts i)
  let label := fun p : TraceOverlapPattern (Shapes ts) => minimumFiberLabel d (m d) 4
    ((∑ i, (ts i).cost),(squareSeparatorBlocks p).card)
  have ha : 0 < a := Finset.prod_pos fun i _ => by exact_mod_cast supportedIsoCount_pos f (w i)
  have hb : 0 < b := by dsimp [b]; positivity
  change |if activationCopiesFit ε d (some T) ts then G*b*∑ p ∈ s, label p else 0| ≤
    H*(if activationCopiesFit ε d (some T) ts then |G| * s.card/(a*b) else 0)
  split_ifs with hfit
  · have pointwise p (hp : p ∈ s) : 0 ≤ label p ∧ b*label p ≤ H/(a*b) := by
      have hn : p ∈ minimumNativePatterns ts := (Finset.mem_filter.mp hp).1
      obtain ⟨hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp hn).2
      have hnon := overlapMoment_ne_zero_of_witness ts hd p W
      have hsat : 2*4*(0+2)+middleStepCount p = weightedMiddleTotal p+2 := by
        have hw := weightedMiddleTotal_eq_deficit ts d p hnon
        rw [hz] at hw
        omega
      have hw := (saturated_wick_leaf_pairs ts p hnon W (by decide) hsat).2
      have hwick : (Nat.card (OverlapWickWitness p):ℝ) = b := by
        dsimp only [b]
        exact_mod_cast hw
      have hlabel : actualWickLabelFactor ts d (m d) p = label p := by
        obtain ⟨hs,hc⟩ := minimum_class_counts ts p hnon hm hz
        unfold actualWickLabelFactor label minimumFiberLabel
        rw [hs,hc]
      refine ⟨hlabel ▸ actualWickLabelFactor_nonneg ..,(le_div_iff₀ (mul_pos ha hb)).mpr ?_⟩
      have bound := hprice f hsub w p hn
      change a*(Nat.card (OverlapWickWitness p):ℝ)^2*actualWickLabelFactor ts d (m d) p ≤ H at bound
      rw [hwick,hlabel] at bound
      linarith only [bound]
    have hsum := Finset.sum_le_sum (fun p hp => (pointwise p hp).2)
    rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hsum
    have hl := Finset.sum_nonneg (fun p hp => (pointwise p hp).1)
    rw [mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg hb.le hl)]
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg G)).trans_eq (by ring)
  · simp

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin

/-- A count with growth d^(3-p) and a one-sided excess estimate combine
at the same power p, on any supported restriction and any cutoff schedule. -/
theorem calibrated_first_unpaid_of_count_and_excess {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    {f : ℕ → DerivationTree →₀ ℝ} {T : ℕ → ℕ} {M B p : ℝ}
    (hsub : ∀ᶠ d : ℕ in atTop, (f d).support ⊆ (retainedWith ε c (witness hε hu).size d).support)
    (hcount : ∀ᶠ d : ℕ in atTop, firstUnpaidMinimumCount ε d (T d) (f d) ≤ M*(d:ℝ)^(3-p))
    (hexcess : ∀ᶠ d : ℕ in atTop, firstUnpaidExcessEighthWords ε d (m d) (T d) (f d) ≤ B*(d:ℝ)^(-p)) :
    ∀ᶠ d : ℕ in atTop, firstUnpaidEighthWords ε d (m d) (T d) (f d) ≤
      (256*Real.exp 1*M+B)*(d:ℝ)^(-p) := by
  filter_upwards [calibrated_first_unpaid_minimum_count hε hu fam,hsub,hcount,hexcess,
    eventually_gt_atTop (0:ℕ)] with d hmin hsub hcount hexcess hd
  have hr : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm := (le_abs_self _).trans ((hmin (f d) hsub (T d)).trans
    (mul_le_mul_of_nonneg_left hcount (by positivity)))
  rw [firstUnpaidEighthWords_eq_minimum_add_excess hd]
  apply (add_le_add hm hexcess).trans_eq
  rw [Real.rpow_sub hr,Real.rpow_ofNat,Real.rpow_neg hr.le]
  field_simp [ne_of_gt hr,ne_of_gt (Real.rpow_pos_of_pos hr p)]

end EllipsoidFitting.Roadmap.ProfileEscape
