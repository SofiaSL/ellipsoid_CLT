import roadmap.critical_filtered_eighth_words

/-! # Removing logarithmic total cost per unit of deficit

The marked quotient's ordinary trees form a subset of the sixteen original
tree positions. A bound on total tree cost therefore controls the entire
diagram independently of its Wick pairing. On either calibrated sample the
resulting unsigned mass is at most two times d^(-9/4). -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision
  ActualOrientedIntervals MinimalMarkedWick VerticalTailVariance
open private momentMarks from roadmap.critical_remainder_backtrack
open private embedInput embedInput_term from roadmap.critical_remainder_first_mean
open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words

/-- The ordinary cost of the selected marked quotient is no larger than the
total cost of the original trees for any trace order or deficit. -/
theorem marked_unpaired_cost_le_total {f : DerivationTree →₀ ℝ} {q n d z : ℕ}
    {flip : Fin (2*q) → Bool} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (X : OrientedReferenceMarkedSurvivorInput f q n d z (flip:=flip) marks) :
    markedSurvivorUnpairedCost hd X ≤ ∑ i, (X.val.trees i).cost := by
  let Z := encodeOrientedReferenceMarkedSurvivor hd X
  let Y := encodeActualMarkedOriginalExtension hd Z.2
  change Y.1.val.referenceOrdinaryCost ≤ _
  rw [ActualReferenceCoreInput.referenceOrdinaryCost_eq,actualReferenceLastTreeRun_trees_cost]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- A live diagram with short trees and sufficiently small aggregate cost is
in the controlled family, uniformly in its Wick witness. -/
theorem controlledDiagrams_of_total_cost {q n d m T L : ℕ} (hd : 0 < d)
    (f : DerivationTree →₀ ℝ) (C : Fin (2*q) → Bool)
    (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (hx : signedCollisionTerm d m C X ≠ 0)
    (hT : ∀ i, (X.trees i).cost ≤ T)
    (hR : ∑ i, (X.trees i).cost ≤ L*(dimensionDeficit X.trees X.pattern).toNat) :
    X ∈ controlledDiagrams f d n q T L := by
  obtain ⟨w,p,W⟩ := X
  let v : Fin (2*q*(n+2)) → (shortInput T f).support :=
    fun i => ⟨(w i).val,Finset.mem_filter.mpr ⟨(w i).property,hT i⟩⟩
  let Y : SupportedOriginalWickInput (shortInput T f) (2*q*(n+2)) := ⟨v,⟨p,W⟩⟩
  have hlive : signedCollisionTerm d m C Y ≠ 0 := by rwa [←embedInput_term (T:=T) f C Y]
  have vertex (i) : (Shapes Y.trees i).vertexCount ≤ 3*T+1 := by
    change (Cactus.encode (w i).val).toShape.vertexCount ≤ _
    rw [Cactus.encode_vertexCount]
    have hit : (w i).val.cost ≤ T := hT i
    omega
  let z := (dimensionDeficit Y.trees p).toNat
  have he : dimensionDeficit Y.trees p = (z:ℤ) :=
    (Int.toNat_of_nonneg (dimensionDeficit_nonneg Y.trees d p (overlapMoment_ne_zero_of_witness _ hd p W))).symm
  have hs : OrientedReferenceMarkedSurvivorProperty
      (q:=q) (n:=n) (flip:=alternatingFlip q) (d:=d) (δ:=z) (momentMarks q n T) Y := by
    dsimp only [signedCollisionTerm] at hlive
    split_ifs at hlive with hs
    · exact recoveredPatternSector_survivor_property _ hd Y C (alternatingFlip q) hs.1 hs.2
        (right_ne_zero_of_mul hlive) he vertex
    · exact (hlive rfl).elim
  refine Finset.mem_image.mpr ⟨Y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,z,hs,?_⟩,rfl⟩
  exact (marked_unpaired_cost_le_total hd ⟨Y,hs⟩).trans hR

/-- An aggregate-cost test on the original trees and the original deficit;
it is independent of the marked encoder and the chosen Wick witness. -/
def firstTotalCostPaid {k : ℕ} (d : ℕ) (ts : Fin k → DerivationTree) (p : TraceOverlapPattern (Shapes ts)) : Prop :=
  (∀ i, (ts i).cost ≤ ⌊(d:ℝ)^(1/8192:ℝ)⌋₊) ∧
  (∑ i, (ts i).cost) ≤ ⌊Real.log d/4⌋₊*(dimensionDeficit ts p).toNat

/-- Every subset passing the native aggregate-cost test has absolute
eighth-moment mass at most 2 d^(-9/4) on arbitrary support filters. -/
theorem calibrated_first_total_cost_mass {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ (P : DerivationTree → Prop) [DecidablePred P], let g := f.filter P
      ∀ (C : Fin (2*4) → Bool) (V : Finset (SupportedOriginalWickInput g (2*4*(0+2)))),
        (∀ X ∈ V, firstTotalCostPaid d X.trees X.pattern) →
        ∑ X ∈ V, |signedCollisionTerm d (m d) C X| ≤ 2*(d:ℝ)^(-(9/4:ℝ)) := by
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hp : 23*(1/8192:ℝ)+55*(1/8192)+(1/4)*Real.log 2 < 3/16 := by linarith only [Real.log_two_lt_d9]
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8192)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [controlled_diagrams_polynomial (q:=4) (by decide) (by norm_num) hp (by norm_num),
    calibrated_profile_inputs hε hu fam,hadm.aspect_range,ht.eventually_ge_atTop 3]
    with d H hc ha h3 f P _ g C V hV
  let γ := aspect d (m d)
  have hg : orderedMass γ g ≤ 1 :=
    (orderedMass_filter_le γ (by unfold γ aspect; positivity) f P).trans hc.2.2.2.2.2.1
  let T := ⌊(d:ℝ)^(1/8192:ℝ)⌋₊
  let L := ⌊Real.log d/4⌋₊
  let D := controlledDiagrams g d 0 4 T L
  change (3:ℝ) ≤ (d:ℝ)^(1/8192:ℝ) at h3
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hc.1
  have h := H (m d) 0 T L γ g (by simpa only [Nat.cast_zero,zero_add] using h3)
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    ((Nat.floor_le (div_nonneg (Real.log_nonneg hd1) (by norm_num : (0:ℝ)≤4))).trans_eq (by ring))
    (fun t ht => hc.2.2.2.1 t (Finset.mem_filter.mp ht).1) (by unfold γ aspect; ring) ha.1 ha.2 hg C
  change (∑ X ∈ D, |signedCollisionTerm d (m d) C X|) ≤ _ at h
  rw [show 1+(3/16-1)*((4:ℕ):ℝ) = -(9/4:ℝ) by norm_num] at h
  apply le_trans _ h
  let F := fun X : SupportedOriginalWickInput g (2*4*(0+2)) => |signedCollisionTerm d (m d) C X|
  calc
    _ = ∑ X ∈ V.filter (fun X => signedCollisionTerm d (m d) C X ≠ 0), F X := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro X hx ho
      have hz : signedCollisionTerm d (m d) C X = 0 := by simpa [hx] using ho
      exact abs_eq_zero.mpr hz
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun X hX =>
      controlledDiagrams_of_total_cost hc.1 g C X (Finset.mem_filter.mp hX).2
        (hV X (Finset.mem_filter.mp hX).1).1 (hV X (Finset.mem_filter.mp hX).1).2)
      (fun _ _ _ => abs_nonneg _)

/-- At any deficit at least four, total cost through four times the
logarithmic budget suffices by itself, with no separate tree-size premise. -/
theorem firstTotalCostPaid_of_logarithmic_cost :
    ∀ᶠ d : ℕ in atTop, ∀ {k : ℕ} (ts : Fin k → DerivationTree) (p : TraceOverlapPattern (Shapes ts)),
      4 ≤ (dimensionDeficit ts p).toNat → (∑ i, (ts i).cost) ≤ 4*⌊Real.log d/4⌋₊ →
      firstTotalCostPaid d ts p := by
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8192)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [hlog,eventually_ge_atTop (1:ℕ)] with d hl hd k ts p hz hR
  have h0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hT : Real.log d ≤ (d:ℝ)^(1/8192:ℝ) := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg h0,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul] using hl
  refine ⟨?_,hR.trans ((Nat.mul_comm ..).le.trans (Nat.mul_le_mul_left _ hz))⟩
  have hb := Nat.floor_le (div_nonneg h0 (by norm_num : (0:ℝ)≤4))
  intro i
  apply Nat.le_floor
  have hi := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => (ts i).cost)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hc : ((ts i).cost:ℝ) ≤ 4*(⌊Real.log d/4⌋₊:ℝ) := by exact_mod_cast hi.trans hR
  linarith

/-- The remaining signed first sum after the total-cost removal, with the
original marks and paid-diagram restrictions. -/
noncomputable def firstLargeCostUnpaidEighthWords (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X : SupportedOriginalWickInput f (2*4*(0+2)),
    if (activationCopiesFit ε d (some T) X.trees ∧
        ¬ fixedCostPaid d (2*4*(0+2)) 4 (∑ i, (X.trees i).cost) (dimensionDeficit X.trees X.pattern).toNat ∧
        X ∉ activationPairedDiagrams f d 0) ∧ ¬ firstTotalCostPaid d X.trees X.pattern
    then signedCollisionTerm d m (fun _ : Fin (2*4) => false) X else 0

/-- Removing the native total-cost region from the signed residual costs
at most 2 d^(-9/4), uniformly in the long-tree cutoff and support filter. -/
theorem calibrated_first_unpaid_sub_large_cost {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ (P : DerivationTree → Prop) [DecidablePred P], let g := f.filter P
      ∀ T, |firstUnpaidEighthWords ε d (m d) T g - firstLargeCostUnpaidEighthWords ε d (m d) T g| ≤
        2*(d:ℝ)^(-(9/4:ℝ)) := by
  filter_upwards [calibrated_first_total_cost_mass hε hu fam] with d hb f P _ g T
  let I := SupportedOriginalWickInput g (2*4*(0+2))
  let C := fun _ : Fin (2*4) => false
  let V := (Finset.univ : Finset I).filter (fun X => firstTotalCostPaid d X.trees X.pattern)
  have h := hb P C V (fun X hX => (Finset.mem_filter.mp hX).2)
  apply le_trans _ h
  dsimp only [V] at h ⊢
  rw [Finset.sum_filter]
  unfold firstUnpaidEighthWords firstLargeCostUnpaidEighthWords
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro X _
  by_cases hp : firstTotalCostPaid d X.trees X.pattern
  · rw [ite_eq_left hp,ite_eq_right (not_and_of_not_right _ (not_not.mpr hp)),sub_zero]
    split <;> first | exact le_rfl | exact abs_zero.le.trans (abs_nonneg _)
  · simp only [hp,not_false_eq_true,and_true,sub_self,abs_zero,ite_false,le_rfl]

end EllipsoidFitting.Roadmap.ProfileEscape
