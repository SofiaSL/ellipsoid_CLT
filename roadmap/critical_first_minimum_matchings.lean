import roadmap.critical_first_minimum_orbits

/-! # Minimum multiplicity paid by all matchings of sixteen trees

Pair the positions after any permutation. The absolute coefficient, leaf and
cost factors are symmetric, so the sum of all pairing budgets still costs
only a fixed factor. The native overlap and its long marks stay in place. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision
  VerticalTailVariance
open private halfAmplitude halfAmplitude_mass halfAmplitude_product halfword_schur
  firstSelectedMinimum_le_half_kernel halfIsoBudget_weight treeIsoWeight treeIsoWeight_symm
  product_isoWeight_row firstMinimum_sdiff from roadmap.critical_first_minimum_orbits
open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words

private abbrev Positions := Fin (2*4*(0+2))
private abbrev Word (f : DerivationTree →₀ ℝ) := Positions → f.support

/-- Sum the isomorphism capacities over the position orderings. Pair i with
i+8 after reordering. Multiple orderings of a single matching are allowed. -/
noncomputable def firstMatchingBudget (ts : Fin (2*4*(0+2)) → DerivationTree) : ℕ :=
  ∑ e : Equiv.Perm (Fin (2*4*(0+2))), firstHalfIsoBudget (ts ∘ e)

/-- A positive budget is equivalent to a perfect matching of the sixteen
positions by boundary-preserving isomorphic tree shapes. -/
theorem firstMatchingBudget_pos_iff (ts : Fin (2*4*(0+2)) → DerivationTree) :
    0 < firstMatchingBudget ts ↔ ∃ e : Equiv.Perm (Fin (2*4*(0+2))), ∀ i : Fin 8,
      Nonempty (BipartiteShape.Iso (Cactus.encode (ts (e (Fin.castAdd 8 i)))).toShape
        (Cactus.encode (ts (e (Fin.natAdd 8 i)))).toShape) := by
  unfold firstMatchingBudget firstHalfIsoBudget
  simp only [Function.comp_apply,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_univ,true_and]
  apply exists_congr
  intro e
  rw [Nat.pos_iff_ne_zero,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_const,←Nat.pos_iff_ne_zero,Fintype.card_pos_iff]

private noncomputable def symmetricWeight {f : DerivationTree →₀ ℝ} (γ : ℝ) (w : Word f) : ℝ :=
  let ts := fun i => (w i).val
  (Real.sqrt γ)^(∑ i, (ts i).cost) * |∏ i, f (ts i)| *
    ((2:ℝ)^((∑ i, (ts i).leafCount)/2)/(Real.sqrt 2)^(∑ i, (ts i).cost))

private theorem symmetricWeight_reorder {f : DerivationTree →₀ ℝ} (γ : ℝ) (e : Equiv.Perm Positions)
    (w : Word f) : symmetricWeight γ (w ∘ e) = symmetricWeight γ w := by
  unfold symmetricWeight
  dsimp only [Function.comp_apply]
  rw [e.bijective.sum_comp (fun i => (w i).val.cost),e.bijective.sum_comp (fun i => (w i).val.leafCount),
    e.bijective.prod_comp (fun i => f (w i).val)]

private theorem join_sum {f : DerivationTree →₀ ℝ} (F : Word f → ℝ) :
    ∑ w, F w = ∑ x : FirstHalfWord f, ∑ y : FirstHalfWord f, F (Fin.append x y) := by
  let e := Fin.appendEquiv (α:=f.support) 8 8
  change ∑ w, F w = ∑ x, ∑ y, F (e (x,y))
  rw [←Fintype.sum_prod_type (fun z => F (e z))]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private theorem fixed_pair_mass {f : DerivationTree →₀ ℝ} (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) :
    ∑ w : Word f, symmetricWeight γ w * firstHalfIsoBudget (fun i => (w i).val) ≤ (orderedMass γ f)^8 := by
  let A := @halfAmplitude f γ
  let K := fun x y : FirstHalfWord f => ∏ i, treeIsoWeight (x i).val (y i).val
  have hrows := halfword_schur A K 1 (fun x y => by dsimp [K,treeIsoWeight]; positivity)
    (product_isoWeight_row hf) (fun y => by
      dsimp only [K]
      simp_rw [fun (x : FirstHalfWord f) i => treeIsoWeight_symm (x i).val (y i).val]
      exact product_isoWeight_row hf y)
  rw [show (∑ x, (A x)^2) = (orderedMass γ f)^8 from halfAmplitude_mass hγ,mul_one] at hrows
  rw [join_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)) hrows
  dsimp only
  change symmetricWeight γ (Fin.append x y) * (firstHalfIsoBudget (firstJoinedTrees x y):ℝ) = A x*A y*K x y
  rw [show A x*A y = _ from halfAmplitude_product γ x y,show K x y = _ from (halfIsoBudget_weight x y).symm]
  unfold symmetricWeight
  dsimp only
  change _ = ((Real.sqrt γ)^(∑ i, ((Fin.append x y i).val).cost) * |∏ i, f (Fin.append x y i).val|)*
    ((firstHalfIsoBudget (firstJoinedTrees x y):ℝ)*(2:ℝ)^((∑ i, ((Fin.append x y i).val).leafCount)/2)/
      (Real.sqrt 2)^(∑ i, ((Fin.append x y i).val).cost))
  ring

private theorem permuted_mass {f : DerivationTree →₀ ℝ} (γ : ℝ) (B : (Positions → DerivationTree) → ℕ)
    (H : ℝ) (hB : ∑ w : Word f, symmetricWeight γ w * B (fun i => (w i).val) ≤ H) :
    ∑ w : Word f, symmetricWeight γ w * (∑ e : Equiv.Perm Positions, B ((fun i => (w i).val) ∘ e) : ℕ) ≤
      (Nat.factorial 16:ℝ)*H := by
  let F := fun w : Word f => symmetricWeight γ w * (B (fun i => (w i).val):ℝ)
  have each (e : Equiv.Perm Positions) : (∑ w : Word f, F (w ∘ e)) ≤ H := by
    let E : Word f ≃ Word f := ⟨(fun w => w ∘ e),(fun w => w ∘ e.symm),
      (fun w => by funext i; simp),(fun w => by funext i; simp)⟩
    change (∑ w, F (E w)) ≤ _
    rw [Equiv.sum_comp E]
    exact hB
  simp_rw [Nat.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun e _ => each e
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at hs
  apply le_trans _ hs
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro w _
  dsimp only [F]
  rw [symmetricWeight_reorder]
  rfl

private theorem all_pair_mass {f : DerivationTree →₀ ℝ} (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) :
    ∑ w : Word f, symmetricWeight γ w * firstMatchingBudget (fun i => (w i).val) ≤
      (Nat.factorial 16:ℝ)*(orderedMass γ f)^8 :=
  permuted_mass γ firstHalfIsoBudget _ (fixed_pair_mass γ hγ hf)

private theorem selected_le_budget {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector)
    (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts)
    (B : (Positions → DerivationTree) → ℕ) (b : ℕ) (hbudget : ∀ ts, (P ts).card ≤ b*B ts)
    (H : ℝ) (hB : ∑ w : Word f, symmetricWeight (aspect d m) w * B (fun i => (w i).val) ≤ H) :
    |firstSelectedMinimum ε d m T f P| ≤ (4:ℝ)^8/(d:ℝ)^3 * (b*H) := by
  let γ := aspect d m
  let F := fun w : Word f => symmetricWeight γ w * (B (fun i => (w i).val):ℝ)
  apply (firstSelectedMinimum_le_half_kernel hd hm ε T f P hP).trans (mul_le_mul_of_nonneg_left _ (by positivity))
  have h := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg b)
  change b*∑ w, F w ≤ _ at h
  apply le_trans _ h
  rw [join_sum F,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  let ts := firstJoinedTrees x y
  have hw : 0 ≤ symmetricWeight γ (Fin.append x y) := by dsimp [symmetricWeight]; positivity
  have hi : ((P ts).card:ℝ) ≤ b*(B ts:ℝ) := by exact_mod_cast hbudget ts
  by_cases hf' : activationCopiesFit ε d (some T) ts
  · have he : firstMinimumKernel ε d T P x y =
        ((P ts).card:ℝ)*(2:ℝ)^((∑ i, (ts i).leafCount)/2)/(Real.sqrt 2)^(∑ i, (ts i).cost) := ite_eq_left hf'
    rw [he,show halfAmplitude γ x * halfAmplitude γ y = _ from halfAmplitude_product γ x y]
    apply le_trans _ ((mul_le_mul_of_nonneg_left hi hw).trans_eq (mul_left_comm _ _ _))
    let v := (Real.sqrt γ)^(∑ i, (ts i).cost)*|∏ i, f (ts i)|
    let L := (2:ℝ)^((∑ i, (ts i).leafCount)/2)
    let R := (Real.sqrt 2)^(∑ i, (ts i).cost)
    change v*((P ts).card*L/R) ≤ v*(L/R)*(P ts).card
    exact le_of_eq (by ring)
  · rw [show firstMinimumKernel ε d T P x y = 0 from ite_eq_right hf',mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hw (Nat.cast_nonneg _))

/-- At target power p, the isomorphisms can use every possible pairing
of the sixteen positions. The cost is at most one fixed factor per ordering. -/
theorem firstSelectedMinimum_le_all_pairings {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (P : FirstPatternSelector) (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts)
    (b : ℕ) (hbudget : ∀ ts, (P ts).card ≤ b*firstMatchingBudget ts) :
    |firstSelectedMinimum ε d m T f P| ≤
      (4:ℝ)^8/(d:ℝ)^3 * (b*((Nat.factorial 16:ℝ)*(orderedMass (aspect d m) f)^8)) := by
  exact selected_le_budget hd hm ε T f P hP _ b hbudget _ (all_pair_mass _ (by unfold aspect; positivity) hf)

private theorem matchingCapacity (d b : ℕ) (ts : Positions → DerivationTree) :
    ∃ V ⊆ firstUnpaidBarePatterns d ts, V.card = min (firstUnpaidBarePatterns d ts).card (b*firstMatchingBudget ts) :=
  Finset.exists_subset_card_eq (min_le_left _ _)

/-- A maximal allowed choice of unpaid native patterns in each word. -/
noncomputable def firstMatchingCoveredAt (d b : ℕ) : FirstPatternSelector :=
  fun ts => (matchingCapacity d b ts).choose

/-- Surviving native patterns after spending the full matching budget. -/
noncomputable def firstMatchingResidualAt (d b : ℕ) : FirstPatternSelector :=
  fun ts => firstUnpaidBarePatterns d ts \ firstMatchingCoveredAt d b ts

theorem firstMatchingResidualAt_subset (d b : ℕ) (ts : Fin (2*4*(0+2)) → DerivationTree) :
    firstMatchingResidualAt d b ts ⊆ firstUnpaidBarePatterns d ts :=
  Finset.sdiff_subset

theorem firstMatchingResidualAt_card (d b : ℕ) (ts : Fin (2*4*(0+2)) → DerivationTree) :
    (firstMatchingResidualAt d b ts).card = (firstUnpaidBarePatterns d ts).card - b*firstMatchingBudget ts := by
  have h := (matchingCapacity d b ts).choose_spec
  unfold firstMatchingResidualAt firstMatchingCoveredAt
  rw [Finset.card_sdiff_of_subset h.1,h.2]
  omega

/-- Discarding a polynomial multiple of all orientation-pair budgets
has the target rate on either calibrated input, including all support filters. -/
theorem calibrated_first_minimum_sub_matchingResidual_power {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (p : ℝ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T : ℕ, |firstUnpaidMinimumPatterns ε d (m d) T f -
        firstSelectedMinimum ε d (m d) T f (firstMatchingResidualAt d ⌊(d:ℝ)^(3-p)⌋₊)| ≤
        ((4:ℝ)^8*(Nat.factorial 16:ℝ))*(d:ℝ)^(-p) := by
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hc f₀ keep _ f T
  let b := ⌊(d:ℝ)^(3-p)⌋₊
  have hprop (t) (ht : t ∈ f.support) := hc.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have hm := (orderedMass_filter_le (aspect d (m d)) (by unfold aspect; positivity) f₀ keep).trans hc.2.2.2.2.2.1
  have hsub (ts) : firstMatchingCoveredAt d b ts ⊆ firstUnpaidBarePatterns d ts := (matchingCapacity d b ts).choose_spec.1
  rw [firstUnpaidMinimumPatterns_eq_half]
  change |firstSelectedMinimum ε d (m d) T f _ -
    firstSelectedMinimum ε d (m d) T f (fun ts => firstUnpaidBarePatterns d ts \ firstMatchingCoveredAt d b ts)| ≤ _
  rw [firstMinimum_sdiff hsub]
  apply (firstSelectedMinimum_le_all_pairings hc.1 hc.2.1 ε T f hprop _ (fun ts =>
    (hsub ts).trans (Finset.filter_subset _ _)) b (fun ts => (matchingCapacity d b ts).choose_spec.2.le.trans (min_le_right _ _))).trans
  have hd : 0 < (d:ℝ) := by exact_mod_cast hc.1
  have hcard : (b:ℝ) ≤ (d:ℝ)^(3-p) := Nat.floor_le (Real.rpow_nonneg hd.le _)
  have hM : (orderedMass (aspect d (m d)) f)^8 ≤ 1 := pow_le_one₀ (Finset.sum_nonneg
    (fun _ _ => mul_nonneg (pow_nonneg (by unfold aspect; positivity) _) (sq_nonneg _))) hm
  have hS : (Nat.factorial 16:ℝ)*(orderedMass (aspect d (m d)) f)^8 ≤ Nat.factorial 16 :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hM
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hcard hS (by
    unfold orderedMass; positivity) (by positivity)) (by positivity)).trans_eq
  rw [Real.rpow_sub hd,Real.rpow_ofNat,Real.rpow_neg hd.le]
  field_simp [ne_of_gt hd,ne_of_gt (Real.rpow_pos_of_pos hd p)]

end EllipsoidFitting.Roadmap.ProfileEscape
