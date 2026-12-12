import roadmap.critical_first_minimum_matchings

/-! # Minimum pattern counts paid by trees with different root stem lengths

For each matched pair, strip both root stems before counting boundary-preserving
isomorphisms and allow a factor of two for each shared stem level. The remaining
weight decays geometrically in the difference of the two stem lengths. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision
  VerticalTailVariance
open private treeIso iso_stats treeIsoWeight treeIsoWeight_symm halfword_schur halfAmplitude
  halfAmplitude_mass halfAmplitude_product firstMinimum_sdiff from roadmap.critical_first_minimum_orbits
open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words
open private symmetricWeight permuted_mass selected_le_budget all_pair_mass join_sum from roadmap.critical_first_minimum_matchings

private abbrev Positions := Fin (2*4*(0+2))
private abbrev Word (f : DerivationTree →₀ ℝ) := Positions → f.support

/-- The number of root stem levels before the terminal attachment. -/
def firstRootStem : DerivationTree → ℕ
  | .node l _ => l

/-- Preserve the ordered children and erase just the root stem. -/
def firstStemCore : DerivationTree → DerivationTree
  | .node _ ts => .node 0 ts

private theorem core_cost (t : DerivationTree) : t.cost = (firstStemCore t).cost + firstRootStem t := by
  cases t
  simp only [firstStemCore,firstRootStem,DerivationTree.cost_node]
  omega

private theorem core_leaves (t : DerivationTree) : t.leafCount = (firstStemCore t).leafCount := by
  cases t
  simp only [firstStemCore,DerivationTree.leafCount]

private theorem core_proper {t : DerivationTree} (ht : Cactus.Proper t) : Cactus.Proper (firstStemCore t) := by
  cases t
  exact Cactus.Proper.node_iff.mpr (Cactus.Proper.node_iff.mp ht)

private theorem core_inj {u v : DerivationTree} (hs : firstRootStem u = firstRootStem v)
    (hc : firstStemCore u = firstStemCore v) : u = v := by
  cases u
  cases v
  simp_all [firstRootStem,firstStemCore]

private abbrev gap (a b : ℕ) := a-b+(b-a)
private noncomputable abbrev ratio := (Real.sqrt 2)⁻¹

/-- Capacity of a tree pair after erasing its two root stems. -/
noncomputable def firstStemPairBudget (u v : DerivationTree) : ℕ :=
  2^(min (firstRootStem u) (firstRootStem v)) * Fintype.card (treeIso (firstStemCore u) (firstStemCore v))

private noncomputable def stemWeight (u v : DerivationTree) : ℝ :=
  treeIsoWeight (firstStemCore u) (firstStemCore v) * ratio^(gap (firstRootStem u) (firstRootStem v))

private theorem stemWeight_symm (u v : DerivationTree) : stemWeight u v = stemWeight v u := by
  rw [stemWeight,stemWeight,treeIsoWeight_symm,show gap (firstRootStem u) (firstRootStem v) =
    gap (firstRootStem v) (firstRootStem u) from Nat.add_comm _ _]

private theorem gap_series (a n : ℕ) : ∑ j ∈ Finset.range n, ratio^(gap a j) ≤ 8 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr : ratio ≤ 3/4 := by
    apply (inv_le_iff_one_le_mul₀ hs).mpr
    nlinarith
  have hgeom (k : ℕ) : ∑ j ∈ Finset.range k, ratio^j ≤ 4 := by
    have h := geom_sum_mul_of_le_one (le_trans hr (by norm_num : (3/4:ℝ) ≤ 1)) k
    have hsum : 0 ≤ ∑ j ∈ Finset.range k, ratio^j := Finset.sum_nonneg fun _ _ => by positivity
    nlinarith [mul_nonneg hsum (sub_nonneg.mpr hr),show 0 ≤ ratio^k by positivity]
  calc
    _ ≤ ∑ j ∈ Finset.range ((a+1)+n), ratio^(gap a j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = (∑ j ∈ Finset.range (a+1), ratio^(a-j)) + ∑ j ∈ Finset.range n, ratio^(1+j) := by
      rw [Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        congr 1
        dsimp [gap]
        omega
      · apply Finset.sum_congr rfl
        intro j _
        congr 1
        dsimp [gap]
        omega
    _ ≤ 8 := by
      have hleft := Finset.sum_range_reflect (fun j => ratio^j) (a+1)
      simp only [Nat.add_sub_cancel] at hleft
      rw [hleft]
      have hright : (∑ j ∈ Finset.range n, ratio^(1+j)) ≤ ∑ j ∈ Finset.range n, ratio^j := by
        apply Finset.sum_le_sum
        intro j _
        rw [pow_add,pow_one]
        exact mul_le_of_le_one_left (by positivity) (hr.trans (by norm_num))
      linarith [hgeom (a+1),hgeom n]

private theorem stemWeight_row {f : DerivationTree →₀ ℝ} (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (u : DerivationTree) : ∑ v : f.support, stemWeight u v.val ≤ 8 := by
  let S := f.support
  let R := S.sup firstRootStem + 1
  have within (v : DerivationTree) (hv : v ∈ S) : firstRootStem v ∈ Finset.range R :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hv))
  rw [Finset.sum_coe_sort,←Finset.sum_fiberwise_of_maps_to within]
  refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (gap_series (firstRootStem u) R)
  let V := S.filter (fun t => firstRootStem t = j)
  have hcore : ∑ v : V, treeIsoWeight (firstStemCore u) (firstStemCore v.val) ≤ 1 := by
    have hc := Cactus.proper_family_iso_count (firstStemCore u) (fun v : V => firstStemCore v.val)
      (fun v w h => Subtype.ext (core_inj ((Finset.mem_filter.mp v.property).2.trans
        (Finset.mem_filter.mp w.property).2.symm) h))
      (fun v => core_proper (hf _ (Finset.mem_filter.mp v.property).1))
    simp only [treeIsoWeight,←Finset.sum_div,←Finset.sum_mul]
    apply (div_le_one (by positivity)).mpr
    simp_rw [BipartiteShape.Iso.card_comm (Cactus.encode (firstStemCore u)).toShape]
    exact_mod_cast hc
  change (∑ v ∈ V, stemWeight u v) ≤ _
  rw [←Finset.sum_coe_sort]
  calc
    _ = (∑ v : V, treeIsoWeight (firstStemCore u) (firstStemCore v.val)) * ratio^(gap (firstRootStem u) j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by rw [stemWeight,(Finset.mem_filter.mp v.property).2]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hcore

/-- The eight capacities of a fixed position pairing. -/
noncomputable def firstStemHalfBudget (ts : Positions → DerivationTree) : ℕ :=
  ∏ i : Fin 8, firstStemPairBudget (ts (Fin.castAdd 8 i)) (ts (Fin.natAdd 8 i))

/-- Sum over all position orderings, keeping the labeled native word in place. -/
noncomputable def firstStemMatchingBudget (ts : Positions → DerivationTree) : ℕ :=
  ∑ e : Equiv.Perm Positions, firstStemHalfBudget (ts ∘ e)

private theorem stemHalf_weight {f : DerivationTree →₀ ℝ} (x y : FirstHalfWord f) :
    let ts := firstJoinedTrees x y
    (firstStemHalfBudget ts:ℝ)*(2:ℝ)^((∑ i, (ts i).leafCount)/2)/(Real.sqrt 2)^(∑ i, (ts i).cost) =
      ∏ i, stemWeight (x i).val (y i).val := by
  let u := fun i => (x i).val
  let v := fun i => (y i).val
  let I := fun i => Fintype.card (treeIso (firstStemCore (u i)) (firstStemCore (v i)))
  let M := ∑ i, min (firstRootStem (u i)) (firstRootStem (v i))
  let C := ∑ i, (firstStemCore (u i)).cost
  let L := ∑ i, (firstStemCore (u i)).leafCount
  let D := ∑ i, gap (firstRootStem (u i)) (firstRootStem (v i))
  let ts := firstJoinedTrees x y
  have hB : firstStemHalfBudget ts = 2^M * ∏ i, I i := by
    simp only [ts,firstStemHalfBudget,firstJoinedTrees,Fin.append_left,Fin.append_right,firstStemPairBudget,
      Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,u,v,I,M]
  have hK : (∏ i, stemWeight (u i) (v i)) = (∏ i, (I i:ℝ))*(2:ℝ)^L/(2:ℝ)^C*ratio^D := by
    simp only [stemWeight,treeIsoWeight,Finset.prod_mul_distrib,Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum,I,L,C,D]
  change (firstStemHalfBudget ts:ℝ)*_/_ = ∏ i, stemWeight (u i) (v i)
  rw [hB,hK,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←Nat.cast_prod]
  by_cases hz : (∏ i, I i) = 0
  · simp [hz]
  have hi (i) : Nonempty (treeIso (firstStemCore (u i)) (firstStemCore (v i))) :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (fun he => hz (Finset.prod_eq_zero (Finset.mem_univ i) he)))
  have hL : (∑ i, (ts i).leafCount)/2 = L := by
    rw [Fin.sum_univ_add (a:=8) (b:=8)]
    change ((∑ i, (u i).leafCount) + ∑ i, (v i).leafCount)/2 = L
    simp_rw [core_leaves (u _),core_leaves (v _),←fun i => (iso_stats (hi i).some).2]
    dsimp only [L]
    omega
  have hC : (∑ i, (ts i).cost) = 2*C+2*M+D := by
    rw [Fin.sum_univ_add (a:=8) (b:=8)]
    change (∑ i, (u i).cost) + (∑ i, (v i).cost) = _
    simp only [C,M,D,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [core_cost (u i),core_cost (v i),←(iso_stats (hi i).some).1]
    dsimp only [gap]
    omega
  rw [hL,hC,pow_add,pow_add,pow_mul,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [ratio,inv_pow]
  field_simp

private theorem stemHalf_mass {f : DerivationTree →₀ ℝ} (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) :
    ∑ w : Word f, symmetricWeight γ w * firstStemHalfBudget (fun i => (w i).val) ≤
      (orderedMass γ f)^8*(8:ℝ)^8 := by
  let K := fun x y : FirstHalfWord f => ∏ i, stemWeight (x i).val (y i).val
  have rows (x : FirstHalfWord f) : ∑ y, K x y ≤ (8:ℝ)^8 := by
    dsimp only [K]
    rw [←Fintype.prod_sum (fun i (v : f.support) => stemWeight (x i).val v.val)]
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ)
      (fun i _ => Finset.sum_nonneg fun v _ => show 0 ≤ stemWeight (x i).val v.val by
        dsimp [stemWeight,treeIsoWeight]; positivity)
      (fun i _ => stemWeight_row hf (x i).val)
  have h := halfword_schur (@halfAmplitude f γ) K ((8:ℝ)^8)
    (fun x y => by dsimp [K,stemWeight,treeIsoWeight]; positivity) rows (fun y => by
      dsimp only [K]
      simp_rw [fun (x : FirstHalfWord f) i => stemWeight_symm (x i).val (y i).val]
      exact rows y)
  rw [halfAmplitude_mass hγ] at h
  rw [join_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)) h
  dsimp only
  change symmetricWeight γ (Fin.append x y) * (firstStemHalfBudget (firstJoinedTrees x y):ℝ) =
    halfAmplitude γ x * halfAmplitude γ y * K x y
  rw [halfAmplitude_product,show K x y = _ from (stemHalf_weight x y).symm]
  unfold symmetricWeight firstJoinedTrees
  dsimp only
  ring

/-- Strictly different root lengths are allowed, provided the eight pairs
have isomorphic cores for some position ordering. -/
theorem firstStemMatchingBudget_pos_iff (ts : Positions → DerivationTree) :
    0 < firstStemMatchingBudget ts ↔ ∃ e : Equiv.Perm Positions, ∀ i : Fin 8,
      Nonempty (BipartiteShape.Iso (Cactus.encode (firstStemCore (ts (e (Fin.castAdd 8 i))))).toShape
        (Cactus.encode (firstStemCore (ts (e (Fin.natAdd 8 i))))).toShape) := by
  unfold firstStemMatchingBudget firstStemHalfBudget firstStemPairBudget
  simp only [Function.comp_apply,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_univ,true_and]
  apply exists_congr
  intro e
  rw [Nat.pos_iff_ne_zero,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_const,mul_ne_zero_iff,←Nat.pos_iff_ne_zero,
    Fintype.card_pos_iff,pow_pos (by decide : (0:ℕ) < 2),true_and]

/-- An explicit family with zero full-shape budget and positive core budget. -/
theorem distinct_bare_stems_gain (l : Positions → ℕ) (hl : Function.Injective l) :
    let ts := fun i => DerivationTree.node (l i) []
    firstMatchingBudget ts = 0 ∧ 0 < firstStemMatchingBudget ts := by
  dsimp only
  constructor
  · apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨e,he⟩ := firstMatchingBudget_pos_iff _ |>.mp h
    have hc := (iso_stats (he 0).some).1
    simp only [DerivationTree.cost_node,List.map_nil,List.sum_nil,Nat.add_zero,Nat.add_left_cancel_iff] at hc
    have heq := e.injective (hl hc)
    exact (by decide : Fin.castAdd 8 (0 : Fin 8) ≠ Fin.natAdd 8 (0 : Fin 8)) heq
  · apply (firstStemMatchingBudget_pos_iff _).mpr
    exact ⟨Equiv.refl _,fun _ => ⟨BipartiteShape.Iso.refl _⟩⟩

private theorem stem_all_pair_mass {f : DerivationTree →₀ ℝ} (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) :
    ∑ w : Word f, symmetricWeight γ w * ((firstMatchingBudget (fun i => (w i).val) +
      firstStemMatchingBudget (fun i => (w i).val) : ℕ) : ℝ) ≤
      (Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)*(orderedMass γ f)^8 := by
  simp only [Nat.cast_add,mul_add,Finset.sum_add_distrib]
  have h := add_le_add (all_pair_mass γ hγ hf)
    (permuted_mass γ firstStemHalfBudget _ (stemHalf_mass γ hγ hf))
  exact h.trans_eq (by ring)

/-- Use both full-shape and root-stripped matchings as independent units
of capacity for the same selected minimum patterns. -/
theorem firstSelectedMinimum_le_stem_matchings {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (P : FirstPatternSelector) (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts)
    (b : ℕ) (hbudget : ∀ ts, (P ts).card ≤ b*(firstMatchingBudget ts + firstStemMatchingBudget ts)) :
    |firstSelectedMinimum ε d m T f P| ≤ (4:ℝ)^8/(d:ℝ)^3 *
      (b*((Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)*(orderedMass (aspect d m) f)^8)) := by
  exact selected_le_budget hd hm ε T f P hP _ b hbudget _ (stem_all_pair_mass _ (by unfold aspect; positivity) hf)

private theorem stemCapacity (d b : ℕ) (ts : Positions → DerivationTree) :
    ∃ V ⊆ firstUnpaidBarePatterns d ts, V.card =
      min (firstUnpaidBarePatterns d ts).card (b*(firstMatchingBudget ts + firstStemMatchingBudget ts)) :=
  Finset.exists_subset_card_eq (min_le_left _ _)

/-- Minimum patterns left after spending the full and root-stripped capacities. -/
noncomputable def firstStemResidualAt (d b : ℕ) : FirstPatternSelector :=
  fun ts => firstUnpaidBarePatterns d ts \ (stemCapacity d b ts).choose

theorem firstStemResidualAt_subset (d b : ℕ) (ts : Positions → DerivationTree) :
    firstStemResidualAt d b ts ⊆ firstUnpaidBarePatterns d ts := Finset.sdiff_subset

theorem firstStemResidualAt_card (d b : ℕ) (ts : Positions → DerivationTree) :
    (firstStemResidualAt d b ts).card = (firstUnpaidBarePatterns d ts).card -
      b*(firstMatchingBudget ts + firstStemMatchingBudget ts) := by
  have h := (stemCapacity d b ts).choose_spec
  rw [firstStemResidualAt,Finset.card_sdiff_of_subset h.1,h.2]
  omega

/-- Every residual whose complement fits the combined budget approximates the
original signed minimum uniformly on the calibrated inputs. -/
theorem calibrated_first_minimum_sub_stem_selection {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (p : ℝ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ firstUnpaidBarePatterns d ts) →
        (∀ ts, (firstUnpaidBarePatterns d ts \ P ts).card ≤
          ⌊(d:ℝ)^(3-p)⌋₊*(firstMatchingBudget ts + firstStemMatchingBudget ts)) →
        |firstUnpaidMinimumPatterns ε d (m d) T f -
        firstSelectedMinimum ε d (m d) T f P| ≤
        ((4:ℝ)^8*(Nat.factorial 16:ℝ)*(1+(8:ℝ)^8))*(d:ℝ)^(-p) := by
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hc f₀ keep _ f T P hP hbudget
  let b := ⌊(d:ℝ)^(3-p)⌋₊
  let K := (Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)
  let V : FirstPatternSelector := fun ts => firstUnpaidBarePatterns d ts \ P ts
  have hprop (t) (ht : t ∈ f.support) := hc.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have hmass := (orderedMass_filter_le (aspect d (m d)) (by unfold aspect; positivity) f₀ keep).trans hc.2.2.2.2.2.1
  have hsub (ts) : V ts ⊆ firstUnpaidBarePatterns d ts := Finset.sdiff_subset
  rw [firstUnpaidMinimumPatterns_eq_half]
  have heq : P = (fun ts => firstUnpaidBarePatterns d ts \ V ts) := funext fun ts => (Finset.sdiff_sdiff_eq_self (hP ts)).symm
  rw [heq]
  change |firstSelectedMinimum ε d (m d) T f _ -
    firstSelectedMinimum ε d (m d) T f (fun ts => firstUnpaidBarePatterns d ts \ V ts)| ≤ _
  rw [firstMinimum_sdiff hsub]
  apply (firstSelectedMinimum_le_stem_matchings hc.1 hc.2.1 ε T f hprop _ (fun ts =>
    (hsub ts).trans (Finset.filter_subset _ _)) b hbudget).trans
  have hd : 0 < (d:ℝ) := by exact_mod_cast hc.1
  have hb : (b:ℝ) ≤ (d:ℝ)^(3-p) := Nat.floor_le (Real.rpow_nonneg hd.le _)
  have hM : (orderedMass (aspect d (m d)) f)^8 ≤ 1 := pow_le_one₀ (Finset.sum_nonneg
    (fun _ _ => mul_nonneg (pow_nonneg (by unfold aspect; positivity) _) (sq_nonneg _))) hmass
  have hK : K*(orderedMass (aspect d (m d)) f)^8 ≤ K := mul_le_of_le_one_right (by positivity) hM
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hb hK (by dsimp [K,orderedMass]; positivity) (by positivity)) (by positivity)).trans_eq
  rw [Real.rpow_sub hd,Real.rpow_ofNat,Real.rpow_neg hd.le]
  dsimp only [K]
  field_simp [hd.ne',ne_of_gt (Real.rpow_pos_of_pos hd p)]

/-- Removing both capacities costs O(d⁻ᵖ) on every retained filter and cutoff
on either calibrated family. -/
theorem calibrated_first_minimum_sub_stemResidual_power {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (p : ℝ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T : ℕ, |firstUnpaidMinimumPatterns ε d (m d) T f -
        firstSelectedMinimum ε d (m d) T f (firstStemResidualAt d ⌊(d:ℝ)^(3-p)⌋₊)| ≤
        ((4:ℝ)^8*(Nat.factorial 16:ℝ)*(1+(8:ℝ)^8))*(d:ℝ)^(-p) := by
  filter_upwards [calibrated_first_minimum_sub_stem_selection hε hu fam p] with d h f₀ keep inst f T
  let b := ⌊(d:ℝ)^(3-p)⌋₊
  apply h keep T _ (firstStemResidualAt_subset d b)
  intro ts
  rw [Finset.card_sdiff_of_subset (firstStemResidualAt_subset d b ts),firstStemResidualAt_card]
  dsimp only [b]
  omega

end EllipsoidFitting.Roadmap.ProfileEscape
