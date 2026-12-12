import roadmap.critical_first_four_pair_count

/-! The product of the four reciprocal reconstruction capacities factorizes
over the sixteen tree positions for each arrangement of the eight copies. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ShortCollision
open private normTree from roadmap.critical_first_reciprocal_kernel

private def fourTreeEquiv (α : Type*) : (Bool × Fin 2 → α) ≃ (α × α) × (α × α) where
  toFun z := ((z (false,0),z (false,1)),z (true,0),z (true,1))
  invFun z := fun (b,j) => if b then ![z.2.1,z.2.2] j else ![z.1.1,z.1.2] j
  left_inv z := by funext ⟨b,j⟩; cases b <;> fin_cases j <;> rfl
  right_inv _ := rfl

private def pairPositions (l : (Fin 4 × Bool) ≃ Fin 8) : (Fin 4 × (Bool × Fin 2)) ≃ Fin 16 :=
  ((Equiv.prodAssoc _ _ _).symm.trans (l.prodCongr (Equiv.refl _))).trans finProdFinEquiv

private def fourWordEquiv (α : Type*) (l : (Fin 4 × Bool) ≃ Fin 8) :
    (Fin 16 → α) ≃ (Fin 4 → (α × α) × (α × α)) :=
  (((pairPositions l).symm.arrowCongr (Equiv.refl α)).trans (Equiv.curry _ _ _)).trans
    ((Equiv.refl _).arrowCongr (fourTreeEquiv α))

/-- The four capacities for a fixed partition and ordering of the eight
copies. False and true designate the two partners of each reciprocal pair. -/
noncomputable def fourPairCapacity {f : DerivationTree →₀ ℝ} (l : (Fin 4 × Bool) ≃ Fin 8)
    (w : Fin 16 → f.support) : ℕ :=
  ∏ i : Fin 4, firstReciprocalCapacity (firstSourceTrees w (l (i,false))) (firstSourceTrees w (l (i,true)))

/-- The entire sixteen-tree sum factors into four independent applications of
the two-sided mass estimate. -/
theorem first_four_reciprocal_pair_mass {f : DerivationTree →₀ ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (l : (Fin 4 × Bool) ≃ Fin 8) :
    (∑ w : Fin 16 → f.support, (∏ j, firstTreeAmplitude γ f (w j).val)*(fourPairCapacity l w:ℝ)) ≤
      (468*(FiniteForcing.costMoment γ f)^2)^4 := by
  let t := fun s : f.support => firstTreeAmplitude γ f s.val
  let B := fun x : FirstTreePair f => t x.1 * t x.2
  let K := fun z : FirstTreePair f × FirstTreePair f => B z.1 * B z.2 *
    firstReciprocalCapacity (firstCopyTreesOfPair z.1) (firstCopyTreesOfPair z.2)
  let E := fourWordEquiv f.support l
  have split (w : Fin 16 → f.support) : (∏ j, t (w j))*(fourPairCapacity l w:ℝ) = ∏ i, K (E w i) := by
    simp only [fourPairCapacity,Nat.cast_prod]
    rw [←(pairPositions l).prod_comp (fun j => t (w j)),Fintype.prod_prod_type,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hfalse : firstSourceTrees w (l (i,false)) = firstCopyTreesOfPair (E w i).1 := by
      funext j; fin_cases j <;> rfl
    have htrue : firstSourceTrees w (l (i,true)) = firstCopyTreesOfPair (E w i).2 := by
      funext j; fin_cases j <;> rfl
    dsimp only [K,B]
    rw [hfalse,htrue,Fintype.prod_prod_type,Fintype.prod_bool]
    simp only [Fin.prod_univ_two]
    congr 1
    exact mul_comm _ _
  have hK : (∑ z, K z) ≤ 468*(FiniteForcing.costMoment γ f)^2 := by
    rw [Fintype.sum_prod_type]
    exact first_reciprocal_pair_mass hγ hf
  have h0 : 0 ≤ ∑ z, K z := Finset.sum_nonneg fun z _ => by dsimp [K,B,t,firstTreeAmplitude,normTree]; positivity
  change (∑ w, (∏ j, t (w j))*(fourPairCapacity l w:ℝ)) ≤ _
  simp_rw [split]
  rw [E.sum_comp (fun x => ∏ i, K (x i)),←Fintype.prod_sum (fun (_ : Fin 4) z => K z)]
  simpa using pow_le_pow_left₀ h0 hK 4

/-- Pointwise counting factors may depend arbitrarily on the sixteen trees.
A uniform capacity bound suffices to sum them on the original word space. -/
theorem first_four_pair_count_mass {f : DerivationTree →₀ ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (l : (Fin 4 × Bool) ≃ Fin 8)
    (N : (Fin 16 → f.support) → ℕ) (C : ℕ) (hN : ∀ w, N w ≤ C*fourPairCapacity l w) :
    (∑ w : Fin 16 → f.support, (∏ j, firstTreeAmplitude γ f (w j).val)*(N w:ℝ)) ≤
      C*(468*(FiniteForcing.costMoment γ f)^2)^4 := by
  have he (w : Fin 16 → f.support) : (∏ j, firstTreeAmplitude γ f (w j).val)*(N w:ℝ) ≤
      (C:ℝ)*((∏ j, firstTreeAmplitude γ f (w j).val)*(fourPairCapacity l w:ℝ)) := by
    have hz : 0 ≤ ∏ j, firstTreeAmplitude γ f (w j).val :=
      Finset.prod_nonneg fun _ _ => by dsimp [firstTreeAmplitude,normTree]; positivity
    have hn : (N w:ℝ) ≤ (C:ℝ)*(fourPairCapacity l w:ℝ) := by exact_mod_cast hN w
    exact (mul_le_mul_of_nonneg_left hn hz).trans_eq (by ring)
  apply (Finset.sum_le_sum (fun w _ => he w)).trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (first_four_reciprocal_pair_mass hγ hf l) (Nat.cast_nonneg C)

open private native_weight_le_product from roadmap.critical_first_ear_contraction
open private symmetricWeight selected_le_budget from roadmap.critical_first_minimum_matchings
open private costMoment_filter_le from roadmap.critical_first_branch_moments

private theorem layout_count : Fintype.card FirstFourPairLayout = 40320 := by
  let e : (Fin 4 × Bool) ≃ Fin 8 := Fintype.equivOfCardEq (by simp)
  rw [Fintype.card_equiv e]
  norm_num [Nat.factorial]

/-- For any selection covered by the four-pair layout counts, summing over
every layout still costs a fixed constant at the original d⁻³ prefactor. -/
theorem first_four_pair_selected_bound {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (P : FirstPatternSelector) (hp : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts)
    (hcover : ∀ w : Fin 16 → f.support, (P (fun i => (w i).val)).card ≤
      ∑ l : FirstFourPairLayout, 4^4*fourPairCapacity l w) :
    |firstSelectedMinimum ε d m T f P| ≤ ((4:ℝ)^8/(d:ℝ)^3)*
      (40320*4^4*(468*(FiniteForcing.costMoment (aspect d m) f)^2)^4) := by
  let γ := aspect d m
  let U := fun w : Fin 16 → f.support => ∏ i, firstTreeAmplitude γ f (w i).val
  let M := (468*(FiniteForcing.costMoment γ f)^2)^4
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have nonneg (w : Fin 16 → f.support) : 0 ≤ U w := Finset.prod_nonneg fun _ _ => by
    dsimp [firstTreeAmplitude,normTree]; positivity
  have bound : (∑ w : Fin 16 → f.support, symmetricWeight γ w*(P (fun i => (w i).val)).card) ≤
      40320*4^4*M := calc
    _ ≤ ∑ w : Fin 16 → f.support, U w * ∑ l : FirstFourPairLayout, ((4^4:ℕ):ℝ)*fourPairCapacity l w :=
      Finset.sum_le_sum fun w _ => mul_le_mul (native_weight_le_product γ w)
        (by exact_mod_cast hcover w) (Nat.cast_nonneg _) (nonneg w)
    _ = ∑ l : FirstFourPairLayout, ∑ w : Fin 16 → f.support, ((4^4:ℕ):ℝ)*(U w*fourPairCapacity l w) := by
      simp_rw [Finset.mul_sum,mul_left_comm (U _) _]
      rw [Finset.sum_comm]
    _ ≤ ∑ _l : FirstFourPairLayout, ((4^4:ℕ):ℝ)*M := by
      apply Finset.sum_le_sum
      intro l _
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (first_four_reciprocal_pair_mass hγ hf l) (by norm_num)
    _ = _ := by simp [layout_count]; ring
  simpa only [Nat.cast_one,one_mul] using selected_le_budget hd hm ε T f P hp (fun ts => (P ts).card)
    1 (fun _ => (one_mul _).ge) _ bound

/-- Once all four reciprocal pairs are accounted for, the retained cost
moment bound makes the full finite sum O(d⁻³) on both calibrated families. -/
private theorem calibrated_four_pair_bound_of_cover {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
      (∀ w : Fin 16 → f.support, (P (fun i => (w i).val)).card ≤
        ∑ l : FirstFourPairLayout, 4^4*fourPairCapacity l w) →
      |firstSelectedMinimum ε d (m d) T f P| ≤ ((4:ℝ)^8/(d:ℝ)^3)*
        (40320*4^4*(468*(300000000:ℝ)^2)^4) := by
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hd f₀ keep _ f T P hp hcover
  have hγ : 0 ≤ aspect d (m d) := by unfold aspect; positivity
  have hM := (costMoment_filter_le hγ f₀ keep).trans hd.2.2.2.2.2.2
  apply (first_four_pair_selected_bound hd.1 hd.2.1 ε T f
    (fun t ht => hd.2.2.2.1 _ (Finset.mem_filter.mp ht).1) P hp hcover).trans
  have hz : 0 ≤ FiniteForcing.costMoment (aspect d (m d)) f :=
    Finset.sum_nonneg fun t _ => mul_nonneg (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (sq_nonneg _)
  gcongr

open ActualMixedCollision HorizontalJoin
open private firstMinimum_sdiff from roadmap.critical_first_minimum_orbits

/-- All row-disjoint native minimum patterns whose eight copies split into
four reciprocal pairs. Each pattern appears once even if several layouts
or Wick witnesses describe it. -/
noncomputable def firstFourMutualMinimum : FirstPatternSelector := fun ts =>
  (minimumNativePatterns (q:=4) (n:=0) ts).filter fun p =>
    (∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) ∧
    ∃ (l : FirstFourPairLayout) (W : OverlapWickWitness p),
      ∀ a : FourierSlotOccurrence (Shapes ts), copyOf (W.mate a).1.1 = firstOtherPairedCopy l (copyOf a.1.1)

/-- For every witness on a row-disjoint minimum pattern, the complement of the
paid selector is precisely the existence of a copy sending Wick slots to
two different partners. -/
theorem not_mem_firstFourMutualMinimum_iff_split {f : DerivationTree →₀ ℝ} (w : Fin 16 → f.support)
    (p : TraceOverlapPattern (Shapes (fun i => (w i).val))) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (disj : ∀ a b, p.square.r a b → copyOf (q:=4) a.1 = copyOf (q:=4) b.1 → a.1 = b.1) (W : OverlapWickWitness p) :
    p ∉ firstFourMutualMinimum (fun i => (w i).val) ↔ FirstSplitCopy w W := by
  rw [←first_outside_four_pair_iff_split w hp disj W]
  apply not_congr
  constructor
  · intro h
    obtain ⟨hmin,hrow,l,V,hl⟩ := Finset.mem_filter.mp h
    exact ⟨l,Finset.mem_filter.mpr ⟨hmin,hrow,V,hl⟩⟩
  · rintro ⟨l,h⟩
    obtain ⟨hmin,hrow,V,hl⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hmin,hrow,l,V,hl⟩

private theorem four_mutual_cover {f : DerivationTree →₀ ℝ} (w : Fin 16 → f.support) :
    (firstFourMutualMinimum (fun i => (w i).val)).card ≤
      ∑ l : FirstFourPairLayout, 4^4 * fourPairCapacity l w := by
  let F := fun l : FirstFourPairLayout => firstFourPairPatterns w l
  have hs : firstFourMutualMinimum (fun i => (w i).val) ⊆ Finset.univ.biUnion F := by
    intro p hp
    obtain ⟨hmin,hrow,l,W,hW⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hmin,hrow,W,hW⟩⟩
  exact ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans
    (Finset.sum_le_sum fun l _ => first_four_pair_patterns_card w l)

/-- The signed contribution of the full four-mutual-pair minimum family and
every subfamily is O(d⁻³), with no remaining combinatorial hypothesis. -/
theorem calibrated_first_four_mutual_minimum {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ firstFourMutualMinimum ts) →
      |firstSelectedMinimum ε d (m d) T f P| ≤ ((4:ℝ)^8/(d:ℝ)^3)*
        (40320*4^4*(468*(300000000:ℝ)^2)^4) := by
  filter_upwards [calibrated_four_pair_bound_of_cover hε hu fam] with d h f₀ keep _ f T P hp
  exact h keep T P (fun ts => (hp ts).trans (Finset.filter_subset _ _))
    (fun w => (Finset.card_le_card (hp _)).trans (four_mutual_cover w))

/-- Delete the entire four-mutual-pair sector from any of the existing
signed minimum residuals. The deletion costs at most any positive fraction
of the d^(-11/5) horizontal budget on either calibrated family. -/
theorem calibrated_minimum_remove_four_mutual {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector),
        |firstSelectedMinimum ε d (m d) T f P -
          firstSelectedMinimum ε d (m d) T f (fun ts => P ts \ firstFourMutualMinimum ts)| ≤
            δ*(d:ℝ)^(-(11/5:ℝ)) := by
  let C : ℝ := 4^8*(40320*4^4*(468*(300000000:ℝ)^2)^4)
  have hbig := ((tendsto_rpow_atTop (by norm_num : 0 < (4/5:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C/δ)
  filter_upwards [calibrated_first_four_mutual_minimum hε hu fam,hbig,eventually_gt_atTop (0:ℕ)]
    with d hh hb hd f₀ keep _ f T P
  let Q : FirstPatternSelector := fun ts => P ts ∩ firstFourMutualMinimum ts
  have he : (fun ts => P ts \ firstFourMutualMinimum ts) = (fun ts => P ts \ Q ts) := by
    funext ts
    ext p
    simp only [Q,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [he,firstMinimum_sdiff (show ∀ ts, Q ts ⊆ P ts from fun ts => Finset.inter_subset_left)]
  apply (hh keep T Q (fun ts => Finset.inter_subset_right)).trans
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hC : C ≤ δ*(d:ℝ)^(4/5:ℝ) := by
    have h : C/δ ≤ (d:ℝ)^(4/5:ℝ) := hb
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp h
  calc _ = C/(d:ℝ)^3 := by dsimp only [C]; ring
       _ ≤ (δ*(d:ℝ)^(4/5:ℝ))/(d:ℝ)^3 := div_le_div_of_nonneg_right hC (by positivity)
       _ = _ := by
         rw [mul_div_assoc,←Real.rpow_natCast (d:ℝ) 3,←Real.rpow_sub hd0]
         norm_num

end EllipsoidFitting.Roadmap.ProfileEscape
