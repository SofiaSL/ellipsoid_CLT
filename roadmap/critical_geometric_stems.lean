import roadmap.critical_activation_bounded_branching
import roadmap.critical_geometric_deficit

/-! # Summing arbitrary stem lengths at fixed branching complexity

A constant geometric discount in tree cost sums every stem length. The
resulting coefficient mass is uniform in the stem and total cost cutoffs. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
open private bounded_cost_card_coeff bounded_input from roadmap.critical_activation_bounded_branching

private theorem weighted_tree_count (a T h : ℕ) :
    (∑ u : BoundedTree a T h, (15/16:ℝ)^u.cost) ≤ (16*(a+1:ℝ))^(branchingNodeBound a h) := by
  let r : ℝ := 15/16
  have hr : 0 ≤ r := by norm_num [r]
  have hle : r ≤ 1 := by norm_num [r]
  have hgeom : (∑ l : Fin (T+1), r^(1+l.val)) ≤ 16 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => r^(1+j)) (T+1)]
    simp_rw [pow_add,pow_one,←Finset.mul_sum]
    have hg := geom_sum_mul_of_le_one hle (T+1)
    have hn := Finset.sum_nonneg (s:=Finset.range (T+1)) (fun i _ => pow_nonneg hr i)
    dsimp only [r] at hg ⊢
    linarith only [hg,hn,pow_nonneg hr (T+1)]
  induction h with
  | zero => change (∑ u : PEmpty, _) ≤ _; simp [branchingNodeBound]
  | succ h ih =>
    let C : ℝ := (16*(a+1:ℝ))^(branchingNodeBound a h)
    have hC : 1 ≤ C := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) a])
    change (∑ u : (Σ l : Fin (T+1), Σ j : Fin (a+1), Fin j.val → BoundedTree a T h), r^(@BoundedTree.cost a T (h+1) u)) ≤ _
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    have node (l : Fin (T+1)) (j : Fin (a+1)) (v : Fin j.val → BoundedTree a T h) :
        r^(@BoundedTree.cost a T (h+1) ⟨l,j,v⟩) = r^(1+l.val)*∏ i, r^(v i).cost := by
      rw [BoundedTree.cost,pow_add,Finset.prod_pow_eq_pow_sum]
    have extend (l : Fin (T+1)) (j : Fin (a+1)) :
        (∑ v : Fin j.val → BoundedTree a T h, r^(1+l.val)*∏ i, r^(v i).cost) =
        r^(1+l.val)*(∑ u : BoundedTree a T h, r^u.cost)^j.val := by
      rw [←Finset.mul_sum,Fintype.sum_pow (fun u : BoundedTree a T h => r^u.cost) j.val]
    simp_rw [node,extend]
    calc _ ≤ ∑ l : Fin (T+1), ∑ _ : Fin (a+1), r^(1+l.val)*C^a := Finset.sum_le_sum fun l _ =>
               Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
                 (Finset.sum_nonneg fun _ _ => pow_nonneg hr _) ih j.val).trans
                   (pow_le_pow_right₀ hC (Nat.le_of_lt_succ j.isLt))) (pow_nonneg hr _)
         _ = (∑ l : Fin (T+1), r^(1+l.val))*((a+1)*C^a) := by
               simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
               simp only [mul_left_comm ((a:ℝ)+1),←Finset.sum_mul]
         _ ≤ 16*((a+1)*C^a) := mul_le_mul_of_nonneg_right hgeom (by positivity)
         _ = _ := by dsimp only [C,branchingNodeBound]; rw [pow_add,pow_one,pow_mul,pow_right_comm (16*((a:ℝ)+1))]; ring

/-- The discounted absolute coefficient mass of the entire ordered family is
bounded uniformly even when the stem cutoff exceeds the retained tree size. -/
theorem bounded_branching_discounted_coefficients (a h T : ℕ) (b : ℕ → ℝ) (L D S : ℕ)
    (hb : ∀ j, |b j| ≤ 5) :
    let g := (retained b L D S).filter (BoundedTree.InShortFamily a T h)
    (∑ t : g.support, |g t.val| *(15/16:ℝ)^t.val.cost) ≤ (80*(a+1:ℝ))^(branchingNodeBound a h) := by
  let g := (retained b L D S).filter (BoundedTree.InShortFamily a T h)
  have rep (t : g.support) : ∃ u : BoundedTree a T h, u.derivation = t.val := (Finset.mem_filter.mp t.property).2
  let enc := fun t : g.support => (rep t).choose
  have hinj : Function.Injective enc := by
    intro x y hh
    exact Subtype.ext ((rep x).choose_spec.symm.trans ((congrArg BoundedTree.derivation hh).trans (rep y).choose_spec))
  let N := branchingNodeBound a h
  have hv (t : g.support) : |g t.val| ≤ (5:ℝ)^N := by
    rw [show g t.val = retained b L D S t.val from Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp t.property).2,←(rep t).choose_spec]
    change |if _ then fullCoefficient b L D _ else 0| ≤ _
    split
    · exact ((bounded_cost_card_coeff a T h).2 (enc t)).2 b L D hb
    · simp
  calc
    _ ≤ ∑ t : g.support, (5:ℝ)^N*(15/16:ℝ)^(enc t).cost := Finset.sum_le_sum fun t _ => by
          rw [←BoundedTree.derivation_cost,(rep t).choose_spec]
          exact mul_le_mul_of_nonneg_right (hv t) (by positivity)
    _ ≤ ∑ u : BoundedTree a T h, (5:ℝ)^N*(15/16:ℝ)^u.cost := by
          rw [←Finset.sum_image (s:=Finset.univ) (f:=fun u : BoundedTree a T h => (5:ℝ)^N*(15/16:ℝ)^u.cost) hinj.injOn]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
          rw [←Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left (weighted_tree_count a T h) (by positivity : 0 ≤ (5:ℝ)^N)).trans_eq
            (by dsimp only [N]; rw [←mul_pow]; congr 1; ring)

/-- For every fixed positive deficit, the coefficient sum has the full
dimension factor d^(1-z). This estimate is uniform in the stem cutoff and
the tree cost. The multiplicative price per position depends only on
branching arity and height. -/
theorem calibrated_bounded_branching_fixed_deficit {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (z : ℕ) (hz : 0 < z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ a h T k : ℕ, 0 < k → let g := f.filter (BoundedTree.InShortFamily a T h)
        actualDeficitCoefficientSum g d (m d) k z ≤ B*(d:ℝ)^(1-(z:ℝ))*
          (4*(80*(a+1:ℝ))^(branchingNodeBound a h))^k := by
  obtain ⟨B,hB,hm⟩ := actualDeficitCoefficientSum_geometric z hz
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d : ℕ in atTop, ∀ j, |c d j| ≤ 5) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(witness hε hu).endpointPrimalAdmissible,(witness hε hu).eventually_primal_coefficients.mono fun _ hc => hc.2⟩
    · exact ⟨(witness hε hu).endpointDualAdmissible,(witness hε hu).eventually_dual_coefficients.mono fun _ hc => hc.2⟩
  refine ⟨B,hB,?_⟩
  filter_upwards [calibrated_profile_inputs hε hu fam,hdata.1.aspect_range,hdata.2] with d hd hγ hb f a h T k hk g
  apply (hm hd.1 hk g (fun t ht => hd.2.2.2.1 t (Finset.mem_filter.mp ht).1)
    (γ:=aspect d (m d)) (by unfold aspect; ring) (by linarith only [hγ.1]) hγ.2).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg d) _))
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (bounded_branching_discounted_coefficients a h T (c d) (degree ε d) (12*degree ε d+2) _ hb) (by norm_num)

open CorePhysical ShortCollision

/-- Finite tails retain the geometric cost discount at every positive deficit.
The cost cap enters only through the ratio raised to the tail threshold. -/
theorem geometric_deficit_tail {d m k D q N : ℕ} (hd : 0 < d) (hk : 0 < k) (hq : 0 < q)
    (f : DerivationTree →₀ ℝ) (proper : ∀ t ∈ f.support, Cactus.Proper t)
    (cost : ∀ t ∈ f.support, t.cost ≤ D)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (hγ : 0 ≤ γ) (hu : γ ≤ 3/4)
    (hs : 2*(fixedWordCoreBase (k*D):ℝ)/d ≤ 1/2) :
    (∑ z ∈ Finset.Ico q N, actualDeficitCoefficientSum f d m k z) ≤
      2*(d:ℝ)*(4*∑ t : f.support, |f t.val| *(15/16:ℝ)^t.val.cost)^k*
        (2*(fixedWordCoreBase (k*D):ℝ)/d)^q := by
  let x : ℝ := 2*(fixedWordCoreBase (k*D):ℝ)/d
  let wt (t : f.support) := |f t.val| *(15/16:ℝ)^t.val.cost
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hs' : x ≤ 1/2 := hs
  have single (z : ℕ) (hz : 0 < z) :
      actualDeficitCoefficientSum f d m k z ≤ (d:ℝ)*(4*∑ t, wt t)^k*x^z := by
    unfold actualDeficitCoefficientSum
    calc
      _ ≤ ∑ word : Fin k → f.support, ((d:ℝ)*4^k*x^z)*(∏ i, wt (word i)) := by
        apply Finset.sum_le_sum
        intro word _
        let ts := fun i => (word i).val
        have hc : (∑ i, (ts i).cost) ≤ k*D := by
          simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
            Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cost _ (word i).property)
        have bound : (∑ p : GreedyNonzeroDeficitPattern ts d (z:ℤ), overlapWeight d m p.val) ≤
            ((d:ℝ)*4^k*x^z)*(15/16:ℝ)^(∑ i, (ts i).cost) := calc
          _ ≤ _ := fixedWord_actual_deficit_mass_le_geometric ts hd hk hz
                    (fun i => proper _ (word i).property) hc hcal hγ hu
          _ = ((d:ℝ)*4^k*x^z)*(7/8:ℝ)^(∑ i, (ts i).cost) := mul_right_comm _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
        apply (mul_le_mul_of_nonneg_left bound (Finset.prod_nonneg fun i _ => abs_nonneg (f (word i).val))).trans_eq
        simp only [wt,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,ts]
        ring
      _ = _ := by rw [←Finset.mul_sum,←Fintype.sum_pow,mul_pow]; ring
  have geom : (∑ z ∈ Finset.Ico q N, x^z) ≤ 2*x^q := by
    apply (geom_sum_Ico_le_of_lt_one hx (by linarith : x < 1) (m:=q) (n:=N)).trans
    apply (div_le_iff₀ (by linarith : 0 < 1-x)).mpr
    nlinarith [pow_nonneg hx q]
  calc
    _ ≤ ∑ z ∈ Finset.Ico q N, (d:ℝ)*(4*∑ t, wt t)^k*x^z :=
         Finset.sum_le_sum fun z hz => single z (hq.trans_le (Finset.mem_Ico.mp hz).1)
    _ = (d:ℝ)*(4*∑ t, wt t)^k*(∑ z ∈ Finset.Ico q N, x^z) := by simp only [Finset.mul_sum]
    _ ≤ (d:ℝ)*(4*∑ t, wt t)^k*(2*x^q) := mul_le_mul_of_nonneg_left geom (by dsimp [wt]; positivity)
    _ = _ := by dsimp only [wt,x]; ring

/-- The coefficient price per tree position in the complete bounded-branching
collision sector is independent of the stem cutoff. The smaller of the
retained cost cutoff and the branching family's cost cap sets the tail ratio. -/
theorem bounded_branching_collision_geometric_tail {d m q n : ℕ} (hd : 0 < d) (hq : 0 < q)
    (a h T : ℕ) (b : ℕ → ℝ) (L D S : ℕ) (hb : ∀ j, |b j| ≤ 5) (hcenter : b 1 = 0)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (hγ : 0 ≤ γ) (hu : γ ≤ 3/4)
    (C : Fin (2*q) → Bool) :
    let k := 2*q*(n+2)
    let M := min S ((T+1)*branchingNodeBound a h)
    let g := (retained b L D S).filter (BoundedTree.InShortFamily a T h)
    2*(fixedWordCoreBase (k*M):ℝ)/d ≤ 1/2 →
      (∑ X : SupportedOriginalWickInput g k, |signedCollisionTerm d m C X|) ≤
        2*(d:ℝ)*(4*(80*(a+1:ℝ))^(branchingNodeBound a h))^k*
          (2*(fixedWordCoreBase (k*M):ℝ)/d)^q := by
  intro k M g hs
  have proper (t) (ht : t ∈ g.support) : Cactus.Proper t :=
    retained_support_proper b L D S hcenter t (Finset.mem_filter.mp ht).1
  have cost (t) (ht : t ∈ g.support) : t.cost ≤ M :=
    le_min (retained_support_cost b L D S t (Finset.mem_filter.mp ht).1)
      ((bounded_input a T h b L D S hb).2 t ht)
  apply (signed_collision_mass_le_deficit_tail hd g cost C).trans
  apply (geometric_deficit_tail hd (by dsimp [k]; positivity) hq g proper cost hcal hγ hu hs).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (bounded_branching_discounted_coefficients a h T b L D S hb) (by norm_num)) _

end EllipsoidFitting.Roadmap.ProfileEscape
