import roadmap.critical_geometric_stems

/-! # Collision words with a bounded total number of branching vertices

Charging each actual vertex once makes the discounted tree sum subcritical
uniformly over ordered tree shapes and all stem lengths. The charge across a
word depends on its total number of vertices, including its leaves.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision HorizontalJoin ShortCollision

/-- The number of vertices in the ordered derivation, counting leaves and
ignoring every vertical stem length. -/
def branchingVertices : DerivationTree → ℕ
  | .node _ ts => 1 + (ts.map branchingVertices).sum

private noncomputable abbrev vertexWeighted (f : DerivationTree →₀ ℝ) : DerivationTree →₀ ℝ where
  support := f.support
  toFun t := f t / (400:ℝ)^(branchingVertices t)
  mem_support_toFun t := by simp [Finsupp.mem_support_iff]

private noncomputable def vertexWeight (r A : ℝ) (b : ℕ → ℝ) (L D : ℕ) (t : DerivationTree) : ℝ :=
  |fullCoefficient b L D t| * r^t.cost / A^(branchingVertices t)

private theorem bounded_vertex_sum (a T : ℕ) (r A U : ℝ) (hr : 0 ≤ r) (ha : 0 < A)
    (hU : 0 ≤ U) (stem : (∑ l : Fin (T+1), r^(1+l.val)) ≤ U)
    (price : ((5/A)*U)*(4/3) ≤ 1/4) (b : ℕ → ℝ) (L D : ℕ) (hb : ∀ j, |b j| ≤ 5) (H : ℕ) :
    (∑ u : BoundedTree a T H, vertexWeight r A b L D u.derivation) ≤ 1/4 := by
  have arity : (∑ j : Fin (a+1), (1/4:ℝ)^j.val) ≤ 4/3 := by
    rw [Fin.sum_univ_eq_sum_range]
    have h := geom_sum_mul_of_le_one (by norm_num : (1/4:ℝ) ≤ 1) (a+1)
    linarith only [h,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) (a+1)]
  induction H with
  | zero => change (∑ u : PEmpty, _) ≤ _; norm_num
  | succ h ih =>
    let wt (v : BoundedTree a T h) := vertexWeight r A b L D v.derivation
    have hn (v : BoundedTree a T h) : 0 ≤ wt v := by dsimp [wt,vertexWeight]; positivity
    have node (l : Fin (T+1)) (j : Fin (a+1)) (v : Fin j.val → BoundedTree a T h) :
        vertexWeight r A b L D (@BoundedTree.derivation a T (h+1) ⟨l,j,v⟩) ≤
          (5/A:ℝ)*r^(1+l.val)*∏ i, wt (v i) := by
      simp only [BoundedTree.derivation,vertexWeight,branchingVertices,DerivationTree.cost_node,
        fullCoefficient,List.length_ofFn,List.map_ofFn,List.sum_ofFn,List.prod_ofFn]
      split
      · rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,Finset.abs_prod]
        simp only [wt,vertexWeight,pow_add,pow_one,Finset.prod_div_distrib,
          Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
        apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hb _) (Finset.prod_nonneg fun _ _ => abs_nonneg _))
          (by positivity)) (by positivity))
        simp only [Function.comp_apply]
        exact le_of_eq (by ring)
      · simp only [abs_zero,zero_mul,zero_div]
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hn _)
    change (∑ u : (Σ l : Fin (T+1), Σ j : Fin (a+1), Fin j.val → BoundedTree a T h), _) ≤ _
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ l : Fin (T+1), ∑ j : Fin (a+1), ∑ v : Fin j.val → BoundedTree a T h,
          (5/A:ℝ)*r^(1+l.val)*∏ i, wt (v i) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun v _ => node l j v
      _ = ∑ l : Fin (T+1), ∑ j : Fin (a+1), (5/A:ℝ)*r^(1+l.val)*(∑ u, wt u)^j.val := by
        simp_rw [←Finset.mul_sum,←Fintype.sum_pow]
      _ ≤ ∑ l : Fin (T+1), ∑ j : Fin (a+1), (5/A:ℝ)*r^(1+l.val)*(1/4:ℝ)^j.val :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun u _ => hn u) ih _) (by positivity)
      _ = ((5/A:ℝ)*(∑ l : Fin (T+1), r^(1+l.val)))*(∑ j : Fin (a+1), (1/4:ℝ)^j.val) := by
        simp only [Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
      _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left stem (by positivity : 0 ≤ 5/A)) arity
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans price

private theorem geometric_stem_sum (T : ℕ) {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    (∑ l : Fin (T+1), r^(1+l.val)) ≤ r/(1-r) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => r^(1+j)) (T+1)]
  simp_rw [pow_add,pow_one,←Finset.mul_sum]
  have h := geom_sum_mul_of_le_one hu.le (T+1)
  change r*_ ≤ r/(1-r)
  rw [div_eq_mul_inv,←one_div]
  apply mul_le_mul_of_nonneg_left _ hr
  apply (le_div_iff₀ (by linarith : 0 < 1-r)).mpr
  linarith only [h,pow_nonneg hr (T+1)]

private theorem retained_vertex_majorant (r A : ℝ) (hr : 0 ≤ r) (hu : r < 1) (ha : 0 < A)
    (price : ((5/A)*(r/(1-r)))*(4/3) ≤ 1/4)
    (b : ℕ → ℝ) (L D S : ℕ) (hb : ∀ j, |b j| ≤ 5) :
    let f := retained b L D S
    (∑ t : f.support, |f t.val| * r^t.val.cost / A^(branchingVertices t.val)) ≤ 1/4 := by
  let f := retained b L D S
  intro _
  let enc (t : f.support) := (retained_support_exists_bounded b L D S t.val t.property).choose
  have rep (t : f.support) : (enc t).derivation = t.val := (retained_support_exists_bounded b L D S t.val t.property).choose_spec
  have inj : Function.Injective enc := fun x y h => Subtype.ext ((rep x).symm.trans ((congrArg BoundedTree.derivation h).trans (rep y)))
  have term (t : f.support) : f t.val = fullCoefficient b L D t.val := ite_eq_left (retained_support_cost b L D S t.val t.property)
  calc
    _ = ∑ t : f.support, vertexWeight r A b L D (enc t).derivation := Finset.sum_congr rfl fun t _ => by rw [rep,vertexWeight,term]
    _ ≤ ∑ u : BoundedTree D L (S+1), vertexWeight r A b L D u.derivation := by
      rw [←Finset.sum_image (s:=Finset.univ) (f:=fun u : BoundedTree D L (S+1) => vertexWeight r A b L D u.derivation) inj.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by dsimp [vertexWeight]; positivity)
    _ ≤ _ := bounded_vertex_sum _ _ r A (r/(1-r)) hr ha (by positivity) (geometric_stem_sum _ hr hu) price b L D hb _

/-- Dividing each retained coefficient by 400 per vertex bounds its discounted
absolute mass by one quarter, independently of all three truncations. -/
theorem retained_vertex_weighted_mass (b : ℕ → ℝ) (L D S : ℕ) (hb : ∀ j, |b j| ≤ 5) :
    let f := retained b L D S
    (∑ t : f.support, |f t.val| * (15/16:ℝ)^t.val.cost / (400:ℝ)^(branchingVertices t.val)) ≤ 1/4 :=
  retained_vertex_majorant (15/16) 400 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b L D S hb

private theorem filtered_vertex_mass (b : ℕ → ℝ) (L D S : ℕ) (hb : ∀ j, |b j| ≤ 5)
    (P : DerivationTree → Prop) [DecidablePred P] :
    let f := (retained b L D S).filter P
    (4*∑ t : (vertexWeighted f).support, |vertexWeighted f t.val| *(15/16:ℝ)^t.val.cost) ≤ 1 := by
  let f := retained b L D S
  let w (t : DerivationTree) := |f t| *(15/16:ℝ)^t.cost/(400:ℝ)^(branchingVertices t)
  have h := retained_vertex_weighted_mass b L D S hb
  change (∑ t : f.support, w t.val) ≤ 1/4 at h
  rw [Finset.sum_coe_sort] at h
  have hs : (∑ t ∈ (f.filter P).support, w t) ≤ 1/4 := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => by dsimp [w]; positivity)).trans h
  intro g
  change 4*(∑ t : (f.filter P).support, |(f.filter P) t.val/(400:ℝ)^(branchingVertices t.val)| *(15/16:ℝ)^t.val.cost) ≤ 1
  rw [Finset.sum_coe_sort ((f.filter P).support) (fun t => |(f.filter P) t/(400:ℝ)^(branchingVertices t)| *(15/16:ℝ)^t.cost)]
  have term (t : DerivationTree) (ht : t ∈ (f.filter P).support) :
      |(f.filter P) t/(400:ℝ)^(branchingVertices t)| *(15/16:ℝ)^t.cost = w t := by
    rw [Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp ht).2,abs_div,abs_of_pos (by positivity : (0:ℝ) < 400^(branchingVertices t))]
    dsimp only [w]
    ring
  rw [Finset.sum_congr rfl term]
  linarith

private theorem weight_scale {f : DerivationTree →₀ ℝ} {k : ℕ} (d m : ℕ) (X : SupportedOriginalWickInput f k) :
    supportedOriginalWickWeight d m X = (400:ℝ)^(∑ i, branchingVertices (X.trees i)) *
      supportedOriginalWickWeight (f:=vertexWeighted f) d m X := by
  change (∏ i, |f (X.trees i)|)*_ = _*((∏ i, |f (X.trees i)/(400:ℝ)^(branchingVertices (X.trees i))|)*_)
  simp only [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 400),Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
  field_simp

private theorem collision_scale {f : DerivationTree →₀ ℝ} {q n : ℕ} (d m : ℕ)
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2))) :
    |signedCollisionTerm d m C X| = (400:ℝ)^(∑ i, branchingVertices (X.trees i)) *
      |signedCollisionTerm (f:=vertexWeighted f) d m C X| := by
  unfold signedCollisionTerm
  dsimp only
  split_ifs
  · simp only [abs_mul,Finset.abs_prod]
    change (∏ i, |f (X.trees i)|)*_ = _*((∏ i, |f (X.trees i)/(400:ℝ)^(branchingVertices (X.trees i))|)*_)
    simp only [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 400),Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
    field_simp
  · simp

private theorem calibrated_vertex_inputs {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d : ℕ in atTop, ∀ j, |c d j| ≤ 5) := by
  rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨(witness hε hu).endpointPrimalAdmissible,(witness hε hu).eventually_primal_coefficients.mono fun _ hc => hc.2⟩
  · exact ⟨(witness hε hu).endpointDualAdmissible,(witness hε hu).eventually_dual_coefficients.mono fun _ hc => hc.2⟩

/-- On either calibrated sample, any set of original Wick diagrams at a fixed
positive deficit z with at most N vertices across the word has absolute mass
at most B_z d^(1-z) 400^N. The constant is uniform in word length and stems. -/
theorem calibrated_vertex_count_fixed_deficit {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (z : ℕ) (hz : 0 < z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ (P : DerivationTree → Prop) [DecidablePred P] (k N : ℕ), 0 < k →
        ∀ V : Finset (SupportedOriginalWickInput (f.filter P) k),
        (∀ X ∈ V, dimensionDeficit X.trees X.pattern = (z:ℤ) ∧ (∑ i, branchingVertices (X.trees i)) ≤ N) →
        (∑ X ∈ V, supportedOriginalWickWeight d (m d) X) ≤ B*(d:ℝ)^(1-(z:ℝ))*(400:ℝ)^N := by
  obtain ⟨B,hB,geom⟩ := actualDeficitCoefficientSum_geometric z hz
  have data := calibrated_vertex_inputs hε hu fam
  refine ⟨B,hB,?_⟩
  filter_upwards [data.1.aspect_range,data.2,calibrated_profile_inputs hε hu fam] with d hγ hb hd f P _ k N hk V hV
  let g := vertexWeighted (f.filter P)
  have hmass := filtered_vertex_mass (c d) (degree ε d) (12*degree ε d+2) ((witness hε hu).size d) hb P
  have hsum := geom (m:=m d) hd.1 hk g (fun t ht => hd.2.2.2.1 t (Finset.mem_filter.mp ht).1)
    (γ:=aspect d (m d)) (by unfold aspect; ring) (by linarith only [hγ.1]) hγ.2
  let V' : Finset (SupportedOriginalWickInput g k) := V
  have hsub := supportedWick_ite_sum_le_actual_deficit (f:=g) (m:=m d) (d:=d) (δ:=z) (fun X => X ∈ V')
    (fun X hx => ⟨overlapMoment_ne_zero_of_witness X.trees hd.1 X.pattern X.witness,(hV X hx).1⟩)
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at hsub
  calc
    _ ≤ ∑ X ∈ V, (400:ℝ)^N*supportedOriginalWickWeight (f:=g) d (m d) X := by
      apply Finset.sum_le_sum
      intro X hx
      rw [weight_scale]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hV X hx).2)
        (mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (actualWickLabelFactor_nonneg ..))
    _ ≤ (400:ℝ)^N * (B*(d:ℝ)^(1-(z:ℝ))) := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hsub.trans hsum).trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hmass))
    _ = _ := mul_comm _ _

private theorem collision_deficit_tail_split {d m k D q : ℕ} (hd : 0 < d) (hk : 0 < k)
    (f : DerivationTree →₀ ℝ) (proper : ∀ t ∈ f.support, Cactus.Proper t)
    (cost : ∀ t ∈ f.support, t.cost ≤ D) {γ : ℝ}
    (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (hγ : 0 ≤ γ) (hu : γ ≤ 3/4)
    (hcoeff : 4*(∑ t : f.support, |f t.val| *(15/16:ℝ)^t.val.cost) ≤ 1)
    (hsmall : 2*(fixedWordCoreBase (k*D):ℝ)/d ≤ 1/2)
    (hpow : (2*(fixedWordCoreBase (k*D):ℝ))^(q+1) ≤ d) :
    ∀ N, (∑ z ∈ Finset.Ico q N, actualDeficitCoefficientSum f d m k z) ≤
      actualDeficitCoefficientSum f d m k q + 2*(d:ℝ)^(1-(q:ℝ)) := by
  intro N
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  by_cases hN : q < N
  · rw [Finset.sum_eq_sum_Ico_succ_bot hN]
    apply add_le_add_right
    have htail := geometric_deficit_tail (N:=N) hd hk (Nat.succ_pos q) f proper cost hcal hγ hu hsmall
    have hmass := pow_le_one₀ (by positivity : 0 ≤ 4*(∑ t : f.support, |f t.val| *(15/16:ℝ)^t.val.cost)) hcoeff (n:=k)
    apply htail.trans
    calc _ ≤ (2*(d:ℝ))*((2*(fixedWordCoreBase (k*D):ℝ))/d)^(q+1) :=
           mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hmass) (by positivity)
         _ ≤ (2*(d:ℝ))*((d:ℝ)/(d:ℝ)^(q+1)) := by
           rw [div_pow]; gcongr
         _ = _ := by
           rw [Real.rpow_sub hd',Real.rpow_one,Real.rpow_natCast,pow_succ]
           field_simp
  · rw [Finset.Ico_eq_empty (by omega),Finset.sum_empty]
    apply add_nonneg _ (by positivity)
    unfold actualDeficitCoefficientSum
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => overlapWeight_nonneg ..)

private theorem cost_le_vertex_stem_cap {a T h : ℕ} (u : BoundedTree a T h) :
    u.derivation.cost ≤ (T+1)*branchingVertices u.derivation := by
  induction h with
  | zero => exact PEmpty.elim u
  | succ h ih =>
    obtain ⟨l,j,v⟩ := u
    simp only [BoundedTree.derivation,DerivationTree.cost_node,branchingVertices,List.map_ofFn,List.sum_ofFn]
    rw [Nat.mul_add,Nat.mul_one,Finset.mul_sum]
    exact Nat.add_le_add (by have := l.isLt; omega) (Finset.sum_le_sum fun i _ => ih (v i))

open private cap_power_eventually filter_collision_subsum from roadmap.critical_activation_bounded_branching

private theorem vertex_cost_room (q : ℕ) :
    ∀ᶠ d : ℕ in atTop, let T := ShortTrees.logarithmicTreeCap d
      ∀ R : ℕ, R ≤ (T+1)^3 → 2*(fixedWordCoreBase R:ℝ)/d ≤ 1/2 ∧
        (2*(fixedWordCoreBase R:ℝ))^(q+1) ≤ d := by
  let A : ℝ := 4*1000^300
  have hA : 0 ≤ A := by dsimp [A]; positivity
  filter_upwards [cap_power_eventually (2*A) (by positivity) 900 (s:=1) zero_lt_one,
    cap_power_eventually (A^(q+1)) (by positivity) (900*(q+1)) (s:=1) zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with d hx hy hd T R hR
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let t : ℝ := (T:ℝ)+1
  have ht : 1 ≤ t^3 := one_le_pow₀ (by dsimp only [t]; linarith only [Nat.cast_nonneg (α:=ℝ) T])
  have hr : (R:ℝ) ≤ t^3 := by dsimp only [t]; exact_mod_cast hR
  have base : 2*(fixedWordCoreBase R:ℝ) ≤ A*t^900 := by
    have hc : 500*((R:ℝ)+1) ≤ 1000*t^3 := by linarith only [hr,ht]
    simp only [fixedWordCoreBase,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    calc _ ≤ 2*(2*(1000*t^3)^300) := by gcongr
         _ = A*t^900 := by
           dsimp only [A]; rw [mul_pow,←pow_mul]
           generalize (1000:ℝ)^300 = u
           change 2*(2*(u*t^900)) = (4*u)*t^900
           generalize t^900 = v
           ring
  rw [Real.rpow_one] at hx hy
  constructor
  · apply (div_le_iff₀ hd').mpr
    change (2*A)*t^900 ≤ d at hx
    rw [mul_assoc] at hx
    apply base.trans
    rw [one_div,inv_mul_eq_div]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact (mul_comm _ _).le.trans hx
  · apply (pow_le_pow_left₀ (by positivity) base (q+1)).trans
    simpa only [mul_pow,←pow_mul] using hy

private theorem weighted_filter_apply (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop)
    [DecidablePred P] (t : DerivationTree) :
    (vertexWeighted f).filter P t = vertexWeighted (f.filter P) t := by
  by_cases ht : P t <;> simp [vertexWeighted,Finsupp.filter_apply,ht]

private theorem filtered_collision_scale {f : DerivationTree →₀ ℝ} {q n : ℕ} (d m : ℕ)
    (P : DerivationTree → Prop) [DecidablePred P] (C : Fin (2*q) → Bool)
    (X : SupportedOriginalWickInput (f.filter P) (2*q*(n+2))) :
    |signedCollisionTerm d m C X| = (400:ℝ)^(∑ i, branchingVertices (X.trees i)) *
      |signedCollisionTerm (f:=(vertexWeighted f).filter P) d m C X| := by
  rw [collision_scale (f:=f.filter P)]
  unfold signedCollisionTerm
  simp only [weighted_filter_apply]

/-- At any location, the complete absolute collision mass from words with at
most N vertices and logarithmic stems is O(400^N d^(1-q)), uniformly in N up
to the logarithmic cap. Word length, tree arities and heights are unrestricted.
The estimate applies to arbitrary subsets on every retained support filter. -/
theorem calibrated_vertex_count_collision {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (q : ℕ) (hq : 0 < q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let T := ShortTrees.logarithmicTreeCap d
      ∀ (P : DerivationTree → Prop) [DecidablePred P] (n N : ℕ), N ≤ T →
        ∀ (C : Fin (2*q) → Bool) (V : Finset (SupportedOriginalWickInput (f.filter P) (2*q*(n+2)))),
        (∀ X ∈ V, (∑ i, branchingVertices (X.trees i)) ≤ N ∧
          ∀ i, (X.trees i).cost ≤ (T+1)*branchingVertices (X.trees i)) →
        (∑ X ∈ V, |signedCollisionTerm d (m d) C X|) ≤ B*(d:ℝ)^(1-(q:ℝ))*(400:ℝ)^N := by
  obtain ⟨B,hB,geom⟩ := actualDeficitCoefficientSum_geometric q hq
  have data := calibrated_vertex_inputs hε hu fam
  refine ⟨B+2,by positivity,?_⟩
  filter_upwards [data.1.aspect_range,data.2,calibrated_profile_inputs hε hu fam,vertex_cost_room q] with
    d hγ hb hd room f T P _ n N hN C V hV
  rcases V.eq_empty_or_nonempty with rfl | ⟨X₀,h₀⟩
  · simp only [Finset.sum_empty]; positivity
  let k := 2*q*(n+2)
  let D := (T+1)^2
  let Q := fun t : DerivationTree => t.cost ≤ D
  let g := (vertexWeighted f).filter Q
  have hk : 0 < k := by dsimp only [k]; positivity
  have hcard : k ≤ T := by
    have count (t : DerivationTree) : 1 ≤ branchingVertices t := by cases t; simp [branchingVertices]
    have := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => count (X₀.trees i))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at this
    exact this.trans ((hV _ h₀).1.trans hN)
  have boundR : k*D ≤ (T+1)^3 := by
    rw [show (T+1)^3=(T+1)*(T+1)^2 by ring]
    exact Nat.mul_le_mul_right D (by omega)
  have within (X) (hX : X ∈ V) (i) : Q (X.trees i) := by
    have hi := ((Finset.single_le_sum (f:=fun j => branchingVertices (X.trees j))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hV X hX).1).trans hN
    exact ((hV X hX).2 i).trans ((Nat.mul_le_mul_left (T+1) (hi.trans (Nat.le_succ T))).trans_eq (sq _).symm)
  have proper (t) (ht : t ∈ g.support) := hd.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have cost (t) (ht : t ∈ g.support) : t.cost ≤ D := (Finset.mem_filter.mp ht).2
  have cal : ((m d:ℕ):ℝ)/(d:ℝ)^2 = aspect d (m d)/2 := by unfold aspect; ring
  have hγ₀ : 0 ≤ aspect d (m d) := by linarith only [hγ.1]
  have hmass : 4*(∑ t : g.support, |g t.val| *(15/16:ℝ)^t.val.cost) ≤ 1 := by
    simp only [g,weighted_filter_apply]
    exact filtered_vertex_mass (c d) (degree ε d) (12*degree ε d+2) ((witness hε hu).size d) hb Q
  have first := geom hd.1 hk g proper cal hγ₀ hγ.2
  have hs := room _ boundR
  have tail := collision_deficit_tail_split hd.1 hk g proper cost cal hγ₀ hγ.2 hmass hs.1 hs.2 (2*k*D+2)
  have total := ((signed_collision_mass_le_deficit_tail hd.1 g cost C (n:=n)).trans tail).trans
    (add_le_add_left (first.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hmass))) _)
  have paid := filter_collision_subsum (f:=vertexWeighted f) (d:=d) (m:=m d) P Q C V within
  calc
    _ ≤ ∑ X ∈ V, (400:ℝ)^N*|signedCollisionTerm (f:=(vertexWeighted f).filter P) d (m d) C X| :=
      Finset.sum_le_sum fun X hx => (filtered_collision_scale d (m d) P C X).le.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hV X hx).1) (abs_nonneg _))
    _ ≤ (400:ℝ)^N*(B*(d:ℝ)^(1-(q:ℝ))+2*(d:ℝ)^(1-(q:ℝ))) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (paid.trans total) (by positivity)
    _ = _ := by ring

/-- Number of actual vertices affordable at the 201/100 eighth-moment target. -/
noncomputable def sevenFourthsVertexCutoff (d : ℕ) : ℕ :=
  ⌊((99/100:ℝ)*Real.log d)/Real.log 400⌋₊

private theorem vertex_cutoff_bounds {d : ℕ} (hd : 0 < d) :
    sevenFourthsVertexCutoff d ≤ ShortTrees.logarithmicTreeCap d ∧
    (400:ℝ)^(sevenFourthsVertexCutoff d) ≤ (d:ℝ)^(99/100:ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have h400 : 1 ≤ Real.log 400 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (Real.exp_one_lt_three.le.trans (by norm_num))
  have hh := Nat.floor_le (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 99/100) hlog) (by linarith : 0 ≤ Real.log 400))
  change (sevenFourthsVertexCutoff d:ℝ) ≤ _ at hh
  have bound := (le_div_iff₀ (by linarith : 0 < Real.log 400)).mp hh
  constructor
  · have hN := mul_le_mul_of_nonneg_left h400 (Nat.cast_nonneg (α:=ℝ) (sevenFourthsVertexCutoff d))
    have ht := Nat.le_ceil (720*Real.log (d:ℝ))
    change 720*Real.log (d:ℝ) ≤ (ShortTrees.logarithmicTreeCap d:ℝ) at ht
    exact_mod_cast (show (sevenFourthsVertexCutoff d:ℝ) ≤ (ShortTrees.logarithmicTreeCap d:ℝ) by linarith)
  · apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hd' _)).mp
    rwa [Real.log_pow,Real.log_rpow hd']

/-- At every location of the capped eighth moment, remove all words with at
most the logarithmic vertex threshold. The signed remainder changes by
O(d^(-201/100)), with one constant for all locations and diagram subsets. -/
theorem calibrated_seven_fourths_vertex_remainder {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop,
      let f := (retainedWith ε c (witness hε hu).size d).filter (HorizontalTasks.cappedTree ε d)
      ∀ n : ℕ, ∀ (C : Fin 8 → Bool) (V : Finset (SupportedOriginalWickInput f (8*(n+2)))),
        let R := V.filter (fun X => sevenFourthsVertexCutoff d < ∑ i, branchingVertices (X.trees i))
        |(∑ X ∈ V, signedCollisionTerm (q:=4) d (m d) C X) - ∑ X ∈ R, signedCollisionTerm (q:=4) d (m d) C X|
          ≤ B*(d:ℝ)^(-(201/100:ℝ)) := by
  obtain ⟨B,hB,h⟩ := calibrated_vertex_count_collision hε hu fam 4 (by decide)
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with d hall hd f n C V R
  let K := sevenFourthsVertexCutoff d
  let small (X : SupportedOriginalWickInput f (8*(n+2))) := (∑ i, branchingVertices (X.trees i)) ≤ K
  let wt (X : SupportedOriginalWickInput f (8*(n+2))) := signedCollisionTerm (q:=4) d (m d) C X
  have split : (∑ X ∈ V.filter small, wt X) + ∑ X ∈ R, wt X = ∑ X ∈ V, wt X := by
    simpa only [R,small,K,not_le] using Finset.sum_filter_add_sum_filter_not V small wt
  have hb := vertex_cutoff_bounds hd
  have hmass := hall (HorizontalTasks.cappedTree ε d) n K hb.1 C (V.filter small) (fun X hX => by
    refine ⟨(Finset.mem_filter.mp hX).2,fun i => ?_⟩
    obtain ⟨u,hu⟩ := (Finset.mem_filter.mp (X.1 i).property).2
    simpa only [hu,SupportedOriginalWickInput.trees] using cost_le_vertex_stem_cap u)
  change |(∑ X ∈ V, wt X) - ∑ X ∈ R, wt X| ≤ _
  rw [←split,add_sub_cancel_right]
  apply ((Finset.abs_sum_le_sum_abs _ _).trans hmass).trans
  apply (mul_le_mul_of_nonneg_left hb.2 (by positivity : 0 ≤ B*(d:ℝ)^(1-(4:ℝ)))).trans_eq
  rw [mul_assoc,←Real.rpow_add (by exact_mod_cast hd : 0 < (d:ℝ))]
  norm_num

end EllipsoidFitting.Roadmap.ProfileEscape
