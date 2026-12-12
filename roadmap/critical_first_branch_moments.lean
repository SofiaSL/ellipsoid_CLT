import roadmap.critical_first_minimum_structure
import roadmap.critical_first_minimum_orbits

/-! # Paying for branch addresses with the squared tree-cost moment

The six interior copies use distinct tree positions. An address tuple therefore
fits into one optional circle per tree. Its count factors across the two half
words, so each tree pays for at most one address from its second cost moment.
-/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision
  VerticalTailVariance
open private halfAmplitude halfword_schur firstSelectedMinimum_le_half_kernel
  from roadmap.critical_first_minimum_orbits
open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words

private abbrev Positions := Fin (2*4*(0+2))
private abbrev Addresses (ts : Positions → DerivationTree) :=
  {A : Fin 6 → CircleOccurrence (Shapes ts) // ∀ j, (copyOf (A j).1).val = j.val+1}

private noncomputable def addressMask {ts : Positions → DerivationTree} (A : Addresses ts) (i : Positions) :
    Option (Fin (Shapes ts i).circles) :=
  if h : ∃ z, ∃ j, A.val j = ⟨i,z⟩ then some h.choose else none

private theorem addressMask_some {ts : Positions → DerivationTree} (A : Addresses ts)
    (i : Positions) (z : Fin (Shapes ts i).circles) :
    addressMask A i = some z ↔ ∃ j, A.val j = ⟨i,z⟩ := by
  unfold addressMask
  split_ifs with h
  · obtain ⟨j,hj⟩ := h.choose_spec
    constructor
    · intro hz
      exact ⟨j,Option.some.inj hz ▸ hj⟩
    · rintro ⟨l,hl⟩
      have h1 := A.property j
      have h2 := A.property l
      rw [hj] at h1
      rw [hl] at h2
      have he : j = l := Fin.ext (Nat.add_right_cancel (h1.symm.trans h2))
      subst l
      have hz := Sigma.mk.inj_iff.mp (hj.symm.trans hl)
      exact congrArg some (eq_of_heq hz.2)
  · simp only [false_iff]
    exact fun hz => h ⟨z,hz⟩

private theorem addressMask_injective (ts : Positions → DerivationTree) :
    Function.Injective (@addressMask ts) := by
  intro A B h
  apply Subtype.ext
  funext j
  generalize ha : A.val j = a
  obtain ⟨i,z⟩ := a
  have hb := (addressMask_some A i z).mpr ⟨j,ha⟩
  rw [congrFun h i] at hb
  obtain ⟨l,hl⟩ := (addressMask_some B i z).mp hb
  have h1 := A.property j
  have h2 := B.property l
  rw [ha] at h1
  rw [hl] at h2
  have he : j = l := Fin.ext (Nat.add_right_cancel (h1.symm.trans h2))
  exact he ▸ hl.symm

/-- Largest fixed-address fiber of a selected set of native patterns. -/
noncomputable def firstSelectedPatternCompletions (P : FirstPatternSelector)
    (ts : Positions → DerivationTree) : ℕ :=
  Finset.univ.sup fun A : Fin 6 → CircleOccurrence (Shapes ts) =>
    ((P ts).filter fun p => realizesBranchAddresses ts p A).card

/-- The number of selected native minimum patterns is bounded by the largest fixed-address
fiber times one linear factor per tree. -/
theorem first_selected_patterns_le_cost_product {f : DerivationTree →₀ ℝ}
    (w : Positions → f.support) (P : FirstPatternSelector)
    (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) :
    let ts := fun i => (w i).val
    (P ts).card ≤
      (∏ i, (2*(ts i).cost+2)) * firstSelectedPatternCompletions P ts := by
  let ts := fun i => (w i).val
  let V := P ts
  let K := fun A : Addresses ts => V.filter fun p => realizesBranchAddresses ts p A.val
  have hsub : V ⊆ Finset.univ.biUnion K := by
    intro p hp
    obtain ⟨A,h1,h2,h3⟩ := first_minimum_branch_addresses w p (hP ts hp)
    exact Finset.mem_biUnion.mpr ⟨⟨A,h1⟩,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,h1,h2,h3⟩⟩
  have hcard := Fintype.card_le_of_injective _ (addressMask_injective ts)
  simp only [Fintype.card_pi,Fintype.card_option,Fintype.card_fin] at hcard
  have hc i : (Shapes ts i).circles+1 ≤ 2*(ts i).cost+2 := by
    change (Cactus.encode (ts i)).toShape.circles+1 ≤ _
    rw [Cactus.encode_circles]
  apply (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans _)
  calc _ ≤ ∑ _ : Addresses ts, firstSelectedPatternCompletions P ts :=
              Finset.sum_le_sum fun A _ => Finset.le_sup (Finset.mem_univ A.val)
       _ = Fintype.card (Addresses ts)*firstSelectedPatternCompletions P ts := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ (hcard.trans (Finset.prod_le_prod fun i _ => hc i))

/-- The half-word matrix after prescribing all six branch addresses. -/
noncomputable def firstSelectedBranchKernel {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (P : FirstPatternSelector) (x y : FirstHalfWord f) : ℝ :=
  let ts := firstJoinedTrees x y
  if activationCopiesFit ε d (some T) ts then
    firstSelectedPatternCompletions P ts * (2:ℝ)^((∑ i, (ts i).leafCount)/2) /
      (Real.sqrt 2)^(∑ i, (ts i).cost)
  else 0

private noncomputable def costFactor {f : DerivationTree →₀ ℝ} (x : FirstHalfWord f) : ℝ :=
  ∏ i, (2*((x i).val.cost:ℝ)+2)

private theorem kernel_le_cost_factors {f : DerivationTree →₀ ℝ}
    (ε : ℝ) (d T : ℕ) (P : FirstPatternSelector)
    (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) (x y : FirstHalfWord f) :
    firstMinimumKernel ε d T P x y ≤
      (costFactor x*costFactor y)*firstSelectedBranchKernel ε d T P x y := by
  let ts := firstJoinedTrees x y
  have hcount := first_selected_patterns_le_cost_product (Fin.append x y) P hP
  have hr : ((P ts).card:ℝ) ≤
      (∏ i, (2*((ts i).cost:ℝ)+2))*firstSelectedPatternCompletions P ts := by
    exact_mod_cast hcount
  have hprod : (∏ i, (2*((ts i).cost:ℝ)+2)) = costFactor x*costFactor y := by
    simp only [ts,firstJoinedTrees,Fin.prod_univ_add (a:=8) (b:=8),Fin.append_left,Fin.append_right,costFactor]
  unfold firstMinimumKernel firstSelectedBranchKernel
  change (if activationCopiesFit ε d (some T) ts then _ else _) ≤
    _*(if activationCopiesFit ε d (some T) ts then _ else _)
  split_ifs with hfit
  · rw [hprod] at hr
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity)).trans_eq (by ring)
  · simp

private theorem branch_amplitude_mass {f : DerivationTree →₀ ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (∑ x : FirstHalfWord f, (halfAmplitude γ x*costFactor x)^2) ≤
      (8*(orderedMass γ f+FiniteForcing.costMoment γ f))^8 := by
  let v (t : DerivationTree) := γ^t.cost*(f t)^2
  let b (t : DerivationTree) := 2*(t.cost:ℝ)+2
  have hsq (n : ℕ) : ((Real.sqrt γ)^n)^2 = γ^n := by rw [pow_right_comm,Real.sq_sqrt hγ]
  have hone : (∑ t : f.support, v t.val*(b t.val)^2) ≤
      8*(orderedMass γ f+FiniteForcing.costMoment γ f) := by
    rw [Finset.sum_coe_sort f.support (fun t => v t*(b t)^2)]
    unfold orderedMass FiniteForcing.costMoment
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    have ht : (b t)^2 ≤ 8*(1+(t.cost:ℝ)^2) := by
      dsimp only [b]
      nlinarith only [sq_nonneg ((t.cost:ℝ)-1)]
    exact (mul_le_mul_of_nonneg_left ht (by dsimp [v]; positivity)).trans_eq (by dsimp only [v]; ring)
  have hword (x : FirstHalfWord f) :
      (halfAmplitude γ x*costFactor x)^2 = ∏ i, v (x i).val*(b (x i).val)^2 := by
    simp only [halfAmplitude,costFactor,←Finset.prod_mul_distrib,←Finset.prod_pow,mul_pow,hsq,sq_abs,v,b]
  simp_rw [hword]
  rw [←Fintype.sum_pow (fun t : f.support => v t.val*(b t.val)^2) 8]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by dsimp [v]; positivity) hone 8

private theorem selected_le_cost_rows {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector)
    (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) (H : ℝ) (hH : 0 ≤ H)
    (K : FirstHalfWord f → FirstHalfWord f → ℝ) (hk : ∀ x y, 0 ≤ K x y)
    (entry : ∀ x y, firstMinimumKernel ε d T P x y ≤ costFactor x*costFactor y*K x y)
    (row : ∀ x : FirstHalfWord f, ∑ y, K x y ≤ H)
    (col : ∀ y : FirstHalfWord f, ∑ x, K x y ≤ H) :
    let γ := aspect d m
    |firstSelectedMinimum ε d m T f P| ≤
      (4:ℝ)^8/(d:ℝ)^3 * (8*(orderedMass γ f+FiniteForcing.costMoment γ f))^8 * H := by
  let γ := aspect d m
  let A := @halfAmplitude f γ
  let B := @costFactor f
  have ha x : 0 ≤ A x := by dsimp [A,halfAmplitude]; positivity
  have hnorm := branch_amplitude_mass (f:=f) (show 0 ≤ γ by dsimp [γ,aspect]; positivity)
  have hs := (halfword_schur (fun x => A x*B x) K H hk row col).trans (mul_le_mul_of_nonneg_right hnorm hH)
  apply (firstSelectedMinimum_le_half_kernel hd hm ε T f P hP).trans
  rw [mul_assoc ((4:ℝ)^8/(d:ℝ)^3)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ hs
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  exact (mul_le_mul_of_nonneg_left (entry x y)
    (mul_nonneg (ha x) (ha y))).trans_eq (by dsimp only [A,B]; ring)

/-- Row and column sums of the fixed-address completions alone control the
selected minimum. The dimension prefactor is d⁻³ and the coefficient factor
uses only ordered mass and second tree-cost moment. -/
theorem first_selected_minimum_le_branch_completion_rows {d m : ℕ} (hd : 0 < d) (hm : d^2 ≤ 8*m)
    (ε : ℝ) (T : ℕ) (f : DerivationTree →₀ ℝ) (P : FirstPatternSelector)
    (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) (H : ℝ) (hH : 0 ≤ H)
    (row : ∀ x : FirstHalfWord f, ∑ y, firstSelectedBranchKernel ε d T P x y ≤ H)
    (col : ∀ y : FirstHalfWord f, ∑ x, firstSelectedBranchKernel ε d T P x y ≤ H) :
    let γ := aspect d m
    |firstSelectedMinimum ε d m T f P| ≤
      (4:ℝ)^8/(d:ℝ)^3 * (8*(orderedMass γ f+FiniteForcing.costMoment γ f))^8 * H := by
  apply selected_le_cost_rows hd hm ε T f P hP H hH _ _ (kernel_le_cost_factors ε d T P hP) row col
  intro x y
  dsimp only [firstSelectedBranchKernel]
  split <;> positivity

private theorem costMoment_filter_le {γ : ℝ} (hγ : 0 ≤ γ) (f : DerivationTree →₀ ℝ)
    (keep : DerivationTree → Prop) [DecidablePred keep] :
    FiniteForcing.costMoment γ (f.filter keep) ≤ FiniteForcing.costMoment γ f := by
  unfold FiniteForcing.costMoment
  rw [Finsupp.support_filter]
  calc
    _ = ∑ t ∈ f.support.filter keep, γ^t.cost*(f t)^2*(t.cost:ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp ht).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun t _ _ => mul_nonneg (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (sq_nonneg _))

private theorem calibrated_cost_rows {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (G : {f : DerivationTree →₀ ℝ} → ℝ → ℕ → ℕ → FirstPatternSelector → FirstHalfWord f → FirstHalfWord f → ℝ)
    (hG : ∀ {f : DerivationTree →₀ ℝ} d T P (x y : FirstHalfWord f), 0 ≤ G ε d T P x y)
    (entry : ∀ {f : DerivationTree →₀ ℝ} d T (P : FirstPatternSelector),
      (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) → ∀ x y : FirstHalfWord f,
        firstMinimumKernel ε d T P x y ≤ costFactor x*costFactor y*G ε d T P x y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
      ∀ (p C : ℝ), 0 ≤ C →
        (∀ x : FirstHalfWord f, ∑ y, G ε d T P x y ≤ C*(d:ℝ)^(3-p)) →
        (∀ y : FirstHalfWord f, ∑ x, G ε d T P x y ≤ C*(d:ℝ)^(3-p)) →
        |firstSelectedMinimum ε d (m d) T f P| ≤ B*C*(d:ℝ)^(-p) := by
  refine ⟨4^8*(8*300000001)^8,by positivity,?_⟩
  filter_upwards [calibrated_profile_inputs hε hu fam] with d hc f₀ keep _ f T P hP p C hC row col
  let γ := aspect d (m d)
  have hd : 0 < (d:ℝ) := by exact_mod_cast hc.1
  have hg : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have hM := (orderedMass_filter_le γ hg f₀ keep).trans hc.2.2.2.2.2.1
  have hV := (costMoment_filter_le hg f₀ keep).trans hc.2.2.2.2.2.2
  have hB : (8*(orderedMass γ f+FiniteForcing.costMoment γ f))^8 ≤ (8*300000001:ℝ)^8 := by
    apply pow_le_pow_left₀
    · have h₁ : 0 ≤ orderedMass γ f := Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
      have h₂ : 0 ≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun t _ =>
        mul_nonneg (mul_nonneg (pow_nonneg hg _) (sq_nonneg _)) (sq_nonneg _)
      positivity
    · change orderedMass γ f ≤ 1 at hM
      change FiniteForcing.costMoment γ f ≤ 300000000 at hV
      linarith only [hM,hV]
  have hH := mul_nonneg hC (Real.rpow_nonneg hd.le (3-p))
  apply (selected_le_cost_rows hc.1 hc.2.1 ε T f P hP _ hH _ (hG d T P) (entry d T P hP) row col).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (4:ℝ)^8/(d:ℝ)^3)) hH).trans_eq
  rw [sub_eq_add_neg,Real.rpow_add hd,Real.rpow_ofNat]
  field_simp [hd.ne']

/-- On every calibrated sample and tree filter, fixed-address completion rows
and columns of order d^(3-p) give a selected minimum of order d^(-p).
All six branch addresses are paid by a dimension-independent constant. -/
theorem calibrated_first_selected_of_branch_rows {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
      ∀ (p C : ℝ), 0 ≤ C →
        (∀ x : FirstHalfWord f, ∑ y, firstSelectedBranchKernel ε d T P x y ≤ C*(d:ℝ)^(3-p)) →
        (∀ y : FirstHalfWord f, ∑ x, firstSelectedBranchKernel ε d T P x y ≤ C*(d:ℝ)^(3-p)) →
        |firstSelectedMinimum ε d (m d) T f P| ≤ B*C*(d:ℝ)^(-p) := by
  apply calibrated_cost_rows hε hu fam (fun {_} => firstSelectedBranchKernel) _ _
  · intro f d T P x y
    dsimp only [firstSelectedBranchKernel]
    split <;> positivity
  · intro f d T P hP
    exact kernel_le_cost_factors ε d T P hP

end EllipsoidFitting.Roadmap.ProfileEscape
