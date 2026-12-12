import roadmap.critical_first_paired_column_exceptions

/-! # Increasing the matching allowance with the actual dimension deficit

At deficit five plus j, the square extension initially costs five plus j
powers of the word size. The remaining dimension discount pays for additional
column cuts on each matching. Beyond any chosen tier the other strata are
summed geometrically while preserving that tier's increased allowance.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision ProperRecursion

private abbrev Pos := Fin 16
private abbrev Trees := Pos → DerivationTree
private noncomputable abbrev gap (ts : Trees) (p : TraceOverlapPattern (Shapes ts)) := (dimensionDeficit ts p).toNat-5
private noncomputable abbrev capacity (ts : Trees) := firstMatchingBudget ts+firstStemMatchingBudget ts

/-- Largest integer r satisfying (5+j+r)κ < 4-p+j on the p=2.01 schedule. -/
def firstExcessColumnAllowance (j : ℕ) : ℕ := (7546+4399*j)/401

theorem first_excess_column_allowance_iff (j r : ℕ) :
    r ≤ firstExcessColumnAllowance j ↔
      (5+(j:ℝ)+r)*exponent (sevenFourthsMomentSlack (201/100)) < 4-(201/100:ℝ)+j := by
  have he : exponent (sevenFourthsMomentSlack (201/100)) = 401/4800 := by
    norm_num [sevenFourthsMomentSlack,exponent,min_def]
  rw [he]
  unfold firstExcessColumnAllowance
  rw [Nat.le_div_iff_mul_le (by decide)]
  have hreal : (5+(j:ℝ)+r)*(401/4800) < 4-201/100+j ↔
      401*(r:ℝ)+2005+401*j < 9552+4800*j := by constructor <;> intro h <;> linarith
  rw [hreal]
  norm_cast
  omega

private theorem shifted_extensions (t : ℕ) :
    ∃ K : ℕ, ∀ (l : ℕ) {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ dimensionDeficit (fun i => (w i).val) p ≤ (5+t+l : ℕ)) →
      let X := 1+∑ i,(w i).val.cost
      F.card ≤ K*X^(5+t)*(16^3*X^9)^l*(F.image TraceOverlapPattern.circle).card := by
  let k (l : ℕ) := (first_excess_patterns_le_root_pair_column_count (5+t+l)).choose
  let K := max (16^(3*(12+t))) ((Finset.range (40+8*t)).sup k)
  refine ⟨K,?_⟩
  intro l f w F hF X
  have hx : 0 < X := by dsimp [X]; omega
  by_cases hl : l < 40+8*t
  · have h := (first_excess_patterns_le_root_pair_column_count (5+t+l)).choose_spec w F hF
    apply h.trans (Nat.mul_le_mul_right _ ?_)
    have hk : k l ≤ K := (Finset.le_sup (f:=k) (Finset.mem_range.mpr hl)).trans (le_max_right ..)
    change k l*X^(5+t+l) ≤ _
    calc _ ≤ K*X^(5+t+9*l) := Nat.mul_le_mul hk (Nat.pow_le_pow_right hx (by omega))
         _ = K*X^(5+t)*(X^9)^l := by rw [pow_add,pow_mul,mul_assoc]
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _)
  · have h := first_excess_patterns_le_uniform_circle_count (5+t+l) w F hF
    apply h.trans (Nat.mul_le_mul_right _ ?_)
    change 16^(3*(5+t+l+7))*X^(8*(5+t+l)) ≤ _
    calc _ ≤ 16^(3*(5+t+l+7))*X^(5+t+9*l) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))
         _ = 16^(3*(12+t))*X^(5+t)*(16^3*X^9)^l := by
           rw [show 3*(5+t+l+7)=3*(12+t)+3*l by omega,pow_add,pow_mul,pow_add,pow_mul,mul_pow]
           ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..))

private theorem tier_card (t r : ℕ) :
    ∃ K : ℕ, ∀ (l : ℕ) {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      let ts := fun i => (w i).val
      (∀ p ∈ F, (Nonempty (OverlapWickWitness p) ∧ dimensionDeficit ts p ≤ (5+t+l : ℕ)) ∧
        FirstPairedColumnSector r p.circle) →
      let X := 1+∑ i, (ts i).cost
      F.card ≤ K*X^(5+t+r)*(16^3*X^9)^l*capacity ts := by
  obtain ⟨A,ha⟩ := shifted_extensions t
  obtain ⟨B,hb⟩ := first_paired_column_sector_count r
  refine ⟨A*B,?_⟩
  intro l f w F ts hF X
  have hc := hb ts (F.image TraceOverlapPattern.circle) (by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    exact (hF p hp).2)
  apply ((ha l w F (fun p hp => (hF p hp).1)).trans (Nat.mul_le_mul_left _ hc)).trans_eq
  change A*X^(5+t)*(16^3*X^9)^l*(B*X^r*capacity ts) = _
  rw [pow_add X (5+t) r]
  ring

open private geom from roadmap.critical_first_ordered_columns
open private scheduled_cost from roadmap.critical_first_circle_window

private theorem tier_price (t r : ℕ) :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (d : ℕ) (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      let ts := fun i => (w i).val
      let X := 1+∑ i, ((ts i).cost:ℝ)
      (2:ℝ)^80/d * X^9 ≤ 1/2 →
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ t ≤ gap ts p ∧ FirstPairedColumnSector r p.circle) →
      (∑ p ∈ F, firstExcessMatchingWeight d ts p) ≤
        K*((2:ℝ)^68/d)^t*X^(5+t+r)*capacity ts := by
  obtain ⟨A,ha⟩ := tier_card t r
  refine ⟨2*A,?_⟩
  intro f d w F ts X hx hF
  let q := (2:ℝ)^68/d
  let excess := fun p => gap ts p-t
  let S := F.image excess
  let G (l : ℕ) := F.filter fun p => excess p=l
  let M := (A:ℝ)*q^t*X^(5+t+r)*(capacity ts:ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hratio : q*(16^3*X^9) ≤ 1/2 := by
    apply le_trans _ hx
    dsimp only [q]; rw [show (2:ℝ)^80=2^68*16^3 by norm_num]
    exact le_of_eq (by ring)
  have each (l : ℕ) : (∑ p ∈ G l, firstExcessMatchingWeight d ts p) ≤ M*(1/2:ℝ)^l := by
    have gapEq (p) (hp : p ∈ G l) : gap ts p = t+l := by
      obtain ⟨hf,he⟩ := Finset.mem_filter.mp hp
      have := (hF p hf).2.1
      change gap ts p-t=l at he
      omega
    have hc := ha l w (G l) (fun p hp => ⟨⟨(hF p (Finset.mem_filter.mp hp).1).1,by have := gapEq p hp; dsimp [gap,ts] at this; omega⟩,
      (hF p (Finset.mem_filter.mp hp).1).2.2⟩)
    have hr : ((G l).card:ℝ) ≤ A*X^(5+t+r)*(16^3*X^9)^l*(capacity ts:ℝ) := by dsimp only [X,ts]; exact_mod_cast hc
    calc _ = ∑ _ ∈ G l, q^(t+l) := Finset.sum_congr rfl fun p hp => congrArg (q^·) (gapEq p hp)
         _ = ((G l).card:ℝ)*q^(t+l) := by simp
         _ ≤ (A*X^(5+t+r)*(16^3*X^9)^l*(capacity ts:ℝ))*q^(t+l) :=
           mul_le_mul_of_nonneg_right hr (pow_nonneg hq _)
         _ = M*(q*(16^3*X^9))^l := by dsimp only [M]; rw [pow_add,mul_pow]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by dsimp [M]; positivity)
  have tally := Finset.sum_fiberwise_of_maps_to (s:=F) (t:=S) (g:=excess)
    (fun p hp => Finset.mem_image_of_mem _ hp) (firstExcessMatchingWeight d ts)
  rw [←tally]
  calc _ ≤ ∑ l ∈ S, M*(1/2:ℝ)^l := Finset.sum_le_sum fun l _ => each l
       _ ≤ M*2 := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geom S) (by dsimp [M]; positivity)
       _ = _ := by dsimp only [M,q]; push_cast; ring

private theorem calibrated_tier_cost {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (t r J : ℕ) (hκ : 9*exponent ε < 1) (hp : 0 < 4-p)
    (hr : (5+(t:ℝ)+r)*exponent ε < 4-p+t) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ w : Pos → f.support,
      let ts := fun i => (w i).val
      ∀ F : Finset (TraceOverlapPattern (Shapes ts)),
        (∀ a ∈ F, Nonempty (OverlapWickWitness a) ∧ t ≤ gap ts a ∧ FirstPairedColumnSector r a.circle) →
        (∑ a ∈ F, firstExcessMatchingWeight d ts a) ≤
          ((⌊(d:ℝ)^(4-p)⌋₊:ℝ)/(J+1))*(capacity ts:ℝ) := by
  obtain ⟨K,hK⟩ := tier_price t r
  obtain ⟨A,hA,hc⟩ := scheduled_cost (5+t+r) hε hu fam
  obtain ⟨B,_,hbr⟩ := calibrated_first_excess_circle_ratio hε hu fam
  let C := K*((2:ℝ)^68)^t*A
  let α := (5+(t:ℝ)+r)*exponent ε-t
  have hr' : α < 4-p := by dsimp [α]; linarith only [hr]
  have hsm := ((tendsto_rpow_atTop (sub_pos.mpr hκ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (8*B)
  have habs := absorb_rpow_constant (p:= -α) (q:= -(4-p)) (by linarith only [hr']) (2*((J:ℝ)+1)*C)
  have hlarge := ((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [hc,hbr,hsm,habs,hlarge,eventually_gt_atTop (0:ℕ)] with d hc hbr hsm habs hlarge hd f₀ f hf w ts F hF
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let X := 1+∑ i, ((ts i).cost:ℝ)
  have hts (i) : ts i ∈ f₀.support := hf (w i).property
  have hcost := hc ts hts
  change X^(5+t+r) ≤ A*(d:ℝ)^((↑(5+t+r:ℕ):ℝ)*exponent ε) at hcost
  have hratio := hbr ts hts
  change (2:ℝ)^78/d*X^9 ≤ B*(d:ℝ)^(9*exponent ε-1) at hratio
  change 8*B ≤ (d:ℝ)^(1-9*exponent ε) at hsm
  rw [show 9*exponent ε-1 = -(1-9*exponent ε) by ring,Real.rpow_neg hd'.le,←div_eq_mul_inv] at hratio
  have hB := (div_le_iff₀ (Real.rpow_pos_of_pos hd' (1-9*exponent ε))).mpr
    (show B ≤ 1/8*(d:ℝ)^(1-9*exponent ε) by linarith only [hsm])
  have hx : (2:ℝ)^80/d*X^9 ≤ 1/2 := by
    rw [show (2:ℝ)^80=4*2^78 by norm_num,show 4*2^78/(d:ℝ)*X^9=4*(2^78/d*X^9) by ring]
    linarith only [hratio,hB]
  have hb := hK d w F hx hF
  have hpoly : K*((2:ℝ)^68/d)^t*X^(5+t+r) ≤ C*(d:ℝ)^α := by
    apply (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ K*((2:ℝ)^68/d)^t)).trans_eq
    rw [div_pow,show (d:ℝ)^α = (d:ℝ)^((5+(t:ℝ)+r)*exponent ε)/(d:ℝ)^t by
      rw [Real.rpow_sub hd',Real.rpow_natCast]]
    push_cast
    dsimp only [C]
    ring
  change 2 ≤ (d:ℝ)^(4-p) at hlarge
  simp only [neg_neg] at habs
  have hdFloor := Nat.lt_floor_add_one ((d:ℝ)^(4-p))
  have hJ : 0 < (J:ℝ)+1 := by positivity
  have hn : C*(d:ℝ)^α ≤ (⌊(d:ℝ)^(4-p)⌋₊:ℝ)/(J+1) := by
    apply (le_div_iff₀ hJ).mpr
    rw [show 2*(J+1:ℝ)*C*(d:ℝ)^α = 2*(C*(d:ℝ)^α*(J+1)) by ring] at habs
    linarith only [habs,hdFloor,hlarge]
  exact hb.trans (mul_le_mul_of_nonneg_right (hpoly.trans hn) (Nat.cast_nonneg _))

private noncomputable def tierCovered {f : DerivationTree →₀ ℝ} (J : ℕ) (ε : ℝ) (d T : ℕ) :
    FirstExcessSelector f := fun w =>
  let ts := fun i => (w i).val
  (firstUnpaidExcessPatterns ε d T w).filter (fun a =>
    FirstPairedColumnSector (firstExcessColumnAllowance (min (gap ts a) J)) a.circle)

/-- After reaching the chosen final tier J its address allowance is reused at
every higher deficit. This choice gives an explicit finite complement. -/
noncomputable def firstTieredColumnsResidual {f : DerivationTree →₀ ℝ} (J : ℕ) (ε : ℝ) (d T : ℕ) :
    FirstExcessSelector f := fun w => firstUnpaidExcessPatterns ε d T w \ tierCovered J ε d T w

private def affordable {f : DerivationTree →₀ ℝ} (J : ℕ) (p ε : ℝ) (d T : ℕ) (w : Pos → f.support) : Prop :=
  let ts := fun i => (w i).val
  (∑ a ∈ tierCovered J ε d T w, firstExcessMatchingWeight d ts a) ≤
    (⌊(d:ℝ)^(4-p)⌋₊:ℝ)*(capacity ts:ℝ)

private theorem calibrated_tier_affordable (J : ℕ) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : 9*exponent ε < 1) (hp : 0 < 4-p)
    (hr : ∀ t ≤ J, (5+(t:ℝ)+firstExcessColumnAllowance t)*exponent ε < 4-p+t) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ, ∀ w : Pos → f.support,
        affordable J p ε d T w := by
  let I := Finset.range (J+1)
  have allT := (eventually_all_finset I).mpr (fun t ht =>
    calibrated_tier_cost hε hu fam t (firstExcessColumnAllowance t) J hκ hp (hr t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))))
  filter_upwards [allT] with d hd f₀ f hf T w
  let ts := fun i => (w i).val
  let S := firstUnpaidExcessPatterns ε d T w
  let tier := fun a => min (gap ts a) J
  let V := S.filter (fun a => FirstPairedColumnSector (firstExcessColumnAllowance (tier a)) a.circle)
  let q := firstExcessMatchingWeight d ts
  let b := ⌊(d:ℝ)^(4-p)⌋₊
  have fiber := Finset.sum_fiberwise_of_maps_to (s:=V) (t:=I) (g:=tier)
    (fun a _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))) q
  have budget : ∑ a ∈ V, q a ≤ (b:ℝ)*(capacity ts:ℝ) := by
    rw [←fiber]
    calc _ ≤ ∑ _t ∈ I, ((b:ℝ)/(J+1))*(capacity ts:ℝ) := by
           apply Finset.sum_le_sum
           intro t ht
           apply hd t ht f hf w
           intro a ha
           obtain ⟨hV,he⟩ := Finset.mem_filter.mp ha
           obtain ⟨hS,hs⟩ := Finset.mem_filter.mp hV
           exact ⟨(first_unpaid_excess_middle hS).1,he ▸ min_le_left _ _,he ▸ hs⟩
         _ = _ := by
           have cancel (a b c : ℝ) (ha : 0 < a) : a*(b/a*c)=b*c := by field_simp
           simp only [I,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
           exact cancel _ _ _ (by positivity)
  exact budget

private theorem removal_of_affordable {f : DerivationTree →₀ ℝ} (J : ℕ) (p ε : ℝ) (d T : ℕ) (w : Pos → f.support)
    (budget : affordable J p ε d T w) :
    firstExcessOrbitMass d w (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊ w) ≤
      firstExcessOrbitMass d w (firstTieredColumnsResidual J ε d T w) := by
  let S := firstUnpaidExcessPatterns ε d T w
  let V := tierCovered J ε d T w
  let ts := fun i => (w i).val
  let b := ⌊(d:ℝ)^(4-p)⌋₊
  have hV : V ⊆ S := Finset.filter_subset _ _
  have tot := Finset.sum_sdiff hV (f:=fun a => ((2:ℝ)^66/d)^(gap ts a))
  change firstExcessOrbitMass d w (S \ V) + firstExcessOrbitMass d w V = firstExcessOrbitMass d w S at tot
  exact (firstExcessOrbitResidual_mass_le ε d T b w V hV budget).trans_eq (sub_eq_of_eq_add tot.symm)

/-- The column test can discard the whole tiered matching family
simultaneously. The five powers used in the final transfer are unchanged. -/
theorem calibrated_first_tiered_matching_columns (J : ℕ) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : 9*exponent ε < 1) (hp : 0 < 4-p)
    (hr : ∀ t ≤ J, (5+(t:ℝ)+firstExcessColumnAllowance t)*exponent ε < 4-p+t) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ,
      firstSelectedExcessCount d f (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊) ≤
        A*(d:ℝ)^(5*exponent ε)*firstSelectedExcessCircleCount d f (firstTieredColumnsResidual J ε d T) := by
  obtain ⟨A,hA,ht⟩ := calibrated_first_excess_root_pair_circle_transfer hε hu fam
  refine ⟨A,hA,?_⟩
  filter_upwards [calibrated_tier_affordable J hε hu fam hκ hp hr,ht] with d rem ht f₀ f hf T
  apply le_trans _ (ht f hf _ (fun w a ha => (first_unpaid_excess_middle (Finset.sdiff_subset ha)).1))
  unfold firstSelectedExcessCount
  apply Finset.sum_le_sum
  intro w _
  exact mul_le_mul_of_nonneg_left (removal_of_affordable J p ε d T w (rem f hf T w)) (by positivity)

private noncomputable def feasibleTiers {f : DerivationTree →₀ ℝ} (p ε : ℝ) (d T : ℕ) (w : Pos → f.support) :=
  (Finset.range (d+1)).filter (fun J => affordable J p ε d T w)

/-- The maximum affordable final tier in a finite search on one supported word. -/
noncomputable def firstAffordableColumnTier {f : DerivationTree →₀ ℝ} (p ε : ℝ) (d T : ℕ) (w : Pos → f.support) : ℕ :=
  (feasibleTiers p ε d T w).sup id

/-- Explicit residual using the maximum affordable geometric removal on
each word. Every test in the search is the ordinary matching cost of a
specified finite subset of bare column patterns. -/
noncomputable def firstAdaptiveColumnsResidual {f : DerivationTree →₀ ℝ} (p ε : ℝ) (d T : ℕ) :
    FirstExcessSelector f := fun w =>
  firstTieredColumnsResidual (firstAffordableColumnTier p ε d T w) ε d T w

private theorem adaptive_feasible {f : DerivationTree →₀ ℝ} (p ε : ℝ) (d T : ℕ) (w : Pos → f.support)
    (h : affordable 0 p ε d T w) : affordable (firstAffordableColumnTier p ε d T w) p ε d T w := by
  let I := feasibleTiers p ε d T w
  have nonemp : I.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),h⟩⟩
  obtain ⟨x,hx,he⟩ := Finset.sup_mem_of_nonempty (f:=id) nonemp
  change affordable (I.sup id) p ε d T w
  rw [←he]
  exact (Finset.mem_filter.mp hx).2

private noncomputable abbrev powTarget : ℝ := 201/100
private noncomputable abbrev slack := sevenFourthsMomentSlack powTarget

/-- The last paid tier tends to infinity uniformly over all supported words
and all caps of either calibrated sample. -/
theorem calibrated_first_affordable_tier_grows {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) (J : ℕ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (w : Pos → f.support),
        J ≤ firstAffordableColumnTier powTarget slack d T w := by
  have hκ := first_root_row_excess_powers_at_201_100.2.2
  filter_upwards [calibrated_tier_affordable J hε hu fam hκ (by norm_num : 0 < 4-powTarget)
    (fun t _ => (first_excess_column_allowance_iff t _).mp le_rfl),eventually_ge_atTop J] with d hd hJ f₀ f hf T w
  exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hJ),hd f hf T w⟩ :
    J ∈ feasibleTiers powTarget slack d T w)

/-- In each fixed range of deficits the adaptive residual eventually excludes
every eligible relation at the full address allowance for its own deficit. -/
theorem calibrated_first_adaptive_columns_exclude {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) (J : ℕ) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (w : Pos → f.support),
      let ts := fun i => (w i).val
      ∀ a : TraceOverlapPattern (Shapes ts), gap ts a ≤ J →
        FirstPairedColumnSector (firstExcessColumnAllowance (gap ts a)) a.circle →
        a ∉ firstAdaptiveColumnsResidual powTarget slack d T w := by
  filter_upwards [calibrated_first_affordable_tier_grows hε hu fam J] with d hd f₀ f hf T w ts a ha hs
  intro hbad
  obtain ⟨hS,hout⟩ := Finset.mem_sdiff.mp hbad
  apply hout (Finset.mem_filter.mpr ⟨hS,?_⟩)
  change FirstPairedColumnSector (firstExcessColumnAllowance (min (gap ts a) (firstAffordableColumnTier powTarget slack d T w))) a.circle
  rwa [min_eq_left (ha.trans (hd f hf T w))]

/-- The adaptive residual has the same five-power row extension transfer
as the fixed-tier residual. -/
theorem calibrated_first_adaptive_matching_columns {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ,
      firstSelectedExcessCount d f (firstExcessOrbitResidual slack d T ⌊(d:ℝ)^(4-powTarget)⌋₊) ≤
        A*(d:ℝ)^(5*exponent slack)*firstSelectedExcessCircleCount d f (firstAdaptiveColumnsResidual powTarget slack d T) := by
  obtain ⟨A,hA,ht⟩ := calibrated_first_excess_root_pair_circle_transfer hε hu fam
  have hκ := first_root_row_excess_powers_at_201_100.2.2
  refine ⟨A,hA,?_⟩
  filter_upwards [calibrated_tier_affordable 0 hε hu fam hκ (by norm_num : 0 < 4-powTarget)
    (fun t _ => (first_excess_column_allowance_iff t _).mp le_rfl),ht] with d rem ht f₀ f hf T
  apply le_trans _ (ht f hf _ (fun w a ha => (first_unpaid_excess_middle (Finset.sdiff_subset ha)).1))
  unfold firstSelectedExcessCount
  apply Finset.sum_le_sum
  intro w _
  exact mul_le_mul_of_nonneg_left (removal_of_affordable _ _ _ _ _ w (adaptive_feasible _ _ _ _ w (rem f hf T w))) (by positivity)

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph Quantitative ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window

/-- The positive-excess column test can be taken on the adaptive complement,
with the same d^(7547/4800) allowance. -/
abbrev AdaptiveMatchingHorizontalEstimates :=
  CappedActivationCircleEstimatesWithRowCost 5 (fun {_} => firstAdaptiveColumnsResidual (201/100))
    (3-(201/100:ℝ)) (201/100)

theorem seven_fourths_of_adaptive_matching_and_short_cells
    (circles : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) AdaptiveMatchingHorizontalEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (cells : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (VerticalPolynomial.ShortCellPower (1/5))) :
    CriticalWindow (1/4) := by
  have hp : 2 < (201/100:ℝ) := by norm_num
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < sevenFourthsMomentSlack (201/100) := by linarith
  have hu : sevenFourthsMomentSlack (201/100) < 1/2 := by linarith
  refine seven_fourths_of_joint_circle_estimates hp ?_ base ?_
  · intro m c fam
    exact first_kernel_of_selected_circles_with_row_cost 5 _ hτ hu (calibrated_first_adaptive_matching_columns hτ hu fam) (circles fam)
  · intro m c fam
    exact VerticalPolynomial.reference_pairing_of_native_path hτ hu hhi.le (by norm_num) fam
      (VerticalPolynomial.native_path_of_short_cell_power hτ hu hhi.le (by norm_num) fam (cells fam))

end EllipsoidFitting.Roadmap
