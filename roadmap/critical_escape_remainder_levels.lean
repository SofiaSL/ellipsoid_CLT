import roadmap.critical_escape_discarded_mass

/-! # Signed escape words with many trees above the cost cutoff

Exponential tilting counts occurrences of discarded trees in a horizontal
word using their actual squared coefficient mass. The signed sums can
keep a fixed number of such occurrences at polynomially early locations,
and a length-dependent number at every location. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  VerticalTailVariance ShortCollision
open private random_eq_weighted normTail_le_one weighted_failure from roadmap.critical_remainder_first_mean

/-- Number of letters of a word belonging to the chosen part of its alphabet. -/
def markedCount {ι : Type*} {j : ℕ} (P : ι → Prop) [DecidablePred P] (w : Fin j → ι) : ℕ :=
  ∑i, if P (w i) then 1 else 0

/-- The product mass of words containing many marked letters is controlled
by their one-letter mass, without restricting the ordinary letters. -/
theorem many_marks_mass {ι : Type*} [Fintype ι] (p : ι → ℝ) (P : ι → Prop) [DecidablePred P]
    (hp : ∀i,0 ≤ p i) (hm : ∑i,p i ≤ 1) {a L : ℝ} (hL : 1 ≤ L)
    (ha : (∑i,if P i then p i else 0) ≤ a) (j q : ℕ) :
    (∑w : Fin j → ι, if q ≤ markedCount P w then ∏i,p (w i) else 0) ≤
      Real.exp ((j:ℝ)*L*a)/L^q := by
  have hL0 := zero_lt_one.trans_le hL
  let b (i : ι) : ℕ := if P i then 1 else 0
  have hchild : ∑i,p i*L^(b i) ≤ Real.exp (L*a) := by
    calc
      _ ≤ ∑i,(p i + L*(if P i then p i else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : P i <;> simp [b,h]
        nlinarith only [hp i]
      _ = (∑i,p i)+L*(∑i,if P i then p i else 0) := by rw [Finset.sum_add_distrib,←Finset.mul_sum]
      _ ≤ 1+L*a := add_le_add hm (mul_le_mul_of_nonneg_left ha hL0.le)
      _ ≤ _ := by linarith only [Real.add_one_le_exp (L*a)]
  apply (le_div_iff₀ (pow_pos hL0 _)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑w : Fin j → ι, ∏i,p (w i)*L^(b (w i)) := by
      apply Finset.sum_le_sum
      intro w _
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show q ≤ ∑i,b (w i) from h)) (Finset.prod_nonneg fun i _ => hp (w i))
      · rw [zero_mul]
        exact mul_nonneg (Finset.prod_nonneg fun i _ => hp _) (pow_nonneg hL0.le _)
    _ = (∑i,p i*L^(b i))^j := (Fintype.sum_pow (fun i => p i*L^(b i)) j).symm
    _ ≤ (Real.exp (L*a))^j := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (pow_nonneg hL0.le _)) hchild j
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; ring

private theorem cost_marked_mass {γ : ℝ} (f : DerivationTree →₀ ℝ) (T : ℕ) :
    (∑ t : f.support, if T< t.val.cost then γ^t.val.cost*(f t.val)^2 else 0) =
      orderedMass γ f - orderedMass γ (shortInput T f) := by
  let p (t : DerivationTree) := γ^t.cost*(f t)^2
  have he := Finset.sum_filter_add_sum_filter_not f.support (fun t => t.cost ≤ T) p
  rw [orderedMass_shortInput]
  change _ = ∑t∈f.support,p t - ∑t∈f.support.filter (·.cost ≤ T),p t
  rw [←he,add_sub_cancel_left,Finset.sum_filter]
  simpa only [not_le,p] using (Finset.sum_coe_sort f.support (fun t => if T < t.cost then p t else 0))

/-- Take a signed, weighted word sum over the prescribed tuples of trees. -/
noncomputable def selectedWeighted {d m j : ℕ} (f : DerivationTree →₀ ℝ)
    (P : (Fin j → f.support) → Prop) (b : FramedShape → ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑w : Fin j → f.support, (if P w then (∏i,f (w i).val)*b (FramedShape.chain (List.ofFn fun i => Cactus.encode (w i).val)) else 0) •
    (FramedShape.chain (List.ofFn fun i => Cactus.encode (w i).val)).toShape.matrix v

private theorem selected_weighted_failure {d m j : ℕ} {γ : ℝ} (hd : 0< d) (hj : 0< j) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (proper : ∀ t∈f.support,Cactus.Proper t)
    (P : (Fin j → f.support) → Prop) (b : FramedShape → ℝ) (hb : ∀z, |b z| ≤ 1) {M : ℝ}
    (hM : (∑ w : (Fin j → f.support), if P w then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤ M)
    {r : ℝ} (hr : 0< r) :
    gaussianSample d m {v | r < ‖selectedWeighted f P b v‖} ≤ ENNReal.ofReal (2*d*M/r^2) := by
  let X := selectedWeighted (d:=d) (m:=m) f P b
  let coeff := fun w : (Fin j → f.support) => if P w then (∏ i,f (w i).val)*b (FramedShape.chain (List.ofFn fun i => Cactus.encode (w i).val)) else 0
  let μ := gaussianSample d m
  have poly (i l : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => X v i l) := by
    simp only [X,selectedWeighted,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun w _ => (BipartiteShape.matrix_isPolyFn _ i l).smul _)
  have hint : Integrable (fun v => frobInner (X v) (X v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ((poly i k).pow 2).integrable
  have henergy : (∫ v,frobInner (X v) (X v) ∂μ) ≤ 2*d*M := by
    have hsum : (∫ v,frobInner (X v) (X v) ∂μ) = ∑ i,∑ k, ∫ v,(X v i k)^2 ∂μ := by
      simp only [frobInner_eq_sum,←sq]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ((poly i k).pow 2).integrable))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun k _ => ((poly i k).pow 2).integrable)
    have h := TerminalChain.arbitrary_word_second_moment hd hg hcal f proper hj coeff
    have hw (w : (Fin j → f.support)) : (coeff w)^2*(2*γ^(∑ i,(w i).val.cost)) ≤
        2*(if P w then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) := by
      dsimp only [coeff]
      split_ifs
      · let z := FramedShape.chain (List.ofFn fun i => Cactus.encode (w i).val)
        have hh := pow_le_pow_left₀ (abs_nonneg (b z)) (hb z) 2
        rw [sq_abs,one_pow] at hh
        simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow]
        change _ * (b z)^2 * _ ≤ _
        nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (∏i,f (w i).val)^2 * (2*γ^(∑i,(w i).val.cost)) by positivity),
          show (∏i,f (w i).val)^2 = ∏i,f (w i).val^2 by rw [Finset.prod_pow]]
      · simp
    have h' := h.trans (Finset.sum_le_sum fun w _ => hw w)
    rw [←Finset.mul_sum] at h'
    rw [hsum]
    simp only [X,selectedWeighted,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    have hd0 : (0:ℝ)< d := by exact_mod_cast hd
    exact ((div_le_iff₀ hd0).mp (h'.trans (mul_le_mul_of_nonneg_left hM (by norm_num)))).trans_eq (by ring)
  have hm := (hint.div_const (r^2)).measure_le_integral (Filter.Eventually.of_forall fun v =>
    div_nonneg (frobInner_self_nonneg _) (sq_nonneg _)) (s:={v | r < ‖X v‖}) (fun v hv => by
      apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      rw [one_mul]
      exact (pow_le_pow_left₀ hr.le (show r<‖X v‖ from hv).le 2).trans (ShortTrees.opNorm_sq_le_frobInner _))
  rw [integral_div] at hm
  exact hm.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right henergy (sq_nonneg _)))

private theorem selectedWeighted_partition {d m j : ℕ} (f : DerivationTree →₀ ℝ)
    (P : (Fin j → f.support) → Prop) (b : FramedShape → ℝ) (v : Fin m → Fin d → ℝ) :
    weightedHorizontalWord f b j v = selectedWeighted f P b v + selectedWeighted f (fun w => ¬ P w) b v := by
  rw [weightedHorizontalWord_eq_sum,selectedWeighted,selectedWeighted,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : P w <;> simp [h]

/-- The exact head and exact finite-label norm weight are preserved. The
word predicate is applied inside each of the three signed tail sums. -/
noncomputable def wordFilteredCollision {d m : ℕ} (f : DerivationTree →₀ ℝ) (γ : ℝ)
    (P : (j : ℕ) → (Fin j → f.support) → Prop) (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  weightedHorizontalWord f (fun _ => 1) 1 v * selectedWeighted f (P s) (fun _ => 1) v -
    selectedWeighted f (P (s+1)) (fun _ => 1) v -
    selectedWeighted f (P (s-1)) (fun z => normTailCoefficient γ f z d m) v

private theorem sub_filter_algebra {A : Type*} [Ring A] (h a b c e f g : A) :
    h*(a+b)-(c+e)-(f+g)-(h*a-c-f)=h*b-e-g := by noncomm_ring

theorem randomCollision_sub_filter {d m s : ℕ} (hd : 0 < d) (hm : 0 < m) (hs : 2 ≤ s)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (P : (j : ℕ) → (Fin j → f.support) → Prop) (v : Fin m → Fin d → ℝ) :
    randomCollisionPart f s v - wordFilteredCollision f γ P s v =
      wordFilteredCollision f γ (fun j w => ¬ P j w) s v := by
  obtain ⟨n,rfl⟩ : ∃n,s=n+2 := ⟨s-2,by omega⟩
  rw [random_eq_weighted hd hm hcal]
  simp only [wordFilteredCollision]
  rw [selectedWeighted_partition f (P (n+2)) (fun _ => 1) v,
    selectedWeighted_partition f (P (n+3)) (fun _ => 1) v,
    selectedWeighted_partition f (P (n+1)) (fun z => normTailCoefficient γ f z d m) v]
  exact sub_filter_algebra ..

private theorem finite_filter_failure {d m J : ℕ} (hd : 0 < d) (hm : d ≤ m) (hJ : J ≤ d)
    {γ : ℝ} (hg : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hM : orderedMass γ f ≤ 1) (hv : leadingVariance γ f ≤ 1)
    (P : (j : ℕ) → (Fin j → f.support) → Prop)
    (hmass : ∀j,0< j → j≤ J → (∑w : Fin j → f.support, if ¬P j w then
      ∏i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤ 1/(d:ℝ)^20) :
    gaussianSample d m {v | ¬ ∀s∈Finset.Ico 2 J, ‖randomCollisionPart f s v - wordFilteredCollision f γ P s v‖ ≤
      3/(d:ℝ)^3} ≤ ENNReal.ofReal (6/(d:ℝ)^3) := by
  let μ := gaussianSample d m
  let g : FramedShape → ℝ := fun t => normTailCoefficient γ f t d m
  let H := {v : Fin m → Fin d → ℝ | (d:ℝ)^2 < ‖weightedHorizontalWord f (fun _ => 1) 1 v‖}
  let E (b : FramedShape → ℝ) (j : ℕ) := {v : Fin m → Fin d → ℝ |
    1/(d:ℝ)^5 < ‖selectedWeighted f (fun w : Fin j → f.support => ¬P j w) b v‖}
  let I := Finset.Icc 1 J
  let B (j : ℕ) := E (fun _ => 1) j ∪ E g j
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1≤ d by omega)
  have hden (k : ℕ) : 0 ≤ 2/(d:ℝ)^k := by positivity
  have hhead : μ H ≤ ENNReal.ofReal (2/(d:ℝ)^3) := by
    have h := weighted_failure hd hg hcal.le f hf (j:=1) (by decide) (fun _ => 1) (by simp)
      (r:=(d:ℝ)^2) (by positivity)
    apply h.trans (ENNReal.ofReal_le_ofReal _)
    rw [pow_one]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)).trans_eq
    field_simp
  have hsingle {b : FramedShape → ℝ} (hb : ∀z,|b z| ≤ 1) {j : ℕ} (hj : j∈I) :
      μ (E b j) ≤ ENNReal.ofReal (2/(d:ℝ)^9) := by
    have hl := Finset.mem_Icc.mp hj
    apply (selected_weighted_failure hd hl.1 hg hcal.le f hf _ b hb (by
      convert hmass j hl.1 hl.2 using 1
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : P j w <;> simp [h])
      (show 0 < 1/(d:ℝ)^5 by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq _))
    field_simp
  have hbad (j : ℕ) (hj : j∈I) : μ (B j) ≤ ENNReal.ofReal (4/(d:ℝ)^9) := by
    apply (measure_union_le _ _).trans ((add_le_add (hsingle (by simp : ∀ _ : FramedShape, |(1:ℝ)|≤1) hj)
      (hsingle (normTail_le_one hd (hd.trans_le hm) hg f hv) hj)).trans_eq _)
    rw [←ENNReal.ofReal_add (hden 9) (hden 9)]
    congr 1
    ring
  have hall : μ (⋃j∈I,B j) ≤ ENNReal.ofReal (4/(d:ℝ)^3) := by
    apply (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hbad).trans _)
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have hcard : (I.card:ℝ) ≤ d := by exact_mod_cast (show I.card≤ d by simp [I]; omega)
    calc
      _ ≤ (d:ℝ)*(4/(d:ℝ)^9) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4/(d:ℝ)^8 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hd1 (by decide : 3≤8))
  have hincl : {v | ¬∀s∈Finset.Ico 2 J, ‖randomCollisionPart f s v - wordFilteredCollision f γ P s v‖ ≤
      3/(d:ℝ)^3} ⊆ H ∪ ⋃j∈I,B j := by
    intro v hv'
    by_contra hn
    apply hv'
    intro s hs
    have hh : ‖weightedHorizontalWord f (fun _ => 1) 1 v‖ ≤ (d:ℝ)^2 := le_of_not_gt fun h => hn (Or.inl h)
    have hB j (hj : j∈I) : v ∉ B j := fun h => hn (Or.inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩))
    have hpos := Finset.mem_Ico.mp hs
    have h₁ : ‖selectedWeighted f (fun w => ¬P s w) (fun _ => 1) v‖ ≤ 1/(d:ℝ)^5 :=
      le_of_not_gt fun h => hB s (Finset.mem_Icc.mpr (by omega)) (Or.inl h)
    have h₂ : ‖selectedWeighted f (fun w => ¬P (s+1) w) (fun _ => 1) v‖ ≤ 1/(d:ℝ)^5 :=
      le_of_not_gt fun h => hB (s+1) (Finset.mem_Icc.mpr (by omega)) (Or.inl h)
    have h₃ : ‖selectedWeighted f (fun w => ¬P (s-1) w) g v‖ ≤ 1/(d:ℝ)^5 :=
      le_of_not_gt fun h => hB (s-1) (Finset.mem_Icc.mpr (by omega)) (Or.inr h)
    rw [randomCollision_sub_filter hd (hd.trans_le hm) hpos.1 hcal,wordFilteredCollision]
    have hmul := (norm_mul_le _ _).trans (mul_le_mul hh h₁ (norm_nonneg _) (by positivity))
    apply (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hmul h₂)) h₃).trans _)
    have he : (d:ℝ)^2*(1/(d:ℝ)^5)=1/(d:ℝ)^3 := by field_simp
    have hle := one_div_le_one_div_of_le (show 0 < (d:ℝ)^3 by positivity) (pow_le_pow_right₀ hd1 (by decide : 3≤5))
    linarith only [he,hle,show 3/(d:ℝ)^3=3*(1/(d:ℝ)^3) by ring]
  apply (measure_mono hincl).trans ((measure_union_le _ _).trans ((add_le_add hhead hall).trans_eq _))
  rw [←ENNReal.ofReal_add (hden 3) (by positivity)]
  congr 1
  ring

/-- Any location-dependent set of words whose omitted squared mass is at
most an inverse twentieth power may be imposed simultaneously up to the
chosen horizon on the full calibrated random collision. -/
theorem calibrated_word_filter_approximation {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (J : ℕ → ℕ) (P : (d j : ℕ) → (Fin j → (retainedWith ε c (witness hε hu).size d).support) → Prop)
    (hJ : ∀ᶠ d : ℕ in atTop,J d ≤ d)
    (hmass : ∀ᶠ d : ℕ in atTop, ∀j, 0< j → j≤ J d →
      let f := retainedWith ε c (witness hε hu).size d
      (∑w : Fin j → f.support, if ¬P d j w then
        ∏i,(aspect d (m d))^(w i).val.cost*(f (w i).val)^2 else 0) ≤ 1/(d:ℝ)^20) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∀s∈Finset.Ico 2 (J d), ‖randomCollisionPart f s v - wordFilteredCollision f (aspect d (m d)) (P d) s v‖ ≤ 3/(d:ℝ)^3) := by
  have hz : Tendsto (fun d : ℕ => ENNReal.ofReal (6*((d:ℝ)⁻¹)^3)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 3).const_mul 6
    simpa using ENNReal.tendsto_ofReal h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz (.of_forall fun _ => zero_le)
  have hcoeff : ∀ᶠ d : ℕ in atTop,c d 1=0 := by
    rcases fam with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (witness hε hu).eventually_primal_coefficients.mono fun _ h => h.1
    · exact (witness hε hu).eventually_dual_coefficients.mono fun _ h => h.1
  filter_upwards [calibrated_profile_inputs hε hu fam,hcoeff,hmass,hJ] with d ⟨hd,_,hm,hf,_,hM,_⟩ hc hmass hJ
  have hv : leadingVariance (aspect d (m d)) (retainedWith ε c (witness hε hu).size d) ≤ 1 := by
    unfold retainedWith
    rw [retained_leadingVariance_eq _ _ _ _ hc]
    exact hM
  exact (finite_filter_failure hd hm hJ (by dsimp [aspect]; positivity) (by unfold aspect; ring)
    _ hf hM hv (P d) hmass).trans_eq (by rw [div_eq_mul_inv,inv_pow])

/-- The logarithmic third cost bound on each calibrated degree grows more
slowly than any fixed positive power of the dimension. -/
theorem thirdCostBound_eventually_le_rpow {ε t : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (ht : 0 < t) :
    ∀ᶠ d : ℕ in atTop, thirdCostBound (degree ε d) ≤ (d:ℝ)^t := by
  let A : ℝ := 10^32
  have hA : 0 < A := by dsimp [A]; positivity
  have hlog := ((isLittleO_log_rpow_atTop ht).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0 < 1/(2*A) by positivity)
  have hlarge := ((tendsto_rpow_atTop ht).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2*A)
  filter_upwards [hlog,hlarge,eventually_ge_atTop (1:ℕ)] with d hl hx hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hK := (degree_bounds hu hd).2
  have hp := Real.rpow_le_rpow_of_exponent_le hd1
    (show exponent ε ≤ 1 by unfold exponent; linarith)
  rw [Real.rpow_one] at hp
  have ha : 0 < 12*(degree ε d:ℝ)+2 := by positivity
  have hD := Real.log_le_log ha (show 12*(degree ε d:ℝ)+2 ≤ 26*d by linarith)
  rw [Real.log_mul (by norm_num) hd0.ne'] at hD
  have huD := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<26)
  have hl' : Real.log d ≤ 1/(2*A)*(d:ℝ)^t := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le t)] using hl
  have hcost : thirdCostBound (degree ε d) ≤ A*(1+Real.log d) := by
    unfold thirdCostBound
    dsimp only [A]
    linarith only [hD,huD,Real.log_nonneg hd1]
  apply hcost.trans
  have hmul := mul_le_mul_of_nonneg_left hl' hA.le
  have heq : A*(1/(2*A)*(d:ℝ)^t)=(d:ℝ)^t/2 := by field_simp
  change 2*A ≤ (d:ℝ)^t at hx
  linarith only [heq,hmul,hx]

/-- On polynomially early locations, retaining fewer than a fixed number
of long letters in each tail word changes the actual operator by at most
`3/d³`, simultaneously. The head of the product may still be a long tree. -/
theorem calibrated_early_bounded_marks {ε α β : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hgap : β < 3*α) (q : ℕ) (hq : 20 < (3*α-β)*(q:ℝ)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      let T := ⌊(d:ℝ)^α⌋₊
      let P := fun (j : ℕ) (w : Fin j → f.support) =>
        markedCount (fun t : f.support => T< t.val.cost) w < q
      ∀s∈Finset.Ico 2 (min d ⌊(d:ℝ)^β⌋₊),
        ‖randomCollisionPart f s v-wordFilteredCollision f (aspect d (m d)) P s v‖ ≤ 3/(d:ℝ)^3) := by
  apply calibrated_word_filter_approximation hε hu fam (fun d => min d ⌊(d:ℝ)^β⌋₊) _
    (.of_forall fun _ => min_le_left ..)
  have hq' : 0 < (q:ℝ) := by
    by_contra! hlo
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hgap).le hlo))
      (lt_trans (by norm_num) hq)
  obtain ⟨δ,hlower,hupper⟩ := exists_between ((div_lt_iff₀ hq').mpr hq)
  have hδ : 0 < δ := (by positivity : 0 < 20/(q:ℝ)).trans hlower
  let t := 3*α-β-δ
  have ht : 0 < t := sub_pos.mpr hupper
  have hev := ((tendsto_rpow_atTop (sub_pos.mpr ((div_lt_iff₀ hq').mp hlower))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (Real.exp 1)
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_discarded_mass_inverse_cube hε hu fam,
    thirdCostBound_eventually_le_rpow hε hu ht,hev,eventually_ge_atTop (1:ℕ)] with d hF htail hthird hbig hd j _ hj
  let M := thirdCostBound (degree ε d)
  let f := retainedWith ε c (witness hε hu).size d
  let γ := aspect d (m d)
  let T := ⌊(d:ℝ)^α⌋₊
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  let P₀ := fun t : f.support => T< t.val.cost
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hg : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have hT : (d:ℝ)^α ≤ (T:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hT0 : 0 < (T:ℝ)+1 := by positivity
  have hj' : (j:ℝ) ≤ (d:ℝ)^β := (Nat.cast_le.mpr (hj.trans (min_le_right ..))).trans (Nat.floor_le (by positivity))
  have hmass : (∑t,p t) ≤ 1 :=
    (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hF.2.2.2.2.2.1
  have hmark : (∑t,if P₀ t then p t else 0) ≤ M/((T:ℝ)+1)^3 :=
    (cost_marked_mass (γ:=γ) f T).le.trans (htail T)
  have h := many_marks_mass p P₀ (fun t => by dsimp only [p]; positivity) hmass
    (Real.one_le_rpow hd1 hδ.le) hmark j q
  have htilt : (j:ℝ)*(d:ℝ)^δ*(M/((T:ℝ)+1)^3) ≤ 1 := by
    rw [←mul_div_assoc]
    apply (div_le_one (pow_pos hT0 3)).mpr
    calc
      _ ≤ ((d:ℝ)^β*(d:ℝ)^δ)*(d:ℝ)^t := mul_le_mul (mul_le_mul_of_nonneg_right hj' (by positivity))
        hthird (by dsimp [M,thirdCostBound]; positivity [Real.log_nonneg (show 1 ≤ 12*(degree ε d:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) (degree ε d)])]) (by positivity)
      _ = ((d:ℝ)^α)^3 := by
        rw [←Real.rpow_add hd0,←Real.rpow_add hd0,←Real.rpow_mul_natCast hd0.le]
        congr 1
        dsimp [t]; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hd0.le _) hT 3
  have he : Real.exp 1 ≤ (d:ℝ)^(δ*(q:ℝ)-20) := hbig
  have hbound : Real.exp ((j:ℝ)*(d:ℝ)^δ*(M/((T:ℝ)+1)^3))/((d:ℝ)^δ)^q ≤ 1/(d:ℝ)^20 := by
    apply (div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr htilt).trans he) (by positivity)).trans_eq
    rw [Real.rpow_sub hd0,Real.rpow_mul_natCast hd0.le,show (d:ℝ)^(20:ℝ)=(d:ℝ)^20 by exact Real.rpow_natCast ..]
    field_simp
  exact (by simpa only [not_lt] using h.trans hbound)

/-- A simultaneous operator approximation compares cumulative signed
remainder budgets after subtracting the same truncated collision. -/
theorem compare_filtered_remainders {d m J : ℕ} (hd : 0< d) (hJ : J≤ d)
    (X Y Z : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (h : ∀s∈Finset.Ico 2 J, ‖X s-Y s‖ ≤ 3/(d:ℝ)^3) :
    |(∑s∈Finset.Ico 2 J, ‖X s-Z s‖) - (∑s∈Finset.Ico 2 J, ‖Y s-Z s‖)| ≤ 3/(d:ℝ)^2 := by
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (g:=fun _ => 3/(d:ℝ)^3) ?_).trans ?_)
  · intro s hs
    have hdiff : (X s-Z s)-(Y s-Z s)=X s-Y s := by abel
    exact (abs_norm_sub_norm_le (X s-Z s) (Y s-Z s)).trans ((congrArg norm hdiff).le.trans (h s hs))
  · rw [Finset.sum_const,nsmul_eq_mul]
    have hcard : ((Finset.Ico 2 J).card:ℝ)≤ d :=
      Nat.cast_le.mpr ((by simp only [Nat.card_Ico]; omega : (Finset.Ico 2 J).card≤ J).trans hJ)
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp)

/-- At every critical witness, throughout the initial polynomial range the
true cumulative remainder differs by at most `3/d²` from the remainder
whose tail words have fewer than `q` discarded trees. -/
theorem calibrated_early_signed_remainder {ε α β : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hgap : β < 3*α) (q : ℕ) (hq : 20 < (3*α-β)*(q:ℝ)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      let T := ⌊(d:ℝ)^α⌋₊
      let P := fun (j : ℕ) (w : Fin j → f.support) => markedCount (fun t : f.support => T< t.val.cost) w < q
      let I := Finset.Ico 2 (min d ⌊(d:ℝ)^β⌋₊)
      let short := fun s => randomCollisionPart (shortInput T f) s v
      |(∑s∈I, ‖randomCollisionPart f s v-short s‖) -
        (∑s∈I, ‖wordFilteredCollision f (aspect d (m d)) P s v-short s‖)| ≤ 3/(d:ℝ)^2) := by
  apply (calibrated_early_bounded_marks hε hu fam hgap q hq).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd v hv
  exact compare_filtered_remainders hd (min_le_left ..) _ _ _ hv

end EllipsoidFitting.Roadmap.ProfileEscape
