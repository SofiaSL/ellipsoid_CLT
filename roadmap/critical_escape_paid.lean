import roadmap.critical_unpaid_operator
import roadmap.critical_escape_paid_bounds
import roadmap.critical_window_construction

/-! # Fourth-trace contributions to calibrated horizontal escape

In a four-copy trace, every nonzero signed summand loses at least two
dimensions. The portion satisfying the weaker one-dimension payment
condition tends to zero even after summing fourth roots over all escape
levels. The remaining signed quantity is the original `residualTraceSum`.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision.PaidEscape
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof CorePhysical
  HorizontalJoin ActualMixedCollision HorizontalChainMoments CostConstrainedWords
open private word_diagram_count cost_word_count from graph.polynomial.collision.large_deficit
open private label_bound from roadmap.critical_horizontal_short_first
open private deficit_of_nonzero from roadmap.critical_minimum_deficit

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private theorem raw_fiber (f : DerivationTree →₀ ℝ) {d m k : ℕ} (hd : 0< d)
    (hm : (m:ℝ)/(d:ℝ)^2≤1) (hc : ∀ t∈f.support, |f t|≤5^t.cost) (R : ℕ) :
    (∑ X : SupportedOriginalWickInput f k, if wordCost X=R ∧ 2≤ dimensionDeficit X.trees X.pattern
      then supportedOriginalWickWeight d m X else 0) ≤ costBound R/d := by
  classical
  let U := Finset.univ.filter (fun w : Fin k → f.support => ∑ i, (w i).val.cost=R)
  let B : ℝ := 240+4*(R:ℝ)
  have hB : (240:ℝ)≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α:=ℝ) R]
  have hn : U.card≤48^R := (family_card_le_of_total_cost U (fun w i => (w i).val)
    (fun w z h => funext fun i => Subtype.ext (congrFun h i)) R
    (fun w hw => (Finset.mem_filter.mp hw).2.le)).trans cost_word_count
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ w : Fin k → f.support, if w∈U then B^(8*R)*((5:ℝ)^R/(d:ℝ)) else 0 := by
      apply Finset.sum_le_sum
      intro w _
      let ts := fun i => (w i).val
      by_cases hw : w∈U
      · rw [ite_eq_left hw]
        have hR : ∑ i, (ts i).cost=R := (Finset.mem_filter.mp hw).2
        have hN := word_diagram_count ts
        rw [hR] at hN
        have hbc : ((4*R+1 : ℕ) : ℝ)≤ B := by dsimp [B]; push_cast; linarith
        have hN' : (Nat.card (PatternWickWitness (Shapes ts)) : ℝ) ≤ B^(8*R) :=
          (show (Nat.card (PatternWickWitness (Shapes ts)) : ℝ)≤((4*R+1 : ℕ) : ℝ)^(8*R) by exact_mod_cast hN).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hbc _)
        have hcoef : (∏ i, |f (ts i)|) ≤ (5:ℝ)^R :=
          (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hc _ (w i).property)).trans_eq
            (by rw [Finset.prod_pow_eq_pow_sum,hR])
        calc _ ≤ ∑ _Y : PatternWickWitness (Shapes ts), (5:ℝ)^R/(d:ℝ) := by
               apply Finset.sum_le_sum
               intro Y _
               split_ifs with hy
               · have hz := label_bound (q:=2) hd hm ts Y.1 Y.2 hy.2
                 have hz' : actualWickLabelFactor ts d m Y.1≤(d:ℝ)⁻¹ := by
                   simpa only [Nat.cast_ofNat,show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one] using hz
                 change (∏ i, |f (ts i)|)*actualWickLabelFactor ts d m Y.1≤_
                 simpa only [div_eq_mul_inv] using mul_le_mul hcoef hz' (actualWickLabelFactor_nonneg ..) (by positivity)
               · positivity
             _ ≤ _ := by
               rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
               exact mul_le_mul_of_nonneg_right hN' (by positivity)
      · have hR : ¬ ∑ i, (w i).val.cost=R := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hw,wordCost,SupportedOriginalWickInput.trees,hR]
    _ = (U.card:ℝ)*(B^(8*R)*((5:ℝ)^R/(d:ℝ))) := by classical simp
    _ ≤ (48:ℝ)^R*(B^(8*R)*((5:ℝ)^R/(d:ℝ))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ = (240:ℝ)^R*B^(8*R)/d := by rw [show (240:ℝ)=48*5 by norm_num,mul_pow]; ring
    _ ≤ _ := by
      unfold costBound
      change _≤ B^(9*R)/d
      rw [show 9*R=R+8*R by omega,pow_add]
      gcongr

private theorem one_sector (f : DerivationTree →₀ ℝ) {d m n : ℕ} (hd : 0< d)
    (hm : (m:ℝ)/(d:ℝ)^2≤1) (hc : ∀ t∈f.support, |f t|≤5^t.cost) (C : Fin (2*2) → Bool) :
    (∑ X : SupportedOriginalWickInput f (2*2*(n+2)), if PaidAtOrder d 1 X
      then |signedCollisionTerm d m C X| else 0) ≤ ((2/3:ℝ)^(n+1))^4*envelope d := by
  classical
  let I := SupportedOriginalWickInput f (2*2*(n+2))
  let S := Finset.univ.image (fun X : I => wordCost X)
  let p (R : ℕ) := ∑ X : I, if wordCost X=R ∧ PaidAtOrder d 1 X then |signedCollisionTerm d m C X| else 0
  have hfib : (∑ R∈S,p R) = ∑ X : I, if PaidAtOrder d 1 X then |signedCollisionTerm d m C X| else 0 := by
    unfold p
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    have hx : wordCost X∈S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    by_cases hp : PaidAtOrder d 1 X <;> simp [hp,hx]
  rw [←hfib]
  apply sum_cost_fibers
  intro R hR
  obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp hR
  have hlen : 4*(n+1)≤ wordCost X := by
    apply (show 4*(n+1)≤2*2*(n+2) by omega).trans
    calc _ = ∑ _ : Fin (2*2*(n+2)),1 := by simp
         _ ≤ _ := Finset.sum_le_sum (fun i _ => DerivationTree.cost_pos (X.trees i))
  refine ⟨hlen,?_,?_⟩
  · have hpaid := paidCostFiberBound f d m (2*2*(n+2)) 1 (wordCost X) hd hm hc
    norm_num at hpaid
    apply le_trans _ hpaid
    unfold p paidCostFiber
    apply Finset.sum_le_sum
    intro x _
    split_ifs <;> first | exact signedCollisionTerm_abs_le f C x | rfl
  · apply le_trans _ (raw_fiber (k:=2*2*(n+2)) f hd hm hc (wordCost X))
    apply Finset.sum_le_sum
    intro x _
    have hn : 0 ≤ supportedOriginalWickWeight d m x :=
      mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (actualWickLabelFactor_nonneg ..)
    by_cases hx : signedCollisionTerm d m C x=0
    · simp [hx]; split <;> first | exact hn | positivity
    · have hz : (2:ℤ)≤ dimensionDeficit x.trees x.pattern := by exact_mod_cast deficit_of_nonzero hd f C x hx
      by_cases h : wordCost x=wordCost X <;> by_cases hp : PaidAtOrder d 1 x <;> simp [h,hp,hz]
      all_goals first | exact signedCollisionTerm_abs_le f C x | exact hn

/-- At every horizontal location the fourth trace differs from the signed,
large-cost residual by a geometric factor times one scalar tending to zero.
The estimate is uniform over the tree support, coefficients, and row count
under the displayed envelope and aspect bound. -/
theorem trace_sub_residual {d m n : ℕ} (hd : 0< d) (hm : (m:ℝ)/(d:ℝ)^2≤1)
    (f : DerivationTree →₀ ℝ) (hc : ∀ t∈f.support, |f t|≤5^t.cost) :
    |(∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f (n+1) v
      ((A*A.transpose)^2).trace ∂gaussianSample d m) - residualTraceSum f d m n 1| ≤
      16*((2/3:ℝ)^(n+1))^4*envelope d := by
  classical
  rw [trace_eq_signed_terms f n (by decide : 0<2),residualTraceSum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g:=fun _ => ((2/3:ℝ)^(n+1))^4*envelope d) (fun C _ => ?_)).trans_eq
  · simp; ring
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun X _ => ?_)).trans (one_sector f hd hm hc C)
  by_cases hp : PaidAtOrder d 1 X
  · simp [hp]
  · by_cases hz : signedCollisionTerm d m C X=0
    · simp [hp,hz]
    · have hh := deficit_of_nonzero hd f C X hz
      have hcost := replicatedCostBudget_lt_of_unpaid X hd (by omega) hp
      rw [ite_eq_left ⟨hp,hcost⟩,ite_eq_right hp,sub_self,abs_zero]

private noncomputable def radius (d : ℕ) : ℝ := 2*Real.sqrt (Real.sqrt (envelope d))+1/d

private theorem radius_positive {d : ℕ} (hd : 0< d) : 0< radius d := by
  have : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  unfold radius
  positivity

private theorem radius_tendsto : Tendsto radius atTop (𝓝 0) := by
  change Tendsto (fun d : ℕ => 2*Real.sqrt (Real.sqrt (envelope d))+1/d) atTop (𝓝 0)
  simpa only [Real.sqrt_zero,mul_zero,zero_add] using
    ((envelope_tendsto_zero.sqrt.sqrt.const_mul 2).add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)))

private theorem radius_four (d : ℕ) : 16*envelope d≤(radius d)^4 := by
  have he : (2*Real.sqrt (Real.sqrt (envelope d)))^4=16*envelope d := by
    rw [mul_pow,show (Real.sqrt (Real.sqrt (envelope d)))^4=((Real.sqrt (Real.sqrt (envelope d)))^2)^2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (envelope_nonneg d)]
    norm_num
  rw [←he]
  exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity : 0≤1/(d:ℝ))) _

private theorem trace_integrable {d m n : ℕ} (f : DerivationTree →₀ ℝ) :
    Integrable (fun v : Fin m → Fin d → ℝ => let A := randomCollisionPart f (n+1) v
      ((A*A.transpose)^2).trace) (gaussianSample d m) := by
  have hp (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => randomCollisionPart f (n+1) v i j) := by
    have h := (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f false i j).add
      (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f true i j)
    simpa only [randomCollisionPart,Matrix.add_apply,randomCollisionLevel,Bool.false_eq_true,ite_false,ite_true] using h
  apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact IsPolyFn.sum _ fun k _ => (hp i k).mul (hp j k)

/-- The fourth root of the unpaid signed trace may be budgeted separately at
each location. The sum of the original collision norms then converges to zero
in probability, for arbitrary horizontal horizons and finite supports. -/
theorem escape_of_trace_budgets (m J : ℕ → ℕ) (A : (d : ℕ) → ℕ → (Fin (m d) → Fin d → ℝ) → Mat d)
    (D : ℕ → ℕ → ℝ)
    (hnative : ∀ᶠ d : ℕ in atTop, ∀ s∈Finset.Ico 2 (J d),
      let Z := fun v => ((A d s v*(A d s v).transpose)^2).trace
      Integrable Z (gaussianSample d (m d)) ∧
        |(∫ v,Z v ∂gaussianSample d (m d))-D d s|≤16*((2/3:ℝ)^s)^4*envelope d)
    (b : ℕ → ℕ → ℝ) (hres : ∀ᶠ d : ℕ in atTop, ∀ s∈Finset.Ico 2 (J d),
      0≤ b d s ∧ D d s≤(b d s)^4)
    (hsum : Tendsto (fun d => ∑ s∈Finset.Ico 2 (J d),b d s) atTop (𝓝 0)) {r : ℝ} (hr : 0< r) :
    Tendsto (fun d => gaussianSample d (m d) {v | r < ∑ s∈Finset.Ico 2 (J d), ‖A d s v‖})
      atTop (𝓝 0) := by
  let T (d : ℕ) := (∑ s∈Finset.Ico 2 (J d), b d s)+3*radius d
  have hT : Tendsto T atTop (𝓝 0) := by simpa [T] using hsum.add (radius_tendsto.const_mul 3)
  have h2T : Tendsto (fun d => 2*T d) atTop (𝓝 0) := by simpa using hT.const_mul 2
  have hlim := ENNReal.tendsto_ofReal ((h2T.div_const r))
  simp only [zero_div,ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ => zero_le) _
  filter_upwards [eventually_gt_atTop (0:ℕ),hnative,hres,h2T.eventually_le_const hr] with d hd hn hb hTr
  let I := Finset.Ico 2 (J d)
  let B (s : ℕ) := b d s+(2/3:ℝ)^s*radius d
  let L := A d
  let Z (s : ℕ) (v : Fin (m d) → Fin d → ℝ) := ((L s v*(L s v).transpose)^2).trace
  have hrad := radius_positive hd
  have hbudget : ∑ s∈I,B s≤ T d := by
    simp only [B,T,Finset.sum_add_distrib,←Finset.sum_mul]
    gcongr
    have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)).sum_le_tsum I (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)] at h
    norm_num at h
    exact h
  apply (tail_of_fourth_budgets (gaussianSample d (m d)) I (fun s v => ‖L s v‖) Z B hr
    (fun s hs => add_pos_of_nonneg_of_pos (hb s hs).1 (mul_pos (by positivity) hrad))
    ((mul_le_mul_of_nonneg_left hbudget (by norm_num)).trans hTr) (fun s _ v =>
      ⟨norm_nonneg _,norm_four_mul_le_trace_mul_transpose (L s v) (by decide : 0<1)⟩) ?_ ?_).trans
  · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget (by norm_num)) hr.le)
  · exact fun s hs => (hn s hs).1
  · intro s hs
    have ht := (hn s hs).2
    have hrem := (hb s hs).2
    have he : ∫ v, Z s v ∂gaussianSample d (m d) ≤ (b d s)^4+16*((2/3:ℝ)^s)^4*envelope d := by
      change _≤_ at ht
      linarith only [(le_abs_self _).trans ht,hrem]
    apply he.trans
    have hs0 := (hb s hs).1
    let e := (2/3:ℝ)^s*radius d
    have he4 : 16*((2/3:ℝ)^s)^4*envelope d≤ e^4 := by
      rw [show 16*((2/3:ℝ)^s)^4*envelope d=((2/3:ℝ)^s)^4*(16*envelope d) by ring]
      exact (mul_le_mul_of_nonneg_left (radius_four d) (by positivity)).trans_eq (mul_pow _ _ _).symm
    apply (add_le_add_right he4 _).trans
    have he0 : 0≤ e := mul_nonneg (by positivity) hrad.le
    change (b d s)^4+e^4≤(b d s+e)^4
    nlinarith only [mul_nonneg (pow_nonneg hs0 3) he0,
      mul_nonneg (sq_nonneg (b d s)) (sq_nonneg e),mul_nonneg hs0 (pow_nonneg he0 3)]

/-- The unpaid trace may be as large as the square of the full horizon
at every location. The estimate still suffices whenever the sixth power
of the horizon is little-o of the dimension. -/
theorem escape_of_quadratic_trace (m J : ℕ → ℕ) (A : (d : ℕ) → ℕ → (Fin (m d) → Fin d → ℝ) → Mat d)
    (D : ℕ → ℕ → ℝ)
    (hnative : ∀ᶠ d : ℕ in atTop, ∀ s∈Finset.Ico 2 (J d),
      let Z := fun v => ((A d s v*(A d s v).transpose)^2).trace
      Integrable Z (gaussianSample d (m d)) ∧
        |(∫ v,Z v ∂gaussianSample d (m d))-D d s|≤16*((2/3:ℝ)^s)^4*envelope d)
    (hJ : Tendsto (fun d : ℕ => (J d:ℝ)^6/d) atTop (𝓝 0)) {C : ℝ} (hC : 0≤ C)
    (hres : ∀ᶠ d : ℕ in atTop, ∀ s∈Finset.Ico 2 (J d), D d s ≤ C*(J d:ℝ)^2/d)
    {r : ℝ} (hr : 0< r) :
    Tendsto (fun d => gaussianSample d (m d) {v | r < ∑ s∈Finset.Ico 2 (J d), ‖A d s v‖})
      atTop (𝓝 0) := by
  let t (d : ℕ) := Real.sqrt (Real.sqrt (C*(J d:ℝ)^2/d))
  have ht0 (d : ℕ) : 0≤ t d := Real.sqrt_nonneg _
  have ht4 (d : ℕ) : (t d)^4=C*(J d:ℝ)^2/d := by
    rw [show (t d)^4=((t d)^2)^2 by ring, show (t d)^2=Real.sqrt (C*(J d:ℝ)^2/d) from Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (by positivity)
  apply escape_of_trace_budgets m J A D hnative (fun d _ => t d) _ _ hr
  · exact hres.mono (fun d h s hs => ⟨ht0 d,(h s hs).trans (ht4 d).symm.le⟩)
  · have hlim := ((hJ.const_mul C).sqrt).sqrt
    simp only [mul_zero,Real.sqrt_zero] at hlim
    apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg (fun _ _ => ht0 d)) _ hlim
    filter_upwards with d
    have hpow : ((J d:ℝ)*t d)^4=C*((J d:ℝ)^6/d) := by rw [mul_pow,ht4]; ring
    rw [←hpow,show ((J d:ℝ)*t d)^4=(((J d:ℝ)*t d)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (ht0 d))]
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le (J d) 2)) (ht0 d)

private theorem uncut_native (m J : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ)
    (hinputs : ∀ᶠ d : ℕ in atTop, (m d:ℝ)/(d:ℝ)^2≤1 ∧ ∀ t∈(f d).support, |f d t|≤5^t.cost) :
    ∀ᶠ d : ℕ in atTop, ∀ s∈Finset.Ico 2 (J d),
      let A := randomCollisionPart (m:=m d) (d:=d) (f d) s
      let Z := fun v => ((A v*(A v).transpose)^2).trace
      Integrable Z (gaussianSample d (m d)) ∧
        |(∫ v,Z v ∂gaussianSample d (m d))-residualTraceSum (f d) d (m d) (s-1) 1|≤
          16*((2/3:ℝ)^s)^4*envelope d := by
  filter_upwards [eventually_gt_atTop (0:ℕ),hinputs] with d hd ⟨hm,hc⟩ s hs
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Ico.mp hs).1; omega : s≠0)
  exact ⟨trace_integrable _,trace_sub_residual hd hm _ hc⟩

/-- The signed unpaid trace can be budgeted independently at each location. -/
theorem escape_of_residual_budgets (m J : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ)
    (hinputs : ∀ᶠ d : ℕ in atTop, (m d:ℝ)/(d:ℝ)^2≤1 ∧ ∀ t∈(f d).support, |f d t|≤5^t.cost)
    (b : ℕ → ℕ → ℝ) (hres : ∀ᶠ d : ℕ in atTop, ∀ s∈Finset.Ico 2 (J d),
      0≤ b d s ∧ residualTraceSum (f d) d (m d) (s-1) 1≤(b d s)^4)
    (hsum : Tendsto (fun d => ∑ s∈Finset.Ico 2 (J d),b d s) atTop (𝓝 0)) {r : ℝ} (hr : 0< r) :
    Tendsto (fun d => gaussianSample d (m d) {v | r < ∑ s∈Finset.Ico 2 (J d), ‖randomCollisionPart (f d) s v‖})
      atTop (𝓝 0) :=
  escape_of_trace_budgets m J _ _ (uncut_native m J f hinputs) b hres hsum hr

/-- A uniform residual bound of order horizon squared over dimension suffices. -/
theorem escape_of_quadratic_residual (m J : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ)
    (hinputs : ∀ᶠ d : ℕ in atTop, (m d:ℝ)/(d:ℝ)^2≤1 ∧ ∀ t∈(f d).support, |f d t|≤5^t.cost)
    (hJ : Tendsto (fun d : ℕ => (J d:ℝ)^6/d) atTop (𝓝 0)) {C : ℝ} (hC : 0≤ C)
    (hres : ∀ᶠ d : ℕ in atTop, ∀ s∈Finset.Ico 2 (J d), residualTraceSum (f d) d (m d) (s-1) 1 ≤ C*(J d:ℝ)^2/d)
    {r : ℝ} (hr : 0< r) :
    Tendsto (fun d => gaussianSample d (m d) {v | r < ∑ s∈Finset.Ico 2 (J d), ‖randomCollisionPart (f d) s v‖})
      atTop (𝓝 0) :=
  escape_of_quadratic_trace m J _ _ (uncut_native m J f hinputs) hJ hC hres hr

end EllipsoidFitting.Roadmap.ShortCollision.PaidEscape
-- Calibrated escape horizon
namespace EllipsoidFitting.Roadmap.ShortCollision.PaidEscape
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof HorizontalJoin Quantitative.polynomialWitness

/-- Keeping the dependence on ε in the escape length gives a vanishing
sixth-power ratio throughout the critical window. -/
theorem levels_sixth_div_tendsto_zero {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) :
    Tendsto (fun d : ℕ => (levels ε d:ℝ)^6/d) atTop (𝓝 0) := by
  let a := ε/6
  let H := 26*(2+8*(2:ℝ)^a/a)
  have ha : 0< a := by unfold a; positivity
  have hκ := exponent_pos hu
  have hlim := ((tendsto_rpow_neg_atTop hε).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (H^6)
  rw [mul_zero] at hlim
  apply squeeze_zero' (.of_forall fun d => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have h1 := Real.one_le_rpow hd1 ha.le
  have h2 := Real.one_le_rpow hd1 hκ.le
  have hlog : Real.log ((d:ℝ)+1) ≤ ((2:ℝ)^a/a)*(d:ℝ)^a := by
    apply (Real.log_le_rpow_div (by positivity) ha).trans
    calc _ ≤ (2*(d:ℝ))^a/a := by apply div_le_div_of_nonneg_right _ ha.le; exact Real.rpow_le_rpow (by positivity) (by linarith) ha.le
         _ = _ := by rw [Real.mul_rpow (by norm_num) hd0.le]; ring
  have hJ : (levels ε d:ℝ) ≤ H*(d:ℝ)^(exponent ε+a) := by
    apply (polynomialEscapeLength_le (degree ε) d).trans
    rw [Real.rpow_add hd0]
    have hk := (degree_bounds hu hd).2
    have hsecond : 2+8*Real.log ((d:ℝ)+1)≤(2+8*(2:ℝ)^a/a)*(d:ℝ)^a := by
      calc _ ≤ 2*(d:ℝ)^a+8*(((2:ℝ)^a/a)*(d:ℝ)^a) := by linarith only [h1,hlog]
           _ = _ := by ring
    calc _ ≤ (26*(d:ℝ)^exponent ε)*((2+8*(2:ℝ)^a/a)*(d:ℝ)^a) := by
           apply mul_le_mul <;> first | exact hsecond | positivity | linarith only [hk,h2] |
             nlinarith only [h1,hlog,show ((2:ℝ)^a/a)*(d:ℝ)^a=(2:ℝ)^a*(d:ℝ)^a/a by ring] |
             (have := Real.log_nonneg (by linarith : 1≤(d:ℝ)+1); linarith)
         _ = _ := by dsimp [H]; ring
  calc _ ≤ (H*(d:ℝ)^(exponent ε+a))^6/d := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 6) hd0.le
       _ = H^6*(d:ℝ)^(-ε) := by
         rw [mul_pow,←Real.rpow_mul_natCast hd0.le,mul_div_assoc]
         congr 1
         nth_rw 2 [←Real.rpow_one (d:ℝ)]
         rw [←Real.rpow_sub hd0]
         congr 1
         dsimp [exponent,a]
         ring

private theorem geometry_paid_inputs {slack margin : ℕ → ℝ} (P : WitnessGeometry 0 slack margin)
    (ε : ℝ) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : (m=P.sampleMinus ∧ c=P.primalCoefficients) ∨ (m=P.samplePlus ∧ c=P.dualCoefficients)) :
    ∀ᶠ d : ℕ in atTop, (m d:ℝ)/(d:ℝ)^2≤1 ∧ ∀ t∈(retainedWith ε c P.size d).support,
      |retainedWith ε c P.size d t|≤5^t.cost := by
  have hinputs : ∀ᶠ d : ℕ in atTop, (m d:ℝ)/(d:ℝ)^2≤1 ∧ ∀ i, |c d i|≤5 := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · filter_upwards [P.eventually_scalar_parameters,P.eventually_primal_coefficients] with d h hb
      have ha := h.2.1
      change 2*(P.sampleMinus d:ℝ)/(d:ℝ)^2≤1/2 at ha
      rw [mul_div_assoc] at ha
      exact ⟨by linarith only [ha],hb.2⟩
    · filter_upwards [P.eventually_scalar_parameters,P.eventually_dual_coefficients] with d h hb
      have ha := h.2.2.1.2
      change 2*(P.samplePlus d:ℝ)/(d:ℝ)^2≤3/4 at ha
      rw [mul_div_assoc] at ha
      exact ⟨by linarith only [ha],hb.2⟩
  filter_upwards [hinputs] with d ⟨hm,hc⟩
  exact ⟨hm,fun t ht => retained_coefficient_abs_le _ _ _ _ hc t ht⟩

theorem calibrated_paid_inputs {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, (m d:ℝ)/(d:ℝ)^2≤1 ∧ ∀ t∈(retainedWith ε c (witness hε hu).size d).support,
      |retainedWith ε c (witness hε hu).size d t|≤5^t.cost :=
  geometry_paid_inputs (witness hε hu).toWitnessGeometry ε fam

/-- The calibrated escape estimate follows from a uniform upper bound
on the *signed unpaid* fourth trace. Both witnesses may use any fixed
nonnegative constant, without controlling individual diagrams in that sum. -/
theorem calibrated_escape_of_quadratic_residual {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    {C : ℝ} (hC : 0≤ C) (hres : ∀ᶠ d : ℕ in atTop, ∀ s∈Finset.Ico 2 (levels ε d),
      residualTraceSum (retainedWith ε c (witness hε hu).size d) d (m d) (s-1) 1 ≤ C*(levels ε d:ℝ)^2/d)
    {r : ℝ} (hr : 0< r) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∑ s∈Finset.Ico 2 (levels ε d),
      ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ r) := by
  simpa only [GaussianSampleGood,not_le] using
    escape_of_quadratic_residual m (levels ε) (fun d => retainedWith ε c (witness hε hu).size d) (calibrated_paid_inputs hε hu fam)
      (levels_sixth_div_tendsto_zero hε hu) hC hres hr

end EllipsoidFitting.Roadmap.ShortCollision.PaidEscape
