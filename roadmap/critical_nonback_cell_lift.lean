import roadmap.critical_remainder_first_mean
import roadmap.critical_nonback_geometry_deep
import roadmap.critical_fluctuation_profile
import roadmap.critical_nonback_geometry_asymmetric_count
import roadmap.critical_nonback_geometry

/-!
# Critical nonback cell lift

This module collects the following parts, each in its own section:

- `critical_nonback_moment_result`: A signed remainder at every moment order for the first collision
- `critical_nonback_moment_survivors`: A long tree in each surviving first-location pair
- `critical_nonback_pinned_fourier`: Physical Hermite coefficients for cell-disjoint collisions at the first location
- `critical_nonback_cell_codes`: Occupied cells in doubly used sample rows
- `critical_nonback_cell_split_rows`: Separating the two row labels at each shared sample
- `critical_nonback_cell_lift`: Recovering the separated pair array from the shared-row cell owners
-/

/-! ## `critical_nonback_moment_result` -/

section

/-! # A signed remainder at every moment order for the first collision

Remove polynomial-sized diagrams with short unpaired quotient cost from
the trace of the actual capped-minus-short nonbacktracking matrix. Other
counted sectors may be removed on the same sum, with additive errors. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision HorizontalJoin FirstFluctuation VerticalTailVariance
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private abbrev W (f : DerivationTree →₀ ℝ) (q : ℕ) := SupportedOriginalWickInput f (2*q*(0+2))

/-- Original signed coefficient of one Wick diagram of the first difference. -/
noncomputable def firstNonbackTerm {f : DerivationTree →₀ ℝ} {q : ℕ} (ε : ℝ) (d m : ℕ) (X : W f q) : ℝ :=
  traceWordMask (firstPairMultiplier ε d) X.trees * signedCollisionTerm d m (fun _ => false) X

theorem abs_firstNonbackTerm_le {f : DerivationTree →₀ ℝ} {q : ℕ} (ε : ℝ) (d m : ℕ) (X : W f q) :
    |firstNonbackTerm ε d m X| ≤ |signedCollisionTerm d m (fun _ => false) X| := by
  rw [firstNonbackTerm,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_traceWordMask_le_one _ (abs_firstPairMultiplier_le_one ε d) _)

/-- Sum outside both the polynomial-size counted sector and any other
family S for which an absolute bound is available. -/
noncomputable def firstUnpairedRemainder (f : DerivationTree →₀ ℝ) (ε : ℝ) (d m q T L : ℕ)
    (S : Finset (W f q)) : ℝ :=
  ∑ X : W f q, if X ∈ controlledDiagrams f d 0 q T L ∪ S then 0 else firstNonbackTerm ε d m X

theorem first_nonbacktracking_trace_trim {d m q T L : ℕ} (hq : 0< q) (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (S : Finset (W f q)) :
    |(∫ v : Fin m → Fin d → ℝ, let A := nonbacktrackingDifference ε f v
      ((A*A.transpose)^q).trace ∂gaussianSample d m)-firstUnpairedRemainder f ε d m q T L S| ≤
      (∑ X ∈ controlledDiagrams f d 0 q T L, |signedCollisionTerm d m (fun _ => false) X|) +
        ∑ X ∈ S, |firstNonbackTerm ε d m X| := by
  let D := controlledDiagrams f d 0 q T L
  let M (X : W f q) := firstNonbackTerm ε d m X
  rw [first_nonbacktracking_trace hq,firstUnpairedRemainder,←Finset.sum_sub_distrib]
  have he (X : W f q) : traceWordMask (firstPairMultiplier ε d) X.trees *
      signedCollisionTerm d m (fun _ => false) X - (if X ∈ D ∪ S then 0 else M X) =
      if X ∈ D ∪ S then M X else 0 := by
    change M X - _ = _
    split_ifs <;> simp
  change |∑ X : W f q, (traceWordMask (firstPairMultiplier ε d) X.trees * signedCollisionTerm d m (fun _ => false) X - (if X ∈ D ∪ S then 0 else M X))| ≤ _
  simp_rw [he]
  have heq : (∑ X : W f q, if X ∈ D ∪ S then M X else 0) = ∑ X ∈ D ∪ S,M X := by
    exact @Finset.sum_ite_mem_eq _ _ _ _ (D ∪ S) M (fun X => Finset.decidableMem X _)
  rw [heq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hi := Finset.sum_union_inter (s₁:=D) (s₂:=S) (f:=fun X => |M X|)
  have hnon : 0 ≤ ∑ X ∈ D ∩ S, |M X| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hle : (∑ X ∈ D ∪ S, |M X|) ≤ (∑ X ∈ D, |M X|) + ∑ X ∈ S, |M X| := by linarith only [hi,hnon]
  exact hle.trans (add_le_add (Finset.sum_le_sum (fun X _ => abs_firstNonbackTerm_le ε d m X)) le_rfl)

/-- On both critical sample families, all diagrams with trees up to
d^(η/100) and unpaired cost at most floor(η log d/100) per deficit meet
the target trace budget. The estimate holds for the original unrestricted
tree family and at every fixed moment order. -/
theorem calibrated_first_unpaired_error {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (hη : 0<η) (huη : η≤1/4) {q : ℕ} (hq : 0< q)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let T := ⌊(d:ℝ)^(η/100)⌋₊
      let L := markedTreeCutoff η d
      ∀ S : Finset (W f q),
        |(∫ v : Fin (m d) → Fin d → ℝ, let A := nonbacktrackingDifference ε f v
          ((A*A.transpose)^q).trace ∂gaussianSample d (m d)) - firstUnpairedRemainder f ε d (m d) q T L S| ≤
          2*(d:ℝ)^(1+(η-1)*q) + ∑ X ∈ S, |firstNonbackTerm ε d (m d) X| := by
  let a := η/100
  have ha : 0< a := by dsimp [a]; positivity
  have hlog : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hbgt : 23*a+55*a+a*Real.log 2 < η := by
    have h := mul_le_mul_of_nonneg_left hlog ha.le
    dsimp only [a] at h ⊢
    linarith
  have had : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hpow := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [controlled_diagrams_polynomial hq ha.le hbgt (show η<1 by linarith),
    calibrated_backtrack_inputs hε hu hs fam,had.aspect_range,hpow.eventually_ge_atTop 3]
    with d hbound ⟨hd,_,hc,_,hv,_⟩ hγ h3 f T L S
  let γ := aspect d (m d)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hT : (T:ℝ) ≤ (d:ℝ)^a := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hL : (L:ℝ) ≤ a*Real.log d := Nat.floor_le (mul_nonneg ha.le (Real.log_nonneg hd1))
  have hV : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,γ,f,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
  have hp (t) (ht : t ∈ f.support) := retained_support_proper _ _ _ _ hc t ht
  have h3' : 3≤(d:ℝ)^a := h3
  have hb := hbound (m d) 0 T L γ f (by simpa only [Nat.cast_zero,zero_add] using h3')
    hT hL hp (by dsimp [γ,aspect]; ring) hγ.1 hγ.2 hV (fun _ => false)
  exact (first_nonbacktracking_trace_trim hq ε f S).trans (add_le_add hb le_rfl)

private theorem first_markov {d m q : ℕ} (hq : 0< q) (ε : ℝ) (f : DerivationTree →₀ ℝ)
    {r : ℝ} (hr : 0< r) :
    gaussianSample d m {v | r < ‖nonbacktrackingDifference ε f v‖} ≤
      ENNReal.ofReal ((∫ v : Fin m → Fin d → ℝ, let A := nonbacktrackingDifference ε f v
        ((A*A.transpose)^(2*q)).trace ∂gaussianSample d m)/r^(4*q)) := by
  let A (v : Fin m → Fin d → ℝ) := nonbacktrackingDifference ε f v
  let T (v) := ((A v*(A v).transpose)^(2*q)).trace
  have hpoly (i j) : IsPolyFn (fun v => A v i j) := by
    have h := (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=0) (f.filter (HorizontalTasks.cappedTree ε d))
      false i j).add ((randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=0)
      (shortInput (markedTreeCutoff (ε/16) d) f) false i j).smul (-1))
    simpa only [A,nonbacktrackingDifference,Matrix.sub_apply,sub_eq_add_neg,neg_one_mul,Matrix.add_apply,Matrix.neg_apply,randomCollisionLevel,Bool.false_eq_true,ite_false] using h
  have hi : Integrable T (gaussianSample d m) := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) (2*q)).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (hpoly i k).mul (hpoly j k)
  have hn v : ‖A v‖^(4*q) ≤ T v := norm_four_mul_le_trace_mul_transpose _ hq
  have htail := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun v => (pow_nonneg (norm_nonneg _) _).trans (hn v)) hi (r^(4*q))
  apply (measure_mono (t:={v | r^(4*q) ≤ T v}) (fun v hv =>
    (pow_le_pow_left₀ hr.le (le_of_lt hv) (4*q)).trans (hn v))).trans
  rw [←ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (pow_pos hr _),mul_comm]
  exact htail

/-- A one-sided signed estimate outside the two counted sectors gives the
first difference its allocated operator norm and inverse-square probability.
The additional family S may contain diagrams at any tree sizes. -/
theorem calibrated_first_nonbacktracking_of_remainder {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hs : ε≤1/4) (hη : 0<η) (huη : η≤1/4) {q : ℕ} (hq : 0< q) (horder : 5≤2*(q:ℝ)*η)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (S : (d : ℕ) → Finset (W (retainedWith ε c (witness hε hu).size d) (2*q)))
    (hS : ∀ᶠ d : ℕ in atTop, (∑ X ∈ S d, |firstNonbackTerm ε d (m d) X|) ≤
      4*(d:ℝ)^(1-((2*q:ℕ):ℝ)))
    (hrem : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      firstUnpairedRemainder f ε d (m d) (2*q) ⌊(d:ℝ)^(η/100)⌋₊ (markedTreeCutoff η d) (S d) ≤
        (d:ℝ)^(2+(η-1)*((2*q:ℕ):ℝ))) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/256 < ‖nonbacktrackingDifference ε f v‖} ≤
        ENNReal.ofReal (1/(16*(d:ℝ)^2)) := by
  let C : ℝ := 16*7*256^(4*q)
  filter_upwards [calibrated_first_unpaired_error hε hu hs hη huη (show 0<2*q by omega) fam,hS,hrem,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C,eventually_ge_atTop (1:ℕ)]
    with d htrace hS hrem hconst hd f
  let r := (d:ℝ)^(-(1/2:ℝ)+η)/256
  let A (v : Fin (m d) → Fin d → ℝ) := nonbacktrackingDifference ε f v
  let Z (v) := ((A v*(A v).transpose)^(2*q)).trace
  let b := 2+(η-1)*((2*q:ℕ):ℝ)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hr : 0< r := by dsimp [r]; positivity
  have h₁ : (d:ℝ)^(1+(η-1)*((2*q:ℕ):ℝ)) ≤ (d:ℝ)^b :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by dsimp [b]; linarith)
  have h₂ : (d:ℝ)^(1-((2*q:ℕ):ℝ)) ≤ (d:ℝ)^b := by
    apply Real.rpow_le_rpow_of_exponent_le hd1
    dsimp [b]; push_cast; nlinarith only [horder]
  have ht := (abs_le.mp (htrace (S d))).2
  change (∫ v, Z v ∂gaussianSample d (m d)) - _ ≤ _ at ht
  change _ ≤ (d:ℝ)^b at hrem
  have hZ : (∫ v, Z v ∂gaussianSample d (m d)) ≤ 7*(d:ℝ)^b := by linarith only [ht,hS,hrem,h₁,h₂]
  apply (first_markov hq ε f hr).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_div_of_nonneg_right hZ (pow_nonneg hr.le _)).trans
  have hp : 7*(d:ℝ)^b/r^(4*q) = (7*256^(4*q))*(d:ℝ)^(2-2*(q:ℝ)*η) := by
    dsimp only [r]
    rw [div_pow,←Real.rpow_mul_natCast hd0.le,
      show 2-2*(q:ℝ)*η=b-(-(1/2:ℝ)+η)*((4*q:ℕ):ℝ) by dsimp [b]; push_cast; ring,Real.rpow_sub hd0,div_div_eq_mul_div]
    ring
  rw [hp]
  have hpow := Real.rpow_le_rpow_of_exponent_le hd1 (show 2-2*(q:ℝ)*η ≤ -(3:ℝ) by linarith only [horder])
  apply (mul_le_mul_of_nonneg_left hpow (by positivity : 0≤(7:ℝ)*256^(4*q))).trans
  rw [Real.rpow_neg hd0.le,Real.rpow_ofNat,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hc : 16*(7*256^(4*q):ℝ)≤ d := by simpa only [C,mul_assoc] using hconst
  nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (d:ℝ))]

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_nonback_moment_survivors` -/

section

/-! # A long tree in each surviving first-location pair

Eventually every short tree belongs to the cap. Thus a nonzero word
multiplier is exactly one, and every single oriented pair must contain a
tree above the original logarithmic cutoff. -/

open Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision HorizontalTasks HorizontalJoin.ShortTrees

private theorem small_tree_capped {t : DerivationTree} {D L H : ℕ} (hd : t.cost≤ D)
    (hl : t.cost≤ L) (hh : t.cost≤ H) : BoundedTree.InShortFamily D L H t := by
  induction H generalizing t with
  | zero => have := t.cost_pos; omega
  | succ H ih =>
    cases t with
    | node p ts =>
      apply BoundedTree.exists_node
      · simp only [DerivationTree.cost_node] at hl
        omega
      · exact (rootArity_le_cost (.node p ts)).trans hd
      · intro u hu
        have hc := DerivationTree.cost_lt_parent p hu
        exact ih (hc.le.trans hd) (hc.le.trans hl) (by omega)

/-- On the first-location filters every tree below the short cutoff also
passes the height, stem and arity cap. -/
theorem eventually_short_tree_capped {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, ∀ t : DerivationTree, t.cost ≤ markedTreeCutoff (ε/16) d → cappedTree ε d t := by
  filter_upwards [eventually_cap_near_optimal hu (κ:=720) (by norm_num),eventually_ge_atTop (1:ℕ)]
    with d hcal hd t ht
  let K := logarithmicTreeCap d
  have hlog := Real.log_nonneg (show (1:ℝ)≤ d by exact_mod_cast hd)
  have hs : (markedTreeCutoff (ε/16) d:ℝ) ≤ ((ε/16)/100)*Real.log d :=
    Nat.floor_le (mul_nonneg (by positivity) hlog)
  have hcast : ((ε/16)/100)*Real.log d ≤ (K:ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hu] : (ε/16)/100≤720) hlog).trans (Nat.le_ceil _)
  have hfit : t.cost ≤ K := ht.trans (Nat.cast_le.mp (hs.trans hcast))
  have hK : K ≤ degree ε d := hcal.2.2
  exact small_tree_capped (hfit.trans (by omega)) hfit hfit

/-- The untransposed pair in a trace copy must consist of two capped trees,
at least one of which exceeds the short cutoff. -/
def activeFirstPair (ε : ℝ) (d : ℕ) (w : Fin (0+2) → DerivationTree) :=
  cappedTree ε d (w 0) ∧ cappedTree ε d (w 1) ∧
  (markedTreeCutoff (ε/16) d < (w 0).cost ∨ markedTreeCutoff (ε/16) d < (w 1).cost)

private theorem pair_test {ε : ℝ} {d : ℕ}
    (hcap : ∀ t : DerivationTree, t.cost ≤ markedTreeCutoff (ε/16) d → cappedTree ε d t)
    (w : Fin (0+2) → DerivationTree) :
    firstPairMultiplier ε d w = if activeFirstPair ε d w then 1 else 0 := by
  unfold firstPairMultiplier activeFirstPair
  by_cases h₀ : (w 0).cost ≤ markedTreeCutoff (ε/16) d <;>
    by_cases h₁ : (w 1).cost ≤ markedTreeCutoff (ε/16) d <;>
    by_cases hc₀ : cappedTree ε d (w 0) <;>
    by_cases hc₁ : cappedTree ε d (w 1) <;> simp_all [not_lt,lt_of_not_ge]

/-- The full trace multiplier is a single indicator tested on *every*
copy. Thus either the original coefficient is retained exactly or the Wick
term vanishes. -/
theorem calibrated_first_trace_mask {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, ∀ (q : ℕ) (ts : Fin (2*q*(0+2)) → DerivationTree),
      traceWordMask (firstPairMultiplier ε d) ts =
        if ∀ i : Fin (2*q), activeFirstPair ε d (unflattenOriented (alternatingFlip q) ts i) then 1 else 0 := by
  filter_upwards [eventually_short_tree_capped hε hu] with d hd q ts
  let w := unflattenOriented (alternatingFlip q) ts
  change (∏ i, firstPairMultiplier ε d (w i)) = if ∀ i, activeFirstPair ε d (w i) then 1 else 0
  simp_rw [pair_test hd]
  by_cases h : ∀ i,activeFirstPair ε d (w i)
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem cost_by_pairs {q : ℕ} (ts : Fin (2*q*(0+2)) → DerivationTree) :
    (∑ j, (ts j).cost) = ∑ i : Fin (2*q),
      ((unflattenOriented (alternatingFlip q) ts i 0).cost +
        (unflattenOriented (alternatingFlip q) ts i 1).cost) := by
  rw [←finProdFinEquiv.sum_comp (fun j => (ts j).cost),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∑ j : Fin (0+2), (ts (finProdFinEquiv (i,j))).cost) =
    (ts (finProdFinEquiv (i,0))).cost + (ts (finProdFinEquiv (i,1))).cost from Fin.sum_univ_two _]
  cases h : alternatingFlip q i <;> simp [unflattenOriented,h,add_comm]

/-- Any diagram with a nonzero first-location trace coefficient has total
replicated cost at least 2q times the short cutoff plus two per pair. -/
theorem calibrated_first_nonzero_cost {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, ∀ (m q : ℕ) (f : DerivationTree →₀ ℝ)
      (X : SupportedOriginalWickInput f (2*q*(0+2))), firstNonbackTerm ε d m X ≠ 0 →
      2*q*(markedTreeCutoff (ε/16) d+2) ≤ ∑ j,(X.trees j).cost := by
  filter_upwards [calibrated_first_trace_mask hε hu] with d h m q f X hX
  have hmask := left_ne_zero_of_mul hX
  change traceWordMask (firstPairMultiplier ε d) X.trees ≠ 0 at hmask
  rw [h] at hmask
  split at hmask
  next hp =>
    rw [cost_by_pairs]
    have hcost (i : Fin (2*q)) := (hp i).2.2
    have hpair (i : Fin (2*q)) : markedTreeCutoff (ε/16) d+2 ≤
        (unflattenOriented (alternatingFlip q) X.trees i 0).cost+
        (unflattenOriented (alternatingFlip q) X.trees i 1).cost := by
      have h₀ := (unflattenOriented (alternatingFlip q) X.trees i 0).cost_pos
      have h₁ := (unflattenOriented (alternatingFlip q) X.trees i 1).cost_pos
      rcases hcost i with ht | ht <;> omega
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpair i)
  next => exact False.elim (hmask rfl)

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_nonback_pinned_fourier` -/

section

/-! # Physical Hermite coefficients for cell-disjoint collisions at the first location

Two cactus labelings can share rows and columns while using disjoint Gaussian
coordinates. Their product is a single Hermite monomial. Its physical row
degrees recover the used row multiplicities and its total degree recovers
the total cost of the two trees. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion
  OriginalEstimatesProof ShortCollision HorizontalTasks

abbrev CactusPair (t u : DerivationTree) (d m : ℕ) :=
  PairLabeling (Cactus.encode t) (Cactus.encode u) d m

noncomputable def leftIndex {t u : DerivationTree} {d m : ℕ} (L : CactusPair t u d m) :=
  (Cactus.encode t).toShape.placedIndex (Cactus.encode_index_le_two t) L.leftSquare L.leftCircle

noncomputable def rightIndex {t u : DerivationTree} {d m : ℕ} (L : CactusPair t u d m) :=
  (Cactus.encode u).toShape.placedIndex (Cactus.encode_index_le_two u) L.rightSquare L.rightCircle

/-- No positive Hermite cell is used by both constituents. -/
def cellsDisjoint {t u : DerivationTree} {d m : ℕ} (L : CactusPair t u d m) : Prop :=
  ∀ r c,leftIndex L r c=0 ∨ rightIndex L r c=0

theorem cellsDisjoint_of_rows {t u : DerivationTree} {d m : ℕ} (L : CactusPair t u d m)
    (h : ∀ a b,L.leftSquare a≠L.rightSquare b) : cellsDisjoint L := by
  intro r c
  by_cases hl : r ∈ Set.range L.leftSquare
  · right
    apply (Cactus.encode u).toShape.placedIndex_eq_zero_of_not_mem_squareRange
    rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := hl
    exact h a b (ha.trans hb.symm)
  · left
    exact (Cactus.encode t).toShape.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hl _

/-- Physical Fourier array of a cell-disjoint pair. -/
noncomputable def pairIndex {t u : DerivationTree} {d m : ℕ} (L : CactusPair t u d m) : FourierIndex d m :=
  fun r c => if leftIndex L r c=0 then rightIndex L r c else leftIndex L r c

theorem weight_eq_pairHermite {t u : DerivationTree} {d m : ℕ} (L : CactusPair t u d m)
    (h : cellsDisjoint L) (v : Fin m → Fin d → ℝ) :
    L.weight v = coordinateHermite (pairIndex L) v := by
  unfold PairLabeling.weight
  rw [(Cactus.encode t).toShape.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two t),
    (Cactus.encode u).toShape.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two u)]
  change coordinateHermite (leftIndex L) v * coordinateHermite (rightIndex L) v = _
  simp only [coordinateHermite,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun c _ => ?_
  by_cases hl : leftIndex L r c=0
  · simp [pairIndex,hl]
  · have hr := (h r c).resolve_left hl
    simp [pairIndex,hl,hr]

private theorem placed_row_degree {d m : ℕ} (t : DerivationTree)
    (s : Fin (Cactus.encode t).toShape.squares ↪ Fin m) (c : Fin (Cactus.encode t).toShape.circles ↪ Fin d)
    (r : Fin m) :
    (∑ b,((Cactus.encode t).toShape.placedIndex (Cactus.encode_index_le_two t) s c r b).val) =
      if r ∈ Set.range s then 4 else 0 := by
  let T := (Cactus.encode t).toShape
  by_cases h : r ∈ Set.range s
  · rw [ite_eq_left h]
    obtain ⟨a,rfl⟩ := h
    rw [←Cactus.encode_row_sum t a]
    symm
    apply Fintype.sum_of_injective c c.injective
    · intro b hb
      rw [T.placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hb]
      rfl
    · intro b
      exact (congrArg Fin.val (T.placedIndex_apply _ _ _ a b)).symm
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    rw [(Cactus.encode t).toShape.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h]
    rfl

/-- The coordinate array alone identifies singly used and shared sample rows. -/
theorem pairIndex_row_degree {t u : DerivationTree} {d m : ℕ} (L : CactusPair t u d m)
    (h : cellsDisjoint L) (r : Fin m) :
    (∑ c,(pairIndex L r c).val) = (if r ∈ Set.range L.leftSquare then 4 else 0) +
      (if r ∈ Set.range L.rightSquare then 4 else 0) := by
  rw [←placed_row_degree t L.leftSquare L.leftCircle r,←placed_row_degree u L.rightSquare L.rightCircle r,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  change (pairIndex L r c).val=(leftIndex L r c).val+(rightIndex L r c).val
  by_cases hl : leftIndex L r c=0
  · simp [pairIndex,hl]
  · have hr := (h r c).resolve_left hl
    simp [pairIndex,hl,hr]

/-- Distinct total tree costs occupy orthogonal physical Fourier degrees. -/
theorem pairIndex_degree {t u : DerivationTree} {d m : ℕ} (L : CactusPair t u d m) (h : cellsDisjoint L) :
    (∑ r,∑ c,(pairIndex L r c).val) = 4*(t.cost+u.cost) := by
  have hsum {a : ℕ} (s : Fin a ↪ Fin m) : (∑ r : Fin m, if r ∈ Set.range s then 4 else 0) = 4*a := by
    calc _ = ∑ _j : Fin a, 4 := by
          symm
          apply Fintype.sum_of_injective s s.injective
          · exact fun r hr => ite_eq_right hr
          · intro j
            rw [ite_eq_left (Set.mem_range_self j)]
         _ = _ := by simp [mul_comm]
  simp_rw [pairIndex_row_degree L h]
  rw [Finset.sum_add_distrib,hsum,hsum,FramedShape.toShape_squares,FramedShape.toShape_squares,
    Cactus.encode_squares,Cactus.encode_squares,Nat.mul_add]

theorem disjoint_weights_orthogonal_cost {d m : ℕ} {t u t' u' : DerivationTree} (L : CactusPair t u d m)
    (P : CactusPair t' u' d m) (hL : cellsDisjoint L) (hP : cellsDisjoint P)
    (hc : t.cost+u.cost≠t'.cost+u'.cost) :
    (∫ v,L.weight v*P.weight v ∂gaussianSample d m)=0 := by
  simp_rw [weight_eq_pairHermite L hL,weight_eq_pairHermite P hP]
  apply coordinateHermite_orthogonal
  intro he
  have h1 := pairIndex_degree L hL
  rw [he,pairIndex_degree P hP] at h1
  omega

/-- Collision masks for cell-disjoint nonbacktracking pairs, including the
physical entry pinning. The sign of the tree coefficients is kept separately. -/
def pairActive {t u : DerivationTree} {d m : ℕ} (L : CactusPair t u d m) (i j : Fin d) : Prop :=
  ¬L.Fresh ∧ ¬L.Backtracks ∧ cellsDisjoint L ∧
    L.leftCircle (Cactus.encode t).toShape.left=i ∧ L.rightCircle (Cactus.encode u).toShape.right=j

/-- Place each signed tree-pair coefficient at its physical Hermite array. -/
noncomputable def cellDisjointFourier {d m : ℕ} (f : DerivationTree →₀ ℝ) (i j : Fin d) : FourierIndex d m →₀ ℝ :=
  ∑ t : f.support, ∑ u : f.support, ∑ L : CactusPair t.val u.val d m,
    if pairActive L i j then Finsupp.single (pairIndex L) (f t.val*f u.val) else 0

/-- The literal sum of the selected label products. -/
noncomputable def cellDisjointLevel {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑ t : f.support, ∑ u : f.support, ∑ L : CactusPair t.val u.val d m,
    if pairActive L i j then (f t.val*f u.val)*L.weight v else 0

theorem cellDisjointLevel_fourier {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    cellDisjointLevel f v i j=fourierEval v (cellDisjointFourier f i j) := by
  simp only [cellDisjointLevel,cellDisjointFourier,map_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun L _ => ?_
  split_ifs with h
  · rw [weight_eq_pairHermite L h.2.2.1]
    rw [fourierEval,Finsupp.linearCombination_single,smul_eq_mul]
  · rw [map_zero]

/-- Full retained signed difference for the cell-disjoint sector, with all
equal physical arrays collected before the coefficients are squared. -/
theorem cellDisjointDifference_parseval {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    let g := f.filter (cappedTree ε d)
    let h := shortInput (markedTreeCutoff (ε/16) d) f
    let a : FourierIndex d m →₀ ℝ := cellDisjointFourier g i j-cellDisjointFourier h i j
    (∫ v : Fin m → Fin d → ℝ,(cellDisjointLevel g v i j-cellDisjointLevel h v i j)^2 ∂gaussianSample d m) =
      ∑ F ∈ a.support,(a F)^2*fourierWeight F := by
  intro g h a
  simpa only [a,map_sub,cellDisjointLevel_fourier] using integral_fourierEval_sq a

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_cell_codes` -/

section

/-! # Occupied cells in doubly used sample rows

For a cell-disjoint labeled pair, each tree contributes Hermite degree four
at each used sample row. Degree eight in the visible combined array detects
exactly the shared rows. Recording the owners of their positive cells costs
at most eight binary choices per row identification. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count

variable {d m : ℕ}

noncomputable def heavyRows (F : FourierIndex d m) : Finset (Fin m) :=
  Finset.univ.filter (fun r => (∑ c,(F r c).val)=8)

noncomputable def heavyCells (F : FourierIndex d m) : Finset (Fin m × Fin d) :=
  Finset.univ.filter (fun z => z.1∈heavyRows F ∧ F z.1 z.2≠0)

theorem mem_heavyRows_iff {t u : DerivationTree} (L : CactusPair t u d m)
    (h : cellsDisjoint L) (r : Fin m) :
    r∈heavyRows (pairIndex L) ↔ r∈Set.range L.leftSquare ∧ r∈Set.range L.rightSquare := by
  rw [heavyRows,Finset.mem_filter,pairIndex_row_degree L h]
  by_cases hl : r∈Set.range L.leftSquare <;> by_cases hr : r∈Set.range L.rightSquare <;>
    simp only [Finset.mem_univ,true_and,hl,hr,ite_true,ite_false] <;> decide

theorem heavyRows_card {t u : DerivationTree} (L : CactusPair t u d m) (h : cellsDisjoint L) :
    (heavyRows (pairIndex L)).card = rowRepeats L := by
  let U := Finset.univ.filter (fun a => L.rightSquare a ∈ Set.range L.leftSquare)
  have he : heavyRows (pairIndex L) = U.image L.rightSquare := by
    ext r
    rw [mem_heavyRows_iff L h,Finset.mem_image]
    constructor
    · rintro ⟨hl,a,rfl⟩
      exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(Finset.mem_filter.mp ha).2,Set.mem_range_self _⟩
  rw [he,Finset.card_image_of_injective _ L.rightSquare.injective,rowRepeats_eq]

/-- There are at most eight positive cells per row of physical degree eight
for an arbitrary Hermite array. -/
theorem heavyCells_card_le_rows (F : FourierIndex d m) :
    (heavyCells F).card ≤ 8*(heavyRows F).card := by
  rw [heavyCells,Finset.card_filter,Fintype.sum_prod_type]
  have hrow (r : Fin m) : (∑ c : Fin d, if r∈heavyRows F ∧ F r c≠0 then 1 else 0) ≤
      if r ∈ heavyRows F then 8 else 0 := by
    by_cases hr : r∈heavyRows F
    · simp only [hr,true_and,ite_true]
      apply le_trans _ ((Finset.mem_filter.mp hr).2.le)
      apply Finset.sum_le_sum
      intro c _
      split_ifs with hc
      · exact Nat.pos_of_ne_zero (fun e => hc (Fin.ext e))
      · exact Nat.zero_le _
    · simp [hr]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun r _ => hrow r)).trans_eq
  have hh := Finset.sum_ite_mem_eq (heavyRows F) (fun _ => 8)
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm _ 8] using hh

theorem heavyCells_card_le {t u : DerivationTree} (L : CactusPair t u d m) (h : cellsDisjoint L) :
    (heavyCells (pairIndex L)).card ≤ 8*rowRepeats L := by
  exact (heavyCells_card_le_rows _).trans_eq (congrArg (8*·) (heavyRows_card L h))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_cell_split_rows` -/

section

/-! # Separating the two row labels at each shared sample

Keep the left factor in the first copy of the sample. Move right-factor
labels on left-owned rows into the second copy. Forgetting the copy recovers
the original pair, including its tree coefficients and matrix coordinates. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (owner leftF rightF)
open private T D from roadmap.critical_nonback_geometry

variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

def low : Fin m ↪ Fin (m+m) := Function.Embedding.inl.trans finSumFinEquiv.toEmbedding
def high : Fin m ↪ Fin (m+m) := Function.Embedding.inr.trans finSumFinEquiv.toEmbedding
private def forgetCopy (p : Fin (m+m)) : Fin m := Sum.elim id id (finSumFinEquiv.symm p)

@[simp] private theorem forget_low (r : Fin m) : forgetCopy (low r)=r := by
  change Sum.elim id id (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl r)))=r
  rw [Equiv.symm_apply_apply]
  rfl
@[simp] private theorem forget_high (r : Fin m) : forgetCopy (high r)=r := by
  change Sum.elim id id (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr r)))=r
  rw [Equiv.symm_apply_apply]
  rfl

private theorem low_ne_high (r s : Fin m) : low r ≠ high s :=
  fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)

private def route (X : Finset (Fin m)) : Fin m ↪ Fin (m+m) where
  toFun r := if r∈X then high r else low r
  inj' := by
    intro a b h
    have he (r : Fin m) : forgetCopy (if r∈X then high r else low r)=r := by split_ifs <;> simp
    exact (he a).symm.trans ((congrArg forgetCopy h).trans (he b))

@[simp] private theorem forget_route (X : Finset (Fin m)) (r : Fin m) : forgetCopy (route X r)=r := by
  change forgetCopy (if r∈X then high r else low r)=r
  split_ifs <;> simp

noncomputable def splitRecord (z : PairRecord f d m) : PairRecord f d (m+m) :=
  ⟨z.1,z.2.1,⟨z.2.2.leftSquare.trans low,z.2.2.rightSquare.trans (route (owner z)),
    z.2.2.leftCircle,z.2.2.rightCircle,z.2.2.glue⟩⟩

theorem splitRecord_injective : Function.Injective (@splitRecord f d m) := by
  rintro ⟨t,u,L⟩ ⟨v,w,R⟩ he
  obtain rfl : t=v := (Sigma.mk.inj he).1
  have hy := eq_of_heq (Sigma.mk.inj he).2
  obtain rfl : u=w := (Sigma.mk.inj hy).1
  have hh := eq_of_heq (Sigma.mk.inj hy).2
  have hL : L=R := by
    apply PairLabeling.ext
    · apply Function.Embedding.ext
      intro a
      exact low.injective (congrArg (fun p => p.leftSquare a) hh)
    · apply Function.Embedding.ext
      intro b
      have h := congrArg (fun p => forgetCopy (p.rightSquare b)) hh
      change forgetCopy (route _ (L.rightSquare b))=forgetCopy (route _ (R.rightSquare b)) at h
      simpa only [forget_route] using h
    · exact congrArg (fun p : CactusPair t.val u.val d (m+m) => p.leftCircle) hh
    · exact congrArg (fun p : CactusPair t.val u.val d (m+m) => p.rightCircle) hh
  subst R
  rfl

theorem splitRecord_separate (z : PairRecord f d m) : (splitRecord z).Separate := by
  intro a b h
  change low (z.2.2.leftSquare a) = route (owner z) (z.2.2.rightSquare b) at h
  have he := congrArg forgetCopy h
  simp only [forget_low,forget_route] at he
  have hb : z.2.2.rightSquare b ∈ owner z := he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
  exact low_ne_high _ _ (h.trans (ite_eq_left hb))

private theorem placed_route {m' : ℕ} (A : BipartiteShape) (hA : ∀ a b,A.index a b ≤ 2)
    (s : Fin A.squares ↪ Fin m) (c : Fin A.circles ↪ Fin d) (e : Fin m ↪ Fin m') (r : Fin m) (j : Fin d) :
    A.placedIndex hA (s.trans e) c (e r) j = A.placedIndex hA s c r j := by
  by_cases hr : r∈Set.range s
  · obtain ⟨a,rfl⟩ := hr
    change A.placedIndex hA (s.trans e) c ((s.trans e) a) j = _
    simp only [placedIndex,Function.Embedding.injective,Function.Injective.extend_apply]
  · have hn : e r ∉ Set.range (s.trans e) := by
      rintro ⟨a,ha⟩
      exact hr ⟨a,e.injective ha⟩
    rw [A.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn,
      A.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hr]

private theorem low_owner (z : PairRecord f d m) (r : Fin m) : low r ∈ owner (splitRecord z) ↔ r ∈ owner z := by
  simp only [owner,Finset.mem_image,Finset.mem_univ,true_and]
  change (∃ a,low (z.2.2.leftSquare a)=low r) ↔ _
  simp only [EmbeddingLike.apply_eq_iff_eq]

private theorem high_not_owner (z : PairRecord f d m) (r : Fin m) : high r ∉ owner (splitRecord z) := by
  rintro h
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
  exact low_ne_high _ _ ha

theorem split_low (z : PairRecord f d m) (r : Fin m) (c : Fin d) :
    (splitRecord z).rowIndex (low r) c = if r∈owner z then leftF z r c else rightF z r c := by
  rw [PairRecord.rowIndex]
  by_cases hr : r∈owner z
  · simp only [(low_owner z r).mpr hr,hr,ite_true]
    exact placed_route ..
  · rw [ite_eq_right (fun h => hr ((low_owner z r).mp h)),ite_eq_right hr]
    have he : route (owner z) r=low r := ite_eq_right hr
    rw [←he]
    exact placed_route ..

theorem split_high (z : PairRecord f d m) (r : Fin m) (c : Fin d) :
    (splitRecord z).rowIndex (high r) c = if r∈owner z then rightF z r c else 0 := by
  rw [PairRecord.rowIndex,ite_eq_right (high_not_owner z r)]
  by_cases hr : r∈owner z
  · rw [ite_eq_left hr]
    have he : route (owner z) r=high r := ite_eq_left hr
    rw [←he]
    exact placed_route ..
  · rw [ite_eq_right hr]
    apply (T _).placedIndex_eq_zero_of_not_mem_squareRange
    rintro ⟨b,hb⟩
    change route (owner z) (z.2.2.rightSquare b)=high r at hb
    have he := congrArg forgetCopy hb
    simp only [forget_route,forget_high] at he
    rw [he] at hb
    exact low_ne_high _ _ ((show route (owner z) r=low r from ite_eq_right hr).symm.trans hb)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_cell_lift` -/

section

/-! # Recovering the separated pair array from the shared-row cell owners

On a shared sample row the two constituents occupy disjoint cells. Specifying
the right-owned cells on those rows determines the lifted Fourier array on
both copies of the sample, in every pair of proper cactus trees. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (owner leftF rightF)
open private T D from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open EllipsoidFitting.Roadmap.FirstFluctuation (low high split_low split_high)

variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

noncomputable def splitTag (z : PairRecord f d m) : Finset (Fin m × Fin d) :=
  (heavyCells (pairIndex z.2.2)).filter (fun p => rightF z p.1 p.2≠0)

theorem splitTag_subset (z : PairRecord f d m) : splitTag z ⊆ heavyCells (pairIndex z.2.2) :=
  Finset.filter_subset ..

private theorem tag_iff (z : PairRecord f d m) (hz : cellsDisjoint z.2.2) (r : Fin m) (c : Fin d) :
    (r,c)∈splitTag z ↔ r∈owner z ∧ rightF z r c≠0 := by
  have howner : r∈owner z ↔ r∈Set.range z.2.2.leftSquare := by
    simp only [owner,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range]
  simp only [splitTag,heavyCells,Finset.mem_filter,Finset.mem_univ,true_and,mem_heavyRows_iff _ hz,howner]
  constructor
  · exact fun h => ⟨h.1.1.1,h.2⟩
  · rintro ⟨hl,hr⟩
    have hm : r∈Set.range z.2.2.rightSquare := by
      by_contra hn
      exact hr ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn c)
    change rightIndex z.2.2 r c≠0 at hr
    have hL : leftIndex z.2.2 r c=0 := (hz r c).resolve_right hr
    exact ⟨⟨⟨hl,hm⟩,by simpa only [pairIndex,hL,ite_true] using hr⟩,hr⟩

noncomputable def splitArray (F : FourierIndex d m) (M : Finset (Fin m × Fin d)) : FourierIndex d (m+m) :=
  fun p c => Sum.elim (fun r => if (r,c)∈M then 0 else F r c)
    (fun r => if (r,c)∈M then F r c else 0) (finSumFinEquiv.symm p)

private theorem splitArray_low (F : FourierIndex d m) (M : Finset (Fin m × Fin d)) (r : Fin m) (c : Fin d) :
    splitArray F M (low r) c = if (r,c)∈M then 0 else F r c := by
  unfold splitArray
  change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl r)))=_
  rw [Equiv.symm_apply_apply]
  rfl

private theorem splitArray_high (F : FourierIndex d m) (M : Finset (Fin m × Fin d)) (r : Fin m) (c : Fin d) :
    splitArray F M (high r) c = if (r,c)∈M then F r c else 0 := by
  unfold splitArray
  change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr r)))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem splitRecord_index (z : PairRecord f d m) (hz : cellsDisjoint z.2.2) :
    (splitRecord z).rowIndex = splitArray (pairIndex z.2.2) (splitTag z) := by
  funext p c
  obtain ⟨r,rfl⟩ := finSumFinEquiv.surjective p
  rcases r with r|r
  · change (splitRecord z).rowIndex (low r) c = splitArray _ _ (low r) c
    rw [split_low,splitArray_low]
    by_cases hr : r∈owner z
    · by_cases hb : rightF z r c=0
      · rw [ite_eq_left hr,ite_eq_right (fun h => (tag_iff z hz r c).mp h |>.2 <| hb)]
        change leftIndex z.2.2 r c = _
        change rightIndex z.2.2 r c=0 at hb
        by_cases h : leftIndex z.2.2 r c=0 <;> simp [pairIndex,h,hb]
      · rw [ite_eq_left hr,ite_eq_left ((tag_iff z hz r c).mpr ⟨hr,hb⟩)]
        exact (hz r c).resolve_right hb
    · rw [ite_eq_right hr,ite_eq_right (fun h => hr ((tag_iff z hz r c).mp h).1)]
      have hno : r ∉ Set.range z.2.2.leftSquare := by
        simpa only [owner,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using hr
      have hL : leftIndex z.2.2 r c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hno c
      rw [pairIndex,ite_eq_left hL]
      rfl
  · change (splitRecord z).rowIndex (high r) c = splitArray _ _ (high r) c
    rw [split_high,splitArray_high]
    by_cases hr : r∈owner z
    · by_cases hb : rightF z r c=0
      · rw [ite_eq_left hr,ite_eq_right (fun h => (tag_iff z hz r c).mp h |>.2 <| hb)]
        exact hb
      · rw [ite_eq_left hr,ite_eq_left ((tag_iff z hz r c).mpr ⟨hr,hb⟩)]
        rw [pairIndex,ite_eq_left ((hz r c).resolve_right hb)]
        rfl
    · rw [ite_eq_right hr,ite_eq_right (fun h => hr ((tag_iff z hz r c).mp h).1)]

end EllipsoidFitting.Roadmap.FirstFluctuation

end
