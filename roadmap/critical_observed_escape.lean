import roadmap.critical_selected_word_transfer
import roadmap.critical_observed_low_deficits
import roadmap.critical_escape_paid

/-! # Calibrated random escape on the five lowest native deficits

The Gaussian transfer discards complete tails outside a linear cost
budget. On the retained words the signed fourth trace differs from its
deficits two through six by an inverse dimensional error.
-/

namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Filter Topology MeasureTheory Matrix Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin
  ShortTrees OriginalEstimatesProof CorePhysical ActualMixedCollision VerticalTailVariance HorizontalChainMoments
  Quantitative.polynomialWitness
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private secondCostBound from roadmap.critical_remainder_word_mass
noncomputable local instance observedEscapeWickFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- Removing complete tails with total cost beyond the linear budget changes
the original signed random collision by an inverse twelfth-power norm
outside an inverse-fifteenth-power event, uniformly in its level. -/
theorem calibrated_random_tail_word_volume {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, ∀n : ℕ,let f := retainedWith ε b (witness hε hu).size d
      let S := (witness hε hu).size d
      let I := fun w : Fin (n+2) → f.support => (∑i,((w i).val.cost:ℝ))≤ wordCostBudget ε d (n+3)+S
      gaussianSample d (m d) {v | 3/(d:ℝ)^12<‖randomCollisionPart f (n+2) v-selectedRandomPart f I v‖}
        ≤ ENNReal.ofReal (8/(d:ℝ)^15) := by
  filter_upwards [calibrated_word_mass hε hu hs fam,calibrated_backtrack_inputs hε hu hs fam,
    eventually_ge_atTop (2:ℕ)] with d hcost ⟨hd,hdm,hc,_,hv,_⟩ hd2 n f S I
  let γ := aspect d (m d)
  have hγ : 0≤γ := by dsimp [γ,aspect]; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect];ring
  have hproper : ∀t∈f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hc
  have hmass : orderedMass γ f≤1 := by simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
  apply random_tail_word_volume_failure hd hdm hγ hcal f hproper hmass (retained_support_cost _ _ _ _) (wordCostBudget ε d) _ hcost
  intro i j hij
  unfold wordCostBudget
  dsimp only [secondCostBound]
  gcongr

/-- A single complete-word window covers the linear budget at every
escape level, and stays below the sixth-root scale required by the
high-deficit diagram bound on either calibrated sample. -/
theorem calibrated_word_volume_dimension {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let J := levels ε d
      let N := 100000000000*J
      1≤ N ∧ (N:ℝ)^6≤ d ∧ 2*N≤ d ∧ 2*N≤ m d ∧ d^2≤8*m d ∧ m d≤ d^2 ∧
      ∀s≤ J,2*(wordCostBudget ε d s+(witness hε hu).size d)+1≤ N := by
  let C : ℕ := 100000000000
  have hh := (ShortCollision.PaidEscape.levels_sixth_div_tendsto_zero hε hu).const_mul ((C:ℝ)^6)
  rw [mul_zero] at hh
  have dims : ∀ᶠ d : ℕ in atTop,(d:ℝ)^2/8≤ m d ∧ m d≤ d^2 ∧ 0 < m d := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact feedback_dimensions (witness hε hu).endpointPrimalAdmissible
    · exact feedback_dimensions (witness hε hu).endpointDualAdmissible
  filter_upwards [hh.eventually_le_const (by norm_num : (0:ℝ)<1),dims,eventually_ge_atTop (8:ℕ)] with d hd hm hd8 J N
  have hD : 12*degree ε d+2≤ J := polynomialEscapeLength_ge _ _
  have hJ : 1≤ J := by omega
  have hN : 2≤ N := by dsimp only [N];omega
  have hd0 : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have hvol : (N:ℝ)^6≤ d := by
    change (C:ℝ)^6*((J:ℝ)^6/d)≤1 at hd
    rw [←mul_div_assoc,←mul_pow] at hd
    simpa only [N,C,Nat.cast_mul,one_mul] using (div_le_iff₀ hd0).mp hd
  have hnr : 2*N≤ d := by
    have hr : 2≤(N:ℝ) := by exact_mod_cast hN
    have he : 2*(N:ℝ)≤(N:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) N)]
    exact_mod_cast (he.trans ((pow_le_pow_right₀ (by linarith only [hr] : 1≤(N:ℝ)) (by decide : 2≤6)).trans hvol))
  have hlow : d^2≤8*m d := by
    exact_mod_cast (by nlinarith only [hm.1] : (d:ℝ)^2≤8*(m d:ℝ))
  have hdm : d≤ m d := by nlinarith only [hlow,Nat.mul_le_mul_right d hd8]
  refine ⟨by omega,hvol,hnr,hnr.trans hdm,hlow,hm.2.1,?_⟩
  intro s hs
  have hK : degree ε d≤ J := by omega
  have hK' : (degree ε d:ℝ)≤ J := by exact_mod_cast hK
  have hs' : (s:ℝ)≤ J := by exact_mod_cast hs
  have hJ' : (1:ℝ)≤ J := by exact_mod_cast hJ
  have hS := witness_size_le hε hu d
  norm_num [witnessCutoff] at hS
  unfold wordCostBudget
  norm_num [N,witnessCutoff,secondCostBound]
  linarith only [hS,hK',hs',hJ']

/-- The native fourth-trace sum on the observed-volume window and on
the only five dimension deficits not absorbed by the joint profile count. -/
noncomputable def fiveDeficitSum {n : ℕ} (d m : ℕ) (f : DerivationTree →₀ ℝ)
    (P : (Fin (n+2) → f.support) → Prop) : ℝ :=
  ∑C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(n+2)),
    if (∀i,P (unflattenOriented (alternatingFlip 2) X.1 i)) ∧
      2≤ dimensionDeficit X.trees X.pattern ∧ dimensionDeficit X.trees X.pattern<7
    then collisionFourthTerm d m C X else 0

noncomputable def budgetedCollision {d m : ℕ} (ε : ℝ) (S : ℕ) (f : DerivationTree →₀ ℝ) (s : ℕ) (x : Fin m → Fin d → ℝ) : Mat d :=
  match s with
  | 0 | 1 => 0
  | n+2 => selectedRandomPart f (fun w : Fin (n+2) → f.support =>
      (∑i,((w i).val.cost:ℝ))≤ wordCostBudget ε d (n+3)+S) x

noncomputable def budgetedFiveDeficits (ε : ℝ) (d m S : ℕ) (f : DerivationTree →₀ ℝ) (s : ℕ) : ℝ :=
  match s with
  | 0 | 1 => 0
  | n+2 => fiveDeficitSum d m f (fun w : Fin (n+3) → f.support =>
      (∑i : Fin (n+2),((w i.succ).val.cost:ℝ))≤ wordCostBudget ε d (n+3)+S)

/-- Every calibrated escape level has a truncated Gaussian fourth trace
within an absolute inverse-dimension error of the five explicit
dimension-deficit strata. -/
theorem calibrated_budgeted_five_deficits {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀s∈Finset.Ico 2 (levels ε d),let A := budgetedCollision (d:=d) (m:=m d) ε S f s
        let Z := fun x => ((A x*(A x).transpose)^2).trace
        Integrable Z (gaussianSample d (m d)) ∧
          |(∫v,Z v ∂gaussianSample d (m d))-budgetedFiveDeficits ε d (m d) S f s|≤2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹) := by
  filter_upwards [calibrated_word_volume_dimension hε hu fam,calibrated_backtrack_inputs hε hu hs fam,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (((2:ℝ)^520)^48)] with d hdim ⟨hd,_,hc,_,hv,_⟩ hbig S f s hloc A Z
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hdim
  let N := 100000000000*levels ε d
  let γ := aspect d (m d)
  have hγ : 0≤γ := by dsimp [γ,aspect];positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp [γ,aspect];apply le_of_eq;ring
  have hproper : ∀t∈f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hc
  have hmass : orderedMass γ f≤1 := by simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
  have hl := Finset.mem_Ico.mp hloc
  obtain ⟨n, rfl⟩ : ∃n,s=n+2 := ⟨s-2,by omega⟩
  let P := fun w : Fin (n+2) → f.support => (∑i,((w i).val.cost:ℝ))≤ wordCostBudget ε d (n+3)+S
  have ratio := h₇ (n+3) (by omega)
  have bound (w : Fin (4*((n+1)+2)) → f.support)
      (hw : ∀i,P (Fin.tail (unflattenOriented (alternatingFlip 2) w i))) (u : HorizontalPins.ProfileGroup) :
      2*HorizontalPins.nativeGroupCost (alternatingFlip 2) w u+1≤ N := by
    rcases u with ⟨i,t⟩
    have H := hw i
    change (∑j : Fin (n+2),((unflattenOriented (alternatingFlip 2) w i j.succ).val.cost:ℝ))≤ wordCostBudget ε d (n+3)+S at H
    cases t
    · simp only [HorizontalPins.nativeGroupCost,Bool.false_eq_true,ite_false]
      exact_mod_cast (by push_cast;linarith only [H,ratio] : 2*((∑j : Fin (n+2),(unflattenOriented (alternatingFlip 2) w i j.succ).val.cost:ℕ):ℝ)+1≤ N)
    · simp only [HorizontalPins.nativeGroupCost,ite_true]
      have he : ((unflattenOriented (alternatingFlip 2) w i 0).val.cost:ℝ)≤ S :=
        by exact_mod_cast retained_support_cost _ _ _ _ _ (unflattenOriented (alternatingFlip 2) w i 0).property
      have B : 0≤ wordCostBudget ε d (n+3) := by unfold wordCostBudget;have hc' := witnessCutoff_pos;dsimp only [secondCostBound];positivity
      exact_mod_cast (by linarith only [he,B,ratio] : 2*((unflattenOriented (alternatingFlip 2) w i 0).val.cost:ℝ)+1≤ N)
  have eq (v : Fin (m d) → Fin d → ℝ) : A v=∑b : Bool,maskedNativeSector f (fun w : Fin (n+3) → f.support => P (Fin.tail w)) b v :=
    (masked_native_eq_selected f P v).symm
  have poly (i j : Fin d) : IsPolyFn (fun v : Fin (m d) → Fin d → ℝ => A v i j) := by
    simp only [eq,maskedNativeSector,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply IsPolyFn.sum
    intro c _
    exact IsPolyFn.sum _ (fun _ _ => (encoded_headCollisionSectorMatrix_isPolyFn _ _ _ _ _).smul _)
  constructor
  · apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (poly i k).mul (poly j k)
  · have h := masked_native_fourth_sub_low (n:=n+1) hd h₁ h₅ h₆ h₄ h₃ h₂ hbig hγ hcal f hproper hmass
      (fun w => P (Fin.tail w)) bound
    simp only [Z,eq,Real.rpow_natCast,budgetedFiveDeficits,fiveDeficitSum]
    apply le_trans (b:=_) _ h
    apply le_of_eq
    congr 2


/-- On the original calibrated sample and at every escape location
simultaneously, the sum of the discarded random operator norms tends
to zero in probability. -/
theorem calibrated_budgeted_difference {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    {r : ℝ} (hr : 0< r) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∑s∈Finset.Ico 2 (levels ε d),‖randomCollisionPart f s v-budgetedCollision ε S f s v‖≤ r) := by
  have lim (k : ℕ) (hk : k≠0) (c : ℝ) : Tendsto (fun d : ℕ => c/(d:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal (8/(d:ℝ)^14)) (by simpa using ENNReal.tendsto_ofReal (lim 14 (by decide) 8))
  filter_upwards [calibrated_random_tail_word_volume hε hu hs fam,levels_le_dimension hε hu,
    (lim 11 (by decide) 3).eventually_le_const hr,eventually_ge_atTop (1:ℕ)] with d htail hdJ hr' hd1
  let S := (witness hε hu).size d
  let f := retainedWith ε b (witness hε hu).size d
  let I := Finset.Ico 2 (levels ε d)
  let μ := gaussianSample d (m d)
  let F (s) (v : Fin (m d) → Fin d → ℝ) := ‖randomCollisionPart f s v-budgetedCollision ε S f s v‖
  let E (s : ℕ) := {v | 3/(d:ℝ)^12< F s v}
  have hcard : (I.card:ℝ)≤ d := by
    change (levels ε d:ℝ)≤ d at hdJ
    apply (Nat.cast_le.mpr (by simp [I,Nat.card_Ico] : I.card≤ levels ε d)).trans hdJ
  have hd : (0:ℝ)< d := by exact_mod_cast hd1
  have union : μ (⋃s∈I,E s)≤ ENNReal.ofReal (8/(d:ℝ)^14) := by
    apply (measure_biUnion_finset_le _ _).trans
    have bound (s) (hl : s∈I) : μ (E s)≤ ENNReal.ofReal (8/(d:ℝ)^15) := by
      obtain ⟨n,rfl⟩ : ∃n,s=n+2 := ⟨s-2,by have := (Finset.mem_Ico.mp hl).1;omega⟩
      exact htail n
    apply (Finset.sum_le_sum bound).trans
    rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast I.card,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤8/(d:ℝ)^15)).trans_eq (by field_simp)
  apply (measure_mono _).trans union
  intro v hv
  by_contra he
  apply hv
  have h (s) (hs' : s∈I) : F s v≤3/(d:ℝ)^12 := le_of_not_gt fun bad =>
    he (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs',bad⟩⟩)
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤3/(d:ℝ)^12)).trans
    ((show (d:ℝ)*(3/(d:ℝ)^12)=3/(d:ℝ)^11 by field_simp).le.trans hr')

/-- At the two calibrated samples the actual random escape estimate follows
from the one-sided fourth-trace bound on dimension deficits 2 through 6,
inside a complete-word volume of order the original escape horizon. -/
theorem calibrated_escape_of_five_deficits {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    {C : ℝ} (hC : 0≤ C) (hlow : ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀s∈Finset.Ico 2 (levels ε d),budgetedFiveDeficits ε d (m d) S f s≤ C*(levels ε d:ℝ)^2/d)
    {r : ℝ} (hr : 0< r) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>∑s∈Finset.Ico 2 (levels ε d),
      ‖randomCollisionPart (retainedWith ε b (witness hε hu).size d) s v‖≤ r) := by
  let S := (witness hε hu).size
  let f := retainedWith ε b S
  let A (d s) (v : Fin (m d) → Fin d → ℝ) := budgetedCollision ε (S d) (f d) s v
  let D (d s) := ∫v : Fin (m d) → Fin d → ℝ,((A d s v*(A d s v).transpose)^2).trace ∂gaussianSample d (m d)
  let M : ℝ := 2*(2*2^520)^104
  have hM : 0≤ M := by dsimp only [M];positivity
  have H := calibrated_budgeted_five_deficits hε hu hs fam
  have Z : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∑s∈Finset.Ico 2 (levels ε d),‖A d s v‖≤ r/2) := by
    simp only [GaussianSampleGood,not_le]
    apply ShortCollision.PaidEscape.escape_of_quadratic_trace m (levels ε) A D _
      (ShortCollision.PaidEscape.levels_sixth_div_tendsto_zero hε hu) (add_nonneg hC hM) _ (by positivity)
    · filter_upwards [H] with d h s hl
      refine ⟨(h s hl).1,?_⟩
      change |D d s-D d s|≤_
      rw [sub_self,abs_zero]
      exact mul_nonneg (by positivity) (ShortCollision.PaidEscape.envelope_nonneg _)
    · filter_upwards [H,hlow,eventually_ge_atTop (1:ℕ)] with d h hh hd s hl
      have hraw := le_of_abs_le (h s hl).2
      have hd0 : (0:ℝ)< d := by exact_mod_cast hd
      have hJ : (1:ℝ)≤ levels ε d := by exact_mod_cast (show 1≤ levels ε d by have := (Finset.mem_Ico.mp hl);omega)
      have hm : M/(d:ℝ)≤ M*(levels ε d:ℝ)^2/d := div_le_div_of_nonneg_right (le_mul_of_one_le_right hM (one_le_pow₀ hJ)) hd0.le
      have hsize : 2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹)=M/d := by dsimp only [M];rw [div_eq_mul_inv];ring
      change D d s-_≤_ at hraw
      rw [hsize] at hraw
      have hsum := add_le_add (hh s hl) hm
      calc D d s ≤ budgetedFiveDeficits ε d (m d) (S d) (f d) s + M/d := by linarith only [hraw]
           _ ≤ _ := hsum.trans_eq (by ring)
  apply (Z.and (calibrated_budgeted_difference hε hu hs fam (half_pos hr))).mono
  filter_upwards [] with d v hv
  let I := Finset.Ico 2 (levels ε d)
  have h (s) : ‖randomCollisionPart (f d) s v‖≤‖A d s v‖+‖randomCollisionPart (f d) s v-A d s v‖ := by
    calc _ = ‖A d s v+(randomCollisionPart (f d) s v-A d s v)‖ := by congr 1;abel
         _ ≤ _ := norm_add_le ..
  have sum := Finset.sum_le_sum (s:=I) (fun s _ => h s)
  rw [Finset.sum_add_distrib] at sum
  exact sum.trans ((add_le_add hv.1 hv.2).trans_eq (add_halves _))

end EllipsoidFitting.Roadmap.HorizontalTasks
