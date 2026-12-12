import roadmap.critical_observed_escape
import roadmap.critical_full_word_pins

/-! # Calibrated escape and the remaining sparse fourth-trace diagrams

The sixth deficit and the low-incidence portions of deficits two through five
contribute a bounded multiple of the square of the escape horizon divided
by the dimension for both calibrated inputs.
-/

namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Filter Topology MeasureTheory Matrix Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin
  ShortTrees OriginalEstimatesProof CorePhysical ActualMixedCollision VerticalTailVariance HorizontalChainMoments
  Quantitative.polynomialWitness
open HorizontalPins
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private secondCostBound from roadmap.critical_remainder_word_mass
noncomputable local instance calibratedSparseEscapeWickFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _


/-- The signed native terms of deficits two through five whose number of
exceptional row and column incidences exceeds the finite incidence threshold. -/
noncomputable def sparseDeficitSum {n : ℕ} (d m : ℕ) (f : DerivationTree →₀ ℝ)
    (P : (Fin (n+2) → f.support) → Prop) : ℝ :=
  ∑C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(n+2)),
    let z := (dimensionDeficit X.trees X.pattern).toNat
    if (∀i,P (unflattenOriented (alternatingFlip 2) X.1 i)) ∧ 2≤ z ∧ z≤5 ∧
        ¬SourceIncidenceWindow z (nativePinMembership (p:=X.pattern) (alternatingFlip 2))
    then collisionFourthTerm d m C X else 0

noncomputable def budgetedSparseDeficits (ε : ℝ) (d m S : ℕ) (f : DerivationTree →₀ ℝ) (s : ℕ) : ℝ :=
  match s with
  | 0 | 1 => 0
  | n+2 => sparseDeficitSum d m f (fun w : Fin (n+3) → f.support =>
      (∑i : Fin (n+2),((w i.succ).val.cost:ℝ))≤ wordCostBudget ε d (n+3)+S)

/-- At the original frequency, the true Gaussian fourth trace of the selected
collision differs from the unabsorbed diagrams by at most a uniform multiple
of the squared frequency divided by dimension. -/
theorem calibrated_budgeted_sparse_fourth {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃K : ℝ,0≤ K ∧ ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀s∈Finset.Ico 2 (levels ε d),let A := budgetedCollision (d:=d) (m:=m d) ε S f s
        let Z := fun x => ((A x*(A x).transpose)^2).trace
        Integrable Z (gaussianSample d (m d)) ∧
          |(∫v,Z v ∂gaussianSample d (m d))-budgetedSparseDeficits ε d (m d) S f s|≤ K*(s:ℝ)^2/d := by
  let T : ℝ := 2*(2*2^520)^104
  let K : ℝ := T+5*(3*300000000)^4*2^6000
  refine ⟨K,by dsimp only [K,T];positivity,?_⟩
  filter_upwards [calibrated_word_volume_dimension hε hu fam,calibrated_backtrack_inputs hε hu hs fam,
    calibrated_budgeted_five_deficits hε hu hs fam,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (((2:ℝ)^520)^48)] with d hdim ⟨hd,_,hc,_,hv,hM⟩ ht hbig S f s hloc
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
  let A := budgetedCollision (d:=d) (m:=m d) ε S f (n+2)
  have eq (v : Fin (m d) → Fin d → ℝ) : A v=∑b : Bool,maskedNativeSector f (fun w : Fin (n+3) → f.support => P (Fin.tail w)) b v :=
    (masked_native_eq_selected f P v).symm

  refine ⟨(ht (n+2) hloc).1,?_⟩
  let Z := ∫v : Fin (m d) → Fin d → ℝ,((A v*(A v).transpose)^2).trace ∂gaussianSample d (m d)
  have main := masked_native_fourth_sub_sparse_frequency (n:=n+1) hd h₁ h₅ h₆ h₄ h₃ h₂ hbig hγ hcal f hproper hmass
    (fun w => P (Fin.tail w)) bound
  let M := ∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)
  have mid : |Z-budgetedSparseDeficits ε d (m d) S f (n+2)|≤
      2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹)+5*(3*M)^4*((n+2:ℕ):ℝ)^2*(2^6000/d) := by
    simp only [Z,eq,Real.rpow_natCast,budgetedSparseDeficits,sparseDeficitSum]
    apply le_trans (b:=_) _ main
    apply le_of_eq
    congr 2

  have hcost : M≤300000000 := by
    apply le_trans (b:=∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^2)
    · apply Finset.sum_le_sum
      intro t _
      have h1 : (1:ℝ)≤ t.val.cost := by exact_mod_cast t.val.cost_pos
      have hp := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) t.val.cost)
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hp] : (t.val.cost:ℝ)≤(t.val.cost:ℝ)^2)
        (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _))
    · rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)]
      exact hM
  let L := ((n+2:ℕ):ℝ)
  have j1 : 1≤ L := by dsimp only [L];exact_mod_cast (show 1≤ n+2 by omega)
  have dd : (0:ℝ)< d := by exact_mod_cast hd
  have t0 : 0≤ T := by dsimp only [T];positivity
  have base : 2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹)≤ T*L^2/d := by
    rw [div_eq_mul_inv,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right t0 (one_le_pow₀ j1)) (inv_nonneg.mpr dd.le)
  have nonM : 0≤ M := Finset.sum_nonneg (fun t _ => mul_nonneg (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (Nat.cast_nonneg _))
  have powM := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤3) nonM)
    (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ)≤3)) 4
  have pos : 0≤(2:ℝ)^6000/d := by positivity
  have term := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left powM (by norm_num : (0:ℝ)≤5)) (sq_nonneg L)) pos
  apply mid.trans ((add_le_add base term).trans_eq ?_)
  change _=K*L^2/d
  dsimp only [K]
  ring

/-- The incidence remainder also recovers the five-deficit sum itself with
a common error of order the square of the horizon divided by dimension. -/
theorem calibrated_sparse_deficit_error {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃K : ℝ,0≤ K ∧ ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀s∈Finset.Ico 2 (levels ε d),
        |budgetedFiveDeficits ε d (m d) S f s-budgetedSparseDeficits ε d (m d) S f s|≤
          K*(levels ε d:ℝ)^2/d := by
  obtain ⟨K,hK,hnew⟩ := calibrated_budgeted_sparse_fourth hε hu hs fam
  let T : ℝ := 2*(2*2^520)^104
  have hT : 0≤ T := by dsimp only [T];positivity
  refine ⟨T+K,add_nonneg hT hK,?_⟩
  filter_upwards [calibrated_budgeted_five_deficits hε hu hs fam,hnew] with d ho hn S f s hl
  have one := (ho s hl).2
  have two := (hn s hl).2
  have point := Finset.mem_Ico.mp hl
  have hJ : (1:ℝ)≤ levels ε d := by exact_mod_cast (show 1≤ levels ε d by omega)
  have hsJ : (s:ℝ)≤ levels ε d := by exact_mod_cast point.2.le
  have jj := pow_le_pow_left₀ (Nat.cast_nonneg s : (0:ℝ) ≤ s) hsJ 2
  have base : 2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹)≤ T*(levels ε d:ℝ)^2/d := by
    rw [div_eq_mul_inv,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hT (one_le_pow₀ hJ)) (by positivity)
  have term := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left jj hK) (Nat.cast_nonneg (α:=ℝ) d)
  let A := budgetedCollision (d:=d) (m:=m d) ε S f s
  let Z := ∫v : Fin (m d) → Fin d → ℝ,((A v*(A v).transpose)^2).trace ∂gaussianSample d (m d)
  change |Z-budgetedFiveDeficits ε d (m d) S f s|≤_ at one
  change |Z-budgetedSparseDeficits ε d (m d) S f s|≤_ at two
  apply (abs_sub_le _ Z _).trans
  rw [abs_sub_comm (budgetedFiveDeficits ε d (m d) S f s) Z]
  apply (add_le_add one two).trans
  exact (add_le_add base term).trans_eq (by ring)

/-- A one-sided bound on the signed incidence remainder at deficits two
through five suffices for the original calibrated escape event. -/
theorem calibrated_escape_of_sparse_deficits {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    {C : ℝ} (hC : 0≤ C) (hrem : ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀s∈Finset.Ico 2 (levels ε d),budgetedSparseDeficits ε d (m d) S f s≤ C*(levels ε d:ℝ)^2/d)
    {r : ℝ} (hr : 0< r) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s∈Finset.Ico 2 (levels ε d),‖randomCollisionPart (retainedWith ε b (witness hε hu).size d) s v‖≤ r) := by
  obtain ⟨K,hK,err⟩ := calibrated_sparse_deficit_error hε hu hs fam
  apply calibrated_escape_of_five_deficits hε hu hs fam (add_nonneg hC hK) _ hr
  filter_upwards [err,hrem] with d e h S f s hs'
  have diff := le_of_abs_le (e s hs')
  have sm := h s hs'
  have rhs : (C+K:ℝ)*(levels ε d:ℝ)^2/d=C*(levels ε d:ℝ)^2/d+K*(levels ε d:ℝ)^2/d := by ring
  rw [rhs]
  linarith only [diff,sm]

end EllipsoidFitting.Roadmap.HorizontalTasks
