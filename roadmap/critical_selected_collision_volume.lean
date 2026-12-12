import graph.backtrack_leading_covariance
import graph.polynomial.horizontal.direct_replacement
import roadmap.critical_masked_native_fourth

/-! # Whole-word cost cutoffs in the conditional backtrack

A tail word is multiplied by the covariance of its two paired first trees
and the actual finite-label extension ratio. Their signed sum, with any
mask on the trees, is bounded by the original ordered mass. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalJoin
open Quantitative ProperRecursion BipartiteShape OriginalEstimatesProof

noncomputable def selectedBacktrackMultiplier {d m : ℕ} (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (ν : FramedShape) (P : f.support → f.support → Prop) : ℝ :=
  ∑t : f.support,∑u : f.support,if P t u then
    f t.val*f u.val*(Cactus.leadingCovariance γ t.val u.val*backtrackExtensionRatio (Cactus.encode u.val) ν d m)
  else 0

/-- Finite-label backtrack coefficient of any selected pair mask. -/
theorem selected_backtrack_multiplier_le {d m : ℕ} (hd : 0< d) (hm : 0 < m) {γ : ℝ} (hγ : 0≤γ)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (ν : FramedShape) (P : f.support → f.support → Prop) :
    |selectedBacktrackMultiplier (d:=d) (m:=m) γ f ν P|≤ VerticalTailVariance.orderedMass γ f := by
  classical
  let U (t u : f.support) := Cactus.leadingCovariance γ t.val u.val
  have hU (t u : f.support) : 0≤ U t u := Cactus.leadingCovariance_nonneg hγ _ _
  have hrow (t : f.support) : (∑u,U t u)≤γ^t.val.cost := by
    dsimp only [U]
    rw [Finset.sum_coe_sort f.support (fun u => Cactus.leadingCovariance γ t.val u)]
    exact Cactus.leadingCovariance_row_le hγ _ _ hf
  have row := sum_mul_kernel_le Finset.univ (fun t : f.support => |f t.val|) U
    (fun t _ u _ => hU t u) (fun t _ u _ => Cactus.leadingCovariance_symm γ _ _)
  have hratio (u : f.support) : |backtrackExtensionRatio (Cactus.encode u.val) ν d m|≤1 := by
    have h := (backtrackExtensionRatio_deficit_le (Cactus.encode u.val) ν hd hm).1
    rw [abs_of_nonneg];swap
    · unfold backtrackExtensionRatio finiteExtensionRatio;positivity
    linarith
  unfold selectedBacktrackMultiplier
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑t : f.support,∑u : f.support,|f t.val| * |f u.val| *U t u)
  · apply Finset.sum_le_sum
    intro t _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro u _
    split_ifs
    · simp only [abs_mul]
      change |f t.val| * |f u.val| *(|U t u| *_)≤_
      rw [abs_of_nonneg (hU t u)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      exact mul_le_of_le_one_right (hU t u) (hratio u)
    · simp only [abs_zero];exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hU t u)
  apply row.trans
  unfold VerticalTailVariance.orderedMass
  rw [←Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)]
  apply Finset.sum_le_sum
  intro t _
  rw [sq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (hrow t) (sq_nonneg _)

/-- Collect the two integrated trees before estimating the random tail.
The original shape matrix remains inside each surviving tail summand. -/
theorem selected_norm_backtrack_eq {d m j : ℕ} (hd : 0< d) (hm : 0 < m)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (P : f.support → f.support → (Fin j → f.support) → Prop) (x : Fin m → Fin d → ℝ) :
    let τ (w : Fin j → f.support) := FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val))
    (∑t : f.support,∑u : f.support,∑w : Fin j → f.support,if P t u w then
      (f t.val*f u.val*∏i,f (w i).val) •
        normBacktrackFirstMatrix (Cactus.encode t.val) (Cactus.encode u.val) (τ w) x else 0) =
      ∑w : Fin j → f.support,((∏i,f (w i).val)*selectedBacktrackMultiplier (d:=d) (m:=m) γ f (τ w) (fun t u => P t u w)) •
        (τ w).toShape.matrix x := by
  intro τ
  conv_lhs => enter [2,t];rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [selectedBacktrackMultiplier,Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  split_ifs
  · rw [normBacktrackFirstMatrix_encode _ _ _ hd hm hcal,smul_smul]
    congr 1
    ring
  · simp

/-- The squared Frobenius moment of a masked, conditionally integrated
backtrack is controlled by the coefficient mass of its *remaining* word. -/
theorem selected_norm_tail_second {d m j : ℕ} (hd : 0< d) (hm : 0 < m) (hj : 0< j) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hv : VerticalTailVariance.orderedMass γ f≤1)
    (P : f.support → f.support → (Fin j → f.support) → Prop) (H : (Fin j → f.support) → Prop)
    (hP : ∀t u w,P t u w → H w) :
    let τ (w : Fin j → f.support) := FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val))
    let X := fun x : Fin m → Fin d → ℝ =>
      ∑t : f.support,∑u : f.support,∑w : Fin j → f.support,if P t u w then
        (f t.val*f u.val*∏i,f (w i).val) •
          normBacktrackFirstMatrix (Cactus.encode t.val) (Cactus.encode u.val) (τ w) x else 0
    (∑i : Fin d,∑k : Fin d,∫x,(X x i k)^2 ∂gaussianSample d m)/(d:ℝ) ≤
      2*∑w : Fin j → f.support,if H w then ∏i,γ^(w i).val.cost*(f (w i).val)^2 else 0 := by
  intro τ X
  let B (w : Fin j → f.support) := selectedBacktrackMultiplier (d:=d) (m:=m) γ f (τ w) (fun t u => P t u w)
  let a (w : Fin j → f.support) := (∏i,f (w i).val)*B w
  have eq (x) : X x=∑w,a w • (τ w).toShape.matrix x := selected_norm_backtrack_eq hd hm hcal f P x
  have h := TerminalChain.arbitrary_word_second_moment hd hγ hcal.le f hf hj a
  simp only [eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply h.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : H w
  · rw [ite_eq_left hw]
    have hb := (selected_backtrack_multiplier_le hd hm hγ f hf (τ w) (fun t u => P t u w)).trans hv
    have hb2 : (B w)^2≤1 := by
      simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr hb
    dsimp only [a]
    rw [mul_pow,←Finset.prod_pow]
    simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    calc
      _ = (B w)^2*(2*(γ^(∑i,(w i).val.cost)*∏i,(f (w i).val)^2)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hγ _) (Finset.prod_nonneg fun _ _ => sq_nonneg _))) hb2
  · have nope (t u) : ¬P t u w := fun hp => hw (hP t u w hp)
    have hz : B w=0 := by simp [B,selectedBacktrackMultiplier,nope]
    simp [hw,a,hz]

private abbrev wordFrame' {f : DerivationTree →₀ ℝ} {j : ℕ} (w : Fin j → f.support) :=
  FramedShape.chain (List.ofFn fun i => Cactus.encode (w i).val)

noncomputable def selectedChain {d m j : ℕ} (f : DerivationTree →₀ ℝ) (P : (Fin j → f.support) → Prop)
    (x : Fin m → Fin d → ℝ) : Mat d :=
  ∑w : Fin j → f.support,if P w then (∏i,f (w i).val) • (wordFrame' w).toShape.matrix x else 0

noncomputable def selectedFirstWordSum {d m j : ℕ} (f : DerivationTree →₀ ℝ)
    (P : (Fin (j+1) → f.support) → Prop)
    (K : FramedShape → FramedShape → FramedShape → (Fin m → Fin d → ℝ) → Mat d)
    (x : Fin m → Fin d → ℝ) : Mat d :=
  ∑t : f.support,∑u : f.support,∑w : Fin j → f.support,if P (Fin.cons u w) then
    (f t.val*f u.val*∏i,f (w i).val) • K (Cactus.encode t.val) (Cactus.encode u.val) (wordFrame' w) x else 0

/-- Select the actual random collision by the full tail word before
summing its centered and nonbacktracking sectors. -/
noncomputable def selectedRandomPart {d m j : ℕ} (f : DerivationTree →₀ ℝ)
    (P : (Fin (j+1) → f.support) → Prop) (x : Fin m → Fin d → ℝ) : Mat d :=
  selectedFirstWordSum f P (fun τ μ ν x => nonbacktrackFirstCollisionMatrix τ μ ν x) x+selectedFirstWordSum f P (fun τ μ ν x => centeredBacktrackFirstMatrix τ μ ν x) x

/-- The cutoff may be tested on the complete tail in both pieces of the
fresh cancellation. Only its conditional backtrack must then be collected
separately. -/
theorem selected_collision_fresh_decomposition {d m j : ℕ} (hj : 0< j) (f : DerivationTree →₀ ℝ)
    (P : (Fin (j+1) → f.support) → Prop) (x : Fin m → Fin d → ℝ) :
    evaluate x f*selectedChain f P x=selectedChain f (fun w : Fin (j+2) → f.support => P (Fin.tail w)) x+
       selectedRandomPart f P x+selectedFirstWordSum f P (fun τ μ ν x => normBacktrackFirstMatrix τ μ ν x) x := by
  let Q := fun w : Fin (j+2) → f.support => P (Fin.tail w)
  rw [evaluate_supported_sum,selectedChain,Finset.sum_mul]
  conv_rhs => enter [1,1];rw [selectedChain,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+2) => f.support))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fin.tail_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  unfold selectedRandomPart selectedFirstWordSum
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => f.support))]
  conv_rhs => enter [1];rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => f.support))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro w _
  have ec {k : ℕ} (b : f.support) (y : Fin k → f.support) :
      Fin.consEquiv (fun _ : Fin (k+1) => f.support) (b,y)=Fin.cons b y := rfl
  by_cases h : P (Fin.cons u w)
  · simp only [h,ite_true,smul_mul_assoc,mul_smul_comm,smul_smul]
    have hshape := chain_cons_supported hj f u w
    have hfwd := chain_cons_supported (Nat.succ_pos j) f t (Fin.cons u w)
    dsimp only [wordFrame']
    rw [hfwd,hshape,matrix_product_eq_join_add_collision,
      collisionMatrix_eq_compensated_first _ _ _ (by simpa only [Cactus.encode_squares] using t.val.cost_pos) x]
    simp only [smul_add,mul_assoc,mul_comm,mul_left_comm]
    abel
  · simp [h]

/-- Masking the two complementary tail selections gives the exact original
positive-level random matrix on the same sample. -/
theorem random_partition_by_tail {d m j : ℕ} (f : DerivationTree →₀ ℝ)
    (P : (Fin (j+2) → f.support) → Prop) (x : Fin m → Fin d → ℝ) :
    randomCollisionPart f (j+2) x=selectedRandomPart f P x+selectedRandomPart f (fun w => ¬P w) x := by
  have split (K : FramedShape → FramedShape → FramedShape → (Fin m → Fin d → ℝ) → Mat d) :
      firstTailWordSum f j K x=selectedFirstWordSum f P K x+selectedFirstWordSum f (fun w => ¬P w) K x := by
    simp only [selectedFirstWordSum,firstTailWordSum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : P (Fin.cons u w) <;> simp [h,wordFrame']
  change firstTailWordSum f j (fun τ μ ν v => nonbacktrackFirstCollisionMatrix τ μ ν v) x+firstTailWordSum f j (fun τ μ ν v => centeredBacktrackFirstMatrix τ μ ν v) x=_
  unfold selectedRandomPart
  rw [split,split]
  abel

open scoped Matrix.Norms.L2Operator ENNReal
/-- The finite Gaussian tail bound for a selected conditional backtrack keeps
the remaining word inside its original signed horizontal sum. -/
theorem selected_norm_tail_failure {d m j : ℕ} (hd : 0< d) (hm : 0 < m) (hj : 0< j) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hv : VerticalTailVariance.orderedMass γ f≤1) (P : (Fin (j+1) → f.support) → Prop)
    (H : (Fin j → f.support) → Prop) (hP : ∀u w,P (Fin.cons u w) → H w) {M r : ℝ}
    (hM : (∑w : Fin j → f.support,if H w then ∏i,γ^(w i).val.cost*(f (w i).val)^2 else 0)≤ M)
    (hr : 0< r) :
    gaussianSample d m {v | r<‖selectedFirstWordSum f P (fun τ μ ν x => normBacktrackFirstMatrix τ μ ν x) v‖}≤ ENNReal.ofReal (2*d*M/r^2) := by
  let X := selectedFirstWordSum (d:=d) (m:=m) f P (fun τ μ ν x => normBacktrackFirstMatrix τ μ ν x)
  let μ := gaussianSample d m
  have poly (i l : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => X v i l) := by
    let τ (w : Fin j → f.support) := FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val))
    let a (w : Fin j → f.support) := (∏i,f (w i).val)*selectedBacktrackMultiplier (d:=d) (m:=m) γ f (τ w) (fun _ u => P (Fin.cons u w))
    have eq (v : Fin m → Fin d → ℝ) : X v=∑w,a w • (τ w).toShape.matrix v :=
      selected_norm_backtrack_eq hd hm hcal f (fun _ u w => P (Fin.cons u w)) v
    simp only [eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun w _ => (BipartiteShape.matrix_isPolyFn _ i l).smul _)
  have hint : Integrable (fun v => frobInner (X v) (X v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ((poly i k).pow 2).integrable
  have hsum : (∫v,frobInner (X v) (X v) ∂μ)=∑i,∑k,∫v,(X v i k)^2 ∂μ := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => ((poly i k).pow 2).integrable)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun k _ => ((poly i k).pow 2).integrable)
  have h := selected_norm_tail_second hd hm hj hγ hcal f hf hv (fun _ u w => P (Fin.cons u w)) H (fun _ => hP)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hsecond : (∫v,frobInner (X v) (X v) ∂μ)≤2*d*M := by
    rw [hsum]
    exact ((div_le_iff₀ hd0).mp (h.trans (mul_le_mul_of_nonneg_left hM (by norm_num)))).trans_eq (by ring)
  have hm' := (hint.div_const (r^2)).measure_le_integral (Filter.Eventually.of_forall fun v =>
    div_nonneg (frobInner_self_nonneg _) (sq_nonneg _)) (s:={v | r<‖X v‖}) (fun v hv' => by
      apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      rw [one_mul]
      exact (pow_le_pow_left₀ hr.le (show r<‖X v‖ from hv').le 2).trans (ShortTrees.opNorm_sq_le_frobInner _))
  rw [integral_div] at hm'
  exact hm'.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsecond (sq_nonneg _)))

open CorePhysical ActualMixedCollision HorizontalChainMoments
/-- The canonical marked-unit sector and the three-shape compensated
first-collision sectors give the same selected matrix at every positive
remaining tail length. -/
theorem masked_native_eq_selected {d m n : ℕ} (f : DerivationTree →₀ ℝ)
    (P : (Fin (n+2) → f.support) → Prop) (v : Fin m → Fin d → ℝ) :
    (∑c : Bool,maskedNativeSector f (fun w : Fin (n+3) → f.support => P (Fin.tail w)) c v)=selectedRandomPart f P v := by
  have ec {j : ℕ} (a : f.support) (w : Fin j → f.support) :
      Fin.consEquiv (fun _ : Fin (j+1) => f.support) (a,w)=Fin.cons a w := rfl
  have eq (c : Bool) : maskedNativeSector f (fun w : Fin (n+3) → f.support => P (Fin.tail w)) c v =
      selectedFirstWordSum f P (fun τ μ ν x => if c then centeredBacktrackFirstMatrix τ μ ν x else nonbacktrackFirstCollisionMatrix τ μ ν x) v := by
    unfold maskedNativeSector selectedFirstWordSum
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+3) => f.support))]
    simp only [Fintype.sum_prod_type,ec,Fin.tail_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    apply Finset.sum_congr rfl
    intro t _
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+2) => f.support))]
    simp only [Fintype.sum_prod_type,ec,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro w _
    have he : (fun a => Cactus.encode ((Fin.cons u w : Fin (n+2) → f.support) a).val) =
          Fin.cons (Cactus.encode u.val) (fun a => Cactus.encode (w a).val) := by
      funext a;refine Fin.cases rfl (fun _ => rfl) a
    rw [he,headCollisionSectorMatrix_first]
    by_cases h : P (Fin.cons u w) <;> simp [h,mul_assoc,wordFrame']
  simp only [Fintype.sum_bool,eq,Bool.false_eq_true,ite_false,ite_true,selectedRandomPart,add_comm]

end EllipsoidFitting.Graph.HorizontalJoin
