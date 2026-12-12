import roadmap.critical_selected_collision_volume
import roadmap.critical_remainder

/-! # Finite Gaussian transfer for complete-tail word cutoffs -/

namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Filter MeasureTheory Matrix Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof VerticalTailVariance
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator
open private head_failure from roadmap.critical_remainder
private theorem selected_chain_eq {d m j : ℕ} (f : DerivationTree →₀ ℝ) (P : (Fin j → f.support) → Prop)
    (v : Fin m → Fin d → ℝ) : selectedChain f P v=selectedWords f P v := by
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : P w <;> simp [h]

/-- Any squared-coefficient law with an inverse-eightieth-power tail at each
word length admits an inverse-twelfth-power cutoff for the original signed
random collision. The estimate is uniform over positive remaining tails. -/
theorem random_tail_word_volume_failure {d m n S : ℕ} (hd : 0< d) (hdm : d≤ m)
    {γ : ℝ} (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hproper : ∀t∈f.support,Cactus.Proper t) (hmass : orderedMass γ f≤1)
    (hsize : ∀t∈f.support,t.cost≤ S) (B : ℕ → ℝ) (hmono : Monotone B)
    (hcost : ∀j : ℕ,(∑w : Fin j → f.support,if B j<∑i,((w i).val.cost:ℝ)
      then ∏i,γ^(w i).val.cost*(f (w i).val)^2 else 0)≤(d:ℝ)^(-(80:ℝ))) :
    let I := fun w : Fin (n+2) → f.support => (∑i,((w i).val.cost:ℝ))≤ B (n+3)+S
    gaussianSample d m {v | 3/(d:ℝ)^12<‖randomCollisionPart f (n+2) v-selectedRandomPart f I v‖}
      ≤ ENNReal.ofReal (8/(d:ℝ)^15) := by
  intro I
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  let r := 1/(d:ℝ)^20
  have hr : 0< r := by dsimp [r];positivity
  let p := 2/(d:ℝ)^39
  let μ := gaussianSample d m
  let P := fun w : Fin (n+2) → f.support => ¬I w
  let N := fun v : Fin m → Fin d → ℝ => selectedFirstWordSum f P (fun τ μ ν x => normBacktrackFirstMatrix τ μ ν x) v
  let A := fun v : Fin m → Fin d → ℝ => evaluate v f 
  let F₀ := fun v : Fin m → Fin d → ℝ => selectedChain f P v
  let F₁ := fun v : Fin m → Fin d → ℝ => selectedChain f (fun w : Fin (n+3) → f.support => P (Fin.tail w)) v
  let M := (d:ℝ)^(-(80:ℝ))
  have scale : 2*(d:ℝ)*M/r^2=p := by
    dsimp [M,r,p]
    rw [Real.rpow_neg hd0.le,show (80:ℝ)=(80:ℕ) by norm_num,Real.rpow_natCast]
    field_simp
  have monotone (i j : ℕ) (hle : i≤ j) : B i≤ B j := hmono hle
  have cap (w : Fin (n+2) → f.support) (h : P w) : B (n+3)+S < ∑i,((w i).val.cost:ℝ) := lt_of_not_ge h
  have bound {j : ℕ} (Q : (Fin j → f.support) → Prop) (hQ : ∀w,Q w → B j<∑i,((w i).val.cost:ℝ)) :
      (∑ w : Fin j → f.support,if Q w then ∏i,γ^(w i).val.cost*(f (w i).val)^2 else 0)≤ M := by
    apply le_trans _ (hcost j)
    apply Finset.sum_le_sum
    intro w _
    by_cases h : Q w
    · simp [h,hQ w h]
    · simp only [ite_eq_right h]
      split <;> positivity
  have hchain {j : ℕ} (hj : 0< j) (Q : (Fin j → f.support) → Prop)
      (hQ : ∀w,Q w → B j<∑i,((w i).val.cost:ℝ)) :
      μ {v | r<‖selectedChain f Q v‖} ≤ ENNReal.ofReal p := by
    simp_rw [selected_chain_eq]
    simpa only [scale] using selected_failure hd hj hγ hcal.le f hproper Q (bound Q hQ) hr
  have h₀ : μ {v | r<‖F₀ v‖}≤ ENNReal.ofReal p := hchain (by omega) P (fun w h =>
    (monotone (n+2) (n+3) (by omega)).trans_lt ((le_add_of_nonneg_right (Nat.cast_nonneg S)).trans_lt (cap w h)))
  have h₁ : μ {v | r<‖F₁ v‖}≤ ENNReal.ofReal p := by
    apply hchain (by omega)
    intro w h
    have htail := cap (Fin.tail w) h
    rw [Fin.sum_univ_succ]
    change _< _+(∑i,(((Fin.tail w) i).val.cost:ℝ))
    linarith only [htail,Nat.cast_nonneg (α:=ℝ) S,Nat.cast_nonneg (α:=ℝ) (w 0).val.cost]
  have hN : μ {v | r<‖N v‖}≤ ENNReal.ofReal p := by
    have hh u (w : Fin (n+1) → f.support) (h : P (Fin.cons u w)) : B (n+1)<∑i,((w i).val.cost:ℝ) := by
      have hh := cap (Fin.cons u w) h
      rw [Fin.sum_univ_succ] at hh
      simp only [Fin.cons_zero,Fin.cons_succ] at hh
      have hS : (u.val.cost:ℝ)≤ S := by exact_mod_cast hsize u.val u.property
      linarith only [hh,hS,monotone (n+1) (n+3) (by omega)]
    simpa only [scale] using selected_norm_tail_failure hd (hd.trans_le hdm) (by omega) hγ hcal f hproper hmass P
      (fun w => B (n+1)<∑i,((w i).val.cost:ℝ)) hh
      (bound _ (fun w h => h)) hr
  have hA : μ {v | (d:ℝ)^8<‖A v‖} ≤ ENNReal.ofReal (2/(d:ℝ)^15) := by
    have raw := head_failure (m:=m) hd hγ hcal.le f hproper (fun _ => True) hmass (r:=(d:ℝ)^8) (by positivity)
    have eq (v : Fin m → Fin d → ℝ) : shortLevel f (fun _ => True) 1 v=A v := by
      rw [show A v=evaluate v f by rfl,evaluate_supported_sum]
      simp only [shortLevel,one_ne_zero,ite_false,implies_true,ite_true]
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) f.support)
      intro w
      simp [List.ofFn_succ,FramedShape.chain,Equiv.funUnique,Equiv.piUnique]
    simp_rw [eq] at raw
    apply raw.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp)))
  have sub : {v | 3/(d:ℝ)^12<‖randomCollisionPart f (n+2) v-selectedRandomPart f I v‖} ⊆
      ({v | (d:ℝ)^8<‖A v‖}∪{v | r<‖F₀ v‖})∪({v | r<‖F₁ v‖}∪{v | r<‖N v‖}) := by
    intro v hh
    by_contra he
    have he' : ¬(((d:ℝ)^8<‖A v‖ ∨ r<‖F₀ v‖)∨(r<‖F₁ v‖ ∨ r<‖N v‖)) := he
    push Not at he'
    have eq : randomCollisionPart f (n+2) v-selectedRandomPart f I v=A v*F₀ v-F₁ v-N v := by
      have H := selected_collision_fresh_decomposition (by omega : 0< n+1) f P v
      rw [random_partition_by_tail f I v]
      change _ = evaluate v f*selectedChain f P v-_-_
      rw [H]
      abel
    change 3/(d:ℝ)^12<‖randomCollisionPart f (n+2) v-selectedRandomPart f I v‖ at hh
    rw [eq] at hh
    have prod := (norm_mul_le (A v) (F₀ v)).trans (mul_le_mul he'.1.1 he'.1.2 (norm_nonneg _) (by positivity))
    have four := (norm_sub_le _ (N v)).trans (add_le_add ((norm_sub_le _ (F₁ v)).trans (add_le_add prod he'.2.1)) he'.2.2)
    have e₁ : (d:ℝ)^8*r=1/(d:ℝ)^12 := by dsimp [r];field_simp
    have e₂ : r≤1/(d:ℝ)^12 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd1 (by decide : 12≤20))
    apply hh.not_ge (four.trans _)
    rw [e₁]
    linarith only [e₂,show (1/(d:ℝ)^12)*3=3/(d:ℝ)^12 by ring]
  apply (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add hA h₀)) ((measure_union_le _ _).trans (add_le_add h₁ hN))).trans _))
  have hp : 0≤ p := by dsimp [p];positivity
  rw [←ENNReal.ofReal_add (by positivity) hp,←ENNReal.ofReal_add hp hp,←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have le : p≤2/(d:ℝ)^15 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hd1 (by decide : 15≤39))
  linarith only [le,show 8/(d:ℝ)^15=4*(2/(d:ℝ)^15) by ring]

end EllipsoidFitting.Roadmap.HorizontalTasks
