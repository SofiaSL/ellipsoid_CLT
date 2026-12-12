import roadmap.critical_profile_placement_mass
import roadmap.critical_word_price_moments

/-! # Fixed deficits at the scale of a single cutoff

For deficit at most six, the native eight-group profile contains at most
54 pin incidences. An exponential moment prices each incidence at the
larger of the word length and the tree cutoff. The constant depends only
on the tree-cost moment. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open EllipsoidFitting.Roadmap
open private incidence_sum from roadmap.critical_profile_placement_mass

private noncomputable def groupConstant (M₀ : ℝ) : ℝ :=
  (8:ℝ)^217 * 4 * 3^54 * (Nat.factorial 54:ℝ) * Real.exp (2*M₀)

private abbrev tableCount : ℕ := (1+54*6561)^54

/-- Constant uniform over all memberships and all deficits up to six. -/
noncomputable def boundedDeficitConstant (M₀ : ℝ) : ℝ := (tableCount:ℝ) * (groupConstant M₀)^4

theorem boundedDeficitConstant_nonneg (M₀ : ℝ) : 0 ≤ boundedDeficitConstant M₀ :=
  mul_nonneg (Nat.cast_nonneg _) (by positivity)

private theorem exponential_price_le {a b j d m : ℕ} {H M M₀ : ℝ}
    (hp : a+b ≤ 54) (hH : 0 < H) (hj : (j:ℝ) ≤ H) (hM₀ : 0 ≤ M₀) (hM : M ≤ M₀) :
    exponentialWordPrice d m a b j H M ≤ groupConstant M₀ * d * H^(a+b) /
      ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  have he : Real.exp (2*j*M/H) ≤ Real.exp (2*M₀) := by
    apply Real.exp_le_exp.mpr ((div_le_iff₀ hH).mpr _)
    calc
      2*(j:ℝ)*M ≤ 2*j*M₀ := mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ 2*H*M₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num)) hM₀
      _ = _ := by ring
  have h8 : (8:ℝ)^(1+4*a+2*b) ≤ 8^217 := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (3:ℝ)^b ≤ 3^54 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hf : ((a+b).factorial:ℝ) ≤ (Nat.factorial 54:ℝ) := by exact_mod_cast Nat.factorial_le hp
  unfold exponentialWordPrice
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ((8:ℝ)^(1+4*a+2*b)*4*3^b*((a+b).factorial:ℝ)*Real.exp (2*j*M/H))*d*H^(a+b) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hH.le _)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold groupConstant
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h8 (by norm_num)) h3
        (by positivity) (by positivity)) hf (by positivity) (by positivity)) he (Real.exp_pos _).le (by positivity)

/-- At a fixed native membership of deficit at most six, summing over
physical labels and exceptional tables costs at most three powers of the
common cutoff per unit of deficit and nine boundary powers. -/
theorem bounded_deficit_placement_mass {r c d m n N S z : ℕ} {γ H M₀ : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (hs : ∀ t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0≤ M₀) (hM : FiniteForcing.costMoment γ f ≤ M₀)
    (hH : 1≤ H) (hsH : (S:ℝ)≤ H) (hnH : ((n+1:ℕ):ℝ)≤ H)
    (M : PinMembership r c) (hV : Valid M N z) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hr : ∀i, 3 ≤ (M.rows i).card) (hc : ∀j, 3 ≤ (M.cols j).card) (hz : z ≤ 6) :
    ((d:ℝ)/4)^(z+3) *
      (∑ P : (PinSet r m × PinSet c d) × SharedExceptional M,
        profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
          (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
          (fun u => 1+4*rowCount M u+2*colCount M u) (eightKernel f n)) ≤
      boundedDeficitConstant M₀*(d:ℝ)^4*H^(3*z+9) := by
  classical
  let R := rowCount M
  let C := colCount M
  let G := groupConstant M₀
  let W := fun u => G*(d:ℝ)*H^(R u+C u)
  let U := Real.sqrt (∏u,W u / ((m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ)))
  let D := ((d:ℝ)/4)^(z+3)
  let P := (PinSet r m × PinSet c d) × SharedExceptional M
  have hG : 0 ≤ G := by dsimp only [G,groupConstant]; positivity
  have hH' : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hW u : 0 ≤ W u := by dsimp only [W]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hI : 2*(∑u,R u)+(∑u,C u) ≤ 6*z+18 := hV.incidences
  have hcol : (∑j,(M.cols j).card) = ∑u,C u := by
    simpa only [C,colCount,PinMembership.Cols,←Nat.card_eq_fintype_card] using incidence_sum M.cols
  have hcard : Fintype.card P ≤ (m.descFactorial r*d.descFactorial c)*tableCount := by
    have hr54 : r ≤ 54 := by have := hV.pins; omega
    have ht : Nat.card (SharedExceptional M) ≤ tableCount := by
      apply ((shared_exceptional_card M).trans (min_le_left _ _)).trans
      apply (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right 6561 hr54) 1) _).trans
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.card_eq_fintype_card] at ht
    simpa only [P,Fintype.card_prod,pinSet_card] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_descFactorial m r) (Nat.choose_le_descFactorial d c)) ht
  obtain ⟨hrv,hcv⟩ := valid_triple_pin_volume M hV hr hc
  have hu : D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U) ≤ Real.sqrt (∏u,W u) := by
    have hh := profile_placement_sum_le_dimension M hV hm (by omega) (by omega)
      (fun i => (by decide : 2 ≤ 3).trans (hr i)) (fun i => (by decide : 2 ≤ 3).trans (hc i)) W hW
      (fun _ _ => U) (fun _ _ => le_rfl)
    simpa only [D,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_fin,mul_assoc] using hh
  let v (u : ProfileGroup) (w : Fin (groupLength n u) → f.support) := ∏i, |f (w i).val|
  have hdom u (w : Fin (groupLength n u) → f.support) : (v u w)^2 ≤ (∏i,f (w i).val)^2 := by
    simp only [v,←Finset.abs_prod,sq_abs,le_refl]
  have hsingle (q : P) : profileMass (M.rowPin q.1.1.placement) (M.colPin q.1.2.placement)
      (M.placeTables q.1.1.placement q.1.2.placement q.2.val) (fun u => 1+4*R u+2*C u) (eightKernel f n) ≤ U := by
    have hh := fixed_profile_signed_word_prices hd hγ hcal f hf v M q.1.1.placement q.1.2.placement q.2.val
    change profileMass _ _ _ _ (fun u F => |eightKernel f n u F|) ≤ _ at hh
    simp only [abs_of_nonneg (eightKernel_nonneg f n _ _)] at hh
    apply hh.trans (Real.sqrt_le_sqrt _)
    apply Finset.prod_le_prod₀
    · intro u _
      unfold signedWordPrice
      exact div_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))) (by positivity)
    · intro u _
      have hru := Finset.single_le_sum (f:=R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      have hcu := Finset.single_le_sum (f:=C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      have hj : groupLength n u ≤ n+1 := by unfold groupLength; split <;> omega
      exact (signedWordPrice_le_exponentialWordPrice hγ (groupLength_pos n u) hH' f hv
        (fun t ht => (Nat.cast_le.mpr (hs t ht)).trans hsH) (v u) (hdom u)).trans
        (exponential_price_le (by omega : R u+C u ≤ 54) hH' ((Nat.cast_le.mpr hj).trans hnH) hM₀ hM)
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun (q : P) _ => hsingle q
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right (show (Fintype.card P:ℝ) ≤
    (m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(tableCount:ℝ) by exact_mod_cast hcard) (Real.sqrt_nonneg _))
  have hprod : Real.sqrt (∏u,W u) ≤ G^4*(d:ℝ)^4*H^(3*z+9) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Finset.prod_nonneg fun u _ => hW u)]
    have h8 : Fintype.card ProfileGroup=8 := by decide
    simp only [W,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,
      Finset.prod_const,Finset.card_univ,h8]
    calc
      _ ≤ (G^8*(d:ℝ)^8)*H^(2*(3*z+9)) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) (by positivity)
      _ = _ := by rw [pow_mul' H 2 _]; ring
  calc
    _ ≤ D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(tableCount:ℝ)*U) := mul_le_mul_of_nonneg_left hsum' hD
    _ = (tableCount:ℝ)*(D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U)) := by ring
    _ ≤ (tableCount:ℝ)*(G^4*(d:ℝ)^4*H^(3*z+9)) := mul_le_mul_of_nonneg_left (hu.trans hprod) (Nat.cast_nonneg _)
    _ = _ := by change _ = ((tableCount:ℝ)*G^4)*(d:ℝ)^4*H^(3*z+9); ring

end EllipsoidFitting.Graph.HorizontalPins
