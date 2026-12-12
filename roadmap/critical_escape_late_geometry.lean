import roadmap.critical_escape_cubic_profile

/-! # Finite word moments at deficit two

A group has at most ten pins at deficit two. A degree-ten tilt controls
every one of those moments using the first and tenth one-letter moments.
The latter costs seven powers of the tree cutoff after using the cubic
moment. Independence lets the tilt be normalized at the level of a single
letter. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open EllipsoidFitting.Roadmap

private theorem one_add_pow_ten {u : ℝ} (hu : 0 ≤ u) :
    (1+u)^10 ≤ 1+8192*(u+u^10) := by
  by_cases h : u ≤ 1
  · have hsum : (∑ i ∈ Finset.range 10, (u+1)^i) ≤ 10*(2:ℝ)^9 := by
      apply (Finset.sum_le_sum (s:=Finset.range 10) (g:=fun _ => (2:ℝ)^9) ?_).trans_eq
      · simp
      · intro i hi
        exact (pow_le_pow_left₀ (by positivity) (by linarith : u+1 ≤ 2) i).trans
          (pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.mp hi; omega : i ≤ 9))
    rw [add_comm 1 u, ←geom_sum_mul_add]
    linarith only [mul_le_mul_of_nonneg_right hsum hu, hu, pow_nonneg hu 10]
  · have hh := pow_le_pow_left₀ (by positivity) (by linarith : 1+u ≤ 2*u) 10
    rw [mul_pow] at hh
    linarith only [hh,hu,pow_nonneg hu 10]

private theorem one_add_sum_le_product {α : Type*} (s : Finset α) (x : α → ℝ) (hx : ∀i,0 ≤ x i) :
    1+∑i∈s,x i ≤ ∏i∈s,(1+x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have h := mul_le_mul_of_nonneg_left ih (by positivity [hx i] : 0 ≤ 1+x i)
    nlinarith only [h,mul_nonneg (hx i) (Finset.sum_nonneg (s:=s) (fun t _ => hx t))]

/-- Product-law word moments through order ten. The scale is determined by
the first and tenth moments of a single letter times the word length. -/
theorem word_cost_power_of_tenth_moment {α : Type*} [Fintype α] (q x : α → ℝ)
    {j p : ℕ} {W : ℝ} (hW : 0 < W) (hp : p ≤ 10) (hx : ∀t,0 ≤ x t)
    (hq : ∀t,0 ≤ q t) (hm : ∑t,q t ≤ 1)
    (hfirst : (j:ℝ)*(∑t,q t*x t) ≤ W)
    (htenth : (j:ℝ)*(∑t,q t*(x t)^10) ≤ W^10) :
    (∑w : Fin j → α,(∏i,q (w i))*(∑i,x (w i))^p) ≤ W^p*Real.exp 16384 := by
  let B : ℝ := 8192*((∑t,q t*x t)/W+(∑t,q t*(x t)^10)/W^10)
  have hletter : (∑t,q t*(1+x t/W)^10) ≤ Real.exp B := by
    calc
      _ ≤ ∑t,(q t+(8192/W)*(q t*x t)+(8192/W^10)*(q t*(x t)^10)) := by
        apply Finset.sum_le_sum
        intro t _
        apply (mul_le_mul_of_nonneg_left (one_add_pow_ten (div_nonneg (hx t) hW.le)) (hq t)).trans_eq
        rw [div_pow]
        ring
      _ = (∑t,q t)+B := by simp only [Finset.sum_add_distrib,B,←Finset.mul_sum]; ring
      _ ≤ Real.exp B := by linarith only [hm,Real.add_one_le_exp B]
  have hjB : (j:ℝ)*B ≤ 16384 := by
    have h₁ := (div_le_one hW).mpr hfirst
    have h₁₀ := (div_le_one (pow_pos hW 10)).mpr htenth
    dsimp only [B]
    rw [mul_left_comm, mul_add, ←mul_div_assoc, ←mul_div_assoc]
    linarith only [h₁,h₁₀]
  have hword (w : Fin j → α) : (∑i,x (w i))^p ≤ W^p*∏i,(1+x (w i)/W)^10 := by
    let y := (∑i,x (w i))/W
    have hy : 0 ≤ y := div_nonneg (Finset.sum_nonneg fun i _ => hx _) hW.le
    have hprod : 1+y ≤ ∏i,(1+x (w i)/W) := by
      simpa only [y,Finset.sum_div] using one_add_sum_le_product Finset.univ (fun i => x (w i)/W) (fun i => div_nonneg (hx _) hW.le)
    have hy10 : y^p ≤ (1+y)^10 :=
      (pow_le_pow_left₀ hy (by linarith) p).trans (pow_le_pow_right₀ (by linarith) hp)
    have h10 := hy10.trans (pow_le_pow_left₀ (by positivity) hprod 10)
    rw [←Finset.prod_pow] at h10
    dsimp only [y] at h10
    rw [div_pow] at h10
    exact ((div_le_iff₀ (pow_pos hW p)).mp h10).trans_eq (mul_comm ..)
  calc
    _ ≤ ∑w : Fin j → α,W^p*(∏i,q (w i)*(1+x (w i)/W)^10) := by
      apply Finset.sum_le_sum
      intro w _
      apply (mul_le_mul_of_nonneg_left (hword w) (Finset.prod_nonneg fun i _ => hq _)).trans_eq
      rw [Finset.prod_mul_distrib]; ring
    _ = W^p*(∑t,q t*(1+x t/W)^10)^j := by rw [←Finset.mul_sum,Fintype.sum_pow]
    _ ≤ W^p*(Real.exp B)^j := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hW.le _)
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => mul_nonneg (hq t) (by positivity [hx t])) hletter j
    _ ≤ _ := by
      rw [←Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hjB) (pow_nonneg hW.le _)


/-- Signed group price at a scale set by the cubic letter moment and the
seventh power of the support cutoff. -/
theorem signedWordPrice_le_binomial {d m a b j S : ℕ} {γ W M₃ : ℝ} (hγ : 0 ≤ γ)
    (hj : 0 < j) (hp : a+b ≤ 10) (f : DerivationTree →₀ ℝ) (hv : orderedMass γ f ≤ 1)
    (hs : ∀t∈f.support,t.cost ≤ S) (v : (Fin j → f.support) → ℝ)
    (hdom : ∀w,(v w)^2 ≤ (∏i,f (w i).val)^2)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 0 < W)
    (hfirst : (j:ℝ)*(1+M₃) ≤ W) (htenth : (j:ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10) :
    signedWordPrice d m a b j γ f v ≤
      8^(1+4*a+2*b)*(4*d)*3^b*W^(a+b)*Real.exp 16384 /
        ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  let q (t : f.support) := γ^t.val.cost*(f t.val)^2
  let x (t : f.support) : ℝ := t.val.cost
  let X (w : Fin j → f.support) := ∑i,(w i).val.cost
  let N (w : Fin j → f.support) := (wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b
  have hq t : 0 ≤ q t := by dsimp [q]; positivity
  have hx t : 0 ≤ x t := Nat.cast_nonneg _
  have hm : ∑t,q t ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hv
  have h₃ : (∑t,q t*(x t)^3) ≤ M₃ :=
    (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^3)).le.trans hM
  have h₁ : (∑t,q t*x t) ≤ 1+M₃ := by
    apply (Finset.sum_le_sum (g:=fun t => q t*(x t)^3) ?_).trans (h₃.trans (by linarith))
    intro t _
    apply mul_le_mul_of_nonneg_left _ (hq t)
    have h : (1:ℝ) ≤ x t := by dsimp only [x]; exact_mod_cast t.val.cost_pos
    simpa only [pow_one] using pow_le_pow_right₀ h (by decide : 1 ≤ 3)
  have h₁₀ : (∑t,q t*(x t)^10) ≤ (1+M₃)*((S:ℝ)+1)^7 := by
    calc
      _ ≤ ∑t,(q t*(x t)^3)*((S:ℝ)+1)^7 := by
        apply Finset.sum_le_sum
        intro t _
        have ht : x t ≤ (S:ℝ)+1 := (Nat.cast_le.mpr (hs _ t.property)).trans (by linarith)
        rw [show (x t)^10 = (x t)^3*(x t)^7 by ring,←mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx t) ht _) (by positivity [hq t,hx t])
      _ ≤ _ := by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (h₃.trans (by linarith)) (by positivity)
  have he := word_cost_power_of_tenth_moment q x hW hp hx hq hm
    ((mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg j)).trans hfirst)
    ((mul_le_mul_of_nonneg_left h₁₀ (Nat.cast_nonneg j)).trans ((mul_assoc ..).symm.trans_le htenth))
  have hQ w : γ^(X w)*(v w)^2 ≤ ∏i,q (w i) := by
    apply (mul_le_mul_of_nonneg_left (hdom w) (pow_nonneg hγ _)).trans_eq
    simp only [q,Finset.prod_mul_distrib,←Finset.prod_pow,←Finset.prod_pow_eq_pow_sum,X]
  have hN (w : Fin j → f.support) : (N w:ℝ) ≤ (3:ℝ)^b*(X w:ℝ)^(a+b) := by
    have hpos : 0 < X w := Finset.sum_pos (fun i _ => (w i).val.cost_pos)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0,hj⟩⟩)
    obtain ⟨hr,hc⟩ := (TerminalChain.word_fourier_geometry hj w).2.2.2
    change (wordShape w).squares = X w at hr
    change (wordShape w).circles = 2*X w+1 at hc
    suffices h : N w ≤ 3^b*(X w)^(a+b) by exact_mod_cast h
    dsimp only [N]; rw [hr,hc]
    apply (Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) ((Nat.descFactorial_le_pow _ _).trans
      (Nat.pow_le_pow_left (by omega : 2*X w+1 ≤ 3*X w) b))).trans_eq
    rw [pow_add,mul_pow]; ring
  have hprice : ∑w,(N w:ℝ)*γ^(X w)*(v w)^2 ≤ 3^b*(W^(a+b)*Real.exp 16384) := by
    calc
      _ ≤ ∑w,3^b*((∏i,q (w i))*(X w:ℝ)^(a+b)) := by
        apply Finset.sum_le_sum
        intro w _
        rw [mul_assoc (N w:ℝ)]
        exact (mul_le_mul (hN w) (hQ w) (by positivity) (by positivity)).trans_eq (by ring)
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [X,x,Nat.cast_sum] using he
  unfold signedWordPrice
  apply div_le_div_of_nonneg_right _ (by positivity)
  change 8^(1+4*a+2*b)*((4*d)*∑w,(N w:ℝ)*γ^(X w)*(v w)^2) ≤ _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprice (by positivity)) (by positivity)).trans_eq (by ring)


open private tableCount from roadmap.critical_profile_bounded_deficit
open private incidence_sum from roadmap.critical_profile_placement_mass

private noncomputable def binomialGroupConstant : ℝ := 8^41*4*3^10*Real.exp 16384

/-- Uniform constant in the placement bound at deficit two. -/
noncomputable def binomialDeficitConstant : ℝ := (tableCount:ℝ)*binomialGroupConstant^4

theorem binomialDeficitConstant_nonneg : 0 ≤ binomialDeficitConstant := by
  unfold binomialDeficitConstant binomialGroupConstant
  positivity

/-- Incidences remaining in a group when a head word can pay for `h` pins
from the cost moments of its single tree. -/
def groupIncidencePower (h : ℕ) (u : ProfileGroup) (pins : ℕ) : ℕ :=
  pins - (if u.2 then h else 0)

/-- Total pin powers after the discount on each of the four heads. -/
def profileIncidencesWithHeads {r c : ℕ} (h : ℕ) (M : PinMembership r c) : ℕ :=
  ∑u,groupIncidencePower h u (rowCount M u+colCount M u)

@[simp] theorem profileIncidencesWithHeads_zero {r c : ℕ} (M : PinMembership r c) :
    profileIncidencesWithHeads 0 M = ∑u,(rowCount M u+colCount M u) := by
  simp [profileIncidencesWithHeads,groupIncidencePower]

private theorem head_prices_of_cutoff {h S : ℕ} {W M₃ Q : ℝ} (hW : 1 ≤ W) (hM₀ : 0 ≤ M₃)
    (hhead : h=0 ∨ h≤3 ∧ (S:ℝ)≤ W ∧ M₃≤ Q) :
    h=0 ∨ ∀ p : ℕ,p ≤ 10 → (S:ℝ)^(p-3)*M₃ ≤ Q*W^(p-h) := by
  rcases hhead with hz | ⟨hh,hSW,hM₃⟩
  · exact Or.inl hz
  · refine Or.inr (fun p _ => ?_)
    rw [mul_comm Q]
    exact mul_le_mul ((pow_le_pow_left₀ (Nat.cast_nonneg _) hSW _).trans (pow_le_pow_right₀ hW (by omega)))
      hM₃ hM₀ (by positivity [zero_le_one.trans hW])

/-- Price every incidence of a tail word and use up to the first three
cost moments in each length-one head. The common factor `Q` absorbs the
one-tree moment in the head estimate. -/
theorem binomial_deficit_two_placement_mass_of_head_prices {h k r c d m n N S : ℕ} {γ M₃ W Q : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (M : PinMembership r c) (hV : Valid M N 2) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hr : ∀i, 3 ≤ (M.rows i).card) (hc : ∀j, 3 ≤ (M.cols j).card)
    (hQ : 1 ≤ Q) (hhead : h=0 ∨ ∀ p : ℕ, p ≤ 10 → (S:ℝ)^(p-3)*M₃ ≤ Q*W^(p-h))
    (hi : profileIncidencesWithHeads h M ≤ k) :
    ((d:ℝ)/4)^5 *
      (∑P : (PinSet r m × PinSet c d) × SharedExceptional M,
        profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
          (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
          (fun u => 1+4*rowCount M u+2*colCount M u) (eightKernel f n)) ≤
      binomialDeficitConstant*Q^2*(d:ℝ)^4*(Real.sqrt W)^k := by
  classical
  let R := rowCount M
  let C := colCount M
  let G := binomialGroupConstant
  let e (u : ProfileGroup) : ℕ := if u.2 then 1 else 0
  let A (u : ProfileGroup) := G*Q^(e u)*(d:ℝ)*W^(groupIncidencePower h u (R u+C u))
  let U := Real.sqrt (∏u,A u/((m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ)))
  let D := ((d:ℝ)/4)^5
  let P := (PinSet r m × PinSet c d) × SharedExceptional M
  have hG : 0 ≤ G := by dsimp only [G,binomialGroupConstant]; positivity [zero_le_one.trans hQ]
  have hA u : 0 ≤ A u := by dsimp only [A]; positivity [zero_le_one.trans hW]
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hpin := valid_triple_pin_count M hV hr hc
  have hcol : (∑j,(M.cols j).card) = ∑u,C u := by
    simpa only [C,colCount,PinMembership.Cols,←Nat.card_eq_fintype_card] using incidence_sum M.cols
  have hI : 2*(∑u,R u)+(∑u,C u) ≤ 30 := hV.incidences
  have hcard : Fintype.card P ≤ (m.descFactorial r*d.descFactorial c)*tableCount := by
    have ht : Nat.card (SharedExceptional M) ≤ tableCount := by
      apply ((shared_exceptional_card M).trans (min_le_left _ _)).trans
      apply (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right 6561 (by omega : r ≤ 54)) 1) _).trans
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.card_eq_fintype_card] at ht
    simpa only [P,Fintype.card_prod,pinSet_card] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_descFactorial m r) (Nat.choose_le_descFactorial d c)) ht
  obtain ⟨hrv,hcv⟩ := valid_triple_pin_volume M hV hr hc
  have hplacement : D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U) ≤ Real.sqrt (∏u,A u) := by
    have hh := profile_placement_sum_le_dimension M hV hm (by omega) (by omega)
      (fun i => (by decide : 2 ≤ 3).trans (hr i)) (fun i => (by decide : 2 ≤ 3).trans (hc i)) A hA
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
      have hru : R u ≤ r := by
        simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin r => u ∈ M.rows i)
      have hcu : C u ≤ c := by
        simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin c => u ∈ M.cols i)
      have hj : groupLength n u ≤ n+1 := by unfold groupLength; split <;> omega
      have hjM := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr hj) (by linarith : 0 ≤ 1+M₃)
      have h8 : (8:ℝ)^(1+4*R u+2*C u) ≤ 8^41 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (3:ℝ)^(C u) ≤ 3^10 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hc₀ := mul_le_mul h8 h3 (by positivity) (by positivity)
      by_cases hfree : u.2 = true ∧ h ≠ 0
      · have hbudget := hhead.resolve_left hfree.2 (R u+C u) (by omega)
        have hheadlen : groupLength n u = 1 := by simp [groupLength,hfree.1]
        have hexp := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 16384)
        apply (signedWordPrice_le_cubic hγ (groupLength_pos n u) f hv hs (v u) (hdom u) hM).trans
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [hheadlen,Nat.cast_one,one_pow,mul_one]
        calc
          _ = (8^(1+4*R u+2*C u)*3^(C u))*((4*d)*((S:ℝ)^(R u+C u-3)*M₃)) := by ring
          _ ≤ (8^41*3^10)*((4*d)*(Q*W^(R u+C u-h))) := mul_le_mul hc₀
            (mul_le_mul_of_nonneg_left hbudget (by positivity)) (by positivity) (by positivity)
          _ ≤ (8^41*3^10)*((4*d)*(Q*W^(R u+C u-h)))*Real.exp 16384 :=
            le_mul_of_one_le_right (by positivity [zero_le_one.trans hQ,zero_le_one.trans hW]) hexp
          _ = _ := by simp only [A,G,e,binomialGroupConstant,groupIncidencePower,hfree.1,ite_true,pow_one]; ring
      · have hpow : groupIncidencePower h u (R u+C u) = R u+C u := by
          by_cases hh : h=0
          · simp [groupIncidencePower,hh]
          · have hu := Bool.eq_false_iff.mpr (fun hu => hfree ⟨hu,hh⟩)
            simp [groupIncidencePower,hu]
        apply (signedWordPrice_le_binomial hγ (groupLength_pos n u) (by omega : R u+C u ≤ 10)
          f hv hs (v u) (hdom u) hM (zero_lt_one.trans_le hW) (hjM.trans hfirst)
          ((mul_le_mul_of_nonneg_right hjM (by positivity : 0 ≤ ((S:ℝ)+1)^7)).trans htenth)).trans
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp only [A,G,binomialGroupConstant]
        rw [hpow]
        calc
          _ = (8^(1+4*R u+2*C u)*3^(C u))*((4*d)*W^(R u+C u)*Real.exp 16384) := by ring
          _ ≤ (8^41*3^10)*((4*d)*W^(R u+C u)*Real.exp 16384) := mul_le_mul_of_nonneg_right hc₀
            (by positivity [zero_le_one.trans hW])
          _ ≤ (8^41*3^10)*((4*d)*W^(R u+C u)*Real.exp 16384)*Q^(e u) := le_mul_of_one_le_right
            (by positivity [zero_le_one.trans hW]) (one_le_pow₀ hQ)
          _ = _ := by ring
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun (q : P) _ => hsingle q
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right (show (Fintype.card P:ℝ) ≤
    (m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(tableCount:ℝ) by exact_mod_cast hcard) (Real.sqrt_nonneg _))
  have hprod : Real.sqrt (∏u,A u) ≤ G^4*Q^2*(d:ℝ)^4*(Real.sqrt W)^k := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity [zero_le_one.trans hW])).mp
    rw [Real.sq_sqrt (Finset.prod_nonneg fun u _ => hA u)]
    have h8 : Fintype.card ProfileGroup=8 := by decide
    have he4 : ∑u,e u = 4 := by decide
    simp only [A,he4,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_const,Finset.card_univ,h8]
    calc
      _ ≤ (G^8*Q^4*(d:ℝ)^8)*W^k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hi) (by positivity)
      _ = _ := by
        have he : ((Real.sqrt W)^k)^2 = W^k := by
          rw [←pow_mul,pow_mul' (Real.sqrt W) k 2,Real.sq_sqrt (zero_le_one.trans hW)]
        rw [mul_pow (G^4*Q^2*(d:ℝ)^4) ((Real.sqrt W)^k),he]
        ring
  calc
    _ ≤ D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(tableCount:ℝ)*U) := mul_le_mul_of_nonneg_left hsum' hD
    _ = (tableCount:ℝ)*(D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U)) := by ring
    _ ≤ (tableCount:ℝ)*(G^4*Q^2*(d:ℝ)^4*(Real.sqrt W)^k) := mul_le_mul_of_nonneg_left (hplacement.trans hprod) (Nat.cast_nonneg _)
    _ = _ := by dsimp only [G,binomialDeficitConstant]; ring

/-- Price every incidence of a tail word and use up to the first three
cost moments in each length-one head. The common factor `Q` absorbs the
one-tree moment in the head estimate. -/
theorem binomial_deficit_two_placement_mass_of_head_budget {h k r c d m n N S : ℕ} {γ M₃ W Q : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (M : PinMembership r c) (hV : Valid M N 2) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hr : ∀i, 3 ≤ (M.rows i).card) (hc : ∀j, 3 ≤ (M.cols j).card)
    (hQ : 1 ≤ Q) (hhead : h=0 ∨ h≤3 ∧ (S:ℝ)≤ W ∧ M₃≤ Q)
    (hi : profileIncidencesWithHeads h M ≤ k) :
    ((d:ℝ)/4)^5 *
      (∑P : (PinSet r m × PinSet c d) × SharedExceptional M,
        profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
          (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
          (fun u => 1+4*rowCount M u+2*colCount M u) (eightKernel f n)) ≤
      binomialDeficitConstant*Q^4*(d:ℝ)^4*(Real.sqrt W)^k := by
  apply (binomial_deficit_two_placement_mass_of_head_prices hd hγ hcal f hf hs hv hM₀ hM hW hfirst htenth
    M hV hm hmN hdN hr hc hQ (head_prices_of_cutoff hW hM₀ hhead) hi).trans
  have hc := binomialDeficitConstant_nonneg
  gcongr
  decide

/-- Each actual pin incidence costs a square root of the common word scale.
The bound retains this factor when the number of incidences is odd. -/
theorem binomial_deficit_two_placement_mass_of_incidences {k r c d m n N S : ℕ} {γ M₃ W : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (M : PinMembership r c) (hV : Valid M N 2) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hr : ∀i, 3 ≤ (M.rows i).card) (hc : ∀j, 3 ≤ (M.cols j).card)
    (hi : (∑u,(rowCount M u+colCount M u)) ≤ k) :
    ((d:ℝ)/4)^5 *
      (∑P : (PinSet r m × PinSet c d) × SharedExceptional M,
        profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
          (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
          (fun u => 1+4*rowCount M u+2*colCount M u) (eightKernel f n)) ≤
      binomialDeficitConstant*(d:ℝ)^4*(Real.sqrt W)^k := by
  have h := binomial_deficit_two_placement_mass_of_head_budget hd hγ hcal f hf hs hv hM₀ hM hW
    hfirst htenth M hV hm hmN hdN hr hc (le_refl (1:ℝ)) (Or.inl rfl)
    (show profileIncidencesWithHeads 0 M ≤ k by simpa only [profileIncidencesWithHeads_zero] using hi)
  simpa only [one_pow,mul_one] using h

/-- Eight groups have at most thirty pin incidences at deficit two. A
common word-moment scale `W` therefore occurs to power fifteen after
summing physical placements. -/
theorem binomial_deficit_two_placement_mass {r c d m n N S : ℕ} {γ M₃ W : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (M : PinMembership r c) (hV : Valid M N 2) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hr : ∀i, 3 ≤ (M.rows i).card) (hc : ∀j, 3 ≤ (M.cols j).card) :
    ((d:ℝ)/4)^5 *
      (∑P : (PinSet r m × PinSet c d) × SharedExceptional M,
        profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
          (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
          (fun u => 1+4*rowCount M u+2*colCount M u) (eightKernel f n)) ≤
      binomialDeficitConstant*(d:ℝ)^4*W^15 := by
  have hi : (∑u,(rowCount M u+colCount M u)) ≤ 30 := by
    rw [Finset.sum_add_distrib]
    have h := hV.incidences
    omega
  have h := binomial_deficit_two_placement_mass_of_incidences hd hγ hcal f hf hs hv hM₀ hM hW
    hfirst htenth M hV hm hmN hdN hr hc hi
  rwa [show (30:ℕ) = 2*15 by decide,pow_mul,Real.sq_sqrt (zero_le_one.trans hW)] at h

/-- Use three incidences per exceptional row in both the weighted budget
and the exact surplus identity. In particular, memberships with
`r + 2*c ≤ 5` or five exceptional rows have at most fifteen incidences. -/
theorem deficit_two_incidence_budget {r c N : ℕ} (M : PinMembership r c)
    (hV : Valid M N 2) (hr : ∀i,3 ≤ (M.rows i).card) :
    (∑u,(rowCount M u+colCount M u)) ≤ min (30-3*r) (10+r+2*c) := by
  have hr' := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hr i
  have he : (∑i,(M.rows i).card) = ∑u,rowCount M u := by
    simpa only [rowCount,PinMembership.Rows,←Nat.card_eq_fintype_card] using incidence_sum M.rows
  rw [he] at hr'
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hr'
  rw [Finset.sum_add_distrib]
  have hi := hV.incidences
  have hs := hV.surplus
  omega

/-- Five exceptional rows exhaust the deficit-two incidence budget. -/
theorem deficit_two_incidences_of_five_rows {r c N : ℕ} (M : PinMembership r c)
    (hV : Valid M N 2) (hr : ∀i,3 ≤ (M.rows i).card) (hfive : 5 ≤ r) :
    (∑u,(rowCount M u+colCount M u)) ≤ 15 := by
  have h := deficit_two_incidence_budget M hV hr
  omega

end EllipsoidFitting.Graph.HorizontalPins
