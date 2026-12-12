import roadmap.critical_observed_profile

/-! # Four source addresses paid by the first tree cost moment -/

namespace EllipsoidFitting.Graph.HorizontalPins
open scoped Classical BigOperators
open Quantitative ProperRecursion OriginalEstimatesProof
open private selected_word_price_bound from roadmap.critical_observed_profile
/-- The actual exceptional address on a single-tree source can be paid
by its first cost moment. Only the other prescribed addresses cost a
power of the full volume window. -/
theorem source_pin_cost_saving {d m a b N : ℕ} (hab : 1≤ a+b) {γ : ℝ} (hγ : 0≤γ)
    (f : DerivationTree →₀ ℝ) :
    let v (w : Fin 1 → f.support) := if 2*(∑l,(w l).val.cost)+1≤ N then ∏l,|f (w l).val| else 0
    (N:ℝ)*signedWordPrice d m a b 1 γ f v ≤
      (3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ))*recoveredGroupSquare d m N a b := by
  intro v
  let w₀ (w : Fin 1 → f.support) := w 0
  let p (t : f.support) := γ^t.val.cost*(f t.val)^2
  have hp t : 0≤ p t := mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have price (w : Fin 1 → f.support) :
      (N:ℝ)*((((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)*
        γ^(∑l,(w l).val.cost)*(v w)^2) ≤ (N:ℝ)^(a+b)*(3*(p (w 0)*((w 0).val.cost:ℝ))) := by
    have g := (TerminalChain.word_fourier_geometry (by decide : 0<1) w).2.2.2
    dsimp only [v]
    rw [Fin.sum_univ_one,Fin.prod_univ_one]
    simp only [Fin.sum_univ_one] at g
    by_cases hn : 2*(w 0).val.cost+1≤ N
    · rw [ite_eq_left hn,sq_abs]
      let C := (w 0).val.cost
      have hc : 0< C := (w 0).val.cost_pos
      have num : (wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b≤3*C*N^(a+b-1) := by
        calc _ ≤ (2*C+1)^a*(2*C+1)^b := Nat.mul_le_mul
                 ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (g.1.le.trans (by dsimp [C];omega)) _))
                 ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left g.2.le _))
             _ = (2*C+1)^(a+b) := (pow_add ..).symm
             _ = (2*C+1)*(2*C+1)^(a+b-1) := by nth_rw 1 [show a+b=1+(a+b-1) by omega];rw [pow_add,pow_one]
             _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hn _)
      have hreal : (((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)≤
          3*(C:ℝ)*(N:ℝ)^(a+b-1) := by exact_mod_cast num
      rw [mul_assoc _ (γ^_),show γ^(w 0).val.cost*(f (w 0).val)^2=p (w 0) by rfl]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hreal (hp _)) (Nat.cast_nonneg _)).trans_eq
      have cut : (N:ℝ)^(a+b)=(N:ℝ)*(N:ℝ)^(a+b-1) := by nth_rw 1 [show a+b=1+(a+b-1) by omega];rw [pow_add,pow_one]
      rw [cut];dsimp only [C];ring
    · rw [ite_eq_right hn]
      simp only [zero_pow (by decide : 2≠0),mul_zero]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (by norm_num) (mul_nonneg (hp _) (Nat.cast_nonneg _)))
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => price w)
  rw [←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at sum
  have one : (∑w : Fin 1 → f.support,p (w 0)*((w 0).val.cost:ℝ))=∑t : f.support,p t*(t.val.cost:ℝ) := by
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) f.support)
    intro w
    rfl
  rw [one] at sum
  unfold signedWordPrice recoveredGroupSquare
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc _ = (8^(1+4*a+2*b)*(4*(d:ℝ)))*((N:ℝ)*∑w : Fin 1 → f.support,
        (((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)*γ^(∑l,(w l).val.cost)*(v w)^2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left sum (by positivity)
       _ = _ := by dsimp only [p];ring

/-- Paying one prescribed coordinate of each of the four sources removes
two powers of the common word volume from the four-copy trace estimate. -/
theorem four_source_sqrt_saving {N K : ℝ} (hN : 0≤ N) (hK : 0≤ K) (A B : ProfileGroup → ℝ)
    (hA : ∀u,0≤ A u) (hB : ∀u,0≤ B u)
    (tail : ∀i,A (i,false)≤ B (i,false)) (src : ∀i,N*A (i,true)≤ K*B (i,true)) :
    N^2*Real.sqrt (∏u,A u)≤ K^2*Real.sqrt (∏u,B u) := by
  have h (i : Fin 4) : N*∏b : Bool,A (i,b) ≤ K*∏b : Bool,B (i,b) := by
    rw [Fintype.prod_bool,Fintype.prod_bool]
    calc _ = (N*A (i,true))*A (i,false) := by ring
         _ ≤ (K*B (i,true))*B (i,false) := mul_le_mul (src i) (tail i) (hA _) (mul_nonneg hK (hB _))
         _ = _ := by ring
  have H := Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ => mul_nonneg hN (Finset.prod_nonneg fun _ _ => hA _)) (fun i _ => h i)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,←Fintype.prod_prod_type,←Fintype.prod_prod_type] at H
  apply (sq_le_sq₀ (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mp
  simp only [mul_pow,Real.sq_sqrt (Finset.prod_nonneg fun _ _ => hA _),Real.sq_sqrt (Finset.prod_nonneg fun _ _ => hB _),
    ←pow_mul]
  exact H

set_option maxHeartbeats 1200000 in
/-- Eight native source/tail kernels on the *observed* volume window.
This uses no hypothesis on the product of worst-case word length and
largest retained tree. -/
theorem fixed_profile_source_saving {r c d m n N : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hv : VerticalTailVariance.orderedMass γ f≤1)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (T : ExceptionalTables M)
    (hsource : ∀i,1≤ rowCount M (i,true)+colCount M (i,true)) :
    let R := fun u => Fintype.card (M.Rows u)
    let C := fun u => Fintype.card (M.Cols u)
    let κ (u : ProfileGroup) (F : FourierIndex d m) := if 2*rowVolume F+1≤ N then eightKernel f n u F else 0
    (N:ℝ)^2*profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T) (fun u => 1+4*R u+2*C u) κ ≤
      (3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ))^2*
        Real.sqrt (∏u,recoveredGroupSquare d m N (R u) (C u)) := by
  intro R C κ
  let v (u : ProfileGroup) (w : Fin (groupLength n u) → f.support) :=
    if 2*(∑l,(w l).val.cost)+1≤ N then ∏l,|f (w l).val| else 0
  have eq (u : ProfileGroup) (F : FourierIndex d m) : |groupKernel wordShape
      (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1) (v u) F|=κ u F := by
    have eq := word_cost_filter_commutes (groupLength_pos n u) (fun w : Fin (groupLength n u) → f.support => ∏l,|f (w l).val|)
      (fun q => 2*q+1≤ N) F
    let P (q : ℕ) : Prop := 2*q+1≤ N
    have hv' : v u=(fun w : Fin (groupLength n u) → f.support =>
        @ite ℝ (P (∑l,(w l).val.cost)) (Classical.propDecidable _) (∏l,|f (w l).val|) 0) := by
      funext w
      by_cases h : 2*(∑l,(w l).val.cost)+1≤ N <;> simp [v,P,h]
    have he : groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1) (v u) F=κ u F := by
      rw [hv']
      apply eq.trans
      dsimp only [κ]
      split_ifs <;> first | rfl | omega
    rw [he,abs_of_nonneg]
    dsimp only [κ]
    split_ifs
    · exact eightKernel_nonneg f n _ _
    · exact le_rfl
  have hb := fixed_profile_signed_word_prices (n:=n) hd hγ hcal f hf v M rs cs T
  simp only [eq] at hb
  let A (u : ProfileGroup) := signedWordPrice d m (R u) (C u) (groupLength n u) γ f (v u)
  let B (u : ProfileGroup) := recoveredGroupSquare d m N (R u) (C u)
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg (N:ℝ))).trans
  apply four_source_sqrt_saving (Nat.cast_nonneg _) (by positivity) A B
  · intro u
    dsimp only [A,signedWordPrice]
    exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ _)) (sq_nonneg _)))) (by positivity)
  · intro u
    dsimp only [B,recoveredGroupSquare];positivity
  · exact fun i => selected_word_price_bound hγ (groupLength_pos n (i,false)) f hv
  · exact fun i => source_pin_cost_saving (d:=d) (m:=m) (N:=N) (hsource i) hγ f

end EllipsoidFitting.Graph.HorizontalPins
