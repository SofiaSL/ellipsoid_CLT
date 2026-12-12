import roadmap.critical_signed_profile
import roadmap.critical_word_volume

/-! # Bounding a fixed profile by the observed volume of all eight words

The squared coefficient mass is evaluated only on the selected total-cost window. The physical row support determines this window after the whole kernel has been formed. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

/-- Pointwise majorant for one profiled word after the observable total-cost
cutoff, with no uniform cutoff on the individual supported trees. -/
private theorem selected_word_price_bound {a b d m N j : ℕ} {γ : ℝ} (hγ : 0≤γ)
    (hj : 0< j) (f : DerivationTree →₀ ℝ) (hv : VerticalTailVariance.orderedMass γ f≤1) :
    let v (w : Fin j → f.support) := if 2*(∑l,(w l).val.cost)+1≤ N then ∏l,|f (w l).val| else 0
    signedWordPrice d m a b j γ f v ≤ recoveredGroupSquare d m N a b := by
  intro v
  let W := Fin j → f.support
  let p (t : f.support) := γ^t.val.cost*(f t.val)^2
  have hp t : 0≤ p t := mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have whole : (∑w : W,∏l,p (w l))≤1 := by
    rw [←Fintype.prod_sum]
    have mass : (∑t,p t)=VerticalTailVariance.orderedMass γ f :=
      Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
    simp only [mass,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    apply pow_le_one₀ _ hv
    rw [←mass]
    exact Finset.sum_nonneg (fun t _ => hp t)
  have term (w : W) :
      (((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)*
        γ^(∑l,(w l).val.cost)*(v w)^2 ≤ (N:ℝ)^(a+b)*∏l,p (w l) := by
    dsimp only [v]
    split_ifs with hw
    · have g := (TerminalChain.word_fourier_geometry hj w).2.2.2
      have hp' : (((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)≤(N:ℝ)^(a+b) := by
        exact_mod_cast (show (wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b≤ N^(a+b) by
          rw [pow_add]
          have hr : (wordShape w).squares≤ N := g.1.trans_le (by omega)
          have hc : (wordShape w).circles≤ N := g.2.trans_le hw
          exact Nat.mul_le_mul ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hr _))
            ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hc _)))
      rw [mul_assoc,←Finset.prod_pow]
      simp only [sq_abs]
      apply (mul_le_mul_of_nonneg_right hp' (mul_nonneg (pow_nonneg hγ _) (Finset.prod_nonneg fun _ _ => sq_nonneg _))).trans_eq
      simp only [p,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    · simp only [zero_pow (by decide : 2≠0),mul_zero]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Finset.prod_nonneg fun _ _ => hp _)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => term w)
  rw [←Finset.mul_sum] at total
  have bound := total.trans (mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg N) _) whole)
  unfold signedWordPrice recoveredGroupSquare
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc _ _ (4*(d:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ)≤4*d)).trans_eq (mul_comm ..)

set_option maxHeartbeats 1200000 in
/-- Eight native source/tail kernels on the *observed* volume window.
This uses no hypothesis on the product of worst-case word length and
largest retained tree. -/
theorem fixed_profile_row_volume_bound {r c d m n N : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hv : VerticalTailVariance.orderedMass γ f≤1)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (T : ExceptionalTables M) :
    let R := fun u => Fintype.card (M.Rows u)
    let C := fun u => Fintype.card (M.Cols u)
    let κ (u : ProfileGroup) (F : FourierIndex d m) := if 2*rowVolume F+1≤ N then eightKernel f n u F else 0
    profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T) (fun u => 1+4*R u+2*C u) κ ≤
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
  apply hb.trans (Real.sqrt_le_sqrt (Finset.prod_le_prod₀ _ _))
  · intro u _
    dsimp only [signedWordPrice]
    exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ _)) (sq_nonneg _)))) (by positivity)
  · exact fun u _ => selected_word_price_bound hγ (groupLength_pos n u) f hv

end EllipsoidFitting.Graph.HorizontalPins
