import roadmap.critical_escape_late_cost
import roadmap.critical_escape_strata_extension
import roadmap.critical_signed_profile

/-! # Native profile prices at the localized physical word volume

A word passing the volume filter has at most `N` choices for each pin. Its
signed square price therefore obeys the recovered group bound at `N`. Summing
the eight masked kernels through their sorted profiles gives a geometric
deficit tail with first term proportional to `N^30/d^6` at deficit seven. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments HorizontalPins VerticalTailVariance
open private geometric_sector_price from roadmap.critical_escape_strata_extension

/-- A cutoff on the whole word suffices for all falling-factorial pin prices. -/
theorem signed_word_price_of_volume {d m j a b N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hj : 0 < j)
    (f : DerivationTree →₀ ℝ) (hv : orderedMass γ f ≤ 1) (v : (Fin j → f.support) → ℝ)
    (hdom : ∀ w, (v w)^2 ≤ (∏ i, f (w i).val)^2)
    (hvol : ∀ w, v w ≠ 0 → 2*(∑ i,(w i).val.cost)+1 ≤ N) :
    signedWordPrice d m a b j γ f v ≤ recoveredGroupSquare d m N a b := by
  let q := fun t : DerivationTree => γ^t.cost*(f t)^2
  have hfull : ∑ w : Fin j → f.support, ∏ i,q (w i).val ≤ 1 := by
    have he : (orderedMass γ f)^j = ∑ w : Fin j → f.support, ∏ i,q (w i).val := by
      change (∑ t ∈ f.support,q t)^j = _
      rw [←Finset.sum_coe_sort f.support q,Fintype.sum_pow]
    rw [←he]
    exact pow_le_one₀ (Finset.sum_nonneg fun _ _ => by positivity) hv
  have hterm (w : Fin j → f.support) :
      (((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ)*
        γ^(∑i,(w i).val.cost)*(v w)^2 ≤ (N:ℝ)^(a+b)*∏i,q (w i).val := by
    by_cases hz : v w = 0
    · simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by dsimp [q]; positivity)
    obtain ⟨hr,hc⟩ := (TerminalChain.word_fourier_geometry hj w).2.2.2
    change (wordShape w).squares = ∑i,(w i).val.cost at hr
    change (wordShape w).circles = 2*(∑i,(w i).val.cost)+1 at hc
    have hn := hvol w hz
    have hrN : (wordShape w).squares ≤ N := by omega
    have hcN : (wordShape w).circles ≤ N := by omega
    have hpin : (wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b ≤ N^(a+b) := by
      rw [pow_add]
      exact Nat.mul_le_mul ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left hrN _))
        ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left hcN _))
    have hq : γ^(∑i,(w i).val.cost)*(v w)^2 ≤ ∏i,q (w i).val := by
      apply (mul_le_mul_of_nonneg_left (hdom w) (pow_nonneg hγ _)).trans_eq
      simp only [q,Finset.prod_mul_distrib,← Finset.prod_pow,← Finset.prod_pow_eq_pow_sum]
    rw [mul_assoc]
    exact mul_le_mul (by exact_mod_cast hpin) hq (by positivity) (by positivity)
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => hterm w)
  rw [←Finset.mul_sum] at hsum
  have hfinal := hsum.trans ((mul_le_mul_of_nonneg_left hfull (by positivity : 0 ≤ (N:ℝ)^(a+b))).trans_eq (mul_one _))
  unfold signedWordPrice recoveredGroupSquare
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfinal (by positivity : (0:ℝ) ≤ 4*d))
    (by positivity : (0:ℝ) ≤ 8^(1+4*a+2*b))).trans_eq
  ring

/-- Geometric bound from any starting deficit between two and seven. -/
theorem volume_sorted_geometric_from {d m n z N q : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hv : orderedMass γ f ≤ 1)
    (hcap : 2*recoveredProfileConstant*(N:ℝ)^4 ≤ d) (hq2 : 2 ≤ q) (hq7 : q ≤ 7) (hqz : q ≤ z) :
    16*16^(12*z+36)*(∑ Q : SortedSharedProfile z m d,
      sortedMaskedProfileMass N f n (groupVolumeMask N) Q) ≤
      ((2:ℝ)^(q-2)*recoveredProfileConstant^(q+3)*(N:ℝ)^(3*q+9)/(d:ℝ)^(q-1))*(1/2:ℝ)^(z-2) := by
  let B := recoveredProfileConstant
  let V := (N:ℝ)^(max (3*z+9) (4*z+2))
  let P : GroupMask f n := groupVolumeMask N
  let v := maskedGroupAmplitude f n P
  have hprice (u : ProfileGroup) (a b : ℕ) :
      signedWordPrice d m a b (groupLength n u) γ f (v u) ≤ recoveredGroupSquare d m N a b := by
    apply signed_word_price_of_volume hγ (groupLength_pos n u) f hv (v u) (maskedGroupAmplitude_sq_le P u)
    intro w hw
    by_contra h
    exact hw (by change maskedGroupAmplitude f n P u w = 0; rw [maskedGroupAmplitude,ite_eq_right (show ¬P u w from h)])
  have hsum := sum_sorted_profile_prices (d:=d) (m:=m) (z:=z)
    (sortedMaskedProfileMass N f n P) (V:=V) (by dsimp [V]; positivity) (by
      intro r c M
      by_cases hfit : Valid M N z ∧ TriplePins M
      · simp only [sortedMaskedProfileMass,ite_eq_left hfit]
        apply placement_mass_of_group_prices hN (maskedGroupKernel f n P) M hfit.1 hm hmN hdN hfit.2.1 hfit.2.2
        intro rs cs T
        apply (fixed_profile_signed_word_prices hd hγ hcal f hf v M rs cs T).trans (Real.sqrt_le_sqrt _)
        apply Finset.prod_le_prod₀ _ (fun u _ => hprice u _ _)
        intro u _
        unfold signedWordPrice
        positivity
      · simp only [sortedMaskedProfileMass,ite_eq_right hfit, Finset.sum_const_zero,mul_zero]
        dsimp only [V]; positivity)
  have hvpow : max (3*z+9) (4*z+2) ≤ (3*q+9)+4*(z-q) := by omega
  have hB : 0 ≤ B := by unfold B recoveredProfileConstant; positivity
  have hdom := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr hN : (1:ℝ) ≤ N) hvpow)
    (show 0 ≤ B^(z+3)*(d:ℝ)^4 by positivity)
  have h := geometric_sector_price (a:=q) (v:=3*q+9) (k:=4) (D:=1)
    hd hq2 hqz hB zero_le_one (Nat.cast_nonneg N) hcap
    (by simpa only [one_mul,B,V] using hsum.trans hdom)
  simpa only [B,mul_one] using h

/-- Absolute sorted mass per deficit for the physical volume filter. -/
theorem volume_sorted_geometric {d m n z N : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hv : orderedMass γ f ≤ 1)
    (hcap : 2*recoveredProfileConstant*(N:ℝ)^4 ≤ d) (hz : 7 ≤ z) :
    16*16^(12*z+36)*(∑ Q : SortedSharedProfile z m d,
      sortedMaskedProfileMass N f n (groupVolumeMask N) Q) ≤
      (32*recoveredProfileConstant^10*(N:ℝ)^30/(d:ℝ)^6)*(1/2:ℝ)^(z-2) := by
  have h := volume_sorted_geometric_from (n:=n) hd hN hm hmN hdN hγ hcal f hf hv hcap
    (by decide : 2 ≤ 7) (le_refl 7) hz
  simpa only [show (2:ℝ)^(7-2:ℕ)=32 by norm_num,show 7-1=6 by decide] using h

end EllipsoidFitting.Roadmap.ProfileEscape
