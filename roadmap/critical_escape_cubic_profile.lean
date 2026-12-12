import roadmap.critical_profile_bounded_deficit

/-! # Full deficit-two profiles with the cubic tree-cost moment

The cubic moment pays for the first three pins in each group. At
deficit two the remaining pins cost at most eleven powers of the tree
cutoff after taking the square root across all eight groups. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open EllipsoidFitting.Roadmap

/-- Moment of the entire word under a subprobability product law. -/
theorem word_cost_power {ι : Type*} [Fintype ι] (j k : ℕ) (q c : ι → ℝ)
    (hq : ∀i,0 ≤ q i) (hc : ∀i,0 ≤ c i) (hm : ∑i,q i ≤ 1) :
    (∑w : Fin j → ι, (∏i,q (w i))*(∑i,c (w i))^(k+1)) ≤ (j:ℝ)^(k+1)*∑i,q i*(c i)^(k+1) := by
  classical
  let m := ∑t,q t*(c t)^(k+1)
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (pow_nonneg (hc i) _)
  have hslot (i : Fin j) : (∑w : Fin j → ι, (∏l,q (w l))*c (w i)^(k+1)) ≤ m := by
    let F (l : Fin j) (t : ι) := q t * (if l=i then c t^(k+1) else 1)
    have he (w : Fin j → ι) : (∏l,F l (w l)) = (∏l,q (w l))*c (w i)^(k+1) := by
      simp only [F,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
    simp_rw [←he]
    rw [←Fintype.prod_sum,←Finset.mul_prod_erase Finset.univ (fun l => ∑t,F l t) (Finset.mem_univ i)]
    simp only [F,ite_true]
    apply mul_le_of_le_one_right hm0
    apply Finset.prod_le_one₀
    · intro l _
      exact Finset.sum_nonneg fun t _ => mul_nonneg (hq t) (by split <;> positivity [hc t])
    · intro l hl
      simpa only [ite_eq_right (Finset.ne_of_mem_erase hl),mul_one] using hm
  calc
    _ ≤ ∑w : Fin j → ι,(∏i,q (w i))*((j:ℝ)^k*∑i,c (w i)^(k+1)) := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hq _)
      simpa only [Finset.card_univ,Fintype.card_fin] using
        pow_sum_le_card_mul_sum_pow (s:=(Finset.univ:Finset (Fin j))) (fun i _ => hc (w i)) k
    _ = (j:ℝ)^k*∑i,∑w : Fin j → ι,(∏l,q (w l))*c (w i)^(k+1) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (j:ℝ)^k*∑_ : Fin j,m := by gcongr with i; exact hslot i
    _ = _ := by simp [pow_succ,mul_assoc,m]

private theorem cost_power_budget {x j S p k : ℕ} (hj : j ≤ x) (hs : k < p → x ≤ j*S) :
    x^p*j^k ≤ (j^p*S^(p-k))*x^k := by
  by_cases hp : p ≤ k
  · have he : k=p+(k-p) := by omega
    have hpow := Nat.pow_le_pow_left hj (k-p)
    simp only [Nat.sub_eq_zero_of_le hp,pow_zero,mul_one]
    calc
      _ = (x^p*j^p)*j^(k-p) := by nth_rw 1 [he]; rw [pow_add]; ring
      _ ≤ (x^p*j^p)*x^(k-p) := Nat.mul_le_mul_left _ hpow
      _ = _ := by rw [show x^k=x^p*x^(k-p) by nth_rw 1 [he]; rw [pow_add]]; ring
  · have he : p=k+(p-k) := by omega
    have hpow := Nat.pow_le_pow_left (hs (by omega)) (p-k)
    rw [mul_pow] at hpow
    calc
      _ = (x^k*j^k)*x^(p-k) := by nth_rw 1 [he]; rw [pow_add]; ring
      _ ≤ (x^k*j^k)*(j^(p-k)*S^(p-k)) := Nat.mul_le_mul_left _ hpow
      _ = _ := by rw [show j^p=j^k*j^(p-k) by nth_rw 1 [he]; rw [pow_add]]; ring

/-- The first three pins in a word can be paid by the third moment.
Only additional pins charge powers of the tree support cutoff. -/
theorem signedWordPrice_le_cubic {d m a b j S : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hj : 0 < j) (f : DerivationTree →₀ ℝ) (hv : orderedMass γ f ≤ 1)
    (hs : ∀t∈f.support, t.cost ≤ S) (v : (Fin j → f.support) → ℝ)
    (hdom : ∀w,(v w)^2 ≤ (∏l,f (w l).val)^2) {M₃ : ℝ}
    (hM : (∑t∈f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) :
    signedWordPrice d m a b j γ f v ≤ 8^(1+4*a+2*b)*(4*d)*3^b*(j:ℝ)^(a+b)*(S:ℝ)^(a+b-3)*M₃ /
      ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  let q (t : f.support) := γ^t.val.cost*(f t.val)^2
  let Q (w : Fin j → f.support) := ∏i,q (w i)
  let X (w : Fin j → f.support) := ∑i,(w i).val.cost
  let N (w : Fin j → f.support) := (wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b
  let C : ℝ := 3^b*(j:ℝ)^(a+b)*(S:ℝ)^(a+b-3)
  have hq t : 0 ≤ q t := by dsimp [q]; positivity
  have hm : ∑t,q t ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hv
  have hc : (∑t,q t*(t.val.cost:ℝ)^3) ≤ M₃ :=
    (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^3)).le.trans hM
  have hE := (word_cost_power j 2 q (fun t => (t.val.cost:ℝ)) hq (fun _ => Nat.cast_nonneg _) hm).trans
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (j:ℝ)^3))
  have hQ w : γ^(X w)*(v w)^2 ≤ Q w := by
    apply (mul_le_mul_of_nonneg_left (hdom w) (pow_nonneg hγ _)).trans_eq
    simp only [Q,q,Finset.prod_mul_distrib,←Finset.prod_pow,←Finset.prod_pow_eq_pow_sum,X]
  have hN w : (N w:ℝ)*(j:ℝ)^3 ≤ C*(X w:ℝ)^3 := by
    have hlo : j ≤ X w := by
      simpa [X] using Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin j) _ => (show 1 ≤ (w i).val.cost from (w i).val.cost_pos))
    have hup : X w ≤ j*S := by
      simpa [X] using Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin j) _ => hs _ (w i).property)
    have hpow := cost_power_budget (k:=3) (p:=a+b) hlo (fun _ => hup)
    obtain ⟨hr,hc⟩ := (TerminalChain.word_fourier_geometry hj w).2.2.2
    change (wordShape w).squares = X w at hr
    change (wordShape w).circles = 2*X w+1 at hc
    have hn : N w ≤ 3^b*(X w)^(a+b) := by
      dsimp only [N]; rw [hr,hc]
      apply (Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) ((Nat.descFactorial_le_pow _ _).trans
        (Nat.pow_le_pow_left (by omega : 2*X w+1 ≤ 3*X w) b))).trans_eq
      rw [pow_add,mul_pow]; ring
    have hp := Nat.mul_le_mul_left (3^b) hpow
    have h := ((Nat.mul_le_mul_right (j^3) hn).trans ((by ac_rfl : (3^b*X w^(a+b)) * j^3 = 3^b*(X w^(a+b)*j^3)).trans_le hp))
    dsimp only [C]
    exact_mod_cast h.trans_eq (by ring)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hW : ∑w,(N w:ℝ)*γ^(X w)*(v w)^2 ≤ C*M₃ := by
    apply le_of_mul_le_mul_right (a:=(j:ℝ)^3) _ (pow_pos hj' _)
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑w,C*(Q w*(X w:ℝ)^3) := by
        apply Finset.sum_le_sum
        intro w _
        calc
          _ = ((N w:ℝ)*(j:ℝ)^3)*(γ^(X w)*(v w)^2) := by ring
          _ ≤ (C*(X w:ℝ)^3)*Q w := mul_le_mul (hN w) (hQ w) (by positivity) (by dsimp [C]; positivity)
          _ = _ := by ring
      _ = C*∑w,Q w*(X w:ℝ)^3 := (Finset.mul_sum ..).symm
      _ ≤ C*((j:ℝ)^3*M₃) := mul_le_mul_of_nonneg_left (by simpa only [X,Q,Nat.cast_sum] using hE) (by dsimp [C]; positivity)
      _ = _ := by ring
  unfold signedWordPrice
  apply div_le_div_of_nonneg_right _ (by positivity)
  change 8^(1+4*a+2*b)*((4*d)*∑w, (N w:ℝ)*γ^(X w)*(v w)^2) ≤ _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by positivity)) (by positivity)).trans_eq (by dsimp [C]; ring)

private noncomputable def cubicGroupConstant : ℝ := 8^217*4*3^54

/-- Physical table and group constants for the deficit-two estimate. -/
noncomputable def cubicDeficitConstant : ℝ := ((1+54*6561)^54:ℕ)*cubicGroupConstant^4

theorem cubicDeficitConstant_nonneg : 0 ≤ cubicDeficitConstant := by
  unfold cubicDeficitConstant cubicGroupConstant
  positivity

open private incidence_sum from roadmap.critical_profile_placement_mass
open private tableCount from roadmap.critical_profile_bounded_deficit

/-- At deficit two, the cubic moment controls the shared-label placement
sum with independent tree-cutoff and length powers. -/
theorem cubic_deficit_two_placement_mass {r c d m n N S : ℕ} {γ M₃ : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃) (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃)
    (M : PinMembership r c) (hV : Valid M N 2) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hr : ∀i, 3 ≤ (M.rows i).card) (hc : ∀j, 3 ≤ (M.cols j).card)
    (hexcess : (∑u,(rowCount M u+colCount M u-3)) ≤ 22) :
    ((d:ℝ)/4)^5 *
      (∑P : (PinSet r m × PinSet c d) × SharedExceptional M,
        profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
          (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
          (fun u => 1+4*rowCount M u+2*colCount M u) (eightKernel f n)) ≤
      cubicDeficitConstant*(1+M₃)^4*(d:ℝ)^4*((n+1:ℕ):ℝ)^15*((S:ℝ)+1)^11 := by
  classical
  let R := rowCount M
  let C := colCount M
  let G := cubicGroupConstant*(1+M₃)
  let L : ℝ := ((n+1:ℕ):ℝ)
  let T : ℝ := (S:ℝ)+1
  let W (u : ProfileGroup) := G*(d:ℝ)*L^(R u+C u)*T^(R u+C u-3)
  let U := Real.sqrt (∏u,W u / ((m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ)))
  let D := ((d:ℝ)/4)^5
  let P := (PinSet r m × PinSet c d) × SharedExceptional M
  have hG : 0 ≤ G := by dsimp [G,cubicGroupConstant]; positivity
  have hL : 1 ≤ L := by dsimp [L]; norm_cast; omega
  have hT : 1 ≤ T := by dsimp [T]; linarith only [Nat.cast_nonneg (α:=ℝ) S]
  have hW u : 0 ≤ W u := by dsimp only [W]; positivity [zero_le_one.trans hL,zero_le_one.trans hT]
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hI : 2*(∑u,R u)+(∑u,C u) ≤ 30 := hV.incidences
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
      have h8 : (8:ℝ)^(1+4*R u+2*C u) ≤ 8^217 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (3:ℝ)^(C u) ≤ 3^54 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hcoef : (8:ℝ)^(1+4*R u+2*C u)*4*3^(C u)*M₃ ≤ G := by
        dsimp only [G,cubicGroupConstant]
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h8 (by norm_num)) h3 (by positivity) (by positivity))
          (by linarith) hM₀ (by positivity)
      apply (signedWordPrice_le_cubic hγ (groupLength_pos n u) f hv hs (v u) (hdom u) hM).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ = (((8:ℝ)^(1+4*R u+2*C u)*4*3^(C u)*M₃)*d)*(groupLength n u:ℝ)^(R u+C u)*(S:ℝ)^(R u+C u-3) := by ring
        _ ≤ W u := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity))
          (pow_le_pow_left₀ (by positivity) (by dsimp [L]; exact_mod_cast hj : (groupLength n u:ℝ)≤ L) _)
          (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) (by dsimp [T]; linarith : (S:ℝ)≤ T) _) (by positivity) (by positivity [zero_le_one.trans hL])
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun (q : P) _ => hsingle q
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right (show (Fintype.card P:ℝ) ≤
    (m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(tableCount:ℝ) by exact_mod_cast hcard) (Real.sqrt_nonneg _))
  have hprod : Real.sqrt (∏u,W u) ≤ G^4*(d:ℝ)^4*L^15*T^11 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity [zero_le_one.trans hL,zero_le_one.trans hT])).mp
    rw [Real.sq_sqrt (Finset.prod_nonneg fun u _ => hW u)]
    have h8 : Fintype.card ProfileGroup=8 := by decide
    simp only [W,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_const,Finset.card_univ,h8]
    have hl : (∑u : ProfileGroup,(R u+C u)) ≤ 30 := by rw [Finset.sum_add_distrib]; omega
    calc
      _ ≤ (G^8*(d:ℝ)^8)*L^30*T^22 := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hl) (by positivity))
        (pow_le_pow_right₀ hT hexcess) (by positivity [zero_le_one.trans hT]) (by positivity [zero_le_one.trans hL])
      _ = _ := by simp only [mul_pow,←pow_mul,Nat.reduceMul]
  calc
    _ ≤ D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(tableCount:ℝ)*U) := mul_le_mul_of_nonneg_left hsum' hD
    _ = (tableCount:ℝ)*(D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U)) := by ring
    _ ≤ (tableCount:ℝ)*(G^4*(d:ℝ)^4*L^15*T^11) := mul_le_mul_of_nonneg_left (hu.trans hprod) (Nat.cast_nonneg _)
    _ = _ := by dsimp only [G,L,T,cubicDeficitConstant,tableCount]; ring

end EllipsoidFitting.Graph.HorizontalPins
