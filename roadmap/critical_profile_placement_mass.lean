import roadmap.critical_profile_incidence
import roadmap.critical_profile_placements

/-! # Summing a native fourth-trace profile over labels and joint tables

The two recovered boundary columns in every group leave only one volume
factor per pin incidence in the squared response. Sorting the physical
pins absorbs address permutations in the joint table count. The remaining
address alphabet is bounded independently of the word volume up to a fixed
deficit. At larger deficits, the incidences pay for the address choices. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

private theorem incidence_sum {k : ℕ} (A : Fin k → Finset ProfileGroup) :
    (∑ i,(A i).card) = ∑ u,Fintype.card {i // u ∈ A i} := by
  classical
  simp only [Fintype.card_subtype,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem address_weight_bound {r c t s N z : ℕ} (hN : 1 ≤ N)
    (hv : 2*t+s ≤ 6*z+18) (hi : 2*t+s=4*r+2*c+2*z+6)
    (hpin : r+c ≤ 6*z+18) (hr : 3*r ≤ t) (hc : 3*c ≤ s) (ht : r ≤ 8*N) (hs : c ≤ 8*N) :
    let p := min s (2*t)
    let A := 6^(r+c+1)*6561^p*(r+c+1)^(p-(r+c))
    (A:ℝ)^2 * ((2:ℝ)^(40+12*t+6*s)*(N:ℝ)^(t+s)) ≤
      ((2:ℝ)^(1024*(z+3)))^2 * ((N:ℝ)^(max (3*z+9) (4*z+2)))^2 := by
  intro p A
  let g := p-(r+c)
  let g' := if z<40 then 0 else g
  let b := 3*(r+c+1)+13*p+8*g
  -- In the bounded range each address has at most 253 choices.
  have haddr : (r+c+1)^g ≤ 256^g*N^g' := by
    by_cases he : z<40
    · have hh : r+c+1 ≤ 256 := by omega
      simpa only [g',he,ite_true,pow_zero,mul_one] using Nat.pow_le_pow_left hh g
    · have hh : r+c+1 ≤ 256*N := by omega
      simpa only [g',ite_eq_right he,mul_pow] using Nat.pow_le_pow_left hh g
  have hbase : A ≤ 2^b*N^g' := by
    have h₁ := Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) (r+c+1)
    have h₂ := Nat.pow_le_pow_left (by decide : 6561 ≤ 2^13) p
    change 6^(r+c+1)*6561^p*(r+c+1)^g ≤ _
    apply (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) haddr).trans_eq
    simp only [b, show (256:ℕ)=2^8 by decide,pow_add,pow_mul]
    ac_rfl
  have hk : 2*g'+(t+s) ≤ 2*(max (3*z+9) (4*z+2)) := by
    have H := sorted_profile_address_power hr hc hi
    by_cases he : z<40
    · simp only [g',he,ite_true]
      omega
    · simp only [g',ite_eq_right he,g,p]
      omega
  have hb : 2*b+(40+12*t+6*s) ≤ 2*(1024*(z+3)) := by
    dsimp only [b,g,p]
    omega
  have hA : (A:ℝ) ≤ (2:ℝ)^b*N^g' := by exact_mod_cast hbase
  have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg A) hA 2)
    (show 0 ≤ (2:ℝ)^(40+12*t+6*s)*(N:ℝ)^(t+s) by positivity)
  apply hpow.trans
  calc
    _ = (2:ℝ)^(2*b+(40+12*t+6*s))*(N:ℝ)^(2*g'+(t+s)) := by
      rw [mul_pow,pow_add,pow_add,pow_mul',pow_mul']; ring
    _ ≤ (2:ℝ)^(2*(1024*(z+3)))*(N:ℝ)^(2*(max (3*z+9) (4*z+2))) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hb)
        (pow_le_pow_right₀ (by exact_mod_cast hN) hk) (by positivity) (by positivity)
    _ = _ := by rw [pow_mul' (2:ℝ) 2 _,pow_mul' (N:ℝ) 2 _]

private theorem group_numerator_product (d N : ℕ) (R C : ProfileGroup → ℕ) :
    (∏ u, (8:ℝ)^(1+4*R u+2*C u)*N^(R u+C u)*(4*d)) =
      ((2:ℝ)^(40+12*(∑u,R u)+6*(∑u,C u))*(N:ℝ)^((∑u,R u)+(∑u,C u)))*(d:ℝ)^8 := by
  have h8 : Fintype.card ProfileGroup=8 := by decide
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.prod_const,Finset.card_univ,h8,Nat.nsmul_eq_mul,mul_one]
  rw [show (8:ℝ)=2^3 by norm_num,show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul]
  have he : 40+12*(∑u,R u)+6*(∑u,C u)=3*(8+4*(∑u,R u)+2*(∑u,C u))+2*8 := by omega
  rw [he,pow_add]
  ring

/-- Sum placements of any eight kernels satisfying the recovered group prices. -/
theorem placement_mass_of_group_prices {r c d m N z : ℕ} (hN : 1 ≤ N)
    (kernel : ProfileGroup → FourierIndex d m → ℝ)
    (M : PinMembership r c) (hV : Valid M N z) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hr : ∀i, 3 ≤ (M.rows i).card) (hc : ∀j, 3 ≤ (M.cols j).card)
    (hfixed : ∀ (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (T : ExceptionalTables M),
      profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T)
        (fun u => 1+4*rowCount M u+2*colCount M u) kernel ≤
        Real.sqrt (∏u,recoveredGroupSquare d m N (rowCount M u) (colCount M u))) :
    ((d:ℝ)/4)^(z+3) *
      (∑ P : (PinSet r m × PinSet c d) × SharedExceptional M,
        profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
          (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
          (fun u => 1+4*rowCount M u+2*colCount M u) kernel) ≤
      (2:ℝ)^(1024*(z+3))*(d:ℝ)^4*(N:ℝ)^(max (3*z+9) (4*z+2)) := by
  classical
  let R := rowCount M
  let C := colCount M
  let t := ∑u,R u
  let s := ∑u,C u
  let p := min s (2*t)
  let A := 6^(r+c+1)*6561^p*(r+c+1)^(p-(r+c))
  let W := fun u => (8:ℝ)^(1+4*R u+2*C u)*(N:ℝ)^(R u+C u)*(4*d)
  let U := Real.sqrt (∏u,recoveredGroupSquare d m N (R u) (C u))
  let D := ((d:ℝ)/4)^(z+3)
  let B := (2:ℝ)^(1024*(z+3))
  let V := (N:ℝ)^(max (3*z+9) (4*z+2))
  let P := (PinSet r m × PinSet c d) × SharedExceptional M
  have hrow : (∑i,(M.rows i).card)=t := by
    simpa only [t,R,rowCount,PinMembership.Rows,←Nat.card_eq_fintype_card] using incidence_sum M.rows
  have hcol : (∑i,(M.cols i).card)=s := by
    simpa only [s,C,colCount,PinMembership.Cols,←Nat.card_eq_fintype_card] using incidence_sum M.cols
  have minrow : 3*r ≤ t := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hr i)
    simpa only [hrow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_comm r 3] using hh
  have mincol : 3*c ≤ s := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hc i)
    simpa only [hcol,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_comm c 3] using hh
  have hcard : Fintype.card P ≤ (m.descFactorial r*d.descFactorial c)*A := by
    have H := sorted_shared_inventory_bound (m:=m) (d:=d) M
    simpa only [P,Fintype.card_prod,←Nat.card_eq_fintype_card, Nat.card_prod, hrow,hcol,p,A] using H
  obtain ⟨hrv,hcv⟩ := valid_triple_pin_volume M hV hr hc
  have hW u : 0 ≤ W u := by dsimp [W]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hu : D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U) ≤ Real.sqrt (∏u,W u) := by
    have H := profile_placement_sum_le_dimension M hV hm (by omega) (by omega)
      (fun i => (by decide : 2 ≤ 3).trans (hr i)) (fun i => (by decide : 2 ≤ 3).trans (hc i)) W hW
      (fun _ _ => U) (fun _ _ => le_rfl)
    simpa only [D,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_fin,mul_assoc] using H
  have hsum : (∑ q : P, profileMass (M.rowPin q.1.1.placement) (M.colPin q.1.2.placement)
        (M.placeTables q.1.1.placement q.1.2.placement q.2.val) (fun u => 1+4*R u+2*C u) kernel)
      ≤ ((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(A:ℝ))*U := by
    have H := Finset.sum_le_sum (s:=Finset.univ) fun (q : P) _ => hfixed q.1.1.placement q.1.2.placement q.2.val
    apply H.trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)
  have hcoef := address_weight_bound hN hV.incidences hV.surplus hV.pins minrow mincol hrv hcv
  have hprice : (A:ℝ)*Real.sqrt (∏u,W u) ≤ B*d^4*V := by
    apply (sq_le_sq₀ (by positivity) (by dsimp [B,V]; positivity)).mp
    rw [mul_pow, Real.sq_sqrt (Finset.prod_nonneg fun u _ => hW u), group_numerator_product]
    change (A:ℝ)^2 * ((2^(40+12*t+6*s)*(N:ℝ)^(t+s))*(d:ℝ)^8) ≤ _
    calc
      _ ≤ (B^2*V^2)*(d:ℝ)^8 := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := (show ∀ b x v : ℝ, (b^2*v^2)*x^8=(b*x^4*v)^2 from by intros; ring) B d V
  calc
    _ ≤ D*(((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(A:ℝ))*U) := mul_le_mul_of_nonneg_left hsum hD
    _ = (A:ℝ)*(D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg A)).trans hprice

/-- Summed native profile mass using a constant alphabet for table addresses
at bounded deficit and the incidence budget at large deficit. -/
theorem recovered_placement_mass_bound_by_deficit {r c d m n N S z : ℕ} (hd : 0< d)
    {γ : ℝ} (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (hs : ∀ t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hN : 2*((n+1)*S)+1 ≤ N)
    (M : PinMembership r c) (hV : Valid M N z) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hr : ∀i, 3 ≤ (M.rows i).card) (hc : ∀j, 3 ≤ (M.cols j).card) :
    ((d:ℝ)/4)^(z+3) *
      (∑ P : (PinSet r m × PinSet c d) × SharedExceptional M,
        profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
          (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
          (fun u => 1+4*rowCount M u+2*colCount M u) (eightKernel f n)) ≤
      (2:ℝ)^(1024*(z+3))*(d:ℝ)^4*(N:ℝ)^(max (3*z+9) (4*z+2)) := by
  exact placement_mass_of_group_prices (by omega) (eightKernel f n) M hV hm hmN hdN hr hc
    (fixed_profile_recovered_bound hd hγ hcal f hf hs hv hN M)

/-- Total physical placement and shared-table mass at a fixed native
membership. The volume exponent is fifteen at the smallest deficit and
grows by at most eight for each further unit of deficit. -/
theorem recovered_placement_mass_bound {r c d m n N S z : ℕ} (hd : 0< d)
    {γ : ℝ} (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (hs : ∀ t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hN : 2*((n+1)*S)+1 ≤ N)
    (M : PinMembership r c) (hV : Valid M N z) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hr : ∀i, 3 ≤ (M.rows i).card) (hc : ∀j, 3 ≤ (M.cols j).card) (hz : 2 ≤ z) :
    ((d:ℝ)/4)^(z+3) *
      (∑ P : (PinSet r m × PinSet c d) × SharedExceptional M,
        profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
          (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
          (fun u => 1+4*rowCount M u+2*colCount M u) (eightKernel f n)) ≤
      (2:ℝ)^(1024*(z+3))*(d:ℝ)^4*(N:ℝ)^(15+8*(z-2)) := by
  apply (recovered_placement_mass_bound_by_deficit hd hγ hcal f hf hs hv hN M hV hm hmN hdN hr hc).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by omega)

end EllipsoidFitting.Graph.HorizontalPins
