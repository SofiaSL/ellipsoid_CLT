import roadmap.critical_escape_profiles
import roadmap.critical_joint_table_count

/-! # The volume exponent of jointly supported fourth-trace profiles

The exceptional cell address cost is bounded both by its row incidences and by its column incidences. Counting the shorter of the two lists gives a volume exponent below six per additional unit of deficit. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof
open private local_product from graph.polynomial.horizontal.profile
/-- The volume exponent for the jointly recorded exceptional cells and
the eight recovered-boundary kernels. -/
def jointProfilePower (z : ℕ) := if z<100 then 3*z+9 else (21*(z+3)+3)/4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
/-- Combined dimension and volume cost of the actual sparse fourth-trace
profile. The incidence bound makes the asymptotic volume coefficient 21/4
per unit of deficit. -/
theorem joint_profile_budget {d m N r c z : ℕ} (R C : ProfileGroup → ℕ)
    (hd : 1≤ d) (hN : 1≤ N) (hm : d^2≤8*m) (hm' : m≤ d^2)
    (hr : ∀u,2*R u ≤ m) (hc : ∀u,2*C u ≤ d)
    (hsur : 2*(∑u,R u)+(∑u,C u)=4*r+2*c+2*z+6)
    (hcap : 2*(∑u,R u)+(∑u,C u)≤6*z+18) (hcount : r+c≤6*z+18)
    (hnumr : r≤8*N) (hnumc : c≤8*N) :
    16*(m:ℝ)^r*d^c*256^(r+c)*
      (min ((1+r*6561)^(∑u,C u)) ((1+c*6561)^(2*∑u,R u)):ℕ)*
      16^(12*z+36)*Real.sqrt (∏u,recoveredGroupSquare d m N (R u) (C u))*(d:ℝ)^z ≤
        16*(2:ℝ)^(500*(z+4))*(N:ℝ)^(jointProfilePower z)*d := by
  let t := ∑u,R u
  let s := ∑u,C u
  let k₀ := min s (2*t)
  let k := if z<100 then 0 else k₀
  let T := min ((1+r*6561)^s) ((1+c*6561)^(2*t))
  let L := ∏u,pinnedGroupSquare d m N (R u) (C u)
  let A : ℝ := 16*(m:ℝ)^r*d^c*256^(r+c)*T*16^(12*z+36)
  let e := 4+8*(r+c)+23*k₀+4*(12*z+36)
  let P := jointProfilePower z + 8
  have hdR : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have hNR : (1:ℝ)≤ N := by exact_mod_cast hN
  have hL : 0 ≤ L := Finset.prod_nonneg fun u _ => by unfold pinnedGroupSquare;positivity
  have hT (E : ℕ) (h₁ : 1+r*6561≤ E) (h₂ : 1+c*6561≤ E) : T ≤ E^k₀ := by
    by_cases hx : s≤2*t
    · exact (min_le_left _ _).trans (by simpa only [k₀,min_eq_left hx] using Nat.pow_le_pow_left h₁ s)
    · exact (min_le_right _ _).trans (by simpa only [k₀,min_eq_right (le_of_not_ge hx)] using Nat.pow_le_pow_left h₂ (2*t))
  have hTR : (T:ℝ)≤(2:ℝ)^(23*k₀)*(N:ℝ)^k := by
    by_cases hz : z<100
    · have h := hT (2^23) (by norm_num;omega) (by norm_num;omega)
      simpa only [k,ite_eq_left hz,pow_zero,mul_one,pow_mul,Nat.cast_pow,Nat.cast_ofNat] using
        (show (T:ℝ)≤((2:ℝ)^23)^k₀ by exact_mod_cast h)
    · have h := hT (2^23*N) (by norm_num;omega) (by norm_num;omega)
      simpa only [k,ite_eq_right hz,pow_mul,mul_pow] using (show (T:ℝ)≤((2:ℝ)^23*N)^k₀ by exact_mod_cast h)
  have hmR : (m:ℝ)^r ≤ ((d:ℝ)^2)^r := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm') r
  have hA : A ≤ 2^e*(d:ℝ)^(2*r+c)*(N:ℝ)^k := by
    calc
      _ ≤ 16*((d:ℝ)^2)^r*d^c*256^(r+c)*((2:ℝ)^(23*k₀)*(N:ℝ)^k)*16^(12*z+36) := by
        dsimp only [A]
        gcongr
      _ = _ := by
        dsimp [e]
        rw [show (16:ℝ)=2^4 by norm_num,show (256:ℝ)=2^8 by norm_num,
          ←pow_mul,←pow_mul,←pow_mul]
        simp only [pow_add]
        ring
  have hprod := local_product (N:=N) hd hm hr hc
  change L*(d:ℝ)^(2*t+s) ≤ 2^(32+16*t+7*s)*(N:ℝ)^(t+s+16)*d^8 at hprod
  let Q := 4*r+2*c+6
  have hden : 2*z+Q=2*t+s := by dsimp only [Q,t,s]; omega
  have hdistr : 2*(2*r+c)+8=2+Q := by dsimp only [Q]; omega
  have hexp : 2*e+(32+16*t+7*s) ≤ 2*(500*(z+4)) := by dsimp only [e,k₀,t,s];omega
  have hNexp : 2*k+(t+s+16) ≤ 2*P := by
    have hh := joint_table_address_power t s
    change 2*t+s≤_ at hcap
    dsimp only [P,k,k₀,jointProfilePower]
    split_ifs <;> omega
  have hpowD : 0 < (d:ℝ)^Q := pow_pos hdR _
  have hT0 : 0≤(T:ℝ) := Nat.cast_nonneg _
  have hAp : 0≤ A := mul_nonneg (mul_nonneg (by positivity) hT0) (pow_nonneg (by norm_num) _)
  have hbig := mul_le_mul (pow_le_pow_left₀ hAp hA 2) hprod (mul_nonneg hL (pow_nonneg hdR.le _)) (sq_nonneg _)
  have hs : (A*Real.sqrt L*(d:ℝ)^z)^2 * (d:ℝ)^Q ≤
      ((2:ℝ)^(500*(z+4))*(N:ℝ)^P*d)^2*(d:ℝ)^Q := by
    calc
      _ = A^2*(L*(d:ℝ)^(2*t+s)) := by
        have he : (d:ℝ)^(2*t+s) = ((d:ℝ)^z)^2*(d:ℝ)^Q := by
          rw [←hden,pow_add _ (2*z) Q,pow_mul' (d:ℝ) 2 z]
        rw [he]
        simp only [mul_pow,Real.sq_sqrt hL]
        ring
      _ ≤ _ := hbig
      _ = (2:ℝ)^(2*e+(32+16*t+7*s))*(N:ℝ)^(2*k+(t+s+16))*(d:ℝ)^(2*(2*r+c)+8) := by
        simp only [pow_add,pow_mul',mul_pow]
        ring
      _ ≤ (2:ℝ)^(2*(500*(z+4)))*(N:ℝ)^(2*P)*(d:ℝ)^(2+Q) := by
        rw [hdistr]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ (by norm_num) hexp)
          (pow_le_pow_right₀ hNR hNexp) (by positivity) (by positivity)) (by positivity)
      _ = _ := by simp only [pow_add,pow_mul',mul_pow]; ring
  have hbound : A*Real.sqrt L*(d:ℝ)^z≤(2:ℝ)^(500*(z+4))*(N:ℝ)^P*d :=
    (sq_le_sq₀ (mul_nonneg (mul_nonneg hAp (Real.sqrt_nonneg _)) (pow_nonneg hdR.le _))
      (by positivity)).mp ((mul_le_mul_iff_left₀ hpowD).mp hs)
  let E := ∏u,recoveredGroupSquare d m N (R u) (C u)
  have hscale : (N:ℝ)^8*Real.sqrt E=16*Real.sqrt L := recovered_profile_sqrt_scale d m N R C
  apply (mul_le_mul_iff_right₀ (pow_pos (zero_lt_one.trans_le hNR : 0<(N:ℝ)) 8)).mp
  change (N:ℝ)^8*(A*Real.sqrt E*(d:ℝ)^z) ≤ _
  calc
    _ = 16*(A*Real.sqrt L*(d:ℝ)^z) := by
      rw [show (N:ℝ)^8*(A*Real.sqrt E*(d:ℝ)^z)=A*((N:ℝ)^8*Real.sqrt E)*(d:ℝ)^z by ring,hscale]
      ring
    _ ≤ 16*((2:ℝ)^(500*(z+4))*(N:ℝ)^P*d) := by gcongr
    _ = _ := by dsimp only [P];rw [pow_add];ring

/-- At sufficiently large deficit the joint inventory is summable through
the critical volume scale. The bound is geometric with two inverse powers
of the dimension already reserved. -/
theorem joint_profile_large_deficit {A N d : ℝ} {z : ℕ} (hz : 100≤ z) (hA : 2≤ A)
    (hbig : A^48≤ d) (hN : 0≤ N) (hcost : N^6≤ d) :
    A^(z+4)*N^(jointProfilePower z)*d / d^z ≤ d⁻¹^2*(1/2:ℝ)^z := by
  have hA0 : 0≤ A := by linarith
  have hd1 : 1≤ d := (one_le_pow₀ (by linarith : 1≤ A)).trans hbig
  have hd : 0< d := zero_lt_one.trans_le hd1
  let P := jointProfilePower z
  have hexp : (2*z+4)+8*P+144 ≤ 48*z := by dsimp only [P,jointProfilePower];rw [ite_eq_right (by omega)];omega
  have hA' : (A^(2*z+4))^48≤ d^(2*z+4) := by
    rw [←pow_mul,pow_mul']
    exact pow_le_pow_left₀ (pow_nonneg hA0 _) hbig _
  have hN' : (N^P)^48≤ d^(8*P) := by
    rw [show (N^P)^48=(N^6)^(8*P) by rw [←pow_mul,←pow_mul];congr 1;omega]
    exact pow_le_pow_left₀ (pow_nonneg hN _) hcost _
  have hh : ((A^(2*z+4))*N^P*d^3)^48 ≤ (d^z)^48 := by
    simp only [mul_pow]
    calc
      _ ≤ d^(2*z+4)*d^(8*P)*(d^3)^48 := by gcongr
      _ = d^((2*z+4)+8*P+144) := by rw [←pow_add,←pow_mul,←pow_add]
      _ ≤ _ := by rw [←pow_mul,Nat.mul_comm z 48];exact pow_le_pow_right₀ hd1 hexp
  have h₁ := le_of_pow_le_pow_left₀ (by decide : 48≠0) (by positivity : 0≤ d^z) hh
  have h₂ : (2:ℝ)^z*A^(z+4)≤ A^(2*z+4) := by
    rw [show 2*z+4=z+(z+4) by omega,pow_add A z (z+4)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hA z) (pow_nonneg hA0 _)
  have hraw : ((2:ℝ)^z*A^(z+4))*N^P*d^3 ≤ d^z :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hN _)) (pow_nonneg hd.le _)).trans h₁
  have hpos : 0<(2:ℝ)^z*d^2 := by positivity
  rw [inv_pow,_root_.one_div_pow]
  apply (div_le_iff₀ (pow_pos hd _)).mpr
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = ((2:ℝ)^z*A^(z+4))*N^P*d^3 := by dsimp only [P];ring
    _ ≤ d^z := hraw
    _ = _ := by field_simp
/-- The finite interval below the uniform deficit estimate has a bounded
inventory independent of the word volume. Through this interval the
profile contribution already pays one inverse dimension starting at seven. -/
theorem joint_profile_seven_and_up {A N d : ℝ} {z : ℕ} (hz : 7≤ z) (hA : 2≤ A)
    (hbig : A^48≤ d) (hn : 1≤ N) (hcost : N^6≤ d) :
    A^(z+4)*N^(jointProfilePower z)*d / d^z ≤ (2*A)^104*d⁻¹*(1/2:ℝ)^z := by
  have hA1 : 1≤ A := by linarith
  have hd1 : 1≤ d := (one_le_pow₀ hA1).trans hbig
  have hd : 0< d := zero_lt_one.trans_le hd1
  have htwo : (1:ℝ)≤2*A := by linarith
  by_cases h : 100≤ z
  · apply (joint_profile_large_deficit h hA hbig (zero_le_one.trans hn) hcost).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc d⁻¹^2 ≤ 1*d⁻¹ := by rw [pow_two];exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hd1) (inv_nonneg.mpr hd.le)
         _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ htwo) (inv_nonneg.mpr hd.le)
  have hP : jointProfilePower z≤6*(z-2) := by simp only [jointProfilePower,ite_eq_left (by omega : z<100)];omega
  have hpow : N^(jointProfilePower z)≤ d^(z-2) := by
    apply (pow_le_pow_right₀ hn hP).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hn) _) hcost _
  have hconst : (2:ℝ)^z*A^(z+4)≤(2*A)^104 := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_le_pow_right₀ hA1 (by omega))
      (pow_nonneg (zero_le_one.trans hA1) _) (by positivity)
  rw [_root_.one_div_pow]
  apply (div_le_iff₀ (pow_pos hd _)).mpr
  apply (mul_le_mul_iff_right₀ (mul_pos (pow_pos (by norm_num : (0:ℝ)<2) z) hd)).mp
  calc
    _ = ((2:ℝ)^z*A^(z+4))*N^(jointProfilePower z)*d^2 := by ring
    _ ≤ (2*A)^104*d^(z-2)*d^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul hconst hpow (by positivity) (by positivity)) (sq_nonneg _)
    _ = (2*A)^104*d^z := by rw [mul_assoc,←pow_add,show z-2+2=z by omega]
    _ = _ := by field_simp

end EllipsoidFitting.Graph.HorizontalPins
