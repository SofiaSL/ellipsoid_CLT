import roadmap.critical_signed_profile

/-! # Paying for physical placements from repeated pin incidences

Number the exceptional labels in order. The number of available addresses
for a pin in one group is at least the number still free in the global
ordering. Two incidences therefore pay exactly for summing over placements
in a squared response. Each additional incidence gives another dimension
factor at the number of remaining addresses. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins

/-- Global placement in numbered order gives a lower bound for the
product of the independent within-group falling factorials. -/
theorem pin_membership_falling_product {G : Type*} [Fintype G] {r : ℕ}
    (m : ℕ) (A : Fin r → Finset G) :
    (∏ i : Fin r, (m-i.val)^(A i).card) ≤
      ∏ u : G, m.descFactorial (Fintype.card {i // u ∈ A i}) := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    let B := fun i : Fin r => A i.castSucc
    let k := fun u => Fintype.card {i // u ∈ B i}
    have count (u : G) : Fintype.card {i // u ∈ A i} =
        k u + if u ∈ A (Fin.last r) then 1 else 0 := by
      simp only [k, Fintype.card_subtype, Finset.card_filter]
      rw [Fin.sum_univ_castSucc]
    have hstep (u : G) :
        m.descFactorial (k u)*(if u ∈ A (Fin.last r) then m-r else 1) ≤
          m.descFactorial (Fintype.card {i // u ∈ A i}) := by
      rw [count]
      by_cases h : u ∈ A (Fin.last r)
      · have hk : k u ≤ r := by
          simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin r => u ∈ B i)
        simp only [ite_eq_left h, Nat.descFactorial_succ]
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hk _)
      · simp [h]
    have hm : (∏ u : G, if u ∈ A (Fin.last r) then m-r else 1) = (m-r)^(A (Fin.last r)).card := by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
    rw [Fin.prod_univ_castSucc]
    change (∏ i : Fin r,(m-i.val)^(B i).card)*(m-r)^(A (Fin.last r)).card ≤ _
    calc
      _ ≤ (∏ u,m.descFactorial (k u))*(m-r)^(A (Fin.last r)).card := Nat.mul_le_mul_right _ (ih B)
      _ = _ := by rw [← hm, ← Finset.prod_mul_distrib]
      _ ≤ _ := Finset.prod_le_prod fun u _ => hstep u

/-- Every incidence beyond the two that pay for a physical label saves
one more factor of the smallest available dimension. -/
theorem pin_placement_surplus {G : Type*} [Fintype G] {r m : ℕ} (A : Fin r → Finset G)
    (hA : ∀ i, 2 ≤ (A i).card) :
    (m.descFactorial r)^2 * (m-r+1)^(∑ i, ((A i).card-2)) ≤
      ∏ u : G, m.descFactorial (Fintype.card {i // u ∈ A i}) := by
  classical
  have hf : (∏ i : Fin r, (m-i.val))=m.descFactorial r := by
    rw [Nat.descFactorial_eq_prod_range, Fin.prod_univ_eq_prod_range]
  calc
    _ = ∏ i : Fin r, (m-i.val)^2*(m-r+1)^((A i).card-2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow, hf, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ i : Fin r, (m-i.val)^(A i).card := by
      refine Finset.prod_le_prod fun i _ => ?_
      by_cases hmi : m ≤ i.val
      · simp [Nat.sub_eq_zero_of_le hmi, Nat.ne_of_gt ((by decide : 0 < 2).trans_le (hA i))]
      · calc
          _ ≤ (m-i.val)^2*(m-i.val)^((A i).card-2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le (hA i)]
    _ ≤ _ := pin_membership_falling_product m A

/-- Number of pin occurrences left after paying twice for each global
address. Row and column surpluses have different dimension weights. -/
def pinSurplus {G : Type*} {r : ℕ} (A : Fin r → Finset G) : ℕ :=
  ∑ i, ((A i).card-2)

private theorem surplus_add_placement {G : Type*} [Fintype G] {r : ℕ} (A : Fin r → Finset G)
    (hA : ∀ i, 2 ≤ (A i).card) :
    pinSurplus A + 2*r = ∑ u : G, Fintype.card {i // u ∈ A i} := by
  classical
  simp only [Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    _ = (∑ i, ((A i).card-2)) + ∑ _ : Fin r, 2 := by simp [pinSurplus, Nat.mul_comm]
    _ = _ := by rw [← Finset.sum_add_distrib]; simp only [Nat.sub_add_cancel (hA _), Nat.cast_id]

theorem valid_pin_surplus {r c N z : ℕ} (M : PinMembership r c) (hv : Valid M N z)
    (hr : ∀ i, 2 ≤ (M.rows i).card) (hc : ∀ i, 2 ≤ (M.cols i).card) :
    2*pinSurplus M.rows + pinSurplus M.cols = 2*z+6 := by
  have h := hv.surplus
  have h₁ : pinSurplus M.rows+2*r=∑u,rowCount M u := by
    simpa only [rowCount,PinMembership.Rows,← Nat.card_eq_fintype_card] using surplus_add_placement M.rows hr
  have h₂ : pinSurplus M.cols+2*c=∑u,colCount M u := by
    simpa only [colCount,PinMembership.Cols,← Nat.card_eq_fintype_card] using surplus_add_placement M.cols hc
  omega

/-- The price of summing over ordered injections is paid by two copies
of each pin in the group denominators. Extra copies retain the
square-root dimension gain, with no small-pin hypothesis. -/
theorem profile_placement_sum_le {r c d m : ℕ} (M : PinMembership r c)
    (hr : ∀ i, 2 ≤ (M.rows i).card) (hc : ∀ i, 2 ≤ (M.cols i).card)
    (W : ProfileGroup → ℝ) (hW : ∀ u, 0 ≤ W u)
    (X : (Fin r ↪ Fin m) → (Fin c ↪ Fin d) → ℝ)
    (hX : ∀ rs cs, X rs cs ≤ Real.sqrt (∏ u, W u /
      ((m.descFactorial (rowCount M u):ℝ) * (d.descFactorial (colCount M u):ℝ)))) :
    Real.sqrt (((m-r+1:ℕ):ℝ)^(pinSurplus M.rows)*((d-c+1:ℕ):ℝ)^(pinSurplus M.cols)) *
      (∑ rs, ∑ cs, X rs cs) ≤ Real.sqrt (∏ u,W u) := by
  classical
  let A : ℕ := m.descFactorial r*d.descFactorial c
  let C : ℕ := (m-r+1)^(pinSurplus M.rows)*(d-c+1)^(pinSurplus M.cols)
  let B := fun u => m.descFactorial (rowCount M u)*d.descFactorial (colCount M u)
  have den : A^2*C ≤ ∏ u,B u := by
    simp only [A,B,C,mul_pow,Finset.prod_mul_distrib]
    calc
      _ = (m.descFactorial r^2 * (m-r+1)^(pinSurplus M.rows)) *
          (d.descFactorial c^2 * (d-c+1)^(pinSurplus M.cols)) := by ring
      _ ≤ (∏u,m.descFactorial (rowCount M u)) * (∏u,d.descFactorial (colCount M u)) :=
        by
          simpa only [rowCount,colCount,PinMembership.Rows,PinMembership.Cols,← Nat.card_eq_fintype_card,pinSurplus] using
            Nat.mul_le_mul (pin_placement_surplus _ hr) (pin_placement_surplus _ hc)
  let F := ∏ u,W u / (B u:ℝ)
  have hF : 0 ≤ F := Finset.prod_nonneg fun u _ => div_nonneg (hW u) (Nat.cast_nonneg _)
  have cardBound : (∑ rs, ∑ cs, X rs cs) ≤ (A:ℝ)*Real.sqrt F := by
    have hs := Finset.sum_le_sum (s:=Finset.univ) fun rs _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun cs _ => hX rs cs
    apply hs.trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
      Fintype.card_fin, A, F, B, Nat.cast_mul, mul_assoc]
  have hcReal : (C:ℝ)=((m-r+1:ℕ):ℝ)^(pinSurplus M.rows)*((d-c+1:ℕ):ℝ)^(pinSurplus M.cols) := by
    simp only [C,Nat.cast_mul,Nat.cast_pow]
  rw [← hcReal]
  apply (mul_le_mul_of_nonneg_left cardBound (Real.sqrt_nonneg _)).trans
  apply (Real.le_sqrt (by positivity) (Finset.prod_nonneg fun u _ => hW u)).mpr
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hF]
  have hden : (A:ℝ)^2*(C:ℝ) ≤ ∏ u, (B u:ℝ) := by exact_mod_cast den
  calc
    _ = ((A:ℝ)^2*C)*F := by ring
    _ ≤ (∏ u,(B u:ℝ))*F := mul_le_mul_of_nonneg_right hden hF
    _ ≤ _ := by
      dsimp only [F]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun u _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hW _) (Nat.cast_nonneg _))) (fun u _ => ?_)
      by_cases h : B u=0
      · simpa [h] using hW u
      · have hb : (B u:ℝ) ≠ 0 := by exact_mod_cast h
        exact le_of_eq (by field_simp)

/-- Every native exceptional label belongs to at least three groups.
Consequently row pins count twice against the available deficit budget
and column pins count once. -/
theorem valid_triple_pin_count {r c N z : ℕ} (M : PinMembership r c) (hv : Valid M N z)
    (hr : ∀ i, 3 ≤ (M.rows i).card) (hc : ∀ i, 3 ≤ (M.cols i).card) :
    2*r+c ≤ 2*z+6 := by
  have lower {k : ℕ} (A : Fin k → Finset ProfileGroup) (h : ∀ i, 3 ≤ (A i).card) :
      k ≤ pinSurplus A := by
    have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show 1 ≤ (A i).card-2 by have := h i; omega)
    simpa only [pinSurplus, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one] using H
  rw [← valid_pin_surplus M hv (fun i => (by decide : 2 ≤ 3).trans (hr i)) (fun i => (by decide : 2 ≤ 3).trans (hc i))]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (lower _ hr)) (lower _ hc)

/-- Each exceptional pin uses at least three of the eight group's
slots. In particular both global pin counts are bounded by the total
available group volume. -/
theorem valid_triple_pin_volume {r c N z : ℕ} (M : PinMembership r c) (hv : Valid M N z)
    (hr : ∀ i, 3 ≤ (M.rows i).card) (hc : ∀ i, 3 ≤ (M.cols i).card) :
    r ≤ 8*N ∧ c ≤ 8*N := by
  have bound {k : ℕ} (A : Fin k → Finset ProfileGroup) (h : ∀ i, 3 ≤ (A i).card)
      (hn : ∀ u, Fintype.card {i // u ∈ A i} ≤ N) : k ≤ 8*N := by
    have hs := surplus_add_placement A (fun i => (by decide : 2 ≤ 3).trans (h i))
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hn u)
    rw [Finset.sum_const,Finset.card_univ,show Fintype.card ProfileGroup=8 by decide,Nat.nsmul_eq_mul] at hh
    simp only [← Nat.card_eq_fintype_card] at hs hh
    omega
  constructor
  · apply bound M.rows hr
    simpa only [rowCount,PinMembership.Rows,← Nat.card_eq_fintype_card] using hv.rows
  · apply bound M.cols hc
    simpa only [colCount,PinMembership.Cols,← Nat.card_eq_fintype_card] using hv.cols

/-- In the calibrated range each deficit and the three boundary pairs
supply one dimension, after summing over every placement at fixed
membership. Only the squared group numerators remain on the right. -/
theorem profile_placement_sum_le_dimension {r c d m N z : ℕ} (M : PinMembership r c) (hv : Valid M N z)
    (hm : d^2 ≤ 8*m) (hmr : 2*r ≤ m) (hdc : 2*c ≤ d)
    (hr : ∀ i, 2 ≤ (M.rows i).card) (hc : ∀ i, 2 ≤ (M.cols i).card)
    (W : ProfileGroup → ℝ) (hW : ∀ u, 0 ≤ W u)
    (X : (Fin r ↪ Fin m) → (Fin c ↪ Fin d) → ℝ)
    (hX : ∀ rs cs, X rs cs ≤ Real.sqrt (∏ u, W u /
      ((m.descFactorial (rowCount M u):ℝ) * (d.descFactorial (colCount M u):ℝ)))) :
    ((d:ℝ)/4)^(z+3)*(∑ rs, ∑ cs, X rs cs) ≤ Real.sqrt (∏ u,W u) := by
  classical
  have hdrow : ((d:ℝ)/4)^2 ≤ ((m-r+1:ℕ):ℝ) := by
    have h : d^2 ≤ 16*(m-r+1) := by omega
    have hh : (d:ℝ)^2 ≤ 16*((m-r+1:ℕ):ℝ) := by exact_mod_cast h
    linarith only [hh]
  have hdcol : (d:ℝ)/4 ≤ ((d-c+1:ℕ):ℝ) := by
    have h : d ≤ 4*(d-c+1) := by omega
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by exact_mod_cast (h.trans_eq (Nat.mul_comm ..)))
  have hsur := valid_pin_surplus M hv hr hc
  have hpow : ((d:ℝ)/4)^(z+3) ≤
      Real.sqrt (((m-r+1:ℕ):ℝ)^(pinSurplus M.rows)*((d-c+1:ℕ):ℝ)^(pinSurplus M.cols)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    calc
      _ = (((d:ℝ)/4)^2)^(pinSurplus M.rows) * ((d:ℝ)/4)^(pinSurplus M.cols) := by
        rw [←pow_mul,←pow_mul,←pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hdrow _) (pow_le_pow_left₀ (by positivity) hdcol _)
        (by positivity) (by positivity)
  by_cases hx : 0 ≤ ∑ rs, ∑ cs, X rs cs
  · exact (mul_le_mul_of_nonneg_right hpow hx).trans (profile_placement_sum_le M hr hc W hW X hX)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hx)).trans (Real.sqrt_nonneg _)

end EllipsoidFitting.Graph.HorizontalPins
