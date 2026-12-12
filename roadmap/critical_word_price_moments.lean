import roadmap.critical_signed_profile
import roadmap.finite_forcing_energy

/-! # Pin counts from the second tree-cost moment

For a word of length `j`, the second moment of its total cost is bounded
by `j²` times the second tree-cost moment. An exponential moment controls
all pin orders at any scale above the tree cutoff. A fixed profile uses the
smaller of these two estimates in each of its eight signed groups. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open EllipsoidFitting.Roadmap

/-- The word price using the second tree-cost moment. Only pins beyond the
first two pay for the support cutoff `S`. -/
noncomputable def momentWordPrice (d m a b j S : ℕ) (M : ℝ) : ℝ :=
  8^(1+4*a+2*b) * (4*d) * 3^b * (j:ℝ)^(a+b) * (S:ℝ)^(a+b-2) * M /
    ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ))

private theorem cost_power_price {x j S p : ℕ} (hj : j ≤ x) (hs : 2 < p → x ≤ j*S) :
    x^p * j^2 ≤ (j^p * S^(p-2)) * x^2 := by
  by_cases hp : p ≤ 2
  · interval_cases p
    · simpa using Nat.pow_le_pow_left hj 2
    · simp only [pow_one, Nat.reduceSub, pow_zero, mul_one]
      nlinarith only [Nat.mul_le_mul_left (j*x) hj]
    · simp [Nat.mul_comm]
  · let q := p-2
    have he : p=2+q := by dsimp [q]; omega
    have hq := Nat.pow_le_pow_left (hs (by omega)) q
    rw [mul_pow] at hq
    calc
      x^p*j^2 = (x^2*j^2)*x^q := by rw [he,pow_add]; ring
      _ ≤ (x^2*j^2)*(j^q*S^q) := Nat.mul_le_mul_left _ hq
      _ = (j^p*S^(p-2))*x^2 := by
        change _ = (j^p*S^q)*x^2
        rw [he,pow_add]
        ring

private theorem pin_count_price {j a b S : ℕ} {f : DerivationTree →₀ ℝ} (hj : 0 < j)
    (hs : 2 < a+b → ∀ t ∈ f.support,t.cost ≤ S) (w : Fin j → f.support) :
    ((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b) * j^2 ≤
      (3^b*j^(a+b)*S^(a+b-2))*(∑ i,(w i).val.cost)^2 := by
  let x := ∑ i,(w i).val.cost
  have hlo : j ≤ x := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin j) _ => (show 1 ≤ (w i).val.cost from (w i).val.cost_pos))
  have hup (hp : 2 < a+b) : x ≤ j*S := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin j) _ => hs hp _ (w i).property)
  have hpow := cost_power_price (p:=a+b) hlo hup
  have geom := (TerminalChain.word_fourier_geometry hj w).2.2.2
  have hrow : (wordShape w).squares = x := geom.1
  have hcol : (wordShape w).circles = 2*x+1 := geom.2
  rw [hrow,hcol]
  have hcount := Nat.mul_le_mul (Nat.descFactorial_le_pow x a)
    ((Nat.descFactorial_le_pow (2*x+1) b).trans (Nat.pow_le_pow_left (by omega : 2*x+1 ≤ 3*x) b))
  have h := Nat.mul_le_mul_right (j^2) hcount
  apply h.trans
  calc
    x^a*(3*x)^b*j^2 = 3^b*(x^(a+b)*j^2) := by rw [mul_pow,pow_add]; ring
    _ ≤ 3^b*((j^(a+b)*S^(a+b-2))*x^2) := Nat.mul_le_mul_left _ hpow
    _ = _ := by change _ = (3^b*j^(a+b)*S^(a+b-2))*x^2; ring

/-- Any signed subfamily dominated by the ordinary word coefficients pays the
second cost moment, uniformly in length, number of pins and cutoff. -/
theorem signedWordPrice_le_momentWordPrice {d m a b j S : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hj : 0 < j) (f : DerivationTree →₀ ℝ) (hv : orderedMass γ f ≤ 1)
    (hs : 2 < a+b → ∀ t ∈ f.support,t.cost ≤ S)
    (v : (Fin j → f.support) → ℝ) (hdom : ∀ w,(v w)^2 ≤ (∏ l,f (w l).val)^2) :
    signedWordPrice d m a b j γ f v ≤ momentWordPrice d m a b j S (FiniteForcing.costMoment γ f) := by
  let q := fun t : f.support => γ^t.val.cost*(f t.val)^2
  let Q := fun w : Fin j → f.support => ∏i,q (w i)
  let X := fun w : Fin j → f.support => (∑ i,(w i).val.cost : ℕ)
  let N := fun w : Fin j → f.support =>
    ((wordShape w).squares.descFactorial a * (wordShape w).circles.descFactorial b : ℕ)
  let C : ℝ := 3^b*(j:ℝ)^(a+b)*(S:ℝ)^(a+b-2)
  have hM : ∑ t : f.support, q t*(t.val.cost:ℝ)^2 = FiniteForcing.costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost * (f t)^2 * (t.cost:ℝ)^2)
  have hq t : 0 ≤ q t := by dsimp [q]; positivity
  have hm : ∑ t,q t = orderedMass γ f := Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
  have hE := FiniteForcing.word_cost_energy j q (fun t => (t.val.cost:ℝ)) hq (hm.le.trans hv)
  rw [hM] at hE
  have hQ w : γ^(X w)*(v w)^2 ≤ Q w := by
    apply (mul_le_mul_of_nonneg_left (hdom w) (pow_nonneg hγ _)).trans_eq
    simp only [Q,q,Finset.prod_mul_distrib,←Finset.prod_pow,←Finset.prod_pow_eq_pow_sum,X]
  have hc w : (N w:ℝ)*(j:ℝ)^2 ≤ C*(X w:ℝ)^2 := by
    dsimp only [N,X,C]
    exact_mod_cast pin_count_price (a:=a) (b:=b) hj hs w
  have hj' : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hd' : ∑w, (N w:ℝ)*γ^(X w)*(v w)^2 ≤ C*FiniteForcing.costMoment γ f := by
    apply le_of_mul_le_mul_right (a:=(j:ℝ)^2) _ (sq_pos_of_pos hj')
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ w, C*(Q w*(X w:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro w _
        calc
          _ = ((N w:ℝ)*(j:ℝ)^2)*(γ^(X w)*(v w)^2) := by ring
          _ ≤ (C*(X w:ℝ)^2)*(Q w) := mul_le_mul (hc w) (hQ w) (by positivity) (by dsimp [C]; positivity)
          _ = _ := by ring
      _ = C*(∑w, Q w*(X w:ℝ)^2) := (Finset.mul_sum ..).symm
      _ ≤ C*((j:ℝ)^2*FiniteForcing.costMoment γ f) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
        simpa only [X,Q,Nat.cast_sum] using hE
      _ = _ := by ring
  unfold signedWordPrice momentWordPrice
  apply div_le_div_of_nonneg_right _ (by positivity)
  change 8^(1+4*a+2*b)*((4*d)*∑w, (N w:ℝ)*γ^(X w)*(v w)^2) ≤ _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' (by positivity)) (by positivity)).trans_eq (by dsimp [C]; ring)

/-- A price using a bounded-cost exponential moment. At scale `H ≥ S`,
the dependence on length is entirely in the exponential factor. -/
noncomputable def exponentialWordPrice (d m a b j : ℕ) (H M : ℝ) : ℝ :=
  8^(1+4*a+2*b) * (4*d) * 3^b * ((a+b).factorial:ℝ) * H^(a+b) *
    Real.exp (2*j*M/H) / ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ))

/-- Exponential moment of one letter at any scale above its cost bound. -/
theorem tilted_letter_mass {α : Type*} [Fintype α] (q x : α → ℝ)
    {H M : ℝ} (hH : 0 < H) (hx : ∀t, 0 ≤ x t ∧ x t ≤ H)
    (hq : ∀t, 0 ≤ q t) (hm : ∑t, q t ≤ 1) (hM : ∑t, q t*x t ≤ M) :
    (∑t, q t*Real.exp (x t/H)) ≤ Real.exp (2*M/H) := by
  have hpoint (t : α) : Real.exp (x t/H) ≤ 1+2*x t/H := by
    have hpos := div_nonneg (hx t).1 hH.le
    have habs : |x t/H| ≤ 1 := (abs_of_nonneg hpos).trans_le ((div_le_one hH).mpr (hx t).2)
    have he := (abs_le.mp (Real.abs_exp_sub_one_le habs)).2
    rw [abs_of_nonneg hpos] at he
    rw [mul_div_assoc]
    linarith only [he]
  calc
    _ ≤ ∑t,(q t+(2/H)*(q t*x t)) := Finset.sum_le_sum fun t _ =>
      (mul_le_mul_of_nonneg_left (hpoint t) (hq t)).trans_eq (by ring)
    _ = (∑t,q t)+(2/H)*(∑t,q t*x t) := by rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ 1+2*M/H := (add_le_add hm (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2/H))).trans_eq (by ring)
    _ ≤ _ := by linarith only [Real.add_one_le_exp (2*M/H)]

private theorem word_exponential_moment {α : Type*} [Fintype α] (q x : α → ℝ)
    (j : ℕ) {H M : ℝ} (hH : 0 < H) (hx : ∀t, 0 ≤ x t ∧ x t ≤ H)
    (hq : ∀t, 0 ≤ q t) (hm : ∑t, q t ≤ 1) (hM : ∑t, q t*x t ≤ M) :
    (∑w : Fin j → α, (∏i,q (w i))*Real.exp ((∑i,x (w i))/H)) ≤ Real.exp (2*j*M/H) := by
  have hsingle := tilted_letter_mass q x hH hx hq hm hM
  have hword (w : Fin j → α) :
      (∏i,q (w i))*Real.exp ((∑i,x (w i))/H) = ∏i,q (w i)*Real.exp (x (w i)/H) := by
    rw [Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_div]
  simp_rw [hword]
  rw [←Fintype.sum_pow (fun t => q t*Real.exp (x t/H)) j]
  have h := pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => mul_nonneg (hq t) (Real.exp_pos _).le) hsingle j
  apply h.trans_eq
  rw [←Real.exp_nat_mul]
  congr 1
  ring

/-- The pinned word price is controlled by the exponential moment of its
actual squared amplitudes, including any restrictions on the words. -/
theorem signedWordPrice_of_exponential_mass {d m a b j : ℕ} {γ H A : ℝ} (hγ : 0 ≤ γ)
    (hj : 0 < j) (hH : 0 < H) (f : DerivationTree →₀ ℝ) (v : (Fin j → f.support) → ℝ)
    (hmass : (∑ w : Fin j → f.support, γ^(∑i,(w i).val.cost)*(v w)^2 *
      Real.exp ((∑i,((w i).val.cost:ℝ))/H)) ≤ A) :
    signedWordPrice d m a b j γ f v ≤
      8^(1+4*a+2*b)*(4*d)*3^b*((a+b).factorial:ℝ)*H^(a+b)*A /
        ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  let X := fun w : Fin j → f.support => (∑ i,(w i).val.cost : ℕ)
  let N := fun w : Fin j → f.support =>
    ((wordShape w).squares.descFactorial a * (wordShape w).circles.descFactorial b : ℕ)
  let C := (3:ℝ)^b*((a+b).factorial:ℝ)*H^(a+b)
  have hN (w : Fin j → f.support) : (N w:ℝ) ≤ C*Real.exp ((X w:ℝ)/H) := by
    have hpos : 0 < X w := Finset.sum_pos (fun i _ => (w i).val.cost_pos)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0,hj⟩⟩)
    have geom := (TerminalChain.word_fourier_geometry hj w).2.2.2
    have hrow : (wordShape w).squares = X w := geom.1
    have hcol : (wordShape w).circles = 2*X w+1 := geom.2
    have hprice : N w ≤ 3^b*(X w)^(a+b) := by
      dsimp only [N]; rw [hrow,hcol]
      apply (Nat.mul_le_mul (Nat.descFactorial_le_pow _ _)
        ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega : 2*X w+1 ≤ 3*X w) b))).trans_eq
      rw [pow_add,mul_pow]
      ring
    have hl := (div_le_iff₀ (by positivity : (0:ℝ) < (a+b).factorial)).mp
      (Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (X w:ℝ)/H) (a+b))
    rw [div_pow] at hl
    have hh := (div_le_iff₀ (pow_pos hH _)).mp hl
    apply (show (N w:ℝ) ≤ (3:ℝ)^b*(X w:ℝ)^(a+b) by exact_mod_cast hprice).trans
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (3:ℝ)^b)).trans_eq (by dsimp [C]; ring)
  have hsum : (∑w : Fin j → f.support, (N w:ℝ)*γ^(X w)*(v w)^2) ≤ C*A := by
    calc _ ≤ ∑ w,C*(γ^(X w)*(v w)^2*Real.exp ((X w:ℝ)/H)) := by
           apply Finset.sum_le_sum
           intro w _
           rw [mul_assoc (N w:ℝ)]
           exact (mul_le_mul_of_nonneg_right (hN w) (by positivity : 0 ≤ γ^(X w)*(v w)^2)).trans_eq (by ring)
         _ ≤ C*A := by
           rw [←Finset.mul_sum]
           exact mul_le_mul_of_nonneg_left (by simpa only [X,Nat.cast_sum] using hmass) (by dsimp [C]; positivity)
  unfold signedWordPrice
  apply div_le_div_of_nonneg_right _ (by positivity)
  change 8^(1+4*a+2*b)*((4*d)*∑w, (N w:ℝ)*γ^(X w)*(v w)^2) ≤ _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)).trans_eq (by dsimp [C]; ring)

/-- All pin orders can be estimated at the scale of the larger of the tree
cutoff and the length. The factorial in the total number of pins is explicit. -/
theorem signedWordPrice_le_exponentialWordPrice {d m a b j : ℕ} {γ H : ℝ} (hγ : 0 ≤ γ)
    (hj : 0 < j) (hH : 0 < H) (f : DerivationTree →₀ ℝ) (hv : orderedMass γ f ≤ 1)
    (hs : ∀t∈f.support,(t.cost:ℝ) ≤ H) (v : (Fin j → f.support) → ℝ)
    (hdom : ∀w,(v w)^2 ≤ (∏l,f (w l).val)^2) :
    signedWordPrice d m a b j γ f v ≤ exponentialWordPrice d m a b j H (FiniteForcing.costMoment γ f) := by
  let q := fun t : f.support => γ^t.val.cost*(f t.val)^2
  let Q := fun w : Fin j → f.support => ∏i,q (w i)
  let X := fun w : Fin j → f.support => (∑ i,(w i).val.cost : ℕ)
  have hq t : 0 ≤ q t := by dsimp [q]; positivity
  have hm : ∑t,q t = orderedMass γ f := Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
  have hM : (∑t,q t*(t.val.cost:ℝ)) ≤ FiniteForcing.costMoment γ f := by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun (t : f.support) _ =>
      mul_le_mul_of_nonneg_left (show (t.val.cost:ℝ) ≤ (t.val.cost:ℝ)^2 by
        have : (1:ℝ) ≤ t.val.cost := by exact_mod_cast t.val.cost_pos
        nlinarith only [this,sq_nonneg ((t.val.cost:ℝ)-1)]) (hq t))).trans_eq
    exact Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have hE := word_exponential_moment q (fun t : f.support => (t.val.cost:ℝ)) j hH
    (fun t => ⟨Nat.cast_nonneg _, hs _ t.property⟩) hq (hm.le.trans hv) hM
  have hQ w : γ^(X w)*(v w)^2 ≤ Q w := by
    apply (mul_le_mul_of_nonneg_left (hdom w) (pow_nonneg hγ _)).trans_eq
    simp only [Q,q,Finset.prod_mul_distrib,←Finset.prod_pow,←Finset.prod_pow_eq_pow_sum,X]
  apply signedWordPrice_of_exponential_mass hγ hj hH
  apply (Finset.sum_le_sum (s:=Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_right (hQ w) (Real.exp_pos ((∑i,((w i).val.cost:ℝ))/H)).le).trans
  exact hE

/-- Each of the eight signed groups can use the smaller word price. The
group bounds depend only on its length and pin counts and on the
same tree-cost moment for all the groups. -/
theorem fixed_profile_cost_moment_bound {r c d m n S : ℕ} {γ H : ℝ}
    (hd : 0 < d) (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hv : orderedMass γ f ≤ 1) (hs : ∀t∈f.support,t.cost ≤ S)
    (hH : 0 < H) (hSH : (S:ℝ) ≤ H)
    (v : (u : ProfileGroup) → (Fin (groupLength n u) → f.support) → ℝ)
    (hdom : ∀u w,(v u w)^2 ≤ (∏l,f (w l).val)^2)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (T : ExceptionalTables M) :
    let R := fun u => Fintype.card (M.Rows u)
    let C := fun u => Fintype.card (M.Cols u)
    let CM := FiniteForcing.costMoment γ f
    let κ (u : ProfileGroup) (F : FourierIndex d m) := |groupKernel wordShape
      (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1) (v u) F|
    profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T) (fun u => 1+4*R u+2*C u) κ ≤
      Real.sqrt (∏u,min (momentWordPrice d m (R u) (C u) (groupLength n u) S CM)
        (exponentialWordPrice d m (R u) (C u) (groupLength n u) H CM)) := by
  intro R C CM κ
  apply (fixed_profile_signed_word_prices hd hγ hcal f hf v M rs cs T).trans
  apply Real.sqrt_le_sqrt
  apply Finset.prod_le_prod₀
  · intro u _
    unfold signedWordPrice
    exact div_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))) (by positivity)
  · intro u _
    exact le_min
      (signedWordPrice_le_momentWordPrice hγ (groupLength_pos n u) f hv (fun _ => hs) (v u) (hdom u))
      (signedWordPrice_le_exponentialWordPrice hγ (groupLength_pos n u) hH f hv
        (fun t ht => (Nat.cast_le.mpr (hs t ht)).trans hSH) (v u) (hdom u))

end EllipsoidFitting.Graph.HorizontalPins
