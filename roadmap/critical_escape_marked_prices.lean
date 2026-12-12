import roadmap.critical_word_price_moments
import roadmap.critical_escape_marked_cover

/-! # Pin counts for words containing a discarded tree

The squared Fourier price of a marked word gains the discarded coefficient
mass times its length, even when row and column labels are prescribed. The
exponential tilt keeps all the falling-factorial pin weights in this estimate. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open EllipsoidFitting.Roadmap EllipsoidFitting.Roadmap.ShortCollision

private theorem hit_word_power {ι : Type*} [Fintype ι] (q : ι → ℝ) (P : ι → Prop)
    (hq : ∀ t, 0 ≤ q t) (j : ℕ) :
    (∑ w : Fin j → ι, if ∃ i, P (w i) then ∏ i,q (w i) else 0) ≤
      (∑t, if P t then q t else 0)*j*(∑t,q t)^(j-1) := by
  let u := fun t => if ¬P t then q t else 0
  have hu t : 0 ≤ u t := by dsimp [u]; split <;> simp [hq]
  have huq t : u t ≤ q t := by dsimp [u]; split <;> simp [hq]
  have hfull := Fintype.sum_pow q j
  have hrest := Fintype.sum_pow u j
  have hdiff : (∑t,q t) - (∑t,u t) = ∑t, if P t then q t else 0 := by
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by by_cases h : P t <;> simp [u,h]
  have hword : (∑ w : Fin j → ι, if ∃ i, P (w i) then ∏i,q (w i) else 0) =
      (∑t,q t)^j - (∑t,u t)^j := by
    rw [hfull,hrest,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    change _ = _ - ∏i,if ¬P (w i) then q (w i) else 0
    rw [Fintype.prod_ite_zero]
    by_cases h : ∃ i,P (w i)
    · simp [h,show ¬(∀ i, ¬P (w i)) from fun hn => h.elim (fun i hi => hn i hi)]
    · simp [show ∀ i, ¬P (w i) from fun i hi => h ⟨i,hi⟩]
  rw [hword,←hdiff]
  have hle := Finset.sum_le_sum (s:=Finset.univ) fun t _ => huq t
  have h := abs_pow_sub_pow_le (∑t,q t) (∑t,u t) j
  simpa only [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => hu t) hle j)),
    abs_of_nonneg (sub_nonneg.mpr hle),abs_of_nonneg (Finset.sum_nonneg fun t _ => hq t),
    abs_of_nonneg (Finset.sum_nonneg fun t _ => hu t),max_eq_left hle] using h

/-- Marking at least one letter keeps its squared mass in the exponential word
moment. Only the cost of that one letter pays the worst possible tilt. -/
theorem tilted_marked_word_mass {ι : Type*} [Fintype ι] (q x : ι → ℝ) (P : ι → Prop)
    {H M : ℝ} (hH : 0 < H) (hx : ∀t, 0 ≤ x t ∧ x t ≤ H)
    (hq : ∀t, 0 ≤ q t) (hm : ∑t,q t ≤ 1) (hM : ∑t,q t*x t ≤ M) (j : ℕ) :
    (∑ w : Fin j → ι, if ∃ i, P (w i) then
      (∏i,q (w i))*Real.exp ((∑i,x (w i))/H) else 0) ≤
      (3*j*(∑t,if P t then q t else 0))*Real.exp (2*j*M/H) := by
  let u := fun t => q t*Real.exp (x t/H)
  have hu t : 0 ≤ u t := mul_nonneg (hq t) (Real.exp_pos _).le
  have hsingle := tilted_letter_mass q x hH hx hq hm hM
  have hmark : (∑t,if P t then u t else 0) ≤ 3*∑t,if P t then q t else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    split_ifs
    · exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ((div_le_one hH).mpr (hx t).2)).trans
        Real.exp_one_lt_three.le) (hq t)).trans_eq (mul_comm ..)
    · simp
  have hM₀ := (Finset.sum_nonneg fun t _ => mul_nonneg (hq t) (hx t).1).trans hM
  have hp : (∑t,u t)^(j-1) ≤ Real.exp (2*j*M/H) := by
    apply (pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => hu t) hsingle _).trans
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : ((j-1:ℕ):ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
    exact (mul_le_mul_of_nonneg_right hn (div_nonneg (by linarith) hH.le)).trans_eq (by ring)
  have hprod (w : Fin j → ι) : (∏i,q (w i))*Real.exp ((∑i,x (w i))/H) = ∏i,u (w i) := by
    dsimp only [u]; rw [Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_div]
  simp_rw [hprod]
  apply (hit_word_power u P hu j).trans
  have hmark₀ : 0 ≤ ∑t,if P t then q t else 0 := Finset.sum_nonneg fun t _ => by split <;> simp [hq]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hmark (Nat.cast_nonneg _)) hp (pow_nonneg (Finset.sum_nonneg fun t _ => hu t) _)
    (by positivity)).trans_eq (by ring)

/-- Sum of the squared masses of the discarded trees, in the same coefficient
law as the horizontal Fourier prices. -/
theorem marked_letter_mass_eq {γ : ℝ} (f : DerivationTree →₀ ℝ) (T : ℕ) :
    (∑t : f.support, if T< t.val.cost then γ^t.val.cost*(f t.val)^2 else 0) =
      orderedMass γ f - orderedMass γ (shortInput T f) := by
  rw [orderedMass_shortInput,Finset.sum_filter]
  unfold orderedMass
  rw [←Finset.sum_sub_distrib,←Finset.sum_coe_sort f.support]
  exact Finset.sum_congr rfl fun t _ => by by_cases ht : T< t.val.cost <;> simp [ht, show (t.val.cost ≤ T) ↔ ¬T< t.val.cost from not_lt.symm]

/-- Price of a signed word that vanishes unless it contains a tree above
the cutoff. The estimate is uniform in both pin counts and carries the
discarded squared mass even after introducing the exponential tilt. -/
theorem marked_signed_word_price {d m a b j T : ℕ} {γ H : ℝ} (hγ : 0 ≤ γ)
    (hj : 0 < j) (hH : 0 < H) (f : DerivationTree →₀ ℝ) (hv : orderedMass γ f ≤ 1)
    (hs : ∀t∈f.support,(t.cost:ℝ) ≤ H) (v : (Fin j → f.support) → ℝ)
    (hdom : ∀w,(v w)^2 ≤ (∏i,f (w i).val)^2)
    (hmark : ∀w,(∀i,(w i).val.cost ≤ T) → v w=0) :
    signedWordPrice d m a b j γ f v ≤
      min 1 (3*j*(orderedMass γ f-orderedMass γ (shortInput T f))) *
        exponentialWordPrice d m a b j H (FiniteForcing.costMoment γ f) := by
  let q := fun t : f.support => γ^t.val.cost*(f t.val)^2
  let M := FiniteForcing.costMoment γ f
  let L := orderedMass γ f-orderedMass γ (shortInput T f)
  have hq t : 0 ≤ q t := by dsimp only [q]; positivity
  have hmass : ∑t,q t ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hv
  have hM : (∑t,q t*(t.val.cost:ℝ)) ≤ M := by
    apply (Finset.sum_le_sum (s:=Finset.univ) fun (t : f.support) _ =>
      mul_le_mul_of_nonneg_left (show (t.val.cost:ℝ) ≤ (t.val.cost:ℝ)^2 by
        have : (1:ℝ) ≤ t.val.cost := by exact_mod_cast t.val.cost_pos
        nlinarith only [this,sq_nonneg ((t.val.cost:ℝ)-1)]) (hq t)).trans_eq
    exact Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have h := tilted_marked_word_mass q (fun t => (t.val.cost:ℝ)) (fun t => T< t.val.cost)
    hH (fun t => ⟨Nat.cast_nonneg _,hs _ t.property⟩) hq hmass hM j
  have hL : (∑t : f.support, @ite ℝ (T< t.val.cost) (Classical.propDecidable _) (q t) 0) = L := by
    apply Eq.trans _ (marked_letter_mass_eq f T)
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : T< t.val.cost <;> simp only [ht,ite_true,ite_false,q]
  rw [hL] at h
  have hE : (∑w : Fin j → f.support, γ^(∑i,(w i).val.cost)*(v w)^2*Real.exp ((∑i,((w i).val.cost:ℝ))/H)) ≤
      (3*j*L)*Real.exp (2*j*M/H) := by
    apply le_trans _ h
    apply Finset.sum_le_sum
    intro w _
    split_ifs with hw
    · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply (mul_le_mul_of_nonneg_left (hdom w) (pow_nonneg hγ _)).trans_eq
      simp only [q,Finset.prod_mul_distrib,←Finset.prod_pow,←Finset.prod_pow_eq_pow_sum]
    · have hz := hmark w fun i => le_of_not_gt fun hi => hw ⟨i,hi⟩
      simp [hz]
  have hprice := signedWordPrice_of_exponential_mass (d:=d) (m:=m) (a:=a) (b:=b) hγ hj hH f v hE
  have hboth := signedWordPrice_le_exponentialWordPrice (d:=d) (m:=m) (a:=a) (b:=b) hγ hj hH f hv hs v hdom
  rcases le_total 1 (3*(j:ℝ)*L) with hle | hle
  · simpa only [min_eq_left hle,one_mul,L] using hboth
  · rw [min_eq_right hle]
    apply hprice.trans_eq
    unfold exponentialWordPrice
    dsimp only [M,L]
    ring

/-- If one of the head and tail groups in each of four copies is marked,
the profile retains a square-root mass gain for each of those four groups.
The length used for a marked head is one. -/
theorem four_marked_profile_price {r c d m n T : ℕ} {γ H : ℝ}
    (hd : 0< d) (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hv : orderedMass γ f ≤ 1) (hH : 0< H) (hs : ∀t∈f.support,(t.cost:ℝ) ≤ H)
    (chooseHead : Fin 4 → Bool)
    (v : (u : ProfileGroup) → (Fin (groupLength n u) → f.support) → ℝ)
    (hdom : ∀u w,(v u w)^2 ≤ (∏i,f (w i).val)^2)
    (hmark : ∀ (u : ProfileGroup), u.2=chooseHead u.1 → ∀w,(∀i,(w i).val.cost ≤ T) → v u w=0)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (tables : ExceptionalTables M) :
    let L := orderedMass γ f-orderedMass γ (shortInput T f)
    let W (u : ProfileGroup) := exponentialWordPrice d m (rowCount M u) (colCount M u)
      (groupLength n u) H (FiniteForcing.costMoment γ f)
    let kernel (u : ProfileGroup) (F : FourierIndex d m) := |groupKernel wordShape
      (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1) (v u) F|
    profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs tables)
      (fun u => 1+4*rowCount M u+2*colCount M u) kernel ≤
      Real.sqrt (∏i : Fin 4,min 1 (3*(groupLength n (i,chooseHead i):ℝ)*L)) * Real.sqrt (∏u,W u) := by
  intro L W kernel
  let gain (u : ProfileGroup) := if u.2=chooseHead u.1 then min 1 (3*(groupLength n u:ℝ)*L) else 1
  have hL : 0 ≤ L := by
    rw [show L = _ from (marked_letter_mass_eq (γ:=γ) f T).symm]
    exact Finset.sum_nonneg fun t _ => by split <;> positivity
  have hgain (u) : 0 ≤ gain u := by
    dsimp only [gain]
    split
    · exact le_min zero_le_one (by positivity)
    · exact zero_le_one
  have hprice (u) : signedWordPrice d m (rowCount M u) (colCount M u) (groupLength n u) γ f (v u) ≤ gain u*W u := by
    dsimp only [gain]
    split_ifs with h
    · exact marked_signed_word_price hγ (groupLength_pos n u) hH f hv hs (v u) (hdom u) (hmark u h)
    · rw [one_mul]
      exact signedWordPrice_le_exponentialWordPrice hγ (groupLength_pos n u) hH f hv hs (v u) (hdom u)
  have hprod : (∏u,gain u) = ∏i : Fin 4,min 1 (3*(groupLength n (i,chooseHead i):ℝ)*L) := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_bool]
    cases h : chooseHead i <;> simp [gain,h]
  apply (fixed_profile_signed_word_prices hd hγ hcal f hf v M rs cs tables).trans
  calc
    _ ≤ Real.sqrt (∏u,gain u*W u) := Real.sqrt_le_sqrt (Finset.prod_le_prod₀ (fun u _ => by
      unfold signedWordPrice; exact div_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => by positivity))) (by positivity)) (fun u _ => hprice u))
    _ = _ := by rw [Finset.prod_mul_distrib,Real.sqrt_mul (Finset.prod_nonneg fun u _ => hgain u),hprod]

open EllipsoidFitting.Roadmap.ProfileEscape

/-- Sum over all physical pin sets and exceptional tables of a fixed
membership. Each marked group keeps its discarded-mass factor after
the sum over the physical labels. -/
theorem marked_profile_placement_price {r c d m n N z T : ℕ} {γ H : ℝ}
    (hd : 0< d) (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : orderedMass γ f ≤ 1)
    (hH : 0< H) (hs : ∀t∈f.support,(t.cost:ℝ) ≤ H) (pick : Fin 4 → Bool)
    (M : PinMembership r c) (hV : Valid M N z) (hm : d^2 ≤ 8*m)
    (hmr : 2*r ≤ m) (hdc : 2*c ≤ d) (ht : TriplePins M) :
    let L := orderedMass γ f-orderedMass γ (shortInput T f)
    let G := Real.sqrt (∏i : Fin 4,min 1 (3*(groupLength n (i,pick i):ℝ)*L))
    let W (u : ProfileGroup) := let a := rowCount M u; let b := colCount M u
      (8:ℝ)^(1+4*a+2*b)*(4*d)*3^b*((a+b).factorial:ℝ)*H^(a+b)*
        Real.exp (2*(groupLength n u:ℝ)*FiniteForcing.costMoment γ f/H)
    ((d:ℝ)/4)^(z+3) *
      (∑ q : (PinSet r m × PinSet c d) × SharedExceptional M,
        profileMass (M.rowPin q.1.1.placement) (M.colPin q.1.2.placement)
          (M.placeTables q.1.1.placement q.1.2.placement q.2.val)
          (fun u => 1+4*rowCount M u+2*colCount M u) (maskedGroupKernel f n (longGroupMask T pick))) ≤
      (Fintype.card (SharedExceptional M):ℝ)*G*Real.sqrt (∏u,W u) := by
  intro L G W
  let P := (PinSet r m × PinSet c d) × SharedExceptional M
  let D := ((d:ℝ)/4)^(z+3)
  let U := Real.sqrt (∏u,W u / ((m.descFactorial (rowCount M u):ℝ)*(d.descFactorial (colCount M u):ℝ)))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hW (u) : 0 ≤ W u := by dsimp only [W]; positivity
  have hu : D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U) ≤ Real.sqrt (∏u,W u) := by
    have hh := profile_placement_sum_le_dimension M hV hm hmr hdc
      (fun i => (by decide : 2 ≤ 3).trans (ht.1 i)) (fun i => (by decide : 2 ≤ 3).trans (ht.2 i)) W hW
      (fun _ _ => U) (fun _ _ => le_rfl)
    simpa only [D,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_fin,mul_assoc] using hh
  have hcard : Fintype.card P ≤ m.descFactorial r*d.descFactorial c*Fintype.card (SharedExceptional M) := by
    simpa only [P,Fintype.card_prod,pinSet_card] using Nat.mul_le_mul_right (Fintype.card (SharedExceptional M))
      (Nat.mul_le_mul (Nat.choose_le_descFactorial m r) (Nat.choose_le_descFactorial d c))
  have hsingle (q : P) : profileMass (M.rowPin q.1.1.placement) (M.colPin q.1.2.placement)
      (M.placeTables q.1.1.placement q.1.2.placement q.2.val)
      (fun u => 1+4*rowCount M u+2*colCount M u) (maskedGroupKernel f n (longGroupMask T pick)) ≤ G*U :=
    four_marked_profile_price hd hγ hcal f hf hv hH hs pick _
      (maskedGroupAmplitude_sq_le (longGroupMask T pick)) (longGroupAmplitude_vanishes pick)
      M q.1.1.placement q.1.2.placement q.2.val
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun (q : P) _ => hsingle q
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hbound := hsum.trans (mul_le_mul_of_nonneg_right
    (show (Fintype.card P:ℝ) ≤ (m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(Fintype.card (SharedExceptional M):ℝ) by exact_mod_cast hcard)
    (mul_nonneg hG hU))
  apply (mul_le_mul_of_nonneg_left hbound hD).trans
  calc _ = ((Fintype.card (SharedExceptional M):ℝ)*G) *
            (D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hu (mul_nonneg (Nat.cast_nonneg _) hG)

/-- Summing the sixteen head/tail choices multiplies their common placement
bound by this fourth power. A head has one chance to contain a long tree,
and a tail at location `n+1` has `n+1` chances. -/
theorem sum_marked_choice_factors (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (∑pick : Fin 4 → Bool, Real.sqrt (∏i : Fin 4,min 1 (3*(groupLength n (i,pick i):ℝ)*L))) =
      (Real.sqrt (min 1 (3*L)) + Real.sqrt (min 1 (3*((n+1:ℕ):ℝ)*L)))^4 := by
  let g := fun b : Bool => if b then Real.sqrt (min 1 (3*L)) else Real.sqrt (min 1 (3*((n+1:ℕ):ℝ)*L))
  have hchoice (pick : Fin 4 → Bool) : Real.sqrt (∏i : Fin 4,min 1 (3*(groupLength n (i,pick i):ℝ)*L)) =
      ∏i,g (pick i) := by
    rw [Real.sqrt_prod _ (fun i _ => le_min zero_le_one (by positivity))]
    apply Finset.prod_congr rfl
    intro i _
    cases pick i <;> simp [groupLength,g]
  simp_rw [hchoice]
  rw [←Fintype.sum_pow g,Fintype.sum_bool]
  simp [g]

end EllipsoidFitting.Graph.HorizontalPins
