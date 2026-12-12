import roadmap.critical_escape_anchor_placement
import roadmap.critical_escape_endpoint_placements

/-! # Profile prices for both exterior columns of each tail

A tail can have zero, one, or two prescribed columns of Fourier degree one.
Each removes one power of the word volume from its squared group price.
The sorted profile sum charges the remaining powers and sums over the
eighty-one possible multiplicity assignments. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments HorizontalPins VerticalTailVariance
open private groupConstant placementConstant groupNumerator placement_of_volume_powers
  signed_volume_price_with_heads from roadmap.critical_escape_sparse_volume

open private anchorKernel anchored_group_square nested_ite from roadmap.critical_escape_anchor_placement

/-- Number of exterior pins required in a complete tail's table. -/
def endpointQuota (A : Fin 4 → Fin 3) (u : ProfileGroup) : ℕ :=
  if u.2 then 0 else (A u.1).val

/-- The cubic head saving and the price for the prescribed exterior tail columns. -/
def multiPinPower (A : Fin 4 → Fin 3) (u : ProfileGroup) (p : ℕ) : ℕ :=
  groupIncidencePower 3 u p - endpointQuota A u

/-- Each tail exhibits the required number of distinct physical columns of degree one. -/
def multiProfileFits {r c d m : ℕ} (A : Fin 4 → Fin 3) (M : PinMembership r c)
    (cs : Fin c ↪ Fin d) (F : ProfileGroup → FourierIndex d m) : Prop :=
  ∀ u, endpointQuota A u ≤ (Finset.univ.filter (fun i => isExteriorColumn (F u) ((M.colPin cs u) i))).card

private noncomputable def multiKernel {r c d m : ℕ} (A : Fin 4 → Fin 3) (M : PinMembership r c)
    (cs : Fin c ↪ Fin d) (K : ProfileGroup → FourierIndex d m → ℝ) (u : ProfileGroup) (F : FourierIndex d m) : ℝ :=
  if endpointQuota A u ≤ (Finset.univ.filter (fun i => isExteriorColumn F ((M.colPin cs u) i))).card
  then K u F else 0

/-- Sorted physical profile mass with actual volume, head and tail pricing, and
the exterior-column requirement imposed on each indicated table. -/
noncomputable def sortedMultiVolumeMass {z m d : ℕ} (A : Fin 4 → Fin 3) (k N : ℕ)
    (f : DerivationTree →₀ ℝ) (n : ℕ) (Q : SortedSharedProfile z m d) : ℝ :=
  let M := Q.2.2.1
  let rs := Q.2.2.2.1.1.placement
  let cs := Q.2.2.2.1.2.placement
  let T := Q.2.2.2.2.val
  if Valid M N z ∧ TriplePins M ∧ (∑u,multiPinPower A u (rowCount M u+colCount M u)) ≤ k then
    profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T) (fun u => 1+4*rowCount M u+2*colCount M u)
      (multiKernel A M cs (maskedGroupKernel f n (groupVolumeMask N)))
  else 0

open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

/-- Table-sum form of the sorted mass, with a joint test on its actual tables. -/
theorem sorted_multi_volume_eq_tables {z m d : ℕ} (A : Fin 4 → Fin 3) (k N : ℕ)
    (f : DerivationTree →₀ ℝ) (n : ℕ) (Q : SortedSharedProfile z m d) :
    let M := Q.2.2.1
    sortedMultiVolumeMass A k N f n Q =
      ∑ F : ProfileGroup → FourierIndex d m,
        if ((∑u,multiPinPower A u (rowCount M u+colCount M u)) ≤ k ∧ TriplePins M ∧
            ProfileFits N Q.toProfile F ∧ multiProfileFits A M Q.2.2.2.1.2.placement F)
        then ∏u,maskedGroupKernel f n (groupVolumeMask N) u (F u) else 0 := by
  intro M
  unfold sortedMultiVolumeMass
  by_cases h : Valid M N z ∧ TriplePins M ∧ (∑u,multiPinPower A u (rowCount M u+colCount M u)) ≤ k
  · rw [ite_eq_left h,profileMass]
    apply Finset.sum_congr (univ_eq _ _)
    intro F _
    simp only [ProfileFits,SortedSharedProfile.toProfile,show Valid Q.2.2.1 N z from h.1,
      show TriplePins M from h.2.1,h.2.2,true_and,multiKernel,Fintype.prod_ite_zero]
    simp only [nested_ite,multiProfileFits,M]
    split <;> rename_i hp <;> split <;> rename_i hq
    · rfl
    · exact (hq ⟨hp.1,hp.2⟩).elim
    · exact (hp ⟨hq.1,hq.2⟩).elim
    · rfl
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro F _
    refine ite_eq_right (fun ht => h ⟨ht.2.2.1.1,ht.2.1,ht.1⟩)

private theorem one_pin_iff {b d m : ℕ} (Q : Fin b ↪ Fin d) (F : FourierIndex d m) :
    1 ≤ (Finset.univ.filter (fun i => isExteriorColumn F (Q i))).card ↔
      ∃ i, (∑r,(F r (Q i)).val) = 1 := by
  change 0 < (Finset.univ.filter _).card ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

private theorem double_union {a b d m : ℕ} (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (K : FourierIndex d m → ℝ) :
    (∑ F ∈ Finset.univ.filter (UsesPins P Q), (if 2 ≤
      (Finset.univ.filter (fun i => isExteriorColumn F (Q i))).card then K F else 0)^2) ≤
    ∑ ij : {ij : Fin b × Fin b // ij.1 ≠ ij.2}, ∑ F ∈ Finset.univ.filter
      (fun F => UsesPins P Q F ∧ isExteriorColumn F (Q ij.val.1) ∧ isExteriorColumn F (Q ij.val.2)), (K F)^2 := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro F _
  have hnonneg (ij : {ij : Fin b × Fin b // ij.1 ≠ ij.2}) :
      0 ≤ (if UsesPins P Q F ∧ isExteriorColumn F (Q ij.val.1) ∧ isExteriorColumn F (Q ij.val.2) then (K F)^2 else 0) :=
    ite_nonneg (sq_nonneg _) (by rfl)
  by_cases hp : UsesPins P Q F
  · by_cases he : 2 ≤ (Finset.univ.filter (fun i => isExteriorColumn F (Q i))).card
    · obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp he
      let ij : {ij : Fin b × Fin b // ij.1 ≠ ij.2} := ⟨(i,j),hij⟩
      have htop := Finset.single_le_sum (s:=Finset.univ) (fun ij _ => hnonneg ij) (Finset.mem_univ ij)
      simpa only [hp,he,ite_true,ij,true_and,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,
        and_self] using htop
    · simp only [hp,he,ite_true,ite_false,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      simpa only [hp] using Finset.sum_nonneg (s:=Finset.univ) (fun ij _ => hnonneg ij)
  · simp [hp]

private theorem multi_group_square {r c d m n N S : ℕ} (hd : 0 < d) (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hsN : S ≤ N) (hv : orderedMass γ f ≤ 1)
    {Q : ℝ} (hQ : 1 ≤ Q) (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ Q)
    (A : Fin 4 → Fin 3) (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d)
    (u : ProfileGroup) (hab : rowCount M u+colCount M u ≤ 54) :
    let a := rowCount M u
    let b := colCount M u
    let K := maskedGroupKernel (d:=d) (m:=m) f n (groupVolumeMask N)
    8^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter (UsesPins (M.rowPin rs u) (M.colPin cs u)), (multiKernel A M cs K u F)^2) ≤
      (groupConstant*Q)*(d:ℝ)*(N:ℝ)^(multiPinPower A u (a+b)) /
        ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  intro a b K
  let P := groupVolumeMask (f:=f) (n:=n) N
  let v := maskedGroupAmplitude f n P u
  let t := endpointQuota A u
  have ht : t ≤ 2 := by
    dsimp [t,endpointQuota]
    split
    · decide
    · exact Nat.le_of_lt_succ (A u.1).isLt
  by_cases ht0 : t=0
  · have h0 : endpointQuota A u=0 := ht0
    have hh := anchored_group_square (n:=n) hd hN hγ hcal f hf hs hsN hv hQ hM ∅ M rs cs u hab
    simpa only [anchorKernel,multiKernel,h0,Nat.zero_le,ite_true,tailAnchored,Finset.notMem_empty,false_and,
      and_false,false_implies,anchoredPinPower,ite_false,multiPinPower,Nat.sub_zero] using hh
  have htail : u.2=false := by
    by_contra! hn
    exact ht0 (by simp [t,endpointQuota,hn])
  by_cases ht1 : t=1
  · have h1 : endpointQuota A u=1 := ht1
    have hh := anchored_group_square (n:=n) hd hN hγ hcal f hf hs hsN hv hQ hM {u.1} M rs cs u hab
    simpa only [anchorKernel,multiKernel,h1,one_pin_iff,tailAnchored,htail,Finset.mem_singleton_self,
      and_self,true_implies,anchoredPinPower,ite_true,multiPinPower,groupIncidencePower,Bool.false_eq_true,ite_false,Nat.sub_zero] using hh
  have h2 : endpointQuota A u=2 := by change t=2; omega
  have h0 (w) : 0 ≤ v w := by dsimp [v,maskedGroupAmplitude]; split <;> positivity
  have hvol (w) (hw : v w ≠ 0) : 2*(∑i,(w i).val.cost)+1 ≤ N := by
    by_contra hn
    exact hw (ite_eq_right (show ¬P u w from hn))
  let I := {ij : Fin b × Fin b // ij.1 ≠ ij.2}
  let pr := M.rowPin rs u
  let pc := M.colPin cs u
  have hemi (ij : I) := two_exterior_word_volume_square hd hγ hcal (groupLength_pos n u) f hf hv v h0
    (maskedGroupAmplitude_sq_le P u) hvol pr pc ij.property
  have hu := mul_le_mul_of_nonneg_left (double_union pr pc (K u))
    (show 0 ≤ (8:ℝ)^(1+4*a+2*b) by positivity)
  simp only [multiKernel,h2]
  apply hu.trans
  rw [Finset.mul_sum]
  have hind (ij : I) : 8^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter (fun F =>
      UsesPins pr pc F ∧ isExteriorColumn F (pc ij.val.1) ∧ isExteriorColumn F (pc ij.val.2)),(K u F)^2) ≤
      8^(1+4*a+2*b)*(8*(d:ℝ))*(N:ℝ)^(a+b-2)/((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
    simpa only [K,maskedGroupKernel,sq_abs] using hemi ij
  apply (Finset.sum_le_sum (s:=Finset.univ) fun (ij : I) _ => hind ij).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb : b ≤ 54 := by dsimp [b]; omega
  have hc : Fintype.card I ≤ 54^2 := (Fintype.card_subtype_le _).trans (by
    simp only [Fintype.card_prod,Fintype.card_fin,pow_two]; exact Nat.mul_le_mul hb hb)
  have h8 : (8:ℝ)^(1+4*a+2*b) ≤ 8^217 := by
    apply pow_le_pow_right₀ (by norm_num); dsimp only [a,b]; omega
  have hn : (Fintype.card I:ℝ)*8^(1+4*a+2*b)*8 ≤ groupConstant*Q := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le (α:=ℝ).mpr hc) h8 (by positivity) (by positivity))
      (by norm_num : (0:ℝ) ≤ 8)).trans
    have hg : ((54^2:ℕ):ℝ)*8^217*8 ≤ groupConstant := by unfold groupConstant; norm_num
    exact hg.trans (le_mul_of_one_le_right (by unfold groupConstant; positivity) hQ)
  simp only [multiPinPower,h2,groupIncidencePower,htail,Bool.false_eq_true,ite_false,Nat.sub_zero]
  calc _ = ((Fintype.card I:ℝ)*8^(1+4*a+2*b)*8)*(d:ℝ)*(N:ℝ)^(a+b-2) := by dsimp only [a,b]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)


private theorem sorted_multi_one_assignment {z k d m n N S : ℕ} (hz : z ≤ 6) (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hsN : S ≤ N) (hv : orderedMass γ f ≤ 1)
    {Q : ℝ} (hQ : 1 ≤ Q) (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ Q)
    (A : Fin 4 → Fin 3) :
    (d:ℝ)^(z+3)*(16*16^(12*z+36)*(∑B : SortedSharedProfile z m d,sortedMultiVolumeMass A k N f n B)) ≤
      recoveredProfileConstant^(z+3)*(d:ℝ)^4*(placementConstant*Q^4*(Real.sqrt N)^k) := by
  let V := placementConstant*Q^4*(Real.sqrt N)^k
  have hV : 0 ≤ V := by dsimp [V,placementConstant,groupConstant]; positivity
  apply sum_sorted_profile_prices _ hV
  intro r c M
  let power (u : ProfileGroup) := multiPinPower A u (rowCount M u+colCount M u)
  by_cases H : Valid M N z ∧ TriplePins M ∧ ∑u,power u ≤ k
  · dsimp only [power] at H
    simp only [sortedMultiVolumeMass,ite_eq_left H]
    have bound := placement_of_volume_powers hN hQ M H.1 hm hmN hdN H.2.1 hz power H.2.2
      (fun q => profileMass (M.rowPin q.1.1.placement) (M.colPin q.1.2.placement)
        (M.placeTables q.1.1.placement q.1.2.placement q.2.val) (fun u => 1+4*rowCount M u+2*colCount M u)
        (multiKernel A M q.1.2.placement (maskedGroupKernel f n (groupVolumeMask N)))) (by
      intro q
      apply (profileMass_le_sqrt _ _ _ _ _ (fun u F => by
        unfold multiKernel
        exact ite_nonneg (abs_nonneg _) (le_refl _))).trans
        (Real.sqrt_le_sqrt _)
      apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      intro u _
      have hr : rowCount M u ≤ r.val := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => u ∈ M.rows i)
      have hc : colCount M u ≤ c.val := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => u ∈ M.cols i)
      have hsum := H.1.pins
      have hab : rowCount M u+colCount M u ≤ 54 := by omega
      simpa only [show (Fintype.card ProfileGroup:ℝ)=8 by norm_num [ProfileGroup]] using
        multi_group_square (n:=n) hd hN hγ hcal f hf hs hsN hv hQ hM A M q.1.1.placement q.1.2.placement u hab)
    apply bound.trans
    calc _ = 1*((d:ℝ)^4*V) := by dsimp [V]; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2^(1024*(z+3)) from one_le_pow₀ (by norm_num))
           (show 0≤(d:ℝ)^4*V by positivity)).trans_eq (mul_assoc ..).symm
  · dsimp only [power] at H
    simp only [sortedMultiVolumeMass,ite_eq_right H,Finset.sum_const_zero,mul_zero]
    positivity

/-- Uniform constant for the eighty-one possible exterior multiplicity assignments. -/
noncomputable def multiProfileConstant : ℝ := 81*recoveredProfileConstant^9*placementConstant

theorem multiProfileConstant_nonneg : 0 ≤ multiProfileConstant := by
  unfold multiProfileConstant recoveredProfileConstant placementConstant groupConstant; positivity

/-- Sum of the sorted realized-volume prices for all choices of anchored tails
at bounded deficit. The input is charged only for the powers remaining in the
individual groups after the two discounts. -/
theorem sorted_multi_volume_sum {z k d m n N S : ℕ} (hz : z ≤ 6) (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hsN : S ≤ N) (hv : orderedMass γ f ≤ 1)
    {M₃ : ℝ} (hM₀ : 0 ≤ M₃) (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) :
    (d:ℝ)^(z+3)*(16*16^(12*z+36)*(∑ A : Fin 4 → Fin 3,∑ B : SortedSharedProfile z m d,sortedMultiVolumeMass A k N f n B)) ≤
      multiProfileConstant*(1+M₃)^4*(d:ℝ)^4*(Real.sqrt N)^k := by
  let V := placementConstant*(1+M₃)^4*(Real.sqrt N)^k
  have hV : 0 ≤ V := by dsimp [V,placementConstant,groupConstant]; positivity
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun (A : Fin 4 → Fin 3) _ =>
    sorted_multi_one_assignment (n:=n) (k:=k) hz hd hN hm hmN hdN hγ hcal f hf hs hsN hv
      (show 1 ≤ 1+M₃ by linarith) (hM.trans (by linarith)) A)
  simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul] at h
  have hB := pow_le_pow_right₀ (show 1 ≤ recoveredProfileConstant by unfold recoveredProfileConstant; exact one_le_pow₀ (by norm_num))
    (show z+3 ≤ 9 by omega)
  apply h.trans
  calc _ = 81*((recoveredProfileConstant^(z+3)*(d:ℝ)^4)*V) := by norm_num [V]; ring
       _ ≤ 81*((recoveredProfileConstant^9*(d:ℝ)^4)*V) := by
         exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) hV) (by norm_num)
       _ = _ := by dsimp [multiProfileConstant,V]; ring

end EllipsoidFitting.Roadmap.ProfileEscape
