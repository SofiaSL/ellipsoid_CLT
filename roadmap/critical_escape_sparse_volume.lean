import roadmap.critical_escape_sparse_minimum
import roadmap.critical_escape_volume_prices

/-! # Actual pin incidences in the localized low-deficit fourth trace

At fixed deficit between two and six, the original Wick terms that have
at most `k` incidences and fit the realized-volume mask cost at most a
constant times `(√N)^k / d^(z-1)`. Sorting preserves the individual group
counts appearing in the incidence test. For length-one heads a cubic cost moment
pays for up to three incidences in each group. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments HorizontalPins VerticalTailVariance

open private incidence_sum from roadmap.critical_profile_placement_mass
open private tableCount from roadmap.critical_profile_bounded_deficit
open private sectorVolume_iff shrink_profile_volume from roadmap.critical_escape_late_cost
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

private noncomputable def groupConstant : ℝ := 8^217*4*3^54

private noncomputable def placementConstant : ℝ := (tableCount:ℝ)*groupConstant^4

/-- Numerator of one recovered group price at the realized volume. -/
private noncomputable def groupNumerator (h d N : ℕ) (Q : ℝ) (u : ProfileGroup) (a b : ℕ) : ℝ :=
  (groupConstant*Q)*(d:ℝ)*(N:ℝ)^groupIncidencePower h u (a+b)

private theorem placement_of_volume_powers {r c d m N z k : ℕ} {Q : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (M : PinMembership r c) (hV : Valid M N z) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hT : TriplePins M) (hz : z ≤ 6) (power : ProfileGroup → ℕ) (hk : ∑u,power u ≤ k)
    (mass : (PinSet r m × PinSet c d) × SharedExceptional M → ℝ)
    (hfixed : ∀q, mass q ≤ Real.sqrt (∏u,(groupConstant*Q)*(d:ℝ)*(N:ℝ)^(power u) /
      ((m.descFactorial (rowCount M u):ℝ)*(d.descFactorial (colCount M u):ℝ)))) :
    ((d:ℝ)/4)^(z+3)*(∑q,mass q) ≤ placementConstant*Q^4*(d:ℝ)^4*(Real.sqrt N)^k := by
  let R := rowCount M
  let C := colCount M
  let W := fun u => (groupConstant*Q)*(d:ℝ)*(N:ℝ)^(power u)
  let U := Real.sqrt (∏u,W u / ((m.descFactorial (R u):ℝ)*(d.descFactorial (C u):ℝ)))
  let D := ((d:ℝ)/4)^(z+3)
  let P := (PinSet r m × PinSet c d) × SharedExceptional M
  have hI : 2*(∑u,R u)+(∑u,C u) ≤ 6*z+18 := hV.incidences
  have hcol : (∑j,(M.cols j).card) = ∑u,C u := by
    simpa only [C,colCount,PinMembership.Cols,←Nat.card_eq_fintype_card] using incidence_sum M.cols
  obtain ⟨hrv,hcv⟩ := valid_triple_pin_volume M hV hT.1 hT.2
  have hcard : Fintype.card P ≤ (m.descFactorial r*d.descFactorial c)*tableCount := by
    have hr54 : r ≤ 54 := by have := hV.pins; omega
    have ht : Nat.card (SharedExceptional M) ≤ tableCount := by
      apply ((shared_exceptional_card M).trans (min_le_left _ _)).trans
      apply (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right 6561 hr54) 1) _).trans
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.card_eq_fintype_card] at ht
    simpa only [P,Fintype.card_prod,pinSet_card] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_descFactorial m r) (Nat.choose_le_descFactorial d c)) ht
  have hW u : 0 ≤ W u := by dsimp [W,groupConstant]; positivity [zero_le_one.trans hQ]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hu : D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U) ≤ Real.sqrt (∏u,W u) := by
    have H := profile_placement_sum_le_dimension M hV hm (by omega) (by omega)
      (fun i => (by decide : 2 ≤ 3).trans (hT.1 i)) (fun i => (by decide : 2 ≤ 3).trans (hT.2 i)) W hW
      (fun _ _ => U) (fun _ _ => le_rfl)
    simpa only [D,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_fin,mul_assoc] using H
  have hsum : (∑ q : P, mass q)
      ≤ ((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(tableCount:ℝ))*U := by
    have H := Finset.sum_le_sum (s:=Finset.univ) fun (q : P) _ => hfixed q
    apply H.trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)
  have hprod : Real.sqrt (∏u,W u) ≤ (groupConstant*Q)^4*(d:ℝ)^4*(Real.sqrt N)^k := by
    have hg : 0 ≤ groupConstant := by unfold groupConstant; positivity
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity [zero_le_one.trans hQ])).mp
    rw [Real.sq_sqrt (Finset.prod_nonneg fun u _ => hW u)]
    have h8 : Fintype.card ProfileGroup=8 := by decide
    simp only [W,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_const,Finset.card_univ,h8]
    rw [←mul_pow groupConstant Q 8]
    calc
      _ ≤ ((groupConstant*Q)^8*(d:ℝ)^8)*(N:ℝ)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr hN) hk) (by positivity)
      _ = _ := by
        have he : ((Real.sqrt (N:ℝ))^k)^2 = (N:ℝ)^k := by
          rw [←pow_mul,pow_mul' (Real.sqrt (N:ℝ)) k 2,Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [mul_pow _ ((Real.sqrt (N:ℝ))^k),he]
        ring
  calc
    _ ≤ D*(((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*(tableCount:ℝ))*U) := mul_le_mul_of_nonneg_left hsum hD
    _ = (tableCount:ℝ)*(D*((m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*U)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hu.trans hprod) (Nat.cast_nonneg _)).trans_eq (by dsimp only [placementConstant]; ring)

private theorem incidence_placement {h r c d m n N z k : ℕ} {Q : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (f : DerivationTree →₀ ℝ) (M : PinMembership r c) (hV : Valid M N z)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) (hT : TriplePins M)
    (hz : z ≤ 6) (hk : profileIncidencesWithHeads h M ≤ k)
    (hfixed : ∀ (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (T : ExceptionalTables M),
      profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs T)
        (fun u => 1+4*rowCount M u+2*colCount M u) (maskedGroupKernel f n (groupVolumeMask N)) ≤
        Real.sqrt (∏u,groupNumerator h d N Q u (rowCount M u) (colCount M u) /
          ((m.descFactorial (rowCount M u):ℝ)*(d.descFactorial (colCount M u):ℝ)))) :
    ((d:ℝ)/4)^(z+3)*(∑ P : (PinSet r m × PinSet c d) × SharedExceptional M,
      profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
        (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
        (fun u => 1+4*rowCount M u+2*colCount M u) (maskedGroupKernel f n (groupVolumeMask N))) ≤
      placementConstant*Q^4*(d:ℝ)^4*(Real.sqrt N)^k := by
  exact placement_of_volume_powers hN hQ M hV hm hmN hdN hT hz _ hk _
    (fun q => hfixed q.1.1.placement q.1.2.placement q.2.val)

private def within {z d m : ℕ} (h k : ℕ) (Q : SortedSharedProfile z m d) := profileIncidencesWithHeads h Q.2.2.1 ≤ k

private theorem sparse_cover {h d m n z N S k : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀t∈f.support,t.cost ≤ S) (C : Fin 4 → Bool) :
    (∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if (everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧
        profileIncidencesWithHeads h (nativePinMembership (p:=l.2.val.pattern) (alternatingFlip 2)) ≤ k) ∧ NativeSectorLive l
      then sectorWeight l else 0) ≤ ∑ Q : SortedSharedProfile z m d,
      if within h k Q then sortedMaskedProfileMass N f n (groupVolumeMask N) Q else 0 := by
  let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
  let Good := fun l : L => (everyGroupVolume N (alternatingFlip 2) (fun a => (l.1 a).val) ∧
    nativeSectorDeficit l=z ∧ profileIncidencesWithHeads h (nativePinMembership (p:=l.2.val.pattern) (alternatingFlip 2)) ≤ k) ∧ NativeSectorLive l
  let FitsQ (Q : SortedSharedProfile z m d) (F : ProfileGroup → FourierIndex d m) :=
    within h k Q ∧ TriplePins Q.2.2.1 ∧ ProfileFits N Q.toProfile F
  let Cover := fun (Q : SortedSharedProfile z m d) (l : L) => FitsQ Q (recoveredSectorTables l) ∧
    sectorAcceptsMask (groupVolumeMask N) l
  apply le_trans (le_of_eq ?_) ((sum_le_cover Good Cover sectorWeight sectorWeight_nonneg ?_).trans ?_)
  · apply Finset.sum_congr (univ_eq _ _)
    intro l _
    split_ifs <;> rfl
  · intro l hl
    obtain ⟨W,hw⟩ := hl.2.witness
    have hdef := collisionFourthTerm_deficit hd C ⟨l.1,l.2.val.pattern,W⟩ hw
    change 2 ≤ dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern at hdef
    have hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=z := by
      have h := hl.1.2.1
      change (dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern).toNat=z at h
      omega
    obtain ⟨Q,hcounts,ht,hQ⟩ := native_sector_sorted_shared_cover_counts l W z hz hs le_rfl
    have hV := (sectorVolume_iff l).mp hl.1.1
    have hkq : within h k Q := by
      change (∑u,groupIncidencePower h u (rowCount Q.2.2.1 u + colCount Q.2.2.1 u)) ≤ k
      simp only [fun u => (hcounts u).1,fun u => (hcounts u).2]
      exact hl.1.2.2
    exact ⟨Q,⟨hkq,ht,shrink_profile_volume l Q hQ hV⟩,hV⟩
  · apply Finset.sum_le_sum
    intro Q _
    have hh := masked_sector_mass_by_tables (n:=n) f C (alternatingFlip 2) (groupVolumeMask N) (FitsQ Q)
    apply le_trans (le_of_eq ?_) (hh.trans ?_)
    · apply Finset.sum_congr (univ_eq _ _)
      intro l _
      dsimp only [Cover]
      split_ifs <;> rfl
    · by_cases hq : within h k Q
      · rw [ite_eq_left hq]
        let M := Q.2.2.1
        by_cases hp : Valid M N z ∧ TriplePins M
        · unfold sortedMaskedProfileMass
          rw [ite_eq_left hp]
          unfold profileMass
          apply le_of_eq
          apply Finset.sum_congr (univ_eq _ _)
          intro F _
          dsimp only [FitsQ,ProfileFits,SortedSharedProfile.toProfile]
          simp only [hq,show TriplePins Q.2.2.1 from hp.2,show Valid Q.2.2.1 N z from hp.1,true_and]
          split <;> rfl
        · have no F : ¬ FitsQ Q F := fun h => hp ⟨h.2.2.1,h.2.1⟩
          simp only [no,ite_false,Finset.sum_const_zero,sortedMaskedProfileMass]
          rw [ite_eq_right hp]
      · have no F : ¬ FitsQ Q F := fun h => hq h.1
        simp only [no,ite_false,Finset.sum_const_zero,ite_eq_right hq,le_refl]

/-- Absolute original terms selected by actual volume, deficit, and the number
of incidences in the native overlap pattern. -/
noncomputable def sparseVolumeFourthWithHeads (h z k d m n N : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool,∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if everyGroupVolume N (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z ∧
      profileIncidencesWithHeads h (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤ k
    then |collisionFourthTerm d m C X| else 0

/-- The same mask with every native incidence counted. -/
noncomputable def sparseVolumeFourth (z k d m n N : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool,∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if everyGroupVolume N (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z ∧
      profileIncidences (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤ k
    then |collisionFourthTerm d m C X| else 0

/-- A dimension-independent constant valid throughout deficits two through six. -/
noncomputable def sparseVolumeConstant : ℝ := recoveredProfileConstant^9*placementConstant

theorem sparseVolumeConstant_nonneg : 0 ≤ sparseVolumeConstant := by
  unfold sparseVolumeConstant recoveredProfileConstant placementConstant groupConstant
  positivity

private theorem signed_volume_price_with_heads {h d m n N S : ℕ} (hN : 1 ≤ N)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (f : DerivationTree →₀ ℝ)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    {Q : ℝ} (hQ : 1 ≤ Q) (hhead : h=0 ∨ h≤3 ∧ S≤ N ∧ (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ Q)
    (u : ProfileGroup) (a b : ℕ) (hab : a+b ≤ 54) :
    let P := groupVolumeMask (f:=f) (n:=n) N
    let v := maskedGroupAmplitude f n P
    signedWordPrice d m a b (groupLength n u) γ f (v u) ≤
        groupNumerator h d N Q u a b / ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
    intro P v
    have h8 : (8:ℝ)^(1+4*a+2*b) ≤ 8^217 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (3:ℝ)^b ≤ 3^54 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hconst : 8^(1+4*a+2*b)*4*(3:ℝ)^b ≤ groupConstant :=
      mul_le_mul (mul_le_mul_of_nonneg_right h8 (by norm_num)) h3 (by positivity) (by positivity)
    by_cases hfree : u.2=true ∧ h≠0
    · obtain ⟨hh,hSN,hM⟩ := hhead.resolve_left hfree.2
      have hlen : groupLength n u = 1 := by simp [groupLength,hfree.1]
      have hpow : (S:ℝ)^(a+b-3) ≤ (N:ℝ)^groupIncidencePower h u (a+b) :=
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hSN) _).trans
          (pow_le_pow_right₀ (Nat.one_le_cast.mpr hN) (by simp only [groupIncidencePower,hfree.1,ite_true]; omega))
      apply (signedWordPrice_le_cubic hγ (groupLength_pos n u) f hv hs (v u) (maskedGroupAmplitude_sq_le P u) hM).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [hlen,Nat.cast_one,one_pow,mul_one]
      calc _ = (8^(1+4*a+2*b)*4*(3:ℝ)^b)*(d:ℝ)*(S:ℝ)^(a+b-3)*Q := by ring
           _ ≤ groupConstant*(d:ℝ)*(N:ℝ)^groupIncidencePower h u (a+b)*Q :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hconst (by positivity)) hpow
              (by positivity) (by unfold groupConstant; positivity)) (zero_le_one.trans hQ)
           _ = _ := by dsimp only [groupNumerator]; ring
    · have hpow : groupIncidencePower h u (a+b) = a+b := by
        by_cases hh : h=0
        · simp [groupIncidencePower,hh]
        · have hu := Bool.eq_false_iff.mpr (fun hu => hfree ⟨hu,hh⟩)
          simp [groupIncidencePower,hu]
      have hvol := signed_word_price_of_volume (d:=d) (m:=m) (a:=a) (b:=b) hγ (groupLength_pos n u) f hv
        (v u) (maskedGroupAmplitude_sq_le P u) (fun w hw => by
          by_contra hn
          exact hw (by change maskedGroupAmplitude f n P u w = 0; rw [maskedGroupAmplitude,ite_eq_right (show ¬ P u w from hn)]))
      apply hvol.trans
      unfold recoveredGroupSquare groupNumerator
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [hpow]
      have hx : 8^(1+4*a+2*b)*(4:ℝ) ≤ groupConstant*Q :=
        ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hconst).trans
          (le_mul_of_one_le_right (by unfold groupConstant; positivity) hQ)
      calc _ = 8^(1+4*a+2*b)*4*(d:ℝ)*(N:ℝ)^(a+b) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)

private theorem sparse_fourth_of_head_moment {h d m n N S z k : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1) (hz2 : 2 ≤ z) (hz : z ≤ 6)
    {Q : ℝ} (hQ : 1 ≤ Q) (hhead : h=0 ∨ h≤3 ∧ S≤ N ∧ (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ Q) :
    sparseVolumeFourthWithHeads h z k d m n N f ≤ sparseVolumeConstant*Q^4*(Real.sqrt (N:ℝ))^k / (d:ℝ)^(z-1) := by
  let P := groupVolumeMask (f:=f) (n:=n) N
  let v := maskedGroupAmplitude f n P
  let A (Q : SortedSharedProfile z m d) := if within h k Q then sortedMaskedProfileMass N f n P Q else 0
  let V := placementConstant*Q^4*(Real.sqrt (N:ℝ))^k
  have hV : 0 ≤ V := by dsimp only [V,placementConstant,groupConstant]; positivity
  have hfixed := signed_volume_price_with_heads (n:=n) (d:=d) (m:=m) hN hγ f hs hv hQ hhead
  have hsort := sum_sorted_profile_prices (d:=d) (m:=m) (z:=z) A hV (by
    intro r c M
    by_cases hi : profileIncidencesWithHeads h M ≤ k
    · by_cases hfit : Valid M N z ∧ TriplePins M
      · simp only [A,within,ite_eq_left hi,sortedMaskedProfileMass,ite_eq_left hfit]
        have hh := incidence_placement (n:=n) hN hQ f M hfit.1 hm hmN hdN hfit.2 hz hi (by
          intro rs cs T
          apply (fixed_profile_signed_word_prices hd hγ hcal f hf v M rs cs T).trans (Real.sqrt_le_sqrt _)
          apply Finset.prod_le_prod₀ _ (fun u _ => hfixed u _ _ (by
            have hru : rowCount M u ≤ r.val := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => u ∈ M.rows i)
            have hcu : colCount M u ≤ c.val := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => u ∈ M.cols i)
            change rowCount M u+colCount M u ≤ 54
            have := hfit.1.pins
            omega))
          intro u _
          unfold signedWordPrice
          positivity)
        apply hh.trans
        calc
          _ = 1*((d:ℝ)^4*V) := by dsimp only [V]; ring
          _ ≤ _ := (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2^(1024*(z+3)) from one_le_pow₀ (by norm_num))
            (show 0 ≤ (d:ℝ)^4*V by positivity)).trans_eq (mul_assoc ..).symm
      · simp only [A,within,ite_eq_left hi,sortedMaskedProfileMass,ite_eq_right hfit,Finset.sum_const_zero,mul_zero]
        positivity
    · have hno (pl : (PinSet r.val m × PinSet c.val d) × SharedExceptional M) :
          A ⟨r,c,M,pl⟩ = 0 := ite_eq_right hi
      simp only [hno,Finset.sum_const_zero,mul_zero]
      positivity)
  let good (w : Fin (4*(n+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun a => (w a).val))) :=
    everyGroupVolume N (alternatingFlip 2) (fun a => (w a).val) ∧
      (dimensionDeficit (fun a => (w a).val) p).toNat=z ∧
      profileIncidencesWithHeads h (nativePinMembership (p:=p) (alternatingFlip 2)) ≤ k
  let raw (C : Fin 4 → Bool) := ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if good X.1 X.pattern then |collisionFourthTerm d m C X| else 0
  have hper (C : Fin 4 → Bool) : (d:ℝ)^(z+3)*(16*raw C) ≤ recoveredProfileConstant^(z+3)*(d:ℝ)^4*V := by
    apply le_trans _ hsort
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤16)
    have hh := collisionFourthTerm_pattern_sum_abs_le_native_sector (m:=m) hd C good
    apply (le_trans (le_of_eq ?_) hh).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sparse_cover (h:=h) (z:=z) (k:=k) (N:=N) hd f hs C) (by positivity : 0 ≤ (16:ℝ)^(12*z+36))))
    · apply Finset.sum_congr (univ_eq _ _)
      intro X _
      split_ifs <;> rfl
    · rw [Finset.mul_sum]
      apply Finset.sum_congr (univ_eq _ _)
      intro l _
      split_ifs with h h' h'
      · change 16^(12*nativeSectorDeficit l+36)*sectorWeight l = _
        rw [show nativeSectorDeficit l=z from h.1.2.1]
      · exact (h' h).elim
      · exact (h h').elim
      · rw [mul_zero]
  have hall := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => hper C)
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    show Fintype.card (Fin 4 → Bool)=16 by decide,nsmul_eq_mul] at hall
  change (d:ℝ)^(z+3)*(16*sparseVolumeFourthWithHeads h z k d m n N f) ≤ 16*(recoveredProfileConstant^(z+3)*(d:ℝ)^4*V) at hall
  have hscale := le_of_mul_le_mul_left (a:=(16:ℝ)) ((show 16*((d:ℝ)^(z+3)*sparseVolumeFourthWithHeads h z k d m n N f) =
    (d:ℝ)^(z+3)*(16*sparseVolumeFourthWithHeads h z k d m n N f) by ring).trans_le hall) (by norm_num)
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hd) _)).mpr
  apply le_of_mul_le_mul_left (a:=(d:ℝ)^4) _ (pow_pos (Nat.cast_pos.mpr hd) _)
  have hB := pow_le_pow_right₀ (show 1 ≤ recoveredProfileConstant by unfold recoveredProfileConstant; exact one_le_pow₀ (by norm_num)) (show z+3≤9 by omega)
  calc _ = (d:ℝ)^(z+3)*sparseVolumeFourthWithHeads h z k d m n N f := by rw [show z+3=4+(z-1) by omega,pow_add]; ring
       _ ≤ _ := hscale.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (d:ℝ)^4)) hV).trans_eq (by dsimp only [sparseVolumeConstant,V]; ring))

/-- Absolute Wick mass after paying up to three incidences in every head out
of its cubic tree-cost moment. Tails use their observed volume. -/
theorem sparse_volume_fourth_bound_with_heads {h d m n N S z k : ℕ} {M₃ : ℝ} (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1) (hz2 : 2 ≤ z) (hz : z ≤ 6)
    (hh : h ≤ 3) (hSN : S ≤ N) (hM₀ : 0 ≤ M₃)
    (hM : (∑ t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) :
    sparseVolumeFourthWithHeads h z k d m n N f ≤ sparseVolumeConstant*(1+M₃)^4*(Real.sqrt (N:ℝ))^k/(d:ℝ)^(z-1) :=
  sparse_fourth_of_head_moment hd hN hm hmN hdN hγ hcal f hf hs hv hz2 hz (by linarith)
    (Or.inr ⟨hh,hSN,hM.trans (by linarith)⟩)

theorem sparse_volume_fourth_bound {d m n N S z k : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1) (hz2 : 2 ≤ z) (hz : z ≤ 6) :
    sparseVolumeFourth z k d m n N f ≤ sparseVolumeConstant*(Real.sqrt (N:ℝ))^k / (d:ℝ)^(z-1) := by
  have he : sparseVolumeFourthWithHeads 0 z k d m n N f = sparseVolumeFourth z k d m n N f := by
    unfold sparseVolumeFourthWithHeads sparseVolumeFourth
    apply Finset.sum_congr (univ_eq _ _); intro C _
    apply Finset.sum_congr (univ_eq _ _); intro X _
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact (h₂ (by simpa only [profileIncidencesWithHeads_zero,profileIncidences] using h₁)).elim
    · exact (h₁ (by simpa only [profileIncidencesWithHeads_zero,profileIncidences] using h₂)).elim
    · rfl
  simpa only [he,one_pow,mul_one] using
    sparse_fourth_of_head_moment (h:=0) (k:=k) (n:=n) hd hN hm hmN hdN hγ hcal f hf hs hv hz2 hz (le_refl 1) (Or.inl rfl)

end EllipsoidFitting.Roadmap.ProfileEscape
