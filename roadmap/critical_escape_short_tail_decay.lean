import roadmap.critical_escape_quarter_pattern_sum

/-! # A short alphabet in a single complete tail

A tail of length `j` supported on trees below a cost cutoff gains the `j`-th
power of the short alphabet's ordered mass in its Fourier square price. The
other three tails and the four heads may use the full alphabet. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments HorizontalPins VerticalTailVariance ShortCollision

/-- A realized word-volume bound leaves the full squared amplitude sum in the price. -/
theorem signed_word_price_le_volume_mass {d m j a b N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hj : 0 < j)
    (f : DerivationTree →₀ ℝ) (v : (Fin j → f.support) → ℝ)
    (hvol : ∀ w, v w ≠ 0 → 2*(∑ i,(w i).val.cost)+1 ≤ N) :
    signedWordPrice d m a b j γ f v ≤ recoveredGroupSquare d m N a b *
      ∑w, γ^(∑i,(w i).val.cost)*(v w)^2 := by
  let q := fun (w : Fin j → f.support) => γ^(∑i,(w i).val.cost)*(v w)^2
  have hterm (w : Fin j → f.support) :
      (((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b:ℕ):ℝ) * q w ≤
        (N:ℝ)^(a+b)*q w := by
    by_cases hz : v w = 0
    · simp [q,hz]
    obtain ⟨hr,hc⟩ := (TerminalChain.word_fourier_geometry hj w).2.2.2
    change (wordShape w).squares = ∑i,(w i).val.cost at hr
    change (wordShape w).circles = 2*(∑i,(w i).val.cost)+1 at hc
    have hn := hvol w hz
    have hpin : (wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b ≤ N^(a+b) := by
      rw [pow_add]
      exact Nat.mul_le_mul ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (by omega) _))
        ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (by omega) _))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpin) (by dsimp [q]; positivity)
  have H := Finset.sum_le_sum (s:=Finset.univ) fun w _ => hterm w
  rw [←Finset.mul_sum] at H
  unfold signedWordPrice recoveredGroupSquare
  dsimp only [q] at H
  simp only [←mul_assoc] at H
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by positivity : (0:ℝ) ≤ 4*d))
    (by positivity : (0:ℝ) ≤ 8^(1+4*a+2*b))).trans_eq
  ring

/-- The product measure of a tail staying inside the short alphabet is an exact power. -/
theorem short_word_square_mass {j T : ℕ} (γ : ℝ) (f : DerivationTree →₀ ℝ) :
    (∑w : Fin j → f.support, if ∀ i,(w i).val.cost ≤ T then
      γ^(∑i,(w i).val.cost)*(∏i,|f (w i).val|)^2 else 0) = (orderedMass γ (shortInput T f))^j := by
  let q := fun t : DerivationTree => if t.cost ≤ T then γ^t.cost*(f t)^2 else 0
  have he : orderedMass γ (shortInput T f) = ∑t : f.support,q t.val := by
    rw [orderedMass_shortInput,Finset.sum_filter,Finset.sum_coe_sort]
  rw [he,Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : ∀i,(w i).val.cost ≤ T
  · rw [ite_eq_left h]
    simp only [h,ite_true,q,←Finset.prod_pow, Finset.prod_mul_distrib, ←Finset.prod_pow_eq_pow_sum,
      sq_abs]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [ite_eq_right (fun h => (Nat.not_le.mpr hi) (h i))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [q,Nat.not_le.mpr hi])).symm

/-- Word square prices with both a volume mask and a short alphabet retain the mass gap. -/
theorem signed_word_price_of_short_alphabet {d m j a b N T : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hj : 0 < j)
    (f : DerivationTree →₀ ℝ) (v : (Fin j → f.support) → ℝ)
    (hdom : ∀ w,(v w)^2 ≤ (∏ i,|f (w i).val|)^2)
    (hvol : ∀ w, v w ≠ 0 → 2*(∑ i,(w i).val.cost)+1 ≤ N)
    (hshort : ∀w, v w ≠ 0 → ∀i,(w i).val.cost ≤ T) :
    signedWordPrice d m a b j γ f v ≤ recoveredGroupSquare d m N a b *
      (orderedMass γ (shortInput T f))^j := by
  apply (signed_word_price_le_volume_mass (d:=d) (m:=m) (a:=a) (b:=b) hγ hj f v hvol).trans
  apply mul_le_mul_of_nonneg_left _ (by unfold recoveredGroupSquare; positivity)
  rw [←short_word_square_mass]
  apply Finset.sum_le_sum
  intro w _
  by_cases h : ∀i,(w i).val.cost ≤ T
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (hdom w) (pow_nonneg hγ _)
  · have hz : v w=0 := by by_contra hn; exact h (hshort w hn)
    simp [h,hz]

open private polynomial_power_budget floor_below_degree from roadmap.critical_profile_escape_cutoff

/-- For a calibrated tail whose location exceeds `d^β`, a short alphabet through
`d^α` saves eighteen dimension powers in its Fourier square price if `3α < β`. -/
theorem calibrated_short_tail_square {ε α β : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hc : α < exponent ε) (hβ : 3*α < β) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      let γ := aspect d (m d)
      let T := ⌊(d:ℝ)^α⌋₊
      ∀ (n N a b : ℕ), (d:ℝ)^β < (n:ℝ)+2 →
      ∀ v : (Fin (n+1) → f.support) → ℝ,
      (∀ w,(v w)^2 ≤ (∏ i,|f (w i).val|)^2) →
      (∀ w, v w ≠ 0 → 2*(∑ i,(w i).val.cost)+1 ≤ N) →
      (∀ w, v w ≠ 0 → ∀i,(w i).val.cost ≤ T) →
      signedWordPrice d (m d) a b (n+1) γ f v ≤ recoveredGroupSquare d (m d) N a b / ((d:ℝ)^3)^6 := by
  filter_upwards [calibrated_short_mass_gap_linear hε hu fam,floor_below_degree hu hα hc,
    polynomial_power_budget hα hβ] with d hgap hcut hpow
  intro f γ T n N a b hn v hdom hvol hshort
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have h0 : 0 ≤ orderedMass γ (shortInput T f) := Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have he := hpow n hn (orderedMass γ (shortInput T f)) h0 (hgap T hcut)
  apply (signed_word_price_of_short_alphabet (d:=d) (m:=m d) (a:=a) (b:=b) hγ (by omega) f v hdom hvol hshort).trans
  simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left he
    (show 0 ≤ recoveredGroupSquare d (m d) N a b by unfold recoveredGroupSquare; positivity)

/-- Restrict the indicated complete tail to short trees at its realized volume. -/
def shortTailVolumeMask {f : DerivationTree →₀ ℝ} {n : ℕ} (N T : ℕ) (i : Fin 4) : GroupMask f n :=
  fun u w => groupVolumeMask N u w ∧ (u=(i,false) → ∀j,(w j).val.cost ≤ T)

private theorem recover_one_short_tail {r c d m n N T : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hv : orderedMass γ f ≤ 1) (i : Fin 4) {g : ℝ} (hg : 0 < g)
    (hsmall : (orderedMass γ (shortInput T f))^(n+1) ≤ g^2)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d) (E : ExceptionalTables M) :
    let K := maskedGroupKernel f n (shortTailVolumeMask N T i)
    let q := fun (u : ProfileGroup) => if u=(i,false) then g else 1
    profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs E)
      (fun u => 1+4*rowCount M u+2*colCount M u) (fun u F => K u F/q u) ≤
      Real.sqrt (∏u,recoveredGroupSquare d m N (rowCount M u) (colCount M u)) := by
  intro K q
  let P : GroupMask f n := shortTailVolumeMask N T i
  let v := maskedGroupAmplitude f n P
  let U (u : ProfileGroup) := recoveredGroupSquare d m N (rowCount M u) (colCount M u)
  have hq : ∏u,q u=g := by simp [q]
  have hprice (u : ProfileGroup) :
      signedWordPrice d m (rowCount M u) (colCount M u) (groupLength n u) γ f (v u) ≤ U u*(q u)^2 := by
    have fits (w) (hw : v u w ≠ 0) : P u w := by by_contra hn; exact hw (ite_eq_right hn)
    have hvol w hw := (fits w hw).1
    by_cases hu : u=(i,false)
    · subst u
      simp only [q,ite_true]
      have hdom w := maskedGroupAmplitude_sq_le P (i,false) w
      apply (signed_word_price_of_short_alphabet (N:=N) hγ (groupLength_pos n (i,false)) f (v _) (by
        intro w; rw [←Finset.abs_prod,sq_abs]; exact hdom w) hvol (fun w hw => (fits w hw).2 rfl)).trans
      exact mul_le_mul_of_nonneg_left hsmall (by dsimp [U,recoveredGroupSquare]; positivity)
    · simpa only [q,ite_eq_right hu,one_pow,mul_one,U] using
        signed_word_price_of_volume (N:=N) hγ (groupLength_pos n u) f hv (v u) (maskedGroupAmplitude_sq_le P u) hvol
  let D := fun u => 1+4*rowCount M u+2*colCount M u
  have he : profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs E) D (fun u F => K u F/q u) =
      profileMass (M.rowPin rs) (M.colPin cs) (M.placeTables rs cs E) D K / g := by
    simp only [profileMass,Finset.prod_div_distrib,hq,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro F _
    split <;> simp
  rw [he]
  apply (div_le_iff₀ hg).mpr
  apply (fixed_profile_signed_word_prices hd hγ hcal f hf v M rs cs E).trans
  apply (Real.sqrt_le_sqrt (Finset.prod_le_prod₀ (fun u _ => by unfold signedWordPrice; positivity)
    (fun u _ => hprice u))).trans_eq
  rw [Finset.prod_mul_distrib,Finset.prod_pow,hq,Real.sqrt_mul (by dsimp [U,recoveredGroupSquare]; positivity),Real.sqrt_sq hg.le]

/-- Sum every placement and every exceptional table at fixed deficit. One
short complete tail contributes the full root of its squared-mass suppression. -/
theorem sorted_short_tail_volume_price {d m n z N T : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hv : orderedMass γ f ≤ 1) (i : Fin 4) {g : ℝ} (hg : 0 < g)
    (hsmall : (orderedMass γ (shortInput T f))^(n+1) ≤ g^2) :
    (d:ℝ)^(z+3)*(16*16^(12*z+36)*(∑ Q : SortedSharedProfile z m d,sortedMaskedProfileMass N f n
      (shortTailVolumeMask N T i) Q)) ≤
      recoveredProfileConstant^(z+3)*(d:ℝ)^4*(N:ℝ)^(max (3*z+9) (4*z+2))*g := by
  let P : GroupMask f n := shortTailVolumeMask N T i
  let K := maskedGroupKernel (d:=d) (m:=m) f n P
  let q := fun (u : ProfileGroup) => if u=(i,false) then g else 1
  let A := fun (Q : SortedSharedProfile z m d) => sortedMaskedProfileMass N f n P Q/g
  have hq : ∏u,q u=g := by simp [q]
  let V := (N:ℝ)^(max (3*z+9) (4*z+2))
  have hb := sum_sorted_profile_prices A (show 0 ≤ V by dsimp [V]; positivity) (by
    intro r c M
    by_cases hp : Valid M N z ∧ TriplePins M
    · have he (pl : (PinSet r.val m × PinSet c.val d) × SharedExceptional M) :
          A ⟨r,c,M,pl⟩ = profileMass (M.rowPin pl.1.1.placement) (M.colPin pl.1.2.placement)
          (M.placeTables pl.1.1.placement pl.1.2.placement pl.2.val) (fun u => 1+4*rowCount M u+2*colCount M u)
          (fun u F => K u F/q u) := by
        simp only [A,sortedMaskedProfileMass,ite_eq_left hp,profileMass,Finset.prod_div_distrib,hq,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro F _
        split <;> simp [K]
      simp_rw [he]
      exact placement_mass_of_group_prices hN _ M hp.1 hm hmN hdN hp.2.1 hp.2.2
        (recover_one_short_tail hd hγ hcal f hf hv i hg hsmall M)
    · simp only [A,sortedMaskedProfileMass,ite_eq_right hp,zero_div,Finset.sum_const_zero,mul_zero]
      dsimp [V]; positivity)
  dsimp only [A,V,P] at hb
  rw [←Finset.sum_div,←mul_div_assoc,←mul_div_assoc] at hb
  exact (div_le_iff₀ hg).mp hb


/-- Realized volume in all groups, and a short alphabet in one complete tail. -/
def shortTailVolumeFits {n : ℕ} (N T : ℕ) (i : Fin 4) (flip : Fin 4 → Bool)
    (w : Fin (4*(n+2)) → DerivationTree) : Prop :=
  everyGroupVolume N flip w ∧ ∀ j : Fin (n+1),(unflattenOriented flip w i j.succ).cost ≤ T

open private sectorVolume_iff shrink_profile_volume from roadmap.critical_escape_late_cost
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics
open private word_deficit_le_native from roadmap.critical_escape_marked_cover

private theorem sector_short_accepts {n d m N T : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}
    (i : Fin 4) (l : HorizontalLabeledSector (n:=n) f C flip d m)
    (h : shortTailVolumeFits N T i flip (fun a => (l.1 a).val)) :
    sectorAcceptsMask (shortTailVolumeMask N T i) l := by
  intro u
  refine ⟨(sectorVolume_iff l).mp h.1 u,?_⟩
  rintro rfl
  exact h.2

private theorem short_volume_sector_le_sorted {d m n z N S : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀t∈f.support,t.cost ≤ S) (T : ℕ) (i : Fin 4) (C : Fin 4 → Bool) :
    (∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if shortTailVolumeFits N T i (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l
      then sectorWeight l else 0) ≤
      ∑ Q : SortedSharedProfile z m d,sortedMaskedProfileMass N f n (shortTailVolumeMask N T i) Q := by
  let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
  let Good := fun l : L => shortTailVolumeFits N T i (alternatingFlip 2) (fun a => (l.1 a).val) ∧
    nativeSectorDeficit l=z ∧ NativeSectorLive l
  let Cover := fun (Q : SortedSharedProfile z m d) (l : L) =>
    (TriplePins Q.2.2.1 ∧ ProfileFits N Q.toProfile (recoveredSectorTables l)) ∧ sectorAcceptsMask (shortTailVolumeMask N T i) l
  apply le_trans (le_of_eq ?_) ((sum_le_cover Good Cover sectorWeight sectorWeight_nonneg ?_).trans ?_)
  · apply Finset.sum_congr (univ_eq _ _)
    intro l _
    split_ifs <;> rfl
  · intro l hl
    obtain ⟨W,hw⟩ := hl.2.2.witness
    have hdef := collisionFourthTerm_deficit hd C ⟨l.1,l.2.val.pattern,W⟩ hw
    change 2 ≤ dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern at hdef
    have hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=z := by
      have h := hl.2.1
      change (dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern).toNat=z at h
      omega
    obtain ⟨Q,ht,hQ⟩ := native_sector_sorted_shared_cover_triple l W z hz hs le_rfl
    have hV := (sectorVolume_iff l).mp hl.1.1
    exact ⟨Q,⟨ht,shrink_profile_volume l Q hQ hV⟩,sector_short_accepts i l hl.1⟩
  · apply Finset.sum_le_sum
    intro Q _
    let M := Q.2.2.1
    let good := fun F => TriplePins M ∧ ProfileFits N Q.toProfile F
    refine le_trans (le_of_eq ?_) ((masked_sector_mass_by_tables (n:=n) f C (alternatingFlip 2) (shortTailVolumeMask N T i) good).trans ?_)
    · apply Finset.sum_congr (univ_eq _ _)
      intro l _
      dsimp only [Cover,good,M]
      split_ifs <;> rfl
    · by_cases hp : Valid M N z ∧ TriplePins M
      · unfold sortedMaskedProfileMass
        rw [ite_eq_left hp]
        unfold profileMass
        apply le_of_eq
        apply Finset.sum_congr (univ_eq _ _)
        intro F _
        dsimp only [good,ProfileFits,SortedSharedProfile.toProfile]
        simp only [hp.2,show Valid Q.2.2.1 N z from hp.1,true_and]
        split <;> rfl
      · have no F : ¬good F := fun h => hp ⟨h.2.1,h.1⟩
        simp only [no,ite_false,Finset.sum_const_zero,sortedMaskedProfileMass]
        rw [ite_eq_right hp]

/-- The original absolute Wick sum at fixed deficit is bounded by the
masked sorted profiles at the same physical volume. -/
private theorem short_volume_wick_stratum_le_sorted {d m n z N S : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀t∈f.support,t.cost ≤ S) (T : ℕ) (i : Fin 4) (C : Fin 4 → Bool) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if shortTailVolumeFits N T i (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z
      then |collisionFourthTerm d m C X| else 0) ≤
      16^(12*z+36)*(∑ Q : SortedSharedProfile z m d,sortedMaskedProfileMass N f n (shortTailVolumeMask N T i) Q) := by
  let P := fun (w : Fin (4*(n+2)) → f.support) (z' : ℕ) =>
    shortTailVolumeFits N T i (alternatingFlip 2) (fun a => (w a).val) ∧ z'=z
  have hw := word_deficit_le_native (d:=d) (m:=m) hd C P
  apply le_trans (le_of_eq ?_) (hw.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (short_volume_sector_le_sorted (m:=m) (n:=n) (z:=z) hd f hs T i C) (by positivity : 0 ≤ (16:ℝ)^(12*z+36)))))
  · apply Finset.sum_congr (univ_eq _ _)
    intro X _
    split_ifs <;> rfl
  · rw [Finset.mul_sum]
    apply Finset.sum_congr (univ_eq _ _)
    intro l _
    dsimp only [P]
    by_cases h : shortTailVolumeFits N T i (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l
    · simp only [h.1,h.2.1,h.2.2,nativeSectorMass,sectorWeight,and_self,ite_true]
    · have h' : ¬((shortTailVolumeFits N T i (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z) ∧ NativeSectorLive l) := by
        simpa only [and_assoc] using h
      simp only [ite_eq_right h,ite_eq_right h',mul_zero]


/-- Absolute original Wick terms at deficit two whose chosen tail stays short.
The other seven groups obey just the physical word-volume constraint. -/
theorem short_tail_wick_volume_bound {d m n N S T : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1) (i : Fin 4) (C : Fin 4 → Bool)
    {g : ℝ} (hg : 0 < g) (hsmall : (orderedMass γ (shortInput T f))^(n+1) ≤ g^2) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if shortTailVolumeFits N T i (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=2
      then |collisionFourthTerm d m C X| else 0) ≤ recoveredProfileConstant^5*(N:ℝ)^15*g/d := by
  let Srt := ∑ Q : SortedSharedProfile 2 m d,sortedMaskedProfileMass N f n (shortTailVolumeMask N T i) Q
  have h := sorted_short_tail_volume_price (z:=2) hd hN hm hmN hdN hγ hcal f hf hv i hg hsmall
  have h' : (d:ℝ)^5*(16*(16^60*Srt)) ≤ (d:ℝ)^4*(recoveredProfileConstant^5*(N:ℝ)^15*g) := by
    calc _ = (d:ℝ)^5*(16*16^60*Srt) := by ring
         _ ≤ recoveredProfileConstant^5*(d:ℝ)^4*(N:ℝ)^15*g := h
         _ = _ := by ring
  have hn : 0 ≤ Srt := by
    apply Finset.sum_nonneg
    intro Q _
    dsimp only [sortedMaskedProfileMass,profileMass]
    split
    · apply Finset.sum_nonneg
      intro F _
      split
      · exact Finset.prod_nonneg fun _ _ => abs_nonneg _
      · rfl
    · rfl
  apply (short_volume_wick_stratum_le_sorted (m:=m) (n:=n) (z:=2) hd f hs T i C).trans
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
  apply le_of_mul_le_mul_left (a:=(d:ℝ)^4) _ (pow_pos (Nat.cast_pos.mpr hd) _)
  calc _ = (d:ℝ)^5*(16^60*Srt) := by ring
       _ ≤ (d:ℝ)^5*(16*(16^60*Srt)) := mul_le_mul_of_nonneg_left
         (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity)
       _ ≤ _ := h'

/-- The portion of the explicit signed pattern sum in which at least one of
the indicated complete tails stays inside a specified short alphabet. -/
noncomputable def quarterShortTailPatternSum (δ : ℕ → ℝ) (T U d m s : ℕ) (I : Finset (Fin 4))
    (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Fin (4*((s-2+1)+2)) → f.support,
    if ∃ i ∈ I, ∀j : Fin ((s-2+1)+1),(unflattenOriented (alternatingFlip 2) w i j.succ).val.cost ≤ U then
      (∏k,f (w k).val)*quarterWordPatternMass δ T d m s (fun k => (w k).val) else 0

/-- Uniform finite bound on the actual signed tree words when just one complete
tail stays short. Its gain may be applied on top of any of the incidence masks. -/
theorem quarter_short_tail_pattern_bound {d m s S T U : ℕ} (δ : ℕ → ℝ) (hd : 0 < d)
    (hs2 : 2 ≤ s) (hsJ : s < levels (1/4) d)
    (hN : 1 ≤ suffixVolumeCap (1/4) d S) (hm : d^2 ≤ 8*m)
    (hmN : 16*suffixVolumeCap (1/4) d S ≤ m) (hdN : 16*suffixVolumeCap (1/4) d S ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S) (hv : orderedMass γ f ≤ 1)
    (I : Finset (Fin 4)) {g : ℝ} (hg : 0 < g) (hsmall : (orderedMass γ (shortInput U f))^((s-2+1)+1) ≤ g^2) :
    |quarterShortTailPatternSum δ T U d m s I f| ≤
      I.card*(recoveredProfileConstant^5*(suffixVolumeCap (1/4) d S:ℝ)^15*g/d) := by
  let short := fun w : Fin (4*((s-2+1)+2)) → f.support =>
    ∃ i ∈ I, ∀j : Fin ((s-2+1)+1),(unflattenOriented (alternatingFlip 2) w i j.succ).val.cost ≤ U
  let P := fun (w : Fin (4*((s-2+1)+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun k => (w k).val))) =>
    short w ∧ quarterIncidenceHorizonFits δ T d s p
  let C : Fin 4 → Bool := fun _ => false
  let A (X : SupportedOriginalWickInput f (4*((s-2+1)+2))) :=
    if P X.1 X.pattern then collisionFourthTerm d m C X else 0
  have eq : (∑X,A X) = quarterShortTailPatternSum δ T U d m s I f := by
    have hh := uncentered_minimum_fourth_eq_pattern_sum (m:=m) hd f P (fun _ _ h => h.2.1.1)
    refine (Eq.trans ?_ hh).trans ?_
    · apply Finset.sum_congr rfl
      intro X _
      dsimp only [A,C]
      split_ifs <;> rfl
    unfold quarterShortTailPatternSum
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : short w
    · rw [ite_eq_left hw,quarterWordPatternMass,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      simp only [P,hw,true_and]
      split <;> simp [mul_assoc]
    · rw [ite_eq_right hw]
      apply Finset.sum_eq_zero
      intro p _
      exact ite_eq_right (fun h => hw h.1.1)
  rw [←eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let B (i : Fin 4) (X : SupportedOriginalWickInput f (4*((s-2+1)+2))) :=
    if shortTailVolumeFits (suffixVolumeCap (1/4) d S) U i (alternatingFlip 2) X.trees ∧
        (dimensionDeficit X.trees X.pattern).toNat=2 then |collisionFourthTerm d m C X| else 0
  have hB (i X) : 0 ≤ B i X := by dsimp only [B]; split <;> positivity
  calc
    _ ≤ ∑ i∈I,∑ X,B i X := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro X _
      by_cases hx : P X.1 X.pattern
      · obtain ⟨i,hi,hsi⟩ := hx.1
        have hvol := everySuffixFits_volume hs (n:=s-2) (by omega : s-2+2 < levels (1/4) d) (alternatingFlip 2) X.1 hx.2.1.2.1.1
        apply le_trans _ (Finset.single_le_sum (s:=I) (f:=fun i => B i X) (fun i _ => hB i X) hi)
        rw [show A X=collisionFourthTerm d m C X from ite_eq_left hx,
          show B i X=|collisionFourthTerm d m C X| from ite_eq_left ⟨⟨hvol,hsi⟩,hx.2.1.1⟩]
      · rw [show A X=0 from ite_eq_right hx,abs_zero]
        exact Finset.sum_nonneg fun i _ => hB i X
    _ ≤ ∑ _i∈I,recoveredProfileConstant^5*(suffixVolumeCap (1/4) d S:ℝ)^15*g/d :=
      Finset.sum_le_sum fun i _ => short_tail_wick_volume_bound (n:=s-2+1) hd hN hm hmN hdN hγ hcal f hf hs hv i C hg hsmall
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

/-- On the calibrated quarter schedule, at every late location, the signed sum
of words staying short in one of `I` prescribed tails has absolute value at
most `|I| d⁻⁴`. Its fourth-root majorant therefore sums to zero over the whole schedule. -/
theorem calibrated_quarter_short_tail_patterns {α β : ℝ} (hα : 0 ≤ α) (hc : α < exponent (1/4))
    (hβ : 3*α < β) (δ : ℕ → ℝ) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d),
      ∀ (T : ℕ) (I : Finset (Fin 4)),
      |quarterShortTailPatternSum δ T ⌊(d:ℝ)^α⌋₊ d (m d) s I
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d)| ≤ I.card*((d:ℝ)⁻¹)^4 := by
  let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
  let f := retainedWith (1/4) c S
  let N d := suffixVolumeCap (1/4) d (S d)
  have hdC := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (recoveredProfileConstant^5)
  filter_upwards [calibrated_profile_inputs (by norm_num) (by norm_num) fam,
    calibrated_short_mass_gap_linear (by norm_num) (by norm_num) fam,
    floor_below_degree (by norm_num : (1:ℝ)/4<1/2) hα hc,polynomial_power_budget hα hβ,
    calibrated_suffix_volume_cap (by norm_num : (0:ℝ)<1/4) (by norm_num) (by norm_num [exponent]) 16,hdC]
    with d ⟨hd,hm,hdm,hf,hs,hv,_⟩ hgap hT hp hcap hC s hsched T I
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hsched
  have hs2 : 2 ≤ s := (le_max_left ..).trans hlo
  have hloc : (d:ℝ)^β < (s:ℝ)+1 := (Nat.lt_floor_add_one _).trans_le
    (add_le_add (Nat.cast_le.mpr ((le_max_right ..).trans hlo)) (le_refl 1))
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hN : 1 ≤ N d := by
    apply Nat.one_le_ceil_iff.mpr
    unfold HorizontalTasks.wordCostBudget
    positivity [witnessCutoff_pos]
  have hN1 : 1 ≤ (N d:ℝ) := by exact_mod_cast hN
  change 16*(N d:ℝ)^8 ≤ d at hcap
  have hpin : 16*N d ≤ d := by
    exact_mod_cast (mul_le_mul_of_nonneg_left (le_self_pow₀ hN1 (by decide : 8≠0)) (by norm_num : (0:ℝ)≤16)).trans hcap
  have hN8 : (N d:ℝ)^8 ≤ d := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤16)).trans hcap
  have hN15 : (N d:ℝ)^15 ≤ (d:ℝ)^2 := by
    apply (pow_le_pow_right₀ hN1 (by decide : 15 ≤ 16)).trans
    rw [show 16=8*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hN8 _
  let γ := aspect d (m d)
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  let U := ⌊(d:ℝ)^α⌋₊
  have h0 : 0 ≤ orderedMass γ (shortInput U (f d)) := Finset.sum_nonneg fun t _ =>
    mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have hn : (d:ℝ)^β < ((s-2+1:ℕ):ℝ)+2 := by
    have he : ((s-2+1:ℕ):ℝ)+2=(s:ℝ)+1 := by exact_mod_cast (show (s-2+1:ℕ)+2=s+1 by omega)
    rwa [he]
  have hsmall := hp (s-2+1) hn _ h0 (hgap U hT)
  let g := ((d:ℝ)^9)⁻¹
  have hg : 0 < g := by dsimp [g]; positivity
  have hsmall' : (orderedMass γ (shortInput U (f d)))^((s-2+1)+1) ≤ g^2 := hsmall.trans_eq (by
    dsimp [g]; rw [one_div,inv_pow,←pow_mul,←pow_mul])
  apply (quarter_short_tail_pattern_bound δ hd hs2 hhi hN hm (hpin.trans hdm) hpin hγ
    (by dsimp [γ,aspect]; exact le_of_eq (by ring)) (f d) hf hs hv I hg hsmall').trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg I.card)
  change recoveredProfileConstant^5*(N d:ℝ)^15*g/d ≤ _
  apply (div_le_iff₀ hd0).mpr
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hC hN15 (by positivity) hd0.le) hg.le).trans
  dsimp [g]
  field_simp [hd0.ne']
  ring_nf
  exact one_le_pow₀ hd1

/-- All four *tails* contain a tree above the extra cutoff; a long head cannot
satisfy this additional test. -/
noncomputable def quarterLongTailPatternSum (δ : ℕ → ℝ) (T U d m s : ℕ)
    (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Fin (4*((s-2+1)+2)) → f.support,
    if ∀i : Fin 4, ∃j : Fin ((s-2+1)+1),U < (unflattenOriented (alternatingFlip 2) w i j.succ).val.cost then
      (∏k,f (w k).val)*quarterWordPatternMass δ T d m s (fun k => (w k).val) else 0

theorem quarterPatternSum_sub_long_tail (δ : ℕ → ℝ) (T U d m s : ℕ) (f : DerivationTree →₀ ℝ) :
    quarterPatternSum δ T d m s f - quarterLongTailPatternSum δ T U d m s f =
      quarterShortTailPatternSum δ T U d m s Finset.univ f := by
  unfold quarterPatternSum quarterLongTailPatternSum quarterShortTailPatternSum
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Finset.mem_univ,true_and]
  let cost := fun (i : Fin 4) (j : Fin ((s-2+1)+1)) => (unflattenOriented (alternatingFlip 2) w i j.succ).val.cost
  have he : (∃i,∀j,cost i j ≤ U) ↔ ¬(∀i,∃j,U < cost i j) := by simp only [not_forall,not_exists,Nat.not_lt]
  rw [if_congr he rfl rfl]
  by_cases h : ∀i,∃j,U < cost i j <;> simp [cost] at h ⊢ <;> simp [h]

open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- Discard every word having even one entirely short tail. The signed error
has a summable fourth-root envelope on the same late schedule. -/
theorem calibrated_quarter_long_tail_error {α β : ℝ} (hα : 0 ≤ α) (hc : α < exponent (1/4))
    (hβ : 3*α < β) (δ : ℕ → ℝ) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    let f := retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size
    Tendsto (fun d : ℕ => ∑_s∈Finset.Ico 2 (levels (1/4) d),2*(d:ℝ)⁻¹) atTop (𝓝 0) ∧
      ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), ∀ T : ℕ,
      |quarterPatternSum δ T d (m d) s (f d) -
        quarterLongTailPatternSum δ T ⌊(d:ℝ)^α⌋₊ d (m d) s (f d)| ≤ (2*(d:ℝ)⁻¹)^4 := by
  intro f
  constructor
  · have h := (escape_length_decay (ε:=1/4) (p:=1) (by norm_num) (by norm_num) (by norm_num [exponent])).const_mul 2
    simpa only [Real.rpow_neg_one,Finset.mul_sum,mul_zero] using h
  · filter_upwards [calibrated_quarter_short_tail_patterns hα hc hβ δ fam] with d h s hs T
    rw [quarterPatternSum_sub_long_tail]
    apply (h s hs T Finset.univ).trans
    rw [mul_pow]
    simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end EllipsoidFitting.Roadmap.ProfileEscape
