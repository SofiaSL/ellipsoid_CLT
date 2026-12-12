import roadmap.critical_escape_late_geometry

/-! # Sparse profiles in the minimum native fourth trace

A minimum-deficit sector with at most `k` pin powers costs `W^(k/2)/d`
times its moment coefficient, summed over all physical addresses and
profile memberships. A cubic moment pays for up to three incidences in
each of the four length-one heads. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  ActualMixedCollision HorizontalChainMoments HorizontalJoin VerticalTailVariance
open private head_prices_of_cutoff from roadmap.critical_escape_late_geometry
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

/-- Total number of row and column incidences in the eight groups. -/
def profileIncidences {r c : ℕ} (M : PinMembership r c) : ℕ :=
  ∑u,(rowCount M u+colCount M u)

/-- The observed tables admit a deficit-two profile with at most `k` pin
powers after the deduction of up to `h` incidences in each head. -/
def SparseMinimumFitsWithHeads {m d : ℕ} (h N k : ℕ) (F : ProfileGroup → FourierIndex d m) : Prop :=
  ∃ P : SortedSharedProfile 2 m d, profileIncidencesWithHeads h P.2.2.1 ≤ k ∧
    TriplePins P.2.2.1 ∧ ProfileFits N P.toProfile F

/-- Physical tables admitting a profile with at most `k` raw pin incidences. -/
abbrev SparseMinimumFits {m d : ℕ} := @SparseMinimumFitsWithHeads m d 0

/-- A covering profile with five exceptional rows meets the fifteen-incidence
cut. -/
theorem sparseMinimumFits_of_five_rows {d m N : ℕ} {F : ProfileGroup → FourierIndex d m}
    (P : SortedSharedProfile 2 m d) (ht : TriplePins P.2.2.1)
    (hf : ProfileFits N P.toProfile F) (hr : 5 ≤ P.1.val) : SparseMinimumFits N 15 F :=
  ⟨P, by simpa only [profileIncidencesWithHeads_zero] using deficit_two_incidences_of_five_rows P.2.2.1 hf.1 ht.1 hr,ht,hf⟩

private abbrev Memberships := Σ r : Fin 31, Σ c : Fin 31, PinMembership r.val c.val

/-- Cost of the finitely many memberships, fiber factors, and centering
choices at deficit two. -/
noncomputable def sparseMinimumConstant : ℝ :=
  16*16^60*4^5*(Fintype.card Memberships:ℝ)*binomialDeficitConstant

theorem sparseMinimumConstant_nonneg : 0 ≤ sparseMinimumConstant := by
  unfold sparseMinimumConstant
  positivity [binomialDeficitConstant_nonneg]

private theorem sparse_sector_cover {n d m N h k : ℕ} (f : DerivationTree →₀ ℝ) (C : Fin 4 → Bool) :
    (∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if nativeSectorDeficit l=2 ∧ NativeSectorLive l ∧ SparseMinimumFitsWithHeads h N k (recoveredSectorTables l)
        then sectorWeight l else 0) ≤
    ∑ P : SortedSharedProfile 2 m d, if profileIncidencesWithHeads h P.2.2.1 ≤ k then sortedProfileMass N f n P else 0 := by
  let good (P : SortedSharedProfile 2 m d) (F : ProfileGroup → FourierIndex d m) :=
    profileIncidencesWithHeads h P.2.2.1 ≤ k ∧ TriplePins P.2.2.1 ∧ ProfileFits N P.toProfile F
  let cover (P : SortedSharedProfile 2 m d) (l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m) :=
    good P (recoveredSectorTables l)
  let g (l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m) :=
    nativeSectorDeficit l=2 ∧ NativeSectorLive l ∧ SparseMinimumFitsWithHeads h N k (recoveredSectorTables l)
  apply le_trans (le_of_eq ?_) ((sum_le_cover g cover sectorWeight sectorWeight_nonneg (fun _ h => h.2.2)).trans ?_)
  · apply Finset.sum_congr (univ_eq _ _)
    intro l _
    change (if g l then _ else _) = _
    split_ifs <;> rfl
  apply Finset.sum_le_sum
  intro P _
  apply (sector_mass_by_tables f C (alternatingFlip 2) (good P)).trans
  let M := P.2.2.1
  by_cases hi : profileIncidencesWithHeads h M ≤ k
  · rw [ite_eq_left hi]
    by_cases hp : Valid M N 2 ∧ TriplePins M
    · unfold sortedProfileMass
      rw [ite_eq_left hp]
      unfold profileMass
      apply le_of_eq
      apply Finset.sum_congr (univ_eq _ _)
      intro F _
      dsimp only [good,ProfileFits,SortedSharedProfile.toProfile]
      simp only [show profileIncidencesWithHeads h P.2.2.1 ≤ k from hi,show TriplePins P.2.2.1 from hp.2,
        show Valid P.2.2.1 N 2 from hp.1,true_and]
      split <;> rfl
    · have no F : ¬good P F := fun h => hp ⟨h.2.2.1,h.2.1⟩
      simp only [no,ite_false,Finset.sum_const_zero,sortedProfileMass]
      rw [ite_eq_right hp]
  · have no F : ¬good P F := fun h => hi h.1
    simp only [no,ite_false,Finset.sum_const_zero]
    rw [ite_eq_right hi]

/-- Native labeled weight of all live minimum sectors admitting a profile
with at most `k` incidences. This includes the centering multiplicity and
the native Wick-fiber factor. -/
theorem sparse_minimum_sector_bound_of_head_prices {h d m n N S k : ℕ} {γ M₃ W Q : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (hQ : 1 ≤ Q) (hhead : h=0 ∨ ∀ p : ℕ, p ≤ 10 → (S:ℝ)^(p-3)*M₃ ≤ Q*W^(p-h))
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) (C : Fin 4 → Bool) :
    16*16^60*(∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if nativeSectorDeficit l=2 ∧ NativeSectorLive l ∧ SparseMinimumFitsWithHeads h N k (recoveredSectorTables l)
        then sectorWeight l else 0) ≤ sparseMinimumConstant*Q^2*(Real.sqrt W)^k/d := by
  let D := ((d:ℝ)/4)^5
  let Z := binomialDeficitConstant*Q^2*(d:ℝ)^4*(Real.sqrt W)^k
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity [binomialDeficitConstant_nonneg,zero_le_one.trans hQ]
  let A (P : SortedSharedProfile 2 m d) := if profileIncidencesWithHeads h P.2.2.1 ≤ k then sortedProfileMass N f n P else 0
  let X (i : Memberships) := ∑ pl : (PinSet i.1.val m × PinSet i.2.1.val d) × SharedExceptional i.2.2,
    A ⟨i.1,i.2.1,i.2.2,pl⟩
  have hsingle (i : Memberships) : D*X i ≤ Z := by
    obtain ⟨r,c,M⟩ := i
    by_cases hv' : Valid M N 2 ∧ TriplePins M
    · by_cases hi : profileIncidencesWithHeads h M ≤ k
      · simpa only [D,X,A,ite_eq_left hi,sortedProfileMass,ite_eq_left hv',Z] using
          binomial_deficit_two_placement_mass_of_head_prices hd hγ hcal f hf hs hv hM₀ hM hW
            hfirst htenth M hv'.1 hm hmN hdN hv'.2.1 hv'.2.2 hQ hhead hi
      · simpa only [X,A,ite_eq_right hi,Finset.sum_const_zero,mul_zero] using hZ
    · have hzero (pl : (PinSet r.val m × PinSet c.val d) × SharedExceptional M) :
          A ⟨r,c,M,pl⟩ = 0 := by simp only [A,sortedProfileMass,ite_eq_right hv',ite_self]
      simpa only [X,hzero,Finset.sum_const_zero,mul_zero] using hZ
  have hsum : D*(∑ P : SortedSharedProfile 2 m d,A P) ≤ (Fintype.card Memberships:ℝ)*Z := by
    have he : (∑ P : SortedSharedProfile 2 m d,A P) = ∑ i : Memberships,X i := by
      simp only [Memberships,SortedSharedProfile,Fintype.sum_sigma,X]
    rw [he,Finset.mul_sum]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) fun i _ => hsingle i
  have hc := mul_le_mul_of_nonneg_left (sparse_sector_cover (n:=n) (d:=d) (m:=m) (N:=N) (k:=k) (h:=h) f C)
    (by norm_num : (0:ℝ) ≤ 16*16^60)
  apply hc.trans
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
  apply le_of_mul_le_mul_left (a:=(d:ℝ)^4) _ (pow_pos (Nat.cast_pos.mpr hd) 4)
  have h := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 16*16^60*4^5)
  dsimp only [D,Z] at h
  change _ ≤ (d:ℝ)^4*(sparseMinimumConstant*Q^2*(Real.sqrt W)^k)
  dsimp only [sparseMinimumConstant]
  convert h using 1 <;> ring


theorem sparse_minimum_sector_bound_of_head_budget {h d m n N S k : ℕ} {γ M₃ W Q : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (hQ : 1 ≤ Q) (hhead : h=0 ∨ h≤3 ∧ (S:ℝ)≤ W ∧ M₃≤ Q)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) (C : Fin 4 → Bool) :
    16*16^60*(∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if nativeSectorDeficit l=2 ∧ NativeSectorLive l ∧ SparseMinimumFitsWithHeads h N k (recoveredSectorTables l)
        then sectorWeight l else 0) ≤ sparseMinimumConstant*Q^4*(Real.sqrt W)^k/d := by
  apply (sparse_minimum_sector_bound_of_head_prices hd hγ hcal f hf hs hv hM₀ hM hW hfirst htenth
    hQ (head_prices_of_cutoff hW hM₀ hhead) hm hmN hdN C).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by decide : 2 ≤ 4)) sparseMinimumConstant_nonneg)
    (pow_nonneg (Real.sqrt_nonneg W) k)) (Nat.cast_nonneg d)

/-- Native labeled weight of all live minimum sectors admitting a profile
with at most `k` incidences. This includes the centering multiplicity and
the native Wick-fiber factor. -/
theorem sparse_minimum_sector_bound {d m n N S k : ℕ} {γ M₃ W : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) (C : Fin 4 → Bool) :
    16*16^60*(∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if nativeSectorDeficit l=2 ∧ NativeSectorLive l ∧ SparseMinimumFits N k (recoveredSectorTables l)
        then sectorWeight l else 0) ≤ sparseMinimumConstant*(Real.sqrt W)^k/d := by
  simpa only [one_pow,mul_one] using sparse_minimum_sector_bound_of_head_budget (h:=0) (k:=k) hd hγ hcal f hf hs hv hM₀ hM hW
    hfirst htenth (le_refl (1:ℝ)) (Or.inl rfl) hm hmN hdN C

/-- Absolute contribution of original deficit-two terms with at most `k`
pin powers after the head discount. The predicate uses the original
overlap pattern before any physical labels are selected. -/
noncomputable def sparseMinimumFourthWithHeads (h k d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if (dimensionDeficit X.trees X.pattern).toNat=2 ∧
      profileIncidencesWithHeads h (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤ k
    then |collisionFourthTerm d m C X| else 0

/-- Raw pin-incidence cutoff in the original Wick sum. -/
noncomputable abbrev sparseMinimumFourth := sparseMinimumFourthWithHeads 0

/-- The sparse placement bound controls the corresponding original Wick
summands, inclusive of all physical labelings and pairings. -/
theorem sparse_minimum_fourth_bound_of_head_prices {h d m n N S k : ℕ} {γ M₃ W Q : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (hQ : 1 ≤ Q) (hhead : h=0 ∨ ∀ p : ℕ, p ≤ 10 → (S:ℝ)^(p-3)*M₃ ≤ Q*W^(p-h))
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) (hN : 2*((n+1)*S)+1≤ N) :
    sparseMinimumFourthWithHeads h k d m n f ≤ sparseMinimumConstant*Q^2*(Real.sqrt W)^k/d := by
  let good (w : Fin (4*(n+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun a => (w a).val))) :=
    (dimensionDeficit (fun a => (w a).val) p).toNat=2 ∧
      profileIncidencesWithHeads h (nativePinMembership (p:=p) (alternatingFlip 2)) ≤ k
  let B := sparseMinimumConstant*Q^2*(Real.sqrt W)^k/d
  let raw (C : Fin 4 → Bool) := ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if good X.1 X.pattern then |collisionFourthTerm d m C X| else 0
  have hper (C : Fin 4 → Bool) : 16*(raw C) ≤ B := by
    let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
    let take (l : L) := nativeSectorDeficit l=2 ∧ NativeSectorLive l ∧ SparseMinimumFitsWithHeads h N k (recoveredSectorTables l)
    have hraw := collisionFourthTerm_pattern_sum_abs_le_native_sector (m:=m) hd C good
    have hcover (l : L) (h : good l.1 l.2.val.pattern ∧ NativeSectorLive l) : take l := by
      obtain ⟨Z,hZ⟩ := h.2.witness
      have hpos := collisionFourthTerm_deficit hd C ⟨l.1,l.2.val.pattern,Z⟩ hZ
      change 2 ≤ dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern at hpos
      have hdef := h.1.1
      have he : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=2 := by omega
      obtain ⟨P,hcnt,ht,hfit⟩ := native_sector_sorted_shared_cover_counts l Z 2 he hs hN
      refine ⟨hdef,h.2,P,?_,ht,hfit⟩
      have hi := h.1.2
      simpa only [profileIncidencesWithHeads,fun u => (hcnt u).1,fun u => (hcnt u).2] using hi
    have hprice : raw C ≤ 16^60*(∑l : L,if take l then sectorWeight l else 0) := by
      apply (le_of_eq ?_).trans (hraw.trans ?_)
      · apply Finset.sum_congr (univ_eq _ _)
        intro X _
        split_ifs <;> rfl
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l _
      by_cases h : good l.1 l.2.val.pattern ∧ NativeSectorLive l
      · rw [ite_eq_left h,ite_eq_left (hcover l h)]
        change 16^(12*nativeSectorDeficit l+36)*sectorWeight l ≤ _
        rw [show nativeSectorDeficit l=2 from h.1.1]
      · rw [ite_eq_right h]
        split_ifs <;> positivity [sectorWeight_nonneg l]
    have hh := (mul_le_mul_of_nonneg_left hprice (by norm_num : (0:ℝ) ≤ 16)).trans_eq
      (mul_assoc 16 (16^60) (∑l : L,if take l then sectorWeight l else 0)).symm
    exact hh.trans (sparse_minimum_sector_bound_of_head_prices hd hγ hcal f hf hs hv hM₀ hM hW hfirst htenth hQ hhead hm hmN hdN C)
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => hper C)
  have hcard : Fintype.card (Fin 4 → Bool) = 16 := by decide
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul] at hsum
  have h := le_of_mul_le_mul_left hsum (by norm_num : (0:ℝ) < 16)
  exact h

theorem sparse_minimum_fourth_bound_of_head_budget {h d m n N S k : ℕ} {γ M₃ W Q : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (hQ : 1 ≤ Q) (hhead : h=0 ∨ h≤3 ∧ (S:ℝ)≤ W ∧ M₃≤ Q)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) (hN : 2*((n+1)*S)+1≤ N) :
    sparseMinimumFourthWithHeads h k d m n f ≤ sparseMinimumConstant*Q^4*(Real.sqrt W)^k/d := by
  apply (sparse_minimum_fourth_bound_of_head_prices hd hγ hcal f hf hs hv hM₀ hM hW hfirst htenth
    hQ (head_prices_of_cutoff hW hM₀ hhead) hm hmN hdN hN).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by decide : 2 ≤ 4)) sparseMinimumConstant_nonneg)
    (pow_nonneg (Real.sqrt_nonneg W) k)) (Nat.cast_nonneg d)

/-- The sparse placement bound controls the corresponding original Wick
summands, inclusive of all physical labelings and pairings. -/
theorem sparse_minimum_fourth_bound {d m n N S k : ℕ} {γ M₃ W : ℝ}
    (hd : 0< d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) (hN : 2*((n+1)*S)+1≤ N) :
    sparseMinimumFourth k d m n f ≤ sparseMinimumConstant*(Real.sqrt W)^k/d := by
  simpa only [one_pow,mul_one] using sparse_minimum_fourth_bound_of_head_budget (h:=0) (k:=k) hd hγ hcal f hf hs hv hM₀ hM hW
    hfirst htenth (le_refl (1:ℝ)) (Or.inl rfl) hm hmN hdN hN

end EllipsoidFitting.Graph.HorizontalPins
