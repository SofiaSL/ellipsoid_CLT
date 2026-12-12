import roadmap.critical_escape_marked_words

/-! # From marked Wick words to physical profiles

Each of the four copies chooses a long source tree or a short source followed
by a long tree in its tail. The same word restrictions survive the injection
of the physical sector labels into the eight independent Fourier groups.
Thus the fixed-profile price can use the discarded coefficient mass in every
copy. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  OriginalEstimatesProof.CorePhysical OriginalEstimatesProof.ActualMixedCollision
  HorizontalJoin HorizontalChainMoments HorizontalPins BipartiteShape FramedShape

abbrev GroupMask (f : DerivationTree →₀ ℝ) (n : ℕ) :=
  (u : ProfileGroup) → (Fin (groupLength n u) → f.support) → Prop

/-- Nonnegative kernel amplitude for a chosen subset of each source and tail. -/
noncomputable def maskedGroupAmplitude (f : DerivationTree →₀ ℝ) (n : ℕ) (P : GroupMask f n)
    (u : ProfileGroup) (w : Fin (groupLength n u) → f.support) : ℝ :=
  if P u w then ∏i, |f (w i).val| else 0

noncomputable def maskedGroupKernel {d m : ℕ} (f : DerivationTree →₀ ℝ) (n : ℕ) (P : GroupMask f n)
    (u : ProfileGroup) (F : FourierIndex d m) : ℝ :=
  |groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry (groupLength_pos n u) w).1)
    (maskedGroupAmplitude f n P u) F|

private noncomputable def sectorGroup {d m n : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}
    (z : HorizontalLabeledSector (n:=n) f C flip d m) :
    (u : ProfileGroup) → HorizontalLabeledWord f (groupLength n u) d m
  | (i,true) => (labeledSectorGroups z i).1
  | (i,false) => (labeledSectorGroups z i).2

private theorem sectorGroup_injective {d m n : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool} :
    Function.Injective (sectorGroup (n:=n) (d:=d) (m:=m) (f:=f) (C:=C) (flip:=flip)) := by
  intro x y h
  apply labeledSectorGroups_injective
  funext i
  exact Prod.ext (congrFun h (i,true)) (congrFun h (i,false))

private theorem sectorGroup_table {d m n : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}
    (z : HorizontalLabeledSector (n:=n) f C flip d m) (u : ProfileGroup) :
    labeledWordTable (groupLength_pos n u) (sectorGroup z u) = recoveredSectorTables z u := by
  rcases u with ⟨i,b⟩
  cases b <;> rfl

private theorem sectorWeight_eq {d m n : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}
    (z : HorizontalLabeledSector (n:=n) f C flip d m) :
    sectorWeight z = ∏u, labeledWordCoefficient (sectorGroup z u)*Real.sqrt (fourierWeight (recoveredSectorTables z u)) := by
  rw [sectorWeight,Finset.prod_mul_distrib,labeledSectorGroups_coefficient]
  congr 1
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_bool]
  rfl

private noncomputable def wordCell {d m j : ℕ} {f : DerivationTree →₀ ℝ} (hj : 0 < j)
    (v : (Fin j → f.support) → ℝ) (F : FourierIndex d m) (z : HorizontalLabeledWord f j d m) : ℝ :=
  if labeledWordTable hj z=F then v z.1 * Real.sqrt (fourierWeight F) else 0

private theorem wordCell_sum {d m j : ℕ} {f : DerivationTree →₀ ℝ} (hj : 0 < j)
    (v : (Fin j → f.support) → ℝ) (F : FourierIndex d m) :
    (∑ z : HorizontalLabeledWord f j d m, wordCell hj v F z) =
    groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1) v F := by
  let h (w : Fin j → f.support) : ∀ x y, (wordShape w).index x y ≤ 2 := (TerminalChain.word_fourier_geometry hj w).1
  let X := fun (w : Fin j → f.support) (L : (wordShape w).Labeling d m) =>
    (wordShape w).placedIndex (h w) L.1 L.2
  have hp (w : Fin j → f.support) :
      (∑ i : Fin d, ∑ k : Fin d, (wordShape w).matrixFourier (h w) i k F) =
        ∑ L : (wordShape w).Labeling d m, if X w L=F then (1:ℝ) else 0 := by
    simp only [matrixFourier_coeff,matchingLabelings,Finset.card_filter,Nat.cast_sum]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro L _
    simp [ite_and,X]
  have hsum :
      (∑ i : Fin d, ∑ k : Fin d, ∑ w, v w * (wordShape w).matrixFourier (h w) i k F) =
      ∑ w, ∑ L : (wordShape w).Labeling d m, if X w L=F then v w else 0 := by
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp_rw [←Finset.mul_sum]
    rw [hp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro L _
    split_ifs <;> simp
  change _ = (∑ i, ∑ k, ∑ w, v w * (wordShape w).matrixFourier (h w) i k F) * _
  rw [hsum,Fintype.sum_sigma,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro L _
  change (if X w L = F then v w * _ else 0) = _
  split_ifs <;> simp

def sectorAcceptsMask {d m n : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool} (P : GroupMask f n)
    (l : HorizontalLabeledSector (n:=n) f C flip d m) := ∀ u, P u (sectorGroup l u).1

/-- The injection into the independent eight word groups preserves arbitrary
word masks and every prescribed physical table. -/
theorem masked_exact_sector_kernel {n d m : ℕ} (f : DerivationTree →₀ ℝ) (C flip : Fin 4 → Bool)
    (P : GroupMask f n) (F : ProfileGroup → FourierIndex d m) :
    (∑ l : HorizontalLabeledSector (n:=n) f C flip d m,
      if recoveredSectorTables l=F ∧ sectorAcceptsMask P l then sectorWeight l else 0) ≤
      ∏ u, maskedGroupKernel f n P u (F u) := by
  let cell (u : ProfileGroup) := wordCell (groupLength_pos n u) (maskedGroupAmplitude f n P u) (F u)
  have hn u (w : HorizontalLabeledWord f (groupLength n u) d m) : 0 ≤ cell u w := by
    dsimp only [cell,wordCell,maskedGroupAmplitude]
    split_ifs <;> positivity
  calc
    _ ≤ ∑ v : (u : ProfileGroup) → HorizontalLabeledWord f (groupLength n u) d m, ∏u,cell u (v u) := by
      apply Finset.sum_le_sum_of_injOn sectorGroup sectorGroup_injective.injOn (Finset.subset_univ _)
      · intro l _
        split_ifs with h
        · rw [sectorWeight_eq]
          apply le_of_eq
          apply Finset.prod_congr rfl
          intro u _
          simp only [cell,wordCell,sectorGroup_table,congrFun h.1 u,ite_true,maskedGroupAmplitude,
            h.2 u,labeledWordCoefficient]
        · exact Finset.prod_nonneg fun u _ => hn u _
      · exact fun v _ _ => Finset.prod_nonneg fun u _ => hn u _
    _ = ∏ u, ∑ w,cell u w := (Fintype.prod_sum cell).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun u _ => Finset.sum_nonneg fun w _ => hn u w) (fun u _ =>
      (wordCell_sum (groupLength_pos n u) (maskedGroupAmplitude f n P u) (F u)).le.trans (le_abs_self _))

/-- Pay the marked sector mass once at its actual tuple of physical tables. -/
theorem masked_sector_mass_by_tables {n d m : ℕ} (f : DerivationTree →₀ ℝ) (C flip : Fin 4 → Bool)
    (P : GroupMask f n) (H : (ProfileGroup → FourierIndex d m) → Prop) :
    (∑ l : HorizontalLabeledSector (n:=n) f C flip d m,
      if H (recoveredSectorTables l) ∧ sectorAcceptsMask P l then sectorWeight l else 0) ≤
    ∑ F, if H F then ∏u, maskedGroupKernel f n P u (F u) else 0 := by
  let L := HorizontalLabeledSector (n:=n) f C flip d m
  let v := fun (F : ProfileGroup → FourierIndex d m) (l : L) =>
    if H F then (if recoveredSectorTables l=F ∧ sectorAcceptsMask P l then sectorWeight l else 0) else 0
  have hs (l : L) : (if H (recoveredSectorTables l) ∧ sectorAcceptsMask P l then sectorWeight l else 0) = ∑ F,v F l := by
    rw [Finset.sum_eq_single (recoveredSectorTables l)]
    · dsimp only [v]
      split_ifs <;> simp_all
    · intro F _ hF; simp [v,Ne.symm hF]
    · simp
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro F _
  by_cases h : H F
  · simpa only [v,h,ite_true] using masked_exact_sector_kernel f C flip P F
  · simp [v,h]

/-- Mark the head if it is long. When the head is short, mark the complete
tail instead. The choice at each copy is unique on the marked support. -/
def longGroupMask {n : ℕ} {f : DerivationTree →₀ ℝ} (T : ℕ) (pick : Fin 4 → Bool) : GroupMask f n
  | (i,true),w => if pick i then T < (w (0 : Fin 1)).val.cost else (w (0 : Fin 1)).val.cost ≤ T
  | (i,false),w => if pick i then True else HasLongTree T (fun j => (w j).val)

/-- Exactly one copywise choice of marked source or tail satisfies the masks
on every word of the signed Wick remainder. -/
theorem everyCopyLong_iff_unique_mask {n d m : ℕ} {f : DerivationTree →₀ ℝ} {C flip : Fin 4 → Bool}
    (T : ℕ) (l : HorizontalLabeledSector (n:=n) f C flip d m) :
    EveryCopyLong T flip (fun a => (l.1 a).val) ↔
      ∃! pick : Fin 4 → Bool, sectorAcceptsMask (longGroupMask T pick) l := by
  let w := unflattenOriented flip l.1
  let pick := fun i => decide (T < (w i 0).val.cost)
  have hsrc (p : Fin 4 → Bool) (i : Fin 4) :
      longGroupMask T p (i,true) (sectorGroup l (i,true)).1 ↔
      (if p i then T < (w i 0).val.cost else (w i 0).val.cost ≤ T) := Iff.rfl
  have htail (p : Fin 4 → Bool) (i : Fin 4) :
      longGroupMask T p (i,false) (sectorGroup l (i,false)).1 ↔
      (if p i then True else ∃ j : Fin (n+1), T < (w i j.succ).val.cost) := Iff.rfl
  constructor
  · intro h
    refine ⟨pick,?_,?_⟩
    · rintro ⟨i,b⟩
      cases b
      · rw [htail]
        by_cases hh : T < (w i 0).val.cost
        · simp [pick,hh]
        · simp only [pick,decide_eq_false hh,Bool.false_eq_true,ite_false]
          obtain ⟨a,ha⟩ := h i
          change T < (w i a).val.cost at ha
          exact Fin.cases (fun h0 => False.elim (hh h0)) (fun j hj => ⟨j,hj⟩) a ha
      · rw [hsrc]
        by_cases hh : T < (w i 0).val.cost <;> simp [pick,hh,le_of_not_gt]
    · intro p hp
      funext i
      have hh := (hsrc p i).mp (hp (i,true))
      cases he : p i <;> simp [he] at hh
      · simp [pick,not_lt.mpr hh]
      · simp [pick,hh]
  · rintro ⟨p,hp,_⟩ i
    have hh := (hsrc p i).mp (hp (i,true))
    have ht := (htail p i).mp (hp (i,false))
    cases he : p i
    · simp [he] at ht
      obtain ⟨j,hj⟩ := ht
      exact ⟨j.succ,hj⟩
    · exact ⟨0,by change T < (w i 0).val.cost; simpa [he] using hh⟩

/-- Native profile mass with independent restrictions on the eight words. -/
noncomputable def sortedMaskedProfileMass {z m d : ℕ} (N : ℕ) (f : DerivationTree →₀ ℝ) (n : ℕ)
    (P : GroupMask f n) (Q : SortedSharedProfile z m d) : ℝ :=
  let M := Q.2.2.1
  let rows := Q.2.2.2.1.1.placement
  let cols := Q.2.2.2.1.2.placement
  let T := Q.2.2.2.2.val
  if Valid M N z ∧ TriplePins M then
    profileMass (M.rowPin rows) (M.colPin cols) (M.placeTables rows cols T)
      (fun u => 1+4*rowCount M u+2*colCount M u) (maskedGroupKernel f n P)
  else 0

open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

/-- In each deficit stratum it suffices to estimate the sorted shared profiles
for the sixteen choices of a source or complete tail at each copy. -/
theorem long_sector_le_sorted_profiles {d m n z N S : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀ t∈f.support,t.cost ≤ S) (hN : 2*((n+1)*S)+1 ≤ N) (T : ℕ) (C : Fin 4 → Bool) :
    (∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if EveryCopyLong T (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l
      then sectorWeight l else 0) ≤
      ∑ pick : Fin 4 → Bool, ∑ Q : SortedSharedProfile z m d, sortedMaskedProfileMass N f n (longGroupMask T pick) Q := by
  let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
  let Good := fun l : L => EveryCopyLong T (alternatingFlip 2) (fun a => (l.1 a).val) ∧
    nativeSectorDeficit l=z ∧ NativeSectorLive l
  let Cover := fun (p : (Fin 4 → Bool) × SortedSharedProfile z m d) (l : L) =>
    (TriplePins p.2.2.2.1 ∧ ProfileFits N p.2.toProfile (recoveredSectorTables l)) ∧
       sectorAcceptsMask (longGroupMask T p.1) l
  apply le_trans (le_of_eq ?_) ((sum_le_cover Good Cover sectorWeight sectorWeight_nonneg ?_).trans ?_)
  · apply Finset.sum_congr (univ_eq _ _)
    intro l _
    split_ifs <;> rfl
  · intro l hl
    obtain ⟨pick,hpick,_⟩ := (everyCopyLong_iff_unique_mask T l).mp hl.1
    obtain ⟨W,hw⟩ := hl.2.2.witness
    have hdef := collisionFourthTerm_deficit hd C ⟨l.1,l.2.val.pattern,W⟩ hw
    change 2 ≤ dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern at hdef
    have hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=z := by
      have h := hl.2.1
      change (dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern).toNat=z at h
      omega
    obtain ⟨Q,hQ⟩ := native_sector_sorted_shared_cover_triple l W z hz hs hN
    exact ⟨(pick,Q),hQ,hpick⟩
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro pick _
    apply Finset.sum_le_sum
    intro Q _
    let M := Q.2.2.1
    let good := fun F => TriplePins M ∧ ProfileFits N Q.toProfile F
    refine le_trans (le_of_eq ?_) ((masked_sector_mass_by_tables (n:=n) f C (alternatingFlip 2) (longGroupMask T pick) good).trans ?_)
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

open private raw_fiber_sum rawPattern PatternLive NativePatternLive.sector labeled_raw_le from graph.polynomial.horizontal.native_moment

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private theorem word_deficit_le_native {n d m : ℕ} {f : DerivationTree →₀ ℝ} (hd : 0< d) (C : Fin 4 → Bool) (P : (Fin (4*(n+2)) → f.support) → ℕ → Prop) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if P X.1 (dimensionDeficit X.trees X.pattern).toNat then |collisionFourthTerm d m C X| else 0) ≤
    ∑ z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if P z.1 (nativeSectorDeficit z) ∧ NativeSectorLive z then nativeSectorMass z else 0 := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro w _
  let ts := fun a => (w a).val
  let B (p : TraceOverlapPattern (Shapes ts)) :=
    if P w (dimensionDeficit ts p).toNat ∧ PatternLive d m C w p then rawPattern d w p else 0
  let S := fun l : TraceOccurrenceLabeling (Shapes ts) d m => recoveredPatternSector ts C (alternatingFlip 2) l.pattern
  calc
    _ ≤ ∑ p : TraceOverlapPattern (Shapes ts), (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * B p := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_le_sum (fun p _ => raw_fiber_sum w p (P w))
    _ = ∑ l : TraceOccurrenceLabeling (Shapes ts) d m, B l.pattern :=
      (sum_traceOccurrenceLabelings _ d m B).symm
    _ = ∑ l : {l // S l}, B l.val.pattern := by
      rw [←Finset.sum_subtype (Finset.univ.filter S) (by intro l; simp) (fun l => B l.pattern)]
      apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
      intro l _ hmiss
      have hs : ¬ S l := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hmiss
      exact ite_eq_right (fun h => hs (NativePatternLive.sector h.2))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      let z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m := ⟨w,l⟩
      change (if P z.1 (nativeSectorDeficit z) ∧ NativeSectorLive z then rawPattern d w l.val.pattern else 0) ≤
        if P z.1 (nativeSectorDeficit z) ∧ NativeSectorLive z then nativeSectorMass z else 0
      split_ifs with h
      · exact labeled_raw_le hd z h.2
      · exact le_rfl

/-- The actual marked fourth trace in a deficit stratum is bounded by the
physical profile masses for the sixteen possible marked-group choices. -/
theorem marked_wick_stratum_le_sorted {d m n z N S : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀ t∈f.support,t.cost ≤ S) (hN : 2*((n+1)*S)+1 ≤ N) (T : ℕ) (C : Fin 4 → Bool) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if EveryCopyLong T (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z
      then |collisionFourthTerm d m C X| else 0) ≤
      16^(12*z+36) * (∑ pick : Fin 4 → Bool, ∑ Q : SortedSharedProfile z m d,
        sortedMaskedProfileMass N f n (longGroupMask T pick) Q) := by
  let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
  let P := fun (w : Fin (4*(n+2)) → f.support) (z' : ℕ) =>
    EveryCopyLong T (alternatingFlip 2) (fun a => (w a).val) ∧ z'=z
  have hw := word_deficit_le_native (d:=d) (m:=m) hd C P
  apply le_trans (le_of_eq ?_) (hw.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (long_sector_le_sorted_profiles (m:=m) (n:=n) (z:=z) hd f hs hN T C) (by positivity : 0 ≤ (16:ℝ)^(12*z+36)))))
  · apply Finset.sum_congr (univ_eq _ _)
    intro X _
    split_ifs <;> rfl
  · rw [Finset.mul_sum]
    apply Finset.sum_congr (univ_eq _ _)
    intro l _
    dsimp only [P]
    by_cases h : EveryCopyLong T (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l
    · simp only [h.1,h.2.1,h.2.2,nativeSectorMass,sectorWeight,and_self,ite_true]
    · have h' : ¬((EveryCopyLong T (alternatingFlip 2) (fun a => (l.1 a).val) ∧ nativeSectorDeficit l=z) ∧ NativeSectorLive l) := by
        simpa only [and_assoc] using h
      simp only [ite_eq_right h,ite_eq_right h',mul_zero]

/-- Independent prices of the sixteen marked profile sums give a bound on the
complete signed (and hence nonnegative) fourth trace of the actual remainder. -/
theorem marked_wick_fourth_of_profiles {d m n N S : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀ t∈f.support,t.cost ≤ S) (hN : 2*((n+1)*S)+1 ≤ N) (T : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hprice : ∀ z : ℕ, 2 ≤ z →
      16*16^(12*z+36)*(∑ pick : Fin 4 → Bool, ∑ Q : SortedSharedProfile z m d,
        sortedMaskedProfileMass N f n (longGroupMask T pick) Q) ≤ A*(1/2:ℝ)^(z-2)) :
    markedWickFourth d m T n f ≤ 2*A := by
  let I := SupportedOriginalWickInput f (4*(n+2))
  let D := fun X : I => (dimensionDeficit X.trees X.pattern).toNat
  let Z := (Finset.univ.image D).filter (2 ≤ ·)
  have hper (C : Fin 4 → Bool) : 16*(∑ X : I, if EveryCopyLong T (alternatingFlip 2) X.trees
      then collisionFourthTerm d m C X else 0) ≤ 2*A := by
    let part := fun z => ∑ X : I,
      if EveryCopyLong T (alternatingFlip 2) X.trees ∧ D X=z then |collisionFourthTerm d m C X| else 0
    have hsum : (∑ X : I, if EveryCopyLong T (alternatingFlip 2) X.trees then collisionFourthTerm d m C X else 0)
        ≤ ∑ z ∈ Z,part z := by
      dsimp only [part]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro X _
      by_cases h : EveryCopyLong T (alternatingFlip 2) X.trees
      · by_cases he : collisionFourthTerm d m C X=0
        · simp [he]
        · have hz := collisionFourthTerm_deficit hd C X he
          have hmem : D X ∈ Z := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨X,Finset.mem_univ X,rfl⟩,by dsimp only [D]; omega⟩
          simpa only [h,ite_true,true_and,Finset.sum_ite_eq,ite_eq_left hmem] using le_abs_self (collisionFourthTerm d m C X)
      · simp [h]
    apply (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 16)).trans
    rw [Finset.mul_sum]
    apply finite_low_excess_mass_le hA 2 Z (fun _ hz => (Finset.mem_filter.mp hz).2)
    intro z hz
    have hw := marked_wick_stratum_le_sorted (m:=m) (n:=n) (z:=z) hd f hs hN T C
    apply (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 16)).trans
    simpa only [mul_assoc] using hprice z (Finset.mem_filter.mp hz).2
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => hper C)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hc : Fintype.card (Fin 4 → Bool)=16 := by simp
  rw [hc] at h
  norm_num only [Nat.cast_ofNat] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<16)).mp h

theorem maskedGroupAmplitude_sq_le {f : DerivationTree →₀ ℝ} {n : ℕ} (P : GroupMask f n)
    (u : ProfileGroup) (w : Fin (groupLength n u) → f.support) :
    (maskedGroupAmplitude f n P u w)^2 ≤ (∏i,f (w i).val)^2 := by
  unfold maskedGroupAmplitude
  split_ifs
  · rw [←Finset.abs_prod,sq_abs]
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (∏i,f (w i).val)

/-- Each of the four selected groups has zero amplitude on an all-short word. -/
theorem longGroupAmplitude_vanishes {f : DerivationTree →₀ ℝ} {n T : ℕ}
    (pick : Fin 4 → Bool) (u : ProfileGroup) (hu : u.2 = pick u.1)
    (w : Fin (groupLength n u) → f.support) (hw : ∀ i,(w i).val.cost ≤ T) :
    maskedGroupAmplitude f n (longGroupMask T pick) u w=0 := by
  rw [maskedGroupAmplitude,ite_eq_right]
  rcases u with ⟨i,b⟩
  cases b
  · change ¬(if pick i then True else ∃ j, T < (w j).val.cost)
    rw [←hu]
    simpa only [Bool.false_eq_true,ite_false,not_exists] using fun j => (hw j).not_gt
  · change ¬(if pick i then T < (w (0 : Fin 1)).val.cost else (w (0 : Fin 1)).val.cost ≤ T)
    simpa only [←hu,ite_true] using (hw (0 : Fin 1)).not_gt

end EllipsoidFitting.Roadmap.ProfileEscape
