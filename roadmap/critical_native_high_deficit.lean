import graph.polynomial.horizontal.native_moment
import roadmap.critical_joint_profile_budget
import roadmap.critical_observed_profile
import roadmap.critical_shared_profiles

/-! # Large dimension deficits at the native four-copy word volume

On the actual source and complete-tail volume window the unsigned
contribution of every original diagram of deficit at least seven is
bounded by a constant divided by dimension. The sparse exceptional
tables are shared among the eight groups. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion CorePhysical ActualMixedCollision HorizontalPins HorizontalChainMoments
variable {d m n N : ℕ} {f : DerivationTree →₀ ℝ} {centered flip : Fin 4 → Bool}
open private number_sum from graph.polynomial.horizontal.profile_asymptotics
open private counts_of_range native_placed_exceptional from graph.polynomial.horizontal.native_moment

private theorem labeled_pins_of_volume {j : ℕ} (hj : 0< j) {a b : ℕ}
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (w : HorizontalLabeledWord f j d m)
    (h : UsesPins P Q (labeledWordTable hj w)) :
    a≤ rowVolume (labeledWordTable hj w) ∧ b≤2*rowVolume (labeledWordTable hj w)+1 := by
  let τ := wordShape w.1
  have ht := TerminalChain.word_fourier_geometry hj w.1
  have hrow : a≤τ.squares := counts_of_range P w.2.1 (by
    intro i
    obtain ⟨k,hk⟩ := h.1 i
    by_contra hn
    exact hk (τ.placedIndex_eq_zero_of_not_mem_squareRange ht.1 w.2.1 w.2.2 hn k))
  have hcol : b≤τ.circles := counts_of_range Q w.2.2 (by
    intro i
    obtain ⟨k,hk⟩ := h.2 i
    by_contra hn
    exact hk (τ.placedIndex_eq_zero_of_not_mem_circleRange ht.1 w.2.1 w.2.2 k hn))
  have he : rowVolume (labeledWordTable hj w)=τ.squares := placed_row_volume τ ht.1 ht.2.1 w.2
  rw [he]
  exact ⟨hrow,hcol.trans_eq (ht.2.2.2.2.trans (by rw [←ht.2.2.2.1];rfl))⟩

private theorem recovered_counts_by_volume (l : HorizontalLabeledSector (n:=n) f centered flip d m)
    (u : HorizontalGroup) {a b : ℕ} (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (hu : UsesPins P Q (recoveredSectorTables l u)) :
    a≤ rowVolume (recoveredSectorTables l u) ∧ b≤2*rowVolume (recoveredSectorTables l u)+1 := by
  rcases u with ⟨i,b⟩
  cases b
  · exact labeled_pins_of_volume (Nat.zero_lt_succ n) P Q (labeledSectorGroups l i).2 hu
  · exact labeled_pins_of_volume (by decide : 0<1) P Q (labeledSectorGroups l i).1 hu

/-- Every surviving fourth-trace sector has a jointly supported profile
whose per-group bound is the observed complete-word volume. -/
theorem native_sector_joint_profile_cover (l : HorizontalLabeledSector (n:=n) f centered flip d m)
    (W : OverlapWickWitness l.2.val.pattern) (z : ℕ)
    (hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=z)
    (hN : ∀u,2*rowVolume (recoveredSectorTables l u)+1≤ N) :
    ∃P : ProfileSpace z m d, ProfileFits N P (recoveredSectorTables l) ∧
      LiveTable P.2.2.1.rows P.2.2.1.cols (jointDigits P.2.2.1 P.2.2.2.2) ∧
      P.1.val≤8*N ∧ P.2.1.val≤8*N := by
  have ofClass (w : Fin (4*(n+2)) → f.support) {p : TraceOverlapPattern (Shapes (fun a => (w a).val))}
      (h : recoveredPatternSector (fun a => (w a).val) centered flip p) (W : OverlapWickWitness p)
      (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
      (hz : dimensionDeficit (fun a => (w a).val) p=z) (hN : ∀u,2*rowVolume (physicalTable h u rs cs)+1≤ N) :
      ∃P : ProfileSpace z m d, ProfileFits N P (fun u => physicalTable h u rs cs) ∧
        LiveTable P.2.2.1.rows P.2.2.1.cols (jointDigits P.2.2.1 P.2.2.2.2) ∧
        P.1.val≤8*N ∧ P.2.1.val≤8*N := by
    let RG := nativeRowGroups (p:=p) flip
    let CG := nativeColGroups (p:=p) flip
    let M := nativePinMembership (p:=p) flip
    let rows := nativeRowPlacement flip rs
    let cols := nativeColPlacement flip cs
    let r := (tripleGroupClasses RG).card
    let c := (tripleGroupClasses CG).card
    obtain ⟨hsur,hinc,hcount⟩ := native_inventory_bounds h W z hz
    change r+c ≤ _ at hcount
    obtain ⟨X,hX⟩ := native_inventory_fits h W rs cs
    obtain ⟨T,hT⟩ := native_placed_exceptional h W rs cs
    let P : ProfileSpace z m d := ⟨⟨r,by omega⟩,⟨c,by omega⟩,M,⟨rows,cols⟩,T⟩
    have hsmall (u) : rowCount M u≤ N ∧ colCount M u≤ N := by
      have he := recovered_counts_by_volume (sectorFromClassLabels w h rs cs) u (M.rowPin rows u) (M.colPin cols u)
      rw [recoveredSectorTables_eq_physical] at he
      have hh := he (hX u).1
      change Fintype.card (M.Rows u)≤ rowVolume (physicalTable h u rs cs) ∧ Fintype.card (M.Cols u)≤2*rowVolume (physicalTable h u rs cs)+1 at hh
      change Fintype.card (M.Rows u)≤ N ∧ Fintype.card (M.Cols u)≤ N
      have := hN u
      omega
    have canon : T=nativeExceptionalTables h M (numberedClasses RG) (numberedClasses CG) := by
      funext u j
      apply Subtype.ext
      funext i
      rw [←M.placeTables_on rows cols T u i j,hT]
      have hr := (numberedClasses_range RG _).mp ⟨i.val,rfl⟩
      have hc := (numberedClasses_range CG _).mp ⟨j.val,rfl⟩
      change nativeExceptionalTable h rs cs u (rs (numberedClasses RG i.val)) (cs (numberedClasses CG j.val))=_
      unfold nativeExceptionalTable
      split
      · exact Fin.ext (physicalTable_on h u rs cs _ _)
      next hn => exact False.elim (hn ⟨by rw [physicalRowGroups_on];exact hr,by rw [physicalColGroups_on];exact hc⟩)
    have size {k : ℕ} (B : Fin k → Finset ProfileGroup) (hc : ∀i,3≤(B i).card) (hb : ∀u,Fintype.card {i // u∈B i}≤ N) :
        k≤8*N := by
      have h₁ : k≤∑i,(B i).card := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
          (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (by have := hc i;omega : 1≤(B i).card)))
      rw [←number_sum B] at h₁
      have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hb u)
      have hres := h₁.trans h₂
      norm_num [ProfileGroup] at hres
      exact hres
    refine ⟨P,⟨⟨fun u => (hsmall u).1,fun u => (hsmall u).2,hsur,hinc,hcount⟩,X,?_⟩,?_,?_,?_⟩
    · change ∀u,Fits _ _ (M.placeTables rows cols T) _ _ _ _
      rw [hT]
      exact hX
    · change LiveTable M.rows M.cols (jointDigits M T)
      rw [canon]
      exact native_joint_digits h W _ _ M (fun _ => rfl) (fun _ => rfl)
    · exact size M.rows (fun i => (numberedClasses_range RG _).mp ⟨i,rfl⟩) (fun u => (hsmall u).1)
    · exact size M.cols (fun i => (numberedClasses_range CG _).mp ⟨i,rfl⟩) (fun u => (hsmall u).2)
  obtain ⟨w,⟨L,h⟩⟩ := l
  obtain ⟨⟨p,rs,cs⟩,hl⟩ := (traceClassLabelingEquiv _ d m).surjective L
  change p.ofClassLabels rs cs=L at hl
  subst L
  change recoveredPatternSector _ centered flip (p.ofClassLabels rs cs).pattern at h
  change OverlapWickWitness (p.ofClassLabels rs cs).pattern at W
  change dimensionDeficit _ (p.ofClassLabels rs cs).pattern=_ at hz
  rw [TraceOverlapPattern.ofClassLabels_pattern] at h W hz
  have hN' : ∀u,2*rowVolume (physicalTable h u rs cs)+1≤ N := by
    intro u
    rw [←congrFun (recoveredSectorTables_eq_physical w h rs cs) u]
    exact hN u
  have out := ofClass w h W rs cs hz hN'
  rwa [←recoveredSectorTables_eq_physical w h rs cs] at out

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
open private pin_count_choices from graph.polynomial.horizontal.profile
open private sum_bound number_sum from graph.polynomial.horizontal.profile_asymptotics
/-- Four centering choices, the Wick multiplicity, and the two inventory
indices stay within a fixed exponential per unit of deficit. -/
private theorem absorb_joint_profile {d N z : ℕ} {v : ℝ} (hz : 7≤ z)
    (hbig : ((2:ℝ)^520)^48≤ d) (hn : 1≤ N) (hN : (N:ℝ)^6≤ d)
    (hv : v*(d:ℝ)^z≤16*2^(500*(z+4))*(N:ℝ)^(jointProfilePower z)*d) :
    ((6*z+19:ℕ):ℝ)^2*v ≤ (2*(2:ℝ)^520)^104*(d:ℝ)⁻¹*(1/2:ℝ)^z := by
  let A := (2:ℝ)^520
  have ha : 2≤ A := by
    change (2:ℝ)≤2^520
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide : 1≤520)
  have hd : (0:ℝ)< d := (pow_pos (by norm_num : 0<(2:ℝ)^520) _).trans_le hbig
  have hc : ((6*z+19:ℕ):ℝ) ≤ 32^(z+1) := by exact_mod_cast pin_count_choices z
  have hc' : ((6*z+19:ℕ):ℝ)^2*(16*2^(500*(z+4)))≤ A^(z+4) := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (by positivity)).trans
    dsimp only [A]
    rw [show (32:ℝ)=2^5 by norm_num,show (16:ℝ)=2^4 by norm_num]
    simp only [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hperm : ((6*z+19:ℕ):ℝ)^2*v ≤ A^(z+4)*(N:ℝ)^(jointProfilePower z)*d/(d:ℝ)^z := by
    apply (le_div_iff₀ (pow_pos hd _)).mpr
    rw [mul_assoc]
    calc
      _ ≤ ((6*z+19:ℕ):ℝ)^2*(16*2^(500*(z+4))*(N:ℝ)^(jointProfilePower z)*d) :=
        mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = (((6*z+19:ℕ):ℝ)^2*(16*2^(500*(z+4))))*(N:ℝ)^(jointProfilePower z)*d := by ring
      _ ≤ _ := by gcongr
  exact hperm.trans (joint_profile_seven_and_up hz ha hbig (by exact_mod_cast hn) hN)

abbrev JointProfileSpace (z m d : ℕ) :=
  Σ r : Fin (6*z+19),Σ c : Fin (6*z+19),Σ M : PinMembership r.val c.val,
    ((Fin r.val ↪ Fin m) × (Fin c.val ↪ Fin d)) × SharedExceptional M

noncomputable def jointProfileForget {z m d : ℕ} (P : JointProfileSpace z m d) : ProfileSpace z m d :=
  ⟨P.1,P.2.1,P.2.2.1,P.2.2.2.1,P.2.2.2.2.val⟩

private noncomputable def jointBound {z m d : ℕ} (N : ℕ) (P : JointProfileSpace z m d) :=
  let M := P.2.2.1
  if Valid M N z ∧ P.1.val≤8*N ∧ P.2.1.val≤8*N then
    Real.sqrt (∏u,recoveredGroupSquare d m N (rowCount M u) (colCount M u)) else 0

/-- Summing the jointly supported fourth-trace profiles above the fixed
deficit threshold requires only a sixth-root word volume. -/
theorem large_deficit_profile_sum {d m N z : ℕ} (hd : 1≤ d) (hn : 1≤ N) (hz : 7≤ z)
    (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hbig : ((2:ℝ)^520)^48≤ d) :
    16*16^(12*z+36)*(∑ P : JointProfileSpace z m d,jointBound N P) ≤
      (2*(2:ℝ)^520)^104*(d:ℝ)⁻¹*(1/2:ℝ)^z := by
  let g := (2*(2:ℝ)^520)^104*(d:ℝ)⁻¹*(1/2:ℝ)^z
  have hg : 0≤ g := by dsimp only [g];positivity
  change _≤ g
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hg
  intro r
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hg
  intro c
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hg
  intro M
  apply sum_bound _ _ (by positivity) hg
  intro pl
  dsimp only [jointBound]
  split
  next hv =>
    obtain ⟨hv,hsr,hsc⟩ := hv
    let R := rowCount M
    let C := colCount M
    have hp := joint_profile_budget R C hd hn hm hm'
      (fun u => (Nat.mul_le_mul_left 2 (hv.rows u)).trans hR) (fun u => (Nat.mul_le_mul_left 2 (hv.cols u)).trans hC)
      hv.surplus hv.incidences hv.pins hsr hsc
    apply le_trans _ (absorb_joint_profile hz hbig hn hvol hp)
    have hpin : (Fintype.card ((Fin r.val ↪ Fin m) × (Fin c.val ↪ Fin d)):ℝ)≤(m:ℝ)^r.val*d^c.val := by
      exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using pinPlacement_card r.val c.val m d)
    have htab : (Fintype.card (SharedExceptional M):ℝ) ≤
        (min ((1+r.val*6561)^(∑u,C u)) ((1+c.val*6561)^(2*∑u,R u)):ℕ) := by
      have num := shared_exceptional_card M
      rw [←number_sum,←number_sum] at num
      exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using num)
    have hmem : (Fintype.card (PinMembership r.val c.val):ℝ)=256^(r.val+c.val) := by
      exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using pinMembership_card r.val c.val)
    simp only [Fintype.card_fin,Fintype.card_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,hmem]
    simp only [Fintype.card_prod,Nat.cast_mul] at hpin
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul hpin htab (Nat.cast_nonneg _) (by positivity)) (by positivity)) (Real.sqrt_nonneg _)) _
    dsimp only [R,C]
    apply le_of_eq
    push_cast
    ring
  next => simpa only [mul_zero] using hg

/-- Actual source or tail volume of an oriented fourth-trace word. -/
noncomputable def nativeGroupCost {f : DerivationTree →₀ ℝ} {n : ℕ} (flip : Fin 4 → Bool)
    (w : Fin (4*(n+2)) → f.support) (u : ProfileGroup) :=
  if u.2 then (unflattenOriented flip w u.1 0).val.cost
  else ∑i : Fin (n+1),(unflattenOriented flip w u.1 i.succ).val.cost

theorem native_group_cost_observable {f : DerivationTree →₀ ℝ} {n d m : ℕ} {C flip : Fin 4 → Bool}
    (l : HorizontalLabeledSector (n:=n) f C flip d m) (u : ProfileGroup) :
    rowVolume (recoveredSectorTables l u)=nativeGroupCost flip l.1 u := by
  have one {j : ℕ} (hj : 0< j) (w : HorizontalLabeledWord f j d m) :
      rowVolume (labeledWordTable hj w)=∑i,(w.1 i).val.cost := by
    have g := TerminalChain.word_fourier_geometry hj w.1
    exact (placed_row_volume (wordShape w.1) g.1 g.2.1 w.2).trans g.2.2.2.1
  unfold recoveredSectorTables nativeGroupCost
  split_ifs
  · rw [one]
    simp [labeledSectorGroups]
  · exact one _ _

/-- Absolute labeled mass at a fixed high deficit inside the physical
word-volume window. It includes all centering choices and Wick prices. -/
theorem large_native_profile_stratum {d m n N z : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hz : 7≤ z) (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hbig : ((2:ℝ)^520)^48≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1)
    (C : Fin 4 → Bool) :
    16*(∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if (∀u,2*nativeGroupCost (alternatingFlip 2) l.1 u+1≤ N) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l then
      nativeSectorMass l else 0) ≤ (2*(2:ℝ)^520)^104*(d:ℝ)⁻¹*(1/2:ℝ)^z := by
  let L := HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m
  let V (F : ProfileGroup → FourierIndex d m) := ∀u,2*rowVolume (F u)+1≤ N
  let good (l : L) := V (recoveredSectorTables l) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l
  let cover (P : JointProfileSpace z m d) (l : L) := ProfileFits N (jointProfileForget P) (recoveredSectorTables l) ∧
    V (recoveredSectorTables l) ∧ P.1.val≤8*N ∧ P.2.1.val≤8*N
  have hc (l : L) (hl : good l) : ∃P,cover P l := by
    obtain ⟨hw,he,hLive⟩ := hl
    obtain ⟨W,hW⟩ := hLive.witness
    have hdef := collisionFourthTerm_deficit hd C ⟨l.1,l.2.val.pattern,W⟩ hW
    change 2≤ dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern at hdef
    obtain ⟨⟨r,c,M,pl,T⟩,hfits,hT,hr,hc⟩ := native_sector_joint_profile_cover l W z (by unfold nativeSectorDeficit at he;omega) hw
    exact ⟨⟨r,c,M,pl,T,hT⟩,hfits,hw,hr,hc⟩
  have factor :
      (∑l : L,if (∀u,2*nativeGroupCost (alternatingFlip 2) l.1 u+1≤ N) ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l then nativeSectorMass l else 0) =
      16^(12*z+36)*∑l : L,@ite ℝ (good l) (Classical.propDecidable _) (sectorWeight l) 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have eq : (∀u,2*nativeGroupCost (alternatingFlip 2) l.1 u+1≤ N) ↔ V (recoveredSectorTables l) := by
      simp only [V,native_group_cost_observable]
    by_cases h : good l
    · rw [ite_eq_left ⟨eq.mpr h.1,h.2⟩,ite_eq_left h]
      simp only [nativeSectorMass,h.2.1,sectorWeight]
    · rw [ite_eq_right (fun hh => h ⟨eq.mp hh.1,hh.2⟩),ite_eq_right h,mul_zero]
  rw [factor,←mul_assoc]
  apply le_trans _ (large_deficit_profile_sum hd hn hz hm hm' hR hC hvol hbig)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_cover good cover sectorWeight sectorWeight_nonneg hc).trans
  apply Finset.sum_le_sum
  rintro ⟨r,c,M,⟨rs,cs⟩,T⟩ _
  let P : ProfileSpace z m d := ⟨r,c,M,⟨rs,cs⟩,T.val⟩
  apply (sector_mass_by_tables f C (alternatingFlip 2) (fun F => ProfileFits N P F ∧ V F ∧ r.val≤8*N ∧ c.val≤8*N)).trans
  by_cases hok : Valid M N z ∧ r.val≤8*N ∧ c.val≤8*N
  · unfold jointBound
    rw [ite_eq_left hok]
    apply le_trans _ (fixed_profile_row_volume_bound (n:=n) (N:=N) hd hγ hcal f hf hv M rs cs T.val)
    unfold profileMass
    apply le_of_eq
    apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    intro F _
    dsimp only [ProfileFits,P]
    simp only [hok.1,true_and,hok.2.1,hok.2.2,and_true]
    by_cases hV : V F
    · have eq (u) : (if 2*rowVolume (F u)+1≤ N then eightKernel f n u (F u) else 0)=eightKernel f n u (F u) :=
        ite_eq_left (hV u)
      simp only [hV,and_true,eq]
    · simp only [hV,and_false,ite_false]
      obtain ⟨u,hu⟩ := not_forall.mp hV
      have zero := Finset.prod_eq_zero (f:=fun v : ProfileGroup => if 2*rowVolume (F v)+1≤ N then eightKernel f n v (F v) else 0) (Finset.mem_univ u) (ite_eq_right hu :
        (if 2*rowVolume (F u)+1≤ N then eightKernel f n u (F u) else 0)=0)
      split <;> first | exact zero.symm | rfl
  · have null (F) : ¬(ProfileFits N P F ∧ V F ∧ r.val≤8*N ∧ c.val≤8*N) :=
      fun h => hok ⟨h.1.1,h.2.2⟩
    simp [jointBound,hok,null]

end EllipsoidFitting.Graph.HorizontalPins

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion ActualMixedCollision HorizontalChainMoments EllipsoidFitting.Graph.HorizontalJoin HorizontalPins
open private PatternLive rawPattern NativePatternLive.sector raw_fiber_sum labeled_raw_le from graph.polynomial.horizontal.native_moment
variable {n d m : ℕ} {f : DerivationTree →₀ ℝ}
noncomputable local instance nativeHighDeficitWickFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private theorem collision_fourth_word_bins (hd : 0< d) (C : Fin 4 → Bool) (P : (Fin (4*(n+2)) → f.support) → ℕ → Prop) :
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

/-- With an actual complete-word volume below the sixth root of dimension,
the absolute fourth-trace contribution from every original diagram of
deficit at least seven is bounded by a fixed inverse-dimension multiple. -/
theorem native_high_deficit_fourth {d m n N : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hbig : ((2:ℝ)^520)^48≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1) :
    (∑ C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(n+2)),
      if (∀u,2*nativeGroupCost (alternatingFlip 2) X.1 u+1≤ N) ∧ 7≤(dimensionDeficit X.trees X.pattern).toNat
      then |collisionFourthTerm d m C X| else 0) ≤ 2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹) := by
  let I := SupportedOriginalWickInput f (4*(n+2))
  let D (X : I) := (dimensionDeficit X.trees X.pattern).toNat
  let V (w : Fin (4*(n+2)) → f.support) := ∀u,2*nativeGroupCost (alternatingFlip 2) w u+1≤ N
  let Z := (Finset.univ.image D).filter (7≤·)
  let A := (2*(2:ℝ)^520)^104*(d:ℝ)⁻¹
  have hp (C : Fin 4 → Bool) :
      16*(∑X : I,if V X.1 ∧ 7≤ D X then |collisionFourthTerm d m C X| else 0) ≤2*A := by
    let part z := ∑X : I,@ite ℝ (V X.1 ∧ D X=z) (Classical.propDecidable _) |collisionFourthTerm d m C X| 0
    have sum : (∑z∈Z,part z)=∑X : I,if V X.1 ∧ 7≤ D X then |collisionFourthTerm d m C X| else 0 := by
      unfold part
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X _
      by_cases h : V X.1
      · have he : D X∈Z ↔ 7≤ D X := by simp [Z,Finset.mem_image_of_mem D (Finset.mem_univ X)]
        simp only [h,true_and]
        by_cases hz : 7≤ D X <;> simp [he,hz]
      · simp [h]
    rw [←sum,Finset.mul_sum]
    have hper {z} (hz : z∈Z) : 16*part z≤ A*(1/2:ℝ)^z := by
      have bound := large_native_profile_stratum (n:=n) hd hn (Finset.mem_filter.mp hz).2 hm hm' hR hC hvol hbig hγ hcal f hf hv C
      have raw := collision_fourth_word_bins (n:=n) (f:=f) (m:=m) hd C (fun w k => V w ∧ k=z)
      have raw' : part z≤∑l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
          if V l.1 ∧ nativeSectorDeficit l=z ∧ NativeSectorLive l then nativeSectorMass l else 0 := by
        apply raw.trans_eq
        apply Finset.sum_congr rfl
        intro l _
        split_ifs <;> first | rfl | tauto
      exact (mul_le_mul_of_nonneg_left raw' (by norm_num : (0:ℝ)≤16)).trans bound
    apply (Finset.sum_le_sum (fun z hz => hper hz)).trans
    rw [←Finset.mul_sum]
    have geo := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).sum_le_tsum Z (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)] at geo
    norm_num at geo
    apply (mul_le_mul_of_nonneg_left geo (by dsimp [A];positivity)).trans_eq
    ring
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => hp C)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card (Fin 4 → Bool)=16 by simp] at h
  change _≤2*A
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<16)).mp (by simpa only [Nat.cast_ofNat] using h)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
