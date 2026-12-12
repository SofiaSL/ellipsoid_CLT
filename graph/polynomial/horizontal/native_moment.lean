import graph.polynomial.horizontal.chain_factorials
import graph.polynomial.horizontal.group_degrees
import graph.polynomial.horizontal.native_support
import graph.polynomial.horizontal.profile_asymptotics
import graph.polynomial.horizontal.profile

/-!
# Native moment

This module collects the following parts, each in its own section:

- `table_sum`: Expanding the quotient-labeled source and tail tables in physical coordinates
- `labeled_tables`: The recovered sector tables agree with the quotient-labeled native tables
- `native_cover`: Covering every nonzero labeled horizontal sector by its physical pin profile
- `native_moment`: Absolute native collision moment on physically labeled sectors
-/

/-! ## `table_sum` -/

section

/-! # Expanding the quotient-labeled source and tail tables in physical coordinates -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical BipartiteShape HorizontalChainMoments
variable {n d m : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
variable {p : TraceOverlapPattern (Shapes ts)}

private theorem chainTableDegree_sum (flip : Fin 4 → Bool) (u : Fin 4 × Bool) (q : OverlapCoordinate p) :
    chainTableDegree flip q u = ∑ a : OverlapIncidence (Shapes ts),
      if horizontalChainGroup flip a.1=u then overlapCoordinateDegree p q a else 0 := by
  change Nat.card {a : CoordinateSlots p q.1 q.2 // horizontalChainGroup flip a.1.1=u} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hg : horizontalChainGroup flip a.1=u <;> simp [hg]

/-- A quotient-labeled table counts exactly the physical degrees of the
chronological original factors that belong to its selected group. -/
theorem labeledChainTable_eq_factor_sum (flip : Fin 4 → Bool) (u : Fin 4 × Bool)
    (rows : Quotient p.square ↪ Fin m) (cols : Quotient p.circle ↪ Fin d) (z : Fin m × Fin d) :
    labeledChainTable flip u rows cols z = ∑ a : Fin (4*(n+2)),
      if horizontalChainGroup flip a = u then
        cellDegree (Shapes ts a) ((p.ofClassLabels rows cols).originalFactorLabels a) z else 0 := by
  let τ := Shapes ts
  let X (q : OverlapCoordinate p) := (rows q.1,cols q.2)
  let A := OverlapIncidence τ
  let v (a : A) := τ a.1 |>.index a.2.1 a.2.2
  let H (q : OverlapCoordinate p) (a : A) :=
    if X q=z ∧ horizontalChainGroup flip a.1=u ∧ overlapCoordinateOf p a=q then v a else 0
  calc
    _ = ∑ q : OverlapCoordinate p, ∑ a : A, H q a := by
      apply Finset.sum_congr rfl
      intro q _
      change (if X q=z then chainTableDegree flip q u else 0) = _
      rw [chainTableDegree_sum]
      by_cases hz : X q=z
      · rw [ite_eq_left hz]
        apply Finset.sum_congr rfl
        intro a _
        by_cases hg : horizontalChainGroup flip a.1=u <;>
          simp [H,hz,hg,overlapCoordinateDegree,v,τ]
      · simp [H,hz]
    _ = ∑ a : A, ∑ q, H q a := Finset.sum_comm
    _ = ∑ a : A, if horizontalChainGroup flip a.1=u ∧ X (overlapCoordinateOf p a)=z then v a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (overlapCoordinateOf p a)]
      · simp [H,and_comm]
      · intro q _ hq
        simp [H,Ne.symm hq]
      · simp
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type]
      by_cases hg : horizontalChainGroup flip a=u
      · simp only [hg,true_and,ite_true]
        rfl
      · simp [hg]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `labeled_tables` -/

section

/-! # The recovered sector tables agree with the quotient-labeled native tables -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision
variable {n d m : ℕ} {f : DerivationTree →₀ ℝ} {centered flip : Fin 4 → Bool}

/-- Recover a real sector input from its tree word, pattern and two injections of classes. -/
noncomputable def sectorFromClassLabels (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (CorePhysical.Shapes (fun a => (w a).val))}
    (h : recoveredPatternSector (fun a => (w a).val) centered flip p)
    (rows : Quotient p.square ↪ Fin m) (cols : Quotient p.circle ↪ Fin d) :
    HorizontalLabeledSector (n:=n) f centered flip d m :=
  ⟨w,p.ofClassLabels rows cols,by simpa only [TraceOverlapPattern.ofClassLabels_pattern] using h⟩

/-- The independent kernel's actual placed index is the physical table
constructed from quotient classes, on every group and coordinate. -/
theorem recoveredSectorTables_eq_physical (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (CorePhysical.Shapes (fun a => (w a).val))}
    (h : recoveredPatternSector (fun a => (w a).val) centered flip p)
    (rows : Quotient p.square ↪ Fin m) (cols : Quotient p.circle ↪ Fin d) :
    recoveredSectorTables (sectorFromClassLabels w h rows cols) = fun u => physicalTable h u rows cols := by
  funext u r c
  apply Fin.ext
  exact (recoveredSectorTables_factor_sum (sectorFromClassLabels w h rows cols) u (r,c)).trans
    (labeledChainTable_eq_factor_sum flip u rows cols (r,c)).symm

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `native_cover` -/

section

/-! # Covering every nonzero labeled horizontal sector by its physical pin profile -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision CorePhysical HorizontalPins
variable {n m d N S : ℕ} {f : DerivationTree →₀ ℝ} {centered flip : Fin 4 → Bool}

private theorem counts_of_range {x y k : ℕ} (a : Fin x ↪ Fin k) (b : Fin y ↪ Fin k)
    (h : ∀ i, a i ∈ Set.range b) : x≤ y := by
  choose g hg using h
  have he : Function.Injective g := fun i j hh => a.injective ((hg i).symm.trans ((congrArg b hh).trans (hg j)))
  simpa using Fintype.card_le_of_injective g he

private theorem labeledWord_pin_counts {j a b : ℕ} (hj : 0< j)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (w : HorizontalLabeledWord f j d m)
    (hs : ∀ t∈f.support, t.cost ≤ S) (h : UsesPins P Q (labeledWordTable hj w)) :
    a≤ j*S ∧ b≤2*(j*S)+1 := by
  let τ := wordShape w.1
  have ht := TerminalChain.word_fourier_geometry hj w.1
  have hrow : a ≤ τ.squares := counts_of_range P w.2.1 (by
    intro i
    obtain ⟨k,hk⟩ := h.1 i
    by_contra hn
    exact hk (τ.placedIndex_eq_zero_of_not_mem_squareRange ht.1 w.2.1 w.2.2 hn k))
  have hcol : b ≤ τ.circles := counts_of_range Q w.2.2 (by
    intro i
    obtain ⟨k,hk⟩ := h.2 i
    by_contra hn
    exact hk (τ.placedIndex_eq_zero_of_not_mem_circleRange ht.1 w.2.1 w.2.2 k hn))
  have hsize : (∑ i, (w.1 i).val.cost) ≤ j*S :=
    (Finset.sum_le_sum (fun i _ => hs _ (w.1 i).property)).trans_eq (by simp)
  exact ⟨hrow.trans (ht.2.2.2.1.trans_le hsize),hcol.trans (ht.2.2.2.2.trans_le (by omega))⟩

private theorem recovered_pin_counts (l : HorizontalLabeledSector (n:=n) f centered flip d m)
    (u : HorizontalGroup) {a b : ℕ} (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1≤ N)
    (hu : UsesPins P Q (recoveredSectorTables l u)) : a≤ N ∧ b≤ N := by
  unfold recoveredSectorTables at hu
  split at hu
  · obtain ⟨hr,hc⟩ := labeledWord_pin_counts _ P Q _ hs hu
    have : S ≤ (n+1)*S := by simpa using Nat.mul_le_mul_right S (show 1≤ n+1 by omega)
    simp only [one_mul] at hr hc
    omega
  · obtain ⟨hr,hc⟩ := labeledWord_pin_counts _ P Q _ hs hu
    change a ≤ (n+1)*S at hr
    change b ≤ 2*((n+1)*S)+1 at hc
    omega

private theorem native_placed_exceptional {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)}
    (h : recoveredPatternSector ts centered flip p) (W : OverlapWickWitness p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    let M := nativePinMembership (p:=p) flip
    let rows := nativeRowPlacement flip rs
    let cols := nativeColPlacement flip cs
    ∃ T : ExceptionalTables M, M.placeTables rows cols T=nativeExceptionalTable h rs cs := by
  intro M rows cols
  let RG := nativeRowGroups (p:=p) flip
  let CG := nativeColGroups (p:=p) flip
  let T := nativeExceptionalTables h M (numberedClasses RG) (numberedClasses CG)
  have entry (u) (i : M.Rows u) (j : M.Cols u) :
      nativeExceptionalTable h rs cs u (rows i.val) (cols j.val) = (T u j).val i := by
    have hr := (numberedClasses_range RG _).mp ⟨i.val,rfl⟩
    have hc := (numberedClasses_range CG _).mp ⟨j.val,rfl⟩
    change nativeExceptionalTable h rs cs u (rs (numberedClasses RG i.val)) (cs (numberedClasses CG j.val))=_
    unfold nativeExceptionalTable
    split
    · exact Fin.ext (physicalTable_on h u rs cs _ _)
    next hn =>
      exact False.elim (hn ⟨by rw [physicalRowGroups_on]; exact hr,by rw [physicalColGroups_on]; exact hc⟩)
  apply M.exists_placeTables rows cols
  · intro u j
    simp_rw [entry]
    exact (T u j).property
  · intro u x y hn
    have hsplit := native_isSplit_full h W rs cs u
    have hr : x ∈ nativeRowPins flip rs u := by by_contra hh; exact hn (hsplit.exceptional x y (Or.inl hh))
    have hc : y ∈ nativeColPins flip cs u := by by_contra hh; exact hn (hsplit.exceptional x y (Or.inr hh))
    rw [←nativePinMembership_rows_map] at hr
    rw [←nativePinMembership_cols_map] at hc
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hr
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hc
    exact ⟨⟨(Fintype.equivFin (M.Rows u)).symm i,hi⟩,⟨(Fintype.equivFin (M.Cols u)).symm j,hj⟩⟩

/-- The class-labeled table tuple of a nonzero Wick overlap lies in the
counted profile space at its actual deficit. -/
theorem native_class_profile_cover (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (Shapes (fun a => (w a).val))}
    (h : recoveredPatternSector (fun a => (w a).val) centered flip p) (W : OverlapWickWitness p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d)
    (z : ℕ) (hz : dimensionDeficit (fun a => (w a).val) p=z)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1≤ N) :
    ∃ P : ProfileSpace z m d, ProfileFits N P (fun u => physicalTable h u rs cs) := by
  let M := nativePinMembership (p:=p) flip
  let rows := nativeRowPlacement flip rs
  let cols := nativeColPlacement flip cs
  let r := (tripleGroupClasses (nativeRowGroups (p:=p) flip)).card
  let c := (tripleGroupClasses (nativeColGroups (p:=p) flip)).card
  obtain ⟨hsur,hinc,hcount⟩ := native_inventory_bounds h W z hz
  change r+c ≤ _ at hcount
  obtain ⟨X,hX⟩ := native_inventory_fits h W rs cs
  obtain ⟨T,hT⟩ := native_placed_exceptional h W rs cs
  let P : ProfileSpace z m d := ⟨⟨r,by omega⟩,⟨c,by omega⟩,M,⟨rows,cols⟩,T⟩
  have hsmall (u) : rowCount M u≤ N ∧ colCount M u≤ N := by
    apply recovered_pin_counts (sectorFromClassLabels w h rs cs) u (M.rowPin rows u) (M.colPin cols u) hs hN
    rw [recoveredSectorTables_eq_physical]
    exact (hX u).1
  refine ⟨P,⟨fun u => (hsmall u).1,fun u => (hsmall u).2,hsur,hinc,hcount⟩,X,?_⟩
  change ∀ u, Fits _ _ (M.placeTables rows cols T) _ _ _ _
  rw [hT]
  exact hX

/-- An actual supported labeled horizontal sector, in either orientation and
at every nonnegative deficit, admits the finite counted exceptional profile. -/
theorem native_sector_profile_cover (l : HorizontalLabeledSector (n:=n) f centered flip d m)
    (W : OverlapWickWitness l.2.val.pattern) (z : ℕ)
    (hz : dimensionDeficit (fun a => (l.1 a).val) l.2.val.pattern=z)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1≤ N) :
    ∃ P : ProfileSpace z m d, ProfileFits N P (recoveredSectorTables l) := by
  obtain ⟨w,⟨L,h⟩⟩ := l
  obtain ⟨⟨p,rs,cs⟩,hl⟩ := (traceClassLabelingEquiv _ d m).surjective L
  change p.ofClassLabels rs cs=L at hl
  subst L
  change recoveredPatternSector _ centered flip (p.ofClassLabels rs cs).pattern at h
  change OverlapWickWitness (p.ofClassLabels rs cs).pattern at W
  change dimensionDeficit _ (p.ofClassLabels rs cs).pattern=_ at hz
  rw [TraceOverlapPattern.ofClassLabels_pattern] at h W hz
  have he := native_class_profile_cover w h W rs cs z hz hs hN
  rwa [←recoveredSectorTables_eq_physical w h rs cs] at he

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `native_moment` -/

section

/-! # Absolute native collision moment on physically labeled sectors -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion ActualMixedCollision HorizontalChainMoments
  _root_.EllipsoidFitting.Graph.HorizontalJoin
variable {n d m : ℕ} {f : DerivationTree →₀ ℝ} {C : Fin 4 → Bool}

private noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private def PatternLive (d m : ℕ) (C : Fin 4 → Bool) (w : Fin (4*(n+2)) → f.support)
    (p : TraceOverlapPattern (Shapes (fun a => (w a).val))) :=
  ∃ W : OverlapWickWitness p, collisionFourthTerm d m C ⟨w,p,W⟩ ≠ 0

/-- There is an actual Wick term surviving the sector and its centering exclusion. -/
def NativeSectorLive (z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m) : Prop :=
  PatternLive d m C z.1 z.2.val.pattern

theorem NativeSectorLive.witness {z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m}
    (h : NativeSectorLive z) : ∃ W : OverlapWickWitness z.2.val.pattern,
      collisionFourthTerm d m C ⟨z.1,z.2.val.pattern,W⟩ ≠ 0 := h

/-- Native dimension deficit on an actual labeling. -/
noncomputable def nativeSectorDeficit (z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m) :=
  (dimensionDeficit (fun i => (z.1 i).val) z.2.val.pattern).toNat

theorem NativeSectorLive.deficit {z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m}
    (hd : 0< d) (h : NativeSectorLive z) : 2 ≤ nativeSectorDeficit z := by
  obtain ⟨W,hw⟩ := h.witness
  have hD := collisionFourthTerm_deficit hd C ⟨z.1,z.2.val.pattern,W⟩ hw
  change 2 ≤ dimensionDeficit (fun i => (z.1 i).val) z.2.val.pattern at hD
  unfold nativeSectorDeficit
  omega

/-- The normalized eight-table weight that pays for all original Wick pairings. -/
noncomputable def nativeSectorMass (z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m) : ℝ :=
  16^(12*nativeSectorDeficit z+36) *
    ((∏ i, |f (z.1 i).val|) * ∏ u, Real.sqrt (fourierWeight (recoveredSectorTables z u)))

private noncomputable def rawPattern (d : ℕ) (w : Fin (4*(n+2)) → f.support)
    (p : TraceOverlapPattern (Shapes (fun a => (w a).val))) : ℝ :=
  (∏ i, |f (w i).val|) * ((d:ℝ)⁻¹^(2*∑ i,(w i).val.cost)) * (overlapContractionCount p : ℝ)

private theorem NativePatternLive.sector {w : Fin (4*(n+2)) → f.support}
    {p : TraceOverlapPattern (Shapes (fun a => (w a).val))}
    (h : PatternLive d m C w p) : recoveredPatternSector (fun a => (w a).val) C (alternatingFlip 2) p := by
  obtain ⟨W,hw⟩ := h
  dsimp only [collisionFourthTerm] at hw
  split_ifs at hw with hs
  · exact hs.1
  · exact (hw rfl).elim

private theorem representatives_raw_le (hd : 0< d) (w : Fin (4*(n+2)) → f.support)
    {p : TraceOverlapPattern (Shapes (fun a => (w a).val))} (h : PatternLive d m C w p)
    (rs : Quotient p.square ↪ Fin m) (cs : Quotient p.circle ↪ Fin d) :
    rawPattern d w p ≤ nativeSectorMass (sectorFromClassLabels w (NativePatternLive.sector h) rs cs) := by
  let hs := NativePatternLive.sector h
  let z := sectorFromClassLabels w hs rs cs
  obtain ⟨W,hw⟩ := h
  let zD := (dimensionDeficit (fun a => (w a).val) p).toNat
  let a := ∏ i, |f (w i).val|
  let scale := (d:ℝ)⁻¹^(2*∑ i,(w i).val.cost)
  let norm := ∏ u, Real.sqrt (∏ x : Fin m × Fin d, ((labeledChainTable (alternatingFlip 2) u rs cs x).factorial:ℝ))
  have hW : (overlapContractionCount p:ℝ) ≤ 16^(12*zD+36)*norm :=
    collisionFourthTerm_labeled_wick_bound hd C ⟨w,p,W⟩ hw rs cs
  have hscale : scale*norm = ∏ u, Real.sqrt (fourierWeight (recoveredSectorTables z u)) := by
    rw [recoveredSectorTables_eq_physical]
    exact physicalTable_half_norm hs rs cs
  have hz : nativeSectorDeficit z=zD := by
    change (dimensionDeficit _ (p.ofClassLabels rs cs).pattern).toNat=_
    rw [TraceOverlapPattern.ofClassLabels_pattern]
  change a*scale*_ ≤ 16^(12*nativeSectorDeficit z+36)*(a*_)
  rw [hz,←hscale]
  calc
    _ ≤ a*scale*(16^(12*zD+36)*norm) := mul_le_mul_of_nonneg_left hW (by dsimp only [a,scale]; positivity)
    _ = _ := by ring

private theorem labeled_raw_le (hd : 0< d) (z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m)
    (h : NativeSectorLive z) : rawPattern d z.1 z.2.val.pattern ≤ nativeSectorMass z := by
  obtain ⟨w,⟨l,hs⟩⟩ := z
  obtain ⟨⟨p,rs,cs⟩,he⟩ := (traceClassLabelingEquiv _ d m).surjective l
  change p.ofClassLabels rs cs=l at he
  subst l
  change PatternLive d m C w (p.ofClassLabels rs cs).pattern at h
  rw [TraceOverlapPattern.ofClassLabels_pattern] at h
  change rawPattern d w (p.ofClassLabels rs cs).pattern ≤ _
  rw [TraceOverlapPattern.ofClassLabels_pattern]
  exact representatives_raw_le hd w h rs cs

private theorem raw_fiber_sum (w : Fin (4*(n+2)) → f.support)
    (p : TraceOverlapPattern (Shapes (fun a => (w a).val))) (P : ℕ → Prop) :
    (∑ W : OverlapWickWitness p, if P (dimensionDeficit (fun a => (w a).val) p).toNat then
      |collisionFourthTerm d m C ⟨w,p,W⟩| else 0) ≤
      (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
      (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
      (if P (dimensionDeficit (fun a => (w a).val) p).toNat ∧ PatternLive d m C w p then rawPattern d w p else 0) := by
  by_cases hz : P (dimensionDeficit (fun a => (w a).val) p).toNat
  · by_cases hw : PatternLive d m C w p
    · simp only [hz,hw,ite_true,and_self]
      let A := (∏ i, |f (w i).val|) * actualWickLabelFactor (fun a => (w a).val) d m p
      have hA (W : OverlapWickWitness p) : |collisionFourthTerm d m C ⟨w,p,W⟩| ≤ A := collisionFourthTerm_abs_le f C _
      calc
        _ ≤ ∑ _W : OverlapWickWitness p, A := Finset.sum_le_sum (fun W _ => hA W)
        _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,overlapWickWitness_card]
          dsimp only [A,actualWickLabelFactor,rawPattern]
          ring
    · change ¬ ∃ W : OverlapWickWitness p, collisionFourthTerm d m C ⟨w,p,W⟩ ≠ 0 at hw
      push Not at hw
      simp [hz,PatternLive,hw]
  · simp [hz]

/-- Each original Wick term in any selected family of overlap patterns is paid by a physical
sector labeling. This includes patterns whose class-label fibers are empty. -/
theorem collisionFourthTerm_pattern_sum_abs_le_native_sector (hd : 0< d) (C : Fin 4 → Bool)
    (P : (w : Fin (4*(n+2)) → f.support) → TraceOverlapPattern (Shapes (fun a => (w a).val)) → Prop) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if P X.1 X.pattern then |collisionFourthTerm d m C X| else 0) ≤
    ∑ z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if P z.1 z.2.val.pattern ∧ NativeSectorLive z then nativeSectorMass z else 0 := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro w _
  let ts := fun a => (w a).val
  let B (p : TraceOverlapPattern (Shapes ts)) :=
    if P w p ∧ PatternLive d m C w p then rawPattern d w p else 0
  let S := fun l : TraceOccurrenceLabeling (Shapes ts) d m => recoveredPatternSector ts C (alternatingFlip 2) l.pattern
  calc
    _ ≤ ∑ p : TraceOverlapPattern (Shapes ts), (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * B p := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_le_sum (fun p _ => raw_fiber_sum w p (fun _ => P w p))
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
      change (if P z.1 z.2.val.pattern ∧ NativeSectorLive z then rawPattern d w l.val.pattern else 0) ≤
        if P z.1 z.2.val.pattern ∧ NativeSectorLive z then nativeSectorMass z else 0
      split_ifs with h
      · exact labeled_raw_le hd z h.2
      · exact le_rfl

/-- Each original Wick term in any deficit stratum is paid by a physical
sector labeling. This includes patterns whose class-label fibers are empty. -/
theorem collisionFourthTerm_sum_abs_le_native_sector (hd : 0< d) (C : Fin 4 → Bool) (P : ℕ → Prop) :
    (∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if P (dimensionDeficit X.trees X.pattern).toNat then |collisionFourthTerm d m C X| else 0) ≤
    ∑ z : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
      if P (nativeSectorDeficit z) ∧ NativeSectorLive z then nativeSectorMass z else 0 :=
  collisionFourthTerm_pattern_sum_abs_le_native_sector hd C (fun w p => P (dimensionDeficit (fun a => (w a).val) p).toNat)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
