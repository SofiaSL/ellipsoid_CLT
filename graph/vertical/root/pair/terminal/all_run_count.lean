import graph.vertical.root.pair.terminal.mask_envelope
import graph.vertical.root.pair.terminal.profile_sum

/-!
# All run count

This module collects the following parts, each in its own section:

- `row_packet_bound`: Row orientation packets spend distinct genuine generated row classes. The actual residual no-singleton theorem applies to every physical row, including protected source rows and the anchored terminal 
- `sharp_count`: Finite actual mask/profile and bounded-length sums close the original geometric terminal count. Oriented labels were normalized once; no collision-modified raw network or cardinality oracle is introdu
- `all_run_count`: The actual complete label map bounds the number of geometric run pairs. Layers beyond the original budget are empty, so summing the actual finite N domain costs one exponential, with no address power.
-/

/-! ## `row_packet_bound` -/

section

/-! Row orientation packets spend distinct genuine generated row classes.
The actual residual no-singleton theorem applies to every physical row,
including protected source rows and the anchored terminal rows. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent
open MatchingFiber
variable {X R : Type} [Fintype X] [Fintype R]
noncomputable local instance orientationQuotientFintype (s : Setoid R) : Fintype (Quotient s):=
  Fintype.ofFinite _

private theorem sum_map_one_eq_length {A : Type} (p : List A) :
    (p.map (fun _=>(1 : ℕ))).sum=p.length := by
  induction p with
  | nil=>rfl
  | cons a p ih=>simp only [List.map_cons,List.sum_cons,List.length_cons,ih];omega

theorem wholeRun_row_count_le_classes (D : Data X R) (hD : Covered D)
    (P : Wick.Pairing (id : X→ X)) :
    (rowControls (wholeRun D hD P)).length ≤ Nat.card (Quotient (imageSetoid P D.row)) := by
  have hm:=encode_row_measure_le D hD (Fintype.card X) P (anchoredState D P).1
    (anchoredState_contains D P) (anchoredState_domain D P) (anchoredState_closed D P)
    (fun _=>1)
  rw [sum_map_one_eq_length] at hm
  have hs : rowPotential D P (fun _=>1) (anchoredState D P).1 ≤
      Fintype.card (Quotient (imageSetoid P D.row)) := by
    unfold rowPotential missingCost
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Finset.card_le_univ _
  exact hm.trans (hs.trans_eq (Nat.card_eq_fintype_card).symm)

theorem two_mul_wholeRun_row_count_le_physical (D : Data X R) (hD : Covered D)
    (P : Wick.Pairing (id : X→ X))
    (hr : ∀C : Quotient (imageSetoid P D.row),
      2≤(quotientPhysicalSupport (imageSetoid P D.row) C).card) :
    2*(rowControls (wholeRun D hD P)).length ≤ Fintype.card R := by
  have hc : 2*Nat.card (Quotient (imageSetoid P D.row)) ≤ Fintype.card R := by
    calc
      _=∑_C : Quotient (imageSetoid P D.row),(2 : ℕ) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
        omega
      _≤∑C : Quotient (imageSetoid P D.row),
        (quotientPhysicalSupport (imageSetoid P D.row) C).card :=
        Finset.sum_le_sum (fun C _=>hr C)
      _=Fintype.card R:=quotientPhysicalSupport_sum_card _
  exact (Nat.mul_le_mul_left 2 (wholeRun_row_count_le_classes D hD P)).trans hc
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
open RootPairTrace MatchingEdges MatchingFiber RootPairAngular
open RootPairTrace.MaskedAlternating.Profile
open MatchingEdges.AlternatingSlots.Canonical.WholeComponent
variable {q : ℕ}
variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ)

theorem layerRows_twice_le_physical (hq : 0< q) (P : RawLayerAt σ κ L h) :
    2*layerRows σ κ L hσ h hq P ≤
      Fintype.card (PhysicalRow (stemFamily σ (sourceProfile L)) (gramProfile L)) := by
  let D:=datum (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ)
    (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
    (layerSeed σ κ L hσ h P)
  let hd:=covered (stemFamily σ (sourceProfile L)) κ (gramProfile L)
    (stemFamilySourceGeometry σ (sourceProfile L) hσ)
    (layerSize σ κ L hσ h P) (layerAdded σ κ L hσ h P) (layerAnchor σ κ L hσ h P)
    (layerSeed σ κ L hσ h P) (by omega : 0<2*q)
  apply two_mul_wholeRun_row_count_le_physical D hd
    (rawSlotMatching (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (originalProfileRaw σ κ L hσ P.val))
  exact (layerPattern σ κ L hσ h P).rows

theorem originalRows_card (σ : Fin (2*q)→ FramedShape)
    (L : Fin (2*q)⊕Fin (2*q)→ℕ) :
    Fintype.card (PhysicalRow (stemFamily σ (sourceProfile L)) (gramProfile L))=
      (∑b : Fin (2*q),(σ b).squares)+(∑j,L j)+4*q := by
  have hr:=physicalRow_card_add_copies_eq_edges (stemFamily σ (sourceProfile L)) (gramProfile L)
  rw [originalProfile_edgeCount] at hr
  simp only [Fintype.card_fin,edgeCountAt,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hr
  rw [←Nat.card_eq_fintype_card]
  omega

theorem actualProfiles_row_twice_le (hL : (∑j,L j)≤ lengthBudget σ h) (hq : 0< q)
    (v : Index) (hv : v∈actualProfiles σ κ L hσ h hq) :
    2*v.rows ≤ 9*(∑b : Fin (2*q),(σ b).squares)+68*q+172*h := by
  obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hv
  have hr:=layerRows_twice_le_physical σ κ L hσ h hq P
  rw [originalRows_card] at hr
  dsimp only [actualIndex]
  dsimp only [lengthBudget] at hL
  omega
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end

/-! ## `sharp_count` -/

section

/-! Finite actual mask/profile and bounded-length sums close the
original geometric terminal count. Oriented labels were normalized once;
no collision-modified raw network or cardinality oracle is introduced. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
open MultiWalkSource.RawCleanUnitState
variable {q N : ℕ}
noncomputable local instance sharpBoundedLengthsFintype (b : ℕ) :
    Fintype (BoundedLengths (q:=q) b):=Fintype.ofFinite _
variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3)
  (L : Fin (2*q)⊕Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (h : ℕ)

theorem actualProfiles_card_le_two_pow (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q) :
    Nat.card (actualProfiles σ κ L hσ h hq) ≤ 2^(6*envelopeSize σ h) := by
  let V:=envelopeSize σ h
  have hs : V+1 ≤ 2^V := by have hi:=V.lt_two_pow_self;omega
  calc
    _ ≤ (V+1)^6:=actualProfiles_card_le_size_power σ κ L hσ h hL hq
    _ ≤ (2^V)^6:=Nat.pow_le_pow_left hs 6
    _ = _ := by rw [←pow_mul];congr 1;omega

theorem profileTerm_le_uniform (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q)
    (v : Index) (hv : v∈actualProfiles σ κ L hσ h hq) :
    (profileNumerator σ κ L hσ h v : ℝ)/(v.added.factorial : ℝ) ≤
      ((2^(16*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h) : ℕ) : ℝ) := by
  have hf : (1 : ℝ) ≤ (v.added.factorial : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos v.added))
  exact (profileTerm_le_div_factorial σ κ L hσ h hL hq v hv).trans
    (div_le_self (by positivity) hf)

theorem actualProfile_sum_le (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q) :
    (∑v : actualProfiles σ κ L hσ h hq,
      (profileNumerator σ κ L hσ h v.val : ℝ)/(v.val.added.factorial : ℝ)) ≤
      ((2^(22*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h) : ℕ) : ℝ) := by
  let V:=envelopeSize σ h
  let C:=(2^(16*V)*V^(3*q+292*h) : ℕ)
  have he : 2^(6*V)*C=2^(22*V)*V^(3*q+292*h) := by
    dsimp only [C]
    rw [←mul_assoc,←pow_add,show 6*V+16*V=22*V by omega]
  calc
    _ ≤ ∑v : actualProfiles σ κ L hσ h hq,(C : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      exact profileTerm_le_uniform σ κ L hσ h hL hq v.val v.property
    _ = (Nat.card (actualProfiles σ κ L hσ h hq) : ℝ)*(C : ℝ) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ (2^(6*V) : ℕ)*(C : ℝ) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast actualProfiles_card_le_two_pow σ κ L hσ h hL hq)
        (by positivity)
    _ = _ := by exact_mod_cast he

include hσ in
theorem rawLayer_card_le_sharp (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q) :
    (Nat.card (RawLayerAt σ κ L h) : ℝ) ≤
      ((2^(22*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h) : ℕ) : ℝ) :=
  (rawLayer_card_le_profile_sum σ κ L hσ h hq).trans (actualProfile_sum_le σ κ L hσ h hL hq)

include hσ in
theorem fixedTerminalLayer_normalized_card_le_sharp
    (hL : (∑j,L j) ≤ lengthBudget σ h) (hq : 0< q) :
    (Nat.card (FixedTerminalLayer σ κ L h (N:=N)) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ)) ≤
      ((2^(22*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h) : ℕ) : ℝ) :=
  (fixedTerminalLayer_normalized_card_le_profile_sum σ κ L h hσ hq).trans
    (actualProfile_sum_le σ κ L hσ h hL hq)

/- A complete actual geometric terminal is counted at ORIGINAL budget.
Every finite sum in the proof has an explicit injection or pointwise
majorant; there is no aggregate counting premise. -/
include hσ in
theorem terminalLayer_normalized_card_le_sharp (hq : 0< q) :
    (Nat.card (TerminalLayer σ κ h N) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ)) ≤
      ((2^(23*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h) : ℕ) : ℝ) := by
  let V:=envelopeSize σ h
  let C:=(2^(22*V)*V^(3*q+292*h) : ℕ)
  have hB : lengthBudget σ h+4*q ≤ V := by
    dsimp only [V,envelopeSize,slotBudget,lengthBudget]
    omega
  have hc : Nat.card (BoundedLengths (q:=q) (lengthBudget σ h)) ≤ 2^V :=
    (boundedLengths_card_le_two_pow (q:=q) (lengthBudget σ h)).trans
      (Nat.pow_le_pow_right (by omega) hB)
  have he : 2^V*C=2^(23*V)*V^(3*q+292*h) := by
    dsimp only [C]
    rw [←mul_assoc,←pow_add,show V+22*V=23*V by omega]
  calc
    _ ≤ ∑l : BoundedLengths (q:=q) (lengthBudget σ h),
        ∑v : actualProfiles σ κ l.val hσ h hq,
          (profileNumerator σ κ l.val hσ h v.val : ℝ)/(v.val.added.factorial : ℝ) :=
      terminalLayer_normalized_card_le_profile_sum σ κ h hσ hq
    _ ≤ ∑l : BoundedLengths (q:=q) (lengthBudget σ h),(C : ℝ) := by
      apply Finset.sum_le_sum
      intro l hl
      exact actualProfile_sum_le σ κ l.val hσ h l.property hq
    _ = (Nat.card (BoundedLengths (q:=q) (lengthBudget σ h)) : ℝ)*(C : ℝ) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ (2^V : ℕ)*(C : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by exact_mod_cast he

include hσ in
theorem terminalLayer_normalized_card_le_envelope (hq : 0< q) :
    (Nat.card (TerminalLayer σ κ h N) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ)) ≤
      ((2^(128*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h) : ℕ) : ℝ) := by
  apply (terminalLayer_normalized_card_le_sharp σ κ hσ h hq (N:=N)).trans
  exact_mod_cast Nat.mul_le_mul_right ((envelopeSize σ h)^(3*q+292*h))
    (Nat.pow_le_pow_right (by omega : 0<(2 : ℕ)) (by omega : 23*envelopeSize σ h ≤ 128*envelopeSize σ h))
theorem envelopeSize_eq_original : envelopeSize σ h=
    1+36*(∑b : Fin (2*q),(σ b).squares)+280*q+688*h := by
  unfold envelopeSize slotBudget lengthBudget
  ring

include hσ in
theorem terminalLayer_normalized_card_le_original_size (hq : 0< q) :
    (Nat.card (TerminalLayer σ κ h N) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ)) ≤
      ((2^(23*(1+36*(∑b : Fin (2*q),(σ b).squares)+280*q+688*h))*
        (1+36*(∑b : Fin (2*q),(σ b).squares)+280*q+688*h)^(3*q+292*h) : ℕ) : ℝ) := by
  simpa only [envelopeSize_eq_original] using
    terminalLayer_normalized_card_le_sharp σ κ hσ h hq (N:=N)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end

/-! ## `all_run_count` -/

section

/-! The actual complete label map bounds the number of geometric
run pairs. Layers beyond the original budget are empty, so summing the
actual finite N domain costs one exponential, with no address power. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport OriginalEstimatesProof
variable {q N : ℕ}
variable (σ : Fin (2*q)→ FramedShape) (κ : Fin (2*q)→ Fin 3) (h : ℕ)

theorem terminalLayer_twice_run_count_le (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0< q)
    (T : TerminalLayer σ κ h N) : 2*N  ≤  lengthBudget σ h := by
  have hn:=cleanRunLabels_count (retainedDegree σ κ) (retainedAttachment σ) T.val.length T.val.raw T.val.labels
  have hr:=twice_cleanRunCount_le_original_length (retainedDegree σ κ) (retainedAttachment σ) T.val.length T.val.raw
  have hl:=terminalLayer_length_le σ κ hσ h hq T
  omega

theorem terminalLayer_isEmpty_of_large (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0< q)
    (hN : lengthBudget σ h< N) : IsEmpty (TerminalLayer σ κ h N) :=
  ⟨fun T=>by have ht:=terminalLayer_twice_run_count_le σ κ h hσ hq T;omega⟩

noncomputable def normalizedTerminalCount (N : ℕ) : ℝ:=
  (Nat.card (TerminalLayer σ κ h N) : ℝ)/(((2^N*N.factorial : ℕ) : ℝ))

theorem normalizedTerminalCount_nonneg (N : ℕ) : 0  ≤  normalizedTerminalCount σ κ h N := by
  unfold normalizedTerminalCount
  positivity

theorem normalizedTerminalCount_eq_zero_of_large (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0< q)
    (N : ℕ) (hN : lengthBudget σ h< N) : normalizedTerminalCount σ κ h N=0 := by
  let : IsEmpty (TerminalLayer σ κ h N):=terminalLayer_isEmpty_of_large σ κ h hσ hq hN
  simp only [normalizedTerminalCount,Nat.card_of_isEmpty,Nat.cast_zero,zero_div]

theorem sum_normalizedTerminalCount_le (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0< q)
    (F : Finset ℕ) :
    (∑N∈F,normalizedTerminalCount σ κ h N)  ≤ 
      ((2^(24*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h) : ℕ) : ℝ) := by
  let B:=lengthBudget σ h
  let V:=envelopeSize σ h
  let G:=F.filter (fun N=>N ≤ B)
  let C:=(2^(23*V)*V^(3*q+292*h) : ℕ)
  have hGF : G⊆Finset.range (B+1) := by
    intro N hN
    have hn:=(Finset.mem_filter.mp hN).2
    exact Finset.mem_range.mpr (by omega)
  have hcardNat : G.card  ≤  2^V := by
    have hg : G.card  ≤  B+1 := by simpa only [Finset.card_range] using Finset.card_le_card hGF
    have hBV : B+1 ≤ V := by
      dsimp only [B,V,envelopeSize,slotBudget,lengthBudget]
      omega
    exact hg.trans (hBV.trans V.lt_two_pow_self.le)
  have hsum : (∑N∈F,normalizedTerminalCount σ κ h N)=∑N∈G,normalizedTerminalCount σ κ h N := by
    symm
    apply Finset.sum_subset (Finset.filter_subset (fun N=>N ≤ B) F)
    intro N hN hNG
    have hlarge : B< N := by
      have hn : ¬N ≤ B := by
        intro hle
        exact hNG (Finset.mem_filter.mpr ⟨hN,hle⟩)
      omega
    exact normalizedTerminalCount_eq_zero_of_large σ κ h hσ hq N hlarge
  have he : 2^V*C=2^(24*V)*V^(3*q+292*h) := by
    dsimp only [C]
    rw [←mul_assoc,←pow_add,show V+23*V=24*V by omega]
  rw [hsum]
  calc
    _  ≤  ∑N∈G,(C : ℝ) := by
      apply Finset.sum_le_sum
      intro N hN
      exact terminalLayer_normalized_card_le_sharp σ κ hσ h hq (N:=N)
    _ = (G.card : ℝ)*(C : ℝ) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _  ≤  (2^V : ℕ)*(C : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardNat) (by positivity)
    _ = _ := by exact_mod_cast he

/-- The actual finite source profile chooses its own original length cap;
all N beyond the derived terminal budget already contribute zero. -/
theorem sum_fin_normalizedTerminalCount_le (hσ : ∀b,ProperHorizontalShape (σ b)) (hq : 0< q)
    (D : ℕ) :
    (∑N : Fin (D+1),normalizedTerminalCount σ κ h N.val)  ≤ 
      ((2^(24*envelopeSize σ h)*(envelopeSize σ h)^(3*q+292*h) : ℕ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_normalizedTerminalCount_le σ κ h hσ hq (Finset.range (D+1))
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.TerminalEnumeration

end
