import graph.offdiag.schur.source.block_native_gap_reduction
import graph.offdiag.schur.source.centered
import graph.offdiag.schur.source.paired_clean_response

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.TerminalFamily
open GramRankOne InitialWrapHermite MPInverse SchurSourcePhysical
open SchurSourcePhysical.Stationary FiniteCoordinateAdjoint
open MultiWalkSource.RawCleanUnitState
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance terminalFamilyCopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _
variable (τ : Copy J  →  FramedShape)
local notation "s0" => (fun _ : Copy J=>(0 : Fin 2))

noncomputable local instance actualRawFintype (l : Copy J  →  ℕ) :
    Fintype (RawPairing τ l s0) := Fintype.ofFinite _
noncomputable local instance multiRawFintype (l : Copy J  →  ℕ) :
    Fintype (MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s0) l) := Fintype.ofFinite _
noncomputable local instance fixedCodeFintype (N : ℕ) (l : Copy J  →  ℕ) :
    Fintype {c : SourceClean.StreamCode τ s0 N //cleanStreamProfile c=l} := Fintype.ofFinite _

private theorem sum_shared_queries_mass (hd : d  ≠  0) (l : Copy J  →  ℕ)
    (P : RawPairing τ l s0) :
    (∑a : J  →  Fin d,actualSignedRootMass (m:=m) τ l s0 P (CleanResponse.blockQueryKind a))=
      pairedRootMass τ l P d m := by
  unfold actualSignedRootMass pairedRootMass
  rw [←Finset.sum_mul,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro Y hY
  simp only [CleanResponse.blockQueryKind,schurSourceProjectedRootWeight,ite_true]
  exact sum_output_queries hd (fun i=>Y.circle (Quotient.mk _ (.inr (.inr i))))

/-- The literal actual terminal raw support, before any numerical palette
or polynomial response is estimated. Both selectors and the original
whole-BLOCK indicator remain on the SAME original pairing. -/
noncomputable def reducedPairedRawMass (l : Copy J  →  ℕ) (P : RawPairing τ l s0) : ℝ :=
  (actualNoLeadingIndicator τ l s0 Finset.univ P*
    actualNoLaterSingletonIndicator τ l s0 Finset.univ P)*
      (BlockNative.blockIndicator τ l s0 P*pairedRootMass τ l P d m)

noncomputable def reducedPairedRawSum (l : Copy J  →  ℕ) : ℝ :=
  ∑P : RawPairing τ l s0,reducedPairedRawMass (d:=d) (m:=m) τ l P

private theorem sum_queries_blockRowsMass (hd : d  ≠  0) (l : Copy J  →  ℕ) :
    (∑a : J  →  Fin d,BlockNative.blockNoLeadingRowsSignedMass (m:=m)
      τ l s0 Finset.univ (CleanResponse.blockQueryKind a))=
      reducedPairedRawSum (d:=d) (m:=m) τ l := by
  unfold BlockNative.blockNoLeadingRowsSignedMass reducedPairedRawSum reducedPairedRawMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  rw [←Finset.mul_sum,←Finset.mul_sum,sum_shared_queries_mass τ hd]

private theorem sum_queries_blockRawMass (hd : d  ≠  0) (l : Copy J  →  ℕ) :
    (∑a : J  →  Fin d,∑P : RawPairing τ l s0,
      BlockNative.blockIndicator τ l s0 P*
        actualSignedRootMass (m:=m) τ l s0 P (CleanResponse.blockQueryKind a))=
      ∑P : RawPairing τ l s0,
        if Wick.isolatedCopies (sourceEnergyBlockSlot τ l) P=∅
          then pairedRootMass τ l P d m else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  rw [←Finset.mul_sum,sum_shared_queries_mass τ hd]
  change (if Wick.isolatedCopies (sourceEnergyBlockSlot τ l) P=∅ then (1 : ℝ) else 0)*_=_
  split_ifs <;> simp only [one_mul,zero_mul]

/-- Every original polynomial coefficient and whole-block centering
sign is retained through the actual all-copy weighted native adjoint.
Queries are contracted only after the complete finite signed transform. -/
theorem integral_centered_sourceEnergyBlocks_eq_independent_gap_response
    (hd : d  ≠  0) (p : Copy J  →  Polynomial ℝ)
    (hrows : ∀i (q : Fin (τ i).squares),∑c : Fin ((τ i).interior+2),(τ i).edge q c=4) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,
      (sourceEnergyBlock v τ p b-
        ∫w : Fin m  →  Fin d  →  ℝ,sourceEnergyBlock w τ p b ∂gaussianSample d m)
      ∂gaussianSample d m)=
      ∑q : (i : Copy J)  →  Fin ((p i).natDegree+1),
        reducedPairedRawSum (d:=d) (m:=m) τ (fun i=>(q i).val)*
          ∏i : Copy J,mpSeriesCoefficientFunctional (p i)
            (PowerSeries.X^(q i).val*(gramIndependentGapWeightSeries d m)^((q i).val+1)) := by
  rw [integral_centered_sourceEnergyBlocks_eq_block_paired_raw_family hd τ p hrows]
  have hstart (L : SourceEnergyLengths p) :
      (∏i : Copy J,(p i).coeff (L i).val)*
        (∑P : RawPairing τ (fun i=>(L i).val) s0,
          if Wick.isolatedCopies (sourceEnergyBlockSlot τ (fun i=>(L i).val)) P=∅
            then pairedRootMass τ (fun i=>(L i).val) P d m else 0)=
      ∑a : J  →  Fin d,(∏i : Copy J,(p i).coeff (L i).val)*
        ∑P : RawPairing τ (fun i=>(L i).val) s0,
          BlockNative.blockIndicator τ (fun i=>(L i).val) s0 P*
            actualSignedRootMass (m:=m) τ (fun i=>(L i).val) s0 P
              (CleanResponse.blockQueryKind a) := by
    rw [←sum_queries_blockRawMass τ hd]
    exact Finset.mul_sum ..
  simp_rw [hstart]
  rw [Finset.sum_comm]
  have ha (a : J  →  Fin d) :
      (∑L : SourceEnergyLengths p,(∏i : Copy J,(p i).coeff (L i).val)*
        ∑P : RawPairing τ (fun i=>(L i).val) s0,
          BlockNative.blockIndicator τ (fun i=>(L i).val) s0 P*
            actualSignedRootMass (m:=m) τ (fun i=>(L i).val) s0 P
              (CleanResponse.blockQueryKind a))=
        ∑q : (i : Copy J)  →  Fin ((p i).natDegree+1),
          BlockNative.blockNoLeadingRowsSignedMass (m:=m) τ (fun i=>(q i).val)
            s0 Finset.univ (CleanResponse.blockQueryKind a)*
              ∏i : Copy J,mpSeriesCoefficientFunctional (p i)
                (PowerSeries.X^(q i).val*(gramIndependentGapWeightSeries d m)^((q i).val+1)) := by
    simp_rw [BlockNative.sum_block_actualSignedRootMass_eq_canonical_independent_gaps]
    exact nativeForest_signed_polynomial_adjoint_canonical (gramIndependentGapWeightSeries d m) p
      (fun l=>BlockNative.blockNoLeadingRowsSignedMass (m:=m) τ l s0 Finset.univ
        (CleanResponse.blockQueryKind a))
  simp_rw [ha]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [←Finset.sum_mul,sum_queries_blockRowsMass τ hd]

/-- A true common polynomial box. Only literal degree-zero responses
extend the signed family beyond the original per-copy degree boxes. -/
theorem integral_centered_sourceEnergyBlocks_eq_common_box_response
    (hd : d  ≠  0) (p : Copy J  →  Polynomial ℝ) (M : ℕ)
    (hp : ∀i,(p i).natDegree  ≤  M)
    (hrows : ∀i (q : Fin (τ i).squares),∑c : Fin ((τ i).interior+2),(τ i).edge q c=4) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,
      (sourceEnergyBlock v τ p b-
        ∫w : Fin m  →  Fin d  →  ℝ,sourceEnergyBlock w τ p b ∂gaussianSample d m)
      ∂gaussianSample d m)=
      ∑l : Copy J  →  Fin (M+1),reducedPairedRawSum (d:=d) (m:=m) τ (fun i=>(l i).val)*
        SourceClean.ResponseBoxes.ordinarySourceResponseProduct (d:=d) (m:=m) p (fun i=>(l i).val) := by
  rw [integral_centered_sourceEnergyBlocks_eq_independent_gap_response τ hd p hrows]
  let f : (Copy J  →  Fin (M+1))  →  ℝ := fun l=>
    reducedPairedRawSum (d:=d) (m:=m) τ (fun i=>(l i).val)*
      SourceClean.ResponseBoxes.ordinarySourceResponseProduct (d:=d) (m:=m) p (fun i=>(l i).val)
  have hz (l : Copy J  →  Fin (M+1)) (hl : ∃i,(p i).natDegree < (l i).val) : f l=0 := by
    obtain ⟨i,hi⟩ := hl
    have hh := mpSeriesCoefficientFunctional_independent_gap_mode_eq_zero (p i)
      (gramIndependentGapWeightSeries d m) (l i).val hi
    have hzero : SourceClean.ResponseBoxes.ordinarySourceResponseProduct (d:=d) (m:=m) p
        (fun i=>(l i).val)=0 := Finset.prod_eq_zero (Finset.mem_univ i) hh
    dsimp only [f]
    rw [hzero,mul_zero]
  calc
    _=∑q : (i : Copy J)  →  Fin ((p i).natDegree+1),
        f (finiteBoxEmbedding (fun i=>(p i).natDegree) M hp q) := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [f,finiteBoxEmbedding,SourceClean.ResponseBoxes.ordinarySourceResponseProduct]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [independent_gap_mode_normal_form]
      rfl
    _=_ := finiteBox_sum_eq_of_vanishing (fun i=>(p i).natDegree) M hp f hz

omit [Fintype J] in
private theorem native_noSingletonRows_iff (l : Copy J  →  ℕ)
    (P : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s0) l) :
    MultiWalkSource.NoSingletonRows (MultiWalkChart.sourceDegree τ s0)
      (MultiWalkChart.sourceAttachment τ) l P  ↔ 
      NoSingletonPhysicalRows τ l s0 (MultiWalkChart.rawPairingEquiv τ s0 l P) := by
  unfold MultiWalkSource.NoSingletonRows NoSingletonPhysicalRows
  rw [MultiWalkChart.rowSetoid_eq]

private theorem reducedPairedRawMass_rows_filter (hshape : ∀i,HorizontalSpaceSupport.ProperHorizontalShape (τ i))
    (l : Copy J  →  ℕ) (P : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s0) l) :
    reducedPairedRawMass (d:=d) (m:=m) τ l (MultiWalkChart.rawPairingEquiv τ s0 l P)=
      if MultiWalkSource.NoSingletonRows (MultiWalkChart.sourceDegree τ s0)
        (MultiWalkChart.sourceAttachment τ) l P then
          reducedPairedRawMass (d:=d) (m:=m) τ l (MultiWalkChart.rawPairingEquiv τ s0 l P) else 0 := by
  by_cases hr : MultiWalkSource.NoSingletonRows (MultiWalkChart.sourceDegree τ s0)
      (MultiWalkChart.sourceAttachment τ) l P
  · exact (ite_eq_left hr).symm
  rw [ite_eq_right hr]
  by_cases hn : ActualNoLeadingOn τ l s0 Finset.univ (MultiWalkChart.rawPairingEquiv τ s0 l P)
  <;> by_cases hl : ActualNoLaterSingletonOn τ l s0 Finset.univ (MultiWalkChart.rawPairingEquiv τ s0 l P)
  · let : IsEmpty (GeneratedLabels τ l s0 (MultiWalkChart.rawPairingEquiv τ s0 l P) d m) :=
      ⟨fun Y=>hr ((native_noSingletonRows_iff τ l P).mpr
        (Stationary.GeneratedLabels.common_reduced_domain τ l s0 _ Y hshape hn hl).1)⟩
    simp [reducedPairedRawMass,pairedRootMass]
  all_goals simp [reducedPairedRawMass,actualNoLeadingIndicator,actualNoLaterSingletonIndicator,hn,hl]

private theorem reducedPairedRawMass_state (N : ℕ) (X : SourceClean.State τ s0 N) :
    reducedPairedRawMass (d:=d) (m:=m) τ X.length (SourceClean.actualRaw τ s0 X)=
      CleanResponse.blockPairedSignedMass (d:=d) (m:=m) τ X := by
  have hblock : Stationary.BlockSupport.actualSlotBlock τ X.length s0 Prod.fst =
      Components.slotBlock τ X.length := by
    funext z
    rfl
  by_cases hn : ActualNoLeadingOn τ X.length s0 Finset.univ (SourceClean.actualRaw τ s0 X)
  <;> by_cases hl : ActualNoLaterSingletonOn τ X.length s0 Finset.univ (SourceClean.actualRaw τ s0 X)
  <;> by_cases hb : Wick.isolatedCopies (Components.slotBlock τ X.length)
      (SourceClean.actualRaw τ s0 X)=∅
  all_goals simp [reducedPairedRawMass,BlockNative.blockIndicator,CleanResponse.blockPairedSignedMass,
    CleanResponse.pairedSignedMass,SourceClean.Reduced,SourceClean.ReducedRaw,
    actualNoLeadingIndicator,actualNoLaterSingletonIndicator,
    hblock,hn,hl,hb]

private theorem fixedLength_reducedPairedRawMass (N : ℕ) (l : Copy J → ℕ)
    (Z : {Z : SourceClean.State τ s0 N // Z.length=l}) :
    reducedPairedRawMass (d:=d) (m:=m) τ l
      (MultiWalkChart.rawPairingEquiv τ s0 l (fixedLengthRaw l Z))=
      CleanResponse.blockPairedSignedMass (d:=d) (m:=m) τ Z.val := by
  rcases Z with ⟨⟨k,P,E,hr⟩,hk⟩
  cases hk
  exact reducedPairedRawMass_state τ N _

private theorem decoded_reducedPairedRawMass (N : ℕ) (l : Copy J  →  ℕ)
    (c : {c : SourceClean.StreamCode τ s0 N //cleanStreamProfile c=l}) :
    reducedPairedRawMass (d:=d) (m:=m) τ l
      (MultiWalkChart.rawPairingEquiv τ s0 l (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c)))=
      CleanResponse.blockPairedSignedMass (d:=d) (m:=m) τ (cleanStreamEquiv.symm c.val) := by
  have hstate : ((cleanStreamEquiv_fixedLength l).symm c).val=cleanStreamEquiv.symm c.val := by
    apply cleanStreamEquiv.injective
    exact (congrArg Subtype.val ((cleanStreamEquiv_fixedLength l).apply_symm_apply c)).trans
      (cleanStreamEquiv.apply_symm_apply c.val).symm
  exact (fixedLength_reducedPairedRawMass τ N l ((cleanStreamEquiv_fixedLength l).symm c)).trans
    (congrArg (fun Z : SourceClean.State τ s0 N =>
      CleanResponse.blockPairedSignedMass (d:=d) (m:=m) τ Z) hstate)

/-- All actual run labels and their unique normalization. Empty numerical
fibers, rather than a false raw-predicate implication, remove nonreduced rows. -/
theorem reducedPairedRawSum_eq_complete_cleanStreams
    (hshape : ∀i,HorizontalSpaceSupport.ProperHorizontalShape (τ i)) (l : Copy J  →  ℕ) :
    reducedPairedRawSum (d:=d) (m:=m) τ l=
      ∑n : Fin ((∑i : Copy J,l i)+1),
        (∑c : {c : SourceClean.StreamCode τ s0 n.val //cleanStreamProfile c=l},
          CleanResponse.blockPairedSignedMass (d:=d) (m:=m) τ (cleanStreamEquiv.symm c.val))/
            ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  let f : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s0) l  →  ℝ := fun P=>
    reducedPairedRawMass (d:=d) (m:=m) τ l (MultiWalkChart.rawPairingEquiv τ s0 l P)
  have he := (MultiWalkChart.rawPairingEquiv τ s0 l).sum_comp
    (fun P=>reducedPairedRawMass (d:=d) (m:=m) τ l P)
  have hrows : (∑P,f P)=∑P,if MultiWalkSource.NoSingletonRows (MultiWalkChart.sourceDegree τ s0)
      (MultiWalkChart.sourceAttachment τ) l P then f P else 0 := by
    apply Finset.sum_congr rfl
    intro P hP
    exact reducedPairedRawMass_rows_filter τ hshape l P
  unfold reducedPairedRawSum
  rw [←he,hrows,MultiWalkSource.RawCleanUnitState.sum_raw_rows_eq_complete_cleanStreams]
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  exact decoded_reducedPairedRawMass τ n.val l c

private theorem reducedPairedRawSum_eq_common_horizon
    (hshape : ∀i,HorizontalSpaceSupport.ProperHorizontalShape (τ i))
    (l : Copy J  →  ℕ) (D : ℕ) (hD : (∑i : Copy J,l i)  ≤  D) :
    reducedPairedRawSum (d:=d) (m:=m) τ l=
      ∑n : Fin (D+1),
        (∑c : {c : SourceClean.StreamCode τ s0 n.val //cleanStreamProfile c=l},
          CleanResponse.blockPairedSignedMass (d:=d) (m:=m) τ (cleanStreamEquiv.symm c.val))/
            ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  rw [reducedPairedRawSum_eq_complete_cleanStreams τ hshape]
  let F : ℕ → ℝ := fun n =>
    (∑c : {c : SourceClean.StreamCode τ s0 n //cleanStreamProfile c=l},
      CleanResponse.blockPairedSignedMass (d:=d) (m:=m) τ (cleanStreamEquiv.symm c.val))/
        ((2^n*n.factorial : ℕ) : ℝ)
  change (∑n : Fin ((∑i : Copy J,l i)+1),F n.val)=∑n : Fin (D+1),F n.val
  rw [Fin.sum_univ_eq_sum_range F ((∑i : Copy J,l i)+1),
    Fin.sum_univ_eq_sum_range F (D+1)]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro n hn hnot
  have hlt : (∑i : Copy J,l i) < n := by
    have hh : ¬n < (∑i : Copy J,l i)+1 := fun h=>hnot (Finset.mem_range.mpr h)
    omega
  let : IsEmpty {c : SourceClean.StreamCode τ s0 n //cleanStreamProfile c=l} :=
    ⟨fun c=>by have h := SourceClean.ResponseBoxes.streamRunIndex_le_profile τ s0 l c;omega⟩
  dsimp only [F]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_div]

/-- The complete ACTUAL centered Gaussian energy-block moment. Every
original sign, proper numerical label and whole-BLOCK survivor reaches
the SAME terminal paired palette and ordinary polynomial response box.
There is no supplied response/family identity, and no extra run factor. -/
theorem integral_centered_sourceEnergyBlocks_eq_terminal_response_boxes
    (hd : d  ≠  0) (hshape : ∀i,HorizontalSpaceSupport.ProperHorizontalShape (τ i))
    (p : Copy J  →  Polynomial ℝ) (M : ℕ) (hp : ∀i,(p i).natDegree  ≤  M) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,
      (sourceEnergyBlock v τ p b-
        ∫w : Fin m  →  Fin d  →  ℝ,sourceEnergyBlock w τ p b ∂gaussianSample d m)
      ∂gaussianSample d m)=
      ∑n : Fin (Fintype.card (Copy J)*M+1),
        CleanResponse.pairedTerminalResponseFamily (d:=d) (m:=m) τ p M n.val
          (2*SourceClean.orientedUnitMass d m)/((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  have hrows (i : Copy J) (q : Fin (τ i).squares) :
      (∑c : Fin ((τ i).interior+2),(τ i).edge q c)=4 :=
    degreeFourRows_of_horizontalShape (hshape i) q.val q.isLt
  rw [integral_centered_sourceEnergyBlocks_eq_common_box_response τ hd p M hp hrows]
  have hD (l : Copy J  →  Fin (M+1)) :
      (∑i : Copy J,(l i).val)  ≤  Fintype.card (Copy J)*M := by
    calc
      _  ≤  ∑_i : Copy J,M := Finset.sum_le_sum (fun i hi=>Nat.le_of_lt_succ (l i).isLt)
      _=_ := by simp
  simp_rw [reducedPairedRawSum_eq_common_horizon τ hshape _
    (Fintype.card (Copy J)*M) (hD _),Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    _=CleanResponse.pairedDecodedResponseFamily (d:=d) (m:=m) τ p M n.val/
        ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
      unfold CleanResponse.pairedDecodedResponseFamily
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l hl
      change (_/_)*SourceClean.ResponseBoxes.ordinarySourceResponseProduct
        (d:=d) (m:=m) p (fun i=>(l i).val)=_
      ring
    _=_ := congrArg (fun x : ℝ=>x/((2^n.val*n.val.factorial : ℕ) : ℝ))
      (CleanResponse.pairedDecodedResponseFamily_eq_terminal_boxes τ hd hshape p M n.val hp)

/-- Calibrated all-orientation weight. The local mode is ORDINARY
Lambda_p[G*(XG)^l], with base SUM(l), and no held-edge ROOT shift. -/
theorem integral_centered_sourceEnergyBlocks_eq_physical_terminal_response_boxes
    (hd : 0 < d) (hshape : ∀i,HorizontalSpaceSupport.ProperHorizontalShape (τ i))
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (p : Copy J  →  Polynomial ℝ) (M : ℕ) (hp : ∀i,(p i).natDegree  ≤  M) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,
      (sourceEnergyBlock v τ p b-
        ∫w : Fin m  →  Fin d  →  ℝ,sourceEnergyBlock w τ p b ∂gaussianSample d m)
      ∂gaussianSample d m)=
      ∑n : Fin (Fintype.card (Copy J)*M+1),
        CleanResponse.pairedTerminalResponseFamily (d:=d) (m:=m) τ p M n.val
          (gramFiniteFeatureScale d*γ)/((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  have h := integral_centered_sourceEnergyBlocks_eq_terminal_response_boxes (m:=m) τ hd.ne' hshape p M hp
  simpa only [SourceClean.source_two_orientedUnitMass_eq_physical hd hcal] using h

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.TerminalFamily
