import graph.sharp.actual_core_encoding
import graph.universal.raw_metadata_extractors
import graph.varying.prefix_regular_faithfulness
import graph.sharp.terminal_radius

/-!
# Actual

This module collects the following parts, each in its own section:

- `actual_core_faithful`: Faithfulness of the actual sharp terminal-core encoder
- `actual_core_weight`: Actual fixed-word terminal mass is bounded by the sharp code alphabet
- `actual_cost_capped_encoding`: The actual sharp encoder at the smaller original-cost cutoff
- `actual_terminal_radius`: Sharp radius for the actual stopped overlap/Wick sum
-/

/-! ## `actual_core_faithful` -/

section

/-!
# Faithfulness of the actual sharp terminal-core encoder

Code equality first yields literal normalized payload/tree streams and
append-padded row streams. Universal metadata derives the shared raw cuts,
initial block addresses and seed images. The actual prefix parser recovers
the entire input word and regular mates. Compact metadata then recovers the
original pattern and exceptional Wick choices. No reconstruction premise
or original input is supplied as an auxiliary code field.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative

theorem encodeActualSharpCore_word_and_regular {f : DerivationTree →₀ ℝ}
    {k d δ Dv T : ℕ} {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T)
    (X Y : ActualSharpCoreInput f k d δ word)
    (he : encodeActualSharpCore hk hδ hvertex hcost X = encodeActualSharpCore hk hδ hvertex hcost Y) :
    X.trees = Y.trees ∧
      ∀ (x : FourierSlotOccurrence (Shapes X.trees)) (y : FourierSlotOccurrence (Shapes Y.trees)),
        rawSlot x = rawSlot y → RegularSquare X.trees X.pattern (slotSquare X.trees x) →
          rawSlot (X.witness.mate x) = rawSlot (Y.witness.mate y) := by
  have hmeta : actualSharpUniversalMetadata hk hδ hvertex X = actualSharpUniversalMetadata hk hδ hvertex Y := by
    simpa only [encodeActualSharpCore_rawMetadata] using congrArg sharpAllRawMetadata he
  have hclean : X.run.compact.clean.map normalizeTreeCleanPacket =
      Y.run.compact.clean.map normalizeTreeCleanPacket := by
    simpa only [encodeActualSharpCore_cleanList] using congrArg sharpAllCleanList he
  have hreads : X.run.trees = Y.run.trees := by
    simpa only [encodeActualSharpCore_ordinaryList] using congrArg sharpAllOrdinaryList he
  have hprimary : X.run.compact.primary ++
        List.replicate (X.ordinaryCost/2-X.run.compact.primary.length) 0 =
      Y.run.compact.primary ++ List.replicate (Y.ordinaryCost/2-Y.run.compact.primary.length) 0 := by
    simpa only [encodeActualSharpCore_primaryList] using congrArg sharpAllPrimaryList he
  have hsecondary : X.run.compact.secondary ++ List.replicate (96*δ-X.run.compact.secondary.length) 0 =
      Y.run.compact.secondary ++ List.replicate (96*δ-Y.run.compact.secondary.length) 0 := by
    simpa only [encodeActualSharpCore_secondaryList] using congrArg sharpAllSecondaryList he
  let hsX := fun i => hvertex _ (X.1 i).property
  let hsY := fun i => hvertex _ (Y.1 i).property
  have hbX := X.metadata_budgets hk hδ
  have hbY := Y.metadata_budgets hk hδ
  change universalRawMetadata X.trees hsX X.witness (6*δ) (36*δ) (97*δ) hbX.1 hbX.2.1 hbX.2.2.1 =
    universalRawMetadata Y.trees hsY Y.witness (6*δ) (36*δ) (97*δ) hbY.1 hbY.2.1 hbY.2.2.1 at hmeta
  have hinit := universalRawMetadata_initialExceptionalTreeBlocks_eq X.trees Y.trees hsX hsY
    X.witness Y.witness (6*δ) (36*δ) (97*δ) hbX.1 hbY.1 hbX.2.1 hbY.2.1 hbX.2.2.1 hbY.2.2.1 hmeta
  have hcut := universalRawMetadata_prefixCuts_eq X.trees Y.trees hsX hsY X.witness Y.witness
    (6*δ) (36*δ) (97*δ) hbX.1 hbY.1 hbX.2.1 hbY.2.1 hbX.2.2.1 hbY.2.2.1 hmeta
  have hseed := universalRawMetadata_seedImages_eq X.trees Y.trees hsX hsY X.witness Y.witness
    (6*δ) (36*δ) (97*δ) hbX.1 hbY.1 hbX.2.1 hbY.2.1 hbX.2.2.1 hbY.2.2.1 hmeta
  have hword : blockFRWord X.pattern = blockFRWord Y.pattern :=
    X.2.property.2.2.1.symm.trans Y.2.property.2.2.1
  have hF : ∀ i, FirstBlockStep X.pattern i ↔ FirstBlockStep Y.pattern i := by
    intro i
    have hh := congrArg (fun w : Fin k → Bool × Bool => (w i).1) hword
    exact decide_eq_decide.mp hh
  have hR : ∀ i, LastBlockStep X.pattern i ↔ LastBlockStep Y.pattern i := by
    intro i
    have hh := congrArg (fun w : Fin k → Bool × Bool => (w i).2) hword
    exact decide_eq_decide.mp hh
  exact actualPrefixTreeRun_determines_word_and_regular_mates X.trees Y.trees d X.pattern Y.pattern
    X.nonzero Y.nonzero X.noFR Y.noFR X.witness Y.witness hF hR hinit hcut hseed
    _ _ _ _ hclean hreads hprimary hsecondary

/-- The constructed finite code is injective on supported words and actual
fixed-word/deficit pattern-Wick inputs. -/
theorem encodeActualSharpCore_injective {f : DerivationTree →₀ ℝ}
    {k d δ Dv T : ℕ} {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) :
    Function.Injective (encodeActualSharpCore (word := word) (d := d) hk hδ hvertex hcost) := by
  intro X Y he
  have hfaith := encodeActualSharpCore_word_and_regular hk hδ hvertex hcost X Y he
  have ht : X.1 = Y.1 := by
    funext i
    exact Subtype.ext (congrFun hfaith.1 i)
  have hmeta : actualSharpUniversalMetadata hk hδ hvertex X = actualSharpUniversalMetadata hk hδ hvertex Y := by
    simpa only [encodeActualSharpCore_rawMetadata] using congrArg sharpAllRawMetadata he
  have hbX := X.metadata_budgets hk hδ
  have hbY := Y.metadata_budgets hk hδ
  rcases X with ⟨ts,⟨⟨p,W⟩,hp⟩⟩
  rcases Y with ⟨us,⟨⟨q,V⟩,hq⟩⟩
  change ts = us at ht
  subst us
  let tv : Fin k → DerivationTree := fun i => (ts i).val
  let hsize := fun i => hvertex _ (ts i).property
  change universalRawMetadata tv hsize W (6*δ) (36*δ) (97*δ) hbX.1 hbX.2.1 hbX.2.2.1 =
    universalRawMetadata tv hsize V (6*δ) (36*δ) (97*δ) hbY.1 hbY.2.1 hbY.2.2.1 at hmeta
  have hm : ∀ b, RegularSquare tv p b → ∀ a : RowFiber tv b,
      W.mate (rowFiberSlot tv b a) = V.mate (rowFiberSlot tv b a) := by
    intro b hb a
    apply rawSlot_injective tv
    exact hfaith.2 _ _ rfl (by
      change RegularSquare tv p (slotSquare tv (rowFiberSlot tv b a))
      rw [slotSquare_rowFiberSlot]
      exact hb)
  have hPW := patternWick_eq_of_universalRawMetadata_and_regular_rows tv hsize hp.2.1 hq.2.1
    W V (6*δ) (36*δ) (97*δ) hbX.1 hbY.1 hbX.2.1 hbY.2.1 hbX.2.2.1 hbY.2.2.1 hmeta hm
  exact congrArg (fun z => (⟨ts,z⟩ : ActualSharpCoreInput f k d δ word)) (Subtype.ext hPW)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `actual_core_weight` -/

section

/-!
# Actual fixed-word terminal mass is bounded by the sharp code alphabet

The single-Wick label factor is summed exactly over the actual witness
family, recovering overlapWeight with its original contraction count once.
The proved actual encoder and stream weight allocation then dominate the
whole supported terminal mass by the sharp finite alphabet mass.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative ProperOrbitCoefficientMass CostConstrainedWords

noncomputable local instance sharpActualWeightWickFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (OverlapWickWitness p) := Fintype.ofFinite _

noncomputable def actualSharpInputWeight {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (m : ℕ) (X : ActualSharpCoreInput f k d δ word) : ℝ :=
  (∏ i, |f (X.trees i)|) * actualWickLabelFactor X.trees d m X.pattern

noncomputable def actualSharpAllWeight (f : DerivationTree →₀ ℝ) (γ : ℝ)
    {k Dv T δ : ℕ} (z : ActualSharpAllAlphabet f k Dv T δ) : ℝ :=
  sharpCleanAlphabetWeight f γ z.2

private theorem actualSharpOrdinaryWord_weight {f : DerivationTree →₀ ℝ}
    {k d δ : ℕ} {word : Fin k → Bool × Bool} (X : ActualSharpCoreInput f k d δ word)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    discountedWord ρ f X.ordinaryWord = extractedOrdinaryWordWeight ρ f X.run.trees := by
  have hp := congrArg (fun L : List DerivationTree => (L.map (fun t => |f t|)).prod) X.ordinaryWord_ofFn
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def] at hp
  rw [discountedWord_eq_cost_factor hρ]
  change (∏ i, |f (X.ordinaryWord i).val|) * Real.sqrt (ρ^X.ordinaryCost) = _
  unfold extractedOrdinaryWordWeight
  rw [hp,X.ordinaryCost_eq]

theorem actualSharpAllWeight_encode {f : DerivationTree →₀ ℝ}
    {k d δ Dv T : ℕ} {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualSharpCoreInput f k d δ word)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    actualSharpAllWeight f γ (encodeActualSharpCore hk hδ hvertex hcost X) =
      (((X.run.compact.clean.map normalizeTreeCleanPacket).map
        (normalizedCleanPacketWeight (γ/2) f)).prod) *
        extractedOrdinaryWordWeight (γ/2) f X.run.trees := by
  have hc : cleanPayloadWordWeight f γ X.pairCount.val X.cleanWord =
      (((X.run.compact.clean.map normalizeTreeCleanPacket).map
        (normalizedCleanPacketWeight (γ/2) f)).prod) :=
    actualSupportedCleanWord_weight X.trees d X.pattern X.nonzero X.noFR X.witness f (X.supported f) γ
  change cleanPayloadWordWeight f γ X.pairCount.val X.cleanWord *
    discountedWord (γ/2) f X.ordinaryWord = _
  rw [hc,actualSharpOrdinaryWord_weight X (by linarith : 0 ≤ γ/2)]

theorem actualSharpInputWeight_le_code {f : DerivationTree →₀ ℝ}
    {k d m δ Dv T : ℕ} {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ) (hd : 0 < d)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (X : ActualSharpCoreInput f k d δ word) :
    actualSharpInputWeight m X ≤ ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ) *
      actualSharpAllWeight f γ (encodeActualSharpCore hk hδ hvertex hcost X) := by
  have hb := actualWickCoefficientWeight_le_extracted_streams X.trees hd X.pattern X.nonzero
    X.noFR X.witness f hcal (by linarith) (by linarith)
  rw [X.deficit_nat] at hb
  have hreal : (dimensionDeficit X.trees X.pattern : ℝ) = (δ : ℝ) := by exact_mod_cast X.deficit_eq
  rw [hreal,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_natCast] at hb
  rw [actualSharpAllWeight_encode hk hδ hvertex hcost X (by linarith : 0 ≤ γ)]
  change (∏ i, |f (X.trees i)|) * actualWickLabelFactor X.trees d m X.pattern ≤ _
  convert hb using 1
  ring

abbrev ActualSharpPattern {k : ℕ} (ts : Fin k → DerivationTree) (d δ : ℕ)
    (word : Fin k → Bool × Bool) :=
  {p : TraceOverlapPattern (Shapes ts) // overlapMoment d p ≠ 0 ∧ NoAdjacentFR p ∧
    word = blockFRWord p ∧ dimensionDeficit ts p = (δ : ℤ)}

private noncomputable def actualSharpInputEquiv (f : DerivationTree →₀ ℝ)
    (k d δ : ℕ) (word : Fin k → Bool × Bool) :
    ActualSharpCoreInput f k d δ word ≃
      Σ ts : Fin k → f.support, Σ p : ActualSharpPattern (fun i => (ts i).val) d δ word,
        OverlapWickWitness p.val where
  toFun X := ⟨X.1,⟨⟨X.pattern,X.2.property⟩,X.witness⟩⟩
  invFun X := ⟨X.1,⟨⟨X.2.1.val,X.2.2⟩,X.2.1.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def actualSharpTerminalMass (f : DerivationTree →₀ ℝ) (k d m δ : ℕ)
    (word : Fin k → Bool × Bool) : ℝ :=
  ∑ ts : Fin k → f.support, (∏ i, |f (ts i).val|) *
    ∑ p : ActualSharpPattern (fun i => (ts i).val) d δ word, overlapWeight d m p.val

/-- Summing actual Wick witnesses restores the original contraction count
exactly once. This is equality with the real fixed-word terminal mass. -/
theorem sum_actualSharpInputWeight_eq_terminalMass (f : DerivationTree →₀ ℝ)
    (k d m δ : ℕ) (word : Fin k → Bool × Bool) :
    (∑ X : ActualSharpCoreInput f k d δ word, actualSharpInputWeight m X) =
      actualSharpTerminalMass f k d m δ word := by
  calc
    _ = ∑ Y : Σ ts : Fin k → f.support,
        Σ p : ActualSharpPattern (fun i => (ts i).val) d δ word, OverlapWickWitness p.val,
        (∏ i, |f (Y.1 i).val|) * actualWickLabelFactor (fun i => (Y.1 i).val) d m Y.2.1.val := by
      apply Fintype.sum_equiv (actualSharpInputEquiv f k d δ word)
      intro X
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      unfold actualSharpTerminalMass
      apply Finset.sum_congr rfl
      intro ts _
      rw [Fintype.sum_sigma,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      change (∑ _W : OverlapWickWitness p.val,
        (∏ i, |f (ts i).val|) * actualWickLabelFactor (fun i => (ts i).val) d m p.val) =
          (∏ i, |f (ts i).val|) * overlapWeight d m p.val
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
        overlapWickWitness_card,
        overlapWeight_eq_labelFactor_mul_contractionCount (fun i => (ts i).val) d m p.val]
      ring

/-- End-to-end fixed-word terminal estimate from the ACTUAL injection and
pointwise weight allocation, with no supplied encoder or mass inequality. -/
theorem actualSharpTerminalMass_le_sharpAllCleanCodeMass {f : DerivationTree →₀ ℝ}
    {k d m δ Dv T : ℕ} {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ) (hd : 0 < d)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) :
    actualSharpTerminalMass f k d m δ word ≤
      ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ) *
        sharpAllCleanCodeMass f γ k (28*T*δ) (ActualSharpCoreMetadata k Dv δ) := by
  let sharpActualMetadataFintype : Fintype (ActualSharpCoreMetadata k Dv δ) := inferInstance
  let sharpActualFiberFintype : ∀ p : Fin (k/2+1),
      Fintype (SharpCleanAlphabet f p.val (k-2*p.val) (28*T*δ)
        (ActualSharpCoreMetadata k Dv δ)) := fun _ => by
    unfold SharpCleanAlphabet
    infer_instance
  let : Fintype (ActualSharpAllAlphabet f k Dv T δ) := by
    change Fintype (Σ p : Fin (k/2+1), SharpCleanAlphabet f p.val (k-2*p.val)
      (28*T*δ) (ActualSharpCoreMetadata k Dv δ))
    exact Sigma.instFintype
  let enc : ActualSharpCoreInput f k d δ word → ActualSharpAllAlphabet f k Dv T δ :=
    encodeActualSharpCore (word := word) (d := d) hk hδ hvertex hcost
  let c := (d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (Nat.cast_nonneg d) (by positivity)) (by positivity)
  rw [← sum_actualSharpInputWeight_eq_terminalMass]
  calc
    _ ≤ ∑ X : ActualSharpCoreInput f k d δ word, c*actualSharpAllWeight f γ (enc X) := by
      apply Finset.sum_le_sum
      intro X _
      exact actualSharpInputWeight_le_code hk hδ hd hvertex hcost hcal hγ hγ1 X
    _ = ∑ z ∈ Finset.univ.image enc, c*actualSharpAllWeight f γ z := by
      rw [Finset.sum_image]
      exact fun X _ Y _ he => encodeActualSharpCore_injective hk hδ hvertex hcost he
    _ ≤ ∑ z : ActualSharpAllAlphabet f k Dv T δ, c*actualSharpAllWeight f γ z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => mul_nonneg hc (sharpCleanAlphabetWeight_nonneg f (by linarith) z.2))
    _ = c*sharpAllCleanCodeMass f γ k (28*T*δ) (ActualSharpCoreMetadata k Dv δ) := by
      rw [← Finset.mul_sum,Fintype.sum_sigma]
      unfold sharpAllCleanCodeMass
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      change (∑ y : SharpCleanAlphabet f p.val (k-2*p.val) (28*T*δ)
        (ActualSharpCoreMetadata k Dv δ), sharpCleanAlphabetWeight f γ y) = _
      exact sum_sharpCleanAlphabetWeight_eq_mass f γ p.val (k-2*p.val) (28*T*δ)
        (ActualSharpCoreMetadata k Dv δ)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `actual_cost_capped_encoding` -/

section

/-!
# The actual sharp encoder at the smaller original-cost cutoff

The emitted ordinary word consists of at most `k` supported trees. Its cost
is therefore bounded both by `28*T*δ` and by `k*T`. Restricting the proved
actual encoder to this smaller alphabet preserves its injectivity and its
weight; the map back to the original alphabet only changes a cutoff proof.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative CostConstrainedWords ProperOrbitCoefficientMass

theorem ActualSharpCoreInput.ordinaryCost_le_arity_cost
    {f : DerivationTree →₀ ℝ} {k d δ T : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) : X.ordinaryCost ≤ k*T := by
  calc
    X.ordinaryCost ≤ ∑ _i : Fin (k-2*X.pairCount.val), T := by
      apply Finset.sum_le_sum
      intro i _
      exact hcost _ (X.ordinaryWord i).property
    _ = (k-2*X.pairCount.val)*T := by simp
    _ ≤ k*T := Nat.mul_le_mul_right T (Nat.sub_le _ _)

abbrev actualSharpCostCap (k T δ : ℕ) : ℕ := min (28*T*δ) (k*T)

theorem ActualSharpCoreInput.ordinaryCost_le_costCap
    {f : DerivationTree →₀ ℝ} {k d δ T : ℕ} {word : Fin k → Bool × Bool}
    (X : ActualSharpCoreInput f k d δ word)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) :
    X.ordinaryCost ≤ actualSharpCostCap k T δ :=
  Nat.le_min.mpr ⟨X.ordinaryCost_le hcost, X.ordinaryCost_le_arity_cost hcost⟩

abbrev ActualCostCappedSharpAlphabet (f : DerivationTree →₀ ℝ)
    (k Dv T δ : ℕ) :=
  Σ p : Fin (k/2+1),
    SharpCleanAlphabet f p.val (k-2*p.val) (actualSharpCostCap k T δ)
      (ActualSharpCoreMetadata k Dv δ)

/-- Forget only the sharper ordinary-cost proof. -/
noncomputable def widenActualCostCappedAlphabet
    {f : DerivationTree →₀ ℝ} {k Dv T δ : ℕ}
    (z : ActualCostCappedSharpAlphabet f k Dv T δ) :
    ActualSharpAllAlphabet f k Dv T δ :=
  ⟨z.1, z.2.1,
    ⟨⟨z.2.2.1.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp z.2.2.1.property).2).trans (Nat.min_le_left _ _)⟩⟩,
      z.2.2.2⟩⟩

noncomputable def encodeActualCostCappedSharpCore
    {f : DerivationTree →₀ ℝ} {k d δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T)
    (X : ActualSharpCoreInput f k d δ word) :
    ActualCostCappedSharpAlphabet f k Dv T δ :=
  ⟨X.pairCount, X.cleanWord,
    ⟨⟨X.ordinaryWord, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, X.ordinaryCost_le_costCap hcost⟩⟩,
      (actualSharpUniversalMetadata hk hδ hvertex X, X.secondaryWord hδ), X.primaryWord⟩⟩

theorem widen_encodeActualCostCappedSharpCore
    {f : DerivationTree →₀ ℝ} {k d δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T)
    (X : ActualSharpCoreInput f k d δ word) :
    widenActualCostCappedAlphabet (encodeActualCostCappedSharpCore hk hδ hvertex hcost X) =
      encodeActualSharpCore hk hδ hvertex hcost X := rfl

theorem encodeActualCostCappedSharpCore_injective
    {f : DerivationTree →₀ ℝ} {k d δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) :
    Function.Injective (encodeActualCostCappedSharpCore (word := word)
      (d := d) hk hδ hvertex hcost) := by
  intro X Y hXY
  apply encodeActualSharpCore_injective hk hδ hvertex hcost
  exact congrArg widenActualCostCappedAlphabet hXY

noncomputable def actualCostCappedSharpWeight
    (f : DerivationTree →₀ ℝ) (γ : ℝ) {k Dv T δ : ℕ}
    (z : ActualCostCappedSharpAlphabet f k Dv T δ) : ℝ :=
  sharpCleanAlphabetWeight f γ z.2

theorem actualCostCappedSharpWeight_widen
    {f : DerivationTree →₀ ℝ} {k Dv T δ : ℕ} (γ : ℝ)
    (z : ActualCostCappedSharpAlphabet f k Dv T δ) :
    actualCostCappedSharpWeight f γ z =
      actualSharpAllWeight f γ (widenActualCostCappedAlphabet z) := rfl

theorem actualSharpInputWeight_le_costCapped_code
    {f : DerivationTree →₀ ℝ} {k d m δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ) (hd : 0 < d)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (X : ActualSharpCoreInput f k d δ word) :
    actualSharpInputWeight m X ≤ ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ) *
      actualCostCappedSharpWeight f γ (encodeActualCostCappedSharpCore hk hδ hvertex hcost X) := by
  rw [actualCostCappedSharpWeight_widen,widen_encodeActualCostCappedSharpCore]
  exact actualSharpInputWeight_le_code hk hδ hd hvertex hcost hcal hγ hγ1 X

/-- The actual stopped mass is dominated by the smaller fixed alphabet,
not by an assumed code or a caller-supplied reconstruction property. -/
theorem actualSharpTerminalMass_le_costCappedMass
    {f : DerivationTree →₀ ℝ} {k d m δ Dv T : ℕ}
    {word : Fin k → Bool × Bool} (hk : 0 < k) (hδ : 0 < δ) (hd : 0 < d)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) :
    actualSharpTerminalMass f k d m δ word ≤
      ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ) *
        sharpAllCleanCodeMass f γ k (actualSharpCostCap k T δ)
          (ActualSharpCoreMetadata k Dv δ) := by
  let cappedMetadataFintype : Fintype (ActualSharpCoreMetadata k Dv δ) := inferInstance
  let cappedFiberFintype : ∀ p : Fin (k/2+1),
      Fintype (SharpCleanAlphabet f p.val (k-2*p.val) (actualSharpCostCap k T δ)
        (ActualSharpCoreMetadata k Dv δ)) := fun _ => by
    unfold SharpCleanAlphabet
    infer_instance
  let : Fintype (ActualCostCappedSharpAlphabet f k Dv T δ) := by
    change Fintype (Σ p : Fin (k/2+1),
      SharpCleanAlphabet f p.val (k-2*p.val) (actualSharpCostCap k T δ)
        (ActualSharpCoreMetadata k Dv δ))
    exact Sigma.instFintype
  let enc : ActualSharpCoreInput f k d δ word →
      ActualCostCappedSharpAlphabet f k Dv T δ :=
    encodeActualCostCappedSharpCore hk hδ hvertex hcost
  let c : ℝ := (d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  rw [← sum_actualSharpInputWeight_eq_terminalMass]
  calc
    _ ≤ ∑ X : ActualSharpCoreInput f k d δ word,
        c*actualCostCappedSharpWeight f γ (enc X) := by
      apply Finset.sum_le_sum
      intro X _
      exact actualSharpInputWeight_le_costCapped_code hk hδ hd hvertex hcost hcal hγ hγ1 X
    _ = ∑ z ∈ Finset.univ.image enc, c*actualCostCappedSharpWeight f γ z := by
      rw [Finset.sum_image]
      exact fun X _ Y _ he => encodeActualCostCappedSharpCore_injective hk hδ hvertex hcost he
    _ ≤ ∑ z : ActualCostCappedSharpAlphabet f k Dv T δ,
        c*actualCostCappedSharpWeight f γ z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => mul_nonneg hc (sharpCleanAlphabetWeight_nonneg f (by linarith) z.2))
    _ = c*sharpAllCleanCodeMass f γ k (actualSharpCostCap k T δ)
        (ActualSharpCoreMetadata k Dv δ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_sigma]
      unfold sharpAllCleanCodeMass
      apply Finset.sum_congr rfl
      intro p _
      exact sum_sharpCleanAlphabetWeight_eq_mass f γ p.val (k-2*p.val)
        (actualSharpCostCap k T δ) (ActualSharpCoreMetadata k Dv δ)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `actual_terminal_radius` -/

section

/-! # Sharp radius for the actual stopped overlap/Wick sum -/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion

/-- This bound concerns actual supported terminal patterns, after their
actual finite Wick witness encoder and coefficient weights have been summed. -/
theorem actualSharpTerminalMass_scaled_le
    (f : DerivationTree →₀ ℝ) (hf : NonnegativeMoments.Separated f)
    {l K d m Dv T δ : ℕ} (hl0 : 0 < l) (hl : l ≤ K) (hd : 0 < d)
    (hδ : 0 < δ) (hcap : δ ≤ 2*K*T+1) (hT : 3*T ≤ Dv)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ A : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 f ≤ A)
    (hmeta : (4*(terminalMetadataBase K Dv : ℝ))^100 ≤ d)
    (word : Fin l → Bool × Bool) :
    (K+1 : ℝ)^(2*δ)*actualSharpTerminalMass f l d m δ word ≤
      (d : ℝ)*(1/4 : ℝ)^δ*(Real.sqrt (leadingVariance γ f)+
        ((3 : ℝ)^(3*Dv)/Real.sqrt d)*A)^l := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hcore := actualSharpTerminalMass_le_sharpAllCleanCodeMass hl0 hδ hd hvertex hcost
    hcal hγ hγ1 (word := word)
  have hb := sharp_terminal_scaled_radius f hf (by linarith : 0 ≤ γ) (by linarith : γ ≤ 1)
    hA hL1 hd1 hl hT (by omega : 1 ≤ δ) hcap hmeta
  calc
    _ ≤ (K+1 : ℝ)^(2*δ)*(((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ)*
        sharpAllCleanCodeMass f γ l (28*T*δ) (ActualSharpCoreMetadata l Dv δ)) :=
      mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = (d : ℝ)*(((K+1 : ℕ) : ℝ)^(2*δ)*((8 : ℝ)^δ/(d : ℝ)^δ*
        sharpAllCleanCodeMass f γ l (28*T*δ) (TerminalSharpMetadata l Dv δ))) := by
      simp only [Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ (d : ℝ)*((1/4 : ℝ)^δ*(Real.sqrt (leadingVariance γ f)+
        ((3 : ℝ)^(3*Dv)/Real.sqrt d)*A)^l) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d)
    _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
