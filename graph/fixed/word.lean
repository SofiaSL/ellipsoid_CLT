import graph.overlap.reflection_steps
import graph.core.prefix_supported_streams
import graph.fixed.word_mixed_core_count
import graph.terminal.metadata_smallness
import graph.greedy.peak
import graph.positive.deficit
import graph.overlap.unreindex
import graph.ideal.trace_decomposition
import graph.greedy.actual_terminal_mass
import graph.positive.rank_one_inverse_error

/-!
# Word

This module collects the following parts, each in its own section:

- `word_aspect_binary`: The actual aspect weight pays the fixed-word binary row stream
- `word_terminal_mass`: Actual fixed-tree terminal Wick mass
- `word_trace_bound`: A dimension-uniform moment bound for a fixed proper graph word
- `word_deficit_mass`: A polynomial-per-deficit bound for each actual fixed-word fiber
- `word_deficit_tail`: Summing the actual fixed-word high-deficit tail
-/

/-! ## `word_aspect_binary` -/

section

/-!
# The actual aspect weight pays the fixed-word binary row stream

Every square class has two endpoint rows.  All remaining rows are middle,
and at most twice the actual dimension deficit are middle rows.  Thus for
aspect at most one half the entire `2^(totalCost/2)` regular-row entropy is
paid by the actual aspect weight, up to `2^deficit`.  This retains the literal
single-Wick label factor and has no exponential loss in the vertex budget.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

private theorem aspect_binary_power_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1/2)
    {K S M δ : ℕ} (hbalance : K=2*S+M) (hM : M≤2*δ) :
    ρ^S * (2 : ℝ)^(K/2) ≤ 2^δ := by
  have hhalf : K/2=S+M/2 := by omega
  have hcancel : (1/2 : ℝ)^S * (2 : ℝ)^S=1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ (1/2 : ℝ)^S * (2 : ℝ)^(K/2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρ1 S) (by positivity)
    _ = (2 : ℝ)^(M/2) := by rw [hhalf,pow_add,← mul_assoc,hcancel,one_mul]
    _ ≤ 2^δ := pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2) (by omega)

/-- The fixed-tree binary entropy cancels before any cost is replaced by
the maximum graph budget.  No graph coefficient or Wick count is inserted. -/
theorem actual_aspect_mul_binary_le {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (hp : overlapMoment d p≠0) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤1/2) :
    ρ^Nat.card (Quotient p.square) * (2 : ℝ)^((∑ i, (ts i).cost)/2) ≤
      2^(dimensionDeficit ts p).toNat := by
  have hm := middleSquares_total_le_twice_deficit ts d p hp
  have hmNat : (∑ i, (middleSquares p i).card) ≤ 2*(dimensionDeficit ts p).toNat := by omega
  exact aspect_binary_power_le hρ hρ1 (aspect_square_cost_balance ts d p hp) hmNat

namespace CorePhysical

/-- A single original Wick witness contributes its label factor, without
the contraction count which will instead be counted by the actual code. -/
theorem actualWickLabelFactor_le_actual_aspect {k : ℕ}
    (ts : Fin k → DerivationTree) {d m : ℕ} (hd : 0< d)
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p) :
    actualWickLabelFactor ts d m p ≤
      (d : ℝ)*((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient p.square) *
        (d : ℝ)^(-(dimensionDeficit ts p : ℝ)) := by
  let : Nonempty (OverlapWickWitness p) := ⟨W⟩
  have hc : 0 < (overlapContractionCount p : ℝ) := by
    have hn : 0 < Nat.card (OverlapWickWitness p) := Nat.card_pos
    rw [overlapWickWitness_card] at hn
    exact_mod_cast hn
  have hb := overlapWeight_le_dimensionDeficit ts (m := m) hd p
  rw [overlapWeight_eq_labelFactor_mul_contractionCount ts d m p] at hb
  exact (mul_le_mul_iff_left₀ hc).mp hb

/-- The only unweighted entropy depending on total original cost is paid
exactly by the actual aspect factor; what remains costs two per deficit. -/
theorem actualWickLabelFactor_mul_binary_le {k : ℕ}
    (ts : Fin k → DerivationTree) {d m : ℕ} (hd : 0< d)
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p)
    (hρ1 : (m : ℝ)/(d : ℝ)^2≤1/2) :
    actualWickLabelFactor ts d m p * (2 : ℝ)^((∑ i, (ts i).cost)/2) ≤
      (d : ℝ) * 2^(dimensionDeficit ts p).toNat / (d : ℝ)^(dimensionDeficit ts p).toNat := by
  have hp := overlapMoment_ne_zero_of_witness ts hd p W
  have hδ := dimensionDeficit_nonneg ts d p hp
  have he : (dimensionDeficit ts p : ℝ)=((dimensionDeficit ts p).toNat : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hδ).symm
  have haspect := actual_aspect_mul_binary_le ts d p hp
    (div_nonneg (Nat.cast_nonneg m) (sq_nonneg (d : ℝ))) hρ1
  calc
    _ ≤ ((d : ℝ)*((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient p.square) *
        (d : ℝ)^(-(dimensionDeficit ts p : ℝ))) *
          (2 : ℝ)^((∑ i, (ts i).cost)/2) :=
      mul_le_mul_of_nonneg_right (actualWickLabelFactor_le_actual_aspect ts hd p W) (by positivity)
    _ = (d : ℝ) *
        (((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient p.square) *
          (2 : ℝ)^((∑ i, (ts i).cost)/2)) * (d : ℝ)^(-(dimensionDeficit ts p : ℝ)) := by ring
    _ ≤ (d : ℝ) * 2^(dimensionDeficit ts p).toNat * (d : ℝ)^(-(dimensionDeficit ts p : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left haspect (Nat.cast_nonneg d))
        (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    _ = _ := by
      rw [he,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_natCast,div_eq_mul_inv]

end CorePhysical
end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `word_terminal_mass` -/

section

/-!
# Actual fixed-tree terminal Wick mass

All pattern and original Wick choices are counted by the actual mixed core
encoder.  Its binary cost factor is canceled against the actual aspect
weight before a graph budget is used.  The remaining factor is explicitly
polynomial in total original cost per unit of actual dimension deficit.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative

noncomputable local instance fixedWordTerminalWitnessFintype {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

abbrev FixedWordTerminalPattern {k : ℕ} (ts : Fin k → DerivationTree) (δ : ℕ) :=
  {p : TraceOverlapPattern (Shapes ts) // NoAdjacentFR p ∧ dimensionDeficit ts p=(δ : ℤ)}

abbrev FixedWordTerminalWick {k : ℕ} (ts : Fin k → DerivationTree) (δ : ℕ) :=
  Σ p : FixedWordTerminalPattern ts δ, OverlapWickWitness p.val

noncomputable def fixedWordTerminalMass {k : ℕ}
    (ts : Fin k → DerivationTree) (d m δ : ℕ) : ℝ :=
  ∑ p : FixedWordTerminalPattern ts δ, overlapWeight d m p.val

theorem fixedWordTerminalMass_eq_wick_sum {k : ℕ}
    (ts : Fin k → DerivationTree) (d m δ : ℕ) :
    fixedWordTerminalMass ts d m δ =
      ∑ X : FixedWordTerminalWick ts δ, actualWickLabelFactor ts d m X.1.val := by
  rw [Fintype.sum_sigma]
  unfold fixedWordTerminalMass
  apply Finset.sum_congr rfl
  intro p _
  change overlapWeight d m p.val = ∑ _ : OverlapWickWitness p.val, actualWickLabelFactor ts d m p.val
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    overlapWickWitness_card,overlapWeight_eq_labelFactor_mul_contractionCount ts d m p.val]
  ring

noncomputable def fixedWordTerminalToMixedInput {k d δ : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0< d) (hk : 0< k) (hδ : 0<δ)
    (X : FixedWordTerminalWick ts δ) : CoreGlobalFiniteInput ts (6*δ) (36*δ) := by
  have hp := overlapMoment_ne_zero_of_witness ts hd X.1.val X.2
  have hδp : 0< dimensionDeficit ts X.1.val := by rw [X.1.property.2]; exact_mod_cast hδ
  have hb := terminal_core_metadata_budgets ts d hk X.1.val hp X.1.property.1 hδp X.2
  have hnat : (dimensionDeficit ts X.1.val).toNat=δ := by rw [X.1.property.2]; simp
  exact ⟨⟨X.1.val,X.2⟩,X.1.property.1,by simpa only [hnat] using hb.1,
    by simpa only [hnat] using hb.2.1⟩

theorem fixedWordTerminalToMixedInput_injective {k d δ : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0< d) (hk : 0< k) (hδ : 0<δ) :
    Function.Injective (fixedWordTerminalToMixedInput ts hd hk hδ) := by
  rintro ⟨p,W⟩ ⟨q,V⟩ he
  have hpq : p=q := Subtype.ext (congrArg Sigma.fst (congrArg Subtype.val he))
  subst q
  have hWV : W=V := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val he)).2
  subst V
  rfl

noncomputable def fixedWordMetadataCount {k : ℕ}
    (ts : Fin k → DerivationTree) (δ : ℕ) : ℕ :=
  Nat.card (BoundedCoreMetadata ts (6*δ) (36*δ)) *
    (max 1 (Nat.card (FourierSlotOccurrence (Shapes ts))))^(1+4*(6*δ)+2*(36*δ)) *
      3^(4*(6*δ)+2*(36*δ))

theorem fixedWordTerminalWick_card_le {k d δ : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0< d) (hk : 0< k) (hδ : 0<δ) :
    Nat.card (FixedWordTerminalWick ts δ) ≤
      fixedWordMetadataCount ts δ * 2^((∑ i, (ts i).cost)/2) := by
  have h := (Nat.card_le_card_of_injective (fixedWordTerminalToMixedInput ts hd hk hδ)
    (fixedWordTerminalToMixedInput_injective ts hd hk hδ)).trans
      (fixedWordMixedInput_card_le ts hk (6*δ) (36*δ))
  simp only [square_occurrence_card_eq_total_cost] at h
  convert h using 1
  unfold fixedWordMetadataCount
  ring

/-- This is an actual stopped-pattern sum, not a supplied mass hypothesis.
The only budget-independent exponential is two per unit of deficit. -/
theorem fixedWordTerminalMass_le_metadata {k d m δ : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0< d) (hk : 0< k) (hδ : 0<δ)
    (hρ : (m : ℝ)/(d : ℝ)^2≤1/2) :
    fixedWordTerminalMass ts d m δ ≤
      ((d : ℝ)*2^δ/(d : ℝ)^δ) * (fixedWordMetadataCount ts δ : ℝ) := by
  classical
  let b : ℝ := (2 : ℝ)^((∑ i, (ts i).cost)/2)
  have hb : 0< b := by dsimp [b]; positivity
  let c : ℝ := (d : ℝ)*2^δ/(d : ℝ)^δ
  have hc : 0≤ c := by dsimp [c]; positivity
  have hcard : (Nat.card (FixedWordTerminalWick ts δ) : ℝ) ≤
      (fixedWordMetadataCount ts δ : ℝ)*b := by
    dsimp [b]
    exact_mod_cast fixedWordTerminalWick_card_le ts hd hk hδ
  apply (mul_le_mul_iff_left₀ hb).mp
  rw [fixedWordTerminalMass_eq_wick_sum,Finset.sum_mul]
  calc
    _ ≤ ∑ X : FixedWordTerminalWick ts δ, c := by
      apply Finset.sum_le_sum
      intro X _
      have h := actualWickLabelFactor_mul_binary_le ts hd X.1.val X.2 hρ
      have hnat : (dimensionDeficit ts X.1.val).toNat=δ := by rw [X.1.property.2]; simp
      simpa only [hnat] using h
    _ = (Nat.card (FixedWordTerminalWick ts δ) : ℝ)*c := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ ((fixedWordMetadataCount ts δ : ℝ)*b)*c := mul_le_mul_of_nonneg_right hcard hc
    _ = _ := by ring

def fixedWordCoreBase (R : ℕ) : ℕ := 2*(500*(R+1))^300

theorem fixedWordMetadataCount_le_polynomial {k : ℕ}
    (ts : Fin k → DerivationTree) {δ : ℕ} (hδ : 0<δ)
    (hcap : δ≤2*(∑ i, (ts i).cost)+1) :
    fixedWordMetadataCount ts δ ≤ ((500*((∑ i, (ts i).cost)+1))^300)^δ := by
  let R := ∑ i, (ts i).cost
  let B := 500*(R+1)
  have hB : 1≤ B := by dsimp [B]; omega
  have hR : max 1 R≤ B := by dsimp [B]; omega
  have h2R : max 1 (2*R)≤ B := by dsimp [B]; omega
  have h4R : max 1 (4*R)≤ B := by dsimp [B]; omega
  have he : 6*δ+1≤ B := by dsimp [R,B] at *; omega
  have hc : 36*δ+1≤ B := by dsimp [R,B] at *; omega
  have h4e : max 1 (4*(6*δ))≤ B := by dsimp [R,B] at *; omega
  have h3 : 3≤ B := by dsimp [B]; omega
  have hm := boundedCoreMetadata_card_le ts (6*δ) (36*δ)
  change Nat.card (BoundedCoreMetadata ts (6*δ) (36*δ)) ≤
    ((6*δ+1)*(max 1 R)^(2*(6*δ))*(max 1 (4*(6*δ)))^(2*(6*δ))) *
      ((36*δ+1)*(max 1 (2*R))^(2*(36*δ))) at hm
  have hmeta : Nat.card (BoundedCoreMetadata ts (6*δ) (36*δ)) ≤
      (B*B^(2*(6*δ))*B^(2*(6*δ)))*(B*B^(2*(36*δ))) := by
    apply hm.trans
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul he (Nat.pow_le_pow_left hR _))
        (Nat.pow_le_pow_left h4e _))
      (Nat.mul_le_mul hc (Nat.pow_le_pow_left h2R _))
  unfold fixedWordMetadataCount
  rw [original_slot_card_eq_four_total_cost]
  change Nat.card (BoundedCoreMetadata ts (6*δ) (36*δ)) *
      (max 1 (4*R))^(1+4*(6*δ)+2*(36*δ)) * 3^(4*(6*δ)+2*(36*δ)) ≤ _
  calc
    _ ≤ ((B*B^(2*(6*δ))*B^(2*(6*δ)))*(B*B^(2*(36*δ)))) *
        B^(1+4*(6*δ)+2*(36*δ)) * B^(4*(6*δ)+2*(36*δ)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hmeta (Nat.pow_le_pow_left h4R _))
        (Nat.pow_le_pow_left h3 _)
    _ = B^(3+288*δ) := by
      conv_lhs => simp only [← pow_succ',← pow_add]
      congr 1
      omega
    _ ≤ B^(300*δ) := Nat.pow_le_pow_right hB (by omega)
    _ = _ := by rw [pow_mul]

/-- A polynomial cost base per actual deficit controls the complete
fixed-tree terminal mass throughout the aspect window. -/
theorem fixedWordTerminalMass_le_polynomial {k d m δ : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0< d) (hk : 0< k) (hδ : 0<δ)
    (hcap : δ≤2*(∑ i, (ts i).cost)+1)
    (hρ : (m : ℝ)/(d : ℝ)^2≤1/2) :
    fixedWordTerminalMass ts d m δ ≤
      (d : ℝ)*((fixedWordCoreBase (∑ i, (ts i).cost) : ℝ)/d)^δ := by
  have hm := fixedWordTerminalMass_le_metadata ts hd hk hδ hρ
  have hp : (fixedWordMetadataCount ts δ : ℝ) ≤
      (((500*((∑ i, (ts i).cost)+1))^300 : ℕ) : ℝ)^δ := by
    exact_mod_cast fixedWordMetadataCount_le_polynomial ts hδ hcap
  calc
    _ ≤ ((d : ℝ)*2^δ/(d : ℝ)^δ) *
        (((500*((∑ i, (ts i).cost)+1))^300 : ℕ) : ℝ)^δ :=
      hm.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = _ := by
      simp only [fixedWordCoreBase,Nat.cast_mul,Nat.cast_ofNat,div_pow,mul_pow]
      ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `word_trace_bound` -/

section

/-!
# A dimension-uniform moment bound for a fixed proper graph word

The only size hypothesis is smallness of a polynomial in the total cost
divided by the dimension.  Actual stopped cores satisfy the mixed weighted
count from `fixed_word_terminal_mass`; every removed peak costs at most one
leading covariance.  A single four-letter original F/R/S word is counted
once.  No finite-word moment estimate is assumed.
-/

set_option maxRecDepth 4096

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative

private theorem fixedWord_sum_le_of_injective {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Injective f) (w : B → ℝ) (hw : ∀ b, 0≤ w b) :
    (∑ a, w (f a)) ≤ ∑ b, w b := by
  classical
  rw [← Finset.sum_image hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hw b)

set_option exponentiation.threshold 600 in
theorem fixedWordCoreBase_mono {R S : ℕ} (h : R≤ S) : fixedWordCoreBase R≤ fixedWordCoreBase S := by
  exact Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 500 (Nat.add_le_add_right h 1)) 300)

abbrev FixedWordStoppedPattern {k : ℕ} (ts : Fin k → DerivationTree) (d : ℕ) :=
  {p : TraceOverlapPattern (Shapes ts) // overlapMoment d p≠0 ∧ NoAdjacentFR p}

theorem fixedWordStopped_deficit_pos {k : ℕ} (ts : Fin k → DerivationTree)
    (d : ℕ) (hk : 0< k) (p : FixedWordStoppedPattern ts d) : 0< dimensionDeficit ts p.val := by
  have hnonneg := dimensionDeficit_nonneg ts d p.val p.property.1
  by_contra h
  have hzero : dimensionDeficit ts p.val=0 := by omega
  obtain ⟨i,j,hij,hF,hR⟩ := exists_adjacent_F_R_of_deficit_zero ts d hk p.val p.property.1 hzero
  exact p.property.2 i j hij ⟨hF,hR⟩

private noncomputable def stoppedDeficitEncode {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (hk : 0< k) (p : FixedWordStoppedPattern ts d) :
    Σ δ : Finset.Ico 1 (2*(∑ i, (ts i).cost)+2), FixedWordTerminalPattern ts δ.val := by
  let δ := (dimensionDeficit ts p.val).toNat
  have hpos := fixedWordStopped_deficit_pos ts d hk p
  have hcap := dimensionDeficit_toNat_le ts p.val
  refine ⟨⟨δ,Finset.mem_Ico.mpr ⟨by dsimp [δ]; omega,by dsimp [δ]; omega⟩⟩,
    ⟨p.val,p.property.2,?_⟩⟩
  dsimp [δ]
  omega

private theorem stoppedDeficitEncode_injective {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (hk : 0< k) :
    Function.Injective (stoppedDeficitEncode ts d hk) := by
  intro p q he
  apply Subtype.ext
  exact congrArg (fun z : Σ δ : Finset.Ico 1 (2*(∑ i, (ts i).cost)+2),
    FixedWordTerminalPattern ts δ.val => z.2.val) he

/-- All positive actual terminal deficits sum geometrically.  The size
hypothesis is polynomial in total cost, not exponential in a vertex budget. -/
theorem fixedWordStoppedMass_le_dimension {k d m R : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0< d) (hk : 0< k)
    (hcost : (∑ i, (ts i).cost)≤ R) (hρ : (m : ℝ)/(d : ℝ)^2≤1/2)
    (hsmall : (fixedWordCoreBase R : ℝ)/d≤1/2) :
    (∑ p : FixedWordStoppedPattern ts d, overlapWeight d m p.val) ≤ (d : ℝ) := by
  classical
  let I := Finset.Ico 1 (2*(∑ i, (ts i).cost)+2)
  let ratio : ℝ := (fixedWordCoreBase R : ℝ)/d
  have hratio0 : 0≤ ratio := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hratio1 : ratio<1 := by dsimp [ratio]; linarith
  have hbase : (fixedWordCoreBase (∑ i, (ts i).cost) : ℝ)/d≤ ratio :=
    div_le_div_of_nonneg_right (by exact_mod_cast fixedWordCoreBase_mono hcost) (Nat.cast_nonneg d)
  have hsum : (∑ p : FixedWordStoppedPattern ts d, overlapWeight d m p.val) ≤
      ∑ δ∈I, fixedWordTerminalMass ts d m δ := by
    have hi := fixedWord_sum_le_of_injective (stoppedDeficitEncode ts d hk)
      (stoppedDeficitEncode_injective ts d hk)
      (fun z : Σ δ : I, FixedWordTerminalPattern ts δ.val => overlapWeight d m z.2.val)
      (fun z => overlapWeight_nonneg d m z.2.val)
    change (∑ p : FixedWordStoppedPattern ts d, overlapWeight d m p.val) ≤ _ at hi
    apply hi.trans_eq
    rw [Fintype.sum_sigma]
    exact Finset.sum_coe_sort I (fun δ => fixedWordTerminalMass ts d m δ)
  calc
    _ ≤ ∑ δ∈I, (d : ℝ)*ratio^δ := by
      apply hsum.trans
      apply Finset.sum_le_sum
      intro δ hδ
      have hmem := Finset.mem_Ico.mp hδ
      have hb := fixedWordTerminalMass_le_polynomial (δ := δ) ts hd hk (by omega) (by omega) hρ
      exact hb.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbase δ)
          (Nat.cast_nonneg d))
    _ = (d : ℝ)*∑ δ∈I, ratio^δ := (Finset.mul_sum _ _ _).symm
    _ ≤ (d : ℝ)*(ratio/(1-ratio)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      simpa only [I,pow_one] using geom_sum_Ico_le_of_lt_one hratio0 hratio1
        (m := 1) (n := 2*(∑ i, (ts i).cost)+2)
    _ ≤ (d : ℝ)*1 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      apply (div_le_one (by linarith : 0<1-ratio)).mpr
      dsimp [ratio]
      linarith
    _ = _ := mul_one _

theorem proper_leadingCovariance_le_one {γ : ℝ} (hγ : 0≤γ) (hγ1 : γ≤1)
    (t u : DerivationTree) (hu : Cactus.Proper u) : Cactus.leadingCovariance γ t u≤1 := by
  have hb := Cactus.leadingCovariance_row_le hγ t {u} (by
    intro v hv
    have hvu : v=u := Finset.mem_singleton.mp hv
    simpa only [hvu] using hu)
  simp only [Finset.sum_singleton] at hb
  exact hb.trans (pow_le_one₀ hγ hγ1)

theorem adjacentSkip_cost_le {n : ℕ}
    (ts : Fin (n+2) → DerivationTree) (a : Fin (n+1)) :
    (∑ r : Fin n, (ts (adjacentSkip a r)).cost) ≤ ∑ i, (ts i).cost := by
  classical
  rw [← Finset.sum_image (f := fun i => (ts i).cost)
    (adjacentSkip_strictMono a).injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => Nat.zero_le _)

private theorem greedyTerminalPattern_weight_le_all {k d m : ℕ}
    (ts : Fin k → DerivationTree) (word : Fin k → Bool × Bool) :
    (∑ p : GreedyTerminalPattern ts d word, overlapWeight d m p.val) ≤
      ∑ p : TraceOverlapPattern (Shapes ts), overlapWeight d m p :=
  fixedWord_sum_le_of_injective Subtype.val Subtype.val_injective
    (overlapWeight d m) (overlapWeight_nonneg d m)

/-- Each original full step word contributes at most d.  All graph isos
are already paid by exact peak covariance sums, not by independent counts. -/
theorem fixedWord_greedyCode_mass_le_dimension {d m R : ℕ} (hd : 0< d)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0≤γ) (hγ1 : γ≤1)
    (hsmall : (fixedWordCoreBase R : ℝ)/d≤1/2) :
    ∀ k : ℕ, 0< k → ∀ (ts : Fin k → DerivationTree),
      (∀ i, Cactus.Proper (ts i)) → (∑ i, (ts i).cost)≤ R →
      ∀ word : Fin k → Bool × Bool,
        (∑ c : GreedyPeakWordCode d k ts word, greedyPeakWordWeight d m k ts word c) ≤ (d : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk ts hproper hcost word
    rcases k with _ | k
    · omega
    rcases k with _ | k
    · let : IsEmpty (GreedyPeakWordCode d 1 ts word) := ⟨fun p =>
        p.property.1 (encoded_singleton_overlapMoment_eq_zero ts d p.val)⟩
      simp only [Finset.univ_eq_empty,Finset.sum_empty]
      positivity
    rcases k with _ | n
    · have hbase : (∑ c : GreedyPeakWordCode d 2 ts word,
          greedyPeakWordWeight d m 2 ts word c) =
          ∑ p : GreedyTerminalPattern ts d word, overlapWeight d m p.val := by
        apply Fintype.sum_equiv
          (show GreedyPeakWordCode d 2 ts word ≃ GreedyTerminalPattern ts d word
            from Equiv.refl _)
        intro p
        rfl
      rw [hbase]
      calc
        _ ≤ ∑ p : TraceOverlapPattern (Shapes ts), overlapWeight d m p :=
          greedyTerminalPattern_weight_le_all ts word
        _ ≤ (d : ℝ)*Cactus.leadingCovariance γ (ts 0) (ts 1) :=
          sum_overlapWeight_two_encoded_le ts hd hcal.le
        _ ≤ (d : ℝ)*1 := mul_le_mul_of_nonneg_left
          (proper_leadingCovariance_le_one hγ hγ1 (ts 0) (ts 1) (hproper 1)) (Nat.cast_nonneg d)
        _ = _ := mul_one _
    · cases ha : greedyFRPeak word with
      | none =>
        rw [sum_greedyPeakWordWeight_none ts d m word ha]
        have hsubset : (∑ p : GreedyTerminalPattern ts d word, overlapWeight d m p.val) ≤
            ∑ p : FixedWordStoppedPattern ts d, overlapWeight d m p.val := by
          let f : GreedyTerminalPattern ts d word → FixedWordStoppedPattern ts d := fun p =>
            ⟨p.val,p.property.1,greedyTerminalPattern_noAdjacent_of_none ts d word ha p⟩
          have hf : Function.Injective f := by
            intro p q he
            have hval := congrArg (fun r : FixedWordStoppedPattern ts d => r.val) he
            exact Subtype.ext hval
          exact fixedWord_sum_le_of_injective f hf (fun p => overlapWeight d m p.val)
            (fun p => overlapWeight_nonneg d m p.val)
        exact hsubset.trans (fixedWordStoppedMass_le_dimension ts hd (by omega) hcost
          (by rw [hcal]; linarith) hsmall)
      | some a =>
        rw [sum_greedyPeakWordWeight_some ts d m word a ha hcal]
        have hchild := ih (n+1) (by omega) (by omega) (fun r => ts (adjacentSkip a r))
          (fun r => hproper (adjacentSkip a r)) ((adjacentSkip_cost_le ts a).trans hcost)
          (fun r => word (adjacentSkip a r))
        calc
          _ ≤ Cactus.leadingCovariance γ (ts a.castSucc) (ts a.succ)*(d : ℝ) :=
            mul_le_mul_of_nonneg_left hchild (Cactus.leadingCovariance_nonneg hγ _ _)
          _ ≤ 1*(d : ℝ) := mul_le_mul_of_nonneg_right
            (proper_leadingCovariance_le_one hγ hγ1 _ _ (hproper a.succ)) (Nat.cast_nonneg d)
          _ = _ := one_mul _

/-- The actual Gaussian moment of a fixed proper word has a uniform
four-per-original-factor bound under explicit polynomial size smallness. -/
theorem integral_fixed_proper_word_trace_le {k d m R : ℕ}
    (ts : Fin k → DerivationTree) (hk : 0< k) (hd : 0< d)
    (hproper : ∀ i, Cactus.Proper (ts i)) (hcost : (∑ i, (ts i).cost)≤ R)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0≤γ) (hγ1 : γ≤1)
    (hsmall : (fixedWordCoreBase R : ℝ)/d≤1/2) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i => (Cactus.encode (ts i)).toShape.matrix v)).prod.trace
        ∂gaussianSample d m) ≤ (d : ℝ)*4^k := by
  classical
  rw [integral_matrixProduct_trace_overlap _ hk]
  have hnonzero : (∑ p : TraceOverlapPattern (Shapes ts), overlapWeight d m p) =
      ∑ p : GreedyNonzeroPattern ts d, overlapWeight d m p.val := by
    let U : Finset (TraceOverlapPattern (Shapes ts)) := Finset.univ.filter (fun p => overlapMoment d p≠0)
    have hsum : (∑ p : TraceOverlapPattern (Shapes ts), overlapWeight d m p) =
        ∑ p∈U, overlapWeight d m p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hm : overlapMoment d p=0 := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      exact overlapWeight_eq_zero_of_moment_eq_zero d m p hm
    rw [hsum]
    exact Finset.sum_subtype _ (by intro p; simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]) _
  rw [hnonzero]
  calc
    _ ≤ ∑ word : Fin k → Bool × Bool, ∑ c : GreedyPeakWordCode d k ts word,
        greedyPeakWordWeight d m k ts word c := sum_nonzeroOverlap_weight_le_greedyPeakWordCodes hd ts
    _ ≤ ∑ _word : Fin k → Bool × Bool, (d : ℝ) :=
      Finset.sum_le_sum (fun word _ => fixedWord_greedyCode_mass_le_dimension hd hcal hγ hγ1 hsmall
        k hk ts hproper hcost word)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
        Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul]
      norm_num
      ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `word_deficit_mass` -/

section

/-! # A polynomial-per-deficit bound for each actual fixed-word fiber -/

set_option maxRecDepth 4096

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

private theorem deficit_sum_le_of_injective {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Injective f) (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) :
    (∑ a, w (f a)) ≤ ∑ b, w b := by
  classical
  rw [← Finset.sum_image hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hw b)

/-- The natural deficit cap may be removed: the fibers above it are empty. -/
theorem fixedWordTerminalMass_le_polynomial_all {k d m δ : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0 < d) (hk : 0 < k) (hδ : 0 < δ)
    (hρ : (m : ℝ)/(d : ℝ)^2 ≤ 1/2) :
    fixedWordTerminalMass ts d m δ ≤
      (d : ℝ)*((fixedWordCoreBase (∑ i, (ts i).cost) : ℝ)/d)^δ := by
  classical
  by_cases hcap : δ ≤ 2*(∑ i, (ts i).cost)+1
  · exact fixedWordTerminalMass_le_polynomial ts hd hk hδ hcap hρ
  · let : IsEmpty (FixedWordTerminalPattern ts δ) := ⟨fun p => by
      have hb := dimensionDeficit_toNat_le ts p.val
      rw [p.property.2] at hb
      simp only [Int.toNat_natCast] at hb
      omega⟩
    simp only [fixedWordTerminalMass,Finset.univ_eq_empty,Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg d)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)) δ)

/-- Exact peak covariance preserves the actual deficit, so the stopped
polynomial-per-deficit estimate propagates to each original step word. -/
theorem fixedWord_greedyDeficit_mass_le {d m R δ : ℕ} (hd : 0 < d) (hδ : 0 < δ)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∀ k : ℕ, 0 < k → ∀ (ts : Fin k → DerivationTree),
      (∀ i, Cactus.Proper (ts i)) → (∑ i, (ts i).cost) ≤ R →
      ∀ word : Fin k → Bool × Bool,
        (∑ c : GreedyDeficitWordCode d k ts word (δ : ℤ),
          greedyPeakWordWeight d m k ts word c.val) ≤
            (d : ℝ)*((fixedWordCoreBase R : ℝ)/d)^δ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk ts hproper hcost word
    by_cases hs : k ≤ 2
    · let := greedyDeficitWordCode_isEmpty_small hk hs ts d word
        (by exact_mod_cast hδ : (0 : ℤ) < (δ : ℤ))
      simp only [Finset.univ_eq_empty,Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg d)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)) δ)
    · rcases k with _ | k
      · omega
      rcases k with _ | k
      · omega
      rcases k with _ | n
      · omega
      cases ha : greedyFRPeak word with
      | none =>
        rw [sum_greedyDeficitWordWeight_none ts d m word ha (δ : ℤ)]
        let f : {p : GreedyTerminalPattern ts d word // dimensionDeficit ts p.val = (δ : ℤ)} →
            FixedWordTerminalPattern ts δ := fun p =>
          ⟨p.val.val,greedyTerminalPattern_noAdjacent_of_none ts d word ha p.val,p.property⟩
        have hf : Function.Injective f := by
          intro p q he
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun r : FixedWordTerminalPattern ts δ => r.val) he
        have hb := deficit_sum_le_of_injective f hf
          (fun p : FixedWordTerminalPattern ts δ => overlapWeight d m p.val)
          (fun p => overlapWeight_nonneg d m p.val)
        change (∑ p : {p : GreedyTerminalPattern ts d word // dimensionDeficit ts p.val = (δ : ℤ)},
          overlapWeight d m p.val.val) ≤ fixedWordTerminalMass ts d m δ at hb
        apply hb.trans
        apply (fixedWordTerminalMass_le_polynomial_all ts hd (by omega) hδ
          (by rw [hcal]; linarith)).trans
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
        exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_le_div_of_nonneg_right (by exact_mod_cast fixedWordCoreBase_mono hcost)
            (Nat.cast_nonneg d)) δ
      | some a =>
        rw [sum_greedyDeficitWordWeight_some ts d m word a ha (δ : ℤ) hcal]
        have hchild := ih (n+1) (by omega) (by omega) (fun r => ts (adjacentSkip a r))
          (fun r => hproper (adjacentSkip a r)) ((adjacentSkip_cost_le ts a).trans hcost)
          (fun r => word (adjacentSkip a r))
        calc
          _ ≤ Cactus.leadingCovariance γ (ts a.castSucc) (ts a.succ) *
              ((d : ℝ)*((fixedWordCoreBase R : ℝ)/d)^δ) :=
            mul_le_mul_of_nonneg_left hchild (Cactus.leadingCovariance_nonneg hγ _ _)
          _ ≤ 1*((d : ℝ)*((fixedWordCoreBase R : ℝ)/d)^δ) :=
            mul_le_mul_of_nonneg_right (proper_leadingCovariance_le_one hγ hγ1 _ _ (hproper a.succ))
              (mul_nonneg (Nat.cast_nonneg d)
                (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)) δ))
          _ = _ := one_mul _

/-- A bound on the literal nonzero same-deficit overlap fiber, with a
single four-letter F/R/S word cost for each original graph factor. -/
theorem fixedWord_actual_deficit_mass_le {k d m R δ : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0 < d) (hk : 0 < k) (hδ : 0 < δ)
    (hproper : ∀ i, Cactus.Proper (ts i)) (hcost : (∑ i, (ts i).cost) ≤ R)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∑ p : GreedyNonzeroDeficitPattern ts d (δ : ℤ), overlapWeight d m p.val) ≤
      (d : ℝ)*4^k*((fixedWordCoreBase R : ℝ)/d)^δ := by
  classical
  have hb := sum_actual_deficit_weight_le_sparse_greedyPeakWordCodes (m := m) hd ts
    (δ : ℤ) Finset.univ (fun p => Finset.mem_univ _)
  calc
    _ ≤ ∑ word : Fin k → Bool × Bool,
        (d : ℝ)*((fixedWordCoreBase R : ℝ)/d)^δ := by
      apply hb.trans
      apply Finset.sum_le_sum
      intro word _
      exact fixedWord_greedyDeficit_mass_le hd hδ hcal hγ hγ1 k hk ts hproper hcost word
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_prod,
        Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `word_deficit_tail` -/

section

/-! # Summing the actual fixed-word high-deficit tail -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion CorePhysical

/-- The coarse cost factor is polynomial per deficit. The original word
coefficients occur at the original arity, without an exponential in D. -/
theorem actualDeficitCoefficientSum_fixed_word_le {d m K D δ : ℕ}
    (hd : 0 < d) (hK : 0 < K) (hδ : 0 < δ) (f : DerivationTree →₀ ℝ)
    (hproper : ∀ t ∈ f.support, Cactus.Proper t)
    (hcost : ∀ t ∈ f.support, t.cost ≤ D)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    actualDeficitCoefficientSum f d m K δ ≤
      (d : ℝ)*(4*finiteCoefficientL1 f)^K*((fixedWordCoreBase (K*D) : ℝ)/d)^δ := by
  classical
  unfold actualDeficitCoefficientSum
  calc
    _ ≤ ∑ word : Fin K → f.support, (∏ i, |f (word i).val|) *
        ((d : ℝ)*4^K*((fixedWordCoreBase (K*D) : ℝ)/d)^δ) := by
      apply Finset.sum_le_sum
      intro word _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => abs_nonneg _))
      apply fixedWord_actual_deficit_mass_le (fun i => (word i).val) hd hK hδ
        (fun i => hproper _ (word i).property) _ hcal hγ hγ1
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcost _ (word i).property)
    _ = _ := by
      rw [← Finset.sum_mul,NormalizedCoefficients.sum_word_abs_coefficients_eq_l1_pow]
      rw [mul_pow]
      ring

/-- An arbitrary finite tail of literal actual overlap deficits. This is
useful when a fixed fractional excess above q pays the polynomial factor. -/
theorem actualDeficitCoefficientSum_fixed_word_tail_le {d m K D r N : ℕ}
    (hd : 0 < d) (hK : 0 < K) (hr : 0 < r) (f : DerivationTree →₀ ℝ)
    (hproper : ∀ t ∈ f.support, Cactus.Proper t)
    (hcost : ∀ t ∈ f.support, t.cost ≤ D)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsmall : (fixedWordCoreBase (K*D) : ℝ)/d ≤ 1/2) :
    (∑ δ ∈ Finset.Ico r N, actualDeficitCoefficientSum f d m K δ) ≤
      2*(d : ℝ)*(4*finiteCoefficientL1 f)^K*((fixedWordCoreBase (K*D) : ℝ)/d)^r := by
  let x : ℝ := (fixedWordCoreBase (K*D) : ℝ)/d
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hgeom : (∑ δ ∈ Finset.Ico r N, x^δ) ≤ 2*x^r := by
    have hh := geom_sum_Ico_le_of_lt_one hx (by dsimp [x] at *; linarith : x < 1)
      (m := r) (n := N)
    apply hh.trans
    apply (div_le_iff₀ (by linarith : 0 < 1-x)).mpr
    nlinarith [pow_nonneg hx r]
  calc
    _ ≤ ∑ δ ∈ Finset.Ico r N, (d : ℝ)*(4*finiteCoefficientL1 f)^K*x^δ := by
      apply Finset.sum_le_sum
      intro δ hδ
      exact actualDeficitCoefficientSum_fixed_word_le hd hK
        (by have := (Finset.mem_Ico.mp hδ).1; omega) f hproper hcost hcal hγ hγ1
    _ = (d : ℝ)*(4*finiteCoefficientL1 f)^K*(∑ δ ∈ Finset.Ico r N, x^δ) := by
      simp only [Finset.mul_sum]
    _ ≤ (d : ℝ)*(4*finiteCoefficientL1 f)^K*(2*x^r) :=
      mul_le_mul_of_nonneg_left hgeom (by
        apply mul_nonneg (Nat.cast_nonneg d)
        exact pow_nonneg (mul_nonneg (by norm_num) (finiteCoefficientL1_nonneg f)) K)
    _ = _ := by dsimp [x]; ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
