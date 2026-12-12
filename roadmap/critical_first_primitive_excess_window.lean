import roadmap.critical_first_primitive_excess_count
import roadmap.critical_first_complete_window

/-! # The seven-fourths criterion on primitive positive-excess patterns

After removing a family of known physical cost, only distinct columns of
minimal remaining patterns enter the first-location count. The same moment
exponent serves the later activation and both vertical tests. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape ShortCollision OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window
private noncomputable abbrev power : ℝ := 201/100

/-- Physical cost of the removed part of the capped first-location excess. -/
def FirstExcessRemovalAt (D : FirstExcessCircleSelection) (ε : ℝ) (m : ℕ → ℕ)
    (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    |firstSelectedExcess ε d (m d) T g (fun w => firstUnpaidExcessPatterns ε d T w ∩ D ε d T w)| ≤
      L*(d:ℝ)^(-power)

/-- Count distinct columns of the chosen generators and control later activation. -/
def GeneratorExcessAndLaterEstimates (Q : FirstExcessCircleSelection) (ε : ℝ) (m : ℕ → ℕ)
    (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    firstSelectedExcessCircleCount d g (Q ε d T) ≤
      C*(d:ℝ)^(7547/4800:ℝ) ∧ LaterActivationWordsAt power C ε d (m d) f

/-- Use the primitive members of the physical complement as the generators. -/
abbrev PrimitiveExcessAndLaterEstimates (D : FirstExcessCircleSelection) :=
  GeneratorExcessAndLaterEstimates (fun {_} ε d T => firstPrimitiveExcessResidual ε d T (D ε d T))

/-- The complete first minimum and all strict coarsenings in the residual have
already been summed in this two-sided window criterion. -/
theorem seven_fourths_of_excess_generator_cover (D Q : FirstExcessCircleSelection)
    (valid : ∀ {f : DerivationTree →₀ ℝ} ε d T (w : Fin 16 → f.support) b, b ∈ Q ε d T w →
      5 ≤ dimensionDeficit _ b ∧ Nonempty (OverlapWickWitness b))
    (cover : ∀ {f : DerivationTree →₀ ℝ} ε d T (w : Fin 16 → f.support) p,
      p ∈ firstPrimitiveExcessResidual ε d T (D ε d T) w → ∃ b ∈ Q ε d T w, FirstPatternRefines b p)
    (drop : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (FirstExcessRemovalAt D))
    (horiz : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (GeneratorExcessAndLaterEstimates Q))
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  have hp : 2 < power := by norm_num [power]
  let τ := sevenFourthsMomentSlack power
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  apply seven_fourths_of_capped_eighth_above_two hp _ base
  · intro m c fam
    obtain ⟨M,hM,hh⟩ := unit fam
    exact VerticalPolynomial.reference_pairing_of_native_path hτ hu hhi.le (by norm_num) fam
      (VerticalPolynomial.native_path_of_unit_prefix hτ hu hhi.le fam hM hh)
  intro m c fam
  obtain ⟨C,hC,hh⟩ := horiz fam
  obtain ⟨L,hL,hl⟩ := drop fam
  obtain ⟨M,hM,hm⟩ := calibrated_first_complete_minimum hτ hu fam
  obtain ⟨B,hB,hb⟩ := calibrated_first_excess_of_generator_columns hτ hu fam
  let K := max C (M+L+B*(1+C))
  have hCK : C ≤ K := le_max_left ..
  refine ⟨K,hC.trans hCK,?_⟩
  filter_upwards [hh,hl,hm,hb,eventually_ge_atTop (1:ℕ)] with d hh hl hm hb hd
  let f := retainedWith τ c (witness hτ hu).size d
  let keep := HorizontalTasks.cappedTree τ d
  let g := f.filter keep
  let T := firstMomentTreeCutoff d
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz : (0:ℝ) < d := zero_lt_one.trans_le h1
  obtain ⟨columns,later⟩ := hh
  constructor
  · change firstUnpaidEighthWords τ d (m d) T g ≤ K*(d:ℝ)^(-power)
    rw [firstUnpaidEighthWords_eq_minimum_add_excess (show 0< d by omega),firstUnpaidMinimumPatterns_eq_half]
    have small := (abs_le.mp (hm keep T (firstUnpaidBarePatterns d) (fun _ => Finset.filter_subset _ _))).2
    have decay : M/(d:ℝ)^3 ≤ M*(d:ℝ)^(-power) := by
      rw [div_eq_mul_inv,←Real.rpow_ofNat (d:ℝ) 3,←Real.rpow_neg hz.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [power])) hM
    have ex := hb keep T (D τ d T) (Q τ d T) C (valid τ d T) (cover τ d T) columns
    let cost := |firstSelectedExcess τ d (m d) T g (fun w => firstUnpaidExcessPatterns τ d T w ∩ D τ d T w)|
    change cost ≤ L*(d:ℝ)^(-power) at hl
    change firstUnpaidExcessEighthWords τ d (m d) T g ≤ cost + B*(1+C)*(d:ℝ)^(-power) at ex
    have hex := ex.trans (add_le_add hl (le_refl (B*(1+C)*(d:ℝ)^(-power))))
    apply ((add_le_add (small.trans decay) hex).trans_eq (show _ = (M+L+B*(1+C))*(d:ℝ)^(-power) by ring)).trans
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hz.le _)
  · intro n hn hD
    exact (later n hn hD).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hz.le _)))
      (fun h => h.trans (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hz.le _)))

/-- The primitive residual itself is a sufficient set of generators. -/
theorem seven_fourths_of_primitive_excess_columns (D : FirstExcessCircleSelection)
    (drop : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (FirstExcessRemovalAt D))
    (horiz : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (PrimitiveExcessAndLaterEstimates D))
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_excess_generator_cover D
    (fun {_} ε d T => firstPrimitiveExcessResidual ε d T (D ε d T)) _ _ drop horiz base unit
  · intro f ε d T w b hb
    have h := Finset.sdiff_subset (Finset.inter_subset_right hb)
    have hw := (first_unpaid_excess_middle h).1
    simp only [firstUnpaidExcessPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at h
    obtain ⟨_,W,hW⟩ := h
    have gap : 4 < dimensionDeficit _ b := hW.2.1
    exact ⟨Int.add_one_le_iff.mpr gap,hw⟩
  · exact fun _ _ _ _ p h => ⟨p,h,le_rfl,le_rfl⟩

end EllipsoidFitting.Roadmap
