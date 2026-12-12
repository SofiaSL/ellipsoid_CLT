import graph.offdiag.gram.refinement_mass
import graph.offdiag.gram.active_sample_support

/-!
# Minimal

This module collects the following parts, each in its own section:

- `mass`: Actual Gram configurations reduce to their generated Wick minima
- `class_labels`: Exact numerical labels over the generated Gram Wick minimum
- `defect_series`: Exact nonnegative-defect series of genuine Gram Wick minima
-/

/-! ## `mass` -/

section

/-! # Actual Gram configurations reduce to their generated Wick minima

The same original colored mate permutation is retained. All extra sample
and coordinate coincidences are summed by their genuine weighted deficit.
No leading-pattern or spectral estimate is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramExtensions

noncomputable local instance gramMassPairingFintype {k : ℕ}
    (p : GramWickPattern k) : Fintype (GramPatternPairing p) := Fintype.ofFinite _

abbrev GramPatternConfiguration (k : ℕ) := Σ p : GramWickPattern k,GramPatternPairing p

abbrev GramMinimalConfiguration (k : ℕ) :=
  Σ p : GramWickPattern k,{W : GramPatternPairing p // gramMinimalPattern W=p}

noncomputable instance gramMinimalConfigurationFintype (k : ℕ) :
    Fintype (GramMinimalConfiguration k) := Fintype.ofFinite _

abbrev GramPatternExtensions {k : ℕ} (p0 : GramWickPattern k) :=
  {p : GramWickPattern k // p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate}

noncomputable def gramMinimalCore {k : ℕ} (A : GramPatternConfiguration k) :
    GramMinimalConfiguration k :=
  ⟨gramMinimalPattern A.2,gramMinimalPairing A.2,
    gramMinimalPattern_eq_of_pairing_eq (gramMinimalPairing A.2) A.2 rfl⟩

theorem gramMinimalCore_raw {k : ℕ} (A : GramPatternConfiguration k) :
    (gramMinimalCore A).2.val.val=A.2.val := rfl

theorem gramMinimalCore_le {k : ℕ} (A : GramPatternConfiguration k) :
    (gramMinimalCore A).1.sample ≤ A.1.sample ∧
      (gramMinimalCore A).1.coordinate ≤ A.1.coordinate :=
  ⟨gramSampleSetoid_le A.2,gramCoordinateSetoid_le A.2⟩

noncomputable def decomposeGramConfiguration {k : ℕ} (A : GramPatternConfiguration k) :
    Σ C : GramMinimalConfiguration k,GramPatternExtensions C.1 :=
  ⟨gramMinimalCore A,A.1,gramMinimalCore_le A⟩

def gramConfigurationData {k : ℕ} (A : GramPatternConfiguration k) :
    GramWickPattern k × GramRawPairing k := ⟨A.1,A.2.val⟩

theorem gramConfigurationData_injective {k : ℕ} :
    Function.Injective (gramConfigurationData (k := k)) := by
  rintro ⟨p,W⟩ ⟨q,V⟩ h
  have hp : p=q := congrArg Prod.fst h
  subst q
  have hraw : W.val=V.val := congrArg Prod.snd h
  have hW : W=V := Subtype.ext hraw
  subst V
  rfl

def decomposedGramConfigurationData {k : ℕ}
    (A : Σ C : GramMinimalConfiguration k,GramPatternExtensions C.1) :
    GramWickPattern k × GramRawPairing k := ⟨A.2.val,A.1.2.val.val⟩

theorem decomposeGramConfiguration_injective {k : ℕ} :
    Function.Injective (decomposeGramConfiguration (k := k)) := by
  intro A B h
  apply gramConfigurationData_injective
  exact congrArg decomposedGramConfigurationData h

theorem gramMinimalConfiguration_pattern_determined {k : ℕ}
    (A B : GramMinimalConfiguration k) (hraw : A.2.val.val=B.2.val.val) : A.1=B.1 := by
  rw [←A.2.property,←B.2.property]
  exact gramMinimalPattern_eq_of_pairing_eq A.2.val B.2.val hraw

def gramMinimalConfigurationRaw {k : ℕ} (A : GramMinimalConfiguration k) :
    GramRawPairing k := A.2.val.val

theorem gramMinimalConfigurationRaw_injective {k : ℕ} :
    Function.Injective (gramMinimalConfigurationRaw (k := k)) := by
  rintro ⟨p,W,hW⟩ ⟨q,V,hV⟩ h
  have hp : p=q := gramMinimalConfiguration_pattern_determined ⟨p,W,hW⟩ ⟨q,V,hV⟩ h
  subst q
  have hWV : W=V := Subtype.ext h
  subst V
  rfl

noncomputable def gramPowerPatternWeight {k : ℕ}
    (p : GramWickPattern k) (ρ : ℝ) (d : ℕ) : ℝ :=
  ρ^Nat.card (Quotient p.sample)*(d : ℝ)^(2-gramDimensionDeficit p)

noncomputable def gramConfigurationMass (k : ℕ) (ρ : ℝ) (d : ℕ) : ℝ :=
  ∑ A : GramPatternConfiguration k,gramPowerPatternWeight A.1 ρ d

noncomputable def gramMinimalMass (k : ℕ) (ρ : ℝ) (d : ℕ) : ℝ :=
  ∑ C : GramMinimalConfiguration k,gramPowerPatternWeight C.1 ρ d

theorem gramConfigurationMass_le_twice_minimal {k d : ℕ} (ρ : ℝ)
    (hρ : 1/8 ≤ ρ) (hd : 0 < d) (hsize : 16*(max 2 (occurrencePool k))^3 ≤ d) :
    gramConfigurationMass k ρ d ≤ 2*gramMinimalMass k ρ d := by
  classical
  let (p0 : GramWickPattern k) : Fintype (GramPatternExtensions p0) := Fintype.ofFinite _
  let E := Σ C : GramMinimalConfiguration k,GramPatternExtensions C.1
  let f : E → ℝ := fun X => gramPowerPatternWeight X.2.val ρ d
  have hρ0 : 0 ≤ ρ := by linarith
  have hf (X : E) : 0 ≤ f X :=
    mul_nonneg (pow_nonneg hρ0 _) (zpow_nonneg (Nat.cast_nonneg d) _)
  have hinj := decomposeGramConfiguration_injective (k := k)
  have hsub (C : GramMinimalConfiguration k) :
      (∑ p : GramPatternExtensions C.1,gramPowerPatternWeight p.val ρ d) ≤
        2*gramPowerPatternWeight C.1 ρ d := by
    have heq : (∑ p : GramPatternExtensions C.1,gramPowerPatternWeight p.val ρ d)=
        ∑ p : GramWickPattern k,if C.1.sample ≤ p.sample ∧ C.1.coordinate ≤ p.coordinate
          then gramPowerPatternWeight p ρ d else 0 := by
      symm
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _
        (p := fun p : GramWickPattern k => C.1.sample ≤ p.sample ∧ C.1.coordinate ≤ p.coordinate)
        (F := inferInstance) (by simp) _
    rw [heq]
    exact gram_refinement_weight_mass_le_two_of_size C.1 ρ hρ hd hsize
  calc
    _ = ∑ A : GramPatternConfiguration k,f (decomposeGramConfiguration A) := rfl
    _ = ∑ X∈Finset.univ.image (decomposeGramConfiguration (k := k)),f X := by
      rw [Finset.sum_image]
      intro A _ B _ h
      exact hinj h
    _ ≤ ∑ X : E,f X := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun X _ _ => hf X)
    _ = ∑ C : GramMinimalConfiguration k,
        ∑ p : GramPatternExtensions C.1,gramPowerPatternWeight p.val ρ d := by
      rw [Fintype.sum_sigma]
    _ ≤ ∑ C : GramMinimalConfiguration k,2*gramPowerPatternWeight C.1 ρ d :=
      Finset.sum_le_sum (fun C _ => hsub C)
    _ = _ := by rw [←Finset.mul_sum];rfl

/-- The actual trace is bounded using descending factorials on full kernels,
then sparse extensions of generated minima. -/
theorem integral_offdiagGram_trace_pow_le_twice_minimal {k d m : ℕ}
    (hk : 0 < k) (hd : 0 < d) (hρ : 1/8 ≤ (m : ℝ)/(d : ℝ)^2)
    (hsize : 16*(max 2 (occurrencePool k))^3 ≤ d) :
    (∫ v : Fin m → Fin d → ℝ,(offdiagGram v^k).trace ∂gaussianSample d m) ≤
      2*gramMinimalMass k ((m : ℝ)/(d : ℝ)^2) d := by
  apply le_trans ?_ (gramConfigurationMass_le_twice_minimal _ hρ hd hsize)
  rw [integral_offdiagGram_trace_pow_eq_pattern_sum hk]
  unfold gramConfigurationMass
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro p _
  have h := normalized_gram_label_weight_le_ratio (m := m) p hd
  have hmul := mul_le_mul_of_nonneg_right h
    (show (0 : ℝ) ≤ Nat.card (GramPatternPairing p) by positivity)
  simpa only [gramPatternWeight,gramPowerPatternWeight,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,mul_assoc,mul_comm,mul_left_comm]
    using hmul

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `class_labels` -/

section

/-! # Exact numerical labels over the generated Gram Wick minimum

Sample class labels are arbitrary functions. Coordinate class labels need
only preserve the two unequal ports of every original Gram edge. Thus this
regrouping includes every numerical coalescence exactly and retains the
same original colored mate permutation throughout.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

noncomputable local instance gramCoalescenceQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev GramCoordinateClassLabels {k : ℕ} (p : GramWickPattern k) (d : ℕ) :=
  {c : Quotient p.coordinate → Fin d //
    ∀e,c (Quotient.mk p.coordinate (e,0))≠c (Quotient.mk p.coordinate (e,1))}

abbrev GramMinimalClassLabels {k : ℕ} (p : GramWickPattern k) (d m : ℕ) :=
  (Quotient p.sample → Fin m) × GramCoordinateClassLabels p d

noncomputable instance gramCoordinateClassLabelsFintype {k : ℕ}
    (p : GramWickPattern k) (d : ℕ) : Fintype (GramCoordinateClassLabels p d) := Fintype.ofFinite _

noncomputable instance gramMinimalClassLabelsFintype {k : ℕ}
    (p : GramWickPattern k) (d m : ℕ) : Fintype (GramMinimalClassLabels p d m) := Fintype.ofFinite _

def gramClassLabelsToLabeling {k d m : ℕ} {p : GramWickPattern k}
    (L : GramMinimalClassLabels p d m) : GramWickLabeling k d m where
  sample x := L.1 (Quotient.mk p.sample x)
  coordinate x := L.2.val (Quotient.mk p.coordinate x)
  coordinate_distinct := L.2.property

theorem gramClassLabelsToLabeling_injective {k d m : ℕ} (p : GramWickPattern k) :
    Function.Injective (gramClassLabelsToLabeling (p := p) (d := d) (m := m)) := by
  intro L K h
  apply Prod.ext
  · funext C
    induction C using Quotient.inductionOn with
    | h x => exact congrFun (congrArg GramWickLabeling.sample h) x
  · apply Subtype.ext
    funext C
    induction C using Quotient.inductionOn with
    | h x => exact congrFun (congrArg GramWickLabeling.coordinate h) x

/-- The same raw original pairing is valid under arbitrary compatible
class labels; label coincidences introduce no new pairing choices. -/
def gramClassLabelsPairing {k d m : ℕ} {p : GramWickPattern k}
    (L : GramMinimalClassLabels p d m) (W : GramPatternPairing p) :
    GramPatternPairing (gramClassLabelsToLabeling L).pattern := by
  refine ⟨W.val,?_⟩
  intro x
  apply Prod.ext
  · apply Quotient.sound
    exact congrArg L.1 (congrArg Prod.fst (W.property x))
  · apply Quotient.sound
    exact congrArg L.2.val (congrArg Prod.snd (W.property x))

abbrev GramLabeledConfiguration (k d m : ℕ) :=
  Σ l : GramWickLabeling k d m,GramPatternPairing l.pattern

abbrev GramMinimalLabeledConfiguration (k d m : ℕ) :=
  Σ C : GramMinimalConfiguration k,GramMinimalClassLabels C.1 d m

noncomputable instance gramLabeledConfigurationFintype (k d m : ℕ) :
    Fintype (GramLabeledConfiguration k d m) := Fintype.ofFinite _

noncomputable instance gramMinimalLabeledConfigurationFintype (k d m : ℕ) :
    Fintype (GramMinimalLabeledConfiguration k d m) := Fintype.ofFinite _

def gramLabeledConfigurationData {k d m : ℕ} (A : GramLabeledConfiguration k d m) :
    GramWickLabeling k d m × GramRawPairing k := ⟨A.1,A.2.val⟩

theorem gramLabeledConfigurationData_injective {k d m : ℕ} :
    Function.Injective (gramLabeledConfigurationData (k := k) (d := d) (m := m)) := by
  rintro ⟨l,W⟩ ⟨j,V⟩ h
  have hl : l=j := congrArg Prod.fst h
  subst j
  have hv : W=V := Subtype.ext (congrArg Prod.snd h)
  subst V
  rfl

def gramMinimalLabelsToConfiguration {k d m : ℕ}
    (X : GramMinimalLabeledConfiguration k d m) : GramLabeledConfiguration k d m :=
  ⟨gramClassLabelsToLabeling X.2,gramClassLabelsPairing X.2 X.1.2.val⟩

theorem gramMinimalLabelsToConfiguration_raw {k d m : ℕ}
    (X : GramMinimalLabeledConfiguration k d m) :
    (gramMinimalLabelsToConfiguration X).2.val=gramMinimalConfigurationRaw X.1 := rfl

theorem gramMinimalLabelsToConfiguration_injective {k d m : ℕ} :
    Function.Injective (gramMinimalLabelsToConfiguration (k := k) (d := d) (m := m)) := by
  rintro ⟨C,L⟩ ⟨D,K⟩ h
  have hc : C=D := gramMinimalConfigurationRaw_injective
    (congrArg (fun A : GramLabeledConfiguration k d m => A.2.val) h)
  subst D
  have hl : L=K := gramClassLabelsToLabeling_injective C.1 (congrArg Sigma.fst h)
  subst K
  rfl

/-- Actual numerical labels descend to their mate-generated classes.
They may take equal values on distinct generated classes. -/
noncomputable def gramMinimalCoreClassLabels {k d m : ℕ}
    (A : GramLabeledConfiguration k d m) :
    GramMinimalClassLabels (gramMinimalCore ⟨A.1.pattern,A.2⟩).1 d m := by
  let C := gramMinimalCore ⟨A.1.pattern,A.2⟩
  have hs := (gramMinimalCore_le (⟨A.1.pattern,A.2⟩ : GramPatternConfiguration k)).1
  have hc := (gramMinimalCore_le (⟨A.1.pattern,A.2⟩ : GramPatternConfiguration k)).2
  refine ⟨Quotient.lift A.1.sample (fun a b h => hs h),
    ⟨Quotient.lift A.1.coordinate (fun a b h => hc h),?_⟩⟩
  exact A.1.coordinate_distinct

theorem gramMinimalCoreClassLabels_toLabeling {k d m : ℕ}
    (A : GramLabeledConfiguration k d m) :
    gramClassLabelsToLabeling (gramMinimalCoreClassLabels A)=A.1 := by
  apply GramWickLabeling.ext <;> rfl

theorem gramMinimalLabelsToConfiguration_surjective {k d m : ℕ} :
    Function.Surjective (gramMinimalLabelsToConfiguration (k := k) (d := d) (m := m)) := by
  intro A
  refine ⟨⟨gramMinimalCore ⟨A.1.pattern,A.2⟩,gramMinimalCoreClassLabels A⟩,?_⟩
  apply gramLabeledConfigurationData_injective
  apply Prod.ext
  · exact gramMinimalCoreClassLabels_toLabeling A
  · rfl

/-- Exact quotient coalescence: every actual numerical Wick configuration
corresponds to one generated minimum, compatible class labels and the same
raw original-slot matching. -/
noncomputable def gramMinimalClassLabelEquiv (k d m : ℕ) :
    GramMinimalLabeledConfiguration k d m ≃ GramLabeledConfiguration k d m :=
  Equiv.ofBijective gramMinimalLabelsToConfiguration
    ⟨gramMinimalLabelsToConfiguration_injective,gramMinimalLabelsToConfiguration_surjective⟩

noncomputable def gramTracePairingPhysicalEquiv {k d m : ℕ}
    (l : GramTraceLabeling k d m) :
    GramTracePairing l.val ≃ GramPatternPairing (GramWickLabeling.ofRaw l).pattern := by
  have he : (GramWickLabeling.ofRaw l).numericCoordinate=gramTraceCoordinate l.val :=
    funext (GramWickLabeling.ofRaw_numericCoordinate l)
  change GlobalNumericPairing (fun _ : GramTraceFactor k => 1)
    (gramTraceCoordinate l.val) ≃ _
  rw [←he]
  exact (GramWickLabeling.ofRaw l).pairingEquiv

/-- Literal cyclic raw labels and physical generated-minimum labels are
exactly equivalent, before any cardinality or norm estimate is taken. -/
noncomputable def offdiagGramTraceMinimalClassLabelEquiv (k d m : ℕ) :
    OffdiagGramTraceWickConfiguration k d m ≃ GramMinimalLabeledConfiguration k d m :=
  (Equiv.sigmaCongr (gramTracePhysicalLabelingEquiv k d m)
    gramTracePairingPhysicalEquiv).trans (gramMinimalClassLabelEquiv k d m).symm

theorem gramMinimalClassLabels_card {k d m : ℕ} (p : GramWickPattern k) :
    Nat.card (GramMinimalClassLabels p d m)=
      m^Nat.card (Quotient p.sample)*Nat.card (GramCoordinateClassLabels p d) := by
  simp only [GramMinimalClassLabels,Nat.card_prod,Nat.card_fun,Nat.card_fin]

/-- An exact finite count, including insufficient numerical alphabets.
No falling-factorial approximation or refinement upper bound is used. -/
theorem offdiagGramTraceWickConfiguration_card_eq_minimal_class_labels (k d m : ℕ) :
    Nat.card (OffdiagGramTraceWickConfiguration k d m)=
      ∑ C : GramMinimalConfiguration k,
        m^Nat.card (Quotient C.1.sample)*Nat.card (GramCoordinateClassLabels C.1 d) := by
  rw [Nat.card_congr (offdiagGramTraceMinimalClassLabelEquiv k d m),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro C _
  exact gramMinimalClassLabels_card C.1

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `defect_series` -/

section

/-! # Exact nonnegative-defect series of genuine Gram Wick minima

Every coefficient is a finite weighted count of the actual generated mate
patterns. The dimension dependence is exactly d² times d to minus defect.
This isolates the remaining sharp entropy problem without postulating it.
-/

open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramExtensions

noncomputable def gramMinimalDefect {k : ℕ} (C : GramMinimalConfiguration k) : ℕ :=
  (gramDimensionDeficit C.1).toNat

theorem gramMinimalDefect_cast {k : ℕ} (hk : 0 < k) (C : GramMinimalConfiguration k) :
    (gramMinimalDefect C : ℤ)=gramDimensionDeficit C.1 :=
  Int.toNat_of_nonneg (gram_dimension_deficit_nonneg C.1 C.2.val hk)

theorem gramMinimalDefect_le {k : ℕ} (hk : 0 < k) (C : GramMinimalConfiguration k) :
    gramMinimalDefect C ≤ 2*k+2 := by
  have he := gramMinimalDefect_cast hk C
  have hs : (0 : ℤ) ≤ Nat.card (Quotient C.1.sample) := by positivity
  have hc : (0 : ℤ) ≤ Nat.card (Quotient C.1.coordinate) := by positivity
  unfold gramDimensionDeficit at he
  omega

noncomputable def gramMinimalDefectCoefficient (k : ℕ) (ρ : ℝ) (e : ℕ) : ℝ :=
  ∑ C : GramMinimalConfiguration k,
    if gramMinimalDefect C=e then ρ^Nat.card (Quotient C.1.sample) else 0

theorem gramMinimalDefectCoefficient_nonneg (k e : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ gramMinimalDefectCoefficient k ρ e := by
  apply Finset.sum_nonneg
  intro C _
  split_ifs <;> positivity

theorem gramPowerPatternWeight_eq_defect {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (C : GramMinimalConfiguration k) (ρ : ℝ) :
    gramPowerPatternWeight C.1 ρ d=
      (d : ℝ)^2*(ρ^Nat.card (Quotient C.1.sample)*(d : ℝ)⁻¹^(gramMinimalDefect C)) := by
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold gramPowerPatternWeight
  rw [←gramMinimalDefect_cast hk C,zpow_sub₀ hdne,zpow_natCast,zpow_ofNat]
  rw [div_eq_mul_inv,inv_pow]
  ring

/-- A finite exact series; the only remaining estimates are on its actual
nonnegative coefficients, including the leading coefficient e=0. -/
theorem gramMinimalMass_eq_defect_series {k d : ℕ} (hk : 0 < k) (hd : 0 < d) (ρ : ℝ) :
    gramMinimalMass k ρ d=(d : ℝ)^2*
      ∑ e∈Finset.range (2*k+3),
        gramMinimalDefectCoefficient k ρ e*(d : ℝ)⁻¹^e := by
  classical
  have hf := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (GramMinimalConfiguration k)))
    (t := Finset.range (2*k+3)) (g := gramMinimalDefect)
    (fun C _ => Finset.mem_range.mpr (by have h := gramMinimalDefect_le hk C;omega))
    (fun C => ρ^Nat.card (Quotient C.1.sample)*(d : ℝ)⁻¹^(gramMinimalDefect C))
  calc
    _=(d : ℝ)^2*∑ C : GramMinimalConfiguration k,
        ρ^Nat.card (Quotient C.1.sample)*(d : ℝ)⁻¹^(gramMinimalDefect C) := by
      unfold gramMinimalMass
      simp_rw [gramPowerPatternWeight_eq_defect hk hd]
      rw [←Finset.mul_sum]
    _=(d : ℝ)^2*∑ e∈Finset.range (2*k+3),
        ∑ C∈Finset.univ.filter (fun C : GramMinimalConfiguration k => gramMinimalDefect C=e),
          ρ^Nat.card (Quotient C.1.sample)*(d : ℝ)⁻¹^(gramMinimalDefect C) := by rw [hf]
    _=_ := by
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      calc
        _=(∑ C∈Finset.univ.filter (fun C : GramMinimalConfiguration k => gramMinimalDefect C=e),
            ρ^Nat.card (Quotient C.1.sample))*(d : ℝ)⁻¹^e := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro C hC
          rw [(Finset.mem_filter.mp hC).2]
        _=_ := by rw [Finset.sum_filter];rfl

theorem integral_offdiagGram_trace_pow_le_defect_series {k d m : ℕ}
    (hk : 0 < k) (hd : 0 < d) (hρ : 1/8 ≤ (m : ℝ)/(d : ℝ)^2)
    (hsize : 16*(max 2 (occurrencePool k))^3 ≤ d) :
    (∫ v : Fin m → Fin d → ℝ,(offdiagGram v^k).trace ∂gaussianSample d m) ≤
      2*(d : ℝ)^2*∑ e∈Finset.range (2*k+3),
        gramMinimalDefectCoefficient k ((m : ℝ)/(d : ℝ)^2) e*(d : ℝ)⁻¹^e := by
  have h := integral_offdiagGram_trace_pow_le_twice_minimal hk hd hρ hsize
  rw [gramMinimalMass_eq_defect_series hk hd] at h
  simpa only [mul_assoc] using h

end EllipsoidFitting.Graph.CompressedLiftGram

end
