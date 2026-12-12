import graph.offdiag.gram.rooted.local_word_family
import Mathlib.RingTheory.PowerSeries.Basic
import graph.finite.noncrossing.mp_moments

/-!
# Gap mp series

This module collects the following parts, each in its own section:

- `unit_lists`: Independent ordered whole-unit lists at fixed original length
- `gap_family`: Independent local data for one chronological source gap
- `gap_series`: Exact series of the independent whole-unit list and corner families
- `gap_mp_series`: Independent chronological gap weight is the exact finite MP tail
-/

/-! ## `unit_lists` -/

section

/-! # Independent ordered whole-unit lists at fixed original length

The first positive unit length and its genuine local data determine a
unique ordered list record, followed by a strictly shorter tail. This
family counts chronological lists rather than arbitrary erasure histories.
Its exact finite weight convolution keeps the full Fin2 orientation sum.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def GramOrderedOffcoreUnitList : ℕ → Type
  | 0 => Unit
  | n+1 => Σ q : Fin (n+1),
      GramCompleteOffcoreUnit (q.val+1) × GramOrderedOffcoreUnitList (n-q.val)
 termination_by n => n

 noncomputable def gramOrderedUnitListZeroEquiv : GramOrderedOffcoreUnitList 0 ≃ Unit := by
  rw [GramOrderedOffcoreUnitList]

 noncomputable def gramOrderedUnitListSuccEquiv (n : ℕ) :
    GramOrderedOffcoreUnitList (n+1) ≃
      (Σ q : Fin (n+1),GramCompleteOffcoreUnit (q.val+1) × GramOrderedOffcoreUnitList (n-q.val)) := by
  rw [GramOrderedOffcoreUnitList]

 noncomputable def gramOrderedOffcoreUnitListFintype :
    (n : ℕ) → Fintype (GramOrderedOffcoreUnitList n)
  | 0 => Fintype.ofEquiv Unit gramOrderedUnitListZeroEquiv.symm
  | n+1 => by
    letI (q : Fin (n+1)) : Fintype (GramOrderedOffcoreUnitList (n-q.val)) :=
      gramOrderedOffcoreUnitListFintype (n-q.val)
    exact Fintype.ofEquiv
      (Σ q : Fin (n+1),GramCompleteOffcoreUnit (q.val+1) × GramOrderedOffcoreUnitList (n-q.val))
      (gramOrderedUnitListSuccEquiv n).symm
 termination_by n => n

 attribute [instance] gramOrderedOffcoreUnitListFintype

 noncomputable def gramOrderedOffcoreUnitListWeight (d m : ℕ) :
    (n : ℕ) → GramOrderedOffcoreUnitList n → ℝ
  | 0,_ => 1
  | n+1,C =>
    let A := gramOrderedUnitListSuccEquiv n C
    gramCompleteOffcoreUnitWeight d m (A.1.val+1) A.2.1 *
      gramOrderedOffcoreUnitListWeight d m (n-A.1.val) A.2.2
 termination_by n => n

 theorem gramOrderedOffcoreUnitListWeight_succ (n d m : ℕ)
    (A : Σ q : Fin (n+1),GramCompleteOffcoreUnit (q.val+1) × GramOrderedOffcoreUnitList (n-q.val)) :
    gramOrderedOffcoreUnitListWeight d m (n+1) ((gramOrderedUnitListSuccEquiv n).symm A) =
      gramCompleteOffcoreUnitWeight d m (A.1.val+1) A.2.1 *
        gramOrderedOffcoreUnitListWeight d m (n-A.1.val) A.2.2 := by
  rw [gramOrderedOffcoreUnitListWeight]
  exact congrArg
    (fun B : (Σ q : Fin (n+1),GramCompleteOffcoreUnit (q.val+1) × GramOrderedOffcoreUnitList (n-q.val)) =>
      gramCompleteOffcoreUnitWeight d m (B.1.val+1) B.2.1 *
        gramOrderedOffcoreUnitListWeight d m (n-B.1.val) B.2.2)
    ((gramOrderedUnitListSuccEquiv n).apply_symm_apply A)

 noncomputable def gramOrderedOffcoreUnitListCoefficient (n d m : ℕ) : ℝ :=
  ∑ C : GramOrderedOffcoreUnitList n,gramOrderedOffcoreUnitListWeight d m n C

 @[simp] theorem gramOrderedOffcoreUnitListCoefficient_zero (d m : ℕ) :
    gramOrderedOffcoreUnitListCoefficient 0 d m = 1 := by
  have hc : Fintype.card (GramOrderedOffcoreUnitList 0) = 1 := by
    rw [Fintype.card_congr gramOrderedUnitListZeroEquiv]
    exact Fintype.card_unit
  simp only [gramOrderedOffcoreUnitListCoefficient,gramOrderedOffcoreUnitListWeight,
    Finset.sum_const,Finset.card_univ,hc,one_nsmul]

 theorem gramOrderedOffcoreUnitListCoefficient_succ (n d m : ℕ) :
    gramOrderedOffcoreUnitListCoefficient (n+1) d m =
      ∑ q : Fin (n+1), (2*(m : ℝ)*(d : ℝ)⁻¹^2)*
        gramSampleAttachmentCoefficient q.val d m *
          gramOrderedOffcoreUnitListCoefficient (n-q.val) d m := by
  change (∑ C : GramOrderedOffcoreUnitList (n+1),gramOrderedOffcoreUnitListWeight d m (n+1) C) = _
  calc
    _ = ∑ A : (Σ q : Fin (n+1),
        GramCompleteOffcoreUnit (q.val+1) × GramOrderedOffcoreUnitList (n-q.val)),
        gramOrderedOffcoreUnitListWeight d m (n+1) ((gramOrderedUnitListSuccEquiv n).symm A) :=
      (((gramOrderedUnitListSuccEquiv n).symm).sum_comp
        (gramOrderedOffcoreUnitListWeight d m (n+1))).symm
    _ = _ := by
      simp_rw [gramOrderedOffcoreUnitListWeight_succ]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro q _
      rw [Fintype.sum_prod_type]
      simp_rw [←Finset.mul_sum]
      rw [←Finset.sum_mul,gramCompleteOffcoreUnitWeight_sum_succ]
      rfl

 theorem gramOrderedOffcoreUnitListCoefficient_succ_calibrated (n d m : ℕ) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    gramOrderedOffcoreUnitListCoefficient (n+1) d m =
      ∑ q : Fin (n+1), γ*gramSampleAttachmentCoefficient q.val d m *
        gramOrderedOffcoreUnitListCoefficient (n-q.val) d m := by
  have hγ : 2*(m : ℝ)*(d : ℝ)⁻¹^2 = γ := by
    simpa only [div_pow,div_eq_mul_inv,inv_pow,mul_assoc] using hcal
  rw [gramOrderedOffcoreUnitListCoefficient_succ,hγ]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_family` -/

section

/-! # Independent local data for one chronological source gap

An ordered list of complete offcore sample units is followed by one
rooted local corner word. The length index counts decorations; the
retained original core edge contributes one further edge. This explicit
finite family has an exact weight convolution, without a global decoder
or a proposed graph-family counting premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def GramIndependentGapDecoration (n : ℕ) : Type :=
  Σ q : Fin (n+1),GramOrderedOffcoreUnitList q.val × GramRootedLeadingWord (n-q.val)

 noncomputable instance gramIndependentGapDecorationFintype (n : ℕ) :
    Fintype (GramIndependentGapDecoration n) := by
  unfold GramIndependentGapDecoration
  infer_instance

 noncomputable def gramIndependentGapDecorationWeight (n d m : ℕ)
    (C : GramIndependentGapDecoration n) : ℝ :=
  gramOrderedOffcoreUnitListWeight d m C.1.val C.2.1 *
    gramRootedLeadingWordWeight d m (n-C.1.val) C.2.2

 noncomputable def gramIndependentGapDecorationCoefficient (n d m : ℕ) : ℝ :=
  ∑ C : GramIndependentGapDecoration n,gramIndependentGapDecorationWeight n d m C

 theorem gramIndependentGapDecorationCoefficient_convolution (n d m : ℕ) :
    gramIndependentGapDecorationCoefficient n d m =
      ∑ q : Fin (n+1),gramOrderedOffcoreUnitListCoefficient q.val d m *
        gramSampleAttachmentCoefficient (n-q.val) d m := by
  unfold gramIndependentGapDecorationCoefficient gramIndependentGapDecorationWeight
  change (∑ C : (Σ q : Fin (n+1),
      GramOrderedOffcoreUnitList q.val × GramRootedLeadingWord (n-q.val)),
      gramOrderedOffcoreUnitListWeight d m C.1.val C.2.1 *
        gramRootedLeadingWordWeight d m (n-C.1.val) C.2.2) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul,gramRootedLeadingWordWeight_sum]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_series` -/

section

/-! # Exact series of the independent whole-unit list and corner families

The genuine finite local weights give the formal ordered-list identity
and the corner convolution exactly. Numerical label coincidences stay
inside each generated weight. The global chronological raw decoder is a
separate obligation.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 noncomputable def gramLocalTreeWeightSeries (d m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => gramSampleAttachmentCoefficient n d m)
 noncomputable def gramOrderedUnitWeightSeries (d m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => gramOrderedOffcoreUnitListCoefficient n d m)
 noncomputable def gramIndependentGapWeightSeries (d m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => gramIndependentGapDecorationCoefficient n d m)

 theorem gramIndependentGapWeightSeries_eq_mul (d m : ℕ) :
    gramIndependentGapWeightSeries d m =
      gramOrderedUnitWeightSeries d m * gramLocalTreeWeightSeries d m := by
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (PowerSeries.mk (fun q => gramIndependentGapDecorationCoefficient q d m)) =
    PowerSeries.coeff n (PowerSeries.mk (fun q => gramOrderedOffcoreUnitListCoefficient q d m) *
      PowerSeries.mk (fun q => gramSampleAttachmentCoefficient q d m))
  rw [PowerSeries.coeff_mk,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  rw [gramIndependentGapDecorationCoefficient_convolution,Fin.sum_univ_eq_sum_range
    (fun q : ℕ => gramOrderedOffcoreUnitListCoefficient q d m * gramSampleAttachmentCoefficient (n-q) d m)]

 theorem gramOrderedUnitWeightSeries_recurrence (d m : ℕ) :
    gramOrderedUnitWeightSeries d m = 1 + PowerSeries.X *
      (PowerSeries.C (2*(m : ℝ)*(d : ℝ)⁻¹^2) *
        (gramLocalTreeWeightSeries d m * gramOrderedUnitWeightSeries d m)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [gramOrderedUnitWeightSeries,gramOrderedOffcoreUnitListCoefficient_zero]
  | succ n =>
    simp only [map_add,PowerSeries.coeff_one,Nat.add_one_ne_zero,ite_false,zero_add,
      PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,
      gramOrderedUnitWeightSeries,gramLocalTreeWeightSeries,PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk]
    rw [gramOrderedOffcoreUnitListCoefficient_succ,Fin.sum_univ_eq_sum_range
      (fun q : ℕ => (2*(m : ℝ)*(d : ℝ)⁻¹^2)*gramSampleAttachmentCoefficient q d m *
        gramOrderedOffcoreUnitListCoefficient (n-q) d m),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring

 theorem gramOrderedUnitWeightSeries_inverse (d m : ℕ) :
    gramOrderedUnitWeightSeries d m * (1 -
      PowerSeries.C (2*(m : ℝ)*(d : ℝ)⁻¹^2)*PowerSeries.X*gramLocalTreeWeightSeries d m) = 1 := by
  have h := gramOrderedUnitWeightSeries_recurrence d m
  linear_combination h

 theorem gramIndependentGapWeightSeries_boundary_identity (d m : ℕ) :
    gramIndependentGapWeightSeries d m * (1 -
      PowerSeries.C (2*(m : ℝ)*(d : ℝ)⁻¹^2)*PowerSeries.X*gramLocalTreeWeightSeries d m) =
        gramLocalTreeWeightSeries d m := by
  rw [gramIndependentGapWeightSeries_eq_mul]
  calc
    _ = gramLocalTreeWeightSeries d m *
      (gramOrderedUnitWeightSeries d m * (1 -
        PowerSeries.C (2*(m : ℝ)*(d : ℝ)⁻¹^2)*PowerSeries.X*gramLocalTreeWeightSeries d m)) := by ring
    _ = _ := by rw [gramOrderedUnitWeightSeries_inverse,mul_one]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_mp_series` -/

section

/-! # Independent chronological gap weight is the exact finite MP tail

The actual local-word and ordered-unit families yield the shifted MP
series with the finite coordinate scale retained. This sums complete
families before a signed detector is applied. Matching these independent
records to all original graph configurations still requires the genuine
chronological raw decoder.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteNoncrossing MPInverse

 theorem gramSourceGap_rescale_C (a b : ℝ) :
    PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_rescale,PowerSeries.coeff_C,hn]

 theorem gramLocalTreeWeightSeries_eq_rescale {d m : ℕ} (hd : 1 < d) (hm : 0 < m) :
    gramLocalTreeWeightSeries d m = PowerSeries.rescale (gramFiniteFeatureScale d)
      (mpRecurrenceSeries (ncMPMoment (gramFiniteFeatureAspect d m))) := by
  apply PowerSeries.ext
  intro n
  simp only [gramLocalTreeWeightSeries,PowerSeries.coeff_mk,PowerSeries.coeff_rescale,
    mpRecurrenceSeries]
  exact gramSampleAttachmentCoefficient_eq_ncMPMoment n hd hm

 theorem gramIndependentGapWeightSeries_eq_finite_MP_tail {d m : ℕ}
    (hd : 1 < d) (hm : 0 < m) :
    gramIndependentGapWeightSeries d m = PowerSeries.rescale (gramFiniteFeatureScale d)
      (mpRecurrenceTailSeries (ncMPMoment (gramFiniteFeatureAspect d m))) := by
  let a := gramFiniteFeatureScale d
  let ν := gramFiniteFeatureAspect d m
  let χ := 2*(m : ℝ)*(d : ℝ)⁻¹^2
  let M := mpRecurrenceSeries (ncMPMoment ν)
  let H := mpRecurrenceTailSeries (ncMPMoment ν)
  let T := gramLocalTreeWeightSeries d m
  let L := gramOrderedUnitWeightSeries d m
  let V := PowerSeries.rescale a H
  have ha : 0 < a := by
    dsimp only [a]
    rw [gramFiniteFeatureScale_eq_pair_scale hd]
    have hdR : (1 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hαν : a*ν = χ := by
    change a*(2*((m : ℝ)/(d : ℝ)^2)/a) = χ
    dsimp only [χ]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ ha.ne']
    simp only [div_eq_mul_inv,inv_pow,mul_assoc]
  have hM := ncMPMoment_isMPRecurrence ν
  have htail : H = M + PowerSeries.C ν*PowerSeries.X*H*M := by
    calc
      H = PowerSeries.C (1-ν)*M + PowerSeries.C ν*M^2 := mpRecurrenceTailSeries_eq hM
      _ = _ := by
        dsimp only [M,H]
        simp only [mpRecurrenceSeries_shift hM.1,map_sub,map_one]
        ring
  have hb : H*(1-PowerSeries.C ν*PowerSeries.X*M) = M := by
    linear_combination htail
  have hr := congrArg (fun S : PowerSeries ℝ => PowerSeries.rescale a S) hb
  simp only [map_mul,map_sub,map_one,gramSourceGap_rescale_C,PowerSeries.rescale_X] at hr
  have hT : PowerSeries.rescale a M = T := (gramLocalTreeWeightSeries_eq_rescale hd hm).symm
  rw [hT] at hr
  have hc : PowerSeries.C ν*(PowerSeries.C a*PowerSeries.X) =
      PowerSeries.C χ*PowerSeries.X := by
    rw [←mul_assoc,←map_mul,mul_comm ν a,hαν]
  rw [hc] at hr
  change V*(1-PowerSeries.C χ*PowerSeries.X*T) = T at hr
  have hL : L*(1-PowerSeries.C χ*PowerSeries.X*T) = 1 :=
    gramOrderedUnitWeightSeries_inverse d m
  rw [gramIndependentGapWeightSeries_eq_mul]
  change L*T = V
  calc
    L*T = L*(V*(1-PowerSeries.C χ*PowerSeries.X*T)) := congrArg (fun S => L*S) hr.symm
    _ = (L*(1-PowerSeries.C χ*PowerSeries.X*T))*V := by ring
    _ = V := by rw [hL,one_mul]

 theorem gramIndependentGapDecorationCoefficient_eq_finite_MP_tail (n : ℕ) {d m : ℕ}
    (hd : 1 < d) (hm : 0 < m) :
    gramIndependentGapDecorationCoefficient n d m =
      (gramFiniteFeatureScale d)^n * ncMPMoment (gramFiniteFeatureAspect d m) (n+1) := by
  have h := congrArg (PowerSeries.coeff n)
    (gramIndependentGapWeightSeries_eq_finite_MP_tail hd hm)
  simpa only [gramIndependentGapWeightSeries,mpRecurrenceTailSeries,
    PowerSeries.coeff_mk,PowerSeries.coeff_rescale] using h

end EllipsoidFitting.Graph.CompressedLiftGram

end
