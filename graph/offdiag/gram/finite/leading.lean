import graph.offdiag.gram.zero.deficit_minimal
import graph.offdiag.gram.leading.twist_equiv
import graph.finite.noncrossing.mp_moments

/-!
# Leading

This module collects the following parts, each in its own section:

- `leading_moment`: Exact finite-label leading Gram moments
- `leading_polynomial`: Finite leading polynomial moments preserve all coefficient signs
-/

/-! ## `leading_moment` -/

section

/-! # Exact finite-label leading Gram moments

The leading configurations keep the original generated minimum and all
compatible numerical labels, including every allowed coalescence. The
finite coordinate alphabet changes the feature scale to1-1/d; it is kept
inside the exact MP functional rather than estimated in the power basis.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteNoncrossing MPInverse

noncomputable local instance finiteLeadingNCFintype (k : ℕ) : Fintype (NCPart k) := Fintype.ofFinite _

abbrev GramFiniteLeadingConfiguration (k d m : ℕ) :=
  Σ A : GramZeroDefectSlice k,GramMinimalClassLabels A.val.1 d m

noncomputable instance gramFiniteLeadingConfigurationFintype (k d m : ℕ) :
    Fintype (GramFiniteLeadingConfiguration k d m) := Fintype.ofFinite _

noncomputable def gramFiniteLeadingTraceMoment (k d m : ℕ) : ℝ :=
  if k=0 then (m : ℝ) else
    (Nat.card (GramFiniteLeadingConfiguration k d m) : ℝ)*(d : ℝ)⁻¹^(2*k)

noncomputable def gramFiniteFeatureScale (d : ℕ) : ℝ := 1-(d : ℝ)⁻¹

noncomputable def gramFiniteFeatureAspect (d m : ℕ) : ℝ :=
  (2*((m : ℝ)/(d : ℝ)^2))/gramFiniteFeatureScale d

theorem gramZeroDefectSlice_sum_sample {k : ℕ} (hk : 0 < k)
    (F : Setoid (Fin k) → ℝ) :
    (∑ A : GramZeroDefectSlice k,F A.val.1.sample)=
      ∑ r : NCPart k,(Nat.card (GramLeadingFixedSample r.val) : ℝ)*F r.val := by
  classical
  calc
    _=∑ X : (Σ r : NCPart k,GramLeadingFixedSample r.val),F X.2.val.1.sample :=
      ((gramLeadingSampleFiberEquiv hk).symm.sum_comp
        (fun A : GramZeroDefectSlice k => F A.val.1.sample)).symm
    _=∑ X : (Σ r : NCPart k,GramLeadingFixedSample r.val),F X.1.val := by
      apply Finset.sum_congr rfl
      intro X _
      rw [X.2.property.1]
    _=_ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

/-- The finite leading trace is a count of actual minimum-plus-label data,
with exact independent unequal coordinate-pair factors. -/
theorem gramFiniteLeadingTraceMoment_eq_sample_sum {k d m : ℕ}
    (hk : 0 < k) :
    gramFiniteLeadingTraceMoment k d m=
      ∑ r : NCPart k,(Nat.card (GramLeadingFixedSample r.val) : ℝ)*
        ((m : ℝ)^Nat.card (Quotient r.val)*
          ((d : ℝ)*((d : ℝ)-1))^(k+1-Nat.card (Quotient r.val))*
            (d : ℝ)⁻¹^(2*k)) := by
  classical
  rw [gramFiniteLeadingTraceMoment,ite_eq_right hk.ne',Nat.card_sigma,Nat.cast_sum,Finset.sum_mul]
  calc
    _=∑ A : GramZeroDefectSlice k,(m : ℝ)^Nat.card (Quotient A.val.1.sample)*
        ((d : ℝ)*((d : ℝ)-1))^(k+1-Nat.card (Quotient A.val.1.sample))*
          (d : ℝ)⁻¹^(2*k) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [gramMinimalClassLabels_card,Nat.cast_mul,Nat.cast_pow,
        gramCoordinateClassLabels_real_card_zero_deficit A.val.1 A.val.2.val hk A.property]
    _=_ := gramZeroDefectSlice_sum_sample hk
      (fun r : Setoid (Fin k) => (m : ℝ)^Nat.card (Quotient r)*
        ((d : ℝ)*((d : ℝ)-1))^(k+1-Nat.card (Quotient r))*(d : ℝ)⁻¹^(2*k))

/-- An algebraic identity with no nonzero sample-ratio requirement. -/
theorem gramLeadingScaledMonomial (x β s : ℝ) (hβ : β≠0)
    (k C : ℕ) (hC : 0 < C) (hCk : C≤ k+1) :
    (2 : ℝ)^(C-1)*x^C*β^(k+1-C)*s^k=
      x*(β*s)^k*(2*x/β)^(C-1) := by
  have hsum : (k+1-C)+(C-1)=k := by omega
  have hx : x^C=x*x^(C-1) := by
    conv_lhs => rw [show C=(C-1)+1 by omega,pow_succ]
    ring
  have hb : β^(k+1-C)*β^(C-1)=β^k := by rw [←pow_add,hsum]
  rw [hx,mul_pow,div_pow,mul_pow]
  field_simp [hβ]
  rw [←hb]
  ring

theorem gramFiniteFeatureScale_eq_pair_scale {d : ℕ} (hd : 1 < d) :
    gramFiniteFeatureScale d=((d : ℝ)*((d : ℝ)-1))*((d : ℝ)⁻¹^2) := by
  have hdne : (d : ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
  unfold gramFiniteFeatureScale
  field_simp [hdne]

theorem gramFiniteFeatureAspect_eq_pair_ratio {d m : ℕ} (hd : 1 < d) :
    gramFiniteFeatureAspect d m=2*(m : ℝ)/((d : ℝ)*((d : ℝ)-1)) := by
  have hdne : (d : ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
  have hd1 : (d : ℝ)-1≠0 := by
    have h : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  unfold gramFiniteFeatureAspect
  rw [gramFiniteFeatureScale_eq_pair_scale hd]
  field_simp [hdne,hd1]

/-- Exact finite-d leading moments, including the genuine zeroth trace m.
The finite feature alphabet is part of the MP parameters themselves. -/
theorem gramFiniteLeadingTraceMoment_eq_ncMPMoment (k : ℕ) {d m : ℕ} (hd : 1 < d) :
    gramFiniteLeadingTraceMoment k d m=
      (m : ℝ)*(gramFiniteFeatureScale d)^k*ncMPMoment (gramFiniteFeatureAspect d m) k := by
  classical
  by_cases hk : k=0
  · subst k
    simp only [gramFiniteLeadingTraceMoment,ite_true,pow_zero,mul_one,ncMPMoment_zero]
  · have hkpos : 0 < k := by omega
    rw [gramFiniteLeadingTraceMoment_eq_sample_sum hkpos]
    unfold ncMPMoment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [gramLeadingFixedSample_card_eq r.val r.property hkpos,Nat.cast_pow,Nat.cast_ofNat]
    have hC := ncPart_class_card_pos hkpos r
    have hcard : Nat.card (Quotient r.val)≤ k := by
      simpa only [Nat.card_fin] using
        Nat.card_le_card_of_surjective (Quotient.mk r.val) Quotient.mk_surjective
    have hβ : (d : ℝ)*((d : ℝ)-1)≠0 := by
      have hdR : (1 : ℝ) < d := by exact_mod_cast hd
      exact mul_ne_zero (by linarith) (by linarith)
    rw [ncPartWeight,gramFiniteFeatureScale_eq_pair_scale hd,gramFiniteFeatureAspect_eq_pair_ratio hd]
    have hp : (d : ℝ)⁻¹^(2*k)=((d : ℝ)⁻¹^2)^k := by rw [pow_mul]
    rw [hp]
    have h := gramLeadingScaledMonomial (m : ℝ) ((d : ℝ)*((d : ℝ)-1))
      ((d : ℝ)⁻¹^2) hβ k (Nat.card (Quotient r.val)) hC (by omega)
    simpa only [mul_assoc] using h

theorem gramFiniteLeadingTraceMoment_eq_functional (k : ℕ) {d m : ℕ} (hd : 1 < d) :
    gramFiniteLeadingTraceMoment k d m=(m : ℝ)*(gramFiniteFeatureScale d)^k*
      mpMomentFunctional (gramFiniteFeatureAspect d m) (X^k) := by
  rw [gramFiniteLeadingTraceMoment_eq_ncMPMoment k hd,ncMPMoment_eq_functional]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `leading_polynomial` -/

section

/-! # Finite leading polynomial moments preserve all coefficient signs

Every numerical-label correction remains inside the exact scaled MP
functional. In particular this identity applies directly to the square of
a tuned orthogonal detector; no coefficientwise triangle estimate occurs.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open FiniteNoncrossing MPInverse

noncomputable def gramFiniteLeadingPolynomialMoment (d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ j∈Finset.range (p.natDegree+1),p.coeff j*gramFiniteLeadingTraceMoment j d m

theorem mpMomentFunctional_comp_scale (γ a : ℝ) (p : ℝ[X]) :
    mpMomentFunctional γ (p.comp (C a*X))=
      ∑ j∈Finset.range (p.natDegree+1),p.coeff j*a^j*mpMomentFunctional γ (X^j) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.sum_comp,map_sum,Polynomial.mul_comp,Polynomial.C_comp,
    Polynomial.pow_comp,Polynomial.X_comp,mul_pow,←Polynomial.C_pow,
    ←mul_assoc,←Polynomial.C_mul,mpMomentFunctional_C_mul]

/-- Exact signed finite-label baseline, including the genuine constant
trace term m. No positive-defect estimate is assumed or asserted. -/
theorem gramFiniteLeadingPolynomialMoment_eq_functional {d m : ℕ}
    (hd : 1 < d) (p : ℝ[X]) :
    gramFiniteLeadingPolynomialMoment d m p=(m : ℝ)*
      mpMomentFunctional (gramFiniteFeatureAspect d m)
        (p.comp (C (gramFiniteFeatureScale d)*X)) := by
  unfold gramFiniteLeadingPolynomialMoment
  rw [mpMomentFunctional_comp_scale,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [gramFiniteLeadingTraceMoment_eq_functional j hd]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
