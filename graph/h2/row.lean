import graph.cyclic_bipartite_incidence_count
import graph.vertical.initial.global.pairing
import graph.trace.free
import graph.wick.matching_edge_chart

/-!
# Row

This module collects the following parts, each in its own section:

- `row_wick_classes`: Actual generated-coordinate count for a centered Gaussian row norm
- `row_norm_moment`: All even moments of the actual Gaussian sample-norm fluctuation
- `row_norm_sharp_moment`: The half-slot Wick count keeps the row concentration quadratic in order
- `row_norm_tail`: Explicit tails from the actual arbitrary-order row-norm moments
-/

/-! ## `row_wick_classes` -/

section

/-! # Actual generated-coordinate count for a centered Gaussian row norm

Every H₂ occurrence retains its original color. The original raw matching
forces each generated coordinate class to contain two different colors,
and the complete numerical configurations have exactly all class-label
functions. No independence or survivor-count estimate is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.H2RowNorm
open InitialWrapHermite

abbrev Slot (K : ℕ) := GlobalSlots (fun _ : Fin K => 2)
abbrev RawPairing (K : ℕ) := Wick.Pairing (fun z : Slot K => z.1)
noncomputable instance rawPairingFintype (K : ℕ) : Fintype (RawPairing K) := Fintype.ofFinite _

inductive ColumnStep {K : ℕ} (P : RawPairing K) : Fin K → Fin K → Prop
  | mate (z : Slot K) : ColumnStep P (P.val z).1 z.1

def columnSetoid {K : ℕ} (P : RawPairing K) : Setoid (Fin K) :=
  Relation.EqvGen.setoid (ColumnStep P)

noncomputable instance columnQuotientFintype {K : ℕ} (P : RawPairing K) :
    Fintype (Quotient (columnSetoid P)) := Fintype.ofFinite _

 theorem columnSetoid_mate {K : ℕ} (P : RawPairing K) (z : Slot K) :
    (columnSetoid P).r (P.val z).1 z.1 := Relation.EqvGen.rel _ _ (ColumnStep.mate z)

 theorem two_mul_columnCount_le {K : ℕ} (P : RawPairing K) :
    2*Nat.card (Quotient (columnSetoid P)) ≤ K := by
  have hp (Q : Quotient (columnSetoid P)) :
      ∃ a b : Fin K, a≠b ∧ Quotient.mk (columnSetoid P) a=Q ∧
        Quotient.mk (columnSetoid P) b=Q := by
    induction Q using Quotient.inductionOn with
    | h b =>
      let z : Slot K := ⟨b,0⟩
      exact ⟨(P.val z).1,b,P.property.2 z,Quotient.sound (columnSetoid_mate P z),rfl⟩
  simpa only [Fintype.card_fin,Nat.card_eq_fintype_card] using
    two_mul_card_le_of_fiber_pair (Quotient.mk (columnSetoid P)) hp

abbrev NumericPairing {K d : ℕ} (c : Fin K → Fin d) :=
  {P : RawPairing K // ∀ z : Slot K, c (P.val z).1=c z.1}
abbrev Configuration (K d : ℕ) := Σ c : Fin K → Fin d, NumericPairing c
noncomputable instance configurationFintype (K d : ℕ) : Fintype (Configuration K d) := Fintype.ofFinite _

noncomputable def generatedLabels {K d : ℕ} (c : Fin K → Fin d) (W : NumericPairing c) :
    Quotient (columnSetoid W.val) → Fin d := by
  have hker : columnSetoid W.val ≤ Setoid.ker c := by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate z => exact W.property z
  exact Quotient.lift c (fun _ _ h => hker h)

noncomputable def configurationFromLabels {K d : ℕ}
    (x : Σ P : RawPairing K, Quotient (columnSetoid P) → Fin d) : Configuration K d :=
  ⟨fun b => x.2 (Quotient.mk (columnSetoid x.1) b),
    x.1,fun z => congrArg x.2 (Quotient.sound (columnSetoid_mate x.1 z))⟩

noncomputable def configurationLabels {K d : ℕ} (x : Configuration K d) :
    Σ P : RawPairing K, Quotient (columnSetoid P) → Fin d :=
  ⟨x.2.val,generatedLabels x.1 x.2⟩

 theorem configurationFromLabels_labels {K d : ℕ} (x : Configuration K d) :
    configurationFromLabels (configurationLabels x)=x := by
  rcases x with ⟨c,W⟩
  apply Sigma.subtype_ext
  · rfl
  · rfl

 theorem configurationLabels_from {K d : ℕ}
    (x : Σ P : RawPairing K, Quotient (columnSetoid P) → Fin d) :
    configurationLabels (configurationFromLabels x)=x := by
  rcases x with ⟨P,f⟩
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  funext Q
  induction Q using Quotient.inductionOn with
  | h b => rfl

noncomputable def generatedLabelEquiv (K d : ℕ) :
    Configuration K d ≃ Σ P : RawPairing K, Quotient (columnSetoid P) → Fin d where
  toFun := configurationLabels
  invFun := configurationFromLabels
  left_inv := configurationFromLabels_labels
  right_inv := configurationLabels_from

 theorem configuration_card (K d : ℕ) :
    Nat.card (Configuration K d)=∑ P : RawPairing K,d^Nat.card (Quotient (columnSetoid P)) := by
  rw [Nat.card_congr (generatedLabelEquiv K d),Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro P _
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.card_eq_fintype_card]

 theorem rawPairing_card_le (K : ℕ) : Nat.card (RawPairing K) ≤ (2*K)^(2*K) := by
  have hi : Function.Injective (fun P : RawPairing K => fun z : Slot K => P.val z) := by
    intro P Q h
    apply Wick.Pairing.ext
    intro z
    exact congrFun h z
  have hc := Fintype.card_le_of_injective _ hi
  have hs : Fintype.card (Slot K)=2*K := by
    simp only [Slot,GlobalSlots,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
    omega
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,hs] using hc

 theorem configuration_card_le (q d : ℕ) (hd : 0 < d) :
    Nat.card (Configuration (2*q) d) ≤ (4*q)^(4*q)*d^q := by
  rw [configuration_card]
  have hc (P : RawPairing (2*q)) : Nat.card (Quotient (columnSetoid P)) ≤ q := by
    have h := two_mul_columnCount_le P
    omega
  calc
    _ ≤ ∑ _P : RawPairing (2*q), d^q := by
      apply Finset.sum_le_sum
      intro P _
      exact Nat.pow_le_pow_right hd (hc P)
    _ = Nat.card (RawPairing (2*q))*d^q := by simp [Nat.card_eq_fintype_card]
    _ ≤ (4*q)^(4*q)*d^q := by
      apply Nat.mul_le_mul_right _
      simpa only [show 2*(2*q)=4*q by omega] using rawPairing_card_le (2*q)

end EllipsoidFitting.Graph.H2RowNorm

end

/-! ## `row_norm_moment` -/

section

/-! # All even moments of the actual Gaussian sample-norm fluctuation

The exact same-color Wick count and its genuine generated labels give
E[(||v_a||²−1)^(2q)] ≤ (4q)^(4q) d^(−q). The order q is arbitrary;
there is no fixed-order substitution for logarithmic concentration.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.H2RowNorm
open InitialWrapHermite GramRankOne
variable {d m : ℕ}

noncomputable def fluctuation (v : Fin m → Fin d → ℝ) (a : Fin m) : ℝ :=
  ∑ c : Fin d, centeredSquareCoordinate v (a,c)

 theorem fluctuation_eq_norm_sub_one (hd : 0 < d) (v : Fin m → Fin d → ℝ) (a : Fin m) :
    fluctuation v a=(v a) ⬝ᵥ (v a)-1 := by
  have hdn : (d : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  simp only [fluctuation,centeredSquareCoordinate,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,dotProduct,pow_two]
  rw [mul_one_div_cancel hdn]

 theorem fluctuation_isPolyFn (a : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => fluctuation v a) :=
  IsPolyFn.sum Finset.univ (fun c _ => centeredSquareCoordinate_isPolyFn (a,c))

noncomputable def numericGlobalEquiv {K : ℕ} (a : Fin m) (c : Fin K → Fin d) :
    NumericPairing c ≃ GlobalNumericPairing (fun _ : Fin K => 2) (fun b => (a,c b)) :=
  Equiv.subtypeEquivProp (by
    ext P
    constructor
    · intro h z
      exact Prod.ext rfl (h z)
    · intro h z
      exact congrArg Prod.snd (h z))

 theorem integral_h2_product {K : ℕ} (a : Fin m) (c : Fin K → Fin d) :
    (∫ v : Fin m → Fin d → ℝ, (∏ b, centeredSquareCoordinate v (a,c b)) ∂gaussianSample d m)=
      (Nat.card (NumericPairing c) : ℝ)*(d : ℝ)⁻¹^K := by
  have h := integral_numeric_hermite_product_global (fun _ : Fin K => 2) (fun b => (a,c b))
  have he : (∑ _b : Fin K, (2 : ℕ))/2=K := by simp
  rw [←Nat.card_congr (numericGlobalEquiv a c)] at h
  simpa only [sampleHermite_two,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,centeredSquareCoordinate,he] using h

 theorem fluctuation_pow_eq_sum {K : ℕ} (v : Fin m → Fin d → ℝ) (a : Fin m) :
    fluctuation v a^K=∑ c : Fin K → Fin d, ∏ b, centeredSquareCoordinate v (a,c b) := by
  calc
    _ = ∏ _b : Fin K, ∑ c : Fin d, centeredSquareCoordinate v (a,c) := by simp [fluctuation]
    _ = _ := Fintype.prod_sum _

 theorem integral_fluctuation_pow_eq_count (K : ℕ) (a : Fin m) :
    (∫ v : Fin m → Fin d → ℝ, fluctuation v a^K ∂gaussianSample d m)=
      (Nat.card (Configuration K d) : ℝ)*(d : ℝ)⁻¹^K := by
  simp_rw [fluctuation_pow_eq_sum]
  rw [integral_finsetSum]
  · simp_rw [integral_h2_product]
    rw [←Finset.sum_mul]
    congr 1
    have hc : Nat.card (Configuration K d)=∑ c : Fin K → Fin d,Nat.card (NumericPairing c) := by
      exact Nat.card_sigma
    exact_mod_cast hc.symm
  · intro c _
    exact (IsPolyFn.prod Finset.univ (fun b _ => centeredSquareCoordinate_isPolyFn (a,c b))).integrable

 theorem integral_fluctuation_even_le (q : ℕ) (hd : 0 < d) (a : Fin m) :
    (∫ v : Fin m → Fin d → ℝ, fluctuation v a^(2*q) ∂gaussianSample d m) ≤
      ((4*q : ℕ) : ℝ)^(4*q)*(d : ℝ)⁻¹^q := by
  rw [integral_fluctuation_pow_eq_count]
  have hc : (Nat.card (Configuration (2*q) d) : ℝ) ≤
      ((4*q : ℕ) : ℝ)^(4*q)*(d : ℝ)^q := by
    exact_mod_cast configuration_card_le q d hd
  have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (2*q))
  have hn : (d : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hp : (d : ℝ)^q*(d : ℝ)⁻¹^q=1 := by rw [←mul_pow,mul_inv_cancel₀ hn,one_pow]
  calc
    _ ≤ (((4*q : ℕ) : ℝ)^(4*q)*(d : ℝ)^q)*(d : ℝ)⁻¹^(2*q) := hm
    _ = ((4*q : ℕ) : ℝ)^(4*q)*(d : ℝ)⁻¹^q := by
      rw [show 2*q=q+q by omega,pow_add]
      calc
        _ = ((4*q : ℕ) : ℝ)^(4*q)*((d : ℝ)^q*(d : ℝ)⁻¹^q)*(d : ℝ)⁻¹^q := by ring
        _ = _ := by rw [hp];ring

end EllipsoidFitting.Graph.H2RowNorm

end

/-! ## `row_norm_sharp_moment` -/

section

/-! # The half-slot Wick count keeps the row concentration quadratic in order -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.H2RowNorm

 theorem rawPairing_card_le_half (K : ℕ) : Nat.card (RawPairing K) ≤ (2*K)^K := by
  have hs : Fintype.card (Slot K)=2*K := by
    simp only [Slot,InitialWrapHermite.GlobalSlots,Fintype.card_sigma,Fintype.card_fin,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
    omega
  have h := Wick.pairing_card_le_pow_half (fun z : Slot K => z.1)
  rw [hs] at h
  simpa only [show 2*K/2=K by omega] using h

 theorem configuration_card_le_sharp (q d : ℕ) (hd : 0 < d) :
    Nat.card (Configuration (2*q) d) ≤ (4*q)^(2*q)*d^q := by
  rw [configuration_card]
  have hc (P : RawPairing (2*q)) : Nat.card (Quotient (columnSetoid P)) ≤ q := by
    have h := two_mul_columnCount_le P
    omega
  calc
    _ ≤ ∑ _P : RawPairing (2*q), d^q := by
      apply Finset.sum_le_sum
      intro P _
      exact Nat.pow_le_pow_right hd (hc P)
    _ = Nat.card (RawPairing (2*q))*d^q := by simp [Nat.card_eq_fintype_card]
    _ ≤ (4*q)^(2*q)*d^q := by
      apply Nat.mul_le_mul_right _
      simpa only [show 2*(2*q)=4*q by omega] using rawPairing_card_le_half (2*q)

 theorem integral_fluctuation_even_le_sharp {d m : ℕ} (q : ℕ) (hd : 0 < d) (a : Fin m) :
    (∫ v : Fin m → Fin d → ℝ, fluctuation v a^(2*q) ∂gaussianSample d m) ≤
      ((4*q : ℕ) : ℝ)^(2*q)*(d : ℝ)⁻¹^q := by
  rw [integral_fluctuation_pow_eq_count]
  have hc : (Nat.card (Configuration (2*q) d) : ℝ) ≤
      ((4*q : ℕ) : ℝ)^(2*q)*(d : ℝ)^q := by
    exact_mod_cast configuration_card_le_sharp q d hd
  have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (2*q))
  have hn : (d : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hp : (d : ℝ)^q*(d : ℝ)⁻¹^q=1 := by rw [←mul_pow,mul_inv_cancel₀ hn,one_pow]
  calc
    _ ≤ (((4*q : ℕ) : ℝ)^(2*q)*(d : ℝ)^q)*(d : ℝ)⁻¹^(2*q) := hm
    _ = ((4*q : ℕ) : ℝ)^(2*q)*(d : ℝ)⁻¹^q := by
      rw [show 2*q=q+q by omega,pow_add]
      calc
        _ = ((4*q : ℕ) : ℝ)^(2*q)*((d : ℝ)^q*(d : ℝ)⁻¹^q)*(d : ℝ)⁻¹^q := by ring
        _ = _ := by rw [hp];ring

end EllipsoidFitting.Graph.H2RowNorm

end

/-! ## `row_norm_tail` -/

section

/-! # Explicit tails from the actual arbitrary-order row-norm moments -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.H2RowNorm
variable {d m : ℕ}

private theorem abs_pow_even (x : ℝ) (q : ℕ) : |x|^(2*q)=x^(2*q) := by
  rw [pow_mul,pow_mul,sq_abs]

 theorem fluctuation_tail_le (q : ℕ) (hd : 0 < d) (a : Fin m)
    {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v | t < |fluctuation v a|} ≤
      ENNReal.ofReal ((((4*q : ℕ) : ℝ)^(2*q)*(d : ℝ)⁻¹^q)/t^(2*q)) := by
  have hT : 0 < t^(2*q) := pow_pos ht _
  have hi := ((fluctuation_isPolyFn (d := d) a).pow (2*q)).integrable.div_const (t^(2*q))
  have hn : 0 ≤ᵐ[gaussianSample d m] (fun v => fluctuation v a^(2*q)/t^(2*q)) :=
    Filter.Eventually.of_forall (fun v => div_nonneg
      (by rw [←abs_pow_even]; positivity) hT.le)
  calc
    _ ≤ ENNReal.ofReal (∫ v : Fin m → Fin d → ℝ,
        fluctuation v a^(2*q)/t^(2*q) ∂gaussianSample d m) :=
      hi.measure_le_integral (s := {v | t < |fluctuation v a|}) hn (fun v (hv : t < |fluctuation v a|) => (le_div_iff₀ hT).mpr (by
        have h := pow_le_pow_left₀ ht.le hv.le (2*q)
        rw [abs_pow_even] at h
        rwa [one_mul]))
    _ ≤ _ := by
      rw [integral_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (integral_fluctuation_even_le_sharp q hd a) hT.le)

 theorem fluctuation_tail_quadratic_order (q : ℕ) (hq : 0 < q) (hd : 0 < d) (a : Fin m) :
    gaussianSample d m {v | ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |fluctuation v a|} ≤
      ENNReal.ofReal (((4*q : ℕ) : ℝ)⁻¹^(2*q)) := by
  let b : ℝ := ((4*q : ℕ) : ℝ)
  have hb : 0 < b := by dsimp [b]; exact_mod_cast (by omega : 0 < 4*q)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
  have hsp : (Real.sqrt (d : ℝ))^(2*q)=(d : ℝ)^q := by
    rw [pow_mul,Real.sq_sqrt hdR.le]
  have hp : b^(2*q)*(d : ℝ)⁻¹^q/(b^2/Real.sqrt (d : ℝ))^(2*q)=b⁻¹^(2*q) := by
    rw [div_pow,←pow_mul,hsp,inv_pow]
    field_simp [hb.ne',hdR.ne']
    rw [show 2*(2*q)=(2*q)+(2*q) by omega,pow_add]
    rw [one_div,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hb.ne'),mul_one]
  exact (fluctuation_tail_le q hd a (by positivity : 0 < b^2/Real.sqrt (d : ℝ))).trans
    (ENNReal.ofReal_le_ofReal hp.le)

 theorem exists_fluctuation_tail_quadratic_order (q : ℕ) (hq : 0 < q) (hd : 0 < d) :
    gaussianSample d m {v | ∃ a : Fin m,
      ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |fluctuation v a|} ≤
      (m : ENNReal)*ENNReal.ofReal (((4*q : ℕ) : ℝ)⁻¹^(2*q)) := by
  have hset : {v : Fin m → Fin d → ℝ | ∃ a : Fin m,
      ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |fluctuation v a|} =
      ⋃ a : Fin m, {v | ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |fluctuation v a|} := by
    ext v
    simp
  rw [hset]
  calc
    _ ≤ ∑ a : Fin m, gaussianSample d m
        {v | ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |fluctuation v a|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Fin m, ENNReal.ofReal (((4*q : ℕ) : ℝ)⁻¹^(2*q)) :=
      Finset.sum_le_sum (fun a _ => fluctuation_tail_quadratic_order q hq hd a)
    _ = _ := by simp [nsmul_eq_mul]

end EllipsoidFitting.Graph.H2RowNorm

end
