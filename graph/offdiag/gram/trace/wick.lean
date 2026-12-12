import graph.compressed.mp_inverse_identity
import graph.vertical.initial.trace.moment
import graph.mp.inverse

/-! # Actual offdiagonal Gram trace moments as literal Wick counts

The sample trace is cyclic. Each Gram factor keeps its two actual distinct
coordinate labels and four original degree-one Gaussian slots. Sample labels
may coincide arbitrarily. The exact normalization is d^(-2k); no spectral
count estimate or Gaussian-degree envelope is assumed.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite

abbrev GramTraceFactor (k : ℕ) := Fin k × Fin 4
abbrev GramTraceRawLabels (k d m : ℕ) :=
  TraceEndpoints k m × (Fin k → Fin d × Fin d)

def GramTraceValid {k d m : ℕ} (l : GramTraceRawLabels k d m) : Prop :=
  CyclicTraceEndpoints l.1 ∧ ∀ b, (l.2 b).1≠(l.2 b).2

/-- Four literal Gaussian slots: left sample/left coordinate, left/right,
right/left, and right/right. No source label injectivity is imposed. -/
def gramTraceCoordinate {k d m : ℕ} (l : GramTraceRawLabels k d m)
    (x : GramTraceFactor k) : Fin m × Fin d :=
  (if x.2.val<2 then (l.1 x.1).1 else (l.1 x.1).2,
    if x.2.val=0 ∨ x.2.val=2 then (l.2 x.1).1 else (l.2 x.1).2)

noncomputable def gramTraceMonomial {k d m : ℕ}
    (v : Fin m → Fin d → ℝ) (l : GramTraceRawLabels k d m) : ℝ :=
  ∏ x : GramTraceFactor k, v (gramTraceCoordinate l x).1 (gramTraceCoordinate l x).2

abbrev GramTracePairing {k d m : ℕ} (l : GramTraceRawLabels k d m) :=
  GlobalNumericPairing (fun _ : GramTraceFactor k => 1) (gramTraceCoordinate l)

abbrev GramTraceLabeling (k d m : ℕ) :=
  {l : GramTraceRawLabels k d m // GramTraceValid l}

abbrev OffdiagGramTraceWickConfiguration (k d m : ℕ) :=
  Σ l : GramTraceLabeling k d m, GramTracePairing l.val

noncomputable instance gramTraceLabelingFintype (k d m : ℕ) :
    Fintype (GramTraceLabeling k d m) := Fintype.ofFinite _

/-- Positive powers are literal finite Wick counts. The zeroth trace has
its genuine matrix-dimension value, including empty sample spaces. -/
noncomputable def offdiagGramTraceWickMoment (k d m : ℕ) : ℝ :=
  if k=0 then (m : ℝ) else
    (Nat.card (OffdiagGramTraceWickConfiguration k d m) : ℝ)*(d : ℝ)⁻¹^(2*k)

theorem gramTraceMonomial_eq {k d m : ℕ} (v : Fin m → Fin d → ℝ)
    (e : TraceEndpoints k m) (c : Fin k → Fin d × Fin d) :
    gramTraceMonomial v (e,c)=∏ b,
      v (e b).1 (c b).1*v (e b).1 (c b).2*
        v (e b).2 (c b).1*v (e b).2 (c b).2 := by
  simp only [gramTraceMonomial, GramTraceFactor, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro b _
  simp [gramTraceCoordinate, Fin.prod_univ_succ, mul_assoc]

theorem gramTraceMonomial_isPolyFn {k d m : ℕ} (l : GramTraceRawLabels k d m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => gramTraceMonomial v l) := by
  exact IsPolyFn.prod Finset.univ (fun x _ =>
    IsPolyFn.coord (gramTraceCoordinate l x).1 (gramTraceCoordinate l x).2)

theorem offdiagGram_entry_eq_pairs {d m : ℕ} (v : Fin m → Fin d → ℝ) (i j : Fin m) :
    offdiagGram v i j=∑ c : Fin d × Fin d,
      if c.1≠c.2 then v i c.1*v i c.2*v j c.1*v j c.2 else 0 := by
  simp only [offdiagGram_apply, Fintype.sum_prod_type, ite_not]

theorem offdiagGram_isPolyFn {d m : ℕ} (i j : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => offdiagGram v i j) := by
  simp_rw [offdiagGram_entry_eq_pairs]
  apply IsPolyFn.sum
  intro c _
  by_cases hc : c.1≠c.2
  · simpa [hc] using (((IsPolyFn.coord i c.1).mul (IsPolyFn.coord i c.2)).mul
      (IsPolyFn.coord j c.1)).mul (IsPolyFn.coord j c.2)
  · simpa [hc] using (IsPolyFn.const (d := d) (m := m) 0)

theorem product_offdiagGram_entries {k d m : ℕ} (v : Fin m → Fin d → ℝ)
    (e : TraceEndpoints k m) :
    (∏ b, offdiagGram v (e b).1 (e b).2)=
      ∑ c : Fin k → Fin d × Fin d,
        if ∀ b, (c b).1≠(c b).2 then gramTraceMonomial v (e,c) else 0 := by
  simp_rw [offdiagGram_entry_eq_pairs]
  rw [Fintype.prod_sum]
  simp only [Fintype.prod_ite_zero, gramTraceMonomial_eq]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : ∀ b, (c b).1≠(c b).2 <;> simp [hc]

/-- The actual Gaussian expectation of the original four-slot monomial. -/
theorem integral_gramTraceMonomial {k d m : ℕ} (l : GramTraceRawLabels k d m) :
    (∫ v : Fin m → Fin d → ℝ, gramTraceMonomial v l ∂gaussianSample d m)=
      (Nat.card (GramTracePairing l) : ℝ)*(d : ℝ)⁻¹^(2*k) := by
  have h := integral_numeric_hermite_product_global
    (fun _ : GramTraceFactor k => 1) (gramTraceCoordinate l)
  have hexp : (∑ _x : GramTraceFactor k, (1 : ℕ))/2=2*k := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      GramTraceFactor, Fintype.card_prod, Fintype.card_fin, Nat.cast_id]
    omega
  simpa only [sampleHermite_one, Polynomial.eval_X, hexp, gramTraceMonomial] using h

/-- The positive trace power of the actual feature Gram is precisely its
literal cyclic-label/original-slot Wick count at normalization d^(-2k). -/
theorem integral_offdiagGram_trace_pow_pos {k d m : ℕ} (hk : 0< k) :
    (∫ v : Fin m → Fin d → ℝ, (offdiagGram v^k).trace ∂gaussianSample d m)=
      (Nat.card (OffdiagGramTraceWickConfiguration k d m) : ℝ)*(d : ℝ)⁻¹^(2*k) := by
  have htrace (v : Fin m → Fin d → ℝ) :
      (offdiagGram v^k).trace=∑ e : TraceEndpoints k m,
        if CyclicTraceEndpoints e then ∏ b, offdiagGram v (e b).1 (e b).2 else 0 := by
    simpa only [List.ofFn_const, List.prod_replicate] using
      matrixProduct_trace_eq_cyclic_entries (fun _ : Fin k => offdiagGram v) hk
  have hentry (e : TraceEndpoints k m) :
      (∫ v : Fin m → Fin d → ℝ,
        (if CyclicTraceEndpoints e then ∏ b, offdiagGram v (e b).1 (e b).2 else 0)
          ∂gaussianSample d m)=
      ∑ c : Fin k → Fin d × Fin d,
        if GramTraceValid (e,c) then
          (Nat.card (GramTracePairing (e,c)) : ℝ)*(d : ℝ)⁻¹^(2*k) else 0 := by
    by_cases he : CyclicTraceEndpoints e
    · simp only [he, ite_true, GramTraceValid, true_and]
      simp_rw [product_offdiagGram_entries]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro c _
        by_cases hc : ∀ b, (c b).1≠(c b).2
        · simpa [hc] using integral_gramTraceMonomial (e,c)
        · simp [hc]
      · intro c _
        by_cases hc : ∀ b, (c b).1≠(c b).2
        · simpa [hc] using (gramTraceMonomial_isPolyFn (e,c)).integrable
        · simpa [hc] using (IsPolyFn.const (d := d) (m := m) 0).integrable
    · simp only [he, ite_false, GramTraceValid, false_and, Finset.sum_const_zero, integral_zero]
  simp_rw [htrace]
  rw [integral_finsetSum]
  · simp_rw [hentry]
    have hs := (Fintype.sum_prod_type (fun l : GramTraceRawLabels k d m =>
      if GramTraceValid l then
        (Nat.card (GramTracePairing l) : ℝ)*(d : ℝ)⁻¹^(2*k) else 0)).symm
    rw [hs]
    change (∑ l : GramTraceRawLabels k d m, if GramTraceValid l then
      (Nat.card (GramTracePairing l) : ℝ)*(d : ℝ)⁻¹^(2*k) else 0)=_
    rw [←Finset.sum_filter]
    rw [Finset.sum_subtype _ (p := fun l : GramTraceRawLabels k d m => GramTraceValid l)
      (F := inferInstance) (by simp)]
    rw [←Finset.sum_mul]
    simp only [OffdiagGramTraceWickConfiguration, Nat.card_sigma, Nat.cast_sum]
  · intro e _
    by_cases he : CyclicTraceEndpoints e
    · simp only [he, ite_true]
      exact (IsPolyFn.prod Finset.univ (fun b _ => offdiagGram_isPolyFn (e b).1 (e b).2)).integrable
    · simpa only [he, ite_false] using (IsPolyFn.const (d := d) (m := m) 0).integrable

theorem integral_offdiagGram_trace_pow_eq {d m : ℕ} (k : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, (offdiagGram v^k).trace ∂gaussianSample d m)=
      offdiagGramTraceWickMoment k d m := by
  by_cases hk : k=0
  · subst k
    simp [offdiagGramTraceWickMoment]
  · simpa only [offdiagGramTraceWickMoment, hk, ite_false] using
      (integral_offdiagGram_trace_pow_pos (d := d) (m := m) (Nat.pos_of_ne_zero hk))

/-- Exact finite coefficient-weighted Wick formula for any polynomial of
the actual offdiagonal Gram, including shifted powers and MP polynomials. -/
theorem integral_offdiagGram_polynomial_trace_eq {d m : ℕ} (p : ℝ[X]) :
    (∫ v : Fin m → Fin d → ℝ, (aeval (offdiagGram v) p).trace ∂gaussianSample d m)=
      ∑ j ∈ Finset.range (p.natDegree+1), p.coeff j*offdiagGramTraceWickMoment j d m := by
  simp_rw [Polynomial.aeval_eq_sum_range, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_offdiagGram_trace_pow_eq]
  · intro j _
    exact ((IsPolyFn.trace_pow (fun i l => offdiagGram_isPolyFn i l) j).smul (p.coeff j)).integrable

/-- The exact original-slot expansion for the orthogonal MP mode is now
an actual finite signed sum of genuine Gram Wick counts. -/
theorem integral_offdiagGram_mpOrthogonal_trace_eq {d m : ℕ} (γ : ℝ) (n : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,
      (aeval (offdiagGram v) (MPInverse.mpOrthogonal γ n)).trace ∂gaussianSample d m)=
      ∑ j ∈ Finset.range ((MPInverse.mpOrthogonal γ n).natDegree+1),
        (MPInverse.mpOrthogonal γ n).coeff j*offdiagGramTraceWickMoment j d m :=
  integral_offdiagGram_polynomial_trace_eq _

end EllipsoidFitting.Graph.CompressedLiftGram
