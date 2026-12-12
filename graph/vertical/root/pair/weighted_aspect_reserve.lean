import graph.vertical.root.pair.actual.clean_stream_moment
import graph.horizontal.mp_signed_graph_telescope
import graph.vertical.root.pair.terminal.profile_sum
import graph.offdiag.schur.tensor_bessel_norm

/-!
# Weighted aspect reserve

This module collects the following parts, each in its own section:

- `coupled_source_response_moment`: The complete signed source-depth and polynomial-response moment. The source profile is summed jointly with every original Wick/collision family; no fixed-depth estimate or absolute source coefficient 
- `weighted_aspect_reserve`: Exact funding of the weighted source/response squared norm by the actual retained row dimensions. The orientation multiplicity cancels the hit part of the half-base. Bernoulli bounds the finite-featur
-/

/-! ## `coupled_source_response_moment` -/

section

/-! The complete signed source-depth and polynomial-response moment.
The source profile is summed jointly with every original Wick/collision
family; no fixed-depth estimate or absolute source coefficient sum enters.
Response polynomials may depend on the same original source depth, as in
the triangular raw primitive convolution. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram MPInverse FixedSourceWalk

noncomputable def coupledSourceResponse {d m : ℕ} (σ : FramedShape) (R : ℕ)
    (c : Fin (R + 1) → ℝ) (p : Fin (R + 1) → ℝ[X])
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ r : Fin (R + 1), c r • aeval (WrapTelescope.offdiagLiftConstraint v) (p r)
    (VerticalRepeatedRowSplit.rootPairRemainder (FramedShape.stem r.val σ.wrap) v)

 theorem polynomialSourceTrace_isPolyFn {K d m : ℕ}
    (τ : Fin K → FramedShape) (p : Fin K → ℝ[X]) (hK : 0 < K) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (List.ofFn (fun b => aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
        (VerticalRepeatedRowSplit.rootPairRemainder (τ b) v))).prod.trace) := by
  have hh : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      ∑ l : (b : Fin K) → Fin ((p b).natDegree + 1),
        (∏ b, (p b).coeff (l b).val) *
          (List.ofFn (fun b => rootPairPowerResponse (τ b) v (l b).val)).prod.trace) := by
    apply IsPolyFn.sum
    intro l _
    exact (rootPairPowerResponse_trace_isPolyFn τ (fun b => (l b).val) hK).smul _
  convert hh using 1
  funext v
  exact rootPair_polynomial_responses_trace_eq_sum τ p v

 theorem coupledSourceResponse_trace_eq_sum {K d m : ℕ}
    (σ : Fin K → FramedShape) (R : Fin K → ℕ)
    (c : (b : Fin K) → Fin (R b + 1) → ℝ)
    (p : (b : Fin K) → Fin (R b + 1) → ℝ[X])
    (v : Fin m → Fin d → ℝ) :
    (List.ofFn (fun b => coupledSourceResponse (σ b) (R b) (c b) (p b) v)).prod.trace =
      ∑ r : (b : Fin K) → Fin (R b + 1),
        (∏ b, c b (r b)) *
          (List.ofFn (fun b => aeval (WrapTelescope.offdiagLiftConstraint v) (p b (r b))
            (VerticalRepeatedRowSplit.rootPairRemainder (stemFamily σ (fun b => (r b).val) b) v))).prod.trace := by
  simp only [coupledSourceResponse]
  rw [matrixProduct_sum, Matrix.trace_sum]
  simp_rw [matrixProduct_smul, Matrix.trace_smul, smul_eq_mul]

 theorem coupledSourceResponse_trace_isPolyFn {K d m : ℕ}
    (σ : Fin K → FramedShape) (R : Fin K → ℕ)
    (c : (b : Fin K) → Fin (R b + 1) → ℝ)
    (p : (b : Fin K) → Fin (R b + 1) → ℝ[X]) (hK : 0 < K) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (List.ofFn (fun b => coupledSourceResponse (σ b) (R b) (c b) (p b) v)).prod.trace) := by
  have hh : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      ∑ r : (b : Fin K) → Fin (R b + 1), (∏ b, c b (r b)) *
        (List.ofFn (fun b => aeval (WrapTelescope.offdiagLiftConstraint v) (p b (r b))
          (VerticalRepeatedRowSplit.rootPairRemainder (stemFamily σ (fun b => (r b).val) b) v))).prod.trace) := by
    apply IsPolyFn.sum
    intro r _
    exact (polynomialSourceTrace_isPolyFn (stemFamily σ (fun b => (r b).val))
      (fun b => p b (r b)) hK).smul _
  convert hh using 1
  funext v
  exact coupledSourceResponse_trace_eq_sum σ R c p v

/-- The actual source and response depths are both inside one finite
signed Gaussian identity, with all original source injections retained. -/
 theorem integral_coupledSourceResponse_trace_eq_complete_cleanStreams {K d m : ℕ}
    (σ : Fin K → FramedShape) (hσ : ∀ b, HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (R : Fin K → ℕ) (c : (b : Fin K) → Fin (R b + 1) → ℝ)
    (p : (b : Fin K) → Fin (R b + 1) → ℝ[X])
    (hK : 0 < K) (L : ℕ) (hL : ∀ b r, (p b r).natDegree ≤ L) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => coupledSourceResponse (σ b) (R b) (c b) (p b) v)).prod.trace
        ∂gaussianSample d m) =
      ∑ r : (b : Fin K) → Fin (R b + 1),
        (∏ b, c b (r b)) *
          (∑ k : Fin K → Fin 3, ∑ q : Fin K → Fin (L + 1),
            originalCollisionStreamMass σ (fun b => (r b).val) k (fun b => (q b).val)
              hσ nextIndex d m
              (fun _ _ _ => (d : ℝ)⁻¹ ^ (2 * generatedClassEdgeCount
                (stemFamily σ (fun b => (r b).val)) (fun b => (q b).val))) *
              ∏ b, mpSeriesCoefficientFunctional (p b (r b))
                (gramIndependentGapWeightSeries d m *
                  (PowerSeries.X * gramIndependentGapWeightSeries d m) ^ (q b).val)) := by
  simp_rw [coupledSourceResponse_trace_eq_sum]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [integral_rootPair_polynomial_responses_trace_eq_complete_cleanStreams
      σ (fun b => (r b).val) hσ (fun b => p b (r b)) hK L (fun b => hL b (r b))]
  · intro r _
    exact ((polynomialSourceTrace_isPolyFn (stemFamily σ (fun b => (r b).val))
      (fun b => p b (r b)) hK).smul (∏ b, c b (r b))).integrable

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end

/-! ## `weighted_aspect_reserve` -/

section

/-! Exact funding of the weighted source/response squared norm by the
actual retained row dimensions. The orientation multiplicity cancels the
hit part of the half-base. Bernoulli bounds the finite-feature correction
on the true finite base domain, without an exponential source penalty. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision CompressedLiftGram
open MultiWalkSource.RawCleanUnitState
variable {K N : ℕ}
noncomputable local instance weightedReserveQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _

theorem finiteFeatureScale_pow_ge_half {d L : ℕ} (hd : 2≤ d) (hL : 2*L≤ d) :
    (1/2 : ℝ)≤(gramFiniteFeatureScale d)^L := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast (by omega : 0< d)
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast (by omega : 1≤ d)
  have hi := inv_anti₀ (by norm_num : (0 : ℝ)<1) hd1
  norm_num at hi
  have hb := one_add_mul_le_pow (a:= -(d : ℝ)⁻¹) (by linarith : -2≤ -(d : ℝ)⁻¹) L
  have hhalf : (L : ℝ)/(d : ℝ)≤1/2 := by
    apply (div_le_iff₀ hdR).mpr
    have hh : 2*(L : ℝ)≤ d := by exact_mod_cast hL
    linarith
  rw [gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1< d)]
  have hbernoulli : 1-(L : ℝ)/(d : ℝ)≤(1-(d : ℝ)⁻¹)^L := by
    convert hb using 1
    simp only [sub_eq_add_neg,div_eq_mul_inv,mul_neg]
  linarith

variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (next : Fin K→ Fin K) (H : Finset (IntrinsicUnit X))

noncomputable def terminalHitPairedBase : ℕ :=
  (∑j,(cleanStreamEquiv X).1.val.length j)+2*H.card

noncomputable def terminalHitPairedReserve
    (c : TerminalRetainedSourceRowCodes σ κ next X H) : ℤ :=
  ((∑b : Fin K,(σ b).squares : ℕ) : ℤ)+2*(K : ℤ)-
    (terminalRowContinuation σ κ X : ℤ)-2*(rank c : ℤ)

theorem terminalRetained_double_row_eq_full_base_reserve
    (c : TerminalRetainedSourceRowCodes σ κ next X H) :
    2*(Nat.card (Quotient (terminal c)) : ℤ)=
      (terminalHitPairedBase σ κ X H : ℤ)+terminalHitPairedReserve σ κ X next H c := by
  have hh:=terminalRetained_paired_base_ledger σ κ X next H c
  unfold terminalHitPairedBase terminalHitPairedReserve
  omega

private theorem weightedReserve_square_split
    (c : TerminalRetainedSourceRowCodes σ κ next X H) (β : ℝ) (hβ : β≠0) :
    (β^Nat.card (Quotient (terminal c)))^2=
      β^(terminalHitPairedBase σ κ X H)*β^(terminalHitPairedReserve σ κ X next H c) := by
  have hh:=terminalRetained_double_row_eq_full_base_reserve σ κ X next H c
  have hn : ((Nat.card (Quotient (terminal c))*2 : ℕ) : ℤ)=
      2*(Nat.card (Quotient (terminal c)) : ℤ) := by omega
  calc
    _=β^(Nat.card (Quotient (terminal c))*2):=(pow_mul β _ _).symm
    _=β^((Nat.card (Quotient (terminal c))*2 : ℕ) : ℤ):=(zpow_natCast β _).symm
    _=_:=by rw [hn,hh,zpow_add₀ hβ,zpow_natCast]

private theorem weightedReserve_half_scalar (γ : ℝ) (b h : ℕ) :
    ((2 : ℝ)^h)^2*(γ/2)^(b+2*h)=(1/2 : ℝ)^b*γ^(b+2*h) := by
  have htwo : ((2 : ℝ)^h)^2=(2 : ℝ)^(2*h) := by rw [←pow_mul,Nat.mul_comm h 2]
  rw [htwo]
  simp only [pow_add,div_pow,one_pow]
  field_simp

/-- Exact cancellation of all hit-orientation factors with the hit part
of the Gaussian half-base. The remaining source-length factor is damping. -/
theorem terminalRetained_weighted_response_square
    (c : TerminalRetainedSourceRowCodes σ κ next X H)
    {γ : ℝ} (hγ : 0<γ) (d : ℕ) (response : ℝ) :
    (gramFiniteFeatureScale d)^(terminalHitPairedBase σ κ X H)*
        ((2 : ℝ)^H.card*(γ/2)^Nat.card (Quotient (terminal c))*response)^2=
      (1/2 : ℝ)^(∑j,(cleanStreamEquiv X).1.val.length j)*
        (γ/2)^(terminalHitPairedReserve σ κ X next H c)*
          ((gramFiniteFeatureScale d*γ)^(terminalHitPairedBase σ κ X H)*response^2) := by
  have hβ : γ/2≠0 := ne_of_gt (by positivity : 0<γ/2)
  rw [mul_pow,mul_pow,weightedReserve_square_split σ κ X next H c (γ/2) hβ]
  have hs:=weightedReserve_half_scalar γ
    (∑j,(cleanStreamEquiv X).1.val.length j) H.card
  change ((2 : ℝ)^H.card)^2*(γ/2)^(terminalHitPairedBase σ κ X H)=
    (1/2 : ℝ)^(∑j,(cleanStreamEquiv X).1.val.length j)*
      γ^(terminalHitPairedBase σ κ X H) at hs
  rw [mul_pow]
  calc
    _=(gramFiniteFeatureScale d)^(terminalHitPairedBase σ κ X H)*
      ((((2 : ℝ)^H.card)^2*(γ/2)^(terminalHitPairedBase σ κ X H))*
        (γ/2)^(terminalHitPairedReserve σ κ X next H c))*response^2 := by ring
    _=_:=by rw [hs]; ring

/-- Transfer the actually weighted contraction using only a constant
finite-feature reserve on its numeric finite base domain. -/
theorem terminalRetained_weighted_response_square_le
    (c : TerminalRetainedSourceRowCodes σ κ next X H)
    {γ : ℝ} (hγ : 0<γ) {d : ℕ} (hd : 2≤ d)
    (hbase : 2*terminalHitPairedBase σ κ X H≤ d) (response C : ℝ)
    (hresponse : (gramFiniteFeatureScale d*γ)^(terminalHitPairedBase σ κ X H)*response^2≤ C) :
    ((2 : ℝ)^H.card*(γ/2)^Nat.card (Quotient (terminal c))*response)^2≤
      2*(1/2 : ℝ)^(∑j,(cleanStreamEquiv X).1.val.length j)*
        (γ/2)^(terminalHitPairedReserve σ κ X next H c)*C := by
  have hf:=finiteFeatureScale_pow_ge_half hd hbase
  have he:=terminalRetained_weighted_response_square σ κ X next H c hγ d response
  have hp : 0≤(1/2 : ℝ)^(∑j,(cleanStreamEquiv X).1.val.length j)*
      (γ/2)^(terminalHitPairedReserve σ κ X next H c) := by positivity
  have hu:=mul_le_mul_of_nonneg_left hresponse hp
  rw [←he] at hu
  have hl:=mul_le_mul_of_nonneg_right hf
    (sq_nonneg ((2 : ℝ)^H.card*(γ/2)^Nat.card (Quotient (terminal c))*response))
  nlinarith only [hu,hl]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
