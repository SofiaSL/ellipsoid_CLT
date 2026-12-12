import graph.offdiag.schur.power_wick
import graph.vertical.diagonal_mixed_root_wick
import graph.offdiag.schur.polynomial.replacement

/-!
# Polynomial moment

This module collects the following parts, each in its own section:

- `power_wick`: Exact cyclic products of Schur power blocks. All endpoint H₂ factors are literal original factors of one global Wick pairing. Sample paths may repeat, and the trace-free coordinate projectors keep the
- `polynomial_moment`: Finite signed polynomial moments of the actual centered Schur kernel. The full cyclic Wick pairing stays coupled while every Gram-power length and every polynomial coefficient is summed. The scalar di
-/

/-! ## `power_wick` -/

section

/-! Exact cyclic products of Schur power blocks. All endpoint H₂ factors
are literal original factors of one global Wick pairing. Sample paths may
repeat, and the trace-free coordinate projectors keep their signs. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite
variable {j d m : ℕ}

abbrev SchurCyclicGramFactor (l : Fin j → ℕ) := Σb : Fin j,GramTraceFactor (l b)
abbrev SchurCyclicRoot (j : ℕ) := Fin j × Fin 2
abbrev SchurCyclicSamples (l : Fin j → ℕ) (m : ℕ) := ∀b,Fin (l b+1) → Fin m
abbrev SchurCyclicCoordinates (l : Fin j → ℕ) (d : ℕ) := ∀b,Fin (l b) → Fin d × Fin d

def SchurCyclicCoordinateValid {l : Fin j → ℕ} (D : SchurCyclicCoordinates l d) : Prop :=
  ∀b e,(D b e).1≠(D b e).2

def schurCyclicCoordinate {l : Fin j → ℕ} (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) (f : SchurCyclicGramFactor l) : Fin m × Fin d :=
  gramTraceCoordinate (VerticalRootPairGramWick.pathLabels (A f.1) (D f.1)) f.2

def schurCyclicRootSample {l : Fin j → ℕ} (A : SchurCyclicSamples l m)
    (b : SchurCyclicRoot j) : Fin m := schurPathRootSamples (A b.1) b.2

def schurCyclicRootOutput (e : TraceEndpoints j d) (b : SchurCyclicRoot j) : Fin d :=
  ![(e b.1).1,(e b.1).2] b.2

noncomputable def schurCyclicPathProduct {l : Fin j → ℕ} (v : Fin m → Fin d → ℝ)
    (e : TraceEndpoints j d) (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) : ℝ :=
  ∏b,diagonalSchurPathTerm v (A b) (D b) (some (e b).1) (some (e b).2)

abbrev SchurCyclicPairing {l : Fin j → ℕ} (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) (c : SchurCyclicRoot j → Fin d) :=
  VerticalTraceFreeDiagonalWick.Pairing (fun _ : SchurCyclicGramFactor l=>1)
    (schurCyclicCoordinate A D) (schurCyclicRootSample A) c

noncomputable def schurCyclicPowerBlock (v : Fin m → Fin d → ℝ) (n : ℕ) : Mat d :=
  (traceFreeDiagonalCoordinates v)ᵀ*(offdiagGram v)^n*traceFreeDiagonalCoordinates v

noncomputable def schurCyclicSignedWickMass (l : Fin j → ℕ) (d m : ℕ) : ℝ :=
  ∑e : TraceEndpoints j d,∑A : SchurCyclicSamples l m,∑D : SchurCyclicCoordinates l d,
    if CyclicTraceEndpoints e ∧ SchurCyclicCoordinateValid D then
      ∑c : SchurCyclicRoot j → Fin d,
        VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e) c*
          (Nat.card (SchurCyclicPairing A D c) : ℝ)*(d : ℝ)⁻¹^(2*((∑b,l b)+j))
    else 0

/-- Endpoint identities remain distinct even when their numerical sample
or coordinate labels coincide with another endpoint or a Gram factor. -/
theorem schurCyclicPathProduct_eq_actualProduct {l : Fin j → ℕ}
    (v : Fin m → Fin d → ℝ) (e : TraceEndpoints j d)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d) :
    schurCyclicPathProduct v e A D=
      VerticalTraceFreeDiagonalWick.actualProduct (fun _ : SchurCyclicGramFactor l=>1)
        (schurCyclicCoordinate A D) (schurCyclicRootSample A) (schurCyclicRootOutput e) v := by
  simp only [schurCyclicPathProduct,diagonalSchurPathTerm,diagonalRootColumn,
    VerticalDiagonalMixedRootWick.rootValue,VerticalTraceFreeDiagonalWick.actualProduct,
    schurCyclicCoordinate,schurCyclicRootSample,schurCyclicRootOutput,
    Fintype.prod_sigma,Fintype.prod_prod_type,Fin.prod_univ_two,schurPathRootSamples,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    sampleHermite_one,Polynomial.eval_X]
  simp only [gramTraceMonomial,Fintype.prod_prod_type,Finset.prod_mul_distrib]
  ring

theorem schurCyclicPathProduct_isPolyFn (hd : d≠0) {l : Fin j → ℕ}
    (e : TraceEndpoints j d) (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>schurCyclicPathProduct v e A D) := by
  exact IsPolyFn.prod Finset.univ (fun b _=>
    diagonalSchurPathTerm_isPolyFn hd (A b) (D b) (some (e b).1) (some (e b).2))

/-- One expectation, one full original-factor pairing, with the actual
common normalization d⁻²(Σl+j). No block expectations are multiplied. -/
theorem integral_schurCyclicPathProduct (hd : d≠0) {l : Fin j → ℕ}
    (e : TraceEndpoints j d) (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d) :
    (∫v : Fin m → Fin d → ℝ,schurCyclicPathProduct v e A D ∂gaussianSample d m)=
      ∑c : SchurCyclicRoot j → Fin d,
        VerticalTraceFreeDiagonalWick.rootWeight (schurCyclicRootOutput e) c*
          (Nat.card (SchurCyclicPairing A D c) : ℝ)*(d : ℝ)⁻¹^(2*((∑b,l b)+j)) := by
  have hc : (∑f : SchurCyclicGramFactor l,(1 : ℕ))=4*(∑b,l b) := by
    simp only [SchurCyclicGramFactor,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,Nat.cast_id,Fintype.card_sigma,GramTraceFactor,
      Fintype.card_prod,Fintype.card_fin]
    rw [←Finset.sum_mul]
    omega
  have hn : (∑f : SchurCyclicGramFactor l,(1 : ℕ))/2+
      Fintype.card (SchurCyclicRoot j)=2*((∑b,l b)+j) := by
    rw [hc]
    simp only [SchurCyclicRoot,Fintype.card_prod,Fintype.card_fin]
    omega
  simp_rw [schurCyclicPathProduct_eq_actualProduct]
  rw [VerticalTraceFreeDiagonalWick.integral_actualProduct_eq_count hd
    (fun _ : SchurCyclicGramFactor l=>1) (schurCyclicCoordinate A D)
    (schurCyclicRootSample A) (schurCyclicRootOutput e)]
  apply Finset.sum_congr
  · ext c
    simp only [Finset.mem_univ]
  · intro c _
    rw [hn]


/-- The real matrix trace is a cyclic endpoint sum of the coupled paths.
The only coordinate exclusions are those on original offdiagonal edges. -/
theorem schurCyclicPowerBlockProduct_trace_eq_paths (l : Fin j → ℕ) (hj : 0< j)
    (v : Fin m → Fin d → ℝ) :
    (List.ofFn (fun b=>schurCyclicPowerBlock v (l b))).prod.trace=
      ∑e : TraceEndpoints j d,∑A : SchurCyclicSamples l m,∑D : SchurCyclicCoordinates l d,
        if CyclicTraceEndpoints e ∧ SchurCyclicCoordinateValid D then
          schurCyclicPathProduct v e A D else 0 := by
  rw [matrixProduct_trace_eq_cyclic_entries _ hj]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : CyclicTraceEndpoints e
  · simp only [he,ite_true,true_and]
    simp_rw [schurCyclicPowerBlock,diagonalSchurPowerChannel_traceFree,
      diagonalSchurPowerChannel_eq_paths]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro A _
    rw [Fintype.prod_sum]
    simp only [Fintype.prod_ite_zero]
    apply Finset.sum_congr rfl
    intro D _
    dsimp only [schurCyclicPathProduct]
    have hif (a b : ℝ) (d₁ d₂ : Decidable (SchurCyclicCoordinateValid D)) :
        @ite ℝ (SchurCyclicCoordinateValid D) d₁ a b=
          @ite ℝ (SchurCyclicCoordinateValid D) d₂ a b := by
      exact congrArg (fun inst : Decidable (SchurCyclicCoordinateValid D)=>
        @ite ℝ (SchurCyclicCoordinateValid D) inst a b) (Subsingleton.elim d₁ d₂)
    exact hif _ _ _ _
  · simp only [he,ite_false,false_and,Finset.sum_const_zero]

private theorem schurCyclicPathSummand_isPolyFn (hd : d≠0) {l : Fin j → ℕ}
    (e : TraceEndpoints j d) (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      if CyclicTraceEndpoints e ∧ SchurCyclicCoordinateValid D then
        schurCyclicPathProduct v e A D else 0) := by
  by_cases h : CyclicTraceEndpoints e ∧ SchurCyclicCoordinateValid D
  · simp only [ite_eq_left h]
    exact schurCyclicPathProduct_isPolyFn hd e A D
  · simp only [ite_eq_right h]
    exact IsPolyFn.const 0

theorem schurCyclicPowerBlockProduct_trace_isPolyFn (hd : d≠0)
    (l : Fin j → ℕ) (hj : 0< j) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      (List.ofFn (fun b=>schurCyclicPowerBlock v (l b))).prod.trace) := by
  simp_rw [schurCyclicPowerBlockProduct_trace_eq_paths l hj]
  exact IsPolyFn.sum Finset.univ (fun e _=>IsPolyFn.sum Finset.univ
    (fun A _=>IsPolyFn.sum Finset.univ (fun D _=>schurCyclicPathSummand_isPolyFn hd e A D)))

/-- The actual positive cyclic product has this complete signed Wick
formula. All copies share a single original-color pairing. -/
theorem integral_schurCyclicPowerBlockProduct_trace_eq_signedWick (hd : d≠0)
    (l : Fin j → ℕ) (hj : 0< j) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b=>schurCyclicPowerBlock v (l b))).prod.trace ∂gaussianSample d m)=
        schurCyclicSignedWickMass l d m := by
  simp_rw [schurCyclicPowerBlockProduct_trace_eq_paths l hj]
  unfold schurCyclicSignedWickMass
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro A _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro D _
        by_cases h : CyclicTraceEndpoints e ∧ SchurCyclicCoordinateValid D
        · simp only [ite_eq_left h]
          exact integral_schurCyclicPathProduct hd e A D
        · simp only [ite_eq_right h,integral_zero]
      · intro D _
        exact (schurCyclicPathSummand_isPolyFn hd e A D).integrable
    · intro A _
      exact (IsPolyFn.sum Finset.univ
        (fun D _=>schurCyclicPathSummand_isPolyFn hd e A D)).integrable
  · intro e _
    exact (IsPolyFn.sum Finset.univ (fun A _=>IsPolyFn.sum Finset.univ
      (fun D _=>schurCyclicPathSummand_isPolyFn hd e A D))).integrable

/-- The empty matrix product has trace d, not the value1 of an empty
cyclic label sum. It is handled separately in polynomial moments. -/
theorem schurCyclicPowerBlockProduct_trace_zero (v : Fin m → Fin d → ℝ)
    (l : Fin 0 → ℕ) :
    (List.ofFn (fun b=>schurCyclicPowerBlock v (l b))).prod.trace=(d : ℝ) := by
  simp

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `polynomial_moment` -/

section

/-! Finite signed polynomial moments of the actual centered Schur kernel.
The full cyclic Wick pairing stays coupled while every Gram-power length
and every polynomial coefficient is summed. The scalar direction is removed
by its exact one-dimensional trace, including the genuine constant term. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite OriginalEstimatesProof
variable {j d m : ℕ}

theorem traceFreeDiagonalSchurPolynomialKernel_eq_sum_powerBlocks
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    traceFreeDiagonalSchurPolynomialKernel v p=
      ∑n : Fin (p.natDegree+1),p.coeff n.val • schurCyclicPowerBlock v n.val := by
  unfold traceFreeDiagonalSchurPolynomialKernel
  simp only [Polynomial.aeval_eq_sum_range,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  exact (Fin.sum_univ_eq_sum_range (fun n : ℕ=>p.coeff n • schurCyclicPowerBlock v n)
    (p.natDegree+1)).symm

/-- Every coefficient and every block length remains inside the same
finite trace identity. This does not multiply any block expectations. -/
theorem schurCyclicPolynomialProduct_trace_eq_sum_powers
    (v : Fin m → Fin d → ℝ) (p : Fin j → ℝ[X]) :
    (List.ofFn (fun b=>traceFreeDiagonalSchurPolynomialKernel v (p b))).prod.trace=
      ∑L : (∀b,Fin ((p b).natDegree+1)),(∏b,(p b).coeff (L b).val)*
        (List.ofFn (fun b=>schurCyclicPowerBlock v (L b).val)).prod.trace := by
  have hw : List.ofFn (fun b=>traceFreeDiagonalSchurPolynomialKernel v (p b))=
      List.ofFn (fun b=>∑n : Fin ((p b).natDegree+1),
        (p b).coeff n.val • schurCyclicPowerBlock v n.val) :=
    congrArg List.ofFn (funext (fun b=>traceFreeDiagonalSchurPolynomialKernel_eq_sum_powerBlocks v (p b)))
  rw [hw,matrixProduct_sum,Matrix.trace_sum]
  simp_rw [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]

theorem schurCyclicPolynomialProduct_trace_isPolyFn (hd : d≠0)
    (p : Fin j → ℝ[X]) (hj : 0< j) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      (List.ofFn (fun b=>traceFreeDiagonalSchurPolynomialKernel v (p b))).prod.trace) := by
  simp_rw [schurCyclicPolynomialProduct_trace_eq_sum_powers]
  exact IsPolyFn.sum Finset.univ (fun L _=>
    (schurCyclicPowerBlockProduct_trace_isPolyFn hd (fun b=>(L b).val) hj).smul
      (∏b,(p b).coeff (L b).val))

theorem integral_schurCyclicPolynomialProduct_trace_eq_signedWick (hd : d≠0)
    (p : Fin j → ℝ[X]) (hj : 0< j) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b=>traceFreeDiagonalSchurPolynomialKernel v (p b))).prod.trace
        ∂gaussianSample d m)=
      ∑L : (∀b,Fin ((p b).natDegree+1)),(∏b,(p b).coeff (L b).val)*
        schurCyclicSignedWickMass (fun b=>(L b).val) d m := by
  simp_rw [schurCyclicPolynomialProduct_trace_eq_sum_powers]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro L _
    rw [integral_schurCyclicPowerBlockProduct_trace_eq_signedWick hd (fun b=>(L b).val) hj]
  · intro L _
    exact ((schurCyclicPowerBlockProduct_trace_isPolyFn hd (fun b=>(L b).val) hj).smul
      (∏b,(p b).coeff (L b).val)).integrable

/-- The empty matrix product contributes d. It is not represented by an
empty cyclic endpoint-label sum, whose value would instead be1. -/
noncomputable def schurCyclicPolynomialWickMoment (p : ℝ[X]) (j d m : ℕ) : ℝ :=
  if j=0 then (d : ℝ) else
    ∑L : Fin j → Fin (p.natDegree+1),(∏b,p.coeff (L b).val)*
      schurCyclicSignedWickMass (fun b=>(L b).val) d m

theorem schurPolynomialKernel_trace_pow_isPolyFn (hd : d≠0) (p : ℝ[X]) (j : ℕ) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>(traceFreeDiagonalSchurPolynomialKernel v p^j).trace) := by
  by_cases hj : j=0
  · subst j
    simpa using (IsPolyFn.const (d:=d) (m:=m) (d : ℝ))
  · simpa only [List.ofFn_const,List.prod_replicate] using
      (schurCyclicPolynomialProduct_trace_isPolyFn (m:=m) hd (fun _ : Fin j=>p)
        (Nat.pos_of_ne_zero hj))

theorem integral_schurPolynomialKernel_trace_pow_eq_signedWick (hd : d≠0)
    (p : ℝ[X]) (j : ℕ) :
    (∫v : Fin m → Fin d → ℝ,(traceFreeDiagonalSchurPolynomialKernel v p^j).trace
      ∂gaussianSample d m)=schurCyclicPolynomialWickMoment p j d m := by
  by_cases hj : j=0
  · subst j
    simp [schurCyclicPolynomialWickMoment]
  · simpa only [List.ofFn_const,List.prod_replicate,schurCyclicPolynomialWickMoment,hj,ite_false] using
      (integral_schurCyclicPolynomialProduct_trace_eq_signedWick (m:=m) hd
        (fun _ : Fin j=>p) (Nat.pos_of_ne_zero hj))

theorem schurKernelPolynomialTrace_isPolyFn (hd : d≠0) (p F : ℝ[X]) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      (aeval (traceFreeDiagonalSchurPolynomialKernel v p) F).trace) := by
  simp_rw [Polynomial.aeval_eq_sum_range,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  exact IsPolyFn.sum (Finset.range (F.natDegree+1)) (fun n _=>
    (schurPolynomialKernel_trace_pow_isPolyFn hd p n).smul (F.coeff n))

/-- The full outer polynomial is kept signed, including its true
constant-dimensional contribution. -/
theorem integral_schurKernelPolynomialTrace_eq_signedWick (hd : d≠0) (p F : ℝ[X]) :
    (∫v : Fin m → Fin d → ℝ,(aeval (traceFreeDiagonalSchurPolynomialKernel v p) F).trace
      ∂gaussianSample d m)=
      ∑n∈Finset.range (F.natDegree+1),F.coeff n*schurCyclicPolynomialWickMoment p n d m := by
  simp_rw [Polynomial.aeval_eq_sum_range,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,integral_schurPolynomialKernel_trace_pow_eq_signedWick hd]
  · intro n _
    exact ((schurPolynomialKernel_trace_pow_isPolyFn hd p n).smul (F.coeff n)).integrable

private theorem projector_shifted_power_trace (H P : Mat d) (β : ℝ)
    (hP : P*P=P) (hHP : H*P=H) (hPH : P*H=H)
    (htr : ((1 : Mat d)-P).trace=1) (n : ℕ) (hn : 0< n) :
    ((H-β • P)^n).trace=((H-β • (1 : Mat d))^n).trace-(-β)^n := by
  let Z : Mat d:=H-β • P
  let Y : Mat d:=H-β • (1 : Mat d)
  let E : Mat d:=(1 : Mat d)-P
  have hYP : Y*P=Z := by
    dsimp only [Y,Z]
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,hHP]
  have hPZ : P*Z=Z := by
    dsimp only [Z]
    rw [Matrix.mul_sub,hPH,Matrix.mul_smul,hP]
  have hHE : H*E=0 := by
    dsimp only [E]
    rw [Matrix.mul_sub,Matrix.mul_one,hHP,sub_self]
  have hYE : Y*E=(-β) • E := by
    dsimp only [Y]
    simp only [Matrix.sub_mul,hHE,Matrix.smul_mul,Matrix.one_mul,zero_sub,neg_smul]
  have hpowP : ∀t : ℕ,Y^(t+1)*P=Z^(t+1) := by
    intro t
    induction t with
    | zero => simpa only [Nat.zero_add,pow_one] using hYP
    | succ t ih =>
      calc
        _=(Y^(t+1)*Y)*P := by rw [pow_succ]
        _=Y^(t+1)*Z := by rw [Matrix.mul_assoc,hYP]
        _=Y^(t+1)*(P*Z) := by rw [hPZ]
        _=(Y^(t+1)*P)*Z := by rw [Matrix.mul_assoc]
        _=Z^(t+1)*Z := by rw [ih]
        _=_ := (pow_succ Z (t+1)).symm
  have hpowE : ∀t : ℕ,Y^t*E=(-β)^t • E := by
    intro t
    induction t with
    | zero => simp only [pow_zero,Matrix.one_mul,one_smul]
    | succ t ih =>
      rw [pow_succ,Matrix.mul_assoc,hYE,Matrix.mul_smul,ih,smul_smul,pow_succ]
      congr 1
      ring
  cases n with
  | zero => omega
  | succ t =>
    change (Z^(t+1)).trace=(Y^(t+1)).trace-(-β)^(t+1)
    have hPE : P+E=(1 : Mat d) := by dsimp only [E];abel
    have hsplit : Y^(t+1)=Y^(t+1)*P+Y^(t+1)*E := by
      rw [←Matrix.mul_add,hPE,Matrix.mul_one]
    have htrE : E.trace=1:=htr
    have ht:=congrArg Matrix.trace hsplit
    rw [Matrix.trace_add,hpowP t,hpowE (t+1),Matrix.trace_smul,htrE,smul_eq_mul,mul_one] at ht
    linarith

private theorem trace_complement_diagonalCoordinateProjector (hd : d≠0) :
    ((1 : Mat d)-diagonalCoordinateProjector d).trace=1 := by
  have hdR : (d : ℝ)≠0:=Nat.cast_ne_zero.mpr hd
  have he (a : Fin d) : ((1 : Mat d)-diagonalCoordinateProjector d) a a=(d : ℝ)⁻¹ := by
    simp only [Matrix.sub_apply,Matrix.one_apply,diagonalCoordinateProjector,
      traceFreeDiagonalWeight,ite_true]
    ring
  change (∑a : Fin d,((1 : Mat d)-diagonalCoordinateProjector d) a a)=1
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_inv_cancel₀ hdR

/-- Positive even powers remove exactly the scalar span, rather than
silently discarding the polynomial constant term. -/
theorem schurPolynomialKernel_centered_even_trace (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) (β : ℝ) (q : ℕ) (hq : 0< q) :
    ((traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d)^(2*q)).trace=
      (aeval (traceFreeDiagonalSchurPolynomialKernel v p) ((X-C β)^(2*q))).trace-β^(2*q) := by
  have h:=projector_shifted_power_trace (traceFreeDiagonalSchurPolynomialKernel v p)
    (diagonalCoordinateProjector d) β (diagonalCoordinateProjector_sq hd)
    (traceFreeDiagonalSchurPolynomialKernel_mul_projector hd v p)
    (projector_mul_traceFreeDiagonalSchurPolynomialKernel hd v p)
    (trace_complement_diagonalCoordinateProjector hd) (2*q) (by omega)
  have he : aeval (traceFreeDiagonalSchurPolynomialKernel v p) ((X-C β)^(2*q))=
      (traceFreeDiagonalSchurPolynomialKernel v p-β • (1 : Mat d))^(2*q) := by
    simp only [map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
  rw [he]
  simpa only [(even_two_mul q).neg_pow] using h

/-- A genuine centered Kp moment as one finite, fully signed cyclic Wick
expression. The constant sector is (d-1)β²q, not dβ²q or an empty-label1. -/
theorem integral_schurPolynomialKernel_centered_even_trace_eq_signedWick (hd : d≠0)
    (p : ℝ[X]) (β : ℝ) (q : ℕ) (hq : 0< q) :
    (∫v : Fin m → Fin d → ℝ,
      ((traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d)^(2*q)).trace
        ∂gaussianSample d m)=
      (∑n∈Finset.range (((X-C β)^(2*q) : ℝ[X]).natDegree+1),
        ((X-C β)^(2*q) : ℝ[X]).coeff n*schurCyclicPolynomialWickMoment p n d m)-β^(2*q) := by
  simp_rw [schurPolynomialKernel_centered_even_trace hd _ p β q hq]
  have hs:=integral_sub
    (schurKernelPolynomialTrace_isPolyFn (m:=m) hd p ((X-C β)^(2*q))).integrable
    (integrable_const (β^(2*q)))
  calc
    _=(∫v : Fin m → Fin d → ℝ,
        (aeval (traceFreeDiagonalSchurPolynomialKernel v p) ((X-C β)^(2*q))).trace
          ∂gaussianSample d m)-β^(2*q) := by
      simpa only [Pi.sub_apply,integral_const,probReal_univ,one_smul] using hs
    _=_ := by rw [integral_schurKernelPolynomialTrace_eq_signedWick hd]

end EllipsoidFitting.Graph.CompressedLiftGram

end
