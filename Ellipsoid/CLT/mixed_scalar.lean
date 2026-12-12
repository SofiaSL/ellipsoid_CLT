import Ellipsoid.CLT.fourier_correction
import Ellipsoid.CLT.mixed_blend
import Ellipsoid.CLT.level_transfer

/-!
# The single scalar test on mixed traces

This computes the full contour integral before replacing the pure moments
of the probe. The ideal semicircle moments then give the four statistics
that enter the late-row comparison.
-/

noncomputable section
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open RowVariation

/-! ## The four mixed traces -/

/-- Here `M` uses the ordering of `blend1` through `blend4`, with matrices
`V` and `U` in that order. In particular `M 1 = τ(UV)` and `M 4 = τ(U²)`. -/
def traceH2 (p : ℂ) (M : ℕ → ℂ) := (M 2 - M 0/2)/p

def traceH3 (p : ℂ) (M : ℕ → ℂ) := (M 3 - p)/p

def traceN (M : ℕ → ℂ) := 2*M 9 + M 10 - 1 - (M 0)^2/2

/-- The statistic which may survive a late cut. Here `M 7 = τ(U²V)`.
Paper: Which traces can matter near the end, equation (8). -/
def traceJ (p : ℂ) (M : ℕ → ℂ) :=
  traceN M - 3/2*traceH3 p M + 3*(traceH2 p M - M 7)^2 - (M 7)^2

def scalarMain (a p : ℂ) (M : ℕ → ℂ) :=
  let h := a*p*M 0/2
  traceJ p M + h^2 + 2*h*(traceH2 p M-M 7) + 4*p/3*M 5*traceH2 p M - 2*p*M 8

/-- Exact error from the pure probe moments. The coefficients `e` and `f`
multiply `s` and `s³` in the rescaled cubic, respectively. -/
def scalarRemainder (a p : ℂ) (M P : ℕ → ℂ) :=
  let h := a*p*M 0/2
  let c := p*M 5/3
  let e := -a*P 1/2
  let f := (P 1/2-P 3/3)/p^2
  3/4 * (M 0*P 1/p) + (P 4/2-P 2+1/4-(P 1)^2/2)/(2*p^2) +
    e*(h+2*c-2*M 7+3/2*traceH2 p M) +
    f*(3/2*h+6*c-6*M 7+5*traceH2 p M) + e^2/4 + e*f + 15/8*f^2

/-- The polynomial `Wₐ = R + Pₐ²/2` in the variables `z` and `s = t p`,
with the factor of `√2` in `Pₐ` already squared. -/
def scalarPolynomial (a p : ℂ) (M P : ℕ → ℂ) (z s : ℂ) :=
  let t := s/p
  let q := blend1 z (-t) M P
  blend4 z (-t) M P/2 - t^2*blend2 z (-t) M P + t^4/4 - t^2*q^2/2 +
    ((a/2-t^2/2)*q + blend3 z (-t) M P/3)^2

/-! ## Integrating one quartic and one squared cubic -/

private def expansion (h e c m b f r t n u v : ℂ) : List (ℂ × ℕ × ℕ) :=
  [(h^2,2,0),(2*h*e,1,1),(e^2,0,2),
   (r+2*h*c,4,0),(t+2*e*c-2*h*m,3,1),(n+2*h*b-2*e*m,2,2),
   (u+2*h*f+2*e*b,1,3),(v+2*e*f,0,4),
   (c^2,6,0),(-2*c*m,5,1),(m^2+2*c*b,4,2),(2*c*f-2*m*b,3,3),
   (b^2-2*m*f,2,4),(2*b*f,1,5),(f^2,0,6)]

private theorem expand (h e c m b f r t n u v z s : ℂ) :
    (r*z^4 + t*z^3*s + n*z^2*s^2 + u*z*s^3 + v*s^4) +
      (h*z + e*s + c*z^3 - m*z^2*s + b*z*s^2 + f*s^3)^2 =
    testPolynomial (expansion h e c m b f r t n u v) z s := by
  simp only [testPolynomial,expansion,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem evaluate (h e c m b f r t n u v : ℂ) :
    scalarTest (testPolynomial (expansion h e c m b f r t n u v)) =
    n + t + 3/4*u + v/2 + h^2 + 2*h*(b-m) + 4*c*b + 3*(b-m)^2 - m^2 +
    e*(h+2*c-2*m+3/2*b) + f*(3/2*h+6*c-6*m+5*b) + e^2/4 + e*f + 15/8*f^2 := by
  rw [scalarTest_polynomial]
  · norm_num [expansion,monomialWeight,Nat.factorial]
    ring
  · simp only [expansion,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp only <;> decide

private theorem cubic_eq (a p : ℂ) (M P : ℕ → ℂ) (hp : p ≠ 0) (z s : ℂ) :
    p*((a/2-(s/p)^2/2)*blend1 z (-(s/p)) M P + blend3 z (-(s/p)) M P/3) =
      a*p*M 0/2*z + (-a*P 1/2)*s + p*M 5/3*z^3 - M 7*z^2*s +
        traceH2 p M*z*s^2 + (P 1/2-P 3/3)/p^2*s^3 := by
  unfold traceH2 blend1 blend3
  field_simp
  ring

private theorem quartic_eq (p : ℂ) (M P : ℕ → ℂ) (hp : p ≠ 0) (h1 : M 1 = p)
    (h4 : M 4 = 1) (z s : ℂ) :
    p^2 * (blend4 z (-(s/p)) M P/2 - (s/p)^2*blend2 z (-(s/p)) M P +
      (s/p)^4/4 - (s/p)^2*(blend1 z (-(s/p)) M P)^2/2) =
      (p^2*M 6/2)*z^4 + (-2*p*M 8)*z^3*s + traceN M*z^2*s^2 +
        (-2*traceH3 p M+M 0*P 1/p)*z*s^3 +
        (P 4/2-P 2+1/4-(P 1)^2/2)/p^2*s^4 := by
  rw [blend4,blend2,blend1,traceN,traceH3,h1,h4]
  field_simp
  ring

/-- The entire rescaled polynomial, including both pure probe errors. -/
def scalarTerms (a p : ℂ) (M P : ℕ → ℂ) :=
  expansion (a*p*M 0/2) (-a*P 1/2) (p*M 5/3) (M 7) (traceH2 p M) ((P 1/2-P 3/3)/p^2)
    (p^2*M 6/2) (-2*p*M 8) (traceN M) (-2*traceH3 p M+M 0*P 1/p)
    ((P 4/2-P 2+1/4-(P 1)^2/2)/p^2)

theorem scalarTerms_eq (a p : ℂ) (M P : ℕ → ℂ) (hp : p ≠ 0) (h1 : M 1 = p)
    (h4 : M 4 = 1) (z s : ℂ) :
    p^2 * scalarPolynomial a p M P z s = testPolynomial (scalarTerms a p M P) z s := by
  simp only [scalarPolynomial,scalarTerms]
  rw [mul_add,← mul_pow p,quartic_eq p M P hp h1 h4,cubic_eq a p M P hp,expand]

/-- Exact scalar test. Only the pure probe deviations contribute to
`scalarRemainder`. The terms containing `τ(U⁴)` and `τ(U³)²` disappear.
Paper: Which traces can matter near the end, equation (9). -/
theorem scalar_exact (a p : ℂ) (M P : ℕ → ℂ) (hp : p ≠ 0) (h1 : M 1 = p)
    (h4 : M 4 = 1) :
    p^2 * scalarTest (scalarPolynomial a p M P) = scalarMain a p M + scalarRemainder a p M P := by
  rw [← scalarTest_const_mul,show (fun z s => p^2 * scalarPolynomial a p M P z s) =
    testPolynomial (scalarTerms a p M P) from funext fun z => funext (scalarTerms_eq a p M P hp h1 h4 z)]
  rw [scalarTerms,evaluate]
  simp only [scalarMain,scalarRemainder,traceJ]
  ring

/-- With the first four semicircle moments the error in (9) is zero. -/
theorem scalar_ideal (a p : ℂ) (M P : ℕ → ℂ) (hp : p ≠ 0) (h1 : M 1 = p) (h4 : M 4 = 1)
    (v1 : P 1 = 0) (v2 : P 2 = 1/2) (v3 : P 3 = 0) (v4 : P 4 = 1/2) :
    p^2 * scalarTest (scalarPolynomial a p M P) = scalarMain a p M := by
  rw [scalar_exact a p M P hp h1 h4]
  norm_num [scalarRemainder,v1,v2,v3,v4]

/-! ## From the actual projection to the normalized traces -/

open TighterWindow PilotWidth Real Matrix MeasureTheory Set
variable {d : ℕ}

/-- A matrix in the normalization of the mixed-trace formulas. -/
def traceMatrix (X : Mat d) := (√(d:ℝ))⁻¹ • X

private theorem argument_eq (X G : Mat d) (z : ℂ) (t : ℝ) :
    argument X G t z = z • Complex.ofRealHom.mapMatrix (traceMatrix X) +
      (-(t:ℂ)) • Complex.ofRealHom.mapMatrix (traceMatrix G) := by
  have he (M : Mat d) : Complex.ofRealHom.mapMatrix (traceMatrix M) =
      (√d:ℂ)⁻¹ • Complex.ofRealHom.mapMatrix M := by
    ext i j
    change (((√d)⁻¹*M i j : ℝ) : ℂ) = (√d:ℂ)⁻¹ * (M i j:ℂ)
    push_cast
    rfl
  rw [argument,he,he,smul_sub,neg_smul,← sub_eq_add_neg,smul_comm z,smul_comm (t:ℂ)]

private theorem angular_eq (a : ℝ) (A : CMat d) (t : ℝ) :
    (Level.angularP a A t)^2/2 =
      (((a:ℂ)/2-(t:ℂ)^2/2)*tau A + tau (A^3)/3)^2 := by
  have hw : (√2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hinv : (√2:ℂ)⁻¹ = (√2:ℂ)/2 := by
    have hn : (√2:ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(2:ℝ) ≠ 0)
    field_simp
    rw [hw]
  have he : Level.angularP a A t =
      (√2:ℂ)*(((a:ℂ)/2-(t:ℂ)^2/2)*tau A + tau (A^3)/3) := by
    rw [Level.angularP,Level.linearTerm,angularP,div_eq_mul_inv _ (√2:ℂ),hinv]
    ring
  rw [he,mul_pow,hw]
  ring

/-- The polynomial is the actual signed correction at every point of
the Fourier contour, including nonideal pure probe moments. -/
theorem scalarPolynomial_eq_evenCorrection (a p : ℝ) (X G : Mat d) (z : ℂ) (s : ℝ) :
    scalarPolynomial a p (measured (traceMatrix G) (traceMatrix X)) (ordinary (traceMatrix G))
        z s = Level.evenCorrection a X G (s/p) z := by
  simp only [scalarPolynomial,Level.evenCorrection,← Complex.ofReal_div]
  rw [← blend1_eq,← blend2_eq,← blend3_eq,← blend4_eq,← argument_eq,pow_one,angular_eq,angularR]

private theorem trace_pair (d : ℕ) (hd : 0 < d) (X G : Mat d) (hs : X.IsSymm) :
    value [true,false] (traceMatrix G) (traceMatrix X) = frobInner X G / (d:ℝ)^2 := by
  have hm : (√(d:ℝ)) ≠ 0 := by positivity
  change (d:ℝ)⁻¹ * (traceMatrix G * (traceMatrix X * (1:Mat d))).trace = _
  simp only [traceMatrix,Matrix.mul_one,smul_mul_assoc,
    mul_smul_comm,trace_smul,smul_eq_mul,frobInner,hs.eq,trace_mul_comm G X]
  field_simp
  rw [sq_sqrt (by positivity)]

theorem measured_endpoint (K : SectionCone (MatE d)) (x : MatE d) (hd : 0 < d)
    (hs : (toMat (K.proj x)).IsSymm) (hn : 0 < ‖K.proj x‖) :
    let M := measured (traceMatrix (symPart (toMat x))) (traceMatrix (endpointMatrix K x))
    M 1 = (probeRadius K x : ℂ) ∧ M 4 = 1 := by
  have hx : (endpointMatrix K x).IsSymm := by
    rw [endpointMatrix,Matrix.IsSymm,transpose_smul,hs.eq]
  constructor
  · rw [measured,shape,trace_pair d hd _ _ hx,endpoint_inner K x hs,probeRadius]
    push_cast
    field_simp
  · change (value [true,false] (traceMatrix (endpointMatrix K x))
        (traceMatrix (endpointMatrix K x)) : ℂ) = 1
    rw [trace_pair d hd _ _ hx,← norm_sq_ofMat,endpoint_norm K x hn,div_self (by positivity)]
    simp

/-- The full signed correction for a projected probe. This equality precedes
the truncation of the two integration ranges in the row comparison.
Paper: Which traces can matter near the end, equation (9). -/
theorem scalar_at_probe (a : ℝ) (K : SectionCone (MatE d)) (x : MatE d) (hd : 0 < d)
    (hs : (toMat (K.proj x)).IsSymm) (hn : 0 < ‖K.proj x‖) :
    let p := probeRadius K x
    let X := endpointMatrix K x
    let G := symPart (toMat x)
    let M := measured (traceMatrix G) (traceMatrix X)
    let P := ordinary (traceMatrix G)
    (p:ℂ)^2 * (2 * ∫ s in Ioi (0:ℝ), (2*(π:ℂ))⁻¹ * ∫ u,
      leading s u * Level.evenCorrection a X G (s/p) (line u) / (line u)^2) =
        scalarMain a p M + scalarRemainder a p M P := by
  intro p X G M P
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (by unfold p probeRadius; positivity : p ≠ 0)
  obtain ⟨h1,h4⟩ := measured_endpoint K x hd hs hn
  simp_rw [← scalarPolynomial_eq_evenCorrection]
  exact scalar_exact a p M P hp h1 h4

/-- The full contour term has an integrable inner kernel at every ray
parameter and an absolutely integrable outer profile on the positive ray. -/
theorem scalar_at_probe_integrable (a : ℝ) (K : SectionCone (MatE d)) (x : MatE d) (hd : 0 < d)
    (hs : (toMat (K.proj x)).IsSymm) (hn : 0 < ‖K.proj x‖) :
    let p := probeRadius K x
    let X := endpointMatrix K x
    let G := symPart (toMat x)
    let F := fun s u : ℝ => leading s u * Level.evenCorrection a X G (s/p) (line u) / (line u)^2
    (∀ s, Integrable (F s)) ∧
      IntegrableOn (fun s => (2*(π:ℂ))⁻¹ * ∫ u, F s u) (Ioi 0) := by
  intro p X G F
  let L := scalarTerms a p (measured (traceMatrix G) (traceMatrix X)) (ordinary (traceMatrix G))
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (by unfold p probeRadius; positivity : p ≠ 0)
  obtain ⟨h1,h4⟩ := measured_endpoint K x hd hs hn
  have he (s u : ℝ) : F s u =
      ((p:ℂ)^2)⁻¹ * (leading s u * testPolynomial L (line u) s / (line u)^2) := by
    unfold L F X G
    rw [← scalarTerms_eq _ _ _ _ hp h1 h4,scalarPolynomial_eq_evenCorrection]
    field_simp
  constructor
  · intro s
    rw [funext (he s)]
    exact (testPolynomial_integral L s).1.const_mul _
  · simp_rw [he,integral_const_mul,mul_left_comm (2*(π:ℂ))⁻¹ ((p:ℂ)^2)⁻¹,
      fun s => (testPolynomial_integral L s).2]
    exact (testSeries_int L).const_mul _

end EllipsoidFitting.CriticalCLT.GOE.Mixed
