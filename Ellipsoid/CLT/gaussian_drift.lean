import Ellipsoid.Library.random_matrix.gaussian

/-! # The Gaussian integral of the angular model polynomial

Compute the expected value of the model on the shifted contour in two ways.
Its monomials give the Hermite weights of the signed correction. Centering
the quadratic inside the square gives the drift and the level penalty.
-/

noncomputable section
open EllipsoidFitting MeasureTheory ProbabilityTheory

namespace AngularCoefficient

/-- Formal standard Gaussian moments and the Hermite recurrence for
E[Z^k Heᵢ(Z)]. Only moments through order four occur. -/
def moment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1 : ℝ) * moment k

def weight : ℕ → ℕ → ℝ
  | 0, k => moment k
  | 1, k => moment (k + 1)
  | i + 2, k => weight (i + 1) (k + 1) - (i + 1 : ℝ) * weight i k

/-- A triple (c,i,k) stands for c z^(i+2) t^k. -/
def terms (b a : ℝ) : List (ℝ × ℕ × ℕ) :=
  let A : ℝ := 32/15
  let B : ℝ := -32/5
  let C : ℝ := 12/5
  [(2, 2, 0), (-8, 1, 1), (8*(1-b^2), 0, 2),
   (b^2*a^2, 0, 0), (2*b^2*a*A, 2, 0), (2*b^2*a*B, 1, 1), (2*b^2*a*C, 0, 2),
   (b^2*A^2, 4, 0), (2*b^2*A*B, 3, 1), (b^2*(B^2+2*A*C), 2, 2),
   (2*b^2*B*C, 1, 3), (b^2*C^2, 0, 4)]

def drift (b a : ℝ) : ℝ :=
  ((terms b a).map fun u => u.1 * weight u.2.1 u.2.2).sum

/-- The polynomial `F_a(z,s)` after canceling the double pole.
Paper: Lemma 4.10. -/
def modelPolynomial (b a : ℝ) (z s : ℂ) : ℂ :=
  2*(z - 2*s)^2 - 8*(b:ℂ)^2*s^2 +
    (b:ℂ)^2*((a:ℂ) + 32/15*z^2 - 32/5*z*s + 12/5*s^2)^2

private abbrev law := (gaussianReal 0 1).prod (gaussianReal 0 1)

private def Mean (f : ℝ × ℝ → ℂ) (c : ℂ) : Prop :=
  Integrable f law ∧ (∫ p, f p ∂law) = c

private theorem Mean.add {f g : ℝ × ℝ → ℂ} {c d : ℂ} (hf : Mean f c) (hg : Mean g d) :
    Mean (fun p => f p + g p) (c+d) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem Mean.mul {f : ℝ × ℝ → ℂ} {c : ℂ} (hf : Mean f c) (k : ℂ) :
    Mean (fun p => k * f p) (k*c) :=
  ⟨hf.1.const_mul k, by rw [integral_const_mul, hf.2]⟩

private theorem Mean.congr {f g : ℝ × ℝ → ℂ} {c d : ℂ} (hf : Mean f c)
    (h : ∀ p, f p = g p) (e : c = d) : Mean g d := by
  rwa [← funext h, ← e]

private theorem raw (j k : ℕ) :
    Mean (fun p => (p.1:ℂ)^j * (p.2:ℂ)^k) ((moment j : ℂ) * moment k) := by
  have hm (i : ℕ) : (∫ x : ℝ, x^i ∂gaussianReal 0 1) = moment i := by
    induction i using Nat.twoStepInduction with
    | zero => simp [moment]
    | one => simp [moment, integral_id_gaussianReal]
    | more i h _ => rw [integral_gaussian_pow_add_two, h, moment]; simp
  simp only [Mean, ← Complex.ofReal_pow]
  refine ⟨(Graph.gaussian_pow_integrable 1 j).ofReal.mul_prod
    (Graph.gaussian_pow_integrable 1 k).ofReal, ?_⟩
  rw [integral_prod_mul (fun x : ℝ => ((x^j:ℝ):ℂ)) (fun y : ℝ => ((y^k:ℝ):ℂ)),
    integral_complex_ofReal, integral_complex_ofReal, hm, hm]

/-- Integrating the imaginary coordinate gives the Hermite polynomials
through degree four, the highest power of `z` in the model. -/
private theorem hermite (i k : ℕ) (hi : i ≤ 4) :
    Mean (fun p => ((p.1:ℂ) + Complex.I*p.2)^i * (p.1:ℂ)^k) (weight i k) := by
  interval_cases i
  · refine (raw k 0).congr ?_ ?_
    · intro p; ring
    · norm_num [weight, moment]
  · refine ((raw (k+1) 0).add ((raw k 1).mul Complex.I)).congr ?_ ?_
    · intro p; ring
    · norm_num [weight, moment]
  · refine (((raw (k+2) 0).add ((raw (k+1) 1).mul (2*Complex.I))).add
      ((raw k 2).mul (-1))).congr ?_ ?_
    · intro p; ring_nf; rw [Complex.I_sq]; ring
    · norm_num [weight, moment]; ring
  · refine ((((raw (k+3) 0).add ((raw (k+2) 1).mul (3*Complex.I))).add
      ((raw (k+1) 2).mul (-3))).add ((raw k 3).mul (-Complex.I))).congr ?_ ?_
    · intro p; ring_nf; rw [Complex.I_sq, Complex.I_pow_three]; ring
    · norm_num [weight, moment]; ring
  · refine (((((raw (k+4) 0).add ((raw (k+3) 1).mul (4*Complex.I))).add
      ((raw (k+2) 2).mul (-6))).add ((raw (k+1) 3).mul (-4*Complex.I))).add
      (raw k 4)).congr ?_ ?_
    · intro p; ring_nf; rw [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring
    · norm_num [weight, moment]; ring

private theorem sum_terms (L : List (ℝ × ℕ × ℕ)) (hL : ∀ t ∈ L, t.2.1 ≤ 4) :
    Mean (fun p => (L.map fun t => (t.1:ℂ) * (((p.1:ℂ) + Complex.I*p.2)^t.2.1 *
      (p.1:ℂ)^t.2.2)).sum) ((L.map fun t => t.1 * weight t.2.1 t.2.2).sum : ℝ) := by
  induction L with
  | nil => simp [Mean]
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, Complex.ofReal_mul]
    exact ((hermite t.2.1 t.2.2 (hL t List.mem_cons_self)).mul t.1).add
      (ih fun u hu => hL u (List.mem_cons_of_mem _ hu))

/-- The expected model polynomial on two independent standard normals
is the coefficient obtained by the Hermite recurrence.
Paper: Lemma 4.10. -/
theorem gaussian_mean_eq_drift (b a : ℝ) :
    (∫ p : ℝ × ℝ, modelPolynomial b a (p.1 + Complex.I*p.2) p.1
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = (drift b a : ℂ) := by
  have h := sum_terms (terms b a) (by norm_num [terms, List.forall_mem_cons])
  refine h.2.symm ▸ ?_
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  simp only [modelPolynomial, terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private def quadratic (x y : ℂ) : ℂ := (-28*x^2 - 32*Complex.I*x*y - 32*y^2)/15

private theorem quadratic_eq (x y : ℂ) :
    32/15*(x+Complex.I*y)^2 - 32/5*(x+Complex.I*y)*x + 12/5*x^2 =
      quadratic x y := by
  unfold quadratic
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem square_mean (a : ℝ) :
    Mean (fun p => ((a:ℂ) + quadratic p.1 p.2)^2) (((a:ℂ)-4)^2 + 288/25) := by
  let A : ℂ := -28/15
  let B : ℂ := -32*Complex.I/15
  let C : ℂ := -32/15
  have h := ((raw 0 0).mul ((a:ℂ)^2)).add <|
    ((raw 2 0).mul (2*a*A)).add <| ((raw 1 1).mul (2*a*B)).add <|
    ((raw 0 2).mul (2*a*C)).add <| ((raw 4 0).mul (A^2)).add <|
    ((raw 3 1).mul (2*A*B)).add <| ((raw 2 2).mul (B^2 + 2*A*C)).add <|
    ((raw 1 3).mul (2*B*C)).add ((raw 0 4).mul (C^2))
  refine h.congr ?_ ?_
  · intro p
    dsimp [quadratic, A, B, C]
    ring
  · norm_num [moment, A, B, C]
    ring_nf
    rw [Complex.I_sq]
    ring

private theorem remainder_mean (b : ℝ) :
    Mean (fun p => 2*((p.1:ℂ) + Complex.I*p.2 - 2*p.1)^2 - 8*(b:ℂ)^2*p.1^2)
      (-8*(b:ℂ)^2) := by
  refine ((((raw 2 0).mul (2-8*(b:ℂ)^2)).add ((raw 1 1).mul (-4*Complex.I))).add
    ((raw 0 2).mul (-2))).congr ?_ ?_
  · intro p; ring_nf; rw [Complex.I_sq]; ring
  · norm_num [moment]; ring

/-- The square contributes the level penalty and `288/25`. The two
remaining terms subtract eight from that constant.
Paper: Lemma 4.10. -/
theorem gaussian_mean_eq (b a : ℝ) :
    (∫ p : ℝ × ℝ, modelPolynomial b a (p.1 + Complex.I*p.2) p.1
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (b:ℂ)^2 * (88/25 + ((a:ℂ)-4)^2) := by
  have h := (remainder_mean b).add ((square_mean a).mul ((b:ℂ)^2))
  refine (h.congr (g := fun p => modelPolynomial b a (p.1 + Complex.I*p.2) p.1)
    ?_ (d := (b:ℂ)^2 * (88/25 + ((a:ℂ)-4)^2)) ?_).2
  · intro p
    rw [← quadratic_eq, modelPolynomial]
    ring
  · ring

/-- Recover the closed form of the angular drift by Gaussian integration.
Paper: Lemma 4.10. -/
theorem drift_eq (b a : ℝ) :
    drift b a = b^2 * (88/25 + (a-4)^2) := by
  apply Complex.ofReal_inj.mp
  rw [← gaussian_mean_eq_drift, gaussian_mean_eq]
  push_cast
  rfl

end AngularCoefficient
