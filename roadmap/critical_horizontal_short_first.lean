import graph.polynomial.spectral_escape
import graph.polynomial.vertical.schur_grid_projection
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import graph.polynomial.collision.critical_fourth
import model.invariance
import graph.coefficient_bounds

/-!
# Critical horizontal short first

This module collects the following parts, each in its own section:

- `critical_escape_sum`: Spectral escape from the sum of collision norms
- `critical_glue_root_laplace`: Operator concentration for signed, hollow weighted Gaussian Gram matrices
- `critical_horizontal_short_moments`: High operator moments for horizontal collisions with bounded word cost
- `critical_horizontal_short_probability`: Critical-scale operator tails for short horizontal collisions
- `critical_horizontal_short_first`: Removing all short pairs from the first random collision
-/

/-! ## `critical_escape_sum` -/

section

/-! # Spectral escape from the sum of collision norms

Outside the enlarged spectral edge, all earlier Chebyshev kernels are bounded
by the terminal kernel. Normalization by that kernel permits a single total
collision budget of one half along the full escape chain.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof

private theorem unit_kernel_recurrence (lam : ℝ) (n : ℕ) :
    lam*(varianceChebyshev 1 (n+1)).eval lam =
      (varianceChebyshev 1 (n+2)).eval lam + (varianceChebyshev 1 n).eval lam := by
  rw [varianceChebyshev_add_two]
  simp

/-- Outside the edge the modulus of every Chebyshev mode grows geometrically.
When the degree is at least two and `b ≤ 1/4`, the growth has prefactor two. -/
theorem escape_kernel_growth {lam b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4)
    (hLam : 2+b^2 ≤ |lam|) :
    let U := fun n => |(varianceChebyshev 1 n).eval lam|
    Monotone U ∧ ∀ J : ℕ, 2 ≤ J → 2*(1+b)^J ≤ U J := by
  let U := fun n => |(varianceChebyshev 1 n).eval lam|
  have hU (n : ℕ) : 0 ≤ U n := abs_nonneg _
  have hroom : 1/(1+b)+(1+b) ≤ |lam| := by
    have he : 1/(1+b)+(1+b)=2+b^2/(1+b) := by field_simp; ring
    rw [he]
    exact (add_le_add_right (div_le_self (sq_nonneg _) (by linarith : 1≤1+b)) 2).trans hLam
  have hs (n : ℕ) : (1+b)*U n ≤ U (n+1) := by
    induction n with
    | zero =>
      simp only [U,varianceChebyshev_zero,eval_one,abs_one,mul_one,zero_add,varianceChebyshev_one,eval_X]
      linarith only [hLam,hb',sq_nonneg b]
    | succ n ih =>
      have hprev : U n ≤ 1/(1+b)*U (n+1) := by
        rw [one_div, inv_mul_eq_div]
        exact (le_div_iff₀ (by linarith)).mpr ((mul_comm _ _).le.trans ih)
      have hrec := abs_add_le ((varianceChebyshev 1 (n+2)).eval lam) ((varianceChebyshev 1 n).eval lam)
      rw [←unit_kernel_recurrence,abs_mul] at hrec
      change |lam| *U (n+1) ≤ U (n+2)+U n at hrec
      linarith only [hrec,hprev,mul_le_mul_of_nonneg_right hroom (hU (n+1))]
  refine ⟨monotone_nat_of_le_succ (fun n => (le_mul_of_one_le_left (hU n) (by linarith : 1≤1+b)).trans (hs n)),?_⟩
  intro J hJ
  induction J, hJ using Nat.le_induction with
  | base =>
    have he : U 2 = |lam^2-1| := by
      dsimp [U]
      rw [show (2:ℕ)=0+2 by decide,varianceChebyshev_add_two]
      simp [sq]
    change 2*(1+b)^2 ≤ U 2
    rw [he]
    apply le_trans _ (le_abs_self _)
    have hsq := pow_le_pow_left₀ (show 0≤2+b^2 by positivity) hLam 2
    rw [sq_abs] at hsq
    nlinarith only [hsq,sq_nonneg (b^2),sq_nonneg b,hb']
  | succ n hn ih =>
    rw [pow_succ]
    exact (by nlinarith only [mul_le_mul_of_nonneg_right ih (show 0≤1+b by linarith),hs n] :
      2*((1+b)^n*(1+b)) ≤ U (n+1))

/-- A scalar recurrence with total forcing at most one half still detects
every eigenvalue outside the spectral edge at the original terminal threshold. -/
private theorem scalar_escape_sum {J : ℕ} {lam b : ℝ} (hb : 0< b) (hb' : b≤1/4)
    (hLam : 2+b^2 ≤ |lam|) (hJ : 2≤ J) (z e : ℕ → ℝ) (hz : z 0=1) (ho : z 1=lam)
    (hrec : ∀ n, lam*z (n+1)=z (n+2)+z n+e (n+1))
    (he : ∑ s ∈ Finset.Ico 1 J, |e s| ≤ 1/2) :
    (1+b)^J ≤ |z J| := by
  let U := fun n => (varianceChebyshev 1 n).eval lam
  have hsol := three_term_propagation lam z e (varianceChebyshev 1) (by simp) (by simp)
    (fun n => by simp [varianceChebyshev_add_two]) hz ho hrec J
  simp only [aeval_def] at hsol
  change z J = U J - ∑ s ∈ Finset.Ico 1 J, U (J-1-s)*e s at hsol
  obtain ⟨hmono,hlarge⟩ := escape_kernel_growth hb hb' hLam
  have herr : |∑ s ∈ Finset.Ico 1 J, U (J-1-s)*e s| ≤ |U J| *(1/2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ s ∈ Finset.Ico 1 J, |U J| * |e s| := Finset.sum_le_sum (fun s _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hmono (show J-1-s ≤ J by omega)) (abs_nonneg _))
      _ = |U J| *(∑ s ∈ Finset.Ico 1 J, |e s|) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have h := abs_add_le (z J) (∑ s ∈ Finset.Ico 1 J, U (J-1-s)*e s)
  rw [(eq_sub_iff_add_eq.mp hsol)] at h
  linarith only [h,herr,hlarge J hJ]

/-- Controlling the total collision norm and one terminal horizontal level
confines the retained spectrum. No bound is imposed on an individual location. -/
theorem retained_edge_of_collision_sum {d m J : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) {τ b : ℝ} (hb : 0< b) (hb' : b≤1/4) (hroom : b^2≤τ)
    (hJ : 2≤ J) (hc : ∑ s ∈ Finset.Ico 1 J, ‖semicircleCollision f s v‖ ≤ 1/2)
    (hterminal : ‖horizontalRecurrenceLevel f J v‖ < (1+b)^J) :
    QFBound (evaluate v f) (2+τ) := by
  let Q := evaluate v f
  let H := fun s => horizontalRecurrenceLevel f s v
  have hsym := evaluate_isSymm f v
  have hHerm : Q.IsHermitian := isHermitian_iff_isSymm.mpr hsym
  have hev (i : Fin d) : |hHerm.eigenvalues i| ≤ 2+τ := by
    by_contra! hbad
    let lam := hHerm.eigenvalues i
    let w := hHerm.eigenvectorBasis i
    let x : Fin d → ℝ := w
    have hx : x ⬝ᵥ x = 1 := by
      have h := real_inner_self_eq_norm_sq w
      rw [hHerm.eigenvectorBasis.orthonormal.1 i, one_pow] at h
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h
    have heig : Q *ᵥ x = lam • x := hHerm.mulVec_eigenvectorBasis i
    let F := fun (A : Mat d) => x ⬝ᵥ (A *ᵥ x)
    have hbound (A : Mat d) : |F A| ≤ ‖A‖ := by
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) x (A *ᵥ x)
      have hp := CompressedLiftGram.dotProduct_mulVec_self_le_l2_opNorm A x
      change (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖^2 * (x ⬝ᵥ x) at hp
      have h' : (F A)^2 ≤ (x ⬝ᵥ x) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
        simpa only [F,dotProduct,pow_two] using hCS
      rw [hx, one_mul] at h'
      rw [hx, mul_one] at hp
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ((sq_abs _).le.trans (h'.trans hp))
    have hleft (A : Mat d) : F (Q*A)=lam*F A := by
      dsimp only [F]
      rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec x Q,← Matrix.mulVec_transpose,
        show Qᵀ = Q from hsym,heig,smul_dotProduct,smul_eq_mul]
    have hz : F (H 0)=1 := by simpa only [H,horizontalRecurrenceLevel_zero,F,one_mulVec] using hx
    have ho : F (H 1)=lam := by
      change F (horizontalRecurrenceLevel f 1 v) = _
      rw [horizontalRecurrenceLevel_one]
      change x ⬝ᵥ (Q *ᵥ x) = _
      rw [heig,dotProduct_smul,smul_eq_mul,hx,mul_one]
    have hrec (n : ℕ) : lam*F (H (n+1))= F (H (n+2))+F (H n)+F (semicircleCollision f (n+1) v) := by
      rw [←hleft,horizontal_collision_recurrence]
      simp only [H,F,Matrix.add_mulVec,dotProduct_add]
    have hE : ∑ s ∈ Finset.Ico 1 J, |F (semicircleCollision f s v)| ≤ 1/2 :=
      (Finset.sum_le_sum fun s _ => hbound _).trans hc
    exact (not_le_of_gt hterminal) ((scalar_escape_sum hb hb' (show 2+b^2 ≤ |lam| by
      change 2+τ < |lam| at hbad; linarith) hJ (fun s => F (H s)) (fun s => F (semicircleCollision f s v)) hz ho hrec hE).trans (hbound _))
  have hf := QFBound_cfc hsym (f := id) (r := 2+τ) fun t ht => by
    rw [hHerm.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i,rfl⟩ := ht
    exact hev i
  rwa [cfc_id ℝ Q hHerm.isSelfAdjoint] at hf

end EllipsoidFitting.Roadmap

end

/-! ## `critical_glue_root_laplace` -/

section

/-! # Operator concentration for signed, hollow weighted Gaussian Gram matrices

A finite grid is needed only in the reserved block. Each ambient Gaussian
row is tested against the hollowed outer product of a grid vector extended
by zero off that block. Its zero trace removes the conditional mean.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph SchurRotation CompressedLiftGram.PolynomialDiagonal

variable {d m p : ℕ}

private def hollowOuter {k : ℕ} (x : Fin k → ℝ) : Mat k :=
  fun i j => if i=j then 0 else x i*x j

noncomputable def hollowGram (e : Fin p ↪ Fin d) (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) : Mat p :=
  ∑ s,w s • hollowOuter (fun i => v s (e i))

theorem hollowGram_apply (e : Fin p ↪ Fin d) (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (i j : Fin p) :
    hollowGram e w v i j = if i=j then 0 else ∑ s,v s (e i)*v s (e j)*w s := by
  simp only [hollowGram,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hollowOuter]
  split_ifs <;> simp [*,mul_comm]

private theorem hollowOuter_symm {k : ℕ} (x : Fin k → ℝ) : (hollowOuter x).IsSymm := by
  ext i j
  simp [hollowOuter,eq_comm,mul_comm]

private theorem hollowOuter_energy {k : ℕ} (x : Fin k → ℝ) :
    frobInner (hollowOuter x) (hollowOuter x) ≤ (∑i,x i^2)^2 := by
  rw [frobInner_eq_sum]
  calc
    _ ≤ ∑i,∑j,x i^2*x j^2 := by
      apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i=j
      · simp only [hollowOuter,h,ite_true,zero_mul]; positivity
      · simp only [hollowOuter,h,ite_false]; ring_nf; rfl
    _ = _ := by rw [sq,Finset.sum_mul];simp_rw [Finset.mul_sum]

private theorem hollowOuter_swap {k : ℕ} (x y : Fin k → ℝ) :
    x ⬝ᵥ ((hollowOuter y) *ᵥ x) = y ⬝ᵥ ((hollowOuter x) *ᵥ y) := by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [hollowOuter]
  split_ifs <;> ring

private noncomputable def extendProbe (e : Fin p ↪ Fin d) (x : Fin p → ℝ) : Fin d → ℝ :=
  Function.extend e x 0

private theorem extendProbe_energy (e : Fin p ↪ Fin d) (x : Fin p → ℝ) :
    (∑j,extendProbe e x j^2)=euclidean x^2 := by
  rw [euclidean_sq,dotProduct]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro j hj
    simp [extendProbe,Function.extend_apply' _ _ _ hj]
  · intro i
    simp [extendProbe,e.injective.extend_apply,sq]

private theorem extendProbe_quad (e : Fin p ↪ Fin d) (x : Fin p → ℝ) (y : Fin d → ℝ) :
    (fun j => y (e j)) ⬝ᵥ (hollowOuter x *ᵥ fun j => y (e j)) =
      y ⬝ᵥ (hollowOuter (extendProbe e x) *ᵥ y) := by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Fintype.sum_of_injective e e.injective
  · intro j hj
    simp [hollowOuter,extendProbe,Function.extend_apply' _ _ _ hj]
  · intro i
    apply Fintype.sum_of_injective e e.injective
    · intro j hj
      simp [hollowOuter,extendProbe,Function.extend_apply' _ _ _ hj]
    · intro j
      simp [hollowOuter,extendProbe,e.injective.extend_apply]

private theorem hollowGram_quad (e : Fin p ↪ Fin d) (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (x : Fin p → ℝ) :
    x ⬝ᵥ (hollowGram e w v *ᵥ x) =
      ∑s, v s ⬝ᵥ ((w s • hollowOuter (extendProbe e x)) *ᵥ v s) := by
  simp only [hollowGram,Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul]
  apply Finset.sum_congr rfl fun s _ => congrArg (w s * ·) ?_
  exact (hollowOuter_swap _ _).trans (extendProbe_quad e x (v s))

private theorem signed_quadratic_laplace (hd : 0< d) (F : Mat d) (hs : F.IsSymm)
    (hF : frobInner F F≤1) (ht : F.trace=0) (w : Fin m → ℝ) (hw : ∀s,|w s|≤1) :
    (∫⁻v,ENNReal.ofReal (Real.exp ((d:ℝ)/8*∑s,v s ⬝ᵥ ((w s • F) *ᵥ v s))) ∂gaussianSample d m) ≤
      ENNReal.ofReal (Real.exp ((∑s,w s^2)/8)) := by
  let f (s : Fin m) (x : Fin d → ℝ) := Real.exp ((d:ℝ)/8*(x ⬝ᵥ ((w s • F) *ᵥ x)))
  have hrow (s : Fin m) : Integrable (f s) (gaussianPoint d) ∧
      (∫x,f s x ∂gaussianPoint d) ≤ Real.exp (w s^2/8) := by
    have he : frobInner (w s • F) (w s • F)=w s^2*frobInner F F := by
      rw [frobInner_smul_left,frobInner_comm F _,frobInner_smul_left]
      ring
    have hh : w s^2*frobInner F F≤ w s^2 := by simpa using mul_le_mul_of_nonneg_left hF (sq_nonneg (w s))
    have h1 : w s^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hw s) 2
    obtain ⟨hi,hb⟩ := single_quadratic_laplace_energy hd (w s • F) (hs.smul _) (he.le.trans (hh.trans h1))
    refine ⟨hi,hb.trans (Real.exp_le_exp.mpr ?_)⟩
    rw [Matrix.trace_smul,ht,smul_zero,zero_add,he]
    linarith only [hh]
  have hi : Integrable (fun v : Fin m → Fin d → ℝ => ∏s,f s (v s)) (gaussianSample d m) :=
    Integrable.fintype_prod (fun s => (hrow s).1)
  simp_rw [Finset.mul_sum,Real.exp_sum]
  change (∫⁻v,ENNReal.ofReal (∏s,f s (v s)) ∂gaussianSample d m) ≤ _
  rw [←ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  rw [show gaussianSample d m=Measure.pi (fun _ : Fin m => gaussianPoint d) from rfl,
    integral_fintype_prod_eq_prod (fun s => f s),Finset.sum_div,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun s _ => integral_nonneg fun _ => (Real.exp_pos _).le) (fun s _ => (hrow s).2)

private theorem hollowGram_probe_upper (hd : 0< d) (e : Fin p ↪ Fin d) (w : Fin m → ℝ)
    (hw : ∀s,|w s|≤1) (x : Fin p → ℝ) (hx : euclidean x≤1) (R : ℝ) :
    gaussianSample d m {v | R< x ⬝ᵥ (hollowGram e w v *ᵥ x)} ≤
      ENNReal.ofReal (Real.exp (((∑s,w s^2)-(d:ℝ)*R)/8)) := by
  let F := hollowOuter (extendProbe e x)
  let Q := fun (v : Fin m → Fin d → ℝ) => ∑ s,v s ⬝ᵥ ((w s • F) *ᵥ v s)
  have ht : F.trace=0 := by simp [F,Matrix.trace,Matrix.diag,hollowOuter]
  have hF : frobInner F F≤1 := by
    apply (hollowOuter_energy _).trans
    rw [extendProbe_energy]
    exact (pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ (euclidean_nonneg _) hx 2).trans_eq (one_pow _)) 2).trans_eq (one_pow _)
  have hi := signed_quadratic_laplace hd F (hollowOuter_symm _) hF ht w hw
  let E (t : ℝ) := ENNReal.ofReal (Real.exp ((d:ℝ)/8*t))
  have hE : Measurable (fun v => E (Q v)) := by
    dsimp only [E,Q,Matrix.mulVec,dotProduct]
    fun_prop
  have hμ := meas_ge_le_lintegral_div (μ:=gaussianSample d m) hE.aemeasurable
    (show E R≠0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') ENNReal.ofReal_ne_top
  have hsub : {v | R< x ⬝ᵥ (hollowGram e w v *ᵥ x)} ⊆ {v | E R≤ E (Q v)} := by
    intro v h
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left _ (by positivity)))
    exact (h.le.trans_eq (hollowGram_quad e w v x))
  apply ((measure_mono hsub).trans hμ).trans
  apply (ENNReal.div_le_div_right hi _).trans
  dsimp only [E]
  rw [←ENNReal.ofReal_div_of_pos (Real.exp_pos _),←Real.exp_sub]
  apply le_of_eq
  congr 2
  ring

private theorem hollowGram_probe_tail (hd : 0< d) (e : Fin p ↪ Fin d) (w : Fin m → ℝ)
    (hw : ∀s,|w s|≤1) (x : Fin p → ℝ) (hx : euclidean x≤1) (R : ℝ) :
    gaussianSample d m {v | R < |x ⬝ᵥ (hollowGram e w v *ᵥ x)| } ≤
      ENNReal.ofReal (2*Real.exp (((∑s,w s^2)-(d:ℝ)*R)/8)) := by
  let A (l : Fin m → ℝ) := {v | R< x ⬝ᵥ (hollowGram e l v *ᵥ x)}
  have hp := hollowGram_probe_upper hd e w hw x hx R
  have hn := hollowGram_probe_upper hd e (-w) (fun s => by simpa using hw s) x hx R
  have hsub : {v | R < |x ⬝ᵥ (hollowGram e w v *ᵥ x)| } ⊆ A w ∪ A (-w) := by
    intro v h
    change R < |x ⬝ᵥ (hollowGram e w v *ᵥ x)| at h
    rcases lt_abs.mp h with h|h
    · exact Or.inl h
    · right
      simpa only [A,Set.mem_ofPred_eq,hollowGram,Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,
        Matrix.neg_mulVec,dotProduct_neg] using h
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  apply (add_le_add hp hn).trans_eq
  simp only [Pi.neg_apply,neg_sq]
  rw [←ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,two_mul]

/-- Only the reserved block dimension contributes to the size of the net.
The row weights enter through their squared sum, with either sign allowed. -/
theorem hollowGram_operator_tail (hd : 0< d) (hp : 0< p) (e : Fin p ↪ Fin d) (w : Fin m → ℝ)
    (hw : ∀s,|w s|≤1) (R : ℝ) (hR : 0≤ R) :
    gaussianSample d m {v | 8*R<‖hollowGram e w v‖} ≤
      ENNReal.ofReal (((16*p+1)^p:ℕ)* (2*Real.exp (((∑s,w s^2)-(d:ℝ)*R)/8))) := by
  let S (g : Grid p) := {v | R < |gridProbe g ⬝ᵥ (hollowGram e w v *ᵥ gridProbe g)| }
  have hsub : {v | 8*R<‖hollowGram e w v‖} ⊆ ⋃g,S g := by
    intro v hv
    by_contra hn
    have ht (g : Grid p) : |gridProbe g ⬝ᵥ (hollowGram e w v *ᵥ gridProbe g)|≤ R :=
      le_of_not_gt fun h => hn (Set.mem_iUnion.mpr ⟨g,h⟩)
    have hs : (hollowGram e w v).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply,hollowGram_apply]
      by_cases h : i=j
      · simp [h]
      · simp [h,Ne.symm h,mul_comm]
    exact (not_lt.mpr (MiddleTailSourceVariance.norm_le_of_qfBound
      (qfBound_of_grid hp _ hs hR ht) (by positivity))) hv
  apply (measure_mono hsub).trans ((measure_iUnion_fintype_le _ S).trans ?_)
  apply (Finset.sum_le_sum fun g _ => hollowGram_probe_tail hd e w hw _ (gridProbe_le_one g) R).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp [Grid,Fintype.card_pi]

/-- At failure scale exp(-T), one can choose L as the larger of the largest
absolute row weight and its Euclidean norm divided by sqrt(T). -/
theorem hollowGram_operator_bernstein (hd : 0< d) (hp : 0< p) (e : Fin p ↪ Fin d) (w : Fin m → ℝ)
    (L T : ℝ) (hL : 0< L) (hT : 0≤ T) (hw : ∀s,|w s|≤ L) (h2 : (∑s,w s^2)≤ L^2*T) :
    gaussianSample d m {v | 72*L*T/(d:ℝ)<‖hollowGram e w v‖} ≤
      ENNReal.ofReal (((16*p+1)^p:ℕ)*(2*Real.exp (-T))) := by
  let l (s : Fin m) := w s/L
  have h1 (s) : |l s|≤1 := by
    rw [show |l s|=|w s|/L from (abs_div _ _).trans (by rw [abs_of_pos hL]),div_le_iff₀ hL,one_mul]
    exact hw s
  have he : ∑s,l s^2≤ T := by
    simp only [l,div_pow,←Finset.sum_div]
    exact (div_le_iff₀ (sq_pos_of_pos hL)).mpr ((mul_comm T _).symm ▸ h2)
  have hm (v : Fin m → Fin d → ℝ) : hollowGram e w v = L • hollowGram e l v := by
    simp only [hollowGram,Finset.smul_sum,smul_smul,l]
    simp only [show ∀ s,L*(w s/L)=w s by intro s;field_simp]
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hs : {v | 72*L*T/(d:ℝ)<‖hollowGram e w v‖} ⊆ {v | 8*(9*T/(d:ℝ))<‖hollowGram e l v‖} := by
    intro v hv
    change 72*L*T/(d:ℝ)<‖hollowGram e w v‖ at hv
    rw [hm v,norm_smul,Real.norm_eq_abs,abs_of_pos hL] at hv
    exact (lt_of_mul_lt_mul_left (a:=L) ((show L*(8*(9*T/(d:ℝ)))=72*L*T/d by ring).trans_lt hv) hL.le)
  apply (measure_mono hs).trans ((hollowGram_operator_tail hd hp e l h1 _ (by positivity)).trans ?_)
  apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity)) (Nat.cast_nonneg _))
  rw [show (d:ℝ)*(9*T/d)=9*T by field_simp]
  linarith only [he]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_horizontal_short_moments` -/

section

/-! # High operator moments for horizontal collisions with bounded word cost

For a product with `2q` collision copies, every surviving Gaussian diagram
has dimension deficit at least `q`. The dimension factor can be kept intact
when the counts of trees and Wick diagrams are charged to the total word cost.
-/

open Filter MeasureTheory Matrix Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  CorePhysical ActualMixedCollision HorizontalJoin HorizontalChainMoments CostConstrainedWords
open private word_diagram_count cost_word_count from graph.polynomial.collision.large_deficit

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- The survivor restriction on the actual centered and nonbacktracking copies
forces one unit of dimension loss for every pair of collision copies. -/
theorem survivor_deficit {q n d m : ℕ} (hd : 0< d) (f : DerivationTree →₀ ℝ)
    (X : SupportedOriginalWickInput f (2*q*(n+2))) (C flip : Fin (2*q) → Bool)
    (hsector : recoveredPatternSector X.trees C flip X.pattern)
    (hcenter : Disjoint (uniformBlockMarks (fun i => if C i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) X.witness))
    (hl : actualWickLabelFactor X.trees d m X.pattern ≠ 0) :
    (q:ℤ) ≤ dimensionDeficit X.trees X.pattern := by
  let z := dimensionDeficit X.trees X.pattern
  have hz := dimensionDeficit_nonneg X.trees d X.pattern
    (overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness)
  have he : dimensionDeficit X.trees X.pattern=(z.toNat:ℤ) := (Int.toNat_of_nonneg hz).symm
  have hp := ActualOrientedIntervals.recoveredPatternSector_survivor_property
    (Dv:=∑ i,(Shapes X.trees i).vertexCount) f hd X C flip hsector hcenter hl he
    (fun i => Finset.single_le_sum (f:=fun i => (Shapes X.trees i).vertexCount) (fun i _ => Nat.zero_le _) (Finset.mem_univ i))
  let I := (encodeOrientedReferenceMarkedSurvivor (q:=q) hd ⟨X,hp⟩).1.2.1
  have hI : q ≤ I.val.val := I.property
  have hmax : I.val.val < z.toNat+1 := I.val.isLt
  omega

private theorem label_bound {q k d m : ℕ} (hd : 0< d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1)
    (ts : Fin k → DerivationTree) (p : TraceOverlapPattern (Shapes ts)) (w : OverlapWickWitness p)
    (hz : (q:ℤ) ≤ dimensionDeficit ts p) :
    actualWickLabelFactor ts d m p ≤ (d:ℝ)^(1-(q:ℝ)) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have h := actualWickLabelFactor_le_actual_aspect (m:=m) ts hd p w
  have ha := pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hm (n:=Nat.card (Quotient p.square))
  have hr : (q:ℝ) ≤ (dimensionDeficit ts p:ℤ) := by exact_mod_cast hz
  apply h.trans
  calc
    _ ≤ (d:ℝ)*(d:ℝ)^(-(q:ℝ)) := mul_le_mul (mul_le_of_le_one_right hd0.le ha)
      (Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg hr)) (Real.rpow_nonneg hd0.le _) hd0.le
    _ = _ := by simpa only [Real.rpow_one,sub_eq_add_neg] using (Real.rpow_add hd0 1 (-(q:ℝ))).symm

/-- The count depends on the sum of the costs of the trees in the replicated
word. It uses both the finite tree count and the finite Wick pairing count. -/
private theorem deficit_mass {q k d m M : ℕ} (hd : 0< d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1)
    (f : DerivationTree →₀ ℝ) (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost)
    (hM : ∀ w : Fin k → f.support, ∑ i, (w i).val.cost ≤ M) :
    (∑ X : SupportedOriginalWickInput f k,
      @ite ℝ ((q:ℤ) ≤ dimensionDeficit X.trees X.pattern) (Classical.propDecidable _) (supportedOriginalWickWeight d m X) 0) ≤
      (240+4*(M:ℝ))^(9*M) * (d:ℝ)^(1-(q:ℝ)) := by
  let B := 240+4*(M:ℝ)
  let x := (d:ℝ)^(1-(q:ℝ))
  have hx : 0≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB : 1≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α:=ℝ) M]
  have hcW : Fintype.card (Fin k → f.support) ≤ 48^M := by
    apply le_trans _ cost_word_count
    simpa using family_card_le_of_total_cost (Finset.univ : Finset (Fin k → f.support))
      (fun w i => (w i).val) (fun w u h => funext (fun i => Subtype.ext (congrFun h i))) M (fun w _ => hM w)
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _w : Fin k → f.support, B^(8*M) * ((5:ℝ)^M*x) := by
      apply Finset.sum_le_sum
      intro w _
      let ts := fun i => (w i).val
      let R := ∑ i, (ts i).cost
      have hR : R≤ M := hM w
      have hD : (Nat.card (PatternWickWitness (Shapes ts)):ℝ) ≤ B^(8*M) := by
        have h := word_diagram_count ts
        change Nat.card (PatternWickWitness (Shapes ts)) ≤ (4*R+1)^(8*R) at h
        apply (by exact_mod_cast h : (Nat.card (PatternWickWitness (Shapes ts)):ℝ) ≤ ((4*R+1:ℕ):ℝ)^(8*R)).trans
        have hb : ((4*R+1:ℕ):ℝ) ≤ B := by dsimp [B]; push_cast; exact_mod_cast (by omega : 4*R+1≤240+4*M)
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hb _).trans (pow_le_pow_right₀ hB (by omega))
      have hw : (∏ i, |f (ts i)|) ≤ (5:ℝ)^M := by
        calc
          _ ≤ ∏ i, (5:ℝ)^(ts i).cost := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hc _ (w i).property)
          _ ≤ _ := by rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ (by norm_num) hR
      calc
        _ ≤ ∑ _Y : PatternWickWitness (Shapes ts), (5:ℝ)^M*x := by
          apply Finset.sum_le_sum
          intro Y _
          split_ifs with hy
          · exact mul_le_mul hw (label_bound hd hm ts Y.1 Y.2 hy) (actualWickLabelFactor_nonneg ..) (by positivity)
          · positivity
        _ ≤ _ := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
          exact mul_le_mul_of_nonneg_right hD (by positivity)
    _ ≤ (48:ℝ)^M*(B^(8*M)*((5:ℝ)^M*x)) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcW) (by positivity)
    _ = (240:ℝ)^M*B^(8*M)*x := by rw [show (240:ℝ)=48*5 by norm_num,mul_pow]; ring
    _ ≤ _ := by
      have hBM : (240:ℝ)^M ≤ B^M := pow_le_pow_left₀ (by norm_num) (by dsimp [B]; linarith only [Nat.cast_nonneg (α:=ℝ) M]) _
      rw [show 9*M=M+8*M by omega,pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBM (by positivity)) hx

/-- The actual alternating trace moment of the sum of the two random collision
sectors. The estimate is uniform in their signed coefficients. -/
theorem trace_moment {d m n M q : ℕ} (hd : 0< d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1) (hq : 0< q)
    (f : DerivationTree →₀ ℝ) (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost)
    (hM : ∀ w : Fin (2*q*(n+2)) → f.support, ∑ i, (w i).val.cost ≤ M) :
    (∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f (n+1) v
      ((A*A.transpose)^q).trace ∂gaussianSample d m) ≤
      (2:ℝ)^(2*q)*(240+4*(M:ℝ))^(9*M)*(d:ℝ)^(1-(q:ℝ)) := by
  let flip := alternatingFlip q
  have he (v : Fin m → Fin d → ℝ) :
      ((randomCollisionPart f (n+1) v * (randomCollisionPart f (n+1) v).transpose)^q).trace =
        ∑ C : Fin (2*q) → Bool, (List.ofFn (fun i : Fin (2*q) => orientedMatrix
          (randomCollisionLevel f n (C i) v) (flip i))).prod.trace := by
    rw [←product_alternatingMatrix]
    have hadd (i : Fin (2*q)) : orientedMatrix (randomCollisionPart f (n+1) v) (flip i) =
        ∑ b : Bool, orientedMatrix (randomCollisionLevel f n b v) (flip i) := by
      rw [← orientedMatrix_sum]
      congr 1
      simp [randomCollisionLevel,randomCollisionPart,add_comm]
    change (List.ofFn (fun i : Fin (2*q) => orientedMatrix (randomCollisionPart f (n+1) v) (flip i))).prod.trace = _
    simp_rw [hadd]
    rw [matrixProduct_sum,Matrix.trace_sum]
  simp_rw [he]
  rw [integral_finsetSum]
  · apply (Finset.sum_le_sum fun C _ => (integral_trace_randomCollisionLevel_product_le_supported_mass
      f C flip (by positivity) _ (fun X => survivor_deficit hd f X C flip)).trans
      (deficit_mass (q:=q) hd hm f hc hM)).trans_eq
    simp [mul_assoc]
  · intro C _
    apply (matrixProduct_trace_isPolyFn _ (fun i j k => ?_)).integrable
    cases flip i <;> simp only [orientedMatrix,Bool.false_eq_true,ite_false,ite_true,Matrix.transpose_apply] <;>
      apply randomCollisionLevel_isPolyFn

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_horizontal_short_probability` -/

section

/-! # Critical-scale operator tails for short horizontal collisions

The actual two-sector operator has a polynomially small upper tail at
the inverse-square-root scale with arbitrary subpower slack whenever
the level times the tree cutoff is at most the square root of log d. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  CorePhysical ActualMixedCollision HorizontalJoin HorizontalChainMoments

/-- Finite-sample operator tail from the signed Schatten moment, before
choosing the degree or the radius. -/
theorem operator_tail {d m n M q : ℕ} (hd : 0< d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1) (hq : 0< q)
    (f : DerivationTree →₀ ℝ) (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost)
    (hM : ∀ w : Fin (2*(2*q)*(n+2)) → f.support, ∑ i, (w i).val.cost ≤ M) {r : ℝ} (hr : 0< r) :
    gaussianSample d m {v | r < ‖randomCollisionPart f (n+1) v‖} ≤
      ENNReal.ofReal ((2:ℝ)^(4*q)*(240+4*(M:ℝ))^(9*M)*(d:ℝ)^(1-2*(q:ℝ))/r^(4*q)) := by
  let A := fun v : Fin m → Fin d → ℝ => randomCollisionPart f (n+1) v
  let T := fun v => ((A v*(A v).transpose)^(2*q)).trace
  let μ := gaussianSample d m
  have hpoly (i j) : IsPolyFn (fun v => A v i j) := by
    have h := (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f false i j).add
      (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f true i j)
    simpa only [A, randomCollisionPart, Matrix.add_apply, randomCollisionLevel,
      Bool.false_eq_true,ite_false,ite_true] using h
  have hi : Integrable T μ := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) (2*q)).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ (fun k _ => (hpoly i k).mul (hpoly j k))
  have hp (v) : ‖A v‖^(4*q) ≤ T v := norm_four_mul_le_trace_mul_transpose _ hq
  have htrace := trace_moment hd hm (mul_pos (by decide : 0<2) hq) f hc hM
  change (∫ v,T v ∂μ) ≤ _ at htrace
  have hh := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun v => (pow_nonneg (norm_nonneg _) _).trans (hp v))) hi (r^(4*q))
  apply (measure_mono (t:={v | r^(4*q) ≤ T v}) (fun v hv =>
    (pow_le_pow_left₀ hr.le (le_of_lt hv) (4*q)).trans (hp v))).trans
  rw [←ofReal_measureReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (pow_pos hr _),mul_comm]
  apply hh.trans
  simpa only [Nat.cast_mul,Nat.cast_ofNat,←Nat.mul_assoc,show 2*2=4 by decide] using htrace

private theorem small_word_budget (C : ℝ) (hC : 0< C) :
    ∀ᶠ d : ℕ in atTop, ∀ M : ℕ, (M:ℝ) ≤ C*Real.sqrt (Real.log d) →
      (240+4*(M:ℝ))^(9*M) ≤ (d:ℝ) := by
  let t := fun d : ℕ => Real.sqrt (Real.log d)
  have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  let Z := fun d : ℕ => 240+4*C*t d
  have hZ : Tendsto Z atTop atTop := tendsto_atTop_add_const_left _ _
    (ht.const_mul_atTop (by positivity : 0<4*C))
  let D := (240+4*C)
  have hD : 0< D := by dsimp [D]; positivity
  filter_upwards [ht.eventually_ge_atTop 1, hZ.eventually (Real.isLittleO_log_id_atTop.def
    (show 0<1/(9*C*D) by positivity)),eventually_ge_atTop (1:ℕ)] with d ht1 hZ1 hd M hM
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd'
  have hZ0 : 1≤ Z d := by dsimp [Z]; nlinarith only [ht1,hC,mul_le_mul_of_nonneg_left ht1 hC.le]
  have hlog' : Real.log (Z d) ≤ 1/(9*C*D)*Z d := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hZ0),abs_of_nonneg (zero_le_one.trans hZ0)] using hZ1
  have hZb : Z d ≤ D*t d := by dsimp [Z,D]; nlinarith only [ht1]
  have hl : Real.log (240+4*(M:ℝ)) ≤ t d/(9*C) := by
    apply (Real.log_le_log (by positivity) (by dsimp [Z]; linarith only [hM])).trans (hlog'.trans ?_)
    calc
      _ ≤ 1/(9*C*D)*(D*t d) := mul_le_mul_of_nonneg_left hZb (by positivity)
      _ = _ := by field_simp
  have hM' : (M:ℝ) ≤ C*t d := hM
  have hz := mul_le_mul hM' hl (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) M])) (by positivity : 0≤ C*t d)
  have ht2 : (t d)^2=Real.log d := Real.sq_sqrt (Real.log_nonneg hd')
  have he := (Real.log_le_log_iff (by positivity : 0<(240+4*(M:ℝ))^(9*M)) hd0).mp
  apply he
  rw [Real.log_pow]
  push_cast
  have hid : C*t d*(t d/(9*C))=(t d)^2/9 := by field_simp
  rw [hid,ht2] at hz
  linarith only [hz]

/-- The estimate is uniform in the coefficients, the level, and the cutoff.
The radius includes the factor one quarter needed to reserve part of the
original first-collision budget for longer words. -/
theorem short_operator_tail {η : ℝ} (hη : 0<η) (A : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m n S : ℕ) (f : DerivationTree →₀ ℝ),
      (m:ℝ)/(d:ℝ)^2 ≤ 1 → (∀ t ∈ f.support, |f t| ≤ 5^t.cost) →
      (∀ t ∈ f.support, t.cost ≤ S) →
      ((n+2:ℕ):ℝ)*(S:ℝ) ≤ Real.sqrt (Real.log d) →
      gaussianSample d m {v | (d:ℝ)^(-(1/2:ℝ)+η)/4 < ‖randomCollisionPart f (n+1) v‖} ≤
        ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (((A:ℝ)+4)/(4*η))
  have hq' := (div_lt_iff₀ (by positivity : 0<4*η)).mp hq
  have hq0 : 0< q := Nat.cast_pos.mp ((by positivity : 0<((A:ℝ)+4)/(4*η)).trans hq)
  let C := 4*(q:ℝ)
  have hC : 0< C := by dsimp [C]; positivity
  filter_upwards [small_word_budget C hC,eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((8:ℝ)^(4*q))] with d hb hd hconst
  intro m n S f hm hc hS hs
  let M := 2*(2*q)*(n+2)*S
  have hM : ∀ w : Fin (2*(2*q)*(n+2)) → f.support, ∑ i, (w i).val.cost ≤ M := by
    intro w
    exact (Finset.sum_le_sum (fun i _ => hS _ (w i).property)).trans_eq (by simp [M])
  have hMd : (M:ℝ) ≤ C*Real.sqrt (Real.log d) := by
    dsimp only [M,C]; push_cast at *
    nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) q)]
  have hd' : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd'
  have ht := operator_tail (by omega : 0< d) hm hq0 f hc hM (by positivity : 0<(d:ℝ)^(-(1/2:ℝ)+η)/4)
  apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_pow,←Real.rpow_mul_natCast hd0.le,div_div_eq_mul_div]
  calc
    _ ≤ ((2:ℝ)^(4*q)*(d:ℝ)*(d:ℝ)^(1-2*(q:ℝ)))*4^(4*q)/(d:ℝ)^((-(1/2:ℝ)+η)*(4*q:ℕ)) := by
      gcongr
      exact hb M hMd
    _ = (8:ℝ)^(4*q)*(d:ℝ)^(2-4*(q:ℝ)*η) := by
      rw [show (8:ℝ)=2*4 by norm_num,mul_pow]
      rw [show (2-4*(q:ℝ)*η)=1+(1-2*(q:ℝ))-((-(1/2:ℝ)+η)*((4*q:ℕ):ℝ)) by push_cast; ring,
        Real.rpow_sub hd0 (1+(1-2*(q:ℝ))) _,Real.rpow_add hd0 1 (1-2*(q:ℝ)),Real.rpow_one]
      ring
    _ ≤ (d:ℝ)*(d:ℝ)^(2-4*(q:ℝ)*η) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (d:ℝ)^(3-4*(q:ℝ)*η) := by
      rw [show (3-4*(q:ℝ)*η)=1+(2-4*(q:ℝ)*η) by ring,Real.rpow_add hd0,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd' (by linarith only [hq'])

/-- All collisions along a short initial escape chain can be added in operator
norm. The loss is proportional to its length, including every random sector. -/
theorem short_escape_tail {η : ℝ} (hη : 0<η) (A : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m J S : ℕ) (f : DerivationTree →₀ ℝ),
      (m:ℝ)/(d:ℝ)^2 ≤ 1 → (∀ t ∈ f.support, |f t| ≤ 5^t.cost) →
      (∀ t ∈ f.support, t.cost ≤ S) → J ≤ d → (J:ℝ)*S ≤ Real.sqrt (Real.log d) →
      gaussianSample d m {v | (J:ℝ)*((d:ℝ)^(-(1/2:ℝ)+η)/4) <
        ∑ s ∈ Finset.Ico 1 J, ‖randomCollisionPart f s v‖} ≤
        ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  filter_upwards [short_operator_tail hη (A+1),eventually_ge_atTop (1:ℕ)] with d hd hd1
  intro m J S f hm hc hS hJ hs
  let I := Finset.Ico 1 J
  let r := (d:ℝ)^(-(1/2:ℝ)+η)/4
  let B := fun s => {v : Fin m → Fin d → ℝ | r < ‖randomCollisionPart f s v‖}
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd1
  have hr : 0≤ r := by dsimp only [r]; positivity
  have hcard : (I.card:ℝ) ≤ J := by exact_mod_cast (show I.card ≤ J by simp [I])
  have hB (s : ℕ) (hs' : s∈I) : gaussianSample d m (B s) ≤ ENNReal.ofReal ((d:ℝ)^(-((A+1:ℕ):ℝ))) := by
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hs'
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
    exact hd m n S f hm hc hS ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show n+2≤ J by omega)) (Nat.cast_nonneg S)).trans hs)
  apply (measure_mono (t:=⋃ s∈I,B s) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · intro v hv
    by_contra h
    have hnone (s : ℕ) (hs' : s∈I) : ‖randomCollisionPart f s v‖ ≤ r := by
      apply le_of_not_gt
      exact fun hh => h (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs',hh⟩⟩)
    have hh := Finset.sum_le_sum hnone
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    exact (not_lt_of_ge (hh.trans (mul_le_mul_of_nonneg_right hcard hr))) hv
  · apply (Finset.sum_le_sum hB).trans
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (d:ℝ)*(d:ℝ)^(-((A+1:ℕ):ℝ)) := mul_le_mul_of_nonneg_right
        (hcard.trans (by exact_mod_cast hJ)) (by positivity)
      _ = _ := by
        rw [show -(A:ℝ)=1+(-((A+1:ℕ):ℝ)) by push_cast; ring,Real.rpow_add hd0,Real.rpow_one]

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_horizontal_short_first` -/

section

/-! # Removing all short pairs from the first random collision

The cutoff grows as half the square root of log d. All ordered pairs with
both trees below the cutoff satisfy the critical operator estimate. The
remaining matrix is the original signed sum over the complementary pairs.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  HorizontalJoin ActualMixedCollision

/-- Retain precisely the original coefficients at tree costs at most `S`. -/
noncomputable def shortInput (S : ℕ) (f : DerivationTree →₀ ℝ) : DerivationTree →₀ ℝ :=
  f.filter (fun t => t.cost≤ S)

/-- Radius of the tree-cost truncation in the first collision. -/
noncomputable def firstCutoff (d : ℕ) : ℕ := ⌊Real.sqrt (Real.log d)/2⌋₊

private theorem cutoff_le (d : ℕ) : 2*(firstCutoff d:ℝ) ≤ Real.sqrt (Real.log d) := by
  have h := Nat.floor_le (by positivity : 0≤ Real.sqrt (Real.log d)/2)
  change 2*((⌊Real.sqrt (Real.log d)/2⌋₊ : ℕ):ℝ) ≤ _
  linarith only [h]

theorem firstCutoff_tendsto : Tendsto firstCutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have ht := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually_ge_atTop (2*(k:ℝ))
  filter_upwards [ht] with d h
  exact Nat.le_floor (by change 2*(k:ℝ)≤ Real.sqrt (Real.log d) at h; linarith)

/-- Both random sectors attached to the given ordered tree pair. -/
noncomputable def firstPair {d m : ℕ} (t u : DerivationTree) (v : Fin m → Fin d → ℝ) : Mat d :=
  nonbacktrackCollisionMatrix (Cactus.encode t) (Cactus.encode u) v +
    centeredBacktrackMatrix (Cactus.encode t) (Cactus.encode u) v

private theorem first_sum {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    randomCollisionPart f 1 v =
      ∑ t ∈ f.support, ∑ u ∈ f.support, (f t*f u) • firstPair t u v := by
  unfold randomCollisionPart
  simp only [nonbacktrackingCollisionLevel,centeredBacktrackLevel,terminalWordSum,
    firstPair,smul_add,Finset.sum_add_distrib]
  have h (K : DerivationTree → DerivationTree → Mat d) :
      (∑ t : f.support, ∑ u : f.support, K t.val u.val) = ∑ t ∈ f.support, ∑ u ∈ f.support, K t u :=
    (Finset.sum_coe_sort f.support (fun t => ∑ u : f.support, K t u.val)).trans
      (Finset.sum_congr rfl (fun t _ => Finset.sum_coe_sort f.support (K t)))
  exact congrArg₂ (·+·) (h (fun t u => (f t*f u) • nonbacktrackCollisionMatrix (Cactus.encode t) (Cactus.encode u) v))
    (h (fun t u => (f t*f u) • centeredBacktrackMatrix (Cactus.encode t) (Cactus.encode u) v))

/-- The remaining pairs in the actual first random collision. Coefficients
keep their signs and each ordered pair occurs once. -/
noncomputable def firstLongPairs {d m : ℕ} (S : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ t ∈ f.support, ∑ u ∈ f.support, if S< t.cost ∨ S< u.cost
    then (f t*f u) • firstPair t u v else 0

/-- Exact split of the full first random collision into the controlled short
matrix and the contribution of all pairs containing a long tree. -/
theorem first_split {d m : ℕ} (S : ℕ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    randomCollisionPart f 1 v = randomCollisionPart (shortInput S f) 1 v + firstLongPairs S f v := by
  rw [first_sum,first_sum]
  unfold shortInput firstLongPairs
  simp only [Finsupp.support_filter,Finset.sum_filter,Finsupp.filter_apply]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.cost≤ S
  · simp only [ht,ite_true,not_lt.mpr ht,false_or,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u.cost≤ S <;> simp [hu,not_lt.mpr,show (S< u.cost) ↔ ¬u.cost≤ S from not_le.symm]
  · simp [ht,lt_of_not_ge ht]

/-- The first collision with two short trees satisfies the critical operator
bound with any polynomial failure rate, uniformly over all original inputs
with the coefficient envelope. -/
theorem short_first_tail {η : ℝ} (hη : 0<η) (A : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (f : DerivationTree →₀ ℝ),
      (m:ℝ)/(d:ℝ)^2 ≤ 1 → (∀ t ∈ f.support, |f t| ≤ 5^t.cost) →
      gaussianSample d m {v | (d:ℝ)^(-(1/2:ℝ)+η)/4 <
        ‖randomCollisionPart (shortInput (firstCutoff d) f) 1 v‖} ≤ ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  filter_upwards [short_operator_tail hη A] with d hd
  intro m f hm hc
  apply hd m 0 (firstCutoff d) _ hm
  · intro t ht
    simp only [shortInput,Finsupp.support_filter,Finset.mem_filter] at ht
    simpa only [shortInput,Finsupp.filter_apply,ht.2,ite_true] using hc t ht.1
  · intro t ht
    simp only [shortInput,Finsupp.support_filter,Finset.mem_filter] at ht
    exact ht.2
  · simpa using cutoff_le d

/-- At the first step the target follows from just the signed long-pair matrix
at one quarter of the unhalved radius. -/
theorem first_good_of_long {η : ℝ} (hη : 0<η) {m : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ)
    (hm : ∀ᶠ d : ℕ in atTop, (m d:ℝ)/(d:ℝ)^2 ≤ 1)
    (hc : ∀ᶠ d : ℕ in atTop, ∀ t ∈ (f d).support, |f d t| ≤ 5^t.cost)
    (hL : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖firstLongPairs (firstCutoff d) (f d) v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+η)/4)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖randomCollisionPart (f d) 1 v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+η)/2) := by
  have hS : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖randomCollisionPart (shortInput (firstCutoff d) (f d)) 1 v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+η)/4) := by
    have he := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal he) (Eventually.of_forall fun _ => zero_le)
    filter_upwards [short_first_tail hη 1,hm,hc] with d h hm' hc'
    simpa only [not_le,Nat.cast_one,Function.comp_apply,Real.rpow_neg_one] using h (m d) (f d) hm' hc'
  apply (hS.and hL).mono
  exact Eventually.of_forall fun d v ⟨h₁,h₂⟩ => by
    rw [first_split (firstCutoff d)]
    exact (norm_add_le _ _).trans (by linarith only [h₁,h₂])

end EllipsoidFitting.Roadmap.ShortCollision

end
