import tighter.ks_logdet_line
import tighter.ks_prop_2_14_objective
import tighter.features

/-!
# Coordinates on the trace-`d` slice and the log-det barrier line data (worker A05)

* `dirSpace d` : the traceless symmetric matrices, as a subspace of the Frobenius space
  `EuclideanSpace ℝ (Fin d × Fin d)`; `dirE a` (`a : Fin (dirDim d)`) an orthonormal basis
  (`dirE_orth`), each symmetric (`dirE_isHermitian`) and traceless (`dirE_trace`), spanning
  (`dirE_span`).
* `coordθ c = I + ∑ₐ cₐ Eₐ`; `coordθ_add_smul`, `frobPair_coordθ`, `frobRidge_coordθ`,
  `traceDomain_eq_coord` (every point of `R_d°` is `coordθ` of its coordinates).
* `barrierLineData_logDet` : `BarrierLineData (logDetBarrier ∘ coordθ) Dc c K` at every
  `c ∈ Dc` with `K_{ab} = tr(Eₐ R⁻¹ E_b R⁻¹)`, `R = coordθ c`.
-/

open Matrix Real Set Filter Topology

set_option maxRecDepth 10000

namespace EllipsoidFitting.TighterWindow.KS214

variable {d : ℕ}

/-! ## The direction space and an orthonormal basis -/

/-- `vec`/`unvec` between matrices and the Frobenius Euclidean space. -/
def matOf (w : EuclideanSpace ℝ (Fin d × Fin d)) : SqMat d := Matrix.of fun i j => w (i, j)

/-- Traceless symmetric matrices. -/
def dirSpace (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d)) where
  carrier := {w | (∀ i j, w (i, j) = w (j, i)) ∧ ∑ i, w (i, i) = 0}
  add_mem' := by
    intro x y hx hy
    refine ⟨fun i j => ?_, ?_⟩
    · simp only [PiLp.add_apply, hx.1 i j, hy.1 i j]
    · simp only [PiLp.add_apply, Finset.sum_add_distrib, hx.2, hy.2, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    refine ⟨fun i j => ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, hx.1 i j]
    · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2, mul_zero]

/-- The dimension `m = dim V`. -/
noncomputable def dirDim (d : ℕ) : ℕ := Module.finrank ℝ (dirSpace d)

noncomputable def dirBasis (d : ℕ) : OrthonormalBasis (Fin (dirDim d)) ℝ (dirSpace d) :=
  stdOrthonormalBasis ℝ (dirSpace d)

/-- The basis matrices `Eₐ`. -/
noncomputable def dirE (a : Fin (dirDim d)) : SqMat d :=
  matOf ((dirBasis d a : dirSpace d) : EuclideanSpace ℝ (Fin d × Fin d))

theorem dirE_mem (a : Fin (dirDim d)) :
    ((dirBasis d a : dirSpace d) : EuclideanSpace ℝ (Fin d × Fin d)) ∈ dirSpace d :=
  (dirBasis d a).2

theorem dirE_isHermitian (a : Fin (dirDim d)) : (dirE a).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, dirE, matOf, of_apply]
  exact ((dirE_mem a).1 j i)

theorem dirE_trace (a : Fin (dirDim d)) : (dirE a).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, dirE, matOf, of_apply]
  exact (dirE_mem a).2

theorem inner_eq_sum (x y : EuclideanSpace ℝ (Fin d × Fin d)) :
    inner ℝ x y = ∑ i, ∑ j, x (i, j) * y (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [mul_comm]

theorem dirE_orth (a b : Fin (dirDim d)) :
    ∑ i, ∑ j, dirE a i j * dirE b i j = if a = b then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (dirBasis d).orthonormal) a b
  rw [Submodule.coe_inner, inner_eq_sum] at h
  simpa [dirE, matOf] using h

/-- Every traceless symmetric `S` is `∑ₐ ⟨Eₐ, S⟩ Eₐ`. -/
theorem dirE_span {S : SqMat d} (hS : S.IsHermitian) (htr : S.trace = 0) :
    S = ∑ a, frobPair (dirE a) S • dirE a := by
  set w : EuclideanSpace ℝ (Fin d × Fin d) := WithLp.toLp 2 (fun ij => S ij.1 ij.2)
  have hw : w ∈ dirSpace d := by
    refine ⟨fun i j => ?_, ?_⟩
    · have := congrFun (congrFun hS.eq i) j
      simpa [w, conjTranspose_apply] using this.symm
    · simpa [w, Matrix.trace, Matrix.diag] using htr
  have hrep := (dirBasis d).sum_repr' ⟨w, hw⟩
  ext i j
  have := congrArg (fun x : dirSpace d => ((x : EuclideanSpace ℝ (Fin d × Fin d)) (i, j))) hrep
  simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hS' : (w : EuclideanSpace ℝ (Fin d × Fin d)) (i, j) = S i j := rfl
  rw [← hS', ← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Submodule.coe_inner, inner_eq_sum]
  simp [dirE, matOf, frobPair_apply, w]

/-! ## Coordinates -/

/-- `θ(c) = I + ∑ₐ cₐ Eₐ`. -/
noncomputable def coordθ (c : Fin (dirDim d) → ℝ) : SqMat d := 1 + ∑ a, c a • dirE a

/-- The direction `S_v = ∑ₐ vₐ Eₐ`. -/
noncomputable def dirS (v : Fin (dirDim d) → ℝ) : SqMat d := ∑ a, v a • dirE a

theorem coordθ_add_smul (c v : Fin (dirDim d) → ℝ) (t : ℝ) :
    coordθ (c + t • v) = coordθ c + t • dirS v := by
  unfold coordθ dirS
  rw [add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]

theorem dirS_isHermitian (v : Fin (dirDim d) → ℝ) : (dirS v).IsHermitian := by
  unfold dirS Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, (dirE_isHermitian a).eq]
  simp

theorem dirS_trace (v : Fin (dirDim d) → ℝ) : (dirS v).trace = 0 := by
  unfold dirS; simp [Matrix.trace_sum, Matrix.trace_smul, dirE_trace]

theorem coordθ_trace (c : Fin (dirDim d) → ℝ) : (coordθ c).trace = d := by
  have := dirS_trace c
  unfold coordθ; unfold dirS at this
  rw [Matrix.trace_add, this, Matrix.trace_one]; simp

theorem coordθ_mem_iff (c : Fin (dirDim d) → ℝ) : coordθ c ∈ traceDomain d ↔ (coordθ c).PosDef :=
  ⟨fun h => h.1, fun h => ⟨h, coordθ_trace c⟩⟩

/-- Coordinates of a point of `R_d°`. -/
noncomputable def coordOf (θ : SqMat d) : Fin (dirDim d) → ℝ := fun a => frobPair (dirE a) (θ - 1)

theorem coordθ_coordOf {θ : SqMat d} (hθ : θ ∈ traceDomain d) : coordθ (coordOf θ) = θ := by
  have hH : (θ - 1).IsHermitian := hθ.1.1.sub (isHermitian_one)
  have htr : (θ - 1).trace = 0 := by rw [Matrix.trace_sub, hθ.2, Matrix.trace_one]; simp
  unfold coordθ coordOf
  rw [← dirE_span hH htr]
  abel

theorem frobPair_coordθ (z : SqMat d) (c : Fin (dirDim d) → ℝ) :
    frobPair z (coordθ c) = z.trace + ∑ a, c a * frobPair z (dirE a) := by
  unfold coordθ
  rw [map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  congr 1
  simp [frobPair_apply, Matrix.trace, Matrix.one_apply]

/-- `‖θ(c)‖_F² = d + ‖c‖²`. -/
theorem sumsq_coordθ (c : Fin (dirDim d) → ℝ) :
    ∑ i, ∑ j, coordθ c i j ^ 2 = d + ∑ a, c a ^ 2 := by
  have hpair : ∀ X Y : SqMat d, ∑ i, ∑ j, (X + Y) i j ^ 2 =
      ∑ i, ∑ j, X i j ^ 2 + 2 * frobPair X Y + ∑ i, ∑ j, Y i j ^ 2 := by
    intro X Y
    simp only [Matrix.add_apply, frobPair_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold coordθ
  rw [hpair]
  have h1 : ∑ i, ∑ j, (1 : SqMat d) i j ^ 2 = d := by
    simp [Matrix.one_apply, Finset.sum_ite_eq]
  have h2 : frobPair (1 : SqMat d) (∑ a, c a • dirE a) = 0 := by
    have : frobPair (1 : SqMat d) (dirS c) = (dirS c).trace := by
      simp [frobPair_apply, Matrix.trace, Matrix.one_apply]
    unfold dirS at this
    rw [this]
    have := dirS_trace c; unfold dirS at this; exact this
  have h3 : ∑ i, ∑ j, (∑ a, c a • dirE a) i j ^ 2 = ∑ a, c a ^ 2 := by
    have : ∀ i j, (∑ a, c a • dirE a) i j ^ 2 = ∑ a, ∑ b, c a * c b * (dirE a i j * dirE b i j) := by
      intro i j
      rw [Matrix.sum_apply, sq, Finset.sum_mul_sum]
      simp only [Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [this]
    calc ∑ i, ∑ j, ∑ a, ∑ b, c a * c b * (dirE a i j * dirE b i j)
        = ∑ i, ∑ a, ∑ j, ∑ b, c a * c b * (dirE a i j * dirE b i j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ b, c a * c b * (dirE a i j * dirE b i j) := Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, c a * c b * (dirE a i j * dirE b i j) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ i, ∑ j, c a * c b * (dirE a i j * dirE b i j) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ b, c a * c b * (if a = b then 1 else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← dirE_orth a b, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = ∑ a, c a ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [mul_ite, Finset.sum_ite_eq, sq]
  rw [h1, h2, h3]; ring

/-! ## Barrier line data for `-log det` in coordinates -/

/-- The feasible coordinates `Dc = {c | θ(c) ∈ R_d°}`. -/
def coordDom (d : ℕ) : Set (Fin (dirDim d) → ℝ) := {c | coordθ c ∈ traceDomain d}

/-- The barrier in coordinates. -/
noncomputable def coordB (c : Fin (dirDim d) → ℝ) : ℝ := logDetBarrier (coordθ c)

/-- `K_{ab} = tr(Eₐ R⁻¹ E_b R⁻¹)`. -/
noncomputable def hessK (R : SqMat d) : Matrix (Fin (dirDim d)) (Fin (dirDim d)) ℝ :=
  fun a b => (dirE a * R⁻¹ * dirE b * R⁻¹).trace

theorem hessK_quad (R : SqMat d) (v : Fin (dirDim d) → ℝ) :
    v ⬝ᵥ (hessK R *ᵥ v) = (dirS v * R⁻¹ * dirS v * R⁻¹).trace := by
  unfold dirS hessK
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, dotProduct, mulVec]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => by ring

theorem hessK_isSymm (R : SqMat d) : (hessK R).IsSymm := by
  ext a b
  simp only [transpose_apply, hessK]
  rw [show dirE b * R⁻¹ * dirE a * R⁻¹ = (dirE b * R⁻¹) * (dirE a * R⁻¹) by
      simp only [Matrix.mul_assoc],
    show dirE a * R⁻¹ * dirE b * R⁻¹ = (dirE a * R⁻¹) * (dirE b * R⁻¹) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]

theorem mem_coordDom_line_iff (c v : Fin (dirDim d) → ℝ) (t : ℝ) :
    c + t • v ∈ coordDom d ↔ (coordθ c + t • dirS v).PosDef := by
  simp only [coordDom, Set.mem_ofPred_eq, coordθ_mem_iff, coordθ_add_smul]

/-- **KS Definition 2.7 for `-log det` along every line**, in coordinates. -/
theorem barrierLineData_logDet {c : Fin (dirDim d) → ℝ} (hc : c ∈ coordDom d) :
    BarrierLineData coordB (coordDom d) c (hessK (coordθ c)) := by
  have hR : (coordθ c).PosDef := hc.1
  intro v
  have hS := dirS_isHermitian v
  set μ := (lineM_isHermitian hR hS).eigenvalues
  refine ⟨ld1 μ, ld2 μ, ld3 μ, ?_, ?_, ?_, ?_⟩
  · have : {t : ℝ | c + t • v ∈ coordDom d} = {t | lineFeas μ t} := by
      ext t
      simp only [Set.mem_ofPred_eq, mem_coordDom_line_iff]
      exact (lineFeas_iff hR hS t).symm
    rw [this]; exact isOpen_lineFeas μ
  · intro t ht
    rw [mem_coordDom_line_iff] at ht
    have h := logDet_line_deriv hR hS ht
    have hfun : (fun s : ℝ => coordB (c + s • v)) =
        fun s : ℝ => logDetBarrier (coordθ c + s • dirS v) := by
      funext s; simp only [coordB, coordθ_add_smul]
    rw [hfun]
    exact h
  · intro t₀ ht₀ hIco hnot
    have hfun : (fun s : ℝ => coordB (c + s • v)) =
        fun s : ℝ => logDetBarrier (coordθ c + s • dirS v) := by
      funext s; simp only [coordB, coordθ_add_smul]
    rw [hfun]
    refine logDet_line_blowup hR hS ht₀ (fun t ht => ?_) ?_
    · have := hIco ht
      simp only [Set.mem_ofPred_eq, mem_coordDom_line_iff] at this
      exact this
    · rwa [mem_coordDom_line_iff] at hnot
  · rw [logDet_line_second_zero hR hS, hessK_quad]

theorem hessK_psd {c : Fin (dirDim d) → ℝ} (hc : c ∈ coordDom d) (v : Fin (dirDim d) → ℝ) :
    0 ≤ v ⬝ᵥ (hessK (coordθ c) *ᵥ v) := by
  rw [hessK_quad, ← logDet_line_second_zero hc.1 (dirS_isHermitian v)]
  exact ld2_nonneg _ 0

theorem convex_coordDom : Convex ℝ (coordDom d) := by
  intro x hx y hy s t hs ht hst
  have hθ : coordθ (s • x + t • y) = s • coordθ x + t • coordθ y := by
    unfold coordθ
    rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    have h1 : s • (1 : SqMat d) + t • (1 : SqMat d) = 1 := by rw [← add_smul, hst, one_smul]
    rw [show s • (1 : SqMat d) + ∑ a, s • x a • dirE a + (t • 1 + ∑ a, t • y a • dirE a) =
      (s • (1 : SqMat d) + t • 1) + (∑ a, s • x a • dirE a + ∑ a, t • y a • dirE a) by abel, h1,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
  show coordθ (s • x + t • y) ∈ traceDomain d
  rw [hθ]
  refine ⟨?_, ?_⟩
  · rcases hs.eq_or_lt with h0 | h0
    · subst h0; simp only [zero_smul, zero_add] at hst ⊢; subst hst; simpa using hy.1
    · rcases ht.eq_or_lt with h1 | h1
      · subst h1; simp only [zero_smul, add_zero] at hst ⊢; subst hst; simpa using hx.1
      · exact (hx.1.smul h0).add (hy.1.smul h1)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hx.2, hy.2, smul_eq_mul,
      smul_eq_mul, ← add_mul, hst, one_mul]

/-! ## The leave-one-out objective in coordinates -/

local notation "Iy" d => Fin (dirDim d) ⊕ Unit

/-- `a(z) = (-(⟨z, Eₐ⟩)ₐ, 1)`. -/
noncomputable def alphaZ (z : SqMat d) : (Iy d) → ℝ :=
  Sum.elim (fun a => -frobPair z (dirE a)) (fun _ => 1)

theorem resid_coord (z : SqMat d) (p : (Iy d) → ℝ) :
    p (Sum.inr ()) - frobPair z (coordθ (pV p)) = alphaZ z ⬝ᵥ p - z.trace := by
  rw [frobPair_coordθ]
  simp only [alphaZ, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton, one_mul, pV, neg_mul, Finset.sum_neg_distrib]
  have : ∑ a, p (Sum.inl a) * frobPair z (dirE a) = ∑ a, frobPair z (dirE a) * p (Sum.inl a) :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [this]
  simp only [PUnit.default_eq_unit]
  ring

variable {n : ℕ}

/-- The least-squares part `A_ls = (1/n) ∑_{j ≠ i} a(Zⱼ) a(Zⱼ)ᵀ`. -/
noncomputable def lsA (Z : Fin n → SqMat d) (i : Fin n) : Matrix (Iy d) (Iy d) ℝ :=
  fun k l => (1 / n) * ∑ j ∈ Finset.univ.erase i, alphaZ (Z j) k * alphaZ (Z j) l

/-- `A = A_ls + diag(2βλ, …, 2βλ, 2β)`, `λ = 2/d`. -/
noncomputable def quadA (Z : Fin n → SqMat d) (i : Fin n) (β : ℝ) : Matrix (Iy d) (Iy d) ℝ :=
  lsA Z i + Matrix.diagonal (weight β (2 / d))

noncomputable def quadG (Z : Fin n → SqMat d) (i : Fin n) : (Iy d) → ℝ :=
  fun k => -((1 / n) * ∑ j ∈ Finset.univ.erase i, (Z j).trace * alphaZ (Z j) k)

noncomputable def quadC (Z : Fin n → SqMat d) (i : Fin n) (β : ℝ) : ℝ :=
  (1 / (2 * n)) * ∑ j ∈ Finset.univ.erase i, (Z j).trace ^ 2 + β * ((2 / d) * d)

theorem quad_lsA (Z : Fin n → SqMat d) (i : Fin n) (p : (Iy d) → ℝ) :
    p ⬝ᵥ (lsA Z i *ᵥ p) = (1 / n) * ∑ j ∈ Finset.univ.erase i, (alphaZ (Z j) ⬝ᵥ p) ^ 2 := by
  have h1 : ∀ α : (Iy d) → ℝ, (α ⬝ᵥ p) ^ 2 = ∑ k, ∑ l, p k * (α k * α l) * p l := by
    intro α
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.mul_sum]
  simp_rw [h1]
  simp only [lsA, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ.erase i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (s := Finset.univ.erase i)]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun j _ => by ring

theorem quadA_isSymm (Z : Fin n → SqMat d) (i : Fin n) (β : ℝ) : (quadA Z i β).IsSymm := by
  unfold quadA Matrix.IsSymm
  rw [transpose_add, diagonal_transpose]
  congr 1
  ext k l
  simp only [transpose_apply, lsA]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem quadA_ridge (Z : Fin n → SqMat d) (i : Fin n) (β : ℝ) (x : (Iy d) → ℝ) :
    ridgeForm β (2 / d) x ≤ x ⬝ᵥ (quadA Z i β *ᵥ x) := by
  unfold quadA
  rw [add_mulVec, dotProduct_add, quad_lsA, ridgeForm_eq_sum]
  have hd : x ⬝ᵥ (Matrix.diagonal (weight β (2 / d)) *ᵥ x) = ∑ k, weight β (2 / d) k * x k ^ 2 := by
    simp only [mulVec_diagonal, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hd]
  have : 0 ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, (alphaZ (Z j) ⬝ᵥ x) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  linarith

/-- The leave-one-out objective `looF` of `comparison_lindeberg` in coordinates. -/
theorem looF_coord (Z : Fin n → SqMat d) (i : Fin n) (β : ℝ) (p : (Iy d) → ℝ) :
    looF TighterWindow.frobPair frobRidge Z i β (coordθ (pV p)) (p (Sum.inr ())) =
      quadPart (quadA Z i β) (quadG Z i) (quadC Z i β) p := by
  unfold looF quadPart quadA quadC
  rw [add_mulVec, dotProduct_add, quad_lsA]
  have hd : p ⬝ᵥ (Matrix.diagonal (weight β (2 / d)) *ᵥ p) = ridgeForm β (2 / d) p := by
    rw [ridgeForm_eq_sum]
    simp only [mulVec_diagonal, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hd]
  have hres : ∀ j, (p (Sum.inr ()) - frobPair (Z j) (coordθ (pV p))) =
      alphaZ (Z j) ⬝ᵥ p - (Z j).trace := fun j => resid_coord (Z j) p
  simp only [hres]
  have hridge : frobRidge (coordθ (pV p)) = (2 / d) * (d + ∑ a, pV p a ^ 2) := by
    unfold frobRidge; rw [sumsq_coordθ]
  rw [hridge]
  have hrf : ridgeForm β (2 / d) p = 2 * β * ((2 / d) * ∑ a, pV p a ^ 2 + p (Sum.inr ()) ^ 2) := by
    unfold ridgeForm; simp only [pV]
  rw [hrf]
  have hg : quadG Z i ⬝ᵥ p = -((1 / n) * ∑ j ∈ Finset.univ.erase i,
      (Z j).trace * (alphaZ (Z j) ⬝ᵥ p)) := by
    simp only [quadG, dotProduct, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hg]
  have hsq : ∑ j ∈ Finset.univ.erase i, (alphaZ (Z j) ⬝ᵥ p - (Z j).trace) ^ 2 =
      ∑ j ∈ Finset.univ.erase i, (alphaZ (Z j) ⬝ᵥ p) ^ 2 -
        2 * ∑ j ∈ Finset.univ.erase i, (Z j).trace * (alphaZ (Z j) ⬝ᵥ p) +
        ∑ j ∈ Finset.univ.erase i, (Z j).trace ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsq]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp; ring
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

/-! ## Existence of the leave-one-out minimizer -/

theorem isClosed_posSemidef : IsClosed {A : SqMat d | A.PosSemidef} := by
  have : {A : SqMat d | A.PosSemidef} =
      (⋂ i, ⋂ j, {A : SqMat d | A j i = A i j}) ∩ ⋂ x : Fin d → ℝ, {A | 0 ≤ x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hH, hx⟩
      refine ⟨fun i j => ?_, fun x => by simpa using hx x⟩
      have := congrFun (congrFun hH.eq i) j
      simpa [conjTranspose_apply] using this
    · rintro ⟨hH, hx⟩
      refine ⟨?_, fun x => by simpa using hx x⟩
      ext i j; simp [conjTranspose_apply, hH i j]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    (isClosed_iInter fun x => ?_)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · refine isClosed_le continuous_const ?_
    simp only [dotProduct, mulVec]; fun_prop

theorem continuous_coordθ : Continuous (coordθ : (Fin (dirDim d) → ℝ) → SqMat d) := by
  unfold coordθ; fun_prop

theorem continuous_coordθ_pV : Continuous fun p : (Iy d) → ℝ => coordθ (pV p) :=
  continuous_coordθ.comp (by unfold pV; fun_prop)

theorem continuous_quadPart (A : Matrix (Iy d) (Iy d) ℝ) (g : (Iy d) → ℝ) (c₀ : ℝ) :
    Continuous (quadPart A g c₀) := by
  unfold quadPart; simp only [dotProduct, mulVec]; fun_prop

/-- Lower bound `quadPart ≥ (w/2) s - ‖g‖ √s + c₀`, `s = ∑ pₖ²`, `w = 2β min(λ, 1)`. -/
theorem quadPart_lower {A : Matrix (Iy d) (Iy d) ℝ} {β lam : ℝ} (hβ : 0 < β) (_hl : 0 < lam)
    (hA : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (A *ᵥ x)) (g : (Iy d) → ℝ) (c₀ : ℝ) (p : (Iy d) → ℝ) :
    (2 * β * min lam 1) / 2 * (∑ k, p k ^ 2) - √(∑ k, g k ^ 2) * √(∑ k, p k ^ 2) + c₀ ≤
      quadPart A g c₀ p := by
  have hr : (2 * β * min lam 1) * ∑ k, p k ^ 2 ≤ ridgeForm β lam p := by
    rw [ridgeForm_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hw : 2 * β * min lam 1 ≤ weight β lam k := by
      cases k <;> simp only [weight]
      · nlinarith [min_le_left lam 1]
      · nlinarith [min_le_right lam 1]
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have hcs : -(√(∑ k, g k ^ 2) * √(∑ k, p k ^ 2)) ≤ g ⬝ᵥ p := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => -g k) p
    simp only [neg_mul, Finset.sum_neg_distrib] at h
    have : g ⬝ᵥ p = ∑ k, g k * p k := rfl
    simp only [neg_sq] at h
    linarith
  unfold quadPart
  have := hA p
  linarith

theorem sqrt_le_of_quadratic {w g2 K x : ℝ} (hw : 0 < w) (hg : 0 ≤ g2) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (h : w / 2 * x ^ 2 - g2 * x ≤ K) : x ≤ 4 * g2 / w + 4 * K / w + 1 := by
  by_contra hc
  push Not at hc
  have h1 : 4 * g2 / w < x := by
    have : 0 ≤ 4 * K / w + 1 := by positivity
    linarith
  have h2 : 1 + 4 * K / w < x := by
    have : 0 ≤ 4 * g2 / w := by positivity
    linarith
  have h1' : 4 * g2 < w * x := by
    rw [div_lt_iff₀ hw] at h1; linarith
  have h2' : w + 4 * K < w * x := by
    have h3 : 4 * K / w < x - 1 := by linarith
    rw [div_lt_iff₀ hw] at h3
    linarith
  nlinarith

/-- **Existence of the leave-one-out minimizer** (KS Lemma 0): for `A ⪰ ridge`, `γ > 0`, the
objective `quadPart + γ·(-log det θ(p_V))` attains its infimum on the feasible coordinates. -/
theorem exists_minimizer {A : Matrix (Iy d) (Iy d) ℝ} {β lam γ : ℝ} (hβ : 0 < β) (hl : 0 < lam)
    (hγ : 0 < γ) (hA : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (A *ᵥ x)) (g : (Iy d) → ℝ) (c₀ : ℝ) :
    ∃ pstar : (Iy d) → ℝ, pV pstar ∈ coordDom d ∧
      ∀ p, pV p ∈ coordDom d → looObj A g c₀ γ coordB pstar ≤ looObj A g c₀ γ coordB p := by
  set G := looObj A g c₀ γ (coordB (d := d))
  set w := 2 * β * min lam 1 with hwdef
  have hw : 0 < w := by have := lt_min hl one_pos; positivity
  set g2 := √(∑ k, g k ^ 2)
  have hg2 : 0 ≤ g2 := Real.sqrt_nonneg _
  -- the starting point `p₀ = 0`
  have h0 : pV (0 : (Iy d) → ℝ) ∈ coordDom d := by
    show coordθ (pV 0) ∈ traceDomain d
    have : coordθ (pV (0 : (Iy d) → ℝ)) = 1 := by simp [coordθ, pV]
    rw [this]; exact one_mem_traceDomain
  set M := G 0
  -- global lower bound for the quadratic part
  set Qmin := c₀ - g2 ^ 2 / (2 * w)
  have hQ : ∀ p, Qmin ≤ quadPart A g c₀ p := by
    intro p
    have := quadPart_lower hβ hl hA g c₀ p
    have hs := Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (p k) :
      (0:ℝ) ≤ ∑ k, p k ^ 2)
    set x := √(∑ k, p k ^ 2)
    rw [← hs] at this
    have : g2 ^ 2 / (2 * w) ≥ g2 * x - w / 2 * x ^ 2 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (w * x - g2)]
    simp only [Qmin]
    linarith
  have hBnn : ∀ p, pV p ∈ coordDom d → 0 ≤ coordB (pV p) := fun p hp => logDetBarrier_nonneg hp
  set δ := Real.exp (-((M - Qmin) / γ))
  have hδ : 0 < δ := Real.exp_pos _
  set C := {p : (Iy d) → ℝ | (coordθ (pV p)).PosSemidef ∧ δ ≤ (coordθ (pV p)).det}
  set L := C ∩ G ⁻¹' Set.Iic M
  -- `C` consists of feasible points
  have hCfeas : ∀ p ∈ C, pV p ∈ coordDom d := by
    intro p hp
    have hpd : (coordθ (pV p)).PosDef :=
      (hp.1.posDef_iff_det_ne_zero).mpr (by linarith [hp.2])
    exact (coordθ_mem_iff _).mpr hpd
  -- feasible points of the sublevel set lie in `C`
  have hsub : ∀ p, pV p ∈ coordDom d → G p ≤ M → p ∈ L := by
    intro p hp hGp
    refine ⟨⟨hp.1.posSemidef, ?_⟩, hGp⟩
    have hdet : 0 < (coordθ (pV p)).det := hp.1.det_pos
    have hB : γ * coordB (pV p) ≤ M - Qmin := by
      have := hQ p; simp only [G, looObj] at hGp; linarith
    have hB' : -Real.log (coordθ (pV p)).det ≤ (M - Qmin) / γ := by
      rw [le_div_iff₀ hγ]; unfold coordB logDetBarrier at hB; linarith
    have := Real.exp_le_exp.mpr (neg_le.mp hB')
    rwa [Real.exp_log hdet] at this
  have hCcl : IsClosed C :=
    (isClosed_posSemidef.preimage continuous_coordθ_pV).inter
      (isClosed_le continuous_const (continuous_coordθ_pV.matrix_det))
  have hGcont : ContinuousOn G C := by
    refine (continuous_quadPart A g c₀).continuousOn.add (continuousOn_const.mul ?_)
    intro p hp
    have hdet : (coordθ (pV p)).det ≠ 0 := by linarith [hp.2]
    have := ((continuous_coordθ_pV.matrix_det).continuousAt (x := p)).log hdet
    exact this.neg.continuousWithinAt
  have hLcl : IsClosed L := hGcont.preimage_isClosed_of_isClosed hCcl isClosed_Iic
  -- boundedness
  set K := |M - c₀|
  set Rb := 4 * g2 / w + 4 * K / w + 1
  have hLbd : L ⊆ Metric.closedBall 0 Rb := by
    intro p hp
    have hpf := hCfeas p hp.1
    have hGp : G p ≤ M := hp.2
    have hl := quadPart_lower hβ hl hA g c₀ p
    have hB := hBnn p hpf
    have hs := Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (p k) :
      (0:ℝ) ≤ ∑ k, p k ^ 2)
    set x := √(∑ k, p k ^ 2)
    have hq : w / 2 * x ^ 2 - g2 * x ≤ K := by
      rw [hs]
      have : quadPart A g c₀ p ≤ M := by
        simp only [G, looObj] at hGp; nlinarith [mul_nonneg hγ.le hB]
      have := le_abs_self (M - c₀)
      simp only [K]
      linarith
    have hx := sqrt_le_of_quadratic hw hg2 (abs_nonneg _) (Real.sqrt_nonneg _) hq
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ hx
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => p k ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  have hLc : IsCompact L :=
    (ProperSpace.isCompact_closedBall _ _).of_isClosed_subset hLcl hLbd
  have hLne : L.Nonempty := ⟨0, hsub 0 h0 le_rfl⟩
  obtain ⟨pstar, hpL, hmin⟩ := hLc.exists_isMinOn hLne (hGcont.mono Set.inter_subset_left)
  refine ⟨pstar, hCfeas pstar hpL.1, fun p hp => ?_⟩
  by_cases hGp : G p ≤ M
  · exact hmin (hsub p hp hGp)
  · push Not at hGp
    have : G pstar ≤ M := hpL.2
    show G pstar ≤ G p
    linarith

/-! ## The actual leave-one-out objective: discharge of `hloc` -/

/-- The coordinate vector of a point `(θ, b)` of `R_d° × ℝ`. -/
noncomputable def coordPt (θ : SqMat d) (b : ℝ) : (Iy d) → ℝ := Sum.elim (coordOf θ) fun _ => b

theorem pV_coordPt (θ : SqMat d) (b : ℝ) : pV (coordPt θ b) = coordOf θ := rfl
theorem coordPt_inr (θ : SqMat d) (b : ℝ) : coordPt θ b (Sum.inr ()) = b := rfl

theorem coordOf_coordθ (c : Fin (dirDim d) → ℝ) : coordOf (coordθ c) = c := by
  funext a
  unfold coordOf coordθ
  rw [add_sub_cancel_left, map_sum]
  simp only [map_smul, smul_eq_mul, frobPair_apply]
  have : ∀ b, ∑ i, ∑ j, dirE a i j * dirE b i j = if a = b then 1 else 0 := dirE_orth a
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem coordPt_eq (p : (Iy d) → ℝ) : coordPt (coordθ (pV p)) (p (Sum.inr ())) = p := by
  funext k
  cases k with
  | inl a => show coordOf (coordθ (pV p)) a = p (Sum.inl a); rw [coordOf_coordθ]; rfl
  | inr u => cases u; rfl

/-- The actual objective at `(θ, b)` equals the coordinate objective at `coordPt θ b`. -/
theorem looObj_coordPt (Z : Fin n → SqMat d) (i : Fin n) (β γ : ℝ) {θ : SqMat d}
    (hθ : θ ∈ traceDomain d) (b : ℝ) :
    looF TighterWindow.frobPair frobRidge Z i β θ b + γ * logDetBarrier θ =
      looObj (quadA Z i β) (quadG Z i) (quadC Z i β) γ coordB (coordPt θ b) := by
  have h := looF_coord Z i β (coordPt θ b)
  rw [pV_coordPt, coordPt_inr, coordθ_coordOf hθ] at h
  unfold looObj
  rw [← h, pV_coordPt]
  simp only [coordB, coordθ_coordOf hθ]

end EllipsoidFitting.TighterWindow.KS214
