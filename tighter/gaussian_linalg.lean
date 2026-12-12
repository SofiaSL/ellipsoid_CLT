import linalg.operators

/-!
# Deterministic linear algebra for the Gaussian gap and fit

* `frobInner_eq_sum`: `⟨A, B⟩_F = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`.
* `trace_sq_le_frob`: `(Tr R)² ≤ d ‖R‖_F²`; hence `trace_eq_d_frob_ge`: `Tr R = d → ‖R‖_F² ≥ d`
  (in GAP_G: trace-`d` PSD matrices have Frobenius norm at least `√d`).
* `sum_sq_sub_ge_centered`: `∑ (c - xᵢ)² ≥ ∑ (xᵢ - x̄)²` (minimizing over the free center `c`).
* `exists_common_zero_of_forall_exists_nonneg`: the **convex separation step** of FIT_G. If `K` is
  compact, convex and nonempty and for every nonzero `z` some `R ∈ K` has `∑ zᵢ ℓᵢ(R) ≥ 0`, then
  some `R ∈ K` has `ℓᵢ(R) = 0` for all `i`.
* `LoewnerUB`, `specBox` (the compact convex spectral box `B'`), `isCompact_specBox`,
  `convex_specBox`.
-/

open Matrix

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

theorem frobInner_eq_sum (A B : Mat d) : frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem frobInner_self_nonneg (A : Mat d) : 0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem frobInner_comm (A B : Mat d) : frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

/-- `(Tr R)² ≤ d · ‖R‖_F²` (Cauchy–Schwarz on the diagonal). -/
theorem trace_sq_le_frob (R : Mat d) : R.trace ^ 2 ≤ d * frobInner R R := by
  have h1 : R.trace ^ 2 ≤ (d : ℝ) * ∑ i, R i i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) (fun i => R i i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    simpa [Matrix.trace, Matrix.diag] using this
  have h2 : ∑ i, R i i ^ 2 ≤ frobInner R R := by
    rw [frobInner_eq_sum]
    apply Finset.sum_le_sum
    intro i _
    have : R i i * R i i ≤ ∑ j, R i j * R i j :=
      Finset.single_le_sum (f := fun j => R i j * R i j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    nlinarith
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- **Trace-`d` matrices have Frobenius norm at least `√d`**: `Tr R = d`, `d > 0` ⇒
`‖R‖_F² ≥ d`. (Valid for every matrix; PSD is not needed.) -/
theorem trace_eq_d_frob_ge (hd : 0 < d) {R : Mat d} (hR : R.trace = d) :
    (d : ℝ) ≤ frobInner R R := by
  have h := trace_sq_le_frob R
  rw [hR] at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith

theorem trace_eq_d_sqrt_frob_ge (hd : 0 < d) {R : Mat d} (hR : R.trace = d) :
    Real.sqrt d ≤ Real.sqrt (frobInner R R) :=
  Real.sqrt_le_sqrt (trace_eq_d_frob_ge hd hR)

/-- `Tr R ≤ √d ‖R‖_F`. -/
theorem trace_le_sqrt_mul (R : Mat d) :
    R.trace ≤ Real.sqrt d * Real.sqrt (frobInner R R) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le (trace_sq_le_frob R) |>.trans' le_rfl

/-! ## Centering -/

/-- The centered sum of squares `∑ (xᵢ - x̄)²`. -/
noncomputable def centeredSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, (x i - (∑ j, x j) / n) ^ 2

/-- Minimizing the squared loss over the free intercept `c` gives the centered sum of squares. -/
theorem sum_sq_sub_ge_centered {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    centeredSq x ≤ ∑ i, (c - x i) ^ 2 := by
  unfold centeredSq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set m := (∑ j, x j) / n with hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, (x i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hm]; field_simp; ring
  have : ∑ i, (c - x i) ^ 2 = ∑ i, (x i - m) ^ 2 + 2 * (m - c) * ∑ i, (x i - m) +
      n * (m - c) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have : (n : ℝ) * (m - c) ^ 2 = ∑ _i : Fin n, (m - c) ^ 2 := by simp
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [this, hsum]
  nlinarith [sq_nonneg (m - c)]

/-! ## Convex separation -/

/-- **Convex separation step (FIT_G).** Let `A : E → ℝⁿ` be continuous linear and `K ⊆ E` compact,
convex and nonempty. If for every nonzero `z ∈ ℝⁿ` some `R ∈ K` satisfies `0 ≤ ∑ zᵢ (A R)ᵢ`, then
`A R = 0` for some `R ∈ K`. (In FIT_G the hypothesis is supplied by the positive Gordon min-max
margin `inf_{‖z‖=1} sup_{R ∈ T} ∑ zᵢ ⟨Γᵢ, R⟩ > 0` and `T ⊆ K`.) -/
theorem exists_common_zero_of_forall_exists_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {n : ℕ} (A : E →ₗ[ℝ] (Fin n → ℝ)) (hA : Continuous A) {K : Set E}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKn : K.Nonempty)
    (h : ∀ z : Fin n → ℝ, z ≠ 0 → ∃ R ∈ K, 0 ≤ ∑ i, z i * A R i) :
    ∃ R ∈ K, A R = 0 := by
  by_contra hno
  push Not at hno
  have hdisj : Disjoint (A '' K) {0} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨R, hR, h0⟩
    exact hno R hR h0
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (hKv.linear_image A) (hKc.image hA) (convex_singleton 0) isClosed_singleton hdisj
  have hf0 : f 0 = 0 := map_zero f
  have hv := hfv 0 rfl
  rw [hf0] at hv
  set z : Fin n → ℝ := fun i => f (Pi.single i 1) with hz
  have hfz : ∀ y : Fin n → ℝ, f y = ∑ i, z i * y i := by
    intro y
    conv_lhs => rw [show y = ∑ i, y i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨R0, hR0⟩ := hKn
  have hzne : z ≠ 0 := by
    intro hz0
    have := hfu (A R0) ⟨R0, hR0, rfl⟩
    rw [hfz] at this
    simp [hz0] at this
    linarith
  obtain ⟨R, hR, hnn⟩ := h z hzne
  have := hfu (A R) ⟨R, hR, rfl⟩
  rw [hfz] at this
  linarith

/-! ## Loewner bounds and the spectral box -/

/-- Upper Loewner bound `R ⪯ b I` (with symmetry). -/
def LoewnerUB (R : Mat d) (b : ℝ) : Prop :=
  R.IsSymm ∧ ∀ x : Fin d → ℝ, x ⬝ᵥ (R *ᵥ x) ≤ b * (x ⬝ᵥ x)

/-- The compact convex spectral box `B' = {a I ⪯ R ⪯ b I, Tr R ≥ t, ‖R‖_F ≤ 1}`. -/
def specBox (d : ℕ) (a b t : ℝ) : Set (Mat d) :=
  {R | LoewnerLB R a ∧ LoewnerUB R b ∧ t ≤ R.trace ∧ frobInner R R ≤ 1}

theorem quadForm_eq_sum (R : Mat d) (x : Fin d → ℝ) :
    x ⬝ᵥ (R *ᵥ x) = ∑ i, ∑ j, R i j * (x i * x j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem convex_specBox (a b t : ℝ) : Convex ℝ (specBox d a b t) := by
  intro R hR S hS θ η hθ hη hθη
  obtain ⟨⟨hR1, hR2⟩, ⟨_, hR3⟩, hR4, hR5⟩ := hR
  obtain ⟨⟨hS1, hS2⟩, ⟨_, hS3⟩, hS4, hS5⟩ := hS
  have hsym : (θ • R + η • S).IsSymm := (hR1.smul θ).add (hS1.smul η)
  have hq : ∀ x : Fin d → ℝ, x ⬝ᵥ ((θ • R + η • S) *ᵥ x) =
      θ * (x ⬝ᵥ (R *ᵥ x)) + η * (x ⬝ᵥ (S *ᵥ x)) := by
    intro x; simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  refine ⟨⟨hsym, fun x => ?_⟩, ⟨hsym, fun x => ?_⟩, ?_, ?_⟩
  · rw [hq]
    have e : a * (x ⬝ᵥ x) = θ * (a * (x ⬝ᵥ x)) + η * (a * (x ⬝ᵥ x)) := by
      rw [← add_mul, hθη, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hR2 x) hθ, mul_le_mul_of_nonneg_left (hS2 x) hη]
  · rw [hq]
    have e : b * (x ⬝ᵥ x) = θ * (b * (x ⬝ᵥ x)) + η * (b * (x ⬝ᵥ x)) := by
      rw [← add_mul, hθη, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hR3 x) hθ, mul_le_mul_of_nonneg_left (hS3 x) hη]
  · rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    have e : t = θ * t + η * t := by rw [← add_mul, hθη, one_mul]
    linarith [mul_le_mul_of_nonneg_left hR4 hθ, mul_le_mul_of_nonneg_left hS4 hη]
  · rw [frobInner_eq_sum] at hR5 hS5 ⊢
    have key : ∀ i j, ((θ • R + η • S) i j) * ((θ • R + η • S) i j) ≤
        θ * (R i j * R i j) + η * (S i j * S i j) := by
      intro i j
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      have : η = 1 - θ := by linarith
      subst this
      nlinarith [mul_nonneg hθ hη, sq_nonneg (R i j - S i j)]
    calc ∑ i, ∑ j, (θ • R + η • S) i j * (θ • R + η • S) i j
        ≤ ∑ i, ∑ j, (θ * (R i j * R i j) + η * (S i j * S i j)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
      _ = θ * ∑ i, ∑ j, R i j * R i j + η * ∑ i, ∑ j, S i j * S i j := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ θ * 1 + η * 1 := by nlinarith [mul_le_mul_of_nonneg_left hR5 hθ,
          mul_le_mul_of_nonneg_left hS5 hη]
      _ = 1 := by linarith

theorem continuous_frobInner_left (A : Mat d) : Continuous fun R : Mat d => frobInner A R := by
  simp only [frobInner_eq_sum]
  fun_prop

theorem continuous_frobInner_self : Continuous fun R : Mat d => frobInner R R := by
  simp only [frobInner_eq_sum]
  fun_prop

theorem isClosed_loewnerLB (a : ℝ) : IsClosed {R : Mat d | LoewnerLB R a} := by
  have h1 : IsClosed {R : Mat d | R.IsSymm} :=
    isClosed_eq (Continuous.matrix_transpose continuous_id) continuous_id
  have h2 : IsClosed {R : Mat d | ∀ x : Fin d → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    simp only [quadForm_eq_sum]; fun_prop
  have : {R : Mat d | LoewnerLB R a} = {R | R.IsSymm} ∩
      {R | ∀ x : Fin d → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x)} := by
    ext R; simp [LoewnerLB]
  rw [this]; exact h1.inter h2

theorem isClosed_loewnerUB (b : ℝ) : IsClosed {R : Mat d | LoewnerUB R b} := by
  have h1 : IsClosed {R : Mat d | R.IsSymm} :=
    isClosed_eq (Continuous.matrix_transpose continuous_id) continuous_id
  have h2 : IsClosed {R : Mat d | ∀ x : Fin d → ℝ, x ⬝ᵥ (R *ᵥ x) ≤ b * (x ⬝ᵥ x)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    simp only [quadForm_eq_sum]; fun_prop
  have : {R : Mat d | LoewnerUB R b} = {R | R.IsSymm} ∩
      {R | ∀ x : Fin d → ℝ, x ⬝ᵥ (R *ᵥ x) ≤ b * (x ⬝ᵥ x)} := by
    ext R; simp [LoewnerUB]
  rw [this]; exact h1.inter h2

theorem entry_sq_le_frob (R : Mat d) (i j : Fin d) : R i j * R i j ≤ frobInner R R := by
  rw [frobInner_eq_sum]
  calc R i j * R i j ≤ ∑ j', R i j' * R i j' :=
        Finset.single_le_sum (f := fun j' => R i j' * R i j') (fun _ _ => mul_self_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', R i' j' * R i' j' :=
        Finset.single_le_sum (f := fun i' => ∑ j', R i' j' * R i' j')
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem isCompact_frobBall : IsCompact {R : Mat d | frobInner R R ≤ 1} := by
  have hsub : {R : Mat d | frobInner R R ≤ 1} ⊆
      Set.pi Set.univ (fun _ : Fin d => Set.pi Set.univ (fun _ : Fin d => Set.Icc (-1 : ℝ) 1)) := by
    intro R hR i _ j _
    have h := (entry_sq_le_frob R i j).trans hR
    simp only [Set.mem_Icc]
    constructor <;> nlinarith [sq_nonneg (R i j + 1), sq_nonneg (R i j - 1)]
  refine IsCompact.of_isClosed_subset ?_ (isClosed_le continuous_frobInner_self continuous_const)
    hsub
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem isCompact_specBox (a b t : ℝ) : IsCompact (specBox d a b t) := by
  refine isCompact_frobBall.of_isClosed_subset ?_ (fun R hR => hR.2.2.2)
  have : specBox d a b t = {R | LoewnerLB R a} ∩ {R | LoewnerUB R b} ∩ {R | t ≤ R.trace} ∩
      {R | frobInner R R ≤ 1} := by
    ext R; simp [specBox, and_assoc]
  rw [this]
  refine (((isClosed_loewnerLB a).inter (isClosed_loewnerUB b)).inter ?_).inter
    (isClosed_le continuous_frobInner_self continuous_const)
  exact isClosed_le continuous_const (Continuous.matrix_trace continuous_id)

/-! ## Scaling of Loewner bounds -/

theorem LoewnerUB.smul' {R : Mat d} {b c : ℝ} (h : LoewnerUB R b) (hc : 0 ≤ c) :
    LoewnerUB (c • R) (c * b) := by
  refine ⟨h.1.smul c, fun x => ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 x) hc

theorem LoewnerLB.smul' {R : Mat d} {a c : ℝ} (h : LoewnerLB R a) (hc : 0 ≤ c) :
    LoewnerLB (c • R) (c * a) := by
  refine ⟨h.1.smul c, fun x => ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 x) hc

theorem LoewnerLB.mono {R : Mat d} {a a' : ℝ} (h : LoewnerLB R a) (ha : a' ≤ a) :
    LoewnerLB R a' :=
  ⟨h.1, fun x => le_trans (mul_le_mul_of_nonneg_right ha (by
    simpa using dotProduct_star_self_nonneg x)) (h.2 x)⟩

theorem LoewnerUB.mono {R : Mat d} {b b' : ℝ} (h : LoewnerUB R b) (hb : b ≤ b') :
    LoewnerUB R b' :=
  ⟨h.1, fun x => le_trans (h.2 x) (mul_le_mul_of_nonneg_right hb (by
    simpa using dotProduct_star_self_nonneg x))⟩

theorem frobInner_smul_smul (c : ℝ) (R : Mat d) :
    frobInner (c • R) (c • R) = c ^ 2 * frobInner R R := by
  simp only [frobInner_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [Matrix.smul_apply, smul_eq_mul]; ring

end EllipsoidFitting.TighterWindow
