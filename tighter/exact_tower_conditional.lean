import Mathlib
import tighter.exact_tower_block
import tighter.exact_lighttail_conditional

/-!
# KS (61): the fixed-pair bound from the sequential block tower (worker A12)

**Conditional module.** `ksFixedPairUniform_of_hyps` proves A11's `KSFixedPairUniform Cu K γ τ`
(KS (61), uniform in `m ≤ 3d²/10`) for every `Cu > 0` with explicit `K, γ, τ`, from two named
hypotheses:

* `KSFrobUpperHyp` (A04, tighter/exact_upper_uniform_conditional.lean): KS Proposition 3.1 (45)
  in dimension `p`, Frobenius form, for `n ≤ A0 p²` Gaussian samples;
* `NucCoveringHyp` (below): KS Lemma 3.10, the `C^{pq}` net of the nuclear ball `{‖A‖_* ≤ γd}`
  at `‖·‖_{1,2}`-scale `γ` for aspect ratios `p, q ≥ c₀ d`.

Blocks (KS Figure 3, `L = 6`, `ε = 1/5`): `b_k = ⌊k d / 6⌋`; for `ℓ = 0..4` the row block is
`U = [0, b_{ℓ+1})` and the fresh column block `J = [b_{ℓ+1}, b_{ℓ+2})`. The good event is
`FrobUpperGood C₁` for every row block. The exponent: `∑ m₀ q ≥ d²/3 - 5d` versus
`m ≤ 3d²/10`, margin `d²/30`.
-/

open MeasureTheory Filter Topology Finset Function
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- **Named hypothesis (KS Lemma 3.10).** For aspect ratio `c₀`, the nuclear ball of radius `γd`
in `p × q` matrices (`c₀d ≤ p, q ≤ d`) has a `‖·‖_{1,2}`-net at scale `γ` of at most
`Ccov^{pq}` points. -/
def NucCoveringHyp : Prop :=
  ∀ c0 : ℝ, 0 < c0 → ∃ Ccov : ℝ, 1 ≤ Ccov ∧ ∀ d p q : ℕ, c0 * d ≤ p → c0 * d ≤ q → p ≤ d →
    q ≤ d → ∀ γ : ℝ, 0 < γ → LtNuclearCovering p q (γ * d) γ ⌊Ccov ^ (p * q)⌋₊

/-! ### Block geometry -/

/-- `b_k = ⌊k d / 6⌋`. -/
def bnd (d k : ℕ) : ℕ := k * d / 6

theorem bnd_mono (d : ℕ) {k k' : ℕ} (h : k ≤ k') : bnd d k ≤ bnd d k' :=
  Nat.div_le_div_right (Nat.mul_le_mul_right d h)

theorem bnd_le (d : ℕ) {k : ℕ} (h : k ≤ 6) : bnd d k ≤ d := by
  unfold bnd
  calc k * d / 6 ≤ 6 * d / 6 := Nat.div_le_div_right (Nat.mul_le_mul_right d h)
    _ = d := by omega

theorem bnd_ge (d k : ℕ) : (k : ℝ) * d / 6 - 1 ≤ bnd d k := by
  unfold bnd
  have h1 := Nat.div_add_mod (k * d) 6
  have h2 := Nat.mod_lt (k * d) (by norm_num : 6 > 0)
  have : (k * d : ℕ) ≤ 6 * (k * d / 6) + 5 := by omega
  have h3 : ((k * d : ℕ) : ℝ) ≤ 6 * ((k * d / 6 : ℕ) : ℝ) + 5 := by exact_mod_cast this
  push_cast at h3
  linarith

theorem bnd_le' (d k : ℕ) : (bnd d k : ℝ) ≤ (k : ℝ) * d / 6 := by
  unfold bnd
  have : 6 * (k * d / 6) ≤ k * d := Nat.mul_div_le (k * d) 6
  have h3 : (6 : ℝ) * ((k * d / 6 : ℕ) : ℝ) ≤ ((k * d : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h3
  linarith

/-- Row block size `p_ℓ = b_{ℓ+1}`. -/
def pB (d : ℕ) (ℓ : Fin 5) : ℕ := bnd d (ℓ + 1)

/-- Column block size `q_ℓ = b_{ℓ+2} - b_{ℓ+1}`. -/
def qB (d : ℕ) (ℓ : Fin 5) : ℕ := bnd d (ℓ + 2) - bnd d (ℓ + 1)

theorem pB_add_qB (d : ℕ) (ℓ : Fin 5) : pB d ℓ + qB d ℓ = bnd d (ℓ + 2) := by
  have := bnd_mono d (show (ℓ : ℕ) + 1 ≤ ℓ + 2 by omega)
  unfold pB qB; omega

theorem bnd_two_le (d : ℕ) (ℓ : Fin 5) : bnd d (ℓ + 2) ≤ d := bnd_le d (by omega)

/-- `U = [0, b_{ℓ+1})`. -/
def eUB (d : ℕ) (ℓ : Fin 5) : Fin (pB d ℓ) → Fin d := fun a =>
  ⟨a, by have := pB_add_qB d ℓ; have := bnd_two_le d ℓ; omega⟩

/-- `J = [b_{ℓ+1}, b_{ℓ+2})`. -/
def eJB (d : ℕ) (ℓ : Fin 5) : Fin (qB d ℓ) → Fin d := fun b =>
  ⟨pB d ℓ + b, by have := pB_add_qB d ℓ; have := bnd_two_le d ℓ; omega⟩

theorem eJB_injective (d : ℕ) (ℓ : Fin 5) : Injective (eJB d ℓ) := by
  intro a b h
  simp only [eJB, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

theorem eUB_ne_eJB (d : ℕ) (ℓ : Fin 5) (a : Fin (pB d ℓ)) (b : Fin (qB d ℓ)) :
    eUB d ℓ a ≠ eJB d ℓ b := by
  intro h
  simp only [eUB, eJB, Fin.mk.injEq] at h
  omega

theorem eUB_injective (d : ℕ) (ℓ : Fin 5) : Injective (eUB d ℓ) := by
  intro a b h
  simp only [eUB, Fin.mk.injEq] at h
  exact Fin.ext h

theorem eUB_lt (d : ℕ) (ℓ : Fin 5) (a : Fin (pB d ℓ)) : (eUB d ℓ a : ℕ) < bnd d (ℓ + 2) := by
  have := pB_add_qB d ℓ; simp only [eUB]; omega

theorem eJB_lt (d : ℕ) (ℓ : Fin 5) (b : Fin (qB d ℓ)) : (eJB d ℓ b : ℕ) < bnd d (ℓ + 2) := by
  have := pB_add_qB d ℓ; simp only [eJB]; omega

theorem eJB_ge (d : ℕ) (ℓ : Fin 5) (b : Fin (qB d ℓ)) : pB d ℓ ≤ (eJB d ℓ b : ℕ) := by
  simp only [eJB]; omega

/-! ### Tower events -/

/-- Tower index `ℓ : ℕ`, padded with `univ`/`∅` beyond `5`. -/
noncomputable def towerE {m d : ℕ} (C γ : ℝ) (lam : Fin m → ℝ) (ℓ : ℕ) :
    Set (Fin m × Fin d → ℝ) :=
  if h : ℓ < 5 then rowGood C (eUB d ⟨ℓ, h⟩) ∩ blockSmall (eUB d ⟨ℓ, h⟩) (eJB d ⟨ℓ, h⟩) lam γ
  else Set.univ

noncomputable def towerF {m d : ℕ} (I : Finset (Fin m)) (ℓ : ℕ) : Finset (Fin m × Fin d) :=
  if h : ℓ < 5 then freshSet I (eJB d ⟨ℓ, h⟩) else ∅

/-- Coordinates of the fresh block `r` have column index `≥ p_r`. -/
theorem col_ge_of_mem_towerF {m d : ℕ} {I : Finset (Fin m)} {r : ℕ} (hr : r < 5)
    {i : Fin m} {j : Fin d} (hij : (i, j) ∈ (towerF I r : Finset (Fin m × Fin d))) :
    pB d ⟨r, hr⟩ ≤ (j : ℕ) := by
  simp only [towerF, hr, dite_true, mem_freshSet] at hij
  obtain ⟨_, b, rfl⟩ := hij
  exact eJB_ge d _ b

theorem towerE_indep {m d : ℕ} (C γ : ℝ) (lam : Fin m → ℝ) (I : Finset (Fin m)) {ℓ r : ℕ}
    (hℓr : ℓ < r) (hr : r < 5) :
    IndepOfBlock (towerF I r : Finset (Fin m × Fin d)) (towerE C γ lam ℓ) := by
  have hℓ : ℓ < 5 := by omega
  -- every column used by block `ℓ` is `< b_{ℓ+2} ≤ b_{r+1} = p_r`
  have hcol : ∀ j : Fin d, (j : ℕ) < bnd d (ℓ + 2) → ∀ i : Fin m,
      (i, j) ∉ (towerF I r : Finset (Fin m × Fin d)) := by
    intro j hj i hij
    have h1 := col_ge_of_mem_towerF hr hij
    have h2 : bnd d (ℓ + 2) ≤ pB d ⟨r, hr⟩ := bnd_mono d (by simp; omega)
    omega
  intro x y hxy
  have hU : ∀ i (a : Fin (pB d ⟨ℓ, hℓ⟩)), x (i, eUB d ⟨ℓ, hℓ⟩ a) = y (i, eUB d ⟨ℓ, hℓ⟩ a) :=
    fun i a => hxy _ (hcol _ (eUB_lt d _ a) i)
  have hJ : ∀ i (b : Fin (qB d ⟨ℓ, hℓ⟩)), x (i, eJB d ⟨ℓ, hℓ⟩ b) = y (i, eJB d ⟨ℓ, hℓ⟩ b) :=
    fun i b => hxy _ (hcol _ (eJB_lt d _ b) i)
  have hrows : rowsU (eUB d ⟨ℓ, hℓ⟩) x = rowsU (eUB d ⟨ℓ, hℓ⟩) y := by
    funext i a; exact hU i a
  have hblk : offBlock (eUB d ⟨ℓ, hℓ⟩) (eJB d ⟨ℓ, hℓ⟩) (adjMap (cur x) lam) =
      offBlock (eUB d ⟨ℓ, hℓ⟩) (eJB d ⟨ℓ, hℓ⟩) (adjMap (cur y) lam) := by
    ext a b
    rw [offBlock_adjMap_apply (eUB_ne_eJB d _), offBlock_adjMap_apply (eUB_ne_eJB d _)]
    simp only [cur, hU, hJ]
  simp only [towerE, hℓ, dite_true, rowGood, blockSmall, Set.mem_inter_iff, Set.mem_ofPred_eq,
    hrows, hblk]

/-! ### Measurability -/

open Matrix in
theorem isClosed_rowGood {m d p : ℕ} (C : ℝ) (eU : Fin p → Fin d) :
    IsClosed (rowGood C eU : Set (Fin m × Fin d → ℝ)) := by
  have : (rowGood C eU : Set (Fin m × Fin d → ℝ)) = ⋂ A : Matrix (Fin p) (Fin p) ℝ,
      ⋂ (_ : A.IsSymm), {x | ∑ i, (rowsU eU x i ⬝ᵥ (A *ᵥ rowsU eU x i) - A.trace) ^ 2 ≤
        C ^ 2 * (p : ℝ) ^ 2 * frobInner A A} := by
    ext x; simp [rowGood, FrobUpperGood]
  rw [this]
  refine isClosed_iInter fun A => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  simp only [rowsU, dotProduct, Matrix.mulVec]
  fun_prop

theorem isClosed_blockSmall {m d p q : ℕ} {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hUJ : ∀ a b, eU a ≠ eJ b) (lam : Fin m → ℝ) (γ : ℝ) :
    IsClosed (blockSmall eU eJ lam γ : Set (Fin m × Fin d → ℝ)) := by
  have : (blockSmall eU eJ lam γ : Set (Fin m × Fin d → ℝ)) =
      ⋂ Δ : Matrix (Fin q) (Fin p) ℝ, ⋂ (_ : RectOpLe Δ), {x | ∑ b, ∑ a, Δ b a *
        ((Real.sqrt d)⁻¹ * ∑ i, lam i * x (i, eU a) * x (i, eJ b)) ≤ γ * d} := by
    ext x
    simp only [blockSmall, RectNucLe, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun Δ => forall_congr' fun _ => ?_
    rw [show (Δ * offBlock eU eJ (adjMap (cur x) lam)).trace = ∑ b, ∑ a, Δ b a *
        ((Real.sqrt d)⁻¹ * ∑ i, lam i * x (i, eU a) * x (i, eJ b)) by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, offBlock_adjMap_apply hUJ, cur]]
  rw [this]
  refine isClosed_iInter fun Δ => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  fun_prop

theorem measurableSet_towerE {m d : ℕ} (C γ : ℝ) (lam : Fin m → ℝ) (ℓ : ℕ) :
    MeasurableSet (towerE (d := d) C γ lam ℓ) := by
  unfold towerE
  split_ifs with h
  · exact (isClosed_rowGood C _).measurableSet.inter
      (isClosed_blockSmall (eUB_ne_eJB d _) lam γ).measurableSet
  · exact MeasurableSet.univ

/-! ### The tower for one fixed pair -/

/-- The good event `G_∘` (Corollary 3.13): `FrobUpperGood C` for every row block. -/
def towerGood (d m : ℕ) (C : ℝ) : Set (Fin m → Fin d → ℝ) :=
  {v | ∀ ℓ : Fin 5, FrobUpperGood C (fun i a => v i (eUB d ℓ a))}

/-- **KS (61) for a fixed pair, explicit form.** -/
theorem fixedPair_tower_le {m d : ℕ} (hd : 0 < d) {I : Finset (Fin m)} {h t : Fin m → ℝ}
    (hh : ∀ i, i ∉ I → h i = 0) (ht : ∀ i, i ∈ I → t i = 0) (ht1 : sqSum t = 1)
    {K : ℝ} (hK : 0 < K) (hlight : ∀ i, t i ^ 2 ≤ 1 / (K * d))
    {C ε : ℝ} (hε : 0 < ε) (hKε : 8 * C ^ 2 ≤ ε * K) {γ : ℝ} (hγ : 0 < γ)
    (Ncov : Fin 5 → ℕ) (hcov : ∀ ℓ, LtNuclearCovering (pB d ℓ) (qB d ℓ) (γ * d) γ (Ncov ℓ))
    (m0 : Fin 5 → ℕ) (hm0 : ∀ ℓ, 0 < m0 ℓ) (hm0p : ∀ ℓ, (m0 ℓ : ℝ) ≤ (1 - ε) * pB d ℓ)
    (hbase : ∀ ℓ, Real.exp 1 * γ ^ 2 * (4 * d) ≤ m0 ℓ) :
    stdGaussianSample d m (towerGood d m C ∩ {v | NucLe (adjMap v (h + t)) (2 * γ * d)}) ≤
      ∏ ℓ : Fin 5, (Ncov ℓ * ENNReal.ofReal (blockRate d (m0 ℓ) (qB d ℓ) γ)) := by
  rw [stdGaussianSample_eq]
  set ρ : ℕ → ℝ≥0∞ := fun ℓ => if hℓ : ℓ < 5 then
    (Ncov ⟨ℓ, hℓ⟩ * ENNReal.ofReal (blockRate d (m0 ⟨ℓ, hℓ⟩) (qB d ⟨ℓ, hℓ⟩) γ)) else 1
  have hsub : cur ⁻¹' (towerGood d m C ∩ {v | NucLe (adjMap v (h + t)) (2 * γ * d)}) ⊆
      ⋂ ℓ ∈ Finset.range 5, towerE (d := d) C γ (h + t) ℓ := by
    intro x hx
    simp only [Set.mem_iInter, Finset.mem_range]
    intro ℓ hℓ
    simp only [towerE, hℓ, dite_true]
    refine ⟨hx.1 ⟨ℓ, hℓ⟩, ?_⟩
    exact rectNucLe_offBlock_adjMap (eUB_injective d _) (eJB_injective d _) (eUB_ne_eJB d _)
      (cur x) (h + t) hx.2
  have htower := tower_bound (μ := gμ m d) 5 (towerF I) (towerE C γ (h + t)) ρ
    (fun ℓ _ => measurableSet_towerE C γ (h + t) ℓ)
    (fun ℓ r hℓr hr => towerE_indep C γ (h + t) I hℓr hr)
    (fun ℓ hℓ x => by
      simp only [towerF, towerE, ρ, hℓ, dite_true]
      exact blockProb_le (eJB_injective d _) (eUB_ne_eJB d _) hh ht ht1 hK hlight hd
        (bnd_le d (by omega)) hε hKε hγ (hcov _) (hm0 _) (hm0p _) (hbase _) x)
  have hprod : ∏ ℓ ∈ Finset.range 5, ρ ℓ =
      ∏ ℓ : Fin 5, (Ncov ℓ * ENNReal.ofReal (blockRate d (m0 ℓ) (qB d ℓ) γ)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    simp [ρ, ℓ.2]
  exact (measure_mono hsub).trans (htower.trans hprod.le)

/-! ### Exponent bookkeeping -/

theorem blockRate_le_exp {d m0 q : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ)
    (hm0 : (d : ℝ) / 10 ≤ m0) :
    blockRate d m0 q γ ≤ Real.exp ((m0 * q : ℕ) * Real.log (Real.sqrt (40 * Real.exp 1) * γ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0' : (0 : ℝ) < m0 := by linarith [div_pos hd' (by norm_num : (0 : ℝ) < 10)]
  have hβ : 0 < Real.sqrt (40 * Real.exp 1) * γ := by positivity
  rw [Real.exp_nat_mul, Real.exp_log hβ, blockRate]
  apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
  have e : Real.sqrt (40 * Real.exp 1) * γ = Real.sqrt (40 * Real.exp 1 * γ ^ 2) := by
    rw [Real.sqrt_mul' _ (sq_nonneg γ), Real.sqrt_sq hγ.le]
  rw [e]
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ (by positivity)]
  have hE : 0 < Real.exp 1 * γ ^ 2 := by positivity
  have h1 : (1 : ℝ) ≤ 40 * (1 / (4 * d) * m0) := by
    rw [show (40 : ℝ) * (1 / (4 * d) * m0) = 10 * m0 / d by field_simp; ring,
      le_div_iff₀ hd']
    linarith
  calc Real.exp 1 * γ ^ 2 = Real.exp 1 * γ ^ 2 * 1 := by ring
    _ ≤ Real.exp 1 * γ ^ 2 * (40 * (1 / (4 * d) * m0)) := mul_le_mul_of_nonneg_left h1 hE.le
    _ = 40 * Real.exp 1 * γ ^ 2 * (1 / (4 * d) * m0) := by ring

theorem floor_pow_le_exp {C : ℝ} (hC : 1 ≤ C) (n : ℕ) :
    (⌊C ^ n⌋₊ : ℝ) ≤ Real.exp (n * Real.log C) := by
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  exact Nat.floor_le (by positivity)

/-- The pure exponent inequality (margin `1/3 - 3/10 = 1/30`). -/
theorem tower_exponent {dd S1 S2 mm lC Lu L40 lu' M : ℝ} (hdd : 0 ≤ dd) (hlC : 0 ≤ lC)
    (hLu : 0 ≤ Lu) (hL40 : 0 ≤ L40) (hM : M = lC + L40 + Lu + 1) (hS1 : S1 ≤ dd ^ 2)
    (hS2 : dd ^ 2 / 3 - 5 * dd ≤ S2) (hmm : mm ≤ 3 * dd ^ 2 / 10) (hmm0 : 0 ≤ mm)
    (hlu : lu' ≤ Lu + 30 * M) (hdM : 300 * M ≤ dd) :
    S1 * lC + S2 * (L40 / 2 - 30 * M) ≤ -(dd ^ 2 / 2) - mm * lu' := by
  have hβ : L40 / 2 - 30 * M ≤ 0 := by rw [hM]; linarith
  have h1 : S1 * lC ≤ dd ^ 2 * lC := mul_le_mul_of_nonneg_right hS1 hlC
  have h2 : S2 * (L40 / 2 - 30 * M) ≤ (dd ^ 2 / 3 - 5 * dd) * (L40 / 2 - 30 * M) :=
    mul_le_mul_of_nonpos_right hS2 hβ
  have hlu0 : 0 ≤ Lu + 30 * M := by rw [hM]; linarith
  have h3 : -(mm * lu') ≥ -(3 * dd ^ 2 / 10 * (Lu + 30 * M)) := by
    have : mm * lu' ≤ 3 * dd ^ 2 / 10 * (Lu + 30 * M) :=
      (mul_le_mul_of_nonneg_left hlu hmm0).trans (mul_le_mul_of_nonneg_right hmm hlu0)
    linarith
  have key : dd ^ 2 * lC + (dd ^ 2 / 3 - 5 * dd) * (L40 / 2 - 30 * M) +
      3 * dd ^ 2 / 10 * (Lu + 30 * M) + dd ^ 2 / 2 ≤ 0 := by
    have e : dd ^ 2 * lC + (dd ^ 2 / 3 - 5 * dd) * (L40 / 2 - 30 * M) +
        3 * dd ^ 2 / 10 * (Lu + 30 * M) + dd ^ 2 / 2 =
        dd ^ 2 * (-(5 / 6) * L40 - 7 / 10 * Lu) - 5 / 2 * dd * L40 +
          dd * (150 * M - dd / 2) := by rw [hM]; ring
    rw [e]
    have a1 : dd ^ 2 * (-(5 / 6) * L40 - 7 / 10 * Lu) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have a2 : 0 ≤ 5 / 2 * dd * L40 := by positivity
    have a3 : dd * (150 * M - dd / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdd (by linarith)
    linarith
  linarith

/-! ### Block sizes -/

theorem pB_ge (d : ℕ) (ℓ : Fin 5) : ((ℓ : ℕ) + 1 : ℝ) * d / 6 - 1 ≤ pB d ℓ := by
  have := bnd_ge d (ℓ + 1); push_cast at this; exact this

theorem qB_eq (d : ℕ) (ℓ : Fin 5) : (qB d ℓ : ℝ) = bnd d (ℓ + 2) - bnd d (ℓ + 1) := by
  have := pB_add_qB d ℓ
  have h : (pB d ℓ : ℝ) + qB d ℓ = bnd d (ℓ + 2) := by exact_mod_cast this
  simp only [pB] at h
  linarith

theorem qB_ge (d : ℕ) (ℓ : Fin 5) : (d : ℝ) / 6 - 1 ≤ qB d ℓ := by
  rw [qB_eq]
  have h1 := bnd_ge d (ℓ + 2)
  have h2 := bnd_le' d (ℓ + 1)
  push_cast at h1 h2
  nlinarith

theorem pB_le (d : ℕ) (ℓ : Fin 5) : pB d ℓ ≤ d := bnd_le d (by omega)

theorem qB_le (d : ℕ) (ℓ : Fin 5) : qB d ℓ ≤ d := by
  have := pB_add_qB d ℓ; have := bnd_two_le d ℓ; omega

/-- `m₀ = ⌊(4/5) p⌋`. -/
noncomputable def m0B (d : ℕ) (ℓ : Fin 5) : ℕ := ⌊(4 / 5 : ℝ) * pB d ℓ⌋₊

theorem m0B_le (d : ℕ) (ℓ : Fin 5) : (m0B d ℓ : ℝ) ≤ (1 - 1 / 5) * pB d ℓ := by
  have := Nat.floor_le (show (0 : ℝ) ≤ 4 / 5 * pB d ℓ by positivity)
  unfold m0B; linarith

theorem m0B_ge (d : ℕ) (ℓ : Fin 5) : (4 / 5 : ℝ) * pB d ℓ - 1 ≤ m0B d ℓ := by
  have := Nat.lt_floor_add_one ((4 / 5 : ℝ) * pB d ℓ)
  unfold m0B; linarith

theorem m0B_ge_d {d : ℕ} (hd : 54 ≤ d) (ℓ : Fin 5) : (d : ℝ) / 10 ≤ m0B d ℓ := by
  have h1 := m0B_ge d ℓ
  have h2 := pB_ge d ℓ
  have hd' : (54 : ℝ) ≤ d := by exact_mod_cast hd
  have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  nlinarith

theorem sum_qB_le (d : ℕ) : ∑ ℓ : Fin 5, (qB d ℓ : ℝ) ≤ d := by
  simp only [Fin.sum_univ_five, qB_eq]
  have h1 := bnd_le d (show 6 ≤ 6 by norm_num)
  have h2 : (0 : ℝ) ≤ bnd d 1 := Nat.cast_nonneg _
  have h1' : (bnd d 6 : ℝ) ≤ d := by exact_mod_cast h1
  norm_num
  linarith

theorem sum_pq_le (d : ℕ) : ∑ ℓ : Fin 5, ((pB d ℓ * qB d ℓ : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
  calc ∑ ℓ : Fin 5, ((pB d ℓ * qB d ℓ : ℕ) : ℝ) ≤ ∑ ℓ : Fin 5, (d : ℝ) * qB d ℓ := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        push_cast
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast pB_le d ℓ) (Nat.cast_nonneg _)
    _ = d * ∑ ℓ : Fin 5, (qB d ℓ : ℝ) := by rw [Finset.mul_sum]
    _ ≤ d * d := mul_le_mul_of_nonneg_left (sum_qB_le d) (Nat.cast_nonneg _)
    _ = (d : ℝ) ^ 2 := by ring

theorem sum_pq_ge {d : ℕ} (hd : 54 ≤ d) :
    5 * (d : ℝ) ^ 2 / 12 - 4 * d ≤ ∑ ℓ : Fin 5, (pB d ℓ : ℝ) * qB d ℓ := by
  have hd' : (54 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : ∀ ℓ : Fin 5, (((ℓ : ℕ) + 1 : ℝ) * d / 6 - 1) * ((d : ℝ) / 6 - 1) ≤
      (pB d ℓ : ℝ) * qB d ℓ := by
    intro ℓ
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    exact mul_le_mul (pB_ge d ℓ) (qB_ge d ℓ) (by nlinarith) (Nat.cast_nonneg _)
  have := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ (Finset.univ : Finset (Fin 5))) => hb ℓ
  simp only [Fin.sum_univ_five] at this ⊢
  norm_num at this ⊢
  nlinarith

theorem sum_m0q_ge {d : ℕ} (hd : 54 ≤ d) :
    (d : ℝ) ^ 2 / 3 - 5 * d ≤ ∑ ℓ : Fin 5, ((m0B d ℓ * qB d ℓ : ℕ) : ℝ) := by
  have h1 : ∀ ℓ : Fin 5, (4 / 5 : ℝ) * (pB d ℓ * qB d ℓ) - qB d ℓ ≤
      ((m0B d ℓ * qB d ℓ : ℕ) : ℝ) := by
    intro ℓ
    push_cast
    have := mul_le_mul_of_nonneg_right (m0B_ge d ℓ) (Nat.cast_nonneg (qB d ℓ))
    linarith
  have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ (Finset.univ : Finset (Fin 5))) => h1 ℓ
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  have h3 := sum_pq_ge hd
  have h4 := sum_qB_le d
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  linarith

/-! ### The constants and the product bound -/

/-- `M = log Ccov + log(40e) + log(1 + 4Cu) + 1`. -/
noncomputable def towerM (Ccov Cu : ℝ) : ℝ :=
  Real.log Ccov + Real.log (40 * Real.exp 1) + Real.log (1 + 4 * Cu) + 1

/-- `γ = e^{-30 M}`. -/
noncomputable def towerγ (Ccov Cu : ℝ) : ℝ := Real.exp (-(30 * towerM Ccov Cu))

theorem towerγ_pos (Ccov Cu : ℝ) : 0 < towerγ Ccov Cu := Real.exp_pos _

theorem towerM_facts {Ccov Cu : ℝ} (hC : 1 ≤ Ccov) (hCu : 0 < Cu) :
    0 ≤ Real.log Ccov ∧ 0 ≤ Real.log (40 * Real.exp 1) ∧ 0 ≤ Real.log (1 + 4 * Cu) ∧
      0 < towerM Ccov Cu := by
  have h1 := Real.log_nonneg hC
  have h2 : 0 ≤ Real.log (40 * Real.exp 1) :=
    Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
  have h3 : 0 ≤ Real.log (1 + 4 * Cu) := Real.log_nonneg (by linarith)
  exact ⟨h1, h2, h3, by unfold towerM; linarith⟩

theorem log_beta (Ccov Cu : ℝ) :
    Real.log (Real.sqrt (40 * Real.exp 1) * towerγ Ccov Cu) =
      Real.log (40 * Real.exp 1) / 2 - 30 * towerM Ccov Cu := by
  rw [Real.log_mul (by positivity) (towerγ_pos _ _).ne', Real.log_sqrt (by positivity), towerγ,
    Real.log_exp]
  ring

theorem towerγ_le_one {Ccov Cu : ℝ} (hC : 1 ≤ Ccov) (hCu : 0 < Cu) : towerγ Ccov Cu ≤ 1 := by
  have := (towerM_facts hC hCu).2.2.2
  unfold towerγ
  rw [Real.exp_le_one_iff]; linarith

theorem log_one_add_le {Ccov Cu : ℝ} (hC : 1 ≤ Ccov) (hCu : 0 < Cu) :
    Real.log (1 + 4 * Cu / towerγ Ccov Cu) ≤ Real.log (1 + 4 * Cu) + 30 * towerM Ccov Cu := by
  have hγ := towerγ_pos Ccov Cu
  have hγ1 := towerγ_le_one hC hCu
  have h : 1 + 4 * Cu / towerγ Ccov Cu ≤ (1 + 4 * Cu) / towerγ Ccov Cu := by
    rw [add_div]
    have : 1 ≤ 1 / towerγ Ccov Cu := by rw [le_div_iff₀ hγ]; linarith
    linarith
  calc Real.log (1 + 4 * Cu / towerγ Ccov Cu) ≤ Real.log ((1 + 4 * Cu) / towerγ Ccov Cu) :=
        Real.log_le_log (by positivity) h
    _ = Real.log (1 + 4 * Cu) + 30 * towerM Ccov Cu := by
        rw [Real.log_div (by linarith) hγ.ne', towerγ, Real.log_exp]; ring

/-- **The union-bound exponent.** -/
theorem tower_product_le {d m : ℕ} (hd : 54 ≤ d) {Ccov Cu : ℝ} (hC : 1 ≤ Ccov) (hCu : 0 < Cu)
    (hdM : 300 * towerM Ccov Cu ≤ d) (hm : (m : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) :
    ∏ ℓ : Fin 5, ((⌊Ccov ^ (pB d ℓ * qB d ℓ)⌋₊ : ℝ≥0∞) *
        ENNReal.ofReal (blockRate d (m0B d ℓ) (qB d ℓ) (towerγ Ccov Cu))) ≤
      ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * d ^ 2)) /
        (1 + 4 * Cu / towerγ Ccov Cu) ^ m) := by
  have hd0 : 0 < d := by omega
  set γ := towerγ Ccov Cu with hγdef
  have hγ : 0 < γ := towerγ_pos _ _
  obtain ⟨hlC, hL40, hLu, hM⟩ := towerM_facts hC hCu
  set lβ := Real.log (Real.sqrt (40 * Real.exp 1) * γ)
  have hfac : ∀ ℓ : Fin 5, ((⌊Ccov ^ (pB d ℓ * qB d ℓ)⌋₊ : ℝ≥0∞) *
      ENNReal.ofReal (blockRate d (m0B d ℓ) (qB d ℓ) γ)) ≤
      ENNReal.ofReal (Real.exp (((pB d ℓ * qB d ℓ : ℕ) : ℝ) * Real.log Ccov +
        ((m0B d ℓ * qB d ℓ : ℕ) : ℝ) * lβ)) := by
    intro ℓ
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    have hr0 : 0 ≤ blockRate d (m0B d ℓ) (qB d ℓ) γ := by unfold blockRate; positivity
    exact mul_le_mul (floor_pow_le_exp hC _) (blockRate_le_exp hd0 hγ (m0B_ge_d hd ℓ)) hr0
      (Real.exp_pos _).le
  calc ∏ ℓ : Fin 5, ((⌊Ccov ^ (pB d ℓ * qB d ℓ)⌋₊ : ℝ≥0∞) *
        ENNReal.ofReal (blockRate d (m0B d ℓ) (qB d ℓ) γ))
      ≤ ∏ ℓ : Fin 5, ENNReal.ofReal (Real.exp (((pB d ℓ * qB d ℓ : ℕ) : ℝ) * Real.log Ccov +
          ((m0B d ℓ * qB d ℓ : ℕ) : ℝ) * lβ)) := Finset.prod_le_prod fun ℓ _ => hfac ℓ
    _ = ENNReal.ofReal (Real.exp (∑ ℓ : Fin 5, (((pB d ℓ * qB d ℓ : ℕ) : ℝ) * Real.log Ccov +
          ((m0B d ℓ * qB d ℓ : ℕ) : ℝ) * lβ))) := by
        rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun ℓ _ => (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * d ^ 2)) / (1 + 4 * Cu / γ) ^ m) := by
        apply ENNReal.ofReal_le_ofReal
        have hpos : 0 < 1 + 4 * Cu / γ := by positivity
        rw [show (1 + 4 * Cu / γ) ^ m = Real.exp (m * Real.log (1 + 4 * Cu / γ)) by
          rw [Real.exp_nat_mul, Real.exp_log hpos], ← Real.exp_sub]
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        have hlβ : lβ = Real.log (40 * Real.exp 1) / 2 - 30 * towerM Ccov Cu := log_beta _ _
        rw [hlβ]
        have key := tower_exponent (dd := d) (S1 := ∑ ℓ : Fin 5, ((pB d ℓ * qB d ℓ : ℕ) : ℝ))
          (S2 := ∑ ℓ : Fin 5, ((m0B d ℓ * qB d ℓ : ℕ) : ℝ)) (mm := m) (lC := Real.log Ccov)
          (Lu := Real.log (1 + 4 * Cu)) (L40 := Real.log (40 * Real.exp 1))
          (lu' := Real.log (1 + 4 * Cu / γ)) (M := towerM Ccov Cu) (Nat.cast_nonneg _) hlC hLu
          hL40 rfl (sum_pq_le d) (sum_m0q_ge hd) hm (Nat.cast_nonneg _)
          (log_one_add_le hC hCu) hdM
        linarith

/-! ### The good event (probabilistic Corollary 3.13) -/

theorem stdGaussianSample_map_cols {d p m : ℕ} {e : Fin p → Fin d} (he : Injective e) :
    (stdGaussianSample d m).map (fun v i => v i ∘ e) = stdGaussianSample p m := by
  have hf : ∀ i : Fin m, AEMeasurable (fun w : Fin d → ℝ => w ∘ e) (stdGaussianPoint d) :=
    fun _ => (Measurable.of_eval fun j => measurable_pi_apply (e j)).aemeasurable
  have hpt : (stdGaussianPoint d).map (fun w : Fin d → ℝ => w ∘ e) = stdGaussianPoint p :=
    pi_map_comp_injective' _ _ he
  have : ∀ i : Fin m, SigmaFinite ((stdGaussianPoint d).map (fun w : Fin d → ℝ => w ∘ e)) := by
    intro i; rw [hpt]; infer_instance
  rw [stdGaussianSample, Measure.pi_map_pi hf]
  simp only [hpt]
  rfl

theorem towerGood_compl_le {d m : ℕ} (C : ℝ) :
    stdGaussianSample d m (towerGood d m C)ᶜ ≤
      ∑ ℓ : Fin 5, stdGaussianSample (pB d ℓ) m {z | ¬ FrobUpperGood C z} := by
  have hset : (towerGood d m C)ᶜ = ⋃ ℓ : Fin 5,
      (fun v : Fin m → Fin d → ℝ => fun i => v i ∘ eUB d ℓ) ⁻¹' {z | ¬ FrobUpperGood C z} := by
    ext v; simp [towerGood, Function.comp_def]
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [← stdGaussianSample_map_cols (m := m) (eUB_injective d ℓ)]
  exact Measure.le_map_apply
    (Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (measurable_pi_apply (eUB d ℓ j)).comp (measurable_pi_apply i)).aemeasurable _

theorem tendsto_pB (ℓ : Fin 5) : Tendsto (fun d => pB d ℓ) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨6 * b + 6, fun d hd => ?_⟩
  unfold pB bnd
  have : 6 * b ≤ (ℓ + 1) * d - 6 := by
    have : d ≤ (ℓ + 1) * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  calc b = 6 * b / 6 := by omega
    _ ≤ ((ℓ + 1) * d) / 6 := Nat.div_le_div_right (by omega)

theorem towerGood_tendsto (hF : KSFrobUpperHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) →
      Tendsto (fun d => stdGaussianSample d (m d) (towerGood d (m d) C)ᶜ) atTop (𝓝 0) := by
  obtain ⟨C, hC, φ, hφ, hbd⟩ := hF 15 (by norm_num)
  refine ⟨C, hC, fun m hm => ?_⟩
  have hsum : Tendsto (fun d => ∑ ℓ : Fin 5, φ (pB d ℓ)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin 5))
      fun ℓ _ => hφ.comp (tendsto_pB ℓ)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm, eventually_ge_atTop 54] with d hmd hd
  refine (towerGood_compl_le C).trans (Finset.sum_le_sum fun ℓ _ => hbd _ _ ?_)
  have h1 := pB_ge d ℓ
  have hd' : (54 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have h2 : (d : ℝ) / 7 ≤ pB d ℓ := by nlinarith
  have h3 : ((d : ℝ) / 7) ^ 2 ≤ (pB d ℓ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

/-! ### KS (61), uniform in `m` -/

theorem forty_e_γsq_le {Ccov Cu : ℝ} (hC : 1 ≤ Ccov) (hCu : 0 < Cu) :
    40 * Real.exp 1 * towerγ Ccov Cu ^ 2 ≤ 1 := by
  obtain ⟨hlC, hL40, hLu, hM⟩ := towerM_facts hC hCu
  have h40 : 0 < 40 * Real.exp 1 := by positivity
  have e : 40 * Real.exp 1 * towerγ Ccov Cu ^ 2 =
      Real.exp (Real.log (40 * Real.exp 1) - 60 * towerM Ccov Cu) := by
    rw [Real.exp_sub, Real.exp_log h40, towerγ, sq, ← Real.exp_add,
      show 60 * towerM Ccov Cu = -(-(30 * towerM Ccov Cu) + -(30 * towerM Ccov Cu)) by ring,
      Real.exp_neg, div_inv_eq_mul]
  rw [e, Real.exp_le_one_iff]
  unfold towerM at *
  linarith

/-- **KS (61), uniform in `m ≤ 3d²/10`**, from KS Proposition 3.1 in dimension `p`
(`KSFrobUpperHyp`) and KS Lemma 3.10 (`NucCoveringHyp`). Explicit constants:
`K = 40 C₁² + 1`, `γ = towerγ Ccov Cu`, `τ = 1/2`. -/
theorem ksFixedPairUniform_of_hyps (hF : KSFrobUpperHyp) (hcov : NucCoveringHyp) {Cu : ℝ}
    (hCu : 0 < Cu) : ∃ K γ τ : ℝ, 0 < K ∧ 0 < γ ∧ 0 < τ ∧ KSFixedPairUniform Cu K γ τ := by
  obtain ⟨C1, hC1, hG⟩ := towerGood_tendsto hF
  obtain ⟨Ccov, hCcov, hnet⟩ := hcov (1 / 7) (by norm_num)
  set γ := towerγ Ccov Cu
  have hγ : 0 < γ := towerγ_pos _ _
  refine ⟨40 * C1 ^ 2 + 1, γ, 1 / 2, by positivity, hγ, by norm_num, fun C0 _ m hm => ?_⟩
  refine ⟨fun d => towerGood d (m d) C1, hG m hm, ?_⟩
  have hMev : ∀ᶠ d : ℕ in atTop, 300 * towerM Ccov Cu ≤ d :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  filter_upwards [hm, eventually_ge_atTop 54, hMev] with d hmd hd hdM
  intro I _ h t hh ht hlight ht1
  have hd0 : 0 < d := by omega
  have hd' : (54 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : (0 : ℝ) < 40 * C1 ^ 2 + 1 := by positivity
  have hl : ∀ i, t i ^ 2 ≤ 1 / ((40 * C1 ^ 2 + 1) * d) := fun i => by
    have := hlight i; rwa [ht1] at this
  have hpq : ∀ ℓ : Fin 5, (1 / 7 : ℝ) * d ≤ pB d ℓ ∧ (1 / 7 : ℝ) * d ≤ qB d ℓ := by
    intro ℓ
    have h1 := pB_ge d ℓ
    have h2 := qB_ge d ℓ
    have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    constructor <;> nlinarith
  have hbase : ∀ ℓ : Fin 5, Real.exp 1 * γ ^ 2 * (4 * d) ≤ m0B d ℓ := by
    intro ℓ
    have h1 := forty_e_γsq_le hCcov hCu
    have h2 := m0B_ge_d hd ℓ
    have hd0' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    calc Real.exp 1 * γ ^ 2 * (4 * d) = (40 * Real.exp 1 * γ ^ 2) * ((d : ℝ) / 10) := by ring
      _ ≤ 1 * ((d : ℝ) / 10) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ m0B d ℓ := by linarith
  have hm0 : ∀ ℓ : Fin 5, 0 < m0B d ℓ := by
    intro ℓ
    have h2 := m0B_ge_d hd ℓ
    have : (0 : ℝ) < m0B d ℓ := by linarith
    exact_mod_cast this
  calc stdGaussianSample d (m d) (towerGood d (m d) C1 ∩
        {v | NucLe (adjMap v (h + t)) (2 * γ * d)})
      ≤ ∏ ℓ : Fin 5, ((⌊Ccov ^ (pB d ℓ * qB d ℓ)⌋₊ : ℝ≥0∞) *
          ENNReal.ofReal (blockRate d (m0B d ℓ) (qB d ℓ) γ)) :=
        fixedPair_tower_le hd0 hh ht ht1 hK hl (ε := 1 / 5) (by norm_num) (by nlinarith) hγ
          (fun ℓ => ⌊Ccov ^ (pB d ℓ * qB d ℓ)⌋₊)
          (fun ℓ => hnet d _ _ (hpq ℓ).1 (hpq ℓ).2 (pB_le d ℓ) (qB_le d ℓ) γ hγ)
          (m0B d) hm0 (fun ℓ => m0B_le d ℓ) hbase
    _ ≤ ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * d ^ 2)) / (1 + 4 * Cu / γ) ^ m d) :=
        tower_product_le hd hCcov hCu hdM hmd

/-- Per-sequence form (A11's `KSFixedPairHyp`) for any `m ≤ 3d²/10` eventually. -/
theorem ksFixedPairHyp_of_hyps (hF : KSFrobUpperHyp) (hcov : NucCoveringHyp) {m : ℕ → ℕ}
    (hm : ∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) : KSFixedPairHyp m := by
  intro Cu hCu
  obtain ⟨K, γ, τ, hK, hγ, hτ, hU⟩ := ksFixedPairUniform_of_hyps hF hcov hCu
  exact ⟨K, γ, τ, hK, hγ, hτ, fun C0 hC0 => hU C0 hC0 m hm⟩

end EllipsoidFitting.TighterWindow
