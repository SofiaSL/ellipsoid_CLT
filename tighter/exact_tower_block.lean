import Mathlib
import tighter.exact_tower
import tighter.exact_lighttail_rank
import tighter.exact_lighttail_block

/-!
# One revealed block of KS Section 3.5 as a `blockProb` bound (worker A12)

The sample `v = (xᵢⱼ)` is viewed as a point `x : Fin m × Fin d → ℝ` of the product space with
i.i.d. `𝒩(0,1)` coordinates (`stdGaussianSample_eq`). For a row block `eU : Fin p → Fin d`, a
disjoint column block `eJ : Fin q → Fin d` and a head support `I`, the fresh coordinates are
`F = Iᶜ × eJ(Fin q)`. Resampling `F` at any revealed point, the probability of
`{FrobUpperGood C (u_ℓ)} ∩ {‖(L*(h+t))_{U×J}‖_* ≤ γd}` is at most
`Ncov · (√(4eγ²d/m₀))^(m₀ q)` (`blockProb_le`): Corollary 3.13 (`cor313_rows`, A11) gives the
rows `E`, and A03's `lt_block_bound` gives the Gaussian small ball with a nuclear-ball net.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {m d p q : ℕ}

/-! ### The sample space as a product over `Fin m × Fin d` -/

/-- Coordinate measures. -/
noncomputable def gμ (m d : ℕ) : Fin m × Fin d → Measure ℝ := fun _ => gaussianReal 0 1

instance (i : Fin m × Fin d) : IsProbabilityMeasure (gμ m d i) := by
  unfold gμ; infer_instance

/-- The curried sample. -/
def cur (x : Fin m × Fin d → ℝ) : Fin m → Fin d → ℝ := fun i j => x (i, j)

theorem map_curry_gμ :
    Measure.map (MeasurableEquiv.curry (Fin m) (Fin d) ℝ) (Measure.pi (gμ m d)) =
      stdGaussianSample d m := by
  have h : Measure.map (MeasurableEquiv.curry (Fin m) (Fin d) ℝ).symm (stdGaussianSample d m) =
      Measure.pi (gμ m d) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [MeasurableEquiv.map_apply]
    have e : (MeasurableEquiv.curry (Fin m) (Fin d) ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun a => s (i, a) := by
      ext x
      simp [MeasurableEquiv.curry, Equiv.curry]
    rw [e, stdGaussianSample, Measure.pi_pi]
    simp_rw [stdGaussianPoint, Measure.pi_pi]
    rw [← Fintype.prod_prod_type']
    rfl
  rw [← h, Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  simp

theorem stdGaussianSample_eq (S : Set (Fin m → Fin d → ℝ)) :
    stdGaussianSample d m S = Measure.pi (gμ m d) (cur ⁻¹' S) := by
  rw [← map_curry_gμ, MeasurableEquiv.map_apply]
  rfl

/-! ### Fresh coordinates -/

/-- Off-support row enumeration `Fin |Iᶜ| → Fin m`. -/
noncomputable def offIdx (I : Finset (Fin m)) : Fin (Iᶜ).card → Fin m :=
  fun k => ((Iᶜ).equivFin.symm k : Fin m)

theorem offIdx_injective (I : Finset (Fin m)) : Injective (offIdx I) := by
  intro a b h
  have : (Iᶜ).equivFin.symm a = (Iᶜ).equivFin.symm b := Subtype.ext h
  exact (Iᶜ).equivFin.symm.injective this

theorem offIdx_notMem (I : Finset (Fin m)) (k : Fin (Iᶜ).card) : offIdx I k ∉ I := by
  have h := ((Iᶜ).equivFin.symm k).2
  rw [Finset.mem_compl] at h
  exact h

theorem exists_offIdx (I : Finset (Fin m)) {i : Fin m} (hi : i ∉ I) : ∃ k, offIdx I k = i :=
  ⟨(Iᶜ).equivFin ⟨i, by simpa using hi⟩, by simp [offIdx]⟩

/-- The fresh block `Iᶜ × eJ(Fin q)`. -/
noncomputable def freshSet (I : Finset (Fin m)) (eJ : Fin q → Fin d) : Finset (Fin m × Fin d) :=
  Iᶜ ×ˢ Finset.univ.image eJ

theorem mem_freshSet {I : Finset (Fin m)} {eJ : Fin q → Fin d} {i : Fin m} {j : Fin d} :
    (i, j) ∈ freshSet I eJ ↔ i ∉ I ∧ ∃ b, eJ b = j := by
  simp [freshSet]

/-- `Fin q × Fin |Iᶜ| ≃ F`. -/
noncomputable def freshEquiv (I : Finset (Fin m)) {eJ : Fin q → Fin d} (hJ : Injective eJ) :
    Fin q × Fin (Iᶜ).card ≃ freshSet I eJ :=
  Equiv.ofBijective (fun bk => ⟨(offIdx I bk.2, eJ bk.1),
      mem_freshSet.2 ⟨offIdx_notMem I bk.2, bk.1, rfl⟩⟩) (by
    constructor
    · rintro ⟨b, k⟩ ⟨b', k'⟩ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      rw [offIdx_injective I h.1, hJ h.2]
    · rintro ⟨⟨i, j⟩, hij⟩
      obtain ⟨hi, b, rfl⟩ := mem_freshSet.1 hij
      obtain ⟨k, rfl⟩ := exists_offIdx I hi
      exact ⟨(b, k), rfl⟩)

/-- Fresh coordinates as `q` columns of length `|Iᶜ|`. -/
noncomputable def freshCols (I : Finset (Fin m)) {eJ : Fin q → Fin d} (hJ : Injective eJ)
    (y : ∀ _ : freshSet I eJ, ℝ) : Fin q → Fin (Iᶜ).card → ℝ :=
  fun b k => y (freshEquiv I hJ (b, k))

theorem freshCols_measurePreserving (I : Finset (Fin m)) {eJ : Fin q → Fin d}
    (hJ : Injective eJ) :
    MeasurePreserving (freshCols I hJ) (Measure.pi fun i : freshSet I eJ => gμ m d i)
      (Measure.pi fun _ : Fin q => stdGaussianPi (Iᶜ).card) := by
  have h1 := (measurePreserving_piCongrLeft (fun i : freshSet I eJ => gμ m d i)
    (freshEquiv I hJ)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin q) (Fin (Iᶜ).card) ℝ)
      (Measure.pi fun _ : Fin q × Fin (Iᶜ).card => gaussianReal 0 1)
      (Measure.pi fun _ : Fin q => stdGaussianPi (Iᶜ).card) := by
    refine ⟨(MeasurableEquiv.curry _ _ ℝ).measurable, ?_⟩
    have h : Measure.map (MeasurableEquiv.curry (Fin q) (Fin (Iᶜ).card) ℝ).symm
        (Measure.pi fun _ : Fin q => stdGaussianPi (Iᶜ).card) =
        Measure.pi fun _ : Fin q × Fin (Iᶜ).card => gaussianReal 0 1 := by
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [MeasurableEquiv.map_apply]
      have e : (MeasurableEquiv.curry (Fin q) (Fin (Iᶜ).card) ℝ).symm ⁻¹' Set.univ.pi s =
          Set.univ.pi fun i => Set.univ.pi fun a => s (i, a) := by
        ext x
        simp [MeasurableEquiv.curry, Equiv.curry]
      rw [e, Measure.pi_pi]
      simp_rw [stdGaussianPi, Measure.pi_pi]
      rw [← Fintype.prod_prod_type']
    rw [← h, Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
    simp
  have h3 := h2.comp h1
  exact h3

/-! ### The block in terms of fresh columns -/

theorem sum_offIdx (I : Finset (Fin m)) (f : Fin m → ℝ) (hf : ∀ i ∈ I, f i = 0) :
    ∑ i, f i = ∑ k, f (offIdx I k) := by
  rw [← Finset.sum_compl_add_sum I, Finset.sum_eq_zero hf, add_zero, ← Finset.sum_coe_sort,
    ← (Iᶜ).equivFin.symm.sum_comp]
  rfl

/-- Row block of the sample (`u_{i,ℓ}`). -/
def rowsU (eU : Fin p → Fin d) (x : Fin m × Fin d → ℝ) : Fin m → Fin p → ℝ :=
  fun i a => x (i, eU a)

/-- `W`: columns `tᵢ uᵢ / √d`, `i ∉ I`. -/
noncomputable def blockW (I : Finset (Fin m)) (eU : Fin p → Fin d) (t : Fin m → ℝ)
    (x : Fin m × Fin d → ℝ) : Matrix (Fin p) (Fin (Iᶜ).card) ℝ :=
  fun a k => (Real.sqrt d)⁻¹ * t (offIdx I k) * x (offIdx I k, eU a)

/-- The revealed shift `B = (L* h)_{U × J}`. -/
noncomputable def blockB (eU : Fin p → Fin d) (eJ : Fin q → Fin d) (h : Fin m → ℝ)
    (x : Fin m × Fin d → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  fun a b => (Real.sqrt d)⁻¹ * ∑ i, h i * x (i, eU a) * x (i, eJ b)

theorem offBlock_adjMap_apply {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hUJ : ∀ a b, eU a ≠ eJ b) (v : Fin m → Fin d → ℝ) (lam : Fin m → ℝ) (a : Fin p) (b : Fin q) :
    offBlock eU eJ (adjMap v lam) a b =
      (Real.sqrt d)⁻¹ * ∑ i, lam i * v i (eU a) * v i (eJ b) := by
  simp only [offBlock, adjMap, features, feature, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply, hUJ a b, ite_false, sub_zero,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem upd_rowsU {I : Finset (Fin m)} {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hUJ : ∀ a b, eU a ≠ eJ b) (x : Fin m × Fin d → ℝ) (y : ∀ _ : freshSet I eJ, ℝ)
    (i : Fin m) (a : Fin p) : updateFinset x (freshSet I eJ) y (i, eU a) = x (i, eU a) := by
  have : (i, eU a) ∉ freshSet I eJ := by
    rw [mem_freshSet]; rintro ⟨_, b, hb⟩; exact hUJ a b hb.symm
  simp [updateFinset_def, this]

theorem rowsU_upd {I : Finset (Fin m)} {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hUJ : ∀ a b, eU a ≠ eJ b) (x : Fin m × Fin d → ℝ) (y : ∀ _ : freshSet I eJ, ℝ) :
    rowsU eU (updateFinset x (freshSet I eJ) y) = rowsU eU x := by
  funext i a; exact upd_rowsU hUJ x y i a

theorem indepOfBlock_rows {I : Finset (Fin m)} {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hUJ : ∀ a b, eU a ≠ eJ b) (P : (Fin m → Fin p → ℝ) → Prop) :
    IndepOfBlock (freshSet I eJ) {x : Fin m × Fin d → ℝ | P (rowsU eU x)} := by
  intro x y hxy
  have : rowsU eU x = rowsU eU y := by
    funext i a
    refine hxy _ ?_
    rw [mem_freshSet]; rintro ⟨_, b, hb⟩; exact hUJ a b hb.symm
  simp [this]

theorem block_eq {I : Finset (Fin m)} {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hJ : Injective eJ) (hUJ : ∀ a b, eU a ≠ eJ b) {h t : Fin m → ℝ}
    (hh : ∀ i, i ∉ I → h i = 0) (ht : ∀ i, i ∈ I → t i = 0)
    (x : Fin m × Fin d → ℝ) (y : ∀ _ : freshSet I eJ, ℝ) :
    offBlock eU eJ (adjMap (cur (updateFinset x (freshSet I eJ) y)) (h + t)) =
      ltBlock (blockW I eU t x) (freshCols I hJ y) + blockB eU eJ h x := by
  ext a b
  rw [offBlock_adjMap_apply hUJ]
  simp only [cur, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add, Matrix.add_apply,
    ltBlock, Matrix.of_apply, mulVec, dotProduct, blockW, blockB, upd_rowsU hUJ]
  rw [add_comm]
  congr 1
  · rw [sum_offIdx I _ (fun i hi => by simp [ht i hi]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmem : (offIdx I k, eJ b) ∈ freshSet I eJ :=
      mem_freshSet.2 ⟨offIdx_notMem I k, b, rfl⟩
    have : updateFinset x (freshSet I eJ) y (offIdx I k, eJ b) = freshCols I hJ y b k := by
      simp only [updateFinset_def, hmem, dite_true, freshCols]
      rfl
    rw [this]; ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · have hmem : (i, eJ b) ∉ freshSet I eJ := by rw [mem_freshSet]; exact fun h => h.1 hi
      simp [updateFinset_def, hmem]
    · simp [hh i hi]

theorem blockW_mul_transpose {I : Finset (Fin m)} {eU : Fin p → Fin d} {t : Fin m → ℝ}
    (ht : ∀ i, i ∈ I → t i = 0) (x : Fin m × Fin d → ℝ) :
    blockW I eU t x * (blockW I eU t x)ᵀ = (1 / (d : ℝ)) • covT (rowsU eU x) t := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockW, Matrix.smul_apply, covT,
    Matrix.sum_apply, vecMulVec_apply, rowsU, smul_eq_mul]
  rw [sum_offIdx I (fun i => t i ^ 2 * (x (i, eU a) * x (i, eU a')))
    (fun i hi => by simp [ht i hi]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = 1 / (d : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d), one_div]
  calc (Real.sqrt d)⁻¹ * t (offIdx I k) * x (offIdx I k, eU a) *
        ((Real.sqrt d)⁻¹ * t (offIdx I k) * x (offIdx I k, eU a'))
      = ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) * (t (offIdx I k) ^ 2 *
          (x (offIdx I k, eU a) * x (offIdx I k, eU a'))) := by ring
    _ = _ := by rw [hs]

theorem loewnerLB_smul {k : ℕ} {A : Mat k} {a c : ℝ} (hc : 0 ≤ c) (h : LoewnerLB A a) :
    LoewnerLB (c • A) (c * a) := by
  refine ⟨?_, fun w => ?_⟩
  · have := h.1
    unfold Matrix.IsSymm at *
    rw [transpose_smul, this]
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 w) hc

/-! ### The per-block bound -/

/-- `{FrobUpperGood C (u_ℓ)}` on the product space. -/
def rowGood (C : ℝ) (eU : Fin p → Fin d) : Set (Fin m × Fin d → ℝ) :=
  {x | FrobUpperGood C (rowsU eU x)}

/-- `{‖(L*λ)_{U×J}‖_* ≤ γd}` on the product space. -/
def blockSmall (eU : Fin p → Fin d) (eJ : Fin q → Fin d) (lam : Fin m → ℝ) (γ : ℝ) :
    Set (Fin m × Fin d → ℝ) :=
  {x | RectNucLe (offBlock eU eJ (adjMap (cur x) lam)) (γ * d)}

/-- The per-block small-ball rate. -/
noncomputable def blockRate (d m0 q : ℕ) (γ : ℝ) : ℝ :=
  (Real.sqrt (Real.exp 1 * γ ^ 2 / ((1 / (4 * d)) * m0))) ^ (m0 * q)

theorem rate_mono {d q m0 m' : ℕ} (hd : 0 < d) {γ : ℝ} (hm0 : 0 < m0) (hm : m0 ≤ m')
    (hbase : Real.exp 1 * γ ^ 2 * (4 * d) ≤ m0) :
    (Real.sqrt (Real.exp 1 * γ ^ 2 / ((1 / (4 * d)) * m')) ^ m') ^ q ≤ blockRate d m0 q γ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0' : (0 : ℝ) < m0 := by exact_mod_cast hm0
  have hmm : (m0 : ℝ) ≤ m' := by exact_mod_cast hm
  set b0 := Real.sqrt (Real.exp 1 * γ ^ 2 / ((1 / (4 * d)) * m0))
  have e1 : ∀ r : ℝ, 0 < r → Real.exp 1 * γ ^ 2 / ((1 / (4 * d)) * r) =
      Real.exp 1 * γ ^ 2 * (4 * d) / r := by
    intro r hr; field_simp
  have hb1 : b0 ≤ 1 := by
    rw [Real.sqrt_le_one, e1 _ hm0', div_le_one hm0']; exact hbase
  have hb' : Real.sqrt (Real.exp 1 * γ ^ 2 / ((1 / (4 * d)) * m')) ≤ b0 := by
    apply Real.sqrt_le_sqrt
    rw [e1 _ hm0', e1 _ (hm0'.trans_le hmm)]
    exact div_le_div_of_nonneg_left (by positivity) hm0' hmm
  rw [← pow_mul, blockRate]
  calc Real.sqrt (Real.exp 1 * γ ^ 2 / ((1 / (4 * d)) * m')) ^ (m' * q)
      ≤ b0 ^ (m' * q) := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb' _
    _ ≤ b0 ^ (m0 * q) := pow_le_pow_of_le_one (Real.sqrt_nonneg _) hb1
        (Nat.mul_le_mul_right q hm)

/-- **KS Lemma 3.14 + Corollary 3.13 + (60), as a `blockProb` bound.** For every revealed
point, resampling the fresh block `Iᶜ × J` lands in `rowGood ∩ blockSmall` with probability
at most `Ncov · blockRate`. -/
theorem blockProb_le {I : Finset (Fin m)} {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hJ : Injective eJ) (hUJ : ∀ a b, eU a ≠ eJ b) {h t : Fin m → ℝ}
    (hh : ∀ i, i ∉ I → h i = 0) (ht : ∀ i, i ∈ I → t i = 0) (ht1 : sqSum t = 1)
    {K : ℝ} (hK : 0 < K) (hlight : ∀ i, t i ^ 2 ≤ 1 / (K * d)) (hd : 0 < d) (hpd : p ≤ d)
    {C ε : ℝ} (hε : 0 < ε) (hKε : 8 * C ^ 2 ≤ ε * K) {γ : ℝ} (hγ : 0 < γ) {Ncov : ℕ}
    (hcov : LtNuclearCovering p q (γ * d) γ Ncov) {m0 : ℕ} (hm0 : 0 < m0)
    (hm0p : (m0 : ℝ) ≤ (1 - ε) * p) (hbase : Real.exp 1 * γ ^ 2 * (4 * d) ≤ m0)
    (x : Fin m × Fin d → ℝ) :
    blockProb (gμ m d) (freshSet I eJ) (rowGood C eU ∩ blockSmall eU eJ (h + t) γ) x ≤
      Ncov * ENNReal.ofReal (blockRate d m0 q γ) := by
  by_cases hx : x ∈ rowGood C eU
  · obtain ⟨m', hm', E, hE, hLB⟩ := cor313_rows hd hK hε hKε hx hpd ht1 hlight
    have hmm : m0 ≤ m' := by exact_mod_cast hm0p.trans hm'
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    set W := blockW I eU t x
    have hLB' : LoewnerLB ((E * W) * (E * W)ᵀ) (1 / (4 * d)) := by
      have e : (E * W) * (E * W)ᵀ = (1 / (d : ℝ)) • (E * covT (rowsU eU x) t * Eᵀ) := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, blockW_mul_transpose ht,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [e]
      have := loewnerLB_smul (c := 1 / (d : ℝ)) (by positivity) hLB
      convert this using 1
      field_simp
    have hsub : {y : ∀ _ : freshSet I eJ, ℝ | updateFinset x (freshSet I eJ) y ∈
        rowGood C eU ∩ blockSmall eU eJ (h + t) γ} ⊆ freshCols I hJ ⁻¹'
        {G | RectNucLe (ltBlock W G + blockB eU eJ h x) (γ * d)} := by
      intro y hy
      have := hy.2
      simp only [blockSmall, Set.mem_ofPred_eq, block_eq hJ hUJ hh ht] at this
      exact this
    have hmp := freshCols_measurePreserving (m := m) (d := d) I hJ
    calc blockProb (gμ m d) (freshSet I eJ) (rowGood C eU ∩ blockSmall eU eJ (h + t) γ) x
        ≤ (Measure.pi fun i : freshSet I eJ => gμ m d i) (freshCols I hJ ⁻¹'
            {G | RectNucLe (ltBlock W G + blockB eU eJ h x) (γ * d)}) := measure_mono hsub
      _ ≤ (Measure.pi fun _ : Fin q => stdGaussianPi (Iᶜ).card)
            {G | RectNucLe (ltBlock W G + blockB eU eJ h x) (γ * d)} := by
          rw [← hmp.map_eq]
          exact Measure.le_map_apply hmp.measurable.aemeasurable _
      _ ≤ Ncov * ENNReal.ofReal (((Real.sqrt (Real.exp 1 * γ ^ 2 / ((1 / (4 * d)) * m'))) ^ m')
            ^ q) := lt_block_bound W E hE (by positivity) hLB' _ hγ hcov
      _ ≤ Ncov * ENNReal.ofReal (blockRate d m0 q γ) := by
          gcongr
          exact rate_mono hd hm0 hmm hbase
  · have hempty : {y : ∀ _ : freshSet I eJ, ℝ | updateFinset x (freshSet I eJ) y ∈
        rowGood C eU ∩ blockSmall eU eJ (h + t) γ} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, rowGood, rowsU_upd hUJ,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h' => absurd h' hx
    rw [blockProb, hempty, measure_empty]
    exact zero_le

end EllipsoidFitting.TighterWindow
