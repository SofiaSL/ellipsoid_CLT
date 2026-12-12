import roadmap.ellipsoid_clt_angular_tail
import roadmap.ellipsoid_clt_wishart_tail

/-!
# Concentration of the hybrid cavity measurements

The average of the rows remaining after a single insertion has a uniform spectral
lower bound outside an event whose probability is summable over the replacement
indices at critical scale. The true block is Wishart. The surrogate block has a
scalar trace term and a traceless Gaussian term conditional on its radii.
-/

noncomputable section

open MeasureTheory Matrix Filter Topology EllipsoidFitting.Roadmap

namespace EllipsoidFitting.CriticalCLT

/-- Translate and rescale the common-level measurement so rank-one rows become
uncentered matrices `g gᵀ`. All row differences change by the same nonzero factor. -/
def affineMeasurement {d : ℕ} (B : Mat d) : Mat d :=
  1 + Real.sqrt 2 • B

/-- A uniform spectral lower bound for the average of the remaining affine measurements.
On this event any nonzero PSD common-level witness has a positive common level and
the level-one cavity has trace bounded by 2. -/
def goodCavity {d m : ℕ} (z : Fin m → RowNoise d) (k : ℕ) : Prop :=
  (((m - 1 : ℕ) : ℝ)⁻¹ •
      (∑ i : Fin m, if i.val = k then (0 : Mat d) else affineMeasurement (hybridRows z k i))
    - (2 : ℝ)⁻¹ • (1 : Mat d)).PosSemidef

/-- Probability of failure of the spectral lower bound at one replacement index. -/
def badCavityProb (d m k : ℕ) : ℝ := ((noiseLaw d m) {z | ¬ goodCavity z k}).toReal

/-- Restoring the affine offset recovers the outer product of the sample with itself. -/
lemma affine_rankOneRow_matrix {d : ℕ} (g : Fin d → ℝ) :
    affineMeasurement (rankOneRow g) = vecMulVec g g := by
  rw [affineMeasurement, rankOneRow, smul_smul, mul_inv_cancel₀ (by positivity),
    one_smul, add_sub_cancel]

/-- The affine surrogate splits into its scalar trace measurement and scaled Gaussian angle. -/
lemma affine_oneLegRow_matrix {d : ℕ} (hd : 0 < d) (z : RowNoise d) :
    affineMeasurement (oneLegRow z) =
      (radiusSq z.1 / d) • (1 : Mat d) + (Real.sqrt 2 *
      oneLegScale d (radiusSq z.1) (radiusSq z.2.1)) • tracelessGaussian z.2.2 := by
  rw [affineMeasurement, oneLegRow, smul_add, smul_smul, ← add_assoc, traceAxis, smul_smul,
    smul_smul, traceCoordinate, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  nth_rw 1 [← one_smul ℝ (1 : Mat d)]
  rw [← add_smul]
  congr 1
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  field_simp [ne_of_gt hd', (Real.sqrt_pos.mpr hd').ne', (by positivity : Real.sqrt 2 ≠ 0)]
  rw [Real.sq_sqrt hd'.le]
  ring

private lemma qf_vecMulVec_self {d : ℕ} (g u : Fin d → ℝ) :
    qf (vecMulVec g g) u = (u ⬝ᵥ g)^2 := by
  rw [qf_eq_dot_mulVec, vecMulVec_mulVec]
  rw [op_smul_eq_smul]
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm g, sq]

private lemma zero_or_hybrid_hermitian {d m k : ℕ} (z : Fin m → RowNoise d) (i : Fin m) :
    (if i.val = k then (0 : Mat d) else affineMeasurement (hybridRows z k i)).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro a b
  by_cases he : i.val = k
  · simp [he]
  simp only [he, ite_false, star_trivial]
  unfold affineMeasurement hybridRows
  split_ifs <;> simp only [rankOneRow, oneLegRow, traceAxis, tracelessGaussian, canonicalGaussian,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    vecMulVec_apply, Matrix.transpose_apply, Matrix.of_apply, (eq_comm (a := b) (b := a))] <;> ring

/-- Unit-direction bounds on the true block and the surrogate angular block, together
with lower bounds for the surrogate radii, ensure the cavity has the required floor. -/
theorem goodCavity_of_block_bounds {d m k : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hk : k < m)
    (z : Fin m → RowNoise d)
    (htrue : ∀ u : Fin d → ℝ, Roadmap.enorm u = 1 →
      (k : ℝ) - ((m-1 : ℕ) : ℝ) / 8 ≤
        ∑ i : Fin m, if i.val < k then (u ⬝ᵥ (z i).1)^2 else 0)
    (hrad : ∀ i : Fin m, k < i.val → (7/8 : ℝ) * d ≤ radiusSq (z i).1)
    (hang : ∀ u : Fin d → ℝ, Roadmap.enorm u = 1 →
      |qf ((∑ i ∈ Finset.univ.filter (fun i : Fin m => k < i.val),
        (Real.sqrt 2 * oneLegScale d (radiusSq (z i).1) (radiusSq (z i).2.1)) •
          tracelessGaussian (z i).2.2) : Mat d) u| ≤ ((m-1 : ℕ) : ℝ) / 8) : goodCavity z k := by
  classical
  let S := Finset.univ.filter (fun i : Fin m => k < i.val)
  let H (i : Fin m) := (Real.sqrt 2 * oneLegScale d (radiusSq (z i).1) (radiusSq (z i).2.1)) •
    tracelessGaussian (z i).2.2
  let A (i : Fin m) := if i.val = k then (0 : Mat d) else affineMeasurement (hybridRows z k i)
  let n : ℝ := ((m-1 : ℕ) : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (by omega : 0 < m-1)
  change (n⁻¹ • ∑ i, A i - (2:ℝ)⁻¹ • (1 : Mat d)).PosSemidef
  apply posSemidef_of_unit_qf_nonneg
  · apply IsHermitian.sub _ (isHermitian_one.smul (k := (2:ℝ)⁻¹) (IsSelfAdjoint.all _))
    apply IsHermitian.smul (k := n⁻¹) _ (IsSelfAdjoint.all _)
    apply Matrix.IsHermitian.ext
    intro a b
    simp only [Matrix.sum_apply, star_trivial]
    exact Finset.sum_congr rfl fun i _ => (zero_or_hybrid_hermitian z i).apply a b
  intro u hu
  have hu₂ : u ⬝ᵥ u = 1 := by
    have hs := sqn_eq u
    simp only [hu, one_pow] at hs
    simpa only [dotProduct, Graph.RadialGaussianStein.sqRadius, sq] using hs
  have hS : S = Finset.Ioi (⟨k,hk⟩ : Fin m) := by ext i; simp [S, Fin.lt_def]
  have hcard : (S.card : ℝ) = n - k := by
    rw [hS, Fin.card_Ioi]
    dsimp [n]
    rw [Nat.cast_sub (by omega : k ≤ m-1)]
  have hrad' : (n-k)*(7/8) ≤ ∑ i ∈ S, radiusSq (z i).1 / d := by
    calc _ = ∑ _i ∈ S, (7/8 : ℝ) := by simp [hcard]
         _ ≤ _ := Finset.sum_le_sum fun i hi =>
           (le_div_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))).mpr
             (hrad i (by simpa [S] using hi))
  have he : ∑ i, A i =
      (∑ i : Fin m, if i.val < k then vecMulVec (z i).1 (z i).1 else 0) +
      (∑ i ∈ S, (radiusSq (z i).1 / d) • (1 : Mat d)) + ∑ i ∈ S, H i := by
    simp only [S, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy i.val k with h | h | h
    · simp [A, hybridRows, h, h.ne, h.not_gt, affine_rankOneRow_matrix]
    · simp [A, h]
    · simp [A, hybridRows, h, h.ne', h.not_gt, affine_oneLegRow_matrix hd, H]
  have ht := htrue u hu
  have ha := (abs_le.mp (hang u hu)).1
  change -(n/8) ≤ qf ((∑ i ∈ S, H i) : Mat d) u at ha
  rw [qf_eq_dot_mulVec (∑ i ∈ S, H i) u] at ha
  rw [qf_eq_dot_mulVec (n⁻¹ • ∑ i, A i - (2:ℝ)⁻¹ • (1:Mat d)) u]
  rw [he, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul, hu₂, add_mulVec, dotProduct_add,
    add_mulVec, dotProduct_add]
  have htrue' : u ⬝ᵥ ((∑ i : Fin m, if i.val < k then vecMulVec (z i).1 (z i).1 else 0) *ᵥ u)
      = ∑ i : Fin m, if i.val < k then (u ⬝ᵥ (z i).1)^2 else 0 := by
    rw [sum_mulVec, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · exact (qf_eq_dot_mulVec _ _).symm.trans (qf_vecMulVec_self _ _)
    · simp
  rw [htrue', sum_mulVec S, dotProduct_sum]
  simp only [Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hu₂, mul_one]
  have hk' : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  change (k:ℝ) - n/8 ≤ _ at ht
  have hsum := add_le_add (add_le_add ht hrad') ha
  calc
    0 ≤ n⁻¹ * (n/2) - (2:ℝ)⁻¹ := by rw [← mul_div_assoc, inv_mul_cancel₀ hn.ne']; norm_num
    _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith only [hsum, hk', hn])
      (inv_nonneg.mpr hn.le)) _

/-- Both radii below twice their mean make the clipped and actual angular blocks equal. -/
private lemma clippedBlock_eq_of_radii {d m : ℕ} (hd : 0 < d)
    (S : Finset (Fin m)) (z : Fin m → RowNoise d)
    (hR : ∀ i ∈ S, radiusSq (z i).1 ≤ 2*d ∧ radiusSq (z i).2.1 ≤ 2*d) :
    clippedAngularBlock S z = ∑ i ∈ S,
      (Real.sqrt 2 * oneLegScale d (radiusSq (z i).1) (radiusSq (z i).2.1)) •
        tracelessGaussian (z i).2.2 := by
  apply Finset.sum_congr rfl
  intro i hi
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp := hR i hi
  have h₀ : 0 ≤ radiusSq (z i).2.1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : oneLegScale d (radiusSq (z i).1) (radiusSq (z i).2.1) ≤ 2 := by
    rw [oneLegScale, div_le_iff₀ hd']
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by simpa only [sq] using mul_le_mul hp.1 hp.2 h₀ (by positivity)⟩
  rw [clippedAngularScale, min_eq_right hs]

/-- The cost of a bad cavity is uniform in the replacement location. -/
theorem badCavityProb_le {d m k : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hk : k < m) :
    badCavityProb d m k ≤
      4 * ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ)^d *
        Real.exp (-((m-1 : ℕ) : ℝ)/18432) + 3 * (m : ℝ) * Real.exp (-(d : ℝ)/512) := by
  classical
  let n := m-1
  let S := Finset.univ.filter (fun i : Fin m => k < i.val)
  let R : Set (Fin m → RowNoise d) := {z | ∃ i : Fin m, ¬(7 / 8 * (d : ℝ) ≤ radiusSq (z i).1 ∧
    radiusSq (z i).1 ≤ 2 * d ∧ radiusSq (z i).2.1 ≤ 2 * d)}
  let T : Set (Fin m → RowNoise d) := {z | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
    (∑ i : Fin m, if i.val < k then (u ⬝ᵥ (z i).1)^2 else 0) < (k:ℝ) - (n:ℝ)/8}
  let B : Set (Fin m → RowNoise d) := {z | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
    (n:ℝ)/8 < |Roadmap.qf (clippedAngularBlock S z) u|}
  have hs : {z : Fin m → RowNoise d | ¬goodCavity z k} ⊆ (T ∪ B) ∪ R := by
    intro z hz
    by_contra h
    have hR (i : Fin m) : 7 / 8 * (d : ℝ) ≤ radiusSq (z i).1 ∧
        radiusSq (z i).1 ≤ 2 * d ∧ radiusSq (z i).2.1 ≤ 2 * d := by
      by_contra hi
      exact h (Or.inr (show z ∈ R from ⟨i, hi⟩))
    apply hz
    apply goodCavity_of_block_bounds hd hm hk z
    · intro u hu
      apply le_of_not_gt
      exact fun hu' => h (Or.inl (Or.inl (show z ∈ T from ⟨u, hu, hu'⟩)))
    · exact fun i _ => (hR i).1
    · intro u hu
      rw [← clippedBlock_eq_of_radii hd S z (fun i _ => (hR i).2)]
      apply le_of_not_gt
      exact fun hu' => h (Or.inl (Or.inr (show z ∈ B from ⟨u, hu, hu'⟩)))
  have hcard : S.card ≤ n := by
    have he : S = Finset.Ioi (⟨k,hk⟩ : Fin m) := by ext i; simp [S, Fin.lt_def]
    rw [he, Fin.card_Ioi]
    exact Nat.sub_le _ _
  let c := ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ)^d
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hT : (noiseLaw d m).real T ≤ c * (2 * Real.exp (-(n:ℝ)/18432)) := by
    refine (truePrefix_lower_tail hd hm hk).trans ?_
    apply mul_le_mul_of_nonneg_left _ hc
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    change -(n:ℝ)/16384 ≤ -(n:ℝ)/18432
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB : (noiseLaw d m).real B ≤ c * (2 * Real.exp (-(n:ℝ)/18432)) :=
    clippedAngularBlock_tail hd S (by dsimp [n]; omega) hcard
  have hR : (noiseLaw d m).real R ≤ 3*(m:ℝ)*Real.exp (-(d:ℝ)/512) :=
    irregularRadii_prob_le (m := m) hd
  calc
    badCavityProb d m k ≤ (noiseLaw d m).real ((T ∪ B) ∪ R) :=
      measureReal_mono (μ := noiseLaw d m) hs (measure_ne_top _ _)
    _ ≤ (noiseLaw d m).real (T ∪ B) + (noiseLaw d m).real R := measureReal_union_le _ _
    _ ≤ ((noiseLaw d m).real T + (noiseLaw d m).real B) + (noiseLaw d m).real R :=
      add_le_add (measureReal_union_le T B) le_rfl
    _ ≤ (c * (2 * Real.exp (-(n:ℝ)/18432)) + c * (2 * Real.exp (-(n:ℝ)/18432))) +
        3 * (m:ℝ) * Real.exp (-(d:ℝ)/512) := add_le_add (add_le_add hT hB) hR
    _ = _ := by
      change _ = 4 * c * Real.exp (-(n:ℝ)/18432) + 3*(m:ℝ)*Real.exp (-(d:ℝ)/512)
      ring


/-- The sum of the spectral-floor failure probabilities vanishes at every critical offset. -/
theorem badCavity_sum_tendsto_zero {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d), badCavityProb d (m d) k) atTop (𝓝 0) := by
  let G (d : ℕ) := ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ)^d
  let E (d : ℕ) := Real.exp (-((m d-1 : ℕ) : ℝ)/18432)
  let R (d : ℕ) := Real.exp (-(d : ℝ)/512)
  have h₁ : Tendsto (fun d => (m d : ℝ) * G d * E d) atTop (𝓝 0) :=
    hm.grid_mul_exp_cavity_tendsto (by norm_num : (0:ℝ) < 18432)
  have h₂ : Tendsto (fun d => (m d : ℝ)^2 * R d) atTop (𝓝 0) :=
    hm.sq_mul_exp_dimension_tendsto (by norm_num : (0:ℝ) < 512)
  have hb : Tendsto (fun d => 4 * ((m d : ℝ) * G d * E d) + 3 * ((m d : ℝ)^2 * R d))
      atTop (𝓝 0) := by simpa using (h₁.const_mul 4).add (h₂.const_mul 3)
  refine squeeze_zero' (Eventually.of_forall fun d => Finset.sum_nonneg fun i _ =>
    ENNReal.toReal_nonneg) ?_ hb
  filter_upwards [hm.eventually_interior] with d hd
  calc
    _ ≤ ∑ _k ∈ Finset.range (m d), (4 * G d * E d + 3 * (m d : ℝ) * R d) :=
      Finset.sum_le_sum fun k hk => badCavityProb_le hd.1 hd.2.1 (Finset.mem_range.mp hk)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end EllipsoidFitting.CriticalCLT
