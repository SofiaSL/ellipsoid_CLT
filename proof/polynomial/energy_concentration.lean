import proof.seed.tracefree_lift
import graph.vertical.physical.feature_moments
import proof.polynomial.angular
import proof.endpoint
import quantitative.polynomial
import proof.seed.energy

/-! # Radial concentration of the affine-seed energy

Polar decomposition separates the angular Gram inverse from the independent
row lengths. Products of centered row fluctuations indexed by distinct
unordered row pairs are orthogonal, including the centered diagonal terms.
-/

open MeasureTheory ProbabilityTheory Filter Matrix Topology
open scoped BigOperators ENNReal Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof Quantitative

/-- Exact polar quadratic form for the Frobenius energy. -/
theorem calR_energy_polar {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (hv : ∀ a, v a ⬝ᵥ v a ≠ 0) (hG : IsUnit (gramMatrix (unitRows v)).det) :
    frobInner (calR v) (calR v) =
      radialDeviation v ⬝ᵥ ((gramMatrix (unitRows v))⁻¹ *ᵥ radialDeviation v) := by
  rw [calR_eq_angular_lift v hv, frobInner_liftMap_right, constraintMap_liftMap,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

private def fluct {d : ℕ} (x : Fin d → ℝ) : ℝ := x ⬝ᵥ x - 1

private theorem fluct_poly {d m : ℕ} (hd : 0 < d) (a : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => fluct (v a)) := by
  simpa only [fluct,H2RowNorm.fluctuation_eq_norm_sub_one hd] using
    H2RowNorm.fluctuation_isPolyFn (d := d) a

private theorem mean_fluct {d : ℕ} (hd : 0 < d) :
    ∫ x, fluct x ∂gaussianPoint d = 0 := by
  have hp : MeasurePreserving (fun v : Fin 1 → Fin d → ℝ => v 0) (gaussianSample d 1)
      (gaussianPoint d) := measurePreserving_eval _ _
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (by unfold fluct; fun_prop)]
  exact integral_rowNorm_sub_one hd 0

private theorem mean_fluct_sq {d : ℕ} (hd : 0 < d) :
    (∫ x, (fluct x)^2 ∂gaussianPoint d) = 2/(d:ℝ) := by
  have h := PhysicalReceiverMoments.integral_centeredQuadraticVariance_sq (d : NNReal)⁻¹
    (1 : Mat d) (Matrix.isSymm_one)
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have e (x : Fin d → ℝ) : GaussianProductQuadratic.centeredQuadraticVariance
      (d : NNReal)⁻¹ (1 : Mat d) x = fluct x := by
    simp [GaussianProductQuadratic.centeredQuadraticVariance, fluct, hd0]
  simp_rw [e, frobInner_one_one, NNReal.coe_inv, NNReal.coe_natCast] at h
  exact h.trans (by field_simp)

private noncomputable def pairValue {d m : ℕ} (p : Fin m × Fin m) (v : Fin m → Fin d → ℝ) : ℝ :=
  fluct (v p.1) * fluct (v p.2) - if p.1 = p.2 then 2/(d:ℝ) else 0

private theorem pairValue_poly {d m : ℕ} (hd : 0 < d) (p : Fin m × Fin m) :
    IsPolyFn (pairValue (d := d) p) :=
  ((fluct_poly hd p.1).mul (fluct_poly hd p.2)).add (IsPolyFn.const _)

private noncomputable def rowFactor {d m : ℕ} (p : Fin m × Fin m) (i : Fin m) (x : Fin d → ℝ) : ℝ :=
  if p.1 = p.2 then (if p.1 = i then (fluct x)^2-2/(d:ℝ) else 1)
  else (if p.1 = i then fluct x else 1)*(if p.2 = i then fluct x else 1)

private theorem pairValue_eq_prod {d m : ℕ} (p : Fin m × Fin m) (v : Fin m → Fin d → ℝ) :
    pairValue p v = ∏ i, rowFactor p i (v i) := by
  by_cases hp : p.1 = p.2
  · simp [pairValue, rowFactor, hp, pow_two]
  · simp only [pairValue, rowFactor, hp, ite_false, sub_zero, Finset.prod_mul_distrib]
    simp

private theorem rowFactor_at {d m : ℕ} (p : Fin m × Fin m) (i : Fin m)
    (hi : i = p.1 ∨ i = p.2) (hd : 0 < d) :
    ∫ x, rowFactor p i x ∂gaussianPoint d = 0 := by
  have hint : Integrable (fun x : Fin d → ℝ => (fluct x)^2) (gaussianPoint d) := by
    have hp : MeasurePreserving (fun v : Fin 1 → Fin d → ℝ => v 0)
        (gaussianSample d 1) (gaussianPoint d) := measurePreserving_eval _ _
    exact (hp.integrable_comp (by unfold fluct; fun_prop)).mp ((fluct_poly hd (0 : Fin 1)).pow 2).integrable
  by_cases hp : p.1 = p.2
  · have hpi : p.1 = i := by rcases hi with h|h <;> grind
    simp only [rowFactor, hp, hp.symm.trans hpi, ite_true]
    rw [integral_sub hint (integrable_const _), mean_fluct_sq hd, integral_const]
    simp
  · rcases hi with rfl|rfl <;> simpa [rowFactor, hp, Ne.symm hp] using mean_fluct hd

private theorem rowFactor_off {d m : ℕ} (p : Fin m × Fin m) (i : Fin m)
    (hi : ¬(i = p.1 ∨ i = p.2)) (x : Fin d → ℝ) : rowFactor p i x = 1 := by
  have h1 : p.1 ≠ i := fun e => hi (Or.inl e.symm)
  have h2 : p.2 ≠ i := fun e => hi (Or.inr e.symm)
  simp [rowFactor, h1, h2]

private theorem pairValue_orthogonal {d m : ℕ} (hd : 0 < d)
    (p q : Fin m × Fin m) (hne : p ≠ q) (hswap : p.swap ≠ q) :
    ∫ v, pairValue p v * pairValue q v ∂gaussianSample d m = 0 := by
  simp_rw [pairValue_eq_prod, ← Finset.prod_mul_distrib]
  rw [show gaussianSample d m = Measure.pi (fun _ : Fin m => gaussianPoint d) from rfl,
    integral_fintype_prod_eq_prod (fun i x => rowFactor p i x * rowFactor q i x)]
  have hset : ({p.1,p.2} : Set (Fin m)) ≠ {q.1,q.2} := by
    intro he
    obtain h|h := Set.pair_eq_pair_iff.mp he
    · exact hne (Prod.ext h.1 h.2)
    · exact hswap (Prod.ext h.2 h.1)
  have hx : ∃ i : Fin m, ¬ ((i = p.1 ∨ i = p.2) ↔ (i = q.1 ∨ i = q.2)) := by
    by_contra! h
    apply hset
    ext i
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h i
  obtain ⟨i, hi⟩ := hx
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases hp : i = p.1 ∨ i = p.2
  · have hq : ¬(i=q.1 ∨ i=q.2) := fun e => hi ⟨fun _=>e, fun _=>hp⟩
    simp only [rowFactor_off q i hq, mul_one]
    exact rowFactor_at p i hp hd
  · have hq : i=q.1 ∨ i=q.2 := by by_contra hn; exact hi ⟨fun h=>False.elim (hp h), fun h=>False.elim (hn h)⟩
    simp only [rowFactor_off p i hp, one_mul]
    exact rowFactor_at q i hq hd

private theorem pairValue_sq_le {d m : ℕ} (hd : 0 < d) (p : Fin m × Fin m) :
    (∫ v, (pairValue p v)^2 ∂gaussianSample d m) ≤ 8200/(d:ℝ)^2 := by
  let μ := gaussianSample d m
  let X := fun (i : Fin m) (v : Fin m → Fin d → ℝ) => fluct (v i)
  have hi (i : Fin m) : Integrable (fun v => (X i v)^4) μ := ((fluct_poly hd i).pow 4).integrable
  have hpoint (v : Fin m → Fin d → ℝ) :
      (pairValue p v)^2 ≤ (X p.1 v)^4 + (X p.2 v)^4 + 2*(2/(d:ℝ))^2 := by
    change (_ * _ - _)^2 ≤ _
    change (X p.1 v * X p.2 v - (if p.1=p.2 then 2/(d:ℝ) else 0))^2 ≤ _
    split_ifs <;> nlinarith only [sq_nonneg ((X p.1 v)^2 - (X p.2 v)^2),
      sq_nonneg (X p.1 v * X p.2 v + 2/(d:ℝ)), sq_nonneg (2/(d:ℝ)), sq_nonneg (X p.1 v * X p.2 v)]
  have hu := integral_mono ((pairValue_poly hd p).pow 2).integrable
    (((hi p.1).add (hi p.2)).add (integrable_const _)) hpoint
  simp only [Pi.add_apply] at hu
  have hi₂ : Integrable (fun v => X p.1 v^4 + X p.2 v^4) (gaussianSample d m) := (hi p.1).add (hi p.2)
  rw [integral_add hi₂ (integrable_const _),
    integral_add (hi p.1) (hi p.2), integral_const] at hu
  simp only [probReal_univ, one_smul] at hu
  have h4 (i : Fin m) : ∫ v, X i v^4 ∂μ ≤ 4096/(d:ℝ)^2 := integral_rowNorm_sub_one_four_le hd i
  have h := add_le_add_left (add_le_add (h4 p.1) (h4 p.2)) (2*(2/(d:ℝ))^2)
  exact hu.trans (h.trans_eq (by ring))

private theorem pairValue_swap {d m : ℕ} (p : Fin m × Fin m) (v : Fin m → Fin d → ℝ) :
    pairValue p.swap v = pairValue p v := by
  dsimp [pairValue, Prod.swap]
  by_cases h : p.1=p.2
  · simp [h]
  · simp [h, Ne.symm h, mul_comm]

/-- Conditional second moment of the centered quadratic form of the row
lengths for a fixed angular matrix. -/
theorem radial_quadratic_second_moment {d m : ℕ} (hd : 0 < d) (A : Mat m) (hA : A.IsSymm) :
    (∫ v, (eta v ⬝ᵥ (A *ᵥ eta v) - (2/(d:ℝ))*A.trace)^2 ∂gaussianSample d m) ≤
      16400/(d:ℝ)^2 * frobInner A A := by
  let μ := gaussianSample d m
  let w := fun (p : Fin m × Fin m) => A p.1 p.2
  let B := 8200/(d:ℝ)^2
  have e (v : Fin m → Fin d → ℝ) : eta v ⬝ᵥ (A *ᵥ eta v) - (2/(d:ℝ))*A.trace =
      ∑ p, w p * pairValue p v := by
    have hη (i : Fin m) : eta v i = fluct (v i) := by
      simp only [eta, fluct, Pi.sub_apply, Pi.one_apply, constraintMap_apply, one_mulVec]
    simp only [w, pairValue, Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [dotProduct, Matrix.mulVec, hη, Finset.mul_sum, Matrix.trace, Matrix.diag,
      ← Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [mul_comm]
      exact (Finset.mul_sum _ _ _).symm
  have hpoly (p q : Fin m × Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      w p*w q*(pairValue p v * pairValue q v)) :=
    ((pairValue_poly hd p).mul (pairValue_poly hd q)).smul _
  have hsq (v : Fin m → Fin d → ℝ) : (∑ p, w p * pairValue p v)^2 =
      ∑ p, ∑ q, w p*w q*(pairValue p v * pairValue q v) := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  have hdiag (p : Fin m × Fin m) : 0 ≤ w p^2*B := by dsimp [B]; positivity
  have hpair (p q : Fin m × Fin m) :
      w p*w q * (∫ v, pairValue p v * pairValue q v ∂μ) ≤
        (if p=q then w p^2*B else 0) + (if p.swap=q then w p^2*B else 0) := by
    have hself : w p*w p * (∫ v, pairValue p v * pairValue p v ∂μ) ≤ w p^2*B := by
      simp_rw [← sq]
      exact mul_le_mul_of_nonneg_left (pairValue_sq_le hd p) (sq_nonneg _)
    by_cases he : p=q
    · subst q
      simp only [ite_true]
      exact hself.trans (le_add_of_nonneg_right (ite_nonneg (hdiag p) le_rfl))
    · by_cases hs : p.swap=q
      · subst q
        have hw : w p.swap = w p := hA.apply p.1 p.2
        simp only [pairValue_swap, hw, ite_true, ite_false, he, zero_add]
        exact hself
      · rw [pairValue_orthogonal hd p q he hs, mul_zero, ite_eq_right he, ite_eq_right hs, zero_add]
  simp_rw [e, hsq]
  rw [integral_finsetSum _ (fun p _ => (IsPolyFn.sum Finset.univ fun q _ => hpoly p q).integrable)]
  simp_rw [integral_finsetSum _ (fun q _ => (hpoly _ q).integrable), integral_const_mul]
  calc
    _ ≤ ∑ p, ∑ q, ((if p=q then w p^2*B else 0) + (if p.swap=q then w p^2*B else 0)) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hpair p q
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Fintype.sum_prod_type, ← Finset.sum_mul, w, B, frobInner_eq_sum, ← sq]
      ring

/-- The rough Gram window and bounded row lengths control the angular
inverse uniformly. -/
theorem angular_gram_inverse_bound {d m : ℕ} (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hs : SeedWindowGood γ v)
    (hrow : ∀ i, |v i ⬝ᵥ v i - 1| ≤ 1/2) :
    IsUnit (gramMatrix (unitRows v)).det ∧ ‖(gramMatrix (unitRows v))⁻¹‖ ≤ 225 := by
  let r := fun i => v i ⬝ᵥ v i
  let D := Matrix.diagonal r
  have hr (i : Fin m) : 1/2 ≤ r i ∧ r i ≤ 3/2 := by
    have h := abs_le.mp (hrow i)
    dsimp [r]
    constructor <;> linarith
  have hr0 (i : Fin m) : r i ≠ 0 := by linarith [(hr i).1]
  have hD : IsUnit D.det := by
    rw [show D.det = ∏ i, r i by apply Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ => hr0 i)
  have hn : ‖D‖ ≤ 3/2 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hr i).1] : 0 ≤ r i)]
      exact (hr i).2
  have hfac : gramMatrix v = D * gramMatrix (unitRows v) * D := gramMatrix_eq_radial_mul_angular v hr0
  have hlb := ridge_fullGram_loewnerLB_of_traceFree_window hd.ne' v hγ hu hs.1
  have hG := MPInverse.isUnit_det_of_LoewnerLB hlb (by norm_num)
  have hnG : ‖(gramMatrix v)⁻¹‖ ≤ 100 := by
    simpa using MPInverse.norm_inverse_le_of_LoewnerLB hlb (by norm_num)
  have hdet : IsUnit (gramMatrix (unitRows v)).det := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hG
    exact hG.1.2
  have hInv : (gramMatrix (unitRows v))⁻¹ = D * (gramMatrix v)⁻¹ * D := by
    rw [hfac, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hD, one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD, mul_one]
  refine ⟨hdet, ?_⟩
  rw [hInv]
  exact (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul hn hnG (norm_nonneg _) (by norm_num))) hn (norm_nonneg _) (by norm_num)).trans_eq
    (by norm_num))

private theorem cross_bound {m : ℕ} (A : Mat m) {B E a b : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ‖A‖ ≤ B) (x y : Fin m → ℝ) (hx : x ⬝ᵥ x ≤ a^2*E)
    (hy : y ⬝ᵥ y ≤ b^2*E) : |x ⬝ᵥ (A *ᵥ y)| ≤ B*a*b*E := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (A *ᵥ y)
  have hn := CompressedLiftGram.dotProduct_mulVec_self_le_l2_opNorm A y
  have hz (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_star_self_nonneg v
  calc
    _ ≤ (x ⬝ᵥ x)*((A *ᵥ y) ⬝ᵥ (A *ᵥ y)) := by simpa only [dotProduct, pow_two] using hcs
    _ ≤ (a^2*E)*(B^2*(b^2*E)) := mul_le_mul hx
      (hn.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA _) hy (hz y) (sq_nonneg _)))
      (hz _) (by positivity)
    _ = _ := by ring

/-- On the uniform row gate the reciprocal-radial vector can be replaced by
the centered squared lengths in the angular quadratic form. -/
theorem calR_energy_sub_radial_le {d m : ℕ} (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    {γ h : ℝ} (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hs : SeedWindowGood γ v)
    (hh : 0 ≤ h) (hh1 : h ≤ 1/2) (hrow : ∀ i, |v i ⬝ᵥ v i - 1| ≤ h)
    (henergy : eta v ⬝ᵥ eta v ≤ 2*(d:ℝ)) :
    |frobInner (calR v) (calR v) - eta v ⬝ᵥ ((gramMatrix (unitRows v))⁻¹ *ᵥ eta v)| ≤
      2700*h*(d:ℝ) := by
  let A := (gramMatrix (unitRows v))⁻¹
  let x := eta v
  let y := radialDeviation v - x
  have hw := angular_gram_inverse_bound hd v hγ hu hs (fun i => (hrow i).trans hh1)
  have hn (i : Fin m) : 1/2 ≤ v i ⬝ᵥ v i := by linarith [(abs_le.mp (hrow i)).1]
  have hr (i : Fin m) : v i ⬝ᵥ v i ≠ 0 := by linarith [hn i]
  have hx (i : Fin m) : x i = v i ⬝ᵥ v i-1 := by
    simp only [x, eta, Pi.sub_apply, Pi.one_apply, constraintMap_apply, one_mulVec]
  have hy (i : Fin m) : |y i| ≤ (2*h)*|x i| := by
    have he : y i = -(x i)^2/(v i ⬝ᵥ v i) := by
      simp only [y, Pi.sub_apply, radialDeviation, hx]
      field_simp [hr i]
      ring
    have hxi : |x i| ≤ h := hx i ▸ hrow i
    rw [he, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by linarith [hn i] : 0 < v i ⬝ᵥ v i), div_le_iff₀ (by linarith [hn i])]
    calc
      _ = |x i| * |x i| := by rw [← sq, sq_abs]
      _ ≤ h*|x i| := mul_le_mul_of_nonneg_right hxi (abs_nonneg _)
      _ ≤ _ := by
        have hpos : 0 ≤ 2*h*|x i| := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left (hn i) hpos]
  have hy2 : y ⬝ᵥ y ≤ (2*h)^2*(2*(d:ℝ)) := by
    calc
      _ ≤ (2*h)^2*(x ⬝ᵥ x) := by
        rw [dotProduct, dotProduct, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        simpa only [mul_pow, sq_abs, ← sq] using pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
  have hx2 : x ⬝ᵥ x ≤ (1:ℝ)^2*(2*d) := by simpa using henergy
  have hc {a b : ℝ} := cross_bound (a:=a) (b:=b) A (by norm_num : (0:ℝ) ≤ 225) (by positivity : 0 ≤ 2*(d:ℝ))
  have hxy := hc zero_le_one (by positivity) hw.2 x y hx2 hy2
  have hyx := hc (by positivity) zero_le_one hw.2 y x hy2 hx2
  have hyy := hc (by positivity) (by positivity) hw.2 y y hy2 hy2
  have he : frobInner (calR v) (calR v) - x ⬝ᵥ (A *ᵥ x) =
      x ⬝ᵥ (A *ᵥ y) + y ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) := by
    rw [calR_energy_polar v hr hw.1]
    change radialDeviation v ⬝ᵥ (A *ᵥ radialDeviation v) - _ = _
    have he : radialDeviation v = x+y := by dsimp [y]; abel
    rw [he, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  change |frobInner (calR v) (calR v) - x ⬝ᵥ (A *ᵥ x)| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  apply (add_le_add (add_le_add hxy hyx) hyy).trans
  nlinarith only [mul_le_mul_of_nonneg_right hh1 (mul_nonneg hh (Nat.cast_nonneg (α:=ℝ) d))]

private theorem fixed_radial_quadratic_tail {d m : ℕ} (hd : 0 < d) (A : Mat m) (hA : A.IsSymm)
    {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v | t < |eta v ⬝ᵥ (A *ᵥ eta v) - (2/(d:ℝ))*A.trace|} ≤
      ENNReal.ofReal (16400/(d:ℝ)^2 * frobInner A A / t^2) := by
  let f := fun v : Fin m → Fin d → ℝ => eta v ⬝ᵥ (A *ᵥ eta v) - (2/(d:ℝ))*A.trace
  have hη (i : Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ => eta v i) := by
    simpa only [eta, Pi.sub_apply, Pi.one_apply, constraintMap_apply, one_mulVec, fluct] using fluct_poly hd i
  have hf : IsPolyFn f := by
    dsimp only [f, dotProduct, Matrix.mulVec]
    exact (IsPolyFn.sum Finset.univ (fun i _ => (hη i).mul (IsPolyFn.sum Finset.univ
      (fun j _ => (hη j).smul (A i j))))).add (IsPolyFn.const _)
  let μ := gaussianSample d m
  let S := {v : Fin m → Fin d → ℝ | t^2 ≤ (f v)^2}
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun v => sq_nonneg (f v))) (hf.pow 2).integrable (t^2)
  have hsub : {v | t < |f v|} ⊆ S := fun v hv =>
    (pow_le_pow_left₀ ht.le (le_of_lt hv) 2).trans_eq (sq_abs _)
  calc
    _ ≤ μ S := measure_mono hsub
    _ = ENNReal.ofReal (μ.real S) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sq_pos_of_pos ht)).mpr
      ((mul_comm _ _).le.trans (hm.trans (radial_quadratic_second_moment hd A hA))))

/-- Conditioning on the directions permits a random angular inverse Gram
matrix. Only its Frobenius budget enters the variance estimate. -/
theorem angular_radial_tail {d m : ℕ} (hd : 0 < d) {B t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v | frobInner (gramMatrix (unitRows v))⁻¹ (gramMatrix (unitRows v))⁻¹ ≤ B ∧
      t < |eta v ⬝ᵥ ((gramMatrix (unitRows v))⁻¹ *ᵥ eta v) -
        (2/(d:ℝ))*((gramMatrix (unitRows v))⁻¹).trace|} ≤
      ENNReal.ofReal (16400/(d:ℝ)^2 * B / t^2) := by
  let A := fun θ : Fin m → Fin d → ℝ => (gramMatrix θ)⁻¹
  let G := {θ : Fin m → Fin d → ℝ | frobInner (A θ) (A θ) ≤ B}
  let P := {p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) |
    t < |(p.2-1) ⬝ᵥ (A p.1 *ᵥ (p.2-1)) - (2/(d:ℝ))*(A p.1).trace|}
  have hentry (i j : Fin m) : Measurable fun θ => A θ i j := measurable_gramMatrix_inv_entry d m i j
  have hG : MeasurableSet G := by
    apply measurableSet_le _ measurable_const
    simp_rw [frobInner_eq_sum]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hentry i j).mul (hentry i j)
  have hP : MeasurableSet P := by
    have hx (i : Fin m) : Measurable fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) =>
        p.2 i - 1 := ((measurable_pi_apply i).comp measurable_snd).sub_const _
    have hA (i j : Fin m) : Measurable fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => A p.1 i j :=
      (hentry i j).comp measurable_fst
    apply measurableSet_lt measurable_const
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Pi.sub_apply, Pi.one_apply]
    exact ((Finset.measurable_sum _ fun i _ => (hx i).mul (Finset.measurable_sum _ fun j _ =>
      (hA i j).mul (hx j))).sub ((Finset.measurable_sum _ fun i _ => hA i i).const_mul _)).abs
  have he (v : Fin m → Fin d → ℝ) : eta v = sqNorms v - 1 := by
    funext i
    simp only [eta, sqNorms, Pi.sub_apply, constraintMap_apply, one_mulVec]
  have h := measure_le_of_indepFun_section (μ := gaussianSample d m)
    measurable_unitRows measurable_sqNorms (indepFun_unitRows_sqNorms hd) hG hP
    (c := ENNReal.ofReal (16400/(d:ℝ)^2 * B / t^2)) (fun θ hθ => by
      have hp := fixed_radial_quadratic_tail hd (A θ) (gramMatrix_isSymm θ).inv ht
      simp_rw [he] at hp
      apply hp.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hθ (by positivity)) (sq_nonneg _))))
  simp_rw [he]
  exact h

private theorem ratio_with_error {γ r : ℝ} (hu : γ ≤ 3/4) (hr : 0 ≤ r) :
    γ/(1-γ) - 16*r ≤ γ/(1-γ+r) := by
  have hden : 0 < 1-γ := by linarith
  have hd : 0 < 1-γ+r := by linarith
  have hprod : 1/16 ≤ (1-γ)*(1-γ+r) :=
    (mul_le_mul (by linarith : (1/4:ℝ) ≤ 1-γ) (by linarith : (1/4:ℝ) ≤ 1-γ+r)
      (by norm_num) hden.le).trans' (by norm_num)
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  have he : γ/(1-γ) - γ/(1-γ+r) = γ*r/((1-γ)*(1-γ+r)) := by field_simp; ring
  rw [he, div_le_iff₀ (mul_pos hden hd)]
  calc
    _ ≤ 1*r := mul_le_mul_of_nonneg_right (hu.trans (by norm_num)) hr
    _ = 16*r*(1/16) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

/-- The energy lower bound follows from the angular inverse trace event at
the prescribed rate. The radial probability is independent of that event. -/
theorem polynomial_energy_of_angular_trace {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (H : AdmissibleFamily ε a m γ)
    (ht : Tendsto (fun d => gaussianSample d (m d) {v | ¬ (m d : ℝ)/(1-γ d+(d:ℝ)^(-1/16:ℝ)) ≤
      ((gramMatrix (unitRows v))⁻¹).trace}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬ (d:ℝ)*(γ d/(1-γ d)-2717*(d:ℝ)^(-1/16:ℝ)) ≤
      frobInner (calR v) (calR v)}) atTop (𝓝 0) := by
  let b := fun d : ℕ => ENNReal.ofReal ((10^10:ℝ)/(d:ℝ))
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have hlim := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul (10^10 : ℝ)
    simpa only [b, div_eq_mul_inv, mul_zero, ENNReal.ofReal_zero,Function.comp_def,Pi.inv_apply] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 15/32)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply failure_tendsto_zero_of_le_add ht
    (show Tendsto (fun d => b d+(b d+(b d+b d))) atTop (𝓝 0) by simpa using hb0.add (hb0.add (hb0.add hb0)))
  filter_upwards [H.calibrated, H.aspect_range, seed_window_good_failure H,
      eventually_rowNorm_gate_failure_le, scaffold_eta_energy_failure_le,
      hsmall.eventually_le_const (by norm_num : (0:ℝ) < 1/2), eventually_ge_atTop (1:ℕ)]
    with d hcal hasp hs hrow henergy hh1 hd
  let z := γ d
  let n := m d
  let μ := gaussianSample d n
  let r := (d:ℝ)^(-1/16:ℝ)
  let h := (d:ℝ)^(-15/32:ℝ)
  let t := Real.sqrt (d:ℝ)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := by linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hhalf : h ≤ 1/2 := by simpa only [Function.comp_apply, ← neg_div, h] using hh1
  have he : 2*((n:ℝ)/(d:ℝ)^2) = z := by dsimp [z,n]; rw [hcal]; unfold aspect; ring
  have hz : 0 ≤ z := by dsimp [z]; linarith only [hasp.1]
  have hn : (n:ℝ) ≤ (d:ℝ)^2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hdpos)).mp
      (show (n:ℝ)/(d:ℝ)^2 ≤ 1 by linarith [hasp.2])
    linarith
  have hratio : (2/(d:ℝ))*(n:ℝ) = (d:ℝ)*z := by rw [← he]; field_simp
  have hhr : h ≤ r := Real.rpow_le_rpow_of_exponent_le hdR (by norm_num)
  have htR : t ≤ (d:ℝ)*r := by
    rw [show (d:ℝ)*r = (d:ℝ)^(1+(-1/16):ℝ) by rw [Real.rpow_add hdpos, Real.rpow_one]]
    rw [show t = (d:ℝ)^(1/2:ℝ) by exact Real.sqrt_eq_rpow _]
    exact Real.rpow_le_rpow_of_exponent_le hdR (by norm_num)
  have htrace (v : Fin n → Fin d → ℝ) (hv : (n:ℝ)/(1-z+r) ≤ ((gramMatrix (unitRows v))⁻¹).trace) :
      (d:ℝ)*(z/(1-z)-16*r) ≤ (2/(d:ℝ))*((gramMatrix (unitRows v))⁻¹).trace := by
    calc
      _ ≤ (d:ℝ)*(z/(1-z+r)) := mul_le_mul_of_nonneg_left (ratio_with_error hasp.2 hr) hdpos.le
      _ = (2/(d:ℝ))*((n:ℝ)/(1-z+r)) := by rw [← mul_div_assoc, ← hratio]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
  let T := {v : Fin n → Fin d → ℝ | ¬ (n:ℝ)/(1-z+r) ≤ ((gramMatrix (unitRows v))⁻¹).trace}
  let S := {v : Fin n → Fin d → ℝ | ¬ SeedWindowGood z v}
  let R := {v : Fin n → Fin d → ℝ | ∃ i, h < |v i ⬝ᵥ v i - 1|}
  let E := {v : Fin n → Fin d → ℝ | 2*(d:ℝ) < eta v ⬝ᵥ eta v}
  let A := fun v : Fin n → Fin d → ℝ => (gramMatrix (unitRows v))⁻¹
  let Q := {v : Fin n → Fin d → ℝ | frobInner (A v) (A v) ≤ (n:ℝ)*225^2 ∧
    t < |eta v ⬝ᵥ (A v *ᵥ eta v) - (2/(d:ℝ))*(A v).trace|}
  have hq : μ Q ≤ b d := by
    apply (angular_radial_tail (m:=n) (show 0< d by omega) (B := (n:ℝ)*225^2)
      (show 0< t from Real.sqrt_pos.mpr hdpos)).trans (ENNReal.ofReal_le_ofReal ?_)
    change 16400 / (d:ℝ)^2 * ((n:ℝ)*225^2) / (Real.sqrt (d:ℝ))^2 ≤ (10^10:ℝ)/(d:ℝ)
    rw [Real.sq_sqrt hdpos.le]
    apply div_le_div_of_nonneg_right _ hdpos.le
    calc
      _ ≤ 16400 / (d:ℝ)^2 * ((d:ℝ)^2*225^2) := by gcongr
      _ ≤ _ := by field_simp; norm_num
  have hs0 : smallFailure d ≤ b d := by
    apply ENNReal.ofReal_le_ofReal
    change (d:ℝ)^(-2:ℝ) ≤ (10^10:ℝ)/d
    rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg hdpos.le, Real.rpow_ofNat]
    calc
      _ ≤ ((d:ℝ)^1)⁻¹ := inv_anti₀ (pow_pos hdpos _) (pow_le_pow_right₀ hdR (by norm_num))
      _ ≤ _ := by rw [pow_one, ← one_div]; gcongr; norm_num
  have hs' : μ S ≤ b d := (hs.trans (mul_le_of_le_one_left zero_le (by norm_num))).trans hs0
  have hr' : μ R ≤ b d := ((hrow n (by exact_mod_cast hn)).trans
    (mul_le_of_le_one_left zero_le (by norm_num))).trans hs0
  have he' : μ E ≤ b d := (henergy n z he hz hasp.2).trans (ENNReal.ofReal_le_ofReal (by
    field_simp
    linarith))
  have hsub : {v : Fin n → Fin d → ℝ | ¬ (d:ℝ)*(z/(1-z)-2717*r) ≤ frobInner (calR v) (calR v)}
      ⊆ T ∪ (S ∪ (R ∪ (E ∪ Q))) := by
    intro v hv
    by_contra hn'
    simp only [Set.mem_union, not_or] at hn'
    obtain ⟨ht,hsg,hw,hg,hq'⟩ := hn'
    have hsg : SeedWindowGood z v := not_not.mp hsg
    have hw : ∀ i, |v i ⬝ᵥ v i-1| ≤ h := fun i => le_of_not_gt (fun hh => hw ⟨i,hh⟩)
    have hbd := angular_gram_inverse_bound (show 0< d by omega) v hasp.1 hasp.2 hsg
      (fun i => (hw i).trans hhalf)
    have hnorm : frobInner (A v) (A v) ≤ (n:ℝ)*225^2 :=
      (CompressedLiftGram.frobInner_self_le_dim_mul_opNorm_sq _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd.2 _) (Nat.cast_nonneg _))
    have hqr : |eta v ⬝ᵥ (A v *ᵥ eta v) - 2/(d:ℝ)*(A v).trace| ≤ t :=
      le_of_not_gt (fun hh => hq' ⟨hnorm, hh⟩)
    have herr := calR_energy_sub_radial_le (show 0< d by omega) v hasp.1 hasp.2 hsg hh hhalf hw (le_of_not_gt hg)
    apply hv
    have ha := (abs_le.mp hqr).1
    have hb := (abs_le.mp herr).1
    change - (2700*h*d) ≤ frobInner (calR v) (calR v) - eta v ⬝ᵥ (A v *ᵥ eta v) at hb
    have htt := htrace v (not_not.mp ht)
    change _ ≤ (2/(d:ℝ))*(A v).trace at htt
    nlinarith only [htt, ha, hb, htR, mul_le_mul_of_nonneg_right hhr hdpos.le]
  calc
    _ ≤ μ (T ∪ (S ∪ (R ∪ (E ∪ Q)))) := measure_mono hsub
    _ ≤ μ T + (μ S + (μ R + (μ E + μ Q))) :=
      (measure_union_le _ _).trans (add_le_add_right ((measure_union_le _ _).trans
        (add_le_add_right ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)) _)) _)
    _ ≤ _ := add_le_add le_rfl (add_le_add hs' (add_le_add hr' (add_le_add he' hq)))

end EllipsoidFitting.Graph.RemainingScaffold
