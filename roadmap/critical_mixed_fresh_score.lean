import roadmap.critical_horizontal_pair
import graph.polynomial.horizontal.fourier_contraction
import graph.polynomial.vertical.column_quadratic_score
import graph.vertical.gaussian.pair_collision_probability
import roadmap.critical_fresh_diagonal
import roadmap.critical_chain_orthogonality

/-!
# Critical mixed fresh score

This module collects the following parts, each in its own section:

- `critical_horizontal_column_energy`: Energy of a horizontal row fluctuation under a single column refresh
- `critical_horizontal_opposite_row`: A fixed opposite row in the two-column collision remainder
- `critical_horizontal_pair_probability`: Probability bounds for the bilinear part of horizontal collisions
- `critical_mixed_fresh_score`: The signed mixed score on a fresh Gaussian column
-/

/-! ## `critical_horizontal_column_energy` -/

section

/-! # Energy of a horizontal row fluctuation under a single column refresh

Subtracting the Gaussian average over one physical column selects exactly the
Hermite coefficients that use that column. At the level of a complete word,
the placement bound charges its circle count for that pin. -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.HorizontalPair
open EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof Quantitative
  Graph.HorizontalJoin.ColumnCollision Graph.PhysicalColumnLeverage Graph.GaussianLinearHilbertMoment
  Graph.BipartiteShape Graph.HorizontalPins

variable {d m : ℕ}
private abbrev Smpl (d m : ℕ) := Fin m → Fin d → ℝ

/-- Integrating over one physical column with the remaining sample held fixed. -/
noncomputable def columnMean (F : Smpl d m → ℝ) (v : Smpl d m) (j : Fin d) :=
  ∫z, F (PhysicalColumnLeverage.restoreColumn v j z) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹

theorem poly_fiber_integrable {F : Smpl d m → ℝ} (hF : IsPolyFn F) (v : Smpl d m) (j : Fin d) :
    Integrable (fun z => F (PhysicalColumnLeverage.restoreColumn v j z)) (iidGaussian (Fin m) (d:ℝ≥0)⁻¹) := by
  obtain ⟨P,hP⟩ := hF
  let g := fun p : Fin m × Fin d => if p.2=j then MvPolynomial.X p.1 else MvPolynomial.C (v p.1 p.2)
  apply (integrable_iid_polynomial_eval _ (MvPolynomial.bind₁ g P)).congr
  filter_upwards [] with z
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) z (MvPolynomial.bind₁ g P) = _
  rw [MvPolynomial.eval₂Hom_bind₁,hP]
  have hg (p : Fin m × Fin d) : MvPolynomial.eval z (g p) = PhysicalColumnLeverage.restoreColumn v j z p.1 p.2 := by
    by_cases h : p.2=j <;> simp [g,PhysicalColumnLeverage.restoreColumn,h]
  exact congrArg (fun h : Fin m × Fin d → ℝ => MvPolynomial.eval h P) (funext hg)

/-- The Hermite array has positive degree in the indicated physical column. -/
def hits (j : Fin d) (F : FourierIndex d m) := ∃ r, F r j ≠ 0

private theorem mean_hermite (v : Smpl d m) (j : Fin d) (F : FourierIndex d m) :
    columnMean (coordinateHermite F) v j = if hits j F then 0 else coordinateHermite F v := by
  let U := ∏ r : Fin m, ∏ k ∈ Finset.univ.erase j, (sampleHermite d (F r k)).eval (v r k)
  have he (z : Fin m → ℝ) : coordinateHermite F (PhysicalColumnLeverage.restoreColumn v j z) =
      U * ∏ r : Fin m, (sampleHermite d (F r j)).eval (z r) := by
    unfold coordinateHermite U
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r _
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    congr 1
    · exact Finset.prod_congr rfl (fun k hk => by simp [PhysicalColumnLeverage.restoreColumn,(Finset.mem_erase.mp hk).1])
    · simp [PhysicalColumnLeverage.restoreColumn]
  by_cases h : hits j F
  · rw [ite_eq_left h]
    obtain ⟨r,hr⟩ := h
    unfold columnMean
    simp_rw [he,integral_const_mul]
    change U*(∫ z, _ ∂Measure.pi (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 (d:ℝ≥0)⁻¹))=0
    rw [integral_fintype_prod_eq_prod (fun a (z : ℝ) => (sampleHermite d (F a j)).eval z)]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    simpa [hr] using sampleHermite_orthogonal d (F r j) (0 : Fin 3)
  · rw [ite_eq_right h]
    have hh r : F r j = 0 := by by_contra hn; exact h ⟨r,hn⟩
    have heq (z : Fin m → ℝ) : coordinateHermite F (PhysicalColumnLeverage.restoreColumn v j z) = coordinateHermite F v := by
      apply Finset.prod_congr rfl
      intro a _
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k=j <;> simp [PhysicalColumnLeverage.restoreColumn,hk,hh]
    simp [columnMean,heq]

private theorem project_fourier (v : Smpl d m) (j : Fin d) (f : FourierIndex d m → ℝ) :
    columnFourierSum f v - columnMean (columnFourierSum f) v j =
      columnFourierSum (fun F => if hits j F then f F else 0) v := by
  have hi F := (poly_fiber_integrable (coordinateHermite_isPolyFn F) v j).const_mul (f F)
  change (∑ F, f F * coordinateHermite F v) - (∫ z, ∑ F, f F * coordinateHermite F (PhysicalColumnLeverage.restoreColumn v j z) ∂_) = _
  rw [integral_finsetSum _ (fun F _ => hi F),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro F _
  rw [integral_const_mul]
  change _ - f F * columnMean (coordinateHermite F) v j = _
  rw [mean_hermite]
  by_cases h : hits j F <;> simp [h]

/-- On the actual sample, the variance of the fluctuation about the fresh-column
mean is exactly the Fourier energy on arrays meeting that physical column. -/
theorem projected_energy (j : Fin d) (f : FourierIndex d m → ℝ) :
    (∫ v, (columnFourierSum f v - columnMean (columnFourierSum f) v j)^2 ∂gaussianSample d m) =
      ∑ F ∈ Finset.univ.filter (hits j), (f F)^2 * fourierWeight F := by
  simp_rw [project_fourier]
  rw [columnFourierSum_sq,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : hits j F <;> simp [h]

open private finite_fourier_sum from graph.polynomial.vertical.column_quadratic_score
open private pinnedEnergy_expand from graph.polynomial.horizontal.fourier_contraction
open private Word frame parts cost from graph.polynomial.terminal_chain
open private weight from roadmap.critical_horizontal_pair

private theorem shape_expansion (τ : BipartiteShape) (ht : ∀ a b, τ.index a b ≤ 2)
    (i k : Fin d) (v : Smpl d m) :
    columnFourierSum (τ.matrixFourier ht i k) v = τ.matrix v i k := by
  rw [finite_fourier_sum]
  have he : Finsupp.equivFunOnFinite.symm (fun F => τ.matrixFourier (m:=m) ht i k F) = τ.matrixFourier ht i k := by
    ext F; rfl
  rw [he]
  exact τ.fourierEval_matrixFourier ht v i k

private theorem word_fourier_expansion (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s)
    (i k : Fin d) (v : Smpl d m) :
    horizontalRecurrenceLevel f s v i k = columnFourierSum
      (fun F => ∑ w : Word f s, weight w *
        (frame w).toShape.matrixFourier (TerminalChain.word_fourier_geometry hs w).1 i k F) v := by
  have hword (w : Word f s) : columnFourierSum
      ((frame w).toShape.matrixFourier (TerminalChain.word_fourier_geometry hs w).1 i k) v =
        (frame w).toShape.matrix v i k := by
    exact shape_expansion _ _ _ _ _
  simp only [horizontalRecurrenceLevel_pos f hs,properHorizontalChain,map_sum,evaluateFramed,
    Finsupp.linearCombination_single,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  unfold columnFourierSum
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [mul_assoc,←Finset.mul_sum]
  exact congrArg (weight w * ·) (hword w).symm

/-- The full expected squared Frobenius loss on refreshing one physical column
is the signed covariance of each word weighted by its exact circle count. -/
theorem level_column_energy (hd : 0< d) (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s) (j : Fin d) :
    (∑ i : Fin d, ∑ k : Fin d, ∫ v : Smpl d m,
      (horizontalRecurrenceLevel f s v i k -
        columnMean (fun z => horizontalRecurrenceLevel f s z i k) v j)^2 ∂gaussianSample d m) =
      ∑ w : Word f s, ((2*cost w+1:ℕ):ℝ)*∑ u : Word f s, weight w * weight u *
        covarianceKernel (frame w).toShape (frame u).toShape d m := by
  let P : Fin 0 ↪ Fin m := ⟨Fin.elim0,fun x => x.elim0⟩
  let Q : Fin 1 ↪ Fin d := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim ..⟩
  let H := fun w : Word f s => (frame w).toShape
  let h : ∀ w a b, (H w).index a b ≤ 2 := fun w => (TerminalChain.word_fourier_geometry hs w).1
  have hpin (F : FourierIndex d m) : UsesPins P Q F ↔ hits j F := by simp [UsesPins,P,Q,hits]; rfl
  have henergy : (∑ i : Fin d, ∑ k : Fin d, ∫ v : Smpl d m,
      (horizontalRecurrenceLevel f s v i k -
        columnMean (fun z => horizontalRecurrenceLevel f s z i k) v j)^2 ∂gaussianSample d m) =
      pinnedEnergy P Q H h weight := by
    simp_rw [word_fourier_expansion f hs,projected_energy]
    simp only [pinnedEnergy,hpin,H]
  rw [henergy,pinnedEnergy_expand P Q H h weight]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hg (a : Word f s) := TerminalChain.word_fourier_geometry hs a
  have hcross := pinned_matrix_cross P Q (H w) (H u) (h w) (h u)
    (hg w).2.1 (hg w).2.2.1 (hg u).2.1 (hg u).2.2.1
  have hc : (H w).circles = 2*cost w+1 := (hg w).2.2.2.2
  simp only [Nat.descFactorial_zero,Nat.descFactorial_one,one_mul,hc] at hcross
  unfold covarianceKernel
  dsimp only [H] at hcross
  have hd' : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd']
  dsimp only [H]
  linear_combination (weight w*weight u)*hcross

private theorem leading_row {γ : ℝ} (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1=0)
    (t : (retained c L D S).support) :
    let f := retained c L D S
    ∑ u : f.support, f t.val * f u.val * Cactus.leadingCovariance γ t.val u.val =
      γ^t.val.cost*(f t.val)^2 := by
  intro f
  have hp := retained_support_proper c L D S hc
  have he {u : DerivationTree} (hu : Cactus.Proper u)
      (e : Iso (Cactus.encode t.val).toShape (Cactus.encode u).toShape) :
      f t.val = f u := Cactus.retainedCoefficient_eq_of_iso (hp _ t.property) hu e c L D S
  have hclosed : ∀ u, Cactus.Proper u → Nonempty (Iso (Cactus.encode t.val).toShape (Cactus.encode u).toShape) → u ∈ f.support := by
    rintro u hu ⟨e⟩
    exact Finsupp.mem_support_iff.mpr ((he hu e) ▸ Finsupp.mem_support_iff.mp t.property)
  calc
    _ = ∑ u : f.support, (f t.val)^2 * Cactus.leadingCovariance γ t.val u.val := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : Nonempty (Iso (Cactus.encode t.val).toShape (Cactus.encode u.val).toShape)
      · rw [←he (hp _ u.property) h.some,pow_two]
      · have hz := Fintype.card_eq_zero_iff.mpr (show IsEmpty (Iso (Cactus.encode t.val).toShape
            (Cactus.encode u.val).toShape) from ⟨fun e => h ⟨e⟩⟩)
        simp [Cactus.leadingCovariance,hz]
    _ = _ := by rw [←Finset.mul_sum,Finset.sum_coe_sort,Cactus.leadingCovariance_row_eq γ t.val f.support hp hclosed,mul_comm]

private theorem one_word_row (hd : 0< d) (hm : 0 < m) {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1=0) (w : Word (retained c L D S) 1) :
    let f := retained c L D S
    (∑ u : Word f 1, weight w*weight u*covarianceKernel (frame w).toShape (frame u).toShape d m) =
      (∏ i, γ^(w i).val.cost*(f (w i).val)^2)*finiteLabelFactor d m (2*cost w+1) (cost w) := by
  intro f
  have hframe (u : Word f 1) : frame u = Cactus.encode (u 0).val := by
    simp [frame,parts,List.ofFn_succ,FramedShape.chain]
  let t := w 0
  have hE : (∑ u : Word f 1, weight w*weight u*covarianceKernel (frame w).toShape (frame u).toShape d m) =
      ∑ u : f.support, f t.val*f u.val*Cactus.leadingCovariance γ t.val u.val*
        finiteLabelFactor d m (2*t.val.cost+1) t.val.cost := by
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) f.support)
    intro u
    rw [hframe,hframe,Cactus.covarianceKernel_encode_eq_leading_mul_finiteLabelFactor _ _ hd hm hcal]
    simp [t,f,weight,Equiv.funUnique,Equiv.piUnique,mul_assoc]
  rw [hE,←Finset.sum_mul,leading_row c L D S hc t]
  simp [t,cost,f]

private theorem word_linear_cost {α : Type*} [Fintype α] (s : ℕ) (q k : α → ℝ)
    (hq : ∀ t, 0≤ q t) (hk : ∀ t, 0≤ k t) (hm : ∑ t, q t ≤ 1) :
    ∑ w : Fin s → α, (∏ i, q (w i))*(∑ i, k (w i)) ≤ (s:ℝ)*∑ t, q t*k t := by
  have hM : 0≤∑ t, q t*k t := Finset.sum_nonneg (fun t _ => mul_nonneg (hq _) (hk _))
  have hslot (i : Fin s) : ∑ w : Fin s → α, (∏ l, q (w l))*k (w i) ≤ ∑ t, q t*k t := by
    let G := fun (l : Fin s) t => q t * (if l=i then k t else 1)
    have he (w : Fin s → α) : ∏ l, G l (w l) = (∏ l, q (w l))*k (w i) := by
      simp only [G,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
    simp_rw [←he]
    rw [←Fintype.prod_sum,←Finset.mul_prod_erase Finset.univ (fun l => ∑ t, G l t) (Finset.mem_univ i)]
    simp only [G,ite_true]
    apply mul_le_of_le_one_right hM
    apply Finset.prod_le_one₀
    · intro l _
      exact Finset.sum_nonneg (fun t _ => mul_nonneg (hq _) (by split <;> first | exact hk _ | norm_num))
    · intro l hl
      simpa only [ite_eq_right (Finset.ne_of_mem_erase hl),mul_one] using hm
  calc
    _ = ∑ i : Fin s, ∑ w : Fin s → α, (∏ l, q (w l))*k (w i) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ _ := (Finset.sum_le_sum (fun i _ => hslot i)).trans_eq (by simp)

/-- One column refresh costs at most one plus twice the word length times the
first retained child cost moment, uniformly in all size cutoffs. -/
theorem retained_column_energy_le (hd : 0< d) (hm : 0 < m) {s : ℕ} (hs : 0< s) (j : Fin d)
    {γ : ℝ} (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (c : ℕ → ℝ) (L D S : ℕ)
    (hc : c 1=0) (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    (∑ i : Fin d, ∑ k : Fin d, ∫ v : Smpl d m, (horizontalRecurrenceLevel f s v i k -
      columnMean (fun z => horizontalRecurrenceLevel f s z i k) v j)^2 ∂gaussianSample d m) ≤
      1+2*(s:ℝ)*∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ) := by
  intro f
  let q := fun t : f.support => γ^t.val.cost * (f t.val)^2
  let k := fun t : f.support => (t.val.cost:ℝ)
  have hq t : 0≤ q t := by dsimp [q]; positivity
  have hmass : ∑ t, q t ≤ 1 := by
    rw [retained_leadingVariance_eq c L D S hc γ] at hV
    exact (Finset.sum_coe_sort f.support _).le.trans hV
  have hE (w : Word f s) : (∑ u : Word f s, weight w*weight u*covarianceKernel (frame w).toShape (frame u).toShape d m) =
      (∏ i, q (w i))*finiteLabelFactor d m (2*cost w+1) (cost w) := by
    by_cases h : s=1
    · subst s; exact one_word_row hd hm hcal c L D S hc w
    · exact ChainEnergy.retained_word_covariance_row hd hm (by omega) hcal c L D S hc w
  let U := fun w : Word f s => ∏ i, q (w i)
  have hU : ∑ w, U w ≤ 1 := by
    simpa only [U,←Fintype.sum_pow] using (pow_le_one₀ (Finset.sum_nonneg fun t _ => hq t) hmass : (∑ t,q t)^s ≤ 1)
  have hK := word_linear_cost s q k hq (fun _ => Nat.cast_nonneg _) hmass
  change (∑ w, U w*(∑ i, k (w i))) ≤ _ at hK
  have hM : ∑ t, q t*k t = ∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ) := Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ))
  rw [level_column_energy hd f hs j]
  calc
    _ ≤ ∑ w : Word f s, (U w + 2*(U w*(∑ i, k (w i)))) := by
      apply Finset.sum_le_sum
      intro w _
      rw [hE]
      have hF : finiteLabelFactor d m (2*cost w+1) (cost w) ≤ 1 := by
        have h := (finiteLabelFactor_deficit_le hd hm (2*cost w+1) (cost w)).1
        linarith
      have hprod : 0≤ U w := Finset.prod_nonneg (fun i _ => hq _)
      apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hprod hF) (Nat.cast_nonneg _)).trans
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,k,cost,Nat.cast_sum]
      ring_nf
      exact le_rfl
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      rw [hM] at hK
      linarith only [hU,hK]

end EllipsoidFitting.Roadmap.HorizontalPair

end

/-! ## `critical_horizontal_opposite_row` -/

section

/-! # A fixed opposite row in the two-column collision remainder

The rows away from the refreshed column have the same expected fluctuation
energy under permutations fixing that column. Each receives at most a
(1/(d-1)) share of the total loss. -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.HorizontalPair
open EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof Quantitative
  Graph.HorizontalJoin.ColumnCollision Graph.PhysicalColumnLeverage Graph.GaussianLinearHilbertMoment
open EllipsoidFitting.Roadmap.HorizontalPair (poly_fiber_integrable)
open private refresh_comm from roadmap.critical_horizontal_pair

variable {d m : ℕ}
private abbrev Smpl_critical_horizontal_opposite_row (d m : ℕ) := Fin m → Fin d → ℝ

private theorem refresh_self (v : Smpl_critical_horizontal_opposite_row d m) (i : Fin d) :
    PhysicalColumnLeverage.restoreColumn v i (fun r => v r i) = v := by
  funext r k
  by_cases h : k=i <;> simp [PhysicalColumnLeverage.restoreColumn,h]

/-- The mean row used in the bilinear collision kernel is precisely the
conditional mean of the original row after the other endpoint is refreshed. -/
theorem meanRow_apply (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s)
    (v : Smpl_critical_horizontal_opposite_row d m) {i j : Fin d} (hij : i≠j) (k : Fin d) :
    (meanRow f s v i j *ᵥ fun r => v r i) k =
      columnMean (fun z => horizontalRecurrenceLevel f s z i k) v j := by
  let x := fun r => v r i
  have he (z : Fin m → ℝ) : horizontalRecurrenceLevel f s (PhysicalColumnLeverage.restoreColumn v j z) i =
      rowCoefficients f s (PhysicalColumnLeverage.restoreColumn v j z) i *ᵥ x := by
    have h := level_row_refresh hs f (PhysicalColumnLeverage.restoreColumn v j z) i x
    rw [←refresh_comm v hij,refresh_self] at h
    exact h
  have hi (a : Fin m) : Integrable (fun z => rowCoefficients f s (PhysicalColumnLeverage.restoreColumn v j z) i k a)
      (iidGaussian (Fin m) (d:ℝ≥0)⁻¹) := by
    simp only [rowCoefficients,←refresh_comm v hij]
    exact poly_fiber_integrable (horizontalRecurrenceLevel_isPolyFn f s i k) _ _
  unfold columnMean
  simp only [he,Matrix.mulVec,dotProduct,meanRow]
  rw [integral_finsetSum _ (fun a _ => (hi a).mul_const (x a))]
  simp only [integral_mul_const,x]

/-- The actual row fluctuation entering the opposite-endpoint collision terms. -/
noncomputable def rowFluctuation (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Smpl_critical_horizontal_opposite_row d m) (i j : Fin d) :=
  horizontalRecurrenceLevel f s v i - meanRow f s v i j *ᵥ (fun r => v r i)

private noncomputable def delta (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Smpl_critical_horizontal_opposite_row d m) (j i k : Fin d) :=
  horizontalRecurrenceLevel f s v i k - columnMean (fun z => horizontalRecurrenceLevel f s z i k) v j

private theorem delta_permute (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s)
    (π : Equiv.Perm (Fin d)) (v : Smpl_critical_horizontal_opposite_row d m) (j i k : Fin d) :
    delta f s (fun r l => v r (π l)) j i k = delta f s v (π j) (π i) (π k) := by
  have hl (u : Smpl_critical_horizontal_opposite_row d m) : horizontalRecurrenceLevel f s (fun r l => u r (π l)) i k =
      horizontalRecurrenceLevel f s u (π i) (π k) := by
    simp only [horizontalRecurrenceLevel_pos f hs,properHorizontalChain,map_sum,evaluateFramed,
      Finsupp.linearCombination_single,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      BipartiteShape.matrix_coordinate_permutation]
  apply congrArg₂ (· - ·) (hl v)
  unfold columnMean
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : PhysicalColumnLeverage.restoreColumn (fun r l => v r (π l)) j z = fun r l => PhysicalColumnLeverage.restoreColumn v (π j) z r (π l) := by
    funext r k
    simp only [PhysicalColumnLeverage.restoreColumn,π.injective.eq_iff]
  rw [hz]
  exact hl (PhysicalColumnLeverage.restoreColumn v (π j) z)

private theorem delta_measurable (f : DerivationTree →₀ ℝ) (s : ℕ) (j i k : Fin d) :
    Measurable (fun v : Smpl_critical_horizontal_opposite_row d m => delta f s v j i k) := by
  apply (horizontalRecurrenceLevel_isPolyFn f s i k).continuous.measurable.sub
  unfold columnMean
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  apply (horizontalRecurrenceLevel_isPolyFn f s i k).continuous.measurable.comp
  apply Measurable.of_eval_matrix
  intro r l
  by_cases h : l=j <;> (simp [PhysicalColumnLeverage.restoreColumn,h]; try fun_prop)

private theorem exchange (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s)
    (j i a : Fin d) (hij : i≠j) (haj : a≠j) :
    (∑ k, ∫v : Smpl_critical_horizontal_opposite_row d m, (delta f s v j i k)^2 ∂gaussianSample d m) =
      ∑ k, ∫v : Smpl_critical_horizontal_opposite_row d m, (delta f s v j a k)^2 ∂gaussianSample d m := by
  let π := Equiv.swap i a
  have hπ : π j = j := Equiv.swap_apply_of_ne_of_ne hij.symm haj.symm
  have hi : π i = a := Equiv.swap_apply_left _ _
  have hμ := measurePreserving_permuteSample d m π
  apply Fintype.sum_equiv π
  intro k
  have hmap := integral_map (μ:=gaussianSample d m) hμ.measurable.aemeasurable
    ((delta_measurable (m:=m) f s j i k).pow_const 2).aestronglyMeasurable
  rw [hμ.map_eq] at hmap
  simpa only [delta_permute f hs,hπ,hi] using hmap

/-- Every specified opposite row loses squared Euclidean energy of order
(s/d), with a constant given by the actual first retained child cost moment. -/
theorem opposite_row_energy (hd : 0< d) (hm : 0 < m) {s : ℕ} (hs : 0< s) {i j : Fin d}
    (hij : i≠j) {γ : ℝ} (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1=0) (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    ((d:ℝ)-1)*(∑ k, ∫v : Smpl_critical_horizontal_opposite_row d m, (rowFluctuation f s v i j k)^2 ∂gaussianSample d m) ≤
      1+2*(s:ℝ)*∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ) := by
  intro f
  let E := fun a => ∑ k, ∫v : Smpl_critical_horizontal_opposite_row d m, (delta f s v j a k)^2 ∂gaussianSample d m
  have he (v : Smpl_critical_horizontal_opposite_row d m) (k : Fin d) : rowFluctuation f s v i j k = delta f s v j i k := by
    simp only [rowFluctuation,Pi.sub_apply,meanRow_apply f hs v hij,delta]
  simp_rw [he]
  change ((d:ℝ)-1)*E i ≤ _
  calc
    _ = ∑ _a ∈ Finset.univ.erase j, E i := by
      simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
        Fintype.card_fin,Nat.cast_sub hd,Nat.cast_one,nsmul_eq_mul]
    _ = ∑ a ∈ Finset.univ.erase j, E a := Finset.sum_congr rfl fun a ha =>
      exchange f hs j i a hij (Finset.ne_of_mem_erase ha)
    _ ≤ ∑ a, E a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ =>
      Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)))
    _ ≤ _ := retained_column_energy_le hd hm hs j hg hcal c L D S hc hV

end EllipsoidFitting.Roadmap.HorizontalPair

end

/-! ## `critical_horizontal_pair_probability` -/

section

/-! # Probability bounds for the bilinear part of horizontal collisions

Condition on every column except the two endpoints. The coefficient remaining
in the signed bilinear form determines its tail at every moment order. -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.HorizontalPair
open EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof Quantitative
  Graph.HorizontalJoin.ColumnCollision Graph.PhysicalColumnLeverage Graph.GaussianCreationMoment
  Graph.GaussianLinearHilbertMoment Graph.GaussianPairCollisionProbability

variable {d m : ℕ}
private abbrev Col (m : ℕ) := Fin m → ℝ

private theorem bilinear_integrable (ν : ℝ≥0) (P : Mat m) (q : ℕ) :
    Integrable (fun p : Col m × Col m => |p.1 ⬝ᵥ (P *ᵥ p.2)|^(2*q))
      ((iidGaussian (Fin m) ν).prod (iidGaussian (Fin m) ν)) := by
  let F : MvPolynomial (Fin m ⊕ Fin m) ℝ :=
    ∑ i : Fin m, MvPolynomial.X (Sum.inl i) *
      ∑ j : Fin m, MvPolynomial.C (P i j) * MvPolynomial.X (Sum.inr j)
  apply (integrable_pairPolynomial ν (F^(2*q))).congr
  filter_upwards [] with p
  simp only [F,map_pow,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
    Sum.elim_inl,Sum.elim_inr,Matrix.mulVec,dotProduct,pow_abs_two_mul]

/-- The (2q)-th conditional moment pays the Frobenius energy of the signed
coefficient matrix, with constants independent of sample size and word length. -/
theorem bilinear_moment (ν : ℝ≥0) (P : Mat m) (q : ℕ) :
    (∫ p : Col m × Col m, |p.1 ⬝ᵥ (P *ᵥ p.2)|^(2*q)
      ∂(iidGaussian (Fin m) ν).prod (iidGaussian (Fin m) ν)) ≤
        (2*(q:ℝ)*(ν:ℝ))^(2*q)*(frobInner P P)^q := by
  let μ := iidGaussian (Fin m) ν
  let G := fun (x : Col m) j => linearForm (fun i => P i j) x
  have he (x y : Col m) : x ⬝ᵥ (P *ᵥ y) = linearForm (G x) y := by
    rw [Matrix.dotProduct_mulVec]
    simp only [linearForm,G,Matrix.vecMul,dotProduct,mul_comm (x _)]
  have hc : coefficientEnergy P = frobInner P P := by
    unfold coefficientEnergy
    rw [frobInner_eq_sum,Finset.sum_comm]
    simp only [sq]
  rw [integral_prod _ (bilinear_integrable ν P q)]
  have hmaj := (integrable_hilbertEnergy_pow ν P q).const_mul ((2*(q:ℝ)*(ν:ℝ))^q)
  calc
    _ ≤ ∫ x, (2*(q:ℝ)*(ν:ℝ))^q * (hilbertEnergy P x)^q ∂μ := by
      apply integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg (fun _ => by positivity)) hmaj
      filter_upwards [] with x
      simp_rw [he]
      simpa only [μ,G,hilbertEnergy,mul_pow] using integral_iid_linear_even_le ν (G x) q
    _ ≤ (2*(q:ℝ)*(ν:ℝ))^q * ((2*(q:ℝ))^q*(ν:ℝ)^q*coefficientEnergy P^q) := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_iid_hilbertEnergy_pow_le ν P q) (by positivity)
    _ = _ := by rw [hc,show 2*q=q+q by omega,pow_add,mul_pow]; ring

/-- The bound uses the coefficient's exact Frobenius norm and includes zero
coefficients. -/
theorem bilinear_tail (hd : 0< d) (P : Mat m) {u : ℝ} (hu : 0< u) (q : ℕ) :
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    μ.prod μ {p | (d:ℝ)⁻¹*u*Real.sqrt (frobInner P P) < |p.1 ⬝ᵥ (P *ᵥ p.2)|} ≤
      ENNReal.ofReal ((2*(q:ℝ)/u)^(2*q)) := by
  intro μ
  by_cases hP : P=0
  · subst P; simp [frobInner_eq_sum]
  let E := frobInner P P
  have hE : 0< E := lt_of_le_of_ne (frobInner_self_nonneg P) (Ne.symm (mt frobInner_self_eq_zero_iff.mp hP))
  let R := (d:ℝ)⁻¹*u*Real.sqrt E
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hR : 0< R := by dsimp only [R]; positivity
  apply (nonnegative_moment_tail_le (μ.prod μ) _ (fun _ => abs_nonneg _) (2*q)
    (bilinear_integrable _ P q) R _ hR (bilinear_moment _ P q)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (pow_pos hR _)]
  simp only [R,NNReal.coe_inv,NNReal.coe_natCast,mul_pow,div_pow,pow_mul,Real.sq_sqrt hE.le]
  field_simp [hu.ne']
  dsimp only [E]
  ring_nf
  exact le_rfl

private theorem kernel_measurable (f : DerivationTree →₀ ℝ) (s : ℕ) (i j : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ => collisionKernel f s v i j) := by
  have hlev (n : ℕ) (a b : Fin m) :
      Measurable (fun v : Fin m → Fin d → ℝ => levelKernel f n v i j a b) := by
    apply (horizontalRecurrenceLevel_isPolyFn f n i j).continuous.measurable.comp
    apply Measurable.of_eval_matrix
    intro r k
    by_cases hi : k=i <;> by_cases hj : k=j <;> (simp_all [refreshPhysicalPair]; try fun_prop)
  have hrow (n : ℕ) (i j k : Fin d) (t : Fin m) :
      Measurable (fun v : Fin m → Fin d → ℝ => meanRow f n v i j k t) := by
    unfold meanRow
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    apply (horizontalRecurrenceLevel_isPolyFn f n i k).continuous.measurable.comp
    apply Measurable.of_eval_matrix
    intro r l
    by_cases hi : l=i <;> by_cases hj : l=j <;> (simp_all [PhysicalColumnLeverage.restoreColumn]; try fun_prop)
  apply Measurable.of_eval_matrix
  intro a b
  simp only [collisionKernel,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply]
  fun_prop (disch := first | exact hrow _ _ _ _ _ | exact hlev _ _ _)

/-- Tail bound on the original sample for a fixed pair. All other columns may
enter the random coefficient matrix. -/
theorem collision_bilinear_tail (hd : 0< d) (f : DerivationTree →₀ ℝ) (s : ℕ) {i j : Fin d}
    (hij : i≠j) {u : ℝ} (hu : 0< u) (q : ℕ) :
    gaussianSample d m {v | let P := collisionKernel f s v i j
      (d:ℝ)⁻¹*u*Real.sqrt (frobInner P P) < |(fun r => v r i) ⬝ᵥ (P *ᵥ fun r => v r j)|}
      ≤ ENNReal.ofReal ((2*(q:ℝ)/u)^(2*q)) := by
  let B := {v : Fin m → Fin d → ℝ | let P := collisionKernel f s v i j
    (d:ℝ)⁻¹*u*Real.sqrt (frobInner P P) < |(fun r => v r i) ⬝ᵥ (P *ᵥ fun r => v r j)|}
  have hp (a b : Fin m) : Measurable (fun v : Fin m → Fin d → ℝ => collisionKernel f s v i j a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (kernel_measurable f s i j))
  have hB : MeasurableSet B := by
    simp only [B,frobInner_eq_sum,dotProduct,Matrix.mulVec]
    apply measurableSet_lt <;> fun_prop (disch := exact hp _ _)
  apply gaussianSample_probability_le_of_columnPair_fiber hB i j (by positivity)
  intro w
  let v := (sampleColumnTranspose d m).symm w
  have h (x y : Col m) : refreshPhysicalPair v i j x y ∈ B ↔
      (d:ℝ)⁻¹*u*Real.sqrt (frobInner (collisionKernel f s v i j) (collisionKernel f s v i j)) <
        |x ⬝ᵥ (collisionKernel f s v i j *ᵥ y)| := by
    simp only [B,Set.mem_ofPred_eq,kernel_refresh f s v hij,refreshPhysicalPair_apply_left v i j hij,
      refreshPhysicalPair_apply_right]
  change ((iidGaussian (Fin m) (d:ℝ≥0)⁻¹).prod _) {p | refreshPhysicalPair v i j p.1 p.2 ∈ B} ≤ _
  simp only [h]
  exact bilinear_tail hd _ hu q

/-- On a finite set of positive levels, all off-diagonal collisions obey the
same bound after subtracting the two explicit opposite-column fluctuations. -/
theorem simultaneous_tail (hd : 0< d) (f : DerivationTree →₀ ℝ) (S : Finset ℕ)
    (hS : ∀ s ∈ S, 0< s) {u : ℝ} (hu : 0< u) (q : ℕ) :
    gaussianSample d m {v | ∃ s ∈ S, ∃ i j : Fin d, i≠j ∧
      let P := collisionKernel f s v i j
      (d:ℝ)⁻¹*u*Real.sqrt (frobInner P P) <
        |semicircleCollision f s v i j -
          oppositeRemainder f s v i j (fun r => v r i) (fun r => v r j)|} ≤
      ENNReal.ofReal ((S.card:ℝ)*(d:ℝ)^2*(2*(q:ℝ)/u)^(2*q)) := by
  let I := S ×ˢ ((Finset.univ : Finset (Fin d)).offDiag)
  let B (t : ℕ × Fin d × Fin d) := {v : Fin m → Fin d → ℝ |
    let P := collisionKernel f t.1 v t.2.1 t.2.2
    (d:ℝ)⁻¹*u*Real.sqrt (frobInner P P) <
      |(fun r => v r t.2.1) ⬝ᵥ (P *ᵥ fun r => v r t.2.2)|}
  let c := (2*(q:ℝ)/u)^(2*q)
  have hc : 0≤ c := by dsimp [c]; positivity
  apply (measure_mono (t:=⋃ t∈I,B t) ?_).trans (measure_biUnion_finset_le _ _ |>.trans ?_)
  · rintro v ⟨s,hs,i,j,hij,h⟩
    refine Set.mem_iUnion.mpr ⟨(s,i,j),Set.mem_iUnion.mpr ⟨Finset.mem_product.mpr
      ⟨hs,Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,hij⟩⟩,?_⟩⟩
    have he : refreshPhysicalPair v i j (fun r => v r i) (fun r => v r j) = v := by
      funext r k
      by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all [refreshPhysicalPair]
    have hpair := collision_pair f (hS _ hs) v hij (fun r => v r i) (fun r => v r j)
    rw [he] at hpair
    simpa only [B,Set.mem_ofPred_eq,hpair,add_sub_cancel_right] using h
  · have hcard : (I.card:ℝ) ≤ (S.card:ℝ)*(d:ℝ)^2 := by
      exact_mod_cast (show I.card ≤ S.card*d^2 by
        rw [Finset.card_product,Finset.offDiag_card]
        simp only [Finset.card_univ,Fintype.card_fin,pow_two]
        gcongr
        omega)
    calc
      _ ≤ ∑ _t ∈ I, ENNReal.ofReal c := Finset.sum_le_sum fun t ht =>
        collision_bilinear_tail hd f _ (Finset.mem_offDiag.mp (Finset.mem_product.mp ht).2).2.2 hu q
      _ = ENNReal.ofReal ((I.card:ℝ)*c) := by rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => hc)]; simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hc)

end EllipsoidFitting.Roadmap.HorizontalPair

end

/-! ## `critical_mixed_fresh_score` -/

section

/-! # The signed mixed score on a fresh Gaussian column

All nonlinear locations share the same fresh physical column. Their signed
sum is one quadratic form on that column. Its conditional mean is a trace and
its fluctuation is controlled by the Frobenius energy of the summed matrix. -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.FreshDiagonal
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof
  Graph.HorizontalJoin Graph.HorizontalJoin.ColumnCollision Graph.GaussianLinearHilbertMoment
  Graph.GaussianProductQuadratic Graph.PhysicalColumnLeverage Graph.PhysicalReceiverMoments CriticalGram

open private coeff_measurable from roadmap.critical_fresh_diagonal

/-- Every nonterminal finite backtrack correction has identically zero diagonal. -/
theorem backtrack_diag_eq_zero {d m s : ℕ} (hd : 0 < d) (hm : 0 < m) (hs : 2 ≤ s)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    backtrackNormCorrection f s v i i = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, s=n+2 := ⟨s-2,by omega⟩
  have hcal : (m:ℝ)/(d:ℝ)^2 = aspect d m / 2 := by unfold aspect; ring
  rw [backtrackNormCorrection_firstTail hd hm hcal]
  simp [Matrix.sum_apply,FramedShape.matrix_diag_eq_zero]

/-- The signed coefficient on a single fresh column of the mixed score. -/
noncomputable def mixedCoefficient {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : Mat m :=
  ∑ j ∈ modes K, activationCoefficients K j.val • diagonalCoefficient f j.val v i

private theorem mixedCoefficient_symm {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : (mixedCoefficient f K v i).IsSymm := by
  change _ᵀ = _
  simp only [mixedCoefficient,Matrix.transpose_sum,Matrix.transpose_smul,
    (diagonalCoefficient_isSymm _ _ _ _).eq]

private theorem mixedCoefficient_refresh {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) (x : Fin m → ℝ) :
    mixedCoefficient f K (PhysicalColumnLeverage.restoreColumn v i x) i = mixedCoefficient f K v i := by
  simp only [mixedCoefficient,diagonalCoefficient,rowCoefficients_refresh]

/-- The signed sum on the fresh column before centering. -/
theorem mixed_diagonal_refresh {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (f : DerivationTree →₀ ℝ)
    (K : ℕ) (v : Fin m → Fin d → ℝ) (i : Fin d) (x : Fin m → ℝ) :
    (∑ j ∈ modes K, activationCoefficients K j.val * semicircleCollision f j.val (PhysicalColumnLeverage.restoreColumn v i x) i i) =
      x ⬝ᵥ (mixedCoefficient f K v i *ᵥ x) := by
  simp only [mixedCoefficient,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,dotProduct_smul,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
  have he := semicircleCollision_eq_three_sectors f (by omega : 0 < j.val) (PhysicalColumnLeverage.restoreColumn v i x)
  change _ = randomCollisionPart f j.val (PhysicalColumnLeverage.restoreColumn v i x) + backtrackNormCorrection f j.val _ at he
  rw [he,Matrix.add_apply,backtrack_diag_eq_zero hd hm hj',add_zero,diagonal_refresh hd hm (by omega)]
  simp [show j.val ≠ 1 by omega]

/-- Exact conditional second moment. The activation degree occurs only inside
the coefficient matrix. -/
theorem mixed_diagonal_fiber_variance {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (f : DerivationTree →₀ ℝ)
    (K : ℕ) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    let P := mixedCoefficient f K v i
    (∫ x, ((∑ j ∈ modes K, activationCoefficients K j.val *
      semicircleCollision f j.val (PhysicalColumnLeverage.restoreColumn v i x) i i) - (d:ℝ)⁻¹ * P.trace)^2
      ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) = 2*((d:ℝ)⁻¹)^2 * frobInner P P := by
  simp only [mixed_diagonal_refresh hd hm]
  simpa only [centeredQuadraticVariance,NNReal.coe_inv,NNReal.coe_natCast] using
    integral_centeredQuadraticVariance_sq (d:ℝ≥0)⁻¹ _ (mixedCoefficient_symm f K v i)

/-- Sum of the columnwise conditional means of the mixed score. -/
noncomputable def mixedConditionalTrace {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (K : ℕ) (v : Fin m → Fin d → ℝ) : ℝ :=
  (d:ℝ)⁻¹ * ∑ i, (mixedCoefficient f K v i).trace

theorem mixedTrace_centered_eq {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (f : DerivationTree →₀ ℝ)
    (K : ℕ) (v : Fin m → Fin d → ℝ) :
    mixedTrace f v K - mixedConditionalTrace f K v =
      ∑ i, centeredQuadraticVariance (d:ℝ≥0)⁻¹ (mixedCoefficient f K v i) (fun r => v r i) := by
  simp only [mixedTrace,Matrix.trace,Matrix.diag,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold mixedConditionalTrace
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : PhysicalColumnLeverage.restoreColumn v i (fun r => v r i) = v := by
    funext a b; by_cases hb : b=i <;> simp [PhysicalColumnLeverage.restoreColumn,hb]
  have h := mixed_diagonal_refresh hd hm f K v i (fun r => v r i)
  rw [he] at h
  simp only [h,centeredQuadraticVariance,NNReal.coe_inv,NNReal.coe_natCast]

private theorem quadratic_tail {d m : ℕ} (hd : 0 < d) (P : Mat m) (hP : P.IsSymm)
    {u : ℝ} (hu : 0 < u) (q : ℕ) :
    iidGaussian (Fin m) (d:ℝ≥0)⁻¹
      {x | (d:ℝ)⁻¹*u*Real.sqrt (frobInner P P) < |centeredQuadraticVariance (d:ℝ≥0)⁻¹ P x|} ≤
      ENNReal.ofReal ((4*(q:ℝ)/u)^(2*q)) := by
  rcases eq_or_lt_of_le (frobInner_self_nonneg P) with hz | hE
  · have hP0 := frobInner_self_eq_zero_iff.mp hz.symm
    subst P
    simp [centeredQuadraticVariance,frobInner_eq_sum]
  let ν := (d:ℝ≥0)⁻¹
  let R := (d:ℝ)⁻¹*u*Real.sqrt (frobInner P P)
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hR : 0< R := by dsimp only [R]; positivity
  have hi : Integrable (fun x => |centeredQuadraticVariance ν P x|^(2*q)) (iidGaussian (Fin m) ν) := by
    simpa only [Real.norm_eq_abs,abs_pow] using (integrable_centeredQuadraticVariance_pow ν P (2*q)).norm
  apply (GaussianPairCollisionProbability.nonnegative_moment_tail_le (iidGaussian (Fin m) ν)
    (fun x => |centeredQuadraticVariance ν P x|) (fun _ => abs_nonneg _) (2*q) hi R _ hR
    (integral_abs_centeredQuadraticVariance_even_le ν P hP q)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (pow_pos hR _)]
  simp only [ν,R,NNReal.coe_inv,NNReal.coe_natCast,mul_pow,div_pow,pow_mul,Real.sq_sqrt hE.le]
  field_simp [ne_of_gt hu,ne_of_gt hd']
  exact le_rfl

/-- The signed mixed score, after subtracting its conditional traces, obeys
a tail estimate in terms of the Frobenius norms of the actual signed matrices.
The factor d counts the physical columns only. -/
theorem mixedTrace_tail {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (f : DerivationTree →₀ ℝ)
    (K : ℕ) {u : ℝ} (hu : 0 < u) (q : ℕ) :
    gaussianSample d m {v | (d:ℝ)⁻¹*u*(∑ i, Real.sqrt (frobInner (mixedCoefficient f K v i)
        (mixedCoefficient f K v i))) < |mixedTrace f v K - mixedConditionalTrace f K v|} ≤
      ENNReal.ofReal ((d:ℝ)*(4*(q:ℝ)/u)^(2*q)) := by
  let P := fun (v : Fin m → Fin d → ℝ) i => mixedCoefficient f K v i
  let ν := (d:ℝ≥0)⁻¹
  let B := fun i : Fin d => {v | (d:ℝ)⁻¹*u*Real.sqrt (frobInner (P v i) (P v i)) <
    |centeredQuadraticVariance ν (P v i) (fun r => v r i)|}
  have meas (i : Fin d) : MeasurableSet (B i) := by
    have he (a b : Fin m) : Measurable (fun v => P v i a b) := by
      simp only [P,mixedCoefficient,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      apply Finset.measurable_fun_sum
      intro j _
      exact measurable_const.mul ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
        (coeff_measurable f j.val i)))
    unfold B centeredQuadraticVariance
    simp only [frobInner_eq_sum,Matrix.trace,Matrix.diag,Matrix.mulVec,dotProduct]
    apply measurableSet_lt <;> fun_prop (disch := exact he _ _)
  have hb (i : Fin d) : gaussianSample d m (B i) ≤ ENNReal.ofReal ((4*(q:ℝ)/u)^(2*q)) := by
    apply gaussianSample_probability_le_of_columnPair_fiber (meas i) i i (by positivity)
    intro w
    let v := (sampleColumnTranspose d m).symm w
    let μ := iidGaussian (Fin m) ν
    let F := {x | (d:ℝ)⁻¹*u*Real.sqrt (frobInner (P v i) (P v i)) < |centeredQuadraticVariance ν (P v i) x|}
    have he (x y : Fin m → ℝ) : refreshPhysicalPair v i i x y ∈ B i ↔ y ∈ F := by
      have heq : refreshPhysicalPair v i i x y = PhysicalColumnLeverage.restoreColumn v i y := by
        funext r j; by_cases hj : j=i <;> simp [refreshPhysicalPair,PhysicalColumnLeverage.restoreColumn,hj]
      simp only [heq,B,F,P,mixedCoefficient_refresh,Set.mem_ofPred_eq,PhysicalColumnLeverage.restoreColumn,ite_true]
    change (μ.prod μ) {p | refreshPhysicalPair v i i p.1 p.2 ∈ B i} ≤ _
    simp only [he]
    exact ((measurePreserving_snd (μ:=μ) (ν:=μ)).measure_preimage_le F).trans
      (quadratic_tail hd _ (mixedCoefficient_symm f K v i) hu q)
  apply (measure_mono (t:=⋃ i, B i) ?_).trans ((measure_iUnion_fintype_le _ B).trans ?_)
  · intro v h
    rw [Set.mem_iUnion]
    by_contra! hn
    have hgood (i : Fin d) : |centeredQuadraticVariance ν (P v i) (fun r => v r i)| ≤
        (d:ℝ)⁻¹*u*Real.sqrt (frobInner (P v i) (P v i)) := le_of_not_gt (hn i)
    exact (not_lt_of_ge ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => hgood i)).trans_eq (Finset.mul_sum ..).symm))) <|
        (show _ < |∑ i, centeredQuadraticVariance ν (P v i) (fun r => v r i)| by
          simpa only [Set.mem_ofPred_eq,mixedTrace_centered_eq hd hm] using h)
  · apply (Finset.sum_le_sum (fun i _ => hb i)).trans_eq
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,
      ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- Any fixed subpower slack permits arbitrarily high polynomial confidence,
uniformly in the activation degree and the finite signed expansion. -/
theorem mixedTrace_subpower {η : ℝ} (hη : 0 < η) (A : ℕ) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ (m : ℕ), 0 < m → ∀ (f : DerivationTree →₀ ℝ) (K : ℕ),
    gaussianSample d m {v | (d:ℝ)^(-1+η)*(∑ i, Real.sqrt (frobInner (mixedCoefficient f K v i)
        (mixedCoefficient f K v i))) < |mixedTrace f v K - mixedConditionalTrace f K v|} ≤
      ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (((A:ℝ)+2)/(2*η))
  have hq' := (div_lt_iff₀ (by positivity : 0 < 2*η)).mp hq
  let C := (4*(q:ℝ))^(2*q)
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C] with d hd hC
  intro m hm f K
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have h := mixedTrace_tail (by omega : 0 < d) hm f K (Real.rpow_pos_of_pos hd0 η) q
  rw [Real.rpow_add hd0,Real.rpow_neg_one]
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_pow,←Real.rpow_mul_natCast hd0.le]
  calc
    _ ≤ (d:ℝ)*((d:ℝ)/(d:ℝ)^(η*(2*q:ℕ))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC (by positivity)) hd0.le
    _ = (d:ℝ)^(2-η*(2*q:ℕ)) := by
      rw [Real.rpow_sub hd0,Real.rpow_two]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by push_cast; linarith only [hq'])

end EllipsoidFitting.Roadmap.FreshDiagonal

end
