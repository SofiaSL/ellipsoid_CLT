import graph.exact_covariance
import random_matrix.hermite_contractions

/-!
# Rsc

This module collects the following parts, each in its own section:

- `rsc_fourier`: Gaussian Fourier energy for the four edited source incidences
- `rsc_incidence`: Energy transfer through sparse Hermite edits
- `rsc_parseval`: Matrix-entry Parseval for a finite family of labeled Hermite monomials
-/

/-! ## `rsc_fourier` -/

section

/-! # Gaussian Fourier energy for the four edited source incidences

An edited row can have Hermite degree above two. The product basis and its
factorial weights therefore use unrestricted natural-number indices. -/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.DerivativeFourier

noncomputable def weight (d n : ℕ) : ℝ := n.factorial * (d : ℝ)⁻¹ ^ n

private theorem scalar_inner (d n k : ℕ) :
    gaussianIntegral (d : ℝ≥0)⁻¹ (sampleHermite d n * sampleHermite d k) =
      if n = k then weight d n else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [gaussianIntegral, weight]
    | succ k =>
      rw [mul_comm, gaussianIntegral_hermite_succ_mul]
      simp
  | succ n ih =>
    rw [gaussianIntegral_hermite_succ_mul, sampleHermite_derivative,
      mul_left_comm, gaussianIntegral_C_mul]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, ih, Nat.succ.injEq]
      by_cases h : n = k
      · subst k
        simp [weight, Nat.factorial_succ, pow_succ]
        ring
      · simp [h]

noncomputable def basis {d m : ℕ} (F : Fin m → Fin d → ℕ) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ i, ∏ a, (sampleHermite d (F i a)).eval (v i a)

noncomputable def mass {d m : ℕ} (F : Fin m → Fin d → ℕ) : ℝ :=
  ∏ i, ∏ a, weight d (F i a)

theorem mass_nonneg {d m : ℕ} (F : Fin m → Fin d → ℕ) : 0 ≤ mass F := by
  unfold mass weight
  positivity

theorem basis_poly {d m : ℕ} (F : Fin m → Fin d → ℕ) : IsPolyFn (basis F) := by
  unfold basis
  apply IsPolyFn.prod
  intro i _
  apply IsPolyFn.prod
  intro a _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro k _
  exact ((IsPolyFn.coord i a).pow k).smul _

theorem basis_inner {d m : ℕ} (F G : Fin m → Fin d → ℕ) :
    (∫ v, basis F v * basis G v ∂gaussianSample d m) = if F = G then mass F else 0 := by
  have h (i : Fin m) (a : Fin d) :
      (∫ x, (sampleHermite d (F i a)).eval x * (sampleHermite d (G i a)).eval x
        ∂gaussianReal 0 (d : ℝ≥0)⁻¹) = if F i a = G i a then weight d (F i a) else 0 := by
    simpa [gaussianIntegral] using scalar_inner d (F i a) (G i a)
  have he : (fun v => basis F v * basis G v) = fun v => ∏ i, ∏ a,
      (sampleHermite d (F i a)).eval (v i a) * (sampleHermite d (G i a)).eval (v i a) := by
    funext v
    simp only [basis, Finset.prod_mul_distrib]
  rw [he]
  change (∫ v, ∏ i, ∏ a, _ ∂Measure.pi (fun _ : Fin m => gaussianPoint d)) = _
  rw [integral_fintype_prod_eq_prod (fun i (row : Fin d → ℝ) => ∏ a,
    (sampleHermite d (F i a)).eval (row a) * (sampleHermite d (G i a)).eval (row a))]
  have hrow (i : Fin m) : (∫ x, ∏ a, (sampleHermite d (F i a)).eval (x a) *
      (sampleHermite d (G i a)).eval (x a) ∂gaussianPoint d) =
      ∏ a, if F i a = G i a then weight d (F i a) else 0 := by
    change (∫ x, ∏ a, _ ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹)) = _
    rw [integral_fintype_prod_eq_prod (fun a (x : ℝ) =>
      (sampleHermite d (F i a)).eval x * (sampleHermite d (G i a)).eval x)]
    simp_rw [h]
  simp_rw [hrow]
  by_cases hh : F = G
  · subst G
    simp [mass]
  · rw [ite_eq_right hh]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hi
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha))

theorem integral_basis_sum_sq {I : Type*} [Fintype I] {d m : ℕ}
    (F : I → Fin m → Fin d → ℕ) (c : I → ℝ) :
    (∫ v, (∑ t, c t * basis (F t) v)^2 ∂gaussianSample d m) =
      ∑ G ∈ Finset.univ.image F,
        (∑ t ∈ Finset.univ.filter (fun t => F t = G), c t)^2 * mass G := by
  classical
  let V := Finset.univ.image F
  let A := fun G => ∑ t ∈ Finset.univ.filter (fun t => F t = G), c t
  have reindex v : (∑ t, c t * basis (F t) v) = ∑ G ∈ V, A G * basis G v := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := V) (g := F)
      (fun t _ => Finset.mem_image_of_mem F (Finset.mem_univ t))]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  simp_rw [reindex, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro G hG
    rw [integral_finsetSum]
    · have hs (H : Fin m → Fin d → ℕ) : (∫ v, A G * basis G v * (A H * basis H v)
          ∂gaussianSample d m) = if G = H then A G * A H * mass G else 0 := by
        simp_rw [show ∀ v, A G * basis G v * (A H * basis H v) =
          (A G * A H) * (basis G v * basis H v) by intro; ring]
        rw [integral_const_mul, basis_inner]
        split_ifs <;> simp
      simp_rw [hs]
      rw [Finset.sum_eq_single G]
      · simp [A, Finset.mul_sum, mul_comm]
      · intro b _ h
        rw [ite_eq_right (Ne.symm h)]
      · intro h
        exact (h hG).elim
    · intro H _
      exact (((basis_poly G).smul (A G)).mul ((basis_poly H).smul (A H))).integrable
  · intro G _
    exact (IsPolyFn.sum _ (fun H _ =>
      ((basis_poly G).smul (A G)).mul ((basis_poly H).smul (A H)))).integrable

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_incidence` -/

section

/-! # Energy transfer through sparse Hermite edits

Count forward edit choices for each source Fourier table and inverse edit
choices for each final table and pair of output coordinates. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier

theorem incidence_energy {I J X : Type*} [Fintype I] [Fintype J] [Fintype X]
    (E : Finset X) (src : X → I) (dst : X → J) (c : X → ℝ) (K : I → ℝ)
    (A B : ℕ) (hf : ∀ i, (E.filter (fun x => src x = i)).card ≤ A)
    (hr : ∀ j, (E.filter (fun x => dst x = j)).card ≤ B)
    (H : ∀ x ∈ E, (c x)^2 ≤ (K (src x))^2) :
    (∑ j, (∑ x ∈ E.filter (fun x => dst x = j), c x)^2) ≤
      (A:ℝ) * B * ∑ i, (K i)^2 := by
  calc _ ≤ ∑ j, (B:ℝ) * ∑ x ∈ E.filter (fun x => dst x = j), (K (src x))^2 := by
        apply Finset.sum_le_sum
        intro j _
        refine (sq_sum_le_card_mul_sum_sq ..).trans (mul_le_mul ?_ ?_ ?_ ?_)
        · exact_mod_cast hr j
        · exact Finset.sum_le_sum fun x hx => H x (Finset.mem_filter.mp hx).1
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        · positivity
    _ = (B:ℝ) * ∑ x ∈ E, (K (src x))^2 := by
      rw [← Finset.mul_sum]
      exact congrArg ((B:ℝ) * ·) (Finset.sum_fiberwise E dst (fun x => (K (src x))^2))
    _ ≤ (B:ℝ) * ((A:ℝ) * ∑ i, (K i)^2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [← Finset.sum_fiberwise E src, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        calc _ = ∑ x ∈ E.filter (fun x => src x = i), (K i)^2 := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [(Finset.mem_filter.mp hx).2]
          _ ≤ _ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact_mod_cast hf i
    _ = _ := by ring

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_parseval` -/

section

/-! # Matrix-entry Parseval for a finite family of labeled Hermite monomials -/

open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier

abbrev Output (d m : ℕ) := (Fin d × Fin d) × (Fin m → Fin d → ℕ)

def integerOutput {d m : ℕ} (y : Output d m) : Fin d × Fin d × (Fin m → Fin d → ℤ) :=
  (y.1.1,y.1.2,fun r c => (y.2 r c : ℕ))

theorem integerOutput_injective {d m : ℕ} : Function.Injective (integerOutput (d:=d) (m:=m)) := by
  rintro ⟨⟨i,j⟩,F⟩ ⟨⟨i',j'⟩,G⟩ h
  have hi : i=i' := congrArg Prod.fst h
  have hj : j=j' := congrArg (fun y : Fin d × Fin d × (Fin m → Fin d → ℤ) => y.2.1) h
  have hg := congrArg (fun y : Fin d × Fin d × (Fin m → Fin d → ℤ) => y.2.2) h
  refine Prod.ext (Prod.ext hi hj) ?_
  funext r c
  exact Int.ofNat_inj.mp (congrFun (congrFun hg r) c)

theorem matrix_parseval {X : Type*} [Fintype X] {d m : ℕ} (Y : X → Output d m) (a : X → ℝ) :
    (∑ p : Fin d × Fin d, ∫ v, (∑ x, (if (Y x).1 = p then a x else 0) * basis (Y x).2 v)^2
      ∂gaussianSample d m) =
    ∑ y ∈ Finset.univ.image (fun x => integerOutput (Y x)),
      (∑ x ∈ Finset.univ.filter (fun x => integerOutput (Y x) = y),
        a x * Real.sqrt (mass (Y x).2))^2 := by
  let F := fun x => (Y x).2
  let T := Finset.univ.image F
  let V := (Finset.univ : Finset (Fin d × Fin d)) ×ˢ T
  let S := Finset.univ.image Y
  let K := fun y : Output d m => (∑ x ∈ Finset.univ.filter (fun x => Y x = y),
    a x * Real.sqrt (mass (Y x).2))^2
  have cell (p : Fin d × Fin d) (G : Fin m → Fin d → ℕ) :
      (∑ x ∈ Finset.univ.filter (fun x => F x = G),
        (if (Y x).1 = p then a x else 0))^2 * mass G = K (p,G) := by
    have eqs : (∑ x ∈ Finset.univ.filter (fun x => F x = G), if (Y x).1 = p then a x else 0) =
        ∑ x ∈ Finset.univ.filter (fun x => Y x = (p,G)), a x := by
      rw [←Finset.sum_filter]
      apply Finset.sum_congr _ fun _ _ => rfl
      ext x
      simp [F,Prod.ext_iff,and_comm]
    rw [eqs]
    have he : (∑ x ∈ Finset.univ.filter (fun x => Y x = (p,G)), a x * Real.sqrt (mass (Y x).2)) =
      (∑ x ∈ Finset.univ.filter (fun x => Y x = (p,G)), a x) * Real.sqrt (mass G) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    simp only [K,he,mul_pow,Real.sq_sqrt (mass_nonneg G)]
  have hs : S ⊆ V := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem F hx⟩
  have hz (y : Output d m) (_ : y ∈ V) (hy : y ∉ S) : K y = 0 := by
    have he : ∀ x, Y x ≠ y := fun x h => hy (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,h⟩)
    simp [K,he]
  have hh : Finset.univ.image (fun x => integerOutput (Y x)) = S.image integerOutput := by
    rw [Finset.image_image]
    rfl
  calc _ = ∑ p, ∑ G ∈ T, K (p,G) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [integral_basis_sum_sq]
        exact Finset.sum_congr rfl fun G _ => cell p G
    _ = ∑ y ∈ V, K y := (Finset.sum_product ..).symm
    _ = ∑ y ∈ S, K y := (Finset.sum_subset hs hz).symm
    _ = _ := by
      rw [hh,Finset.sum_image (fun _ _ _ _ h => integerOutput_injective h)]
      apply Finset.sum_congr rfl
      intro y _
      simp [K,integerOutput_injective.eq_iff]

end EllipsoidFitting.Graph.DerivativeFourier

end
