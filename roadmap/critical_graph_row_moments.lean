import roadmap.critical_row_pairings
import roadmap.critical_row_hermite

/-! # Moments of graph entries as the number of rows grows

Each nonisolated square contributes a centered row polynomial. At fixed
dimension, summing first over row-equality partitions gives a finite limit
for any fixed mixed moment normalized by one square root per square. -/

open MeasureTheory Filter Topology
open scoped BigOperators Classical

namespace EllipsoidFitting.Roadmap.RowMoments

section GraphWords

open Graph
variable {H : Type*} [Fintype H] (τ : H → BipartiteShape) {d : ℕ}

private noncomputable def placedRow (t : BipartiteShape) (h : ∀ u v, t.index u v ≤ 2)
    (u : Fin t.squares) (c : Fin t.circles ↪ Fin d) : Fin d → Fin 3 :=
  Function.extend c (fun v => ⟨t.index u v,by have := h u v; omega⟩) (fun _ => 0)

private theorem placedRow_nonzero (t : BipartiteShape) (h : ∀ u v, t.index u v ≤ 2)
    (hh : ∀ u, ∃ v, t.index u v ≠ 0) (u : Fin t.squares) (c : Fin t.circles ↪ Fin d) :
    placedRow t h u c ≠ 0 := by
  obtain ⟨v,hv⟩ := hh u
  intro he
  have ha := congrFun he (c v)
  simp only [placedRow,c.injective.extend_apply,Pi.zero_apply] at ha
  exact hv (congrArg Fin.val ha)

private theorem placedRow_value (t : BipartiteShape) (h : ∀ u v, t.index u v ≤ 2)
    (u : Fin t.squares) (c : Fin t.circles ↪ Fin d) (x : Fin d → ℝ) :
    rowHermite (placedRow t h u c) x = ∏ v, (sampleHermite d (t.index u v)).eval (x (c v)) := by
  unfold rowHermite
  symm
  apply Fintype.prod_of_injective c c.injective
  · intro a ha
    simp only [placedRow, Function.extend_apply' _ _ _ ha, Fin.val_zero, sampleHermite_zero,
      Polynomial.eval_one]
  · intro v
    simp [placedRow,c.injective.extend_apply]

private theorem plain_row_centered {v : Fin d → Fin 3} (hv : v ≠ 0) :
    ∫ x, rowHermite v x ∂gaussianPoint d = 0 := by
  have hz (x : Fin d → ℝ) : rowHermite 0 x = 1 := by simp [rowHermite]
  simpa only [hz,mul_one,ite_eq_right hv] using integral_rowHermite_mul v 0

private theorem row_isPolyFn {m : ℕ} (v : Fin d → Fin 3) (j : Fin m) :
    IsPolyFn (fun x : Fin m → Fin d → ℝ => rowHermite v (x j)) := by
  apply IsPolyFn.prod
  intro a _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro k _
  exact ((IsPolyFn.coord j a).pow k).smul _

/-- For a fixed list of graph entries the mixed moment has a finite
limit after division by the square root of the row count per square.
The only local assumptions are Hermite indices at most two and the
absence of an isolated square. The shapes and endpoints are fixed
while the number of independent Gaussian rows tends to infinity. -/
theorem gaussian_graph_word_moment_limit (l r : H → Fin d)
    (hindex : ∀ t u v, (τ t).index u v ≤ 2)
    (hrow : ∀ t u, ∃ v, (τ t).index u v ≠ 0) :
    ∃ C : ℝ, Tendsto (fun m : ℕ =>
      (∫ x : Fin m → Fin d → ℝ, ∏ t : H, (τ t).matrix x (l t) (r t) ∂gaussianSample d m) /
        (m : ℝ)^((∑ t, ((τ t).squares : ℝ))/2)) atTop (𝓝 C) := by
  classical
  let U := fun t => Fin (τ t).squares
  let Col := fun t => Fin (τ t).circles ↪ Fin d
  let B := fun (t : H) (c : Col t) =>
    if c (τ t).left = l t ∧ c (τ t).right = r t then (1 : ℝ) else 0
  let X := fun (c : (t : H) → Col t) (z : Σ t, U t) =>
    rowHermite (placedRow (τ z.1) (hindex z.1) z.2 (c z.1))
  let V := fun (m : ℕ) (c : (t : H) → Col t) (t : H) (x : Fin m → Fin d → ℝ) =>
    ∑ s : U t ↪ Fin m, ∏ i : U t, X c ⟨t,i⟩ (x (s i))
  have poly (m) (c : (t : H) → Col t) (t) : IsPolyFn (V m c t) := by
    apply IsPolyFn.sum
    intro e _
    apply IsPolyFn.prod
    intro u _
    exact row_isPolyFn _ _
  let A := fun r => if AdmissibleRows U r then (1 : ℝ) else 0
  have hc (c : (t : H) → Col t) : ∃ C : ℝ, Tendsto (fun m : ℕ =>
      (∫ x, ∏ t, V m c t x ∂gaussianSample d m) / (m : ℝ)^((∑ t, ((τ t).squares : ℝ))/2))
      atTop (𝓝 C) := by
    have hh := row_pairing_limit (gaussianPoint d) (X c) A (fun z =>
      plain_row_centered (placedRow_nonzero _ _ (hrow z.1) z.2 (c z.1)))
    have hh' (m : ℕ) := word_moment_expansion (gaussianPoint d) U (X c) m
      (fun f => (IsPolyFn.prod Finset.univ (fun z _ => row_isPolyFn _ (f z))).integrable)
    have eqCard : (Fintype.card (Σ t, U t) : ℝ) = ∑ t, ((τ t).squares : ℝ) := by
      simp [Fintype.card_sigma,U]
    simp only [eqCard] at hh
    refine ⟨_, hh.congr' ?_⟩
    refine .of_forall fun m => ?_
    convert congrArg (fun a : ℝ => a / (m : ℝ)^((∑ t, ((τ t).squares : ℝ))/2)) (hh' m).symm using 2 <;> congr! 5
  choose C hC using hc
  let b := fun c : (t : H) → Col t => ∏ t, B t (c t)
  refine ⟨∑ c, b c * C c, ?_⟩
  have ht := tendsto_finsetSum (Finset.univ : Finset ((t : H) → Col t)) (fun c _ => (hC c).const_mul (b c))
  apply ht.congr'
  refine .of_forall fun m => ?_
  have hE (x : Fin m → Fin d → ℝ) :
      (∏ t, (τ t).matrix x (l t) (r t)) = ∑ c, b c * ∏ t, V m c t x := by
    have entry (t : H) : (τ t).matrix x (l t) (r t) = ∑ c : Col t, B t c *
        ∑ e : U t ↪ Fin m, ∏ u : U t, rowHermite (placedRow (τ t) (hindex t) u c) (x (e u)) := by
      unfold BipartiteShape.matrix
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      simp only [placedRow_value]
      by_cases he : c (τ t).left = l t ∧ c (τ t).right = r t <;> simp [B,he,BipartiteShape.labelingWeight] <;> congr! 5
    simp_rw [entry]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl (fun c _ => Finset.prod_mul_distrib)
  simp_rw [hE]
  rw [integral_finsetSum _ (fun c _ => ((IsPolyFn.prod _ (fun t _ => poly m c t)).integrable).const_mul (b c))]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  rw [integral_const_mul]
  ring

end GraphWords

end EllipsoidFitting.Roadmap.RowMoments
