import roadmap.critical_pinned_word_boundaries

/-! # Counting prescribed labels inside signed horizontal words

The pin count is constant on every nonzero covariance. Its square root can
therefore be put on each of the two word coefficients before applying the
ordinary covariance bound. This keeps the actual individual word sizes
and any signed restriction on the allowed words. -/

open MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open BipartiteShape Quantitative ProperRecursion
open private pinnedEnergy_expand from graph.polynomial.horizontal.fourier_contraction
open private regular from graph.polynomial.terminal_chain

/-- Assign the exact falling-factorial pin count to each input shape.
The identity holds for arbitrary signed coefficients. -/
theorem pinned_quadratic_eq_weighted {I : Type*} [Fintype I] {a b d m : ℕ} (hd : 0< d)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (τ : I → BipartiteShape)
    (h : ∀ w x y,(τ w).index x y ≤ 2) (hr : ∀ w x,∃ y,(τ w).index x y≠0)
    (hc : ∀ w y,∃ x,(τ w).index x y≠0) (v : I → ℝ) :
    let price (w : I) := (((τ w).squares.descFactorial a*(τ w).circles.descFactorial b:ℕ):ℝ)
    (m.descFactorial a*d.descFactorial b:ℕ)*pinnedEnergy P Q τ h v =
      ∑ i : Fin d,∑ j : Fin d,∫ x,(∑w,(Real.sqrt (price w)*v w)*(τ w).matrix x i j)^2 ∂gaussianSample d m := by
  intro price
  let H (w u : I) := ∑i : Fin d,∑j : Fin d,∫x,(τ w).matrix x i j*(τ u).matrix x i j ∂gaussianSample d m
  let K (w u : I) := ∑i,∑j,∑F∈Finset.univ.filter (UsesPins P Q),
    (τ w).matrixFourier (h w) i j F*(τ u).matrixFourier (h u) i j F*fourierWeight F
  let D : ℝ := ((m.descFactorial a*d.descFactorial b:ℕ):ℝ)
  have cross (w u) : D*K w u = price w*H w u :=
    pinned_matrix_cross P Q _ _ (h w) (h u) (hr w) (hc w) (hr u) (hc u)
  have symH (w u) : H w u=H u w := by simp only [H,mul_comm]
  have symK (w u) : K w u=K u w := by simp only [K,mul_comm]
  let v' (w : I) := Real.sqrt (price w)*v w
  have hw := combination_second_moment Finset.univ v' τ d m
  simp only [covarianceKernel,←mul_div_assoc,←Finset.sum_div] at hw
  have hp : (0:ℝ)< d := by exact_mod_cast hd
  have hwhole : (∑w,∑u,v' w*v' u*H w u)=
      ∑ i : Fin d,∑j : Fin d,∫x,(∑w,v' w*(τ w).matrix x i j)^2 ∂gaussianSample d m :=
    (div_left_inj' hp.ne').mp hw.symm
  rw [←hwhole,pinnedEnergy_expand,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  change D*(v w*v u*K w u)=v' w*v' u*H w u
  rw [mul_left_comm, cross]
  by_cases hzero : H w u=0
  · simp [hzero]
  have hc' : price w*H w u = price u*H w u := by rw [←cross,symK,cross,←symH]
  have he : price w = price u := mul_right_cancel₀ hzero hc'
  have hs : (Real.sqrt (price u))^2=price u := Real.sq_sqrt (Nat.cast_nonneg _)
  dsimp only [v']
  rw [he]
  nlinarith only [congrArg (fun t : ℝ => t*(v w*v u*H w u)) hs]

/-- The pinned kernel of an arbitrary signed subfamily is charged its
actual ordered squared mass with a falling-factorial weight for each word. -/
theorem signed_pinned_word_kernel {a b d m j : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 0< j) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (v : (Fin j → f.support) → ℝ)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) :
    let κ := groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1) v
    (m.descFactorial a*d.descFactorial b:ℕ)*(∑F∈Finset.univ.filter (UsesPins P Q),(κ F)^2) ≤
      (4*d)*∑w : Fin j → f.support,((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b : ℕ)*
        γ^(∑l,(w l).val.cost)*(v w)^2 := by
  intro κ
  let τ := fun w : Fin j → f.support => FramedShape.chain (List.ofFn (fun l => Cactus.encode (w l).val))
  let price (w : Fin j → f.support) : ℝ :=
    ((wordShape w).squares.descFactorial a*(wordShape w).circles.descFactorial b : ℕ)
  have geom (w : Fin j → f.support) := TerminalChain.word_fourier_geometry hj w
  have hk := regular_group_kernel_pinned τ (regular hj) (fun w => (geom w).1) v P Q
  have hq := pinned_quadratic_eq_weighted hd P Q (fun w => (τ w).toShape) (fun w => (geom w).1)
    (fun w => (geom w).2.1) (fun w => (geom w).2.2.1) v
  let v' := fun w => Real.sqrt (price w)*v w
  have hm := TerminalChain.arbitrary_word_second_moment hd hγ hcal f hf hj v'
  have hp : (0:ℝ)< d := by exact_mod_cast hd
  have hh := (div_le_iff₀ hp).mp hm
  apply (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
  rw [mul_left_comm,hq]
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)).trans_eq
  have one (w : Fin j → f.support) : (v' w)^2*(2*γ^(∑l,(w l).val.cost))=
      2*(price w*γ^(∑l,(w l).val.cost)*(v w)^2) := by
    rw [show (v' w)^2=(Real.sqrt (price w))^2*(v w)^2 by exact mul_pow _ _ _,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  simp_rw [one,←Finset.mul_sum]
  dsimp only [price]
  ring

end EllipsoidFitting.Graph.HorizontalPins
