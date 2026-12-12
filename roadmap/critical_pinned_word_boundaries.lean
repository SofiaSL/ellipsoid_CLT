import roadmap.critical_boundary_columns
import graph.polynomial.horizontal.fourier_contraction

/-! # Pinned horizontal Fourier kernels with recovered exterior columns

The two columns of total Hermite degree one determine the unordered exterior
pair. The squared boundary-summed kernel therefore pays for two orientations,
independently of the number of occupied columns.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open BipartiteShape Quantitative ProperRecursion
open private entryKernel from graph.polynomial.horizontal.fourier_contraction
open private regular from graph.polynomial.terminal_chain

private theorem regular_group_point {I : Type*} [Fintype I] {d m : ℕ} (τ : I → FramedShape)
    (reg : ∀ w,(τ w).RegularColumns) (h : ∀ w x y,(τ w).toShape.index x y ≤ 2)
    (v : I → ℝ) (F : FourierIndex d m) :
    (groupKernel (fun w => (τ w).toShape) h v F)^2 ≤ 2*
      ∑ i,∑ j,(entryKernel (fun w => (τ w).toShape) h v F i j)^2*fourierWeight F := by
  classical
  let e (u : Fin d × Fin d) := entryKernel (fun w => (τ w).toShape) h v F u.1 u.2
  let T := Finset.univ.filter (fun u => e u≠0)
  have unit {u} (hu : u∈T) (t : Fin d) : (∑r,(F r t).val)=1 ↔ t=u.1 ∨ t=u.2 := by
    obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.mem_filter.mp hu).2)
    exact EllipsoidFitting.Roadmap.ChainEnergy.matrixFourier_unit_columns (τ w) (reg w) (h w)
      _ _ t F (right_ne_zero_of_mul hw)
  have size : T.card ≤ 2 := by
    by_cases hT : T.Nonempty
    · obtain ⟨p,hp⟩ := hT
      have sub : T ⊆ {p,p.swap} := by
        intro q hq
        have eqv (t : Fin d) : t=q.1 ∨ t=q.2 ↔ t=p.1 ∨ t=p.2 := (unit hq t).symm.trans (unit hp t)
        have alt : (q.1=p.1 ∧ q.2=p.2) ∨ (q.1=p.2 ∧ q.2=p.1) := by
          grind [eqv p.1,eqv p.2,eqv q.1,eqv q.2]
        rcases alt with ⟨ha,hb⟩|⟨ha,hb⟩
        · simp [Prod.ext ha hb]
        · have he : q=p.swap := Prod.ext ha hb
          simp [he]
      exact (Finset.card_le_card sub).trans Finset.card_le_two
    · simp [Finset.not_nonempty_iff_eq_empty.mp hT]
  have eq : (∑ u∈T,e u)=∑ u,e u :=
    Finset.sum_subset (Finset.subset_univ _) (fun u _ hnot => by simpa [T] using hnot)
  have bound : (∑ u,e u)^2 ≤ (2:ℝ)*∑ u,(e u)^2 := by
    rw [←eq]
    apply (sq_sum_le_card_mul_sum_sq (s:=T) (f:=e)).trans
    exact mul_le_mul (by exact_mod_cast size)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at bound
  unfold groupKernel
  rw [mul_pow,Real.sq_sqrt (fourierWeight_nonneg _)]
  simp_rw [←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right bound (fourierWeight_nonneg _)).trans_eq (mul_assoc ..)

/-- At a fixed Hermite array there are at most two ordered boundary pairs,
irrespective of the number of columns in the framed shapes. -/
theorem regular_group_kernel_pinned {I : Type*} [Fintype I] {a b d m : ℕ} (τ : I → FramedShape)
    (reg : ∀ w,(τ w).RegularColumns) (h : ∀ w x y,(τ w).toShape.index x y ≤ 2)
    (v : I → ℝ) (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) :
    (∑ F∈Finset.univ.filter (UsesPins P Q),(groupKernel (fun w => (τ w).toShape) h v F)^2) ≤
      2*pinnedEnergy P Q (fun w => (τ w).toShape) h v := by
  apply (Finset.sum_le_sum (fun F _ => regular_group_point τ reg h v F)).trans_eq
  rw [←Finset.mul_sum]
  congr 1
  unfold pinnedEnergy
  conv_lhs => rw [Finset.sum_comm]; enter [2,i]; rw [Finset.sum_comm]
  rfl

/-- The complete positive horizontal word pays only for its prescribed pins;
its exterior columns cost the two orientations of the recovered pair. -/
theorem pinned_word_kernel_two_boundaries {a b d m j S : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 0< j) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (hs : ∀ t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) :
    let κ := groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1)
      (fun w : Fin j → f.support => ∏ l,|f (w l).val|)
    (m.descFactorial a*d.descFactorial b : ℕ)*(∑ F∈Finset.univ.filter (UsesPins P Q),(κ F)^2) ≤
      ((j*S:ℕ):ℝ)^a*((2*(j*S)+1:ℕ):ℝ)^b*(4*d) := by
  let τ := fun w : Fin j → f.support => FramedShape.chain (List.ofFn (fun l => Cactus.encode (w l).val))
  let v := fun w : Fin j → f.support => ∏ l,|f (w l).val|
  have hb := regular_group_kernel_pinned τ (regular hj)
    (fun w => (TerminalChain.word_fourier_geometry hj w).1) v P Q
  have hp := pinned_word_energy hd hγ hcal hj f hf hs hv P Q
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end EllipsoidFitting.Graph.HorizontalPins
