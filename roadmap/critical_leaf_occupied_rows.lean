import roadmap.critical_marked_row_squares
import roadmap.critical_marked_graph_atoms
import roadmap.critical_deleted_row_mask
import roadmap.critical_schur_direct

/-! # Summing the occupied-row terms of the mixed horizontal trace -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape
open RemainingScaffold.FreshQuadraticGate
open private deleted_entry_misses_boundary from roadmap.critical_schur_direct
variable {d m : ℕ}

private theorem matrix_on_row_poly (τ : BipartiteShape) (r : Fin m) (i j : Fin d) :
    IsPolyFn fun v : Fin m → Fin d → ℝ => τ.matrix (fun _ : Fin 1 => v r) i j := by
  obtain ⟨p,hp⟩ := τ.matrix_isPolyFn (m:=1) i j
  refine ⟨MvPolynomial.rename (fun b : Fin 1 × Fin d => (r,b.2)) p,fun v => ?_⟩
  rw [MvPolynomial.eval_rename]
  exact hp _

/-- Squaring the sum of row-dependent leaf pairings on the actual sample
costs at most the maximal number of occupied rows in one retained word.
The estimate keeps the full signed sum of horizontal words before squaring. -/
theorem occupied_row_pair_second (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ a b, τ.toShape.index a b ≤ 2) (f : DerivationTree →₀ ℝ) (K S : ℕ)
    (hs : ∀ t ∈ f.support, t.cost ≤ S) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let U := fun (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ) =>
      frobInner (τ.toShape.matrix (fun _ : Fin 1 => v r))
        (evaluateFramed v H - evaluateFramed (deleteRow r v) H)
    (∫ v, (∑ r, U r v)^2 ∂gaussianSample d (m+1)) ≤
      (((12*K+2)*S:ℕ):ℝ)*∑ r, ∫ v, (U r v)^2 ∂gaussianSample d (m+1) := by
  classical
  intro H U
  let C := fun (r : Fin (m+1)) (b : Fin d × Fin d) => deletedEntryFourier r f K b.1 b.2
  let J := fun (r : Fin (m+1)) => Σ b : Fin d × Fin d, (C r b).support
  let F (r : Fin (m+1)) (k : J r) := k.2.val
  let coeff (r : Fin (m+1)) (k : J r) : ℝ := C r k.1 (F r k)
  let L (r : Fin (m+1)) (k : J r) (v : Fin (m+1) → Fin d → ℝ) :=
    τ.toShape.matrix (fun _ : Fin 1 => v r) k.1.1 k.1.2 * coordinateHermite (F r k) v
  let A (r : Fin (m+1)) (k : J r) (v : Fin (m+1) → Fin d → ℝ) := coeff r k * L r k v
  let rows (r : Fin (m+1)) (k : J r) := occupiedFourierRows (F r k)
  have hcoeff (r : Fin (m+1)) (k : J r) : coeff r k ≠ 0 :=
    Finsupp.mem_support_iff.mp k.2.property
  have hp (r : Fin (m+1)) (k : J r) : IsPolyFn (A r k) :=
    (((matrix_on_row_poly τ.toShape r k.1.1 k.1.2).mul (coordinateHermite_isPolyFn (F r k))).smul (coeff r k))
  have hr (r : Fin (m+1)) (k : J r) : r∈rows r k ∧ (rows r k).card≤(12*K+2)*S :=
    deletedEntryFourier_occupied_rows r f K S hs k.1.1 k.1.2 (F r k) (hcoeff r k)
  have miss (r : Fin (m+1)) (k : J r) :
      F r k r k.1.1=0 ∨ F r k r k.1.2=0 := by
    by_contra! hn
    exact hcoeff r k (deleted_entry_misses_boundary r f K _ _ (F r k) hn.1 hn.2)
  have orth (r s : Fin (m+1)) (k : J r) (l : J s) (hn : rows r k ≠ rows s l) :
      (∫ v, A r k v * A s l v ∂gaussianSample d (m+1))=0 := by
    have h := marked_graph_atoms_orthogonal τ hτ ht r s k.1.1 k.1.2 l.1.1 l.1.2
      (F r k) (F s l) (Finset.mem_filter.mp (hr r k).1).2 (Finset.mem_filter.mp (hr s l).1).2
      (miss r k) (miss s l) hn
    change (∫ v, L r k v * L s l v ∂gaussianSample d (m+1))=0 at h
    have he (v) : A r k v * A s l v = (coeff r k * coeff s l) * (L r k v * L s l v) := by
      dsimp only [A]
      ring
    simp_rw [he]
    rw [integral_const_mul,h,mul_zero]
  have total (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ) : (∑ k : J r, A r k v) = U r v := by
    change (∑ k : (b : Fin d × Fin d) × (C r b).support, A r k v) = _
    rw [Fintype.sum_sigma]
    have entry (b : Fin d × Fin d) :
        (∑ k : (C r b).support, A r ⟨b,k⟩ v) =
          τ.toShape.matrix (fun _ : Fin 1 => v r) b.1 b.2 *
            (evaluateFramed v H - evaluateFramed (deleteRow r v) H) b.1 b.2 := by
      rw [←deletedEntryFourier_eval r f K v b.1 b.2,fourierEval_apply,Finset.mul_sum]
      change (∑ k : (C r b).support, (C r b) k.val *
        (τ.toShape.matrix (fun _ : Fin 1 => v r) b.1 b.2 * coordinateHermite k.val v)) = _
      let z : ℝ := τ.toShape.matrix (fun _ : Fin 1 => v r) b.1 b.2
      let p (G : FourierIndex d (m+1)) := (C r b) G * (z * coordinateHermite G v)
      change (∑ k : (C r b).support, p k.val) = ∑ G ∈ (C r b).support,
        z * ((C r b) G * coordinateHermite G v)
      apply (Finset.sum_coe_sort (C r b).support p).trans
      apply Finset.sum_congr rfl
      intro G _
      dsimp only [p]
      ring
    simp_rw [entry]
    simp only [U,frobInner_eq_sum,Fintype.sum_prod_type]
  simpa only [total] using MixedLeaf.marked_atoms_second_moment A rows ((12*K+2)*S)
    hp (fun r k => (hr r k).1) (fun r k => (hr r k).2) orth

end EllipsoidFitting.Roadmap.ChainEnergy
