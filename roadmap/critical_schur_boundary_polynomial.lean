import roadmap.critical_schur_direct
import graph.gaussian.chaos_fourth_moment

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion RemainingScaffold.FreshQuadraticGate GaussianMehler GaussianPolynomialEnergy

/-- Each physical matrix entry of a Gaussian row deletion is represented by
one homogeneous polynomial of degree four. Differentiating its coefficient
twice in the two matrix-boundary coordinates gives zero. -/
theorem physical_boundary_polynomial {d m : ℕ} (r : Fin (m+1)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (i j : Fin d) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    ∃W : SamplePoly d 1, W∈chaosSubmodule d 4 ∧
      MvPolynomial.pderiv (0,j) (MvPolynomial.pderiv (0,i) W)=0 ∧
      ∀w : Fin 1 → Fin d → ℝ, MvPolynomial.eval (fun p => w p.1 p.2) W =
        (evaluateFramed (r.insertNth (w 0) v) H-evaluateFramed v H) i j := by
  classical
  intro H
  let c := restrictToRow r v (deletedEntryFourier r f K i j)
  let k (G : FourierIndex d 1) (p : Fin 1 × Fin d) := (G p.1 p.2).val
  let W := ∑G ∈ c.support, c G • hermiteTensorPolynomial d (k G)
  refine ⟨W,Submodule.sum_mem _ (fun G hG => Submodule.smul_mem _ _ ?_),?_,?_⟩
  · have h := (deleted_row_entry_support r v f K i j G hG).1
    have hh : ∑p, k G p = 4 := by simpa only [k,Fintype.sum_prod_type,Fin.sum_univ_one] using h
    rw [←hh]
    exact hermiteTensor_mem_chaosSubmodule _ _
  · simp only [W,map_sum,Derivation.map_smul]
    apply Finset.sum_eq_zero
    intro G hG
    obtain h | h := (deleted_row_entry_support r v f K i j G hG).2
    · have hk : k G (0,i)=0 := by simp only [k,h,Fin.val_zero]
      rw [pderiv_hermiteTensorPolynomial,hk,Nat.cast_zero,zero_smul,map_zero,smul_zero]
    · have hk : k G (0,j)=0 := by simp only [k,h,Fin.val_zero]
      rw [pderiv_comm (0,j) (0,i),pderiv_hermiteTensorPolynomial,hk,Nat.cast_zero,zero_smul,map_zero,smul_zero]
  · intro w
    have hd : deleteRow r (r.insertNth (w 0) v) = v := by
      funext k
      exact Fin.insertNth_apply_succAbove r _ _ k
    have he := deletedEntryFourier_eval r f K (r.insertNth (w 0) v) i j
    dsimp only at he
    rw [hd, fourierEval_insert_row r v w] at he
    rw [←he]
    simp only [W,k,c,map_sum,MvPolynomial.smul_eval,hermiteTensorPolynomial_eval,
      Fintype.prod_prod_type,fourierEval_apply,coordinateHermite]

end EllipsoidFitting.Roadmap.ChainEnergy
