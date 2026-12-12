import graph.offdiag.tracefree.diagonal
import graph.vertical.diagonal_mixed_root_wick
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.pointed_label_gluing

/-! # Actual Schur power blocks as original-factor open walks

The two real endpoints may be traceless diagonal coordinates or the
actual sample-norm vector. Open sample walks may repeat arbitrarily.
Only the two coordinate labels of each genuine offdiagonal Gram edge
are distinct. All endpoint constant sectors and signs remain explicit.
-/

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite

variable {d m : ℕ}

noncomputable def diagonalRootColumn (v : Fin m → Fin d → ℝ)
    (k : VerticalDiagonalMixedRootWick.RootKind d) : Fin m → ℝ :=
  fun s=>VerticalDiagonalMixedRootWick.rootValue v s k

noncomputable def diagonalSchurPowerChannel (v : Fin m → Fin d → ℝ) (l : ℕ)
    (k h : VerticalDiagonalMixedRootWick.RootKind d) : ℝ :=
  diagonalRootColumn v k ⬝ᵥ ((offdiagGram v)^l*ᵥdiagonalRootColumn v h)

/-- Both trace-free endpoints give the literal small-channel matrix. -/
theorem diagonalSchurPowerChannel_traceFree (v : Fin m → Fin d → ℝ) (l : ℕ)
    (a b : Fin d) :
    ((traceFreeDiagonalCoordinates v)ᵀ*(offdiagGram v)^l*traceFreeDiagonalCoordinates v) a b=
      diagonalSchurPowerChannel v l (some a) (some b) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,traceFreeDiagonalCoordinates,
    diagonalSchurPowerChannel,diagonalRootColumn,VerticalDiagonalMixedRootWick.rootValue,
    Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A mixed endpoint is the actual norm-vector coupling, not an extra
independent weight or a substituted mean-one sample. -/
theorem diagonalSchurPowerChannel_mixed (v : Fin m → Fin d → ℝ) (l : ℕ)
    (a : Fin d) :
    ((traceFreeDiagonalCoordinates v)ᵀ*ᵥ((offdiagGram v)^l*ᵥsampleNormVector v)) a=
      diagonalSchurPowerChannel v l (some a) none := rfl

theorem diagonalSchurPowerChannel_scalar (v : Fin m → Fin d → ℝ) (l : ℕ) :
    sampleNormVector v ⬝ᵥ ((offdiagGram v)^l*ᵥsampleNormVector v)=
      diagonalSchurPowerChannel v l none none := rfl

def schurPathRootSamples {l : ℕ} (A : Fin (l+1) → Fin m) : Fin 2 → Fin m :=
  ![A 0,A (Fin.last l)]

def schurPathRootKinds (k h : VerticalDiagonalMixedRootWick.RootKind d) :
    Fin 2 → VerticalDiagonalMixedRootWick.RootKind d := ![k,h]

noncomputable def diagonalSchurPathTerm {l : ℕ} (v : Fin m → Fin d → ℝ)
    (A : Fin (l+1) → Fin m) (D : Fin l → Fin d × Fin d)
    (k h : VerticalDiagonalMixedRootWick.RootKind d) : ℝ :=
  diagonalRootColumn v k (A 0)*
    gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D)*
      diagonalRootColumn v h (A (Fin.last l))

/-- The genuine sample-power response, including l=0, has exactly this
open-walk expansion. No path injectivity or cyclic endpoint is imposed. -/
theorem diagonalSchurPowerChannel_eq_paths (v : Fin m → Fin d → ℝ) (l : ℕ)
    (k h : VerticalDiagonalMixedRootWick.RootKind d) :
    diagonalSchurPowerChannel v l k h=
      ∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
        if ∀e,(D e).1≠(D e).2 then diagonalSchurPathTerm v A D k h else 0 := by
  have he:=matrix_open_walk_sum (offdiagGram v) (diagonalRootColumn v k)
    (diagonalRootColumn v h) l
  change _=diagonalSchurPowerChannel v l k h at he
  rw [←he]
  apply Finset.sum_congr rfl
  intro A _
  have hp:=product_offdiagGram_entries v
    (fun e : Fin l=>(A e.castSucc,A e.succ))
  change (∏e : Fin l,offdiagGram v (A e.castSucc) (A e.succ))=_ at hp
  rw [hp,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro D _
  simp only [diagonalSchurPathTerm,VerticalRootPairGramWick.pathLabels]
  split_ifs <;> ring

/-- The two path endpoints are literal new Hermite factors, so every
actual sample coincidence is retained in their global Wick pairing. -/
theorem diagonalSchurPathTerm_eq_mixedProduct {l : ℕ}
    (v : Fin m → Fin d → ℝ) (A : Fin (l+1) → Fin m)
    (D : Fin l → Fin d × Fin d) (k h : VerticalDiagonalMixedRootWick.RootKind d) :
    diagonalSchurPathTerm v A D k h=
      VerticalDiagonalMixedRootWick.actualProduct (fun _ : GramTraceFactor l=>1)
        (gramTraceCoordinate (VerticalRootPairGramWick.pathLabels A D))
        (schurPathRootSamples A) (schurPathRootKinds k h) v := by
  simp only [diagonalSchurPathTerm,VerticalDiagonalMixedRootWick.actualProduct,
    sampleHermite_one,Polynomial.eval_X,gramTraceMonomial,Fin.prod_univ_two,
    schurPathRootSamples,schurPathRootKinds,diagonalRootColumn]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  ring

abbrev DiagonalSchurPathPairing {l : ℕ} (A : Fin (l+1) → Fin m)
    (D : Fin l → Fin d × Fin d) (x : VerticalDiagonalMixedRootWick.Assignment (Fin 2) d) :=
  VerticalDiagonalMixedRootWick.Pairing (fun _ : GramTraceFactor l=>1)
    (gramTraceCoordinate (VerticalRootPairGramWick.pathLabels A D)) (schurPathRootSamples A) x

/-- Exact signed original-factor expectation at both real endpoint types. -/
theorem integral_diagonalSchurPathTerm (hd : d≠0) {l : ℕ}
    (A : Fin (l+1) → Fin m) (D : Fin l → Fin d × Fin d)
    (k h : VerticalDiagonalMixedRootWick.RootKind d) :
    (∫v : Fin m → Fin d → ℝ,diagonalSchurPathTerm v A D k h ∂gaussianSample d m)=
      ∑x : VerticalDiagonalMixedRootWick.Assignment (Fin 2) d,
        VerticalDiagonalMixedRootWick.coefficient (schurPathRootKinds k h) x*
          (Nat.card (DiagonalSchurPathPairing A D x) : ℝ)*
            (d : ℝ)⁻¹^((∑f : GramTraceFactor l ⊕ Fin 2,
              VerticalDiagonalMixedRootWick.degree (fun _=>1) x f)/2) := by
  simp_rw [diagonalSchurPathTerm_eq_mixedProduct]
  convert (VerticalDiagonalMixedRootWick.integral_actualProduct_eq_count hd
    (fun _ : GramTraceFactor l=>1)
    (gramTraceCoordinate (VerticalRootPairGramWick.pathLabels A D))
    (schurPathRootSamples A) (schurPathRootKinds k h)) using 1
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_univ]
  · intro x _
    rfl

theorem diagonalSchurPathTerm_isPolyFn (hd : d≠0) {l : ℕ}
    (A : Fin (l+1) → Fin m) (D : Fin l → Fin d × Fin d)
    (k h : VerticalDiagonalMixedRootWick.RootKind d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>diagonalSchurPathTerm v A D k h) := by
  simp_rw [diagonalSchurPathTerm_eq_mixedProduct,
    VerticalDiagonalMixedRootWick.actualProduct_eq_sector_sum hd]
  apply IsPolyFn.sum
  intro x _
  exact (VerticalDiagonalMixedRootWick.monomial_isPolyFn _ _ _ x).smul _

/-- The actual d-coordinate Schur block has this finite signed count;
the endpoint sectors are never replaced by independent or positive bounds. -/
theorem integral_diagonalSchurPowerChannel_eq_count (hd : d≠0) (l : ℕ)
    (k h : VerticalDiagonalMixedRootWick.RootKind d) :
    (∫v : Fin m → Fin d → ℝ,diagonalSchurPowerChannel v l k h ∂gaussianSample d m)=
      ∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
        if ∀e,(D e).1≠(D e).2 then
          ∑x : VerticalDiagonalMixedRootWick.Assignment (Fin 2) d,
            VerticalDiagonalMixedRootWick.coefficient (schurPathRootKinds k h) x*
              (Nat.card (DiagonalSchurPathPairing A D x) : ℝ)*
                (d : ℝ)⁻¹^((∑f : GramTraceFactor l ⊕ Fin 2,
                  VerticalDiagonalMixedRootWick.degree (fun _=>1) x f)/2) else 0 := by
  simp_rw [diagonalSchurPowerChannel_eq_paths]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro A _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro D _
      by_cases hD : ∀e : Fin l,(D e).1≠(D e).2
      · simp only [ite_eq_left hD]
        exact integral_diagonalSchurPathTerm hd A D k h
      · simp only [ite_eq_right hD,integral_zero]
    · intro D _
      by_cases hD : ∀e : Fin l,(D e).1≠(D e).2
      · simpa only [ite_eq_left hD] using (diagonalSchurPathTerm_isPolyFn hd A D k h).integrable
      · simp only [ite_eq_right hD]
        exact (IsPolyFn.const (d := d) (m := m) 0).integrable
  · intro A _
    apply integrable_finsetSum
    intro D _
    by_cases hD : ∀e : Fin l,(D e).1≠(D e).2
    · simpa only [ite_eq_left hD] using (diagonalSchurPathTerm_isPolyFn hd A D k h).integrable
    · simp only [ite_eq_right hD]
      exact (IsPolyFn.const (d := d) (m := m) 0).integrable

end EllipsoidFitting.Graph.CompressedLiftGram
