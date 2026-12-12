import roadmap.ellipsoid_clt_offset_comparison

/-!
# Gaussian min-max comparison for signed sample edges

The left vector may depend on both indices. The right vector only
depends on the outer index and has unit norm. Adding one Gaussian
coordinate to the primary process matches the two pointwise variances.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Signed
open TighterWindow
variable {d m : ℕ} {σ : ℝ}

abbrev Primary (m d : ℕ) := (Fin m × Fin d) ⊕ Unit
abbrev Auxiliary (m d : ℕ) := Fin m ⊕ Fin d
def size (u : Fin m → ℝ) := √(∑ i, u i ^ 2)
def data (x : Primary m d → ℝ) (i : Fin m) (j : Fin d) := x (.inl (i,j))
def scalar (x : Primary m d → ℝ) := x (.inr ())
def left (y : Auxiliary m d → ℝ) (i : Fin m) := y (.inl i)
def right (y : Auxiliary m d → ℝ) (i : Fin d) := y (.inr i)

def primary (σ : ℝ) (x : Primary m d → ℝ) (b : Fin d → ℝ) (u : Fin m → ℝ) :=
  ∑ i, u i * (data x i ⬝ᵥ b) + σ * scalar x * size u

def auxiliary (y : Auxiliary m d → ℝ) (b : Fin d → ℝ) (u : Fin m → ℝ) :=
  u ⬝ᵥ left y + size u * (b ⬝ᵥ right y)

variable {I J : Type}
variable (b : I → Fin d → ℝ) (u : I × J → Fin m → ℝ)

private def A (σ : ℝ) : Matrix (I × J) (Primary m d) ℝ :=
  Matrix.of fun p => Sum.elim (fun ij => -(u p ij.1 * b p.1 ij.2)) (fun _ => -(σ*size (u p)))

private def B : Matrix (I × J) (Auxiliary m d) ℝ :=
  Matrix.of fun p => Sum.elim (fun i => -u p i) (fun j => -(size (u p)*b p.1 j))

private theorem covA (hσ : σ^2 = 1) (p q : I × J) :
    (A b u σ*(A b u σ)ᵀ) p q =
      (u p ⬝ᵥ u q)*(b p.1 ⬝ᵥ b q.1) + size (u p)*size (u q) := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,dotProduct,dotProduct,sum_mul_sum]
  simp only [A,of_apply,transpose_apply,Sum.elim_inl,Sum.elim_inr,univ_unique,
    sum_singleton,neg_mul_neg]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · linear_combination size (u p)*size (u q)*hσ

private theorem covB (p q : I × J) :
    (B b u*(B b u)ᵀ) p q =
      u p ⬝ᵥ u q + (size (u p)*size (u q))*(b p.1 ⬝ᵥ b q.1) := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,dotProduct,dotProduct,Finset.mul_sum]
  simp only [B,of_apply,transpose_apply,Sum.elim_inl,Sum.elim_inr,neg_mul_neg]
  congr 1
  exact sum_congr rfl fun j _ => by ring

private theorem evalA (σ : ℝ) (x : Primary m d → ℝ) (p : I × J) :
    (A b u σ *ᵥ x) p = -primary σ x (b p.1) (u p) := by
  rw [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [A,of_apply,Sum.elim_inl,Sum.elim_inr,univ_unique,sum_singleton,primary,
    dotProduct,data,scalar,Finset.mul_sum,neg_add,← sum_neg_distrib,neg_mul]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · ring

private theorem evalB (y : Auxiliary m d → ℝ) (p : I × J) :
    (B b u *ᵥ y) p = -auxiliary y (b p.1) (u p) := by
  rw [mulVec,dotProduct,Fintype.sum_sum_type]
  simp only [B,of_apply,Sum.elim_inl,Sum.elim_inr,auxiliary,dotProduct,left,right,
    Finset.mul_sum,neg_add,← sum_neg_distrib,neg_mul,mul_assoc]

theorem finite_gordon [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (hσ : σ^2 = 1)
    (hb : ∀ i, ∑ j, b i j^2 = 1) (c : I × J → ℝ) :
    stdGaussianOn (Primary m d) {x | ∃ i, ∀ j, c (i,j) < primary σ x (b i) (u (i,j))} ≤
    stdGaussianOn (Auxiliary m d) {y | ∃ i, ∀ j, c (i,j) < auxiliary y (b i) (u (i,j))} := by
  classical
  let e := Fintype.equivFin (Primary m d)
  let f := Fintype.equivFin (Auxiliary m d)
  have hh (i : I) (j k : J) : (A b u σ*(A b u σ)ᵀ) (i,j) (i,k) =
      (B b u*(B b u)ᵀ) (i,j) (i,k) := by
    rw [covA b u hσ,covB,show b i ⬝ᵥ b i = 1 by simpa only [dotProduct,← sq] using hb i]
    ring
  have h := gordon_comparison (reindexMat e (A b u σ)) (reindexMat f (B b u))
    (by rw [mul_transpose_reindex,mul_transpose_reindex]; exact fun p => hh _ _ _)
    (by rw [mul_transpose_reindex,mul_transpose_reindex]; exact fun i j k => (hh i j k).le)
    (by
      rw [mul_transpose_reindex,mul_transpose_reindex]
      intro i k j l _
      rw [covA b u hσ,covB]
      have h1 : b i ⬝ᵥ b k ≤ 1 := by
        simpa only [hb,sqrt_one,one_mul,dotProduct] using
          Real.sum_mul_le_sqrt_mul_sqrt univ (b i) (b k)
      have h2 : u (i,j) ⬝ᵥ u (k,l) ≤ size (u (i,j))*size (u (k,l)) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)])
    (fun p => -c p)
  have hm {κ : Type} [Fintype κ] (G : I × J → (κ → ℝ) → ℝ)
      (hc : ∀ p, Continuous (G p)) : MeasurableSet {x | ∀ i, ∃ j, G (i,j) x ≤ c (i,j)} := by
    simp only [Set.ofPred_forall,Set.ofPred_exists]
    exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
      measurableSet_le (hc _).measurable measurable_const
  let P (p : I × J) (x : Primary m d → ℝ) := primary σ x (b p.1) (u p)
  let Q (p : I × J) (x : Auxiliary m d → ℝ) := auxiliary x (b p.1) (u p)
  have hs : stdGaussianOn (Auxiliary m d) {y | ∀ i, ∃ j, Q (i,j) y ≤ c (i,j)} ≤
      stdGaussianOn (Primary m d) {x | ∀ i, ∃ j, P (i,j) x ≤ c (i,j)} := by
    rw [measure_reindex f,measure_reindex e]
    simpa only [P,Q,← mulVec_reindex,evalA,evalB,neg_le_neg_iff,Set.mem_ofPred_eq] using h
  have ha := hm P (by intro p; unfold P primary data scalar dotProduct; fun_prop)
  have hb' := hm Q (by intro p; unfold Q auxiliary left right dotProduct; fun_prop)
  have hu := tsub_le_tsub_left hs 1
  rw [← prob_compl_eq_one_sub ha,← prob_compl_eq_one_sub hb'] at hu
  simpa only [Set.compl_ofPred,not_forall,not_exists,not_le,P,Q] using hu
end EllipsoidFitting.CriticalCLT.Spectral.Signed
