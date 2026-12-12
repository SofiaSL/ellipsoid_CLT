import roadmap.ellipsoid_clt_level_free_step
import roadmap.ellipsoid_clt_level_late

/-!
# Perturbing short trace words by an uncapped direction

Each short mixed word is a trace of two factors. Only the square of
the direction matrix needs an additional estimate, and expanding it
at a capped direction charges the operator norm loss to a quadratic term.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral GOE GOE.Mixed
open PilotWidth (inverseWidth)
open private GOE.mul_left GOE.mul_right from roadmap.ellipsoid_clt_goe_power_concentration
open private GOE.Mixed.scaled_bound GOE.Mixed.scaled_dist from roadmap.ellipsoid_clt_mixed_geometry
variable {d : ℕ} {X Y B A C : Mat d} {v w g : MatE d} {e f M N : ℝ}

private theorem tr_pair (U V : Mat d) : |(U*V).trace| ≤ ‖ofMat U‖*‖ofMat V‖ := by
  have h := abs_real_inner_le_norm (ofMat Uᵀ) (ofMat V)
  rwa [inner_ofMat,toMat_ofMat,frobInner,transpose_transpose,Spectral.transpose_norm] at h

private theorem trace_scaled (hd : 0 < d) (hu : ‖ofMat A‖ ≤ √d*M) (hv : ‖ofMat B‖ ≤ √d*N) :
    |(d:ℝ)⁻¹*(A*B).trace| ≤ M*N := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left ((tr_pair _ _).trans
    (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))) (by positivity)).trans_eq
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]
  field_simp

structure Comparison (A B : Mat d) (M e : ℝ) : Prop where
  first : ‖ofMat A‖ ≤ √d*M
  second : ‖ofMat B‖ ≤ √d*M
  error : ‖ofMat (A-B)‖ ≤ √d*e

namespace Comparison

theorem mono (h : Comparison A B M e) (hm : M ≤ N) (he : e ≤ f) : Comparison A B N f :=
  ⟨h.first.trans (by gcongr),h.second.trans (by gcongr),h.error.trans (by gcongr)⟩

theorem left (h : Comparison A B M e) (hx : ‖X‖ ≤ 4) :
    Comparison (X*A) (X*B) (4*M) (4*e) := by
  have aux {U : Mat d} {a : ℝ} (hu : ‖ofMat U‖ ≤ √d*a) : ‖ofMat (X*U)‖ ≤ √d*(4*a) :=
    (GOE.mul_left _ _).trans ((mul_le_mul hx hu (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  exact ⟨aux h.first,aux h.second,by rw [← Matrix.mul_sub];exact aux h.error⟩

theorem square (h : Comparison A B 1 e) (hb : ‖B‖ ≤ 10) :
    Comparison (A*A) (B*B) (10+(20*e+√d*e^2)) (20*e+√d*e^2) := by
  have hx : ‖ofMat (A*A-B*B)‖ ≤ √d*(20*e+√d*e^2) := by
    rw [show A*A-B*B = (B*(A-B)+(A-B)*B)+(A-B)*(A-B) by noncomm_ring]
    refine (Spectral.norm_add _ _).trans ((add_le_add ((Spectral.norm_add _ _).trans
      (add_le_add ((GOE.mul_left _ _).trans (mul_le_mul hb h.error (norm_nonneg _) (by norm_num)))
        ((GOE.mul_right _ _).trans (mul_le_mul hb h.error (norm_nonneg _) (by norm_num)))))
      ((Spectral.product_norm _ _).trans (mul_le_mul h.error h.error (norm_nonneg _)
        ((norm_nonneg _).trans h.error)))).trans_eq ?_)
    ring
  have hy : ‖ofMat (B*B)‖ ≤ √d*10 := (GOE.mul_left _ _).trans
    ((mul_le_mul hb h.second (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  refine ⟨?_,?_,hx⟩
  · have h' := norm_le_norm_sub_add (ofMat (A*A)) (ofMat (B*B))
    change ‖ofMat (A*A)‖ ≤ ‖ofMat (A*A-B*B)‖+‖ofMat (B*B)‖ at h'
    rw [mul_add,add_comm]
    exact h'.trans (add_le_add hx hy)
  rw [mul_add]
  exact hy.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hx))

theorem difference (h : Comparison A B M e) (hd : 0 < d) (k : Comparison X Y N f) :
    |(d:ℝ)⁻¹*(A*X).trace-(d:ℝ)⁻¹*(B*Y).trace| ≤ e*N+M*f := by
  rw [← mul_sub,← trace_sub,show A*X-B*Y = (A-B)*X+B*(X-Y) by noncomm_ring,trace_add,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (trace_scaled hd h.error k.first)
    (trace_scaled hd h.second k.error))

end Comparison

theorem compare_scaled (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ‖v-w‖ ≤ e) :
    Comparison (scaled v) (scaled w) 1 e := by
  have aux {u : MatE d} (hu : ‖u‖ = 1) : ‖ofMat (scaled u)‖ ≤ √d*1 := by
    rw [scaled,Spectral.norm_scalar,abs_of_nonneg (by positivity),ofMat_toMat,hu]
    gcongr
    exact div_le_self (by positivity) (one_le_sqrt.mpr (by norm_num))
  exact ⟨aux hv,aux hw,(GOE.Mixed.scaled_dist _ _).trans (by gcongr)⟩

theorem compare_one (d : ℕ) : Comparison (1:Mat d) 1 1 0 := by
  constructor <;> simp only [Spectral.identity_norm,mul_one,le_refl,sub_self,
    show ofMat (0:Mat d) = 0 by rfl,norm_zero,mul_zero]

/-- Indices whose word has at most two copies of the direction. -/
def Low (i : ℕ) := i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 8

theorem low_difference (hd : 0 < d) (hx : ‖X‖ ≤ 4) (hy : Comparison Y B 1 e)
    (he : 0 ≤ e) {n : ℕ} (hn : n ≤ 10) (hl : Low n) :
    |value (shape n) X Y - value (shape n) X B| ≤ 1000*e := by
  have h1 := compare_one d
  have h2 := hy.left hx
  have h3 := h2.left hx
  have h4 := h3.left hx
  have hh := hl.1
  have hh' := hl.2.1
  have hh'' := hl.2.2
  interval_cases n <;> first | contradiction | simp only [value,shape,word,Bool.false_eq_true,
    ite_true,ite_false,Matrix.mul_one,← Matrix.mul_assoc]
  · simpa using (hy.difference hd h1).trans (show e*1+1*0 ≤ 1000*e by linarith)
  · simpa using (h2.difference hd h1).trans (show 4*e*1+4*1*0 ≤ 1000*e by linarith)
  · simpa only [Matrix.mul_one,Matrix.mul_assoc] using
      (h3.difference hd h1).trans (show 4*(4*e)*1+4*(4*1)*0 ≤ 1000*e by linarith)
  · simpa only [Matrix.mul_one,Matrix.mul_assoc] using
      (h4.difference hd h1).trans (show 4*(4*(4*e))*1+4*(4*(4*1))*0 ≤ 1000*e by linarith)
  · exact (hy.difference hd hy).trans (by linarith)
  · exact (h2.difference hd hy).trans (by linarith)
  · simpa only [Matrix.mul_assoc] using
      (h3.difference hd hy).trans (show 4*(4*e)*1+4*(4*1)*e ≤ 1000*e by linarith)
  · simpa only [Matrix.mul_assoc] using
      (h2.difference hd h2).trans (show 4*e*(4*1)+4*1*(4*e) ≤ 1000*e by linarith)

theorem middle_difference (hd : 0 < d) (hx : ‖X‖ ≤ 4) (hy : Comparison Y B 1 e)
    (hb : ‖B‖ ≤ 10) (he : 0 ≤ e) (hs : 20*e+√d*e^2 ≤ 1) {n : ℕ} (hn : n ≤ 10) :
    |value (shape n) X Y - value (shape n) X B| ≤ 1000*(20*e+√d*e^2) := by
  have hh : e ≤ 20*e+√d*e^2 := by linarith only [he,show 0 ≤ √d*e^2 by positivity]
  by_cases hl : Low n
  · exact (low_difference hd hx hy he hn hl).trans (by gcongr)
  let f := 20*e+√d*e^2
  have hz := (hy.square hb).mono (show 10+f ≤ 11 by unfold f;linarith) le_rfl
  have hf : 0 ≤ f := he.trans hh
  have h5 := (hy.difference hd hz).trans (show e*11+1*f ≤ 1000*f by
    change e ≤ f at hh;linarith)
  have h6 := (hz.difference hd hz).trans (show f*11+11*f ≤ 1000*f by linarith)
  have h8 := ((hy.left hx).difference hd hz).trans (show 4*e*11+4*1*f ≤ 1000*f by
    change e ≤ f at hh;linarith)
  unfold Low at hl
  rcases (show n=5 ∨ n=6 ∨ n=8 by omega) with rfl|rfl|rfl <;>
    simp only [value,shape,word,Bool.false_eq_true,ite_true,ite_false,Matrix.mul_one] <;>
    first | exact h5 | simpa only [Matrix.mul_assoc] using h6 | simpa only [Matrix.mul_assoc] using h8

theorem high_bounds (hd : 0 < d) (hx : ‖X‖ ≤ 4) (hy : Comparison Y B 1 e)
    (hb : ‖B‖ ≤ 10) (hs : 10+(20*e+√d*e^2) ≤ M) :
    |value (shape 5) X Y| ≤ M ∧ |value (shape 6) X Y| ≤ M^2 ∧ |value (shape 8) X Y| ≤ 4*M := by
  have hz := (hy.square hb).mono hs le_rfl
  simp only [value,shape,word,Bool.false_eq_true,ite_true,ite_false,Matrix.mul_one]
  refine ⟨?_,?_,?_⟩
  · simpa only [one_mul] using trace_scaled hd hy.first hz.first
  · simpa only [Matrix.mul_assoc,sq] using trace_scaled hd hz.first hz.first
  · simpa only [Matrix.mul_assoc,mul_one] using trace_scaled hd (hy.left hx).first hz.first

end EllipsoidFitting.CriticalCLT.Level.Free
