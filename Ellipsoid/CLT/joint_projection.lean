import Ellipsoid.CLT.level_shift_simultaneous

/-!
# Coupling two projections through the midpoint level

Weight each projected matrix by the trace of the other. The contributions
to the trace then agree, so their sum satisfies the midpoint equations.
The polar inequality at that level controls both projection distances.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed PilotWidth
variable {d j m : ℕ} {a b : ℝ} {v : Offset.Cloud d m} {x y : MatE d}

/-- Equal trace contributions turn the two equations into their midpoint.
Paper: Why nearby levels fluctuate together, the midpoint witness. -/
theorem midpoint_mem (hd : 4 < (d:ℝ)) (ha : a < d) (hb : b < d)
    (hx : x ∈ cone a v j) (hy : y ∈ cone b v j) :
    (toMat y).trace • x + (toMat x).trace • y ∈ cone ((a+b)/2) v j := by
  have ht := ((mem_cone hd ha v j x).mp hx).1.trace_nonneg
  have hs := ((mem_cone hd hb v j y).mp hy).1.trace_nonneg
  obtain ⟨px,cx,rx⟩ := (mem_cone hd ha v j _).mp ((cone a v j).smul_mem _ hx _ hs)
  obtain ⟨py,cy,ry⟩ := (mem_cone hd hb v j _).mp ((cone b v j).smul_mem _ hy _ ht)
  apply (mem_cone hd (by linarith : (a+b)/2 < (d:ℝ)) v j _).mpr
  generalize hX : (toMat y).trace • x = X at *
  generalize hY : (toMat x).trace • y = Y at *
  have he : (toMat X).trace = (toMat Y).trace := by
    rw [← hX, ← hY]
    change ((toMat y).trace • toMat x).trace = ((toMat x).trace • toMat y).trace
    rw [trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  change (toMat X + toMat Y).PosSemidef ∧
    ((10*(toMat X + toMat Y).trace) • (1:Mat d)-(d:ℝ) • (toMat X + toMat Y)).PosSemidef ∧
    ∀ i : Fin m, i.val < j → v i ⬝ᵥ ((toMat X + toMat Y) *ᵥ v i) =
      (1-(a+b)/2/(d:ℝ))*(toMat X + toMat Y).trace
  refine ⟨px.add py,?_,?_⟩
  · rw [trace_add,mul_add,add_smul,smul_add,add_sub_add_comm]
    exact cx.add cy
  intro i hi
  rw [add_mulVec,dotProduct_add,rx i hi,ry i hi,trace_add,he]
  ring

lemma trace_range (hx : x ∈ cone a v j) (hn : 0 < ‖x‖) (hd : 0 < d) :
    0 < (toMat x).trace ∧ d*‖x‖^2 ≤ 10*(toMat x).trace^2 ∧
    (toMat x).trace^2 ≤ d*‖x‖^2 := by
  obtain ⟨hp,hc,_⟩ := (mem_prefixCone (history a v) j x).mp hx
  have hm := frobInner_nonneg_of_posSemidef hp hc
  rw [frobInner_sub_right, frobInner_comm (toMat x), frobInner_smul_left,
    frobInner_one_left, frobInner_comm (toMat x), frobInner_smul_left,
    ← norm_sq_ofMat,ofMat_toMat] at hm
  have hu := trace_sq_le_frob (toMat x)
  rw [← norm_sq_ofMat,ofMat_toMat] at hu
  refine ⟨?_,by linarith only [hm],hu⟩
  have hh : 0 < (d:ℝ)*‖x‖^2 := by positivity
  nlinarith only [hm,hh,hp.trace_nonneg]

/-- The midpoint polar inequality penalizes both squared distances.
This keeps the residual at the midpoint projection and clears the denominator
in the trace weights.
Paper: Why nearby levels fluctuate together, midpoint inequality (16). -/
theorem mixture_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g x y z : E} {u w : ℝ}
    (hx : ⟪g,x⟫ = ‖x‖^2) (hy : ⟪g,y⟫ = ‖y‖^2)
    (hp : ⟪g-z,u • x + w • y⟫ ≤ 0) :
    u*‖x-z‖^2 + w*‖y-z‖^2 ≤ u*(‖z‖^2-‖x‖^2) + w*(‖z‖^2-‖y‖^2) := by
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    inner_sub_left,inner_sub_left,hx,hy,real_inner_comm x z,real_inner_comm y z] at hp
  rw [norm_sub_sq_real,norm_sub_sq_real]
  linarith only [hp]

end EllipsoidFitting.CriticalCLT.Level.Joint
