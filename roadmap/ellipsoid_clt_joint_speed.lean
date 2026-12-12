import roadmap.ellipsoid_clt_joint_bad
import roadmap.ellipsoid_clt_level_exception

/-!
# Comparing the two speeds before averaging over the probe
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open private Level.slope_le Level.pairingSq Level.pairingSq_int from roadmap.ellipsoid_clt_level_exception
variable {t σ : ℝ} {K M : SectionCone (MatE d)} {g : Fin d → ℝ} {x : MatE d}

set_option maxRecDepth 8192
lemma row_diff (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (g : Fin d → ℝ) :
    ‖rowVector a g-rowVector 4 g‖ ≤ 1/((d:ℝ)*log d^100) := by
  have hd := h.hd
  have hp := h.pos
  have he : rowVector a g - rowVector 4 g =
      ((√2*d)⁻¹ * ((a-4)/d)) • ofMat (1:Mat d) := by
    have he : row a g-row 4 g = ((√2*d)⁻¹ * ((a-4)/d)) • (1:Mat d) := by
      rw [row,row,← smul_sub,sub_sub_sub_cancel_left,← sub_smul,smul_smul]
      congr 2
      ring
    change ofMat (row a g-row 4 g) = _
    rw [he]
    rfl
  rw [he,norm_smul,identity_norm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity),
    abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ d)]
  have hu : |a-4| ≤ 1 := abs_le.mpr (by constructor <;> linarith [ha.1,ha.2])
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)) (by positivity)) (by positivity)).trans
  have hw : log d^100 ≤ √d := le_sqrt_of_sq_le (by rw [← pow_mul];exact h.pow (by decide))
  field_simp
  apply (mul_le_mul_of_nonneg_left hw (sqrt_nonneg (d:ℝ))).trans
  rw [Real.mul_self_sqrt (by positivity)]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr (by norm_num))

lemma small_delta (h : Large d) (ht : |t| ≤ log d^6) (hg : ‖rowVector 4 g‖ ≤ 2)
    (hx : ‖K.proj x-M.proj x‖ ≤ (d:ℝ)/log d^200) :
    ‖K.proj (x-t • rowVector 4 g)-M.proj (x-t • rowVector 4 g)‖ ≤ (d:ℝ)/log d^150 := by
  have hp := h.pos
  let y := x-t • rowVector 4 g
  have hu (C : SectionCone (MatE d)) : ‖C.proj y-C.proj x‖ ≤ log d^6*2 := by
    apply le_trans (by simpa using C.proj_lipschitz.norm_sub_le y x :
      ‖C.proj y-C.proj x‖ ≤ ‖y-x‖)
    rw [show y-x = -(t • rowVector 4 g) by unfold y;abel,norm_neg,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ht hg (norm_nonneg _) (by positivity)
  have h1 : log d^6 ≤ (d:ℝ)/log d^200 := by
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact h.pow (by decide)
  have h2 : 5*((d:ℝ)/log d^200) ≤ (d:ℝ)/log d^150 := by
    have := h.hd
    field_simp
    linarith [h.ge (by decide : (50:ℕ) ≠ 0)]
  apply le_trans _ h2
  rw [show K.proj y-M.proj y = (K.proj y-K.proj x)+(K.proj x-M.proj x)-(M.proj y-M.proj x) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (hu K) hx))
    (hu M)).trans (by linarith))

private lemma projection_change (C : SectionCone (MatE d)) (x A B : MatE d) (t : ℝ) :
    |⟪A,C.proj (x-t • A)⟫-⟪B,C.proj (x-t • B)⟫| ≤
      ‖A-B‖*(‖x‖+|t| *‖A‖) + ‖B‖*(|t| *‖A-B‖) := by
  have hx : ‖C.proj (x-t • A)‖ ≤ ‖x‖+|t| *‖A‖ :=
    (C.proj_norm_le _).trans ((norm_sub_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs]))
  have hy : ‖C.proj (x-t • A)-C.proj (x-t • B)‖ ≤ |t| *‖A-B‖ := by
    have hh := C.proj_lipschitz.norm_sub_le (x-t • A) (x-t • B)
    rw [sub_sub_sub_cancel_left,← smul_sub,norm_smul,norm_sub_rev B A,Real.norm_eq_abs] at hh
    simpa using hh
  rw [show ∀ Y Z : MatE d, ⟪A,Y⟫-⟪B,Z⟫ = ⟪A-B,Y⟫+⟪B,Y-Z⟫ from
    fun Y Z => by rw [inner_sub_left,inner_sub_right];ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))))

def mainTerm (x : MatE d) := (10+‖x‖^2/(d:ℝ)^2)/log d^40

private lemma small_scalar {D L X : ℝ} (hL : 1000 ≤ L) (hD : 0 < D)
    (hp : L^6 ≤ D) (hx : 0 ≤ X) :
    1/(D*L^100)*(X+L^6*3) + 2*(L^6*(1/(D*L^100))) + 1/L^40 ≤
      (10+X^2/D^2)/L^40 := by
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have he : 1/(D*L^100) ≤ 1/(D*L^40) := by gcongr;norm_num
  apply (add_le_add (add_le_add (mul_le_mul he
    (show X+L^6*3 ≤ X+D*3 by gcongr) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul hp he (by positivity) hD.le) (by norm_num))) le_rfl).trans
  field_simp
  nlinarith [sq_nonneg (D-X)]

theorem compare (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (ht : |t| ≤ log d^6)
    (he : (g,x) ∉ miss K M t) :
    |⟪rowVector a g,K.proj (x-t • rowVector a g)⟫ -
      ⟪rowVector 4 g,M.proj (x-t • rowVector 4 g)⟫| ≤ mainTerm x := by
  obtain ⟨hu,hr⟩ := not_or.mp he
  obtain ⟨hg,hx⟩ := not_or.mp hu
  have hu : ‖rowVector 4 g‖ ≤ 2 := le_of_not_gt hg
  have hw := row_diff h ha g
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast h.hd
  have hp := h.pos
  have hh : ‖rowVector a g‖ ≤ 3 := by
    have hb := one_div_le_one_div_of_le zero_lt_one
      (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (n:=100) h.one))
    linarith [norm_sub_norm_le (rowVector a g) (rowVector 4 g)]
  apply (abs_sub_le _ ⟪rowVector 4 g,K.proj (x-t • rowVector 4 g)⟫ _).trans
  rw [← inner_sub_right]
  have hm := projection_change K x (rowVector a g) (rowVector 4 g) t
  refine (add_le_add (hm.trans ?_) (show _ ≤ 1/log d^40 from ?_)).trans
    (small_scalar h.high (by positivity) (h.pow (by decide)) (norm_nonneg _))
  · gcongr
  · exact le_of_not_gt fun hq => hr ⟨hu,small_delta h ht hu (le_of_not_gt hx),hq⟩

def err (a : ℝ) (K M : SectionCone (MatE d)) (t : ℝ) (p : ProbePair d) :=
  (Level.pairingSq a K p + Level.pairingSq 4 M p)/(d:ℝ)^8 +
    (miss K M t).indicator (fun _ => 2*(d:ℝ)^8) p

lemma err_nonneg (a : ℝ) (K M : SectionCone (MatE d)) (t : ℝ) (p : ProbePair d) :
    0 ≤ err a K M t p := by
  unfold err Level.pairingSq
  exact add_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)

private lemma price {D A B : ℝ} (hd : 0 < D) : |A|+|B| ≤ (A^2+B^2)/D+2*D := by
  rw [← sub_le_iff_le_add,le_div_iff₀ hd]
  nlinarith [sq_nonneg (|A|-D),sq_nonneg (|B|-D),sq_nonneg D,sq_abs A,sq_abs B]

lemma compare_sign (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (ht : t ∈ Ioc (0:ℝ) (log d^6))
    (hσ : σ^2 = 1) :
    |rise a K g σ (shift a (σ*t) (g,x)) - rise 4 M g σ (shift 4 (σ*t) (g,x))| ≤
      mainTerm x + err a K M (σ*t) (g,x) := by
  have he : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hσ,one_pow])
  by_cases hh : (g,x) ∈ miss K M (σ*t)
  · apply (abs_sub _ _).trans
    rw [abs_of_nonneg (show 0 ≤ rise _ _ _ _ _ from le_max_right _ _),
      abs_of_nonneg (show 0 ≤ rise _ _ _ _ _ from le_max_right _ _)]
    refine (add_le_add (Level.slope_le a K g x ht.1.le hσ) (Level.slope_le 4 M g x ht.1.le hσ)).trans ?_
    apply le_add_of_nonneg_of_le (by unfold mainTerm;have := h.pos;positivity)
    rw [err,indicator_of_mem hh]
    exact price (by have := h.hd;positivity : 0 < (d:ℝ)^8)
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [← mul_sub,abs_mul,he,one_mul]
  exact (compare h ha (by rw [abs_mul,he,one_mul,abs_of_pos ht.1];exact ht.2) hh).trans
    (le_add_of_nonneg_right (err_nonneg _ _ _ _ _))

lemma speed_gap (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (ht : t ∈ Ioc (0:ℝ) (log d^6)) :
    |speed a K g x t - speed 4 M g x t| ≤
      2*mainTerm x + (err a K M t (g,x)+err a K M (-t) (g,x)) := by
  have hh := add_le_add (compare_sign (K:=K) (M:=M) (g:=g) (x:=x) h ha ht (by norm_num : (1:ℝ)^2=1))
    (compare_sign (K:=K) (M:=M) (g:=g) (x:=x) h ha ht (by norm_num : (-1:ℝ)^2=1))
  simp only [speed,SectionCone.ray,neg_zero,zero_mul,Real.exp_zero,one_mul,smul_neg,inner_neg_left,
    ← neg_smul] 
  simp only [rise,shift,one_mul,neg_one_mul] at hh
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  linarith only [hh]

end EllipsoidFitting.CriticalCLT.Level.Joint
