import roadmap.ellipsoid_clt_mixed_perturbation

/-!
# Noncommutative expansion in cyclic words

The fourth power has two distinct mixed terms with two factors of each
kind. Cyclicity of the trace supplies multiplicities four and two.
-/

noncomputable section
open Matrix Real
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open RowVariation PilotWidth TighterWindow Spectral
open private RowVariation.coe_trace from roadmap.ellipsoid_clt_row_expansion

variable {d : ℕ}

def blend1 (s t : ℂ) (M P : ℕ → ℂ) := s*M 0 + t*P 1
def blend2 (s t : ℂ) (M P : ℕ → ℂ) := s^2*M 4 + 2*s*t*M 1 + t^2*P 2
def blend3 (s t : ℂ) (M P : ℕ → ℂ) :=
  s^3*M 5 + 3*s^2*t*M 7 + 3*s*t^2*M 2 + t^3*P 3
def blend4 (s t : ℂ) (M P : ℕ → ℂ) :=
  s^4*M 6 + 4*s^3*t*M 8 + s^2*t^2*(4*M 9 + 2*M 10) + 4*s*t^3*M 3 + t^4*P 4


theorem blend1_eq (s t : ℂ) (X Y : Mat d) :
    tau ((s • Complex.ofRealHom.mapMatrix Y + t • Complex.ofRealHom.mapMatrix X)^1) =
      blend1 s t (measured X Y) (ordinary X) := by
  simp only [tau,blend1,measured,ordinary,value,shape,word,pow_one,Matrix.mul_one,trace_add,trace_smul,
    smul_eq_mul,RowVariation.coe_trace]
  push_cast
  ring

theorem blend2_eq (s t : ℂ) (X Y : Mat d) :
    tau ((s • Complex.ofRealHom.mapMatrix Y + t • Complex.ofRealHom.mapMatrix X)^2) =
      blend2 s t (measured X Y) (ordinary X) := by
  have e0 : (Y*(X)).trace = (X*(Y)).trace := by
    rw [show (Y*(X)) = (Y)*X by rfl,
      ← Matrix.trace_mul_comm (X) (Y)]
  simp only [tau,blend2,measured,ordinary,value,shape,word,↓reduceIte,pow_succ,pow_zero,
    Matrix.one_mul,Matrix.mul_one,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,trace_add,trace_smul,smul_eq_mul,
    ← map_mul,RowVariation.coe_trace,e0]
  push_cast
  ring

theorem blend3_eq (s t : ℂ) (X Y : Mat d) :
    tau ((s • Complex.ofRealHom.mapMatrix Y + t • Complex.ofRealHom.mapMatrix X)^3) =
      blend3 s t (measured X Y) (ordinary X) := by
  have e0 : (X*(Y*(X))).trace = (X*(X*(Y))).trace := by
    rw [show (X*(Y*(X))) = (X*(Y))*X by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (X) (X*(Y))]
  have e1 : (Y*(X*(X))).trace = (X*(X*(Y))).trace := by
    rw [show (Y*(X*(X))) = (Y*(X))*X by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (X) (Y*(X)),e0]
  have e2 : (Y*(Y*(X))).trace = (X*(Y*(Y))).trace := by
    rw [show (Y*(Y*(X))) = (Y*(Y))*X by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (X) (Y*(Y))]
  have e3 : (Y*(X*(Y))).trace = (X*(Y*(Y))).trace := by
    rw [show (Y*(X*(Y))) = (Y*(X))*Y by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (Y) (Y*(X)),e2]
  simp only [tau,blend3,measured,ordinary,value,shape,word,↓reduceIte,pow_succ,pow_zero,
    Matrix.one_mul,Matrix.mul_one,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,trace_add,trace_smul,smul_eq_mul,
    ← map_mul,RowVariation.coe_trace,Matrix.mul_assoc,e0,e1,e2,e3]
  push_cast
  ring

theorem blend4_eq (s t : ℂ) (X Y : Mat d) :
    tau ((s • Complex.ofRealHom.mapMatrix Y + t • Complex.ofRealHom.mapMatrix X)^4) =
      blend4 s t (measured X Y) (ordinary X) := by
  have e0 : (X*(X*(Y*(X)))).trace = (X*(X*(X*(Y)))).trace := by
    rw [show (X*(X*(Y*(X)))) = (X*(X*(Y)))*X by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (X) (X*(X*(Y)))]
  have e1 : (X*(Y*(X*(X)))).trace = (X*(X*(X*(Y)))).trace := by
    rw [show (X*(Y*(X*(X)))) = (X*(Y*(X)))*X by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (X) (X*(Y*(X))),e0]
  have e2 : (Y*(X*(X*(X)))).trace = (X*(X*(X*(Y)))).trace := by
    rw [show (Y*(X*(X*(X)))) = (Y*(X*(X)))*X by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (X) (Y*(X*(X))),e1]
  have e3 : (Y*(Y*(Y*(X)))).trace = (X*(Y*(Y*(Y)))).trace := by
    rw [show (Y*(Y*(Y*(X)))) = (Y*(Y*(Y)))*X by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (X) (Y*(Y*(Y)))]
  have e4 : (Y*(Y*(X*(Y)))).trace = (X*(Y*(Y*(Y)))).trace := by
    rw [show (Y*(Y*(X*(Y)))) = (Y*(Y*(X)))*Y by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (Y) (Y*(Y*(X))),e3]
  have e5 : (Y*(X*(Y*(Y)))).trace = (X*(Y*(Y*(Y)))).trace := by
    rw [show (Y*(X*(Y*(Y)))) = (Y*(X*(Y)))*Y by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (Y) (Y*(X*(Y))),e4]
  have e6 : (X*(Y*(Y*(X)))).trace = (X*(X*(Y*(Y)))).trace := by
    rw [show (X*(Y*(Y*(X)))) = (X*(Y*(Y)))*X by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (X) (X*(Y*(Y)))]
  have e7 : (Y*(Y*(X*(X)))).trace = (X*(X*(Y*(Y)))).trace := by
    rw [show (Y*(Y*(X*(X)))) = (Y*(Y*(X)))*X by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (X) (Y*(Y*(X))),e6]
  have e8 : (Y*(X*(X*(Y)))).trace = (X*(X*(Y*(Y)))).trace := by
    rw [show (Y*(X*(X*(Y)))) = (Y*(X*(X)))*Y by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (Y) (Y*(X*(X))),e7]
  have e9 : (Y*(X*(Y*(X)))).trace = (X*(Y*(X*(Y)))).trace := by
    rw [show (Y*(X*(Y*(X)))) = (Y*(X*(Y)))*X by simp only [Matrix.mul_assoc],
      ← Matrix.trace_mul_comm (X) (Y*(X*(Y)))]
  simp only [tau,blend4,measured,ordinary,value,shape,word,↓reduceIte,pow_succ,pow_zero,
    Matrix.one_mul,Matrix.mul_one,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,trace_add,trace_smul,smul_eq_mul,
    ← map_mul,RowVariation.coe_trace,Matrix.mul_assoc,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]
  push_cast
  ring

theorem mixed_argument (hd : 0 < d) (K : SectionCone (MatE d)) (g : MatE d) (T : ℝ) (z : ℂ) :
    argument (endpointMatrix K g) (symPart (toMat g)) T z =
    ((√2:ℂ)*z) • Complex.ofRealHom.mapMatrix (scaled (unitProj K g)) +
    (-((√2:ℂ)/2*T)) • Complex.ofRealHom.mapMatrix (normalized g) := by
  have hm (s : ℝ) (X : Mat d) :
      Complex.ofRealHom.mapMatrix (s • X) = (s:ℂ) • Complex.ofRealHom.mapMatrix X := by
    ext i j
    change ((s * X i j : ℝ) : ℂ) = (s:ℂ) * (X i j:ℂ)
    exact Complex.ofReal_mul _ _
  have hy : endpointMatrix K g = (√2*√d) • scaled (unitProj K g) := by
    rw [endpointMatrix,scaled,unitProj,show toMat (‖K.proj g‖⁻¹ • K.proj g) =
      ‖K.proj g‖⁻¹ • toMat (K.proj g) by rfl,smul_smul,smul_smul]
    congr 1
    rw [show √2*√d*(√d/√2) = (d:ℝ) by field_simp;rw [Real.sq_sqrt (by positivity)],
      div_eq_mul_inv]
  have hx : symPart (toMat g) = (√d/√2) • normalized g := by
    rw [normalized,smul_smul,show √d/√2*(√2/√d) = (1:ℝ) by field_simp,one_smul]
  have hr : (√2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (√d:ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(d:ℝ) ≠ 0)
  have hq : (√2:ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(2:ℝ) ≠ 0)
  rw [argument,hy,hx,hm,hm,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul,
    Complex.ofReal_mul,Complex.ofReal_div,sub_eq_add_neg,← neg_smul]
  congr 2
  · field_simp
  · field_simp
    rw [hr]

variable {L : ℝ} {s t : ℂ} {M P R Q : ℕ → ℂ}

theorem blend_close (hs : Close L 4 s s) (ht : Close L 105 t t)
    (hm : ∀ n ≤ 10, Close L 13 (M n) (R n))
    (hp : ∀ n ≤ 4, Close L 13 (P n) (Q n)) :
    Close L 125 (blend1 s t M P) (blend1 s t R Q) ∧
    Close L 235 (blend2 s t M P) (blend2 s t R Q) ∧
    Close L 345 (blend3 s t M P) (blend3 s t R Q) ∧
    Close L 455 (blend4 s t M P) (blend4 s t R Q) := by
  have h2 := Close.const (x:=2) hs.large (by norm_num)
  have h3 := Close.const (x:=3) hs.large (by norm_num)
  have h4 := Close.const (x:=4) hs.large (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · exact ((hs.mul (hm 0 (by decide))).add (ht.mul (hp 1 (by decide)))).weaken (by decide)
  · have hy := hs.sq.mul (hm 4 (by decide))
    have hm' := ((h2.mul hs).mul ht).mul (hm 1 (by decide))
    have hx := ht.sq.mul (hp 2 (by decide))
    exact ((hy.add hm').add hx).weaken (by decide)
  · have hy := hs.cube.mul (hm 5 (by decide))
    have h1 := ((h3.mul hs.sq).mul ht).mul (hm 7 (by decide))
    have h2 := ((h3.mul hs).mul ht.sq).mul (hm 2 (by decide))
    have hx := ht.cube.mul (hp 3 (by decide))
    exact (((hy.add h1).add h2).add hx).weaken (by decide)
  · have hy := hs.fourth.mul (hm 6 (by decide))
    have h1 := ((h4.mul hs.cube).mul ht).mul (hm 8 (by decide))
    have h2 := (hs.sq.mul ht.sq).mul ((h4.mul (hm 9 (by decide))).add (h2.mul (hm 10 (by decide))))
    have h3 := ((h4.mul hs).mul ht.cube).mul (hm 3 (by decide))
    have hx := ht.fourth.mul (hp 4 (by decide))
    exact ((((hy.add h1).add h2).add h3).add hx).weaken (by decide)

end EllipsoidFitting.CriticalCLT.GOE.Mixed
