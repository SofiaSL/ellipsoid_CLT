import graph.vertical.angular.ridge_mean
import graph.vertical.inverse.receiver
import graph.mp.long_cap_label_room
import Mathlib.Analysis.Calculus.Deriv.Pow

open Matrix Filter
open scoped Classical BigOperators Topology Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram PhysicalColumnLeverage MPInverse
variable {d m : ℕ}

private theorem matrix_norm_pow_le (A : Mat m) (n : ℕ) : ‖A^n‖ ≤ ‖A‖^n := by
  by_cases hm : Nonempty (Fin m)
  · let := hm
    exact norm_pow_le A n
  · have : IsEmpty (Fin m) := not_nonempty_iff.mp hm
    have hz : A^n=0 := Subsingleton.elim _ _
    rw [hz,norm_zero]
    positivity

/-- Fixed unit ridge followed by a finite Neumann correction. Globally
nonsingular rational functions replace a polynomial of growing degree. -/
noncomputable def ridgeNeumannInverse (A : Mat m) (L : ℕ) : Mat m :=
  ∑k∈Finset.range L,((ridgeMatrix A 1)⁻¹)^(k+1)

theorem ridgeNeumannInverse_mul (A : Mat m) (hA : A.PosSemidef) (L : ℕ) :
    ridgeNeumannInverse A L*A=1-((ridgeMatrix A 1)⁻¹)^L := by
  have hr : (ridgeMatrix A 1)⁻¹*A=1-(ridgeMatrix A 1)⁻¹ := by
    simpa only [one_smul] using ridgeInverse_mul_eq_one_sub hA (by norm_num : (0 : ℝ)<1)
  induction L with
  | zero => simp [ridgeNeumannInverse]
  | succ L ih =>
    simp only [ridgeNeumannInverse,Finset.sum_range_succ,Matrix.add_mul] at ih ⊢
    rw [ih,pow_succ,Matrix.mul_assoc,hr,Matrix.mul_sub,Matrix.mul_one]
    rw [←pow_succ]
    abel

theorem ridgeNeumannInverse_sub_inverse (A : Mat m) (hA : A.PosSemidef)
    (hu : IsUnit A.det) (L : ℕ) :
    ridgeNeumannInverse A L-A⁻¹=-((ridgeMatrix A 1)⁻¹)^L*A⁻¹ := by
  have hh := congrArg (fun B : Mat m => B*A⁻¹) (ridgeNeumannInverse_mul A hA L)
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv A hu,Matrix.mul_one,
    Matrix.sub_mul,Matrix.one_mul] at hh
  rw [hh,Matrix.neg_mul]
  abel

theorem norm_ridgeNeumannInverse_le (A : Mat m) (hA : A.PosSemidef) (L : ℕ) :
    ‖ridgeNeumannInverse A L‖ ≤ L := by
  have hr : ‖(ridgeMatrix A 1)⁻¹‖ ≤ 1 := by
    simpa using ridgeMatrix_inverse_norm_le hA (by norm_num : (0 : ℝ)<1)
  have hp (k : ℕ) : ‖((ridgeMatrix A 1)⁻¹)^(k+1)‖ ≤ 1 :=
    (matrix_norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hr _).trans_eq (one_pow _))
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑k∈Finset.range L,(1 : ℝ) := Finset.sum_le_sum (fun k _ => hp k)
    _ = _ := by simp

theorem norm_unitRidge_inverse_le_of_mp_window
    (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    ‖(ridgeMatrix (offdiagGram v) 1)⁻¹‖ ≤ (100/101 : ℝ) := by
  have hb := GramRankOne.offdiagGram_loewnerLB_of_mp_window v hγ hγ1 hG
  have hb' : LoewnerLB (ridgeMatrix (offdiagGram v) 1) (101/100) := by
    refine ⟨hb.1.add (Matrix.isSymm_one.smul (1 : ℝ)),fun x => ?_⟩
    have hh := hb.2 x
    simp only [ridgeMatrix,one_smul,Matrix.add_mulVec,Matrix.one_mulVec,dotProduct_add]
    linarith only [hh]
  have hh := norm_inverse_le_of_LoewnerLB hb' (by norm_num : (0 : ℝ)<101/100)
  norm_num at hh ⊢
  exact hh

theorem norm_ridgeNeumannInverse_sub_inverse_le_of_mp_window
    (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) :
    ‖ridgeNeumannInverse (offdiagGram v) L-(offdiagGram v)⁻¹‖ ≤
      100*(100/101 : ℝ)^L := by
  rw [ridgeNeumannInverse_sub_inverse _ (offdiagGram_posSemidef v)
    (isUnit_det_of_mp_window hγ hγ1 hG) L]
  calc
    _ ≤ ‖((ridgeMatrix (offdiagGram v) 1)⁻¹)^L‖*‖(offdiagGram v)⁻¹‖ := by
      simpa only [norm_neg] using norm_mul_le (-((ridgeMatrix (offdiagGram v) 1)⁻¹)^L) ((offdiagGram v)⁻¹)
    _ ≤ (100/101 : ℝ)^L*100 := mul_le_mul
      ((matrix_norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
        (norm_unitRidge_inverse_le_of_mp_window v hγ hγ1 hG) _))
      (norm_inverse_le_of_mp_window hγ hγ1 hG) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The fixed-ridge approximation reaches inverse accuracy at the existing
literal long cap minus two, uniformly in the baseline cutoff. -/
theorem eventually_ridgeNeumannInverse_sub_inverse_le (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (γ : ℝ) (v : Fin m → Fin d → ℝ),
      1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖ridgeNeumannInverse (offdiagGram v) (mpLongInverseCap κ d N-2)-
        (offdiagGram v)⁻¹‖ ≤ (d : ℝ)^(-10 : ℝ) := by
  have hlogρ : Real.log (100/101 : ℝ) ≤ -1/101 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<100/101)
    linarith only [hh]
  filter_upwards [Quantitative.tendsto_log_dimension.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (10 : ℕ)] with d hlog hd m N γ v hγ hγ1 hG
  let T := mpLongInverseCap κ d N
  let L := T-2
  have hdR : (10 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ)< d := by linarith
  have hlog0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hTceil : κ*Real.log (d : ℝ) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right N (Nat.ceil (κ*Real.log (d : ℝ)))))
  have hκlog := mul_le_mul_of_nonneg_right hκ hlog0
  have hT : 2 ≤ T := by
    have hTr : (2 : ℝ) ≤ T := by nlinarith only [hTceil,hκlog,hlog]
    exact_mod_cast hTr
  have hLcast : (L : ℝ)+2=(T : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hT)
  have hL : 1212*Real.log (d : ℝ) ≤ (L : ℝ) := by
    nlinarith only [hTceil,hκlog,hlog,hLcast]
  have hpower : (100/101 : ℝ)^L ≤ (d : ℝ)^(-12 : ℝ) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<100/101),
      Real.rpow_def_of_pos hdpos]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hlogρ (Nat.cast_nonneg L : (0 : ℝ)≤ L)
    nlinarith only [hh,hL]
  apply (norm_ridgeNeumannInverse_sub_inverse_le_of_mp_window v hγ hγ1 hG L).trans
  calc
    _ ≤ 100*(d : ℝ)^(-12 : ℝ) := mul_le_mul_of_nonneg_left hpower (by norm_num)
    _ ≤ (d : ℝ)^(2 : ℝ)*(d : ℝ)^(-12 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hdpos.le _)
      rw [Real.rpow_two]
      nlinarith only [hdR]
    _ = (d : ℝ)^(-10 : ℝ) := by rw [←Real.rpow_add hdpos];norm_num

noncomputable def ridgeNeumannDerivative (A D : Mat m) (L : ℕ) : Mat m :=
  ∑k∈Finset.range L,∑i∈Finset.range (k+1),
    ((ridgeMatrix A 1)⁻¹)^(k-i)*
      (-(ridgeMatrix A 1)⁻¹*D*(ridgeMatrix A 1)⁻¹)*((ridgeMatrix A 1)⁻¹)^i

theorem hasDerivAt_ridgeNeumannInverse {A : ℝ → Mat m} {D : Mat m} {t : ℝ}
    (hA : HasDerivAt A D t) (hpos : (A t).PosSemidef) (L : ℕ) :
    HasDerivAt (fun s => ridgeNeumannInverse (A s) L)
      (ridgeNeumannDerivative (A t) D L) t := by
  have hr : HasDerivAt (fun s => ridgeMatrix (A s) 1) D t := by
    convert! hA.add (hasDerivAt_const t ((1 : ℝ) • (1 : Mat m))) using 1; 
      simp only [add_zero]
  have hi := hasDerivAt_matrix_inverse hr (ridgeMatrix_isUnit_det hpos (by norm_num : (0 : ℝ)<1))
  have hh := HasDerivAt.fun_sum (fun k (_ : k∈Finset.range L) => hi.fun_pow' (k+1))
  convert! hh using 1 <;>
    simp only [ridgeNeumannInverse,ridgeNeumannDerivative,Nat.add_one,Nat.pred_succ]

theorem norm_ridgeNeumannDerivative_le (A D : Mat m) (hA : A.PosSemidef) (L : ℕ) :
    ‖ridgeNeumannDerivative A D L‖ ≤ (L : ℝ)^2*‖D‖ := by
  have hr : ‖(ridgeMatrix A 1)⁻¹‖ ≤ 1 := by
    simpa using ridgeMatrix_inverse_norm_le hA (by norm_num : (0 : ℝ)<1)
  have hp (k : ℕ) : ‖((ridgeMatrix A 1)⁻¹)^k‖ ≤ 1 :=
    (matrix_norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hr _).trans_eq (one_pow _))
  have hi : ‖-(ridgeMatrix A 1)⁻¹*D*(ridgeMatrix A 1)⁻¹‖ ≤ ‖D‖ := by
    calc
      _ ≤ (‖(ridgeMatrix A 1)⁻¹‖*‖D‖)*‖(ridgeMatrix A 1)⁻¹‖ := by
        simpa only [norm_neg] using (norm_mul_le (-(ridgeMatrix A 1)⁻¹*D) ((ridgeMatrix A 1)⁻¹)).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le (-(ridgeMatrix A 1)⁻¹) D) (norm_nonneg _))
      _ ≤ (1*‖D‖)*1 := by gcongr
      _ = _ := by ring
  have hterm (k i : ℕ) :
      ‖((ridgeMatrix A 1)⁻¹)^(k-i)*
        (-(ridgeMatrix A 1)⁻¹*D*(ridgeMatrix A 1)⁻¹)*((ridgeMatrix A 1)⁻¹)^i‖ ≤ ‖D‖ := by
    calc
      _ ≤ (‖((ridgeMatrix A 1)⁻¹)^(k-i)‖*‖-(ridgeMatrix A 1)⁻¹*D*(ridgeMatrix A 1)⁻¹‖)*
          ‖((ridgeMatrix A 1)⁻¹)^i‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1*‖D‖)*1 := by gcongr <;> first | exact hp _ | exact hi
      _ = _ := by ring
  unfold ridgeNeumannDerivative
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑k∈Finset.range L,(L : ℝ)*‖D‖ := by
      apply Finset.sum_le_sum
      intro k hk
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑_i∈Finset.range (k+1),‖D‖ := Finset.sum_le_sum (fun i _ => hterm k i)
        _ = ((k+1 : ℕ) : ℝ)*‖D‖ := by simp
        _ ≤ (L : ℝ)*‖D‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)) (norm_nonneg _)
    _ = _ := by simp; ring

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
