import roadmap.ellipsoid_clt_goe_approximation
import roadmap.ellipsoid_clt_offset_spectral
import roadmap.ellipsoid_clt_spectral_moment

/-!
# The GOE resolvent at an imaginary spectral parameter

The even and odd real parts are defined by spectral calculus. Their
algebraic equations give exact difference identities without differentiating
eigenvectors. These identities also yield global Lipschitz bounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Resolvent
open TighterWindow
open private Offset.spectral_mul Offset.norm_spectral from roadmap.ellipsoid_clt_offset_spectral

variable {d : ℕ} {t : ℝ} (g h : MatE d)

/-! ## Real and imaginary parts -/

def eig (g : MatE d) (i : Fin d) := √2 / √d * (symPart_isHermitian (toMat g)).eigenvalues i

def u (t x : ℝ) := t / (t^2+x^2)
def v (t x : ℝ) := x / (t^2+x^2)

def U (t : ℝ) (g : MatE d) : Mat d :=
  specMat (symPart_isHermitian (toMat g)) (u t ∘ eig g)

def V (t : ℝ) (g : MatE d) : Mat d :=
  specMat (symPart_isHermitian (toMat g)) (v t ∘ eig g)

theorem U_sym (t : ℝ) : (U t g)ᵀ = U t g := (specMat_isSymm _ _).eq
theorem V_sym (t : ℝ) : (V t g)ᵀ = V t g := (specMat_isSymm _ _).eq

theorem u_bound (ht : 0 < t) (x : ℝ) : |u t x| ≤ 1/t := by
  rw [u,abs_of_nonneg (by positivity)]
  field_simp
  nlinarith [sq_nonneg x]

theorem v_bound (ht : 0 < t) (x : ℝ) : |v t x| ≤ 1/t := by
  rw [v,abs_div,abs_of_nonneg (by positivity : 0 ≤ t^2+x^2)]
  field_simp
  nlinarith [sq_nonneg (|x|-t),sq_abs x,sq_nonneg x,sq_nonneg t]

private theorem spectral_bound (ht : 0 < t) {f : Fin d → ℝ} (hf : ∀ i, |f i| ≤ 1/t) :
    ‖ofMat (specMat (symPart_isHermitian (toMat g)) f)‖ ≤ √d/t := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Offset.norm_spectral]
  refine le_trans (b := ∑ _ : Fin d, (1/t)^2)
    (Finset.sum_le_sum fun i _ => sq_le_sq.mpr ((hf i).trans (le_abs_self _))) ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,div_pow,div_pow,
    Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

theorem U_bound (ht : 0 < t) : ‖ofMat (U t g)‖ ≤ √d/t :=
  spectral_bound g ht fun _ => u_bound ht _

theorem V_bound (ht : 0 < t) : ‖ofMat (V t g)‖ ≤ √d/t :=
  spectral_bound g ht fun _ => v_bound ht _

private lemma spec_one {R : Mat d} (h : R.IsHermitian) :
    specMat h (fun _ => 1) = 1 := by
  simp only [specMat,Matrix.diagonal_one,Matrix.mul_one,eigU_mul_transpose]

theorem HU (t : ℝ) : normalized g * U t g = t • V t g := by
  rw [normalized_spectral,U,V,Offset.spectral_mul,← specMat_smul]
  congr 1
  funext i
  change eig g i * u t (eig g i) = t*v t (eig g i)
  rw [u,v]
  ring

theorem HV (ht : 0 < t) : normalized g * V t g = 1 - t • U t g := by
  rw [normalized_spectral,V,U,Offset.spectral_mul,← specMat_smul,← spec_one (symPart_isHermitian (toMat g)),
    ← specMat_sub]
  congr 1
  funext i
  change eig g i * v t (eig g i) = 1 - t*u t (eig g i)
  rw [u,v]
  field_simp
  ring

theorem normalized_sym : (normalized g)ᵀ = normalized g := by
  rw [normalized_spectral]
  exact (specMat_isSymm _ _).eq

theorem UH (t : ℝ) : U t g * normalized g = t • V t g := by
  simpa only [Matrix.transpose_mul,Matrix.transpose_smul,U_sym,V_sym,normalized_sym] using
    congrArg Matrix.transpose (HU g t)

theorem VH (ht : 0 < t) : V t g * normalized g = 1 - t • U t g := by
  simpa only [Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_one,
    U_sym,V_sym,normalized_sym] using congrArg Matrix.transpose (HV g ht)

/-! ## Exact difference identities -/

private theorem norm_sub : normalized (g-h) = normalized g - normalized h := by
  unfold normalized symPart
  have he : toMat (g-h) = toMat g - toMat h := rfl
  rw [he,Matrix.transpose_sub,sub_add_sub_comm,smul_sub,smul_sub]

theorem V_sub (ht : 0 < t) :
    V t g - V t h =
      U t g * normalized (g-h) * U t h - V t g * normalized (g-h) * V t h := by
  rw [norm_sub,mul_sub,mul_sub,sub_mul,sub_mul,UH,VH g ht,mul_assoc (U t g),
    mul_assoc (V t g) (normalized h),HU,HV h ht]
  simp only [sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm]
  abel

theorem U_sub (ht : 0 < t) :
    U t g - U t h =
      -(U t g * normalized (g-h) * V t h) - V t g * normalized (g-h) * U t h := by
  rw [norm_sub,mul_sub,mul_sub,sub_mul,sub_mul,UH,VH g ht,mul_assoc (U t g),
    mul_assoc (V t g) (normalized h),HV h ht,HU]
  simp only [sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm]
  abel

def scale (d : ℕ) := √2 / √d

theorem H_bound : ‖ofMat (normalized g)‖ ≤ scale d * ‖g‖ := by
  rw [normalized,Spectral.norm_scalar,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Spectral.symPart_norm g) (by positivity)

private lemma triple {A B : Mat d} (ht : 0 < t)
    (hA : ‖ofMat A‖ ≤ √d/t) (hB : ‖ofMat B‖ ≤ √d/t) :
    ‖ofMat (A * normalized g * B)‖ ≤ (√d/t)*(scale d * ‖g‖)*(√d/t) := by
  have hs : 0 ≤ scale d := by unfold scale; positivity
  refine (Offset.frob_product _ _).trans (mul_le_mul ?_ hB (norm_nonneg _) (by positivity))
  exact (Offset.frob_product _ _).trans (mul_le_mul hA (H_bound g) (norm_nonneg _) (by positivity))

def frobConst (d : ℕ) (t : ℝ) := 2*(√d/t)^2*scale d

theorem V_distance (ht : 0 < t) :
    ‖ofMat (V t g) - ofMat (V t h)‖ ≤ frobConst d t * ‖g-h‖ := by
  change ‖ofMat (V t g - V t h)‖ ≤ _
  rw [V_sub g h ht]
  refine (Spectral.norm_sub _ _).trans ((add_le_add
    (triple _ ht (U_bound g ht) (U_bound h ht))
    (triple _ ht (V_bound g ht) (V_bound h ht))).trans_eq ?_)
  unfold frobConst
  ring

theorem U_distance (ht : 0 < t) :
    ‖ofMat (U t g) - ofMat (U t h)‖ ≤ frobConst d t * ‖g-h‖ := by
  change ‖ofMat (U t g - U t h)‖ ≤ _
  rw [U_sub g h ht]
  refine (Spectral.norm_sub _ _).trans ?_
  rw [show ∀ A : Mat d, ‖ofMat (-A)‖ = ‖ofMat A‖ from fun A => norm_neg (ofMat A)]
  refine (add_le_add (triple _ ht (U_bound g ht) (V_bound h ht))
    (triple _ ht (V_bound g ht) (U_bound h ht))).trans_eq ?_
  unfold frobConst
  ring

variable {g h}

private theorem matrix_continuous {F : MatE d → Mat d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g k, ‖ofMat (F g)-ofMat (F k)‖ ≤ c*‖g-k‖) : Continuous F := by
  have h1 : LipschitzWith ⟨c,hc⟩ (fun x => ofMat (F x)) :=
    LipschitzWith.of_dist_le_mul fun g k => by rw [dist_eq_norm,dist_eq_norm]; exact h g k
  have h2 : Continuous (toMat (d := d)) := by unfold toMat; fun_prop
  simpa only [Function.comp_def,toMat_ofMat] using h2.comp h1.continuous

theorem U_cont (ht : 0 < t) : Continuous (U t (d := d)) :=
  matrix_continuous (c := frobConst d t) (by unfold frobConst scale; positivity)
    fun g h => U_distance g h ht

theorem V_cont (ht : 0 < t) : Continuous (V t (d := d)) :=
  matrix_continuous (c := frobConst d t) (by unfold frobConst scale; positivity)
    fun g h => V_distance g h ht

/-! ## Trace estimates -/

theorem trace_triple {A B : Mat d} (ht : 0 < t)
    (hA : ‖ofMat A‖ ≤ √d/t) (hB : ‖ofMat B‖ ≤ √d/t) (g : MatE d) :
    |(A * normalized g * B).trace| ≤ (√d/t)^2*(scale d * ‖g‖) := by
  have he : (A * normalized g * B).trace = ⟪ofMat (B*A)ᵀ, ofMat (normalized g)⟫ := by
    rw [inner_ofMat,toMat_ofMat,frobInner,Matrix.transpose_transpose,trace_mul_cycle]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Spectral.transpose_norm,sq]
  exact mul_le_mul ((Offset.frob_product _ _).trans (mul_le_mul hB hA (norm_nonneg _)
    (by positivity))) (H_bound g) (norm_nonneg _) (by positivity)

theorem U_trace_distance (ht : 0 < t) (g h : MatE d) :
    |(U t g).trace - (U t h).trace| ≤ frobConst d t * ‖g-h‖ := by
  rw [← trace_sub,U_sub g h ht,trace_sub,trace_neg]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add (trace_triple ht (U_bound g ht) (V_bound h ht) _)
    (trace_triple ht (V_bound g ht) (U_bound h ht) _)).trans_eq ?_
  unfold frobConst
  ring

theorem V_trace_distance (ht : 0 < t) (g h : MatE d) :
    |(V t g).trace - (V t h).trace| ≤ frobConst d t * ‖g-h‖ := by
  rw [← trace_sub,V_sub g h ht,trace_sub]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (trace_triple ht (U_bound g ht) (U_bound h ht) _)
    (trace_triple ht (V_bound g ht) (V_bound h ht) _)).trans_eq ?_
  unfold frobConst
  ring

private lemma normalized_neg (g : MatE d) : normalized (-g) = -normalized g := by
  unfold normalized symPart
  rw [show toMat (-g) = -(toMat g) by rfl,Matrix.transpose_neg,← neg_add,smul_neg,smul_neg]

theorem V_neg (ht : 0 < t) (g : MatE d) : V t (-g) = - V t g := by
  have h1 := VH (-g) ht
  have h2 := UH (-g) t
  rw [normalized_neg,mul_neg] at h1 h2
  have h3 := congrArg (fun M => V t (-g)*M) (HV g ht)
  have h4 := congrArg (fun M => U t (-g)*M) (HU g t)
  rw [← mul_assoc,mul_sub,mul_one,mul_smul_comm,← neg_inj,← neg_mul,h1,sub_mul,one_mul,
    smul_mul_assoc,neg_sub] at h3
  rw [← mul_assoc,mul_smul_comm,← neg_inj,← neg_mul,h2,smul_mul_assoc] at h4
  rw [h4,sub_eq_add_neg,sub_eq_add_neg,add_comm (-(t • _)),add_left_inj] at h3
  simpa using congrArg Neg.neg h3.symm

/-! ## Differentiation of the odd component -/

private theorem norm_scale (r : ℝ) (g : MatE d) : normalized (r • g) = r • normalized g := by
  rw [normalized,normalized,symPart,symPart,
    show toMat (r • g) = r • toMat g by rfl,Matrix.transpose_smul,← smul_add,
    smul_comm (1/2:ℝ) r,smul_comm _ r]

def variation (t : ℝ) (g h w : MatE d) : Mat d :=
  U t g * normalized w * U t h - V t g * normalized w * V t h

theorem variation_cont (ht : 0 < t) (h : MatE d) :
    Continuous (fun p : MatE d × MatE d => variation t p.1 h p.2) := by
  have hu := U_cont (d := d) ht
  have hv := V_cont (d := d) ht
  unfold variation normalized symPart toMat
  fun_prop

private theorem variation_scale (t r : ℝ) (g h w : MatE d) :
    variation t g h (r • w) = r • variation t g h w := by
  simp only [variation,norm_scale,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem chain (ht : 0 < t) {γ : ℝ → MatE d} {w : MatE d} {s : ℝ} (h : HasDerivAt γ w s)
    (A : Mat d) :
    HasDerivAt (fun r => frobInner A (V t (γ r))) (frobInner A (variation t (γ s) (γ s) w)) s := by
  let F (p : MatE d × MatE d) := frobInner A (variation t p.1 (γ s) p.2)
  have hF : Continuous F := by
    have hu := variation_cont ht (γ s)
    unfold F frobInner
    fun_prop
  have hh := hF.continuousAt.tendsto.comp
    ((h.continuousAt.continuousWithinAt (s := {s}ᶜ)).tendsto.prodMk_nhds h.tendsto_slope)
  rw [hasDerivAt_iff_tendsto_slope]
  refine hh.congr' (Eventually.of_forall fun r => ?_)
  simp only [F,Function.comp_apply,slope_def_module,variation_scale,
    smul_eq_mul]
  rw [frobInner_comm _ (_ • _),frobInner_smul_left,frobInner_comm,← frobInner_sub_right,
    V_sub _ _ ht]
  rfl

private lemma sandwich (A B X : Mat d) (hB : Bᵀ = B) :
    frobInner A (B*X*B) = frobInner (B*A*B) X := by
  rw [frobInner,frobInner,transpose_mul,transpose_mul,hB]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

private theorem symm_pair (A B : Mat d) :
    frobInner (symPart A) B = frobInner A (symPart B) := by
  rw [← frobInner_symPart A (symPart_isHermitian _).isSymm,
    frobInner_comm (symPart A) (symPart B),frobInner_symPart _ (symPart_isHermitian _).isSymm,
    frobInner_comm]

def grad (t : ℝ) (A : Mat d) (g : MatE d) : MatE d :=
  ofMat (normalized (ofMat (U t g*A*U t g - V t g*A*V t g)))

theorem grad_inner (t : ℝ) (A : Mat d) (g w : MatE d) :
    ⟪grad t A g,w⟫ = frobInner A (variation t g g w) := by
  rw [grad,real_inner_comm,inner_ofMat,normalized,toMat_ofMat,frobInner_comm,
    frobInner_smul_left,symm_pair,← frobInner_smul_right,variation,normalized,
    frobInner_sub_right,sandwich _ _ _ (U_sym g t),sandwich _ _ _ (V_sym g t)]
  rw [frobInner_comm,frobInner_sub_right,frobInner_comm _ (_*_ * _),frobInner_comm _ (V _ _ * _ * _)]

theorem grad_cont (ht : 0 < t) (A : Mat d) : Continuous (grad t A) := by
  have hu := U_cont (d := d) ht
  have hv := V_cont (d := d) ht
  unfold grad normalized symPart toMat ofMat
  fun_prop

private theorem grad_bound (ht : 0 < t) (A : Mat d) (g : MatE d) :
    ‖grad t A g‖ ≤ frobConst d t * ‖ofMat A‖ := by
  have hs : 0 ≤ scale d := by unfold scale; positivity
  refine (H_bound _).trans ?_
  have he (B : Mat d) (hB : ‖ofMat B‖ ≤ √d/t) :
      ‖ofMat (B*A*B)‖ ≤ √d/t*‖ofMat A‖*(√d/t) := by
    refine (Offset.frob_product _ _).trans (mul_le_mul ?_ hB (norm_nonneg _) (by positivity))
    exact (Offset.frob_product _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left ((Spectral.norm_sub _ _).trans (add_le_add
    (he _ (U_bound g ht)) (he _ (V_bound g ht)))) hs).trans_eq ?_
  unfold frobConst
  ring

theorem grad_test (ht : 0 < t) (A : Mat d) :
    ∃ C : ℝ, Offset.Test (fun g => frobInner A (V t g)) (grad t A) C := by
  have hh : 0 ≤ frobConst d t := by unfold frobConst scale; positivity
  refine ⟨‖ofMat A‖*(√d/t)+frobConst d t*‖ofMat A‖,?_,grad_cont ht A,by positivity,?_,?_,?_⟩
  · have hv := V_cont (d := d) ht
    unfold frobInner
    fun_prop
  · intro x
    rw [Real.norm_eq_abs,← toMat_ofMat A,← inner_ofMat]
    exact (abs_real_inner_le_norm _ _).trans (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (V_bound _ ht) (norm_nonneg _)) (by positivity))
  · intro x
    refine (grad_bound ht A x).trans ?_
    refine le_trans (b := ‖ofMat A‖*(√d/t)+frobConst d t*‖ofMat A‖) (le_add_of_nonneg_left (by positivity)) ?_
    exact le_mul_of_one_le_right (by positivity) (by simp)
  · intro γ w s h
    rw [grad_inner]
    exact chain ht h A

end EllipsoidFitting.CriticalCLT.GOE.Resolvent
