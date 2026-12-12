import graph.compressed.mp_inverse_identity
import graph.mp.inverse
import graph.lifted_inverse_energy_event
import graph.mp.graph

/-!
# Lift

This module collects the following parts, each in its own section:

- `sample_frobenius_bound`: Dimension-free transfer of the actual marked sample vector
- `sample_qf_bound`: Quadratic-form transfer of the actual sample-vector response
- `polynomial_split`: Terminal graph modes through the actual compressed lift
-/

/-! ## `sample_frobenius_bound` -/

section

/-! # Dimension-free transfer of the actual marked sample vector

The Frobenius square of the real offdiagonal lift is exactly its actual
sample-Gram quadratic form. On the actual MP band it is at most four
times the sample-vector square. Polynomial responses therefore cost only
their true sample-space operator norm, with no free Gram-walk entropy.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem frobInner_offdiagLift_self {d m : ℕ} (v : Fin m→ Fin d→ℝ) (w : Fin m→ℝ) :
    frobInner (offdiagLift v w) (offdiagLift v w)=w ⬝ᵥ(offdiagGram v*ᵥw):=by
  calc
    _=frobInner (liftMap v w) (offdiagProjection d (offdiagLift v w)):=
      frob_offdiagProjection _ _
    _=frobInner (liftMap v w) (offdiagLift v w):=by
      change frobInner (liftMap v w) (offdiagProjection d (offdiagProjection d (liftMap v w)))=_
      exact congrArg (frobInner (liftMap v w)) (offdiagProjection_idempotent (liftMap v w))
    _=w ⬝ᵥconstraintMap v (offdiagLift v w):=frobInner_liftMap_left v w _
    _=_:=by rw [constraintMap_offdiagLift]

 theorem dotProduct_mulVec_self_le_l2_opNorm {m : ℕ} (A : Mat m) (w : Fin m→ℝ) :
    (A*ᵥw) ⬝ᵥ(A*ᵥw) ≤ ‖A‖^2*(w ⬝ᵥw):=by
  let x : EuclideanSpace ℝ (Fin m):=(EuclideanSpace.equiv (Fin m) ℝ).symm w
  have hn:=Matrix.l2_opNorm_mulVec A x
  change ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A*ᵥw)‖ ≤
    ‖A‖*‖(EuclideanSpace.equiv (Fin m) ℝ).symm w‖ at hn
  have hs:= (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hs
  change (∑ i,((A*ᵥw) i)^2) ≤ ‖A‖^2*(∑ i,(w i)^2) at hs
  simpa only [dotProduct,pow_two] using hs

 theorem offdiagLift_frob_le_of_mp_window {d m : ℕ} (v : Fin m→ Fin d→ℝ)
    {γ : ℝ} (_hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (w : Fin m→ℝ) :
    frobInner (offdiagLift v w) (offdiagLift v w) ≤ 4*(w ⬝ᵥw):=by
  rw [frobInner_offdiagLift_self]
  have hh:=(abs_le.mp (hG.2 w)).2
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul] at hh
  have hx : 0 ≤ w ⬝ᵥw:=by simpa using dotProduct_star_self_nonneg w
  have hs : Real.sqrt γ ≤ 1:=Real.sqrt_le_one.mpr (hγ1.trans (by norm_num))
  have hR : 1+γ+2*Real.sqrt γ*(1001/1000 : ℝ) ≤ 4:=by linarith
  have hr:=mul_le_mul_of_nonneg_right hR hx
  nlinarith only [hh,hr]

 theorem offdiagLift_mulVec_frob_le_of_mp_window {d m : ℕ} (v : Fin m→ Fin d→ℝ)
    {γ : ℝ} (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (A : Mat m) (w : Fin m→ℝ) :
    frobInner (offdiagLift v (A*ᵥw)) (offdiagLift v (A*ᵥw)) ≤
      4*‖A‖^2*(w ⬝ᵥw):=by
  exact (offdiagLift_frob_le_of_mp_window v hγ0 hγ1 hG (A*ᵥw)).trans
    ((mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le_l2_opNorm A w) (by norm_num)).trans_eq
      (by ring))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_qf_bound` -/

section

/-! # Quadratic-form transfer of the actual sample-vector response

A Frobenius-square estimate bounds every output quadratic form. Combined
with the genuine offdiagonal Gram identity this gives dimension-free
sample-polynomial transfer on the actual MP event.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem quadratic_sq_le_frobInner_self {d : ℕ} (M : Mat d) (x : Fin d→ℝ) :
    (x ⬝ᵥ(M*ᵥx))^2 ≤ frobInner M M*(x ⬝ᵥx)^2:=by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d×Fin d))
    (fun ij=>M ij.1 ij.2) (fun ij=>x ij.1*x ij.2)
  have hq : (∑ij : Fin d×Fin d,M ij.1 ij.2*(x ij.1*x ij.2))=x ⬝ᵥ(M*ᵥx):=by
    simp only [Fintype.sum_prod_type,dotProduct,Matrix.mulVec,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hM : (∑ij : Fin d×Fin d,(M ij.1 ij.2)^2)=frobInner M M:=by
    simp only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two]
  have hx : (∑ij : Fin d×Fin d,(x ij.1*x ij.2)^2)=(x ⬝ᵥx)^2:=by
    rw [Fintype.sum_prod_type]
    calc
      _=∑i,x i^2*∑j,x j^2:=by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=(∑i,x i^2)^2:=by rw [←Finset.sum_mul];ring
      _=_:=by simp only [dotProduct,pow_two]
  simpa only [hq,hM,hx] using h

 theorem QFBound_of_frobInner_self_le {d : ℕ} {M : Mat d} {r : ℝ}
    (hM : M.IsSymm) (hr : 0 ≤ r) (hF : frobInner M M ≤ r^2) : QFBound M r:=by
  refine ⟨hM,fun x=>?_⟩
  have hx : 0 ≤ x ⬝ᵥx:=by simpa using dotProduct_star_self_nonneg x
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr hx)).mp
  calc
    _=(x ⬝ᵥ(M*ᵥx))^2:=sq_abs _
    _ ≤ frobInner M M*(x ⬝ᵥx)^2:=quadratic_sq_le_frobInner_self M x
    _ ≤ r^2*(x ⬝ᵥx)^2:=mul_le_mul_of_nonneg_right hF (sq_nonneg _)
    _=(r*(x ⬝ᵥx))^2:=(mul_pow _ _ _).symm

 theorem offdiagLift_isSymm {d m : ℕ} (v : Fin m→ Fin d→ℝ) (w : Fin m→ℝ) :
    (offdiagLift v w).IsSymm:=by
  apply Matrix.IsSymm.ext
  intro i j
  symm
  change (if i=j then 0 else liftMap v w i j)=(if j=i then 0 else liftMap v w j i)
  by_cases h:i=j
  · subst j;rfl
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    exact ((liftMap_isSymm v w).apply i j).symm

 theorem offdiagLift_mulVec_qfBound_of_mp_window {d m : ℕ} (v : Fin m→ Fin d→ℝ)
    {γ : ℝ} (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (A : Mat m) (w : Fin m→ℝ)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hA : ‖A‖ ≤ C) (hw : w ⬝ᵥw ≤ r^2) :
    QFBound (offdiagLift v (A*ᵥw)) (2*C*r):=by
  apply QFBound_of_frobInner_self_le (offdiagLift_isSymm v _) (by positivity)
  have hx : 0 ≤ w ⬝ᵥw:=by simpa using dotProduct_star_self_nonneg w
  have hpow : ‖A‖^2 ≤ C^2:=pow_le_pow_left₀ (norm_nonneg _) hA _
  calc
    _ ≤ 4*‖A‖^2*(w ⬝ᵥw):=offdiagLift_mulVec_frob_le_of_mp_window v hγ0 hγ1 hG A w
    _ ≤ 4*C^2*r^2:=mul_le_mul
      (mul_le_mul_of_nonneg_left hpow (by norm_num)) hw hx (by positivity)
    _=(2*C*r)^2:=by ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `polynomial_split` -/

section

/-! # Terminal graph modes through the actual compressed lift

The constant polynomial mode is kept explicitly. The remaining polynomial
is transferred through the literal offdiagonal Gram, including diagonal
input matrices. Polynomial decay can therefore pay coarse sample-energy
losses for terminal terms without charging those losses to graph noise.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open VerticalInverse MPInverse

variable {d m : ℕ}

/-- Removing a diagonal costs at most a factor two in quadratic-form radius. -/
theorem qfBound_seedOffDiag {H : Mat d} {R : ℝ} (hH : QFBound H R) :
    QFBound (SeedAlgebra.seedOffDiag H) (2*R) := by
  have hentry (i : Fin d) : |H i i| ≤ R := by
    have hh := hH.2 (Pi.single i 1)
    simpa only [Matrix.mulVec_single_one,dotProduct,Pi.single_apply,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_one,Matrix.col_apply] using hh
  have hdiag : QFBound (Matrix.diagonal (fun i => H i i)) R := by
    refine ⟨Matrix.isSymm_diagonal _,fun x => ?_⟩
    simp only [Matrix.mulVec_diagonal,dotProduct]
    calc
      _ ≤ ∑ i,|x i*(H i i*x i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i,|H i i| *(x i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show x i*(H i i*x i)=H i i*(x i)^2 by ring,abs_mul,show |(x i)^2|=(x i)^2 from abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ i,R*(x i)^2 := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_right (hentry i) (sq_nonneg _))
      _ = _ := by simp only [Finset.mul_sum,pow_two]
  have he : SeedAlgebra.seedOffDiag H=H-Matrix.diagonal (fun i => H i i) := by
    ext i j
    by_cases hij : i=j <;> simp [SeedAlgebra.seedOffDiag,hij]
  rw [he,show 2*R=R+R by ring]
  exact hH.sub hdiag

/-- Exact full-input polynomial decomposition, including its kernel term. -/
theorem offdiagLiftConstraint_polynomial_split (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) (H : Mat d) :
    aeval (WrapTelescope.offdiagLiftConstraint v) p H=
      p.coeff 0 • H+offdiagLift v ((aeval (offdiagGram v) p.divX)*ᵥconstraintMap v H) := by
  have hp := congrArg (fun q : ℝ[X] => aeval (WrapTelescope.offdiagLiftConstraint v) q H)
    (Polynomial.X_mul_divX_add p)
  simp only [map_add,map_mul,aeval_C,aeval_X,LinearMap.add_apply,
    Module.End.mul_apply,Module.algebraMap_end_apply] at hp
  rw [offdiagLiftConstraint_polynomial_apply] at hp
  exact hp.symm.trans (add_comm _ _)

/-- With an actual nonsingular Gram, divX is exactly an inverse times the
nonconstant polynomial part. -/
theorem aeval_divX_eq_inverse_mul (G : Mat m) (hG : IsUnit G.det) (p : ℝ[X]) :
    aeval G p.divX=G⁻¹*(aeval G p-p.coeff 0 • (1 : Mat m)) := by
  have hp : G*aeval G p.divX=aeval G p-p.coeff 0 • (1 : Mat m) := by
    have h := congrArg (fun q : ℝ[X] => aeval G q) (Polynomial.X_mul_divX_add p)
    simpa only [map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
      eq_sub_iff_add_eq] using h
  rw [←hp,←Matrix.mul_assoc,Matrix.nonsing_inv_mul G hG,Matrix.one_mul]

/-- The sample-space spectral norm controls the exact divided polynomial,
with the genuine positive lower edge and a separate constant term. -/
theorem norm_aeval_divX_le_of_mp_window {G : Mat m} {γ B : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (p : ℝ[X]) (_hB : 0 ≤ B) (hp : ‖aeval G p‖ ≤ B) (h0 : |p.coeff 0| ≤ B) :
    ‖aeval G p.divX‖ ≤ 200*B := by
  rw [aeval_divX_eq_inverse_mul G (isUnit_det_of_mp_window hγ hγ1 hG)]
  have hI : ‖(1 : Mat m)‖ ≤ 1 := by
    cases isEmpty_or_nonempty (Fin m) with
    | inl hm =>
        let := hm
        have he : (1 : Mat m)=0 := Subsingleton.elim _ _
        rw [he,norm_zero]
        norm_num
    | inr hm =>
        let := hm
        exact (norm_one (α := Mat m)).le
  have hc : ‖p.coeff 0 • (1 : Mat m)‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hI (abs_nonneg _)).trans
      (by simpa only [mul_one] using h0)
  have hn := norm_inverse_le_of_mp_window hγ hγ1 hG
  calc
    _ ≤ ‖G⁻¹‖*‖aeval G p-p.coeff 0 • (1 : Mat m)‖ := norm_mul_le _ _
    _ ≤ 100*(B+B) := mul_le_mul hn ((norm_sub_le _ _).trans (add_le_add hp hc))
      (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- Coarse losses occur only after terminal polynomial decay has been paid. -/
theorem offdiagLiftConstraint_polynomial_qfBound (v : Fin m → Fin d → ℝ)
    {H : Mat d} {R B : ℝ} (hH : QFBound H R) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (p : ℝ[X]) (h0 : |p.coeff 0| ≤ B)
    (hdiv : ∀ i j,|(aeval (offdiagGram v) p.divX) i j| ≤ 200*B) :
    QFBound (aeval (WrapTelescope.offdiagLiftConstraint v) p H)
      (B*R*(1+400*(sampleSquaredNormSum v)^2)) := by
  rw [offdiagLiftConstraint_polynomial_split]
  have hb := lifted_matrix_error_qfBound v hH hR (by positivity : (0 : ℝ) ≤ 200*B)
    (aeval (offdiagGram v) p.divX) hdiv
  have ho := qfBound_seedOffDiag hb
  have hf : QFBound (offdiagLift v ((aeval (offdiagGram v) p.divX)*ᵥconstraintMap v H))
      (2*(200*B*R*(sampleSquaredNormSum v)^2)) := ho
  apply ((hH.smul (p.coeff 0)).add hf).mono
  have hm := mul_le_mul_of_nonneg_right h0 hR
  nlinarith

end EllipsoidFitting.Graph.CompressedLiftGram

end
