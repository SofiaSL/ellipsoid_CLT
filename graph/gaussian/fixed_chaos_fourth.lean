import graph.vertical.physical.pair_fiber_identity
import graph.vertical.initial.boundary.gradient

/-! # A dimension-independent fourth moment for finite Gaussian chaos -/

open MeasureTheory Polynomial
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.GaussianFixedChaos
open GaussianMehler GaussianLinearHilbertMoment GaussianCreationMoment PhysicalColumnLeverage
variable {d m : ℕ}
private abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℝ
private noncomputable def mean (d m : ℕ) : Poly m →ₗ[ℝ] ℝ where
  toFun P := ∫x,MvPolynomial.eval x P ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  map_add' P Q := by simp only [map_add];exact integral_add (integrable_iid_polynomial_eval _ _) (integrable_iid_polynomial_eval _ _)
  map_smul' c P := by simp only [MvPolynomial.smul_eval,integral_const_mul,smul_eq_mul,RingHom.id_apply]

private theorem partial_ibp (hd : 0< d) (r : Fin m) (P : Poly m) :
    mean d m (MvPolynomial.X r*P)=(d:ℝ)⁻¹*mean d m (MvPolynomial.pderiv r P) := by
  let j : Fin d := ⟨0,hd⟩
  let f := fun r : Fin m => (r,j)
  have hf : Function.Injective f := fun a b h => congrArg Prod.fst h
  let g : (Fin m → Fin d → ℝ) → (Fin m → ℝ) := fun v r => v r j
  have hg : MeasurePreserving g (gaussianSample d m) (iidGaussian (Fin m) (d:ℝ≥0)⁻¹) :=
    (measurePreserving_eval (fun _ : Fin d => iidGaussian (Fin m) (d:ℝ≥0)⁻¹) j).comp
      (measurePreserving_sampleColumnTranspose d m)
  have he (R : Poly m) : mean d m R=∫v,MvPolynomial.eval (g v) R ∂gaussianSample d m := by
    change (∫x,MvPolynomial.eval x R ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)=_
    rw [←hg.map_eq,integral_map hg.measurable.aemeasurable R.continuous_eval.aestronglyMeasurable]
  rw [he,he]
  have hi := MPInsertion.GaussianIBP.integral_sample_coordinate_mul_eval (f r) (MvPolynomial.rename f P)
  rw [MvPolynomial.pderiv_rename hf] at hi
  simpa only [MvPolynomial.eval_rename,g,f,Function.comp_def,map_mul,MvPolynomial.eval_X] using hi

private theorem adjoint (hd : 0< d) (r : Fin m) (P Q : Poly m) :
    mean d m (P*creationOperator d r Q)=(d:ℝ)⁻¹*mean d m (MvPolynomial.pderiv r P*Q) := by
  have h := partial_ibp hd r (P*Q)
  rw [MvPolynomial.pderiv_mul,map_add] at h
  simp only [creationOperator,LinearMap.coe_mk,AddHom.coe_mk,mul_sub,mul_smul_comm,map_sub,map_smul,
    smul_eq_mul]
  rw [show P*(MvPolynomial.X r*Q)=MvPolynomial.X r*(P*Q) by ring]
  linarith only [h]

private theorem eigen (d n : ℕ) (P : Poly m) (hP : P∈chaosSubmodule d n) :
    ∑r,creationOperator d r (MvPolynomial.pderiv r P)=(n:ℝ) • P := by
  apply Submodule.span_induction (p:=fun P _ => ∑r,creationOperator d r (MvPolynomial.pderiv r P)=(n:ℝ) • P) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨k,hk,rfl⟩
    have h (r : Fin m) : creationOperator d r (MvPolynomial.pderiv r (hermiteTensorPolynomial d k))=
        (k r:ℝ) • hermiteTensorPolynomial d k := by
      rw [pderiv_hermiteTensorPolynomial,map_smul]
      by_cases hr : k r=0
      · simp [hr]
      · rw [creation_hermiteTensorPolynomial]
        simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr)]
    simp_rw [h]
    rw [←Finset.sum_smul,←Nat.cast_sum,hk]
  · simp
  · intro x y hx hy ex ey
    simp only [map_add,Finset.sum_add_distrib,ex,ey,smul_add]
  · intro a x hx ex
    simp only [Derivation.map_smul,map_smul,←Finset.smul_sum,ex,smul_comm _ a]

private theorem dirichlet (hd : 0< d) (n : ℕ) (P Q : Poly m) (hQ : Q∈chaosSubmodule d n) :
    (n:ℝ)*mean d m (P*Q)=(d:ℝ)⁻¹*∑r,mean d m (MvPolynomial.pderiv r P*MvPolynomial.pderiv r Q) := by
  rw [←show mean d m (P*((n:ℝ) • Q))=(n:ℝ)*mean d m (P*Q) by simp,
    ←eigen d n Q hQ,Finset.mul_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ => adjoint hd r P _)

theorem gradient_second (hd : 0< d) (k : ℕ) (P : Poly m) (hP : P∈chaosSubmodule d k) :
    (d:ℝ)⁻¹*∑r,(∫x,MvPolynomial.eval x (MvPolynomial.pderiv r P)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)=
      (k:ℝ)*(∫x,MvPolynomial.eval x P^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) := by
  simpa only [mean,LinearMap.coe_mk,AddHom.coe_mk,map_mul,pow_two] using (dirichlet hd k P P hP).symm

theorem orthogonal (hd : 0< d) {k n : ℕ} (hne : k≠n) (P Q : Poly m)
    (hP : P∈chaosSubmodule d k) (hQ : Q∈chaosSubmodule d n) :
    (∫x,MvPolynomial.eval x P*MvPolynomial.eval x Q ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)=0 := by
  have h := dirichlet hd n P Q hQ
  have h' := dirichlet hd k Q P hP
  simp only [mul_comm (MvPolynomial.pderiv _ Q),mul_comm Q P] at h'
  have hk : (n:ℝ)≠k := by exact_mod_cast hne.symm
  have hz : (n:ℝ)*mean d m (P*Q)=(k:ℝ)*mean d m (P*Q) := h.trans h'.symm
  have hh := (mul_eq_mul_right_iff.mp hz).resolve_left hk
  simpa only [mean,LinearMap.coe_mk,AddHom.coe_mk,map_mul] using hh

private noncomputable def energy {I : Type} [Fintype I] (d : ℕ) (P : I → Poly m) (q : ℕ) : ℝ :=
  mean d m ((∑a,(P a)^2)^q)

private theorem derivative_energy {I : Type} [Fintype I] (hd : 0< d) (n : ℕ) (P : I → Poly m)
    (hP : ∀a,P a∈chaosSubmodule d n) :
    (d:ℝ)⁻¹*energy d (fun z : Fin m × I => MvPolynomial.pderiv z.1 (P z.2)) 1=
      (n:ℝ)*energy d P 1 := by
  simp only [energy,pow_one,Fintype.sum_prod_type,map_sum]
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [pow_two] using (dirichlet hd n (P i) (P i) (hP i)).symm

/-- The squared Hilbert energy of a degree-n Gaussian chaos has fourth-to-second
moment ratio bounded by 256^n independently of dimension and output rank. -/
theorem fourth (hd : 0< d) (n : ℕ) {I : Type} [Fintype I] (P : I → Poly m) (hP : ∀a,P a∈chaosSubmodule d n) :
    (∫x,(∑a,(MvPolynomial.eval x (P a))^2)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ≤
      256^n*(∫x,∑a,(MvPolynomial.eval x (P a))^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)^2 := by
  suffices h : energy d P 2≤256^n*energy d P 1^2 by
    change (∫x,MvPolynomial.eval x ((∑a,P a^2)^2) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)≤
      256^n*(∫x,MvPolynomial.eval x ((∑a,P a^2)^1) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)^2 at h
    simpa only [map_pow,map_sum,pow_one] using h
  induction n generalizing I with
  | zero =>
    have hh (i : I) (x : Fin m → ℝ) : MvPolynomial.eval x (P i)=MvPolynomial.eval 0 (P i) := by
      rw [VerticalLongNormalOccupied.eq_C_eval_of_mem_chaos_zero d (P i) (hP i) 0,MvPolynomial.eval_C,MvPolynomial.eval_C]
    simp only [energy,mean,LinearMap.coe_mk,AddHom.coe_mk,map_pow,map_sum,pow_one,hh,integral_const,probReal_univ,one_smul,pow_zero,one_mul,le_refl]
  | succ n ih =>
    let N := (n+1:ℝ)
    let D := fun z : Fin m × I => MvPolynomial.pderiv z.1 (P z.2)
    let F := fun r a => MvPolynomial.pderiv r (P a)
    have hF r a : F r a∈chaosSubmodule d n := pderiv_mem_chaosSubmodule d (n+1) _ (hP a) r
    have hD := ih D (fun z => hF z.1 z.2)
    have he r : divergencePolynomial d F r=N • P r := by simpa only [N,Nat.cast_add,Nat.cast_one,divergencePolynomial,F] using eigen d (n+1) _ (hP r)
    have h := integral_divergenceEnergy_pow_le d n F hF 2
    have hleft (x : Fin m → ℝ) : MvPolynomial.eval x (divergenceEnergyPolynomial d F)^2=
        N^4*MvPolynomial.eval x ((∑a,P a^2)^2) := by
      simp only [eval_divergenceEnergyPolynomial,he,MvPolynomial.smul_eval,mul_pow,←Finset.mul_sum,map_pow,map_sum];ring
    have hright (x : Fin m → ℝ) : MvPolynomial.eval x (fieldEnergyPolynomial F)^2=
        MvPolynomial.eval x ((∑a,D a^2)^2) := by simp only [D,F,eval_fieldEnergyPolynomial,map_pow,map_sum,Fintype.sum_prod_type];rw [Finset.sum_comm]
    simp_rw [hleft,hright] at h
    rw [integral_const_mul] at h
    change N^4*energy d P 2≤(8*(2:ℝ)*N/d)^2*energy d D 2 at h
    have hG := derivative_energy hd (n+1) P hP
    simp only [Nat.cast_add,Nat.cast_one] at hG
    change (d:ℝ)⁻¹*energy d D 1=N*energy d P 1 at hG
    have hmul := mul_le_mul_of_nonneg_left hD (sq_nonneg (8*(2:ℝ)*N/d))
    have hmain := h.trans hmul
    have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
    have hN : 0< N := by dsimp [N];positivity
    have hEq : (8*(2:ℝ)*N/d)^2*(256^n*energy d D 1^2)=N^4*(256^(n+1)*energy d P 1^2) := by
      have ee : energy d D 1=d*(N*energy d P 1) := by rw [←hG];field_simp
      rw [ee,pow_succ];field_simp;ring
    exact le_of_mul_le_mul_left (hmain.trans_eq hEq) (pow_pos hN _)

private theorem mean_mono {P Q : Poly m} (hle : ∀x,MvPolynomial.eval x P≤ MvPolynomial.eval x Q) :
    mean d m P ≤ mean d m Q :=
  integral_mono (integrable_iid_polynomial_eval _ _) (integrable_iid_polynomial_eval _ _) hle

theorem fourth_add (hd : 0< d) {k n L : ℕ} (hkn : k≠n) (hk : k≤ L) (hn : n≤ L)
    {I : Type} [Fintype I] (P Q : I → Poly m)
    (hP : ∀a,P a∈chaosSubmodule d k) (hQ : ∀a,Q a∈chaosSubmodule d n) :
    (∫x,(∑a,(MvPolynomial.eval x (P a+Q a))^2)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ≤
      8*256^L*(∫x,∑a,(MvPolynomial.eval x (P a+Q a))^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)^2 := by
  let U := ∑a,P a^2
  let V := ∑a,Q a^2
  let W := ∑a,(P a+Q a)^2
  have hZ (a : I) : mean d m (P a*Q a)=0 := by
    simpa only [mean,LinearMap.coe_mk,AddHom.coe_mk,map_mul] using orthogonal hd hkn _ _ (hP a) (hQ a)
  have hE : mean d m W=mean d m U+mean d m V := by
    simp only [W,U,V,map_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [show (P a+Q a)^2=P a^2+Q a^2+(2:ℝ) • (P a*Q a) by simp only [MvPolynomial.smul_eq_C_mul,map_ofNat];ring,
      map_add,map_add,map_smul,hZ,smul_zero,add_zero]
  have hpoint (x : Fin m → ℝ) : MvPolynomial.eval x W≤2*(MvPolynomial.eval x U+MvPolynomial.eval x V) := by
    simp only [W,U,V,map_sum,map_pow,map_add,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _;nlinarith only [sq_nonneg (MvPolynomial.eval x (P a)-MvPolynomial.eval x (Q a))]
  have hW (x : Fin m → ℝ) : 0≤ MvPolynomial.eval x W := by simp only [W,map_sum,map_pow];positivity
  have hle (x : Fin m → ℝ) : MvPolynomial.eval x (W^2)≤ MvPolynomial.eval x ((8:ℝ) • (U^2+V^2)) := by
    simp only [MvPolynomial.smul_eval,map_add,map_pow]
    have hh := pow_le_pow_left₀ (hW x) (hpoint x) 2
    nlinarith only [hh,sq_nonneg (MvPolynomial.eval x U-MvPolynomial.eval x V)]
  have hu := fourth hd k P hP
  have hv := fourth hd n Q hQ
  have ha (P : I → Poly m) (q : ℕ) : mean d m ((∑a,P a^2)^q)=
      ∫x,(∑a,(MvPolynomial.eval x (P a))^2)^q ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹ := by
    change (∫x,MvPolynomial.eval x ((∑a,P a^2)^q) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)=_
    simp only [map_pow,map_sum]
  have ha' (P : I → Poly m) : mean d m (∑a,P a^2)=
      ∫x,∑a,(MvPolynomial.eval x (P a))^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹ := by simpa only [pow_one] using ha P 1
  rw [←ha,←ha'] at hu hv ⊢
  change mean d m (W^2)≤8*256^L*mean d m W^2
  rw [hE]
  have hb := mean_mono (d:=d) hle
  rw [map_smul,map_add,smul_eq_mul] at hb
  change mean d m (U^2)≤256^k*mean d m U^2 at hu
  change mean d m (V^2)≤256^n*mean d m V^2 at hv
  have hk' := hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤256) hk) (sq_nonneg _))
  have hn' := hv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤256) hn) (sq_nonneg _))
  have hpos (P : I → Poly m) : 0 ≤ mean d m (∑a,P a^2) := by rw [ha'];exact integral_nonneg fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : 0≤256^L*mean d m U*mean d m V := mul_nonneg (mul_nonneg (by positivity) (hpos P)) (hpos Q)
  nlinarith only [hb,hk',hn',hz]

end EllipsoidFitting.Graph.GaussianFixedChaos
