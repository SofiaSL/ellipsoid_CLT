import graph.projected.identity
import Mathlib.Algebra.QuadraticDiscriminant
import graph.offdiag.graph_terminal_decay

/-!
# Regularized projection, its variational identity, and the exact deleted-row update.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse

variable {d m : ℕ}

noncomputable def ridgeGram (v : Fin m → Fin d → ℝ) (lam : ℝ) : Mat m :=
  gramMatrix v+lam • (1 : Mat m)

noncomputable def ridgeCoefficients (v : Fin m → Fin d → ℝ) (lam : ℝ) : Fin m → ℝ :=
  (ridgeGram v lam)⁻¹ *ᵥ sampleNormVector v

noncomputable def ridgeResidual (v : Fin m → Fin d → ℝ) (lam : ℝ) : Mat d :=
  (1 : Mat d)-liftMap v (ridgeCoefficients v lam)

noncomputable def ridgeTrace (v : Fin m → Fin d → ℝ) (lam : ℝ) : ℝ :=
  (ridgeResidual v lam).trace

noncomputable def cappedRidgeResidual (v : Fin m → Fin d → ℝ) (lam : ℝ) : Mat d :=
  (8192/(8192+ridgeTrace v lam)) • ridgeResidual v lam

theorem ridgeGram_loewnerLB (v : Fin m → Fin d → ℝ) {lam : ℝ} (_hlam : 0≤ lam) :
    LoewnerLB (ridgeGram v lam) lam := by
  refine ⟨(gramMatrix_isSymm v).add (Matrix.isSymm_one.smul _),fun x=>?_⟩
  rw [ridgeGram,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  have hh : 0≤ x ⬝ᵥ (gramMatrix v*ᵥ x) := by
    rw [←frobInner_liftMap_liftMap]
    exact frobInner_self_nonneg _
  linarith only [hh]

theorem ridgeGram_isUnit_det (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    IsUnit (ridgeGram v lam).det :=
  isUnit_det_of_LoewnerLB (ridgeGram_loewnerLB v hlam.le) hlam

theorem ridgeGram_inverse_norm_le (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    ‖(ridgeGram v lam)⁻¹‖≤ lam⁻¹ :=
  norm_inverse_le_of_LoewnerLB (ridgeGram_loewnerLB v hlam.le) hlam

theorem ridgeCoefficients_equation (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    gramMatrix v*ᵥridgeCoefficients v lam+lam • ridgeCoefficients v lam=sampleNormVector v := by
  have hh : ridgeGram v lam*ᵥridgeCoefficients v lam=sampleNormVector v := by
    rw [ridgeCoefficients,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (ridgeGram_isUnit_det v hlam),Matrix.one_mulVec]
  simpa only [ridgeGram,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] using hh

theorem ridgeResidual_constraint (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    constraintMap v (ridgeResidual v lam)=lam • ridgeCoefficients v lam := by
  rw [ridgeResidual,map_sub,constraintMap_liftMap,←sampleNormVector_eq_constraint_one]
  have hh:=ridgeCoefficients_equation v hlam
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hh.symm)

theorem ridgeResidual_isSymm (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    (ridgeResidual v lam).IsSymm :=
  Matrix.isSymm_one.sub (EllipsoidFitting.liftMap_isSymm v _)

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse

variable {d m : ℕ}

private theorem ridge_frob_sub_left (X Y Z : Mat d) :
    frobInner (X-Y) Z=frobInner X Z-frobInner Y Z := by
  rw [frobInner_comm,frobInner_sub_right,frobInner_comm Z X,frobInner_comm Z Y]

private theorem ridge_frob_sub_self (X Y : Mat d) :
    frobInner (X-Y) (X-Y)=frobInner X X-2*frobInner X Y+frobInner Y Y := by
  rw [ridge_frob_sub_left]
  simp only [frobInner_sub_right,frobInner_comm Y X]
  ring

theorem ridge_residual_objective_identity (v : Fin m → Fin d → ℝ)
    (Z : Mat d) (w : Fin m → ℝ) (lam : ℝ)
    (hA : constraintMap v (Z-liftMap v w)=lam • w) :
    frobInner (Z-liftMap v w) (Z-liftMap v w)+lam*(w ⬝ᵥ w)=
      frobInner Z (Z-liftMap v w) := by
  calc
    _=frobInner ((Z-liftMap v w)+liftMap v w) (Z-liftMap v w) := by
      rw [frobInner_add_left,frobInner_liftMap_left,hA,dotProduct_smul,smul_eq_mul]
    _=_ := by rw [sub_add_cancel]

theorem ridge_residual_objective_decomposition (v : Fin m → Fin d → ℝ)
    (Z : Mat d) (w z : Fin m → ℝ) (lam : ℝ)
    (hA : constraintMap v (Z-liftMap v w)=lam • w) :
    frobInner (Z-liftMap v z) (Z-liftMap v z)+lam*(z ⬝ᵥ z)=
      frobInner Z (Z-liftMap v w)+
        frobInner (liftMap v (z-w)) (liftMap v (z-w))+lam*((z-w) ⬝ᵥ (z-w)) := by
  have he : Z-liftMap v z=(Z-liftMap v w)-liftMap v (z-w) := by
    rw [map_sub]
    abel
  have hc : frobInner (Z-liftMap v w) (liftMap v (z-w))=lam*(w ⬝ᵥ (z-w)) := by
    rw [frobInner_liftMap_right,hA,smul_dotProduct,smul_eq_mul]
  rw [he,ridge_frob_sub_self,←ridge_residual_objective_identity v Z w lam hA,hc]
  simp only [sub_dotProduct,dotProduct_sub]
  rw [dotProduct_comm z w]
  ring

theorem ridge_residual_variational_le (v : Fin m → Fin d → ℝ)
    (Z : Mat d) (w z : Fin m → ℝ) {lam : ℝ} (hlam : 0≤ lam)
    (hA : constraintMap v (Z-liftMap v w)=lam • w) :
    frobInner Z (Z-liftMap v w)≤
      frobInner (Z-liftMap v z) (Z-liftMap v z)+lam*(z ⬝ᵥ z) := by
  rw [ridge_residual_objective_decomposition v Z w z lam hA]
  have h1:=frobInner_self_nonneg (liftMap v (z-w))
  have h2 : 0≤ lam*((z-w) ⬝ᵥ (z-w)) :=
    mul_nonneg hlam (by simpa using dotProduct_star_self_nonneg (z-w))
  linarith only [h1,h2]

theorem ridgeTrace_objective_identity (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    ridgeTrace v lam=frobInner (ridgeResidual v lam) (ridgeResidual v lam)+
      lam*(ridgeCoefficients v lam ⬝ᵥ ridgeCoefficients v lam) := by
  have hh:=ridge_residual_objective_identity v (1 : Mat d) (ridgeCoefficients v lam) lam
    (ridgeResidual_constraint v hlam)
  change frobInner (ridgeResidual v lam) (ridgeResidual v lam)+
    lam*(ridgeCoefficients v lam ⬝ᵥ ridgeCoefficients v lam)=
      frobInner (1 : Mat d) (ridgeResidual v lam) at hh
  rw [frobInner_one_left] at hh
  exact hh.symm

theorem ridgeTrace_nonneg (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    0≤ ridgeTrace v lam := by
  rw [ridgeTrace_objective_identity v hlam]
  exact add_nonneg (frobInner_self_nonneg _)
    (mul_nonneg hlam.le (by simpa using dotProduct_star_self_nonneg (ridgeCoefficients v lam)))

theorem ridgeTrace_le_wishart (v : Fin m → Fin d → ℝ) (hm : m≠0)
    {lam : ℝ} (hlam : 0< lam) :
    ridgeTrace v lam≤ WishartProjection.wishartStatistic v+lam*((d : ℝ)^2/(m : ℝ)) := by
  let z : Fin m → ℝ:=((d : ℝ)/(m : ℝ)) • (1 : Fin m → ℝ)
  have hh:=ridge_residual_variational_le v (1 : Mat d) (ridgeCoefficients v lam) z hlam.le
    (ridgeResidual_constraint v hlam)
  have hres : (1 : Mat d)-liftMap v z=WishartProjection.wishartError v := by
    simp only [z,map_smul,WishartProjection.wishartError]
  have hz : z ⬝ᵥ z=(d : ℝ)^2/(m : ℝ) := by
    have hm0 : (m : ℝ)≠0 := Nat.cast_ne_zero.mpr hm
    simp only [z,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    have he : (1 : Fin m → ℝ) ⬝ᵥ (1 : Fin m → ℝ)=(m : ℝ) := by simp [dotProduct]
    rw [he]
    field_simp [hm0]
  rw [←ridgeResidual,frobInner_one_left,←ridgeTrace,hres,
    WishartProjection.wishartError_frob_eq hm,hz] at hh
  exact hh

theorem ridgeTrace_le_4104 (v : Fin m → Fin d → ℝ)
    (hd : 0< d) (hm : (d : ℝ)^2/8≤(m : ℝ))
    (hstat : WishartProjection.wishartStatistic v≤4096)
    {lam : ℝ} (hlam : 0< lam) (hlam1 : lam≤1) : ridgeTrace v lam≤4104 := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  have hmR : (0 : ℝ) < m := by nlinarith only [hm,sq_pos_of_pos hdR]
  have hm0 : m≠0 := by exact_mod_cast hmR.ne'
  have hratio : (d : ℝ)^2/(m : ℝ)≤8 :=
    (div_le_iff₀ hmR).mpr (by linarith only [hm])
  have hh:=ridgeTrace_le_wishart v hm0 hlam
  have hl:=mul_le_mul_of_nonneg_left hratio hlam.le
  nlinarith only [hh,hl,hstat,hlam1]

theorem ridgeResidual_sub_projected_identity (v : Fin m → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) {lam : ℝ} (hlam : 0< lam) :
    ridgeResidual v lam-projPerp v (1 : Mat d)=
      lam • liftMap v ((gramMatrix v)⁻¹ *ᵥridgeCoefficients v lam) := by
  have hzero : projPerp v (liftMap v (ridgeCoefficients v lam))=0 := by
    rw [projPerp_apply,projS_liftMap v hM,sub_self]
  have hp : projPerp v (ridgeResidual v lam)=projPerp v (1 : Mat d) := by
    rw [ridgeResidual,map_sub,hzero,sub_zero]
  have hh:=projS_add_projPerp v (ridgeResidual v lam)
  rw [hp] at hh
  have he : ridgeResidual v lam-projPerp v (1 : Mat d)=projS v (ridgeResidual v lam) := by
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hh.symm)
  rw [he,projS_apply,ridgeResidual_constraint v hlam,Matrix.mulVec_smul,map_smul]

private theorem ridge_inverse_quadratic_le (M : Mat m) (w : Fin m → ℝ)
    (hnorm : ‖M‖≤100) : w ⬝ᵥ (M*ᵥ w)≤100*(w ⬝ᵥ w) := by
  have hw : 0≤ w ⬝ᵥ w := by simpa using dotProduct_star_self_nonneg w
  have hcs : (w ⬝ᵥ (M*ᵥ w))^2≤(w ⬝ᵥ w)*((M*ᵥ w) ⬝ᵥ (M*ᵥ w)) := by
    simpa only [dotProduct,pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) w (M*ᵥ w)
  have hn2 : ‖M‖^2≤10000 := by nlinarith only [hnorm,norm_nonneg M]
  have hm:=(dotProduct_mulVec_self_le_l2_opNorm M w).trans
    (mul_le_mul_of_nonneg_right hn2 hw)
  have hh:=hcs.trans (mul_le_mul_of_nonneg_left hm hw)
  have hab : |w ⬝ᵥ (M*ᵥ w)|≤100*(w ⬝ᵥ w) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤100*(w ⬝ᵥ w))).mp
    rw [sq_abs]
    nlinarith only [hh]
  exact (le_abs_self _).trans hab

theorem ridgeResidual_projected_identity_frob_le (v : Fin m → Fin d → ℝ)
    (hM : LoewnerLB (gramMatrix v) (1/100 : ℝ))
    {lam : ℝ} (hlam : 0< lam) :
    frobInner (ridgeResidual v lam-projPerp v (1 : Mat d))
      (ridgeResidual v lam-projPerp v (1 : Mat d))≤100*lam*ridgeTrace v lam := by
  have hunit:=isUnit_det_of_LoewnerLB hM (by norm_num)
  have hn : ‖(gramMatrix v)⁻¹‖≤100 := by
    simpa using norm_inverse_le_of_LoewnerLB hM (by norm_num)
  let w:=ridgeCoefficients v lam
  have he : frobInner (liftMap v ((gramMatrix v)⁻¹*ᵥ w))
      (liftMap v ((gramMatrix v)⁻¹*ᵥ w))=w ⬝ᵥ((gramMatrix v)⁻¹*ᵥ w) := by
    rw [frobInner_liftMap_liftMap,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit,Matrix.one_mulVec,dotProduct_comm]
  have htrace:=ridgeTrace_objective_identity v hlam
  have henergy : lam*(w ⬝ᵥ w)≤ ridgeTrace v lam := by
    have hh:=frobInner_self_nonneg (ridgeResidual v lam)
    linarith only [htrace,hh]
  have hq:=ridge_inverse_quadratic_le ((gramMatrix v)⁻¹) w hn
  rw [ridgeResidual_sub_projected_identity v hunit hlam,frobInner_smul_left,
    frobInner_comm,frobInner_smul_left,frobInner_comm,he]
  calc
    _≤ lam*(lam*(100*(w ⬝ᵥ w))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hlam.le) hlam.le
    _=100*lam*(lam*(w ⬝ᵥ w)) := by ring
    _≤100*lam*ridgeTrace v lam :=
      mul_le_mul_of_nonneg_left henergy (by positivity)

theorem ridgeResidual_projected_identity_qfBound (v : Fin m → Fin d → ℝ)
    (hM : LoewnerLB (gramMatrix v) (1/100 : ℝ))
    (hd : 0< d) (hm : (d : ℝ)^2/8≤(m : ℝ))
    (hstat : WishartProjection.wishartStatistic v≤4096)
    {lam : ℝ} (hlam : 0< lam) (hlam1 : lam≤1) :
    QFBound (ridgeResidual v lam-projPerp v (1 : Mat d)) (641*Real.sqrt lam) := by
  apply QFBound_of_frobInner_self_le
    ((ridgeResidual_isSymm v lam).sub (by
      rw [projPerp_apply,projS_apply]
      exact Matrix.isSymm_one.sub (EllipsoidFitting.liftMap_isSymm v _))) (by positivity)
  have hh:=(ridgeResidual_projected_identity_frob_le v hM hlam).trans
    (mul_le_mul_of_nonneg_left (ridgeTrace_le_4104 v hd hm hstat hlam hlam1)
      (by positivity : 0≤100*lam))
  have hs:=Real.sq_sqrt hlam.le
  nlinarith only [hh,hs,hlam.le]

theorem ridge_fullGram_loewnerLB_of_traceFree_window (hd : d≠0)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    LoewnerLB (gramMatrix v) (1/100 : ℝ) := by
  let R:=2*Real.sqrt γ*(1001/1000 : ℝ)
  have hR : 0≤ R := by dsimp [R];positivity
  have hgap : (1/100 : ℝ)≤1+γ-R :=
    mp_window_lower_bound hγ hγ1 (by
      rw [show 1+γ-R-(1+γ) = -R by ring,abs_neg,abs_of_nonneg hR])
  have hbase : LoewnerLB (traceFreeGram v) (1/100 : ℝ) := by
    refine ⟨traceFreeGram_isSymm v,fun x=>?_⟩
    have hquad : -(R*(x ⬝ᵥx))≤ x ⬝ᵥ((traceFreeGram v-(1+γ) • (1 : Mat m))*ᵥx) :=
      (abs_le.mp (hB.2 x)).1
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
      dotProduct_smul,smul_eq_mul] at hquad
    have hx : 0≤ x ⬝ᵥx := by simpa using dotProduct_star_self_nonneg x
    have hh:=mul_le_mul_of_nonneg_right hgap hx
    nlinarith only [hquad,hh]
  refine ⟨gramMatrix_isSymm v,fun x=>?_⟩
  rw [gramMatrix_eq_traceFreeGram_add_rankOne hd,Matrix.add_mulVec,
    Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    Matrix.vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul]
  have hx:=hbase.2 x
  have hn : 0≤(d : ℝ)⁻¹*(sampleNormVector v ⬝ᵥx)^2 := by positivity
  rw [dotProduct_comm x (sampleNormVector v)]
  nlinarith only [hx,hn]

theorem ridgeResidual_projected_identity_qfBound_of_traceFree_window
    (v : Fin m → Fin d → ℝ) (hd : 0< d)
    (hm : (d : ℝ)^2/8≤(m : ℝ))
    (hstat : WishartProjection.wishartStatistic v≤4096)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    {lam : ℝ} (hlam : 0< lam) (hlam1 : lam≤1) :
    QFBound (ridgeResidual v lam-projPerp v (1 : Mat d)) (641*Real.sqrt lam) :=
  ridgeResidual_projected_identity_qfBound v
    (ridge_fullGram_loewnerLB_of_traceFree_window hd.ne' v hγ hγ1 hB)
    hd hm hstat hlam hlam1

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse

variable {d m : ℕ}

noncomputable def ridgeMap (v : Fin m → Fin d → ℝ) (lam : ℝ) : Mat d →ₗ[ℝ] Mat d :=
  LinearMap.id-(liftMap v).comp ((Matrix.mulVecLin (ridgeGram v lam)⁻¹).comp (constraintMap v))

theorem ridgeMap_apply (v : Fin m → Fin d → ℝ) (lam : ℝ) (Z : Mat d) :
    ridgeMap v lam Z=Z-liftMap v ((ridgeGram v lam)⁻¹*ᵥconstraintMap v Z) := rfl

theorem ridgeMap_one (v : Fin m → Fin d → ℝ) (lam : ℝ) :
    ridgeMap v lam (1 : Mat d)=ridgeResidual v lam := by
  rw [ridgeMap_apply,ridgeResidual,ridgeCoefficients,sampleNormVector_eq_constraint_one]

theorem ridgeMap_constraint (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam)
    (Z : Mat d) : constraintMap v (ridgeMap v lam Z)=
      lam • ((ridgeGram v lam)⁻¹*ᵥconstraintMap v Z) := by
  let w:=(ridgeGram v lam)⁻¹*ᵥconstraintMap v Z
  have hh : gramMatrix v*ᵥw+lam • w=constraintMap v Z := by
    have he : ridgeGram v lam*ᵥw=constraintMap v Z := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (ridgeGram_isUnit_det v hlam),
        Matrix.one_mulVec]
    simpa only [ridgeGram,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] using he
  rw [ridgeMap_apply,map_sub,constraintMap_liftMap]
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hh.symm)

noncomputable def ridgeNormal (v : Fin m → Fin d → ℝ) (lam : ℝ) : Mat d →ₗ[ℝ] Mat d :=
  lam • LinearMap.id+(liftMap v).comp (constraintMap v)

theorem ridgeNormal_apply (v : Fin m → Fin d → ℝ) (lam : ℝ) (Z : Mat d) :
    ridgeNormal v lam Z=lam • Z+liftMap v (constraintMap v Z) := rfl

theorem ridgeMap_normal (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam)
    (Z : Mat d) : ridgeNormal v lam (ridgeMap v lam Z)=lam • Z := by
  rw [ridgeNormal_apply,ridgeMap_constraint v hlam,map_smul,ridgeMap_apply]
  module

theorem ridgeNormal_injective (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam) :
    Function.Injective (ridgeNormal v lam) := by
  intro X Y hXY
  have hz : ridgeNormal v lam (X-Y)=0 := by rw [map_sub,hXY,sub_self]
  have he:=congrArg (fun A=>frobInner (X-Y) A) hz
  rw [ridgeNormal_apply,frobInner_add_right,frobInner_liftMap_right] at he
  have hs : frobInner (X-Y) (lam • (X-Y))=lam*frobInner (X-Y) (X-Y) := by
    rw [frobInner_comm,frobInner_smul_left,frobInner_comm]
  rw [hs] at he
  have hzero : frobInner (X-Y) (0 : Mat d)=0 := by simp [frobInner]
  rw [hzero] at he
  have hp : 0≤ constraintMap v (X-Y) ⬝ᵥconstraintMap v (X-Y) := by
    simpa using dotProduct_star_self_nonneg (constraintMap v (X-Y))
  have hh : lam*frobInner (X-Y) (X-Y)≤0 := by linarith only [he,hp]
  have hf : frobInner (X-Y) (X-Y)=0 :=
    le_antisymm (le_of_mul_le_mul_left (by simpa only [mul_zero] using hh) hlam)
      (frobInner_self_nonneg _)
  exact sub_eq_zero.mp (frobInner_self_eq_zero_iff.mp hf)

theorem ridgeMap_unique (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam)
    (Z X : Mat d) (hX : ridgeNormal v lam X=lam • Z) : X=ridgeMap v lam Z :=
  ridgeNormal_injective v hlam (hX.trans (ridgeMap_normal v hlam Z).symm)

theorem ridgeMap_isSymm (v : Fin m → Fin d → ℝ) (lam : ℝ) {Z : Mat d}
    (hZ : Z.IsSymm) : (ridgeMap v lam Z).IsSymm := by
  rw [ridgeMap_apply]
  exact hZ.sub (EllipsoidFitting.liftMap_isSymm v _)

theorem ridgeMap_selfAdjoint (v : Fin m → Fin d → ℝ) (lam : ℝ) (X Y : Mat d) :
    frobInner (ridgeMap v lam X) Y=frobInner X (ridgeMap v lam Y) := by
  have hsym : ((ridgeGram v lam)⁻¹)ᵀ=(ridgeGram v lam)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    exact ((gramMatrix_isSymm v).add (Matrix.isSymm_one.smul _)).eq
  have hdot (a b : Fin m → ℝ) : ((ridgeGram v lam)⁻¹*ᵥa) ⬝ᵥb=
      a ⬝ᵥ((ridgeGram v lam)⁻¹*ᵥb) := by
    rw [dotProduct_mulVec,←Matrix.mulVec_transpose,hsym,dotProduct_comm]
  simp only [ridgeMap_apply]
  rw [frobInner_comm,frobInner_sub_right,frobInner_comm Y X,
    frobInner_comm Y (liftMap v _),frobInner_liftMap_left,
    frobInner_sub_right,frobInner_liftMap_right,hdot]

theorem ridgeMap_objective_identity (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) (Z : Mat d) :
    frobInner (ridgeMap v lam Z) (ridgeMap v lam Z)+
      lam*(((ridgeGram v lam)⁻¹*ᵥconstraintMap v Z) ⬝ᵥ
        ((ridgeGram v lam)⁻¹*ᵥconstraintMap v Z))=frobInner Z (ridgeMap v lam Z) :=
  ridge_residual_objective_identity v Z _ lam (ridgeMap_constraint v hlam Z)

theorem ridgeMap_positive (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0< lam)
    (Z : Mat d) : 0≤ frobInner Z (ridgeMap v lam Z) := by
  rw [←ridgeMap_objective_identity v hlam Z]
  exact add_nonneg (frobInner_self_nonneg _) (mul_nonneg hlam.le
    (by simpa using dotProduct_star_self_nonneg ((ridgeGram v lam)⁻¹*ᵥconstraintMap v Z)))

theorem ridgeMap_frob_contraction (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) (Z : Mat d) :
    frobInner (ridgeMap v lam Z) (ridgeMap v lam Z)≤ frobInner Z Z := by
  have h1:=ridgeMap_objective_identity v hlam Z
  have hp : 0≤ lam*(((ridgeGram v lam)⁻¹*ᵥconstraintMap v Z) ⬝ᵥ
      ((ridgeGram v lam)⁻¹*ᵥconstraintMap v Z)) :=
    mul_nonneg hlam.le (Finset.sum_nonneg (fun _ _=>mul_self_nonneg _))
  have hle : frobInner (ridgeMap v lam Z) (ridgeMap v lam Z)≤
      frobInner Z (ridgeMap v lam Z) := by linarith only [h1,hp]
  have ha:=frobInner_self_nonneg (ridgeMap v lam Z)
  have hc:=CompressedLiftGram.frobInner_sq_le_self_mul_self Z (ridgeMap v lam Z)
  have hs:=(pow_le_pow_left₀ ha hle 2).trans hc
  by_cases hz : frobInner (ridgeMap v lam Z) (ridgeMap v lam Z)=0
  · rw [hz]
    exact frobInner_self_nonneg Z
  · have hpos:=lt_of_le_of_ne ha (Ne.symm hz)
    rw [pow_two] at hs
    exact le_of_mul_le_mul_right hs hpos

theorem ridgeMap_cauchySchwarz (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0< lam) (X Y : Mat d) :
    (frobInner X (ridgeMap v lam Y))^2≤
      frobInner X (ridgeMap v lam X)*frobInner Y (ridgeMap v lam Y) := by
  have hpoly : ∀ t : ℝ,0≤ frobInner Y (ridgeMap v lam Y)*(t*t)+
      (2*frobInner X (ridgeMap v lam Y))*t+frobInner X (ridgeMap v lam X) := by
    intro t
    have hh:=ridgeMap_positive v hlam (X+t • Y)
    simp only [map_add,map_smul,frobInner_add_left,frobInner_add_right,frobInner_smul_left] at hh
    have hs (A B : Mat d) : frobInner A (t • B)=t*frobInner A B := by
      rw [frobInner_comm,frobInner_smul_left,frobInner_comm B A]
    simp only [hs] at hh
    have hcross : frobInner Y (ridgeMap v lam X)=frobInner X (ridgeMap v lam Y) :=
      (frobInner_comm _ _).trans (ridgeMap_selfAdjoint v lam X Y)
    rw [hcross] at hh
    convert hh using 1
    ring
  have hh:=discrim_le_zero hpoly
  unfold discrim at hh
  nlinarith only [hh]

noncomputable def ridgeDeleteRow (v : Fin m → Fin d → ℝ) (i : Fin m) :
    Fin m → Fin d → ℝ := Function.update v i 0

theorem ridge_frob_rankOne (x : Fin d → ℝ) (Z : Mat d) :
    frobInner (vecMulVec x x) Z=x ⬝ᵥ (Z*ᵥx) := by
  simp only [frobInner_eq_sum,Matrix.vecMulVec_apply,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem ridgeNormal_deleteRow (v : Fin m → Fin d → ℝ) (i : Fin m)
    (lam : ℝ) (Z : Mat d) :
    ridgeNormal v lam Z=ridgeNormal (ridgeDeleteRow v i) lam Z+
      frobInner (vecMulVec (v i) (v i)) Z • vecMulVec (v i) (v i) := by
  have hterm (j : Fin m) :
      constraintMap v Z j • vecMulVec (v j) (v j)=
      constraintMap (ridgeDeleteRow v i) Z j •
        vecMulVec (ridgeDeleteRow v i j) (ridgeDeleteRow v i j)+
      (if j=i then constraintMap v Z i • vecMulVec (v i) (v i) else 0) := by
    by_cases hj : j=i
    · subst j
      simp [ridgeDeleteRow,constraintMap_apply]
    · simp [ridgeDeleteRow,constraintMap_apply,hj]
  have hl : liftMap v (constraintMap v Z)=
      liftMap (ridgeDeleteRow v i) (constraintMap (ridgeDeleteRow v i) Z)+
        constraintMap v Z i • vecMulVec (v i) (v i) := by
    rw [liftMap_apply,liftMap_apply]
    calc
      _=∑j : Fin m,(constraintMap (ridgeDeleteRow v i) Z j •
          vecMulVec (ridgeDeleteRow v i j) (ridgeDeleteRow v i j)+
          (if j=i then constraintMap v Z i • vecMulVec (v i) (v i) else 0)) :=
        Finset.sum_congr rfl (fun j _=>hterm j)
      _=_ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [ridgeNormal_apply,ridgeNormal_apply,hl,ridge_frob_rankOne,constraintMap_apply]
  abel

theorem ridgeMap_deleted_row_update (v : Fin m → Fin d → ℝ) (i : Fin m)
    {lam : ℝ} (hlam : 0< lam) (Z : Mat d) :
    ridgeMap v lam Z=ridgeMap (ridgeDeleteRow v i) lam Z-
      (frobInner (vecMulVec (v i) (v i)) (ridgeMap (ridgeDeleteRow v i) lam Z)/
        (lam+frobInner (vecMulVec (v i) (v i))
          (ridgeMap (ridgeDeleteRow v i) lam (vecMulVec (v i) (v i))))) •
      ridgeMap (ridgeDeleteRow v i) lam (vecMulVec (v i) (v i)) := by
  let A:=vecMulVec (v i) (v i)
  let v0:=ridgeDeleteRow v i
  let q:=frobInner A (ridgeMap v0 lam Z)
  let s:=frobInner A (ridgeMap v0 lam A)
  let a:=q/(lam+s)
  have hs : 0 ≤ s := ridgeMap_positive v0 hlam A
  have hden : lam+s≠0 := ne_of_gt (by linarith only [hlam,hs])
  have hcoef : q-a*s=a*lam := by
    dsimp only [a]
    field_simp [hden]
    ring
  change ridgeMap v lam Z=ridgeMap v0 lam Z-a • ridgeMap v0 lam A
  symm
  apply ridgeMap_unique v hlam Z
  rw [ridgeNormal_deleteRow,map_sub,map_smul,ridgeMap_normal v0 hlam Z,
    ridgeMap_normal v0 hlam A,frobInner_sub_right]
  have hsmul : frobInner A (a • ridgeMap v0 lam A)=a*s := by
    rw [frobInner_comm,frobInner_smul_left,frobInner_comm]
  change lam • Z-a • (lam • A)+(q-frobInner A (a • ridgeMap v0 lam A)) • A=lam • Z
  rw [hsmul,hcoef,smul_smul]
  module

theorem ridgeResidual_deleted_row_update (v : Fin m → Fin d → ℝ) (i : Fin m)
    {lam : ℝ} (hlam : 0< lam) :
    ridgeResidual v lam=ridgeResidual (ridgeDeleteRow v i) lam-
      (frobInner (vecMulVec (v i) (v i)) (ridgeResidual (ridgeDeleteRow v i) lam)/
        (lam+frobInner (vecMulVec (v i) (v i))
          (ridgeMap (ridgeDeleteRow v i) lam (vecMulVec (v i) (v i))))) •
      ridgeMap (ridgeDeleteRow v i) lam (vecMulVec (v i) (v i)) := by
  simpa only [ridgeMap_one] using ridgeMap_deleted_row_update v i hlam (1 : Mat d)

theorem ridgeTrace_deleted_row_update (v : Fin m → Fin d → ℝ) (i : Fin m)
    {lam : ℝ} (hlam : 0< lam) :
    ridgeTrace v lam=ridgeTrace (ridgeDeleteRow v i) lam-
      (frobInner (vecMulVec (v i) (v i)) (ridgeResidual (ridgeDeleteRow v i) lam))^2/
        (lam+frobInner (vecMulVec (v i) (v i))
          (ridgeMap (ridgeDeleteRow v i) lam (vecMulVec (v i) (v i)))) := by
  let A:=vecMulVec (v i) (v i)
  let v0:=ridgeDeleteRow v i
  have ht : (ridgeMap v0 lam A).trace=frobInner A (ridgeResidual v0 lam) := by
    rw [←frobInner_one_left,←ridgeMap_selfAdjoint v0 lam (1 : Mat d) A,
      ridgeMap_one,frobInner_comm]
  unfold ridgeTrace
  rw [ridgeResidual_deleted_row_update v i hlam,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,ht]
  ring

theorem ridge_deleted_row_weighted_cauchy (v : Fin m → Fin d → ℝ) (i : Fin m)
    {lam : ℝ} (hlam : 0< lam) :
    (frobInner (vecMulVec (v i) (v i)) (ridgeResidual (ridgeDeleteRow v i) lam))^2≤
      frobInner (vecMulVec (v i) (v i))
        (ridgeMap (ridgeDeleteRow v i) lam (vecMulVec (v i) (v i)))*
      ridgeTrace (ridgeDeleteRow v i) lam := by
  have hh:=ridgeMap_cauchySchwarz (ridgeDeleteRow v i) hlam
    (vecMulVec (v i) (v i)) (1 : Mat d)
  simpa only [ridgeMap_one,frobInner_one_left,ridgeTrace] using hh

end EllipsoidFitting.Graph.RemainingScaffold
