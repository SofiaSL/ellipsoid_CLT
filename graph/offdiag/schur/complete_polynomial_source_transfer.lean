import linalg.duality
import graph.offdiag.schur.inverse.polynomial

/-!
# Complete polynomial source transfer

This module collects the following parts, each in its own section:

- `surrogate_inverse_polynomial_transfer`
- `complete_polynomial_source_transfer`
-/

/-! ## `surrogate_inverse_polynomial_transfer` -/

section

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse NonrootSourceSurrogate
variable {d m : ℕ}

private theorem surrogate81_energy_nonneg {n : ℕ} (x : Fin n  →  ℝ) : 0  ≤  x ⬝ᵥ x := by
  simpa using dotProduct_star_self_nonneg x

private theorem surrogate81_mulVec_energy {r c : ℕ}
    (a : Matrix (Fin r) (Fin c) ℝ) (x : Fin c  →  ℝ) {s t : ℝ}
    (ha : ‖a‖  ≤  s) (hx : x ⬝ᵥ x  ≤  t^2) :
    (a*ᵥx) ⬝ᵥ (a*ᵥx)  ≤  (s*t)^2 := by
  calc
    _  ≤  ‖a‖^2*(x ⬝ᵥ x) := rectangular_mulVec_energy_le_l2_opNorm a x
    _  ≤  s^2*t^2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2) hx
      (surrogate81_energy_nonneg x) (sq_nonneg s)
    _ = _ := (mul_pow s t 2).symm

private theorem surrogate81_diagonal_qf {n : ℕ} (x : Fin n  →  ℝ) {r : ℝ}
    (hr : 0  ≤  r) (hx : x ⬝ᵥ x  ≤  r^2) : QFBound (Matrix.diagonal x) r := by
  have hf : frobInner (Matrix.diagonal x) (Matrix.diagonal x)=x ⬝ᵥ x := by
    simp only [frobInner_eq_sum,Matrix.diagonal_apply,ite_mul,mul_ite,
      zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,dotProduct]
  apply QFBound_of_frobInner_self_le (Matrix.isSymm_diagonal x) hr
  rw [hf]
  exact hx

private theorem surrogate81_lift_qf (v : Fin m  →  Fin d  →  ℝ)
    {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (w : Fin m  →  ℝ) {r : ℝ} (hr : 0  ≤  r) (hw : w ⬝ᵥ w  ≤  r^2) :
    QFBound (offdiagLift v w) (2*r) := by
  apply QFBound_of_frobInner_self_le (offdiagLift_isSymm v w) (by positivity)
  exact (offdiagLift_frob_le_of_mp_window v hγ0 hγ1 hG w).trans
    ((mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ)  ≤  4)).trans_eq (by ring))

private theorem surrogate81_sourceScalar_abs_le
    (hd : 0 < d) (v : Fin m  →  Fin d  →  ℝ)
    (hs : sampleNormVector v ⬝ᵥ sampleNormVector v  ≤  4*(d : ℝ)^2)
    (w : Fin m  →  ℝ) {r : ℝ} (hr : 0  ≤  r) (hw : w ⬝ᵥ w  ≤  r^2) :
    |sourceScalar v w|  ≤  2*r := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcs : (sampleNormVector v ⬝ᵥ w)^2  ≤ 
      (sampleNormVector v ⬝ᵥ sampleNormVector v)*(w ⬝ᵥ w) := by
    simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin m)) (sampleNormVector v) w
  have hb : (sampleNormVector v ⬝ᵥ w)^2  ≤  4*(d : ℝ)^2*r^2 :=
    hcs.trans (mul_le_mul hs hw (surrogate81_energy_nonneg w) (by positivity))
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : (0 : ℝ)  ≤  2*r)).mp
  rw [sourceScalar_apply,sq_abs,div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hdR)).mpr
  nlinarith [hb]

/-- All three projected-identity scalar terms are literal. The middle
scalar comes from residualResponse and is not omitted. -/
theorem sourceSurrogate_sub_eq_complete_channels
    (v : Fin m  →  Fin d  →  ℝ) (a : ℝ) (b p : Mat m) (h : Mat d) :
    let dh := (b-p)*ᵥconstraintMap v h
    let z := (traceFreeDiagonalCoordinates v)ᵀ*ᵥdh
    let xp := sourceCoordinates v p h
    let wb := b*ᵥ(traceFreeDiagonalCoordinates v*ᵥz)
    let wd := (b-p)*ᵥ(traceFreeDiagonalCoordinates v*ᵥxp)
    sourceSurrogate v a b h-sourceSurrogate v a p h=
      Matrix.diagonal z-offdiagLift v wb-offdiagLift v wd+
        (a*sourceScalar v dh-sourceScalar v wb-sourceScalar v wd) •
          projPerp v (1 : Mat d) := by
  dsimp only
  rw [sourceSurrogate_sub_operator,residualResponse_apply]
  simp only [sourceCoordinates_apply,sub_smul]
  abel

/-- A deterministic substitution bound for the COMPLETE source surrogate.
The only small factor is the actual norm error Goff^-1-p(Goff). This is
not the Schur-centering error, a source moment, or a normal-family claim. -/
theorem sourceSurrogate_inverse_sub_polynomial_qfBound
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m  →  Fin d  →  ℝ)
    {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2)
    (hPI : QFBound (projPerp v (1 : Mat d)) 64)
    {h : Mat d} {rsrc δ : ℝ} (hSource : QFBound h rsrc)
    (p : ℝ[X]) (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖  ≤  δ)
    (hδ1 : δ  ≤  1) :
    QFBound (sourceSurrogate v (1-γ)⁻¹ (offdiagGram v)⁻¹ h-
      polynomialSourceSurrogate v γ p h) (200000*(d : ℝ)*rsrc*δ) := by
  let binv := (offdiagGram v)⁻¹
  let pmat := aeval (offdiagGram v) p
  let diff := binv-pmat
  let feat := traceFreeDiagonalCoordinates v
  let hv := constraintMap v h
  let dh := diff*ᵥhv
  let z := featᵀ*ᵥdh
  let fp := pmat*ᵥhv
  let xp := featᵀ*ᵥfp
  let cz := feat*ᵥz
  let wb := binv*ᵥcz
  let cx := feat*ᵥxp
  let wd := diff*ᵥcx
  let a := (1-γ)⁻¹
  let scale := (d : ℝ)*rsrc*δ
  let sig := a*sourceScalar v dh-sourceScalar v wb-sourceScalar v wd
  have hd0 : 0 < d := by omega
  have hR : 0  ≤  rsrc := sourceQF_radius_nonneg_of_dimension hd0 hSource
  have hδ : 0  ≤  δ := (norm_nonneg _).trans hApprox
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hscale : 0  ≤  scale := by dsimp only [scale];positivity
  have hbinv : ‖binv‖  ≤  100 := norm_inverse_le_of_mp_window hγ0 hγ1 hG
  have hdiff : ‖diff‖  ≤  δ := hApprox
  have hpmat : ‖pmat‖  ≤  101 := by
    calc
      _=‖(pmat-binv)+binv‖ := by congr 1;abel
      _  ≤  ‖pmat-binv‖+‖binv‖ := norm_add_le _ _
      _  ≤  δ+100 := add_le_add (by simpa only [norm_sub_rev] using hApprox) hbinv
      _  ≤  101 := by linarith
  have hct2 : ‖featᵀ‖^2  ≤  2 :=
    traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2 (by omega) v hH2
  have hct : ‖featᵀ‖  ≤  (3/2 : ℝ) := by nlinarith [norm_nonneg (featᵀ)]
  have hc : ‖feat‖  ≤  (3/2 : ℝ) := by rw [←realMatrix_l2_opNorm_transpose feat];exact hct
  have hs := sampleNormVector_energy_le_four_dimension_sq_of_h2 hd hm v hH2
  have hh : hv ⬝ᵥ hv  ≤  (2*(d : ℝ)*rsrc)^2 := by
    have he := constraintMap_energy_le_source_radius_of_h2 hd hm v hH2 hSource
    convert he using 1
    ring
  have hdh : dh ⬝ᵥ dh  ≤  (2*scale)^2 := by
    have he := surrogate81_mulVec_energy diff hv hdiff hh
    convert he using 1
    simp only [scale]
    ring
  have hz : z ⬝ᵥ z  ≤  (3*scale)^2 := by
    have he := surrogate81_mulVec_energy featᵀ dh hct hdh
    convert he using 1
    ring
  have hfp : fp ⬝ᵥ fp  ≤  (202*(d : ℝ)*rsrc)^2 := by
    have he := surrogate81_mulVec_energy pmat hv hpmat hh
    convert he using 1
    ring
  have hxp : xp ⬝ᵥ xp  ≤  (303*(d : ℝ)*rsrc)^2 := by
    have he := surrogate81_mulVec_energy featᵀ fp hct hfp
    convert he using 1
    ring
  have hcz : cz ⬝ᵥ cz  ≤  ((9/2 : ℝ)*scale)^2 := by
    have he := surrogate81_mulVec_energy feat z hc hz
    convert he using 1
    ring
  have hwb : wb ⬝ᵥ wb  ≤  (450*scale)^2 := by
    have he := surrogate81_mulVec_energy binv cz hbinv hcz
    convert he using 1
    ring
  have hcx : cx ⬝ᵥ cx  ≤  (455*(d : ℝ)*rsrc)^2 := by
    have he := surrogate81_mulVec_energy feat xp hc hxp
    apply he.trans
    apply pow_le_pow_left₀ (by positivity : (0 : ℝ)  ≤  (3/2)*(303*(d : ℝ)*rsrc))
    nlinarith [mul_nonneg hdR.le hR]
  have hwd : wd ⬝ᵥ wd  ≤  (455*scale)^2 := by
    have he := surrogate81_mulVec_energy diff cx hdiff hcx
    convert he using 1
    simp only [scale]
    ring
  have hdiag : QFBound (Matrix.diagonal z) (3*scale) :=
    surrogate81_diagonal_qf z (by positivity) hz
  have hlb : QFBound (offdiagLift v wb) (900*scale) := by
    convert surrogate81_lift_qf v hγ0 hγ1 hG wb (by positivity) hwb using 1
    ring
  have hld : QFBound (offdiagLift v wd) (910*scale) := by
    convert surrogate81_lift_qf v hγ0 hγ1 hG wd (by positivity) hwd using 1
    ring
  have hsdh : |sourceScalar v dh|  ≤  4*scale := by
    convert surrogate81_sourceScalar_abs_le hd0 v hs dh (by positivity) hdh using 1
    ring
  have hswb : |sourceScalar v wb|  ≤  900*scale := by
    convert surrogate81_sourceScalar_abs_le hd0 v hs wb (by positivity) hwb using 1
    ring
  have hswd : |sourceScalar v wd|  ≤  910*scale := by
    convert surrogate81_sourceScalar_abs_le hd0 v hs wd (by positivity) hwd using 1
    ring
  have ha : |a|  ≤  4 := by
    have ha0 : 0  ≤  a := inv_nonneg.mpr (by linarith : 0  ≤  1-γ)
    rw [abs_of_nonneg ha0]
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1/4)
      (by linarith : (1/4 : ℝ)  ≤  1-γ)
    norm_num at hi
    exact hi
  have hsig : |sig|  ≤  1826*scale := by
    dsimp only [sig]
    calc
      _  ≤  |a*sourceScalar v dh-sourceScalar v wb|+|sourceScalar v wd| := by
        simpa only [sub_zero,zero_sub,abs_neg] using
          (abs_sub_le (a*sourceScalar v dh-sourceScalar v wb) 0 (sourceScalar v wd))
      _  ≤  (|a*sourceScalar v dh|+|sourceScalar v wb|)+|sourceScalar v wd| :=
        add_le_add (by
          simpa only [sub_zero,zero_sub,abs_neg] using
            (abs_sub_le (a*sourceScalar v dh) 0 (sourceScalar v wb))) (le_refl _)
      _=(|a| *|sourceScalar v dh|+|sourceScalar v wb|)+|sourceScalar v wd| := by rw [abs_mul]
      _  ≤  (4*(4*scale)+900*scale)+910*scale :=
        add_le_add (add_le_add (mul_le_mul ha hsdh (abs_nonneg _) (by norm_num)) hswb) hswd
      _ = _ := by ring
  have hsplit : sourceSurrogate v a binv h-sourceSurrogate v a pmat h=
      Matrix.diagonal z-offdiagLift v wb-offdiagLift v wd+sig • projPerp v (1 : Mat d) := by
    exact sourceSurrogate_sub_eq_complete_channels v a binv pmat h
  change QFBound (sourceSurrogate v a binv h-sourceSurrogate v a pmat h)
    (200000*(d : ℝ)*rsrc*δ)
  rw [hsplit]
  apply (((hdiag.sub hlb).sub hld).add (hPI.smul sig)).mono
  calc
    _  ≤  200000*scale := by nlinarith [hsig]
    _ = _ := by simp only [scale];ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `complete_polynomial_source_transfer` -/

section

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse NonrootSourceSurrogate
variable {d m : ℕ}

/-- The inverse source energy and inverse centered kernel are both
transferred from their literal polynomial events, on the SAME H. The
strict complete1281 lift keeps its scalar projected-identity channel. -/
theorem scaled_projectedInverse_sub_inverseSurrogate_qfBound_of_polynomial_events
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m  →  Fin d  →  ℝ)
    {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2)
    (hPI : QFBound (projPerp v (1 : Mat d)) 64)
    {H : Mat d} {Rsrc Ru δ Rk : ℝ} (hSource : QFBound H Rsrc) (hRu : 0  ≤  Ru)
    (p : ℝ[X]) (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖  ≤  δ)
    (hPoly : sourceCoordinates v (aeval (offdiagGram v) p) H ⬝ᵥ
      sourceCoordinates v (aeval (offdiagGram v) p) H  ≤  Ru^2)
    (hKpoly : ‖traceFreeDiagonalSchurPolynomialKernel v p-
      (γ/(1-γ)) • diagonalCoordinateProjector d‖  ≤  Rk) :
    QFBound
      ((1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v H)-
        sourceSurrogate v (1-γ)⁻¹ (offdiagGram v)⁻¹ H)
      (1281*(Rk+2*δ)*(2*Ru+4*(d : ℝ)*Rsrc*δ)) := by
  let uB := sourceCoordinates v (offdiagGram v)⁻¹ H
  let kcenter := traceFreeDiagonalSchurKernel v-
    (γ/(1-γ)) • diagonalCoordinateProjector d
  let kradius := Rk+2*δ
  let uradius := 2*Ru+4*(d : ℝ)*Rsrc*δ
  have hRsrc : 0  ≤  Rsrc := sourceQF_radius_nonneg_of_dimension (by omega) hSource
  have hδ : 0  ≤  δ := (norm_nonneg _).trans hApprox
  have hRk : 0  ≤  Rk := (norm_nonneg _).trans hKpoly
  have hkradius : 0  ≤  kradius := by dsimp only [kradius];positivity
  have huradius : 0  ≤  uradius := by dsimp only [uradius];positivity
  have hu : uB ⬝ᵥ uB  ≤  uradius^2 :=
    sourceCoordinates_inverse_energy_le_of_polynomial hd hm v hH2 hSource hRu p hApprox hPoly
  have hk : ‖kcenter‖  ≤  kradius :=
    norm_traceFreeDiagonalSchurKernel_centered_le_of_polynomial_h2 (by omega) v p γ hH2 hApprox hKpoly
  have hu0 : 0  ≤  uB ⬝ᵥ uB := by simpa using dotProduct_star_self_nonneg uB
  have hz : (kcenter*ᵥuB) ⬝ᵥ (kcenter*ᵥuB)  ≤  (kradius*uradius)^2 := by
    calc
      _  ≤  ‖kcenter‖^2*(uB ⬝ᵥ uB) := dotProduct_mulVec_self_le_l2_opNorm _ _
      _  ≤  kradius^2*uradius^2 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hk 2) hu hu0 (sq_nonneg kradius)
      _ = _ := (mul_pow _ _ _).symm
  have hsqrt : Real.sqrt ((kcenter*ᵥuB) ⬝ᵥ (kcenter*ᵥuB))  ≤  kradius*uradius :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hkradius huradius,hz⟩
  have hfull := scaled_projectedInverse_sub_inverseSurrogate_qfBound_z_energy
    hd hm v hγ0 hγ1 hG hH2 hPI H
  apply hfull.mono
  change 1281*Real.sqrt ((kcenter*ᵥuB) ⬝ᵥ (kcenter*ᵥuB))  ≤ 
    1281*(Rk+2*δ)*(2*Ru+4*(d : ℝ)*Rsrc*δ)
  exact (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ)  ≤  1281)).trans_eq
    (by dsimp only [kradius,uradius];ring)

/-- COMPLETE deterministic comparison with the polynomial source
surrogate. Both inverse-to-polynomial substitutions are literal, and ALL
projected-identity scalar terms remain in the two strict input bounds.
No Gaussian family estimate or normal-cancellation assertion is a premise. -/
theorem scaled_projectedInverse_sub_polynomialSurrogate_qfBound_of_polynomial_events
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m  →  Fin d  →  ℝ)
    {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2)
    (hPI : QFBound (projPerp v (1 : Mat d)) 64)
    {H : Mat d} {Rsrc Ru δ Rk : ℝ} (hSource : QFBound H Rsrc) (hRu : 0  ≤  Ru)
    (p : ℝ[X]) (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖  ≤  δ)
    (hδ1 : δ  ≤  1)
    (hPoly : sourceCoordinates v (aeval (offdiagGram v) p) H ⬝ᵥ
      sourceCoordinates v (aeval (offdiagGram v) p) H  ≤  Ru^2)
    (hKpoly : ‖traceFreeDiagonalSchurPolynomialKernel v p-
      (γ/(1-γ)) • diagonalCoordinateProjector d‖  ≤  Rk) :
    QFBound
      ((1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v H)-
        polynomialSourceSurrogate v γ p H)
      (1281*(Rk+2*δ)*(2*Ru+4*(d : ℝ)*Rsrc*δ)+200000*(d : ℝ)*Rsrc*δ) := by
  have hinverse := scaled_projectedInverse_sub_inverseSurrogate_qfBound_of_polynomial_events
    hd hm v hγ0 hγ1 hG hH2 hPI hSource hRu p hApprox hPoly hKpoly
  have hreplace := sourceSurrogate_inverse_sub_polynomial_qfBound
    hd hm v hγ0 hγ1 hG hH2 hPI hSource p hApprox hδ1
  have hsplit : (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v H)-
      polynomialSourceSurrogate v γ p H=
      ((1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v H)-
        sourceSurrogate v (1-γ)⁻¹ (offdiagGram v)⁻¹ H)+
      (sourceSurrogate v (1-γ)⁻¹ (offdiagGram v)⁻¹ H-
        polynomialSourceSurrogate v γ p H) := by abel
  rw [hsplit]
  exact hinverse.add hreplace

end EllipsoidFitting.Graph.CompressedLiftGram

end
