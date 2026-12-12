import proof.polynomial.vertical.created.projection

/-! The Jacobi tests of a created field depend on the support size of its
actual parent and on the Frobenius energies of its weighted stem levels. -/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  Quantitative.polynomialWitness DerivativeFourier DerivativeFourier.Secondary InitialSourceDerivative
  JacobiKernel PatternExpansion HorizontalSpaceSupport CompressedLiftGram MPInverse MPInsertion.GaussianIBP
  FreshBoundaryCovariance HorizontalMPEvolution VerticalLongFiniteCoefficients VerticalLongNormalOccupied VerticalTailVariance
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.RadialCoefficientTransfer

/-- One common bound for all forcing, boundary, and positive-stem tests on a
source of bounded actual vertex count. -/
theorem created_jacobi_test_of_parent_levels {d m L V : ℕ} {γ U : ℝ}
    (hd : 1≤ d) (hm : m≤ d^2) (hg : 1/4≤γ) (hu : γ≤1)
    (hcal : γ=2*(m:ℝ)/(d:ℝ)^2) (hlarge : 300*((8*(V+L+4):ℕ):ℝ)≤ d)
    (hL : 0< L) (htail : γ^L≤1/(d:ℝ)) (H : FramedCombination)
    (hp : ∀τ∈H.support,ProperHorizontalShape τ) (hV : ∀τ∈H.support,τ.toShape.vertexCount≤ V)
    (hparent : ∀j : Fin (L+1),∀w : FramedShape → ℝ, (∀τ,|w τ|≤2) →
      (∫v : Fin m → Fin d → ℝ, frobInner (weightedLevel v (boundarySourceDepth j.val) w H)
        (weightedLevel v (boundarySourceDepth j.val) w H) ∂gaussianSample d m) ≤ U)
    (hU : 0 ≤ U) (i : FreeJacobiIndex L) :
    (∫v : Fin m→ Fin d→ℝ, freeJacobiTest (signedCreatedFrame H L) (signedCreatedCoefficient H L d m)
      γ L v i ∂gaussianSample d m) ≤
      (2^60*9^6*64^2*256*6^4*2^6)*((V:ℝ)+L+4)^12*((L:ℝ)+1)^2*U/((d:ℝ)*Real.sqrt d) := by
  let N := 8*(V+L+4)
  let τ := signedCreatedFrame H L
  let w := signedCreatedCoefficient H L d m
  have hmeta := signedCreatedFrame_metadata H hp L V hV
  have free := signedCreatedFrame_free H L (fun q h j => FramedShape.admissible_stem j (hp q h).admissible)
    (fun q h => InitialRootedWick.horizontal_source_regularColumns (hp q h))
  have h := freeJacobiTest_energy (N:=N) τ w γ L hL (fun i=>(hmeta i).1) free
    (fun i=>(hmeta i).2.2.1) hg hu hd (by dsimp only [N];omega) hm hcal hlarge htail
    (fun i => by have hh := (hmeta i).2.2.2;change (τ i).squares+((τ i).interior+2)≤ V+3*L+3 at hh; dsimp only [N];omega) i
  have hab := absolute_created_energy_of_levels hd hm H hp hV hparent
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have h1 : ((N:ℝ)+1) ≤ 9*((V:ℝ)+L+4) := by dsimp only [N];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) V, Nat.cast_nonneg (α:=ℝ) L]
  have h2 : ((V+2*L+2:ℕ):ℝ) ≤ 2*((V:ℝ)+L+4) := by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) V]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hab (by positivity)).trans
  calc
    _ ≤ ((2:ℝ)^60*(9*((V:ℝ)+L+4))^6/Real.sqrt d)*
         (64^2*256*6^4*(2*((V:ℝ)+L+4))^6/d*(((L:ℝ)+1)^2*U)) := by gcongr
    _ = _ := by ring

/-- All the positive wraps and forcing tests control the difference between
the projected source and the aspect-ratio multiple of that same source. -/
theorem projected_created_sub_aspect {d m L : ℕ} (v : Fin m → Fin d → ℝ) {γ r : ℝ}
    (hg : 1/4≤γ) (hu : γ≤3/4) (hw : feedbackWindow γ v) (hr : 0≤ r)
    (H : FramedCombination) (hH : ∀τ∈H.support,ProperHorizontalShape τ)
    (hh : ∀i, freeJacobiTest (signedCreatedFrame H L) (signedCreatedCoefficient H L d m) γ L v i ≤ r^2) :
    QFBound (constraintImage v (signedCreatedField H v L) - γ • signedCreatedField H v L)
      (2100*((L:ℝ)+3)^2*r + L*r) := by
  let τ := signedCreatedFrame H L
  let w := signedCreatedCoefficient H L d m
  let Y := familyWrap v τ w
  have hs i : (Y i).IsSymm := familyWrap_isSymm v τ w i
  have hJ := (qfBound_typeA v hg hu hw Y hs (fun i => familyWrap_offDiag v τ w i) L hr
    (hh (.inl (.inl none))) (fun j hj => hh (.inl (.inl (some ⟨j,hj⟩))))
    (hh (.inl (.inr false))) (hh (.inl (.inr true)))).1
  have heq : Y 0=signedCreatedField H v L := familyWrap_signedCreated_eq_actual H L
    (fun q h=>InitialWrapHermite.degreeFourRows_of_horizontalShape (hH q h))
    (fun q h=>InitialRootedWick.horizontal_source_regularColumns (hH q h)) v
  let Z := ∑j∈Finset.range L,(-1:ℝ)^(j+1) • Y (j+1)
  have hz : QFBound Z ((L:ℝ)*r) := by
    apply qfBound_sum_range
    intro j hj
    have ho : ‖Y (j+1)‖≤ r := (sq_le_sq₀ (norm_nonneg _) hr).mp (hh (.inr ⟨j,hj⟩))
    simpa only [abs_pow,abs_neg,abs_one,one_pow,one_mul] using
      (qfBound_of_symmetric_operatorNorm (hs _) ho).smul ((-1:ℝ)^(j+1))
  have hγ : |1-γ|≤1 := by rw [abs_of_nonneg (by linarith only [hu] : 0≤1-γ)];linarith only [hg]
  have hZ : QFBound ((1-γ) • Z) ((L:ℝ)*r) := (hz.smul _).mono
    ((mul_le_mul_of_nonneg_right hγ (by positivity)).trans_eq (one_mul _))
  rw [alternatingSeries,Finset.sum_range_succ'] at hJ
  simp only [pow_zero,one_smul] at hJ
  have h := (hJ.add hZ).neg
  change QFBound (-(Y 0-offdiagInverseProjection v (Y 0)-(1-γ) • (Z+Y 0)+(1-γ) • Z)) _ at h
  rw [show -(Y 0-offdiagInverseProjection v (Y 0)-(1-γ) • (Z+Y 0)+(1-γ) • Z) =
    offdiagInverseProjection v (Y 0)-γ • Y 0 by module,heq] at h
  exact h

end EllipsoidFitting.Roadmap.VerticalPolynomial
