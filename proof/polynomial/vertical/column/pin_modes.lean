import proof.polynomial.vertical.scalar.transport
import proof.polynomial.vertical.fresh.pin
import proof.polynomial.vertical.column.response

/-!
# Pin modes

This module collects the following parts, each in its own section:

- `input_energy`: Measured input energy before deleting a physical column
- `pin_modes`: Separating fresh graph measurements from the exact finite inverse pin
-/

/-! ## `input_energy` -/

section

/-! # Measured input energy before deleting a physical column -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianMehler
  GaussianCreationMoment MPInsertion.GaussianIBP DoubleHitMoments VerticalLongFiniteCoefficients
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.InitialUsedColumn HomogeneousSourceSlices HorizontalSpaceSupport
  VerticalTailVariance FreshBoundaryCovariance
variable {d m : ℕ}

private theorem creation_row_energy (hd : 0< d) (N : ℕ) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b,K a b∈chaosSubmodule d N) :
    fieldEnergy (fun r => doubleCreationRow r K) ≤
      (64*(N+2:ℝ)^2/(d:ℝ)^2)*(m:ℝ)*fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
  let F := rowField (fun _r : Fin m => fun j i : Fin d => K i j)
  let J := rowField (fun (r : Fin m) (i : Fin d) (_ : PUnit.{1}) => divergencePolynomial d F (r,i))
  have hF := rowField_mem_chaos (d:=d) N (fun _r : Fin m => fun j i : Fin d => K i j) (fun _ _ _ => hK _ _)
  have hJ := rowField_mem_chaos (d:=d) (N+1) (fun (r : Fin m) (i : Fin d) (_ : PUnit.{1}) => divergencePolynomial d F (r,i))
    (fun r i _ => divergence_mem_chaos d N F hF (r,i))
  have h1 := divergence_chaos_moment_le N F hF 1
  have h2 := divergence_chaos_moment_le (N+1) J hJ 1
  have he (r : Fin m) : divergencePolynomial d J (r,PUnit.unit)=doubleCreationRow r K := by
    rw [rowField_divergence]
    simp only [F,rowField_divergence,map_sum,doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk]
    rfl
  have hJE : fieldEnergyPolynomial J=divergenceEnergyPolynomial d F := by
    simp only [J,rowField_energy,Fintype.sum_unique,divergenceEnergyPolynomial,Fintype.sum_prod_type]
  have hFE : fieldEnergyPolynomial F=(m:ℝ) • hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2) := by
    rw [show fieldEnergyPolynomial F=_ from rowField_energy _]
    simp only [hilbertEnergyPolynomial,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  simp only [pow_one,Nat.cast_one,mul_one,hFE,map_smul,smul_eq_mul,divergenceEnergyPolynomial,Fintype.sum_prod_type] at h1
  simp only [pow_one,Nat.cast_one,Nat.cast_add,mul_one,hJE,divergenceEnergyPolynomial,Fintype.sum_prod_type,Fintype.sum_unique,he] at h2
  let e := fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2)
  change fieldEnergy (fun r => doubleCreationRow r K) ≤ _ at h2
  have hc : 8*(N+1:ℝ)/d≤8*(N+2:ℝ)/d := by gcongr;linarith
  have hm : 0≤(m:ℝ)*e := mul_nonneg (Nat.cast_nonneg _) (fieldEnergy_nonneg _)
  apply h2.trans
  apply (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
  change (8*((N:ℝ)+1+1)/d)*(8*(N+1:ℝ)/d*((m:ℝ)*e))≤_
  rw [show (N:ℝ)+1+1=N+2 by ring]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hm) (by positivity : 0≤8*(N+2:ℝ)/d)
  exact hh.trans_eq (by dsimp [e];ring)

noncomputable def measuredInputRow (H : FramedCombination) (r : Fin m) : SamplePoly d m :=
  sourceConstraintRow r (framedPolynomial d m H)

theorem measured_input_slice_derivatives (hd : 0< d) (hm : m≤ d^2) (H : FramedCombination)
    (hr : ∀τ∈H.support,τ.DegreeFourRows) (N : ℕ)
    (hK : ∀a b : Fin d,framedPolynomial d m H a b∈chaosSubmodule d N) :
    let e := fieldEnergy (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2)
    fieldEnergy (measuredInputRow (d:=d) (m:=m) H)≤1024*(N+2:ℝ)^2*e ∧
      fieldEnergy (gradientFamily (measuredInputRow (d:=d) (m:=m) H))≤4096*(d:ℝ)*(N+3:ℝ)^3*e ∧
      fieldEnergy (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) H)))≤
        16384*(d:ℝ)^2*(N+3:ℝ)^4*e ∧
      fieldEnergy (gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m) H))))≤
        65536*(d:ℝ)^3*(N+3:ℝ)^5*e := by
  dsimp only
  let K := framedPolynomial d m H
  let F := fun ij : Fin d × Fin d => K ij.1 ij.2
  let X := fun r => doubleCreationRow r K
  let Y := fun r => sourceDoubleDerivativeRow r K
  let Z := fun r => mixedCoordinates K r
  let e := fieldEnergy F
  let a := (N+2:ℝ)^2
  let v := (d:ℝ)⁻¹
  have he : 0≤ e := fieldEnergy_nonneg _
  have hN : (N+1:ℝ)^2≤ a := by dsimp only [a];gcongr;linarith
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  have hm' : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  have hd'' : 1≤(d:ℝ) := by exact_mod_cast hd
  have hx : fieldEnergy X≤64*a*e := by
    apply (creation_row_energy hd N K hK).trans
    change _≤64*a*e
    apply mul_le_mul_of_nonneg_right _ he
    apply (mul_le_mul_of_nonneg_left hm' (by positivity)).trans_eq
    dsimp [a];field_simp
  have hy := framed_hessian_energy_le hd H hr N hK
  dsimp only at hy
  rw [framed_hessian_sum_energy H hr] at hy
  change (∑r,expectation d m (Y r^2)) ≤ (d:ℝ)^2*(4*(d:ℝ)*(N+1:ℝ))^2*e at hy
  have hy' : fieldEnergy (fun r => v^2 • Y r) ≤ 16*a*e := by
    rw [fieldEnergy_smul]
    have hh : fieldEnergy Y=∑r,expectation d m (Y r^2) := by simp only [fieldEnergy,hilbertEnergyPolynomial,map_sum]
    rw [hh]
    apply (mul_le_mul_of_nonneg_left hy (by positivity)).trans
    calc _ = 16*(N+1:ℝ)^2*e := by dsimp [v];field_simp;ring
         _ ≤ _ := by gcongr
  have hz : fieldEnergy Z≤128*a*e := by
    have h := initialDerivativeCoordinatesPolynomial_moment_le_divergence hd N F (fun ij => hK _ _) 1
    simp only [Nat.cast_one,pow_one,mul_one] at h
    change fieldEnergy Z ≤ 128*(N+1:ℝ)^2/d*e at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ he
    exact (div_le_self (by positivity) hd'').trans (mul_le_mul_of_nonneg_left hN (by norm_num))
  have hEq : measuredInputRow (d:=d) (m:=m) H=(fun r => (X r+v^2 • Y r)+Z r) := by
    ext r
    rw [measuredInputRow,constraint_row_eq_pure_add_mixed _ (framedPolynomial_diagonal_zero H)]
    rfl
  rw [hEq]
  have h1 := fieldEnergy_add (fun r => X r+v^2 • Y r) Z
  have h2 := fieldEnergy_add X (fun r => v^2 • Y r)
  have hpos : 0≤ a*e := mul_nonneg (sq_nonneg _) he
  constructor
  · change _≤1024*a*e
    linarith only [h1,h2,hx,hy',hz,hpos]
  let Y' := fun r => v^2 • Y r
  have hX (r : Fin m) : X r∈chaosSubmodule d (N+1+1) := by
    dsimp only [X,doubleCreationRow,LinearMap.coe_mk,AddHom.coe_mk]
    apply Submodule.sum_mem; intro a _
    apply Submodule.sum_mem; intro b _
    exact creation_mem_chaosSubmodule d (N+1) _ (creation_mem_chaosSubmodule d N _ (hK a b) _) _
  have hY (r : Fin m) : Y' r∈chaosSubmodule d (N-1-1) := by
    apply Submodule.smul_mem
    dsimp only [Y,sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk]
    apply Submodule.sum_mem;intro a _
    apply Submodule.sum_mem;intro b _
    exact pderiv_mem_chaosSubmodule d (N-1) _ (pderiv_mem_chaosSubmodule d N _ (hK _ _) _) _
  have hZ (r : Fin m) : Z r∈chaosSubmodule d (N-1+1) := by
    apply Submodule.smul_mem
    apply Submodule.sum_mem;intro ij _
    exact Submodule.add_mem _ (creation_mem_chaosSubmodule d (N-1) _ (pderiv_mem_chaosSubmodule d N _ (hK _ _) _) _)
      (creation_mem_chaosSubmodule d (N-1) _ (pderiv_mem_chaosSubmodule d N _ (hK _ _) _) _)
  let M := 4*(d:ℝ)*(N+3:ℝ)
  have hn : 0≤ M := by dsimp [M];positivity
  have hgrad {I : Type} [Fintype I] (P : I → SamplePoly d m) (k : ℕ) (hk : k+1≤ N+3) (hP : ∀r,P r∈chaosSubmodule d k) :
      fieldEnergy (gradientFamily P)≤ M*fieldEnergy P := by
    have h := gradient_chaos_moment_le hd k P hP 1
    simp only [pow_one,←hilbertEnergy_gradientFamily] at h
    apply h.trans (mul_le_mul_of_nonneg_right _ (fieldEnergy_nonneg P))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hk
  have hgX := (hgrad X _ (by omega) hX).trans (mul_le_mul_of_nonneg_left hx hn)
  have hgY := (hgrad Y' _ (by omega) hY).trans (mul_le_mul_of_nonneg_left hy' hn)
  have hgZ := (hgrad Z _ (by omega) hZ).trans (mul_le_mul_of_nonneg_left hz hn)
  have hgA := fieldEnergy_add (gradientFamily X) (gradientFamily Y')
  have hgB := fieldEnergy_add (fun z => gradientFamily X z+gradientFamily Y' z) (gradientFamily Z)
  have hsum : gradientFamily (fun r => (X r+v^2 • Y r)+Z r)=fun z =>
      (gradientFamily X z+gradientFamily Y' z)+gradientFamily Z z := by ext z;simp only [gradientFamily,Y',map_add]
  constructor
  · rw [hsum]
    have hmulte : 0≤ M*(a*e) := mul_nonneg hn hpos
    apply le_trans (b:=1024*M*(a*e))
    · linarith only [hgB,hgA,hgX,hgY,hgZ,hmulte]
    · change 1024*(4*(d:ℝ)*(N+3:ℝ))*((N+2:ℝ)^2*e)≤4096*(d:ℝ)*(N+3:ℝ)^3*e
      have hh : (N+2:ℝ)^2≤(N+3:ℝ)^2 := by gcongr;linarith
      nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤(d:ℝ)*(N+3:ℝ)*e)]
  let G := fun W : Fin m → SamplePoly d m => gradientFamily (gradientFamily W)
  have hess (P : Fin m → SamplePoly d m) (k : ℕ) (hk : k+1≤ N+3) (hP : ∀r,P r∈chaosSubmodule d k)
      (u : ℝ) (h : fieldEnergy (gradientFamily P)≤ M*u) : fieldEnergy (G P)≤ M^2*u := by
    apply (hgrad (gradientFamily P) (k-1) (by omega) (gradientFamily_mem_chaos k P hP)).trans
    exact (mul_le_mul_of_nonneg_left h hn).trans_eq (by ring)
  have ghX := hess X _ (by omega) hX _ hgX
  have ghY := hess Y' _ (by omega) hY _ hgY
  have ghZ := hess Z _ (by omega) hZ _ hgZ
  have hhA := fieldEnergy_add (G X) (G Y')
  have hhB := fieldEnergy_add (fun z => G X z+G Y' z) (G Z)
  constructor
  · rw [hsum,show gradientFamily (fun z => gradientFamily X z+gradientFamily Y' z+gradientFamily Z z)=
        (fun z => G X z+G Y' z+G Z z) by funext z;simp only [G,gradientFamily,map_add]]
    apply le_trans (b:=1024*M^2*(a*e))
    · nlinarith only [hhB,hhA,ghX,ghY,ghZ,mul_nonneg (sq_nonneg M) hpos]
    · change 1024*(4*(d:ℝ)*(N+3:ℝ))^2*((N+2:ℝ)^2*e)≤16384*(d:ℝ)^2*(N+3:ℝ)^4*e
      have hh : (N+2:ℝ)^2≤(N+3:ℝ)^2 := by gcongr;linarith
      nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤(d:ℝ)^2*(N+3:ℝ)^2*e)]
  let J := fun W : Fin m → SamplePoly d m => gradientFamily (G W)
  have hthird (P : Fin m → SamplePoly d m) (k : ℕ) (hk : k+1≤ N+3) (hP : ∀r,P r∈chaosSubmodule d k)
      (u : ℝ) (h : fieldEnergy (G P)≤ M^2*u) : fieldEnergy (J P)≤ M^3*u := by
    apply (hgrad (G P) (k-1-1) (by omega) (gradientFamily_mem_chaos (k-1) _ (gradientFamily_mem_chaos k P hP))).trans
    exact (mul_le_mul_of_nonneg_left h hn).trans_eq (by ring)
  have gtX := hthird X _ (by omega) hX _ ghX
  have gtY := hthird Y' _ (by omega) hY _ ghY
  have gtZ := hthird Z _ (by omega) hZ _ ghZ
  have htA := fieldEnergy_add (J X) (J Y')
  have htB := fieldEnergy_add (fun z => J X z+J Y' z) (J Z)
  rw [show gradientFamily (gradientFamily (gradientFamily (fun r => X r+v^2 • Y r+Z r)))=
      (fun z => J X z+J Y' z+J Z z) by funext z;simp only [G,J,Y',gradientFamily,map_add]]
  apply le_trans (b:=1024*M^3*(a*e))
  · nlinarith only [htB,htA,gtX,gtY,gtZ,mul_nonneg (pow_nonneg hn 3) hpos]
  · change 1024*(4*(d:ℝ)*(N+3:ℝ))^3*((N+2:ℝ)^2*e)≤65536*(d:ℝ)^3*(N+3:ℝ)^5*e
    have hh : (N+2:ℝ)^2≤(N+3:ℝ)^2 := by gcongr;linarith
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤(d:ℝ)^3*(N+3:ℝ)^3*e)]

theorem measured_input_slice (hd : 0< d) (hm : m≤ d^2) (H : FramedCombination)
    (hr : ∀τ∈H.support,τ.DegreeFourRows) (N : ℕ)
    (hK : ∀a b : Fin d,framedPolynomial d m H a b∈chaosSubmodule d N) :
    let e := fieldEnergy (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2)
    fieldEnergy (measuredInputRow (d:=d) (m:=m) H)≤1024*(N+2:ℝ)^2*e ∧
      fieldEnergy (gradientFamily (measuredInputRow (d:=d) (m:=m) H))≤4096*(d:ℝ)*(N+3:ℝ)^3*e := by
  have h := measured_input_slice_derivatives hd hm H hr N hK
  exact ⟨h.1,h.2.1⟩

theorem measured_input_gradient_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hm : orderedMass γ f≤1)
    (b : ℕ → ℝ) (hb : ∀j,|b j|≤ B) (p : Option ℕ) (hp : sourceDepthCost p≤ T+1) :
    let H := properHorizontalPolynomial b D f
    let V := 3*(D*S)+1
    fieldEnergy (gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap H p))) ≤
      (V+1:ℝ)^2*(8192*(d:ℝ)^2*(4*(V+T+2:ℝ))^3*(D+1:ℝ)^2*B^2) := by
  intro H V
  let M := 8192*(d:ℝ)^2*(4*(V+T+2:ℝ))^3*(D+1:ℝ)^2*B^2
  let A := fun X : FramedCombination => gradientFamily (measuredInputRow (d:=d) (m:=m) (sourceMap X p))
  have hH := horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
  have hV (τ : FramedShape) (hτ : τ∈H.support) : τ.squares≤ V := by
    have h := properHorizontalPolynomial_support_vertexCount b D f S hs τ hτ
    change τ.squares+(τ.interior+2)≤ V at h
    omega
  have hsli (n : Fin (V+1)) : fieldEnergy (A (framedSquareSlice H n.val))≤ M := by
    let X := framedSquareSlice H n.val
    let Y := sourceMap X p
    let K := framedPolynomial d m Y
    let N := 4*(n.val+sourceDepthCost p)
    have hsrc : fieldEnergy (fun ij : Fin d × Fin d => K ij.1 ij.2) ≤ 2*(D+1:ℝ)^2*B^2*d := by
      have he := weighted_level_energy (D:=D) hd hg hu hcal f hf hm b hb p
        (fun τ => if τ.squares=n.val then (1:ℝ) else 0) (by norm_num : (0:ℝ)≤1)
        (by intro i hi a;split <;> norm_num)
      change (∫v : Fin m → Fin d → ℝ,MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)) ∂gaussianSample d m) ≤ _
      simpa only [K,X,Y,hilbertEnergyPolynomial,map_sum,map_pow,Fintype.sum_prod_type,framedPolynomial_eval,
        frobInner_eq_sum,pow_two,map_mul,source_slice_level,one_mul,mul_one] using he
    have hr := sourceMap_degreeFourRows X (fun τ hτ => hH τ (framedSquareSlice_support_subset H n.val hτ)) p
    have hh := (measured_input_slice hd hm' Y hr N (sourceMap_squareSlice_chaos H hH n.val p)).2
    apply hh.trans ((mul_le_mul_of_nonneg_left hsrc (by positivity)).trans ?_)
    have hn : (N+3:ℝ)≤4*(V+T+2:ℝ) := by
      exact_mod_cast (show N+3≤4*(V+T+2) by dsimp only [N];omega)
    calc _ ≤ (4096*(d:ℝ)*(4*(V+T+2:ℝ))^3)*(2*(D+1:ℝ)^2*B^2*d) := by gcongr
         _ = M := by dsimp only [M];ring
  have hsum : A H=fun x => ∑n : Fin (V+1),A (framedSquareSlice H n.val) x := by
    funext x
    have h := sum_framedSquareSlice H V hV
    rw [Fin.sum_univ_eq_sum_range (fun n => A (framedSquareSlice H n) x)]
    rw [←h] at ⊢
    conv_rhs => rw [h]
    simp only [A,gradientFamily,measuredInputRow,sourceMap,Finsupp.mapDomain_finsetSum,framedPolynomial,map_sum]
  change fieldEnergy (A H)≤_
  rw [hsum]
  apply (fieldEnergy_sum (fun n : Fin (V+1) => A (framedSquareSlice H n))).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => hsli n)) (Nat.cast_nonneg _)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,M]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `pin_modes` -/

section

/-! # Separating fresh graph measurements from the exact finite inverse pin -/

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram PolynomialDiagonal MPInverse MPForcedRecurrence WrapTelescope
  FreshBoundaryCovariance VerticalLongFiniteCoefficients VerticalRootPairWick
  VerticalRootPairWick.OriginalSourceOpening RemainingScaffold.FreshQuadraticGate GramRankOne VerticalLongNormalOccupied
variable {d m : ℕ}

noncomputable def measuredColumnPin (v : Fin m → Fin d → ℝ) (i : Fin d) : Mat d →ₗ[ℝ] ℝ where
  toFun X := columnPin d (constraintMap v X) (fun r => v r i)
  map_add' X Y := by simp only [map_add,columnPin_eq,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [map_smul,Pi.smul_apply,columnPin_eq,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros;ring

private noncomputable def measuredGraphMode (v : Fin m → Fin d → ℝ) (i : Fin d) (X : Mat d) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := measuredColumnPin v i (aeval (offdiagLiftConstraint v) p X)
  map_add' p q := by simp only [map_add,LinearMap.add_apply]
  map_smul' c p := by simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply]

/-- The genuine signed occupied part. Each sample row can be an original
source row and the coordinate is the centered square in that same row. -/
noncomputable def occupiedColumnPin (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑r,centeredSquareCoordinate v (r,i)*(∑τ∈H.support,H τ*sourceOccupiedSampleWeight τ v r)

private theorem pin_fresh_add_occupied (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    measuredColumnPin v i (evaluateFramed v H)=freshPinVector H v i+occupiedColumnPin H v i := by
  change columnPin d (constraintMap v (evaluateFramed v H)) (fun r => v r i)=_
  rw [columnPin_eq,constraint_evaluateFramed_source_opening]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    freshPinVector,occupiedColumnPin,centeredSquareCoordinate,one_div]

/-- Sum of the graph modes making up the actual MP inverse polynomial. -/
noncomputable def inversePinSum (T : ℕ) (w : ℕ → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑n∈Finset.range (T+1),∑j∈Finset.range (n+1),(-1:ℝ)^j*w j i

noncomputable def inverseFreshPins (H : FramedCombination) (v : Fin m → Fin d → ℝ) (T : ℕ) :=
  inversePinSum T (fun j => freshPinVector (sourceMap H (boundarySourceDepth j)) v)

/-- Each positive mode retains the occupied pin and exactly the two
unpropagated MP recurrence contributions with their original signs. -/
noncomputable def nonfreshColumnMode (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (j : ℕ) (i : Fin d) : ℝ :=
  let b := occupiedColumnPin (sourceMap H (boundarySourceDepth j)) v i
  match j with
  | 0 => b
  | s+1 => b-measuredColumnPin v i (propagator γ (offdiagLiftConstraint v) s (horizontalInitialLiftError H v))-
      measuredColumnPin v i (response γ (offdiagLiftConstraint v) (horizontalMPError H v γ) s)

private theorem graph_mode_pin (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hH : H∈horizontalSpace) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (j : ℕ) (hm : ∀τ∈H.support,τ.squares+j ≤ m) (i : Fin d) :
    measuredGraphMode v i (evaluateFramed v H) (mpGraphPolynomial γ j)=
      freshPinVector (sourceMap H (boundarySourceDepth j)) v i+nonfreshColumnMode H v γ j i := by
  cases j with
  | zero =>
    simp only [boundarySourceDepth,sourceMap_none,nonfreshColumnMode,measuredGraphMode,LinearMap.coe_mk,AddHom.coe_mk,
      mpGraphPolynomial_zero,map_one,Module.End.one_apply]
    exact pin_fresh_add_occupied _ _ _
  | succ j =>
    let A := measuredColumnPin v i
    have h := congrArg A (horizontalStem_eq_graphPolynomial_add_response H v γ hH hcal j
      (fun τ hτ => (by have h:=hm τ hτ;omega)))
    simp only [map_add] at h
    rw [←evaluate_sourceMap_some] at h
    let Z := sourceMap H (some j)
    change A (evaluateFramed v Z)=_ at h
    rw [show A (evaluateFramed v Z)=_ from pin_fresh_add_occupied Z v i] at h
    change A (aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (j+1)) (evaluateFramed v H))=
      freshPinVector Z v i+(occupiedColumnPin Z v i-A (propagator _ _ _ _)-A (response _ _ _ _))
    linarith only [h]

private theorem inverse_pin_modes (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (T : ℕ) (i : Fin d) : columnPin d (directSourceWeight H (mpInversePolynomial γ T) v) (fun r => v r i) =
    inversePinSum T (fun j i => measuredGraphMode v i (evaluateFramed v H) (mpGraphPolynomial γ j)) i := by
  let F := measuredGraphMode v i (evaluateFramed v H)
  have h : columnPin d (directSourceWeight H (mpInversePolynomial γ T) v) (fun r => v r i)=F (mpInversePolynomial γ T) := by
    change columnPin d (aeval (offdiagGram v) (mpInversePolynomial γ T) *ᵥ _) _=columnPin d (constraintMap v _) _
    rw [constraintMap_matrix_polynomial_intertwine]
  rw [h,mpInversePolynomial,map_sum,inversePinSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [←signedOrthogonalMode_eq_polynomial_sign,←sum_signedGraphMode_eq_signedOrthogonal,map_sum]
  simp only [signedGraphMode,map_smul,smul_eq_mul,F]

theorem inverse_pin_sub_nonfresh (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hH : H∈horizontalSpace) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (T : ℕ)
    (hm : ∀τ∈H.support,τ.squares+T ≤ m) :
    (fun i => columnPin d (directSourceWeight H (mpInversePolynomial γ T) v) (fun r => v r i))-
      inversePinSum T (nonfreshColumnMode H v γ)=inverseFreshPins H v T := by
  ext i
  simp only [Pi.sub_apply,inverse_pin_modes,inverseFreshPins,inversePinSum,←Finset.sum_sub_distrib,←mul_sub]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro j hj
  rw [graph_mode_pin H v γ hH hcal j (fun τ hτ => by have h:=hm τ hτ;have h1:=Finset.mem_range.mp hj;have h2:=Finset.mem_range.mp hn;omega)]
  ring

end EllipsoidFitting.Quantitative.polynomialWitness

end
