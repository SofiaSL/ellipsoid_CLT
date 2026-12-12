import proof.polynomial.vertical.secondary.free
import proof.polynomial.vertical.canonical_lift
import proof.polynomial.vertical.secondary.joint
import proof.vertical.long_single_created
import proof.polynomial.vertical.created.witness
import proof.polynomial.vertical.created.absolute
import proof.polynomial.vertical.projected.tail

/-!
# Projection

This module collects the following parts, each in its own section:

- `jacobi`: Uniform energy of the free Jacobi sequence, including its positive-depth operator norms
- `jacobi_probability`: A common Gaussian event for every free Jacobi forcing and static output
- `projection`: The actual Gram projection of the signed created source
-/

/-! ## `jacobi` -/

section

/-! # Uniform energy of the free Jacobi sequence, including its positive-depth operator norms -/
open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open PatternExpansion ProperRecursion JacobiKernel OriginalEstimatesProof
variable {ι : Type*} [Fintype ι] {d m N : ℕ}

abbrev FreeJacobiIndex (L : ℕ) := (Option (Fin L) ⊕ Bool) ⊕ Fin L

noncomputable def freeJacobiTest (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ) (L : ℕ)
    (v : Fin m→ Fin d→ℝ) : FreeJacobiIndex L → ℝ :=
  let Y := familyWrap v τ w
  fun x=>match x with
  | .inl (.inl none) => frobInner (seedForcing v γ Y) (seedForcing v γ Y)
  | .inl (.inl (some j)) => frobInner (mpForcing v γ Y j) (mpForcing v γ Y j)
  | .inl (.inr false) => frobInner (Y L) (Y L)
  | .inl (.inr true) => frobInner (Y (L+1)) (Y (L+1))
  | .inr j => ‖Y (j.val+1)‖^2

theorem freeJacobiTest_nonneg (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ) (L : ℕ)
    (v : Fin m→ Fin d→ℝ) (x : FreeJacobiIndex L) :
    0≤ freeJacobiTest τ w γ L v x := by
  rcases x with ((_|j)|(_|_))|j <;> first | exact frobInner_self_nonneg _ | exact sq_nonneg _

theorem freeJacobiTest_integrable (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ) (L : ℕ)
    (hL : 0< L) (x : FreeJacobiIndex L) :
    Integrable (fun v : Fin m→ Fin d→ℝ=>freeJacobiTest τ w γ L v x) (gaussianSample d m) := by
  have hst (j : ℕ) (a b : Fin d) : IsPolyFn (fun v : Fin m→ Fin d→ℝ=>familyWrap v τ w (j+1) a b) :=
    base_polynomial (fun i=>(FramedShape.stem (j+1) (τ i)).toShape) w a b
  rcases x with ((_|j)|(_|_))|j
  · apply integrable_frob
    intro a b
    simp only [seedForcing_familyWrap,seedForcing_framedWrap_eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun i _=>(IsPolyFn.sum _ (fun u _=>((freeTermShape (τ i) u).matrix_isPolyFn a b).smul _)).smul _
  · apply integrable_frob
    intro a b
    simp only [mpForcing_familyWrap,mpForcing_framedWrap_eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun i _=>(IsPolyFn.sum _ (fun u _=>((wrapTermShape (τ i) j u).matrix_isPolyFn a b).smul _)).smul _
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    exact integrable_frob (hst s)
  · exact integrable_frob (hst L)
  · exact integrable_polynomial_matrix_norm_pow _ (hst j) 2

private theorem free_price {d N : ℝ} (hd : 1≤ d) (hN : 1≤ N) :
    let P := 2^60*(N+1)^6/Real.sqrt d
    2*(64^2*256*10^4*N^6/d)+2*(2*N/d^2)^2≤ P ∧
    2*(64^2*256*10^4*N^6/d)+4*(13*N/d)^2+4*(8*N/d)^2≤ P ∧
    Real.sqrt (2^45/d)*(32*(N+1)^3)^2≤ P ∧ 1/d≤ P := by
  intro P
  have hd0 := zero_lt_one.trans_le hd
  have he : Real.sqrt d≤ d := (Real.sqrt_le_iff.mpr ⟨hd0.le,le_self_pow₀ hd (by decide : 2≠0)⟩)
  have hs := Real.sqrt_pos.mpr hd0
  have hN0 := zero_le_one.trans hN
  have hpow : N^2≤ N^6 := pow_le_pow_right₀ hN (by decide)
  have hdiv : 1/d≤1/Real.sqrt d := one_div_le_one_div_of_le hs he
  have hNs : N^6≤(N+1)^6 := by gcongr;linarith
  have hrat (a : ℝ) : (a*N/d)^2≤ a^2*N^6/d := by
    rw [div_pow,mul_pow]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hd0 (le_self_pow₀ hd (by decide : 2≠0)))
  have htwo : (2*N/d^2)^2≤(2*N/d)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hd0 (le_self_pow₀ hd (by decide : 2≠0))
  have hprice : 2^60*N^6/d≤ P := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNs (by norm_num : (0:ℝ)≤2^60)) hd0.le).trans
      (div_le_div_of_nonneg_left (by positivity) hs he)
  have hsq : Real.sqrt (2^45/d)≤2^23/Real.sqrt d := by
    rw [Real.sqrt_div (by positivity)]
    apply div_le_div_of_nonneg_right _ hs.le
    apply (Real.sqrt_le_iff).mpr
    norm_num
  refine ⟨?_ , ?_, ?_, ?_⟩
  · apply le_trans _ hprice
    apply (add_le_add_right (mul_le_mul_of_nonneg_left (htwo.trans (hrat 2)) (by norm_num : (0:ℝ)≤2)) _).trans
    simp only [←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ hd0.le
    nlinarith only [pow_nonneg hN0 6]
  · apply le_trans _ hprice
    apply (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (hrat 13) (by norm_num : (0:ℝ)≤4)) _) (mul_le_mul_of_nonneg_left (hrat 8) (by norm_num : (0:ℝ)≤4))).trans
    simp only [←mul_div_assoc,←add_div]
    apply div_le_div_of_nonneg_right _ hd0.le
    nlinarith only [pow_nonneg hN0 6]
  · apply (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans
    dsimp only [P]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hs.le
    calc _ = (2^23*32^2)*(N+1)^6 := by ring
         _ ≤ _ := by gcongr; norm_num
  · apply hdiv.trans
    exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith only [hN]))) hs.le

theorem freeJacobiTest_energy (τ : ι→ FramedShape) (w : ι→ℝ) (γ : ℝ) (L : ℕ) (hL : 0< L)
    (ha : ∀i,GeometricWord.Admissible (τ i).toShape) (hf : ∀i,CreatedFree (τ i).toShape)
    (hi : ∀i u a,(τ i).toShape.index u a≤6)
    (hγ : 1/4≤γ) (hu : γ≤1) (hd : 1≤ d) (hN : 1≤ N) (hm : m≤ d^2)
    (hcal : γ=2*(m:ℝ)/(d:ℝ)^2) (hlarge : 300*(N:ℝ)≤ d) (htail : γ^L≤1/(d:ℝ))
    (hvol : ∀i,(τ i).squares+((τ i).interior+2)+2*L+6≤ N) (x : FreeJacobiIndex L) :
    let Z := baseField (d:=d) (m:=m) (fun i=>(τ i).toShape) (fun i=>|w i|)
    (∫v,freeJacobiTest τ w γ L v x ∂gaussianSample d m)≤
      (2^60*(N+1:ℝ)^6/Real.sqrt d)*(∫v,frobInner (Z v) (Z v) ∂gaussianSample d m) := by
  intro Z
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hcal' : (m:ℝ)=γ/2*(d:ℝ)^2 := by rw [hcal];field_simp
  have hp := free_price (Nat.one_le_cast.mpr hd) (Nat.one_le_cast.mpr hN)
  have hpos : 0≤∫v,frobInner (Z v) (Z v) ∂gaussianSample d m := integral_nonneg (fun v=>frobInner_self_nonneg (Z v))
  have hγ0 : 0≤γ := by linarith only [hγ]
  have hb i (j : ℕ) (hj : j≤ L) :
      (FramedShape.stem j (τ i)).squares+1≤ N ∧ (FramedShape.stem j (τ i)).interior+2+2≤ N := by
    rw [FramedShape.stem_squares,FramedShape.stem_interior]
    have h:=hvol i
    omega
  rcases x with ((_|j)|b)|j
  · exact (integral_free_forcing τ w γ ha hf hi hd hN hm hcal' (fun i=>(hb i 0 (Nat.zero_le _)).1)
      (fun i=>(hb i 0 (Nat.zero_le _)).2)).trans (mul_le_mul_of_nonneg_right hp.1 hpos)
  · exact (integral_later_forcing_unoriented τ w γ j ha hi hγ hu hd hN hm hcal' hlarge
      (fun i=>(hb i _ j.isLt).1) (fun i=>(hb i _ j.isLt).2)).trans (mul_le_mul_of_nonneg_right hp.2.1 hpos)
  · have ht (s : ℕ) (hs : L ≤ s) (hs0 : 0 < s) :
        (∫v : Fin m→ Fin d→ℝ,frobInner (familyWrap v τ w s) (familyWrap v τ w s) ∂gaussianSample d m) ≤ (2^60*(N+1:ℝ)^6/Real.sqrt d)*(∫v,frobInner (Z v) (Z v) ∂gaussianSample d m) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0.ne'
      exact (Canonical.integral_stem_base τ w hd hcal (j+1)).trans (mul_le_mul_of_nonneg_right
        (((pow_le_pow_of_le_one hγ0 hu hs).trans htail).trans hp.2.2.2) hpos)
    cases b
    · exact ht L le_rfl hL
    · exact ht (L+1) (Nat.le_succ _) (by omega)
  · have he := Canonical.stem_operator_energy hd hm τ w j N
      (fun i=>by have h:=(hb i j j.isLt.le).1;omega)
      (fun i=>by have h:=(hb i j j.isLt.le).2;omega)
    rw [←hcal] at he
    apply he.trans
    calc _ = (Real.sqrt (2^45/(d:ℝ))*(32*(N+1:ℝ)^3)^2)*γ^j.val*(∫v,frobInner (Z v) (Z v) ∂gaussianSample d m) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ0 hu)).trans hp.2.2.1) hpos

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end

/-! ## `jacobi_probability` -/

section

/-! # A common Gaussian event for every free Jacobi forcing and static output -/
open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof RemainingScaffold.RadialCoefficientTransfer
  DerivativeFourier.Secondary InitialSourceDerivative JacobiKernel PatternExpansion HorizontalSpaceSupport
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def createdAbsoluteBase {d m : ℕ} (H : FramedCombination) (L : ℕ)
    (v : Fin m→ Fin d→ℝ) :=
  baseField (fun i=>(signedCreatedFrame H L i).toShape) (fun i=>|signedCreatedCoefficient H L d m i|) v

def CreatedAbsoluteEnergy {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ) : Prop :=
  ∃A : ℝ, 0≤ A ∧ ∀ᶠ d in atTop,
    let Z := createdAbsoluteBase (d:=d) (m:=m d) (horizontalSource c d) (T d)
    (∫v,frobInner (Z v) (Z v) ∂gaussianSample d (m d))≤ A*(K d:ℝ)^16

theorem created_jacobi_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (habs : CreatedAbsoluteEnergy (m:=m) c) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      let H := horizontalSource c d
      let L := T d
      ∀i,freeJacobiTest (signedCreatedFrame H L) (signedCreatedCoefficient H L d (m d))
        (aspect d (m d)) L v i≤(1/(K d:ℝ)^6)^2) := by
  obtain ⟨A,hA,habs⟩ := habs
  let C := 45*(polynomialSizeCutoff+1)+10
  let B := 2^60*(9*C)^6*A
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hB : 0≤ B := by dsimp only [B];positivity
  have hl := (polynomialDegree.pow_div_dimension 41 (t:=1/2) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [←Real.sqrt_eq_rpow] at hl
  have he := ENNReal.tendsto_ofReal (hl.const_mul (5*B))
  simp only [mul_zero,ENNReal.ofReal_zero] at he
  apply feedback_good_of_rate he
  have hdlim := (polynomialDegree.pow_div_dimension 2 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  filter_upwards [ha.aspect_range,hc,habs,feedback_dimensions ha,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ),
    hdlim.eventually_le_const (show 0<(2400*C)⁻¹ by positivity)] with d hg h1 hAabs hm hcap hk hd hsmall
  let k : ℝ := K d
  let L := T d
  let γ := aspect d (m d)
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let N := 8*(V+L+4)
  let H := horizontalSource c d
  let τ := signedCreatedFrame H L
  let w := signedCreatedCoefficient H L d (m d)
  let μ := gaussianSample d (m d)
  let E (i : FreeJacobiIndex L) (v : Fin (m d)→ Fin d→ℝ) := freeJacobiTest τ w γ L v i
  let R := 1/k^6
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hk1 : 1≤ k := Nat.one_le_cast.mpr hk
  have hk0 := zero_lt_one.trans_le hk1
  have hR : 0< R := by dsimp only [R];positivity
  have hL : 0< L := by have h : 2≤ L := hcap.2.1;omega
  have hLk : (L:ℝ)≤ k := Nat.cast_le.mpr (show L≤ K d from hcap.2.2)
  obtain ⟨_,_,_,_,_,hW⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (V+L+4:ℝ)≤ C*k^2 at hW
  have hNreal : (N:ℝ)=8*(V+L+4:ℝ) := by simp [N]
  have hn : (N+1:ℝ)≤9*C*k^2 := by
    rw [hNreal]
    linarith only [hW,Nat.cast_nonneg (α:=ℝ) V,Nat.cast_nonneg (α:=ℝ) L]
  have hlarge : 300*(N:ℝ)≤ d := by
    change k^2/(d:ℝ)^(1:ℝ)≤(2400*C)⁻¹ at hsmall
    rw [Real.rpow_one,div_le_iff₀ hd0,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hsmall
    rw [hNreal]
    linarith only [hW,hsmall]
  have hproper : ∀q∈H.support,ProperHorizontalShape q := horizontalSpace_support
    (properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1))
  have hsize : ∀q∈H.support,q.toShape.vertexCount≤ V := properHorizontalPolynomial_support_vertexCount _ _ _ _
    (retained_support_cost _ _ _ _)
  have hmeta := signedCreatedFrame_metadata H hproper L V hsize
  have hfree := signedCreatedFrame_free H L (fun q h j=>FramedShape.admissible_stem j (hproper q h).admissible)
    (fun q h=>InitialRootedWick.horizontal_source_regularColumns (hproper q h))
  have h0 (i) : (∫v,E i v ∂μ)≤ B*k^28/Real.sqrt d := by
    have h := freeJacobiTest_energy τ w γ L hL (fun i=>(hmeta i).1) hfree
      (fun i=>(hmeta i).2.2.1) hg.1 (hg.2.trans (by norm_num)) hd (by dsimp only [N];omega)
      hm.2.1 rfl hlarge (tail_price hd (by dsimp only [γ,aspect];positivity) hg.2 (le_rfl : L≤ L))
      (fun i=>by have h:=(hmeta i).2.2.2;change (τ i).squares+((τ i).interior+2)≤ V+3*L+3 at h;dsimp only [N];omega) i
    apply h.trans
    calc _ ≤ (2^60*(9*C*k^2)^6/Real.sqrt d)*(A*k^16) := mul_le_mul
                 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (by positivity)) (Real.sqrt_nonneg _))
                 hAabs (integral_nonneg fun _=>frobInner_self_nonneg _) (by positivity)
         _ = _ := by dsimp only [B];ring
  let U (v : Fin (m d)→ Fin d→ℝ) := ∑i,E i v
  have hi (i) : Integrable (E i) μ := freeJacobiTest_integrable τ w γ L hL i
  have hI : Integrable U μ := integrable_finsetSum _ (fun i _=>hi i)
  have hsum : (∫v,U v ∂μ)≤5*k*(B*k^28/Real.sqrt d) := by
    rw [show (∫v,U v ∂μ)=_ from integral_finsetSum _ (fun i _=>hi i)]
    apply (Finset.sum_le_sum fun i _=>h0 i).trans
    simp only [Finset.sum_const,Finset.card_univ,FreeJacobiIndex,Fintype.card_sum,Fintype.card_option,
      Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (mul_nonneg hB (pow_nonneg hk0.le _)) (Real.sqrt_nonneg _))
    change (L:ℝ)+1+2+L≤5*k
    linarith only [hLk,hk1]
  have hp (v) (i) : 0≤ E i v := freeJacobiTest_nonneg τ w γ L v i
  apply ((hI.div_const (R^2)).measure_le_integral (.of_forall fun v=>div_nonneg (Finset.sum_nonneg fun i _=>hp v i) (sq_nonneg R)) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right hsum (sq_nonneg R)).trans_eq
    change 5*k*(B*k^28/Real.sqrt d)/(1/k^6)^2=5*B*(k^41/Real.sqrt d)
    field_simp
  · intro v hv
    change ¬(∀i,E i v≤ R^2) at hv
    apply (one_le_div (sq_pos_of_pos hR)).mpr
    by_contra! h
    apply hv
    intro i
    exact (Finset.single_le_sum (f:=fun i=>E i v) (fun i _=>hp v i) (Finset.mem_univ i)).trans h.le

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `projection` -/

section

/-! # The actual Gram projection of the signed created source -/
open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof RemainingScaffold.RadialCoefficientTransfer
  DerivativeFourier.Secondary InitialSourceDerivative JacobiKernel PatternExpansion HorizontalSpaceSupport
  CompressedLiftGram RemainingScaffold.VerticalLong.SingleHitDefect
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

theorem signed_created_projection_probability_of_absolute {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (habs : CreatedAbsoluteEnergy (m:=m) c) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => QFBound
      (constraintImage v (signedCreatedField (horizontalSource c d) v (T d))) (40000*finiteForcingRadius d)) := by
  have hraw : GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
    QFBound (signedCreatedField (horizontalSource c d) v (T d)) (finiteForcingRadius d)) := signed_created_probability c ha hc hv
  apply (((created_jacobi_probability c ha hc habs).and hraw).and (feedback_source_gates c ha hc hv)).mono
  filter_upwards [ha.aspect_range,hc,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hg h1 hcap hk v h
  let k : ℝ := K d
  let L := T d
  let γ := aspect d (m d)
  let H := horizontalSource c d
  let R := 1/k^6
  let τ := signedCreatedFrame H L
  let w := signedCreatedCoefficient H L d (m d)
  let Y := familyWrap v τ w
  have hR : 0≤ R := by dsimp only [R];positivity
  have hk1 : 1≤ k := Nat.one_le_cast.mpr hk
  have hk0 := zero_lt_one.trans_le hk1
  have hLk : (L:ℝ)≤ k := Nat.cast_le.mpr (show L≤ K d from hcap.2.2)
  have hp : ∀i,freeJacobiTest τ w γ L v i≤ R^2 := h.1.1
  have hs i : (Y i).IsSymm := familyWrap_isSymm v τ w i
  have hJ := (qfBound_typeA v hg.1 hg.2 h.2.1 Y hs (fun i=>familyWrap_offDiag v τ w i) L hR
    (hp (.inl (.inl none))) (fun j hj=>hp (.inl (.inl (some ⟨j,hj⟩))))
    (hp (.inl (.inr false))) (hp (.inl (.inr true)))).1
  have hH : ∀q∈H.support,ProperHorizontalShape q := horizontalSpace_support
    (properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1))
  have heq : Y 0=signedCreatedField H v L := familyWrap_signedCreated_eq_actual H L
    (fun q h=>InitialWrapHermite.degreeFourRows_of_horizontalShape (hH q h))
    (fun q h=>InitialRootedWick.horizontal_source_regularColumns (hH q h)) v
  have hbase : QFBound (Y 0) (finiteForcingRadius d) := heq.symm ▸ h.1.2
  have hplus (j : ℕ) (hj : j< L) : QFBound ((-1:ℝ)^(j+1) • Y (j+1)) R := by
    have ho : ‖Y (j+1)‖≤ R := (sq_le_sq₀ (norm_nonneg _) hR).mp (hp (.inr ⟨j,hj⟩))
    simpa only [abs_pow,abs_neg,abs_one,one_pow,one_mul] using
      (qfBound_of_symmetric_operatorNorm (hs _) ho).smul ((-1:ℝ)^(j+1))
  have hZ : QFBound (alternatingSeries Y L) ((L:ℝ)*R+finiteForcingRadius d) := by
    rw [alternatingSeries,Finset.sum_range_succ']
    simp only [pow_zero,one_smul]
    exact (qfBound_sum_range hplus).add hbase
  have hγ : |1-γ|≤1 := by rw [abs_of_nonneg (by linarith only [hg.2] : 0≤1-γ)];linarith only [hg.1]
  have hZ' : QFBound ((1-γ) • alternatingSeries Y L) ((L:ℝ)*R+finiteForcingRadius d) :=
    (hZ.smul _).mono ((mul_le_mul_of_nonneg_right hγ (by unfold finiteForcingRadius;positivity)).trans_eq (one_mul _))
  have hker := hJ.add hZ'
  rw [sub_add_cancel] at hker
  have hproj := hbase.add hker.neg
  rw [show Y 0 + -(Y 0-offdiagInverseProjection v (Y 0)) = offdiagInverseProjection v (Y 0) by abel,heq] at hproj
  apply hproj.mono
  have hL3 : (L:ℝ)+3≤4*k := by linarith only [hLk,hk1]
  have hh : 2100*((L:ℝ)+3)^2*R≤33600*(1/k^4) := by
    calc _ ≤ 2100*(4*k)^2*(1/k^6) := by dsimp only [R];gcongr
         _ = _ := by field_simp;ring
  have hLR : (L:ℝ)*R≤1/k^4 := by
    apply (mul_le_mul_of_nonneg_right hLk hR).trans
    change k*(1/k^6)≤1/k^4
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul,pow_succ'] using pow_le_pow_right₀ hk1 (show 5≤6 by decide)
  change 1/k^4+(2100*((L:ℝ)+3)^2*R+((L:ℝ)*R+1/k^4))≤40000*(1/k^4)
  linarith only [hh,hLR,(by positivity : 0≤1/k^4)]

theorem deleted_inverse_probability_of_absolute {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (habs : CreatedAbsoluteEnergy (m:=m) c) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => QFBound
      (coordinateInverse v (signedDeletedCoordinates (horizontalSource c d) (T d))) (40005*finiteForcingRadius d)) := by
  have hdif : GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => QFBound
      (constraintImage v (signedCreatedField (horizontalSource c d) v (T d))-
        coordinateInverse v (signedDeletedCoordinates (horizontalSource c d) (T d))) (5*finiteForcingRadius d)) :=
    created_image_deleted_probability c ha hc hv
  apply ((signed_created_projection_probability_of_absolute c ha hc hv habs).and hdif).mono
  exact .of_forall fun d v h=>by
    let X := constraintImage v (signedCreatedField (horizontalSource c d) v (T d))
    let Y := coordinateInverse v (signedDeletedCoordinates (horizontalSource c d) (T d))
    have hh := h.1.add h.2.neg
    change QFBound (X + -(X-Y)) _ at hh
    simpa only [show X + -(X-Y)=Y by abel,show 40000*finiteForcingRadius d+5*finiteForcingRadius d=40005*finiteForcingRadius d by ring] using hh

theorem signed_created_projection_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => QFBound
      (constraintImage v (signedCreatedField (horizontalSource c d) v (T d))) (40000*finiteForcingRadius d)) :=
  signed_created_projection_probability_of_absolute c ha hc hv (signed_created_absolute_energy c ha hc hv)

theorem deleted_inverse_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => QFBound
      (coordinateInverse v (signedDeletedCoordinates (horizontalSource c d) (T d))) (40005*finiteForcingRadius d)) :=
  deleted_inverse_probability_of_absolute c ha hc hv (signed_created_absolute_energy c ha hc hv)

end EllipsoidFitting.Quantitative.polynomialWitness

end
