import proof.polynomial.vertical.secondary.polynomial
import proof.polynomial.vertical.rsc.probability
import proof.polynomial.vertical.projected.hessian_energy
import proof.polynomial.vertical.leading
import proof.vertical.long_single_created

/-! # Absolute physical energy of the original signed-created family -/
open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open BipartiteShape PatternExpansion ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport
  FreshBoundaryCovariance VerticalLongFiniteCoefficients VerticalTailVariance Quantitative
  RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m : ℕ}

private abbrev Parents (H : FramedCombination) (T : ℕ) := Fin (T+1) × H.support
private def parent (H : FramedCombination) (T : ℕ) (i : Parents H T) := FramedShape.stem i.1.val i.2.val

private def createdPattern (τ : FramedShape) (p : SingleCreatedIndex τ) : Pattern τ.toShape × (Fin 4→ Bool) :=
  ((none,some p.1,p.2.1),p.2.2)

private theorem createdPattern_inj (τ : FramedShape) : Function.Injective (createdPattern τ) := by
  rintro ⟨a,b,x⟩ ⟨c,d,y⟩ h
  simpa only [createdPattern,Prod.mk.injEq,Option.some.injEq,true_and,and_assoc] using h

private noncomputable def createdSelection (τ : FramedShape) := (singleCreatedActiveTerms τ).image (createdPattern τ)

private theorem selected_created_eq (H : FramedCombination) (T : ℕ) (v : Fin m→ Fin d→ℝ) :
    baseField (fun i=>(signedCreatedFrame H T i).toShape) (fun i=>|signedCreatedCoefficient H T d m i|) v =
      selectedField (fun i=>(parent H T i).toShape) (fun i=>2*|H i.2.val|) (fun i=>createdSelection (parent H T i)) v := by
  simp only [baseField,selectedField,Fintype.sum_sigma,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro τ _
  let σ := FramedShape.stem j.val τ.val
  change _ = (2*|H τ.val|) • ∑x∈(singleCreatedActiveTerms σ).image (createdPattern σ),
      termCoeff σ.toShape d m x.1 x.2 • (termShape σ.toShape x.1 x.2).matrix v
  rw [Finset.sum_image (fun _ _ _ _ hh=>createdPattern_inj σ hh),Finset.smul_sum]
  rw [←Finset.sum_coe_sort (singleCreatedActiveTerms σ)]
  apply Finset.sum_congr rfl
  intro p _
  have hn := (Finset.mem_filter.mp p.property).2.2
  have hs := ((termShape σ.toShape (none,some p.val.1,p.val.2.1) p.val.2.2).toFramedIso
    (termShape_left_ne_right σ.toShape _ _ hn)).matrix_eq v
  simp only [signedCreatedCoefficient,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (coeff_nonneg ..),
    abs_of_nonneg (by norm_num : (0:ℝ)≤2),smul_smul]
  exact congrArg (_ • ·) hs

private theorem absolute_parents_energy_of_levels {T : ℕ} (H : FramedCombination) {U : ℝ}
    (hparent : ∀j : Fin (T+1),∀w : FramedShape → ℝ, (∀τ,|w τ|≤2) →
      (∫v : Fin m → Fin d → ℝ, frobInner (weightedLevel v (boundarySourceDepth j.val) w H)
        (weightedLevel v (boundarySourceDepth j.val) w H) ∂gaussianSample d m) ≤ U) :
    let Z := baseField (d:=d) (m:=m) (fun i=>(parent H T i).toShape) (fun i=>abs (2*|H i.2.val|))
    (∫v,frobInner (Z v) (Z v) ∂gaussianSample d m)≤(T+1:ℝ)^2*U := by
  intro Z
  let w (τ : FramedShape) : ℝ := if 0≤ H τ then 2 else -2
  let X (j : Fin (T+1)) (v : Fin m→ Fin d→ℝ) := weightedLevel v (boundarySourceDepth j.val) w H
  have he (v : Fin m→ Fin d→ℝ) : Z v=∑j : Fin (T+1),X j v := by
    simp only [Z,baseField,X,weightedLevel,Finsupp.linearCombination_apply,Finsupp.sum,Fintype.sum_prod_type,smul_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.sum_coe_sort H.support]
    apply Finset.sum_congr rfl
    intro τ _
    rw [stem_eq_frame]
    apply congrArg (· • (FramedShape.stem j.val τ.val).toShape.matrix v)
    change abs (2*|H τ.val|)=H τ.val*w τ.val
    rw [abs_of_nonneg (by positivity : 0≤2*|H τ.val|)]
    dsimp only [w]
    split
    · next h => rw [abs_of_nonneg h];ring
    · next h => rw [abs_of_neg (lt_of_not_ge h)];ring
  have hi (j : Fin (T+1)) : Integrable (fun v=>frobInner (X j v) (X j v)) (gaussianSample d m) := by
    apply integrable_frob
    intro i l
    simp only [X,weightedLevel,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun τ _ => (((frameOf (boundarySourceDepth j.val) τ).toShape.matrix_isPolyFn i l).smul _).smul _)
  have hh (j : Fin (T+1)) : (∫v,frobInner (X j v) (X j v) ∂gaussianSample d m)≤ U :=
    hparent j w (fun _=>by dsimp [w];split <;> norm_num)
  simp_rw [he]
  apply (integral_mono_of_nonneg (.of_forall fun _=>frobInner_self_nonneg _)
    ((integrable_finsetSum Finset.univ (fun j _=>hi j)).const_mul (T+1:ℝ))
    (.of_forall (fun v=>by simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
      (frob_sum_le_card Finset.univ (fun j=>X j v))))).trans
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>hi j)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _=>hh j)) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- Absolute created energy for an arbitrary supported source with a uniform
bound on its signed, weighted parent levels. -/
theorem absolute_created_energy_of_levels {V T : ℕ} (hd : 0< d) (hm' : m≤ d^2)
    (H : FramedCombination) (hp : ∀τ∈H.support,ProperHorizontalShape τ)
    (hv : ∀τ∈H.support,τ.toShape.vertexCount ≤ V) {U : ℝ}
    (hparent : ∀j : Fin (T+1),∀w : FramedShape → ℝ, (∀τ,|w τ|≤2) →
      (∫v : Fin m → Fin d → ℝ, frobInner (weightedLevel v (boundarySourceDepth j.val) w H)
        (weightedLevel v (boundarySourceDepth j.val) w H) ∂gaussianSample d m) ≤ U) :
    let N := V+2*T+2
    let X := baseField (d:=d) (m:=m) (fun i=>(signedCreatedFrame H T i).toShape)
      (fun i=>|signedCreatedCoefficient H T d m i|)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m) ≤
      64^2*256*6^4*(N:ℝ)^6/(d:ℝ)*((T+1:ℝ)^2*U) := by
  intro N X
  let τ := parent H T
  let σ := fun i=>(τ i).toShape
  let w := fun i : Parents H T=>2*|H i.2.val|
  let F := fun i=>createdSelection (τ i)
  have hshape (i : Parents H T) : ProperHorizontalShape i.2.val := hp _ i.2.property
  have ha (i) : GeometricWord.Admissible (σ i) := FramedShape.admissible_stem i.1.val (hshape i).admissible
  have hi (i) (u a) : (σ i).index u a+4≤6 := by
    have h := FramedShape.stem_boundedIndex i.1.val (hshape i).boundedIndex u.val a.val
    change (FramedShape.stem i.1.val i.2.val).edge u.val a.val+4≤6
    omega
  have h₁ (i) : (σ i).squares+1≤ N := by
    have h := hv i.2.val i.2.property; change i.2.val.squares+(i.2.val.interior+2)≤ V at h
    change (FramedShape.stem i.1.val _).squares+1≤_
    rw [FramedShape.stem_squares];dsimp only [N];have := i.1.isLt;omega
  have h₂ (i) : (σ i).circles+2≤ N := by
    have h := hv i.2.val i.2.property; change i.2.val.squares+(i.2.val.interior+2)≤ V at h
    change (FramedShape.stem i.1.val _).interior+2+2≤_
    rw [FramedShape.stem_interior];dsimp only [N];have := i.1.isLt;omega
  have hM := integral_selected_le σ w F 6 hd (by dsimp only [N];omega) hm' (by decide) hi ha h₁ h₂
    (fun i π b hπ hv _=> by
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hπ
      rcases he with ⟨⟩
      apply secondary_budget (σ i) (ha i) (τ i).boundary_distinct _ _ hv
      exact singleCreated_not_leading (τ i) (ha i) p (Finset.mem_filter.mp hp).1 hv)
  simp only [X,selected_created_eq]
  exact hM.trans (mul_le_mul_of_nonneg_left (absolute_parents_energy_of_levels H hparent) (by positivity))

theorem absolute_created_energy {D S T : ℕ} (hd : 0< d) (hm' : m≤ d^2) {γ B : ℝ}
    (hg : 0≤γ) (hu : γ≤1) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hm : orderedMass γ f≤1) (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) :
    let H := properHorizontalPolynomial b D f
    let N := 3*(D*S)+1+2*T+2
    let X := baseField (d:=d) (m:=m) (fun i=>(signedCreatedFrame H T i).toShape) (fun i=>|signedCreatedCoefficient H T d m i|)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m)≤64^2*256*6^4*(N:ℝ)^6*(T+1:ℝ)^2*(2*(D+1:ℝ)^2*B^2*2^2) := by
  intro H N X
  apply (absolute_created_energy_of_levels hd hm' H
    (horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace _ _ _ hf))
    (properHorizontalPolynomial_support_vertexCount b D f S hs) (fun j w hw =>
      weighted_level_energy hd hg hu hcal f hf hm b hb _ w (by norm_num : (0:ℝ)≤2)
        (fun a ha c => hw _))).trans_eq
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp
  ring

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof PatternExpansion DerivativeFourier
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

theorem signed_created_absolute_energy {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃A : ℝ,0≤ A ∧ ∀ᶠ d in atTop,
      let H := horizontalSource c d
      let Z := Secondary.baseField (d:=d) (m:=m d) (fun i=>(signedCreatedFrame H (T d) i).toShape)
        (fun i=>|signedCreatedCoefficient H (T d) d (m d) i|)
      (∫v,frobInner (Z v) (Z v) ∂gaussianSample d (m d))≤ A*(K d:ℝ)^16 := by
  let C : ℝ := 45*(polynomialSizeCutoff+1)+10
  let A : ℝ := 64^2*256*6^4*(2*C)^6*2^2*(2*15^2*5^2*2^2)
  have hA : 0≤ A := by dsimp only [A];positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [ha.aspect_range,hc,hv,feedback_dimensions ha,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hg hc hv hm hcap hk hd
  let γ := aspect d (m d)
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let f := retained (c d) (K d) D S
  let L := T d
  let N := V+2*L+2
  have hk1 : 1≤ k := Nat.one_le_cast.mpr hk
  have hcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp [γ,aspect];apply le_of_eq;ring
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have h := Secondary.absolute_created_energy (D:=D) («T»:=L) hd hm.2.1 (le_trans (by norm_num) hg.1)
    (hg.2.trans (by norm_num)) hcal f (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hv
    (activationCoefficients (K d)) (activationCoefficients_abs_le _)
  obtain ⟨hD,hL,_,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (L:ℝ)+1≤2*k at hL
  change (V+L+2:ℝ)≤ C*k^2 at hW
  have hN : (N:ℝ)≤2*C*k^2 := by
    dsimp only [N];push_cast;linarith only [hW,Nat.cast_nonneg (α:=ℝ) V]
  apply h.trans
  change 64^2*256*6^4*(N:ℝ)^6*(L+1:ℝ)^2*(2*(D+1:ℝ)^2*5^2*2^2)≤_
  calc _ ≤ 64^2*256*6^4*(2*C*k^2)^6*(2*k)^2*(2*(15*k)^2*5^2*2^2) := by gcongr
       _ = A*k^16 := by dsimp only [A];ring

end EllipsoidFitting.Quantitative.polynomialWitness
