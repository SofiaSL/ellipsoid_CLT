import roadmap.critical_glue_block_projection
import roadmap.critical_horizontal_short_first
import graph.vertical.physical.pair_fiber_identity
import roadmap.critical_glue_block_sampling
import roadmap.critical_glue
import graph.gaussian.centered_quadratic_moment

/-!
# Critical glue kernel cost energy

This module collects the following parts, each in its own section:

- `critical_glue_root_conditional`: A conditional operator estimate for the actual signed glue block
- `critical_glue_block_transfer`: Operator tails for the reconstructed one-row matrix
- `critical_glue_root_isometry`: Second-moment isometry for the signed row kernel
- `critical_glue_energy_kernel`: Calibrated square mass of the exposed diagonal kernel
- `critical_glue_gram_energy`: A second moment for a hollow weighted Gaussian Gram block
- `critical_glue_kernel_cost_energy`: Row-pinned kernel square mass with tree-cost weights
-/

/-! ## `critical_glue_root_conditional` -/

section

/-! # A conditional operator estimate for the actual signed glue block

All columns outside the reserved set can be prescribed arbitrarily. The
row weights in the tail bound are evaluated at that same exterior.
-/

open MeasureTheory Matrix
open scoped Classical BigOperators NNReal ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative PhysicalColumnLeverage

variable {d m p : ℕ}

def refreshGlueColumns (I : Finset (Fin d)) (outside fresh : Fin m → Fin d → ℝ) (s : Fin m) (c : Fin d) : ℝ :=
  if c∈I then fresh s c else outside s c

/-- After resampling every coordinate in the block, the concrete clean
matrix uses only the old exterior for its weights and the fresh block
for its two endpoint factors. -/
theorem clean_glue_block_refresh (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → glueOverlap z) (hinv : columnInvariant P)
    (n : Fin 3) (I : Finset (Fin d)) (e : Fin p ↪ Fin d) (he : ∀i,e i∈I)
    {b c : Fin d} (hb : b∈I) (hc : c∈I) (hbc : b≠c) (outside fresh : Fin m → Fin d → ℝ) :
    (glueSector f a (fun z => P z ∧ cleanGlueBlock I n z) n (refreshGlueColumns I outside fresh)).submatrix e e =
      hollowGram e (glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I n z) n outside b c) fresh := by
  ext i j
  rw [Matrix.submatrix_apply,hollowGram_apply]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,glueSector_diag_zero f a _ (fun z hz => hP z hz.1)]
  · rw [ite_eq_right h,clean_glue_block_gram f a P hP hinv n I _ (he i) (he j) hb hc (e.injective.ne h) hbc,
      clean_root_kernel_outside f a P n I (refreshGlueColumns I outside fresh) outside (fun s t ht => ite_eq_right ht) b c]
    simp only [refreshGlueColumns,he,ite_true]

/-- Conditional Bernstein estimate for the clean signed glue-sector
operator. Its conditional variance budget is exactly the squared sum
of the exposed row weights. -/
theorem clean_glue_block_conditional_bernstein (hd : 0< d) (hp : 0< p)
    (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → glueOverlap z) (hinv : columnInvariant P)
    (n : Fin 3) (I : Finset (Fin d)) (e : Fin p ↪ Fin d) (he : ∀i,e i∈I)
    {b c : Fin d} (hb : b∈I) (hc : c∈I) (hbc : b≠c) (outside : Fin m → Fin d → ℝ)
    (L T : ℝ) (hL : 0< L) (hT : 0≤ T)
    (h1 : ∀s,|glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I n z) n outside b c s|≤ L)
    (h2 : (∑s,(glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I n z) n outside b c s)^2)≤ L^2*T) :
    gaussianSample d m {fresh | 72*L*T/(d:ℝ) <
      ‖(glueSector f a (fun z => P z ∧ cleanGlueBlock I n z) n (refreshGlueColumns I outside fresh)).submatrix e e‖} ≤
      ENNReal.ofReal (((16*p+1)^p:ℕ)*(2*Real.exp (-T))) := by
  simp_rw [clean_glue_block_refresh f a P hP hinv n I e he hb hc hbc]
  exact hollowGram_operator_bernstein hd hp e _ L T hL hT h1 h2

/-- Resampling a block independently of the original sample preserves the
law of the full array. -/
theorem measurePreserving_refreshGlueColumns (I : Finset (Fin d)) :
    MeasurePreserving (Function.uncurry (refreshGlueColumns (m:=m) I))
      ((gaussianSample d m).prod (gaussianSample d m)) (gaussianSample d m) := by
  let μ := GaussianLinearHilbertMoment.iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let ν := Measure.pi (fun _ : {i : Fin d // i∉I} => μ)
  let η := Measure.pi (fun _ : {i : Fin d // ¬i∉I} => μ)
  let ψ := (sampleColumnTranspose d m).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => Fin m → ℝ) (fun i => i∉I))
  have hh : MeasurePreserving ψ (gaussianSample d m) (ν.prod η) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin d => μ) (fun i => i∉I)).comp
      (measurePreserving_sampleColumnTranspose d m)
  have h := hh.symm.comp (((measurePreserving_fst (μ:=ν) (ν:=η)).comp hh).prod
    ((measurePreserving_snd (μ:=ν) (ν:=η)).comp hh))
  convert h using 1
  funext v
  apply ψ.injective
  change ψ (refreshGlueColumns I v.1 v.2)=ψ (ψ.symm ((ψ v.1).1,(ψ v.2).2))
  rw [ψ.apply_symm_apply]
  apply Prod.ext
  · funext i r
    exact ite_eq_right i.property
  · funext i r
    exact ite_eq_left (of_not_not i.property)


/-- A conditional bound uniform over the exterior holds on the original
Gaussian sample. -/
theorem gaussianSample_le_of_glue_block_fibers (I : Finset (Fin d))
    {B : Set (Fin m → Fin d → ℝ)} (hB : MeasurableSet B) (C : ℝ≥0∞)
    (h : ∀outside,gaussianSample d m {fresh | refreshGlueColumns I outside fresh ∈ B}≤ C) :
    gaussianSample d m B≤ C := by
  let H := measurePreserving_refreshGlueColumns (m:=m) I
  rw [←H.measure_preimage hB.nullMeasurableSet,Measure.prod_apply (hB.preimage H.measurable)]
  exact (lintegral_mono h).trans_eq (by simp)

/-- The original-sample operator estimate on a deterministic row-weight
budget event. The complementary probability is exactly where estimates
on the exterior coefficients are needed. -/
theorem clean_glue_block_bernstein (hd : 0< d) (hp : 0< p)
    (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → glueOverlap z) (hinv : columnInvariant P)
    (n : Fin 3) (I : Finset (Fin d)) (e : Fin p ↪ Fin d) (he : ∀i,e i∈I)
    {b c : Fin d} (hb : b∈I) (hc : c∈I) (hbc : b≠c) (L T : ℝ) (hL : 0< L) (hT : 0≤ T) :
    let K := fun v => glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I n z) n v b c
    let M := fun v => (glueSector f a (fun z => P z ∧ cleanGlueBlock I n z) n v).submatrix e e
    gaussianSample d m {v | (∀s,|K v s|≤ L) ∧ (∑s,(K v s)^2)≤ L^2*T ∧ 72*L*T/(d:ℝ)<‖M v‖} ≤
      ENNReal.ofReal (((16*p+1)^p:ℕ)*(2*Real.exp (-T))) := by
  intro K M
  have hK (s : Fin m) : Measurable (fun v => K v s) := by
    apply IsPolyFn.continuous _ |>.measurable
    unfold K glueRootKernel
    apply IsPolyFn.sum
    intro z _
    split_ifs
    · exact (coordinateHermite_isPolyFn _).smul _
    all_goals exact IsPolyFn.const _
  have hM : Measurable M := Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (glueSector_poly f a _ n (e i) (e j)).continuous.measurable
  have hset : MeasurableSet {v | (∀s,|K v s|≤ L) ∧ (∑s,(K v s)^2)≤ L^2*T ∧ 72*L*T/(d:ℝ)<‖M v‖} := by
    change MeasurableSet ({v | ∀s,|K v s|≤ L} ∩ ({v | (∑s,(K v s)^2)≤ L^2*T} ∩ {v | 72*L*T/(d:ℝ)<‖M v‖}))
    rw [Set.ofPred_forall]
    exact (MeasurableSet.iInter (fun s => measurableSet_le (hK s).abs measurable_const)).inter
      ((measurableSet_le (Finset.measurable_sum _ fun s _ => (hK s).pow_const 2) measurable_const).inter
        (measurableSet_lt measurable_const hM.norm))
  apply gaussianSample_le_of_glue_block_fibers I hset
  intro outside
  have hk (fresh : Fin m → Fin d → ℝ) : K (refreshGlueColumns I outside fresh)=K outside :=
    clean_root_kernel_outside f a P n I _ _ (fun s t ht => ite_eq_right ht) b c
  by_cases h : (∀s,|K outside s|≤ L) ∧ (∑s,(K outside s)^2)≤ L^2*T
  · refine (measure_mono ?_).trans
      (clean_glue_block_conditional_bernstein hd hp f a P hP hinv n I e he hb hc hbc outside L T hL hT h.1 h.2)
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    exact hv.2.2
  · have heq : {fresh | refreshGlueColumns I outside fresh ∈ {v | (∀s,|K v s|≤ L) ∧ (∑s,(K v s)^2)≤ L^2*T ∧ 72*L*T/(d:ℝ)<‖M v‖}}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro fresh hmem
      exact h (hk fresh ▸ ⟨hmem.1,hmem.2.1⟩)
    rw [heq,measure_empty]
    exact bot_le

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_block_transfer` -/

section

/-! # Operator tails for the reconstructed one-row matrix

Projection onto the chosen columns has norm at most one. The conditional
block operator estimate can therefore be used on the zero-padded blocks
in the exact counting identity. Averaging their truncated contributions
avoids taking a union over all possible column sets. -/

open MeasureTheory Filter Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep
variable {d m p : ℕ}

/-- Zero padding a principal submatrix costs no operator norm. -/
theorem padded_block_norm_le (e : Fin p ↪ Fin d) (A : Mat d) (B : Mat p)
    (hon : ∀i j,A (e i) (e j)=B i j)
    (hoff : ∀ i j,i∉Set.range e ∨ j∉Set.range e → A i j=0) : ‖A‖≤‖B‖ := by
  let U : Matrix (Fin d) (Fin p) ℝ := fun k i => if e i=k then 1 else 0
  have hU : Uᵀ*U=1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ k : Fin d,(if e i=k then (1:ℝ) else 0)*(if e j=k then 1 else 0))=_
    simp [e.injective.eq_iff,eq_comm]
  have hN : ‖U‖≤1 := by
    have hsq := realMatrix_l2_opNorm_transpose_mul_self U
    rw [hU] at hsq
    have h1 : ‖(1:Mat p)‖≤1 := by
      rw [Matrix.cstar_norm_def,map_one]
      exact ContinuousLinearMap.norm_id_le
    nlinarith only [hsq,h1]
  have hrow i j : (U*B) (e i) j=B i j := by
    rw [Matrix.mul_apply]
    change (∑ b : Fin p,(if e b=e i then (1:ℝ) else 0)*B b j)=_
    simp [e.injective.eq_iff,ite_mul]
  have hadd : U*B*Uᵀ=A := by
    ext k l
    by_cases hk : k∈Set.range e
    · obtain ⟨i,rfl⟩ := hk
      by_cases hl : l∈Set.range e
      · obtain ⟨j,rfl⟩ := hl
        rw [Matrix.mul_apply,hon]
        change (∑ b : Fin p,(U*B) (e i) b*(if e b=e j then (1:ℝ) else 0))=_
        simp [hrow,e.injective.eq_iff,mul_ite]
      · rw [hoff _ _ (Or.inr hl),Matrix.mul_apply]
        exact Finset.sum_eq_zero (fun b _ => mul_eq_zero_of_right _ (ite_eq_right (fun he => hl ⟨b,he⟩)))
    · rw [hoff _ _ (Or.inl hk),Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro b _
      apply mul_eq_zero_of_left
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero (fun i _ => mul_eq_zero_of_left (ite_eq_right (fun he => hk ⟨i,he⟩)) _)
  rw [←hadd]
  calc ‖U*B*Uᵀ‖ ≤ ‖U*B‖*‖Uᵀ‖ := Matrix.l2_opNorm_mul _ _
       _ ≤ (1*‖B‖)*1 := mul_le_mul ((Matrix.l2_opNorm_mul U B).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _)))
         ((realMatrix_l2_opNorm_transpose U).le.trans hN) (norm_nonneg _) (by positivity)
       _ = _ := by ring

theorem clean_block_norm_le_submatrix (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (I : Finset (Fin d)) (hI : I.card=p) (v : Fin m → Fin d → ℝ) :
    ‖cleanGlueBlockField f a P I v‖ ≤
      ‖(glueSector f a (fun z => P z ∧ cleanGlueBlock I 0 z) 0 v).submatrix (I.orderEmbOfFin hI) (I.orderEmbOfFin hI)‖ := by
  apply padded_block_norm_le (I.orderEmbOfFin hI).toEmbedding
  · intro i j
    exact ite_eq_left ⟨I.orderEmbOfFin_mem hI i,I.orderEmbOfFin_mem hI j⟩
  · intro i j h
    change i∉Set.range (I.orderEmbOfFin hI) ∨ j∉Set.range (I.orderEmbOfFin hI) at h
    rw [I.range_orderEmbOfFin] at h
    exact ite_eq_right (fun hh => h.elim (fun hi => hi hh.1) (fun hj => hj hh.2))

theorem clean_block_eq_sector (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ) :
    cleanGlueBlockField f a P I v = glueSector f a (fun z => (P z ∧ cleanGlueBlock I 0 z) ∧ z.source∈I ∧ z.target∈I) 0 v := by
  ext i j
  by_cases h : i∈I ∧ j∈I
  · simp only [cleanGlueBlockField,ite_eq_left h,glueSector]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> simp_all
  · simp only [cleanGlueBlockField,ite_eq_right h,glueSector]
    symm
    apply Finset.sum_eq_zero
    intro z _
    apply ite_eq_right
    rintro ⟨⟨_,hi,hj⟩,rfl,rfl⟩
    exact h ⟨hi,hj⟩

/-- A tail estimate on each compressed clean block gives one for the
original, unconditioned single-shared-row matrix. The constant C is
uniform in the total cost and the choice of blocks. -/
theorem calibrated_single_root_of_block_tails {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      let a := terminalAmplitude (d:=d) ε f
      ∀ R : ℕ, 1≤ R → 2*R≤ d → ∀ r u p : ℝ, 0< r → 0< u → 0≤ p →
      (∀ (I : Finset (Fin d)) (hI : I.card=glueBlockSize d R),
        gaussianSample d (m d) {v | r<‖(glueSector f a (fun z => singleRootCost R z ∧ cleanGlueBlock I 0 z) 0 v).submatrix
          (I.orderEmbOfFin hI) (I.orderEmbOfFin hI)‖} ≤ ENNReal.ofReal p) →
      gaussianSample d (m d) {v | 64*(R:ℝ)^2*r < ‖glueSector f a (singleRootCost R) 0 v‖} ≤
        ENNReal.ofReal ((C/u+u*p)/r) := by
  obtain ⟨C,hC,henergy⟩ := calibrated_contracted_one_energy hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [henergy] with d henergy f a R hR hfit r u p hr hu' hp hbad
  let l := glueBlockSize d R
  let S := (Finset.univ : Finset (Fin d)).powersetCard l
  have hld : l≤ d := by
    dsimp [l,glueBlockSize]
    have := Nat.div_le_self (d-2) (4*R)
    omega
  have hsc : S.card=d.choose l := by simp [S]
  have hSn : S.Nonempty := Finset.card_pos.mp (hsc ▸ Nat.choose_pos hld)
  have hn : 0<(S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hSn
  have hR0 : (0:ℝ)< R := by exact_mod_cast hR
  let A := fun I => @cleanGlueBlockField d (m d) f a (singleRootCost R) I
  let M := fun v : Fin (m d) → Fin d → ℝ => glueSector f a (singleRootCost R) 0 v
  let Q := fun I v => frobInner (A I v) (A I v)
  have hpoly I i j : IsPolyFn (fun v => A I v i j) := by
    simp only [A,clean_block_eq_sector]
    exact glueSector_poly ..
  have hi I : Integrable (Q I) (gaussianSample d (m d)) := by
    simp only [Q,frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ((hpoly I i j).pow 2).integrable))
  have he I : (∫ v,Q I v ∂gaussianSample d (m d))≤ C := by
    simp only [Q,A,clean_block_eq_sector]
    simpa only [pow_zero,div_one] using henergy a _ (terminalAmplitude_sq ε f) (fun z hz =>
      ⟨hz.1.1.1.2.1,hz.1.1.1.2.2.ge⟩)
  let c := (S.card:ℝ)/(32*(R:ℝ)^2)
  have hc : 0< c := by dsimp [c]; positivity
  have hrec v : c*‖M v‖≤∑ I∈S,‖A I v‖ := by
    have ht := single_root_clean_block_average (m:=m d) ε f R hR hfit v
    change ‖M v‖≤32*(R:ℝ)^2*((∑ I∈S,‖A I v‖)/(d.choose l:ℝ)) at ht
    rw [←hsc,←mul_div_assoc,le_div_iff₀ hn] at ht
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<32*(R:ℝ)^2)]
    linarith only [ht]
  have hAm I : Measurable (A I) := Measurable.of_eval fun i => Measurable.of_eval fun j => (hpoly I i j).continuous.measurable
  have ht := reconstructed_block_tail (gaussianSample d (m d)) S hSn (fun v => ‖M v‖) (fun I v => ‖A I v‖) Q
    hc hr hu' hp hrec (fun I _ v => ShortTrees.opNorm_sq_le_frobInner _) (fun I _ => hi I) (fun I _ => he I)
    (fun I _ => measurableSet_lt measurable_const (hAm I).norm)
    (fun I hI => by
      refine (measure_mono ?_).trans (hbad I (Finset.mem_powersetCard.mp hI).2)
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv ⊢
      exact hv.trans_le
        (clean_block_norm_le_submatrix f a (singleRootCost R) I (Finset.mem_powersetCard.mp hI).2 v))
  have hc' : 2*(S.card:ℝ)*r/c=64*(R:ℝ)^2*r := by dsimp [c]; field_simp; ring
  rw [hc'] at ht
  exact ht

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_root_isometry` -/

section

/-! # Second-moment isometry for the signed row kernel

For distinct endpoint columns the two Gaussian factors convert the
expected square of an actual entry to d⁻² times the expected squared
Euclidean norm of its row coefficients. Masks may pin the shared row.
-/

open MeasureTheory Matrix ProbabilityTheory
open scoped Classical BigOperators NNReal ENNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative PhysicalColumnLeverage
  GaussianLinearHilbertMoment
open private bilinear_integrable from roadmap.critical_mixed_fresh_score
variable {d m : ℕ}

private theorem diag_bilinear_square (ν : ℝ≥0) (w : Fin m → ℝ) :
    (∫ z : (Fin m → ℝ) × (Fin m → ℝ),(∑s,z.1 s*z.2 s*w s)^2 ∂(iidGaussian (Fin m) ν).prod (iidGaussian (Fin m) ν)) =
      (ν:ℝ)^2*∑s,w s^2 := by
  let μ := iidGaussian (Fin m) ν
  have hq (a : Fin m → ℝ) : (∫ y,(a ⬝ᵥ y)^2 ∂μ)=(ν:ℝ)*(∑s,a s^2) := by
    rw [show μ= _ from iidGaussian_eq_map_sqrt (Fin m) ν,integral_map (by fun_prop) (by fun_prop)]
    simp_rw [dotProduct_smul,smul_eq_mul,mul_pow,Real.sq_sqrt ν.coe_nonneg]
    rw [integral_const_mul]
    congr 1
    simpa only [dotProduct,←sq,GaussianQuadratic.standardGaussian,iidGaussian] using GaussianQuadratic.integral_linear_square a
  have hi : Integrable (fun z : (Fin m → ℝ) × (Fin m → ℝ) => (∑s,z.1 s*z.2 s*w s)^2) (μ.prod μ) := by
    apply (bilinear_integrable ν (Matrix.diagonal w) 1).congr
    filter_upwards with z
    simp only [mul_one,sq_abs,dotProduct,Matrix.mulVec_diagonal]
    congr 1
    exact Finset.sum_congr rfl (fun s _ => by ring)
  have hs (x y : Fin m → ℝ) : (∑s,x s*y s*w s)=(fun s => w s*x s) ⬝ᵥ y :=
    Finset.sum_congr rfl fun s _ => by ring
  have hcoord (s : Fin m) : Integrable (fun y : Fin m → ℝ => y s^2) μ := by
    exact (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 ν) s).integrable_comp_of_integrable (gaussian_pow_integrable ν 2)
  have hcoord2 (s : Fin m) : (∫x : Fin m → ℝ,x s^2 ∂μ)=(ν:ℝ) := by
    have hp := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 ν) s
    calc
      _ = ∫x : ℝ,x^2 ∂Measure.map (Function.eval s) μ := (integral_map hp.measurable.aemeasurable (by fun_prop)).symm
      _ = _ := by dsimp only [μ,iidGaussian];rw [hp.map_eq,gaussian_moment_two]
  rw [integral_prod _ hi]
  simp_rw [hs,hq,mul_pow]
  rw [integral_const_mul,integral_finsetSum _ (fun s _ => (hcoord s).const_mul _)]
  simp_rw [integral_const_mul,hcoord2]
  rw [←Finset.sum_mul]
  ring

private theorem measurePreserving_two_columns (i j : Fin d) (hij : i≠j) :
    MeasurePreserving (fun v : Fin m → Fin d → ℝ => (fun s => v s i, fun s => v s j))
      (gaussianSample d m) ((iidGaussian (Fin m) (d:ℝ≥0)⁻¹).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)) := by
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have h (s : Fin d) := measurePreserving_eval (fun _ : Fin d => μ) s
  have hp : MeasurePreserving (fun w : Fin d → Fin m → ℝ => (w i,w j)) (gaussianColumnSample d m) (μ.prod μ) := by
    refine ⟨by fun_prop,?_⟩
    have hh := (iIndepFun_pi (μ:=fun _ : Fin d => μ) (X:=fun _ => id) fun _ => aemeasurable_id).indepFun hij
    have he := IndepFun.map_prod_eq_prod_map_map (h i).measurable.aemeasurable (h j).measurable.aemeasurable hh
    exact he.trans (by rw [(h i).map_eq,(h j).map_eq])
  exact hp.comp (measurePreserving_sampleColumnTranspose d m)

/-- Exact signed row-kernel energy on the original sample, uniform in the
row/column masks and the contraction branch. -/
theorem glueSector_entry_energy_eq (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hP : ∀z,P z → glueOverlap z)
    (n : Fin 3) (i j : Fin d) (hij : i≠j) :
    (∫v,(glueSector f a P n v i j)^2 ∂gaussianSample d m) =
      ((d:ℝ)⁻¹)^2 * ∫v,∑s,(glueRootKernel f a P n v i j s)^2 ∂gaussianSample d m := by
  let π := gaussianSample d m
  let K := fun v => glueRootKernel f a P n v i j
  let G := fun v => (glueSector f a P n v i j)^2
  let φ := Function.uncurry (refreshGlueColumns (m:=m) {i,j})
  have H : MeasurePreserving φ (π.prod π) π := measurePreserving_refreshGlueColumns _
  have hGp := (glueSector_poly f a P n i j).pow 2
  have hφ (v x : Fin m → Fin d → ℝ) : refreshGlueColumns {i,j} v x =
      refreshPhysicalPair v i j (fun s => x s i) (fun s => x s j) := by
    funext s c
    by_cases hcj : c=j
    · subst c; simp [refreshGlueColumns,refreshPhysicalPair_apply_right]
    · by_cases hci : c=i
      · subst c; simp [refreshGlueColumns,refreshPhysicalPair_apply_left v i j hij]
      · simp [refreshGlueColumns,hci,hcj,refreshPhysicalPair_apply_retained v i j c hci hcj]
  have hG (v x : Fin m → Fin d → ℝ) : G (φ (v,x))=(∑s,x s i*x s j*K v s)^2 := by
    dsimp only [G,φ,Function.uncurry_apply_pair,K]
    rw [hφ,glueSector_root_sum f a P hP,glueRootKernel_refresh]
    simp_rw [refreshPhysicalPair_apply_left v i j hij,refreshPhysicalPair_apply_right]
  calc
    _ = ∫z,G (φ z) ∂π.prod π := by
      change (∫v,G v ∂π)=_
      conv_lhs => rw [←H.map_eq]
      exact integral_map H.measurable.aemeasurable hGp.continuous.measurable.aestronglyMeasurable
    _ = ∫v,∫x,G (φ (v,x)) ∂π ∂π := integral_prod _ (H.integrable_comp_of_integrable hGp.integrable)
    _ = ∫v,((d:ℝ)⁻¹)^2*∑s,(K v s)^2 ∂π := by
      apply integral_congr_ae
      filter_upwards with v
      simp_rw [hG]
      let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
      let g := fun z : (Fin m → ℝ) × (Fin m → ℝ) => (∑s,z.1 s*z.2 s*K v s)^2
      let ψ := fun x : Fin m → Fin d → ℝ => (fun s => x s i, fun s => x s j)
      have hp : MeasurePreserving ψ π (μ.prod μ) := measurePreserving_two_columns i j hij
      change (∫x,g (ψ x) ∂π)=_
      rw [←integral_map hp.measurable.aemeasurable (by dsimp [g];fun_prop),hp.map_eq]
      simpa only [NNReal.coe_inv,NNReal.coe_natCast] using diag_bilinear_square (d:ℝ≥0)⁻¹ (K v)
    _ = _ := integral_const_mul _ _

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_energy_kernel` -/

section

/-! # Calibrated square mass of the exposed diagonal kernel

The root-row pin and the independent endpoint-column isometry give an
inverse-sample-size second moment for each signed coefficient. This holds at
every fixed pair of distinct endpoints, with arbitrary deterministic masks. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

variable {d m : ℕ}

theorem glueRootKernel_row_mask (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) (v : Fin m → Fin d → ℝ)
    (i j : Fin d) (r s : Fin m) :
    glueRootKernel f a (fun z => P z ∧ z.2.2.leftSquare (glueRoot z.1.val)=r) n v i j s =
      if s=r then glueRootKernel f a P n v i j s else 0 := by
  by_cases hs : s=r
  · subst r
    rw [ite_eq_left rfl]
    unfold glueRootKernel
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : glueOverlap z
    · simp only [dite_eq_left h,glue_left_root_eq_overlap z h]
      congr 1
      apply propext
      tauto
    · simp [h]
  · rw [ite_eq_right hs]
    apply Finset.sum_eq_zero
    intro z _
    split_ifs with h hz
    · exact False.elim (hs (hz.2.symm.trans ((glue_left_root_eq_overlap z h).symm.trans hz.1.1.2)))
    all_goals rfl

theorem glueRootKernel_poly (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) (i j : Fin d) (s : Fin m) :
    IsPolyFn (fun v => glueRootKernel f a P n v i j s) := by
  unfold glueRootKernel
  apply IsPolyFn.sum
  intro z _
  split_ifs
  · exact (coordinateHermite_isPolyFn _).smul _
  all_goals exact IsPolyFn.const _

/-- The square of each individual signed kernel coefficient has expectation at
most `C/m`, including after restricting either tree cost or the clean block. -/
theorem calibrated_contracted_kernel_row_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop)
        (i j : Fin d) (r : Fin (m d)), i≠j → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
        (∀ z,P z → glueOverlap z) →
        (∫ v,(glueRootKernel f a P 0 v i j r)^2 ∂gaussianSample d (m d)) ≤ C/(m d:ℝ) := by
  obtain ⟨C,hC,hd⟩ := calibrated_contracted_row_entry_energy hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [hd,eventually_ge_atTop (1:ℕ)] with d h hd1 f a P i j r hij ha hp
  have he := h a P i j r hij ha hp
  have hi := glueSector_entry_energy_eq f a (fun z => P z ∧ z.2.2.leftSquare (glueRoot z.1.val)=r)
    (fun z hz => hp z hz.1) 0 i j hij
  simp only [glueRootKernel_row_mask,ite_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hi
  rw [hi] at he
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd1
  convert mul_le_mul_of_nonneg_left he (sq_nonneg (d:ℝ)) using 1 <;> field_simp

/-- The bound is proportional to the fraction of retained rows, with
constant full-row energy when taking all sample rows. -/
theorem calibrated_contracted_kernel_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop)
        (i j : Fin d) (S : Finset (Fin (m d))), i≠j → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
        (∀ z,P z → glueOverlap z) →
        (∫ v,∑ r∈S,(glueRootKernel f a P 0 v i j r)^2 ∂gaussianSample d (m d)) ≤ C*S.card/(m d:ℝ) := by
  obtain ⟨C,hC,hd⟩ := calibrated_contracted_kernel_row_energy hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [hd] with d h f a P i j S hij ha hp
  rw [integral_finsetSum _ (fun r _ => ((glueRootKernel_poly f a P 0 i j r).pow 2).integrable)]
  exact (Finset.sum_le_sum (fun r _ => h a P i j r hij ha hp)).trans_eq (by simp; ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_gram_energy` -/

section

/-! # A second moment for a hollow weighted Gaussian Gram block

The conditional variance and the largest squared weight enter linearly.
Integrating the operator tail before averaging over exteriors only
requires a first moment for each of those two random budgets. -/

open MeasureTheory Filter Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin

private theorem dyadic_square {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (h0 : ∀x,0≤ X x) {r : ℝ} (hr : 0< r)
    (hp : ∀ k : ℕ, μ {x | 2^k*r< X x} ≤ ENNReal.ofReal ((1/16:ℝ)^k)) :
    (∫ x,(X x)^2 ∂μ) ≤ 8*r^2 := by
  let E (k : ℕ) := {x | 2^k*r< X x}
  let C (k : ℕ) := (2^(k+1)*r)^2
  let F (k : ℕ) := (E k).indicator (fun _ => ENNReal.ofReal (C k))
  have hm k : MeasurableSet (E k) := measurableSet_lt measurable_const hX
  have hb x : ENNReal.ofReal ((X x)^2)≤ ENNReal.ofReal (r^2)+∑' k,F k x := by
    by_cases hx : X x≤ r
    · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (h0 _) hx 2)).trans le_self_add
    · obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (X x/r) (by norm_num : (1:ℝ)<2)
      have H : ∃ n : ℕ,X x≤2^n*r := ⟨k,((div_lt_iff₀ hr).mp hk).le⟩
      obtain ⟨n,hn⟩ : ∃ n,Nat.find H=n+1 := by
        cases hh : Nat.find H with
        | zero => exact False.elim (hx (by simpa [hh] using Nat.find_spec H))
        | succ n => exact ⟨n,rfl⟩
      have he : x∈E n := lt_of_not_ge (Nat.find_min H (m:=n) (by omega))
      have hh : X x≤2^(n+1)*r := hn ▸ Nat.find_spec H
      have hz : ENNReal.ofReal ((X x)^2)≤ F n x := by
        rw [show F n x=ENNReal.ofReal (C n) from Set.indicator_of_mem he _]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (h0 _) hh 2)
      exact hz.trans ((ENNReal.le_tsum (f:=fun k => F k x) n).trans le_add_self)
  have hcost k : (∫⁻ x,F k x ∂μ) ≤ ENNReal.ofReal (4*r^2*(1/4:ℝ)^k) := by
    rw [show (∫⁻ x,F k x ∂μ)=ENNReal.ofReal (C k)*μ (E k) from lintegral_indicator_const (hm k) _]
    apply (mul_le_mul (le_refl (ENNReal.ofReal (C k))) (hp k) bot_le bot_le).trans
    rw [←ENNReal.ofReal_mul (show 0≤ C k from sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    dsimp only [C]
    rw [pow_succ (2:ℝ),mul_pow,mul_pow,←pow_mul,Nat.mul_comm k 2,pow_mul]
    calc _ = 4*r^2*(((2:ℝ)^2)^k*(1/16:ℝ)^k) := by ring
         _ = _ := by rw [←mul_pow]; norm_num
  have hL := (lintegral_mono (μ:=μ) hb).trans_eq (lintegral_add_left measurable_const _)
  rw [lintegral_const,measure_univ,mul_one,lintegral_tsum (fun k => (measurable_const.indicator (hm k)).aemeasurable)] at hL
  have hh := hL.trans (add_le_add (le_refl (ENNReal.ofReal (r^2))) (ENNReal.tsum_le_tsum hcost))
  have hsum : Summable (fun k : ℕ => 4*r^2*(1/4:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum,tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num),←ENNReal.ofReal_add (sq_nonneg r) (by positivity)] at hh
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x => sq_nonneg (X x))) (hX.pow_const 2).aestronglyMeasurable]
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans
  rw [ENNReal.toReal_ofReal (by positivity)]
  nlinarith only [sq_nonneg r]

/-- Integrate the finite-net Bernstein estimate against the original
sample, for any deterministic weights and any block embedding. -/
theorem hollowGram_energy (d m p : ℕ) (hd : 0< d) (hp : 0< p) (e : Fin p ↪ Fin d) (w : Fin m → ℝ)
    {T W : ℝ} (hT : 4≤ T) (hW : 0≤ W) (hw : ∀s,(w s)^2≤ W)
    (hnet : (((16*p+1)^p:ℕ):ℝ)*(2*Real.exp (-T))≤1) :
    (∫ v,‖hollowGram e w v‖^2 ∂gaussianSample d m) ≤
        41472/((d:ℝ)^2)*(T*(∑ s,(w s)^2)+T^2*W) := by
  let S := ∑ s,(w s)^2
  have hS : 0≤ S := Finset.sum_nonneg (fun s _ => sq_nonneg _)
  have hT0 : 0< T := by linarith
  let L := Real.sqrt (S/T+W)
  have hL2 : L^2=S/T+W := Real.sq_sqrt (by positivity)
  have h1 s : |w s|≤ L := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by
    rw [sq_abs,hL2]; exact (hw s).trans (le_add_of_nonneg_left (by positivity)))
  by_cases hL : 0< L
  · have he2 : S≤ L^2*T := by rw [hL2,add_mul,div_mul_cancel₀ _ hT0.ne']; linarith only [mul_nonneg hW hT0.le]
    have hM : Measurable (hollowGram e w) := Measurable.of_eval fun i => Measurable.of_eval fun j => by
      simp only [hollowGram_apply]; split_ifs <;> fun_prop
    have hr : 0<72*L*T/(d:ℝ) := by positivity
    have htail (k : ℕ) : gaussianSample d m {v | (2:ℝ)^k*(72*L*T/d)<‖hollowGram e w v‖}≤ ENNReal.ofReal ((1/16:ℝ)^k) := by
      have ht : T≤(2:ℝ)^k*T := le_mul_of_one_le_left hT0.le (one_le_pow₀ (by norm_num))
      have H := hollowGram_operator_bernstein hd hp e w L ((2:ℝ)^k*T) hL (hT0.le.trans ht) h1
        (he2.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _)))
      rw [show 72*L*((2:ℝ)^k*T)/(d:ℝ)=2^k*(72*L*T/d) by ring] at H
      apply H.trans (ENNReal.ofReal_le_ofReal ?_)
      have hk : (k:ℝ)+1≤(2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self
      have hx : -(2:ℝ)^k*T≤ -T+(k:ℝ)*(-4) := by
        nlinarith only [mul_le_mul_of_nonneg_right hk hT0.le,mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α:=ℝ) k)]
      have hex : Real.exp (-4)≤1/16 := by
        rw [Real.exp_neg,←one_div]
        apply one_div_le_one_div_of_le (by norm_num)
        have h := Real.add_one_le_exp (1:ℝ)
        have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1+1) h 4
        rw [←Real.exp_nat_mul] at hx
        norm_num at hx ⊢
        exact hx
      calc _ ≤ (((16*p+1)^p:ℕ):ℝ)*(2*Real.exp (-T))*Real.exp (-4)^k := by
                  rw [←Real.exp_nat_mul,←mul_assoc]
                  have hh := Real.exp_le_exp.mpr hx
                  rw [neg_mul] at hh
                  rw [Real.exp_add] at hh
                  nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤(((16*p+1)^p:ℕ):ℝ)*2)]
           _ ≤ 1*(1/16:ℝ)^k := mul_le_mul hnet (pow_le_pow_left₀ (Real.exp_pos _).le hex _) (by positivity) zero_le_one
           _ = _ := one_mul _
    apply (dyadic_square _ _ hM.norm (fun _ => norm_nonneg _) hr htail).trans_eq
    rw [div_pow,mul_pow,mul_pow,hL2]
    dsimp only [S]
    field_simp
    ring
  · have hzero : w=0 := funext fun s => abs_nonpos_iff.mp ((h1 s).trans (le_of_not_gt hL))
    subst w
    simp only [hollowGram,Pi.zero_apply,zero_smul,Finset.sum_const_zero,norm_zero,zero_pow (by decide : 2≠0),
      integral_zero,mul_zero,zero_add]
    positivity

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_kernel_cost_energy` -/

section

/-! # Row-pinned kernel square mass with tree-cost weights

The two endpoint pins and the common root pin coexist with the cost
moments left after paying the additional shared rows. The bound is
uniform over every deterministic cost threshold and every set of rows. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private pinned_count glue_entry_sq_le_frob from roadmap.critical_glue

abbrev FrobeniusEnergyAtPrice {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (H : ℕ) (n : Fin 3) (e c : ℕ) (price : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (A : ℕ) (T : ℝ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
    0 < A → 0< T → (∀ (t u : f.support) q, Nat.card {L : CactusPair t.val u.val d (m d) // P ⟨t,u,L⟩ ∧ rowRepeats L=q+1}*A*(m d)^(q+1) ≤
      ((m d)^(t.val.cost+u.val.cost)*d^(2*t.val.cost+2*u.val.cost+1))*(t.val.cost*u.val.cost)^q) → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀ z,P z → glueOverlap z ∧ H≤ rowRepeats z.2.2 ∧ T ≤ price (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)) →
    (∫ v,frobInner (glueSector f a P n v) (glueSector f a P n v) ∂gaussianSample d (m d)) ≤ C/((d:ℝ)^e*T^c)/(A:ℝ)

abbrev KernelEnergyAtPrice {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (H : ℕ) (n : Fin 3) (e c : ℕ) (price : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (T : ℝ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop)
      (i j : Fin d) (S : Finset (Fin (m d))), 0< T → i≠j →
      (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀ z,P z → glueOverlap z ∧ H≤ rowRepeats z.2.2 ∧ T ≤ price (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)) →
      (∫ v,∑ r∈S,(glueRootKernel f a P n v i j r)^2 ∂gaussianSample d (m d)) ≤ C*S.card/((d:ℝ)^e*m d*T^c)

abbrev CalibratedKernelCostEnergy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (H : ℕ) (n : Fin 3) (e c : ℕ) := KernelEnergyAtPrice hε hu m b H n e c max

private theorem row_isometry_le {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) (i j : Fin d) (r : Fin m) (hij : i≠j) (hP : ∀ z,P z → glueOverlap z) :
    ((d:ℝ)⁻¹)^2*(∫ v,(glueRootKernel f a P n v i j r)^2 ∂gaussianSample d m) ≤
      ∫ v,frobInner (glueSector f a (fun z => P z ∧ gluePins z i j r) n v)
        (glueSector f a (fun z => P z ∧ gluePins z i j r) n v) ∂gaussianSample d m := by
  let Q := fun z : PairRecord f d m => P z ∧ gluePins z i j r
  let U := fun z : PairRecord f d m => P z ∧ z.2.2.leftSquare (glueRoot z.1.val)=r
  have heq (v) : glueSector f a U n v i j=glueSector f a Q n v i j := by
    unfold glueSector
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    apply propext
    dsimp only [Q,U,gluePins]
    tauto
  have hi := glueSector_entry_energy_eq f a U (fun z h => hP z h.1) n i j hij
  simp only [U,glueRootKernel_row_mask,ite_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hi
  rw [←hi]
  change (∫v,(glueSector f a U n v i j)^2 ∂gaussianSample d m)≤_
  simp_rw [heq]
  exact glue_entry_sq_le_frob a Q n i j

theorem kernel_energy_of_priced_frobenius {ε : ℝ} {hε : 0<ε} {hu : ε<1/2}
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} {H : ℕ} {n : Fin 3} {e c : ℕ}
    {price : ℝ → ℝ → ℝ} (h0 : FrobeniusEnergyAtPrice hε hu m b H n e c price) :
    KernelEnergyAtPrice hε hu m b H n e c price := by
  obtain ⟨C,hC,h⟩ := h0
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with d hd hd2 f T a P i j S hT hij ha hp
  have hd1 : (1:ℝ)< d := by exact_mod_cast hd2
  have hd0 : (0:ℝ)< d := by linarith
  have hrow (r : Fin (m d)) : (∫ v,(glueRootKernel f a P n v i j r)^2 ∂gaussianSample d (m d)) ≤
      (2*C)/((d:ℝ)^e*m d*T^c) := by
    let Q := fun z : PairRecord f d (m d) => P z ∧ gluePins z i j r
    have hm : 0 < m d := Nat.zero_lt_of_lt r.isLt
    have hm0 : (0:ℝ) < m d := by exact_mod_cast hm
    have hA : 0 < d*(d-1)*m d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hm
    have he := hd _ T a Q hA hT (fun t u q => pinned_count t u q Q i j r hij (fun z hz => ⟨(hp z hz.1).1,hz.2⟩)) ha
      (fun z hz => hp z hz.1)
    have he' := (row_isometry_le f a P n i j r hij (fun z hz => (hp z hz).1)).trans he
    simp only [Nat.cast_mul,Nat.cast_sub (by omega : 1≤ d),Nat.cast_one] at he'
    have hb := mul_le_mul_of_nonneg_left he' (sq_nonneg (d:ℝ))
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hd0.ne',one_pow,one_mul] at hb
    apply hb.trans
    have hdsub : 0<(d:ℝ)-1 := sub_pos.mpr hd1
    field_simp (disch := positivity)
    nlinarith only [mul_nonneg hC (sub_nonneg.mpr (show (2:ℝ)≤ d by exact_mod_cast hd2))]
  rw [integral_finsetSum _ (fun r _ => ((glueRootKernel_poly f a P n i j r).pow 2).integrable)]
  exact (Finset.sum_le_sum (fun r _ => hrow r)).trans_eq (by simp; ring)

theorem calibrated_kernel_cost_energy {ε : ℝ} {hε : 0<ε} {hu : ε<1/2}
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} {H : ℕ} {n : Fin 3} {e c : ℕ}
    (h0 : CalibratedGluePricedEnergy hε hu m b H n e c) :
    CalibratedKernelCostEnergy hε hu m b H n e c :=
  kernel_energy_of_priced_frobenius (price:=max) h0

theorem calibrated_contracted_one_kernel_cost_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedKernelCostEnergy hε hu m b 1 0 0 2 :=
  calibrated_kernel_cost_energy (calibrated_priced_energy (s:=0) (j:=0) hε hu hs fam (by decide) (Or.inl rfl) (by decide))

theorem calibrated_contracted_two_kernel_cost_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedKernelCostEnergy hε hu m b 2 0 2 1 :=
  calibrated_kernel_cost_energy (calibrated_priced_energy (s:=1) (j:=0) hε hu hs fam (by decide) (Or.inl rfl) (by decide))

theorem calibrated_quadratic_one_kernel_cost_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedKernelCostEnergy hε hu m b 1 2 1 2 :=
  calibrated_kernel_cost_energy (calibrated_priced_energy (s:=0) (j:=0) hε hu hs fam (by decide) (Or.inr rfl) (by decide))

theorem calibrated_quadratic_two_kernel_cost_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    CalibratedKernelCostEnergy hε hu m b 2 2 3 1 :=
  calibrated_kernel_cost_energy (calibrated_priced_energy (s:=1) (j:=0) hε hu hs fam (by decide) (Or.inr rfl) (by decide))

end EllipsoidFitting.Roadmap.FirstFluctuation

end
