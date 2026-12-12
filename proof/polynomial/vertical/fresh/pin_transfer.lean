import graph.polynomial.vertical.masked_coefficient_bound
import proof.polynomial.vertical.recurrent.used
import proof.vertical.fresh_split

/-! # Testing a signed framed source on the fresh rows of the original sample -/
open Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open Quantitative ProperRecursion OriginalEstimatesProof RadialRowDecoupling
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal GramRankOne
  VerticalLongNormalOccupied VerticalRepeatedRowSplit FreshBoundaryCovariance MPInsertion.GaussianIBP
  VerticalRootPairWick HorizontalSourceMoments VerticalLongFiniteCoefficients VerticalTailVariance
variable {d m n k : ℕ}

/-- Disjoint row selections from the same Gaussian sample have the product
law, even when neither set of row labels is contiguous. -/
theorem selected_blocks_preserving (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m) (hef : ∀a b,e a≠f b) :
    MeasurePreserving (fun v : Fin m → Fin d → ℝ => (fun a => v (e a),fun b => v (f b)))
      (gaussianSample d m) ((gaussianSample d n).prod (gaussianSample d k)) := by
  let g : Fin n ⊕ Fin k → Fin m := Sum.elim e f
  have hg : Function.Injective g := by
    intro a b h
    cases a with
    | inl a => cases b with
      | inl b => exact congrArg _ (e.injective h)
      | inr b => exact (hef a b h).elim
    | inr a => cases b with
      | inl b => exact (hef b a h.symm).elim
      | inr b => exact congrArg _ (f.injective h)
  have hi : iIndepFun (fun i (v : Fin m → Fin d → ℝ) => v i) (gaussianSample d m) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hh := iIndepFun.map_fun_eq_pi_map
    (fun i : Fin n ⊕ Fin k => (measurable_pi_apply (g i)).aemeasurable) (hi.precomp hg)
  have hmarg (i : Fin n ⊕ Fin k) : (gaussianSample d m).map (fun v => v (g i))=gaussianPoint d :=
    (measurePreserving_eval (fun _ : Fin m => gaussianPoint d) (g i)).map_eq
  simp_rw [hmarg] at hh
  have hsel : MeasurePreserving (fun v : Fin m → Fin d → ℝ => fun i => v (g i)) (gaussianSample d m)
      (Measure.pi fun _ : Fin n ⊕ Fin k => gaussianPoint d) := ⟨by fun_prop,hh⟩
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => gaussianPoint d)).comp hsel

theorem selected_pin_energy (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m) (hef : ∀a b,e a≠f b)
    (Y : (Fin n → Fin d → ℝ) → Mat d) (hY : Measurable Y) (hs : ∀t,(Y t).IsSymm)
    (hz : ∀t i,Y t i i=0) (he : Integrable (fun t => frobInner (Y t) (Y t)) (gaussianSample d n)) :
    let X := fun v : Fin m → Fin d → ℝ => activePinL4Sq (Y (fun i => v (e i))) Finset.univ (fun j => v (f j))
    Integrable X (gaussianSample d m) ∧ (∫v,X v ∂gaussianSample d m) ≤
      Real.sqrt d*16^4*(k:ℝ)*((d:ℝ)⁻¹)^4*∫t,frobInner (Y t) (Y t) ∂gaussianSample d n := by
  intro X
  let μ := gaussianSample d m
  let φ := fun v : Fin m → Fin d → ℝ => (fun i => v (e i),fun j => v (f j))
  let Z := fun z : (Fin n → Fin d → ℝ) × (Fin k → Fin d → ℝ) => activePinL4Sq (Y z.1) Finset.univ z.2
  have hp := selected_blocks_preserving (d:=d) e f hef
  obtain ⟨hI,hB⟩ := passive_activePinL4Sq_mean (gaussianSample d n) Y hY hs hz he (Finset.univ : Finset (Fin k))
  have hi : Integrable Z (Measure.map φ μ) := by rw [show Measure.map φ μ=_ from hp.map_eq];exact hI
  refine ⟨by simpa only [Function.comp_def] using hp.integrable_comp_of_integrable hI,?_⟩
  change (∫v,Z (φ v) ∂μ)≤_
  rw [←integral_map (f:=Z) hp.measurable.aemeasurable hi.aestronglyMeasurable,
    show Measure.map φ μ=_ from hp.map_eq]
  simpa only [Finset.card_univ,Fintype.card_fin,Z] using hB

noncomputable def freshPinVector (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑r,centeredSquareCoordinate v (r,i)*(∑τ∈H.support,H τ*rootPairFreshSampleWeight τ v r)

/-- The same fourth-norm test controls all coordinates and their total squared energy. -/
def PinEnergyBound (H : FramedCombination) (v : Fin m → Fin d → ℝ) (ρ : ℝ) : Prop :=
  (∀i, |freshPinVector H v i|≤ρ) ∧ (∑i,(freshPinVector H v i)^2)≤ Real.sqrt d*ρ^2

noncomputable def maskPinVector (p : ℝ) (H : FramedCombination) (b : Fin m → Bool)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑r,centeredSquareCoordinate v (r,i)*(∑τ∈H.support,H τ*(sparseRootWeight p τ.squares*splitFreshSampleWeight τ v b r))

theorem freshPinVector_eq_mask {p : ℝ} (hp : 0< p) (hu : p<1) (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    freshPinVector H v=∑b : Fin m → Bool,maskMass p b • maskPinVector p H b v := by
  funext i
  simp only [freshPinVector,rootPairFreshSampleWeight_eq_sparse_average hp hu,Finset.mul_sum,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,maskPinVector]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_congr rfl fun τ _ => by ring

noncomputable def compensatedFrame (p : ℝ) (H : FramedCombination) : FramedCombination :=
  weightedSourceCombination (fun τ => sparseRootWeight p τ.squares) H

private theorem masked_probe {p : ℝ} (H : FramedCombination) (b : Fin m → Bool)
    (e : Fin n ↪ Fin m) (he : ∀r,b r=false ↔ r∈Set.range e)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (hr : b r=true) :
    (∑τ∈H.support,H τ*(sparseRootWeight p τ.squares*splitFreshSampleWeight τ v b r)) =
      v r ⬝ᵥ (evaluateFramed (fun a => v (e a)) (compensatedFrame p H) *ᵥ v r) := by
  simp only [compensatedFrame,evaluate_weightedSourceCombination,weightedHorizontalEvaluation,
    Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_mulVec,dotProduct_sum,
    Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,splitFreshSampleWeight_eq_passive_quadratic _ e b he v r hr]

theorem maskPinVector_eval {p : ℝ} (H : FramedCombination) (b : Fin m → Bool)
    (e : Fin n ↪ Fin m) (he : ∀r,b r=false ↔ r∈Set.range e)
    (f : Fin k ↪ Fin m) (hf : ∀r,b r=true ↔ r∈Set.range f)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    maskPinVector p H b v i=∑r,activePinRow (evaluateFramed (fun a => v (e a)) (compensatedFrame p H)) i r (fun j => v (f j)) := by
  let g := fun r => centeredSquareCoordinate v (r,i)*
    (∑τ∈H.support,H τ*(sparseRootWeight p τ.squares*splitFreshSampleWeight τ v b r))
  let S := Finset.univ.image f
  have hfS (r : Fin m) : r∈S ↔ b r=true := by simp only [S,Finset.mem_image,Finset.mem_univ,true_and];exact (hf r).symm
  calc
    _ = ∑r∈S,g r := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro r _ h
      have hr : b r=false := by simpa only [hfS,Bool.not_eq_true] using h
      simp only [splitFreshSampleWeight_eq_zero_of_passive _ v b r hr,mul_zero,Finset.sum_const_zero]
    _ = _ := by
      rw [show S=Finset.univ.image f from rfl,Finset.sum_image f.injective.injOn]
      apply Finset.sum_congr rfl
      intro r _
      change centeredSquareCoordinate _ _ * _ = _
      rw [masked_probe H b e he v (f r) ((hf _).mpr ⟨r,rfl⟩)]
      rfl

theorem maskPinVector_sq_le {p : ℝ} (H : FramedCombination) (b : Fin m → Bool)
    (e : Fin n ↪ Fin m) (he : ∀r,b r=false ↔ r∈Set.range e)
    (f : Fin k ↪ Fin m) (hf : ∀r,b r=true ↔ r∈Set.range f)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    (maskPinVector p H b v i)^2 ≤ activePinL4Sq (evaluateFramed (fun a => v (e a)) (compensatedFrame p H))
      Finset.univ (fun j => v (f j)) := by
  rw [maskPinVector_eval H b e he f hf]
  apply Real.le_sqrt_of_sq_le
  rw [←pow_mul,show 2*2=4 by decide]
  let A := evaluateFramed (fun a => v (e a)) (compensatedFrame p H)
  exact Finset.single_le_sum (f:=fun i => (∑r,activePinRow A i r (fun j => v (f j)))^4)
    (fun _ _ => by positivity) (Finset.mem_univ i)

/-- A weighted average of the mask energies bounds every original pin
on the original sample, with no union bound over masks. -/
theorem freshPin_majorants (p : ℝ) (hp : 0< p) (hu : p<1) (H : FramedCombination) (B : ℝ)
    (hs : ∀ n ≤ m,∀v : Fin n → Fin d → ℝ,(evaluateFramed v (compensatedFrame p H)).IsSymm)
    (hE : ∀ n ≤ m, let Y := fun v : Fin n → Fin d → ℝ => evaluateFramed v (compensatedFrame p H)
      (∫v,frobInner (Y v) (Y v) ∂gaussianSample d n)≤ B) :
    ∃W : (Fin m → Fin d → ℝ) → ℝ,Integrable W (gaussianSample d m) ∧ (∀v,0≤ W v) ∧
      (∀v i,(freshPinVector H v i)^2≤ W v) ∧
      (∀v,(∑i,(freshPinVector H v i)^2)≤ Real.sqrt d*W v) ∧
      (∫v,W v ∂gaussianSample d m)≤ Real.sqrt d*16^4*(m:ℝ)*((d:ℝ)⁻¹)^4*B := by
  classical
  let μ := gaussianSample d m
  have hblocks (b : Fin m → Bool) : ∃k,∃f : Fin k ↪ Fin m,∀r,b r=true ↔ r∈Set.range f := by
    obtain ⟨k,f,hf⟩ := exists_passiveSampleEmbedding (fun r => !(b r))
    exact ⟨k,f,fun r => by simpa only [Bool.not_eq_false'] using hf r⟩
  choose n e he using fun b : Fin m → Bool => exists_passiveSampleEmbedding b
  choose k f hf using hblocks
  let Y (b : Fin m → Bool) (x : Fin (n b) → Fin d → ℝ) := evaluateFramed x (compensatedFrame p H)
  let w (b : Fin m → Bool) (v : Fin m → Fin d → ℝ) := activePinL4Sq (Y b (fun j => v (e b j))) Finset.univ (fun j => v (f b j))
  have hb (b : Fin m → Bool) : Integrable (w b) μ ∧ (∫v,w b v ∂μ)≤ Real.sqrt d*16^4*(m:ℝ)*((d:ℝ)⁻¹)^4*B := by
    have hn : n b ≤ m := by simpa using Fintype.card_le_of_embedding (e b)
    have hk : k b ≤ m := by simpa using Fintype.card_le_of_embedding (f b)
    have hdj (a j) : e b a≠f b j := by
      intro h
      have h₁ := (he b _).mpr ⟨a,rfl⟩
      have h₂ := (hf b _).mpr ⟨j,h.symm⟩
      rw [h₁] at h₂
      contradiction
    have hP i j : IsPolyFn (fun v => Y b v i j) := evaluateFramed_isPolyFn _ i j
    have hi : Integrable (fun v => frobInner (Y b v) (Y b v)) (gaussianSample d (n b)) := by
      simpa only [pow_one] using frob_pow_integrable (Y b) hP 1
    have hz (v : Fin (n b) → Fin d → ℝ) (i : Fin d) : Y b v i i=0 := by
      simp only [Y,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,
        smul_eq_mul,FramedShape.matrix_diag_eq_zero,mul_zero,Finset.sum_const_zero]
    have hY : Measurable (Y b) := Measurable.of_eval fun i => Measurable.of_eval fun j => (hP i j).continuous.measurable
    obtain ⟨hI,hM⟩ := selected_pin_energy (e b) (f b) hdj (Y b) hY (hs _ hn) hz hi
    refine ⟨hI,hM.trans ?_⟩
    have hE0 : 0≤∫v,frobInner (Y b v) (Y b v) ∂gaussianSample d (n b) := integral_nonneg fun _ => frobInner_self_nonneg _
    gcongr
    exact hE _ hn
  let W := fun v => ∑b : Fin m → Bool,maskMass p b*w b v
  have havg (v : Fin m → Fin d → ℝ) (i : Fin d) :
      (freshPinVector H v i)^2 ≤ ∑b : Fin m → Bool,maskMass p b*(maskPinVector p H b v i)^2 := by
    let x := fun b => maskPinVector p H b v i
    let t := freshPinVector H v i
    have ht : t=∑b : Fin m → Bool,maskMass p b*x b := by
      dsimp only [t,x];rw [freshPinVector_eq_mask hp hu];simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hzero : 0 ≤ ∑b : Fin m → Bool,maskMass p b*(x b-t)^2 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (maskMass_nonneg hp.le hu.le b) (sq_nonneg _)
    have hvar : (∑b : Fin m → Bool,maskMass p b*(x b-t)^2) =
        (∑b : Fin m → Bool,maskMass p b*(x b)^2)-t^2 := by
      simp_rw [show ∀b : Fin m → Bool,maskMass p b*(x b-t)^2=
        maskMass p b*(x b)^2-(maskMass p b*x b)*(2*t)+maskMass p b*t^2 by intro b;ring]
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,←ht,maskMass_sum]
      ring
    rw [hvar] at hzero
    exact sub_nonneg.mp hzero
  refine ⟨W,integrable_finsetSum _ (fun b _ => (hb b).1.const_mul _),
    (fun v => Finset.sum_nonneg fun b _ => mul_nonneg (maskMass_nonneg hp.le hu.le b) (Real.sqrt_nonneg _)),?_,?_,?_⟩
  · exact fun v i => (havg v i).trans (Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (maskPinVector_sq_le H b (e b) (he b) (f b) (hf b) v i) (maskMass_nonneg hp.le hu.le b))
  · intro v
    apply (Finset.sum_le_sum fun i _ => havg v i).trans
    rw [Finset.sum_comm]
    change _ ≤ Real.sqrt d * ∑b : Fin m → Bool,maskMass p b*w b v
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    rw [←Finset.mul_sum,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (maskMass_nonneg hp.le hu.le b)
    let x := maskPinVector p H b v
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d => (1:ℝ)) (fun i => (x i)^2)
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hw : w b v=Real.sqrt (∑i,(x i)^4) := by
      dsimp only [w,activePinL4Sq,x,Y];simp_rw [maskPinVector_eval H b (e b) (he b) (f b) (hf b)]
    change (∑i,(x i)^2)^2≤(Real.sqrt d*(w b v))^2
    rw [mul_pow,hw,Real.sq_sqrt (Nat.cast_nonneg d),Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,←pow_mul,show 2*2=4 by decide] using hh
  · dsimp only [W]
    rw [integral_finsetSum _ (fun b _ => (hb b).1.const_mul _)]
    simp_rw [integral_const_mul]
    apply (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b).2 (maskMass_nonneg hp.le hu.le b)).trans_eq
    rw [←Finset.sum_mul,maskMass_sum,one_mul]

theorem freshPin_majorant (p : ℝ) (hp : 0< p) (hu : p<1) (H : FramedCombination) (B : ℝ)
    (hs : ∀ n ≤ m,∀v : Fin n → Fin d → ℝ,(evaluateFramed v (compensatedFrame p H)).IsSymm)
    (hE : ∀ n ≤ m, let Y := fun v : Fin n → Fin d → ℝ => evaluateFramed v (compensatedFrame p H)
      (∫v,frobInner (Y v) (Y v) ∂gaussianSample d n)≤ B) :
    ∃W : (Fin m → Fin d → ℝ) → ℝ,Integrable W (gaussianSample d m) ∧ (∀v,0≤ W v) ∧
      (∀v i,(freshPinVector H v i)^2≤ W v) ∧
      (∫v,W v ∂gaussianSample d m)≤ Real.sqrt d*16^4*(m:ℝ)*((d:ℝ)⁻¹)^4*B := by
  obtain ⟨W,hi,hw,hm,_,he⟩ := freshPin_majorants p hp hu H B hs hE
  exact ⟨W,hi,hw,hm,he⟩

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
