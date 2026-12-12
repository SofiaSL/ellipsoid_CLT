import roadmap.critical_intermediate_deleted_pin

/-! A one-column Fourier mask and conditional eighth moments control the maximum
of the source measurement minus its conditional mean across physical columns. -/
open Matrix MeasureTheory Filter Topology
open scoped Classical BigOperators NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative Quantitative.polynomialWitness
  PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof GaussianLinearHilbertMoment
  GaussianProductQuadratic HorizontalPins RadialRowDecoupling CompressedLiftGram DerivativeFourier.Canonical
open CompressedLiftGram.PolynomialDiagonal
open private clearIndex clearIndex_columns basis_restore apply_to_quadratic from graph.polynomial.vertical.column_quadratic_score
variable {d m : ℕ}

noncomputable def singleColumnMean (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) : Fin m → ℝ :=
  restoredMeasurement H v i 0 + (d:ℝ)⁻¹ • ∑a : Fin m,(restoredMeasurement H v i (Pi.single a 1)-restoredMeasurement H v i 0)

private noncomputable def singleResponse (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d)
    (x : Fin m → ℝ) : Mat m := Matrix.diagonal (restoredMeasurement H v i x-singleColumnMean H v i)

private theorem singleResponse_perm (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (π : Equiv.Perm (Fin d)) (i : Fin d) (x : Fin m→ℝ) :
    singleResponse H (fun r k => v r (π k)) i x=singleResponse H v (π i) x := by
  have he (x : Fin m→ℝ) : restoredMeasurement H (fun r k=>v r (π k)) i x=restoredMeasurement H v (π i) x := by
    simpa only [restoredMeasurement,restore_permute] using measured_source_permute_columns H (restoreColumn v (π i) x) π
  simp only [singleResponse,singleColumnMean,he]

private theorem singleResponse_quadratic (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i : Fin d) (s r : Fin m) :
    ∃A : Mat m,∀x,singleResponse H v i x s r=centeredQuadraticVariance (d:ℝ≥0)⁻¹ A x := by
  by_cases h : s=r
  · subst s
    obtain ⟨B,hB⟩ := restored_measurement_quadratic H hH v i
    refine ⟨B r,fun x => ?_⟩
    simp only [singleResponse,diagonal_apply_eq,singleColumnMean,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Finset.sum_apply,hB,single_dotProduct,centeredQuadraticVariance,trace,diag_apply,
      NNReal.coe_inv,NNReal.coe_natCast]
    simp
    linarith only [hB r x]
  · exact ⟨0,fun _ => by simp [singleResponse,h,centeredQuadraticVariance]⟩

private theorem singleResponse_fourier (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N) (i : Fin d)
    (x : Fin m→ℝ) (s r : Fin m) :
    ∃f : FourierIndex d m → ℝ,(∀t,f t≠0 → i∉occupiedColumns t ∧ (occupiedColumns t).card≤ N) ∧
      (fun v => singleResponse H v i x s r)=columnFourierSum f := by
  let W := columnFourierSpan (fun t : FourierIndex d m => i∉occupiedColumns t ∧ (occupiedColumns t).card≤ N)
  have hm (z : Fin m→ℝ) : (fun v => restoredMeasurement H v i z r)∈W := by
    obtain ⟨f,hf,hE⟩ := measured_source_fourier (d:=d) H N hH r
    let c := fun t : FourierIndex d m => f t*(∏a,(sampleHermite d (t a i)).eval (z a))
    have he : (fun v => restoredMeasurement H v i z r)=∑t,c t • coordinateHermite (clearIndex t i) := by
      ext v
      have hv := congrFun hE (restoreColumn v i z)
      simp only [restoredMeasurement,columnFourierSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basis_restore] at hv ⊢
      exact hv.trans (Finset.sum_congr rfl fun _ _ => by dsimp only [c];ring)
    rw [he]
    apply Submodule.sum_mem
    intro t _
    by_cases ht : f t=0
    · simp [c,ht]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨clearIndex t i,⟨?_,?_⟩,rfl⟩
    · simp [clearIndex_columns]
    · rw [clearIndex_columns]
      exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (hf t ht)
  apply mem_columnFourierSpan
  by_cases h : s=r
  · subst s
    have he : (fun v => singleResponse H v i x r r)=(fun v => restoredMeasurement H v i x r)-
        ((fun v => restoredMeasurement H v i 0 r)+(d:ℝ)⁻¹ • ∑a : Fin m,
        ((fun v => restoredMeasurement H v i (Pi.single a 1) r)-(fun v => restoredMeasurement H v i 0 r))) := by
      ext v
      simp [singleResponse,singleColumnMean]
    rw [he]
    exact W.sub_mem (hm x) (W.add_mem (hm 0) (W.smul_mem _ (W.sum_mem fun _ _ => W.sub_mem (hm _) (hm 0))))
  · have he : (fun v => singleResponse H v i x s r) = 0 := funext fun _ => by simp [singleResponse,h]
    rw [he]
    exact W.zero_mem

private theorem projected_single_repr (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (p : ℝ) (M : Fin d→ Bool) (i : Fin d) (s r : Fin m) :
    ∃B : Fin m→ Fin m→ FourierIndex d m→ℝ,∀v x,
      maskProjectAt p M v (fun w => singleResponse H w i x s r)=
        centeredQuadraticVariance (d:ℝ≥0)⁻¹ (fun a b => columnFourierSum (B a b) v) x := by
  choose A hA using fun v : Fin m→ Fin d→ℝ => singleResponse_quadratic H hH v i s r
  refine ⟨fun a b => columnMaskFourier p M (columnAnalysis (fun w => A w a b)),fun v x => ?_⟩
  simp_rw [hA]
  exact apply_to_quadratic (d:ℝ≥0)⁻¹ (maskProjectAt p M v) A x

private theorem single_repr (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N) (i : Fin d) (s r : Fin m) :
    ∃B : Fin m→ Fin m→ FourierIndex d m→ℝ,∀v x,singleResponse H v i x s r=
      centeredQuadraticVariance (d:ℝ≥0)⁻¹ (fun a b => columnFourierSum (B a b) v) x := by
  obtain ⟨B,hB⟩ := projected_single_repr H (fun τ hτ=>(hH τ hτ).1) 0 (fun _ : Fin d=>false) i s r
  refine ⟨B,fun v x => ?_⟩
  rw [←hB]
  obtain ⟨f,_,hf⟩ := singleResponse_fourier H N hH i x s r
  change (fun w => singleResponse H w i x s r) v =
    columnFourierSum (columnMaskFourier 0 (fun _ => false) (columnAnalysis (fun w => singleResponse H w i x s r))) v
  rw [hf,columnAnalysis_synthesis hd]
  simp [columnMaskFourier,columnFourierSum]

private theorem mask_root_mass (p : ℝ) (i : Fin d) (T : Finset (Fin d)) (hi : i∉T) :
    (∑b : Fin d→ Bool,if b i=true ∧ ∀a∈T,b a=false then maskMass p b else 0)=p*(1-p)^T.card := by
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have he : Set.range e=(T : Set (Fin d)) := T.range_orderEmbOfFin rfl
  have ht (b : Fin d→ Bool) : (∀a∈T,b a=false) ↔ (∀k,b (e k)=false) := by
    simp only [←Finset.mem_coe,←he,Set.forall_mem_range]
  simpa only [ht] using maskMass_root_source p i e (by rwa [he])
private theorem single_column_reconstruction {p : ℝ} (_hp : p≠0) (hp' : 1-p≠0)
    (i : Fin d) (f : FourierIndex d m → ℝ)
    (hf : ∀t,f t≠0 → i∉occupiedColumns t) (v : Fin m→ Fin d→ℝ) :
    (∑b : Fin d→ Bool,if b i=true then
      maskMass p b*columnFourierSum (columnMaskFourier p b f) v else 0)=p*columnFourierSum f v := by
  have hs (b : Fin d→ Bool) : (if b i=true then maskMass p b*columnFourierSum (columnMaskFourier p b f) v else 0)=
      ∑t,if b i=true then maskMass p b*(columnMaskFourier p b f t*coordinateHermite t v) else 0 := by
    by_cases h : b i=true <;> simp [h,columnFourierSum,Finset.mul_sum]
  simp_rw [hs]
  rw [Finset.sum_comm,columnFourierSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : f t=0
  · simp [columnMaskFourier,ht]
  let T := occupiedColumns t
  have hm := mask_root_mass p i T (hf t ht)
  have he (b : Fin d→ Bool) : (if b i=true then
      maskMass p b*(columnMaskFourier p b f t*coordinateHermite t v) else 0)=
      (if b i=true ∧ ∀a∈T,b a=false then maskMass p b else 0)*
        (((1-p)^T.card)⁻¹*f t*coordinateHermite t v) := by
    change (if b i=true then maskMass p b*((if ∀a∈T,b a=false then ((1-p)^T.card)⁻¹*f t else 0)*coordinateHermite t v) else 0)=_
    by_cases hi : b i=true <;> by_cases hT : ∀a∈T,b a=false <;> simp [hi,hT]
  simp_rw [he]
  rw [←Finset.sum_mul,hm]
  field_simp [hp']



private noncomputable def maskedResponse (H : FramedCombination) (p : ℝ) (M : Fin d→ Bool)
    (v : Fin m→ Fin d→ℝ) (x : Fin m→ℝ) : Mat m := fun s r =>
  if h : ∃j,M j=true then maskProjectAt p M v (fun w => singleResponse H w (Classical.choose h) x s r) else 0

private theorem masked_active (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N) (p : ℝ) (M : Fin d→ Bool)
    (v : Fin m→ Fin d→ℝ) (x : Fin m→ℝ) (i : Fin d) (hi : M i=true) (s r : Fin m) :
    maskedResponse H p M v x s r=maskProjectAt p M v (fun w => singleResponse H w i x s r) := by
  have hn : ∃j,M j=true := ⟨i,hi⟩
  let q := Classical.choose hn
  have hq : M q=true := Classical.choose_spec hn
  let π := Equiv.swap q i
  have hfix k (hk : M k=false) : π k=k := Equiv.swap_apply_of_ne_of_ne
    (fun h => by rw [h,hq] at hk;contradiction) (fun h => by rw [h,hi] at hk;contradiction)
  obtain ⟨f,_,hf⟩ := singleResponse_fourier H N hH q x s r
  have h := maskProjectAt_permute hd p M v π hfix (fun w=>singleResponse H w q x s r) ⟨f,hf⟩
  simpa only [maskedResponse,dite_eq_left hn,singleResponse_perm,π,Equiv.swap_apply_left,q] using h.symm

private theorem masked_single_repr (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (p : ℝ) (M : Fin d→ Bool) (s r : Fin m) :
    ∃B : Fin m→ Fin m→ FourierIndex d m→ℝ,∀v x,maskedResponse H p M v x s r=
      centeredQuadraticVariance (d:ℝ≥0)⁻¹ (fun a b => columnFourierSum (B a b) v) x := by
  by_cases h : ∃j,M j=true
  · simpa only [maskedResponse,dite_eq_left h] using projected_single_repr H hH p M (Classical.choose h) s r
  · refine ⟨0,fun v x => ?_⟩
    simp [maskedResponse,h,columnFourierSum,centeredQuadraticVariance,trace,diag,mulVec,dotProduct]

private theorem projected_single_energy (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N) (p C : ℝ) (hC : 0≤ C)
    (hp : ∀k≤ N,|((1-p)^k)⁻¹|≤ C) (M : Fin d→ Bool) (i : Fin d) (s r : Fin m) (x : Fin m→ℝ) :
    (∫v,(maskProjectAt p M v (fun w => singleResponse H w i x s r))^2 ∂gaussianSample d m) ≤
      C^2*(∫v,singleResponse H v i x s r^2 ∂gaussianSample d m) := by
  obtain ⟨f,hf,hE⟩ := singleResponse_fourier H N hH i x s r
  change (∫v,columnFourierSum (columnMaskFourier p M (columnAnalysis (fun w => singleResponse H w i x s r))) v^2
    ∂gaussianSample d m) ≤ C^2*(∫v,((fun w => singleResponse H w i x s r) v)^2 ∂gaussianSample d m)
  rw [hE,columnAnalysis_synthesis hd]
  exact columnMaskFourier_energy_le hC M f (fun t ht => hp _ (hf t ht).2)

open private fourier_sum_integrable_sq from graph.polynomial.vertical.radial_pin
private theorem masked_single_energy (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N)
    (p C U : ℝ) (hC : 0≤ C) (hU : 0≤ U) (hinv : ∀k≤ N,|((1-p)^k)⁻¹|≤ C) (M : Fin d→ Bool)
    (hQ : Integrable (fun z : (Fin m→ Fin d→ℝ) × (Fin m→ℝ) =>
      receiverMass (maskedResponse H p M z.1 z.2)) ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)))
    (hR : ∀i : Fin d, Integrable (fun z : (Fin m→ Fin d→ℝ) × (Fin m→ℝ) =>
      receiverMass (singleResponse H z.1 i z.2)) ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)))
    (he : ∀i : Fin d, (∫v,(∫x,receiverMass (singleResponse H v i x)
      ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)≤ U) :
    (∫v,(∫x,receiverMass (maskedResponse H p M v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)
      ∂gaussianSample d m)≤ C^2*U := by
  by_cases h : ∃j,M j=true
  · let i := Classical.choose h
    let Q := maskedResponse (d:=d) (m:=m) H p M
    let R := fun v : Fin m→ Fin d→ℝ => singleResponse H v i
    have hE (v x s r) : Q v x s r=maskProjectAt p M v (fun w => singleResponse H w i x s r) := by
      simp only [Q,maskedResponse,dite_eq_left h,i]
    have hiQ (x : Fin m→ℝ) (s r : Fin m) : Integrable (fun v => Q v x s r^2) (gaussianSample d m) := by
      simp_rw [hE]
      exact fourier_sum_integrable_sq _
    have hiR (x : Fin m→ℝ) (s r : Fin m) : Integrable (fun v => R v x s r^2) (gaussianSample d m) := by
      obtain ⟨f,_,hf⟩ := singleResponse_fourier H N hH i x s r
      change Integrable (fun v => ((fun w => singleResponse H w i x s r) v)^2) _
      rw [hf]
      exact fourier_sum_integrable_sq _
    have hx (x : Fin m→ℝ) : (∫v,receiverMass (Q v x) ∂gaussianSample d m)≤
        C^2*(∫v,receiverMass (R v x) ∂gaussianSample d m) := by
      simp only [receiverMass]
      rw [integral_finsetSum _ (fun r _=>integrable_finsetSum _ fun s _=>hiQ x s r),
        integral_finsetSum _ (fun r _=>integrable_finsetSum _ fun s _=>hiR x s r),Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      rw [integral_finsetSum _ (fun s _=>hiQ x s r),integral_finsetSum _ (fun s _=>hiR x s r),Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      simp_rw [hE]
      exact projected_single_energy hd H N hH p C hC hinv M i s r x
    apply le_trans _ (mul_le_mul_of_nonneg_left (he i) (sq_nonneg C))
    rw [integral_integral_swap (f:=fun v x => receiverMass (Q v x)) hQ,
      integral_integral_swap (f:=fun v x => receiverMass (R v x)) (hR i),←integral_const_mul]
    exact integral_mono hQ.integral_prod_right ((hR i).integral_prod_right.const_mul _) hx
  · have hz (v : Fin m→ Fin d→ℝ) (x : Fin m→ℝ) : maskedResponse H p M v x=0 := by
      ext s r;simp [maskedResponse,h]
    simp only [hz,receiverMass,Matrix.zero_apply,zero_pow (by decide : 2≠0),Finset.sum_const_zero,integral_zero]
    exact mul_nonneg (sq_nonneg C) hU



open private fourthMajorant original_mask_fourth le_fourthMajorant from roadmap.critical_intermediate_column_moment
open private weighted_energy from graph.polynomial.vertical.masked_coefficient_bound
open private centered_quadratic_shift from graph.polynomial.vertical.centered_pair_energy

private theorem single_response_failure (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N) (p C U : ℝ)
    (hp : 0< p) (hpu : p<1) (hC : 0≤ C) (hU : 0≤ U) (hinv : ∀k≤ N,|((1-p)^k)⁻¹|≤ C)
    (he : ∀i : Fin d,(∫v : Fin m→ Fin d→ℝ,(∫x,receiverMass (singleResponse H v i x)
      ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)≤ U) {ρ : ℝ} (hρ : 0<ρ) :
    gaussianSample d m {v | ¬∀i,receiverMass (singleResponse H v i (fun r => v r i)) ≤ ρ} ≤
      ENNReal.ofReal (p⁻¹^2*(Real.sqrt (Real.sqrt d)*1024*(C^2*U))/ρ) := by
  let Q := maskedResponse (d:=d) (m:=m) H p
  let Z := fun M (v : Fin m → Fin d → ℝ) => fourthMajorant (fun x => receiverMass (Q M v x))
    (fun (i : Interior M) r => v r i)
  let W := fun v => ∑M,maskMass p M*Z M v
  have hreg := fun τ hτ => (hH τ hτ).1
  have hZ M : Integrable (Z M) (gaussianSample d m) ∧
      (∫v,Z M v ∂gaussianSample d m)≤ Real.sqrt (Real.sqrt d)*1024*(C^2*U) := by
    have hr := masked_single_repr (m:=m) H hreg p M
    have hi := fourier_quadratic_matrix_integrable (Q M) hr
    have hlocal (v w : Fin m→ Fin d→ℝ) (heq : ∀i,M i=false → ∀r,v r i=w r i) : Q M v=Q M w := by
      funext x s r
      unfold Q maskedResponse
      split_ifs
      · exact maskProjectAt_congr heq _
      · rfl
    have hq (v : Fin m→ Fin d→ℝ) : ∃A : (Fin m×Fin m)→ Mat m, ∀x r s,
        Q M v x s r=centeredQuadraticVariance (d:ℝ≥0)⁻¹ (A (r,s)) x := by
      choose B hB using hr
      exact ⟨fun q a b=>columnFourierSum (B q.2 q.1 a b) v,fun x r s=>hB s r v x⟩
    obtain ⟨hI,hM⟩ := original_mask_fourth hd M (Q M) hi.1 hlocal hq hi.2.2
    exact ⟨hI,hM.trans (mul_le_mul_of_nonneg_left (masked_single_energy hd H N hH p C U hC hU hinv M
      hi.2.1 (fun i => (fourier_quadratic_matrix_integrable (fun v => singleResponse H v i)
      (single_repr hd H N hH i)).2.1) he) (by positivity))⟩
  have hWi : Integrable W (gaussianSample d m) := integrable_finsetSum _ fun M _ => (hZ M).1.const_mul _
  have hW : (∫v,W v ∂gaussianSample d m)≤ Real.sqrt (Real.sqrt d)*1024*(C^2*U) := by
    rw [show (∫v,W v ∂gaussianSample d m)=_ from integral_finsetSum _ (fun M _ => (hZ M).1.const_mul (maskMass p M))]
    simp_rw [integral_const_mul]
    exact (Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hZ M).2 (maskMass_nonneg hp.le hpu.le M)).trans_eq (by rw [←Finset.sum_mul,maskMass_sum,one_mul])
  have hpoint (v : Fin m→ Fin d→ℝ) (i : Fin d) : receiverMass (singleResponse H v i (fun r => v r i))≤ p⁻¹^2*W v := by
    let x := fun r => v r i
    let Y := fun (M : Fin d→ Bool) (a : Fin m×Fin m) => if M i=true then Q M v x a.2 a.1 else 0
    have hrec (a : Fin m×Fin m) : singleResponse H v i x a.2 a.1=p⁻¹*∑M,maskMass p M*Y M a := by
      obtain ⟨f,hf,hE⟩ := singleResponse_fourier H N hH i x a.2 a.1
      have hsum := single_column_reconstruction hp.ne' (sub_pos.mpr hpu).ne' i f (fun t ht => (hf t ht).1) v
      have hh (M : Fin d→ Bool) : maskMass p M*Y M a=
          if M i=true then maskMass p M*columnFourierSum (columnMaskFourier p M f) v else 0 := by
        by_cases hh : M i=true
        · simp only [Y,Q,hh,ite_true,masked_active hd H N hH p M v x i hh,hE,maskProjectAt,
            LinearMap.coe_mk,AddHom.coe_mk,columnAnalysis_synthesis hd]
        · simp [Y,hh]
      simp_rw [hh]
      rw [hsum,←hE,inv_mul_cancel_left₀ hp.ne']
    have hle (M : Fin d→ Bool) : (∑a,(Y M a)^2)≤ Z M v := by
      by_cases hh : M i=true
      · have hb := le_fourthMajorant (fun x=>receiverMass (Q M v x))
          (fun (j : Interior M) r=>v r j) (⟨i,by simp [hh]⟩ : Interior M)
        simpa only [Y,hh,ite_true,Z,x,receiverMass,Fintype.sum_prod_type] using hb
      · simpa [Y,hh] using (show 0≤ Z M v from Real.sqrt_nonneg _)
    change (∑r,∑s,singleResponse H v i x s r^2)≤_
    rw [←Fintype.sum_prod_type (f:=fun a : Fin m×Fin m => singleResponse H v i x a.2 a.1^2)]
    simp_rw [hrec,mul_pow,←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (weighted_energy (maskMass p) (maskMass_nonneg hp.le hpu.le) (maskMass_sum p) Y).trans
      (Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hle M) (maskMass_nonneg hp.le hpu.le M)))
  have hw (v) : 0≤ W v := Finset.sum_nonneg fun M _ => mul_nonneg (maskMass_nonneg hp.le hpu.le M) (Real.sqrt_nonneg _)
  apply (((hWi.const_mul (p⁻¹^2)).div_const ρ).measure_le_integral
    (.of_forall fun v => div_nonneg (mul_nonneg (sq_nonneg _) (hw v)) hρ.le) (fun v hv => ?_)).trans
  · rw [integral_div,integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (sq_nonneg _)) hρ.le)
  · exact (one_le_div hρ).mpr (le_of_not_gt (fun h => hv (fun i => (hpoint v i).trans h.le)))


private theorem receiverMass_diagonal (y : Fin m→ℝ) : receiverMass (Matrix.diagonal y)=∑a,y a^2 := by
  simp [receiverMass,Matrix.diagonal_apply,ite_pow]

private theorem variance_le_column_cost (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m→ Fin d→ℝ) (i : Fin d) :
    (∫x,receiverMass (singleResponse H v i x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ≤ columnCost H v i := by
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let F := restoredMeasurement H v i
  let a := singleColumnMean H v i
  let b := constraintMap v (evaluateFramed v H)
  have hq (r : Fin m) : ∃A : Mat m,∀x,F x r-a r=centeredQuadraticVariance (d:ℝ≥0)⁻¹ A x := by
    simpa only [singleResponse,diagonal_apply_eq,Pi.sub_apply,F,a] using singleResponse_quadratic H hH v i r r
  have ht (r : Fin m) : Integrable (fun x => (F x r-a r)^2) μ ∧ Integrable (fun x => (F x r-b r)^2) μ ∧
      (∫x,(F x r-a r)^2 ∂μ) ≤ ∫x,(F x r-b r)^2 ∂μ := by
    obtain ⟨A,hA⟩ := hq r
    have hz x : F x r-b r=centeredQuadraticVariance (d:ℝ≥0)⁻¹ A x-(b r-a r) := by rw [←hA];ring
    simp_rw [hz,hA]
    exact ⟨integrable_centeredQuadraticVariance_pow _ A _,centered_quadratic_shift (d:=d) A _⟩
  rw [row_column_cost_eq]
  simp only [singleResponse,receiverMass_diagonal,Pi.sub_apply]
  exact (integral_finsetSum _ (fun r _ => (ht r).1)).le.trans ((Finset.sum_le_sum (fun r _ => (ht r).2.2)).trans_eq
    (integral_finsetSum _ (fun r _ => (ht r).2.1)).symm)

private theorem single_column_mean_budget (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (i : Fin d) {U : ℝ} (hE : (∫v : Fin m→ Fin d→ℝ,∑j,columnCost H v j ∂gaussianSample d m) ≤ (d:ℝ)*U) :
    (∫v : Fin m→ Fin d→ℝ,(∫x,receiverMass (singleResponse H v i x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)
      ∂gaussianSample d m) ≤ U := by
  let μ := gaussianSample d m
  let f := fun j (v : Fin m→ Fin d→ℝ) => columnCost H v j
  have hi (j) : Integrable (f j) μ := integrable_finsetSum _ (fun _ _ => singleCost_integrable _ j)
  have he (j : Fin d) : (∫v,f j v ∂μ)=∫v,f i v ∂μ := by
    let π := Equiv.swap j i
    let S := fun (v : Fin m→ Fin d→ℝ) r k => v r (π k)
    have hp := measurePreserving_permuteSample d m π
    have hper (v) : f j (S v)=f i v := by
      have h1 (x : Fin m→ℝ) : restoredMeasurement H (S v) j x=restoredMeasurement H v i x := by
        simpa only [S,restoredMeasurement,restore_permute,π,Equiv.swap_apply_left] using
          measured_source_permute_columns H (restoreColumn v i x) π
      simp only [f,row_column_cost_eq,h1,S,measured_source_permute_columns]
    have hf : AEStronglyMeasurable (f j) (Measure.map S μ) := by rw [show Measure.map S μ=μ from hp.map_eq];exact (hi j).aestronglyMeasurable
    calc _ = ∫v,f j v ∂Measure.map S μ := by rw [show Measure.map S μ=μ from hp.map_eq]
         _ = ∫v,f j (S v) ∂μ := integral_map hp.measurable.aemeasurable hf
         _ = _ := by simp_rw [hper]
  have hh : (d:ℝ)*(∫v,f i v ∂μ) ≤ (d:ℝ)*U := by
    change (∫v,∑j,f j v ∂μ) ≤ _ at hE
    rw [integral_finsetSum _ (fun j _ => hi j)] at hE
    simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hE
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  apply le_trans _ ((mul_le_mul_iff_right₀ hd0).mp hh)
  exact integral_mono_of_nonneg (.of_forall (fun _ => integral_nonneg (fun _ => by dsimp only [receiverMass];positivity))) (hi i)
    (.of_forall (fun v => variance_le_column_cost H hH v i))


/-- On either calibrated sample, the measured source minus its conditional
expectation over a physical column has Euclidean norm at most d^(11/36),
simultaneously for every column. -/
theorem calibrated_column_measurement_fluctuation {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hκ : exponent ε≤1/45) {M : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu M c) :
    GaussianSampleGood (fun d (v : Fin (M d)→ Fin d→ℝ) => ∀i,
      let H := source ε c (witness hε hu).size d
      euclidean (constraintMap v (evaluateFramed v H)-singleColumnMean H v i) ≤ (d:ℝ)^(11/36:ℝ)) := by
  obtain ⟨A,hA,hmean⟩ := calibrated_total_column_cost_mean hε hu fam
  let C : ℝ := 45*(witnessCutoff+1)+10
  let L := (2*C)^2*1024*(4*A)*2^16
  have hC : 0 < C := by dsimp only [C];linarith only [witnessCutoff_pos]
  have hl := ((tendsto_rpow_neg_atTop (by norm_num : 0<(1/180:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul L
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hl)
  filter_upwards [hmean,ProfileEscape.calibrated_profile_inputs hε hu fam,(degree_tendsto hu).eventually_ge_atTop 1]
    with d hmean ⟨hd,_,_,hp,hcost,_,_⟩ hk
  let H := source ε c (witness hε hu).size d
  let k : ℝ := degree ε d
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let N := 3*(D*S)+1
  let p := sparseRootRate N
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hp
  have hs (τ : FramedShape) (hτ : τ∈H.support) : τ.RegularColumns ∧ τ.interior+2≤ N := by
    have h := properHorizontalPolynomial_support_vertexCount (activationCoefficients (degree ε d)) D _ S hcost τ hτ
    change τ.squares+(τ.interior+2)≤ N at h
    exact ⟨InitialRootedWick.horizontal_source_regularColumns (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ),by omega⟩
  obtain ⟨hpp,hpu⟩ := sparseRootRate_bounds N
  have hsingle (i : Fin d) := single_column_mean_budget (m:=M d) H (fun τ hτ => (hs τ hτ).1) i
    (U:=A*k^12) (hmean.trans_eq (by dsimp only [k];ring))
  have hf := single_response_failure hd H N hs p 2 (A*k^12) hpp hpu (by norm_num)
    (by positivity) (fun _ h => mask_multiplier_le_two h) hsingle (ρ:=(d:ℝ)^(11/18:ℝ)) (Real.rpow_pos_of_pos hd0 _)
  apply (measure_mono (t:={v:Fin (M d)→ Fin d→ℝ | ¬∀i,receiverMass (singleResponse H v i (fun r => v r i))≤(d:ℝ)^(11/18:ℝ)}) ?_).trans (hf.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv hall
    apply hv
    intro i
    have hi := hall i
    rw [singleResponse,receiverMass_diagonal] at hi
    simp only [restoredMeasurement,restoreColumn_actual] at hi
    apply (sq_le_sq₀ (euclidean_nonneg _) (Real.rpow_nonneg hd0.le _)).mp
    rw [euclidean_sq]
    simp only [dotProduct,←sq]
    apply hi.trans_eq
    rw [←Real.rpow_mul_natCast hd0.le];norm_num
  · obtain ⟨_,_,hN,_⟩ := calibrated_coordinate_dimensions (N:=0) hε hu hk (Nat.zero_le _)
    change (N:ℝ)+1 ≤ C*k^2 at hN
    have hp2 : p⁻¹^2 ≤ (2*C)^2*k^4 := by
      change (1/(2*((N:ℝ)+1)))⁻¹^2 ≤ _
      simp only [one_div,inv_inv]
      apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ)≤2)) 2).trans_eq
      ring
    have h16 : k^16 ≤ 2^16*(d:ℝ)^(16/45:ℝ) := calc
      _ ≤ (2*(d:ℝ)^exponent ε)^16 := pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 _
      _ ≤ _ := by rw [mul_pow,←Real.rpow_mul_natCast hd0.le];gcongr;push_cast;linarith only [hκ]
    have hsqrt : Real.sqrt (Real.sqrt (d:ℝ))=(d:ℝ)^(1/4:ℝ) := by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hd0.le];norm_num
    rw [hsqrt]
    calc
      _ ≤ ((2*C)^2*k^4)*((d:ℝ)^(1/4:ℝ)*1024*(2^2*(A*k^12)))/(d:ℝ)^(11/18:ℝ) := by gcongr
      _ = ((2*C)^2*1024*(4*A))*((d:ℝ)^(1/4:ℝ)/(d:ℝ)^(11/18:ℝ))*k^16 := by ring
      _ ≤ ((2*C)^2*1024*(4*A))*((d:ℝ)^(1/4:ℝ)/(d:ℝ)^(11/18:ℝ))*(2^16*(d:ℝ)^(16/45:ℝ)) := by gcongr
      _ = L*(d:ℝ)^(-(1/180):ℝ) := by
        rw [←Real.rpow_sub hd0]
        rw [show (2*C)^2*1024*(4*A)*(d:ℝ)^(1/4-11/18:ℝ)*(2^16*(d:ℝ)^(16/45:ℝ))=
          L*((d:ℝ)^(1/4-11/18:ℝ)*(d:ℝ)^(16/45:ℝ)) by dsimp only [L];ring,←Real.rpow_add hd0];norm_num

end EllipsoidFitting.Roadmap.VerticalPolynomial
