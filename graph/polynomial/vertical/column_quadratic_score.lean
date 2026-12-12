import graph.polynomial.vertical.canonical_mask
import graph.polynomial.horizontal.fourier_contraction
import graph.polynomial.vertical.column_bias_opening
import Mathlib.LinearAlgebra.Basis.VectorSpace
import graph.vertical.gaussian.cubic_tensor_moment
import graph.vertical.gaussian.pair_collision_probability

/-!
# Column quadratic score

This module collects the following parts, each in its own section:

- `column_bias_mask`: Sparse physical-column projections of a signed Gaussian Fourier field
- `column_bias_fourier`: Finite Fourier support of the measured proper source
- `column_bias_projector`: Linear reconstruction and permutation symmetry of the passive projection
- `column_bias_spectrum`: Spectrum of the centered two-column response in the remaining environment
- `column_bias_probe`: Polynomial coefficient fields for the passive centered quadratic probes
- `column_score_energy`: Dimension-free Gaussian divergence bounds for a centered physical-column score
- `column_quadratic_score`: Fluctuations of the physical-column score on conditional quadratics
-/

/-! ## `column_bias_mask` -/

section

/-! # Sparse physical-column projections of a signed Gaussian Fourier field -/

open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open RadialRowDecoupling HorizontalPins DerivativeFourier.Canonical
variable {d m : ℕ}

theorem two_mark_mask_mass (p : ℝ) {i j : Fin d} (h : i≠j)
    (T : Finset (Fin d)) (hi : i∉T) (hj : j∉T) :
    (∑b : Fin d→ Bool,if b i=true ∧ b j=true ∧ ∀a∈T,b a=false then maskMass p b else 0)=
      p^2*(1-p)^T.card := by
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have he : Set.range e=(T : Set (Fin d)) := T.range_orderEmbOfFin rfl
  have ht (b : Fin d→ Bool) : (∀a∈T,b a=false) ↔ (∀k,b (e k)=false) := by
    simp only [←Finset.mem_coe,←he,Set.forall_mem_range]
  simpa only [ht] using maskMass_two_roots p i j h e (by rwa [he]) (by rwa [he])

noncomputable def columnFourierSum (f : FourierIndex d m → ℝ) (v : Fin m→ Fin d→ℝ) :=
  ∑t,f t*coordinateHermite t v

private theorem finite_fourier_sum (f : FourierIndex d m → ℝ) (v : Fin m→ Fin d→ℝ) :
    columnFourierSum f v = fourierEval v (Finsupp.equivFunOnFinite.symm f) := by
  simp only [columnFourierSum,fourierEval_apply]
  exact (Finset.sum_subset (Finset.subset_univ _) (by
    intro t _ ht
    simp only [Finsupp.mem_support_iff,not_not] at ht
    change f t=0 at ht
    simp [ht])).symm

theorem columnFourierSum_sq (f : FourierIndex d m → ℝ) :
    (∫v,columnFourierSum f v^2 ∂gaussianSample d m)=∑t,(f t)^2*fourierWeight t := by
  simp_rw [finite_fourier_sum]
  rw [integral_fourierEval_sq]
  change (∑t∈(Finsupp.equivFunOnFinite.symm f).support,f t^2*fourierWeight t)=_
  exact Finset.sum_subset (Finset.subset_univ _) (by
    intro t _ ht
    simp only [Finsupp.mem_support_iff,not_not] at ht
    change f t=0 at ht
    simp [ht])

/-- Spectral inverse of the passive mask on a finite Hermite field. -/
noncomputable def columnMaskFourier (p : ℝ) (b : Fin d → Bool)
    (f : FourierIndex d m → ℝ) (t : FourierIndex d m) : ℝ :=
  if ∀a∈occupiedColumns t,b a=false then ((1-p)^(occupiedColumns t).card)⁻¹*f t else 0

theorem marked_column_reconstruction {p : ℝ} (hp : p≠0) (hp' : 1-p≠0)
    {i j : Fin d} (hij : i≠j) (f : FourierIndex d m → ℝ)
    (hf : ∀t,f t≠0 → i∉occupiedColumns t ∧ j∉occupiedColumns t) (v : Fin m→ Fin d→ℝ) :
    (∑b : Fin d→ Bool,if b i=true ∧ b j=true then
      maskMass p b*columnFourierSum (columnMaskFourier p b f) v else 0)=p^2*columnFourierSum f v := by
  have hs (b : Fin d→ Bool) : (if b i=true ∧ b j=true then maskMass p b*columnFourierSum (columnMaskFourier p b f) v else 0)=
      ∑t,if b i=true ∧ b j=true then maskMass p b*(columnMaskFourier p b f t*coordinateHermite t v) else 0 := by
    by_cases h : b i=true ∧ b j=true <;> simp [h,columnFourierSum,Finset.mul_sum]
  simp_rw [hs]
  rw [Finset.sum_comm,columnFourierSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : f t=0
  · simp [columnMaskFourier,ht]
  let T := occupiedColumns t
  have hm := two_mark_mask_mass p hij T (hf t ht).1 (hf t ht).2
  have he (b : Fin d→ Bool) : (if b i=true ∧ b j=true then
      maskMass p b*(columnMaskFourier p b f t*coordinateHermite t v) else 0)=
      (if b i=true ∧ b j=true ∧ ∀a∈T,b a=false then maskMass p b else 0)*
        (((1-p)^T.card)⁻¹*f t*coordinateHermite t v) := by
    change (if b i=true ∧ b j=true then maskMass p b*((if ∀a∈T,b a=false then ((1-p)^T.card)⁻¹*f t else 0)*coordinateHermite t v) else 0)=_
    by_cases hi : b i=true <;> by_cases hj : b j=true <;> by_cases hT : ∀a∈T,b a=false <;> simp [hi,hj,hT]
  simp_rw [he]
  rw [←Finset.sum_mul,hm]
  field_simp [hp']

theorem columnMaskFourier_energy_le {p C : ℝ} (_hC : 0≤ C) (b : Fin d→ Bool)
    (f : FourierIndex d m → ℝ) (hf : ∀t,f t≠0 → |((1-p)^(occupiedColumns t).card)⁻¹|≤ C) :
    (∫v,columnFourierSum (columnMaskFourier p b f) v^2 ∂gaussianSample d m) ≤
      C^2*(∫v,columnFourierSum f v^2 ∂gaussianSample d m) := by
  rw [columnFourierSum_sq,columnFourierSum_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (fourierWeight_nonneg _)
  by_cases ht : f t=0
  · simp [columnMaskFourier,ht]
  by_cases hb : ∀a∈occupiedColumns t,b a=false
  · rw [columnMaskFourier,ite_eq_left hb,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [←sq_abs (((1-p)^(occupiedColumns t).card)⁻¹)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf t ht) 2
  · simp [columnMaskFourier,hb,mul_nonneg (sq_nonneg C) (sq_nonneg (f t))]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_bias_fourier` -/

section

/-! # Finite Fourier support of the measured proper source -/
open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion CompressedLiftGram HorizontalPins
variable {d m : ℕ}

abbrev SampleFn (d m : ℕ) := (Fin m→ Fin d→ℝ) → ℝ

noncomputable def columnFourierSpan (D : FourierIndex d m → Prop) : Submodule ℝ (SampleFn d m) :=
  Submodule.span ℝ {f | ∃t,D t ∧ f=coordinateHermite t}

theorem mem_columnFourierSpan {D : FourierIndex d m → Prop} {f : SampleFn d m}
    (h : f∈columnFourierSpan D) :
    ∃c : FourierIndex d m → ℝ,(∀t,c t≠0 → D t) ∧ f=columnFourierSum c := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,hu,rfl⟩ := hz
    refine ⟨fun t => if t=u then 1 else 0,?_,?_⟩
    · intro t ht;by_contra h;have hne : t≠u := fun e => h (e.symm ▸ hu)
      simp [hne] at ht
    · ext v;simp [columnFourierSum,ite_mul]
  | zero => exact ⟨0,by simp,by ext v;simp [columnFourierSum]⟩
  | add z w _ _ hz hw =>
    obtain ⟨a,ha,rfl⟩ := hz
    obtain ⟨b,hb,rfl⟩ := hw
    refine ⟨a+b,fun t h => ?_,?_⟩
    · by_cases ht : a t=0
      · exact hb t (by simpa [ht] using h)
      · exact ha t ht
    · ext v;simp [columnFourierSum,add_mul,Finset.sum_add_distrib]
  | smul c z _ hz =>
    obtain ⟨a,ha,rfl⟩ := hz
    refine ⟨c • a,fun t h => ha t (fun h' => h (by simp [h'])),?_⟩
    ext v;simp [columnFourierSum,Finset.mul_sum,mul_assoc]

private def setEntry (t : FourierIndex d m) (r : Fin m) (i : Fin d) (a : Fin 3) :=
  Function.update t r (Function.update (t r) i a)

private theorem setEntry_factor (t : FourierIndex d m) (r : Fin m) (i : Fin d) (a : Fin 3)
    (v : Fin m→ Fin d→ℝ) :
    coordinateHermite (setEntry t r i a) v =
    (sampleHermite d a).eval (v r i)*((∏j∈Finset.univ.erase i,(sampleHermite d (t r j)).eval (v r j))*
      ∏s∈Finset.univ.erase r,∏j,(sampleHermite d (t s j)).eval (v s j)) := by
  rw [coordinateHermite,←Finset.mul_prod_erase _ _ (Finset.mem_univ r),←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [setEntry,Function.update_self,mul_assoc]
  congr 1
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · apply Finset.prod_congr rfl
    intro s hs
    rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]

private theorem coordinate_times_basis (t : FourierIndex d m) (r : Fin m) (i : Fin d)
    (hl : (t r i).val≤1) :
    (fun v => v r i*coordinateHermite t v)=
      coordinateHermite (setEntry t r i ⟨(t r i).val+1,by omega⟩)+
        ((t r i).val/d : ℝ) • coordinateHermite (setEntry t r i 0) := by
  ext v
  have ht : setEntry t r i (t r i)=t := by simp [setEntry,Function.update_eq_self]
  have hh := setEntry_factor t r i (t r i) v
  rw [ht] at hh
  rw [hh]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,setEntry_factor]
  rcases (show t r i=0 ∨ t r i=1 by by_cases h : (t r i).val=0; exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext (by change (t r i).val=1;omega))) with h|h <;>
    simp [h,sampleHermite]; ring

private theorem setEntry_columns (t : FourierIndex d m) (r : Fin m) (i : Fin d) (a : Fin 3) :
    occupiedColumns (setEntry t r i a)⊆insert i (occupiedColumns t) := by
  intro j hj
  by_cases he : j=i
  · simp [he]
  apply Finset.mem_insert_of_mem
  obtain ⟨s,hs⟩ := (Finset.mem_filter.mp hj).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,?_⟩
  by_cases hr : s=r <;> simpa [setEntry,hr,he,Function.update_of_ne] using hs

private theorem multiply_basis_mem {D : FourierIndex d m → Prop} (t : FourierIndex d m)
    (r : Fin m) (i : Fin d) (hl : (t r i).val≤1)
    (h : ∀a,D (setEntry t r i a)) :
    (fun v => v r i*coordinateHermite t v)∈columnFourierSpan D := by
  rw [coordinate_times_basis t r i hl]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨_,h _,rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,h _,rfl⟩))

private theorem measured_label_mem (T : Finset (Fin d)) (t : FourierIndex d m)
    (r : Fin m) {i j : Fin d} (hij : i≠j) (hi : i∈T) (hj : j∈T)
    (hs : occupiedColumns t⊆T) (hli : (t r i).val≤1) (hlj : (t r j).val≤1) :
    (fun v => v r i*v r j*coordinateHermite t v)∈columnFourierSpan (fun u => occupiedColumns u⊆T) := by
  let D := fun u : FourierIndex d m => occupiedColumns u⊆T ∧ (u r i).val≤1
  have h := multiply_basis_mem (D:=D) t r j hlj (fun a =>
    ⟨(setEntry_columns t r j a).trans (Finset.insert_subset hj hs),by simpa [setEntry,hij] using hli⟩)
  let L : SampleFn d m →ₗ[ℝ] SampleFn d m :=
    { toFun := fun f v => v r i*f v
      map_add' := by intro f g;ext v;simp [mul_add]
      map_smul' := by intro c f;ext v;simp;ring }
  have hL : ∀f∈columnFourierSpan D,L f∈columnFourierSpan (fun u => occupiedColumns u⊆T) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨t,ht,rfl⟩ := hf
      exact multiply_basis_mem t r i ht.2 fun a => (setEntry_columns t r i a).trans (Finset.insert_subset hi ht.1)
    | zero => simp
    | add _ _ _ _ h g => simpa only [map_add] using Submodule.add_mem _ h g
    | smul _ _ _ h => simpa only [map_smul] using Submodule.smul_mem _ _ h
  simpa only [L,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc] using hL _ h

private theorem measured_shape_fourier (τ : FramedShape) (hτ : τ.RegularColumns)
    (r : Fin m) (N : ℕ) (hN : τ.interior+2≤ N) :
    (fun v : Fin m→ Fin d→ℝ => constraintMap v (τ.toShape.matrix v) r)∈
      columnFourierSpan (fun t => (occupiedColumns t).card≤ N) := by
  let W := columnFourierSpan (fun t : FourierIndex d m => (occupiedColumns t).card≤ N)
  have hcol (c : Fin τ.toShape.circles) :
      (∑s : Fin τ.toShape.squares,τ.toShape.index s c) = if c.val<2 then 1 else 2 := by
    have h := hτ c.val
    have hc : c.val<τ.interior+2:=c.isLt
    show (∑s : Fin τ.squares,τ.edge s c) = _
    simpa only [FramedShape.column,FramedShape.value,FramedShape.toShape,Fin.isLt,hc,and_self,ite_true] using h
  have he (s : Fin τ.toShape.squares) (c : Fin τ.toShape.circles) := Finset.single_le_sum
    (f:=fun a : Fin τ.toShape.squares => τ.toShape.index a c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  have h2 : ∀s c,τ.toShape.index s c≤2 := by intro s c;have h:=he s c;rw [hcol] at h;split_ifs at h <;> omega
  have hsplit : (fun v : Fin m→ Fin d→ℝ => constraintMap v (τ.toShape.matrix v) r)=
      ∑S : Fin τ.toShape.squares ↪ Fin m,∑C : Fin τ.toShape.circles ↪ Fin d,
        fun v => v r (C τ.toShape.left)*v r (C τ.toShape.right)*τ.toShape.labelingWeight v S C := by
    ext v
    simp only [Finset.sum_apply,WrapProductBridge.constraint_graph_labeling_sum]
  rw [hsplit]
  apply Submodule.sum_mem
  intro S _
  apply Submodule.sum_mem
  intro C _
  let T := Finset.univ.map C
  let f := τ.toShape.placedIndex h2 S C
  have hsub : occupiedColumns f⊆T := by
    intro a ha
    by_contra hn
    have hne : a∉Set.range C := by rintro ⟨u,rfl⟩; exact hn (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩)
    obtain ⟨s,hs⟩ := (Finset.mem_filter.mp ha).2
    exact hs (τ.toShape.placedIndex_eq_zero_of_not_mem_circleRange h2 S C s hne)
  have hboundary (k : Fin τ.toShape.circles) (hk : k.val<2) : (f r (C k)).val≤1 := by
    by_cases hr : r∈Set.range S
    · obtain ⟨a,rfl⟩ := hr
      have h:=he a k
      rw [hcol,ite_eq_left hk] at h
      simpa only [f,BipartiteShape.placedIndex_apply] using h
    · simp [f,τ.toShape.placedIndex_eq_zero_of_not_mem_squareRange h2 S C hr]
  have ht := measured_label_mem T f r (i:=C τ.toShape.left) (j:=C τ.toShape.right)
    (fun h => by have h' := congrArg Fin.val (C.injective h); contradiction)
    (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩) (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)
    hsub (hboundary _ (by change 0<2;decide)) (hboundary _ (by change 1<2;decide))
  have hle : columnFourierSpan (fun u : FourierIndex d m => occupiedColumns u⊆T)≤ W := by
    apply Submodule.span_mono
    rintro z ⟨u,hu,rfl⟩
    refine ⟨u,(Finset.card_le_card hu).trans ?_,rfl⟩
    dsimp only [T]
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
    exact hN
  exact hle (by simpa only [τ.toShape.labelingWeight_eq_coordinateHermite h2] using ht)

/-- Every measured source row has a signed Fourier expansion using at most the
largest number of physical graph columns in one of its summands. -/
theorem measured_source_fourier (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N) (r : Fin m) :
    ∃f : FourierIndex d m → ℝ,(∀t,f t≠0 → (occupiedColumns t).card≤ N) ∧
      (fun v : Fin m→ Fin d→ℝ => constraintMap v (evaluateFramed v H) r)=columnFourierSum f := by
  apply mem_columnFourierSpan
  have hE : (fun v : Fin m→ Fin d→ℝ => constraintMap v (evaluateFramed v H) r)=
      ∑τ∈H.support,H τ • (fun v : Fin m→ Fin d→ℝ => constraintMap v (τ.toShape.matrix v) r) := by
    ext v
    simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
      Finset.sum_apply,Pi.smul_apply]
  rw [hE]
  exact Submodule.sum_mem _ (fun τ hτ => Submodule.smul_mem _ _ (measured_shape_fourier τ
    (hH τ hτ).1 r N (hH τ hτ).2))

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_bias_projector` -/

section

/-! # Linear reconstruction and permutation symmetry of the passive projection -/
open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open HorizontalPins
variable {d m : ℕ}

noncomputable def columnSynthesis : (FourierIndex d m → ℝ) →ₗ[ℝ] SampleFn d m where
  toFun := columnFourierSum
  map_add' := by intro f g;ext v;simp [columnFourierSum,add_mul,Finset.sum_add_distrib]
  map_smul' := by intro c f;ext v;simp [columnFourierSum,Finset.mul_sum,mul_assoc]

private theorem synthesis_inj (hd : 0< d) :
    LinearMap.ker (columnSynthesis (d:=d) (m:=m))=⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro f hf
  have hz (v : Fin m→ Fin d→ℝ) : columnFourierSum f v=0 := congrFun hf v
  have h := columnFourierSum_sq f
  simp only [hz,zero_pow (by decide : 2≠0),integral_zero] at h
  ext t
  have h' := Finset.single_le_sum (f:=fun t => f t^2*fourierWeight t)
    (fun t _ => mul_nonneg (sq_nonneg _) (fourierWeight_nonneg _)) (Finset.mem_univ t)
  have hw : 0< fourierWeight t := by
    unfold fourierWeight
    apply Finset.prod_pos;intro r _
    apply Finset.prod_pos;intro a _
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (by positivity) _)
  change f t=0
  by_contra hn
  exact (not_lt_of_ge (h.symm ▸ h')) (mul_pos (sq_pos_of_ne_zero hn) hw)

noncomputable def columnAnalysis : SampleFn d m →ₗ[ℝ] (FourierIndex d m → ℝ) := columnSynthesis.leftInverse

theorem columnAnalysis_synthesis (hd : 0< d) (f : FourierIndex d m → ℝ) :
    columnAnalysis (columnFourierSum f)=f := columnSynthesis.leftInverse_apply_of_inj (synthesis_inj hd) f

noncomputable def maskProjectAt (p : ℝ) (b : Fin d→ Bool) (v : Fin m→ Fin d→ℝ) : SampleFn d m →ₗ[ℝ] ℝ where
  toFun F := columnFourierSum (columnMaskFourier p b (columnAnalysis F)) v
  map_add' F G := by
    simp only [map_add,columnFourierSum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    unfold columnMaskFourier
    split_ifs <;> simp [mul_add,add_mul]
  map_smul' c F := by
    simp only [map_smul,columnFourierSum,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : ∀a∈occupiedColumns t,b a=false <;> simp [columnMaskFourier,h,mul_left_comm,mul_assoc]

theorem maskProjectAt_congr {p : ℝ} {b : Fin d→ Bool} {v w : Fin m→ Fin d→ℝ}
    (h : ∀i,b i=false → ∀r,v r i=w r i) (F : SampleFn d m) :
    maskProjectAt p b v F=maskProjectAt p b w F := by
  change (∑t,_)=∑t,_
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : ∀a∈occupiedColumns t,b a=false
  · congr 1
    apply Finset.prod_congr rfl;intro r _
    apply Finset.prod_congr rfl;intro a _
    by_cases ha : a∈occupiedColumns t
    · rw [h a (ht a ha) r]
    · have hz : t r a=0 := by by_contra hn;exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,hn⟩)
      simp [hz]
  · simp [columnMaskFourier,ht]

private def permuteIndex (π : Equiv.Perm (Fin d)) : Equiv.Perm (FourierIndex d m) where
  toFun t r i := t r (π i)
  invFun t r i := t r (π.symm i)
  left_inv := by intro t;ext r i;simp
  right_inv := by intro t;ext r i;simp

theorem columnSynthesis_permute (f : FourierIndex d m → ℝ) (π : Equiv.Perm (Fin d))
    (v : Fin m→ Fin d→ℝ) :
    columnFourierSum f (fun r a => v r (π a))=columnFourierSum (fun t => f (permuteIndex π t)) v := by
  unfold columnFourierSum
  symm
  apply Fintype.sum_equiv (permuteIndex π)
  intro t
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  symm
  exact Fintype.prod_equiv π _ _ (fun _ => rfl)

theorem maskProjectAt_permute (hd : 0< d) (p : ℝ) (b : Fin d→ Bool) (v : Fin m→ Fin d→ℝ)
    (π : Equiv.Perm (Fin d)) (hπ : ∀i,b i=false → π i=i)
    (F : SampleFn d m) (hF : ∃f,F=columnFourierSum f) :
    maskProjectAt p b v (fun w => F (fun r a => w r (π a)))=maskProjectAt p b v F := by
  obtain ⟨f,rfl⟩ := hF
  have hE : (fun w => columnFourierSum f (fun r a => w r (π a)))=columnFourierSum (fun t => f (permuteIndex π t)) := funext (columnSynthesis_permute f π)
  rw [hE]
  simp only [maskProjectAt,LinearMap.coe_mk,AddHom.coe_mk,columnAnalysis_synthesis hd,
    columnFourierSum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : ∀a∈occupiedColumns t,b a=false
  · have he : permuteIndex π t=t := by
      funext r a
      by_cases ha : b a=false
      · change t r (π a)=t r a
        rw [hπ a ha]
      · have ha' : b (π a)≠false := fun h => ha (by rwa [π.injective (hπ (π a) h)] at h)
        have hz (k : Fin d) (hk : b k≠false) : t r k=0 := by
          by_contra hn
          exact hk (ht k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,hn⟩))
        change t r (π a)=t r a
        rw [hz a ha,hz _ ha']
    simp [columnMaskFourier,he]
  · simp [columnMaskFourier,ht]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_bias_spectrum` -/

section

/-! # Spectrum of the centered two-column response in the remaining environment -/

open Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open HorizontalPins ProperRecursion CompressedLiftGram
variable {d m : ℕ}

private def clearIndex (t : FourierIndex d m) (i : Fin d) : FourierIndex d m :=
  fun r a => if a=i then 0 else t r a

private theorem clearIndex_columns (t : FourierIndex d m) (i : Fin d) :
    occupiedColumns (clearIndex t i)=(occupiedColumns t).erase i := by
  ext a
  by_cases h : a=i <;> simp [occupiedColumns,clearIndex,h]

private theorem basis_restore (t : FourierIndex d m) (i : Fin d) (x : Fin m→ℝ) (v : Fin m→ Fin d→ℝ) :
    coordinateHermite t (restoreColumn v i x)=
      (∏r,(sampleHermite d (t r i)).eval (x r))*coordinateHermite (clearIndex t i) v := by
  simp only [coordinateHermite,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rw [←Finset.mul_prod_erase Finset.univ (fun a => (sampleHermite d ((clearIndex t i) r a)).eval (v r a)) (Finset.mem_univ i),
    ←Finset.mul_prod_erase Finset.univ (fun a => (sampleHermite d (t r a)).eval (restoreColumn v i x r a)) (Finset.mem_univ i)]
  simp only [clearIndex,restoreColumn,ite_true,Fin.val_zero,sampleHermite_zero,Polynomial.eval_one,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro a ha
  simp [(Finset.mem_erase.mp ha).1]

private theorem double_restore_mem (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N)
    (i j : Fin d) (x y : Fin m→ℝ) (s : Fin m) :
    (fun v => restoredMeasurement H (restoreColumn v j x) i y s) ∈
      columnFourierSpan (fun t : FourierIndex d m => i∉occupiedColumns t ∧ j∉occupiedColumns t ∧
        (occupiedColumns t).card≤ N) := by
  obtain ⟨f,hf,hE⟩ := measured_source_fourier (d:=d) H N hH s
  let c := fun t : FourierIndex d m =>
    f t*((∏r,(sampleHermite d (t r i)).eval (y r))*(∏r,(sampleHermite d ((clearIndex t i) r j)).eval (x r)))
  have he : (fun v => restoredMeasurement H (restoreColumn v j x) i y s)=
      ∑t,c t • coordinateHermite (clearIndex (clearIndex t i) j) := by
    ext v
    have hv := congrFun hE (restoreColumn (restoreColumn v j x) i y)
    simp only [restoredMeasurement,columnFourierSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basis_restore] at hv ⊢
    exact hv.trans (Finset.sum_congr rfl fun t _ => by dsimp [c];ring)
  rw [he]
  apply Submodule.sum_mem
  intro t _
  by_cases ht : f t=0
  · simp [c,ht]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨_,⟨?_,?_,?_⟩,rfl⟩
  · simp [clearIndex_columns]
  · simp [clearIndex_columns]
  · simp only [clearIndex_columns]
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
      ((Finset.card_le_card (Finset.erase_subset _ _)).trans (hf t ht))

theorem centeredPairResponse_fourier (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N) {i j : Fin d} (_hij : i≠j)
    (x : Fin m→ℝ) (s r : Fin m) :
    ∃f : FourierIndex d m → ℝ,
      (∀t,f t≠0 → i∉occupiedColumns t ∧ j∉occupiedColumns t ∧ (occupiedColumns t).card≤ N) ∧
        (fun v => centeredPairResponse H v i j x s r)=columnFourierSum f := by
  let W := columnFourierSpan (fun t : FourierIndex d m => i∉occupiedColumns t ∧ j∉occupiedColumns t ∧
    (occupiedColumns t).card≤ N)
  have hpair (z : Fin m→ℝ) : (fun v => pairSquareResponse H v i j z s r)∈W :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (double_restore_mem H N hH i j z _ s) (double_restore_mem H N hH i j z 0 s))
      (Submodule.sub_mem _ (double_restore_mem H N hH i j 0 _ s) (double_restore_mem H N hH i j 0 0 s))
  apply mem_columnFourierSpan
  have he : (fun v => centeredPairResponse H v i j x s r)=
      (fun v => pairSquareResponse H v i j x s r)-(d:ℝ)⁻¹ •
        ∑a : Fin m,fun v => pairSquareResponse H v i j (Pi.single a 1) s r := by
    ext v
    simp only [centeredPairResponse,Matrix.sub_apply,Matrix.smul_apply,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul,Matrix.sum_apply,Finset.sum_apply]
  rw [he]
  exact Submodule.sub_mem W (hpair x) (Submodule.smul_mem W _ (Submodule.sum_mem W fun a _=>hpair _))

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_bias_probe` -/

section

/-! # Polynomial coefficient fields for the passive centered quadratic probes -/
open Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion GaussianProductQuadratic
variable {d m : ℕ}

private theorem apply_to_quadratic (ν : ℝ≥0) (L : SampleFn d m →ₗ[ℝ] ℝ)
    (A : (Fin m→ Fin d→ℝ)→ Mat m) (x : Fin m→ℝ) :
    L (fun w => centeredQuadraticVariance ν (A w) x)=
      centeredQuadraticVariance ν (fun a b => L (fun w => A w a b)) x := by
  let B := fun i j (w : Fin m→ Fin d→ℝ) => A w i j
  have he : (fun w => centeredQuadraticVariance ν (A w) x)=
      (∑i : Fin m,∑j : Fin m,(x i*x j) • B i j)-(ν:ℝ) • ∑i : Fin m,B i i := by
    ext w
    simp only [centeredQuadraticVariance,trace,dotProduct,mulVec,Finset.mul_sum,Finset.sum_apply,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,B]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _=>by ring
  rw [he]
  simp only [map_sub,map_sum,map_smul,smul_eq_mul,centeredQuadraticVariance,dotProduct,mulVec,Finset.mul_sum,
    trace,B]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _=>by ring

/-- Fourier coefficients in the environment and a centered quadratic in the
independent test column. In particular the coefficients need no measurable
matrix selection. -/
theorem projected_centered_pair_representation (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (p : ℝ) (M : Fin d→ Bool) {i j : Fin d} (hij : i≠j) (s r : Fin m) :
    ∃B : Fin m→ Fin m→ FourierIndex d m→ℝ,∀v x,
      maskProjectAt p M v (fun w => centeredPairResponse H w i j x s r)=
        centeredQuadraticVariance (d:ℝ≥0)⁻¹ (fun a b => columnFourierSum (B a b) v) x := by
  choose A hA using fun v : Fin m→ Fin d→ℝ => centeredPairResponse_quadratic H hH v hij s r
  refine ⟨fun a b => columnMaskFourier p M (columnAnalysis (fun w => A w a b)),fun v x => ?_⟩
  simp_rw [hA]
  exact apply_to_quadratic (d:ℝ≥0)⁻¹ (maskProjectAt p M v) A x

theorem centered_pair_representation (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N) {i j : Fin d} (hij : i≠j)
    (s r : Fin m) :
    ∃B : Fin m→ Fin m→ FourierIndex d m→ℝ,∀v x,centeredPairResponse H v i j x s r=
      centeredQuadraticVariance (d:ℝ≥0)⁻¹ (fun a b => columnFourierSum (B a b) v) x := by
  obtain ⟨B,hB⟩ := projected_centered_pair_representation H (fun τ hτ=>(hH τ hτ).1) 0 (fun _ : Fin d=>false) hij s r
  refine ⟨B,fun v x => ?_⟩
  rw [←hB]
  obtain ⟨f,_,hf⟩ := centeredPairResponse_fourier H N hH hij x s r
  change (fun w => centeredPairResponse H w i j x s r) v =
    columnFourierSum (columnMaskFourier 0 (fun _ => false) (columnAnalysis (fun w => centeredPairResponse H w i j x s r))) v
  rw [hf,columnAnalysis_synthesis hd]
  simp [columnMaskFourier,columnFourierSum]

theorem projected_centered_pair_energy_le (hd : 0< d) (H : FramedCombination) (N : ℕ)
    (hH : ∀τ∈H.support,τ.RegularColumns ∧ τ.interior+2≤ N) (p C : ℝ) (hC : 0≤ C)
    (hp : ∀k≤ N,|((1-p)^k)⁻¹|≤ C) (M : Fin d→ Bool) {i j : Fin d} (hij : i≠j)
    (s r : Fin m) (x : Fin m→ℝ) :
    (∫v,(maskProjectAt p M v (fun w => centeredPairResponse H w i j x s r))^2 ∂gaussianSample d m) ≤
      C^2*(∫v,centeredPairResponse H v i j x s r^2 ∂gaussianSample d m) := by
  obtain ⟨f,hf,hE⟩ := centeredPairResponse_fourier H N hH hij x s r
  change (∫v,columnFourierSum (columnMaskFourier p M (columnAnalysis (fun w => centeredPairResponse H w i j x s r))) v^2
    ∂gaussianSample d m)≤ C^2*(∫v,((fun w => centeredPairResponse H w i j x s r) v)^2 ∂gaussianSample d m)
  rw [hE,columnAnalysis_synthesis hd]
  exact columnMaskFourier_energy_le hC M f (fun t ht => hp _ (hf t ht).2.2)

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_score_energy` -/

section

/-! # Dimension-free Gaussian divergence bounds for a centered physical-column score -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianMehler GaussianPolynomialEnergy GaussianCreationMoment GaussianLinearHilbertMoment
variable {d m : ℕ}
private abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℝ

private noncomputable def scoreEnergy (d : ℕ) (P : Poly m) :=
  ∫x,(MvPolynomial.eval x P)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹
private noncomputable def inputEnergy (d : ℕ) (P : Fin m → Poly m) :=
  ∫x,∑r,(MvPolynomial.eval x (P r))^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹
private noncomputable def divergence (d : ℕ) (P : Fin m → Poly m) :=
  ∑r,creationOperator d r (P r)
private noncomputable def diagonalDivergence (d : ℕ) (P : Fin m → Poly m) :=
  divergence d (fun r => creationOperator d r (P r))

private theorem divergence_bound (N : ℕ) (P : Fin m → Poly m) (hP : ∀r,P r∈chaosSubmodule d N) :
    scoreEnergy d (divergence d P) ≤ (8*(N+1:ℝ)/d)*inputEnergy d P := by
  let F := fun r (_ : Unit) => P r
  have h := integral_divergenceEnergy_pow_le d N F (fun r _ => hP r) 1
  simpa only [F,divergence,scoreEnergy,inputEnergy,Nat.cast_one,mul_one,pow_one,
    eval_divergenceEnergyPolynomial,divergencePolynomial,eval_fieldEnergyPolynomial,Fintype.sum_unique,iidGaussian,iidGaussian] using h

private theorem diagonal_divergence_bound (N : ℕ) (P : Fin m → Poly m) (hP : ∀r,P r∈chaosSubmodule d N) :
    scoreEnergy d (diagonalDivergence d P) ≤ (8*(N+2:ℝ)/d)*(8*(N+1:ℝ)/d)*inputEnergy d P := by
  let F := fun i r => if i=r then P r else 0
  have hF (i r : Fin m) : F i r∈chaosSubmodule d N := by
    by_cases hi : i=r <;> simp [F,hi,hP]
  have h := integral_divergenceEnergy_pow_le d N F hF 1
  have hh : inputEnergy d (fun r => creationOperator d r (P r)) ≤ (8*(N+1:ℝ)/d)*inputEnergy d P := by
    simp only [F,Nat.cast_one,mul_one,pow_one,eval_divergenceEnergyPolynomial,divergencePolynomial,
      eval_fieldEnergyPolynomial,apply_ite,map_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      ite_pow,zero_pow (by decide : 2≠0)] at h
    exact h
  have ht := divergence_bound (N+1) (fun r => creationOperator d r (P r)) (fun r => creation_mem_chaosSubmodule d N _ (hP r) r)
  apply ht.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
  push_cast
  ring

theorem multiplied_square_score (P : Poly m) (r : Fin m) :
    ((MvPolynomial.X r)^2-MvPolynomial.C ((d:ℝ)⁻¹))*P=
      creationOperator d r (creationOperator d r P)+(2*(d:ℝ)⁻¹) • creationOperator d r (MvPolynomial.pderiv r P)+
      ((d:ℝ)⁻¹)^2 • MvPolynomial.pderiv r (MvPolynomial.pderiv r P) := by
  simp only [creationOperator,LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,
    Pi.single_eq_same,one_mul,MvPolynomial.pderiv_C,zero_mul,map_sub,MvPolynomial.smul_eq_C_mul,map_pow,map_mul,map_ofNat]
  ring

private theorem energy_add (P Q : Poly m) : scoreEnergy d (P+Q)≤2*(scoreEnergy d P+scoreEnergy d Q) := by
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have hi (P : Poly m) : Integrable (fun x => MvPolynomial.eval x P^2) μ := by
    apply (integrable_iid_polynomial_eval (d:ℝ≥0)⁻¹ (P^2)).congr
    exact Filter.Eventually.of_forall fun x => map_pow (MvPolynomial.eval x) P 2
  have hle (x : Fin m → ℝ) : (MvPolynomial.eval x (P+Q))^2≤2*(MvPolynomial.eval x P^2+MvPolynomial.eval x Q^2) := by
    rw [map_add];nlinarith only [sq_nonneg (MvPolynomial.eval x P-MvPolynomial.eval x Q)]
  unfold scoreEnergy
  rw [← integral_add (hi P) (hi Q), ← integral_const_mul]
  exact integral_mono (hi _) (((hi P).add (hi Q)).const_mul 2) hle

private theorem energy_smul (c : ℝ) (P : Poly m) : scoreEnergy d (c • P)=c^2*scoreEnergy d P := by
  simp only [scoreEnergy,MvPolynomial.smul_eval,mul_pow,integral_const_mul]

/-- Centering removes exactly the second derivative contraction. The remaining
squared fluctuation costs two inverse powers of the physical dimension at
each fixed chaos degree. No sample-count factor appears. -/
theorem conditional_chaos_score_bound (N : ℕ) (P : Fin m → Poly m)
    (hP : ∀r,P r∈chaosSubmodule d N) :
    let ν := (d:ℝ)⁻¹
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    let D := fun r => MvPolynomial.pderiv r (P r)
    (∫x,(∑r,(((x r)^2-ν)*MvPolynomial.eval x (P r)-ν^2*MvPolynomial.eval x (MvPolynomial.pderiv r (D r))))^2 ∂μ) ≤
      2*((8*(N+2:ℝ)/d)*(8*(N+1:ℝ)/d)*(∫x,∑r,MvPolynomial.eval x (P r)^2 ∂μ)+
        (2*ν)^2*(8*((N-1:ℕ)+1:ℝ)/d)*(∫x,∑r,MvPolynomial.eval x (D r)^2 ∂μ)) := by
  intro ν μ D
  let U := diagonalDivergence d P
  let V := (2*ν) • divergence d D
  have he (x : Fin m → ℝ) : (∑r,(((x r)^2-ν)*MvPolynomial.eval x (P r)-ν^2*MvPolynomial.eval x (MvPolynomial.pderiv r (D r))))=
      MvPolynomial.eval x (U+V) := by
    simp only [U,V,diagonalDivergence,divergence,map_add,map_sum,MvPolynomial.smul_eval,
      Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have h := congrArg (MvPolynomial.eval x) (multiplied_square_score (d:=d) (P r) r)
    simp only [map_mul,map_pow,MvPolynomial.eval_X,MvPolynomial.eval_C,map_sub,map_add,MvPolynomial.smul_eval] at h
    dsimp only [ν,D]
    linarith only [h]
  simp_rw [he]
  apply (energy_add (d:=d) U V).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add (diagonal_divergence_bound N P hP)
  rw [show scoreEnergy d V=(2*ν)^2*scoreEnergy d (divergence d D) from energy_smul _ _]
  apply (mul_le_mul_of_nonneg_left (divergence_bound (N-1) D (fun r => pderiv_mem_chaosSubmodule d N _ (hP r) r))
    (sq_nonneg _)).trans_eq
  dsimp only [inputEnergy,μ]
  ring

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_quadratic_score` -/

section

/-! # Fluctuations of the physical-column score on conditional quadratics -/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianMehler GaussianCreationMoment GaussianLinearHilbertMoment GaussianQuadratic GaussianProductQuadratic
variable {d m : ℕ}

noncomputable def centeredPoly (d : ℕ) (A : Mat m) : MvPolynomial (Fin m) ℝ :=
  centeredQuadraticPolynomial A+MvPolynomial.C ((1-(d:ℝ)⁻¹)*A.trace)

theorem centeredPoly_eval (d : ℕ) (A : Mat m) (x : Fin m → ℝ) :
    MvPolynomial.eval x (centeredPoly d A)=centeredQuadraticVariance (d:ℝ≥0)⁻¹ A x := by
  simp only [centeredPoly,map_add,eval_centeredQuadraticPolynomial,MvPolynomial.eval_C,
    centeredQuadraticVariance,centeredQuadratic,NNReal.coe_inv,NNReal.coe_natCast]
  ring

theorem centered_mem (d : ℕ) (A : Mat m) : centeredPoly d A∈chaosSubmodule d 2 := by
  let L := fun a b : Fin m => creationOperator d a (creationOperator d b (1 : MvPolynomial (Fin m) ℝ))
  have h1 : (1 : MvPolynomial (Fin m) ℝ)∈chaosSubmodule d 0 := by simpa using constant_mem_chaos_zero (σ:=Fin m) d 1
  have hL a b : L a b∈chaosSubmodule d 2 :=
    creation_mem_chaosSubmodule d 1 _ (creation_mem_chaosSubmodule d 0 _ h1 b) a
  suffices he : centeredPoly d A=∑a,∑b,A a b • L a b by
    rw [he]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hL a b)
  have hv (x : Fin m → ℝ) (a b : Fin m) :
      MvPolynomial.eval x (L a b)=x a*x b-(d:ℝ)⁻¹*(if b=a then 1 else 0) := by
    simp only [L,creationOperator,LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.pderiv_one,smul_zero,
      sub_zero,mul_one,MvPolynomial.pderiv_X,Pi.single_apply,map_sub,map_mul,MvPolynomial.eval_X,MvPolynomial.smul_eval,
      apply_ite,map_one]
    by_cases h : b=a <;> simp [h]
  apply MvPolynomial.funext
  intro x
  simp only [centeredPoly_eval,centeredQuadraticVariance,NNReal.coe_inv,NNReal.coe_natCast,map_sum,MvPolynomial.smul_eval,hv,
    mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Matrix.trace,Matrix.diag,dotProduct,mulVec,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · exact Finset.sum_congr rfl fun a _ => by ring

private theorem centered_derivative (d : ℕ) (A : Mat m) (hA : A.IsSymm) (r : Fin m) :
    MvPolynomial.pderiv r (centeredPoly d A)=MvPolynomial.C 2*linearPolynomial (A r) := by
  rw [centeredPoly,map_add,MvPolynomial.pderiv_C,add_zero,pderiv_centeredQuadraticPolynomial A hA]

theorem centered_derivative_twice (d : ℕ) (A : Mat m) (hA : A.IsSymm) (r : Fin m) :
    MvPolynomial.pderiv r (MvPolynomial.pderiv r (centeredPoly d A))=MvPolynomial.C (2*A r r) := by
  rw [centered_derivative d A hA,MvPolynomial.pderiv_C_mul,pderiv_linearPolynomial,map_mul]

theorem centered_quadratic_mean_zero (d : ℕ) (A : Mat m) :
    (∫x,centeredQuadraticVariance (d:ℝ≥0)⁻¹ A x ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)=0 := by
  have h := integral_chaos d 2 _ (centered_mem d A) (0 : Fin m → ℝ) 0 1 (by norm_num)
  simpa [centeredPoly_eval,iidGaussian,iidGaussian] using h

private theorem derivative_second (d : ℕ) (A : Mat m) (hA : A.IsSymm) (r : Fin m) :
    (∫x,MvPolynomial.eval x (MvPolynomial.pderiv r (centeredPoly d A))^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)
      ≤ 8*(d:ℝ)⁻¹*frobInner A A := by
  let ν := (d:ℝ≥0)⁻¹
  let C := fun s (_ : Unit) => 2*A r s
  have he (x : Fin m → ℝ) : hilbertEnergy C x=MvPolynomial.eval x (MvPolynomial.pderiv r (centeredPoly d A))^2 := by
    simp only [centered_derivative d A hA,map_mul,MvPolynomial.eval_C,eval_linearPolynomial,
      hilbertEnergy,C,linearForm,dotProduct,Fintype.sum_unique,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _;ring
  have hl := integral_iid_hilbertEnergy_pow_le ν C 1
  simp only [he,pow_one,Nat.cast_one,mul_one,coefficientEnergy,C,Fintype.sum_unique,mul_pow,←Finset.mul_sum,
    ν,NNReal.coe_inv,NNReal.coe_natCast] at hl
  have hr : (∑s,A r s^2)≤ frobInner A A := by
    rw [frobInner_eq_sum]
    simp only [←sq]
    exact Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ r)
  apply hl.trans
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0≤8*(d:ℝ)⁻¹)]

/-- For a centered quadratic vector of one fresh physical column, the
centered square score has dimension-free variance measured by the actual
input energy. The explicit diagonal coefficient is its conditional mean. -/
theorem quadratic_vector_score_fluctuation (B : Fin m → Mat m) (hB : ∀r,(B r).IsSymm) :
    let ν := (d:ℝ≥0)⁻¹
    let μ := iidGaussian (Fin m) ν
    let y := fun (x : Fin m → ℝ) r => centeredQuadraticVariance ν (B r) x
    (∫x,(centeredColumnSquare d x ⬝ᵥ y x-(2*(d:ℝ)⁻¹^2)*∑r,B r r r)^2 ∂μ) ≤
      2048*(d:ℝ)⁻¹^2*(∫x,∑r,(y x r)^2 ∂μ) := by
  intro ν μ y
  let P := fun r => centeredPoly d (B r)
  let Z := fun r => MvPolynomial.pderiv r (P r)
  let F := ∑r,frobInner (B r) (B r)
  let v := (d:ℝ)⁻¹
  have hE : (∫x,∑r,y x r^2 ∂μ)=2*v^2*F := by
    rw [integral_finsetSum _ (fun r _ => integrable_centeredQuadraticVariance_pow ν (B r) 2),Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by simpa [y,ν,v] using PhysicalReceiverMoments.integral_centeredQuadraticVariance_sq ν (B r) (hB r)
  have hD : (∫x,∑r,MvPolynomial.eval x (Z r)^2 ∂μ)≤8*v*F := by
    have hi (r : Fin m) : Integrable (fun x => MvPolynomial.eval x (Z r)^2) μ := by
      apply (integrable_iid_polynomial_eval ν ((Z r)^2)).congr
      exact Filter.Eventually.of_forall (fun x => map_pow (MvPolynomial.eval x) (Z r) 2)
    rw [integral_finsetSum _ (fun r _ => hi r),Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => derivative_second d (B r) (hB r) r)
  have he (x : Fin m → ℝ) : (∑r,(((x r)^2-v)*MvPolynomial.eval x (P r)-v^2*MvPolynomial.eval x (MvPolynomial.pderiv r (Z r))))=
      centeredColumnSquare d x ⬝ᵥ y x-(2*v^2)*∑r,B r r r := by
    simp only [P,Z,centered_derivative_twice d _ (hB _),MvPolynomial.eval_C,centeredPoly_eval,Finset.sum_sub_distrib,
      centeredColumnSquare,dotProduct,Finset.mul_sum,y,ν,v]
    congr 1
    apply Finset.sum_congr rfl
    intro r _;ring
  have h := conditional_chaos_score_bound (d:=d) 2 P (fun r => centered_mem d _)
  simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one] at h
  change (∫x,(∑r,((x r^2-v)*MvPolynomial.eval x (P r)-v^2*MvPolynomial.eval x (MvPolynomial.pderiv r (Z r))))^2 ∂μ)≤
    2*((8*(2+2:ℝ)/d)*(8*(2+1:ℝ)/d)*(∫x,∑r,MvPolynomial.eval x (P r)^2 ∂μ)+
      (2*v)^2*(8*(1+1:ℝ)/d)*(∫x,∑r,MvPolynomial.eval x (Z r)^2 ∂μ)) at h
  simp_rw [he] at h
  have hP : (∫x,∑r,MvPolynomial.eval x (P r)^2 ∂μ)=(∫x,∑r,(y x r)^2 ∂μ) := by simp only [P,y,centeredPoly_eval,ν]
  rw [hP,hE] at h
  rw [hE]
  apply h.trans
  have hM := mul_le_mul_of_nonneg_left hD (by positivity : 0≤(2:ℝ)*(2*v)^2*(8*(1+1:ℝ)/d))
  dsimp only [v] at *
  simp only [div_eq_mul_inv] at *
  linarith only [hM]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
