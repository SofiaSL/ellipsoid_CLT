import graph.offdiag.schur.original.root_receiver_alphabet
import Mathlib.Data.Fintype.BigOperators
import graph.vertical.inverse.receiver
import graph.radial.gaussian
import graph.polynomial.matrix_norm_moments

/-!
# Split coefficient measurable

This module collects the following parts, each in its own section:

- `root_binary_decoupling`
- `split_coefficient`
- `split_coefficient_measurable`
-/

/-! ## `root_binary_decoupling` -/

section

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RadialRowDecoupling
open ProperRecursion VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
variable {d m n : ℕ}

/-- Fixing any prescribed binary values leaves exactly one free binary
choice at each unassigned point. -/
theorem card_binary_masks_fixed {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (f : I → Bool) :
    (Finset.univ.filter (fun b : I → Bool=>∀i∈s,b i=f i)).card=
      2^(Fintype.card I-s.card) := by
  have he : Finset.univ.filter (fun b : I → Bool=>∀i∈s,b i=f i)=
      Fintype.piFinset (fun i=>if i∈s then {f i} else Finset.univ) := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i∈s <;> simp [hi,h i]
    · intro h i hi
      simpa only [hi,ite_true,Finset.mem_singleton] using h i
  rw [he,Fintype.card_piFinset]
  have hc (i : I) : (if i∈s then ({f i} : Finset Bool) else Finset.univ).card=
      if i∈sᶜ then 2 else 1 := by
    by_cases hi : i∈s <;> simp [hi]
  simp only [hc,Finset.prod_ite_mem_eq,Finset.prod_const,Finset.card_compl]

theorem card_binary_masks_root_fresh (r : Fin m) (S : Fin n ↪ Fin m)
    (hr : r∉Set.range S) :
    (Finset.univ.filter (fun b : Fin m → Bool=>b r=true ∧ ∀i,b (S i)=false)).card=
      2^(m-(n+1)) := by
  let t : Finset (Fin m) := Finset.univ.map S
  have hrt : r∉t := by simpa [t,Finset.mem_map] using hr
  have ht : t.card=n := by simp [t]
  have he : (fun b : Fin m → Bool=>b r=true ∧ ∀i,b (S i)=false)=
      (fun b=>∀i∈insert r t,b i=(if i=r then true else false)) := by
    funext b
    apply propext
    constructor
    · rintro ⟨hroot,hsource⟩ i hi
      rcases Finset.mem_insert.mp hi with hir|hit
      · subst i
        simpa only [ite_true] using hroot
      · have hir : i≠r := fun h=>hrt (h ▸ hit)
        obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hit
        simpa only [hir,ite_false] using hsource j
    · intro h
      refine ⟨?_,fun j=>?_⟩
      · simpa only [ite_true] using h r (Finset.mem_insert_self _ _)
      · have hSr : S j≠r := fun he=>hr ⟨j,he⟩
        simpa only [hSr,ite_false] using h (S j)
          (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  calc
    _ = (Finset.univ.filter (fun b : Fin m → Bool=>
        ∀i∈insert r t,b i=(if i=r then true else false))).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro b _
      exact Iff.of_eq (congrFun he b)
    _ = 2^(Fintype.card (Fin m)-(insert r t).card) := by
      convert card_binary_masks_fixed (insert r t) (fun i=>if i=r then true else false) using 1
      apply congrArg Finset.card
      ext b
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    _ = _ := by simp only [Finset.card_insert_of_notMem hrt,ht,Fintype.card_fin]

/-- The literal source labels use only the false class and the root uses
the true class. Freshness follows from these two simultaneous conditions. -/
noncomputable def splitFreshSampleWeight (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) : ℝ :=
  ∑S : Fin τ.squares ↪ Fin m,
    if b r=true ∧ ∀i,b (S i)=false then
      ∑C : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v r S C else 0

theorem binary_mask_sum_fresh_term (r : Fin m) (S : Fin n ↪ Fin m) (c : ℝ) :
    (2 : ℝ)^m*(if r∉Set.range S then c else 0)=
      (2 : ℝ)^(n+1)*∑b : Fin m → Bool,
        if b r=true ∧ ∀i,b (S i)=false then c else 0 := by
  by_cases hr : r∉Set.range S
  · rw [ite_eq_left hr]
    have hrt : r∉Finset.univ.map S := by simpa [Finset.mem_map] using hr
    have hn : n + 1 ≤ m := by
      have hh := Finset.card_le_univ (insert r (Finset.univ.map S))
      simpa only [Finset.card_insert_of_notMem hrt,Finset.card_map,
        Finset.card_univ,Fintype.card_fin] using hh
    have hsum : (∑b : Fin m → Bool,
        if b r=true ∧ ∀i,b (S i)=false then c else 0)=
        (2 : ℝ)^(m-(n+1))*c := by
      rw [←Finset.sum_filter,Finset.sum_const,card_binary_masks_root_fresh r S hr,
        nsmul_eq_mul]
      norm_cast
    rw [hsum,←mul_assoc,←pow_add,Nat.add_sub_of_le hn]
  · have hbad (b : Fin m → Bool) : ¬(b r=true ∧ ∀i,b (S i)=false) := by
      obtain ⟨i,hi⟩ := not_not.mp hr
      rintro ⟨hroot,hsource⟩
      have hh := hsource i
      rw [hi,hroot] at hh
      contradiction
    simp only [hr,ite_false,hbad,Finset.sum_const_zero,mul_zero]

/-- Exact averaging for every literal fresh source, including dimensions
too small to admit a root and all source labels simultaneously. -/
theorem rootPairFreshSampleWeight_eq_binary_average (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    rootPairFreshSampleWeight τ v r=
      ((2 : ℝ)^(τ.squares+1)/(2 : ℝ)^m)*
        ∑b : Fin m → Bool,splitFreshSampleWeight τ v b r := by
  have he : (2 : ℝ)^m*rootPairFreshSampleWeight τ v r=
      (2 : ℝ)^(τ.squares+1)*∑b : Fin m → Bool,splitFreshSampleWeight τ v b r := by
    rw [rootPairFreshSampleWeight_eq_sourceFresh]
    simp only [sourceFreshSampleWeight]
    rw [Finset.mul_sum]
    calc
      _ = ∑S : Fin τ.squares ↪ Fin m,
          (2 : ℝ)^(τ.squares+1)*∑b : Fin m → Bool,
            if b r=true ∧ ∀i,b (S i)=false then
              ∑C : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v r S C else 0 := by
        apply Finset.sum_congr rfl
        intro S _
        exact binary_mask_sum_fresh_term r S _
      _ = _ := by
        rw [←Finset.mul_sum,Finset.sum_comm]
        rfl
  calc
    _ = ((2 : ℝ)^m*rootPairFreshSampleWeight τ v r)/(2 : ℝ)^m := by
      field_simp
    _ = ((2 : ℝ)^(τ.squares+1)*∑b : Fin m → Bool,splitFreshSampleWeight τ v b r)/
        (2 : ℝ)^m := by rw [he]
    _ = _ := by ring

/-- Signed source coefficients stay inside the same averaging identity.
The explicit degree cost belongs to each original source shape. -/
theorem signedFreshSampleWeight_eq_binary_average (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    (∑τ∈H.support,H τ*rootPairFreshSampleWeight τ v r)=
      ((2 : ℝ)^m)⁻¹*∑b : Fin m → Bool,
        ∑τ∈H.support,(H τ*(2 : ℝ)^(τ.squares+1))*splitFreshSampleWeight τ v b r := by
  simp_rw [rootPairFreshSampleWeight_eq_binary_average]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro τ hτ
  ring

/-- The same exact split for the complete physical matrix sum. Neither
the receiver nor the radial multiplier is replaced by an independent copy. -/
theorem signedFreshReceiver_eq_binary_average (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (R : Fin m → Mat d) :
    (∑r : Fin m,(w r*(∑τ∈H.support,H τ*rootPairFreshSampleWeight τ v r)) • R r)=
      ((2 : ℝ)^m)⁻¹ • ∑b : Fin m → Bool,∑r : Fin m,
        (w r*(∑τ∈H.support,(H τ*(2 : ℝ)^(τ.squares+1))*
          splitFreshSampleWeight τ v b r)) • R r := by
  simp_rw [signedFreshSampleWeight_eq_binary_average]
  let C : (Fin m → Bool) → Fin m → ℝ := fun b r=>
    ∑τ∈H.support,(H τ*(2 : ℝ)^(τ.squares+1))*splitFreshSampleWeight τ v b r
  change (∑r : Fin m,(w r*(((2 : ℝ)^m)⁻¹*∑b : Fin m → Bool,C b r)) • R r)=
    ((2 : ℝ)^m)⁻¹ • ∑b : Fin m → Bool,∑r : Fin m,(w r*C b r) • R r
  simp only [Finset.smul_sum,Finset.mul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ring

end EllipsoidFitting.Graph.RadialRowDecoupling

end

/-! ## `split_coefficient` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RadialRowDecoupling
open ProperRecursion VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
  MPInsertion.GaussianIBP CompressedLiftGram RadialGaussianStein
variable {d m : ℕ}

/-- All original Hermite factors use the passive source labels, so changing
any number of active rows leaves this literal source labeling unchanged. -/
theorem source_labelingWeight_scale_passive_labels (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (hS : ∀i,a (S i)=1) :
    τ.toShape.labelingWeight (scaleSampleRows v a) S C=τ.toShape.labelingWeight v S C := by
  unfold BipartiteShape.labelingWeight
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  have he : scaleSampleRows v a (S i) (C j)=v (S i) (C j) := by
    simp only [scaleSampleRows,hS i,one_mul]
  exact congrArg (fun x=>(sampleHermite d (τ.toShape.index i j)).eval x) he

theorem sourceColumnScalar_scale_passive_labels (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m → ℝ) (r : Fin m)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (hS : ∀i,a (S i)=1) :
    sourceColumnScalar τ (scaleSampleRows v a) r S C=
      (a r)^2*sourceColumnScalar τ v r S C := by
  unfold sourceColumnScalar
  rw [source_labelingWeight_scale_passive_labels τ v a S C hS]
  simp only [scaleSampleRows]
  ring

theorem splitFreshSampleWeight_eq_zero_of_passive (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) (hr : b r=false) :
    splitFreshSampleWeight τ v b r=0 := by
  simp [splitFreshSampleWeight,hr]

/-- The complete split source is homogeneous of degree two in its active
root and degree zero in every other active row, jointly. -/
theorem splitFreshSampleWeight_scale_active_rows (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (a : Fin m → ℝ)
    (ha : ∀s,b s=false → a s=1) (r : Fin m) :
    splitFreshSampleWeight τ (scaleSampleRows v a) b r=
      (a r)^2*splitFreshSampleWeight τ v b r := by
  simp only [splitFreshSampleWeight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : b r=true ∧ ∀i,b (S i)=false
  · simp only [ite_eq_left hS,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun C _=>
      sourceColumnScalar_scale_passive_labels τ v a r S C (fun i=>ha (S i) (hS.2 i)))
  · simp only [ite_eq_right hS,mul_zero]

/-- Signed, degree-reweighted literal source coefficient paired with the
same-sample inverse receiver. -/
noncomputable def splitFreshInverseRootCoefficient (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) : Mat d :=
  (∑τ∈H.support,(H τ*(2 : ℝ)^(τ.squares+1))*splitFreshSampleWeight τ v b r) •
    inverseCoordinateReceiver v r

theorem splitFreshInverseRootCoefficient_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) :
    (splitFreshInverseRootCoefficient H v b r).IsSymm := by
  have hR : (inverseCoordinateReceiver v r).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [inverseCoordinateReceiver,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hij : i=j <;>
      simp [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply,
        hij,eq_comm,mul_comm]
  exact hR.smul _

theorem splitFreshInverseRootCoefficient_eq_zero_of_passive (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) (hr : b r=false) :
    splitFreshInverseRootCoefficient H v b r=0 := by
  simp only [splitFreshInverseRootCoefficient,
    splitFreshSampleWeight_eq_zero_of_passive _ v b r hr,mul_zero,Finset.sum_const_zero,zero_smul]

/-- Every active coefficient is invariant under simultaneous nonzero
scalings of all active rows. The passive sample is held fixed. -/
theorem splitFreshInverseRootCoefficient_scale_active_rows (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (a : Fin m → ℝ)
    (ha : ∀s,a s≠0) (hpassive : ∀s,b s=false → a s=1) (r : Fin m) :
    splitFreshInverseRootCoefficient H (scaleSampleRows v a) b r=
      splitFreshInverseRootCoefficient H v b r := by
  unfold splitFreshInverseRootCoefficient
  simp only [splitFreshSampleWeight_scale_active_rows _ v b a hpassive,
    inverseCoordinateReceiver_scaleSampleRows v a ha r,smul_smul]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  field_simp [ha r]

/-- Normalize exactly the active rows; the entire passive sample remains
available to the coefficient. The zero-radius convention is total. -/
noncomputable def activeUnitSample (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) :
    Fin m → Fin d → ℝ :=
  fun r=>if b r=true then (Real.sqrt (sqRadius (v r)))⁻¹ • v r else v r

theorem activeUnitSample_eq_scaleSampleRows (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) :
    activeUnitSample v b=scaleSampleRows v
      (fun r=>if b r=true then (Real.sqrt (sqRadius (v r)))⁻¹ else 1) := by
  funext r i
  by_cases hr : b r=true <;> simp [activeUnitSample,scaleSampleRows,hr]

theorem activeUnitSample_passive (v : Fin m → Fin d → ℝ) (b : Fin m → Bool)
    (r : Fin m) (hr : b r=false) : activeUnitSample v b r=v r := by
  simp [activeUnitSample,hr]

theorem activeUnitSample_sqRadius (v : Fin m → Fin d → ℝ) (b : Fin m → Bool)
    (r : Fin m) (hr : b r=true) (hpos : 0< sqRadius (v r)) :
    sqRadius (activeUnitSample v b r)=1 := by
  simp only [activeUnitSample,hr,ite_true,sqRadius,Pi.smul_apply,smul_eq_mul,mul_pow,
    ←Finset.mul_sum]
  change (Real.sqrt (sqRadius (v r)))⁻¹^2*sqRadius (v r)=1
  rw [inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']

theorem sqRadius_eq_zero_iff (x : Fin d → ℝ) : sqRadius x=0 ↔ x=0 := by
  rw [sqRadius_eq_dot,dotProduct_self_eq_zero]

/-- A nonzero simultaneous scaling realizes active normalization even at zero
rows: there the scale is one, and both the original and normalized row vanish. -/
theorem activeUnitSample_eq_nondegenerate_scaling (v : Fin m → Fin d → ℝ)
    (b : Fin m → Bool) :
    ∃a : Fin m → ℝ, (∀s,a s≠0) ∧ (∀s,b s=false → a s=1) ∧
      activeUnitSample v b=scaleSampleRows v a := by
  let a : Fin m → ℝ := fun s=>
    if b s=true ∧ Real.sqrt (sqRadius (v s))≠0 then (Real.sqrt (sqRadius (v s)))⁻¹ else 1
  refine ⟨a,?_,?_,?_⟩
  · intro s
    dsimp [a]
    split_ifs with hs
    · exact inv_ne_zero hs.2
    · norm_num
  · intro s hs
    simp [a,hs]
  · funext s i
    by_cases hb : b s=true
    · by_cases hs : Real.sqrt (sqRadius (v s))=0
      · have hq0 : sqRadius (v s)=0 := by
          have he := Real.sq_sqrt (show 0 ≤ sqRadius (v s) from
            Finset.sum_nonneg (fun j _=>sq_nonneg (v s j)))
          simpa only [hs,zero_pow (by decide : 2≠0),eq_comm] using he
        have hv0 : v s=0 := (sqRadius_eq_zero_iff _).mp hq0
        simp [activeUnitSample,scaleSampleRows,a,hb,hv0]
      · simp [activeUnitSample,scaleSampleRows,a,hb,hs]
    · simp [activeUnitSample,scaleSampleRows,a,hb]

/-- Global measurable factorization through all active directions and the
passive sample. No nonzero-row event or almost-everywhere qualification is needed. -/
theorem splitFreshInverseRootCoefficient_eq_activeUnitSample (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (b : Fin m → Bool) (r : Fin m) :
    splitFreshInverseRootCoefficient H v b r=
      splitFreshInverseRootCoefficient H (activeUnitSample v b) b r := by
  obtain ⟨a,ha,hpassive,he⟩ := activeUnitSample_eq_nondegenerate_scaling v b
  rw [he,splitFreshInverseRootCoefficient_scale_active_rows H v b a ha hpassive r]

end EllipsoidFitting.Graph.RadialRowDecoupling

end

/-! ## `split_coefficient_measurable` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RadialRowDecoupling
open ProperRecursion VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
  MPInsertion.GaussianIBP CompressedLiftGram RadialGaussianStein
variable {d m : ℕ}

theorem splitFreshSampleWeight_isPolyFn (τ : FramedShape)
    (b : Fin m → Bool) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>splitFreshSampleWeight τ v b r) := by
  unfold splitFreshSampleWeight
  apply IsPolyFn.sum
  intro S _
  by_cases hS : b r=true ∧ ∀i,b (S i)=false
  · simp only [ite_eq_left hS]
    exact IsPolyFn.sum _ (fun C _=>sourceColumnScalar_isPolyFn τ r S C)
  · simp only [ite_eq_right hS]
    exact IsPolyFn.const 0

theorem continuous_split_offdiagGram :
    Continuous (offdiagGram : (Fin m → Fin d → ℝ) → Mat m) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [offdiagGram_apply]
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro c _
  split_ifs <;> fun_prop

/-- Measurability of the actual total inverse includes singular Gram matrices;
no spectral gate is needed for the coefficient's measurable factorization. -/
theorem measurable_split_offdiagGram_inv_entry (i j : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>(offdiagGram v)⁻¹ i j) := by
  have hc := continuous_split_offdiagGram (d:=d) (m:=m)
  simpa only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul] using
    hc.matrix_det.measurable.fun_inv.fun_mul
      (hc.matrix_adjugate.measurable.eval_matrix (i:=i) (j:=j))

theorem measurable_split_inverseCoordinateReceiver (r : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>inverseCoordinateReceiver v r) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [inverseCoordinateReceiver,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.measurable_sum
  intro s _
  apply (measurable_split_offdiagGram_inv_entry s r).mul
  have hF : Continuous (fun v : Fin m → Fin d → ℝ=>offdiagFeature v s i j) := by
    simp only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,vecMulVec_apply]
    split_ifs <;> fun_prop
  exact hF.measurable

theorem measurable_splitFreshInverseRootCoefficient (H : FramedCombination)
    (b : Fin m → Bool) (r : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>splitFreshInverseRootCoefficient H v b r) := by
  have hscalar : Measurable (fun v : Fin m → Fin d → ℝ=>
      ∑τ∈H.support,(H τ*(2 : ℝ)^(τ.squares+1))*splitFreshSampleWeight τ v b r) := by
    apply Finset.measurable_sum
    intro τ _
    exact measurable_const.mul (splitFreshSampleWeight_isPolyFn τ b r).continuous.measurable
  exact hscalar.smul (measurable_split_inverseCoordinateReceiver r)

theorem measurable_activeUnitSample (b : Fin m → Bool) :
    Measurable (fun v : Fin m → Fin d → ℝ=>activeUnitSample v b) := by
  apply measurable_pi_iff.mpr
  intro r
  by_cases hr : b r=true
  · simp only [activeUnitSample,hr,ite_true]
    exact ((Real.continuous_sqrt.comp
      (continuous_sqRadius.comp (continuous_apply r))).measurable.inv).smul (measurable_pi_apply r)
  · simp only [activeUnitSample,ite_eq_right hr]
    exact measurable_pi_apply r

theorem measurable_normalized_splitFreshInverseRootCoefficient (H : FramedCombination)
    (b : Fin m → Bool) (r : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ=>
      splitFreshInverseRootCoefficient H (activeUnitSample v b) b r) :=
  (measurable_splitFreshInverseRootCoefficient H b r).comp (measurable_activeUnitSample b)

end EllipsoidFitting.Graph.RadialRowDecoupling

end
