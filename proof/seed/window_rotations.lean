import proof.common
import graph.projected.identity
import graph.gaussian.centered_quadratic_moment
import graph.trace.free
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite coordinate rotations and trace-free Gram windows

Coordinate-plane rotations give an exact contraction of diagonal energy.
Iterating their finite average produces one sample-independent ensemble
that controls every traceless symmetric matrix. The trace-free feature
identity then converts a bad full-Gram window into enough rotated bad
off-diagonal windows. Gaussian rotation invariance pays the transfer once,
independently of the size of the ensemble.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.SeedWindowRotations
open ProjectedIdentityRotation

noncomputable def planeCoefficient : ℝ := Real.sqrt (1/2 : ℝ)

private theorem planeCoefficient_sq : planeCoefficient^2=1/2 := by
  exact Real.sq_sqrt (by norm_num)

noncomputable def planeMatrix {d : ℕ} (a b : Fin d) : Mat d :=
  fun i => if i=a then planeCoefficient • Pi.single a 1+planeCoefficient • Pi.single b 1
    else if i=b then (-planeCoefficient) • Pi.single a 1+planeCoefficient • Pi.single b 1
    else Pi.single i 1

private theorem planeMatrix_mul_transpose {d : ℕ} (a b : Fin d) (hab : a≠b) :
    planeMatrix a b*(planeMatrix a b)ᵀ=1 := by
  ext i j
  change planeMatrix a b i ⬝ᵥ planeMatrix a b j=(if i=j then 1 else 0)
  have hc:=planeCoefficient_sq
  by_cases hia : i=a
  · subst i
    by_cases hja : j=a
    · subst j
      simp [planeMatrix,hab,Ne.symm hab,dotProduct,Finset.sum_add_distrib,Pi.single_apply,
        mul_add,add_mul]
      nlinarith
    · by_cases hjb : j=b
      · subst j
        simp [planeMatrix,hab,Ne.symm hab,dotProduct,Finset.sum_add_distrib,Pi.single_apply,
          mul_add,add_mul]
      · simp [planeMatrix,hja,hjb,Ne.symm hja,dotProduct,
          Pi.single_apply,Pi.add_apply,Pi.smul_apply]
  · by_cases hib : i=b
    · subst i
      by_cases hja : j=a
      · subst j
        simp [planeMatrix,hab,Ne.symm hab,dotProduct,Finset.sum_add_distrib,Pi.single_apply,
          mul_add,add_mul]
      · by_cases hjb : j=b
        · subst j
          simp [planeMatrix,hab,Ne.symm hab,dotProduct,Finset.sum_add_distrib,Pi.single_apply,
            mul_add,add_mul]
          nlinarith
        · simp [planeMatrix,hja,hjb,Ne.symm hab,Ne.symm hjb,dotProduct,
            Pi.single_apply,Pi.add_apply,Pi.smul_apply]
    · by_cases hja : j=a
      · subst j
        simp [planeMatrix,hia,hib,Ne.symm hia,Ne.symm hib,dotProduct,
          Pi.single_apply,Pi.add_apply,Pi.smul_apply,mul_add,Finset.sum_add_distrib]
      · by_cases hjb : j=b
        · subst j
          simp [planeMatrix,hia,hib,Ne.symm hab,Ne.symm hia,Ne.symm hib,dotProduct,
            Pi.single_apply,Pi.add_apply,Pi.smul_apply,mul_add,Finset.sum_add_distrib]
        · simp [planeMatrix,hia,hib,hja,hjb,dotProduct,Pi.single_apply,eq_comm]

noncomputable def planeRotation {d : ℕ} (a b : Fin d) (hab : a≠b) : Rotation d :=
  ⟨planeMatrix a b,(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr
    (planeMatrix_mul_transpose a b hab)⟩

noncomputable def diagonalEnergy {d : ℕ} (F : Mat d) : ℝ := ∑i,F i i^2

private theorem conjugate_diagonal_eq {d : ℕ} (U : Rotation d) (F : Mat d) (i : Fin d) :
    conjugate U F i i=(U : Mat d) i ⬝ᵥ (F*ᵥ(U : Mat d) i) := by
  rw [dotProduct_mulVec]
  rfl

private theorem planeRotation_diagonal_a {d : ℕ} (a b : Fin d) (hab : a≠b)
    (F : Mat d) (hF : F.IsSymm) :
    conjugate (planeRotation a b hab) F a a=(F a a+F b b)/2+F a b := by
  rw [conjugate_diagonal_eq]
  change planeMatrix a b a ⬝ᵥ (F*ᵥplaneMatrix a b a)=_
  simp only [planeMatrix,ite_true,Matrix.mulVec_add,Matrix.mulVec_smul,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  simp only [dotProduct,Matrix.mulVec,Pi.single_apply,mul_ite,ite_mul,mul_zero,
    zero_mul,mul_one,one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hF.apply a b]
  calc
    _=planeCoefficient^2*(F a a+2*F a b+F b b) := by ring
    _=_ := by rw [planeCoefficient_sq];ring

private theorem planeRotation_diagonal_b {d : ℕ} (a b : Fin d) (hab : a≠b)
    (F : Mat d) (hF : F.IsSymm) :
    conjugate (planeRotation a b hab) F b b=(F a a+F b b)/2-F a b := by
  rw [conjugate_diagonal_eq]
  change planeMatrix a b b ⬝ᵥ (F*ᵥplaneMatrix a b b)=_
  simp only [planeMatrix,ite_eq_right (Ne.symm hab),ite_true,Matrix.mulVec_add,Matrix.mulVec_smul,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  simp only [dotProduct,Matrix.mulVec,Pi.single_apply,mul_ite,ite_mul,mul_zero,
    zero_mul,mul_one,one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hF.apply a b]
  calc
    _=planeCoefficient^2*(F a a-2*F a b+F b b) := by ring
    _=_ := by rw [planeCoefficient_sq];ring

private theorem planeRotation_diagonal_other {d : ℕ} (a b : Fin d) (hab : a≠b)
    (F : Mat d) (i : Fin d) (hia : i≠a) (hib : i≠b) :
    conjugate (planeRotation a b hab) F i i=F i i := by
  rw [conjugate_diagonal_eq]
  change planeMatrix a b i ⬝ᵥ (F*ᵥplaneMatrix a b i)=_
  simp [planeMatrix,hia,hib,dotProduct,Matrix.mulVec,Pi.single_apply]

theorem diagonalEnergy_planeRotation {d : ℕ} (a b : Fin d) (hab : a≠b)
    (F : Mat d) (hF : F.IsSymm) :
    diagonalEnergy (conjugate (planeRotation a b hab) F)=
      diagonalEnergy F-(F a a-F b b)^2/2+2*(F a b)^2 := by
  have he (i : Fin d) : (conjugate (planeRotation a b hab) F i i)^2=
      (F i i)^2+
        (if i=a then ((F a a+F b b)/2+F a b)^2-(F a a)^2 else 0)+
        (if i=b then ((F a a+F b b)/2-F a b)^2-(F b b)^2 else 0) := by
    by_cases hia : i=a
    · subst i
      rw [planeRotation_diagonal_a a b hab F hF]
      simp [hab]
    · by_cases hib : i=b
      · subst i
        rw [planeRotation_diagonal_b a b hab F hF]
        simp [Ne.symm hab]
      · rw [planeRotation_diagonal_other a b hab F i hia hib]
        simp [hia,hib]
  unfold diagonalEnergy
  simp_rw [he]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

abbrev PlanePair (d : ℕ) := {p : Fin d × Fin d // p.1≠p.2}

noncomputable def pairRotation {d : ℕ} (p : PlanePair d) : Rotation d :=
  planeRotation p.val.1 p.val.2 p.property

private theorem sum_planePairs {d : ℕ} (f : Fin d → Fin d → ℝ) :
    (∑p : PlanePair d,f p.val.1 p.val.2)=
      ∑a : Fin d,∑b : Fin d,if a≠b then f a b else 0 := by
  calc
    _=∑p : Σa : Fin d,{b : Fin d //a≠b},f p.1 p.2.val := by
      apply Fintype.sum_equiv (Equiv.subtypeProdEquivSigmaSubtype (fun a b : Fin d=>a≠b))
      intro p
      rfl
    _=_ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a _
      symm
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (by intro b;simp) _

theorem card_planePairs (d : ℕ) : Fintype.card (PlanePair d)=d*(d-1) := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a b : Fin d=>a≠b)),
    Fintype.card_sigma]
  have hc (a : Fin d) : Fintype.card {b : Fin d //a≠b}=d-1 := by
    have : Unique {b : Fin d //a=b} :=
      ⟨⟨a,rfl⟩,by intro b;apply Subtype.ext;exact b.property.symm⟩
    simp only [ne_eq,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_unique]
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

private theorem sum_diagonal_sq_difference {d : ℕ} (F : Mat d) :
    (∑a : Fin d,∑b : Fin d,(F a a-F b b)^2)=
      2*(d : ℝ)*diagonalEnergy F-2*F.trace^2 := by
  have hex (a b : Fin d) : (F a a-F b b)^2=(F a a)^2+(F b b)^2-2*F a a*F b b := by ring
  simp_rw [hex]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hcross : (∑a : Fin d,∑b : Fin d,2*F a a*F b b)=2*F.trace^2 := by
    simp only [←Finset.mul_sum]
    rw [←Finset.sum_mul,←Finset.mul_sum]
    change 2*F.trace*F.trace=2*F.trace^2
    ring
  rw [hcross]
  unfold diagonalEnergy
  rw [←Finset.mul_sum]
  ring

private theorem sum_planePairs_difference {d : ℕ} (F : Mat d) :
    (∑p : PlanePair d,(F p.val.1 p.val.1-F p.val.2 p.val.2)^2)=
      2*(d : ℝ)*diagonalEnergy F-2*F.trace^2 := by
  rw [sum_planePairs (fun a b => (F a a-F b b)^2)]
  have he (a b : Fin d) : (if a≠b then (F a a-F b b)^2 else 0)=(F a a-F b b)^2 := by
    by_cases h : a=b <;> simp [h]
  simp_rw [he]
  exact sum_diagonal_sq_difference F

private theorem sum_planePairs_entry_sq {d : ℕ} (F : Mat d) :
    (∑p : PlanePair d,(F p.val.1 p.val.2)^2)=frobInner F F-diagonalEnergy F := by
  rw [sum_planePairs (fun a b => (F a b)^2),frobInner_eq_sum]
  have he (a b : Fin d) : (if a≠b then (F a b)^2 else 0)=
      (F a b)^2-(if b=a then (F a a)^2 else 0) := by
    by_cases h : a=b <;> simp [h,eq_comm]
  simp_rw [he]
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [diagonalEnergy,pow_two]

theorem sum_diagonalEnergy_pairRotation {d : ℕ} (F : Mat d) (hF : F.IsSymm) :
    (∑p : PlanePair d,diagonalEnergy (conjugate (pairRotation p) F))=
      (((Fintype.card (PlanePair d) : ℝ)-(d : ℝ)-2)*diagonalEnergy F)+
        2*frobInner F F+F.trace^2 := by
  have he (p : PlanePair d) := diagonalEnergy_planeRotation p.val.1 p.val.2 p.property F hF
  simp_rw [pairRotation,he]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,
    ←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [sum_planePairs_difference F,sum_planePairs_entry_sq F]
  ring

noncomputable def planeEnergyMean {d : ℕ} (F : Mat d) : ℝ :=
  (Fintype.card (PlanePair d) : ℝ)⁻¹*
    ∑p : PlanePair d,diagonalEnergy (conjugate (pairRotation p) F)

theorem planeEnergyMean_eq {d : ℕ} (hd : 2≤ d) (F : Mat d) (hF : F.IsSymm)
    (htrace : F.trace=0) :
    planeEnergyMean F=(1-((d : ℝ)+2)/((d : ℝ)*((d : ℝ)-1)))*diagonalEnergy F+
      (2/((d : ℝ)*((d : ℝ)-1)))*frobInner F F := by
  have hdR : (2 : ℝ)≤ d := by exact_mod_cast hd
  have hc : (Fintype.card (PlanePair d) : ℝ)=(d : ℝ)*((d : ℝ)-1) := by
    rw [card_planePairs,Nat.cast_mul,Nat.cast_sub (by omega : 1≤ d),Nat.cast_one]
  rw [planeEnergyMean,sum_diagonalEnergy_pairRotation F hF,htrace,hc]
  field_simp [show (d : ℝ)≠0 by linarith,show (d : ℝ)-1≠0 by linarith]
  ring

theorem diagonalEnergy_nonneg {d : ℕ} (F : Mat d) : 0≤ diagonalEnergy F := by
  exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)

end EllipsoidFitting.Graph.RemainingScaffold.SeedWindowRotations

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold
open GramRankOne CompressedLiftGram ProjectedIdentityRotation

variable {d m : ℕ}

noncomputable def traceFreeLinearCombination (v : Fin m → Fin d → ℝ)
    (x : Fin m → ℝ) : Mat d := ∑ i,x i • traceFreeRankOne v i

theorem traceFreeRankOne_isSymm (v : Fin m → Fin d → ℝ) (i : Fin m) :
    (traceFreeRankOne v i).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  simp only [traceFreeRankOne,Matrix.sub_apply,Matrix.vecMulVec_apply,
    Matrix.smul_apply,smul_eq_mul]
  rw [mul_comm (v i a) (v i b),(Matrix.isSymm_one : (1 : Mat d).IsSymm).apply a b]

theorem traceFreeLinearCombination_isSymm (v : Fin m → Fin d → ℝ)
    (x : Fin m → ℝ) : (traceFreeLinearCombination v x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  simp only [traceFreeLinearCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _=>congrArg (fun y : ℝ=>x i*y)
    ((traceFreeRankOne_isSymm v i).apply a b))

theorem traceFreeLinearCombination_trace (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) :
    (traceFreeLinearCombination v x).trace=0 := by
  simp only [traceFreeLinearCombination,Matrix.trace_sum,Matrix.trace_smul,
    trace_traceFreeRankOne hd,smul_zero,Finset.sum_const_zero]

private theorem gramRotation_frob_sum_left {α : Type*} [Fintype α]
    (A : α → Mat d) (B : Mat d) :
    frobInner (∑ i,A i) B=∑ i,frobInner (A i) B := by
  simp only [frobInner,Matrix.transpose_sum,Matrix.sum_mul,Matrix.trace_sum]

private theorem gramRotation_frob_sum_right {α : Type*} [Fintype α]
    (A : Mat d) (B : α → Mat d) :
    frobInner A (∑ i,B i)=∑ i,frobInner A (B i) := by
  simp only [frobInner,Matrix.mul_sum,Matrix.trace_sum]

private theorem gramRotation_frob_smul_right (c : ℝ) (A B : Mat d) :
    frobInner A (c • B)=c*frobInner A B := by
  rw [frobInner_comm,frobInner_smul_left,frobInner_comm B A]

private theorem gramRotation_frob_sum_smul (A : Fin m → Mat d) (x : Fin m → ℝ) :
    frobInner (∑ i,x i • A i) (∑ i,x i • A i)=
      ∑ i,∑ j,x i*(frobInner (A i) (A j)*x j) := by
  rw [gramRotation_frob_sum_left]
  simp_rw [frobInner_smul_left,gramRotation_frob_sum_right,
    gramRotation_frob_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem traceFreeLinearCombination_frob (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) :
    frobInner (traceFreeLinearCombination v x) (traceFreeLinearCombination v x)=
      x ⬝ᵥ (traceFreeGram v *ᵥ x) := by
  rw [traceFreeLinearCombination,gramRotation_frob_sum_smul]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,traceFreeGram_apply_eq_frob hd]

theorem offdiagProjection_traceFreeLinearCombination
    (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) :
    offdiagProjection d (traceFreeLinearCombination v x)=∑ i,x i • offdiagFeature v i := by
  simp only [traceFreeLinearCombination,map_sum,map_smul,offdiagProjection_traceFreeRankOne]

theorem offdiag_traceFreeLinearCombination_frob
    (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) :
    frobInner (offdiagProjection d (traceFreeLinearCombination v x))
      (offdiagProjection d (traceFreeLinearCombination v x))=
      x ⬝ᵥ (offdiagGram v *ᵥ x) := by
  rw [offdiagProjection_traceFreeLinearCombination,gramRotation_frob_sum_smul]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,offdiagGram,Matrix.of_apply]

theorem offdiagGram_quadratic_eq_traceFreeGram_sub_diagonal (hd : d≠0)
    (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ (offdiagGram v *ᵥ x)=x ⬝ᵥ (traceFreeGram v *ᵥ x)-
      ∑ a,(traceFreeLinearCombination v x a a)^2 := by
  have h:=frob_eq_offdiag_add_diagonal (traceFreeLinearCombination v x)
    (traceFreeLinearCombination v x)
  rw [traceFreeLinearCombination_frob hd,offdiag_traceFreeLinearCombination_frob,
    frob_diagonalPart] at h
  simp only [←pow_two] at h
  linarith only [h]

theorem traceFreeRankOne_rotate (U : Rotation d) (v : Fin m → Fin d → ℝ)
    (i : Fin m) :
    traceFreeRankOne (rotateSample U v) i=conjugate U (traceFreeRankOne v i) := by
  simp only [traceFreeRankOne,conjugate_sub,conjugate_smul,conjugate_one]
  change Matrix.vecMulVec (rotatePoint U (v i)) (rotatePoint U (v i))-
    ((rotatePoint U (v i) ⬝ᵥ rotatePoint U (v i))/(d : ℝ)) • (1 : Mat d)=_
  rw [rotatePoint_dotProduct]
  congr 1
  simp only [conjugate,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose,rotatePoint]

theorem traceFreeLinearCombination_rotate (U : Rotation d)
    (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) :
    traceFreeLinearCombination (rotateSample U v) x=
      conjugate U (traceFreeLinearCombination v x) := by
  simp only [traceFreeLinearCombination,traceFreeRankOne_rotate,conjugate,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem traceFreeGram_rotate (hd : d≠0) (U : Rotation d)
    (v : Fin m → Fin d → ℝ) : traceFreeGram (rotateSample U v)=traceFreeGram v := by
  ext i j
  rw [traceFreeGram_apply_eq_frob hd,traceFreeGram_apply_eq_frob hd,
    traceFreeRankOne_rotate,traceFreeRankOne_rotate,frobInner_conjugate]

theorem offdiagGram_rotate_quadratic (hd : d≠0) (U : Rotation d)
    (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ (offdiagGram (rotateSample U v) *ᵥ x)=x ⬝ᵥ (traceFreeGram v *ᵥ x)-
      ∑ a,(conjugate U (traceFreeLinearCombination v x) a a)^2 := by
  rw [offdiagGram_quadratic_eq_traceFreeGram_sub_diagonal hd,
    traceFreeGram_rotate hd,traceFreeLinearCombination_rotate]

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix Filter Topology
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.SeedWindowAveraging
open ProjectedIdentityRotation


noncomputable def walkRotation {d : ℕ} {I : Type*} (step : I → Rotation d) :
    (k : ℕ) → (Fin k → I) → Rotation d
  | 0, _ => 1
  | k+1, w => step (w 0) * walkRotation step k (fun i => w i.succ)

theorem conjugate_mul_rotation {d : ℕ} (U V : Rotation d) (F : Mat d) :
    conjugate (U*V) F = conjugate U (conjugate V F) := by
  change (((U : Mat d)*(V : Mat d))*F*((U : Mat d)*(V : Mat d))ᵀ)=_
  rw [Matrix.transpose_mul]
  unfold conjugate
  noncomm_ring

theorem conjugate_identity {d : ℕ} (F : Mat d) :
    conjugate (1 : Rotation d) F = F := by
  simp [conjugate]

theorem conjugate_isSymm {d : ℕ} (U : Rotation d) {F : Mat d} (hF : F.IsSymm) :
    (conjugate U F).IsSymm := by
  change (conjugate U F)ᵀ = conjugate U F
  rw [conjugate_transpose,hF]

theorem diagonalEnergy_le_frob {d : ℕ} (F : Mat d) :
    SeedWindowRotations.diagonalEnergy F ≤ frobInner F F := by
  rw [frobInner_eq_sum]
  simp only [←pow_two]
  unfold SeedWindowRotations.diagonalEnergy
  apply Finset.sum_le_sum
  intro a _
  exact Finset.single_le_sum (fun b _ => sq_nonneg (F a b)) (Finset.mem_univ a)

private theorem sum_tuple_succ {I : Type*} [Fintype I] {k : ℕ}
    (f : (Fin (k+1) → I) → ℝ) :
    (∑ w, f w) = ∑ i : I, ∑ w : Fin k → I, f (Fin.cons i w) := by
  calc
    _ = ∑ z : I × (Fin k → I), f (Fin.cons z.1 z.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => I))
        (fun z => f (Fin.cons z.1 z.2)) f (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

/-- Repeated finite rotations retain the diagonal contraction and its fixed-point error. -/
theorem walk_diagonalEnergy_sum_le {d : ℕ} {I : Type*} [Fintype I]
    (step : I → Rotation d) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c)
    (hstep : ∀ F : Mat d, F.IsSymm → F.trace=0 →
      (∑ i,SeedWindowRotations.diagonalEnergy (conjugate (step i) F)) =
        (Fintype.card I : ℝ)*(α*SeedWindowRotations.diagonalEnergy F+(1-α)*c*frobInner F F))
    (k : ℕ) (F : Mat d) (hF : F.IsSymm) (ht : F.trace=0) :
    (∑ w : Fin k → I,SeedWindowRotations.diagonalEnergy (conjugate (walkRotation step k w) F)) ≤
      (Fintype.card I : ℝ)^k*(α^k*SeedWindowRotations.diagonalEnergy F+c*frobInner F F) := by
  induction k with
  | zero =>
      simp only [walkRotation,conjugate_identity,pow_zero,one_mul]
      simp only [Fintype.sum_unique]
      exact le_add_of_nonneg_right (mul_nonneg hc (frobInner_self_nonneg F))
  | succ k ih =>
      rw [sum_tuple_succ]
      simp only [walkRotation,Fin.cons_zero,Fin.cons_succ,conjugate_mul_rotation]
      rw [Finset.sum_comm]
      have he : (∑ w : Fin k → I, ∑ i : I,
          SeedWindowRotations.diagonalEnergy (conjugate (step i) (conjugate (walkRotation step k w) F))) =
          (Fintype.card I : ℝ)*α*
            (∑ w : Fin k → I,SeedWindowRotations.diagonalEnergy (conjugate (walkRotation step k w) F))+
          (Fintype.card I : ℝ)^(k+1)*(1-α)*c*frobInner F F := by
        have hs (w : Fin k → I) :
            (∑ i,SeedWindowRotations.diagonalEnergy (conjugate (step i) (conjugate (walkRotation step k w) F))) =
            (Fintype.card I : ℝ)*(α*SeedWindowRotations.diagonalEnergy (conjugate (walkRotation step k w) F)+
              (1-α)*c*frobInner F F) := by
          rw [hstep _ (conjugate_isSymm (walkRotation step k w) hF)
            (by rw [trace_conjugate,ht]),frobInner_conjugate]
        simp only [hs]
        calc
          _ = ∑ w : Fin k → I,
              ((Fintype.card I : ℝ)*α*SeedWindowRotations.diagonalEnergy (conjugate (walkRotation step k w) F)+
                (Fintype.card I : ℝ)*(1-α)*c*frobInner F F) := by
            apply Finset.sum_congr rfl
            intro w _
            ring
          _ = _ := by
            rw [Finset.sum_add_distrib,←Finset.mul_sum]
            simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
              nsmul_eq_mul,Nat.cast_pow]
            rw [pow_succ]
            ring
      rw [he]
      calc
        _ ≤ (Fintype.card I : ℝ)*α*
            ((Fintype.card I : ℝ)^k*(α^k*SeedWindowRotations.diagonalEnergy F+c*frobInner F F))+
            (Fintype.card I : ℝ)^(k+1)*(1-α)*c*frobInner F F :=
          add_le_add (mul_le_mul_of_nonneg_left ih
            (mul_nonneg (Nat.cast_nonneg _) hα)) le_rfl
        _ = _ := by rw [pow_succ,pow_succ];ring

/-- A finite ensemble achieves any fixed diagonal-energy loss above its fixed point. -/
theorem exists_finite_rotation_ensemble {d : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (step : I → Rotation d) {α c δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α<1)
    (hc : 0 ≤ c) (hδ : 0<δ) (hcδ : c≤δ/2)
    (hstep : ∀ F : Mat d, F.IsSymm → F.trace=0 →
      (∑ i,SeedWindowRotations.diagonalEnergy (conjugate (step i) F)) =
        (Fintype.card I : ℝ)*(α*SeedWindowRotations.diagonalEnergy F+(1-α)*c*frobInner F F)) :
    ∃ k : ℕ, ∀ F : Mat d, F.IsSymm → F.trace=0 →
      (∑ w : Fin k → I,SeedWindowRotations.diagonalEnergy (conjugate (walkRotation step k w) F)) ≤
        (Fintype.card (Fin k → I) : ℝ)*δ*frobInner F F := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, α^k≤δ/2 := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).eventually
      (eventually_le_nhds (by linarith : (0 : ℝ)<δ/2))
    exact hh.exists
  refine ⟨k,fun F hF ht => ?_⟩
  have hE := frobInner_self_nonneg F
  have hD := diagonalEnergy_le_frob F
  have hbound := walk_diagonalEnergy_sum_le step hα0 hc hstep k F hF ht
  have hradius : α^k*SeedWindowRotations.diagonalEnergy F+c*frobInner F F ≤ δ*frobInner F F := by
    calc
      _ ≤ (δ/2)*frobInner F F+c*frobInner F F := by
        exact add_le_add (mul_le_mul hk hD (by unfold SeedWindowRotations.diagonalEnergy;positivity)
          (by linarith)) le_rfl
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hcδ) hE]
  apply hbound.trans
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_assoc] using
    mul_le_mul_of_nonneg_left hradius (pow_nonneg (Nat.cast_nonneg _) k)

end EllipsoidFitting.Graph.RemainingScaffold.SeedWindowAveraging

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.SeedWindowRotations
open ProjectedIdentityRotation SeedWindowAveraging

theorem exists_plane_rotation_ensemble {d : ℕ} (hd : 80000≤ d) :
    ∃k : ℕ,∀F : Mat d,F.IsSymm → F.trace=0 →
      (∑w : Fin k → PlanePair d,
        diagonalEnergy (conjugate (walkRotation pairRotation k w) F)) ≤
          (Fintype.card (Fin k → PlanePair d) : ℝ)*(1/20000 : ℝ)*frobInner F F := by
  let p : PlanePair d := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by
    intro h
    have hv:=congrArg Fin.val h
    norm_num at hv⟩
  let : Nonempty (PlanePair d) := ⟨p⟩
  let α : ℝ := 1-((d : ℝ)+2)/((d : ℝ)*((d : ℝ)-1))
  let c : ℝ := 2/((d : ℝ)+2)
  have hdR : (80000 : ℝ)≤ d := by exact_mod_cast hd
  have hden : 0<(d : ℝ)*((d : ℝ)-1) := mul_pos (by linarith) (by linarith)
  have hα0 : 0≤α := by
    have hq : ((d : ℝ)+2)/((d : ℝ)*((d : ℝ)-1))≤1 :=
      (div_le_one hden).mpr (by nlinarith)
    dsimp [α]
    linarith
  have hα1 : α<1 := by
    have hq : 0<((d : ℝ)+2)/((d : ℝ)*((d : ℝ)-1)) := div_pos (by linarith) hden
    dsimp [α]
    linarith
  have hc : 0≤ c := by dsimp [c];positivity
  have hcδ : c≤(1/20000 : ℝ)/2 := by
    dsimp [c]
    apply (div_le_iff₀ (by linarith : 0<(d : ℝ)+2)).mpr
    nlinarith
  have hcard : (Fintype.card (PlanePair d) : ℝ)=(d : ℝ)*((d : ℝ)-1) := by
    rw [card_planePairs,Nat.cast_mul,Nat.cast_sub (by omega : 1≤ d),Nat.cast_one]
  have hstep (F : Mat d) (hF : F.IsSymm) (ht : F.trace=0) :
      (∑i : PlanePair d,diagonalEnergy (conjugate (pairRotation i) F))=
        (Fintype.card (PlanePair d) : ℝ)*
          (α*diagonalEnergy F+(1-α)*c*frobInner F F) := by
    change (∑i : PlanePair d,diagonalEnergy (conjugate (pairRotation i) F))=
      (Fintype.card (PlanePair d) : ℝ)*(α*diagonalEnergy F+(1-α)*c*frobInner F F)
    rw [sum_diagonalEnergy_pairRotation F hF,ht,hcard]
    dsimp only [α,c]
    field_simp [show (d : ℝ)≠0 by linarith,show (d : ℝ)-1≠0 by linarith,
      show (d : ℝ)+2≠0 by linarith]
    ring
  exact exists_finite_rotation_ensemble pairRotation hα0 hα1 hc (by norm_num) hcδ hstep

end EllipsoidFitting.Graph.RemainingScaffold.SeedWindowRotations

open Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold
open ProjectedIdentityRotation

theorem gaussianSample_le_twice_of_finite_rotations
    {d m : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (R : J → Rotation d) (G B : Set (Fin m → Fin d → ℝ))
    (hG : MeasurableSet G)
    (hcount : ∀ v∈B, (Fintype.card J : ℝ)/2≤
      ∑ j : J,if rotateSample (R j) v∈G then (1 : ℝ) else 0) :
    gaussianSample d m B≤2*gaussianSample d m G := by
  let μ:=gaussianSample d m
  let c : ℝ:=2/(Fintype.card J : ℝ)
  let f : (Fin m → Fin d → ℝ) → ℝ:=fun v=>
    c*(∑ j : J,if rotateSample (R j) v∈G then (1 : ℝ) else 0)
  have hcard : (0 : ℝ)< Fintype.card J := by
    exact_mod_cast (Fintype.card_pos : 0< Fintype.card J)
  have hj (j : J) : Integrable
      (fun v : Fin m → Fin d → ℝ=>if rotateSample (R j) v∈G then (1 : ℝ) else 0) μ := by
    have hi : Integrable (G.indicator (fun _ : Fin m → Fin d → ℝ=>(1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hG
    simpa only [Set.indicator_apply,Function.comp_def] using
      (gaussianSample_measurePreserving_rotate (m:=m) (R j)).integrable_comp_of_integrable hi
  have hf : Integrable f μ :=
    (integrable_finsetSum Finset.univ (fun j _=>hj j)).const_mul c
  have hpos : 0≤ᵐ[μ]f := by
    apply Filter.Eventually.of_forall
    intro v
    dsimp [f,c]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> norm_num
  have hlarge : ∀ v∈B,1≤ f v := by
    intro v hv
    have hc:=hcount v hv
    dsimp [f,c]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hcard).mpr
    nlinarith only [hc]
  have hintegral (j : J) :
      (∫ v : Fin m → Fin d → ℝ,
        (if rotateSample (R j) v∈G then (1 : ℝ) else 0) ∂μ)=μ.real G := by
    calc
      _=(∫ v : Fin m → Fin d → ℝ,G.indicator 1 (rotateSample (R j) v) ∂μ) := rfl
      _=(∫ v : Fin m → Fin d → ℝ,G.indicator 1 v ∂μ) :=
        integral_rotateSample (R j) (G.indicator 1)
      _=μ.real G := integral_indicator_one hG
  have hfint : (∫v,f v ∂μ)=2*μ.real G := by
    dsimp only [f]
    rw [integral_const_mul,integral_finsetSum Finset.univ (fun j _=>hj j)]
    simp_rw [hintegral]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp only [c]
    field_simp [hcard.ne']
  calc
    _≤ ENNReal.ofReal (∫v,f v ∂μ) := hf.measure_le_integral hpos hlarge
    _=ENNReal.ofReal (2*μ.real G) := by rw [hfint]
    _=2*μ G := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ)≤2),
        ofReal_measureReal (measure_ne_top _ _)]
      norm_num

theorem isClosedSet_QFBound_of_continuous_entries
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (A : X → Mat n) (hA : ∀ i j,Continuous (fun z=>A z i j))
    (hsymm : ∀ z,(A z).IsSymm) (r : ℝ) :
    IsClosed {z | QFBound (A z) r} := by
  have he : {z | QFBound (A z) r}=
      ⋂ x : Fin n → ℝ,{z : X | |x ⬝ᵥ (A z *ᵥ x)|≤ r*(x ⬝ᵥ x)} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,QFBound,hsymm z,true_and]
  rw [he]
  apply isClosed_iInter
  intro x
  apply isClosed_le _ continuous_const
  apply Continuous.abs
  simp only [dotProduct, mulVec]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.fun_mul (continuous_finsetSum _ fun j _ => (hA i j).fun_mul continuous_const)

theorem measurableSet_not_QFBound_of_continuous_entries
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    (A : X → Mat n) (hA : ∀ i j,Continuous (fun z=>A z i j))
    (hsymm : ∀ z,(A z).IsSymm) (r : ℝ) :
    MeasurableSet {z | ¬QFBound (A z) r} := by
  exact (isClosedSet_QFBound_of_continuous_entries A hA hsymm r).measurableSet.compl

end EllipsoidFitting.Graph.RemainingScaffold

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold
open GramRankOne CompressedLiftGram ProjectedIdentityRotation

private theorem rotation_window_upper_edge_separation {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4) :
    1+γ+2*Real.sqrt γ*(2001/2000 : ℝ)≤
      (1-1/10000 : ℝ)*(1+γ+2*Real.sqrt γ*(1001/1000 : ℝ)) := by
  have hs0:=Real.sqrt_nonneg γ
  have hsq:=Real.sq_sqrt (by linarith : 0≤γ)
  have hslo : (1/2 : ℝ)≤ Real.sqrt γ := by nlinarith only [hγ,hs0,hsq]
  have hshi : Real.sqrt γ≤1 := by nlinarith only [hγ1,hs0,hsq]
  have hU : 1+γ+2*Real.sqrt γ*(1001/1000 : ℝ)≤4 := by
    nlinarith only [hγ1,hshi]
  nlinarith only [hU,hslo]

private theorem rotation_shifted_gram_quadratic {m : ℕ}
    (M : Mat m) (x : Fin m → ℝ) (γ : ℝ) :
    x ⬝ᵥ ((M-(1+γ) • (1 : Mat m))*ᵥ x)=
      x ⬝ᵥ (M*ᵥ x)-(1+γ)*(x ⬝ᵥ x) := by
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul]

theorem traceFreeGram_failure_rotation_count
    {d m : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (R : J → Rotation d)
    (hmean : ∀ F : Mat d,F.IsSymm → F.trace=0 →
      (∑j : J,∑a : Fin d,(conjugate (R j) F a a)^2)≤
        (Fintype.card J : ℝ)*(1/20000 : ℝ)*frobInner F F)
    (hd : d≠0) {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (v : Fin m → Fin d → ℝ)
    (hbad : ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    (Fintype.card J : ℝ)/2≤∑j : J,
      if ¬QFBound (offdiagGram (rotateSample (R j) v)-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(2001/2000 : ℝ)) then (1 : ℝ) else 0 := by
  have hγ0 : 0≤γ := by linarith only [hγ]
  have hsymm : (traceFreeGram v-(1+γ) • (1 : Mat m)).IsSymm :=
    (traceFreeGram_isSymm v).sub ((Matrix.isSymm_one : (1 : Mat m).IsSymm).smul _)
  have hex : ∃ x : Fin m → ℝ,¬
      |x ⬝ᵥ ((traceFreeGram v-(1+γ) • (1 : Mat m))*ᵥ x)|≤
        (2*Real.sqrt γ*(1001/1000 : ℝ))*(x ⬝ᵥ x) := by
    apply not_forall.mp
    intro hh
    exact hbad ⟨hsymm,hh⟩
  obtain ⟨x,hx⟩:=hex
  let t : ℝ:=x ⬝ᵥ x
  let E : ℝ:=x ⬝ᵥ (traceFreeGram v*ᵥ x)
  let D : J → ℝ:=fun j=>∑a : Fin d,
    (conjugate (R j) (traceFreeLinearCombination v x) a a)^2
  let I : J → ℝ:=fun j=>
    if ¬QFBound (offdiagGram (rotateSample (R j) v)-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(2001/2000 : ℝ)) then 1 else 0
  have ht : 0≤ t := by
    dsimp only [t,dotProduct]
    exact Finset.sum_nonneg (fun _ _=>mul_self_nonneg _)
  have hD : ∀ j,0≤ D j := fun j=>Finset.sum_nonneg (fun a _=>sq_nonneg _)
  have hquad (j : J) : x ⬝ᵥ
      ((offdiagGram (rotateSample (R j) v)-(1+γ) • (1 : Mat m))*ᵥ x)=
        E-D j-(1+γ)*t := by
    rw [rotation_shifted_gram_quadratic,offdiagGram_rotate_quadratic hd]
  have hcases : E-(1+γ)*t < -(2*Real.sqrt γ*(1001/1000 : ℝ))*t ∨
      (2*Real.sqrt γ*(1001/1000 : ℝ))*t< E-(1+γ)*t := by
    rw [rotation_shifted_gram_quadratic] at hx
    change ¬ |E-(1+γ)*t|≤(2*Real.sqrt γ*(1001/1000 : ℝ))*t at hx
    rw [abs_le] at hx
    rcases not_and_or.mp hx with hlo|hhi
    · exact Or.inl (by simpa only [neg_mul] using lt_of_not_ge hlo)
    · exact Or.inr (lt_of_not_ge hhi)
  rcases hcases with hlo|hhi
  · have hevery (j : J) : I j=1 := by
      apply ite_eq_left
      intro hg
      have hh:=(abs_le.mp (hg.2 x)).1
      rw [hquad j] at hh
      have hr : (2*Real.sqrt γ*(2001/2000 : ℝ))*t≤
          (2*Real.sqrt γ*(1001/1000 : ℝ))*t := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by norm_num : (2001/2000 : ℝ)≤1001/1000)
            (by positivity)) ht
      linarith only [hh,hlo,hD j,hr]
    change (Fintype.card J : ℝ)/2≤∑j : J,I j
    simp only [hevery,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    have hcard0 : (0 : ℝ)≤ Fintype.card J := Nat.cast_nonneg _
    linarith only [hcard0]
  · have hE : 0< E := by
      have hbase : 0≤(1+γ+2*Real.sqrt γ*(1001/1000 : ℝ))*t := by
        apply mul_nonneg _ ht
        positivity
      nlinarith only [hhi,hbase]
    have hgood (j : J)
        (hg : QFBound (offdiagGram (rotateSample (R j) v)-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(2001/2000 : ℝ))) :
        (1/10000 : ℝ)*E≤ D j := by
      have hh:=(abs_le.mp (hg.2 x)).2
      rw [hquad j] at hh
      have hedge:=mul_le_mul_of_nonneg_right
        (rotation_window_upper_edge_separation hγ hγ1) ht
      have hscaled:=mul_le_mul_of_nonneg_left
        (show (1+γ+2*Real.sqrt γ*(1001/1000 : ℝ))*t≤ E by linarith only [hhi])
        (by norm_num : (0 : ℝ)≤1-1/10000)
      nlinarith only [hh,hedge,hscaled]
    have hpoint (j : J) : (1/10000 : ℝ)*E≤(1/10000 : ℝ)*E*I j+D j := by
      dsimp only [I]
      split_ifs with hh
      · simpa only [mul_zero,zero_add] using hgood j hh
      · linarith only [hD j]
    have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hpoint j)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul] at hsum
    have havg:=hmean (traceFreeLinearCombination v x)
      (traceFreeLinearCombination_isSymm v x) (traceFreeLinearCombination_trace hd v x)
    rw [traceFreeLinearCombination_frob hd] at havg
    change (∑j : J,D j)≤(Fintype.card J : ℝ)*(1/20000 : ℝ)*E at havg
    change (Fintype.card J : ℝ)/2≤∑j : J,I j
    apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0 : ℝ)<1/10000) hE)).mp
    nlinarith only [hsum,havg]

end EllipsoidFitting.Graph.RemainingScaffold
