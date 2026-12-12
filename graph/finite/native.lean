import graph.offdiag.schur.stationary.source
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.PowerSeries.Basic
import graph.finite.gap_interleaving
import graph.mp.series_coefficient_support

/-!
# Native

This module collects the following parts, each in its own section:

- `forest_transform`: Finite coordinate forest transforms commute. This is a finite signed sum identity, with no absolute values or auxiliary-length envelope.
- `forest_box`: The genuine coordinate forest operator is the restriction of its lower triangular coefficient matrix to any finite length box. Terms above the selected length vanish by their actual power-series order
- `forest_full_expansion`: Pointwise full finite expansion of the genuine coordinate forest. The signed adjoint is tested against a literal coordinate delta at the original length vector. Thus every copy is expanded without int
- `polynomial_adjoint`: Exact ordinary polynomial response of the full coordinate forest. Every copy length is summed with its original polynomial signs before the independent-gap coefficient response is formed.
-/

/-! ## `forest_transform` -/

section

/-! Finite coordinate forest transforms commute. This is a finite signed
sum identity, with no absolute values or auxiliary-length envelope. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
variable {I : Type}

 theorem setLength_comm (l : I → ℕ) (b c : I) (hbc : b≠c) (n t : ℕ) :
    setLength (setLength l b n) c t=setLength (setLength l c t) b n:=by
  funext a
  by_cases hab : a=b
  · subst a;simp [setLength,hbc]
  · by_cases hac : a=c
    · subst a;simp [setLength,hab]
    · simp [setLength,hab,hac]

noncomputable def nativeForestTransform (T : PowerSeries ℝ) (b : I)
    (F : (I → ℕ) → ℝ) (l : I → ℕ) : ℝ:=
  ∑q ∈ Finset.range (l b+1),F (setLength l b q)*PowerSeries.coeff (l b-q) (T^(q+1))

/-- Transforms on different copies commute, even with different kernels. -/
 theorem nativeForestTransform_mixed_comm (A B : PowerSeries ℝ) (b c : I) (hbc : b≠c)
    (F : (I → ℕ) → ℝ) (l : I → ℕ) :
    nativeForestTransform A b (nativeForestTransform B c F) l=
      nativeForestTransform B c (nativeForestTransform A b F) l:=by
  unfold nativeForestTransform
  simp only [setLength_other _ b c _ hbc.symm,setLength_other _ c b _ hbc]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro t _
  rw [setLength_comm l b c hbc]
  ring

noncomputable def nativeForestIterate (T : PowerSeries ℝ) : List I → ((I → ℕ) → ℝ) → ((I → ℕ) → ℝ)
  | [],F=>F
  | b::bs,F=>nativeForestTransform T b (nativeForestIterate T bs F)

 theorem nativeForestIterate_append (T : PowerSeries ℝ) (bs cs : List I) (F : (I → ℕ) → ℝ) :
    nativeForestIterate T (bs++cs) F=nativeForestIterate T bs (nativeForestIterate T cs F):=by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp only [List.cons_append,nativeForestIterate,ih]

 theorem nativeForestIterate_perm (T : PowerSeries ℝ) {bs cs : List I} (h : bs.Perm cs)
    (F : (I → ℕ) → ℝ) (hn : bs.Nodup) :
    nativeForestIterate T bs F=nativeForestIterate T cs F:=by
  induction h with
  | nil=>rfl
  | cons b h ih=>
    have ht:=List.nodup_cons.mp hn
    simp only [nativeForestIterate,ih ht.2]
  | swap b c bs=>
    have hbc : b≠c:=by
      have hb:=(List.nodup_cons.mp hn).1
      intro he;subst c;exact hb (by simp)
    funext l
    exact nativeForestTransform_mixed_comm T T c b hbc.symm (nativeForestIterate T bs F) l
  | trans h₁ h₂ ih₁ ih₂=>exact (ih₁ hn).trans (ih₂ (h₁.nodup_iff.mp hn))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `forest_box` -/

section

/-! The genuine coordinate forest operator is the restriction of its
lower triangular coefficient matrix to any finite length box. Terms
above the selected length vanish by their actual power-series order. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open FiniteCoordinateAdjoint
variable {I : Type} [Fintype I]

omit [Fintype I] in
noncomputable def nativeBoxKernel (T : PowerSeries ℝ) (D : I → ℕ) (b : I)
    (n q : Fin (D b+1)) : ℝ:=
  PowerSeries.coeff n.val (PowerSeries.X^q.val*T^(q.val+1))

 omit [Fintype I] in
 theorem nativeBox_update_values (D : I → ℕ) (x : (i : I) → Fin (D i+1))
    (b : I) (q : Fin (D b+1)) :
    (fun i=>(Function.update x b q i).val)=setLength (fun i=>(x i).val) b q.val:=by
  classical
  funext i
  by_cases hi : i=b
  · subst i;simp [setLength]
  · simp [setLength,hi]

 omit [Fintype I] in
 theorem coordinateTransform_eq_nativeForestTransform (T : PowerSeries ℝ) (D : I → ℕ)
    (b : I) (F : (I → ℕ) → ℝ) (x : (i : I) → Fin (D i+1)) :
    coordinateTransform b (nativeBoxKernel T D b) (fun y=>F (fun i=>(y i).val)) x=
      nativeForestTransform T b F (fun i=>(x i).val):=by
  classical
  calc
    _=∑q : Fin (D b+1),F (setLength (fun i=>(x i).val) b q.val)*
        PowerSeries.coeff (x b).val (PowerSeries.X^q.val*T^(q.val+1)):=by
      unfold coordinateTransform nativeBoxKernel
      apply Finset.sum_congr rfl
      intro q _
      change F (fun i=>(Function.update x b q i).val)*_= _
      rw [nativeBox_update_values]
    _=∑q∈Finset.range (D b+1),F (setLength (fun i=>(x i).val) b q)*
        PowerSeries.coeff (x b).val (PowerSeries.X^q*T^(q+1)):=
      Fin.sum_univ_eq_sum_range (fun q : ℕ=>F (setLength (fun i=>(x i).val) b q)*
        PowerSeries.coeff (x b).val (PowerSeries.X^q*T^(q+1))) (D b+1)
    _=∑q∈Finset.range ((x b).val+1),F (setLength (fun i=>(x i).val) b q)*
        PowerSeries.coeff (x b).val (PowerSeries.X^q*T^(q+1)):=by
      symm
      apply Finset.sum_subset (Finset.range_mono (by have hx:=(x b).isLt;omega))
      intro q _ hq
      have hq' : ¬q≤(x b).val:=by
        have hh : ¬q<(x b).val+1:=fun hh=>hq (Finset.mem_range.mpr hh)
        omega
      rw [PowerSeries.coeff_X_pow_mul',ite_eq_right hq',mul_zero]
    _=nativeForestTransform T b F (fun i=>(x i).val):=by
      unfold nativeForestTransform
      apply Finset.sum_congr rfl
      intro q hq
      have hq' : q≤(x b).val:=by have hh:=Finset.mem_range.mp hq;omega
      rw [PowerSeries.coeff_X_pow_mul',ite_eq_left hq']

 omit [Fintype I] in
 theorem coordinateIterate_eq_nativeForestIterate (T : PowerSeries ℝ) (D : I → ℕ)
    (bs : List I) (F : (I → ℕ) → ℝ) (x : (i : I) → Fin (D i+1)) :
    coordinateIterate (nativeBoxKernel T D) bs (fun y=>F (fun i=>(y i).val)) x=
      nativeForestIterate T bs F (fun i=>(x i).val):=by
  classical
  induction bs generalizing x with
  | nil=>rfl
  | cons b bs ih=>
    change coordinateTransform b (nativeBoxKernel T D b)
      (coordinateIterate (nativeBoxKernel T D) bs (fun y=>F (fun i=>(y i).val))) x=_
    have he : coordinateIterate (nativeBoxKernel T D) bs (fun y=>F (fun i=>(y i).val))=
        fun y=>nativeForestIterate T bs F (fun i=>(y i).val):=funext ih
    rw [he,coordinateTransform_eq_nativeForestTransform]
    rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `forest_full_expansion` -/

section

/-! Pointwise full finite expansion of the genuine coordinate forest.
The signed adjoint is tested against a literal coordinate delta at the
original length vector. Thus every copy is expanded without introducing
an extra length envelope or an unproved Fubini rule. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteCoordinateAdjoint
variable {I : Type} [Fintype I] {A : I→ Type} [∀i,Fintype (A i)]

theorem coordinateIterate_full_expansion (K : (i : I)→ A i→ A i→ℝ)
    (bs : List I) (hn : bs.Nodup) (hall : bs.toFinset=Finset.univ)
    (F : ((i : I)→ A i)→ℝ) (x₀ : (i : I)→ A i) :
    coordinateIterate K bs F x₀=∑q : (i : I)→ A i,F q*∏i,K i (x₀ i) (q i):=by
  let w : (i : I)→ A i→ℝ:=fun i a=>if a=x₀ i then 1 else 0
  have hd (x : (i : I)→ A i) (hx : x≠x₀) : (∏i,w i (x i))=0:=by
    have hi : ∃i,x i≠x₀ i:=by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i,hi⟩:=hi
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi
  have he:=coordinateIterate_adjoint_full K bs hn hall w F
  have hleft : (∑x : (i : I)→ A i,(∏i,w i (x i))*coordinateIterate K bs F x)=
      coordinateIterate K bs F x₀:=by
    rw [Finset.sum_eq_single x₀]
    · simp only [w,ite_true,Finset.prod_const_one,one_mul]
    · intro x _ hx
      rw [hd x hx,zero_mul]
    · intro hx
      exact False.elim (hx (Finset.mem_univ x₀))
  rw [hleft] at he
  calc
    _=∑q : (i : I)→ A i,(∏i,∑a : A i,w i a*K i a (q i))*F q:=he
    _=_:=by
      apply Finset.sum_congr rfl
      intro q _
      have hsum (i : I) : (∑a : A i,w i a*K i a (q i))=K i (x₀ i) (q i):=by
        simp only [w,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      simp_rw [hsum]
      ring
end EllipsoidFitting.Graph.FiniteCoordinateAdjoint
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open FiniteCoordinateAdjoint
variable {I : Type} [Fintype I]

theorem nativeForestIterate_full_expansion (T : PowerSeries ℝ) (bs : List I)
    (hn : bs.Nodup) (hall : bs.toFinset=Finset.univ) (F : (I→ℕ)→ℝ) (l : I→ℕ) :
    nativeForestIterate T bs F l=
      ∑q : (i : I)→ Fin (l i+1),F (fun i=>(q i).val)*
        ∏i,PowerSeries.coeff (l i-(q i).val) (T^((q i).val+1)):=by
  let x₀ : (i : I)→ Fin (l i+1):=fun i=>⟨l i,by omega⟩
  have he:=coordinateIterate_full_expansion (nativeBoxKernel T l) bs hn hall
    (fun x=>F (fun i=>(x i).val)) x₀
  rw [coordinateIterate_eq_nativeForestIterate] at he
  change nativeForestIterate T bs F l=_ at he
  rw [he]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change PowerSeries.coeff (l i) (PowerSeries.X^(q i).val*T^((q i).val+1))=_
  rw [PowerSeries.coeff_X_pow_mul',ite_eq_left (by have h:=(q i).isLt;omega)]
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `polynomial_adjoint` -/

section

/-! Exact ordinary polynomial response of the full coordinate forest.
Every copy length is summed with its original polynomial signs before
the independent-gap coefficient response is formed. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open FiniteCoordinateAdjoint MPInverse
variable {I : Type} [Fintype I]

 omit [Fintype I] in
 theorem nativeBoxKernel_polynomial_sum (T : PowerSeries ℝ) (p : I → ℝ[X])
    (b : I) (q : Fin ((p b).natDegree+1)) :
    (∑n : Fin ((p b).natDegree+1),(p b).coeff n.val*
      nativeBoxKernel T (fun i=>(p i).natDegree) b n q)=
        mpSeriesCoefficientFunctional (p b) (PowerSeries.X^q.val*T^(q.val+1)):=by
  unfold nativeBoxKernel mpSeriesCoefficientFunctional
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ=>(p b).coeff n*
    PowerSeries.coeff n (PowerSeries.X^q.val*T^(q.val+1))) ((p b).natDegree+1)

 theorem nativeForest_signed_polynomial_adjoint (T : PowerSeries ℝ) (bs : List I)
    (hn : bs.Nodup) (hall : bs.toFinset=Finset.univ) (p : I → ℝ[X])
    (F : (I → ℕ) → ℝ) :
    (∑l : (i : I) → Fin ((p i).natDegree+1),(∏i : I,(p i).coeff (l i).val)*
      nativeForestIterate T bs F (fun i=>(l i).val))=
      ∑q : (i : I) → Fin ((p i).natDegree+1),F (fun i=>(q i).val)*
        ∏i : I,mpSeriesCoefficientFunctional (p i)
          (PowerSeries.X^(q i).val*T^((q i).val+1)):=by
  classical
  calc
    _=∑l : (i : I) → Fin ((p i).natDegree+1),(∏i : I,(p i).coeff (l i).val)*
        coordinateIterate (nativeBoxKernel T (fun i=>(p i).natDegree)) bs
          (fun y=>F (fun i=>(y i).val)) l:=by
      apply Finset.sum_congr rfl
      intro l _
      rw [coordinateIterate_eq_nativeForestIterate]
    _=∑q : (i : I) → Fin ((p i).natDegree+1),
        (∏i : I,∑n : Fin ((p i).natDegree+1),(p i).coeff n.val*
          nativeBoxKernel T (fun i=>(p i).natDegree) i n (q i))*F (fun i=>(q i).val):=
      coordinateIterate_adjoint_full (I:=I) (A:=fun i=>Fin ((p i).natDegree+1))
        (nativeBoxKernel T (fun i=>(p i).natDegree)) bs hn hall
          (fun i n=>(p i).coeff n.val) (fun q=>F (fun i=>(q i).val))
    _=_:=by
      apply Finset.sum_congr rfl
      intro q _
      simp_rw [nativeBoxKernel_polynomial_sum]
      ring

 theorem nativeForest_signed_polynomial_adjoint_canonical (T : PowerSeries ℝ)
    (p : I → ℝ[X]) (F : (I → ℕ) → ℝ) :
    (∑l : (i : I) → Fin ((p i).natDegree+1),(∏i : I,(p i).coeff (l i).val)*
      nativeForestIterate T (Finset.univ : Finset I).toList F (fun i=>(l i).val))=
      ∑q : (i : I) → Fin ((p i).natDegree+1),F (fun i=>(q i).val)*
        ∏i : I,mpSeriesCoefficientFunctional (p i)
          (PowerSeries.X^(q i).val*T^((q i).val+1)):=
  nativeForest_signed_polynomial_adjoint T _ (Finset.nodup_toList _) (Finset.toList_toFinset _) p F

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
