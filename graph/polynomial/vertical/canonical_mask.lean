import graph.vertical.fresh.split_coefficient_measurable
import graph.wrap

/-!
# Canonical mask

This module collects the following parts, each in its own section:

- `recurrent_split`: Sparse row masks for the fresh radial response
- `canonical_mask`: Decoupling one fresh row and two fresh output columns of a canonical wrap
-/

/-! ## `recurrent_split` -/

section

/-! # Sparse row masks for the fresh radial response

A root is active with probability p. Its n distinct source rows are passive
with probability (1-p)^n. Choosing p at the inverse degree scale gives
linear reweighting of the signed source. -/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RadialRowDecoupling
open ProperRecursion VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening

noncomputable def maskMass {I : Type*} [Fintype I] (p : ℝ) (b : I → Bool) : ℝ :=
  ∏ i, if b i then p else 1-p

theorem maskMass_nonneg {I : Type*} [Fintype I] {p : ℝ} (hp : 0≤ p) (hp' : p≤1)
    (b : I → Bool) : 0 ≤ maskMass p b := by
  apply Finset.prod_nonneg
  intro i _
  split <;> linarith

theorem maskMass_sum {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) :
    ∑b : I → Bool, maskMass p b = 1 := by
  unfold maskMass
  rw [←Fintype.prod_sum (fun (_ : I) (z : Bool) => if z then p else 1-p)]
  simp

private theorem maskMass_fixed {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ)
    (t : Finset I) (g : I → Bool) :
    (∑b : I → Bool, if ∀i∈t, b i=g i then maskMass p b else 0) =
      ∏i∈t, if g i then p else 1-p := by
  let w (z : Bool) : ℝ := if z then p else 1-p
  let a (i : I) (z : Bool) : ℝ := if i∈t → z=g i then w z else 0
  have he (b : I → Bool) : (if ∀i∈t, b i=g i then maskMass p b else 0) =
      ∏i, a i (b i) := by
    by_cases h : ∀i∈t,b i=g i
    · rw [ite_eq_left h]
      unfold maskMass
      apply Finset.prod_congr rfl
      intro i _
      exact (ite_eq_left (h i)).symm
    · push Not at h
      obtain ⟨i,hi,hb⟩ := h
      rw [ite_eq_right (fun H => hb (H i hi))]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (fun H => hb (H hi)))).symm
  simp_rw [he]
  rw [←Fintype.prod_sum]
  have hs (i : I) : (∑z : Bool, a i z) = if i∈t then w (g i) else 1 := by
    by_cases hi : i∈t <;> cases hg : g i <;> simp [a,w,hi,hg]
  simp_rw [hs]
  exact Finset.prod_ite_mem_eq _ _

theorem maskMass_root_source {m n : ℕ} (p : ℝ) (r : Fin m)
    (S : Fin n ↪ Fin m) (hr : r∉Set.range S) :
    (∑b : Fin m → Bool, if b r=true ∧ ∀i,b (S i)=false then maskMass p b else 0)
      = p*(1-p)^n := by
  let t := Finset.univ.map S
  have hrt : r∉t := by simpa [t,Finset.mem_map] using hr
  let g := fun i : Fin m => decide (i=r)
  have he (b : Fin m → Bool) : (b r=true ∧ ∀i,b (S i)=false) ↔
      ∀i∈insert r t,b i=g i := by
    constructor
    · rintro ⟨h1,h2⟩ i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simpa [g] using h1
      obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hi
      simpa [g,show S j≠r from fun h => hr ⟨j,h⟩] using h2 j
    · intro h
      refine ⟨by simpa [g] using h r (Finset.mem_insert_self _ _),fun j => ?_⟩
      simpa [g,show S j≠r from fun he => hr ⟨j,he⟩] using
        h (S j) (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  simp_rw [he]
  trans ∏i∈insert r t, if g i then p else 1-p
  · refine Eq.trans ?_ (maskMass_fixed p (insert r t) g)
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun z : Decidable (∀ i∈insert r t,b i=g i) => @ite ℝ _ z (maskMass p b) 0) (Subsingleton.elim _ _)
  rw [Finset.prod_insert hrt]
  simp only [g,decide_true,ite_true]
  congr 1
  calc
    _ = ∏ _i∈t, (1-p) := Finset.prod_congr rfl (fun i hi => by
      simp [show i≠r from fun h => hrt (h ▸ hi)])
    _ = _ := by simp [t]

/-- Cost of choosing a fresh root and n distinct passive source rows. -/
noncomputable def sparseRootWeight (p : ℝ) (n : ℕ) : ℝ := (p*(1-p)^n)⁻¹

theorem rootPairFreshSampleWeight_eq_sparse_average {d m : ℕ} {p : ℝ} (hp : 0< p) (hp' : p<1)
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    rootPairFreshSampleWeight τ v r = ∑b : Fin m → Bool,
      maskMass p b*(sparseRootWeight p τ.squares*splitFreshSampleWeight τ v b r) := by
  rw [rootPairFreshSampleWeight_eq_sourceFresh]
  unfold sourceFreshSampleWeight splitFreshSampleWeight
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  let C := ∑L : Fin (τ.interior+2) ↪ Fin d,sourceColumnScalar τ v r S L
  by_cases h : r∈Set.range S
  · obtain ⟨i,hi⟩ := h
    have hbad (b : Fin m → Bool) : ¬(b r=true ∧ ∀j,b (S j)=false) := by
      rintro ⟨h1,h2⟩
      simpa [hi,h1] using h2 i
    simp [hbad,show r∈Set.range S from ⟨i,hi⟩]
  · rw [ite_eq_left h]
    change C=_
    have he (b : Fin m → Bool) :
        maskMass p b*(sparseRootWeight p τ.squares*
          (if b r=true ∧ ∀i,b (S i)=false then C else 0))=
        (if b r=true ∧ ∀i,b (S i)=false then maskMass p b else 0)*
          (sparseRootWeight p τ.squares*C) := by split <;> ring
    change C = ∑b : Fin m → Bool, maskMass p b*(sparseRootWeight p τ.squares*
          (if b r=true ∧ ∀i,b (S i)=false then C else 0))
    simp_rw [he]
    rw [←Finset.sum_mul,maskMass_root_source _ _ _ h]
    unfold sparseRootWeight
    have hn : p*(1-p)^τ.squares ≠ 0 := by positivity
    rw [←mul_assoc,mul_inv_cancel₀ hn,one_mul]

noncomputable def sparseRootRate (N : ℕ) : ℝ := 1/(2*((N:ℝ)+1))

theorem sparseRootRate_bounds (N : ℕ) : 0< sparseRootRate N ∧ sparseRootRate N<1 := by
  unfold sparseRootRate
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) N]

/-- The inverse split probability costs at most four times the degree cap
plus one, uniformly over every source below the cap. -/
theorem sparseRootWeight_le {n N : ℕ} (hn : n≤ N) :
    |sparseRootWeight (sparseRootRate N) n| ≤ 4*((N:ℝ)+1) := by
  let p := sparseRootRate N
  obtain ⟨hp,hp'⟩ := sparseRootRate_bounds N
  have hp0 : 0< p := hp
  have hp1 : p<1 := hp'
  have hNp : ((N:ℝ)+1)*p=1/2 := by dsimp [p,sparseRootRate]; field_simp
  have hnp : (n:ℝ)*p ≤ 1/2 := hNp ▸ mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show n≤ N+1 by omega) : (n:ℝ) ≤ (N:ℝ)+1) hp0.le
  have hpow : 1/2 ≤ (1-p)^n := by
    have h := one_add_mul_le_pow (a := -p) (by linarith : -2 ≤ -p) n
    rw [←sub_eq_add_neg] at h
    linarith
  change |(p*(1-p)^n)⁻¹| ≤ _
  rw [abs_of_pos (by positivity)]
  apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
  calc
    1 = (4*((N:ℝ)+1)*p)*(1/2) := by nlinarith only [hNp]
    _ ≤ (4*((N:ℝ)+1)*p)*(1-p)^n := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring


/-- In the signed matrix coefficient each original source pays only its
own inverse selection probability. The receiver can use the entire sample. -/
theorem signedFreshReceiver_eq_sparse_average {d m : ℕ} {p : ℝ} (hp : 0< p) (hp' : p<1)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (R : Fin m → Mat d) :
    (∑r : Fin m,(w r*(∑τ∈H.support,H τ*rootPairFreshSampleWeight τ v r)) • R r)=
      ∑b : Fin m → Bool, maskMass p b • ∑r : Fin m,
        (w r*(∑τ∈H.support,H τ*sparseRootWeight p τ.squares*splitFreshSampleWeight τ v b r)) • R r := by
  simp_rw [rootPairFreshSampleWeight_eq_sparse_average hp hp']
  simp only [Finset.mul_sum,Finset.sum_smul,Finset.smul_sum,smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  ring

end EllipsoidFitting.Graph.RadialRowDecoupling

end

/-! ## `canonical_mask` -/

section

/-! # Decoupling one fresh row and two fresh output columns of a canonical wrap -/
open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Canonical
open RadialRowDecoupling WrapProductBridge
variable {d m n : ℕ}

theorem maskMass_two_roots (p : ℝ) (i j : Fin d) (hij : i≠j) (e : Fin n ↪ Fin d)
    (hi : i∉Set.range e) (hj : j∉Set.range e) :
    (∑c : Fin d → Bool, if c i=true ∧ c j=true ∧ ∀l,c (e l)=false then maskMass p c else 0)=p^2*(1-p)^n := by
  let f := Fin.Embedding.cons e hj
  have hif : i∉Set.range f := by change i∉Set.range (Fin.cons j e);rw [Fin.range_cons];exact fun h => h.elim hij hi
  have he (b : Fin d → Bool) : (∀l,b (f l)=false) ↔ b j=false ∧ ∀l,b (e l)=false := Fin.forall_fin_succ
  have h (b : Fin d → Bool) :
      (if b i=true ∧ b j=true ∧ ∀l,b (e l)=false then maskMass p b else 0)=
      (if b i=true ∧ ∀l,b (e l)=false then maskMass p b else 0)-
        (if b i=true ∧ ∀l,b (f l)=false then maskMass p b else 0) := by
    simp only [he];by_cases hb : b i=true <;> by_cases hv : ∀l,b (e l)=false <;> cases hbj : b j <;> simp [hb,hv]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,maskMass_root_source _ _ _ hi,maskMass_root_source _ _ _ hif,pow_succ]
  ring

noncomputable def maskedShape (τ : FramedShape) (b : Fin m → Bool) (c : Fin d → Bool)
    (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  ∑s : Fin τ.squares ↪ Fin m, ∑l : Fin (τ.interior+2) ↪ Fin d,
    if (∀r,b (s r)=false) ∧ (∀z,c (l z)=false) ∧ l τ.toShape.left=i ∧ l τ.toShape.right=j then
      τ.toShape.labelingWeight v s l else 0

noncomputable def wrapMaskWeight (p q : ℝ) (τ : FramedShape) : ℝ :=
  sparseRootWeight p τ.squares * (q⁻¹*sparseRootWeight q (τ.interior+2))

theorem maskedShape_zero (τ : FramedShape) (b : Fin m → Bool) (c : Fin d → Bool)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (h : c i=true ∨ c j=true ∨ i=j) :
    maskedShape τ b c v i j=0 := by
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro l _
  apply ite_eq_right
  rintro ⟨_,hc,hl,hr⟩
  rcases h with hi|hj|rfl
  · exact Bool.noConfusion ((hc τ.toShape.left).symm.trans ((congrArg c hl).trans hi))
  · exact Bool.noConfusion ((hc τ.toShape.right).symm.trans ((congrArg c hr).trans hj))
  · have he := congrArg Fin.val (l.injective (hl.trans hr.symm)); change 0=1 at he; contradiction

private theorem mass_indicator {p q : ℝ} (hp : 0< p) (hp' : p<1) (hq : 0< q) (hq' : q<1)
    (τ : FramedShape) (r : Fin m) (s : Fin τ.squares ↪ Fin m) (l : Fin (τ.interior+2) ↪ Fin d)
    (i j : Fin d) (hij : i≠j) :
    (∑b : Fin m → Bool, if b r=true ∧ ∀k,b (s k)=false then maskMass p b else 0)*
    (∑c : Fin d → Bool, if c i=true ∧ c j=true ∧ ∀k,c (l k)=false then maskMass q c else 0)*
      wrapMaskWeight p q τ = if wrapFresh τ r s l i j then 1 else 0 := by
  by_cases hf : wrapFresh τ r s l i j
  · rw [ite_eq_left hf,maskMass_root_source _ _ _ hf.1,maskMass_two_roots _ _ _ hij _ hf.2.1 hf.2.2]
    dsimp [wrapMaskWeight,sparseRootWeight]
    field_simp [ne_of_gt (sub_pos.mpr hp'),ne_of_gt (sub_pos.mpr hq')]
  rw [ite_eq_right hf]
  rcases (not_wrapFresh_iff ..).mp hf with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · have h (b : Fin m → Bool) : ¬(b (s a)=true ∧ ∀k,b (s k)=false) := by rintro ⟨ht,hf⟩;simp [hf] at ht
    simp [h]
  · have h (b : Fin d → Bool) : ¬(b (l a)=true ∧ b j=true ∧ ∀k,b (l k)=false) := by rintro ⟨ht,_,hf⟩;simp [hf] at ht
    simp [h]
  · have h (b : Fin d → Bool) : ¬(b i=true ∧ b (l a)=true ∧ ∀k,b (l k)=false) := by rintro ⟨_,ht,hf⟩;simp [hf] at ht
    simp [h]


theorem maskedShape_quadratic (τ : FramedShape) (b : Fin m → Bool) (c : Fin d → Bool)
    (v : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (maskedShape τ b c v *ᵥ x)=
      ∑s : Fin τ.squares ↪ Fin m,∑l : Fin (τ.interior+2) ↪ Fin d,
        if (∀a,b (s a)=false) ∧ (∀a,c (l a)=false) then
          x (l τ.toShape.left)*x (l τ.toShape.right)*τ.toShape.labelingWeight v s l else 0 := by
  classical
  simp only [dotProduct,Matrix.mulVec,maskedShape,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun (i : Fin d) (j : Fin d) => _)]
  simp_rw [Finset.sum_comm (f:=fun (i : Fin d) (s : Fin τ.squares ↪ Fin m) => _)]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [Finset.sum_comm (f:=fun (i : Fin d) (l : Fin (τ.interior+2) ↪ Fin d) => _)]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hb : ∀k,b (s k)=false <;> by_cases hc : ∀k,c (l k)=false <;>
    simp [hb,hc,ite_and,mul_ite,Finset.sum_ite_eq,mul_comm,mul_left_comm]

/-- On a fixed pair of masks, the outer row measures one common passive matrix.
Only the principal block on active output columns is retained. -/
noncomputable def maskedWrap (τ : FramedShape) (b : Fin m → Bool) (c : Fin d → Bool)
    (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  if c i=true ∧ c j=true ∧ i≠j then
    ∑r : Fin m,if b r=true then v r i*v r j*(v r ⬝ᵥ (maskedShape τ b c v *ᵥ v r)) else 0
  else 0

private theorem label_split {p q : ℝ} (hp : 0< p) (hp' : p<1) (hq : 0< q) (hq' : q<1)
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) (r : Fin m) (s : Fin τ.squares ↪ Fin m)
    (l : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (hij : i≠j) :
    (if wrapFresh τ r s l i j then interaction τ v r s l i j else 0)=
    ∑b : Fin m → Bool,∑c : Fin d → Bool,maskMass p b*(maskMass q c*(wrapMaskWeight p q τ*
      (if (c i=true ∧ c j=true) ∧ b r=true ∧ (∀a,b (s a)=false) ∧ ∀a,c (l a)=false then interaction τ v r s l i j else 0))) := by
  classical
  have h := congrArg (· * interaction τ v r s l i j) (mass_indicator hp hp' hq hq' τ r s l i j hij)
  rw [ite_mul,one_mul,zero_mul] at h
  rw [←h]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun (_ : Fin d → Bool) (_ : Fin m → Bool) => _)]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  by_cases hb : b r=true <;> by_cases hs : ∀a,b (s a)=false <;> by_cases hi : c i=true <;>
    by_cases hj : c j=true <;> by_cases hc : ∀a,c (l a)=false <;> simp [hb,hs,hi,hj,hc,mul_assoc]

theorem wrap_eq_masked_average {p q : ℝ} (hp : 0< p) (hp' : p<1) (hq : 0< q) (hq' : q<1)
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    τ.wrap.toShape.matrix v=∑b : Fin m → Bool,∑c : Fin d → Bool,
      (maskMass p b*maskMass q c*wrapMaskWeight p q τ) • maskedWrap τ b c v := by
  classical
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases hij : i=j
  · subst j;simp [FramedShape.matrix_diag_eq_zero,maskedWrap]
  rw [wrap_matrix_apply_of_ne τ v i j hij]
  simp_rw [label_split hp hp' hq hq' τ v _ _ _ i j hij]
  simp_rw [Finset.sum_comm (f:=fun (_ : Fin (τ.interior+2) ↪ Fin d) (_ : Fin m → Bool) => _),
    Finset.sum_comm (f:=fun (_ : Fin τ.squares ↪ Fin m) (_ : Fin m → Bool) => _),
    Finset.sum_comm (f:=fun (_ : Fin m) (_ : Fin m → Bool) => _)]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [Finset.sum_comm (f:=fun (_ : Fin (τ.interior+2) ↪ Fin d) (_ : Fin d → Bool) => _),
    Finset.sum_comm (f:=fun (_ : Fin τ.squares ↪ Fin m) (_ : Fin d → Bool) => _),
    Finset.sum_comm (f:=fun (_ : Fin m) (_ : Fin d → Bool) => _)]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hi : c i=true <;> by_cases hj : c j=true
  all_goals simp [maskedWrap,hi,hj,hij]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : b r=true
  · simp only [hr,true_and,ite_true,maskedShape_quadratic,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro l _
    split <;> simp [interaction]; ring
  · simp [hr]

end EllipsoidFitting.Graph.DerivativeFourier.Canonical

end
