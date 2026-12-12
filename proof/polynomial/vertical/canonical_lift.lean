import graph.polynomial.vertical.masked_energy
import graph.polynomial.vertical.canonical_mask
import proof.polynomial.vertical.secondary.polynomial
import proof.polynomial.vertical.deleted.two_blocks

/-!
# Canonical lift

This module collects the following parts, each in its own section:

- `masked_frobenius`: Gaussian Frobenius energy of a canonical source restricted to passive labels
- `canonical_stem`: Uniform Frobenius contraction along genuinely fresh canonical stems
- `canonical_lift`: Operator energy of a canonical outer wrap of a signed family
-/

/-! ## `masked_frobenius` -/

section

/-! # Gaussian Frobenius energy of a canonical source restricted to passive labels -/
open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Canonical
open DerivativeFourier.Secondary BipartiteShape
variable {ι : Type*} [Fintype ι] {d n m : ℕ}

private def isPassive (τ : ι→ FramedShape) (b : Fin n→ Bool) (c : Fin d→ Bool)
    (x : Base (fun i=>(τ i).toShape) (d:=d) (m:=n)) : Prop :=
  (∀r,b (x.2.1 r)=false) ∧ (∀z,c (x.2.2 z)=false)

private theorem mask_scalar {P Q R E : Prop} [Decidable (P ∧ Q ∧ R)]
    [Decidable (P ∧ Q)] [Decidable E] (e : E ↔ R) (a w : ℝ) :
    a * (if P ∧ Q ∧ R then w else 0) = if P ∧ Q then (if E then a else 0)*w else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases he : E <;>
    simp [hp,hq,he,←e]

theorem masked_family_frobenius (e : Fin n ↪ Fin m) (τ : ι→ FramedShape)
    (w a : ι→ℝ) (b : Fin n→ Bool) (c : Fin d→ Bool) (C : ℝ) (hC : 0≤ C)
    (h : ∀i,|a i|≤ C*|w i|) :
    let X := fun v : Fin n→ Fin d→ℝ => ∑i,a i • maskedShape (τ i) b c v
    let Z := baseField (d:=d) (m:=m) (fun i=>(τ i).toShape) (fun i=>|w i|)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d n) ≤ C^2*(∫v,frobInner (Z v) (Z v) ∂gaussianSample d m) := by
  intro X Z
  let σ := fun i=>(τ i).toShape
  let D := Finset.univ.filter (isPassive τ b c)
  have hentry (v : Fin n→ Fin d→ℝ) (p : Fin d × Fin d) :
      X v p.1 p.2=∑z∈D,(if (baseOutput σ z).1=p then a z.1 else 0)*basis (baseOutput σ z).2 v := by
    dsimp only [D]
    rw [Finset.sum_filter]
    simp only [X,maskedShape,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro l _
    simp only [isPassive,baseOutput]
    rw [basis_place (σ i) s l v]
    exact @mask_scalar (∀r,b (s r)=false) (∀z,c (l z)=false) (l (σ i).left=p.1 ∧ l (σ i).right=p.2) ((l (σ i).left,l (σ i).right)=p) _ (Classical.propDecidable (isPassive τ b c ⟨i,(s,l)⟩)) _ Prod.ext_iff (a i) ((σ i).labelingWeight v s l)
  rw [integral_matrix_energy D (baseOutput σ) (fun z=>a z.1) X hentry]
  change _ ≤ C^2*∫v : Fin m→ Fin d→ℝ,frobInner (baseField σ (fun i=>|w i|) v) (baseField σ (fun i=>|w i|) v) ∂gaussianSample d m
  rw [base_integral]
  apply energy_domination D Finset.univ (liftBase σ e) (liftTable e) _ _ _ _ C hC (fun _ _=>Finset.mem_univ _) (fun x _=>lift_output σ e x)
  · intro z _; exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  · intro z _
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),baseWeight,mass_lift,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _) (Real.sqrt_nonneg _)

end EllipsoidFitting.Graph.DerivativeFourier.Canonical

end

/-! ## `canonical_stem` -/

section

/-! # Uniform Frobenius contraction along genuinely fresh canonical stems -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Canonical
open BipartiteShape PatternExpansion Secondary JacobiKernel InitialSourceDerivative

variable {d m : ℕ}

theorem integral_fresh_wrap {ι : Type*} [Fintype ι] (τ : ι→ FramedShape) (w : ι→ℝ) (hd : 0< d) :
    let X := baseField (fun i=>(τ i).wrap.toShape) (d:=d) (m:=m) w
    let Y := baseField (fun i=>(τ i).toShape) (d:=d) (m:=m) (fun i=>|w i|)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m) ≤
      (2*(m:ℝ)/(d:ℝ)^2) * (∫v,frobInner (Y v) (Y v) ∂gaussianSample d m) := by
  let σ := fun i=>(τ i).toShape
  let S := fun i=>fresh (τ i)
  let D := Finset.univ.filter (fun x : Raw σ (d:=d) (m:=m) => keptPattern (σ x.1) (S x.1) x.2)
  let E := D.image (encode σ)
  let q := (d:ℝ)⁻¹^2
  have hX (v : Fin m→ Fin d→ℝ) :
      baseField (fun i=>(τ i).wrap.toShape) w v = selectedField σ w S v := by
    simp only [baseField,selectedField,S,fresh,Finset.sum_singleton]
    exact Finset.sum_congr rfl fun i _ => congrArg (w i • ·) (termCoeff_smul_fresh (τ i) v).symm
  have hD x (hx : x∈D) := (Finset.mem_filter.mp hx).2
  have hE z (hz : z∈E) : Clean z := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact clean_fresh (τ x.1) _ _ x.2.2.2.1 x.2.2.2.2 (hD _ hx).1
  dsimp only
  simp_rw [hX]
  rw [selected_integral,base_integral]
  apply energy_of_code σ w D q _ (sq_nonneg _) (by positivity) (fun x hx=>(hD _ hx).2.1)
    (fun x hx=>fresh_normalized τ w x (hD _ hx).1 (hD _ hx).2.1)
  dsimp only
  intro a ha
  let K := inputKernel (d:=d) (m:=m) σ w
  have H := incidence_energy_support E Prod.fst secondaryTarget a (fun F=>q*K F) (m*d^2) 2
    (forward_card E hE) (reverse_card E hE) (fun z hz => by
      rw [←sq_abs (a z),pow_two,pow_two]
      exact mul_self_le_mul_self (abs_nonneg _) (ha z hz))
  apply H.trans_eq
  simp only [mul_pow,←Finset.mul_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  change _*(q^2*_) = _*_
  dsimp only [q,K,E]
  field_simp

theorem integral_stem_base {ι : Type*} [Fintype ι] (τ : ι→ FramedShape) (w : ι→ℝ) (hd : 0< d)
    {γ : ℝ} (hcal : γ=2*(m:ℝ)/(d:ℝ)^2) (n : ℕ) :
    let X := baseField (fun i=>(FramedShape.stem n (τ i)).toShape) (d:=d) (m:=m) w
    let Y := baseField (fun i=>(τ i).toShape) (d:=d) (m:=m) (fun i=>|w i|)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m) ≤
      γ^n * (∫v,frobInner (Y v) (Y v) ∂gaussianSample d m) := by
  subst γ
  induction n generalizing w with
  | zero =>
    simp only [FramedShape.stem,pow_zero,one_mul]
    simpa only [one_pow,one_mul] using base_integral_domination (d:=d) (m:=m) (fun i=>(τ i).toShape) w w 1 (fun i=>by simp)
  | succ n ih =>
    dsimp only
    apply (integral_fresh_wrap (fun i=>FramedShape.stem n (τ i)) w hd).trans
    have H := ih (fun i=>|w i|)
    simp only [abs_abs] at H
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by rw [pow_succ' (2*(m:ℝ)/(d:ℝ)^2) n,mul_assoc])

end EllipsoidFitting.Graph.DerivativeFourier.Canonical

end

/-! ## `canonical_lift` -/

section

/-! # Operator energy of a canonical outer wrap of a signed family -/
open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.DerivativeFourier.Canonical
open RemainingScaffold.FreshQuadraticGate RemainingScaffold.VerticalLong.SingleHitDefect
  RadialRowDecoupling CompressedLiftGram OriginalEstimatesProof
variable {d m n k : ℕ} {ι : Type*} [Fintype ι]

private theorem masked_selected (e : Fin n ↪ Fin m) (b : Fin m → Bool) (he : ∀r,b r=false ↔ r∈Set.range e)
    (c : Fin d → Bool) (τ : FramedShape) (v : RowStat d m) :
    maskedShape τ b c v=maskedShape τ (fun _ => false) c (fun i => v (e i)) := by
  classical
  ext i j
  let F (s : Fin τ.squares ↪ Fin m) := ∑ l : Fin (τ.interior+2) ↪ Fin d,
    if (∀a,c (l a)=false) ∧ l τ.toShape.left=i ∧ l τ.toShape.right=j then τ.toShape.labelingWeight v s l else 0
  have h : maskedShape τ b c v i j=∑s,if ∀a,b (s a)=false then F s else 0 := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : ∀a,b (s a)=false <;> simp [hs,F]
  rw [h,←Finset.sum_filter,Finset.sum_subtype _ (p:=fun s : Fin τ.squares ↪ Fin m => ∀a,b (s a)=false) (by intro s;simp)]
  symm
  apply Fintype.sum_equiv (passiveEmbeddingEquiv (k:=τ.squares) e b he)
  intro s
  simp [F,passiveEmbeddingEquiv,BipartiteShape.labelingWeight]
  rfl

private theorem active_sum {M : Type*} [AddCommMonoid M] (f : Fin k ↪ Fin m) (b : Fin m → Bool)
    (hf : ∀i,b i=true ↔ i∈Set.range f) (t : Fin m → M) :
    (∑r,if b r=true then t r else 0)=∑r : Fin k,t (f r) := by
  rw [←Finset.sum_filter,←Finset.sum_map]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext r
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,hf r,Finset.mem_map,Set.mem_range]

noncomputable def passiveFamily (τ : ι → FramedShape) (w : ι → ℝ) (c : Fin d → Bool) (v : RowStat d n) : Mat d :=
  ∑h,w h • maskedShape (τ h) (fun _ => false) c v

private noncomputable def symmetricPart (A : Mat d) := (2:ℝ)⁻¹ • (A+Aᵀ)

private theorem symmetricPart_quad (A : Mat d) (x : Fin d → ℝ) :
    x ⬝ᵥ (symmetricPart A *ᵥ x)=x ⬝ᵥ (A *ᵥ x) := by
  simp only [symmetricPart,Matrix.smul_mulVec,dotProduct_smul,Matrix.add_mulVec,dotProduct_add,
    dotProduct_transpose_mulVec,smul_eq_mul]
  ring

private theorem symmetricPart_energy (A : Mat d) : frobInner (symmetricPart A) (symmetricPart A)≤ frobInner A A := by
  simp only [frobInner_eq_sum,symmetricPart,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.transpose_apply]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun (i : Fin d) _ => Finset.sum_le_sum (s:=Finset.univ)
    fun (j : Fin d) _ => (show (2:ℝ)⁻¹*(A i j+A j i)*((2:ℝ)⁻¹*(A i j+A j i))≤
      (A i j*A i j+A j i*A j i)/2 by nlinarith only [sq_nonneg (A i j-A j i)])
  apply h.trans_eq
  simp only [←Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => A j i*A j i)]
  ring

theorem passiveFamily_poly (τ : ι → FramedShape) (w : ι → ℝ) (c : Fin d → Bool) :
    polyEntries (passiveFamily (n:=n) τ w c) := by
  intro i j
  simp only [passiveFamily,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,maskedShape]
  apply IsPolyFn.sum
  intro h _
  apply IsPolyFn.smul
  apply IsPolyFn.sum
  intro s _
  apply IsPolyFn.sum
  intro l _
  split
  · exact (τ h).toShape.labelingWeight_isPolyFn s l
  · exact IsPolyFn.const _

private noncomputable def activeProjector (c : Fin d → Bool) : Mat d :=
  Matrix.diagonal (fun i => if c i then 1 else 0)

private theorem projector_contraction (c : Fin d → Bool) (A : Mat d) : ‖activeProjector c*A*activeProjector c‖≤‖A‖ := by
  let D := activeProjector c
  have hD : ‖D‖≤1 := by
    rw [show D=Matrix.diagonal (fun i => if c i then (1:ℝ) else 0) from rfl,Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by split <;> norm_num
  exact (norm_mul_le (D*A) D).trans ((mul_le_mul ((norm_mul_le D A).trans (mul_le_of_le_one_left (norm_nonneg _) hD))
    hD (norm_nonneg _) (norm_nonneg A)).trans_eq (mul_one _))

theorem masked_family_centered (τ : ι → FramedShape) (w : ι → ℝ)
    (b : Fin m → Bool) (c : Fin d → Bool) (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m)
    (he : ∀r,b r=false ↔ r∈Set.range e) (hf : ∀r,b r=true ↔ r∈Set.range f) (v : RowStat d m) :
    ∑h,w h • maskedWrap (τ h) b c v =
      activeProjector c * centeredMeasuredSum (symmetricPart (passiveFamily τ w c (fun j => v (e j)))) (fun j => v (f j)) * activeProjector c := by
  let Y := passiveFamily τ w c (fun j => v (e j))
  have hy (i j) (hh : c i=true ∨ c j=true ∨ i=j) : Y i j=0 := by
    simp only [Y,passiveFamily,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,maskedShape_zero _ _ _ _ i j hh,mul_zero,Finset.sum_const_zero]
  ext i j
  simp only [activeProjector,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases hi : c i=true <;> by_cases hj : c j=true
  all_goals simp [maskedWrap,hi,hj]
  have hyij := hy i j (Or.inl hi)
  have hyji := hy j i (Or.inl hj)
  change _=centeredMeasuredSum (symmetricPart Y) (fun j => v (f j)) i j
  simp only [centeredMeasuredSum,Matrix.sum_apply,activeSummand,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    measuredRow,symmetricPart_quad,show symmetricPart Y i j=0 by simp [symmetricPart,hyij,hyji],mul_zero,sub_zero]
  by_cases hij : i=j
  · subst j;simp [offdiagRow,SeedAlgebra.seedOffDiag]
  simp only [hij,ite_false,offdiagRow,offdiagProjection_apply,SeedAlgebra.seedOffDiag,Matrix.vecMulVec_apply]
  simp_rw [active_sum f b hf,masked_selected e b he]
  simp only [Y,passiveFamily,Finset.mul_sum,Finset.sum_mul,Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.sum_congr rfl fun h _ => by ring

private theorem norm_sq_average {α : Type*} [Fintype α] (p : α → ℝ) (X : α → Mat d)
    (hp : ∀i,0≤ p i) (h1 : ∑i,p i=1) :
    ‖∑i,p i • X i‖^2≤∑i,p i*‖X i‖^2 := by
  have h := norm_sum_le Finset.univ (fun i => p i • X i)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp _)] at h
  have hs := (convexOn_pow (𝕜:=ℝ) 2).map_sum_le (t:=Finset.univ) (w:=p) (p:=fun i => ‖X i‖)
    (fun i _ => hp i) h1 (fun i _ => norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hs

/-- One fresh canonical wrap turns a bound on the Frobenius energy of its
compensated passive sources into a squared operator-norm bound. -/
theorem wrap_family_operator_energy {p q : ℝ} (hp : 0< p) (hp' : p<1) (hq : 0< q) (hq' : q<1)
    (hd : 0< d) (hm : m≤ d^2) (τ : ι → FramedShape) (w : ι → ℝ) (B : ℝ)
    (hB : ∀ n ≤ m,∀c : Fin d → Bool,
      let Y := passiveFamily (n:=n) τ (fun h => w h*wrapMaskWeight p q (τ h)) c
      (∫v,frobInner (Y v) (Y v) ∂gaussianSample d n)≤ B) :
    (∫v : RowStat d m,‖∑h,w h • (τ h).wrap.toShape.matrix v‖^2 ∂gaussianSample d m)≤
      Real.sqrt (2^45/(d:ℝ))*B := by
  classical
  let μ := gaussianSample d m
  let W := fun h => w h*wrapMaskWeight p q (τ h)
  have hmasks (b : Fin m → Bool) : ∃k,∃f : Fin k ↪ Fin m,∀r,b r=true ↔ r∈Set.range f := by
    obtain ⟨k,f,hf⟩ := exists_passiveSampleEmbedding (fun r => !(b r))
    exact ⟨k,f,fun r => by simpa only [Bool.not_eq_false'] using hf r⟩
  choose n e he using fun b : Fin m → Bool => exists_passiveSampleEmbedding b
  choose k f hf using hmasks
  let Y (b : Fin m → Bool) (c : Fin d → Bool) (v : RowStat d (n b)) := passiveFamily τ W c v
  let Z (b : Fin m → Bool) (c : Fin d → Bool) (v : RowStat d m) :=
    ‖centeredMeasuredSum (symmetricPart (Y b c (fun i => v (e b i)))) (fun j => v (f b j))‖^2
  have hZ (b : Fin m → Bool) (c : Fin d → Bool) : Integrable (Z b c) μ ∧ (∫v,Z b c v ∂μ)≤ Real.sqrt (2^45/(d:ℝ))*B := by
    have hdj (i j) : e b i≠f b j := by
      intro h
      have hp := (he b _).mpr ⟨i,rfl⟩
      have ha := (hf b _).mpr ⟨j,h.symm⟩
      rw [hp] at ha;contradiction
    have hk : k b≤ m := by simpa using Fintype.card_le_of_embedding (f b)
    have hn : n b≤ m := by simpa using Fintype.card_le_of_embedding (e b)
    have hY : polyEntries (Y b c) := passiveFamily_poly τ W c
    have hS : polyEntries (fun t => symmetricPart (Y b c t)) := fun i j =>
      ((hY i j).add (hY j i)).smul _
    have hsym (t : RowStat d (n b)) : (symmetricPart (Y b c t)).IsSymm := by
      simp only [symmetricPart,Matrix.IsSymm,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose,add_comm]
    have hz (t : RowStat d (n b)) (i : Fin d) : symmetricPart (Y b c t) i i=0 := by
      simp only [symmetricPart,Y,passiveFamily,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,Matrix.sum_apply,
        maskedShape_zero _ _ _ _ i i (Or.inr (Or.inr rfl)),smul_zero,Finset.sum_const_zero,add_zero]
    obtain ⟨hi,hh⟩ := selected_centered_measured_energy hd (hk.trans hm) (e b) (f b) hdj _ hS hsym hz
    refine ⟨hi,hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))⟩
    exact (integral_mono (poly_frob hS hS).integrable (poly_frob hY hY).integrable (fun v => symmetricPart_energy _)).trans (hB _ hn c)
  let A (b : Fin m → Bool) (c : Fin d → Bool) (v : RowStat d m) := ∑h,W h • maskedWrap (τ h) b c v
  have heq (v : RowStat d m) : (∑h,w h • (τ h).wrap.toShape.matrix v)=
      ∑b : Fin m → Bool, maskMass p b • ∑c : Fin d → Bool,maskMass q c • A b c v := by
    simp_rw [wrap_eq_masked_average hp hp' hq hq' _ v]
    simp only [A,W,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h _ => by ring_nf
  have hn (b : Fin m → Bool) (c : Fin d → Bool) (v : RowStat d m) : ‖A b c v‖^2≤ Z b c v := by
    dsimp only [A,Z,Y]
    rw [masked_family_centered τ W b c (e b) (f b) (he b) (hf b)]
    exact pow_le_pow_left₀ (norm_nonneg _) (projector_contraction ..) 2
  let U (b : Fin m → Bool) (v : RowStat d m) := ∑c : Fin d → Bool,maskMass q c*Z b c v
  have hiU b : Integrable (U b) μ := integrable_finsetSum _ fun c _ => (hZ b c).1.const_mul _
  have hu b : (∫v,U b v ∂μ)≤ Real.sqrt (2^45/(d:ℝ))*B := by
    rw [show (∫v,U b v ∂μ)=_ from integral_finsetSum _ (fun c _ => (hZ b c).1.const_mul _)]
    simp_rw [integral_const_mul]
    apply (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hZ b c).2 (maskMass_nonneg hq.le hq'.le c)).trans_eq
    rw [←Finset.sum_mul,maskMass_sum,one_mul]
  have hpA : polyEntries (fun v : RowStat d m => ∑h,w h • (τ h).wrap.toShape.matrix v) := by
    intro i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun h _ => ((τ h).wrap.toShape.matrix_isPolyFn i j).smul _)
  have ht (v : RowStat d m) : ‖∑h,w h • (τ h).wrap.toShape.matrix v‖^2≤∑b : Fin m → Bool,maskMass p b*U b v := by
    rw [heq]
    apply (norm_sq_average _ _ (maskMass_nonneg hp.le hp'.le) (maskMass_sum p)).trans
    apply Finset.sum_le_sum
    intro b _
    apply mul_le_mul_of_nonneg_left _ (maskMass_nonneg hp.le hp'.le b)
    exact (norm_sq_average _ _ (maskMass_nonneg hq.le hq'.le) (maskMass_sum q)).trans
      (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hn b c v) (maskMass_nonneg hq.le hq'.le c))
  apply (integral_mono (integrable_polynomial_matrix_norm_pow _ hpA 2)
    (integrable_finsetSum _ (fun b _ => (hiU b).const_mul _)) ht).trans
  rw [integral_finsetSum _ (fun b _ => (hiU b).const_mul _)]
  simp_rw [integral_const_mul]
  apply (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hu b) (maskMass_nonneg hp.le hp'.le b)).trans_eq
  rw [←Finset.sum_mul,maskMass_sum,one_mul]

/-- Decoupling costs one inverse mask probability for the fresh row and two
for the fresh physical columns. Each loss is polynomial in the degree cap. -/
theorem sparse_wrap_weight_le {N : ℕ} (τ : FramedShape) (hs : τ.squares≤ N) (hc : τ.interior+2≤ N) :
    |wrapMaskWeight (sparseRootRate N) (sparseRootRate N) τ|≤32*(N+1:ℝ)^3 := by
  let p := sparseRootRate N
  obtain ⟨hp,hp'⟩ := sparseRootRate_bounds N
  have he : (sparseRootRate N)⁻¹=2*(N+1:ℝ) := by simp [sparseRootRate]
  rw [wrapMaskWeight,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),he]
  apply (mul_le_mul (sparseRootWeight_le hs) (mul_le_mul_of_nonneg_left (sparseRootWeight_le hc) (by positivity))
    (by positivity) (by positivity)).trans_eq
  ring

/-- At every positive depth the absolute base family pays its Frobenius
energy once. The intermediate canonical wraps contract by the aspect ratio. -/
theorem stem_operator_energy (hd : 0< d) (hm : m≤ d^2) (τ : ι → FramedShape) (w : ι → ℝ) (j N : ℕ)
    (hs : ∀h,(FramedShape.stem j (τ h)).squares≤ N) (hc : ∀h,(FramedShape.stem j (τ h)).interior+2≤ N) :
    let γ := 2*(m:ℝ)/(d:ℝ)^2
    let X := Secondary.baseField (d:=d) (m:=m) (fun h => (FramedShape.stem (j+1) (τ h)).toShape) w
    let Z := Secondary.baseField (d:=d) (m:=m) (fun h => (τ h).toShape) (fun h => |w h|)
    (∫v,‖X v‖^2 ∂gaussianSample d m)≤ Real.sqrt (2^45/(d:ℝ))*((32*(N+1:ℝ)^3)^2*γ^j*
      (∫v,frobInner (Z v) (Z v) ∂gaussianSample d m)) := by
  intro γ X Z
  let U := fun i => FramedShape.stem j (τ i)
  let C := 32*(N+1:ℝ)^3
  let p := sparseRootRate N
  obtain ⟨hp,hu⟩ := sparseRootRate_bounds N
  apply wrap_family_operator_energy (p:=p) (q:=p) hp hu hp hu hd hm U w
  intro n hn c
  apply (masked_family_frobenius (Fin.castLEEmb hn) U w (fun h => w h*wrapMaskWeight p p (U h))
    (fun _ => false) c C (by dsimp only [C];positivity) (fun h => by
      rw [abs_mul,mul_comm C];exact mul_le_mul_of_nonneg_left (sparse_wrap_weight_le _ (hs h) (hc h)) (abs_nonneg _))).trans
  have h := integral_stem_base τ (fun h => |w h|) hd (γ:=γ) rfl j
  simp only [abs_abs] at h
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg C)).trans_eq (mul_assoc ..).symm

end EllipsoidFitting.Graph.DerivativeFourier.Canonical

end
