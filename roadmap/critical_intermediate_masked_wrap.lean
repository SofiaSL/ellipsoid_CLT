import proof.polynomial.vertical.canonical_lift
import graph.polynomial.vertical.column_quadratic_score
import graph.polynomial.vertical.column

/-! Averaging over active physical columns pays for both distinct endpoints
of the canonical outer wrap. -/
open Matrix MeasureTheory Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  PhysicalColumnLeverage DerivativeFourier.Canonical RadialRowDecoupling
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal
variable {d : ℕ}

private def distinctEnergy (x : Fin d→ℝ) := ∑j,x j^2*∑i∈Finset.univ.erase j,x i^2

/-- Removing a largest coordinate makes the product of the two Euclidean
energies no larger than the sum over distinct coordinate pairs. -/
private theorem offdiag_test {d : ℕ} (hd : 0< d) (A : Mat d) (hdiag : ∀i,A i i=0) (x : Fin d→ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ 2*‖A‖*Real.sqrt (distinctEnergy x) := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun i => x i ^ 2) Finset.univ_nonempty
  let v : Fin d→ℝ := Pi.single a (x a)
  let z := x-v
  have htt : euclidean x ^2 = ∑i,x i^2 := by rw [euclidean_sq];simp only [dotProduct,sq]
  have hv : euclidean v ≤ euclidean x := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (euclidean_nonneg _)).mp
    rw [htt,euclidean_sq]
    simp only [v,single_dotProduct,Pi.single_eq_same,←sq]
    exact Finset.single_le_sum (fun i _=>sq_nonneg (x i)) (Finset.mem_univ a)
  have hzz : euclidean z^2=∑i∈Finset.univ.erase a,x i^2 := by
    rw [euclidean_sq]
    simp only [z,dotProduct,v,Pi.sub_apply,←sq]
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    simp only [Pi.single_eq_same,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  have he (j) : (∑i∈Finset.univ.erase a,x i^2) ≤ ∑i∈Finset.univ.erase j,x i^2 := by
    linarith only [Finset.sum_erase_add Finset.univ (fun i => x i^2) (Finset.mem_univ a),
      Finset.sum_erase_add Finset.univ (fun i => x i^2) (Finset.mem_univ j),ha j (Finset.mem_univ j)]
  have hb : euclidean x*euclidean z≤ Real.sqrt (distinctEnergy x) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,htt,hzz,Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i) (sq_nonneg (x i)))
  have hbil (u w : Fin d→ℝ) : |u ⬝ᵥ (A *ᵥ w)| ≤ euclidean u*(‖A‖*euclidean w) :=
    (abs_dot_euclidean _ _).trans (mul_le_mul_of_nonneg_left (euclidean_mulVec _ _) (euclidean_nonneg _))
  have hAA : v ⬝ᵥ (A *ᵥ v)=0 := by simp [v,single_dotProduct,hdiag]
  have hsplit : x ⬝ᵥ (A *ᵥ x)=x ⬝ᵥ (A *ᵥ z)+z ⬝ᵥ (A *ᵥ v) := by
    simp only [z,mulVec_sub,dotProduct_sub,sub_dotProduct,hAA,sub_zero,sub_add_cancel]
  rw [hsplit]
  apply (abs_add_le _ _).trans ((add_le_add (hbil x z) (hbil z v)).trans ?_)
  calc
    _ ≤ euclidean x*(‖A‖*euclidean z)+euclidean z*(‖A‖*euclidean x) := by gcongr;exact euclidean_nonneg _
    _ = 2*‖A‖*(euclidean x*euclidean z) := by ring
    _ ≤ _ := by gcongr

private def gated (c : Fin d→ Bool) (x : Fin d→ℝ) (i : Fin d) := if c i=true then x i else 0

private theorem pair_mask_energy (q : ℝ) (x : Fin d→ℝ) :
    (∑c : Fin d→ Bool,maskMass q c*distinctEnergy (gated c x)) =
      q^2*distinctEnergy x := by
  unfold distinctEnergy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun c j=>_)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm (f:=fun c i=>_)]
  apply Finset.sum_congr rfl
  intro i hi
  have hij := Finset.ne_of_mem_erase hi
  have hm : (∑c : Fin d→ Bool,if c i=true ∧ c j=true then maskMass q c else 0)=q^2 := by
    simpa using
      two_mark_mask_mass q hij (∅ : Finset (Fin d)) (Finset.notMem_empty _) (Finset.notMem_empty _)
  have he (c : Fin d→ Bool) : maskMass q c*((gated c x j)^2*(gated c x i)^2)=
      (if c i=true ∧ c j=true then maskMass q c else 0)*(x j^2*x i^2) := by
    cases h1 : c i <;> cases h2 : c j <;> simp [gated,h1,h2]
  simp_rw [he,←Finset.sum_mul,hm]

private theorem distinctEnergy_le (x : Fin d→ℝ) : distinctEnergy x≤(x ⬝ᵥ x)^2 := by
  calc
    _ ≤ ∑j,x j^2*∑i,x i^2 := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i _ _=>sq_nonneg (x i))) (sq_nonneg _))
    _ = _ := by simp only [←Finset.sum_mul,dotProduct,sq]

private theorem gated_test (A : Mat d) (c : Fin d→ Bool)
    (hs : ∀i j,¬(c i=true ∧ c j=true) → A i j=0) (x : Fin d→ℝ) :
    x ⬝ᵥ (A *ᵥ x)=gated c x ⬝ᵥ (A *ᵥ gated c x) := by
  simp only [dotProduct,mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : c i=true ∧ c j=true
  · simp [gated,h.1,h.2]
  · simp [hs i j h]

/-- Sparse averaging of offdiagonal matrices supported inside the random
active principal block gains the square of the activation probability. -/
theorem masked_operator_square {q : ℝ} (hq : 0≤ q) (hu : q≤1) (hd : 0< d) (A : (Fin d→ Bool)→ Mat d)
    (hs : ∀c i j,¬(c i=true ∧ c j=true) → A c i j=0) (hdiag : ∀c i,A c i i=0)
    (hSym : (∑c,maskMass q c • A c).IsSymm) :
    ‖∑c,maskMass q c • A c‖^2 ≤ 4*q^2*(∑c,maskMass q c*‖A c‖^2) := by
  let w := maskMass (I:=Fin d) q
  let E := ∑c,w c*‖A c‖^2
  have hw (c) : 0≤ w c := maskMass_nonneg hq hu c
  have hE : 0≤ E := Finset.sum_nonneg (fun c _=>mul_nonneg (hw c) (sq_nonneg _))
  have hQ : QFBound (∑c,w c • A c) (2*q*Real.sqrt E) := by
    refine ⟨hSym,fun x => ?_⟩
    let B := fun c => distinctEnergy (gated c x)
    have hB c : 0≤ B c := Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have he c := (offdiag_test hd (A c) (hdiag c) (gated c x))
    rw [Matrix.sum_mulVec,dotProduct_sum]
    simp only [smul_mulVec,dotProduct_smul,smul_eq_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have h1 c : |w c*(x ⬝ᵥ (A c *ᵥ x))| ≤ 2*(Real.sqrt (w c)*‖A c‖)*(Real.sqrt (w c)*Real.sqrt (B c)) := by
      rw [abs_mul,abs_of_nonneg (hw c),gated_test (A c) c (hs c) x]
      apply (mul_le_mul_of_nonneg_left (he c) (hw c)).trans_eq
      dsimp only [B]
      linear_combination -2*‖A c‖*Real.sqrt (distinctEnergy (gated c x))*Real.sq_sqrt (hw c)
    apply (Finset.sum_le_sum (fun c _=>h1 c)).trans
    let u := fun c=>Real.sqrt (w c)*‖A c‖
    let z := fun c=>Real.sqrt (w c)*Real.sqrt (B c)
    change (∑c,2*u c*z c)≤_
    simp_rw [mul_assoc,←Finset.mul_sum]
    have hu2 : (∑c,u c^2)=E := by simp only [u,mul_pow,Real.sq_sqrt (hw _),E]
    have hz2 : (∑c,z c^2)=q^2*distinctEnergy x := by
      simp only [z,mul_pow,Real.sq_sqrt (hw _),Real.sq_sqrt (hB _)]
      exact pair_mask_energy q x
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u z
    rw [hu2,hz2] at hh
    have hxx : 0≤ x ⬝ᵥ x := by simp only [dotProduct,←sq]; positivity
    have hbound : (∑c,u c*z c) ≤ Real.sqrt E*q*(x ⬝ᵥ x) := by
      apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt hE]
      exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (distinctEnergy_le x) (sq_nonneg q)) hE).trans_eq (by ring))
    linarith only [hbound]
  have h := MiddleTailSourceVariance.norm_le_of_qfBound hQ (by positivity)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
  simp only [mul_pow,Real.sq_sqrt hE,E,w];ring


open RemainingScaffold.FreshQuadraticGate RemainingScaffold.VerticalLong.SingleHitDefect
open private projector_contraction symmetricPart symmetricPart_energy norm_sq_average from proof.polynomial.vertical.canonical_lift
variable {m : ℕ} {ι : Type*} [Fintype ι]
theorem wrap_family_two_column_energy {p q : ℝ} (hp : 0< p) (hp' : p<1) (hq : 0< q) (hq' : q<1)
    (hd : 0< d) (hm : m≤ d^2) (τ : ι → FramedShape) (w : ι → ℝ) (B : ℝ)
    (hB : ∀ n ≤ m,∀c : Fin d → Bool,
      let Y := passiveFamily (n:=n) τ (fun h => w h*wrapMaskWeight p q (τ h)) c
      (∫v,frobInner (Y v) (Y v) ∂gaussianSample d n)≤ B) :
    (∫v : RowStat d m,‖∑h,w h • (τ h).wrap.toShape.matrix v‖^2 ∂gaussianSample d m)≤
      (4*q^2)*(Real.sqrt (2^45/(d:ℝ))*B) := by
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
  have ht (v : RowStat d m) : ‖∑h,w h • (τ h).wrap.toShape.matrix v‖^2≤(4*q^2)*(∑b : Fin m → Bool,maskMass p b*U b v) := by
    rw [heq,Finset.mul_sum]
    apply (norm_sq_average _ _ (maskMass_nonneg hp.le hp'.le) (maskMass_sum p)).trans
    apply Finset.sum_le_sum
    intro b _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (maskMass_nonneg hp.le hp'.le b)
    have hzero (c : Fin d→ Bool) (i j : Fin d) (hc : ¬ (c i=true ∧ c j=true)) : A b c v i j=0 := by
      simp [A,maskedWrap,Matrix.sum_apply]
      intro hi hj
      exact (hc ⟨hi,hj⟩).elim
    have hdiag (c : Fin d→ Bool) (i : Fin d) : A b c v i i=0 := by
      simp [A,maskedWrap,Matrix.sum_apply]
    have hsym : (∑c,maskMass q c • A b c v).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,A]
      apply Finset.sum_congr rfl;intro c _;congr 1
      apply Finset.sum_congr rfl;intro t _;congr 1
      unfold maskedWrap
      by_cases hi : c i=true <;> by_cases hj : c j=true <;> by_cases hij : i=j <;>
        simp [hi,hj,hij,Ne.symm,mul_comm]
    exact (masked_operator_square hq.le hq'.le hd (fun c => A b c v) hzero hdiag hsym).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hn b c v) (maskMass_nonneg hq.le hq'.le c)) (by positivity))
  apply (integral_mono (integrable_polynomial_matrix_norm_pow _ hpA 2)
    ((integrable_finsetSum _ (fun b _ => (hiU b).const_mul _)).const_mul _) ht).trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [integral_finsetSum _ (fun b _ => (hiU b).const_mul _)]
  simp_rw [integral_const_mul]
  apply (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hu b) (maskMass_nonneg hp.le hp'.le b)).trans_eq
  rw [←Finset.sum_mul,maskMass_sum,one_mul]


/-- Each positive outer stem costs only four powers of the vertex cap in
squared norm because its two output endpoints are distinct. -/
theorem stem_operator_two_column_energy (hd : 0< d) (hm : m≤ d^2) (τ : ι → FramedShape) (w : ι → ℝ) (j N : ℕ)
    (hs : ∀h,(FramedShape.stem j (τ h)).squares≤ N) (hc : ∀h,(FramedShape.stem j (τ h)).interior+2≤ N) :
    let γ := 2*(m:ℝ)/(d:ℝ)^2
    let X := DerivativeFourier.Secondary.baseField (d:=d) (m:=m) (fun h => (FramedShape.stem (j+1) (τ h)).toShape) w
    let Z := DerivativeFourier.Secondary.baseField (d:=d) (m:=m) (fun h => (τ h).toShape) (fun h => |w h|)
    (∫v,‖X v‖^2 ∂gaussianSample d m)≤ Real.sqrt (2^45/(d:ℝ))*(1024*(N+1:ℝ)^4*γ^j*
      (∫v,frobInner (Z v) (Z v) ∂gaussianSample d m)) := by
  intro γ X Z
  let V := fun i => FramedShape.stem j (τ i)
  let C := 32*(N+1:ℝ)^3
  let p := sparseRootRate N
  obtain ⟨hp,hu⟩ := sparseRootRate_bounds N
  let E := ∫v,frobInner (Z v) (Z v) ∂gaussianSample d m
  have hB (n : ℕ) (hn : n ≤ m) (c : Fin d→ Bool) :
      let Y := passiveFamily (n:=n) V (fun i => w i*wrapMaskWeight p p (V i)) c
      (∫v,frobInner (Y v) (Y v) ∂gaussianSample d n)≤ C^2*γ^j*E := by
    apply (masked_family_frobenius (Fin.castLEEmb hn) V w (fun h => w h*wrapMaskWeight p p (V h))
      (fun _ => false) c C (by dsimp only [C];positivity) (fun h => by
        rw [abs_mul,mul_comm C];exact mul_le_mul_of_nonneg_left (sparse_wrap_weight_le _ (hs h) (hc h)) (abs_nonneg _))).trans
    have h := integral_stem_base τ (fun h => |w h|) hd (γ:=γ) rfl j
    simp only [abs_abs] at h
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg C)).trans_eq (mul_assoc ..).symm
  have h := wrap_family_two_column_energy hp hu hp hu hd hm V w _ hB
  apply h.trans_eq
  change (4*p^2)*(Real.sqrt (2^45/(d:ℝ))*(C^2*γ^j*E)) = _
  have he : (4:ℝ)*p^2*C^2=1024*(N+1:ℝ)^4 := by
    change (4:ℝ)*(1/(2*((N:ℝ)+1)))^2*(32*((N:ℝ)+1)^3)^2=_
    have hn : (N:ℝ)+1 ≠ 0 := by positivity
    field_simp;ring
  linear_combination Real.sqrt (2^45/(d:ℝ))*γ^j*E*he

end EllipsoidFitting.Roadmap.VerticalPolynomial
