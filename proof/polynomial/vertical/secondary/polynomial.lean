import graph.polynomial.vertical.secondary_family
import proof.polynomial.vertical.rsc.old_trace
import proof.polynomial.vertical.derivative.leading
import proof.initial.ridge_receiver_moment
import proof.polynomial.vertical.rsc.probability
import proof.polynomial.vertical.initial_hilbert

/-!
# Polynomial

This module collects the following parts, each in its own section:

- `integral`: The measured squared Frobenius cost of the second rooted insertion
- `root`: The genuine initial Jacobi residual of the leading derivative family
- `absolute`: The absolute coefficient family of the actual leading insertion
- `polynomial`: The actual second-insertion energy of the retained horizontal polynomial
-/

/-! ## `integral` -/

section

/-! # The measured squared Frobenius cost of the second rooted insertion -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport ProperRecursion

variable {ι : Type*} [Fintype ι] (σ : ι → BipartiteShape) {d m N : ℕ}

noncomputable def baseField (w : ι→ℝ) (v : Fin m→ Fin d→ℝ) : Mat d :=
  ∑i,w i • (σ i).matrix v

noncomputable def selectedField (w : ι→ℝ) (S : ∀i,Finset (Pattern (σ i) × (Fin 4→ Bool)))
    (v : Fin m→ Fin d→ℝ) : Mat d :=
  ∑ i,w i • ∑ t∈S i,termCoeff (σ i) d m t.1 t.2 • (termShape (σ i) t.1 t.2).matrix v

theorem base_integral_signed (w : ι→ℝ) :
    (∫v : Fin m→ Fin d→ℝ,frobInner (baseField σ w v) (baseField σ w v)
      ∂gaussianSample d m) = energy Finset.univ (fun z : Base σ (d:=d) (m:=m) => integerOutput (baseOutput σ z)) (fun z => w z.1*Real.sqrt (mass (baseOutput σ z).2)) := by
  apply integral_matrix_energy _ (baseOutput σ) (fun z => w z.1)
  intro v p
  simp only [baseField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  change w i * (∑s : Fin (σ i).squares ↪ Fin m,∑c : Fin (σ i).circles ↪ Fin d,
    if c (σ i).left=p.1 ∧ c (σ i).right=p.2 then (σ i).labelingWeight v s c else 0) = _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  change _ = (if (c (σ i).left,c (σ i).right)=p then w i else 0)*basis (place (σ i).index s c) v
  rw [basis_place]
  by_cases h : c (σ i).left=p.1 ∧ c (σ i).right=p.2 <;> simp [Prod.ext_iff,h]

theorem base_integral (w : ι→ℝ) :
    (∫v : Fin m→ Fin d→ℝ,frobInner (baseField σ (fun i=>|w i|) v) (baseField σ (fun i=>|w i|) v)
      ∂gaussianSample d m) = energy Finset.univ (fun z : Base σ (d:=d) (m:=m) => integerOutput (baseOutput σ z)) (baseWeight σ w) :=
  base_integral_signed σ (fun i=>|w i|)

theorem selected_integral (w : ι→ℝ) (S : ∀i,Finset (Pattern (σ i) × (Fin 4→ Bool))) :
    (∫v : Fin m→ Fin d→ℝ,frobInner (selectedField σ w S v) (selectedField σ w S v) ∂gaussianSample d m) =
      energy (Finset.univ.filter (fun x : Raw σ (d:=d) (m:=m) => keptPattern (σ x.1) (S x.1) x.2))
        (fun x => integerOutput (output σ x)) (normalized σ w) := by
  apply integral_matrix_energy _ (output σ) (scalar σ w)
  intro v p
  rw [Finset.sum_filter]
  simp only [selectedField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have he := selected_pattern_entry (σ i) (S i) (w i) v p
  rw [Fintype.sum_sigma] at he
  apply he.trans
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : keptPattern (σ i) (S i) ⟨π,y⟩
  · simp only [ite_eq_left h];rfl
  · simp only [ite_eq_right h]

/-- The complete signed second insertion, with all its finite masks and all physical Gaussian assignments. -/
theorem integral_selected_le (w : ι→ℝ) (S : ∀i,Finset (Pattern (σ i) × (Fin 4→ Bool)))
    (M : ℕ) (hd : 1≤ d) (hN : 1≤ N) (hm : m≤ d^2) (hM : 4≤ M)
    (hσ : ∀i u a,(σ i).index u a+4≤ M) (ha : ∀i,GeometricWord.Admissible (σ i))
    (hs : ∀i,(σ i).squares+1≤ N) (hc : ∀i,(σ i).circles+2≤ N)
    (hb : ∀i π b,(π,b)∈S i → TermValid (σ i) π b → (decorated (σ i) π).shape.left≠(decorated (σ i) π).shape.right →
      let h := secondaryMask (σ i) π b
      h.forward+h.reverse≤3) :
    (∫v : Fin m→ Fin d→ℝ,frobInner (selectedField σ w S v) (selectedField σ w S v) ∂gaussianSample d m) ≤
      (64^2*256*(M:ℝ)^4*(N:ℝ)^6/(d:ℝ))*
        (∫v : Fin m→ Fin d→ℝ,frobInner (baseField σ (fun i => |w i|) v) (baseField σ (fun i => |w i|) v) ∂gaussianSample d m) := by
  rw [selected_integral,base_integral]
  let D := Finset.univ.filter (fun x : Raw σ (d:=d) (m:=m) => keptPattern (σ x.1) (S x.1) x.2)
  let L := energy Finset.univ (fun z : Base σ (d:=d) (m:=m) => integerOutput (baseOutput σ z)) (baseWeight σ w)
  let A := 256*(M:ℝ)^4*(N:ℝ)^6/(d:ℝ)
  let Y := fun x : Raw σ (d:=d) (m:=m) => integerOutput (output σ x)
  have H (h : SecondaryMask) : energy (D.filter (fun x => mask σ x=h)) Y (normalized σ w) ≤ A*L := by
    by_cases he : (D.filter (fun x=>mask σ x=h)).Nonempty
    · obtain ⟨x,hx⟩ := he
      obtain ⟨hxD,hxM⟩ := Finset.mem_filter.mp hx
      have hkept := (Finset.mem_filter.mp hxD).2
      have hB := hb x.1 x.2.1 x.2.2.1 hkept.1 hkept.2.1 hkept.2.2
      exact mask_energy σ w M hd hN hm hM hσ ha hs hc h (hxM ▸ hB) _ (fun y hy =>
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2.1,(Finset.mem_filter.mp hy).2⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp only [energy,Finset.image_empty,Finset.sum_empty]
      exact mul_nonneg (by dsimp [A];positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcard : Fintype.card SecondaryMask=64 := by decide
  have hP := energy_partition D Y (normalized σ w) (mask σ)
  rw [hcard] at hP
  refine hP.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => H h) (Nat.cast_nonneg 64)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat,A,L]
  ring

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end

/-! ## `root` -/

section

/-! # The genuine initial Jacobi residual of the leading derivative family -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport ProperRecursion
  JacobiKernel

variable {d m N : ℕ}

theorem base_integral_domination {ι : Type*} [Fintype ι] (σ : ι → BipartiteShape)
    (w b : ι→ℝ) (C : ℝ) (hw : ∀i,|b i|≤ C*|w i|) :
    (∫v : Fin m→ Fin d→ℝ,frobInner (baseField σ b v) (baseField σ b v) ∂gaussianSample d m) ≤
      C^2*∫v : Fin m→ Fin d→ℝ,frobInner (baseField σ (fun i=>|w i|) v) (baseField σ (fun i=>|w i|) v) ∂gaussianSample d m := by
  rw [base_integral_signed,base_integral]
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro F _
  let E := Finset.univ.filter (fun z : Base σ (d:=d) (m:=m) => integerOutput (baseOutput σ z)=F)
  have h : |∑z∈E,b z.1*Real.sqrt (mass (baseOutput σ z).2)| ≤ C*∑z∈E,baseWeight σ w z := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
    intro z _
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),baseWeight,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw _) (Real.sqrt_nonneg _)
  rw [←mul_pow,←sq_abs (∑z∈E,b z.1*Real.sqrt (mass (baseOutput σ z).2))]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem integrable_frob {X : (Fin m→ Fin d→ℝ)→ Mat d}
    (hX : ∀i j,IsPolyFn (fun v => X v i j)) : Integrable (fun v => frobInner (X v) (X v)) (gaussianSample d m) := by
  simp only [frobInner_eq_sum]
  exact (IsPolyFn.sum _ (fun i _ => IsPolyFn.sum _ (fun j _ => (hX i j).mul (hX i j)))).integrable

theorem integral_frob_add (X Y : (Fin m→ Fin d→ℝ)→ Mat d)
    (hX : ∀ i j,IsPolyFn (fun v => X v i j)) (hY : ∀ i j,IsPolyFn (fun v => Y v i j)) :
    (∫v,frobInner (X v+Y v) (X v+Y v) ∂gaussianSample d m) ≤
       2*(∫v,frobInner (X v) (X v) ∂gaussianSample d m)+2*(∫v,frobInner (Y v) (Y v) ∂gaussianSample d m) := by
  have hi := ((integrable_frob hX).const_mul 2).add ((integrable_frob hY).const_mul 2)
  rw [←integral_const_mul,←integral_const_mul,←integral_add ((integrable_frob hX).const_mul 2) ((integrable_frob hY).const_mul 2)]
  apply integral_mono_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _) hi
  apply Filter.Eventually.of_forall
  intro v
  simp only [Pi.add_apply,frobInner_eq_sum,Matrix.add_apply,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (X v i j-Y v i j)]

noncomputable def leadAbsoluteField (H : FramedCombination) (v : Fin m→ Fin d→ℝ) : Mat d :=
  baseField (fun i : RscLeadIndex H => (rscLeadFrame H i).toShape) (fun i=>|rscLeadCoefficient H d m i|) v

theorem integral_root_residual_le (H : FramedCombination) (hH : ∀τ∈H.support,ProperHorizontalShape τ)
    (γ : ℝ) (hγ : 1/4≤γ) (hd : 1≤ d) (hN : 1≤ N) (hm : m≤ d^2)
    (hcal : (m:ℝ)=γ/2*(d:ℝ)^2) (hlarge : 300*(N:ℝ)≤ d)
    (hs : ∀i,(rscLeadFrame H i).toShape.squares+1≤ N) (hc : ∀i,(rscLeadFrame H i).toShape.circles+2≤ N) :
    (∫v : Fin m→ Fin d→ℝ,frobInner (mpResidual v γ (rscLeadSequence H v) 0)
      (mpResidual v γ (rscLeadSequence H v) 0) ∂gaussianSample d m) ≤
      (2*(64^2*256*10^4*(N:ℝ)^6/(d:ℝ))+2*(13*(N:ℝ)/(d:ℝ))^2)*
        ∫v : Fin m→ Fin d→ℝ,frobInner (leadAbsoluteField H v) (leadAbsoluteField H v) ∂gaussianSample d m := by
  let τ := rscLeadFrame H
  let σ := fun i => (τ i).toShape
  let t := rscLeadRoot H
  let w := rscLeadCoefficient H d m
  let S := fun i => Finset.univ \ rootedLeading (τ i) (t i)
  let b := fun i => w i*rootTermCoeff (τ i) (t i) d m γ (.inr ())
  let X := selectedField σ w S (d:=d) (m:=m)
  let Y := baseField σ b (d:=d) (m:=m)
  let Z := ∫v : Fin m→ Fin d→ℝ,frobInner (leadAbsoluteField H v) (leadAbsoluteField H v) ∂gaussianSample d m
  have he (v : Fin m→ Fin d→ℝ) : mpResidual v γ (rscLeadSequence H v) 0=X v+Y v := by
    rw [rscLeadSequence,mpResidual_familyWrap]
    change _ = (∑i,w i • ∑u∈S i,termCoeff (σ i) d m u.1 u.2 • (termShape (σ i) u.1 u.2).matrix v) +
      ∑i,b i • (σ i).matrix v
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hL,hR,hu⟩ := rscLeadFrame_root_boundary H i
    rw [mpResidual_framedWrap_eq _ _ (t i) hL hR hu,Fintype.sum_sum_type]
    simp only [Fintype.sum_unique,smul_add]
    apply congrArg₂ (·+·) _ (smul_smul ..)
    apply congrArg (w i • ·)
    rw [←Finset.sum_sdiff (Finset.subset_univ (rootedLeading (τ i) (t i)))]
    have hz : ∑i'∈rootedLeading (τ i) (t i),rootTermCoeff (τ i) (t i) d m γ (.inl i') •
        (rootTermShape (τ i) (.inl i')).matrix v = 0 :=
      Finset.sum_eq_zero fun _ h => by rw [rootTermCoeff,ite_eq_left h,zero_smul]
    rw [hz,add_zero]
    exact Finset.sum_congr rfl fun i' hi => by rw [rootTermCoeff,ite_eq_right (Finset.mem_sdiff.mp hi).2];rfl
  have hM := integral_selected_le σ w S 10 hd hN hm (by decide)
    (fun i u a => by have := (rscLeadFrame_metadata H hH i).2.2.1 u a;change (rscLeadFrame H i).toShape.index u a+4≤10;omega)
    (fun i => (rscLeadFrame_metadata H hH i).1) hs hc (fun i π b hp hv hn =>
      secondary_root_budget H hH i π b hv hn (Finset.mem_sdiff.mp hp).2)
  have hN' : 1≤(N:ℝ) := by exact_mod_cast hN
  have hw (i) : |b i|≤(13*(N:ℝ)/(d:ℝ))*|w i| := by
    have hs' : ((τ i).squares:ℝ)≤ N := by exact_mod_cast (show (τ i).squares≤ N by have hh := hs i;change (τ i).squares+1≤ N at hh;omega)
    have hc' : (((τ i).interior+2:ℕ):ℝ) ≤ N := by exact_mod_cast (show (τ i).interior+2≤ N by have hh := hc i;change (τ i).interior+2+2≤ N at hh;omega)
    rw [show |b i|=_ from abs_mul ..,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact abs_wrap_coeff_one_sub_le hcal hγ hN' (by linarith only [hc',hN']) hs' hlarge
  have hY := base_integral_domination (d:=d) (m:=m) σ w b _ hw
  have hXp (i j : Fin d) : IsPolyFn (fun v => X v i j) := by
    simp only [X,selectedField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun a _ => (IsPolyFn.sum _ (fun u _ => ((termShape (σ a) u.1 u.2).matrix_isPolyFn i j).smul _)).smul _
  have hYp (i j : Fin d) : IsPolyFn (fun v => Y v i j) := by
    simp only [Y,baseField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun a _ => ((σ a).matrix_isPolyFn i j).smul _
  simp_rw [he]
  apply (integral_frob_add X Y hXp hYp).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left hY (by norm_num : (0:ℝ)≤2))).trans_eq
    (show 2*((64^2*256*(10:ℝ)^4*(N:ℝ)^6/(d:ℝ))*Z)+2*((13*(N:ℝ)/(d:ℝ))^2*Z)=_ by ring)

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end

/-! ## `absolute` -/

section

/-! # The absolute coefficient family of the actual leading insertion -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport ProperRecursion
  InitialRootedWick.SourcePins InitialWrapHermite HorizontalChainMoments Quantitative OriginalEstimatesProof

variable {d m j : ℕ}

theorem lead_absolute_eq (H : FramedCombination) (v : Fin m→ Fin d→ℝ) :
    leadAbsoluteField H v=∑τ∈H.support,|H τ| • rawLead τ v := by
  unfold leadAbsoluteField baseField
  rw [Fintype.sum_sigma,←Finset.sum_coe_sort H.support]
  apply Finset.sum_congr rfl
  intro τ _
  rw [rawLead,selected_eq_sum,rscLeadTerms,Finset.sum_image (fun _ _ _ _ h => rscLeadPattern_injective _ h),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [rscLeadCoefficient,abs_mul,abs_of_nonneg (coeff_nonneg ..),smul_smul]
  exact congrArg (_ • ·) ((rscLeadFrameIso H _).matrix_eq v)

variable {f : DerivationTree →₀ ℝ}

theorem absolute_trace_le (hj : 2≤ j) (hf : ∀t∈f.support,Cactus.Proper t) :
    (∫v : Fin m→ Fin d→ℝ,((leadAbsoluteField (properHorizontalChain f j) v)^4).trace ∂gaussianSample d m) ≤
      ∑k : Fin 4→ Fin 5,∑x : InitialRootedWick.SourcePins.Raw f j d m,rawTerm k x := by
  let H := properHorizontalChain f j
  let a := fun i : H.support => |H i.val|
  let Z := fun (i : H.support) (v : Fin m→ Fin d→ℝ) => rawLead i.val v
  have hlin (v : Fin m→ Fin d→ℝ) : leadAbsoluteField H v=∑ i : H.support,a i • Z i v := by
    rw [lead_absolute_eq]
    exact (Finset.sum_coe_sort H.support (fun τ=>|H τ| • rawLead τ v)).symm
  change (∫v : Fin m→ Fin d→ℝ, ((leadAbsoluteField H v)^4).trace ∂gaussianSample d m) ≤ _
  simp_rw [hlin]
  rw [integral_finite_sum_trace_pow_eq_words a Z (fun i => rawLead_poly i.val) 4]
  let G := fun (τ : Fin 4→ FramedShape) => initialTraceMass τ (fun _=>false) d m
  have hp : ∀τ∈H.support,ProperHorizontalShape τ := HorizontalSpaceSupport.horizontalSpace_support
    (properHorizontalChain_mem_horizontalSpace f j hf hj)
  refine le_trans (b:=∑t : Fin 4→ H.support,(∏ b,a (t b))*G (fun b=>(t b).val)) ?_ ?_
  · apply Finset.sum_le_sum
    intro t _
    have ht := rawLead_trace_le (d:=d) (m:=m) (fun b=>(t b).val) (fun b=>hp _ (t b).property)
    exact mul_le_mul_of_nonneg_left ht.2 (Finset.prod_nonneg (fun b _=>abs_nonneg (H (t b).val)))
  · exact (chain_pushforward (j:=j) (f:=f) G (fun t => initialTraceMass_nonneg t (fun _=>false) d m)).trans_eq
      (word_price_sum (d:=d) (m:=m) (f:=f) (j:=j))

theorem absolute_frob_of_budget (hj : 2≤ j) (hf : ∀t∈f.support,Cactus.Proper t) {B : ℝ}
    (hbudget : (∑k : Fin 4→ Fin 5,∑x : InitialRootedWick.SourcePins.Raw f j d m,rawTerm k x) ≤ B) :
    let X := leadAbsoluteField (d:=d) (m:=m) (properHorizontalChain f j)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m) ≤ 1+(d:ℝ)*B := by
  intro X
  let H := properHorizontalChain f j
  have hp (i l : Fin d) : IsPolyFn (fun v => X v i l) := by
    simp only [X,leadAbsoluteField,baseField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun u _ => ((rscLeadFrame H u).toShape.matrix_isPolyFn i l).smul _)
  have hs (v) : (X v).IsSymm := by
    change (∑u : RscLeadIndex H,|rscLeadCoefficient H d m u| • (rscLeadFrame H u).toShape.matrix v)ᵀ = _
    rw [Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.transpose_smul]
    apply congrArg (_ • ·)
    obtain ⟨hL,hR,hu⟩ := rscLeadFrame_root_boundary H u
    apply matrix_isSymm_of_index_left_eq
    intro z
    by_cases he : z=rscLeadRoot H u
    · rw [he,hL,hR]
    · rw [(hu z he).1,(hu z he).2]
  have ht := (IsPolyFn.trace_pow hp 4).integrable
  have he (v) : frobInner (X v) (X v) ≤ 1+(d:ℝ)*((X v)^4).trace := by
    have h := GeometricWord.frobInner_pow_le_trace_pow (hs v) 2 (by decide)
    simp only [Nat.reduceSubDiff,pow_one,Nat.reduceMul] at h
    nlinarith only [h,sq_nonneg (frobInner (X v) (X v)-1)]
  apply (integral_mono_of_nonneg (.of_forall (fun _ => frobInner_self_nonneg _))
    ((integrable_const (1:ℝ)).add (ht.const_mul (d:ℝ))) (.of_forall he)).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (ht.const_mul _),integral_const_mul]
  simp only [integral_const,MeasureTheory.probReal_univ,one_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((absolute_trace_le hj hf).trans hbudget) (Nat.cast_nonneg d))

theorem absolute_frob_sqrt_of_budget (hj : 2≤ j) (hf : ∀t∈f.support,Cactus.Proper t) {B : ℝ}
    (hbudget : (∑k : Fin 4→ Fin 5,∑x : InitialRootedWick.SourcePins.Raw f j d m,rawTerm k x) ≤ B) :
    let X := leadAbsoluteField (d:=d) (m:=m) (properHorizontalChain f j)
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m) ≤ Real.sqrt ((d:ℝ)*B) := by
  intro X
  let H := properHorizontalChain f j
  have hp (i l : Fin d) : IsPolyFn (fun v => X v i l) := by
    simp only [X,leadAbsoluteField,baseField,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ (fun u _ => ((rscLeadFrame H u).toShape.matrix_isPolyFn i l).smul _)
  have hs (v) : (X v).IsSymm := by
    change (∑u : RscLeadIndex H,|rscLeadCoefficient H d m u| • (rscLeadFrame H u).toShape.matrix v)ᵀ = _
    rw [Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.transpose_smul]
    apply congrArg (_ • ·)
    obtain ⟨hL,hR,hu⟩ := rscLeadFrame_root_boundary H u
    apply matrix_isSymm_of_index_left_eq
    intro z
    by_cases he : z=rscLeadRoot H u
    · rw [he,hL,hR]
    · rw [(hu z he).1,(hu z he).2]
  let E := fun v => frobInner (X v) (X v)
  have hE : IsPolyFn E := by
    simp only [E,frobInner_eq_sum]
    exact IsPolyFn.sum _ (fun i _ => IsPolyFn.sum _ (fun j _ => (hp i j).mul (hp i j)))
  have hM : (∫v,E v^2 ∂gaussianSample d m) ≤ (d:ℝ)*B := by
    apply (integral_mono (hE.pow 2).integrable ((IsPolyFn.trace_pow hp 4).integrable.const_mul (d:ℝ))
      (fun v => by simpa only [E,Nat.reduceSubDiff,pow_one,Nat.reduceMul] using
        GeometricWord.frobInner_pow_le_trace_pow (hs v) 2 (by decide))).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((absolute_trace_le hj hf).trans hbudget) (Nat.cast_nonneg _)
  have hB := (integral_nonneg (μ:=gaussianSample d m) (fun v=>sq_nonneg (E v))).trans hM
  have he := RemainingScaffold.Progress.InitialInsertion.integral_mul_le_of_square_integral_le (gaussianSample d m)
    (f:=fun _ => (1:ℝ)) (g:=E) (A:=1) (B:=Real.sqrt ((d:ℝ)*B))
    aestronglyMeasurable_const hE.integrable.aestronglyMeasurable (fun _=>zero_le_one) (fun _=>frobInner_self_nonneg _)
    (integrable_const _) (hE.pow 2).integrable zero_le_one (Real.sqrt_nonneg _) (by simp) (by rwa [Real.sq_sqrt hB])
  simpa only [one_mul] using he

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end

/-! ## `polynomial` -/

section

/-! # The actual second-insertion energy of the retained horizontal polynomial -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport ProperRecursion
  JacobiKernel HorizontalMPEvolution InitialRootedWick.SourcePins Quantitative

variable {d m : ℕ}

noncomputable def residualLinear (v : Fin m→ Fin d→ℝ) (γ : ℝ) : FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => ∑p : RscLeadRoot τ.toShape,
    termCoeff τ.toShape d m (rscLeadPattern _ p).1 (rscLeadPattern _ p).2 •
      mpResidual v γ (framedWrap v (rscLeadShape τ.toShape p).toFramed) 0)

theorem residual_linear (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (γ : ℝ) :
    mpResidual v γ (rscLeadSequence H v) 0=residualLinear v γ H := by
  rw [rscLeadSequence,mpResidual_familyWrap,Fintype.sum_sigma]
  simp only [residualLinear,Finsupp.linearCombination_apply,Finsupp.sum]
  rw [←Finset.sum_coe_sort H.support]
  simp only [Finset.smul_sum,smul_smul,rscLeadCoefficient,rscLeadFrame]

theorem residual_integrable (H : FramedCombination) (γ : ℝ) :
    Integrable (fun v : Fin m→ Fin d→ℝ => frobInner (residualLinear v γ H) (residualLinear v γ H)) (gaussianSample d m) := by
  have hh (i k : Fin d) : IsPolyFn (fun v : Fin m→ Fin d→ℝ => residualLinear v γ H i k) := by
    simp_rw [←residual_linear]
    have h₀ := rawLead_family_poly (m:=m) (d:=d) H
    have h₁ (s t : Fin d) : IsPolyFn (fun v : Fin m→ Fin d→ℝ => rscLeadSequence H v 1 s t) := by
      simp only [rscLeadSequence,familyWrap,framedWrap,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      exact IsPolyFn.sum _ fun p _ => ((FramedShape.stem 1 (rscLeadFrame H p)).toShape.matrix_isPolyFn s t).smul _
    simp only [mpResidual,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    simpa only [neg_one_mul,sub_eq_add_neg] using (((offdiagLiftConstraint_isPolyFn_apply h₀ i k).add ((h₁ i k).smul (-1))).add (((h₀ i k).smul (1+γ)).smul (-1)))
  simp only [frobInner_eq_sum]
  exact (IsPolyFn.sum _ (fun i _ => IsPolyFn.sum _ (fun j _ => (hh i j).mul (hh i j)))).integrable

theorem polynomial_residual_energy {D S N : ℕ} {B γ U : ℝ} (hd : 1≤ d) (hm : m≤ d^2)
    (hγ : 1/4≤γ) (hcal : (m:ℝ)=γ/2*(d:ℝ)^2) (hlarge : 300*(N:ℝ)≤ d)
    (b : ℕ→ℝ) (hb : ∀j,|b j|≤ B) (f : DerivationTree→₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hN : 3*(D*S)+6≤ N) (hU : 0≤ U)
    (hraw : ∀j,2≤ j → j≤ D →
      (∑k : Fin 4→ Fin 5,∑x : InitialRootedWick.SourcePins.Raw f j d m,rawTerm k x) ≤ U) :
    let H := properHorizontalPolynomial b D f
    let L := 2*(64^2*256*10^4*(N:ℝ)^6/(d:ℝ))+2*(13*(N:ℝ)/(d:ℝ))^2
    (∫v,frobInner (residualLinear v γ H) (residualLinear v γ H) ∂gaussianSample d m) ≤
      (D+1:ℝ)^2*B^2*(L*(1+(d:ℝ)*U)) := by
  apply polynomial_frob_energy (fun v => residualLinear v γ) b hb f (by positivity) (fun j => residual_integrable _ _)
  intro j hj hD
  let H := properHorizontalChain f j
  have hp : ∀τ∈H.support,ProperHorizontalShape τ :=
    horizontalSpace_support (properHorizontalChain_mem_horizontalSpace f j hf hj)
  have hv (i : RscLeadIndex H) : (rscLeadFrame H i).toShape.vertexCount+2≤ N := by
    have h₁ := (rscLeadFrame_metadata H hp i).2.2.2
    have h₂ := properHorizontalChain_support_vertexCount f S hs j (by omega) i.1.val i.1.property
    have h₃ := Nat.mul_le_mul_right S hD
    omega
  have h₁ (i : RscLeadIndex H) : (rscLeadFrame H i).toShape.squares+1≤ N := by
    have h := hv i
    unfold BipartiteShape.vertexCount at h
    omega
  have h₂ (i : RscLeadIndex H) : (rscLeadFrame H i).toShape.circles+2≤ N := by
    have h := hv i
    unfold BipartiteShape.vertexCount at h
    omega
  simp_rw [←residual_linear]
  exact (integral_root_residual_le H hp γ hγ hd (by omega) hm hcal hlarge h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (absolute_frob_of_budget hj hf (hraw j hj hD)) (by positivity))

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end
