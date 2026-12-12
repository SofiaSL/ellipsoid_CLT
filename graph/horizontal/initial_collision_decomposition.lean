import graph.horizontal.varying_chain_moment_domination
import graph.horizontal.space_support
import graph.fixed.word
import graph.norm.weighted_tail
import graph.vertical.mp_collision_recurrence
import graph.backtrack_leading_covariance
import graph.norm.correction
import graph.horizontal.mp_signed_graph_telescope
import graph.vertical.initial.entry_count

/-!
# Initial collision decomposition

This module collects the following parts, each in its own section:

- `source_fixed_word_bound`: A fixed mixed horizontal source word has a dimension-free moment
- `source_norm_moment`: Genuine moments of arbitrary horizontal combinations
- `weighted_source_moment`: Weighted horizontal inputs and the genuine used-row correction
- `initial_collision_decomposition`: The actual initial forcing split before collision counting
-/

/-! ## `source_fixed_word_bound` -/

section

/-! # A fixed mixed horizontal source word has a dimension-free moment

The source word may have a different number of proper children in each
position. All children are flattened in their actual order and the genuine
fixed-word theorem is applied once to their total cost.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalSourceMoments
open Quantitative ProperRecursion HorizontalSpaceSupport HorizontalChainMoments
open OriginalEstimatesProof.CorePhysical

theorem integral_proper_tree_list_trace_le {d m R : ℕ} (ts : List DerivationTree)
    (hts : ts≠[]) (hd : 0< d) (hproper : ∀ t∈ts,Cactus.Proper t)
    (hcost : (ts.map DerivationTree.cost).sum≤ R)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0≤γ) (hγ1 : γ≤1)
    (hsmall : (fixedWordCoreBase R : ℝ)/d≤1/2) :
    (∫ v : Fin m → Fin d → ℝ,
      (ts.map (fun t => (Cactus.encode t).toShape.matrix v)).prod.trace ∂gaussianSample d m)≤
      (d : ℝ)*4^ts.length := by
  have hsum : (∑ i : Fin ts.length,(ts.get i).cost)=(ts.map DerivationTree.cost).sum := by
    simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using
      congrArg (fun l : List DerivationTree => (l.map DerivationTree.cost).sum) (List.ofFn_get ts)
  have hb := integral_fixed_proper_word_trace_le ts.get (List.length_pos_iff_ne_nil.mpr hts) hd
    (fun i => hproper _ (List.get_mem _ _)) (hsum.le.trans hcost) hcal hγ hγ1 hsmall
  have hrepr (v : Fin m → Fin d → ℝ) :
      List.ofFn (fun i => (Cactus.encode (ts.get i)).toShape.matrix v)=
      ts.map (fun t => (Cactus.encode t).toShape.matrix v) := by
    simpa only [List.map_ofFn,Function.comp_def] using
      congrArg (List.map (fun t => (Cactus.encode t).toShape.matrix v)) (List.ofFn_get ts)
  simpa only [hrepr] using hb

/-- A source representation with a positive dependent child count. -/
theorem properHorizontalShape_exists_succ {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    ∃ n : ℕ,∃ ts : Fin (n+1) → DerivationTree,
      (∀ i,Cactus.Proper (ts i)) ∧
      τ=FramedShape.chain (List.ofFn (fun i => Cactus.encode (ts i))) := by
  obtain ⟨j,hj,ts,hp,he⟩ := hτ
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  exact ⟨n,ts,hp,he⟩

/-- Every mixed word of actual horizontal source shapes has a single
four-per-source-vertex Gaussian trace bound. -/
theorem integral_horizontal_source_word_trace_le {d m k Dv : ℕ}
    (τ : Fin k → FramedShape) (hk : 0< k) (hd : 0< d)
    (hproper : ∀ a,ProperHorizontalShape (τ a))
    (hsize : ∀ a,(τ a).toShape.vertexCount≤ Dv)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0≤γ) (hγ1 : γ≤1)
    (hsmall : (fixedWordCoreBase (k*Dv) : ℝ)/d≤1/2) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun a => (τ a).toShape.matrix v)).prod.trace ∂gaussianSample d m)≤
      (d : ℝ)*4^(k*Dv) := by
  classical
  choose n ts hp he using fun a => properHorizontalShape_exists_succ (hproper a)
  have hcost (a : Fin k) : (∑ b,(ts a b).cost)≤ Dv := by
    have hs : (τ a).squares=∑ b,(ts a b).cost := by
      rw [he a]
      simp only [FramedShape.chain_squares,List.map_ofFn,List.sum_ofFn,
        Function.comp_def,Cactus.encode_squares]
    have hv := hsize a
    simp only [BipartiteShape.vertexCount,FramedShape.toShape_squares] at hv
    omega
  let L : List DerivationTree := (List.ofFn (fun a => List.ofFn (ts a))).flatten
  have hLcost : (L.map DerivationTree.cost).sum=∑ a,∑ b,(ts a b).cost := by
    simp only [L,List.map_flatten,List.map_ofFn,List.sum_flatten,List.sum_ofFn,Function.comp_def]
  have hLlen : L.length=∑ a : Fin k,(n a+1) := by
    simp only [L,List.length_flatten,List.map_ofFn,List.length_ofFn,List.sum_ofFn,Function.comp_def]
  have hLpos : 0< L.length := by
    rw [hLlen]
    exact Finset.sum_pos (fun (a : Fin k) _ => Nat.succ_pos (n a))
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
  have hLproper : ∀ t∈L,Cactus.Proper t := by
    intro t ht
    obtain ⟨l,hl,ht⟩ := List.mem_flatten.mp ht
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp ht
    exact hp a b
  have hcostall : (L.map DerivationTree.cost).sum≤ k*Dv := by
    rw [hLcost]
    exact (Finset.sum_le_sum (fun a _ => hcost a)).trans_eq (by simp)
  have hlen : L.length≤ k*Dv := by
    apply le_trans _ hcostall
    rw [hLlen,hLcost]
    apply Finset.sum_le_sum
    intro (a : Fin k) _
    calc
      n a+1 = ∑ _b : Fin (n a+1),1 := by simp
      _ ≤ ∑ b,(ts a b).cost := Finset.sum_le_sum (fun b _ => (ts a b).cost_pos)
  have hprod (v : Fin m → Fin d → ℝ) :
      (L.map (fun t => (Cactus.encode t).toShape.matrix v)).prod=
        (List.ofFn (fun a => (List.ofFn (fun b => (Cactus.encode (ts a b)).toShape.matrix v)).prod)).prod := by
    simp only [L,List.map_flatten,List.prod_flatten,List.map_ofFn,Function.comp_def]
  have hdom := integral_varying_chainProduct_trace_le (d := d) (m := m) n
    (fun a b => Cactus.encode (ts a b))
  have hbase := integral_proper_tree_list_trace_le L (List.length_pos_iff_ne_nil.mp hLpos) hd
    hLproper hcostall hcal hγ hγ1 hsmall
  have hdom' : (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun a => (τ a).toShape.matrix v)).prod.trace ∂gaussianSample d m)≤
      ∫ v : Fin m → Fin d → ℝ,
      (L.map (fun t => (Cactus.encode t).toShape.matrix v)).prod.trace ∂gaussianSample d m := by
    simp_rw [he,hprod]
    exact hdom
  exact (hdom'.trans hbase).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤4) hlen) (Nat.cast_nonneg d))

end EllipsoidFitting.Graph.HorizontalSourceMoments

end

/-! ## `source_norm_moment` -/

section

/-! # Genuine moments of arbitrary horizontal combinations

Only the original finite coefficient L1 sum is paid. Each expanded mixed
word is bounded after releasing its literal cross-child injectivity, and
whole-horizontal-space symmetry supplies the even operator-norm moment.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalSourceMoments
open Quantitative ProperRecursion HorizontalSpaceSupport HorizontalChainMoments
open OriginalEstimatesProof OriginalEstimatesProof.CorePhysical VerticalMPCollision

private theorem evaluateFramed_eq_supported_sum {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    evaluateFramed v H=∑ τ : H.support,H τ.val • τ.val.toShape.matrix v := by
  simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum]
  symm
  simpa only [Finset.univ_eq_attach] using H.support.sum_attach
    (fun τ => H τ • τ.toShape.matrix v)

/-- Every original mixed source word is charged once, even when its child
count varies from position to position. -/
theorem abs_integral_horizontal_trace_pow_le {d m k Dv : ℕ}
    (H : FramedCombination) (hk : 0< k) (hd : 0< d)
    (hproper : ∀ τ∈H.support,ProperHorizontalShape τ)
    (hsize : ∀ τ∈H.support,τ.toShape.vertexCount ≤ Dv)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsmall : (fixedWordCoreBase (k*Dv) : ℝ)/d ≤ 1/2) :
    |∫ v : Fin m → Fin d → ℝ,(evaluateFramed v H^k).trace ∂gaussianSample d m| ≤ (d : ℝ)*(finiteCoefficientL1 H*4^Dv)^k := by
  classical
  let moment (word : Fin k → H.support) : ℝ :=
    ∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i => (word i).val.toShape.matrix v)).prod.trace ∂gaussianSample d m
  have hm0 (word : Fin k → H.support) : 0 ≤ moment word :=
    integral_graphProduct_trace_nonneg (fun i => (word i).val.toShape)
  have hm (word : Fin k → H.support) : moment word ≤ (d : ℝ)*4^(k*Dv) :=
    integral_horizontal_source_word_trace_le (fun i => (word i).val) hk hd
      (fun i => hproper _ (word i).property) (fun i => hsize _ (word i).property)
      hcal hγ hγ1 hsmall
  have hL : (∑ τ : H.support,|H τ.val|)=finiteCoefficientL1 H := by
    simpa only [finiteCoefficientL1,Finsupp.sum,Finset.univ_eq_attach] using
      H.support.sum_attach (fun τ => |H τ|)
  have hcoeff : (∑ word : Fin k → H.support,∏ i,|H (word i).val|)=
      (finiteCoefficientL1 H)^k := by
    calc
      _ = ∏ _i : Fin k,∑ τ : H.support,|H τ.val| :=
        (Fintype.prod_sum (fun (_i : Fin k) (τ : H.support) => |H τ.val|)).symm
      _ = _ := by simp only [hL,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp_rw [evaluateFramed_eq_supported_sum]
  rw [integral_finite_sum_trace_pow_eq_words (fun τ : H.support => H τ.val)
    (fun τ v => τ.val.toShape.matrix v) (fun τ => τ.val.toShape.matrix_isPolyFn) k]
  change |∑ word : Fin k → H.support,(∏ i,H (word i).val)*moment word| ≤ _
  calc
    _ ≤ ∑ word : Fin k → H.support,|(∏ i,H (word i).val)*moment word| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ word : Fin k → H.support,(∏ i,|H (word i).val|)*((d : ℝ)*4^(k*Dv)) := by
      apply Finset.sum_le_sum
      intro word _
      rw [abs_mul,Finset.abs_prod,abs_of_nonneg (hm0 word)]
      exact mul_le_mul_of_nonneg_left (hm word) (Finset.prod_nonneg (fun i _ => abs_nonneg _))
    _ = (finiteCoefficientL1 H)^k*((d : ℝ)*4^(k*Dv)) := by rw [←Finset.sum_mul,hcoeff]
    _ = _ := by rw [mul_pow,←pow_mul,Nat.mul_comm Dv k];ring

/-- A dimension-free norm moment for every actual horizontal input, with
its original coefficient budget rather than a child-pool coefficient norm. -/
theorem integral_horizontalSpace_norm_even_le {d m q Dv : ℕ}
    (H : FramedCombination) (hH : H∈horizontalSpace) (hd : 0< d) (hq : 0< q)
    (hsize : ∀ τ∈H.support,τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : finiteCoefficientL1 H ≤ A)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsmall : (fixedWordCoreBase ((2*q)*Dv) : ℝ)/d ≤ 1/2) :
    (∫ v : Fin m → Fin d → ℝ,‖evaluateFramed v H‖^(2*q) ∂gaussianSample d m) ≤ (d : ℝ)*(A*4^Dv)^(2*q) := by
  have hTrace : Integrable (fun v : Fin m → Fin d → ℝ =>
      (evaluateFramed v H^(2*q)).trace) (gaussianSample d m) :=
    (IsPolyFn.trace_pow (evaluateFramed_isPolyFn H) (2*q)).integrable
  have hnorm := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun v : Fin m → Fin d → ℝ => pow_nonneg (norm_nonneg (evaluateFramed v H)) (2*q)))
    hTrace (Filter.Eventually.of_forall (fun v => norm_even_le_symmetric_trace
      (evaluateFramed_horizontalSpace_isSymm v H hH) hq))
  have htrace := abs_integral_horizontal_trace_pow_le H (by omega : 0<2*q) hd
    (horizontalSpace_support hH) hsize hcal hγ hγ1 hsmall
  exact ((hnorm.trans (le_abs_self _)).trans htrace).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (finiteCoefficientL1_nonneg H) (by positivity))
      (mul_le_mul_of_nonneg_right hA (by positivity)) _) (Nat.cast_nonneg d))

end EllipsoidFitting.Graph.HorizontalSourceMoments

end

/-! ## `weighted_source_moment` -/

section

/-! # Weighted horizontal inputs and the genuine used-row correction

A scalar weight invariant under source-transpose isomorphism preserves
symmetry of the evaluated horizontal span. Membership of the reweighted
formal combination in horizontalSpace is neither asserted nor needed.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalSourceMoments
open Quantitative ProperRecursion HorizontalSpaceSupport HorizontalJoin OriginalEstimatesProof
open OriginalEstimatesProof.CorePhysical

noncomputable def weightedSourceCombination (w : FramedShape → ℝ) (H : FramedCombination) :
    FramedCombination := ∑ τ∈H.support,Finsupp.single τ (w τ*H τ)

noncomputable def weightedHorizontalEvaluation {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (w : FramedShape → ℝ) : FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => w τ • τ.toShape.matrix v)

theorem evaluate_weightedSourceCombination {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (w : FramedShape → ℝ) (H : FramedCombination) :
    evaluateFramed v (weightedSourceCombination w H)=weightedHorizontalEvaluation v w H := by
  unfold weightedSourceCombination
  rw [map_sum]
  simp only [evaluateFramed,Finsupp.linearCombination_single]
  simp only [weightedHorizontalEvaluation,Finsupp.linearCombination_apply,Finsupp.sum,smul_smul,mul_comm]

theorem weightedSourceCombination_support (w : FramedShape → ℝ) (H : FramedCombination) :
    (weightedSourceCombination w H).support⊆H.support := by
  intro τ hτ
  by_contra h
  apply Finsupp.mem_support_iff.mp hτ
  simp only [weightedSourceCombination,Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro σ hσ
  simp only [Finsupp.single_apply,ite_eq_right (show σ≠τ by intro he;subst σ;exact h hσ)]

theorem weightedSourceCombination_l1_le (w : FramedShape → ℝ) (H : FramedCombination)
    {W : ℝ} (hw : ∀ τ∈H.support,|w τ| ≤ W) :
    finiteCoefficientL1 (weightedSourceCombination w H) ≤ W*finiteCoefficientL1 H := by
  apply (finiteCoefficientL1_sum_le H.support (fun τ => Finsupp.single τ (w τ*H τ))).trans
  simp only [finiteCoefficientL1_single,abs_mul]
  calc
    _ ≤ ∑ τ∈H.support,W*|H τ| := Finset.sum_le_sum (fun τ hτ =>
      mul_le_mul_of_nonneg_right (hw τ hτ) (abs_nonneg _))
    _ = _ := by rw [←Finset.mul_sum];rfl

/-- The symmetry is proved directly on the original horizontal span by
reversing each generator, without a weighted-span membership assumption. -/
theorem weightedHorizontalEvaluation_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (w : FramedShape → ℝ)
    (hw : ∀ ν μ : FramedShape,BipartiteShape.Iso ν.toShape.transpose μ.toShape → w ν=w μ)
    (H : FramedCombination) (hH : H∈horizontalSpace) :
    (weightedHorizontalEvaluation v w H).IsSymm := by
  apply Submodule.span_induction
    (p := fun H _ => (weightedHorizontalEvaluation v w H).IsSymm) ?_ ?_ ?_ ?_ hH
  · rintro H ⟨f,j,_,_,rfl⟩
    have he : weightedHorizontalEvaluation v w (properHorizontalChain f j)=
        weightedHorizontalWord f w j v := by
      simp only [properHorizontalChain,map_sum,weightedHorizontalEvaluation,
        Finsupp.linearCombination_single,weightedHorizontalWord_eq_sum,smul_smul]
    rw [he]
    exact weightedHorizontalWord_isSymm_of_transposeIso f w hw j v
  · simpa only [map_zero] using (Matrix.isSymm_zero : (0 : Mat d).IsSymm)
  · intro H G _ _ hH hG
    rw [map_add]
    exact hH.add hG
  · intro c H _ hH
    rw [map_smul]
    exact hH.smul c

/-- The original coefficient L1 budget is preserved under a bounded source
weight. A separate direct symmetry proof is sufficient for norm moments. -/
theorem integral_weightedHorizontal_norm_even_le {d m q Dv : ℕ}
    (H : FramedCombination) (hH : H∈horizontalSpace) (hd : 0< d) (hq : 0< q)
    (hsize : ∀ τ∈H.support,τ.toShape.vertexCount ≤ Dv)
    (w : FramedShape → ℝ) {W A γ : ℝ} (hW : 0 ≤ W)
    (hw : ∀ τ∈H.support,|w τ| ≤ W)
    (hsymm : ∀ v : Fin m → Fin d → ℝ,(weightedHorizontalEvaluation v w H).IsSymm)
    (hA : finiteCoefficientL1 H ≤ A)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsmall : (fixedWordCoreBase ((2*q)*Dv) : ℝ)/d ≤ 1/2) :
    (∫ v : Fin m → Fin d → ℝ,‖weightedHorizontalEvaluation v w H‖^(2*q)
      ∂gaussianSample d m) ≤ (d : ℝ)*(W*A*4^Dv)^(2*q) := by
  let G := weightedSourceCombination w H
  have hsub : G.support⊆H.support := weightedSourceCombination_support w H
  have hG : finiteCoefficientL1 G ≤ W*A :=
    (weightedSourceCombination_l1_le w H hw).trans (mul_le_mul_of_nonneg_left hA hW)
  have he (v : Fin m → Fin d → ℝ) : evaluateFramed v G=weightedHorizontalEvaluation v w H :=
    evaluate_weightedSourceCombination v w H
  have htrace := abs_integral_horizontal_trace_pow_le G (by omega : 0<2*q) hd
    (fun τ hτ => horizontalSpace_support hH τ (hsub hτ))
    (fun τ hτ => hsize τ (hsub hτ)) hcal hγ hγ1 hsmall
  have hTrace : Integrable (fun v : Fin m → Fin d → ℝ => (evaluateFramed v G^(2*q)).trace)
      (gaussianSample d m) := (IsPolyFn.trace_pow (evaluateFramed_isPolyFn G) (2*q)).integrable
  have hnorm := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun v : Fin m → Fin d → ℝ => pow_nonneg (norm_nonneg (evaluateFramed v G)) (2*q)))
    hTrace (Filter.Eventually.of_forall (fun v => norm_even_le_symmetric_trace
      (by rw [he];exact hsymm v) hq))
  have hb := ((hnorm.trans (le_abs_self _)).trans htrace).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (finiteCoefficientL1_nonneg G) (by positivity))
      (mul_le_mul_of_nonneg_right hG (by positivity)) _) (Nat.cast_nonneg d))
  simpa only [he] using hb

/-- The literal number of occupied source rows is a transpose-invariant
weight, so its actual weighted evaluation is symmetric. -/
theorem squareWeightedHorizontal_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) (hH : H∈horizontalSpace) :
    (weightedHorizontalEvaluation v (fun τ => (τ.squares : ℝ)) H).IsSymm := by
  apply weightedHorizontalEvaluation_isSymm v _ ?_ H hH
  intro ν μ e
  have hs := Fintype.card_congr e.square
  simp only [Fintype.card_fin] at hs
  change ν.squares=μ.squares at hs
  exact_mod_cast hs

/-- Genuine used-row compensation, with the two original boundary orientations. -/
noncomputable def usedRowCorrection {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) : Mat d :=
  ((d : ℝ)^2)⁻¹ • (weightedHorizontalEvaluation v (fun τ => (τ.squares : ℝ)) H+
    (weightedHorizontalEvaluation v (fun τ => (τ.squares : ℝ)) H).transpose)

theorem usedRowCorrection_eq_sum {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) : usedRowCorrection v H=
      ∑ τ∈H.support,H τ • (((τ.squares : ℝ)/(d : ℝ)^2) •
        (τ.toShape.matrix v+(τ.toShape.matrix v).transpose)) := by
  simp only [usedRowCorrection,weightedHorizontalEvaluation,Finsupp.linearCombination_apply,
    Finsupp.sum,Matrix.transpose_sum,Matrix.transpose_smul,Finset.smul_sum,
    smul_add,smul_smul,Finset.sum_add_distrib,div_eq_mul_inv]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro τ hτ <;> congr 1 <;> ring

/-- The finite used-row correction is dimension-small at its actual source
moment radius; no symmetry or membership of a reweighted formal H is assumed. -/
theorem integral_usedRowCorrection_norm_even_le {d m q Dv : ℕ}
    (H : FramedCombination) (hH : H∈horizontalSpace) (hd : 0< d) (hq : 0< q)
    (hsize : ∀ τ∈H.support,τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : finiteCoefficientL1 H ≤ A)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsmall : (fixedWordCoreBase ((2*q)*Dv) : ℝ)/d ≤ 1/2) :
    (∫ v : Fin m → Fin d → ℝ,‖usedRowCorrection v H‖^(2*q) ∂gaussianSample d m) ≤
      (d : ℝ)*(2*(Dv : ℝ)*A*4^Dv/(d : ℝ)^2)^(2*q) := by
  have hweight (τ : FramedShape) (hτ : τ∈H.support) : |(τ.squares : ℝ)| ≤ Dv := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show τ.squares ≤ Dv from by
      have hs := hsize τ hτ
      simp only [BipartiteShape.vertexCount,FramedShape.toShape_squares] at hs
      omega)
  have hb := integral_weightedHorizontal_norm_even_le H hH hd hq hsize
    (fun τ => (τ.squares : ℝ)) (Nat.cast_nonneg Dv) hweight
    (fun v => squareWeightedHorizontal_isSymm v H hH) hA hcal hγ hγ1 hsmall
  have he (v : Fin m → Fin d → ℝ) : usedRowCorrection v H=
      (2/(d : ℝ)^2) • weightedHorizontalEvaluation v (fun τ => (τ.squares : ℝ)) H := by
    have hs := (squareWeightedHorizontal_isSymm v H hH).eq
    simp only [usedRowCorrection,hs,←two_smul ℝ,smul_smul,div_eq_mul_inv]
    congr 1
    ring
  simp_rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2/(d : ℝ)^2),mul_pow]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hb (pow_nonneg (by positivity : (0 : ℝ) ≤ 2/(d : ℝ)^2) _)).trans_eq
  have hbase : (2/(d : ℝ)^2)*((Dv : ℝ)*A*4^Dv)=2*(Dv : ℝ)*A*4^Dv/(d : ℝ)^2 := by ring
  calc
    _ = (d : ℝ)*((2/(d : ℝ)^2)^(2*q)*((Dv : ℝ)*A*4^Dv)^(2*q)) := by ring
    _ = (d : ℝ)*(((2/(d : ℝ)^2)*((Dv : ℝ)*A*4^Dv))^(2*q)) :=
      congrArg (fun x : ℝ => (d : ℝ)*x) (mul_pow _ _ _).symm
    _ = _ := by rw [hbase]

end EllipsoidFitting.Graph.HorizontalSourceMoments

end

/-! ## `initial_collision_decomposition` -/

section

/-! # The actual initial forcing split before collision counting

The deterministic occupied-row correction is identified with the dimension-
small matrix whose moments are proved separately. The remaining positive
sum retains the literal five marked Hermite sectors and original H weights.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open InitialWrapHermite HorizontalSourceMoments VerticalMPCollision ProperRecursion

noncomputable def horizontalPositiveInitialCollision {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ τ∈H.support,H τ • positiveInitialSum τ v

/-- No source decomposition or reweighted-horizontal membership is required:
the equality holds for the original arbitrary finite combination. -/
theorem horizontalInitialLiftError_eq_usedRow_sub_positive {d m : ℕ}
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    horizontalInitialLiftError H v = usedRowCorrection v H-
      horizontalPositiveInitialCollision H v := by
  rw [usedRowCorrection_eq_sum]
  simp only [horizontalInitialLiftError,horizontalPositiveInitialCollision,
    compensatedWrapCollision_eq_marked_terms,smul_sub,Finset.sum_sub_distrib,neg_sub]

/-- The two quantities that remain to be bounded are the actual marked
positive sum and the already controlled finite used-row correction. -/
theorem norm_horizontalInitialLiftError_le {d m : ℕ}
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    ‖horizontalInitialLiftError H v‖ ≤ ‖usedRowCorrection v H‖+
      ‖horizontalPositiveInitialCollision H v‖ := by
  rw [horizontalInitialLiftError_eq_usedRow_sub_positive]
  exact norm_sub_le _ _

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
