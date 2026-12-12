import graph.horizontal.stem_variance
import graph.vertical.tail_variance
import graph.size_witness
import graph.semicircle.recurrence
import graph.sharpened_truncation

/-! # Degree-uniform second moment of a genuine proper horizontal chain

Wrapping a word at a new root injects its oriented boundary isomorphisms into
the rooted isomorphisms counted by the proper-tree orbit bound. The extra root
costs a factor two once for the entire word. -/

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative BipartiteShape FramedShape

namespace TerminalChain

variable {f : DerivationTree →₀ ℝ} {j : ℕ}
private abbrev Word (f : DerivationTree →₀ ℝ) (j : ℕ) := Fin j → f.support
private noncomputable def parts (a : Word f j) := List.ofFn (fun i => Cactus.encode (a i).val)
private noncomputable def frame (a : Word f j) := FramedShape.chain (parts a)
private def root (a : Word f j) := DerivationTree.node 0 (List.ofFn (fun i => (a i).val))
private def cost (a : Word f j) := ∑ i, (a i).val.cost

private theorem root_cost (a : Word f j) : (root a).cost = cost a+1 := by
  simp [root,cost,DerivationTree.cost_node,List.map_ofFn,List.sum_ofFn,Function.comp_def,Nat.add_comm]

private theorem root_wrap (hj : 0< j) (a : Word f j) : Cactus.encode (root a)=(frame a).wrap :=
  encode_assembled_nonempty f 0 j hj a

private theorem root_injective : Function.Injective (@root f j) := by
  intro a b h
  have hh := List.ofFn_injective (DerivationTree.node.inj h).2
  funext i; exact Subtype.ext (congrFun hh i)

private theorem root_proper (hj : 2≤ j) (hf : ∀ t ∈ f.support, Cactus.Proper t) (a : Word f j) :
    Cactus.Proper (root a) := by
  apply Cactus.Proper.branch
  · simpa only [List.length_ofFn] using hj
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact hf _ (a i).property

private theorem nonempty_parts (hj : 0< j) (a : Word f j) : parts a ≠ [] := by
  intro h; have hh := congrArg List.length h
  simp [parts] at hh; omega

private theorem regular (hj : 0< j) (a : Word f j) : (frame a).RegularColumns := by
  apply chain_regularColumns (nonempty_parts hj a)
  intro τ hτ
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hτ
  exact Cactus.encode_regularColumns _

private theorem index_bound (a : Word f j) : ∀ s c, (frame a).toShape.index s c ≤ 2 := by
  have h : (frame a).BoundedIndex := by
    apply chain_boundedIndex
    intro τ hτ
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hτ
    exact Cactus.encode_boundedIndex _
  exact fun s c => h s c

private theorem square_incident (hj : 0< j) (a : Word f j) :
    ∀ s, ∃ c, (frame a).toShape.index s c ≠ 0 := by
  have hi : (frame a).SquareIncidence := by
    apply chain_squareIncidence (nonempty_parts hj a)
    intro τ hτ
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hτ
    exact Cactus.encode_squareIncidence _
  intro s
  obtain ⟨c,hc,he⟩ := hi s s.isLt
  have hs : (s:ℕ)<(frame a).squares := s.isLt
  exact ⟨⟨c,hc⟩, by simpa [FramedShape.value, FramedShape.toShape, hs, hc] using he⟩

private theorem circle_incident (hj : 0< j) (a : Word f j) :
    ∀ c, ∃ s, (frame a).toShape.index s c ≠ 0 := by
  intro c
  have h := regular hj a c
  have hc : (c:ℕ) < (frame a).interior + 2 := c.isLt
  change (frame a).column c = _ at h
  have hpos : 0 < (frame a).column c := by rw [h]; split_ifs <;> omega
  obtain ⟨s,_,hs⟩ := Finset.sum_pos_iff.mp hpos
  exact ⟨s, by simpa [FramedShape.value, FramedShape.toShape, s.isLt, hc] using hs.ne'⟩

private theorem word_circles (hj : 0< j) (a : Word f j) :
    (frame a).toShape.circles = 2*cost a+1 := by
  have ht := horizontalChain_vertexCount f j hj a
  have hs : (frame a).toShape.squares = cost a := horizontalChain_squares f j a
  change (frame a).toShape.squares + (frame a).toShape.circles = 3 * cost a + 1 at ht
  omega

private theorem word_norm (hj : 0< j) (a : Word f j) (d : ℕ) :
    (frame a).toShape.hermiteNorm d = (2:ℝ)^(root a).leafCount/(d:ℝ)^(4*cost a) := by
  have h₂ : (frame a).secondCount = (root a).leafCount := by
    have h := Cactus.encode_indexTwoCount (root a)
    change (Cactus.encode (root a)).secondCount = _ at h
    simpa only [root_wrap hj a, wrap_secondCount] using h
  have hdeg := fourierDegree_eq (regular hj a)
  have hcir := word_circles hj a
  change (frame a).interior+2 = _ at hcir
  rw [BipartiteShape.hermiteNorm_eq_two_pow _ (index_bound a), hdeg]
  change (2:ℝ)^(frame a).secondCount * (1/(d:ℝ))^(2*(frame a).interior+2) = _
  rw [h₂, show 2*(frame a).interior+2=4*cost a by omega, _root_.one_div_pow, mul_one_div]

private theorem covariance_le (hj : 0< j) (a b : Word f j) {d m : ℕ} (hd : 0< d)
    {γ : ℝ} (hγ : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) :
    covarianceKernel (frame a).toShape (frame b).toShape d m ≤
      (Fintype.card (Iso (Cactus.encode (root a)).toShape (Cactus.encode (root b)).toShape):ℝ) *
      (2:ℝ)^(root a).leafCount * (γ/2)^(cost a) := by
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hlabel := (frame a).toShape.card_labeling_le d m
  have hs : (frame a).toShape.squares = cost a := horizontalChain_squares f j a
  conv_rhs at hlabel => rw [hs, word_circles hj a]
  have hlabelR : (Fintype.card ((frame a).toShape.Labeling d m):ℝ) ≤
      (m:ℝ)^(cost a)*(d:ℝ)^(2*cost a+1) := by exact_mod_cast hlabel
  have hcount : Fintype.card (Iso (frame a).toShape (frame b).toShape) ≤
      Fintype.card (Iso (Cactus.encode (root a)).toShape (Cactus.encode (root b)).toShape) := by
    rw [root_wrap hj a, root_wrap hj b, RootedStemPayload.wrapIso_card_eq]
    omega
  rw [covarianceKernel_eq _ _ (index_bound a) (index_bound b) (square_incident hj a) (circle_incident hj a)
    (square_incident hj b) (circle_incident hj b)]
  let C : ℝ := Fintype.card (Iso (Cactus.encode (root a)).toShape (Cactus.encode (root b)).toShape)
  calc
    _ ≤ (m:ℝ)^(cost a)*(d:ℝ)^(2*cost a+1)*C*(frame a).toShape.hermiteNorm d/d := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hlabelR (Nat.cast_le.mpr hcount)
        (Nat.cast_nonneg _) (by positivity)) ((frame a).toShape.hermiteNorm_nonneg d)
    _ = C * (2:ℝ)^(root a).leafCount * ((m:ℝ)/(d:ℝ)^2)^(cost a) := by
      rw [word_norm hj, div_pow, ← pow_mul]
      simp only [pow_add,pow_one,pow_mul']
      field_simp [hdR]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hγ _) (by dsimp [C]; positivity)

private theorem covariance_row_le {d m : ℕ} (hd : 0< d) {γ : ℝ}
    (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 2≤ j)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (a : Word f j) :
    (∑ b : Word f j, covarianceKernel (frame a).toShape (frame b).toShape d m) ≤
      2*γ^(cost a) := by
  let I (b : Word f j) := Fintype.card (Iso (Cactus.encode (root a)).toShape (Cactus.encode (root b)).toShape)
  have hc := Cactus.proper_family_iso_count (root a) root root_injective (root_proper hj hf)
  have hsum : (∑ b, I b) * 2^(root a).leafCount ≤ 2^(cost a+1) := by
    rw [←root_cost]
    convert hc using 2
    apply Finset.sum_congr rfl
    intro b hb
    exact Iso.card_comm _ _
  have hcR : (∑ b, (I b:ℝ)) * (2:ℝ)^(root a).leafCount ≤ 2^(cost a+1) := by exact_mod_cast hsum
  calc
    _ ≤ ∑ b : Word f j, (I b:ℝ)*2^(root a).leafCount*(γ/2)^(cost a) :=
      Finset.sum_le_sum (fun b _ => covariance_le (by omega) a b hd hcal)
    _ = (∑ b, (I b:ℝ)) * 2^(root a).leafCount * (γ/2)^(cost a) := by simp only [Finset.sum_mul]
    _ ≤ (2:ℝ)^(cost a+1)*(γ/2)^(cost a) := mul_le_mul_of_nonneg_right hcR (by positivity)
    _ = 2*γ^(cost a) := by rw [pow_succ, mul_right_comm, ← mul_pow]; ring_nf

private theorem covariance_row_positive {d m : ℕ} (hd : 0< d) {γ : ℝ}
    (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 0< j)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (a : Word f j) :
    (∑ b : Word f j, covarianceKernel (frame a).toShape (frame b).toShape d m) ≤
      2*γ^(cost a) := by
  by_cases h : 2≤ j
  · exact covariance_row_le hd hγ hcal h hf a
  have hj' : j=1 := by omega
  subst j
  let t := fun a : Word f 1 => (a 0).val
  have hinj : Function.Injective t := by
    intro a b h
    funext i
    fin_cases i
    exact Subtype.ext h
  have he (b : Word f 1) : frame b = Cactus.encode (t b) := by
    simp [frame,parts,t,List.ofFn_succ,FramedShape.chain]
  have hcost : cost a = (t a).cost := by simp [cost,t]
  simp_rw [he,hcost]
  apply le_trans (Cactus.covarianceKernel_encode_row_le Finset.univ t a d m hd hγ hcal ?_)
  · linarith only [pow_nonneg hγ (t a).cost]
  · rw [← Finset.sum_mul]
    convert Cactus.proper_family_iso_count (t a) t hinj (fun b => hf _ (b 0).property) using 2
    apply Finset.sum_congr rfl
    intro b hb
    exact Iso.card_comm _ _

/-- Geometry of one native source or tail for its labeled Fourier expansion. -/
theorem word_fourier_geometry (hj : 0 < j) (a : Fin j → f.support) :
    let τ := (FramedShape.chain (List.ofFn (fun i => Cactus.encode (a i).val))).toShape
    (∀ u v, τ.index u v ≤ 2) ∧ (∀ u, ∃ v, τ.index u v ≠ 0) ∧
    (∀ v, ∃ u, τ.index u v ≠ 0) ∧
    τ.squares = (∑ i, (a i).val.cost) ∧ τ.circles = 2*(∑ i, (a i).val.cost)+1 :=
  ⟨index_bound a,square_incident hj a,circle_incident hj a,
    horizontalChain_squares f j a,word_circles hj a⟩

/-- Bounded shape-dependent weights multiply the signed word's second moment
by their squared supremum, including for a single child. -/
theorem weighted_word_second_moment {d m : ℕ} (hd : 0< d) {γ : ℝ}
    (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (j : ℕ) (hj : 0< j) (w : FramedShape → ℝ) {B : ℝ} (hB : 0≤ B)
    (hw : ∀ a : Fin j → f.support,
      |w (FramedShape.chain (List.ofFn (fun i => Cactus.encode (a i).val)))| ≤ B) :
    (∑ i : Fin d, ∑ k : Fin d, ∫ v : Fin m → Fin d → ℝ,
      (∑ a : Fin j → f.support,
        ((∏ l, f (a l).val)*w (FramedShape.chain (List.ofFn (fun l => Cactus.encode (a l).val)))) *
        (FramedShape.chain (List.ofFn (fun l => Cactus.encode (a l).val))).toShape.matrix v i k)^2
        ∂gaussianSample d m)/d ≤ 2*(VerticalTailVariance.orderedMass γ f)^j*B^2 := by
  let c := fun a : Word f j => ∏ i, f (a i).val
  have h := combination_second_moment_le Finset.univ (fun a : Word f j => c a*w (frame a))
    (fun a => (frame a).toShape) d m (fun a => 2*γ^(cost a)) (fun a _ => index_bound a)
    (fun a _ => square_incident hj a) (fun a _ => circle_incident hj a)
    (fun a _ => covariance_row_positive hd hγ hcal hj hf a)
  apply h.trans
  have hm : (∑ t : f.support, γ^t.val.cost*(f t.val)^2) = VerticalTailVariance.orderedMass γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
  rw [←hm,Fintype.sum_pow,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow,mul_pow]
  have hab := (sq_le_sq₀ (abs_nonneg _) hB).mpr (hw a)
  rw [sq_abs] at hab
  change (w (frame a))^2 ≤ B^2 at hab
  change (c a)^2 * (w (frame a))^2 * (2*γ^(cost a)) ≤ 2*(γ^(cost a)*(c a)^2)*B^2
  linarith only [mul_le_mul_of_nonneg_left hab
    (show 0 ≤ 2*γ^(cost a)*(c a)^2 by positivity)]

/-- The covariance row estimate applies with an arbitrary signed weight for each
ordered word. In particular it can retain the exact squared mass of a selected
part of the word family. -/
theorem arbitrary_word_second_moment {d m j : ℕ} (hd : 0 < d) {γ : ℝ}
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hj : 0 < j) (a : (Fin j → f.support) → ℝ) :
    (∑ i : Fin d, ∑ k : Fin d, ∫ v : Fin m → Fin d → ℝ,
      (∑ w : Fin j → f.support, a w *
        (FramedShape.chain (List.ofFn (fun l => Cactus.encode (w l).val))).toShape.matrix v i k)^2
        ∂gaussianSample d m)/d ≤
      ∑ w : Fin j → f.support, (a w)^2 * (2*γ^(∑ l, (w l).val.cost)) :=
  combination_second_moment_le Finset.univ a (fun w => (frame w).toShape) d m
    (fun w => 2*γ^(cost w)) (fun w _ => index_bound w)
    (fun w _ => square_incident hj w) (fun w _ => circle_incident hj w)
    (fun w _ => covariance_row_positive hd hγ hcal hj hf w)

/-- The exact second moment of the signed, injectively evaluated chain is bounded
by twice the degree-th power of the children's ordered squared mass. -/
theorem chain_energy_le {d m : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (j : ℕ) (hj : 2 ≤ j) :
    (∫ v, frobInner (evaluateFramed v (properHorizontalChain f j))
      (evaluateFramed v (properHorizontalChain f j)) ∂gaussianSample d m) / d ≤
      2*(VerticalTailVariance.orderedMass γ f)^j := by
  let H := properHorizontalChain f j
  let c (a : Word f j) := ∏ i, f (a i).val
  have he (v : Fin m → Fin d → ℝ) (i k : Fin d) :
      evaluateFramed v H i k = ∑ a : Word f j, c a * (frame a).toShape.matrix v i k := by
    simp only [H, properHorizontalChain, map_sum, evaluateFramed, Finsupp.linearCombination_single,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, c, frame, parts]
  have hint (i k : Fin d) := ((OriginalEstimatesProof.evaluateFramed_isPolyFn H i k (m := m)).pow 2).integrable
  have heq : (∫ v, frobInner (evaluateFramed v H) (evaluateFramed v H) ∂gaussianSample d m) =
      ∑ i, ∑ k, ∫ v, (evaluateFramed v H i k)^2 ∂gaussianSample d m := by
    simp only [frobInner_eq_sum, ←sq]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun k _ => hint i k))
    · exact fun i _ => integrable_finsetSum _ (fun k _ => hint i k)
  change (∫ v, frobInner (evaluateFramed v H) (evaluateFramed v H) ∂gaussianSample d m) / d ≤ _
  rw [heq]
  simp_rw [he]
  have h := weighted_word_second_moment hd hγ hcal f hf j (by omega) (fun _ => 1)
    (B:=1) (by norm_num) (fun _ => by norm_num)
  simpa only [mul_one, one_pow,c,frame,parts] using h

/-- At every positive dimension and any nonlinear arity, the actual retained
terminal matrix exceeds radius `d` with probability at most `2/d`. -/
theorem retained_terminal_norm_failure {d m : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1=0)
    (hvar : leadingVariance γ (retained c L D S) ≤ 1) (j : ℕ) (hj : 2 ≤ j) :
    gaussianSample d m {v | (d:ℝ) < ‖evaluateFramed v (properHorizontalChain (retained c L D S) j)‖} ≤
      ENNReal.ofReal (2/(d:ℝ)) := by
  let f := retained c L D S
  let H := properHorizontalChain f j
  let A := fun v : Fin m → Fin d → ℝ => evaluateFramed v H
  let E := {v | (d:ℝ)^2 ≤ frobInner (A v) (A v)}
  let μ := gaussianSample d m
  have hdR : (0:ℝ)< d := by exact_mod_cast hd
  have hmass : VerticalTailVariance.orderedMass γ f ≤ 1 := by
    rw [retained_leadingVariance_eq c L D S hc γ] at hvar
    exact hvar
  have hnonneg : 0 ≤ VerticalTailVariance.orderedMass γ f := Finset.sum_nonneg (fun _ _ => by positivity)
  have hsecond := chain_energy_le hd hγ hcal f (retained_support_proper c L D S hc) j hj
  have hb : (∫ v, frobInner (A v) (A v) ∂μ) ≤ 2*(d:ℝ) := by
    apply (div_le_iff₀ hdR).mp
    exact hsecond.trans (by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hnonneg hmass) (by norm_num : (0:ℝ)≤2))
  have hint : Integrable (fun v => frobInner (A v) (A v)) μ := by
    simp only [frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ =>
      ((OriginalEstimatesProof.evaluateFramed_isPolyFn H i k).pow 2).integrable))
  have hsub : {v | (d:ℝ) < ‖A v‖} ⊆ E := by
    intro v hv
    change (d:ℝ) < ‖A v‖ at hv
    have hs := OriginalEstimatesProof.evaluateFramed_horizontal_isSymm f j v
    have hq : ¬QFBound (A v) d := by
      intro hQ
      apply not_lt_of_ge _ hv
      have hsa : IsSelfAdjoint (A v) := (Matrix.isHermitian_iff_isSymm.mpr hQ.1).isSelfAdjoint
      rw [← cfc_id ℝ (A v) hsa]
      apply norm_cfc_le hdR.le
      intro x hx
      simpa only [id_eq, Real.norm_eq_abs] using abs_le.mpr (spectrum_subset_Icc_of_QFBound hQ hx)
    have h := (pow_lt_trace_of_not_QFBound (q := 1) hs hdR.le (by decide) hq).le
    change (d:ℝ)^2 ≤ ((A v)ᵀ * A v).trace
    rw [show (A v)ᵀ=A v from hs.eq, ←pow_two]
    exact h
  have hmark : (d:ℝ)^2*μ.real E ≤ ∫ v, frobInner (A v) (A v) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall (fun _ => frobInner_self_nonneg _)) hint _
  calc
    _ ≤ μ E := measure_mono hsub
    _ = ENNReal.ofReal (μ.real E) := (ofReal_measureReal (measure_ne_top μ _)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hh := hmark.trans hb
      apply (le_div_iff₀ hdR).mpr
      exact (mul_le_mul_iff_left₀ hdR).mp (by nlinarith only [hh])

end TerminalChain
end EllipsoidFitting.Graph.ProperRecursion
