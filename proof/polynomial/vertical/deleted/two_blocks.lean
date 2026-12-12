import proof.polynomial.vertical.deleted.active_fourth
import proof.polynomial.vertical.fresh.pin_transfer
import proof.initial.ridge_receiver_moment

/-!
# Two blocks

This module collects the following parts, each in its own section:

- `selected`: Centered active-row lift of a random independent passive source
- `two_fresh`: Two independently selected fresh row measurements in the first Gram mode
- `two_blocks`: Reapplying the Gaussian row measurement on a disjoint fresh block
-/

/-! ## `selected` -/

section

/-! # Centered active-row lift of a random independent passive source -/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open Progress.InitialInsertion OriginalEstimatesProof FreshQuadraticGate CompressedLiftGram
variable {d m n k : ℕ}

noncomputable def centeredMeasuredSum (A : Mat d) (v : RowStat d k) : Mat d :=
  ∑r : Fin k,activeSummand A (v r)

private theorem centered_sum_poly (A : Mat d) : polyEntries (centeredMeasuredSum (k:=k) A) := by
  intro i j
  simp only [centeredMeasuredSum,Matrix.sum_apply]
  exact IsPolyFn.sum _ (fun r _ => activeSummand_poly A r i j)

theorem centered_sum_squared (hd : 0< d) (hk : k≤ d^2) (A : Mat d)
    (hs : A.IsSymm) (hz : ∀i,A i i=0) :
    (∫v : RowStat d k,‖centeredMeasuredSum A v‖^2 ∂gaussianSample d k)≤
      Real.sqrt (2^45/(d:ℝ))*frobInner A A := by
  let Z := centeredMeasuredSum (k:=k) A
  have hp : polyEntries Z := centered_sum_poly A
  have hc := continuous_polynomial_matrix Z hp
  have hsZ (v) : (Z v).IsSymm := by
    change (∑r : Fin k,activeSummand A (v r))ᵀ=_
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl (fun r _ => ((measuredRow_symm A (v r)).sub (hs.smul _)).eq)
  have h4 := centered_measured_rows_fourth hd A hs hz (Finset.univ : Finset (Fin k)) (by simpa)
  have hm := (integral_mono (integrable_polynomial_matrix_norm_pow Z hp 4) (IsPolyFn.trace_pow hp 4).integrable
    (fun v => norm_even_le_symmetric_trace (hsZ v) (by decide : 0<2))).trans h4
  let B := Real.sqrt (2^45/(d:ℝ))*frobInner A A
  have hb : 0≤ B := mul_nonneg (Real.sqrt_nonneg _) (frobInner_self_nonneg _)
  have hb2 : B^2=(2^45/(d:ℝ))*(frobInner A A)^2 := by
    dsimp only [B]; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h := integral_mul_le_of_square_integral_le (gaussianSample d k)
    (f:=fun _ => (1:ℝ)) (g:=fun v => ‖Z v‖^2) (A:=1) (B:=B)
    aestronglyMeasurable_const (hc.norm.pow 2).aestronglyMeasurable (fun _ => zero_le_one)
    (fun _ => sq_nonneg _) (integrable_const _) (by simpa only [←pow_mul] using integrable_polynomial_matrix_norm_pow Z hp 4)
    zero_le_one hb (by simp) (by rw [hb2];simpa only [←pow_mul] using hm)
  simpa only [one_mul] using h

theorem selected_centered_measured_energy (hd : 0< d) (hk : k≤ d^2) (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m)
    (hef : ∀ a b,e a≠f b) (Y : RowStat d n → Mat d) (pY : polyEntries Y)
    (hs : ∀w,(Y w).IsSymm) (hz : ∀w i,Y w i i=0) :
    let X := fun v : RowStat d m => centeredMeasuredSum (Y (fun i => v (e i))) (fun j => v (f j))
    Integrable (fun v => ‖X v‖^2) (gaussianSample d m) ∧
    (∫v,‖X v‖^2 ∂gaussianSample d m)≤ Real.sqrt (2^45/(d:ℝ))*(∫w,frobInner (Y w) (Y w) ∂gaussianSample d n) := by
  intro X
  let hp := selected_blocks_preserving (d:=d) e f hef
  let Z := fun t : RowStat d n × RowStat d k => ‖centeredMeasuredSum (Y t.1) t.2‖^2
  have cY := continuous_polynomial_matrix Y pY
  have hZ : Continuous Z := by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [centeredMeasuredSum,Matrix.sum_apply,activeSummand,measuredRow,offdiagRow,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    apply continuous_finsetSum
    intro r _
    split <;> fun_prop
  have hB (t) := centered_sum_squared hd hk (Y t) (hs t) (hz t)
  have ht := ((poly_frob pY pY).integrable.const_mul (Real.sqrt (2^45/(d:ℝ)))).mono'
    hZ.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (.of_forall fun t => by rw [Real.norm_of_nonneg (integral_nonneg fun v => sq_nonneg _)];exact hB t)
  have hint : Integrable Z ((gaussianSample d n).prod (gaussianSample d k)) := by
    apply (integrable_prod_iff hZ.aestronglyMeasurable).mpr
    simpa only [Z,Real.norm_of_nonneg (sq_nonneg _)] using
      And.intro (Filter.Eventually.of_forall fun t => integrable_polynomial_matrix_norm_pow _ (centered_sum_poly (k:=k) (Y t)) 2) ht
  refine ⟨by simpa only [Function.comp_def] using hp.integrable_comp_of_integrable hint,?_⟩
  have he := integral_map (μ:=gaussianSample d m) (f:=Z) hp.measurable.aemeasurable hZ.aestronglyMeasurable
  rw [hp.map_eq,integral_prod Z hint] at he
  exact he.symm.le.trans ((integral_mono ht ((poly_frob pY pY).integrable.const_mul _) hB).trans_eq (integral_const_mul _ _))

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `two_fresh` -/

section

/-! # Two independently selected fresh row measurements in the first Gram mode -/
open Matrix MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProductVariance CompressedLiftGram OriginalEstimatesProof PhysicalReceiverMoments FreshQuadraticGate
variable {d n k : ℕ}

noncomputable def measuredSum (A : Mat d) (v : RowStat d n) : Mat d := ∑r,measuredRow A (v r)

theorem measuredSum_centered (A : Mat d) (v : RowStat d n) :
    measuredSum A v=centeredMeasuredSum A v+((n:ℝ)*(2/(d:ℝ)^2)) • A := by
  simp only [measuredSum,centeredMeasuredSum,activeSummand,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℝ n,smul_smul,sub_add_cancel]

theorem measuredSum_symm (A : Mat d) (v : RowStat d n) : (measuredSum A v).IsSymm := by
  change (∑r,measuredRow A (v r))ᵀ=_
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl (fun r _ => (measuredRow_symm A (v r)).eq)

theorem measuredSum_diag (A : Mat d) (v : RowStat d n) (i : Fin d) : measuredSum A v i i=0 := by
  simp [measuredSum,Matrix.sum_apply,measuredRow,offdiagRow,offdiagProjection_apply,SeedAlgebra.seedOffDiag]

theorem measuredSum_poly (A : Mat d) : polyEntries (n:=n) (measuredSum A) := by
  intro i j
  simp only [measuredSum,Matrix.sum_apply]
  exact IsPolyFn.sum _ (fun r _ => measured_poly A r i j)

theorem measuredSum_frob (hd : 0< d) (hn : n≤ d^2) (A : Mat d) (sa : A.IsSymm) (hz : ∀i,A i i=0) :
    (∫v : RowStat d n,frobInner (measuredSum A v) (measuredSum A v) ∂gaussianSample d n) ≤ 8200*frobInner A A := by
  let f := activeSummand A
  let Y := centeredMeasuredSum (k:=n) A
  let α := (n:ℝ)*(2/(d:ℝ)^2)
  have fc : Continuous f := (continuous_measuredRow A).sub continuous_const
  have hi : iIndepFun (fun r (v : RowStat d n) => f (v r)) (gaussianSample d n) :=
    iIndepFun_pi (fun _ => fc.aemeasurable)
  have h := (centered_row_sum_moments (fun r (v : RowStat d n) => f (v r)) (activeSummand_poly A)
    (fun _ v => (measuredRow_symm A _).sub (sa.smul _)) hi (activeSummand_zero A sa hz)
    (mul_nonneg (by positivity) (frobInner_self_nonneg A)) (activeSummand_test hd A sa hz)
    (activeSummand_frob hd A sa hz) (activeSummand_fourth hd A sa hz) Finset.univ).1
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hn' : (n:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hn
  have hα : α≤2 := by dsimp only [α];rw [←mul_div_assoc,div_le_iff₀ (by positivity)];linarith only [hn']
  have hα0 : 0≤α := by dsimp only [α];positivity
  have hc : (∫v,frobInner (Y v) (Y v) ∂gaussianSample d n)≤4096*frobInner A A := by
    apply h.trans
    simp only [Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ (d:ℝ)^2*d*((4096/(d:ℝ)^3)*frobInner A A) := by gcongr;exact mul_nonneg (by positivity) (frobInner_self_nonneg A)
      _ = _ := by field_simp
  have pY : polyEntries Y := by
    intro i j
    dsimp only [Y,centeredMeasuredSum]
    simp only [Matrix.sum_apply]
    exact IsPolyFn.sum _ (fun r _ => activeSummand_poly A r i j)
  have hpoint (v : RowStat d n) : frobInner (measuredSum A v) (measuredSum A v) ≤
      2*(frobInner (Y v) (Y v)+α^2*frobInner A A) := by
    rw [measuredSum_centered]
    simp only [frobInner_eq_sum,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    change (∑i,∑j,(Y v i j+α*A i j)*(Y v i j+α*A i j)) ≤ _
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by nlinarith only [sq_nonneg (Y v i j-α*A i j)]))
  have hbound := integral_mono (poly_frob (measuredSum_poly A) (measuredSum_poly A)).integrable
    (((poly_frob pY pY).add (IsPolyFn.const (α^2*frobInner A A))).smul 2).integrable hpoint
  rw [integral_const_mul,integral_add (poly_frob pY pY).integrable (integrable_const _),integral_const,probReal_univ,one_smul] at hbound
  have hα2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα0 hα 2) (frobInner_self_nonneg A)
  linarith only [hbound,hc,hα2]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `two_blocks` -/

section

/-! # Reapplying the Gaussian row measurement on a disjoint fresh block -/
open Matrix MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open OriginalEstimatesProof FreshQuadraticGate CompressedLiftGram
variable {d m n k l : ℕ}

/-- Join the passive source rows and the first active block before testing
on a further block disjoint from both. -/
noncomputable def joinRows (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m) (ef : ∀i j,e i≠f j) : Fin (n+k) ↪ Fin m :=
  finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim e f,by
    intro a b h
    cases a with
    | inl a => cases b with
      | inl b => exact congrArg _ (e.injective h)
      | inr b => exact (ef a b h).elim
    | inr a => cases b with
      | inl b => exact (ef b a h.symm).elim
      | inr b => exact congrArg _ (f.injective h)⟩

theorem joinRows_left (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m) (ef : ∀i j,e i≠f j) (a : Fin n) :
    joinRows e f ef (finSumFinEquiv (.inl a))=e a := by simp [joinRows];rfl

theorem joinRows_right (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m) (ef : ∀i j,e i≠f j) (a : Fin k) :
    joinRows e f ef (finSumFinEquiv (.inr a))=f a := by simp [joinRows];rfl

theorem poly_select (e : Fin n → Fin m) {F : RowStat d n → ℝ} (h : IsPolyFn F) :
    IsPolyFn (fun v : RowStat d m => F (fun i => v (e i))) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨MvPolynomial.rename (fun x : Fin n × Fin d => (e x.1,x.2)) P,?_⟩
  intro v
  rw [MvPolynomial.eval_rename]
  exact hP _

private theorem measured_stat_poly {S : RowStat d m → Mat d} (pS : polyEntries S)
    (f : Fin k → Fin m) : polyEntries (fun v => measuredSum (S v) (fun j => v (f j))) := by
  intro i j
  simp only [measuredSum,Matrix.sum_apply,measuredRow,offdiagRow,offdiagProjection_apply,SeedAlgebra.seedOffDiag,
    Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  apply IsPolyFn.sum _
  intro r _
  have hpoly : IsPolyFn (fun v : RowStat d m => v (f r) ⬝ᵥ (S v *ᵥ v (f r))) := by
    apply IsPolyFn.sum _
    intro a _
    exact (IsPolyFn.coord (f r) a).mul (IsPolyFn.sum (Finset.univ : Finset (Fin d)) (fun b _ => (pS a b).mul (IsPolyFn.coord (f r) b)))
  split <;> first | exact hpoly.mul (IsPolyFn.const _) | exact hpoly.mul ((IsPolyFn.coord (f r) i).mul (IsPolyFn.coord (f r) j))

theorem selected_measured_sum_frob (hd : 0< d) (hk : k≤ d^2) (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m)
    (ef : ∀i j,e i≠f j) (Y : RowStat d n → Mat d) (pY : polyEntries Y)
    (hs : ∀w,(Y w).IsSymm) (hz : ∀w i,Y w i i=0) :
    let X := fun v : RowStat d m => measuredSum (Y (fun i => v (e i))) (fun j => v (f j))
    (∫v,frobInner (X v) (X v) ∂gaussianSample d m)≤8200*∫w,frobInner (Y w) (Y w) ∂gaussianSample d n := by
  intro X
  let F := fun t : RowStat d n × RowStat d k => measuredSum (Y t.1) t.2
  let φ := fun v : RowStat d m => (fun i => v (e i),fun j => v (f j))
  let hp := selected_blocks_preserving (d:=d) e f ef
  have pX : polyEntries X := measured_stat_poly (fun i j => poly_select e (pY i j)) f
  have cY := continuous_polynomial_matrix Y pY
  have cF : Continuous F := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [F,measuredSum,Matrix.sum_apply,measuredRow,offdiagRow,offdiagProjection_apply,
      SeedAlgebra.seedOffDiag,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    apply continuous_finsetSum
    intro r _
    split <;> fun_prop
  have cQ : Continuous (fun t => frobInner (F t) (F t)) := by simp only [frobInner_eq_sum];fun_prop
  have hi : Integrable (fun t => frobInner (F t) (F t)) ((gaussianSample d n).prod (gaussianSample d k)) :=
    (hp.integrable_comp cQ.aestronglyMeasurable).mp (poly_frob pX pX).integrable
  have hm := integral_map (μ:=gaussianSample d m) (f:=fun t => frobInner (F t) (F t)) hp.measurable.aemeasurable cQ.aestronglyMeasurable
  rw [hp.map_eq,integral_prod _ hi] at hm
  rw [←integral_const_mul]
  apply hm.symm.le.trans
  exact integral_mono hi.integral_prod_left ((poly_frob pY pY).integrable.const_mul 8200) (fun t => measuredSum_frob hd hk (Y t) (hs t) (hz t))

noncomputable def joinedMeasured (Y : RowStat d n → Mat d) (v : RowStat d (n+k)) : Mat d :=
  measuredSum (Y (fun i => v (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin k)))) (fun j => v (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin k)))

theorem joinedMeasured_poly (Y : RowStat d n → Mat d) (pY : polyEntries Y) : polyEntries (joinedMeasured (k:=k) Y) :=
  measured_stat_poly (fun i j => poly_select _ (pY i j)) _

theorem selected_twice_measured_centered (hd : 0< d) (hk : k≤ d^2) (hl : l≤ d^2)
    (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m) (g : Fin l ↪ Fin m)
    (ef : ∀i j,e i≠f j) (eg : ∀i j,e i≠g j) (fg : ∀i j,f i≠g j)
    (Y : RowStat d n → Mat d) (pY : polyEntries Y) (hs : ∀w,(Y w).IsSymm) (hz : ∀w i,Y w i i=0) :
    let X := fun v : RowStat d m => measuredSum (Y (fun i => v (e i))) (fun j => v (f j))
    (∫v,‖centeredMeasuredSum (X v) (fun r => v (g r))‖^2 ∂gaussianSample d m)≤
      Real.sqrt (2^45/(d:ℝ))*(8200*∫w,frobInner (Y w) (Y w) ∂gaussianSample d n) := by
  intro X
  let e' := joinRows e f ef
  let F := joinedMeasured (k:=k) Y
  have h (v : RowStat d m) : F (fun i => v (e' i))=X v := by simp only [F,X,e',joinedMeasured,joinRows_left,joinRows_right]
  have hdis (i : Fin (n+k)) (j) : e' i≠g j := by
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
    cases a with
    | inl a => simpa only [e',joinRows_left] using eg a j
    | inr a => simpa only [e',joinRows_right] using fg a j
  have pF := joinedMeasured_poly (k:=k) Y pY
  have hF := selected_centered_measured_energy hd hl e' g hdis F pF
    (fun t => measuredSum_symm _ _) (fun t => measuredSum_diag _ _)
  dsimp only at hF
  simp_rw [h] at hF
  apply hF.2.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hp := gaussianSample_select_measurePreserving (d:=d) e'
  have hm := integral_map (μ:=gaussianSample d m) (f:=fun v => frobInner (F v) (F v)) hp.measurable.aemeasurable (poly_frob pF pF).continuous.aestronglyMeasurable
  rw [hp.map_eq] at hm
  simp_rw [h] at hm
  exact hm.le.trans (selected_measured_sum_frob hd hk e f ef Y pY hs hz)


theorem selected_twice_measured_difference (hd : 0< d) (hk : k≤ d^2) (hl : l≤ d^2)
    (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m) (g : Fin l ↪ Fin m)
    (ef : ∀i j,e i≠f j) (eg : ∀i j,e i≠g j) (fg : ∀i j,f i≠g j)
    (Y : RowStat d n → Mat d) (pY : polyEntries Y) (hs : ∀w,(Y w).IsSymm) (hz : ∀w i,Y w i i=0) :
    let P := fun v : RowStat d m => Y (fun i => v (e i))
    let X := fun v : RowStat d m => measuredSum (P v) (fun j => v (f j))
    let Z := fun v : RowStat d m => measuredSum (X v) (fun r => v (g r))
    let a := (l:ℝ)*(2/(d:ℝ)^2)
    let b := (k:ℝ)*(2/(d:ℝ)^2)
    (∫v,‖Z v-(a*b) • P v‖^2 ∂gaussianSample d m)≤
      16408*Real.sqrt (2^45/(d:ℝ))*(∫w,frobInner (Y w) (Y w) ∂gaussianSample d n) := by
  intro P X Z a b
  let J (v : RowStat d m) := centeredMeasuredSum (P v) (fun j => v (f j))
  let U (v : RowStat d m) := centeredMeasuredSum (X v) (fun j => v (g j))
  have hx (v : RowStat d m) : X v=J v+b • P v := measuredSum_centered _ _
  have hz' (v : RowStat d m) : Z v=U v+a • X v := measuredSum_centered _ _
  have hpoint (v : RowStat d m) : ‖Z v-(a*b) • P v‖^2≤2*(‖U v‖^2+a^2*‖J v‖^2) := by
    have hmat : Z v-(a*b) • P v = U v+a • J v := by rw [hz',hx,smul_add,smul_smul];abel
    rw [hmat]
    have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (U v) (a • J v)) 2
    rw [norm_smul,Real.norm_eq_abs] at ht
    nlinarith only [ht,sq_nonneg (‖U v‖-abs a*‖J v‖),sq_abs a]
  have pP : polyEntries P := fun i j => poly_select _ (pY i j)
  have pX : polyEntries X := measured_stat_poly pP f
  have pZ : polyEntries Z := measured_stat_poly pX g
  have pU : polyEntries U := by
    intro i j
    have h (v) : U v i j=Z v i j+(-a)*X v i j := by rw [hz',Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
    simp_rw [h]
    exact (pZ i j).add ((pX i j).smul _)
  have iU := integrable_polynomial_matrix_norm_pow U pU 2
  obtain ⟨iJ,hJ⟩ := selected_centered_measured_energy hd hk e f ef Y pY hs hz
  have hU := selected_twice_measured_centered hd hk hl e f g ef eg fg Y pY hs hz
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have ha : a≤2 := by dsimp only [a];rw [←mul_div_assoc,div_le_iff₀ (by positivity)];linarith only [show (l:ℝ)≤(d:ℝ)^2 by exact_mod_cast hl]
  have ha0 : 0≤ a := by dsimp [a];positivity
  have hF : 0≤∫w,frobInner (Y w) (Y w) ∂gaussianSample d n := integral_nonneg fun _ => frobInner_self_nonneg _
  have hC : 0≤ Real.sqrt (2^45/(d:ℝ)) := Real.sqrt_nonneg _
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => sq_nonneg _) ((iU.add (iJ.const_mul (a^2))).const_mul 2)
    (Filter.Eventually.of_forall hpoint)).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add iU (iJ.const_mul (a^2)),integral_const_mul]
  have ha2 := pow_le_pow_left₀ ha0 ha 2
  have hb := mul_le_mul ha2 hJ (integral_nonneg fun _ => sq_nonneg _) (show (0:ℝ)≤2^2 by norm_num)
  linarith only [hU,hb]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
