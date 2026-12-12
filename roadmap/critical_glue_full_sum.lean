import roadmap.critical_glue_block_projection
import roadmap.critical_glue_root_cost_tail
import roadmap.critical_glue_row_structure_average
import roadmap.critical_glue_kernel_cost_energy

/-!
# Critical glue full sum

This module collects the following parts, each in its own section:

- `critical_glue_block_projection_sampling`: Projected reconstruction gains a factor of total tree cost
- `critical_glue_bin_projection`: Clean-column reconstruction on a range of tree costs
- `critical_glue_double_clean_energy`: Operator energy after reserving both columns and root rows
- `critical_glue_band_panel_price`: Cost dependence of the column panel in one contracted cost band
- `critical_glue_band_energy`: Operator second moment of a band of one-shared-row contractions
- `critical_glue_full_sum`: Full-cutoff one-shared-row contraction from dyadic bounds
-/

/-! ## `critical_glue_block_projection_sampling` -/

section

/-! # Projected reconstruction gains a factor of total tree cost

At the selected column-block size the incidence count, divided by the
clean reconstruction multiplicity, is at most 64 R. In mean square the
one-block reconstruction factor is therefore at most 2048 R³. -/

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
variable {d m : ℕ}

theorem clean_glue_projection_sampling (d R : ℕ) (hR : 1≤ R) (hfit : 2*R≤ d) :
    let l := glueBlockSize d R
    (d-1).choose (l-1)≤64*R*(d-2*R).choose (l-2) := by
  intro l
  have hl : 2≤ l := Nat.le_add_left 2 _
  have hd : 0< d := by omega
  have hinc : d*(d-1).choose (l-1)=d.choose l*l := by
    simpa only [Nat.sub_add_cancel (show 1≤ d by omega),Nat.sub_add_cancel (show 1≤ l by omega)]
      using Nat.add_one_mul_choose_eq (d-1) (l-1)
  have hS := clean_glue_sampling_loss d R hR hfit
  have hlR := glue_panel_size_mul_cost hfit
  apply Nat.le_of_mul_le_mul_left (c:=d) _ hd
  calc
    _ = d.choose l*l := hinc
    _ ≤ (32*R^2*(d-2*R).choose (l-2))*l := Nat.mul_le_mul_right l hS
    _ = 32*R*(l*R)*(d-2*R).choose (l-2) := by ring
    _ ≤ 32*R*(2*d)*(d-2*R).choose (l-2) := by gcongr
    _ = _ := by ring

theorem clean_glue_projection_sampling_sq (d R : ℕ) (hR : 1≤ R) (hfit : 2*R≤ d) :
    let l := glueBlockSize d R
    (d-1).choose (l-1)*d.choose l≤2048*R^3*((d-2*R).choose (l-2))^2 := by
  intro l
  exact (Nat.mul_le_mul (clean_glue_projection_sampling d R hR hfit) (clean_glue_sampling_loss d R hR hfit)).trans_eq (by ring)

private theorem block_off (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (hp : i∉I ∨ j∉I) : cleanGlueBlockField f a P I v i j=0 :=
  ite_eq_right (fun h => hp.elim (fun hi => hi h.1) (fun hj => hj h.2))

/-- Pointwise transfer of uniform clean column-block bounds. -/
theorem clean_glue_projected_uniform (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → glueOverlap z ∧ z.1.val.cost+z.2.1.val.cost=R)
    (hR : 1≤ R) (hfit : 2*R≤ d) (v : Fin m → Fin d → ℝ) {r : ℝ} (hr : 0≤ r)
    (hE : ∀I : Finset (Fin d),I.card=glueBlockSize d R → ‖cleanGlueBlockField f a P I v‖≤ r) :
    ‖glueSector f a P 0 v‖ ≤ 64*(R:ℝ)*r := by
  let l := glueBlockSize d R
  let c := (d-2*R).choose (l-2)
  have hl : 2≤ l := Nat.le_add_left 2 _
  have hld : l≤ d := by dsimp only [l,glueBlockSize]; have := Nat.div_le_self (d-2) (4*R); omega
  have hc : (0:ℝ)< c := by
    have hs := clean_glue_sampling_loss d R hR hfit
    change d.choose l≤32*R^2*c at hs
    have hp := Nat.choose_pos hld
    exact_mod_cast (show 0< c by by_contra! h; rw [show c=0 by omega,mul_zero] at hs;omega)
  have H := clean_block_projection_norm d l (fun I => cleanGlueBlockField f a P I v) hr
    (fun I hI => hE I (Finset.mem_powersetCard.mp hI).2) (fun I _ => block_off f a P I v)
  rw [clean_glue_block_reconstruction f a P R hP l hl,norm_smul,Real.norm_natCast] at H
  have hinc : ((d-1).choose (l-1):ℝ)≤64*(R:ℝ)*c := by exact_mod_cast clean_glue_projection_sampling d R hR hfit
  apply le_of_mul_le_mul_left (a:=(c:ℝ)) _ hc
  exact H.trans ((mul_le_mul_of_nonneg_right hinc hr).trans_eq (by ring))

/-- The original signed contracted matrix needs only an individual
second-moment bound for each fixed column block at the chosen size. -/
theorem clean_glue_column_mean_square (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → glueOverlap z ∧ z.1.val.cost+z.2.1.val.cost=R)
    (hR : 1≤ R) (hfit : 2*R≤ d) (E : ℝ)
    (hE : ∀I : Finset (Fin d),I.card=glueBlockSize d R →
      (∫v,‖cleanGlueBlockField f a P I v‖^2 ∂gaussianSample d m)≤ E) :
    (∫v,‖glueSector f a P 0 v‖^2 ∂gaussianSample d m)≤2048*(R:ℝ)^3*E := by
  let l := glueBlockSize d R
  let S := (Finset.univ : Finset (Fin d)).powersetCard l
  let c := (d-2*R).choose (l-2)
  let D := ((d-1).choose (l-1):ℝ)
  have hl : 2≤ l := Nat.le_add_left 2 _
  have hld : l≤ d := by dsimp only [l,glueBlockSize]; have := Nat.div_le_self (d-2) (4*R); omega
  have hSc : S.card=d.choose l := by simp [S]
  have hS : S.Nonempty := Finset.card_pos.mp (hSc ▸ Nat.choose_pos hld)
  have hE0 : 0≤ E := by
    obtain ⟨I,hI⟩ := hS
    exact (integral_nonneg (fun _ => sq_nonneg _)).trans (hE I (Finset.mem_powersetCard.mp hI).2)
  have hc : (0:ℝ)< c := by
    have hs := clean_glue_sampling_loss d R hR hfit
    change d.choose l≤32*R^2*c at hs
    have hp := Nat.choose_pos hld
    exact_mod_cast (show 0< c by by_contra! h; rw [show c=0 by omega,mul_zero] at hs;omega)
  have hB (I : Finset (Fin d)) : Integrable (fun v => ‖cleanGlueBlockField f a P I v‖^2) (gaussianSample d m) := by
    simp_rw [clean_block_eq_sector]
    exact glueSector_norm_sq_integrable ..
  have hpt (v) : (c:ℝ)^2*‖glueSector f a P 0 v‖^2≤ D*∑I∈S,‖cleanGlueBlockField f a P I v‖^2 := by
    have h := clean_block_projection_sq d l (fun I => cleanGlueBlockField f a P I v)
      (fun I _ i hi j => block_off f a P I v i j (Or.inl hi))
    rwa [clean_glue_block_reconstruction f a P R hP l hl,norm_smul,Real.norm_natCast,mul_pow] at h
  have H := integral_mono_of_nonneg (μ:=gaussianSample d m) (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((integrable_finsetSum S (fun I _ => hB I)).const_mul D) (ae_of_all _ hpt)
  rw [integral_const_mul,integral_const_mul,integral_finsetSum S (fun I _ => hB I)] at H
  have hs := Finset.sum_le_sum (s:=S) (fun I hI => hE I (Finset.mem_powersetCard.mp hI).2)
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hPrice : D*(S.card:ℝ)≤2048*(R:ℝ)^3*(c:ℝ)^2 := by
    dsimp only [D,c]
    rw [hSc]
    exact_mod_cast clean_glue_projection_sampling_sq d R hR hfit
  apply le_of_mul_le_mul_left (a:=(c:ℝ)^2) _ (sq_pos_of_pos hc)
  calc
    _ ≤ D*((S.card:ℝ)*E) := H.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
    _ = (D*(S.card:ℝ))*E := (mul_assoc ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hPrice hE0).trans_eq (by ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_bin_projection` -/

section

/-! # Clean-column reconstruction on a range of tree costs

At a fixed block width a lower-cost tree pair occurs in more clean blocks.
Scaling each tree-pair amplitude by the ratio of the two binomial counts
reconstructs the whole signed sum at the multiplicity of the largest cost.
The projected mean-square price is cubic in that upper cost.
-/

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private cleanGlueBlockField_entry from roadmap.critical_glue_block_projection

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

/-- The common multiplicity of the upper cost divided by the true
multiplicity of each allowed tree pair. -/
noncomputable def cleanBinAmplitude (d R l : ℕ) (a : f.support → f.support → ℝ)
    (t u : f.support) : ℝ :=
  if t.val.cost+u.val.cost≤ R then
    (((d-2*R).choose (l-2):ℝ)/((d-2*(t.val.cost+u.val.cost)).choose (l-2):ℝ))*a t u
  else 0

theorem cleanBinAmplitude_sq_le (d R l : ℕ) (a : f.support → f.support → ℝ) (t u : f.support) :
    (cleanBinAmplitude d R l a t u)^2≤(a t u)^2 := by
  unfold cleanBinAmplitude
  split_ifs with h
  · have hc : (d-2*R).choose (l-2)≤(d-2*(t.val.cost+u.val.cost)).choose (l-2) :=
      Nat.choose_le_choose _ (by omega)
    have hc' : (((d-2*R).choose (l-2):ℝ)/((d-2*(t.val.cost+u.val.cost)).choose (l-2):ℝ))≤1 := by
      apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast hc
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc' 2) (sq_nonneg _)).trans_eq (by ring)
  · simpa using sq_nonneg (a t u)

/-- All admissible costs contribute to a single signed clean-block sum. -/
theorem clean_glue_bin_reconstruction (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → glueOverlap z ∧ z.1.val.cost+z.2.1.val.cost≤ R)
    (l : ℕ) (hl : 2≤ l) (v : Fin m → Fin d → ℝ) :
    ∑ I∈Finset.univ.powersetCard l, cleanGlueBlockField f (cleanBinAmplitude d R l a) P I v =
      (((d-2*R).choose (l-2):ℕ):ℝ) • glueSector f a P 0 v := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,cleanGlueBlockField_entry,glueSector,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hp : P z ∧ z.source=i ∧ z.target=j
  · obtain ⟨hg,hr⟩ := hP z hp.1
    rw [ite_eq_left hp]
    simp only [ite_eq_left hp,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,clean_glue_block_count z hg l hl,
      cleanBinAmplitude,ite_eq_left hr]
    let n := (d-2*(z.1.val.cost+z.2.1.val.cost)).choose (l-2)
    let c := (d-2*R).choose (l-2)
    have hc : c≤ n := Nat.choose_le_choose _ (by omega)
    change (n:ℝ)*((_*((c/n)*_))*_)=(c:ℝ)*(_*_)
    by_cases hn : n=0
    · simp only [hn,show c=0 by omega,Nat.cast_zero,zero_mul]
    · have hn' : (n:ℝ)≠0 := by exact_mod_cast hn
      field_simp
  · simp [hp]

/-- Transfer an individual-block second moment to the original signed
matrix, uniformly over every cost mask below R. -/
theorem clean_glue_bin_column_mean_square (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → glueOverlap z ∧ z.1.val.cost+z.2.1.val.cost≤ R)
    (hR : 1≤ R) (hfit : 2*R≤ d) (E : ℝ)
    (hE : ∀a' : f.support → f.support → ℝ,(∀t u,(a' t u)^2≤(a t u)^2) →
      ∀I : Finset (Fin d),I.card=glueBlockSize d R →
      (∫v,‖cleanGlueBlockField f a' P I v‖^2 ∂gaussianSample d m)≤ E) :
    (∫v,‖glueSector f a P 0 v‖^2 ∂gaussianSample d m)≤2048*(R:ℝ)^3*E := by
  let l := glueBlockSize d R
  let a' := cleanBinAmplitude d R l a
  let S := (Finset.univ : Finset (Fin d)).powersetCard l
  let c := (d-2*R).choose (l-2)
  let D := ((d-1).choose (l-1):ℝ)
  have hl : 2≤ l := Nat.le_add_left 2 _
  have hld : l≤ d := by dsimp only [l,glueBlockSize]; have := Nat.div_le_self (d-2) (4*R); omega
  have hSc : S.card=d.choose l := by simp [S]
  have hS : S.Nonempty := Finset.card_pos.mp (hSc ▸ Nat.choose_pos hld)
  have hE' := hE a' (cleanBinAmplitude_sq_le d R l a)
  have hE0 : 0≤ E := by
    obtain ⟨I,hI⟩ := hS
    exact (integral_nonneg (fun _ => sq_nonneg _)).trans (hE' I (Finset.mem_powersetCard.mp hI).2)
  have hc : (0:ℝ)< c := by
    have hs := clean_glue_sampling_loss d R hR hfit
    change d.choose l≤32*R^2*c at hs
    have hp := Nat.choose_pos hld
    exact_mod_cast (show 0< c by by_contra! h; rw [show c=0 by omega,mul_zero] at hs;omega)
  have hB (I : Finset (Fin d)) : Integrable (fun v => ‖cleanGlueBlockField f a' P I v‖^2) (gaussianSample d m) := by
    simp_rw [clean_block_eq_sector]
    exact glueSector_norm_sq_integrable ..
  have hpt (v) : (c:ℝ)^2*‖glueSector f a P 0 v‖^2≤ D*∑I∈S,‖cleanGlueBlockField f a' P I v‖^2 := by
    have h := clean_block_projection_sq d l (fun I => cleanGlueBlockField f a' P I v)
      (fun I _ i hi j => ite_eq_right (fun h => hi h.1))
    rwa [clean_glue_bin_reconstruction f a P R hP l hl,norm_smul,Real.norm_natCast,mul_pow] at h
  have H := integral_mono_of_nonneg (μ:=gaussianSample d m) (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((integrable_finsetSum S (fun I _ => hB I)).const_mul D) (ae_of_all _ hpt)
  rw [integral_const_mul,integral_const_mul,integral_finsetSum S (fun I _ => hB I)] at H
  have hs := Finset.sum_le_sum (s:=S) (fun I hI => hE' I (Finset.mem_powersetCard.mp hI).2)
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hPrice : D*(S.card:ℝ)≤2048*(R:ℝ)^3*(c:ℝ)^2 := by
    dsimp only [D,c]
    rw [hSc]
    exact_mod_cast clean_glue_projection_sampling_sq d R hR hfit
  apply le_of_mul_le_mul_left (a:=(c:ℝ)^2) _ (sq_pos_of_pos hc)
  calc
    _ ≤ D*((S.card:ℝ)*E) := H.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
    _ = (D*(S.card:ℝ))*E := (mul_assoc ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hPrice hE0).trans_eq (by ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_double_clean_energy` -/

section

/-! # Operator energy after reserving both columns and root rows

Resampling the chosen columns turns each block into a signed Gaussian
Gram matrix. The quartic row estimate controls its largest conditional
weight in expectation, uniformly in the total tree cost. -/

open MeasureTheory Filter Topology Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private clean_net_eventually from roadmap.critical_glue_root_cost_tail

private theorem hollow_integrable {d m p : ℕ} (e : Fin p ↪ Fin d) (w : Fin m → ℝ) :
    Integrable (fun v => ‖hollowGram e w v‖^2) (gaussianSample d m) := by
  let M := hollowGram e w
  have hP i j : IsPolyFn (fun v => M v i j) := by
    simp only [M,hollowGram_apply]
    split_ifs
    · exact IsPolyFn.const _
    · apply IsPolyFn.sum
      exact fun s _ => ((IsPolyFn.coord s (e i)).mul (IsPolyFn.coord s (e j))).mul (IsPolyFn.const _)
  have hm : Measurable M := Measurable.of_eval fun i => Measurable.of_eval fun j => (hP i j).continuous.measurable
  have hi : Integrable (fun v => frobInner (M v) (M v)) (gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ((hP i j).pow 2).integrable))
  apply hi.mono' (hm.norm.pow_const 2).aestronglyMeasurable
  exact .of_forall fun v => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖M v‖)] using ShortTrees.opNorm_sq_le_frobInner (M v)

theorem clean_glue_operator_energy {d m : ℕ} (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hinv : columnInvariant P) (hP : ∀z,P z → glueOverlap z)
    (I : Finset (Fin d)) (hi : 0< I.card) {i j : Fin d} (hi' : i∈I) (hj' : j∈I) (hij : i≠j)
    (W : (Fin m → Fin d → ℝ) → ℝ) (hW : ∀v,0≤ W v) (hWI : Integrable W (gaussianSample d m))
    (hw : ∀v s,(glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I 0 z) 0 v i j s)^2≤ W v)
    {T : ℝ} (hT : 4≤ T) (hnet : (((16*I.card+1)^I.card:ℕ):ℝ)*(2*Real.exp (-T))≤1) :
    let K := fun v => glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I 0 z) 0 v i j
    (∫ v,‖cleanGlueBlockField f a P I v‖^2 ∂gaussianSample d m) ≤
      41472/(d:ℝ)^2*(T*(∫v,∑s,(K v s)^2 ∂gaussianSample d m)+T^2*(∫v,W v ∂gaussianSample d m)) := by
  intro K
  let μ := gaussianSample d m
  let A := cleanGlueBlockField f a P I
  let X := fun v => ‖A v‖^2
  let S := fun v => ∑ s,(K v s)^2
  let e := (I.orderEmbOfFin rfl).toEmbedding
  have he b : e b∈I := I.orderEmbOfFin_mem rfl b
  have hX : Integrable X μ := by
    simp only [X,A,clean_block_eq_sector,μ]
    exact glueSector_norm_sq_integrable ..
  have hS : Integrable S μ := integrable_finsetSum _ (fun s _ => ((glueRootKernel_poly f a _ 0 i j s).pow 2).integrable)
  let M := measurePreserving_refreshGlueColumns (m:=m) I
  have heq : (∫v,X v ∂μ) = ∫v,∫y,X (refreshGlueColumns I v y) ∂μ ∂μ := by
    calc _ = ∫z,X (Function.uncurry (refreshGlueColumns I) z) ∂μ.prod μ := by
                change (∫v,X v ∂gaussianSample d m)=_
                rw [←M.map_eq,integral_map M.measurable.aemeasurable (by simpa only [M.map_eq] using hX.aestronglyMeasurable)]
         _ = _ := integral_prod _ (M.integrable_comp_of_integrable hX)
  have hlocal v : (∫y,X (refreshGlueColumns I v y) ∂μ) ≤ 41472/(d:ℝ)^2*(T*S v+T^2*W v) := by
    apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (hollow_integrable e (K v)) ?_).trans
      (hollowGram_energy d m _ hd hi e (K v) hT (hW v) (hw v) hnet)
    apply ae_of_all
    intro y
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hh := clean_block_norm_le_submatrix f a P I rfl (refreshGlueColumns I v y)
    exact hh.trans_eq (congrArg norm (clean_glue_block_refresh f a P hP hinv 0 I e he hi' hj' hij v y))
  change (∫v,X v ∂μ)≤_
  rw [heq]
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => integral_nonneg (fun _ => sq_nonneg _)))
    (((hS.const_mul T).add (hWI.const_mul (T^2))).const_mul (41472/(d:ℝ)^2)) (ae_of_all _ hlocal)).trans_eq
  simp only [Pi.add_apply,integral_const_mul,integral_add (hS.const_mul T) (hWI.const_mul (T^2)),S,μ]

/-- One or more shared rows. The pinned kernel exponent e passes through
the clean Gram matrix with an additional inverse dimension. Both reserved
blocks may have any admissible size, independent of the retained costs. -/
theorem calibrated_double_clean_energy {ε δ : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    {H e c : ℕ} (hδ : 0<δ) (hsmall : δ≤1/2) (hK : CalibratedKernelCostEnergy hε hu m b H 0 e c) :
    ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop) (I : Finset (Fin d)) (J : Finset (Fin (m d))),
        (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → columnInvariant P → rowInvariant P →
        (∀z,P z → glueOverlap z ∧ H≤ rowRepeats z.2.2) → 2≤ I.card → J.Nonempty →
        (∫v,‖cleanGlueBlockField f a (fun z=>P z ∧ cleanGlueRows J z) I v‖^2 ∂gaussianSample d (m d)) ≤
          C*(d:ℝ)^δ/(d:ℝ)^(e+1) := by
  obtain ⟨C₁,hC₁,hmax⟩ := clean_row_max_of_cost_energy fam hδ hK
  obtain ⟨C₂,hC₂,hvar⟩ := hK
  refine ⟨41472*(C₂+8*C₁),by positivity,?_⟩
  filter_upwards [hmax,hvar,witness_contact_sample_lower hε hu fam,clean_net_eventually hδ (le_refl 0),
    eventually_ge_atTop (4:ℕ)] with d hmax hvar hm hnet hd f a P I J ha hcol hrow hP hI hJ
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hI
  obtain ⟨r,hr⟩ := hJ
  let μ := gaussianSample d (m d)
  let Q := fun z : PairRecord f d (m d) => P z ∧ cleanGlueBlock I 0 z
  let U := fun z : PairRecord f d (m d) => (P z ∧ cleanGlueRows J z) ∧ cleanGlueBlock I 0 z
  have hu' : U=fun z => Q z ∧ cleanGlueRows J z := funext (fun _ => propext (and_right_comm ..))
  let K := fun v => glueRootKernel f a U 0 v i j
  let W := fun v => J.sup' ⟨r,hr⟩ (fun s => (K v s)^2)
  let S := fun v => ∑ s,(K v s)^2
  let D := (d:ℝ)^δ
  let T := (d:ℝ)*D
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hd0 := zero_lt_one.trans_le hd1
  have hm0 : (0:ℝ) < m d := by nlinarith only [hm,sq_pos_of_pos hd0]
  have hD0 : 0< D := Real.rpow_pos_of_pos hd0 _
  have hD : 1≤ D := Real.one_le_rpow hd1 hδ.le
  have hD2 : D^2≤(d:ℝ) := by
    change ((d:ℝ)^δ)^2≤_
    rw [←Real.rpow_mul_natCast hd0.le]
    push_cast
    exact (Real.rpow_le_rpow_of_exponent_le hd1 (show δ*2≤1 by linarith)).trans_eq (Real.rpow_one _)
  have hT : 4≤ T := (show (4:ℝ)≤ d by exact_mod_cast hd).trans (le_mul_of_one_le_right hd0.le hD)
  have hT' : (d:ℝ)^(1+δ)=T := by rw [Real.rpow_add hd0,Real.rpow_one]
  have hN := hnet I.card (I.card_le_univ.trans_eq (Fintype.card_fin d))
  simp only [neg_zero,Real.rpow_zero,hT'] at hN
  have hP' (z : PairRecord f d (m d)) (hz : P z) : glueOverlap z ∧ H≤ rowRepeats z.2.2 ∧
      (1:ℝ) ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ) :=
    ⟨(hP z hz).1,(hP z hz).2,le_max_of_le_left (by exact_mod_cast z.1.val.cost_pos)⟩
  have hW0 v : 0≤ W v := (sq_nonneg _).trans (Finset.le_sup' (fun s => (K v s)^2) hr)
  have hw v s : (K v s)^2≤ W v := by
    by_cases hs : s∈J
    · exact Finset.le_sup' (fun t => (K v t)^2) hs
    · have hz : K v s=0 := double_clean_kernel_zero f a P I J v i j hs
      simpa only [hz,zero_pow (by decide : 2≠0)] using hW0 v
  have hSm : Integrable S μ := integrable_finsetSum _ (fun s _ => ((glueRootKernel_poly f a U 0 i j s).pow 2).integrable)
  have hWI : Integrable W μ := by
    have hWc : Continuous W := Continuous.finset_sup'_apply ⟨r,hr⟩ (fun s _ => (glueRootKernel_poly f a U 0 i j s).continuous.pow 2)
    apply hSm.mono' hWc.aestronglyMeasurable
    apply ae_of_all
    intro v
    rw [Real.norm_of_nonneg (hW0 v)]
    apply Finset.sup'_le
    exact fun s _ => Finset.single_le_sum (fun t _ => sq_nonneg (K v t)) (Finset.mem_univ s)
  have hmass : (∫v,S v ∂μ)≤ C₂/(d:ℝ)^e := by
    have hh := hvar 1 a U i j Finset.univ zero_lt_one hij ha (fun z hz => hP' z hz.1.1)
    simp only [Finset.card_univ,Fintype.card_fin,one_pow,mul_one] at hh
    exact hh.trans_eq (by field_simp)
  have hpeak : (∫v,W v ∂μ)≤ C₁*D/((d:ℝ)^e*(m d:ℝ)) := by
    have hh := hmax 1 a Q i j J r hr zero_lt_one hij ha
      (fun σ z => and_congr (hrow σ z) (cleanGlueBlock_rows_invariant I 0 σ z)) (fun z hz => hP' z hz.1)
    simpa only [W,K,hu',one_pow,mul_one,μ,D] using hh
  apply (clean_glue_operator_energy (by omega) f a _ (fun σ z => and_congr (hcol σ z) (cleanGlueRows_columns_invariant J σ z))
    (fun z hz => (hP z hz.1).1) I (by omega) hi hj hij W hW0 hWI hw hT hN).trans
  have hprice : T^2*(D/(m d:ℝ))≤8*T := by
    dsimp only [T]
    rw [mul_div_assoc',div_le_iff₀ hm0]
    have hh : (d:ℝ)^2*D^2 ≤ 8*(m d:ℝ)*(d:ℝ) :=
      (mul_le_mul_of_nonneg_left hD2 (sq_nonneg _)).trans (by nlinarith only [mul_le_mul_of_nonneg_right hm hd0.le])
    nlinarith only [mul_le_mul_of_nonneg_right hh hD0.le]
  have hpeak' : T^2*(C₁*D/((d:ℝ)^e*(m d:ℝ)))≤8*T*(C₁/(d:ℝ)^e) :=
    (show T^2*(C₁*D/((d:ℝ)^e*(m d:ℝ)))=T^2*(D/(m d:ℝ))*(C₁/(d:ℝ)^e) by ring).le.trans
      (mul_le_mul_of_nonneg_right hprice (by positivity))
  change 41472/(d:ℝ)^2*(T*(∫v,S v ∂μ)+T^2*(∫v,W v ∂μ))≤_
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmass (by linarith : 0≤ T))
    ((mul_le_mul_of_nonneg_left hpeak (sq_nonneg T)).trans hpeak')) (by positivity : 0≤41472/(d:ℝ)^2)).trans_eq
  dsimp only [T]
  rw [pow_succ]
  field_simp
  ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_band_panel_price` -/

section

/-! # Cost dependence of the column panel in one contracted cost band

At total costs between half the band endpoint and its endpoint, the
panel dimension is proportional to dimension divided by cost. Its net
can be priced at this actual dimension for both terms of the signed
Gaussian Gram estimate. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation

theorem panel_net_at_width {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, 1≤ p → p≤ d →
      (((16*p+1)^p:ℕ):ℝ)*(2*Real.exp (-((p:ℝ)*(d:ℝ)^δ)))≤1 := by
  have hlog := (isLittleO_log_rpow_atTop hδ).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound (by norm_num : (0:ℝ)<1/3),eventually_ge_atTop (17:ℕ)] with d hlog hd p hp hpd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hd0 := zero_lt_one.trans_le hd1
  simp only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1),
    Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _)] at hlog
  have he : (d:ℝ)^3≤ Real.exp ((d:ℝ)^δ) := by
    calc _ = Real.exp ((3:ℕ)*Real.log (d:ℝ)) := by rw [Real.exp_nat_mul,Real.exp_log hd0]
         _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith only [hlog])
  have hbase : 16*p+1≤ d^2 := by nlinarith only [hpd,hd,Nat.mul_le_mul_right d hd]
  have htwo : (2:ℝ)≤(d:ℝ)^p := (show (2:ℝ)≤ d by exact_mod_cast (show 2≤ d by omega)).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hd1 hp)
  calc
    _ ≤ ((d:ℝ)^2)^p*((d:ℝ)^p*Real.exp (-((p:ℝ)*(d:ℝ)^δ))) := by
        push_cast
        gcongr
        exact_mod_cast hbase
    _ = ((d:ℝ)^3)^p*Real.exp (-((p:ℝ)*(d:ℝ)^δ)) := by rw [←mul_assoc,←mul_pow]; ring
    _ ≤ (Real.exp ((d:ℝ)^δ))^p*Real.exp (-((p:ℝ)*(d:ℝ)^δ)) := by gcongr
    _ = 1 := by rw [←Real.exp_nat_mul,←Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem one_row_panel_price {d m R p D C V : ℝ}
    (hd : 0< d) (hm : 0 < m) (hR : 0< R) (hR' : R≤ d) (hp : 0≤ p) (hD : 1≤ D)
    (hC : 0≤ C) (hV : 0≤ V) (hwidth : p*R≤2*d) (hsample : d^2≤8*m) :
    41472/d^2*((p*D)*(16*V/R^2)+(p*D)^2*(C*D/m)) ≤
      (41472*32*(V+C))*D^3/(d*R^3) := by
  have hD0 : 0≤ D := zero_le_one.trans hD
  have hpeak : (p*R)^2*R ≤ 32*d*m := by
    calc _ ≤ (2*d)^2*d := by gcongr
         _ = (4*d)*d^2 := by ring
         _ ≤ (4*d)*(8*m) := mul_le_mul_of_nonneg_left hsample (by positivity)
         _ = _ := by ring
  have hvar := mul_le_mul_of_nonneg_right hwidth (show 0≤16*V*m by positivity)
  have hvar' := mul_le_mul_of_nonneg_left (one_le_pow₀ hD (n:=2)) (show 0≤32*d*m*V by positivity)
  have hpeak' := mul_le_mul_of_nonneg_right hpeak (show 0≤ C*D^2 by positivity)
  field_simp
  nlinarith only [hvar,hvar',hpeak']

open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

/-- A uniform signed operator second moment on a band of one-row contracted tree pairs. -/
abbrev OneRowBandEnergy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop) (R : ℕ),
    1≤ R → 2*R≤ d → (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → columnInvariant P → rowInvariant P →
    (∀z,P z → glueOverlap z ∧ rowRepeats z.2.2=1 ∧ z.1.val.cost+z.2.1.val.cost≤ R ∧ R≤2*(z.1.val.cost+z.2.1.val.cost)) →
    (∫v,‖glueSector f a P 0 v‖^2 ∂gaussianSample d (m d))≤ C*(d:ℝ)^(3*δ)/d

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_band_energy` -/

section

/-! # Operator second moment of a band of one-shared-row contractions

The unpartitioned root variance retains both cost moments. Only the
largest root weight uses a separate reserved-row estimate. The width of
the column block offsets its projected reconstruction cost. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open private kernel_max_integrable from roadmap.critical_glue_row_structure_average
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

theorem calibrated_one_row_band_energy {ε δ : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hδ : 0<δ) : OneRowBandEnergy hε hu m b δ := by
  obtain ⟨C,hC,hmax⟩ := calibrated_root_kernel_band_max hε hu hs fam hδ
  obtain ⟨V,hV,hvar⟩ := calibrated_contracted_one_kernel_cost_energy hε hu hs fam
  let L : ℝ := 41472*32*(V+C)
  have hL : 0≤ L := by dsimp [L]; positivity
  refine ⟨2048*L,by positivity,?_⟩
  have hg := ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4
  filter_upwards [hvar,hmax,panel_net_at_width hδ,hg,witness_contact_sample_lower hε hu fam,eventually_ge_atTop (8:ℕ)]
    with d hv hx hnet hg hm hd f a P R hR hfit ha hcol hrow hP
  have hd8 : (8:ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ)< d := by linarith only [hd8]
  have hRd : R≤ d := by omega
  have hm8 : (d:ℝ)^2≤8*(m d:ℝ) := by linarith only [hm]
  have hdm : d≤ m d := by
    exact_mod_cast (show (d:ℝ)≤(m d:ℝ) by nlinarith only [hm8,mul_le_mul_of_nonneg_right hd8 hd0.le])
  have hm0 : (0:ℝ)< m d := hd0.trans_le (by exact_mod_cast hdm)
  have hR0 : (0:ℝ)< R := by exact_mod_cast hR
  let D := (d:ℝ)^δ
  have hD : 4≤ D := hg
  have hD3 : D^3=(d:ℝ)^(3*δ) := by
    dsimp only [D]
    rw [mul_comm (3:ℝ) δ,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast hd0.le]
  let E := L*D^3/((d:ℝ)*(R:ℝ)^3)
  apply (clean_glue_bin_column_mean_square f a P R (fun z hz => ⟨(hP z hz).1,(hP z hz).2.2.1⟩) hR hfit E ?_).trans_eq
  · dsimp only [E]
    rw [hD3]
    field_simp
  intro a' haa I hI
  have ha' t u := (haa t u).trans (ha t u)
  let Q := fun z : PairRecord f d (m d) => P z ∧ cleanGlueBlock I 0 z
  have hcard : 2≤ I.card := hI ▸ Nat.le_add_left 2 _
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
  let r : Fin (m d) := ⟨0,by omega⟩
  let K := fun v => glueRootKernel f a' Q 0 v i j
  let W := fun v => Finset.univ.sup' ⟨r,Finset.mem_univ r⟩ (fun s => (K v s)^2)
  let S := fun v => ∑s,(K v s)^2
  let μ := gaussianSample d (m d)
  have hW0 v : 0≤ W v := (sq_nonneg _).trans (Finset.le_sup' (fun s => (K v s)^2) (Finset.mem_univ r))
  have hw v s : (K v s)^2≤ W v := Finset.le_sup' (fun t => (K v t)^2) (Finset.mem_univ s)
  have hWI : Integrable W μ := kernel_max_integrable f a' Q i j r
  have hpeak : (∫v,W v ∂μ) ≤ C*D/(m d:ℝ) := by
    have hh := hx R a' Q i j r hR (hRd.trans hdm) hij ha'
      (fun σ z => and_congr (hrow σ z) (cleanGlueBlock_rows_invariant I 0 σ z)) (fun z hz => hP z hz.1)
    exact hh.trans (div_le_div_of_nonneg_left (by positivity) hm0
      (le_mul_of_one_le_right hm0.le (by exact_mod_cast hR)))
  have hmass : (∫v,S v ∂μ) ≤ 16*V/(R:ℝ)^2 := by
    have h := hv ((R:ℝ)/4) a' Q i j Finset.univ (by positivity) hij ha' (fun z hz => by
      obtain ⟨hgl,hr,_,hsum⟩ := hP z hz.1
      refine ⟨hgl,hr.ge,?_⟩
      have hh : (R:ℝ)≤2*((z.1.val.cost:ℝ)+(z.2.1.val.cost:ℝ)) := by exact_mod_cast hsum
      linarith only [hh,le_max_left (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ),le_max_right (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)])
    simp only [Finset.card_univ,Fintype.card_fin,pow_zero,one_mul] at h
    apply h.trans_eq
    field_simp
    norm_num
  have hp : (0:ℝ)< I.card := by exact_mod_cast (show 0< I.card by omega)
  have hwidth : (I.card:ℝ)*R≤2*(d:ℝ) := by exact_mod_cast (hI ▸ glue_panel_size_mul_cost hfit)
  have hT : 4≤(I.card:ℝ)*D := hD.trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast (show 1≤ I.card by omega)))
  have hn := hnet I.card (by omega) (I.card_le_univ.trans_eq (Fintype.card_fin d))
  apply (clean_glue_operator_energy (by omega) f a' P hcol (fun z hz => (hP z hz).1) I (by omega)
    hi hj hij W hW0 hWI hw hT hn).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmass (by linarith : 0≤(I.card:ℝ)*D))
    (mul_le_mul_of_nonneg_left hpeak (sq_nonneg _))) (by positivity : 0≤41472/(d:ℝ)^2)).trans
    (one_row_panel_price hd0 hm0 hR0 (by exact_mod_cast hRd) hp.le (by linarith) hC hV hwidth hm8)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_full_sum` -/

section

/-! # Full-cutoff one-shared-row contraction from dyadic bounds

The actual signed matrix is summed over logarithmically many disjoint bins.
Cauchy–Schwarz on these matrix norms leaves only a squared logarithm in
the integrated operator estimate. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

private def totalCost {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) := z.1.val.cost+z.2.1.val.cost
private def bins (d : ℕ) := Finset.range (Nat.log 2 (d/4)+1)

private theorem bins_price {θ : ℝ} (hθ : 0<θ) :
    ∀ᶠ d : ℕ in atTop,(↑(bins d).card:ℝ)≤(d:ℝ)^θ := by
  have hl : 0< Real.log 2 := Real.log_pos (by norm_num)
  have ht := ((isLittleO_log_rpow_atTop hθ).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
    (show 0< Real.log 2/2 by positivity)
  have hb := (tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht,hb.eventually_ge_atTop 2,eventually_ge_atTop (4:ℕ)] with d hh hbig hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast (by omega : 1≤ d)
  have hd4 : 0< d/4 := by omega
  have hpow : (2:ℝ)^(Nat.log 2 (d/4))≤(d:ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 hd4.ne').trans (Nat.div_le_self d 4)
  have he := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at he
  have hlog : Real.log d≤(Real.log 2/2)*(d:ℝ)^θ := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)] using hh
  simp only [bins,Finset.card_range,Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_right (a:=Real.log 2) _ hl
  nlinarith only [he,hlog,mul_le_mul_of_nonneg_right (show 2≤(d:ℝ)^θ from hbig) hl.le]

private theorem dyadic_sum {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hcap : ∀ z : PairRecord f d m,totalCost z≤ d/4) (v : Fin m → Fin d → ℝ) :
    glueSector f a P 0 v = ∑ k∈bins d,glueSector f a (fun z => P z ∧ Nat.log 2 (totalCost z)=k) 0 v := by
  ext i j
  simp only [glueSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  let k := Nat.log 2 (totalCost z)
  have hk : k∈bins d := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hcap z)))
  by_cases hh : P z ∧ z.source=i ∧ z.target=j
  · rw [ite_eq_left hh,Finset.sum_eq_single_of_mem k hk]
    · exact (ite_eq_left ⟨⟨hh.1,rfl⟩,hh.2⟩).symm
    · exact fun l _ hl => ite_eq_right (fun h => hl h.1.2.symm)
  · rw [ite_eq_right hh]
    exact (Finset.sum_eq_zero fun l _ => by exact ite_eq_right fun h => hh ⟨h.1.1,h.2⟩).symm

abbrev OneRowFullEnergy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (θ : ℝ) : Prop :=
  ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
    (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → columnInvariant P → rowInvariant P →
    (∀z,P z → glueOverlap z ∧ rowRepeats z.2.2=1) →
    (∫v,‖glueSector f a P 0 v‖^2 ∂gaussianSample d (m d))≤ C*(d:ℝ)^θ/d

theorem one_row_full_energy_of_bands {ε θ : ℝ} (hε : 0<ε) (hu : ε<1/2) {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hθ : 0<θ) (hband : OneRowBandEnergy hε hu m b (θ/6)) : OneRowFullEnergy hε hu m b θ := by
  obtain ⟨C,hC,h⟩ := hband
  refine ⟨C,hC,?_⟩
  filter_upwards [h,bins_price (by positivity : 0<θ/4),witness_pair_columns hε hu,eventually_ge_atTop (4:ℕ)]
    with d he hbins hcol hd f a P ha hcov hrow hp
  let S := (witness hε hu).size d
  let I := bins d
  let Q := fun k (z : PairRecord f d (m d)) => P z ∧ Nat.log 2 (totalCost z)=k
  let A := fun k => glueSector (d:=d) (m:=m d) f a (Q k) 0
  let w := C*(d:ℝ)^(3*(θ/6))/d
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast (by omega : 1≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  have hcol' : (4*(S:ℝ)+1)^2≤(d:ℝ) := hcol.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/2:ℝ)≤1))
  have hsize : 8*S≤ d := by exact_mod_cast (show 8*(S:ℝ)≤ d by nlinarith only [hcol',sq_nonneg (4*(S:ℝ))])
  have hcap (z : PairRecord f d (m d)) : totalCost z≤ d/4 := by
    have ht : z.1.val.cost≤ S := retained_support_cost _ _ _ _ _ z.1.property
    have ht' : z.2.1.val.cost≤ S := retained_support_cost _ _ _ _ _ z.2.1.property
    dsimp only [totalCost]; omega
  have hbin (k : ℕ) (hk : k∈I) : (∫v,‖A k v‖^2 ∂gaussianSample d (m d))≤ w := by
    have hkd : k≤ Nat.log 2 (d/4) := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hpow : 2^k≤ d/4 := (Nat.pow_le_pow_right (by decide : 0<2) hkd).trans (Nat.pow_log_le_self 2 (by omega : d/4≠0))
    apply he a (Q k) (2^(k+1)) (show 0<2^(k+1) by positivity) (by rw [pow_succ];omega) ha
      (fun e z => and_congr (hcov e z) Iff.rfl) (fun e z => and_congr (hrow e z) Iff.rfl)
    intro z hz
    have heq : Nat.log 2 (totalCost z)=k := hz.2
    have ht : 0< totalCost z := Nat.add_pos_left z.1.val.cost_pos _
    refine ⟨(hp z hz.1).1,(hp z hz.1).2,?_,?_⟩
    · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) (totalCost z)).le.trans_eq (by rw [heq])
    · rw [pow_succ,←heq]
      change 2^Nat.log 2 (totalCost z)*2≤2*totalCost z
      have hl := Nat.pow_log_le_self 2 ht.ne'
      omega
  have hI (k : ℕ) := glueSector_norm_sq_integrable f a (Q k) 0
  have hpoint (v) : ‖glueSector f a P 0 v‖^2≤(I.card:ℝ)*∑ k∈I,‖A k v‖^2 := by
    rw [dyadic_sum f a P hcap]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (s:=I) (f:=fun k => A k v)) 2).trans
      (sq_sum_le_card_mul_sum_sq (s:=I) (f:=fun k => ‖A k v‖))
  have hi := integral_mono (glueSector_norm_sq_integrable f a P 0)
    ((integrable_finsetSum I (fun k _ => hI k)).const_mul (I.card:ℝ)) hpoint
  rw [integral_const_mul,integral_finsetSum _ (fun k _ => hI k)] at hi
  apply hi.trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbin) (Nat.cast_nonneg I.card)).trans
  simp only [Finset.sum_const,nsmul_eq_mul,←mul_assoc,←sq]
  have he' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg I.card) hbins 2) (by dsimp [w];positivity : 0≤ w)
  apply he'.trans_eq
  dsimp only [w]
  rw [←Real.rpow_mul_natCast hd0.le]
  calc (d:ℝ)^(θ/4*(2:ℕ))*(C*(d:ℝ)^(3*(θ/6))/d) = C*((d:ℝ)^(θ/4*(2:ℕ))*(d:ℝ)^(3*(θ/6)))/d := by ring
       _ = _ := by rw [←Real.rpow_add hd0,show θ/4*(2:ℕ)+3*(θ/6)=θ by push_cast;ring]

/-- The full one-row signed glue field meets the critical operator radius
with vanishing failure probability, uniformly over the deterministic
permutation-invariant label masks. -/
theorem one_row_full_tail_of_energy {ε η L : ℝ} {hε : 0<ε} {hu : ε<1/2} {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hη : 0<η) (hL : 0< L) (hE : OneRowFullEnergy hε hu m b η) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → columnInvariant P → rowInvariant P →
      (∀z,P z → glueOverlap z ∧ rowRepeats z.2.2=1) →
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L < ‖glueSector f a P 0 v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^(η/2)) := by
  obtain ⟨C,hC,h⟩ := hE
  have ht := (tendsto_rpow_atTop (by positivity : 0<η/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,ht.eventually_ge_atTop (C*L^2),eventually_ge_atTop (1:ℕ)] with d he hbig hd f a P ha hco hro hp
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  apply (GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d)) (fun v => ‖glueSector f a P 0 v‖)
    (fun _ => norm_nonneg _) 2 (glueSector_norm_sq_integrable ..) _ _ (by positivity) (he a P ha hco hro hp)).trans
  apply ENNReal.ofReal_le_ofReal
  let r := (d:ℝ)^(-(1/2:ℝ)+η)
  have hr : 0< r := by dsimp [r];positivity
  have hkey : (d:ℝ)*r^2=((d:ℝ)^η)^2 := by
    dsimp only [r]
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le]
    calc _ = (d:ℝ)^((1:ℝ)+(-(1/2:ℝ)+η)*(2:ℕ)) := by rw [Real.rpow_add hd0,Real.rpow_one]
         _ = _ := by congr 1; push_cast; ring
  have hc : C*L^2≤(d:ℝ)^(η/2) := hbig
  change (C*(d:ℝ)^η/d)/(r/L)^2≤_
  calc _ = (C*L^2)*(d:ℝ)^η/((d:ℝ)*r^2) := by rw [div_pow,div_div_eq_mul_div]; ring
       _ = (C*L^2)/(d:ℝ)^η := by rw [hkey];field_simp
       _ ≤ (d:ℝ)^(η/2)/(d:ℝ)^η := div_le_div_of_nonneg_right hc (by positivity)
       _ = _ := by
         rw [show (d:ℝ)^η=(d:ℝ)^(η/2)*(d:ℝ)^(η/2) by rw [←Real.rpow_add hd0];congr 1;ring]
         field_simp

end EllipsoidFitting.Roadmap.FirstFluctuation

end
