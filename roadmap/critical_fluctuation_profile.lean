import roadmap.critical_remainder
import roadmap.critical_remainder_first_mean
import roadmap.critical_fluctuation_first_high_tail
import roadmap.critical_fluctuation_level_upper

/-!
# Critical fluctuation profile

This module collects the following parts, each in its own section:

- `critical_remainder_matched_mean`: Entrywise centering of the cost-selected nonfresh sum
- `critical_remainder_centered`: The centered signed remainder for the low-level task
- `critical_fluctuation_first_split`: The two random terms in the first centered remainder
- `critical_fluctuation_join`: Selecting nonfresh collisions by their tail word
- `critical_fluctuation_multiscale`: Concentration for the collision terms with too few large trees
- `critical_fluctuation_profile`: Root arities and tree costs in the centered collision
-/

/-! ## `critical_remainder_matched_mean` -/

section

/-! # Entrywise centering of the cost-selected nonfresh sum

Each individual product of a cactus and a chain of length at least two has
zero mean. Its fresh join is also centered, so selecting or deleting complete
words according to deterministic head and tail costs preserves centering. -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  ShortCollision
open EllipsoidFitting.Roadmap (random_poly)
open private integral_cactus_mul_chain_entry from graph.horizontal.source_small_failure
open EllipsoidFitting.Roadmap.HorizontalTasks (cappedWord overBudget)

variable {d m : ℕ}
private abbrev Smpl (d m : ℕ) := Fin m → Fin d → ℝ
private abbrev wordFrame {s : ℕ} {f : DerivationTree →₀ ℝ} (w : Fin s → f.support) :=
  FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val))

private theorem word_mean {s : ℕ} (hs : 0< s) {f : DerivationTree →₀ ℝ} (w : Fin s → f.support)
    (i j : Fin d) : (∫ v : Smpl d m, (wordFrame w).toShape.matrix v i j ∂gaussianSample d m)=0 := by
  let ts := List.ofFn (fun k => (w k).val)
  have hne : ts ≠ [] := fun h => by
    have hl := congrArg List.length h
    simp [ts] at hl
    omega
  simpa only [ts,wordFrame,List.map_ofFn,Function.comp_def] using
    FramedShape.integral_encoded_chain_entry_eq_zero (m:=m) hne i j

private theorem selected_poly {s : ℕ} (f : DerivationTree →₀ ℝ) (P : (Fin s → f.support) → Prop)
    (i j : Fin d) : IsPolyFn (fun v : Smpl d m => selectedWords f P v i j) := by
  simp only [selectedWords,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun w _ => (BipartiteShape.matrix_isPolyFn _ i j).smul _)

/-- Any deterministic selection of signed words of positive length is centered. -/
theorem selectedWords_mean {s : ℕ} (hs : 0< s) (f : DerivationTree →₀ ℝ) (P : (Fin s → f.support) → Prop)
    (i j : Fin d) : (∫ v : Smpl d m, selectedWords f P v i j ∂gaussianSample d m)=0 := by
  simp only [selectedWords,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [integral_finsetSum _ (fun w _ => ((BipartiteShape.matrix_isPolyFn _ i j).smul _).integrable)]
  apply Finset.sum_eq_zero
  intro w _
  rw [integral_const_mul,word_mean (m:=m) hs w i j,mul_zero]

private theorem nonfresh_poly {s : ℕ} {f : DerivationTree →₀ ℝ} (t : f.support) (w : Fin s → f.support)
    (i j : Fin d) : IsPolyFn (fun v : Smpl d m => collisionMatrix (Cactus.encode t.val) (wordFrame w) v i j) := by
  simp_rw [←matrix_product_sub_join_eq_collision,Matrix.sub_apply,Matrix.mul_apply]
  simpa only [neg_one_mul,sub_eq_add_neg] using (IsPolyFn.sum Finset.univ fun k _ =>
    ((Cactus.encode t.val).toShape.matrix_isPolyFn (m:=m) i k).mul
      ((wordFrame w).toShape.matrix_isPolyFn k j)).add
    ((((Cactus.encode t.val).join (wordFrame w)).toShape.matrix_isPolyFn i j).smul (-1))

/-- Even before summing the coefficients, each literal nonfresh product with
a tail of length at least two is centered. -/
theorem nonfresh_word_mean {s : ℕ} (hs : 2 ≤ s) {f : DerivationTree →₀ ℝ}
    (t : f.support) (w : Fin s → f.support) (i j : Fin d) :
    (∫ v : Smpl d m, collisionMatrix (Cactus.encode t.val) (wordFrame w) v i j ∂gaussianSample d m)=0 := by
  let A := Cactus.encode t.val
  let B := wordFrame w
  have hi (k : Fin d) : IsPolyFn (fun v : Smpl d m => A.toShape.matrix v i k*B.toShape.matrix v k j) :=
    (BipartiteShape.matrix_isPolyFn _ i k).mul (BipartiteShape.matrix_isPolyFn _ k j)
  have hz (k : Fin d) : (∫ v : Smpl d m, A.toShape.matrix v i k*B.toShape.matrix v k j ∂gaussianSample d m)=0 := by
    let ts := List.ofFn (fun k => (w k).val)
    have h := integral_cactus_mul_chain_entry (m:=m) t.val ts (by simpa [ts]) i k j
    simpa only [A,B,wordFrame,ts,List.map_ofFn,Function.comp_def] using h
  simp_rw [←matrix_product_sub_join_eq_collision,Matrix.sub_apply,Matrix.mul_apply]
  change (∫ v : Smpl d m, (∑ k, A.toShape.matrix v i k*B.toShape.matrix v k j)-
    (A.join B).toShape.matrix v i j ∂gaussianSample d m)=0
  rw [integral_sub (IsPolyFn.sum _ (fun k _ => hi k)).integrable (BipartiteShape.matrix_isPolyFn _ i j).integrable,
    integral_finsetSum _ (fun k _ => (hi k).integrable),Finset.sum_eq_zero (fun k _ => hz k)]
  have he : A.join B = wordFrame (Fin.cons t w) := (chain_cons_supported (by omega : 0< s) f t w).symm
  rw [he,word_mean (by omega : 0< s+1),sub_self]

private theorem matched_join_poly (ε : ℝ) (f : DerivationTree →₀ ℝ) (s : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Smpl d m => matchedJoinCollision ε f s v i j) := by
  simp only [matchedJoinCollision,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ fun t _ => IsPolyFn.sum _ fun w _ => (nonfresh_poly t w i j).smul _

theorem matchedJoinCollision_mean {s : ℕ} (hs : 2 ≤ s) (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (i j : Fin d) : (∫ v : Smpl d m, matchedJoinCollision ε f s v i j ∂gaussianSample d m)=0 := by
  simp only [matchedJoinCollision,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [integral_finsetSum _ (fun t _ => (IsPolyFn.sum _ fun w _ => (nonfresh_poly t w i j).smul _).integrable)]
  apply Finset.sum_eq_zero
  intro t _
  rw [integral_finsetSum _ (fun w _ => ((nonfresh_poly t w i j).smul _).integrable)]
  apply Finset.sum_eq_zero
  intro w _
  rw [integral_const_mul,nonfresh_word_mean hs t w i j,mul_zero]

/-- Exact mean of the fully compensated, tail-matched remainder throughout
the positive-location block after the first step. -/
theorem matchedRemainder_mean {s : ℕ} (hd : 0< d) (hm : 0 < m) (hs : 2 ≤ s)
    (ε : ℝ) (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    (∫ v : Smpl d m, matchedRemainder ε f s v i j ∂gaussianSample d m) = 0 := by
  have hp : 0< s-1 := by omega
  let P := fun w : Fin (s-1) → f.support => cappedWord ε d w ∧ ¬overBudget ε d w
  let F := fun (v : Smpl d m) => matchedJoinCollision ε f s v i j - selectedWords f P v i j
  let g := shortInput (markedTreeCutoff (ε/16) d) f
  have hfix : Integrable F (gaussianSample d m) :=
    (matched_join_poly (m:=m) ε f s i j).integrable.sub ((selected_poly f P i j).integrable)
  have he : (∫ v : Smpl d m, matchedJoinCollision ε f s v i j - selectedWords f P v i j ∂gaussianSample d m) = 0 := by
    rw [integral_sub (matched_join_poly _ _ _ _ _).integrable (selected_poly _ _ _ _).integrable,
      matchedJoinCollision_mean hs,selectedWords_mean hp,sub_zero]
  simp_rw [matchedRemainder_eq_collision (by omega : 0< s),linearCostLevel,ite_eq_right hp.ne']
  split_ifs
  · simp only [Matrix.sub_apply]
    change (∫ v : Smpl d m, F v - randomCollisionPart g s v i j ∂gaussianSample d m) = 0
    rw [integral_sub hfix (random_poly g (by omega : 0< s) i j).integrable,
      randomCollisionPart_mean_eq_zero hd hm g (by omega : 1 ≤ s),sub_zero]
    exact he
  · simpa only [Matrix.sub_apply,Matrix.zero_apply,sub_zero] using he

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_remainder_centered` -/

section

/-! # The centered signed remainder for the low-level task

Subtracting the scalar first-location bias gives a single centered nonfresh
matrix on every witness location. Its tail at the displayed radius suffices
on each calibrated sample. -/

open MeasureTheory Filter Matrix
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- The signed, tail-matched collision after subtracting its entrywise mean.
Only the first location requires a correction on the calibrated samples. -/
noncomputable def centeredMatchedRemainder {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  matchedRemainder ε f s v -
    Matrix.of (fun i j => ∫ x, matchedRemainder ε f s x i j ∂gaussianSample d m)

/-- The only nonzero centering matrix on the positive block is the scalar
first-location correction, computed on the original Gaussian sample. -/
theorem matched_mean_eq_first_bias {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (b : ℕ → ℕ → ℝ)
    {d m s : ℕ} (hd : 0< d) (hm : 0 < m) (hs : 0< s) :
    let f := retainedWith ε b (witness hε hu).size d
    (Matrix.of fun i j => ∫ v, matchedRemainder ε f s v i j ∂gaussianSample d m) =
      if s=1 then firstRemainderMean ε f d m else 0 := by
  intro f
  by_cases h : s=1
  · subst s
    simpa only [ite_true] using matchedRemainder_first_mean hε hu b d m
  rw [ite_eq_right h]
  ext i j
  exact matchedRemainder_mean hd hm (by omega) ε f i j

/-- The original low-level task follows from concentration of just the
centered nonfresh sum, with identical tail selection at the product and
forward chain. No independence between its terms is assumed. -/
theorem lowLevelTail_of_centered_matched {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hcenter : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/128 <
        ‖centeredMatchedRemainder ε (retainedWith ε b (witness hε hu).size d) s v‖} ≤
          ENNReal.ofReal (1/(8*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size := by
  apply lowLevelTail_of_matched_remainder hε hu hs fam
  filter_upwards [hcenter,calibrated_first_remainder_mean_fits_fixed hε hu hs fam 128 (by norm_num),
    calibrated_backtrack_inputs hε hu hs fam]
    with d hcenter hb ⟨hd,hdm,_⟩ s hs'
  let f := retainedWith ε b (witness hε hu).size d
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)/128
  let M : Mat d := Matrix.of fun i j => ∫ v, matchedRemainder ε f s v i j ∂gaussianSample d (m d)
  have hm : 0 < m d := hd.trans_le hdm
  have hM : ‖M‖ ≤ r := by
    dsimp only [M]
    rw [matched_mean_eq_first_bias hε hu b hd hm (Finset.mem_Icc.mp hs').1]
    split_ifs
    · exact hb
    · rw [norm_zero]
      dsimp [r]
      positivity
  apply (measure_mono ?_).trans (hcenter s hs')
  intro v (hv : (d:ℝ)^(-(1/2:ℝ)+ε/8)/64 < ‖matchedRemainder ε f s v‖)
  by_contra h
  have hlow : ‖centeredMatchedRemainder ε f s v‖ ≤ r := le_of_not_gt h
  have ht := (norm_add_le (matchedRemainder ε f s v-M) M).trans (add_le_add hlow hM)
  rw [sub_add_cancel] at ht
  refine hv.not_ge (ht.trans_eq ?_)
  dsimp [r]; ring

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_fluctuation_first_split` -/

section

/-! # The two random terms in the first centered remainder

The finite norm correction cancels its scalar Gaussian mean on every sample.
The two remaining differences are the nonbacktracking and centered-backtracking
terms on exactly the filters in the original first collision. -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  ShortCollision HorizontalTasks

/-- The remaining first-location random term after accounting for the
diagonal centered backtrack. -/
noncomputable def nonbacktrackingDifference {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  nonbacktrackingCollisionLevel (f.filter (cappedTree ε d)) 1 v -
    nonbacktrackingCollisionLevel (shortInput (markedTreeCutoff (ε/16) d) f) 1 v

theorem first_centered_split {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (b : ℕ → ℕ → ℝ)
    {d m : ℕ} (hd : 0< d) (hm : 0 < m) (hgate : 3 ≤ (d:ℝ)^((ε/16)/100))
    (v : Fin m → Fin d → ℝ) :
    let f := retainedWith ε b (witness hε hu).size d
    centeredMatchedRemainder ε f 1 v = nonbacktrackingDifference ε f v + backtrackDifference ε f v := by
  intro f
  have hcal : (m:ℝ)/(d:ℝ)^2=aspect d m / 2 := by unfold aspect; ring
  rw [centeredMatchedRemainder,matchedRemainder_first_mean hε hu b d m,
    matchedRemainder_eq_remaining_initial hε hu b (by decide : 1≤3840),remainingLowCollision,
    shortCollision_eq_filtered,semicircleCollision_eq_three_sectors _ (by decide : 0<1),
    backtrackNormCorrection_one_eq_scalar hd hm hcal, first_remainder_mean_eq_scalar hd hm]
  have hg : (1:ℝ)+2 ≤ (d:ℝ)^((ε/16)/100) := by linarith
  simp only [Nat.cast_one,hg,ite_true,randomCollisionPart,nonbacktrackingDifference,backtrackDifference]
  abel

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_fluctuation_join` -/

section

/-! # Selecting nonfresh collisions by their tail word

At every positive location we may select tail words before multiplying by
the head. The corresponding forward chain cancels on each Gaussian sample.
The preceding-level subtraction has the same word mask at its own length. -/

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof ShortCollision
open private shortLevel_one_sum from roadmap.critical_remainder
open EllipsoidFitting.Roadmap.HorizontalTasks (cappedWord overBudget)

private abbrev W (f : DerivationTree →₀ ℝ) (j : ℕ) := Fin j → f.support

/-- The tail restriction already present in the centered remainder. -/
def allowedTail {f : DerivationTree →₀ ℝ} {s : ℕ} (ε : ℝ) (d : ℕ) (w : W f s) : Prop :=
  (∀ i, cappedTree ε d (w i).val) ∧ (∑ i, ((w i).val.cost:ℝ)) ≤ wordCostBudget ε d s

/-- The same arbitrary tail selection, with the original capped head attached. -/
def forwardSelection {f : DerivationTree →₀ ℝ} {s : ℕ} (ε : ℝ) (d : ℕ)
    (P : W f s → Prop) (w : W f (s+1)) : Prop :=
  cappedTree ε d (w 0).val ∧ P (fun i => w i.succ)

/-- The nonfresh terms with the indicated tail selection, on the original sample. -/
noncomputable def nonfreshSelection {d m s : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (P : W f s → Prop) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ t : f.support, ∑ w : W f s, (if cappedTree ε d t.val ∧ P w then f t.val*∏ i,f (w i).val else 0) •
    collisionMatrix (Cactus.encode t.val) (FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val))) v

theorem nonfreshSelection_eq {d m s : ℕ} (hs : 0< s) (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (P : W f s → Prop) (v : Fin m → Fin d → ℝ) :
    nonfreshSelection ε f P v = shortLevel f (cappedTree ε d) 1 v * selectedWords f P v -
      selectedWords f (forwardSelection ε d P) v := by
  symm
  apply sub_eq_iff_eq_add'.mpr
  rw [shortLevel_one_sum,selectedWords,selectedWords,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) => f.support))]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp_rw [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [nonfreshSelection,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [chain_cons_supported hs,matrix_product_eq_join_add_collision]
  simp only [forwardSelection]
  by_cases ht : cappedTree ε d t.val <;> by_cases hw : P w <;> simp [ht,hw,smul_add]

private theorem nonfresh_partition {d m s : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (P : W f s → Prop) (v : Fin m → Fin d → ℝ) :
    matchedJoinCollision ε f s v =
      nonfreshSelection ε f (fun w => allowedTail ε d w ∧ P w) v +
      nonfreshSelection ε f (fun w => allowedTail ε d w ∧ ¬P w) v := by
  simp only [matchedJoinCollision,nonfreshSelection,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro w _
  have he : matchedForwardWord ε d (Fin.cons t w) ↔ cappedTree ε d t.val ∧ allowedTail ε d w :=
    matchedForwardWord_cons ε d t w
  by_cases h : P w <;> by_cases ht : cappedTree ε d t.val <;>
    by_cases hw : allowedTail ε d w <;> simp [he,h,ht,hw]

/-- The positive-length piece of a chosen subset of the preceding-level
subtraction. The identity at level zero is kept in the complementary field. -/
noncomputable def selectedPreceding {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (j : ℕ) (P : W f j → Prop) (v : Fin m → Fin d → ℝ) : Mat d :=
  if j=0 then 0 else selectedWords f (fun w => allowedTail ε d w ∧ P w) v

private theorem previous_partition {d m j : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (P : W f j → Prop) (v : Fin m → Fin d → ℝ) :
    linearCostLevel ε f j v = selectedPreceding ε f j P v +
      (if j=0 then 1 else selectedWords f (fun w => allowedTail ε d w ∧ ¬P w) v) := by
  by_cases hj : j=0
  · simp [hj,linearCostLevel,selectedPreceding]
  simp only [linearCostLevel,selectedPreceding,hj,ite_false,selectedWords,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have he : (cappedWord ε d w ∧ ¬overBudget ε d w) ↔ allowedTail ε d w := by
    simp only [cappedWord,overBudget,allowedTail,not_lt]
  by_cases h : P w <;> by_cases hw : allowedTail ε d w <;> simp [he,h,hw]

/-- A literal signed contribution to the centered fluctuation for any
choice of tail predicates, including every collision type and its matching
lower-order subtraction. -/
noncomputable def collisionContribution {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (P : (j : ℕ) → W f j → Prop) (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  nonfreshSelection ε f (fun w => allowedTail ε d w ∧ P s w) v -
    selectedPreceding ε f (s-1) (P (s-1)) v

/-- Removing the selected sector leaves precisely the complementary
nonfresh terms and their preceding words, with the prescribed finite
subtractions and centering matrix. -/
theorem centered_sub_contribution {d m s : ℕ} (hs : 0< s) (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (P : (j : ℕ) → W f j → Prop) (v : Fin m → Fin d → ℝ) :
    centeredMatchedRemainder ε f s v - collisionContribution ε f P s v =
      nonfreshSelection ε f (fun w => allowedTail ε d w ∧ ¬P s w) v -
      (if s-1=0 then 1 else selectedWords f (fun w => allowedTail ε d w ∧ ¬P (s-1) w) v) -
      (if (s:ℝ)+2≤(d:ℝ)^((ε/16)/100)
       then randomCollisionPart (shortInput (markedTreeCutoff (ε/16) d) f) s v else 0) -
      Matrix.of (fun i j => ∫ x,matchedRemainder ε f s x i j ∂gaussianSample d m) := by
  rw [centeredMatchedRemainder,matchedRemainder_eq_collision hs,nonfresh_partition ε f (P s),
    previous_partition ε f (P (s-1)),collisionContribution]
  abel

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_fluctuation_multiscale` -/

section

/-! # Concentration for the collision terms with too few large trees

The squared coefficient law has an inverse-cubic deficit when letters
larger than T are excluded. A word violating the lower count at any eligible
cutoff has negligible squared mass. The matrix estimate keeps the selection
matched across the product and the forward chain. -/

open MeasureTheory Filter Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  VerticalTailVariance ShortCollision
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private capped_head_failure from roadmap.critical_remainder
private abbrev W_critical_fluctuation_multiscale (f : DerivationTree →₀ ℝ) (j : ℕ) := Fin j → f.support

/-- Lower bound on the mass deficit when only children of cost at most T
are allowed in a calibrated word. -/
noncomputable def frequencyGap (T : ℕ) : ℝ := 1/(18432*((T:ℝ)+1)^3)

/-- A tail violates at least one count estimate whose expected number of
large children exceeds the logarithmic probability budget. -/
def sparseTail {f : DerivationTree →₀ ℝ} (d : ℕ) (eligible : ℕ → Prop) (j : ℕ) (w : W_critical_fluctuation_multiscale f j) : Prop :=
  ∃ T ∈ Finset.range d, eligible T ∧ 324*Real.log d ≤ frequencyGap T*j ∧ fewLong T (frequencyGap T) w

private theorem sparse_mass {d j : ℕ} (hd : 0< d) {γ : ℝ} (hg : 0≤γ)
    (f : DerivationTree →₀ ℝ) (hV : orderedMass γ f ≤ 1) (eligible : ℕ → Prop)
    (hgap : ∀ T, eligible T → orderedMass γ (shortInput T f) ≤ 1-frequencyGap T) :
    (∑ w : W_critical_fluctuation_multiscale f j, if sparseTail d eligible j w then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤
      1/(d:ℝ)^80 := by
  let a := fun w : W_critical_fluctuation_multiscale f j => ∏ i,γ^(w i).val.cost*(f (w i).val)^2
  let A := fun (T : ℕ) (w : W_critical_fluctuation_multiscale f j) =>
    if eligible T ∧ 324*Real.log d ≤ frequencyGap T*j ∧ fewLong T (frequencyGap T) w then a w else 0
  have ha (w) : 0≤ a w := Finset.prod_nonneg fun i _ => mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hA (T w) : 0≤ A T w := by dsimp only [A]; split_ifs <;> first | exact ha w | exact le_rfl
  have hb (T) : ∑ w,A T w ≤ 1/(d:ℝ)^81 := by
    by_cases hT : eligible T
    · by_cases hnum : 324*Real.log d ≤ frequencyGap T*j
      · have h := few_long_mass (j:=j) (T:=T) (N:=81) hd hg f hV (hgap T hT) (by norm_num; exact hnum)
        simpa only [A,hT,hnum,true_and,a] using h
      · simp [A,hnum,hT]
    · simp [A,hT]
  calc
    _ ≤ ∑ w : W_critical_fluctuation_multiscale f j,∑ T ∈ Finset.range d,A T w := by
      apply Finset.sum_le_sum
      intro w _
      split_ifs with hw
      · obtain ⟨T,hTd,hT⟩ := hw
        have ht : A T w = a w := by simp [A,hT]
        exact ht.ge.trans (Finset.single_le_sum (fun t _ => hA t w) hTd)
      · exact Finset.sum_nonneg (fun t _ => hA t w)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _T ∈ Finset.range d,1/(d:ℝ)^81 := Finset.sum_le_sum (fun T _ => hb T)
    _ = _ := by
      have hd0 : (0:ℝ)< d := by exact_mod_cast hd
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      field_simp

private theorem calibrated_selected_levels {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (mask : (d j : ℕ) → W_critical_fluctuation_multiscale (retainedWith ε b (witness hε hu).size d) j → Prop)
    (hmask : ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, let f := retainedWith ε b (witness hε hu).size d
      (∑ w : W_critical_fluctuation_multiscale f j, if mask d j w then ∏ i,(aspect d (m d))^(w i).val.cost*(f (w i).val)^2 else 0)
        ≤ 1/(d:ℝ)^80) :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, 0< j →
      let f := retainedWith ε b (witness hε hu).size d
      let P := fun w : W_critical_fluctuation_multiscale f j => allowedTail ε d w ∧ mask d j w
      let μ := gaussianSample d (m d)
      μ {v | 1/(d:ℝ)^20 < ‖selectedWords f P v‖} ≤ ENNReal.ofReal (2/(d:ℝ)^39) ∧
      μ {v | 1/(d:ℝ)^20 < ‖selectedWords f (forwardSelection ε d P) v‖} ≤
        ENNReal.ofReal (2/(d:ℝ)^39) := by
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,hmask] with d ⟨hd,_,hc,_,hv,_⟩ hmask j hj
  let f := retainedWith ε b (witness hε hu).size d
  let γ := aspect d (m d)
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2 ≤ γ/2 := by dsimp [γ,aspect]; exact le_of_eq (by ring)
  have hV : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
  apply selected_tail_failure hd hj hg hcal f (retained_support_proper _ _ _ _ hc) hV
    (mask d j) _ _ (hmask j)
  · exact fun _ h => h.2
  · exact fun _ h => h.2.2

/-- One exceptional event controls the actual signed nonfresh collision
contribution at all locations and all cutoffs in the chosen family together. -/
theorem collision_contribution_tail_of_mass {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (mask : (d j : ℕ) → W_critical_fluctuation_multiscale (retainedWith ε b (witness hε hu).size d) j → Prop)
    (hmask : ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, let f := retainedWith ε b (witness hε hu).size d
      (∑ w : W_critical_fluctuation_multiscale f j, if mask d j w then ∏ i,(aspect d (m d))^(w i).val.cost*(f (w i).val)^2 else 0)
        ≤ 1/(d:ℝ)^80) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 d, 3/(d:ℝ)^12 <
        ‖collisionContribution ε f (mask d) s v‖} ≤ ENNReal.ofReal (6/(d:ℝ)^15) := by
  filter_upwards [calibrated_selected_levels hε hu hs fam mask hmask,capped_head_failure hε hu hs fam,
    eventually_ge_atTop (1:ℕ)] with d hlevels hhead hd
  let f := retainedWith ε b (witness hε hu).size d
  let μ := gaussianSample d (m d)
  let P := fun j (w : W_critical_fluctuation_multiscale f j) => allowedTail ε d w ∧ mask d j w
  let H := {v : Fin (m d) → Fin d → ℝ | (d:ℝ)^8 < ‖shortLevel f (cappedTree ε d) 1 v‖}
  let E := fun j => {v : Fin (m d) → Fin d → ℝ | 1/(d:ℝ)^20 < ‖selectedWords f (P j) v‖}
  let F := fun j => {v : Fin (m d) → Fin d → ℝ | 1/(d:ℝ)^20 < ‖selectedWords f (forwardSelection ε d (P j)) v‖}
  let J := Finset.Ico 1 d
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hsum : μ (⋃ j∈J,E j ∪ F j) ≤ ENNReal.ofReal (4/(d:ℝ)^38) := by
    apply (measure_biUnion_finset_le _ _).trans
    have hb (j) (hj : j ∈ J) : μ (E j ∪ F j) ≤ ENNReal.ofReal (4/(d:ℝ)^39) := by
      obtain ⟨he,hf⟩ := hlevels j (Finset.mem_Ico.mp hj).1
      apply (measure_union_le _ _).trans ((add_le_add he hf).trans ?_)
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    apply (Finset.sum_le_sum hb).trans
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have hcard : (J.card:ℝ) ≤ d := by exact_mod_cast (show J.card≤ d by simp [J])
    exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤4/(d:ℝ)^39)).trans_eq (by field_simp)
  apply (measure_mono (t:=H ∪ ⋃ j∈J,E j ∪ F j) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hhead hsum).trans ?_))
  · rintro v ⟨s,hJ,hbad⟩
    by_contra hn
    have hH : ‖shortLevel f (cappedTree ε d) 1 v‖ ≤ (d:ℝ)^8 := le_of_not_gt (fun h => hn (Or.inl h))
    have hEF (j) (hj : j ∈ J) : v ∉ E j ∪ F j := fun h =>
      hn (Or.inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩))
    have hE (j) (hj : j ∈ J) : ‖selectedWords f (P j) v‖ ≤ 1/(d:ℝ)^20 :=
      le_of_not_gt (fun h => hEF j hj (Or.inl h))
    have hF : ‖selectedWords f (forwardSelection ε d (P s)) v‖ ≤ 1/(d:ℝ)^20 :=
      le_of_not_gt (fun h => hEF s hJ (Or.inr h))
    have hp : ‖selectedPreceding ε f (s-1) (mask d (s-1)) v‖ ≤ 1/(d:ℝ)^20 := by
      by_cases h0 : s-1=0
      · simp [selectedPreceding,h0]
      · simp only [selectedPreceding,h0,ite_false]
        exact hE _ (Finset.mem_Ico.mpr ⟨by omega,by have := (Finset.mem_Ico.mp hJ).2; omega⟩)
    have hprod := (norm_mul_le _ _).trans (mul_le_mul hH (hE s hJ) (norm_nonneg _) (by positivity))
    have hnorm := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hprod hF)) hp)
    rw [collisionContribution,nonfreshSelection_eq (Finset.mem_Ico.mp hJ).1] at hbad
    apply hbad.not_ge (hnorm.trans ?_)
    have hle := one_div_le_one_div_of_le (by positivity : 0<(d:ℝ)^12) (pow_le_pow_right₀ hd1 (by decide : 12≤20))
    rw [show (d:ℝ)^8*(1/(d:ℝ)^20)=1/(d:ℝ)^12 by field_simp]
    linarith only [hle,show 1/(d:ℝ)^12+1/(d:ℝ)^12+1/(d:ℝ)^12=3/(d:ℝ)^12 by ring]
  · rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hle := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0<(d:ℝ)^15)
      (pow_le_pow_right₀ hd1 (by decide : 15≤38))
    linarith only [hle,show 2/(d:ℝ)^15+4/(d:ℝ)^15=6/(d:ℝ)^15 by ring]

/-- Concentration of the portion violating any eligible inverse-cubic
large-tree count. The bound is uniform through both full witness blocks. -/
theorem calibrated_sparse_collision_tail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 d, 3/(d:ℝ)^12 <
        ‖collisionContribution ε f (sparseTail d (fun T => 10000*(T+1) ≤ degree ε d)) s v‖} ≤
          ENNReal.ofReal (6/(d:ℝ)^15) := by
  apply collision_contribution_tail_of_mass hε hu hs fam
  filter_upwards [calibrated_short_mass_gap_linear hε hu fam,calibrated_backtrack_inputs hε hu hs fam]
    with d hgap ⟨hd,_,hc,_,hv,_⟩ j
  let γ := aspect d (m d)
  let f := retainedWith ε b (witness hε hu).size d
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hV : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
  exact sparse_mass hd hg f hV _ hgap

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_fluctuation_profile` -/

section

/-! # Root arities and tree costs in the centered collision

At every statistically resolvable arity threshold, the number of large
branching roots lies between two inverse-cube bounds. The second cost
moment also limits the number of large trees. The contribution excluded by
these bounds has negligible operator norm on the actual witness sample. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  VerticalTailVariance ShortCollision
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

private abbrev W_critical_fluctuation_profile (f : DerivationTree →₀ ℝ) (j : ℕ) := Fin j → f.support

/-- Too few or too many high-arity roots, or too many large-cost trees,
at any threshold in the respective range of estimates. -/
def outsideFrequencyBounds {f : DerivationTree →₀ ℝ} (d K j : ℕ) (w : W_critical_fluctuation_profile f j) : Prop :=
  ∃ T ∈ Finset.range d,
    (10000*(T+1)≤ K ∧ 328*Real.log d ≤ frequencyGap T*j ∧
      letterCount (fun t : f.support => T< rootArity t.val) w ≤ frequencyGap T*j/4) ∨
    2*(300000000/((T:ℝ)+1)^2)*j+82*Real.log d ≤ letterCount (fun t : f.support => T< t.val.cost) w ∨
    (10000*(T+1)≤ K ∧
      2*(1025/((T:ℝ)+1)^3)*j+82*Real.log d ≤ letterCount (fun t : f.support => T< rootArity t.val) w)

private theorem large_cost_mass {γ : ℝ} (hg : 0≤γ) (f : DerivationTree →₀ ℝ)
    (T : ℕ) (hM : FiniteForcing.costMoment γ f ≤ 300000000) :
    (∑ t : f.support, @ite ℝ (T< t.val.cost) (Classical.propDecidable _) (γ^t.val.cost*(f t.val)^2) 0) ≤
      300000000/((T:ℝ)+1)^2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [Finset.sum_mul]
  apply le_trans _ hM
  unfold FiniteForcing.costMoment
  rw [←Finset.sum_coe_sort f.support]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : T< t.val.cost
  · simp only [ht,ite_true]
    have h : (T:ℝ)+1 ≤ t.val.cost := by exact_mod_cast ht
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
  · simp only [ht,ite_false,zero_mul]
    positivity

private theorem frequency_mass {d K j : ℕ} (hd : 3≤ d) {γ : ℝ} (hg : 0≤γ)
    (f : DerivationTree →₀ ℝ) (hV : orderedMass γ f ≤ 1) (hM : FiniteForcing.costMoment γ f ≤ 300000000)
    (hroot : ∀ T, 10000*(T+1)≤ K →
      (∑ t ∈ f.support.filter (fun t => rootArity t≤ T), γ^t.cost*(f t)^2) ≤ 1-frequencyGap T)
    (hrootUpper : ∀ T, 10000*(T+1)≤ K →
      (∑ t ∈ f.support.filter (fun t => T< rootArity t), γ^t.cost*(f t)^2) ≤ 1025/((T:ℝ)+1)^3) :
    (∑ w : W_critical_fluctuation_profile f j, if outsideFrequencyBounds d K j w then ∏ i,γ^(w i).val.cost*(f (w i).val)^2 else 0) ≤
      1/(d:ℝ)^80 := by
  let p := fun t : f.support => γ^t.val.cost*(f t.val)^2
  let a := fun w : W_critical_fluctuation_profile f j => ∏ i,p (w i)
  let root := fun T (t : f.support) => T< rootArity t.val
  let cost := fun T (t : f.support) => T< t.val.cost
  let L := fun T (w : W_critical_fluctuation_profile f j) => 10000*(T+1)≤ K ∧ 328*Real.log d ≤ frequencyGap T*j ∧
    letterCount (root T) w ≤ frequencyGap T*j/4
  let U := fun (T : ℕ) (w : W_critical_fluctuation_profile f j) => 2*(300000000/((T:ℝ)+1)^2)*j+82*Real.log d ≤ letterCount (cost T) w
  let R := fun (T : ℕ) (w : W_critical_fluctuation_profile f j) => 10000*(T+1)≤ K ∧
    2*(1025/((T:ℝ)+1)^3)*j+82*Real.log d ≤ letterCount (root T) w
  have hpos : 0< d := by omega
  have hd0 : (0:ℝ)< d := by exact_mod_cast hpos
  have hp (t) : 0≤ p t := mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have ha (w) : 0≤ a w := Finset.prod_nonneg fun i _ => hp _
  have hm : ∑ t,p t ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hV
  have hlow (T) : (∑ w, if L T w then a w else 0) ≤ 1/(d:ℝ)^82 := by
    by_cases ht : 10000*(T+1)≤ K
    · by_cases hb : 328*Real.log d ≤ frequencyGap T*j
      · have hs : (∑ t : f.support, @ite ℝ (root T t) (Classical.propDecidable _) 0 (p t)) ≤ 1-frequencyGap T := by
          apply le_trans _ (hroot T ht)
          rw [Finset.sum_filter,←Finset.sum_coe_sort f.support]
          apply Finset.sum_le_sum
          intro t _
          by_cases h : T< rootArity t.val
          · simp [root,h,not_le_of_gt h]
          · simp [p,root,h,le_of_not_gt h]
        have h := few_letters_mass p (root T) hp hm hs j
        simp only [L,ht,hb,true_and,a]
        apply h.trans
        calc _ ≤ Real.exp (Real.log d*(-(82:ℝ))) := Real.exp_le_exp.mpr (by linarith only [hb])
             _ = _ := by rw [←Real.rpow_def_of_pos hd0,Real.rpow_neg hd0.le]; norm_num [one_div]
      · simp [L,hb,ht]
    · simp [L,ht]
  have hupper (T) : (∑ w, if U T w then a w else 0) ≤ 1/(d:ℝ)^82 :=
    many_letters_mass p (cost T) hp hm (large_cost_mass hg f T hM) hpos j 82
  have hrootHigh (T) : (∑ w, if R T w then a w else 0) ≤ 1/(d:ℝ)^82 := by
    by_cases ht : 10000*(T+1)≤ K
    · have hx : (∑ t : f.support, @ite ℝ (root T t) (Classical.propDecidable _) (p t) 0) ≤
          1025/((T:ℝ)+1)^3 := by
        apply le_trans _ (hrootUpper T ht)
        rw [Finset.sum_filter,←Finset.sum_coe_sort f.support]
        exact (Finset.sum_congr rfl (fun t _ => by by_cases h : T< rootArity t.val <;> simp [root,p,h])).le
      simpa only [R,ht,true_and,a,Nat.cast_ofNat] using many_letters_mass p (root T) hp hm hx hpos j 82
    · simp [R,ht]
  let B := fun T (w : W_critical_fluctuation_profile f j) => (if L T w then a w else 0)+(if U T w then a w else 0)+
    (if R T w then a w else 0)
  have hb (T w) : 0≤ B T w := by
    dsimp only [B]
    split_ifs <;> linarith only [ha w]
  have hB (T) : ∑ w,B T w ≤ 3/(d:ℝ)^82 := by
    dsimp only [B]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    exact (add_le_add (add_le_add (hlow T) (hupper T)) (hrootHigh T)).trans_eq (by ring)
  calc
    _ ≤ ∑ w : W_critical_fluctuation_profile f j,∑ T ∈ Finset.range d,B T w := by
      apply Finset.sum_le_sum
      intro w _
      split_ifs with hw
      · obtain ⟨T,ht,h⟩ := hw
        have h' : a w ≤ B T w := by
          change a w ≤ (if L T w then a w else 0)+(if U T w then a w else 0)+(if R T w then a w else 0)
          rcases (show L T w ∨ U T w ∨ R T w from h) with hL | hU | hR <;>
            split_ifs <;> linarith only [ha w]
        exact h'.trans (Finset.single_le_sum (fun t _ => hb t w) ht)
      · exact Finset.sum_nonneg fun t _ => hb t w
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _T ∈ Finset.range d,3/(d:ℝ)^82 := Finset.sum_le_sum fun T _ => hB T
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hd3 : (3:ℝ)≤ d := by exact_mod_cast hd
      calc _ = 3/(d:ℝ)^81 := by field_simp
           _ ≤ (d:ℝ)/(d:ℝ)^81 := div_le_div_of_nonneg_right hd3 (by positivity)
           _ = _ := by field_simp

/-- Every deterministic subset of the words violating one or more counts
has a negligible signed contribution simultaneously through all locations.
The exceptional event may depend on which subset is chosen. -/
theorem calibrated_frequency_subsector {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (mask : (d j : ℕ) → W_critical_fluctuation_profile (retainedWith ε b (witness hε hu).size d) j → Prop)
    (hsub : ∀ d j w, mask d j w → outsideFrequencyBounds d (degree ε d) j w) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 d, 3/(d:ℝ)^12 <
        ‖collisionContribution ε f (mask d) s v‖} ≤ ENNReal.ofReal (6/(d:ℝ)^15) := by
  apply collision_contribution_tail_of_mass hε hu hs fam
  filter_upwards [calibrated_low_arity_mass_gap_linear hε hu fam, calibrated_high_arity_mass_upper hε hu fam,
    calibrated_backtrack_inputs hε hu hs fam, eventually_ge_atTop (3:ℕ)] with d hroot hrootUpper ⟨_,_,hc,_,hv,hM⟩ hd j
  let f := retainedWith ε b (witness hε hu).size d
  let γ := aspect d (m d)
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hV : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
  apply le_trans _ (frequency_mass (j:=j) hd hg f hV hM hroot hrootUpper)
  apply Finset.sum_le_sum
  intro w _
  by_cases h : mask d j w
  · simp only [h,hsub d j w h,ite_true]; exact le_rfl
  · simp only [h,ite_false]
    split_ifs <;> first | exact le_rfl | exact Finset.prod_nonneg fun i _ => mul_nonneg (pow_nonneg hg _) (sq_nonneg _)

/-- The part of the centered collision that still needs an operator bound. Its
nonfresh summands and preceding words satisfy the whole family of counts. -/
noncomputable def frequencyRemainder {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  centeredMatchedRemainder ε f s v - collisionContribution ε f (outsideFrequencyBounds d (degree ε d)) s v

/-- Unconditional operator bound on the difference from the actual centered
fluctuation, on one event throughout the witness block. -/
theorem calibrated_frequency_remainder {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 d, 3/(d:ℝ)^12 <
        ‖centeredMatchedRemainder ε f s v-frequencyRemainder ε f s v‖} ≤ ENNReal.ofReal (6/(d:ℝ)^15) := by
  simpa only [frequencyRemainder,sub_sub_cancel] using calibrated_frequency_subsector hε hu hs fam
    (fun d => outsideFrequencyBounds d (degree ε d)) (fun _ _ _ h => h)

end EllipsoidFitting.Roadmap.HorizontalTasks

end
