import roadmap.critical_glue_block_projection
import roadmap.critical_glue_fiber_root_count
import roadmap.critical_occupied_leading_energy
import roadmap.critical_single_column_diagonal_sum
import roadmap.critical_glue_kernel_cost_energy
import roadmap.critical_glue_full_sum

/-!
# Critical single column

This module collects the following parts, each in its own section:

- `critical_single_column_offdiag`: Exposing the boundary columns of a separated single-column contact
- `critical_single_column_mixed`: Mixed external columns of the single-extra-column collision
- `critical_single_column_offdiag_energy`: Fixed-entry energy of the exposed two-root kernel
- `critical_single_column_offdiag_panel`: A common dense root kernel in a reserved block of columns
- `critical_single_column_offdiag_reconstruction`: Reconstructing the single-column contact from reserved panels
-/

/-! ## `critical_single_column_offdiag` -/

section

/-! # Exposing the boundary columns of a separated single-column contact

When neither exterior column is shared, each exterior coordinate occurs
linearly on the root of its own tree. The remaining Hermite matrix depends
only on the other columns. -/

open MeasureTheory Matrix
open scoped Classical BigOperators NNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative PhysicalColumnLeverage
  GaussianLinearHilbertMoment
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private T from roadmap.critical_nonback_geometry
open private pairSector_poly from roadmap.critical_nonback_geometry
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

/-- Both exterior columns are exclusive to their own tree. -/
def exclusiveEnds (z : PairRecord f d m) : Prop :=
  z.source ∉ Set.range z.2.2.rightCircle ∧ z.target ∉ Set.range z.2.2.leftCircle

theorem exclusiveEnds_ne {z : PairRecord f d m} (h : exclusiveEnds z) : z.source≠z.target :=
  fun e => h.1 (e ▸ Set.mem_range_self _)

theorem separated_of_rowRepeats_zero (z : PairRecord f d m) (h : rowRepeats z.2.2=0) : z.Separate := by
  rw [rowRepeats_eq,Finset.card_eq_zero] at h
  intro a b he
  have hh : b∈Finset.univ.filter (fun t => z.2.2.rightSquare t∈Set.range z.2.2.leftSquare) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,he⟩
  simpa only [h,Finset.notMem_empty] using hh

private theorem boundary_unit (t : DerivationTree) (s : Fin (T t).squares ↪ Fin m)
    (c : Fin (T t).circles ↪ Fin d) (b : Fin (T t).circles)
    (hb : b=(T t).left ∨ b=(T t).right) (r : Fin m) :
    (T t).placedIndex (Cactus.encode_index_le_two t) s c r (c b) = if r=s (glueRoot t) then 1 else 0 := by
  by_cases hs : r∈Set.range s
  · obtain ⟨a,rfl⟩ := hs
    have he := Cactus.encode_rootedBoundary t a.val
    rw [placedIndex_apply]
    by_cases ha : a=glueRoot t
    · subst a
      rw [ite_eq_left rfl]
      apply Fin.ext
      rcases hb with rfl|rfl
      · exact he.1.trans (ite_eq_left rfl)
      · exact he.2.trans (ite_eq_left rfl)
    · rw [ite_eq_right (fun h => ha (s.injective h))]
      apply Fin.ext
      have h0 : a.val≠0 := fun h => ha (Fin.ext h)
      rcases hb with rfl|rfl
      · exact he.1.trans (ite_eq_right h0)
      · exact he.2.trans (ite_eq_right h0)
  · have hn : r≠s (glueRoot t) := by rintro rfl; exact hs (Set.mem_range_self _)
    rw [(T t).placedIndex_eq_zero_of_not_mem_squareRange _ s c hs,ite_eq_right hn]

theorem pair_weight_expose_exclusive_ends (z : PairRecord f d m) (hc : cellsDisjoint z.2.2)
    (he : exclusiveEnds z) (v : Fin m → Fin d → ℝ) :
    z.2.2.weight v = v (z.2.2.leftSquare (glueRoot z.1.val)) z.source *
      v (z.2.2.rightSquare (glueRoot z.2.1.val)) z.target *
      coordinateHermite (eraseOuter (pairIndex z.2.2) z.source z.target) v := by
  rw [weight_eq_pairHermite z.2.2 hc]
  apply coordinateHermite_factor_outer _ _ _ _ _ (exclusiveEnds_ne he)
  · intro r
    have hR : rightIndex z.2.2 r z.source=0 :=
      (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ he.1
    have hL := boundary_unit z.1.val z.2.2.leftSquare z.2.2.leftCircle _ (Or.inl rfl) r
    change leftIndex z.2.2 r z.source=_ at hL
    rw [pairIndex,hR,hL]
    by_cases h : r=z.2.2.leftSquare (glueRoot z.1.val) <;> simp [h]
  · intro r
    have hL : leftIndex z.2.2 r z.target=0 :=
      (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ he.2
    rw [pairIndex,hL,ite_eq_left rfl]
    exact boundary_unit z.2.1.val z.2.2.rightSquare z.2.2.rightCircle _ (Or.inr rfl) r

/-- Signed matrix of the two boundary root rows after removing both exterior columns. -/
noncomputable def outerPairKernel (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) : Mat m := fun r t =>
  ∑ z : PairRecord f d m, if (P z ∧ z.source=i ∧ z.target=j) ∧
      z.2.2.leftSquare (glueRoot z.1.val)=r ∧ z.2.2.rightSquare (glueRoot z.2.1.val)=t then
    a z.1 z.2.1 * coordinateHermite (eraseOuter (pairIndex z.2.2) i j) v else 0

theorem outerPairKernel_refresh (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) (x y : Fin m → ℝ) :
    outerPairKernel f a P (refreshPhysicalPair v i j x y) i j=outerPairKernel f a P v i j := by
  ext r t
  unfold outerPairKernel
  exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp only [eraseOuter_refresh]

theorem outerPairKernel_poly (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (r t : Fin m) :
    IsPolyFn (fun v => outerPairKernel f a P v i j r t) := by
  apply IsPolyFn.sum
  intro z _
  split_ifs
  · exact (coordinateHermite_isPolyFn _).smul _
  · exact IsPolyFn.const _

theorem outerPairKernel_diag_zero (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → z.Separate) (v : Fin m → Fin d → ℝ)
    (i j : Fin d) (r : Fin m) : outerPairKernel f a P v i j r r=0 := by
  apply Finset.sum_eq_zero
  intro z _
  exact ite_eq_right (fun h => hp z h.1.1 _ _ (h.2.1.trans h.2.2.symm))

theorem pairSector_exclusive_bilinear (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → cellsDisjoint z.2.2 ∧ exclusiveEnds z)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    pairSector f a P v i j = (fun r => v r i) ⬝ᵥ (outerPairKernel f a P v i j *ᵥ (fun t => v t j)) := by
  simp only [pairSector,dotProduct,Matrix.mulVec,outerPairKernel,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext t; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : P z ∧ z.source=i ∧ z.target=j
  · rw [ite_eq_left h,pair_weight_expose_exclusive_ends z (hp z h.1).1 (hp z h.1).2,h.2.1,h.2.2]
    simp only [h,true_and,ite_and,ite_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true]
    ring
  · simp [h]

/-- Conditional Gaussian tail in units of the signed exterior kernel, at any moment order. -/
theorem pairSector_exclusive_entry_tail (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → cellsDisjoint z.2.2 ∧ exclusiveEnds z)
    (i j : Fin d) (hij : i≠j) (u : ℝ) (hu : 0< u) (q : ℕ) :
    gaussianSample d m {v | let K := outerPairKernel f a P v i j
        (d:ℝ)⁻¹*u*Real.sqrt (frobInner K K) < |pairSector f a P v i j|} ≤
      ENNReal.ofReal ((2*(q:ℝ)/u)^(2*q)) := by
  let K := fun v => outerPairKernel f a P v i j
  let E := {v | (d:ℝ)⁻¹*u*Real.sqrt (frobInner (K v) (K v)) < |pairSector f a P v i j|}
  have hK : Measurable K := Measurable.of_eval fun r => Measurable.of_eval fun t =>
    (outerPairKernel_poly f a P i j r t).continuous.measurable
  have hE : MeasurableSet E := by
    apply measurableSet_lt
    · simp only [frobInner_eq_sum]
      fun_prop (disch := exact (outerPairKernel_poly f a P i j _ _).continuous.measurable)
    · exact (pairSector_poly f a P i j).continuous.measurable.abs
  apply gaussianSample_probability_le_of_columnPair_fiber hE i j (by positivity)
  intro w
  let v := (sampleColumnTranspose d m).symm w
  have he (x y : Fin m → ℝ) : refreshPhysicalPair v i j x y∈E ↔
      (d:ℝ)⁻¹*u*Real.sqrt (frobInner (K v) (K v)) < |x ⬝ᵥ (K v *ᵥ y)| := by
    simp only [E,Set.mem_ofPred_eq,K,pairSector_exclusive_bilinear f a P hp,outerPairKernel_refresh,
      refreshPhysicalPair_apply_left v i j hij,refreshPhysicalPair_apply_right]
  change ((iidGaussian (Fin m) (d:ℝ≥0)⁻¹).prod _) {p | refreshPhysicalPair v i j p.1 p.2 ∈ E} ≤ _
  simp only [he]
  exact HorizontalPair.bilinear_tail hd (K v) hu q

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_mixed` -/

section

/-! # Mixed external columns of the single-extra-column collision

For distinct endpoints, the extra shared label can lie at only one endpoint.
That column has total Hermite degree three and the opposite endpoint has
degree one. Refreshing both columns gives an exact fourth-chaos polynomial
at the full retained tree cutoff. -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  GaussianMehler GaussianPolynomialEnergy
open private shared_card from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (sharedCols mem_shared)
open private target_ne_glue from roadmap.critical_glue_block_projection
open private onPanel split_on_panel from roadmap.critical_single_column_diagonal_sum

variable {m d : ℕ} {f : DerivationTree →₀ ℝ}

/-- Exactly one external label belongs to the opposite tree. -/
theorem mixed_end_alternatives (z : PairRecord f d m) (hk : circleRepeats z.2.2=1)
    (hne : z.source≠z.target) (hm : ¬exclusiveEnds z) :
    (z.source∈Set.range z.2.2.rightCircle ∧ z.target∉Set.range z.2.2.leftCircle) ∨
      (z.source∉Set.range z.2.2.rightCircle ∧ z.target∈Set.range z.2.2.leftCircle) := by
  have hsg : z.source≠z.glue := fun h => (by decide : (0:ℕ)≠1) (congrArg Fin.val (z.2.2.leftCircle.injective h))
  have htg := target_ne_glue z
  by_cases hl : z.source∈Set.range z.2.2.rightCircle
  · left
    refine ⟨hl,fun hr => ?_⟩
    have hg : z.glue∈sharedCols z := (mem_shared z _).mpr ⟨Set.mem_range_self _,⟨_,z.2.2.glue.symm⟩⟩
    have hs : z.source∈sharedCols z := (mem_shared z _).mpr ⟨Set.mem_range_self _,hl⟩
    have ht : z.target∈sharedCols z := (mem_shared z _).mpr ⟨hr,Set.mem_range_self _⟩
    have hsub : {z.source,z.target,z.glue}⊆sharedCols z := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hs
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ht
      exact Finset.mem_singleton.mp hx ▸ hg
    have h := Finset.card_le_card hsub
    simp [hne,hsg,htg,shared_card,hk] at h
  · exact Or.inr ⟨hl,not_not.mp fun hr => hm ⟨hl,hr⟩⟩

theorem mixed_end_degrees (z : PairRecord f d m) (hs : z.Separate) (hk : circleRepeats z.2.2=1)
    (hne : z.source≠z.target) (hm : ¬exclusiveEnds z) :
    (colDegree z.rowIndex z.source=3 ∧ colDegree z.rowIndex z.target=1) ∨
      (colDegree z.rowIndex z.source=1 ∧ colDegree z.rowIndex z.target=3) := by
  have hsg : z.source≠z.glue := fun h => (by decide : (0:ℕ)≠1) (congrArg Fin.val (z.2.2.leftCircle.injective h))
  have htg := target_ne_glue z
  have hl : z.source∈Set.range z.2.2.leftCircle := Set.mem_range_self _
  have hr : z.target∈Set.range z.2.2.rightCircle := Set.mem_range_self _
  rcases mixed_end_alternatives z hk hne hm with h|h
  · left
    simp only [z.colDegree_eq hs,h.1,h.2,hsg,htg,hne,Ne.symm hne,hl,hr,ite_true,ite_false,or_self,or_true,true_or,eq_self,and_self]
  · right
    simp only [z.colDegree_eq hs,h.1,h.2,hsg,htg,hne,Ne.symm hne,hl,hr,ite_true,ite_false,or_self,or_true,true_or,eq_self,and_self]

private theorem two_end_degree (F : FourierIndex d m) (i j : Fin d) (hne : i≠j) :
    indexDegree (onPanel {i,j} F) = colDegree F i + colDegree F j := by
  rw [indexDegree,Finset.sum_comm]
  have he (c : Fin d) : (∑r,(onPanel {i,j} F r c).val) =
      (if c=i then colDegree F i else 0)+(if c=j then colDegree F j else 0) := by
    by_cases hi : c=i
    · subst c; simp [onPanel,hne,colDegree]
    by_cases hj : c=j
    · subst c; simp [onPanel,hi,colDegree]
    · simp [onPanel,hi,hj]
  simp only [he,Finset.sum_add_distrib]
  simp

/-- After both physical columns are refreshed, one mixed entry has fixed
degree four independently of the two tree costs. -/
theorem mixed_entry_quartic (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → z.Separate ∧ circleRepeats z.2.2=1 ∧ z.source≠z.target ∧ ¬exclusiveEnds z)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    ∃ W : SamplePoly d m,W∈chaosSubmodule d 4 ∧ ∀y,
      pairSector f a P (refreshGlueColumns {i,j} v y) i j=MvPolynomial.eval (fun x => y x.1 x.2) W := by
  let I : Finset (Fin d) := {i,j}
  let g := fun z : PairRecord f d m => onPanel I z.rowIndex
  let c := fun z : PairRecord f d m => a z.1 z.2.1*coordinateHermite (onPanel Iᶜ z.rowIndex) v
  let Q := fun z : PairRecord f d m => P z ∧ z.source=i ∧ z.target=j
  have hg z (hz : Q z) : indexDegree (g z)=4 := by
    obtain ⟨hsep,hk,hne,hm⟩ := hp z hz.1
    change indexDegree (onPanel {i,j} z.rowIndex)=4
    rw [←hz.2.1,←hz.2.2,two_end_degree _ _ _ hne]
    rcases mixed_end_degrees z hsep hk hne hm with h|h <;> rw [h.1,h.2]
  obtain ⟨W,hW,he⟩ := homogeneous_of_entries g c (fun z _ _ => Q z) (fun z _ _ hz => hg z hz)
  refine ⟨W (i,j),hW _,fun y => ?_⟩
  rw [←he]
  unfold pairSector
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : Q z
  · rw [ite_eq_left h,ite_eq_left h,z.weight_eq_rowIndex (hp z h.1).1,split_on_panel]
    exact (mul_assoc ..).symm
  · rw [ite_eq_right h,ite_eq_right h]

/-- The second moment in the two actual endpoint columns with all
outside columns fixed. -/
noncomputable def mixedEntryEnergy (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) (i j : Fin d) :=
  ∫ y,(pairSector f a P (refreshGlueColumns {i,j} v y) i j)^2 ∂gaussianSample d m

theorem mixed_entry_moment (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → z.Separate ∧ circleRepeats z.2.2=1 ∧ z.source≠z.target ∧ ¬exclusiveEnds z)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (q : ℕ) :
    (∫y,((pairSector f a P (refreshGlueColumns {i,j} v y) i j)^2)^q ∂gaussianSample d m) ≤
      ((8*(q:ℝ))^4*mixedEntryEnergy f a P v i j)^q := by
  obtain ⟨W,hW,he⟩ := mixed_entry_quartic f a P hp v i j
  let J := fun _ : Unit => W
  have h := homogeneous_sample_moment hd 4 q J (fun _ => hW)
  have he' y : MvPolynomial.eval (fun x => y x.1 x.2) (hilbertEnergyPolynomial J) =
      (pairSector f a P (refreshGlueColumns {i,j} v y) i j)^2 := by simp [hilbertEnergyPolynomial,J,he]
  simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_pow,he',mixedEntryEnergy] using h

open private pairSector_poly from roadmap.critical_nonback_geometry

/-- Uniform tail measured against the conditional squared energy of each
entry on the original Gaussian sample. This energy is determined by the
columns outside the two endpoints. -/
theorem mixed_entry_self_normalized_tail (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → z.Separate ∧ circleRepeats z.2.2=1 ∧ z.source≠z.target ∧ ¬exclusiveEnds z)
    (u : ℝ) (hu : 0< u) (q : ℕ) :
    gaussianSample d m {v | ∃ i j,u*mixedEntryEnergy f a P v i j < (pairSector f a P v i j)^2} ≤
      ENNReal.ofReal ((d:ℝ)^2*(((8*(q:ℝ))^4/u)^q)) := by
  let μ := gaussianSample d m
  let B := fun i j => {v | u*mixedEntryEnergy f a P v i j < (pairSector f a P v i j)^2}
  let p := (((8*(q:ℝ))^4/u)^q)
  have hprob i j : μ (B i j) ≤ ENNReal.ofReal p := by
    let I : Finset (Fin d) := {i,j}
    let F := fun v => (pairSector f a P v i j)^2
    let E := fun v => mixedEntryEnergy f a P v i j
    have hF : Measurable F := ((pairSector_poly f a P i j).pow 2).continuous.measurable
    have hE : Measurable E := by
      have hG := hF.comp (measurePreserving_refreshGlueColumns (m:=m) I).measurable
      exact hG.stronglyMeasurable.integral_prod_right'.measurable
    have hmeas : MeasurableSet (B i j) := measurableSet_lt (measurable_const.mul hE) hF
    apply gaussianSample_le_of_glue_block_fibers I hmeas
    intro v
    let X := fun y => F (refreshGlueColumns I v y)
    have hE' y : E (refreshGlueColumns I v y)=E v := by
      apply integral_congr_ae
      apply ae_of_all
      intro w
      have he : refreshGlueColumns I (refreshGlueColumns I v y) w=refreshGlueColumns I v w := by
        funext r c
        by_cases h : c∈I <;> simp [refreshGlueColumns,h]
      change F (refreshGlueColumns I (refreshGlueColumns I v y) w)=F (refreshGlueColumns I v w)
      rw [he]
    change μ {y | u*E (refreshGlueColumns I v y)< X y}≤_
    simp_rw [hE']
    obtain ⟨W,_,hev⟩ := mixed_entry_quartic f a P hp v i j
    have hX : IsPolyFn X := (show IsPolyFn (fun y => pairSector f a P (refreshGlueColumns I v y) i j) from ⟨W,hev⟩).pow 2
    have hX0 y : 0≤ X y := sq_nonneg _
    by_cases hpos : 0< E v
    · apply (GaussianPairCollisionProbability.nonnegative_moment_tail_le μ X hX0 q (hX.pow q).integrable
        _ _ (mul_pos hu hpos) (mixed_entry_moment hd f a P hp v i j q)).trans
      apply ENNReal.ofReal_le_ofReal
      change ((8*(q:ℝ))^4*E v)^q/(u*E v)^q≤_
      rw [←div_pow,mul_div_mul_right _ _ hpos.ne']
    · have he : ∫y,X y ∂μ=0 := le_antisymm (le_of_not_gt hpos) (integral_nonneg hX0)
      have hzero := (integral_eq_zero_iff_of_nonneg hX0 hX.integrable).mp he
      have hz : μ {y | u*E v< X y}=0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hzero] with y hy
        rw [show E v=0 from he,hy]
        simp
      rw [hz]
      exact zero_le
  have hs : {v | ∃ i j,u*mixedEntryEnergy f a P v i j < (pairSector f a P v i j)^2} ⊆ ⋃i,⋃j,B i j := by
    rintro v ⟨i,j,h⟩
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,h⟩⟩
  apply (measure_mono hs).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  apply (Finset.sum_le_sum (fun i _ => (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum (fun j _ => hprob i j)))).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg d),←ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  apply ENNReal.ofReal_le_ofReal
  change (d:ℝ)*((d:ℝ)*p)≤(d:ℝ)^2*p
  ring_nf
  rfl

/-- A single simultaneous entry estimate for every deterministic mixed
contact family and every tree cutoff. The squared entry may exceed its
conditional energy by a subpower factor at arbitrarily small polynomial
failure probability. -/
theorem mixed_entry_uniform_subpower {δ : ℝ} (hδ : 0<δ) (A : ℕ) :
    ∀ᶠ d : ℕ in atTop,∀ (m : ℕ) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
      (P : PairRecord f d m → Prop),
      (∀z,P z → z.Separate ∧ circleRepeats z.2.2=1 ∧ z.source≠z.target ∧ ¬exclusiveEnds z) →
      gaussianSample d m {v | ∃ i j,(d:ℝ)^δ*mixedEntryEnergy f a P v i j < (pairSector f a P v i j)^2}
        ≤ ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((2*((A:ℝ)+2))/δ)
  have hg := (tendsto_rpow_atTop (by positivity : 0<δ/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop ((8*(q:ℝ))^4),eventually_ge_atTop (1:ℕ)] with d hbig hd m f a P hp
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  apply (mixed_entry_self_normalized_tail hd f a P hp ((d:ℝ)^δ) (by positivity) q).trans
  apply ENNReal.ofReal_le_ofReal
  have he : (8*(q:ℝ))^4/(d:ℝ)^δ≤(d:ℝ)^(-(δ/2)) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hd0 _)).mpr
    rw [←Real.rpow_add hd0,show -(δ/2)+δ=δ/2 by ring]
    exact hbig
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he q) (sq_nonneg (d:ℝ))).trans
  rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_two,←Real.rpow_add hd0]
  exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [(div_lt_iff₀ hδ).mp hq])

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_offdiag_energy` -/

section

/-! # Fixed-entry energy of the exposed two-root kernel -/

open MeasureTheory Matrix ProbabilityTheory
open scoped Classical BigOperators NNReal ENNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative PhysicalColumnLeverage
  GaussianLinearHilbertMoment GaussianMehler
open private bilinear_integrable from roadmap.critical_mixed_fresh_score
open private measurePreserving_two_columns from roadmap.critical_glue_kernel_cost_energy
open private pairSector_poly from roadmap.critical_nonback_geometry
variable {d m : ℕ}

private theorem iid_bilinear_sq (ν : ℝ≥0) (B : Mat m) :
    (∫z : (Fin m → ℝ) × (Fin m → ℝ),(z.1 ⬝ᵥ (B *ᵥ z.2))^2
      ∂(iidGaussian (Fin m) ν).prod (iidGaussian (Fin m) ν)) = (ν:ℝ)^2*frobInner B B := by
  let μ := iidGaussian (Fin m) ν
  have hq (a : Fin m → ℝ) : (∫y,(a ⬝ᵥ y)^2 ∂μ)=(ν:ℝ)*∑s,a s^2 := by
    rw [show μ=_ from iidGaussian_eq_map_sqrt (Fin m) ν,integral_map (by fun_prop) (by fun_prop)]
    simp_rw [dotProduct_smul,smul_eq_mul,mul_pow,Real.sq_sqrt ν.coe_nonneg]
    rw [integral_const_mul]
    congr 1
    simpa only [dotProduct,←sq,GaussianQuadratic.standardGaussian,iidGaussian] using GaussianQuadratic.integral_linear_square a
  let b := fun j (i : Fin m) => B i j
  have he (x y : Fin m → ℝ) : x ⬝ᵥ (B *ᵥ y) = (fun j => b j ⬝ᵥ x) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec]
    simp [b,dotProduct,Matrix.vecMul,mul_comm (x _) (B _ _)]
  have hi : Integrable (fun z : (Fin m → ℝ) × (Fin m → ℝ) => (z.1 ⬝ᵥ (B *ᵥ z.2))^2) (μ.prod μ) := by
    simpa only [mul_one,sq_abs] using bilinear_integrable ν B 1
  have hb (j : Fin m) : Integrable (fun x => (b j ⬝ᵥ x)^2) μ := by
    let Q : MvPolynomial (Fin m) ℝ := (∑ i, MvPolynomial.C (b j i)*MvPolynomial.X i)^2
    have h := integrable_iid_polynomial_eval ν Q
    simpa only [Q,map_pow,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,dotProduct] using h
  rw [integral_prod _ hi]
  simp_rw [he,hq]
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hb j)]
  simp_rw [hq]
  rw [←Finset.mul_sum,frobInner_eq_sum,Finset.sum_comm (f:=fun i j => B i j*B i j)]
  simp only [b,←sq]
  ring

theorem pairSector_exclusive_energy_eq (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → cellsDisjoint z.2.2 ∧ exclusiveEnds z)
    (i j : Fin d) (hij : i≠j) :
    (∫v,(pairSector f a P v i j)^2 ∂gaussianSample d m) =
      ((d:ℝ)⁻¹)^2 * ∫v,frobInner (outerPairKernel f a P v i j) (outerPairKernel f a P v i j) ∂gaussianSample d m := by
  let π := gaussianSample d m
  let K := fun v => outerPairKernel f a P v i j
  let G := fun v => (pairSector f a P v i j)^2
  let φ := Function.uncurry (refreshGlueColumns (m:=m) {i,j})
  have H : MeasurePreserving φ (π.prod π) π := measurePreserving_refreshGlueColumns _
  have hGp := (pairSector_poly f a P i j).pow 2
  have hφ (v x : Fin m → Fin d → ℝ) : refreshGlueColumns {i,j} v x =
      refreshPhysicalPair v i j (fun s => x s i) (fun s => x s j) := by
    funext s c
    by_cases hcj : c=j
    · subst c; simp [refreshGlueColumns,refreshPhysicalPair_apply_right]
    · by_cases hci : c=i
      · subst c; simp [refreshGlueColumns,refreshPhysicalPair_apply_left v i j hij]
      · simp [refreshGlueColumns,hci,hcj,refreshPhysicalPair_apply_retained v i j c hci hcj]
  have hG (v x : Fin m → Fin d → ℝ) : G (φ (v,x))=((fun s => x s i) ⬝ᵥ (K v *ᵥ (fun t => x t j)))^2 := by
    dsimp only [G,φ,Function.uncurry_apply_pair,K]
    rw [hφ,pairSector_exclusive_bilinear f a P hp,outerPairKernel_refresh]
    simp_rw [refreshPhysicalPair_apply_left v i j hij,refreshPhysicalPair_apply_right]
  calc
    _ = ∫z,G (φ z) ∂π.prod π := by
      change (∫v,G v ∂π)=_
      conv_lhs => rw [←H.map_eq]
      exact integral_map H.measurable.aemeasurable hGp.continuous.measurable.aestronglyMeasurable
    _ = ∫v,∫x,G (φ (v,x)) ∂π ∂π := integral_prod _ (H.integrable_comp_of_integrable hGp.integrable)
    _ = ∫v,((d:ℝ)⁻¹)^2*frobInner (K v) (K v) ∂π := by
      apply integral_congr_ae
      filter_upwards with v
      simp_rw [hG]
      let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
      let g := fun z : (Fin m → ℝ) × (Fin m → ℝ) => (z.1 ⬝ᵥ (K v *ᵥ z.2))^2
      let ψ := fun x : Fin m → Fin d → ℝ => (fun s => x s i, fun s => x s j)
      have hh : MeasurePreserving ψ π (μ.prod μ) := measurePreserving_two_columns i j hij
      change (∫x,g (ψ x) ∂π)=_
      rw [←integral_map hh.measurable.aemeasurable (by dsimp [g];fun_prop),hh.map_eq]
      exact iid_bilinear_sq (d:ℝ≥0)⁻¹ (K v)
    _ = _ := integral_const_mul _ _

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_offdiag_panel` -/

section

/-! # A common dense root kernel in a reserved block of columns

A column block may contain the two physical endpoints and otherwise only
unused labels. Moving the endpoints inside the block leaves the stripped
Hermite index unchanged. Each off-diagonal entry thus uses the same signed
matrix of boundary-root coefficients. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private T from roadmap.critical_nonback_geometry
open private permute_left permute_right from roadmap.critical_glue_fiber_unit_tail
open EllipsoidFitting.Roadmap.FirstFluctuation (labels_iff)
open private columnAction perm_mem perm_inside_pair from roadmap.critical_glue_block_projection
open private shared_card from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (sharedCols)
open private coordinate_card_balance from graph.horizontal.full_backtrack
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

def pairReserved (I : Finset (Fin d)) (z : PairRecord f d m) : Prop :=
  I ⊆ {z.source,z.target} ∪ z.2.2.coordinateLabelsᶜ

private theorem perm_reserved_mem (z : PairRecord f d m) (e : Equiv.Perm (Fin d)) (c : Fin d) :
    e c∈({(permuteColumns e z).source,(permuteColumns e z).target} ∪ (permuteColumns e z).2.2.coordinateLabelsᶜ :
      Finset (Fin d)) ↔ c∈({z.source,z.target} ∪ z.2.2.coordinateLabelsᶜ : Finset (Fin d)) := by
  have hr {α : Type} (b : α ↪ Fin d) : e c∈Set.range (b.trans e.toEmbedding) ↔ c∈Set.range b := by
    constructor
    · rintro ⟨t,h⟩; exact ⟨t,e.injective h⟩
    · rintro ⟨t,rfl⟩; exact ⟨t,rfl⟩
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_compl,labels_iff,
    show (permuteColumns e z).source=e z.source from rfl,show (permuteColumns e z).target=e z.target from rfl,
    e.injective.eq_iff]
  change (_ ∨ ¬(e c∈Set.range (z.2.2.leftCircle.trans e.toEmbedding) ∨ e c∈Set.range (z.2.2.rightCircle.trans e.toEmbedding))) ↔ _
  simp only [hr]

private theorem perm_reserved (I : Finset (Fin d)) (e : Equiv.Perm (Fin d)) (he : ∀ c,c∉I → e c=c)
    (z : PairRecord f d m) : pairReserved I (permuteColumns e z) ↔ pairReserved I z := by
  constructor
  · intro h c hc
    exact (perm_reserved_mem z e c).mp (h ((perm_mem I e he c).mpr hc))
  · intro h c hc
    obtain ⟨s,rfl⟩ := e.surjective c
    exact (perm_reserved_mem z e s).mpr (h ((perm_mem I e he s).mp hc))

private theorem erased_zero_on_reserved (I : Finset (Fin d)) (z : PairRecord f d m) (h : pairReserved I z)
    (r : Fin m) (c : Fin d) (hc : c∈I) : eraseOuter (pairIndex z.2.2) z.source z.target r c=0 := by
  by_cases he : c=z.source ∨ c=z.target
  · exact ite_eq_left he
  have hu := (Finset.mem_union.mp (h hc)).resolve_left (by simpa using he)
  have hn := not_or.mp (fun hh => (Finset.mem_compl.mp hu) ((labels_iff z c).mpr hh))
  simp only [eraseOuter,ite_eq_right he,pairIndex,
    show leftIndex z.2.2 r c=0 from (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hn.1,
    show rightIndex z.2.2 r c=0 from (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hn.2,ite_self]

private theorem erased_index_perm (I : Finset (Fin d)) (e : Equiv.Perm (Fin d)) (he : ∀ c,c∉I → e c=c)
    (z : PairRecord f d m) (h : pairReserved I z) :
    eraseOuter (pairIndex (permuteColumns e z).2.2) (e z.source) (e z.target)=
      eraseOuter (pairIndex z.2.2) z.source z.target := by
  funext r c
  by_cases hc : c∈I
  · exact (erased_zero_on_reserved I _ ((perm_reserved I e he z).mpr h) r c hc).trans
      (erased_zero_on_reserved I z h r c hc).symm
  · have h0 : eraseOuter (pairIndex (permuteColumns e z).2.2) (e z.source) (e z.target) r (e c)=
        eraseOuter (pairIndex z.2.2) z.source z.target r c := by
      simp only [eraseOuter,e.injective.eq_iff,pairIndex,permute_left,permute_right]
    simpa only [he c hc] using h0

theorem outerPairKernel_panel_perm (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hP : columnInvariant P) (I : Finset (Fin d))
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (e : Equiv.Perm (Fin d)) (he : ∀c,c∉I → e c=c) :
    outerPairKernel f a (fun z => P z ∧ pairReserved I z) v (e i) (e j)=
      outerPairKernel f a (fun z => P z ∧ pairReserved I z) v i j := by
  ext r t
  unfold outerPairKernel
  rw [←Equiv.sum_comp (columnAction e)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [columnAction,Equiv.coe_fn_mk,hP e z,perm_reserved I e he z,
    show (permuteColumns e z).source=e z.source from rfl,show (permuteColumns e z).target=e z.target from rfl,
    e.injective.eq_iff]
  split_ifs with h g g
  · rw [←h.1.2.1,←h.1.2.2,erased_index_perm I e he z h.1.1.2]
    rfl
  · exact False.elim (g h)
  · exact False.elim (h g)
  · rfl

theorem outerPairKernel_panel_outside (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (I : Finset (Fin d)) (v w : Fin m → Fin d → ℝ)
    (hw : ∀ s c,c∉I → v s c=w s c) (i j : Fin d) :
    outerPairKernel f a (fun z => P z ∧ pairReserved I z) v i j=
      outerPairKernel f a (fun z => P z ∧ pairReserved I z) w i j := by
  ext r t
  unfold outerPairKernel
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with h
  · congr 1
    unfold coordinateHermite
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun c _ => ?_
    by_cases hc : c∈I
    · rw [←h.1.2.1,←h.1.2.2,erased_zero_on_reserved I z h.1.1.2 s c hc]
      simp
    · rw [hw s c hc]
  · rfl

/-- Every distinct pair in the reserved block uses the same signed boundary-root matrix. -/
theorem pairSector_panel_bilinear (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → cellsDisjoint z.2.2 ∧ exclusiveEnds z)
    (hinv : columnInvariant P) (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ) {i j p q : Fin d}
    (hi : i∈I) (hj : j∈I) (hp' : p∈I) (hq : q∈I) (hij : i≠j) (hpq : p≠q) :
    pairSector f a (fun z => P z ∧ pairReserved I z) v i j =
      (fun r => v r i) ⬝ᵥ (outerPairKernel f a (fun z => P z ∧ pairReserved I z) v p q *ᵥ (fun t => v t j)) := by
  obtain ⟨e,he,h1,h2⟩ := perm_inside_pair hi hj hp' hq hij hpq
  have H := outerPairKernel_panel_perm f a P hinv I v i j e he
  rw [h1,h2] at H
  rw [pairSector_exclusive_bilinear f a _ (fun z h => hp z h.1),H]

/-- With exactly one extra shared column the block multiplicity depends only on total cost. -/
theorem single_column_reserved_count (z : PairRecord f d m) (hne : z.source≠z.target)
    (hk : circleRepeats z.2.2=1) (l : ℕ) (hl : 2≤ l) :
    ((Finset.univ.powersetCard l).filter (fun I => (z.source∈I ∧ z.target∈I) ∧ pairReserved I z)).card =
      (d-2*(z.1.val.cost+z.2.1.val.cost)).choose (l-2) := by
  let E : Finset (Fin d) := {z.source,z.target}
  let B := z.2.2.coordinateLabelsᶜ
  let A := E ∪ B
  have hE : E.card=2 := by simp [E,hne]
  have hEA : E⊆A := Finset.subset_union_left
  have hd : Disjoint E B := by
    apply Finset.disjoint_left.mpr
    intro c hc hb
    have hnot := Finset.mem_compl.mp hb
    rcases Finset.mem_insert.mp hc with rfl|hh
    · exact hnot ((labels_iff z _).mpr (Or.inl (Set.mem_range_self _)))
    · obtain rfl := Finset.mem_singleton.mp hh
      exact hnot ((labels_iff z _).mpr (Or.inr (Set.mem_range_self _)))
  have hsum := coordinate_card_balance z.2.2
  change z.2.2.coordinateLabels.card+(sharedCols z).card=_ at hsum
  rw [shared_card,hk,Cactus.encode_circles,Cactus.encode_circles] at hsum
  have hB : B.card=d-2*(z.1.val.cost+z.2.1.val.cost) := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  have hid : (Finset.univ.powersetCard l).filter (fun I => (z.source∈I ∧ z.target∈I) ∧ pairReserved I z) =
      (A.powersetCard l).filter (E⊆·) := by
    ext I
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and]
    have hh : E⊆I ↔ z.source∈I ∧ z.target∈I := by
      change insert z.source {z.target} ⊆ I ↔ _
      rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    rw [hh]
    change I.card=l ∧ (z.source∈I ∧ z.target∈I) ∧ I⊆A ↔ _
    tauto
  rw [hid,Finset.card_filter_powersetCard_subset E A l hEA (hE ▸ hl)]
  simp [A,Finset.card_union_of_disjoint hd,hB,hE]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_single_column_offdiag_reconstruction` -/

section

/-! # Reconstructing the single-column contact from reserved panels

All physical pairs with distinct endpoints and one extra shared column have
the same panel multiplicity at fixed total cost. Rescaling the tree amplitude
by its multiplicity retains the entire signed sum across a cost band. -/

open MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private permute_nonback permute_contacts permute_left permute_right from roadmap.critical_glue_fiber_unit_tail
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)

variable {d m : ℕ}

noncomputable def reservedPairField (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  if i∈I ∧ j∈I then pairSector f a (fun z => P z ∧ pairReserved I z) v i j else 0

private theorem reserved_pair_entry (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    reservedPairField f a P I v i j = ∑ z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then
      (if (z.source∈I ∧ z.target∈I) ∧ pairReserved I z then a z.1 z.2.1*z.2.2.weight v else 0) else 0 := by
  unfold reservedPairField pairSector
  by_cases h : i∈I ∧ j∈I
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hp : P z ∧ z.source=i ∧ z.target=j
    · simp [hp,hp.1,hp.2.1,hp.2.2,h]
    · rw [ite_eq_right hp,ite_eq_right (fun hx => hp ⟨hx.1.1,hx.2⟩)]
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro z _
    split_ifs with h' hg
    · exact False.elim (h (h'.2.1 ▸ h'.2.2 ▸ hg.1))
    all_goals rfl

theorem single_column_bin_reconstruction (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → z.source≠z.target ∧ circleRepeats z.2.2=1 ∧
      z.1.val.cost+z.2.1.val.cost≤ R) (l : ℕ) (hl : 2≤ l) (v : Fin m → Fin d → ℝ) :
    ∑ I∈Finset.univ.powersetCard l, reservedPairField f (cleanBinAmplitude d R l a) P I v =
      (((d-2*R).choose (l-2):ℕ):ℝ) • pairSector f a P v := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,reserved_pair_entry,pairSector,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hp : P z ∧ z.source=i ∧ z.target=j
  · obtain ⟨hne,hk,hr⟩ := hP z hp.1
    rw [ite_eq_left hp]
    simp only [ite_eq_left hp,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,single_column_reserved_count z hne hk l hl,
      cleanBinAmplitude,ite_eq_left hr]
    let n := (d-2*(z.1.val.cost+z.2.1.val.cost)).choose (l-2)
    let c := (d-2*R).choose (l-2)
    have hc : c≤ n := Nat.choose_le_choose _ (by omega)
    change (n:ℝ)*(((c/n)*_)*_)=(c:ℝ)*(_*_)
    by_cases hn : n=0
    · simp only [hn,show c=0 by omega,Nat.cast_zero,zero_mul]
    · have hn' : (n:ℝ)≠0 := by exact_mod_cast hn
      field_simp
  · simp [hp]

/-- Projected column incidence saves one power of the panel width in squared norm. -/
theorem single_column_bin_projection (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀z,P z → z.source≠z.target ∧ circleRepeats z.2.2=1 ∧
      z.1.val.cost+z.2.1.val.cost≤ R) (l : ℕ) (hl : 2≤ l) (v : Fin m → Fin d → ℝ) :
    (((d-2*R).choose (l-2):ℕ):ℝ)^2*‖pairSector f a P v‖^2 ≤ ((d-1).choose (l-1):ℝ)*
      ∑ I∈Finset.univ.powersetCard l,‖reservedPairField f (cleanBinAmplitude d R l a) P I v‖^2 := by
  have h := clean_block_projection_sq d l (fun I => reservedPairField f (cleanBinAmplitude d R l a) P I v)
    (fun I _ i hi j => ite_eq_right (fun h => hi h.1))
  rwa [single_column_bin_reconstruction f a P R hP l hl,norm_smul,Real.norm_natCast,mul_pow] at h

/-- The single extra shared column lies in the interior of both trees. -/
def singleInteriorMask {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) : Prop :=
  (terminalNonback z ∧ cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1) ∧ exclusiveEnds z

theorem singleInteriorMask_invariant {f : DerivationTree →₀ ℝ} :
    columnInvariant (singleInteriorMask (f:=f) (d:=d) (m:=m)) := by
  intro e z
  have hdis : cellsDisjoint (permuteColumns e z).2.2 ↔ cellsDisjoint z.2.2 := by
    constructor
    · intro h r c
      simpa only [permute_left,permute_right] using h r (e c)
    · intro h r c
      obtain ⟨c,rfl⟩ := e.surjective c
      simpa only [permute_left,permute_right] using h r c
  have hr {α : Type} (a : α ↪ Fin d) (c : Fin d) :
      e c∈Set.range (a.trans e.toEmbedding) ↔ c∈Set.range a :=
    ⟨fun ⟨t,h⟩ => ⟨t,e.injective h⟩,fun ⟨t,h⟩ => ⟨t,congrArg e h⟩⟩
  have he : exclusiveEnds (permuteColumns e z) ↔ exclusiveEnds z :=
    and_congr (not_congr (hr _ _)) (not_congr (hr _ _))
  simp only [singleInteriorMask,permute_nonback,hdis,he,permute_contacts]
  rfl

/-- Exact split on the same sample. The complementary term has at least one shared exterior column. -/
theorem singleColumn_split_interior {f : DerivationTree →₀ ℝ} (ε : ℝ) (v : Fin m → Fin d → ℝ) :
    let a := terminalAmplitude (d:=d) ε f
    firstSingleColumn ε f v=pairSector f a singleInteriorMask v+
      pairSector f a (fun z => (terminalNonback z ∧ cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1) ∧
        ¬exclusiveEnds z) v :=
  pairSector_partition f _ _ exclusiveEnds v

/-- A common dense coefficient matrix for each actual reserved interior-contact panel. -/
theorem singleInterior_panel_entry (ε : ℝ) (f : DerivationTree →₀ ℝ) (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ)
    {i j p q : Fin d} (hi : i∈I) (hj : j∈I) (hp : p∈I) (hq : q∈I) (hij : i≠j) (hpq : p≠q) :
    let a := terminalAmplitude (d:=d) ε f
    reservedPairField f a singleInteriorMask I v i j =
      (fun r => v r i) ⬝ᵥ (outerPairKernel f a (fun z => singleInteriorMask z ∧ pairReserved I z) v p q *ᵥ (fun t => v t j)) := by
  intro a
  rw [reservedPairField,ite_eq_left ⟨hi,hj⟩]
  exact pairSector_panel_bilinear f a _ (fun _ h => ⟨h.1.2.1,h.2⟩) singleInteriorMask_invariant I v hi hj hp hq hij hpq

end EllipsoidFitting.Roadmap.FirstFluctuation

end
