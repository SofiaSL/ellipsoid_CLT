import roadmap.critical_glue_fiber_unit_tail
import graph.vertical.physical.pair_fiber_identity
import roadmap.critical_glue_fiber_root_count
import roadmap.critical_mixed_fresh_score
import roadmap.critical_glue_block_sampling

/-!
# Critical glue block projection

This module collects the following parts, each in its own section:

- `critical_glue_root_columns`: Exposing both external Gaussian columns in the contracted glue field
- `critical_glue_root_kernel`: A diagonal two-column kernel for the complete signed glue sector
- `critical_glue_root_block`: A common diagonal kernel on a block of reserved boundary columns
- `critical_glue_block_reconstruction`: Reconstruction of the contracted matrix from clean endpoint blocks
- `critical_glue_block_projection`: Operator bounds exploiting the support of the clean column blocks
-/

/-! ## `critical_glue_root_columns` -/

section

/-! # Exposing both external Gaussian columns in the contracted glue field

The two outer columns are distinct and each occurs with Hermite degree one
on the same sample row. After deleting these two incidences the remaining
Fourier term uses neither external column. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative PhysicalColumnLeverage
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private T from roadmap.critical_nonback_geometry
open private single_column from roadmap.critical_nonback_geometry
open private unique_unit only_glue from roadmap.critical_nonback_geometry_orbits

variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

private theorem target_ne_glue (z : PairRecord f d m) : z.target≠z.glue := by
  intro h
  have he := congrArg Fin.val (z.2.2.rightCircle.injective (h.trans z.2.2.glue))
  exact (by decide : (1:ℕ)≠0) he

theorem glue_source_ne_target (z : PairRecord f d m) (hk : circleRepeats z.2.2=0) : z.source≠z.target := by
  intro h
  have hr : z.source ∈ Set.range z.2.2.rightCircle := ⟨_,h.symm⟩
  have he := only_glue z hk (Set.mem_range_self _) hr
  exact target_ne_glue z (h.symm.trans he)

theorem glue_target_unit (z : PairRecord f d m) (h : glueOverlap z) (n : Fin 3) (s : Fin m) :
    glueBranch z h n s z.target=if s=overlapRow z h then 1 else 0 := by
  let r := overlapRow z h
  have hne := target_ne_glue z
  have hsep : z.target∉Set.range z.2.2.leftCircle := fun he =>
    hne (only_glue z h.1 he (Set.mem_range_self _))
  have hL : leftIndex z.2.2 s z.target=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hsep
  have hsymm : rightIndex z.2.2 s z.target=rightIndex z.2.2 s z.glue := by
    rw [show z.glue=z.2.2.rightCircle (T z.2.1.val).left from z.2.2.glue]
    by_cases hs : s∈Set.range z.2.2.rightSquare
    · obtain ⟨a,rfl⟩ := hs
      apply Fin.ext
      simp only [rightIndex,PairRecord.target,placedIndex_apply]
      exact (Cactus.encode_boundarySymmetric z.2.1.val a.val).symm
    · exact ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hs _).trans
        ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hs _).symm
  have hR : (∑ s,(rightIndex z.2.2 s z.glue).val)=1 := by
    change colDegree _ _=1
    unfold rightIndex
    rw [single_column z.2.1.val z.2.2.rightSquare z.2.2.rightCircle,
      ite_eq_left (show z.glue∈Set.range z.2.2.rightCircle from ⟨_,z.2.2.glue.symm⟩),
      ite_eq_left (Or.inl z.2.2.glue)]
  have hr := (overlapRow_spec z h).2.1
  have hcell : (s,z.target)≠(r,z.glue) := fun he => hne (congrArg Prod.snd he)
  simp only [glueBranch,replaceCell,show (s,z.target)≠(overlapRow z h,z.glue) from hcell,
    ite_false,pairIndex,hL,ite_true,hsymm]
  by_cases hs : s=overlapRow z h
  · simpa only [hs,ite_true] using hr
  · exact (unique_unit _ hR (show rightIndex z.2.2 (overlapRow z h) z.glue≠0 by rw [hr]; decide)).2 s hs
      |>.trans (ite_eq_right hs).symm

/-- Delete all incidences in the two boundary columns of a physical Fourier index. -/
def eraseOuter (F : FourierIndex d m) (i j : Fin d) : FourierIndex d m :=
  fun r k => if k=i ∨ k=j then 0 else F r k

theorem eraseOuter_refresh (F : FourierIndex d m) (v : Fin m → Fin d → ℝ) (i j : Fin d) (x y : Fin m → ℝ) :
    coordinateHermite (eraseOuter F i j) (refreshPhysicalPair v i j x y)=coordinateHermite (eraseOuter F i j) v := by
  unfold coordinateHermite
  refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun k _ => ?_
  by_cases hi : k=i <;> by_cases hj : k=j <;> simp [eraseOuter,refreshPhysicalPair,hi,hj]

/-- A Fourier monomial with one unit incidence in each of two distinct columns. -/
theorem coordinateHermite_factor_outer (F : FourierIndex d m) (r t : Fin m) (i j : Fin d) (hij : i≠j)
    (hi : ∀ s,F s i=if s=r then 1 else 0) (hj : ∀ s,F s j=if s=t then 1 else 0)
    (v : Fin m → Fin d → ℝ) :
    coordinateHermite F v = v r i*v t j*coordinateHermite (eraseOuter F i j) v := by
  let G := eraseOuter F i j
  have hs (s : Fin m) (k : Fin d) :
      (sampleHermite d (F s k)).eval (v s k) =
        (if (s,k)=(r,i) then v r i else 1)*(if (s,k)=(t,j) then v t j else 1)*
          (sampleHermite d (G s k)).eval (v s k) := by
    by_cases hai : k=i
    · subst k
      by_cases hsr : s=r <;> simp [hsr,hij,hi,G,eraseOuter]
    · by_cases haj : k=j
      · subst k
        by_cases hst : s=t <;> simp [hst,hj,Ne.symm hij,G,eraseOuter]
      · simp [G,eraseOuter,hai,haj]
  unfold coordinateHermite
  simp_rw [hs,Finset.prod_mul_distrib]
  change _ * _ * coordinateHermite G v=_
  congr 1
  rw [←Fintype.prod_prod_type (f:=fun p : Fin m × Fin d => if p=(r,i) then v r i else 1),
    ←Fintype.prod_prod_type (f:=fun p : Fin m × Fin d => if p=(t,j) then v t j else 1)]
  simp

/-- Each overlap monomial is bilinear in the boundary columns with a single
diagonal row coefficient. This holds for any number of further shared rows. -/
theorem glue_branch_expose_outer (z : PairRecord f d m) (h : glueOverlap z) (n : Fin 3)
    (v : Fin m → Fin d → ℝ) :
    coordinateHermite (glueBranch z h n) v = v (overlapRow z h) z.source*v (overlapRow z h) z.target*
      coordinateHermite (eraseOuter (glueBranch z h n) z.source z.target) v :=
  coordinateHermite_factor_outer _ _ _ _ _ (glue_source_ne_target z h.1)
    (single_glue_source_index z h.1 _ (overlapRow_spec z h).1 n) (glue_target_unit z h n) v

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_root_kernel` -/

section

/-! # A diagonal two-column kernel for the complete signed glue sector

Each signed summand has the same row at its two endpoints. Grouping by
that row exposes a diagonal bilinear form with coefficients independent
of both fresh columns. Arbitrary deterministic masks include the
horizontally capped difference and its one- or two-shared-row parts. -/

open MeasureTheory Matrix
open scoped Classical BigOperators NNReal
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative PhysicalColumnLeverage
  GaussianLinearHilbertMoment
variable {d m : ℕ}

noncomputable def glueRootKernel (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m) : ℝ :=
  ∑ z : PairRecord f d m, if hz : glueOverlap z then
    if (P z ∧ z.source=i ∧ z.target=j) ∧ overlapRow z hz=s then
      (glueFactor d n*a z.1 z.2.1)*coordinateHermite (eraseOuter (glueBranch z hz n) i j) v else 0 else 0

theorem glueRootKernel_refresh (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) (v : Fin m → Fin d → ℝ) (i j : Fin d) (x y : Fin m → ℝ) :
    glueRootKernel f a P n (refreshPhysicalPair v i j x y) i j=glueRootKernel f a P n v i j := by
  funext s
  unfold glueRootKernel
  exact Finset.sum_congr rfl (fun z _ => by split_ifs <;> simp only [eraseOuter_refresh])

theorem glueSector_root_sum (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀ z,P z → glueOverlap z) (n : Fin 3) (v : Fin m → Fin d → ℝ)
    (i j : Fin d) :
    glueSector f a P n v i j = ∑ s,v s i*(v s j)*glueRootKernel f a P n v i j s := by
  unfold glueSector glueRootKernel
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : glueOverlap z
  · by_cases hpin : P z ∧ z.source=i ∧ z.target=j
    · simp only [hpin,hz,dite_true,ite_true,true_and,glueIndex,mul_ite,mul_zero,
        Finset.sum_ite_eq,Finset.mem_univ]
      rw [glue_branch_expose_outer z hz n v,hpin.2.1,hpin.2.2]
      ring
    · simp [hpin,hz]
  · have hpin : ¬(P z ∧ z.source=i ∧ z.target=j) := fun h => hz (hp z h.1)
    simp [hz,hpin]

theorem glueSector_diag_zero (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀ z,P z → glueOverlap z) (n : Fin 3) (v : Fin m → Fin d → ℝ)
    (i : Fin d) : glueSector f a P n v i i=0 := by
  apply Finset.sum_eq_zero
  intro z _
  exact ite_eq_right fun h => glue_source_ne_target z (hp z h.1).1 (h.2.1.trans h.2.2.symm)

/-- The kernel can depend on every nonendpoint coordinate, with an independent
Gaussian bilinear tail at every positive moment order on the original sample. -/
theorem glueSector_root_entry_tail (hd : 0< d) (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀ z,P z → glueOverlap z) (n : Fin 3) (i j : Fin d)
    (u : ℝ) (hu : 0< u) (q : ℕ) :
    gaussianSample d m {v | (d:ℝ)⁻¹*u*Real.sqrt (∑ s,(glueRootKernel f a P n v i j s)^2) <
      |glueSector f a P n v i j|} ≤ ENNReal.ofReal ((2*(q:ℝ)/u)^(2*q)) := by
  by_cases hij : i=j
  · subst j
    have he : {v : Fin m → Fin d → ℝ | (d:ℝ)⁻¹*u*Real.sqrt (∑ s,(glueRootKernel f a P n v i i s)^2) <
        |glueSector f a P n v i i|} = ∅ := by
      ext v
      rw [Set.mem_ofPred_eq,glueSector_diag_zero f a P hp n,abs_zero]
      exact iff_false_intro (not_lt.mpr (by positivity))
    rw [he,measure_empty]
    exact bot_le
  let K := fun v => glueRootKernel f a P n v i j
  let E := {v : Fin m → Fin d → ℝ | (d:ℝ)⁻¹*u*Real.sqrt (∑ s,(K v s)^2) < |glueSector f a P n v i j|}
  have hK (s : Fin m) : Measurable (fun v => K v s) := by
    apply IsPolyFn.continuous _ |>.measurable
    unfold K glueRootKernel
    apply IsPolyFn.sum
    intro z _
    split_ifs
    · exact (coordinateHermite_isPolyFn _).smul _
    all_goals exact IsPolyFn.const _
  have hE : MeasurableSet E := by
    apply measurableSet_lt
    · fun_prop (disch := exact hK _)
    · exact (glueSector_poly f a P n i j).continuous.measurable.abs
  apply gaussianSample_probability_le_of_columnPair_fiber hE i j (by positivity)
  intro w
  let v := (sampleColumnTranspose d m).symm w
  let D := Matrix.diagonal (K v)
  have hD : frobInner D D=∑ s,(K v s)^2 := by simp [D,frobInner_eq_sum,Matrix.diagonal_apply,sq]
  have he (x y : Fin m → ℝ) : refreshPhysicalPair v i j x y ∈ E ↔
      (d:ℝ)⁻¹*u*Real.sqrt (frobInner D D) < |x ⬝ᵥ (D *ᵥ y)| := by
    simp only [E,Set.mem_ofPred_eq,K,glueRootKernel_refresh,glueSector_root_sum f a P hp,
      refreshPhysicalPair_apply_left v i j hij,refreshPhysicalPair_apply_right,hD]
    have hh : (∑ s,x s*y s*glueRootKernel f a P n v i j s) = x ⬝ᵥ (D *ᵥ y) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [show (D *ᵥ y) s=K v s*y s from Matrix.mulVec_diagonal _ _ _]
      dsimp only [K]
      ring
    rw [hh]
  change ((iidGaussian (Fin m) (d:ℝ≥0)⁻¹).prod _) {p | refreshPhysicalPair v i j p.1 p.2 ∈ E} ≤ _
  simp only [he]
  exact HorizontalPair.bilinear_tail hd D hu q

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_root_block` -/

section

/-! # A common diagonal kernel on a block of reserved boundary columns

Keep the labeled pairs whose Fourier index, after deleting the endpoints,
avoids every column of a selected set. The endpoint-exposed coefficients
are then unchanged by any permutation inside the set or any replacement
of its Gaussian coordinates. All off-diagonal entries on that block use
the same row weights. -/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private permute_left permute_right permute_overlap permute_row permute_nonback from roadmap.critical_glue_fiber_unit_tail
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private theorem permute_inv (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) :
    permuteColumns e.symm (permuteColumns e z)=z := by
  obtain ⟨t,u,L⟩ := z
  apply congrArg (fun W : CactusPair t.val u.val d m => (⟨t,u,W⟩ : PairRecord f d m))
  apply PairLabeling.ext
  · rfl
  · rfl
  · exact Function.Embedding.ext fun _ => e.symm_apply_apply _
  · exact Function.Embedding.ext fun _ => e.symm_apply_apply _

private def columnAction (e : Equiv.Perm (Fin d)) : Equiv.Perm (PairRecord f d m) where
  toFun := permuteColumns e
  invFun := permuteColumns e.symm
  left_inv := permute_inv e
  right_inv := permute_inv e.symm

/-- The stripped term depends only on samples outside the reserved block. -/
def cleanGlueBlock (I : Finset (Fin d)) (n : Fin 3) (z : PairRecord f d m) : Prop :=
  ∀ s c,c∈I → eraseOuter (glueIndex z n) z.source z.target s c=0

/-- Column-invariant deterministic masks include every row-repeat bin. -/
def columnInvariant (P : PairRecord f d m → Prop) : Prop :=
  ∀ (e : Equiv.Perm (Fin d)) z,P (permuteColumns e z) ↔ P z

theorem terminal_glue_mask_invariant (keep : ℕ → Prop) :
    columnInvariant (fun z : PairRecord f d m => terminalNonback z ∧ glueOverlap z ∧ keep (rowRepeats z.2.2)) := by
  intro e z
  have hrev : glueOverlap (permuteColumns e z) → glueOverlap z := by
    intro h
    simpa only [permute_inv] using permute_overlap e.symm (permuteColumns e z) h
  exact and_congr (permute_nonback e z) (and_congr ⟨hrev,permute_overlap e z⟩ Iff.rfl)

private theorem interior_perm (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) (n : Fin 3) (s : Fin m) (c : Fin d)
    (h : glueOverlap z) :
    eraseOuter (glueIndex (permuteColumns e z) n) (e z.source) (e z.target) s (e c) =
      eraseOuter (glueIndex z n) z.source z.target s c := by
  have hgp := permute_overlap e z h
  simp only [eraseOuter,e.injective.eq_iff,glueIndex,dite_eq_left h,dite_eq_left hgp,glueBranch,show overlapRow (permuteColumns e z) hgp=overlapRow z h from permute_row e z h,
    replaceCell,Prod.mk.injEq,show (permuteColumns e z).glue=e z.glue from rfl,pairIndex,permute_left,permute_right]

private theorem perm_mem (I : Finset (Fin d)) (e : Equiv.Perm (Fin d)) (he : ∀ c,c∉I → e c=c)
    (c : Fin d) : e c∈I ↔ c∈I := by
  by_cases hc : c∈I
  · refine ⟨fun _ => hc,fun _ => ?_⟩
    by_contra hn
    have h := e.injective (he (e c) hn)
    exact hn (by rwa [h])
  · rw [he c hc]

private theorem clean_perm (I : Finset (Fin d)) (e : Equiv.Perm (Fin d)) (he : ∀ c,c∉I → e c=c)
    (z : PairRecord f d m) (n : Fin 3) (h : glueOverlap z) :
    cleanGlueBlock I n (permuteColumns e z) ↔ cleanGlueBlock I n z := by
  constructor
  · intro hc s c hm
    exact (interior_perm e z n s c h).symm.trans (hc s (e c) ((perm_mem I e he c).mpr hm))
  · intro hc s b hm
    obtain ⟨c,rfl⟩ := e.surjective b
    exact (interior_perm e z n s c h).trans (hc s c ((perm_mem I e he c).mp hm))

private theorem clean_index_eq (I : Finset (Fin d)) (e : Equiv.Perm (Fin d)) (he : ∀ c,c∉I → e c=c)
    (z : PairRecord f d m) (n : Fin 3) (h : glueOverlap z) (hc : cleanGlueBlock I n z) :
    eraseOuter (glueIndex (permuteColumns e z) n) (e z.source) (e z.target) =
      eraseOuter (glueIndex z n) z.source z.target := by
  funext s c
  by_cases hm : c∈I
  · exact ((clean_perm I e he z n h).mpr hc s c hm).trans (hc s c hm).symm
  · simpa only [he c hm] using interior_perm e z n s c h

/-- Relabeling both external vertices inside the reserved set preserves
their full signed diagonal kernel samplewise. -/
theorem clean_root_kernel_perm (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hinv : columnInvariant P) (n : Fin 3) (I : Finset (Fin d))
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (e : Equiv.Perm (Fin d)) (he : ∀ c,c∉I → e c=c) :
    glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I n z) n v (e i) (e j) =
      glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I n z) n v i j := by
  funext s
  unfold glueRootKernel
  rw [←Equiv.sum_comp (columnAction e)]
  apply Finset.sum_congr rfl
  intro z _
  change (if hz : glueOverlap (permuteColumns e z) then _ else 0) = _
  by_cases h : glueOverlap z
  · have h' := permute_overlap e z h
    simp only [dite_eq_left h,dite_eq_left h',columnAction,Equiv.coe_fn_mk,hinv e z,clean_perm I e he z n h,
      show (permuteColumns e z).source=e z.source from rfl,show (permuteColumns e z).target=e z.target from rfl,
      e.injective.eq_iff,show overlapRow (permuteColumns e z) h'=overlapRow z h from permute_row e z h]
    split_ifs with hh
    · obtain ⟨⟨⟨_,hc⟩,hi,hj⟩,_⟩ := hh
      have hf := clean_index_eq I e he z n h hc
      simp only [hi,hj,glueIndex,dite_eq_left h,dite_eq_left h'] at hf
      rw [hf]
      rfl
    · rfl
  · have hh : ¬glueOverlap (permuteColumns e z) := fun hx => h (permute_inv e z ▸ permute_overlap e.symm _ hx)
    simp only [dite_eq_right hh,dite_eq_right h]

private theorem swap_ne_outside {I : Finset (Fin d)} {a b : Fin d} (ha : a∈I) (hb : b∈I)
    (c : Fin d) (hc : c∉I) : Equiv.swap a b c=c :=
  Equiv.swap_apply_of_ne_of_ne (fun hh => hc (hh ▸ ha)) (fun hh => hc (hh ▸ hb))

private theorem perm_inside_pair {I : Finset (Fin d)} {i j p q : Fin d}
    (hi : i∈I) (hj : j∈I) (hp : p∈I) (hq : q∈I) (hij : i≠j) (hpq : p≠q) :
    ∃ e : Equiv.Perm (Fin d), (∀ c,c∉I → e c=c) ∧ e i=p ∧ e j=q := by
  let A := Equiv.swap i p
  have ha (c) (hc : c∉I) : A c=c := swap_ne_outside hi hp c hc
  have hAj : A j∈I := (perm_mem I A ha j).mpr hj
  let B := Equiv.swap (A j) q
  refine ⟨A.trans B,fun c hc => (congrArg B (ha c hc)).trans (swap_ne_outside hAj hq c hc),?_,?_⟩
  · have hA : A i=p := Equiv.swap_apply_left _ _
    have hpAj : p≠A j := fun h => hij (A.injective (hA.trans h))
    change B (A i)=p
    rw [hA]
    exact Equiv.swap_apply_of_ne_of_ne hpAj hpq
  · exact Equiv.swap_apply_left _ _

/-- On every off-diagonal entry of the reserved block the clean field is
one weighted sample Gram matrix, with any reference pair of distinct
columns in the block giving the same weights. -/
theorem clean_glue_block_gram (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → glueOverlap z) (hinv : columnInvariant P)
    (n : Fin 3) (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ) {i j p q : Fin d}
    (hi : i∈I) (hj : j∈I) (hp : p∈I) (hq : q∈I) (hij : i≠j) (hpq : p≠q) :
    glueSector f a (fun z => P z ∧ cleanGlueBlock I n z) n v i j =
      ∑ s,v s i*v s j*glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I n z) n v p q s := by
  obtain ⟨e,he,hei,hej⟩ := perm_inside_pair hi hj hp hq hij hpq
  have hk := clean_root_kernel_perm f a P hinv n I v i j e he
  rw [hei,hej] at hk
  rw [glueSector_root_sum f a _ (fun z h => hP z h.1),←hk]

/-- Conditioning on the complete complement of the block fixes all its
clean row weights at once. -/
theorem clean_root_kernel_outside (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) (I : Finset (Fin d)) (v w : Fin m → Fin d → ℝ)
    (hw : ∀ s c,c∉I → v s c=w s c) (i j : Fin d) :
    glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I n z) n v i j =
      glueRootKernel f a (fun z => P z ∧ cleanGlueBlock I n z) n w i j := by
  funext r
  unfold glueRootKernel
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with h hh
  · obtain ⟨⟨⟨_,hc⟩,hi,hj⟩,_⟩ := hh
    congr 1
    unfold coordinateHermite
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun c _ => ?_
    by_cases hm : c∈I
    · have hx := hc s c hm
      simp only [glueIndex,dite_eq_left h,hi,hj] at hx
      rw [hx]
      simp
    · rw [hw s c hm]
  all_goals rfl

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_block_reconstruction` -/

section

/-! # Reconstruction of the contracted matrix from clean endpoint blocks

At fixed total tree cost, every contracted summand occurs equally often
when both endpoint columns range through a fixed-size block avoiding its
internal support. All block matrices are evaluated on the original sample. -/

open MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

private def outerColumns (z : PairRecord f d m) : Finset (Fin d) := {z.source,z.target}

private theorem outer_card (z : PairRecord f d m) (h : glueOverlap z) : (outerColumns z).card=2 := by
  simp [outerColumns,glue_source_ne_target z h.1]

private theorem clean_iff_subset (z : PairRecord f d m) (h : glueOverlap z) (I : Finset (Fin d)) :
    cleanGlueBlock I 0 z ↔ I⊆outerColumns z ∪ availableGlue z := by
  rw [availableGlue_eq_empty_columns z h]
  constructor
  · intro hc c hm
    by_cases he : c=z.source ∨ c=z.target
    · exact Finset.mem_union_left _ (by simpa only [outerColumns,Finset.mem_insert,Finset.mem_singleton] using he)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun s => by
        simpa only [eraseOuter,ite_eq_right he] using hc s c hm⟩)
  · intro hs s c hm
    rcases Finset.mem_union.mp (hs hm) with he|he
    · exact ite_eq_left (by simpa only [outerColumns,Finset.mem_insert,Finset.mem_singleton] using he)
    · simp only [eraseOuter,(Finset.mem_filter.mp he).2 s,ite_self]

private theorem outer_disjoint (z : PairRecord f d m) (h : glueOverlap z) :
    Disjoint (outerColumns z) (availableGlue z) := by
  rw [availableGlue_eq_empty_columns z h,Finset.disjoint_left]
  intro c hm he
  have hv := (Finset.mem_filter.mp he).2 (overlapRow z h)
  rw [glueIndex,dite_eq_left h] at hv
  rcases Finset.mem_insert.mp hm with rfl|hc
  · rw [glueBranch,single_glue_source_index z h.1 _ (overlapRow_spec z h).1 0] at hv
    simp at hv
  · obtain rfl := Finset.mem_singleton.mp hc
    rw [glue_target_unit z h 0] at hv
    simp at hv

/-- The number of clean blocks that retain both endpoints is independent of
the physical labeling, and depends on the trees only through total cost. -/
theorem clean_glue_block_count (z : PairRecord f d m) (h : glueOverlap z) (l : ℕ) (hl : 2≤ l) :
    ((Finset.univ.powersetCard l).filter (fun I => (z.source∈I ∧ z.target∈I) ∧ cleanGlueBlock I 0 z)).card =
      (d-2*(z.1.val.cost+z.2.1.val.cost)).choose (l-2) := by
  let E := outerColumns z
  let A := E ∪ availableGlue z
  have he : E.card=2 := outer_card z h
  have hEA : E⊆A := Finset.subset_union_left
  have hid : (Finset.univ.powersetCard l).filter (fun I => (z.source∈I ∧ z.target∈I) ∧ cleanGlueBlock I 0 z) =
      (A.powersetCard l).filter (E⊆·) := by
    ext I
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and,clean_iff_subset z h]
    have hE : E⊆I ↔ z.source∈I ∧ z.target∈I := by
      change insert z.source {z.target} ⊆ I ↔ _
      rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    rw [hE]
    tauto
  have hav : (availableGlue z).card=d-2*(z.1.val.cost+z.2.1.val.cost) := by
    rw [availableGlue_card,←glueOrbit_card,glueOrbit_card_cost z h.1]
  rw [hid,Finset.card_filter_powersetCard_subset E A l hEA (he ▸ hl)]
  simp [A,Finset.card_union_of_disjoint (outer_disjoint z h),hav,he,E]

/-- The clean sector restricted to the rows and columns of the chosen block. -/
noncomputable def cleanGlueBlockField (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i∈I ∧ j∈I then glueSector f a (fun z => P z ∧ cleanGlueBlock I 0 z) 0 v i j else 0

private theorem cleanGlueBlockField_entry (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    cleanGlueBlockField f a P I v i j = ∑ z : PairRecord f d m,
      if P z ∧ z.source=i ∧ z.target=j then
        (if (z.source∈I ∧ z.target∈I) ∧ cleanGlueBlock I 0 z then
           (glueFactor d 0*a z.1 z.2.1)*coordinateHermite (glueIndex z 0) v else 0) else 0 := by
  unfold cleanGlueBlockField glueSector
  by_cases he : i∈I ∧ j∈I
  · rw [ite_eq_left he]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> simp_all
  · rw [ite_eq_right he]
    symm
    apply Finset.sum_eq_zero
    intro z _
    split_ifs <;> simp_all

/-- Summing the projected clean blocks over all column sets of size `l`
reconstructs the entire fixed-cost signed contracted matrix. -/
theorem clean_glue_block_reconstruction (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀ z,P z → glueOverlap z ∧ z.1.val.cost+z.2.1.val.cost=R)
    (l : ℕ) (hl : 2≤ l) (v : Fin m → Fin d → ℝ) :
    ∑ I∈Finset.univ.powersetCard l, cleanGlueBlockField f a P I v =
      (((d-2*R).choose (l-2):ℕ):ℝ) • glueSector f a P 0 v := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,cleanGlueBlockField_entry,glueSector,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hp : P z ∧ z.source=i ∧ z.target=j
  · obtain ⟨hg,hr⟩ := hP z hp.1
    rw [ite_eq_left hp]
    simp only [ite_eq_left hp,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,clean_glue_block_count z hg l hl,hr]
  · simp [hp]

/-- Samplewise operator bound, retaining all cancellations inside each
independent-column Gram block. -/
theorem clean_glue_block_norm (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hP : ∀ z,P z → glueOverlap z ∧ z.1.val.cost+z.2.1.val.cost=R)
    (l : ℕ) (hl : 2≤ l) (v : Fin m → Fin d → ℝ) :
    (((d-2*R).choose (l-2):ℕ):ℝ)*‖glueSector f a P 0 v‖ ≤
        ∑ I∈Finset.univ.powersetCard l, ‖cleanGlueBlockField f a P I v‖ := by
  have H := norm_sum_le (Finset.univ.powersetCard l) (fun I => cleanGlueBlockField f a P I v)
  rwa [clean_glue_block_reconstruction f a P R hP l hl,norm_smul,Real.norm_natCast] at H

/-- The fixed-cost terminal contraction with precisely its compulsory root row shared. -/
def singleRootCost (R : ℕ) (z : PairRecord f d m) : Prop :=
  (terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1) ∧ z.1.val.cost+z.2.1.val.cost=R

theorem singleRootCost_invariant (R : ℕ) : columnInvariant (singleRootCost (f:=f) (d:=d) (m:=m) R) := by
  intro e z
  exact and_congr (terminal_glue_mask_invariant (·=1) e z) Iff.rfl

/-- All entries of each projected block use the same conditionally fixed
weights, whenever the two reference columns in the block are distinct. -/
theorem single_root_clean_gram (ε : ℝ) (f : DerivationTree →₀ ℝ) (R : ℕ)
    (I : Finset (Fin d)) (v : Fin m → Fin d → ℝ) {i j p q : Fin d}
    (hi : i∈I) (hj : j∈I) (hp : p∈I) (hq : q∈I) (hij : i≠j) (hpq : p≠q) :
    cleanGlueBlockField f (terminalAmplitude (d:=d) ε f) (singleRootCost R) I v i j =
      ∑ s,v s i*v s j*glueRootKernel f (terminalAmplitude (d:=d) ε f)
        (fun z => singleRootCost R z ∧ cleanGlueBlock I 0 z) 0 v p q s := by
  rw [cleanGlueBlockField,ite_eq_left ⟨hi,hj⟩]
  exact clean_glue_block_gram f _ _ (fun z hz => hz.1.2.1) (singleRootCost_invariant R) 0 I v hi hj hp hq hij hpq

/-- The actual terminal one-row matrix is bounded on each sample by the
arithmetic mean of the clean Gram-block norms times at most 32 R². -/
theorem single_root_clean_block_average (ε : ℝ) (f : DerivationTree →₀ ℝ) (R : ℕ) (hR : 1≤ R)
    (hfit : 2*R≤ d) (v : Fin m → Fin d → ℝ) :
    let l := glueBlockSize d R
    ‖glueSector f (terminalAmplitude (d:=d) ε f) (singleRootCost R) 0 v‖ ≤ 32*(R:ℝ)^2*
      ((∑ I∈Finset.univ.powersetCard l, ‖cleanGlueBlockField f (terminalAmplitude (d:=d) ε f) (singleRootCost R) I v‖)/
        (d.choose l:ℝ)) := by
  intro l
  have hl : 2≤ l := Nat.le_add_left 2 _
  have hld : l≤ d := by
    dsimp only [l,glueBlockSize]
    have h := Nat.div_le_self (d-2) (4*R)
    omega
  have hpos : (0:ℝ)< d.choose l := by exact_mod_cast Nat.choose_pos hld
  have hc : (d.choose l:ℝ)≤32*(R:ℝ)^2*((d-2*R).choose (l-2):ℝ) := by exact_mod_cast clean_glue_sampling_loss d R hR hfit
  have H := clean_glue_block_norm f (terminalAmplitude (d:=d) ε f) (singleRootCost R) R (fun z hz => ⟨hz.1.2.1,hz.2⟩) l hl v
  rw [←mul_div_assoc,le_div_iff₀ hpos,mul_comm]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
    ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left H (by positivity)))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_block_projection` -/

section

/-! # Operator bounds exploiting the support of the clean column blocks

For a family on the l-element subsets of d columns, any given output
coordinate occurs in at most choose(d−1,l−1) blocks. Applying Cauchy–Schwarz
at each such coordinate controls the squared norm of a signed block sum.
If the input is also restricted to its block, a uniform operator bound
loses only the same coordinate multiplicity. -/

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
variable {d : ℕ}

private theorem membership_count (l : ℕ) (i : Fin d) :
    (((Finset.univ : Finset (Fin d)).powersetCard l).filter (fun I => i∈I)).card≤(d-1).choose (l-1) := by
  cases l with
  | zero =>
    simpa only [Finset.powersetCard_zero,Finset.card_singleton,Nat.zero_sub,Nat.choose_zero_right] using
      (Finset.card_filter_le ({∅} : Finset (Finset (Fin d))) (fun I => i∈I))
  | succ k =>
    have H := Finset.card_filter_powersetCard_subset ({i} : Finset (Fin d)) Finset.univ (k+1)
      (Finset.subset_univ _) (by simp)
    simpa only [Finset.singleton_subset_iff,Finset.card_singleton,Finset.card_univ,Fintype.card_fin] using H.le

private theorem vec_energy (A : Mat d) (x : Fin d → ℝ) :
    (∑k,(A *ᵥ x) k^2)≤‖A‖^2*∑k,x k^2 := by
  simpa only [dotProduct,←pow_two] using CompressedLiftGram.dotProduct_mulVec_self_le_l2_opNorm A x

private theorem op_bound (A : Mat d) {b : ℝ} (hb : 0≤ b)
    (h : ∀x : Fin d → ℝ,(∑k,(A *ᵥ x) k^2)≤ b*∑k,x k^2) : ‖A‖^2≤ b := by
  have hle : ‖A‖≤ Real.sqrt b := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hb,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    exact h (WithLp.ofLp x)
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hb)

private theorem row_sum_energy (l : ℕ) (A : Finset (Fin d) → Mat d)
    (hs : ∀I∈Finset.univ.powersetCard l,∀i,i∉I → ∀j,A I i j=0) (x : Fin d → ℝ) :
    (∑k,((∑I∈Finset.univ.powersetCard l,A I) *ᵥ x) k^2) ≤
      ((d-1).choose (l-1):ℝ)*∑I∈Finset.univ.powersetCard l,∑k,(A I *ᵥ x) k^2 := by
  let S := (Finset.univ : Finset (Fin d)).powersetCard l
  let B := ((d-1).choose (l-1):ℝ)
  have hrow (k : Fin d) : ((∑I∈S,A I) *ᵥ x) k^2 ≤ B*∑I∈S,(A I *ᵥ x) k^2 := by
    let T := S.filter fun I => k∈I
    have hh : ((∑I∈S,A I) *ᵥ x) k=∑I∈T,(A I *ᵥ x) k := by
      rw [Matrix.sum_mulVec,Finset.sum_apply]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro I hI hn
      have hk : k∉I := fun h => hn (Finset.mem_filter.mpr ⟨hI,h⟩)
      simp only [Matrix.mulVec,dotProduct,hs I hI k hk,zero_mul,Finset.sum_const_zero]
    rw [hh]
    have hc : (T.card:ℝ)≤ B := by dsimp only [T,S,B]; exact_mod_cast membership_count l k
    apply (sq_sum_le_card_mul_sum_sq (s:=T) (f:=fun I => (A I *ᵥ x) k)).trans
    exact mul_le_mul hc (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  apply (Finset.sum_le_sum (fun k _ => hrow k)).trans_eq
  rw [←Finset.mul_sum,Finset.sum_comm]

/-- Row support alone buys one coordinate-multiplicity factor in the squared
operator norm of the sum. -/
theorem clean_block_projection_sq (d l : ℕ) (A : Finset (Fin d) → Mat d)
    (hrows : ∀I∈Finset.univ.powersetCard l,∀i,i∉I → ∀j,A I i j=0) :
    ‖∑I∈Finset.univ.powersetCard l,A I‖^2 ≤ ((d-1).choose (l-1):ℝ)*∑I∈Finset.univ.powersetCard l,‖A I‖^2 := by
  apply op_bound _ (by positivity)
  intro x
  apply (row_sum_energy l A hrows x).trans
  rw [mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => vec_energy (A I) x) (Nat.cast_nonneg _)

private theorem input_copies (l : ℕ) (x : Fin d → ℝ) :
    (∑I∈Finset.univ.powersetCard l,∑k∈I,x k^2) ≤ ((d-1).choose (l-1):ℝ)*∑k,x k^2 := by
  let S := (Finset.univ : Finset (Fin d)).powersetCard l
  have he (I : Finset (Fin d)) : (∑k∈I,x k^2)=∑k : Fin d,if k∈I then x k^2 else 0 := by simp
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [ite_eq_left (Finset.mem_univ k)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast membership_count l k

/-- When both endpoints are in the block, a uniform per-block operator bound
costs only the number of blocks containing one coordinate. -/
theorem clean_block_projection_norm (d l : ℕ) (A : Finset (Fin d) → Mat d) {r : ℝ} (hr : 0≤ r)
    (hA : ∀I∈Finset.univ.powersetCard l,‖A I‖≤ r)
    (hs : ∀I∈Finset.univ.powersetCard l,∀i j,i∉I ∨ j∉I → A I i j=0) :
    ‖∑I∈Finset.univ.powersetCard l,A I‖ ≤ ((d-1).choose (l-1):ℝ)*r := by
  let S := (Finset.univ : Finset (Fin d)).powersetCard l
  let B := ((d-1).choose (l-1):ℝ)
  have hB : 0≤ B := Nat.cast_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB hr)).mp
  apply op_bound _ (sq_nonneg _)
  intro x
  apply (row_sum_energy l A (fun I hI i hi j => hs I hI i j (Or.inl hi)) x).trans
  have hlocal (I : Finset (Fin d)) (hI : I∈S) : (∑k,(A I *ᵥ x) k^2)≤ r^2*(∑k∈I,x k^2) := by
    let y (k : Fin d) := if k∈I then x k else 0
    have hvec : A I *ᵥ x=A I *ᵥ y := by
      funext k
      simp only [Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j∈I
      · simp [y,hj]
      · simp [y,hj,hs I hI k j (Or.inr hj)]
    rw [hvec]
    have hy : (∑k,y k^2)=∑k∈I,x k^2 := by simp [y,ite_pow]
    exact (vec_energy (A I) y).trans (hy ▸ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hA I hI) 2)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have H := Finset.sum_le_sum hlocal
  rw [←Finset.mul_sum] at H
  have H' := H.trans (mul_le_mul_of_nonneg_left (input_copies l x) (sq_nonneg _))
  apply (mul_le_mul_of_nonneg_left H' hB).trans_eq
  change B*(r^2*(B*_))=(B*r)^2*_
  ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end
