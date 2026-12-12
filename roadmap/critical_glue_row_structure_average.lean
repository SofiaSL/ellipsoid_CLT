import roadmap.critical_glue_row
import roadmap.critical_glue_fiber_root_count
import roadmap.critical_glue_kernel_cost_energy
import Mathlib.Algebra.Order.Chebyshev
import roadmap.critical_glue_block_projection

/-!
# Critical glue row structure average

This module collects the following parts, each in its own section:

- `critical_glue_row_structure`: A common fourth-chaos polynomial on the reserved sample rows
- `critical_glue_row_max_calibrated`: Priced expected maxima for the contracted clean row block
- `critical_glue_row_band_max`: Recovering the maximum root weight across a band of tree costs
- `critical_glue_row_structure_average`: Two exact block averages control the original operator second moment
-/

/-! ## `critical_glue_row_structure` -/

section

/-! # A common fourth-chaos polynomial on the reserved sample rows

A clean row block keeps the common root and excludes all other occupied
sample rows. The coefficients in its one-row quartic basis are identical
on every reserved row and depend only on the sample exterior to the block.
Both statements hold for the signed sum and after clean column masking.
-/

open MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape FramedShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private relabel_rows from roadmap.critical_glue
open private stripRoot rowMode outsideMode from roadmap.critical_glue_row
variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

def permuteGlueRows (e : Equiv.Perm (Fin m)) (z : PairRecord f d m) : PairRecord f d m :=
  ⟨z.1,z.2.1,⟨z.2.2.leftSquare.trans e.toEmbedding,z.2.2.rightSquare.trans e.toEmbedding,
    z.2.2.leftCircle,z.2.2.rightCircle,z.2.2.glue⟩⟩

def rowInvariant (P : PairRecord f d m → Prop) : Prop :=
  ∀ (e : Equiv.Perm (Fin m)) z,P (permuteGlueRows e z) ↔ P z

private def rowAction (e : Equiv.Perm (Fin m)) : Equiv.Perm (PairRecord f d m) where
  toFun := permuteGlueRows e
  invFun := permuteGlueRows e.symm
  left_inv := by
    rintro ⟨t,u,L⟩
    apply congrArg (fun W : CactusPair t.val u.val d m => (⟨t,u,W⟩ : PairRecord f d m))
    apply PairLabeling.ext
    · exact Function.Embedding.ext fun _ => e.symm_apply_apply _
    · exact Function.Embedding.ext fun _ => e.symm_apply_apply _
    · rfl
    · rfl
  right_inv := by
    rintro ⟨t,u,L⟩
    apply congrArg (fun W : CactusPair t.val u.val d m => (⟨t,u,W⟩ : PairRecord f d m))
    apply PairLabeling.ext
    · exact Function.Embedding.ext fun _ => e.apply_symm_apply _
    · exact Function.Embedding.ext fun _ => e.apply_symm_apply _
    · rfl
    · rfl

private theorem row_placed (T : BipartiteShape) (hT : ∀ a b,T.index a b≤2)
    (s : Fin T.squares ↪ Fin m) (c : Fin T.circles ↪ Fin d) (e : Equiv.Perm (Fin m)) (r : Fin m) (j : Fin d) :
    T.placedIndex hT (s.trans e.toEmbedding) c (e r) j=T.placedIndex hT s c r j := by
  by_cases h : r∈Set.range s
  · obtain ⟨a,rfl⟩ := h
    simp only [placedIndex,s.injective.extend_apply,show e (s a)=(s.trans e.toEmbedding) a from rfl,
      (s.trans e.toEmbedding).injective.extend_apply]
  · exact (T.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ (fun ⟨a,ha⟩ => h ⟨a,e.injective ha⟩) _).trans
      (T.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h _).symm

private theorem left_row_perm (e : Equiv.Perm (Fin m)) (z : PairRecord f d m) (r : Fin m) (j : Fin d) :
    leftIndex (permuteGlueRows e z).2.2 (e r) j=leftIndex z.2.2 r j := row_placed _ _ _ _ _ _ _
private theorem right_row_perm (e : Equiv.Perm (Fin m)) (z : PairRecord f d m) (r : Fin m) (j : Fin d) :
    rightIndex (permuteGlueRows e z).2.2 (e r) j=rightIndex z.2.2 r j := row_placed _ _ _ _ _ _ _

private theorem row_perm_overlap (e : Equiv.Perm (Fin m)) (z : PairRecord f d m) :
    glueOverlap (permuteGlueRows e z) ↔ glueOverlap z := by
  apply and_congr Iff.rfl (not_congr ?_)
  constructor
  · intro h r c
    simpa only [left_row_perm,right_row_perm] using h (e r) c
  · intro h r c
    obtain ⟨s,rfl⟩ := e.surjective r
    simpa only [left_row_perm,right_row_perm] using h s c

private theorem row_perm_repeats (e : Equiv.Perm (Fin m)) (z : PairRecord f d m) :
    rowRepeats (permuteGlueRows e z).2.2=rowRepeats z.2.2 :=
  relabel_rows e (Equiv.refl _) z.2.2

private theorem row_perm_nonback (e : Equiv.Perm (Fin m)) (z : PairRecord f d m) :
    terminalNonback (permuteGlueRows e z) ↔ terminalNonback z := by
  have hF : (permuteGlueRows e z).2.2.Fresh ↔ z.2.2.Fresh := by
    apply and_congr _ Iff.rfl
    change (∀a b,e (z.2.2.leftSquare a)≠e (z.2.2.rightSquare b)) ↔ _
    simp only [ne_eq,e.injective.eq_iff]
  have hB : (permuteGlueRows e z).2.2.Backtracks ↔ z.2.2.Backtracks := by
    constructor
    · rintro ⟨p,hs,hc⟩
      exact ⟨p,fun a => e.injective (hs a),hc⟩
    · rintro ⟨p,hs,hc⟩
      exact ⟨p,fun a => congrArg e (hs a),hc⟩
  exact and_congr (not_congr hF) (not_congr hB)

theorem terminal_glue_rows_invariant (keep : ℕ → ℕ → Prop) :
    rowInvariant (fun z : PairRecord f d m => (terminalNonback z ∧ glueOverlap z) ∧
      keep (rowRepeats z.2.2) (z.1.val.cost+z.2.1.val.cost)) := by
  intro e z
  exact and_congr (and_congr (row_perm_nonback e z) (row_perm_overlap e z)) (by rw [row_perm_repeats];rfl)

theorem singleRootCost_rows_invariant (R : ℕ) : rowInvariant (singleRootCost (f:=f) (d:=d) (m:=m) R) := by
  intro e z
  simp only [singleRootCost,row_perm_nonback,row_perm_overlap,row_perm_repeats]
  rfl

theorem twoRowCost_rows_invariant (R : ℕ) : rowInvariant (twoRowCost (f:=f) (d:=d) (m:=m) R) := by
  intro e z
  simp only [twoRowCost,row_perm_nonback,row_perm_overlap,row_perm_repeats]
  rfl

private theorem row_perm_index (e : Equiv.Perm (Fin m)) (z : PairRecord f d m) (n : Fin 3) (s : Fin m) (c : Fin d) :
    glueIndex (permuteGlueRows e z) n (e s) c=glueIndex z n s c := by
  by_cases h : glueOverlap z
  · have h' := (row_perm_overlap e z).mpr h
    have he : overlapRow (permuteGlueRows e z) h'=e (overlapRow z h) :=
      (glue_left_root_eq_overlap _ _).symm.trans (congrArg e (glue_left_root_eq_overlap z h))
    simp only [glueIndex,dite_eq_left h,dite_eq_left h',glueBranch,replaceCell,he,Prod.mk.injEq,e.injective.eq_iff,
      show (permuteGlueRows e z).glue=z.glue from rfl,pairIndex,left_row_perm,right_row_perm]
  · simp only [glueIndex,dite_eq_right h,dite_eq_right (mt (row_perm_overlap e z).mp h)];rfl

theorem cleanGlueBlock_rows_invariant (I : Finset (Fin d)) (n : Fin 3) :
    rowInvariant (cleanGlueBlock (f:=f) (m:=m) I n) := by
  intro e z
  have he (s : Fin m) (c : Fin d) :
      eraseOuter (glueIndex (permuteGlueRows e z) n) (permuteGlueRows e z).source (permuteGlueRows e z).target (e s) c=
        eraseOuter (glueIndex z n) z.source z.target s c := by
    simp only [eraseOuter,show (permuteGlueRows e z).source=z.source from rfl,
      show (permuteGlueRows e z).target=z.target from rfl,row_perm_index]
  constructor
  · intro h s c hc
    exact (he s c).symm.trans (h (e s) c hc)
  · intro h r c hc
    obtain ⟨s,rfl⟩ := e.surjective r
    exact (he s c).trans (h s c hc)

theorem cleanGlueRows_columns_invariant (J : Finset (Fin m)) :
    columnInvariant (cleanGlueRows (f:=f) (d:=d) J) := fun _ _ => Iff.rfl

private theorem rowLabels_perm (e : Equiv.Perm (Fin m)) (z : PairRecord f d m) (s : Fin m) :
    e s∈(permuteGlueRows e z).2.2.sampleLabels ↔ s∈z.2.2.sampleLabels := by
  have H (x : PairRecord f d m) (b : Fin m) : b∈x.2.2.sampleLabels ↔
      (∃a,x.2.2.leftSquare a=b) ∨ ∃a,x.2.2.rightSquare a=b := by
    simp only [PairLabeling.sampleLabels,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (⟨t,_,ht⟩ | ⟨t,_,ht⟩)
      · exact Or.inl ⟨t,ht⟩
      · exact Or.inr ⟨t,ht⟩
    · rintro (⟨t,ht⟩ | ⟨t,ht⟩)
      · exact Or.inl ⟨t,Finset.mem_univ _,ht⟩
      · exact Or.inr ⟨t,Finset.mem_univ _,ht⟩
  rw [H,H]
  change ((∃a,e (z.2.2.leftSquare a)=e s) ∨ ∃a,e (z.2.2.rightSquare a)=e s) ↔ _
  simp only [e.injective.eq_iff]

private theorem clean_row_perm {J : Finset (Fin m)} (e : Equiv.Perm (Fin m)) (he : ∀s,s∈J ↔ e s∈J)
    (z : PairRecord f d m) : cleanGlueRows J (permuteGlueRows e z) ↔ cleanGlueRows J z := by
  have hmem (s : Fin m) : e s∈insert (physicalRoot (permuteGlueRows e z)) (permuteGlueRows e z).2.2.sampleLabelsᶜ ↔
      s∈insert (physicalRoot z) z.2.2.sampleLabelsᶜ := by
    simp only [Finset.mem_insert,Finset.mem_compl,show physicalRoot (permuteGlueRows e z)=e (physicalRoot z) from rfl,
      e.injective.eq_iff,rowLabels_perm]
  apply and_congr (he _).symm
  constructor
  · intro h s hs
    exact (hmem _).mp (h ((he _).mp hs))
  · intro h r hr
    obtain ⟨s,rfl⟩ := e.surjective r
    exact (hmem _).mpr (h ((he _).mpr hr))

private theorem strip_row_perm (e : Equiv.Perm (Fin m)) (z : PairRecord f d m) (s : Fin m) (c : Fin d) :
    stripRoot (permuteGlueRows e z) (e s) c=stripRoot z s c := by
  simp only [stripRoot,eraseOuter,row_perm_index,show (permuteGlueRows e z).source=z.source from rfl,
    show (permuteGlueRows e z).target=z.target from rfl]

private theorem strip_zero (z : PairRecord f d m) (h : glueOverlap z) (s : Fin m) (hs : s∉z.2.2.sampleLabels)
    (c : Fin d) : stripRoot z s c=0 := by
  simp only [PairLabeling.sampleLabels,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,not_or] at hs
  have hl : leftIndex z.2.2 s c=0 :=
    (Cactus.encode _).toShape.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hs.1 _
  have hr : rightIndex z.2.2 s c=0 :=
    (Cactus.encode _).toShape.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hs.2 _
  have hne : s≠overlapRow z h := fun hh => hs.1 ⟨glueRoot _,(glue_left_root_eq_overlap z h).trans hh.symm⟩
  simp only [stripRoot,eraseOuter,glueIndex,dite_eq_left h,glueBranch,replaceCell,Prod.mk.injEq,hne,false_and,
    pairIndex,hl,hr,ite_self]

private theorem outside_mode_zero (z : PairRecord f d m) (h : glueOverlap z) (J : Finset (Fin m)) (hJ : cleanGlueRows J z)
    (s : Fin m) (hs : s∈J) (c : Fin d) : outsideMode (stripRoot z) (physicalRoot z) s c=0 := by
  rcases Finset.mem_insert.mp (hJ.2 hs) with hr | hu
  · exact ite_eq_left hr
  · simp only [outsideMode,strip_zero z h s (Finset.mem_compl.mp hu),ite_self]

private theorem outside_mode_perm_eq (e : Equiv.Perm (Fin m)) (J : Finset (Fin m))
    (he : ∀s,s∉J → e s=s) (hm : ∀s,s∈J ↔ e s∈J)
    (z : PairRecord f d m) (h : glueOverlap z) (hJ : cleanGlueRows J z) :
    outsideMode (stripRoot (permuteGlueRows e z)) (e (physicalRoot z))=outsideMode (stripRoot z) (physicalRoot z) := by
  funext s c
  by_cases hs : s∈J
  · exact (outside_mode_zero _ ((row_perm_overlap e z).mpr h) J ((clean_row_perm e hm z).mpr hJ) s hs c).trans
      (outside_mode_zero z h J hJ s hs c).symm
  · have hh : outsideMode (stripRoot (permuteGlueRows e z)) (e (physicalRoot z)) (e s) c =
        outsideMode (stripRoot z) (physicalRoot z) s c := by
      simp only [outsideMode,e.injective.eq_iff,strip_row_perm]
    rwa [he s hs] at hh

/-- Every reserved root row has the same signed coefficient vector in the
one-row fourth-chaos basis. -/
theorem clean_row_block_coefficients_eq (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (Q : PairRecord f d m → Prop) (hQ : rowInvariant Q) (J : Finset (Fin m))
    (v : Fin m → Fin d → ℝ) (i j : Fin d) {s r : Fin m} (hs : s∈J) (hr : r∈J) :
    glueRootRowCoefficients f a (fun z => Q z ∧ cleanGlueRows J z) v i j s =
      glueRootRowCoefficients f a (fun z => Q z ∧ cleanGlueRows J z) v i j r := by
  let e := Equiv.swap r s
  have he (b : Fin m) (hb : b∉J) : e b=b :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hb (h ▸ hr)) (fun h => hb (h ▸ hs))
  have hm (b : Fin m) : b∈J ↔ e b∈J := by
    by_cases hb : b∈J
    · refine ⟨fun _ => ?_,fun _ => hb⟩
      by_contra hn
      have hh := e.injective (he (e b) hn)
      exact hn (by rwa [hh])
    · rw [he _ hb]
  have her : e r=s := Equiv.swap_apply_left _ _
  unfold glueRootRowCoefficients
  rw [←Equiv.sum_comp (rowAction e)]
  apply Finset.sum_congr rfl
  intro z _
  change (if hz : glueOverlap (permuteGlueRows e z) then _ else 0) = _
  by_cases h : glueOverlap z
  · have h' := (row_perm_overlap e z).mpr h
    have hroot : overlapRow (permuteGlueRows e z) h'=e (overlapRow z h) :=
      (glue_left_root_eq_overlap _ _).symm.trans (congrArg e (glue_left_root_eq_overlap z h))
    simp only [dite_eq_left h',dite_eq_left h,rowAction,Equiv.coe_fn_mk,hQ e z,clean_row_perm e hm z,
      show (permuteGlueRows e z).source=z.source from rfl,show (permuteGlueRows e z).target=z.target from rfl,
      hroot,←her,e.injective.eq_iff]
    split_ifs with hh
    · obtain ⟨⟨⟨_,hJ⟩,_,_⟩,hr'⟩ := hh
      have hphys : physicalRoot z=r := (glue_left_root_eq_overlap z h).trans hr'
      have hmode : rowMode (stripRoot (permuteGlueRows e z)) (e r)=rowMode (stripRoot z) r :=
        funext (fun _ => funext fun c => strip_row_perm e z r c)
      have hout := outside_mode_perm_eq e J he hm z h hJ
      rw [hphys] at hout
      rw [hmode,hout]
      rfl
    · rfl
  · simp only [dite_eq_right h,dite_eq_right (mt (row_perm_overlap e z).mp h)]

theorem clean_row_block_energy_eq (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (Q : PairRecord f d m → Prop) (hQ : rowInvariant Q) (J : Finset (Fin m))
    (v : Fin m → Fin d → ℝ) (i j : Fin d) {s r : Fin m} (hs : s∈J) (hr : r∈J) :
    glueRootRowEnergy f a (fun z => Q z ∧ cleanGlueRows J z) v i j s =
      glueRootRowEnergy f a (fun z => Q z ∧ cleanGlueRows J z) v i j r := by
  simp only [glueRootRowEnergy,clean_row_block_coefficients_eq f a Q hQ J v i j hs hr]

theorem clean_row_block_kernel_zero (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (Q : PairRecord f d m → Prop) (J : Finset (Fin m)) (v : Fin m → Fin d → ℝ) (i j : Fin d) {s : Fin m} (hs : s∉J) :
    glueRootKernel f a (fun z => Q z ∧ cleanGlueRows J z) 0 v i j s=0 := by
  apply Finset.sum_eq_zero
  intro z _
  split_ifs with h hz
  · exact (hs (((glue_left_root_eq_overlap z h).trans hz.2) ▸ hz.1.1.2.1)).elim
  all_goals rfl

/-- Changing all reserved Gaussian rows at once preserves the entire random
coefficient vector. -/
theorem clean_row_block_coefficients_outside (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (Q : PairRecord f d m → Prop) (J : Finset (Fin m)) (v w : Fin m → Fin d → ℝ)
    (hw : ∀s,s∉J → v s=w s) (i j : Fin d) (r : Fin m) :
    glueRootRowCoefficients f a (fun z => Q z ∧ cleanGlueRows J z) v i j r =
      glueRootRowCoefficients f a (fun z => Q z ∧ cleanGlueRows J z) w i j r := by
  unfold glueRootRowCoefficients
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with h hz
  · have hphys : physicalRoot z=r := (glue_left_root_eq_overlap z h).trans hz.2
    congr 2
    unfold coordinateHermite
    apply Finset.prod_congr rfl
    intro s _
    by_cases hs : s∈J
    · have hh (c : Fin d) := outside_mode_zero z h J hz.1.1.2 s hs c
      simp only [hphys] at hh
      simp [hh]
    · rw [hw s hs]
  all_goals rfl

/-- The column-first and row-first projections have the same conditional
energy on all reserved roots. -/
theorem double_clean_row_energy_eq (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hP : rowInvariant P) (I : Finset (Fin d)) (J : Finset (Fin m))
    (v : Fin m → Fin d → ℝ) (i j : Fin d) {s r : Fin m} (hs : s∈J) (hr : r∈J) :
    let Q := fun z => (P z ∧ cleanGlueRows J z) ∧ cleanGlueBlock I 0 z
    glueRootRowEnergy f a Q v i j s=glueRootRowEnergy f a Q v i j r := by
  intro Q
  have he : Q=(fun z => (P z ∧ cleanGlueBlock I 0 z) ∧ cleanGlueRows J z) :=
    funext fun _ => propext (and_right_comm ..)
  rw [he]
  exact clean_row_block_energy_eq f a _ (fun e z => and_congr (hP e z) (cleanGlueBlock_rows_invariant I 0 e z)) J v i j hs hr

theorem double_clean_kernel_zero (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (I : Finset (Fin d)) (J : Finset (Fin m)) (v : Fin m → Fin d → ℝ)
    (i j : Fin d) {s : Fin m} (hs : s∉J) :
    glueRootKernel f a (fun z => (P z ∧ cleanGlueRows J z) ∧ cleanGlueBlock I 0 z) 0 v i j s=0 := by
  have he : (fun z => (P z ∧ cleanGlueRows J z) ∧ cleanGlueBlock I 0 z) =
      (fun z => (P z ∧ cleanGlueBlock I 0 z) ∧ cleanGlueRows J z) :=
    funext fun _ => propext (and_right_comm ..)
  rw [he]
  exact clean_row_block_kernel_zero f a _ J v i j hs

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_row_max_calibrated` -/

section

/-! # Priced expected maxima for the contracted clean row block

The same exterior quartic coefficients apply at every reserved root row.
Integrating a normalized one-row moment costs an arbitrary dimension slack,
preserving the complete cost-tail saving from the pinned row estimate. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance Quantitative.polynomialWitness

abbrev CalibratedCleanRowMaxEnergy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (H e c : ℕ) (δ : ℝ) : Prop :=
  ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ (T : ℝ) (a : f.support → f.support → ℝ) (Q : PairRecord f d (m d) → Prop)
      (i j : Fin d) (J : Finset (Fin (m d))) (r : Fin (m d)) (hr : r∈J), 0< T → i≠j →
      (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → rowInvariant Q →
      (∀ z,Q z → glueOverlap z ∧ H≤ rowRepeats z.2.2 ∧ T ≤ max (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)) →
      (∫v,J.sup' ⟨r,hr⟩ (fun s => (glueRootKernel f a (fun z => Q z ∧ cleanGlueRows J z) 0 v i j s)^2)
        ∂gaussianSample d (m d)) ≤ C*(d:ℝ)^δ/((d:ℝ)^e*(m d:ℝ)*T^c)

theorem clean_row_max_of_cost_energy {ε δ : ℝ} {hε : 0<ε} {hu : ε<1/2}
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    {H e c : ℕ} (hδ : 0<δ) (hen : CalibratedKernelCostEnergy hε hu m b H 0 e c) :
    CalibratedCleanRowMaxEnergy hε hu m b H e c δ := by
  obtain ⟨C,hC,hen⟩ := hen
  obtain ⟨q,hq⟩ := exists_nat_gt (2/δ)
  have hq0 : 0< q := by exact_mod_cast lt_trans (by positivity : 0<2/δ) hq
  have hpay : 2≤δ*(q:ℝ) := ((div_lt_iff₀' hδ).mp hq).le
  have hadm : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  refine ⟨2*(8*(q:ℝ))^4*C,by positivity,?_⟩
  filter_upwards [hen,feedback_dimensions hadm,eventually_ge_atTop (1:ℕ)] with d hd hdim h1 f T a Q i j J r hr hT hij ha hQ hp
  let P := fun z => Q z ∧ cleanGlueRows J z
  have hs := hd T a P i j {r} hT hij ha (fun z h => hp z h.1)
  simp only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,mul_one] at hs
  have hJ : J.card≤ d^2 := (Finset.card_le_univ J).trans (by rw [Fintype.card_fin]; exact hdim.2.1)
  have hx := glueRootKernel_block_max_slack (by omega : 0< d) f a P i j J r hr
    (fun v s hs => clean_row_block_energy_eq f a Q hQ J v i j hs hr) q hq0 hpay hJ hs
  apply hx.trans_eq
  ring

/-- One shared row leaves two powers of the tree-cost threshold. -/
theorem calibrated_clean_row_block_max_one_cost_energy {ε δ : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hδ : 0<δ) :
    CalibratedCleanRowMaxEnergy hε hu m b 1 0 2 δ :=
  clean_row_max_of_cost_energy fam hδ (calibrated_contracted_one_kernel_cost_energy hε hu hs fam)

/-- Two shared rows cost a further inverse-square in dimension. One
additional inverse power of the tree-cost threshold remains. -/
theorem calibrated_clean_row_block_max_two_cost_energy {ε δ : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hδ : 0<δ) :
    CalibratedCleanRowMaxEnergy hε hu m b 2 2 1 δ :=
  clean_row_max_of_cost_energy fam hδ (calibrated_contracted_two_kernel_cost_energy hε hu hs fam)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_row_band_max` -/

section

/-! # Recovering the maximum root weight across a band of tree costs

For one shared row the clean-block multiplicity depends only on the two
tree costs. A bounded multiplier makes the reconstruction exact throughout
a band. Each row is covered by only a fraction of the blocks. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance Quantitative.polynomialWitness
open private membership_count from roadmap.critical_glue_block_projection
open private choose_avoiding_half from roadmap.critical_glue_block_sampling
variable {d m : ℕ}

private def rowCopies (m k R : ℕ) := (m-(R-1)).choose (k-1)

private noncomputable def rowBandAmplitude {f : DerivationTree →₀ ℝ}
    (a : f.support → f.support → ℝ) (m k R : ℕ) (t u : f.support) : ℝ :=
  min 1 ((rowCopies m k R:ℝ)/rowCopies m k (t.val.cost+u.val.cost))*a t u

private theorem rowBandAmplitude_le {f : DerivationTree →₀ ℝ} (a : f.support → f.support → ℝ)
    (m k R : ℕ) (t u : f.support) : (rowBandAmplitude a m k R t u)^2≤(a t u)^2 := by
  have hn : 0 ≤ min 1 ((rowCopies m k R:ℝ)/rowCopies m k (t.val.cost+u.val.cost)) :=
    le_min zero_le_one (by positivity)
  simpa only [rowBandAmplitude,mul_pow,one_pow,one_mul] using
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (min_le_left ..) 2) (sq_nonneg (a t u))

private theorem row_band_sum (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R k : ℕ) (hk : 1≤ k) (hc : 0< rowCopies m k R)
    (hP : ∀z,P z → rowRepeats z.2.2=1 ∧ z.1.val.cost+z.2.1.val.cost≤ R)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m) :
    ∑ J∈Finset.univ.powersetCard k,
      glueRootKernel f (rowBandAmplitude a m k R) (fun z => P z ∧ cleanGlueRows J z) 0 v i j s =
      (rowCopies m k R:ℝ)*glueRootKernel f a P 0 v i j s := by
  unfold glueRootKernel
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hg : glueOverlap z
  · simp only [dite_eq_left hg]
    by_cases H : (P z ∧ z.source=i ∧ z.target=j) ∧ overlapRow z hg=s
    · obtain ⟨⟨hp,hi,hj⟩,hr⟩ := H
      let c := rowCopies m k (z.1.val.cost+z.2.1.val.cost)
      have hcc : rowCopies m k R≤ c := Nat.choose_le_choose _ (Nat.sub_le_sub_left (Nat.sub_le_sub_right (hP z hp).2 _) _)
      have hc' : 0<(c:ℝ) := by exact_mod_cast hc.trans_le hcc
      have hr' : min 1 ((rowCopies m k R:ℝ)/c)=(rowCopies m k R:ℝ)/c :=
        min_eq_right ((div_le_one hc').mpr (by exact_mod_cast hcc))
      have he : ((Finset.univ.powersetCard k).filter (fun J => cleanGlueRows J z)).card=c :=
        clean_row_blocks_card z _ 1 k (hP z hp).1 rfl hk
      simp only [hp,hi,hj,hr,eq_self,true_and,and_true,ite_true,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,he]
      unfold rowBandAmplitude
      change (c:ℝ)*(_*(min 1 ((rowCopies m k R:ℝ)/c)*_)*_)=_
      rw [hr']
      field_simp
    · have hJ (J : Finset (Fin m)) : ¬(((P z ∧ cleanGlueRows J z) ∧ z.source=i ∧ z.target=j) ∧ overlapRow z hg=s) :=
        fun hh => H ⟨⟨hh.1.1.1,hh.1.2⟩,hh.2⟩
      simp [H,hJ]
  · simp [hg]

private theorem row_clean_kernel_zero (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (J : Finset (Fin m)) (v : Fin m → Fin d → ℝ) (i j : Fin d) (s : Fin m)
    (hs : s∉J) : glueRootKernel f a (fun z => P z ∧ cleanGlueRows J z) 0 v i j s=0 := by
  unfold glueRootKernel
  apply Finset.sum_eq_zero
  intro z _
  split_ifs with hg hh
  · exact (hs (hh.2 ▸ glue_left_root_eq_overlap z hg ▸ hh.1.1.2.1)).elim
  all_goals rfl

private theorem kernel_max_integrable (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) (r : Fin m) :
    Integrable (fun v => Finset.univ.sup' ⟨r,Finset.mem_univ _⟩
      (fun s => (glueRootKernel f a P 0 v i j s)^2)) (gaussianSample d m) := by
  have hi := integrable_finsetSum (μ:=gaussianSample d m) Finset.univ
    (f := fun s v => (glueRootKernel f a P 0 v i j s)^2)
    (fun s _ => ((glueRootKernel_poly f a P 0 i j s).pow 2).integrable)
  apply hi.mono' (Continuous.finset_sup'_apply ⟨r,Finset.mem_univ _⟩
    (fun s _ => (glueRootKernel_poly f a P 0 i j s).continuous.pow 2)).aestronglyMeasurable
  apply ae_of_all
  intro v
  have hpos := (sq_nonneg (glueRootKernel f a P 0 v i j r)).trans
    (Finset.le_sup' (fun s => (glueRootKernel f a P 0 v i j s)^2) (Finset.mem_univ r))
  simp only [Pi.pow_apply]
  rw [Real.norm_of_nonneg hpos]
  exact Finset.sup'_le _ _ (fun s _ => Finset.single_le_sum (fun t _ => sq_nonneg _) (Finset.mem_univ s))

private theorem row_band_max_transfer (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R : ℕ) (hR : 1≤ R) (hm : R≤ m)
    (hP : ∀z,P z → rowRepeats z.2.2=1 ∧ z.1.val.cost+z.2.1.val.cost≤ R)
    (i j : Fin d) (r : Fin m) (E : ℝ)
    (hE : ∀ (J : Finset (Fin m)) (s : Fin m) (hs : s∈J),J.card=glueRowBlockSize m R →
      (∫v,J.sup' ⟨s,hs⟩ (fun t => (glueRootKernel f (rowBandAmplitude a m (glueRowBlockSize m R) R)
        (fun z => P z ∧ cleanGlueRows J z) 0 v i j t)^2) ∂gaussianSample d m)≤ E) :
    (∫v,Finset.univ.sup' ⟨r,Finset.mem_univ _⟩ (fun t => (glueRootKernel f a P 0 v i j t)^2)
      ∂gaussianSample d m)≤8*(R:ℝ)*E := by
  let k := glueRowBlockSize m R
  let S := (Finset.univ : Finset (Fin m)).powersetCard k
  let c := rowCopies m k R
  let a' := rowBandAmplitude a m k R
  let K := fun J v => glueRootKernel f a' (fun z => P z ∧ cleanGlueRows J z) 0 v i j
  let W := fun (J : Finset (Fin m)) (v : Fin m → Fin d → ℝ) =>
    Finset.univ.sup' ⟨r,Finset.mem_univ _⟩ (fun t => (K J v t)^2)
  let W0 := fun v => Finset.univ.sup' ⟨r,Finset.mem_univ _⟩ (fun t => (glueRootKernel f a P 0 v i j t)^2)
  have hkm : k≤ m := by
    change (m-1)/(2*R)+1≤ m
    have := Nat.div_le_self (m-1) (2*R)
    omega
  have hk : 1≤ k := Nat.le_add_left 1 _
  have hsc : S.card=m.choose k := by simp [S]
  have hspos := Nat.choose_pos hkm
  have hsc' : S.card≤4*R*c := hsc ▸ clean_row_sampling_loss m R 1 hR (by decide) hm
  have hc : 0< c := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero,hsc] at hsc'
    omega
  have hc' : 0<(c:ℝ) := by exact_mod_cast hc
  have hcover : (m-1).choose (k-1)≤2*c := by
    let b := (m-1)/(2*R)
    have hd : 2*(R-1)*b≤ m-1 :=
      (Nat.mul_le_mul_right b (by omega : 2*(R-1)≤2*R)).trans (Nat.mul_div_le _ _)
    have hh := choose_avoiding_half (m-1) (R-1) b (by omega) hd
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
  have hWi (J) : Integrable (W J) (gaussianSample d m) := kernel_max_integrable f a' _ i j r
  have hWpos (J) v : 0≤ W J v := (sq_nonneg _).trans (Finset.le_sup' (fun t => (K J v t)^2) (Finset.mem_univ r))
  have hWE (J) (hJ : J∈S) : (∫v,W J v ∂gaussianSample d m)≤ E := by
    have hj := (Finset.mem_powersetCard.mp hJ).2
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0< J.card)
    let V := fun v => J.sup' ⟨s,hs⟩ (fun t => (K J v t)^2)
    have he v : W J v=V v := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro t _
        by_cases ht : t∈J
        · exact Finset.le_sup' (fun t => (K J v t)^2) ht
        · have hz : K J v t=0 := row_clean_kernel_zero f a' P J v i j t ht
          rw [hz,zero_pow (by decide : 2≠0)]
          exact (sq_nonneg _).trans (Finset.le_sup' (fun t => (K J v t)^2) hs)
      · exact Finset.sup'_le _ _ fun t _ => Finset.le_sup' (fun t => (K J v t)^2) (Finset.mem_univ t)
    rw [show W J=V from funext he]
    exact hE J s hs hj
  have hepos : 0≤ E := by
    obtain ⟨J,hJ⟩ := Finset.card_pos.mp (hsc ▸ hspos)
    exact (integral_nonneg (hWpos J)).trans (hWE J hJ)
  have hpoint v : (c:ℝ)^2*W0 v≤(2*(c:ℝ))*∑J∈S,W J v := by
    obtain ⟨t,_,he⟩ := Finset.exists_mem_eq_sup' (s:=(Finset.univ : Finset (Fin m)))
      ⟨r,Finset.mem_univ _⟩ (fun s => (glueRootKernel f a P 0 v i j s)^2)
    change (c:ℝ)^2*(Finset.univ.sup' _ _)≤_
    rw [he,←mul_pow,←row_band_sum f a P R k hk hc hP]
    let T := S.filter (fun J => t∈J)
    have hsum : ∑J∈T,K J v t=∑J∈S,K J v t :=
      Finset.sum_subset (Finset.filter_subset ..) (fun J hJ hnot =>
        row_clean_kernel_zero f a' P J v i j t (fun ht => hnot (Finset.mem_filter.mpr ⟨hJ,ht⟩)))
    change (∑J∈S,K J v t)^2≤_
    rw [←hsum]
    have htc : (T.card:ℝ)≤2*(c:ℝ) := by exact_mod_cast (membership_count k t).trans hcover
    have hx : (∑J∈T,K J v t)^2≤(T.card:ℝ)*∑J∈T,(K J v t)^2 := sq_sum_le_card_mul_sum_sq
    apply hx.trans
    apply mul_le_mul htc _ (Finset.sum_nonneg (fun J _ => sq_nonneg _)) (by positivity)
    exact (Finset.sum_le_sum (fun J (_ : J∈T) => Finset.le_sup' (s:=Finset.univ) (fun t => (K J v t)^2)
      (Finset.mem_univ t))).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun J _ _ => hWpos J v))
  have hh := integral_mono_of_nonneg (μ:=gaussianSample d m) (g:=fun v => 2*(c:ℝ)*∑J∈S,W J v)
    (.of_forall fun v => mul_nonneg (sq_nonneg (c:ℝ)) ((sq_nonneg _).trans
      (Finset.le_sup' (fun t => (glueRootKernel f a P 0 v i j t)^2) (Finset.mem_univ r))))
    ((integrable_finsetSum S (fun J _ => hWi J)).const_mul _) (.of_forall hpoint)
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _ (fun J _ => hWi J)] at hh
  have hsum := Finset.sum_le_sum hWE
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  have hsc'' : (S.card:ℝ)≤4*(R:ℝ)*c := by exact_mod_cast hsc'
  apply le_of_mul_le_mul_left (a:=(c:ℝ)^2) _ (sq_pos_of_pos hc')
  calc _ ≤ _ := hh
       _ ≤ (2*(c:ℝ))*((4*(R:ℝ)*c)*E) := mul_le_mul_of_nonneg_left
          (hsum.trans (mul_le_mul_of_nonneg_right hsc'' hepos)) (by positivity)
       _ = _ := by ring


/-- The maximum of the original root weights in an entire one-row cost band.
The row mask may include any fixed collection of clean columns. -/
theorem calibrated_root_kernel_band_max {ε δ : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hδ : 0<δ) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (R : ℕ) (a : f.support → f.support → ℝ) (Q : PairRecord f d (m d) → Prop)
        (i j : Fin d) (r : Fin (m d)),1≤ R → R≤ m d → i≠j →
        (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → rowInvariant Q →
        (∀ z,Q z → glueOverlap z ∧ rowRepeats z.2.2=1 ∧
          z.1.val.cost+z.2.1.val.cost≤ R ∧ R≤2*(z.1.val.cost+z.2.1.val.cost)) →
        (∫v,Finset.univ.sup' ⟨r,Finset.mem_univ _⟩ (fun s => (glueRootKernel f a Q 0 v i j s)^2)
          ∂gaussianSample d (m d)) ≤ C*(d:ℝ)^δ/((m d:ℝ)*(R:ℝ)) := by
  obtain ⟨C,hC,hmax⟩ := calibrated_clean_row_block_max_one_cost_energy hε hu hs fam hδ
  refine ⟨128*C,by positivity,?_⟩
  filter_upwards [hmax] with d hd f R a Q i j r hR hm hij ha hq hP
  let a' := rowBandAmplitude a (m d) (glueRowBlockSize (m d) R) R
  have ha' (t u) : (a' t u)^2≤(f t.val*f u.val)^2 := (rowBandAmplitude_le ..).trans (ha t u)
  have hRpos : 0<(R:ℝ) := by exact_mod_cast hR
  have hT : 0<(R:ℝ)/4 := div_pos hRpos (by norm_num)
  have hh := row_band_max_transfer f a Q R hR hm (fun z hz => ⟨(hP z hz).2.1,(hP z hz).2.2.1⟩) i j r
    (C*(d:ℝ)^δ/(1*(m d:ℝ)*((R:ℝ)/4)^2)) (fun J s hsJ _ => by
      simpa only [pow_zero] using hd ((R:ℝ)/4) a' Q i j J s hsJ hT hij ha' hq (fun z hz => by
        have hc : (R:ℝ) ≤ 2*((z.1.val.cost:ℝ)+z.2.1.val.cost) := by exact_mod_cast (hP z hz).2.2.2
        exact ⟨(hP z hz).1,(hP z hz).2.1.ge,by
          have hL := le_max_left (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)
          have hU := le_max_right (z.1.val.cost:ℝ) (z.2.1.val.cost:ℝ)
          linarith only [hL,hU,hc]⟩))
  apply hh.trans_eq
  have hR' : 0<(R:ℝ) := by exact_mod_cast hR
  have hm' : 0<(m d:ℝ) := by exact_mod_cast hR.trans hm
  field_simp
  ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_row_structure_average` -/

section

/-! # Two exact block averages control the original operator second moment

One Cauchy–Schwarz inequality for each counting identity transfers a uniform
second-moment estimate from a doubly cleaned block to the full signed matrix.
-/

open MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
variable {d m : ℕ}

theorem glueSector_norm_sq_integrable (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (n : Fin 3) :
    Integrable (fun v => ‖glueSector f a P n v‖^2) (gaussianSample d m) := by
  let M := glueSector f a P n
  have hM : Measurable M := Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (glueSector_poly f a P n i j).continuous.measurable
  have hi : Integrable (fun v => frobInner (M v) (M v)) (gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((glueSector_poly f a P n i j).pow 2).integrable
  apply hi.mono' ((hM.norm.pow_const 2).aestronglyMeasurable)
  exact .of_forall fun v => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖M v‖)] using ShortTrees.opNorm_sq_le_frobInner (M v)

private theorem reconstruction_integral {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (hS : S.Nonempty) (X : Ω → Mat d) (A : ι → Ω → Mat d) (c B : ℕ) (E : ℝ)
    (hrec : ∀v,∑i∈S,A i v=(c:ℝ) • X v) (hloss : S.card≤ B*c)
    (hi : ∀i,i∈S → Integrable (fun v => ‖A i v‖^2) μ)
    (hE : ∀i,i∈S → (∫v,‖A i v‖^2 ∂μ)≤ E) :
    (∫v,‖X v‖^2 ∂μ)≤(B:ℝ)^2*E := by
  have hc : 0<(c:ℝ) := by
    have hs := Finset.card_pos.mpr hS
    exact_mod_cast (show 0< c by by_contra! hn;rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hloss;omega)
  have hE0 : 0≤ E := by
    obtain ⟨i,hi⟩ := hS
    exact (integral_nonneg fun _ => sq_nonneg _).trans (hE i hi)
  have hm (v) : (c:ℝ)^2*‖X v‖^2 ≤ (S.card:ℝ)*∑i∈S,‖A i v‖^2 := by
    have hn := norm_sum_le S (fun i => A i v)
    rw [hrec,norm_smul,Real.norm_natCast] at hn
    rw [←mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hn 2).trans (sq_sum_le_card_mul_sum_sq ..)
  have hb := integral_mono_of_nonneg (.of_forall fun v => (show 0≤(c:ℝ)^2*‖X v‖^2 by positivity))
    ((integrable_finsetSum _ hi).const_mul (S.card:ℝ)) (.of_forall hm)
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _ hi] at hb
  have hsum := Finset.sum_le_sum (fun i (hi : i∈S) => hE i hi)
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  apply le_of_mul_le_mul_left (a:=(c:ℝ)^2) _ (sq_pos_of_pos hc)
  calc _ ≤ (S.card:ℝ)*((S.card:ℝ)*E) := hb.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
       _ = (S.card:ℝ)^2*E := by ring
       _ ≤ (((B*c:ℕ):ℝ))^2*E := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hloss) 2) hE0
       _ = _ := by push_cast;ring

/-- An estimate on every fixed pair of clean blocks bounds the original
matrix at any fixed cost and any positive number of shared rows. -/
theorem glue_full_mean_square_of_double_blocks (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R g : ℕ)
    (hP : ∀z,P z → glueOverlap z ∧ rowRepeats z.2.2=g ∧ z.1.val.cost+z.2.1.val.cost=R)
    (hR : 1≤ R) (hg : 1≤ g) (hfitD : 2*R≤ d) (hfitM : R≤ m) (E : ℝ)
    (hE : ∀ (I : Finset (Fin d)) (J : Finset (Fin m)),I.card=glueBlockSize d R → J.card=glueRowBlockSize m R →
      (∫v,‖cleanGlueBlockField f a (fun z => P z ∧ cleanGlueRows J z) I v‖^2 ∂gaussianSample d m)≤ E) :
    (∫v,‖glueSector f a P 0 v‖^2 ∂gaussianSample d m)≤(128*(R:ℝ)^3)^2*E := by
  let p := glueBlockSize d R
  let k := glueRowBlockSize m R
  let S := (Finset.univ : Finset (Fin d)).powersetCard p
  let Jset := (Finset.univ : Finset (Fin m)).powersetCard k
  have hp : 2≤ p := Nat.le_add_left 2 _
  have hk : 1≤ k := Nat.le_add_left 1 _
  have hpd : p≤ d := by
    change (d-2)/(4*R)+2≤ d
    have := Nat.div_le_self (d-2) (4*R)
    omega
  have hkm : k≤ m := by
    change (m-1)/(2*R)+1≤ m
    have := Nat.div_le_self (m-1) (2*R)
    omega
  have hs : S.card=d.choose p := by simp [S]
  have hj : Jset.card=m.choose k := by simp [Jset]
  have hjm (J) (h : J∈Jset) : J.card=k := (Finset.mem_powersetCard.mp h).2
  let A := fun (J : Finset (Fin m)) v => glueSector f a (fun z => P z ∧ cleanGlueRows J z) 0 v
  have hA (J) (hJ : J∈Jset) : (∫v,‖A J v‖^2 ∂gaussianSample d m)≤((32*R^2:ℕ):ℝ)^2*E := by
    let Q := fun z => P z ∧ cleanGlueRows J z
    apply reconstruction_integral (gaussianSample d m) S (Finset.card_pos.mp (hs ▸ Nat.choose_pos hpd))
      (A J) (cleanGlueBlockField f a Q) ((d-2*R).choose (p-2)) (32*R^2) E
    · exact clean_glue_block_reconstruction f a Q R (fun z h => ⟨(hP z h.1).1,(hP z h.1).2.2⟩) p hp
    · exact hs ▸ clean_glue_sampling_loss d R hR hfitD
    · intro I _
      simp_rw [clean_block_eq_sector]
      exact glueSector_norm_sq_integrable ..
    · exact fun I hI => hE I J (Finset.mem_powersetCard.mp hI).2 (hjm J hJ)
  have H := reconstruction_integral (gaussianSample d m) Jset (Finset.card_pos.mp (hj ▸ Nat.choose_pos hkm))
    (glueSector f a P 0) A ((m-(R-g)).choose (k-1)) (4*R) (((32*R^2:ℕ):ℝ)^2*E)
    (clean_row_blocks_sum f a P R g k (fun z h => (hP z h).2) hk 0)
    (hj ▸ clean_row_sampling_loss m R g hR hg hfitM) (fun J _ => glueSector_norm_sq_integrable ..) hA
  exact H.trans_eq (by push_cast;ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end
