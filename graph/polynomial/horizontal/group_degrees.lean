import graph.polynomial.horizontal.chain
import graph.polynomial.horizontal.fourier_contraction

/-!
# Group degrees

This module collects the following parts, each in its own section:

- `labeled_groups`: Injective regrouping of physical horizontal sector labelings
- `placed_degree`: Additivity of the physical Fourier degree along an injectively labeled tail
- `group_degrees`: Degrees of the assembled horizontal sector groups
-/

/-! ## `labeled_groups` -/

section

/-! # Injective regrouping of physical horizontal sector labelings

Every original trace labeling in a recovered sector restricts to a labeled
source word and a labeled complete tail in each copy. Keeping those local
labelings and words suffices to recover the original chronological input. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative BipartiteShape FramedShape ProperRecursion HorizontalPins HorizontalChainMoments
  _root_.EllipsoidFitting.Graph.HorizontalJoin ActualMixedCollision

section Fixed
variable {c n d m : ℕ} {ts : Fin (c*(n+2)) → DerivationTree} {centered flip : Fin c → Bool}
abbrev RecoveredSectorLabel (ts : Fin (c*(n+2)) → DerivationTree) (centered flip : Fin c → Bool)
    (d m : ℕ) := {l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m //
      recoveredPatternSector ts centered flip l.pattern}

private noncomputable abbrev U (l : RecoveredSectorLabel ts centered flip d m) (i : Fin c) :=
  nativeLabels ts (horizontalSourceShape ts flip) (horizontalTailShapes ts flip) flip
    (recoveredFactorIso ts flip) i ((uniformBlockLabelEquiv _) l.val.originalFactorLabels i)

private theorem U_compatible (l : RecoveredSectorLabel ts centered flip d m) (i : Fin c) :
    SourceTailCompatible (horizontalTailShapes ts flip i)
      ((sourceTailOriginalLabelEquiv _ _).symm (U l i)) := by
  have h := (nativeLabels_sector_iff ts (horizontalSourceShape ts flip) (horizontalTailShapes ts flip)
    flip (recoveredFactorIso ts flip) i (centered i) l.val).mpr (l.property i)
  by_contra hc
  simp only [originalHeadSector,dite_eq_right hc] at h

/-- The actual native source/chain labeling after removing the chronological
orientation and descending the complete tail kernel. -/
noncomputable def recoveredGroupPair (l : RecoveredSectorLabel ts centered flip d m) (i : Fin c) :
    PairLabeling (horizontalSourceShape ts flip i) (chain (List.ofFn (horizontalTailShapes ts flip i))) d m :=
  (sourceTailLabelingEquiv _ _).symm ⟨(sourceTailOriginalLabelEquiv _ _).symm (U l i),U_compatible l i⟩

theorem recoveredGroupPair_original (l : RecoveredSectorLabel ts centered flip d m) (i : Fin c) :
    (recoveredGroupPair l i).originalFactorLabels =
      nativeLabels ts (horizontalSourceShape ts flip) (horizontalTailShapes ts flip) flip
        (recoveredFactorIso ts flip) i ((uniformBlockLabelEquiv _) l.val.originalFactorLabels i) := by
  change (sourceTailOriginalLabelEquiv _ _)
    ((sourceTailLabelingEquiv _ _) ((sourceTailLabelingEquiv _ _).symm ⟨_,_⟩)).val = _
  rw [Equiv.apply_symm_apply]
  exact (sourceTailOriginalLabelEquiv _ _).apply_symm_apply _

theorem recoveredGroupPair_injective :
    Function.Injective (fun l : RecoveredSectorLabel ts centered flip d m => recoveredGroupPair l) := by
  intro l r he
  have hall : l.val.originalFactorLabels = r.val.originalFactorLabels := by
    apply (uniformBlockLabelEquiv _).injective
    funext i
    have h := congrArg (fun x => PairLabeling.originalFactorLabels (τ:=horizontalTailShapes ts flip i) x) (congrFun he i)
    rw [recoveredGroupPair_original,recoveredGroupPair_original] at h
    exact (originalLabelsAlongIso (recoveredFactorIso ts flip i)).injective
      ((orientedLabelEquiv _ (flip i)).symm.injective h)
  apply Subtype.ext
  apply TraceOccurrenceLabeling.ext
  · funext z
    exact congrArg (fun L : OriginalFactorLabels (CorePhysical.Shapes ts) d m => (L z.1).1 z.2) hall
  · funext z
    exact congrArg (fun L : OriginalFactorLabels (CorePhysical.Shapes ts) d m => (L z.1).2 z.2) hall

end Fixed

/-- A word and a single injective labeling of its assembled shape. -/
abbrev HorizontalLabeledWord (f : DerivationTree →₀ ℝ) (j d m : ℕ) :=
  Σ w : Fin j → f.support, (wordShape w).Labeling d m

abbrev HorizontalLabeledSector (f : DerivationTree →₀ ℝ) {c n : ℕ} (centered flip : Fin c → Bool)
    (d m : ℕ) :=
  Σ w : Fin (c*(n+2)) → f.support, RecoveredSectorLabel (fun a => (w a).val) centered flip d m

section Grouped
variable {c n d m : ℕ} {f : DerivationTree →₀ ℝ} {centered flip : Fin c → Bool}

/-- The complete original ordered word with its trace labels maps into c
independent pairs of source/chain labeled words. -/
noncomputable def labeledSectorGroups (z : HorizontalLabeledSector (n:=n) f centered flip d m) (i : Fin c) :
    HorizontalLabeledWord f 1 d m × HorizontalLabeledWord f (n+1) d m :=
  let L := recoveredGroupPair z.2 i
  (⟨fun _ => unflattenOriented flip z.1 i 0,L.leftSquare,L.leftCircle⟩,
   ⟨fun j => unflattenOriented flip z.1 i j.succ,L.rightSquare,L.rightCircle⟩)

theorem labeledSectorGroups_injective :
    Function.Injective (labeledSectorGroups (n:=n) (f:=f) (centered:=centered) (flip:=flip) (d:=d) (m:=m)) := by
  rintro ⟨w,l⟩ ⟨v,s⟩ he
  have hw : w=v := by
    apply (orientedWordEquiv flip).symm.injective
    funext i j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact congrArg (fun x => x.1.1 0) (congrFun he i)
    · exact congrArg (fun x => x.2.1 j) (congrFun he i)
  subst v
  suffices hl : l=s by subst s; rfl
  apply recoveredGroupPair_injective
  funext i
  let L := recoveredGroupPair l i
  let R := recoveredGroupPair s i
  have hx : (⟨(fun _ : Fin 1 => unflattenOriented flip w i 0),L.leftSquare,L.leftCircle⟩ :
      HorizontalLabeledWord f 1 d m) =
      ⟨(fun _ => unflattenOriented flip w i 0),R.leftSquare,R.leftCircle⟩ := congrArg Prod.fst (congrFun he i)
  have hy : (⟨(fun j : Fin (n+1) => unflattenOriented flip w i j.succ),L.rightSquare,L.rightCircle⟩ :
      HorizontalLabeledWord f (n+1) d m) =
      ⟨(fun j => unflattenOriented flip w i j.succ),R.rightSquare,R.rightCircle⟩ := congrArg Prod.snd (congrFun he i)
  have hs := eq_of_heq (Sigma.mk.inj hx).2
  have ht := eq_of_heq (Sigma.mk.inj hy).2
  exact PairLabeling.ext (congrArg Prod.fst hs) (congrArg Prod.fst ht) (congrArg Prod.snd hs) (congrArg Prod.snd ht)

/-- Placed Fourier table of the independent labeled word. -/
noncomputable def labeledWordTable {j : ℕ} (hj : 0< j) (z : HorizontalLabeledWord f j d m) : FourierIndex d m :=
  (wordShape z.1).placedIndex (TerminalChain.word_fourier_geometry hj z.1).1 z.2.1 z.2.2

/-- Actual absolute word coefficient. -/
noncomputable def labeledWordCoefficient {j : ℕ} (z : HorizontalLabeledWord f j d m) :=
  ∏ a, |f (z.1 a).val|

/-- The fixed-table slice of one independent word/labeling sum is exactly
the positive group kernel, including the local square root of the Fourier weight. -/
theorem labeledWord_kernel {j : ℕ} (hj : 0< j) (F : FourierIndex d m) :
    (∑ z : HorizontalLabeledWord f j d m,
      if labeledWordTable hj z=F then labeledWordCoefficient z * Real.sqrt (fourierWeight F) else 0) =
      groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1)
        (fun w : Fin j → f.support => ∏ l, |f (w l).val|) F := by
  let h (w : Fin j → f.support) : ∀ x y, (wordShape w).index x y ≤ 2 := (TerminalChain.word_fourier_geometry hj w).1
  let v := fun w : Fin j → f.support => ∏ l, |f (w l).val|
  let X := fun (w : Fin j → f.support) (L : (wordShape w).Labeling d m) =>
    (wordShape w).placedIndex (h w) L.1 L.2
  have hp (w : Fin j → f.support) :
      (∑ i : Fin d, ∑ k : Fin d, (wordShape w).matrixFourier (h w) i k F) =
        ∑ L : (wordShape w).Labeling d m, if X w L=F then (1:ℝ) else 0 := by
    simp only [matrixFourier_coeff,matchingLabelings,Finset.card_filter,Nat.cast_sum]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro L _
    simp [ite_and,X]
  have hsum :
      (∑ i : Fin d, ∑ k : Fin d, ∑ w, v w * (wordShape w).matrixFourier (h w) i k F) =
      ∑ w, ∑ L : (wordShape w).Labeling d m, if X w L=F then v w else 0 := by
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp_rw [← Finset.mul_sum]
    rw [hp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro L _
    split_ifs <;> simp
  change _ = (∑ i, ∑ k, ∑ w, v w * (wordShape w).matrixFourier (h w) i k F) * _
  rw [hsum,Fintype.sum_sigma,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro L _
  change (if X w L = F then v w * _ else 0) = _
  split_ifs <;> simp

/-- The product of the original absolute tree coefficients is exactly the
product of the coefficients of its native source and full tail groups. -/
theorem labeledSectorGroups_coefficient (z : HorizontalLabeledSector (n:=n) f centered flip d m) :
    (∏ a, |f (z.1 a).val|) = ∏ i, labeledWordCoefficient (labeledSectorGroups z i).1 *
      labeledWordCoefficient (labeledSectorGroups z i).2 := by
  let v := fun a : f.support => |f a.val|
  have h := prod_flattenOriented flip (unflattenOriented flip z.1) v
  have he := (orientedWordEquiv flip).apply_symm_apply z.1
  change flattenOriented flip (unflattenOriented flip z.1) = z.1 at he
  rw [he] at h
  refine h.trans (Finset.prod_congr rfl (fun i _ => ?_))
  rw [Fin.prod_univ_succ]
  change _ = (∏ _a : Fin 1, v (unflattenOriented flip z.1 i 0)) *
    ∏ a : Fin (n+1), v (unflattenOriented flip z.1 i a.succ)
  simp

noncomputable def labeledWordCell {j : ℕ} (hj : 0< j) (F : FourierIndex d m)
    (z : HorizontalLabeledWord f j d m) : ℝ :=
  if labeledWordTable hj z=F then labeledWordCoefficient z * Real.sqrt (fourierWeight F) else 0

noncomputable abbrev horizontalWordKernel (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 0< j)
    (F : FourierIndex d m) : ℝ :=
  groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1)
    (fun w : Fin j → f.support => ∏ l, |f (w l).val|) F

noncomputable def labeledPairCell (A B : FourierIndex d m)
    (z : HorizontalLabeledWord f 1 d m × HorizontalLabeledWord f (n+1) d m) : ℝ :=
  labeledWordCell (by decide) A z.1 * labeledWordCell (Nat.zero_lt_succ n) B z.2

private theorem labeledPairCell_nonneg (A B : FourierIndex d m)
    (z : HorizontalLabeledWord f 1 d m × HorizontalLabeledWord f (n+1) d m) :
    0 ≤ labeledPairCell A B z := by
  unfold labeledPairCell labeledWordCell labeledWordCoefficient
  split_ifs <;> positivity

private theorem labeledPairCell_sum (A B : FourierIndex d m) :
    (∑ z : HorizontalLabeledWord f 1 d m × HorizontalLabeledWord f (n+1) d m, labeledPairCell A B z) =
      horizontalWordKernel f (by decide : 0<1) A * horizontalWordKernel f (Nat.zero_lt_succ n) B := by
  rw [Fintype.sum_prod_type]
  dsimp only [labeledPairCell]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]
  exact congrArg₂ (·*·) (labeledWord_kernel (f:=f) (by decide : 0<1) A)
    (labeledWord_kernel (f:=f) (Nat.zero_lt_succ n) B)

/-- Independence of local words gives the eight-kernel bound for any
summand dominated by the fixed-table weight at an actual sector labeling. -/
theorem recoveredSector_table_mass_le (A B : Fin c → FourierIndex d m)
    (wt : HorizontalLabeledSector (n:=n) f centered flip d m → ℝ)
    (hw : ∀ z, wt z ≤ ∏ i, labeledPairCell (A i) (B i) (labeledSectorGroups z i)) :
    (∑ z, wt z) ≤ ∏ i, horizontalWordKernel f (by decide : 0<1) (A i) *
      horizontalWordKernel f (Nat.zero_lt_succ n) (B i) := by
  let El := HorizontalLabeledWord f 1 d m × HorizontalLabeledWord f (n+1) d m
  let F := fun (i : Fin c) (z : El) => labeledPairCell (A i) (B i) z
  let pack := labeledSectorGroups (n:=n) (f:=f) (centered:=centered) (flip:=flip) (d:=d) (m:=m)
  have hinj : Function.Injective pack := labeledSectorGroups_injective
  calc
    _ ≤ ∑ v : Fin c → El, ∏ i, F i (v i) := Finset.sum_le_sum_of_injOn pack
      hinj.injOn (Finset.subset_univ _) (fun z _ => hw z)
      (fun v _ _ => Finset.prod_nonneg (fun i _ => labeledPairCell_nonneg (A i) (B i) (v i)))
    _ = ∏ i, ∑ z, F i z := (Fintype.prod_sum F).symm
    _ = _ := Finset.prod_congr rfl (fun i _ => labeledPairCell_sum (A i) (B i))

/-- Physical Fourier array in each source or full tail of the recovered input. -/
noncomputable def recoveredSectorTables (z : HorizontalLabeledSector (n:=n) f centered flip d m)
    (g : Fin c × Bool) : FourierIndex d m :=
  if g.2 then labeledWordTable (by decide) (labeledSectorGroups z g.1).1
  else labeledWordTable (Nat.zero_lt_succ n) (labeledSectorGroups z g.1).2

/-- Weight of the physical original word with the half-Hermite factor for
each prescribed table. Its sum over that exact fiber is dominated by one
independent word kernel per group. -/
theorem recoveredSector_exact_table_mass_le (F : Fin c × Bool → FourierIndex d m) :
    (∑ z : HorizontalLabeledSector (n:=n) f centered flip d m, if recoveredSectorTables z=F then
      (∏ a, |f (z.1 a).val|) * ∏ u, Real.sqrt (fourierWeight (F u)) else 0) ≤
      ∏ i : Fin c, horizontalWordKernel f (by decide : 0<1) (F (i,true)) *
        horizontalWordKernel f (Nat.zero_lt_succ n) (F (i,false)) := by
  apply recoveredSector_table_mass_le (fun i => F (i,true)) (fun i => F (i,false))
  intro z
  by_cases hz : recoveredSectorTables z=F
  · rw [ite_eq_left hz,labeledSectorGroups_coefficient,Fintype.prod_prod_type]
    have hT (i : Fin c) : labeledWordTable (by decide) (labeledSectorGroups z i).1=F (i,true) := congrFun hz (i,true)
    have hB (i : Fin c) : labeledWordTable (Nat.zero_lt_succ n) (labeledSectorGroups z i).2=F (i,false) := congrFun hz (i,false)
    rw [← Finset.prod_mul_distrib]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_bool]
    simp only [labeledPairCell,labeledWordCell,hT,hB,ite_true]
    ring
  · rw [ite_eq_right hz]
    exact Finset.prod_nonneg (fun i _ => labeledPairCell_nonneg _ _ _)

end Grouped
end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `placed_degree` -/

section

/-! # Additivity of the physical Fourier degree along an injectively labeled tail -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative BipartiteShape FramedShape HorizontalChainMoments HorizontalChainGeometry HorizontalChainLabelsExact
  _root_.EllipsoidFitting.Graph.HorizontalJoin ActualMixedCollision

/-- Number of original Fourier slots of a labeled graph at one physical coordinate. -/
noncomputable def cellDegree {d m : ℕ} (τ : BipartiteShape) (L : τ.Labeling d m) (z : Fin m × Fin d) :=
  ∑ a : Fin τ.squares, ∑ b : Fin τ.circles, if (L.1 a,L.2 b)=z then τ.index a b else 0

theorem cellDegree_eq_placed {d m : ℕ} (τ : BipartiteShape) (ht : ∀ a b, τ.index a b≤2)
    (L : τ.Labeling d m) (z : Fin m × Fin d) :
    cellDegree τ L z = (τ.placedIndex ht L.1 L.2 z.1 z.2).val := by
  obtain ⟨r,c⟩ := z
  by_cases hr : r ∈ Set.range L.1
  · obtain ⟨a,rfl⟩ := hr
    by_cases hc : c ∈ Set.range L.2
    · obtain ⟨b,rfl⟩ := hc
      simp [cellDegree,Prod.mk.injEq,L.1.injective.eq_iff,L.2.injective.eq_iff,ite_and]
    · rw [τ.placedIndex_eq_zero_of_not_mem_circleRange ht _ _ _ hc]
      apply Finset.sum_eq_zero
      intro u _
      apply Finset.sum_eq_zero
      intro v _
      exact ite_eq_right (fun he => hc ⟨v,congrArg Prod.snd he⟩)
  · rw [τ.placedIndex_eq_zero_of_not_mem_squareRange ht _ _ hr _]
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    exact ite_eq_right (fun he => hr ⟨u,congrArg Prod.fst he⟩)

private theorem cellDegree_iso {d m : ℕ} {τ σ : BipartiteShape} (e : Iso τ σ)
    (L : σ.Labeling d m) (z : Fin m × Fin d) :
    cellDegree τ (graphLabelsAlongIso e d m L) z = cellDegree σ L z := by
  apply Fintype.sum_equiv e.square
  intro a
  apply Fintype.sum_equiv e.circle
  intro b
  rw [e.edge]
  rfl

private theorem cellDegree_oriented {k d m : ℕ} (τ : Fin k → BipartiteShape) (b : Bool)
    (L : OriginalFactorLabels (orientedShapes τ b) d m) (j : Fin k) (z : Fin m × Fin d) :
    cellDegree (τ j) (((orientedLabelEquiv τ b).symm L) j) z =
      cellDegree (orientedShapes τ b (if b then j.rev else j)) (L (if b then j.rev else j)) z := by
  obtain ⟨l,rfl⟩ := (orientedLabelEquiv τ b).surjective L
  rw [Equiv.symm_apply_apply]
  cases b
  · rfl
  · change cellDegree (τ j) (l j) z = cellDegree (τ j.rev.rev).transpose (l j.rev.rev) z
    rw [Fin.rev_rev]
    rfl

/-- The actual native label transport, including reversal and the graph
isomorphism, preserves every physical Fourier cell. -/
theorem nativeLabels_cellDegree {c n d m : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (flip : Fin c → Bool) (i : Fin c) (U : OriginalFactorLabels (blockShapes ts i) d m)
    (j : Fin (n+2)) (z : Fin m × Fin d) :
    let τ := headOriginalShapes (horizontalSourceShape ts flip i) (horizontalTailShapes ts flip i)
    let k := if flip i then j.rev else j
    cellDegree (τ j) (nativeLabels ts (horizontalSourceShape ts flip) (horizontalTailShapes ts flip)
      flip (recoveredFactorIso ts flip) i U j) z = cellDegree (blockShapes ts i k) (U k) z := by
  apply (cellDegree_oriented _ _ _ _ _).trans
  exact cellDegree_iso (recoveredFactorIso ts flip i _) _ _

private theorem actualRowComplete {n : ℕ} (ts : Fin (n+1) → DerivationTree) (i : Fin (n+1)) :
    (actualEmbedding _ (fun j => Cactus.encode (ts j)) i).RowSurjective := by
  let τ := fun j => Cactus.encode (ts j)
  let σ := chain (List.ofFn τ)
  let e := actualEmbedding _ τ i
  have hr : σ.DegreeFourRows := chain_degreeFourRows _ (by
    intro u hu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    exact Cactus.encode_degreeFourRows _)
  intro a b hb
  by_contra hmiss
  have hn : b ∉ Finset.univ.map e.circle := by
    intro hx
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hx
    exact hmiss ⟨x,hx⟩
  have hsub := Finset.sum_le_sum_of_subset (s:=insert b (Finset.univ.map e.circle))
    (t:=Finset.univ) (f:=fun q => σ.toShape.index (e.square a) q) (Finset.subset_univ _)
  rw [Finset.sum_insert hn,Finset.sum_map] at hsub
  have hsrc : (∑ q,σ.toShape.index (e.square a) (e.circle q)) = 4 := by
    calc
      _ = ∑ q, (τ i).toShape.index a q := Finset.sum_congr rfl (fun q _ => e.edge a q)
      _ = 4 := Cactus.encode_row_sum _ a
  have hdst : (∑ q, σ.toShape.index (e.square a) q) = 4 := hr _ (e.square a).isLt
  change σ.toShape.index (e.square a) b ≠ 0 at hb
  omega

/-- At every fixed physical coordinate, the degree of the full labeled
chain is the sum of the physical degrees of the original labeled factors. -/
theorem cellDegree_chain {n d m : ℕ} (ts : Fin (n+1) → DerivationTree)
    (L : (chain (List.ofFn fun j => Cactus.encode (ts j))).toShape.Labeling d m)
    (z : Fin m × Fin d) :
    let τ := fun j => Cactus.encode (ts j)
    cellDegree (chain (List.ofFn τ)).toShape L z =
      ∑ j, cellDegree (τ j).toShape ((restrictChainLabels τ L) j) z := by
  let τ := fun j => Cactus.encode (ts j)
  let σ := chain (List.ofFn τ)
  let G (a : Fin σ.squares) (b : Fin σ.toShape.circles) :=
    if (L.1 a,L.2 b)=z then σ.toShape.index a b else 0
  let eqR := Equiv.ofBijective (squarePlacement n τ) ⟨horizontalChainSquarePlacement_injective _,squarePlacement_surjective _ _⟩
  calc
    _ = ∑ a : SquareOccurrence (fun j => (τ j).toShape), ∑ b, G (squarePlacement n τ a) b :=
      (Fintype.sum_equiv eqR _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      let e := actualEmbedding _ τ i
      symm
      apply Fintype.sum_of_injective e.circle e.circle.injective
      · intro b hb
        have hzero : σ.toShape.index (e.square a) b=0 := by
          by_contra ne
          exact hb ((actualRowComplete ts i) a b ne)
        change (if _ then σ.toShape.index (e.square a) b else 0) = 0
        split_ifs <;> first | exact hzero | rfl
      · intro b
        change (if (L.1 (e.square a),L.2 (e.circle b))=z then (τ i).toShape.index a b else 0) =
          (if _ then σ.toShape.index (e.square a) (e.circle b) else 0)
        rw [e.edge]
        rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `group_degrees` -/

section

/-! # Degrees of the assembled horizontal sector groups -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion BipartiteShape FramedShape HorizontalPins HorizontalChainMoments
  _root_.EllipsoidFitting.Graph.HorizontalJoin ActualMixedCollision

private theorem reindex_group {c n : ℕ} (flip : Fin c → Bool) (v : Fin (c*(n+2)) → ℕ)
    (i : Fin c) (b : Bool) :
    (∑ k, if horizontalChainGroup flip k=(i,b) then v k else 0) =
      if b then unflattenOriented flip v i 0 else ∑ j : Fin (n+1), unflattenOriented flip v i j.succ := by
  let G (k : Fin (c*(n+2))) := if horizontalChainGroup flip k=(i,b) then v k else 0
  calc
    _ = ∑ ij : Fin c × Fin (n+2), G (finProdFinEquiv ij) :=
      (Fintype.sum_equiv finProdFinEquiv _ G (fun _ => rfl)).symm
    _ = ∑ j : Fin (n+2), G (finProdFinEquiv (i,if flip i then j.rev else j)) := by
      rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
      · cases hf : flip i
        · rfl
        · exact (Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)).symm
      · intro k _ hk
        apply Finset.sum_eq_zero
        intro j _
        simp only [G,horizontalChainGroup,Equiv.symm_apply_apply,Prod.mk.injEq,hk,false_and,ite_false]
      · simp
    _ = _ := by
      have he (j : Fin (n+2)) :
          horizontalChainGroup flip (finProdFinEquiv (i,if flip i then j.rev else j)) = (i,decide (j=0)) := by
        simp only [horizontalChainGroup,Equiv.symm_apply_apply]
        cases flip i <;> simp
      simp only [G,he,Prod.mk.injEq,true_and]
      rw [Fin.sum_univ_succ]
      cases b <;> simp [unflattenOriented]

variable {c n d m : ℕ} {f : DerivationTree →₀ ℝ} {centered flip : Fin c → Bool}

private theorem labeledWordTable_degree {j : ℕ} (hj : 0< j) (z : HorizontalLabeledWord f j d m)
    (x : Fin m × Fin d) :
    (labeledWordTable hj z x.1 x.2).val = cellDegree (wordShape z.1) z.2 x :=
  (cellDegree_eq_placed (wordShape z.1) (TerminalChain.word_fourier_geometry hj z.1).1 z.2 x).symm

/-- In original chronological labels, a group's physical Fourier table is the
sum of the degrees of exactly its contributing source or tail factors. -/
theorem recoveredSectorTables_factor_sum (z : HorizontalLabeledSector (n:=n) f centered flip d m)
    (u : Fin c × Bool) (x : Fin m × Fin d) :
    (recoveredSectorTables z u x.1 x.2).val = ∑ a,
      if horizontalChainGroup flip a=u then
        cellDegree (CorePhysical.Shapes (fun a => (z.1 a).val) a) (z.2.val.originalFactorLabels a) x else 0 := by
  obtain ⟨i,b⟩ := u
  let ts := fun a => (z.1 a).val
  let τ := headOriginalShapes (horizontalSourceShape ts flip i) (horizontalTailShapes ts flip i)
  let L := recoveredGroupPair z.2 i
  let D := fun a => cellDegree (CorePhysical.Shapes ts a) (z.2.val.originalFactorLabels a) x
  have hD (j : Fin (n+2)) : cellDegree (τ j) (L.originalFactorLabels j) x = unflattenOriented flip D i j := by
    rw [show L.originalFactorLabels = _ from recoveredGroupPair_original z.2 i]
    exact nativeLabels_cellDegree ts flip i ((uniformBlockLabelEquiv _) z.2.val.originalFactorLabels i) j x
  change _ = ∑ a, if horizontalChainGroup flip a=(i,b) then D a else 0
  rw [reindex_group]
  cases b
  · simp only [recoveredSectorTables,Bool.false_eq_true,ite_false]
    refine (labeledWordTable_degree (Nat.zero_lt_succ n) (labeledSectorGroups z i).2 x).trans ?_
    exact (cellDegree_chain (recoveredTail ts flip i) (L.rightSquare,L.rightCircle) x).trans
      (Finset.sum_congr rfl (fun j _ => hD j.succ))
  · simp only [recoveredSectorTables,ite_true]
    exact (labeledWordTable_degree (by decide : 0<1) (labeledSectorGroups z i).1 x).trans (hD 0)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
