import graph.offdiag.schur.source.centered
import graph.offdiag.schur.tracefree_lift_energy
import graph.horizontal.initial_collision_decomposition
import graph.offdiag.schur.source.paired_root_component_cancellation
import graph.offdiag.schur.angular_pair_slack_charge
import graph.finite.partition.opened_kernel
import graph.centered.hermite_copy_moments

/-!
# Energy component adapter

This module collects the following parts, each in its own section:

- `combination_energy_moment`
- `combination_mean_moment`
- `energy_component_adapter`
-/

/-! ## `combination_energy_moment` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Combination
open GramRankOne InitialWrapHermite NonrootSourceSurrogate ProperRecursion
variable {d m : ℕ}

abbrev SourcePair (H : FramedCombination) := H.support×H.support

noncomputable def pairCoefficient (H : FramedCombination) (t : SourcePair H) : ℝ :=
  H t.1.val*H t.2.val

noncomputable def pairEnergy (H : FramedCombination) (p : Polynomial ℝ)
    (t : SourcePair H) (v : Fin m  →  Fin d  →  ℝ) : ℝ :=
  sourceVector v t.1.val p ⬝ᵥ sourceVector v t.2.val p

/-- This is the source vector used by the actual Schur surrogate, with
exactly the original H, rather than a new coefficient decomposition. -/
noncomputable def combinationVector (H : FramedCombination) (p : Polynomial ℝ)
    (v : Fin m  →  Fin d  →  ℝ) : Fin d  →  ℝ :=
  sourceCoordinates v (aeval (offdiagGram v) p) (evaluateFramed v H)

noncomputable def combinationEnergy (H : FramedCombination) (p : Polynomial ℝ)
    (v : Fin m  →  Fin d  →  ℝ) : ℝ :=
  combinationVector H p v ⬝ᵥ combinationVector H p v

private theorem energyCombination80_evaluate_sum (H : FramedCombination)
    (v : Fin m  →  Fin d  →  ℝ) :
    evaluateFramed v H=∑τ : H.support,H τ.val • τ.val.toShape.matrix v := by
  simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum]
  symm
  simpa only [Finset.univ_eq_attach] using H.support.sum_attach
    (fun τ=>H τ • τ.toShape.matrix v)

theorem combinationVector_eq_original_source_sum (H : FramedCombination)
    (p : Polynomial ℝ) (v : Fin m  →  Fin d  →  ℝ) :
    combinationVector H p v=∑τ : H.support,H τ.val • sourceVector v τ.val p := by
  unfold combinationVector
  rw [energyCombination80_evaluate_sum,map_sum]
  simp only [map_smul,sourceCoordinates_apply,sourceVector]

theorem combinationEnergy_eq_original_pair_sum (H : FramedCombination)
    (p : Polynomial ℝ) (v : Fin m  →  Fin d  →  ℝ) :
    combinationEnergy H p v=∑t : SourcePair H,pairCoefficient H t*pairEnergy H p t v := by
  unfold combinationEnergy
  simp only [combinationVector_eq_original_source_sum]
  simp only [sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    SourcePair,pairCoefficient,pairEnergy,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [dotProduct_comm (sourceVector v σ.val p)]
  ring

theorem pairEnergy_isPolyFn (H : FramedCombination) (p : Polynomial ℝ)
    (t : SourcePair H) (hd : d  ≠  0) :
    IsPolyFn (pairEnergy (d:=d) (m:=m) H p t) := by
  change IsPolyFn (fun v : Fin m → Fin d → ℝ =>
    sourceVector v t.1.val p ⬝ᵥ sourceVector v t.2.val p)
  have h := sourceEnergyBlocks_product_isPolyFn (d:=d) (m:=m) hd
    (fun i : Copy (Fin 1)=>if i.2=0 then t.1.val else t.2.val) (fun _=>p)
  simpa only [Fin.prod_univ_one,sourceEnergyBlock,ite_true,ite_false,
    show (1 : Fin 2)  ≠  0 by decide,pairEnergy] using h

/-- Centering commutes with the literal finite original pair sum. -/
theorem centered_combinationEnergy_eq_pair_sum (H : FramedCombination)
    (p : Polynomial ℝ) (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ) :
    combinationEnergy H p v-
        ∫w : Fin m  →  Fin d  →  ℝ,combinationEnergy H p w ∂gaussianSample d m=
      ∑t : SourcePair H,pairCoefficient H t*
        (pairEnergy H p t v-∫w : Fin m  →  Fin d  →  ℝ,pairEnergy H p t w ∂gaussianSample d m) := by
  have hi (t : SourcePair H) : Integrable
      (fun w : Fin m  →  Fin d  →  ℝ=>pairCoefficient H t*pairEnergy H p t w)
        (gaussianSample d m) := ((pairEnergy_isPolyFn H p t hd).smul _).integrable
  simp_rw [combinationEnergy_eq_original_pair_sum]
  rw [integral_finsetSum Finset.univ (fun t _=>hi t)]
  simp_rw [integral_const_mul]
  simp only [mul_sub,Finset.sum_sub_distrib]

private theorem energyCombination80_centered_pair_poly (H : FramedCombination)
    (p : Polynomial ℝ) (hd : d  ≠  0) (t : SourcePair H) :
    IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ=>pairEnergy H p t v-
      ∫w : Fin m  →  Fin d  →  ℝ,pairEnergy H p t w ∂gaussianSample d m) := by
  simpa only [sub_eq_add_neg] using (pairEnergy_isPolyFn H p t hd).add
    (IsPolyFn.const (-(∫w : Fin m  →  Fin d  →  ℝ,pairEnergy H p t w ∂gaussianSample d m)))

/-- Exact centered k-th energy moment, with 2k ORIGINAL source
coefficients. No absolute value, independence or query averaging is used. -/
theorem integral_centered_combinationEnergy_pow_eq_original_pairs
    (H : FramedCombination) (p : Polynomial ℝ) (hd : d  ≠  0) (k : ℕ) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      (combinationEnergy H p v-
        ∫w : Fin m  →  Fin d  →  ℝ,combinationEnergy H p w ∂gaussianSample d m)^k
      ∂gaussianSample d m)=
      ∑word : Fin k  →  SourcePair H,(∏b : Fin k,pairCoefficient H (word b))*
        ∫v : Fin m  →  Fin d  →  ℝ,∏b : Fin k,
          (pairEnergy H p (word b) v-
            ∫w : Fin m  →  Fin d  →  ℝ,pairEnergy H p (word b) w ∂gaussianSample d m)
          ∂gaussianSample d m := by
  have he (v : Fin m  →  Fin d  →  ℝ) :
      (combinationEnergy H p v-
        ∫w : Fin m  →  Fin d  →  ℝ,combinationEnergy H p w ∂gaussianSample d m)^k=
      ∑word : Fin k  →  SourcePair H,(∏b : Fin k,pairCoefficient H (word b))*
        ∏b : Fin k,(pairEnergy H p (word b) v-
          ∫w : Fin m  →  Fin d  →  ℝ,pairEnergy H p (word b) w ∂gaussianSample d m) := by
    rw [centered_combinationEnergy_eq_pair_sum H p hd]
    calc
      _=∏_b : Fin k,∑t : SourcePair H,pairCoefficient H t*
          (pairEnergy H p t v-
            ∫w : Fin m  →  Fin d  →  ℝ,pairEnergy H p t w ∂gaussianSample d m) := by simp
      _=_ := by rw [Fintype.prod_sum];simp only [Finset.prod_mul_distrib]
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro word hword
    exact ((IsPolyFn.prod Finset.univ (fun b _=>
      energyCombination80_centered_pair_poly H p hd (word b))).smul _).integrable

/-- The whole mixed coefficient cost is the original L1 budget to the
power 2k. For the fourth central energy moment it is exactly power eight. -/
theorem sum_abs_original_pair_word_coefficients (H : FramedCombination) (k : ℕ) :
    (∑word : Fin k  →  SourcePair H,∏b : Fin k,|pairCoefficient H (word b)|)=
      (finiteCoefficientL1 H)^(2*k) := by
  have hL : (∑τ : H.support,|H τ.val|)=finiteCoefficientL1 H := by
    simpa only [finiteCoefficientL1,Finsupp.sum,Finset.univ_eq_attach] using
      H.support.sum_attach (fun τ=>|H τ|)
  have hpair : (∑t : SourcePair H,|pairCoefficient H t|)=(finiteCoefficientL1 H)^2 := by
    calc
      _=(∑τ : H.support,|H τ.val|)*(∑σ : H.support,|H σ.val|) := by
        simp only [SourcePair,pairCoefficient,abs_mul,Fintype.sum_prod_type]
        rw [Finset.sum_mul_sum]
      _=_ := by rw [hL];ring
  calc
    _=∏_b : Fin k,∑t : SourcePair H,|pairCoefficient H t| :=
      (Fintype.prod_sum (fun (_b : Fin k) (t : SourcePair H)=>|pairCoefficient H t|)).symm
    _=((finiteCoefficientL1 H)^2)^k := by simp only [hpair,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    _=_ := (pow_mul _ 2 k).symm

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Combination

end

/-! ## `combination_mean_moment` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Combination
open ProperRecursion
variable {d m : ℕ}

/-- The actual uncentered energy mean, with the original two source
coefficients. This identity does not use a centered one-block moment. -/
theorem integral_combinationEnergy_eq_original_pairs
    (H : FramedCombination) (p : Polynomial ℝ) (hd : d  ≠  0) :
    (∫ v : Fin m  →  Fin d  →  ℝ, combinationEnergy H p v ∂gaussianSample d m) =
      ∑ t : SourcePair H, pairCoefficient H t*
        ∫ v : Fin m  →  Fin d  →  ℝ, pairEnergy H p t v ∂gaussianSample d m := by
  simp_rw [combinationEnergy_eq_original_pair_sum]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [integral_const_mul]
  · intro t ht
    exact ((pairEnergy_isPolyFn H p t hd).smul _).integrable

/-- The original pair coefficients cost exactly the square of the
original finite L1 budget. No child-source decomposition is introduced. -/
theorem sum_abs_original_pair_coefficients (H : FramedCombination) :
    (∑ t : SourcePair H, |pairCoefficient H t|) = (finiteCoefficientL1 H)^2 := by
  have hL : (∑ τ : H.support, |H τ.val|) = finiteCoefficientL1 H := by
    simpa only [finiteCoefficientL1,Finsupp.sum,Finset.univ_eq_attach] using
      H.support.sum_attach (fun τ => |H τ|)
  calc
    _ = (∑ τ : H.support, |H τ.val|)*(∑ σ : H.support, |H σ.val|) := by
      simp only [SourcePair,pairCoefficient,abs_mul,Fintype.sum_prod_type]
      rw [Finset.sum_mul_sum]
    _ = _ := by rw [hL]; ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Combination

end

/-! ## `energy_component_adapter` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Components
open InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
variable {J : Type} [Fintype J]

noncomputable local instance energyComponents80QuotientFintype {V : Type*} [Finite V]
    (S : Setoid V) : Fintype (Quotient S) := Fintype.ofFinite _

section Actual
variable (τ : Copy J → FramedShape) (l : Copy J → ℕ)
  (hshape : ∀i,ProperHorizontalShape (τ i))
  (P : RawPairing τ l (fun _=>0))

noncomputable abbrev RootVertex := rootConstraintComponents τ l (fun _=>0) P

noncomputable def rootVertex (i : Copy J) : RootVertex τ l P :=
  ⟨rootConstraintClass τ l (fun _=>0) P i,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

noncomputable def rootToWhole (K : RootVertex τ l P) : WholeNetworkComponents τ l hshape P :=
  wholeNetworkRootComponent τ l hshape P K

noncomputable def wholeRootSetoid : Setoid (RootVertex τ l P) :=
  Setoid.ker (rootToWhole τ l hshape P)

inductive EnergyQueryStep (τ : Copy J → FramedShape) (l : Copy J → ℕ)
    (P : RawPairing τ l (fun _=>0)) : RootVertex τ l P → RootVertex τ l P → Prop
  | pair (b : J) : EnergyQueryStep τ l P (rootVertex τ l P (b,0)) (rootVertex τ l P (b,1))

def querySetoid : Setoid (RootVertex τ l P) := Relation.EqvGen.setoid (EnergyQueryStep τ l P)
noncomputable def fullEnergySetoid : Setoid (RootVertex τ l P) :=
  wholeRootSetoid τ l hshape P ⊔ querySetoid τ l P

noncomputable def queryComponentCount : ℕ := Nat.card (Quotient (querySetoid τ l P))
noncomputable def wholeComponentCount : ℕ := Nat.card (WholeNetworkComponents τ l hshape P)
noncomputable def fullEnergyComponentCount : ℕ := Nat.card (Quotient (fullEnergySetoid τ l hshape P))

noncomputable def joinRoot (i : Copy J) : Quotient (fullEnergySetoid τ l hshape P) :=
  Quotient.mk _ (rootVertex τ l P i)

theorem joinRoot_pair (b : J) (u : Fin 2) :
    joinRoot τ l hshape P (b,u)=joinRoot τ l hshape P (b,0) := by
  fin_cases u
  · rfl
  · apply Eq.symm
    have hle : querySetoid τ l P ≤ fullEnergySetoid τ l hshape P := le_sup_right
    exact Quotient.sound (hle
      (Relation.EqvGen.rel _ _ (EnergyQueryStep.pair b)))

theorem joinRoot_eq_of_whole {i j : Copy J}
    (h : wholeNetworkCopyRoot τ l hshape P i=wholeNetworkCopyRoot τ l hshape P j) :
    joinRoot τ l hshape P i=joinRoot τ l hshape P j := by
  apply Quotient.sound
  apply (show wholeRootSetoid τ l hshape P ≤ fullEnergySetoid τ l hshape P from le_sup_left)
  change wholeNetworkColorClass τ l hshape P (rootConstraintClass τ l (fun _=>0) P i)=
    wholeNetworkColorClass τ l hshape P (rootConstraintClass τ l (fun _=>0) P j)
  exact (wholeNetworkCopyRoot_eq_rootColor τ l hshape P i).symm.trans
    (h.trans (wholeNetworkCopyRoot_eq_rootColor τ l hshape P j))

/-- Both source copies of an energy block have the SAME image only after
adding their literal projector-query edge. No coordinate equality is asserted. -/
noncomputable def blockJoin (b : J) : Quotient (fullEnergySetoid τ l hshape P) :=
  joinRoot τ l hshape P (b,0)

inductive EnergyBlockStep (τ : Copy J → FramedShape) (l : Copy J → ℕ)
    (P : RawPairing τ l (fun _=>0)) : J → J → Prop
  | mate (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
      EnergyBlockStep τ l P (factorCopy τ l (P.val z).1).1 (factorCopy τ l z.1).1

def blockSetoid : Setoid J := Relation.EqvGen.setoid (EnergyBlockStep τ l P)

theorem blockJoin_mate (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    blockJoin τ l hshape P (factorCopy τ l (P.val z).1).1=
      blockJoin τ l hshape P (factorCopy τ l z.1).1 := by
  have hm := joinRoot_eq_of_whole τ l hshape P
    (wholeNetworkCopyRoot_mate τ l hshape P z)
  exact (joinRoot_pair τ l hshape P _ _).symm.trans
    (hm.trans (joinRoot_pair τ l hshape P _ _))

theorem blockSetoid_le_join_ker : blockSetoid τ l P  ≤  Setoid.ker (blockJoin τ l hshape P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>exact blockJoin_mate τ l hshape P z

noncomputable def blockComponentToFullEnergy :
    Quotient (blockSetoid τ l P) → Quotient (fullEnergySetoid τ l hshape P) :=
  Quotient.lift (blockJoin τ l hshape P) (fun _ _ h=>blockSetoid_le_join_ker τ l hshape P h)

theorem blockComponentToFullEnergy_surjective :
    Function.Surjective (blockComponentToFullEnergy τ l hshape P) := by
  intro C
  obtain ⟨K,rfl⟩ := Quotient.exists_rep C
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp K.property
  have hK : rootVertex τ l P i=K := Subtype.ext he
  refine ⟨Quotient.mk (blockSetoid τ l P) i.1,?_⟩
  change joinRoot τ l hshape P (i.1,0)=Quotient.mk (fullEnergySetoid τ l hshape P) K
  exact (joinRoot_pair τ l hshape P i.1 i.2).symm.trans
    (congrArg (Quotient.mk (fullEnergySetoid τ l hshape P)) hK)

abbrev BlockFiber (K : Quotient (blockSetoid τ l P)) :=
  {b : J //Quotient.mk (blockSetoid τ l P) b=K}

/-- This is EXACTLY the original slot block map used by centered Hermite
copy moments, with both constituent source copies grouped by Prod.fst. -/
def slotBlock (z : GlobalSlots (sectorDegree τ l (fun _=>0))) : J :=
  (factorCopy τ l z.1).1

theorem actual_block_survivor_crosses
    (hP : Wick.isolatedCopies (slotBlock τ l) P=∅) (b : J) :
    ∃z : GlobalSlots (sectorDegree τ l (fun _=>0)),
      slotBlock τ l z=b ∧ slotBlock τ l (P.val z) ≠ b :=
  Wick.centered_hermite_survivor_crosses (fun f : Factor τ l=>(factorCopy τ l f).1) P hP b

/-- A surviving BLOCK component contains two distinct ORIGINAL blocks.
This conclusion concerns blockSetoid, not the coordinate query graph. -/
theorem blockFiber_card_ge_two
    (hP : Wick.isolatedCopies (slotBlock τ l) P=∅)
    (K : Quotient (blockSetoid τ l P)) : 2 ≤ Nat.card (BlockFiber τ l P K) := by
  obtain ⟨b,rfl⟩ := Quotient.exists_rep K
  obtain ⟨z,hz,hne⟩ := actual_block_survivor_crosses τ l P hP b
  have hm : Quotient.mk (blockSetoid τ l P) (slotBlock τ l (P.val z))=
      Quotient.mk (blockSetoid τ l P) b := by
    have hh : (blockSetoid τ l P).r (slotBlock τ l (P.val z)) (slotBlock τ l z) :=
      Relation.EqvGen.rel _ _ (EnergyBlockStep.mate z)
    exact (Quotient.sound hh).trans (congrArg (Quotient.mk (blockSetoid τ l P)) hz)
  let x : BlockFiber τ l P (Quotient.mk (blockSetoid τ l P) b) := ⟨b,rfl⟩
  let y : BlockFiber τ l P (Quotient.mk (blockSetoid τ l P) b) := ⟨slotBlock τ l (P.val z),hm⟩
  have hxy : x ≠ y := by
    intro h
    exact hne (congrArg Subtype.val h).symm
  have hc := Fintype.one_lt_card_iff.mpr ⟨x,y,hxy⟩
  rw [←Nat.card_eq_fintype_card] at hc
  omega

theorem twice_blockComponentCount_le_blocks
    (hP : Wick.isolatedCopies (slotBlock τ l) P=∅) :
    2*Nat.card (Quotient (blockSetoid τ l P)) ≤ Fintype.card J := by
  have hs : (∑K : Quotient (blockSetoid τ l P),Nat.card (BlockFiber τ l P K))=Nat.card J := by
    rw [←Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (blockSetoid τ l P)))
  calc
    _=∑_K : Quotient (blockSetoid τ l P),2 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ←Nat.card_eq_fintype_card,Nat.cast_id,Nat.mul_comm]
    _ ≤ ∑K : Quotient (blockSetoid τ l P),Nat.card (BlockFiber τ l P K) :=
      Finset.sum_le_sum (fun K _=>blockFiber_card_ge_two τ l P hP K)
    _=Fintype.card J := by rw [hs,Nat.card_eq_fintype_card]

/-- Actual no-isolated-BLOCK Wick survival gives the desired augmented
component count. It does not assume c ≤ k/2 for coordinate query components. -/
theorem twice_fullEnergyComponentCount_le_blocks
    (hP : Wick.isolatedCopies (slotBlock τ l) P=∅) :
    2*fullEnergyComponentCount τ l hshape P ≤ Fintype.card J := by
  have hm : fullEnergyComponentCount τ l hshape P ≤ Nat.card (Quotient (blockSetoid τ l P)) :=
    Nat.card_le_card_of_surjective _ (blockComponentToFullEnergy_surjective τ l hshape P)
  exact (Nat.mul_le_mul_left 2 hm).trans (twice_blockComponentCount_le_blocks τ l P hP)

private def quotientBotEquiv (V : Type*) : Quotient (⊥ : Setoid V)≃V where
  toFun := Quotient.lift id (fun _ _ h=>h)
  invFun := Quotient.mk _
  left_inv := by intro x;induction x using Quotient.inductionOn with | _ v=>rfl
  right_inv := fun _=>rfl

/-- The exact marginal partition inequality: coarsening the genuine root
components to whole-network components costs at most g-G extra query
components. No source-copy connectivity shortcut appears. -/
theorem query_add_whole_le_root_add_fullEnergy :
    queryComponentCount τ l P+wholeComponentCount τ l hshape P ≤ 
      (rootConstraintComponents τ l (fun _=>0) P).card+fullEnergyComponentCount τ l hshape P := by
  have h := FinitePartitionLoss.quotient_join_loss_le_of_base_le
    (⊥ : Setoid (RootVertex τ l P)) (wholeRootSetoid τ l hshape P) (querySetoid τ l P) bot_le
  have hb : Nat.card (Quotient (⊥ : Setoid (RootVertex τ l P)))=
      (rootConstraintComponents τ l (fun _=>0) P).card := by
    rw [Nat.card_congr (quotientBotEquiv (RootVertex τ l P)),
      Nat.card_eq_fintype_card,Fintype.card_coe]
  have hW : Nat.card (Quotient (wholeRootSetoid τ l hshape P))=wholeComponentCount τ l hshape P :=
    Nat.card_congr (Setoid.quotientKerEquivOfSurjective (rootToWhole τ l hshape P)
      (wholeNetworkRootComponent_surjective τ l hshape P))
  simp only [bot_sup_eq] at h
  rw [hb,hW] at h
  change (wholeComponentCount τ l hshape P : ℤ)-
      (fullEnergyComponentCount τ l hshape P : ℤ) ≤ 
    ((rootConstraintComponents τ l (fun _=>0) P).card : ℤ)-(queryComponentCount τ l P : ℤ) at h
  have hi : (queryComponentCount τ l P : ℤ)+(wholeComponentCount τ l hshape P : ℤ) ≤ 
      ((rootConstraintComponents τ l (fun _=>0) P).card : ℤ)+
        (fullEnergyComponentCount τ l hshape P : ℤ) := by omega
  exact_mod_cast hi

/-- Preserve the true whole-network count in the already checked source
Euler charge. The numerical witness is the actual proper palette at P. -/
theorem generatedDeficit_ge_copies_add_root_sub_twice_whole {d m : ℕ}
    (X : SameRawLabels τ l (fun _=>0) P d m) :
    (Fintype.card (Copy J) : ℤ)+((rootConstraintComponents τ l (fun _=>0) P).card : ℤ)+1+
        (sourceAngularPairSlack τ l hshape P : ℤ)-2*(wholeComponentCount τ l hshape P : ℤ) ≤ 
      generatedComponentDeficit τ l (fun _=>0) P := by
  have hc := schurSourceTopology_core_charge_add_pair_slack τ l X.sourceRows X.sourceCircles
    X.walkRows X.gramCircles X.rootCircle X.pairing hshape X.gram_distinct
  simp only [SameRawLabels.pairing_raw] at hc
  have hw := wholeNetwork_vertex_edge_bound_by_occupiedCopies τ l hshape P
  have hG : Nat.card (Quotient (schurOccupiedCopySetoid τ l hshape P))=
      wholeComponentCount τ l hshape P := Nat.card_congr (schurOccupiedCopyComponentEquiv τ l hshape P)
  rw [hG] at hw
  have hr := schurPhysicalRow_card τ l
  unfold generatedComponentDeficit
  omega

include hshape in
/-- The exact topological tradeoff, conditional only on the two explicit
support facts that the actual paired-palette cancellation and own-layer
construction supply. No gain or count is supplied as a hypothesis. -/
private theorem twice_queryComponentCount_le_blocks_add_ownSurplus {d m : ℕ}
    (X : SameRawLabels τ l (fun _=>0) P d m)
    (hP : Wick.isolatedCopies (slotBlock τ l) P=∅)
    (hg : (rootConstraintComponents τ l (fun _=>0) P).card ≤ Fintype.card J)
    (u : ℕ) (hu : generatedComponentDeficit τ l (fun _=>0) P=(Fintype.card J : ℤ)+1+u) :
    2*queryComponentCount τ l P ≤ Fintype.card J+u := by
  have he := generatedDeficit_ge_copies_add_root_sub_twice_whole τ l hshape P X
  have hj := query_add_whole_le_root_add_fullEnergy τ l hshape P
  have hd := twice_fullEnergyComponentCount_le_blocks τ l hshape P hP
  have hcopy : Fintype.card (Copy J)=2*Fintype.card J := by
    simp only [Copy,Fintype.card_prod,Fintype.card_fin]
    omega
  rw [hcopy,hu] at he
  have ht : (0 : ℤ) ≤ sourceAngularPairSlack τ l hshape P := by exact_mod_cast Nat.zero_le _
  omega

include hshape in
/-- A genuinely nonzero complete paired palette supplies its OWN proper
numerical witness and the root-component support; neither is an oracle. -/
theorem twice_queryComponentCount_le_blocks_add_surplus_of_paired_mass_ne_zero
    {d m : ℕ} (hd : d ≠ 0) (hn : pairedRootMass τ l P d m ≠ 0)
    (hP : Wick.isolatedCopies (slotBlock τ l) P=∅)
    (u : ℕ) (hu : generatedComponentDeficit τ l (fun _=>0) P=(Fintype.card J : ℤ)+1+u) :
    2*queryComponentCount τ l P ≤ Fintype.card J+u := by
  have hnum : Nonempty (GeneratedLabels τ l (fun _=>0) P d m) := by
    by_contra hX
    let : IsEmpty (GeneratedLabels τ l (fun _=>0) P d m) := not_nonempty_iff.mp hX
    have hz : pairedRootMass τ l P d m=0 := by
      simp only [pairedRootMass,Finset.univ_eq_empty,Finset.sum_empty,zero_mul]
    exact hn hz
  obtain ⟨Y⟩ := hnum
  let X : SameRawLabels τ l (fun _=>0) P d m := sameRawGeneratedLabelsEquiv.symm Y
  have hg := rootConstraintComponents_card_le_energyBlocks_of_paired_mass_ne_zero hd τ l P hn
  exact twice_queryComponentCount_le_blocks_add_ownSurplus τ l hshape P X hP hg u hu

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Components

end
