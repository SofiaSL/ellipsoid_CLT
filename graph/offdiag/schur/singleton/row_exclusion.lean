import graph.offdiag.gram.ordered.gap_mp_series
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import graph.offdiag.schur.multi_walk_clean_chart
import graph.offdiag.schur.copy_slot_fibers

/-!
# Row exclusion

This module collects the following parts, each in its own section:

- `forest_kernel`: The exact signed binomial singleton transform composed with the complete leading-tree convolution is the whole MP gap series. Every length is summed before any absolute value is taken.
- `row_exclusion`: Every actual Schur singleton physical row lies strictly after the output position in a free Gram walk. Source injections exclude old source rows; the genuine mixed-sector output slots exclude output r
-/

/-! ## `forest_kernel` -/

section

/-! The exact signed binomial singleton transform composed with the
complete leading-tree convolution is the whole MP gap series. Every
length is summed before any absolute value is taken. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem singletonForest_power_coeff_zero (M : PowerSeries ℝ) (γ : ℝ)
    (k r : ℕ) (hkr : k < r) :
    PowerSeries.coeff k ((PowerSeries.C γ*PowerSeries.X*M)^r)=0 := by
  have he : (PowerSeries.C γ*PowerSeries.X*M)^r=
      PowerSeries.X^r*(PowerSeries.C γ*M)^r := by rw [←mul_pow];congr 1;ring
  rw [he,PowerSeries.coeff_X_pow_mul',ite_eq_right (by omega)]

private theorem singletonForest_subst_coeff (M F : PowerSeries ℝ) (γ : ℝ)
    (k L : ℕ) (hk : k ≤ L) :
    PowerSeries.coeff k (F.subst (PowerSeries.C γ*PowerSeries.X*M))=
      ∑ r ∈ Finset.range (L+1),PowerSeries.coeff r F*
        PowerSeries.coeff k ((PowerSeries.C γ*PowerSeries.X*M)^r) := by
  have hA : PowerSeries.constantCoeff (PowerSeries.C γ*PowerSeries.X*M)=0 := by simp
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hA)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro r hr
  by_contra hnot
  have hkr : k < r := by
    have hh : ¬r < L+1 := fun hh=>hnot (Finset.mem_range.mpr hh)
    omega
  apply hr
  change PowerSeries.coeff r F*PowerSeries.coeff k ((PowerSeries.C γ*PowerSeries.X*M)^r)=0
  rw [singletonForest_power_coeff_zero M γ k r hkr,mul_zero]

private theorem singletonForest_mul_subst_coeff (M B F : PowerSeries ℝ) (γ : ℝ) (k : ℕ) :
    PowerSeries.coeff k (B*F.subst (PowerSeries.C γ*PowerSeries.X*M))=
      ∑ r ∈ Finset.range (k+1),PowerSeries.coeff r F*
        PowerSeries.coeff k (B*(PowerSeries.C γ*PowerSeries.X*M)^r) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _=∑ j ∈ Finset.range (k+1),∑ r ∈ Finset.range (k+1),
        PowerSeries.coeff r F*(PowerSeries.coeff j B*
          PowerSeries.coeff (k-j) ((PowerSeries.C γ*PowerSeries.X*M)^r)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [singletonForest_subst_coeff M F γ (k-j) k (Nat.sub_le k j),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _=∑ r ∈ Finset.range (k+1),∑ j ∈ Finset.range (k+1),
        PowerSeries.coeff r F*(PowerSeries.coeff j B*
          PowerSeries.coeff (k-j) ((PowerSeries.C γ*PowerSeries.X*M)^r)) := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]

theorem singletonForest_gap_power_identity (d m n : ℕ) :
    (gramIndependentGapWeightSeries d m)^(n+1)=
      (gramLocalTreeWeightSeries d m)^(n+1)*
        (PowerSeries.mk (fun r=>(Nat.choose (n+r) n : ℝ))).subst
          (PowerSeries.C (2*(m : ℝ)*(d : ℝ)⁻¹^2)*PowerSeries.X*gramLocalTreeWeightSeries d m) := by
  let M:=gramLocalTreeWeightSeries d m
  let L:=gramOrderedUnitWeightSeries d m
  let γ:=2*(m : ℝ)*(d : ℝ)⁻¹^2
  let A:=PowerSeries.C γ*PowerSeries.X*M
  have hA : PowerSeries.constantCoeff A=0 := by simp [A]
  let E:=PowerSeries.substAlgHom (R:=ℝ) (S:=ℝ) (PowerSeries.HasSubst.of_constantCoeff_zero' hA)
  have hEL : E (PowerSeries.mk 1)=L := by
    have he:=congrArg E (PowerSeries.mk_one_mul_one_sub_eq_one ℝ)
    rw [map_mul,map_sub,map_one,PowerSeries.substAlgHom_X] at he
    have hL : L*(1-A)=1 := gramOrderedUnitWeightSeries_inverse d m
    calc
      E (PowerSeries.mk 1)=E (PowerSeries.mk 1)*((1-A)*L) := by rw [mul_comm (1-A),hL,mul_one]
      _=L := by rw [←mul_assoc,he,one_mul]
  have hpow : E (PowerSeries.mk (fun r=>(Nat.choose (n+r) n : ℝ)))=L^(n+1) := by
    rw [←PowerSeries.mk_one_pow_eq_mk_choose_add ℝ n,map_pow,hEL]
  have hsub : (PowerSeries.mk (fun r=>(Nat.choose (n+r) n : ℝ))).subst A=L^(n+1) := by
    simpa only [E,PowerSeries.coe_substAlgHom] using hpow
  change (gramIndependentGapWeightSeries d m)^(n+1)=M^(n+1)*
    (PowerSeries.mk (fun r=>(Nat.choose (n+r) n : ℝ))).subst A
  rw [hsub,gramIndependentGapWeightSeries_eq_mul,mul_pow]
  ring

/-- Exact finite convolution: leading forests and all singleton tokens
form one complete independent gap. No lengthwise absolute sum occurs. -/
theorem singletonForest_gap_power_coeff (d m n k : ℕ) :
    PowerSeries.coeff k ((gramIndependentGapWeightSeries d m)^(n+1))=
      ∑ r ∈ Finset.range (k+1),(Nat.choose (n+r) n : ℝ)*
        (2*(m : ℝ)*(d : ℝ)⁻¹^2)^r*
          PowerSeries.coeff (k-r) ((gramLocalTreeWeightSeries d m)^(n+r+1)) := by
  rw [singletonForest_gap_power_identity,
    singletonForest_mul_subst_coeff]
  apply Finset.sum_congr rfl
  intro r hr
  rw [PowerSeries.coeff_mk]
  have hrk : r ≤ k := by have hh:=Finset.mem_range.mp hr;omega
  let M:=gramLocalTreeWeightSeries d m
  let γ:=2*(m : ℝ)*(d : ℝ)⁻¹^2
  have he : M^(n+1)*(PowerSeries.C γ*PowerSeries.X*M)^r=
      PowerSeries.C (γ^r)*(PowerSeries.X^r*M^(n+r+1)) := by
    rw [mul_pow,mul_pow,show (PowerSeries.C γ)^r=PowerSeries.C (γ^r) from (map_pow PowerSeries.C γ r).symm]
    rw [show n+r+1=(n+1)+r by omega,pow_add]
    ring
  change _*PowerSeries.coeff k (M^(n+1)*(PowerSeries.C γ*PowerSeries.X*M)^r)=_
  rw [he,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',ite_eq_left hrk]
  ring

 theorem singletonForest_gap_power_coeff_eq_finite_MP_tail {d m : ℕ}
    (hd : 1 < d) (hm : 0 < m) (n k : ℕ) :
    PowerSeries.coeff k ((gramIndependentGapWeightSeries d m)^(n+1))=
      (gramFiniteFeatureScale d)^k*
        PowerSeries.coeff k ((MPInverse.mpRecurrenceTailSeries
          (FiniteNoncrossing.ncMPMoment (gramFiniteFeatureAspect d m)))^(n+1)) := by
  rw [gramIndependentGapWeightSeries_eq_finite_MP_tail hd hm,←map_pow,PowerSeries.coeff_rescale]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `row_exclusion` -/

section

/-! Every actual Schur singleton physical row lies strictly after the
output position in a free Gram walk. Source injections exclude old source
rows; the genuine mixed-sector output slots exclude output rows, including
inactive scalar sectors and empty walks. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

section Actual
variable {d m : ℕ} (τ : I → FramedShape) (l : I → ℕ)
  (S : ∀ b,Fin (τ b).squares ↪ Fin m) (C : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
  (A : ∀ b,Fin (l b+1) → Fin m) (D : ∀ b,Fin (l b) → Fin d×Fin d)
  (x : VerticalDiagonalMixedRootWick.Assignment I d) (W : SchurSourceProductPairing τ l S C A D x)
  (hshape : ∀ b,ProperHorizontalShape (τ b)) (hD : ∀ b e,(D b e).1≠(D b e).2)
include S C A D x W hshape hD

 theorem mixed_output_row_has_other_generated (b : I) :
    ∃ r : Row τ l,r≠Sum.inr ⟨b,0⟩ ∧
      (rowSetoid τ l (fun b => (x b).1) W.val).r r (Sum.inr ⟨b,0⟩):=by
  by_cases hb : (x b).1=0
  · obtain ⟨u,hu⟩:=output_root_has_cross_row_mate τ l S C A D x W hD b hb
    refine ⟨factorRow τ l (W.val.val (rootCircleSlot τ l (fun b => (x b).1) b u)).1,hu,?_⟩
    exact rowSetoid_mate τ l (fun b => (x b).1) W.val (rootCircleSlot τ l (fun b => (x b).1) b u)
  · let s:=fun b => (x b).1
    let z:=mixedOutputNeighborSlot τ l s b 0
    let T:=mixedAngularMatching τ l s hshape
    have hz : factorRow τ l z.1=Sum.inr ⟨b,0⟩:=outputNeighborFactor_row τ l b 0
    have hcard : Nat.card {v : GlobalSlots (sectorDegree τ l s) //factorRow τ l v.1=factorRow τ l z.1}=2:=by
      change Nat.card (RowSlots τ l s (factorRow τ l z.1))=2
      rw [hz]
      exact inactiveOutputRowSlots_card τ l s b hb
    have hp : factorRow τ l (W.val.val z).1≠Sum.inr ⟨b,0⟩:=by
      intro hr
      rcases twoSlotRow_eq_entry_or_angle T (fun v => factorRow τ l v.1)
          (mixedAngularMatching_row τ l s hshape) z (W.val.val z) hcard (hr.trans hz.symm) with he|he
      · exact W.val.property.2 z (congrArg Sigma.fst he)
      · exact mixedAngular_no_common_mate τ l S C A D x W hshape hD z he
    refine ⟨factorRow τ l (W.val.val z).1,hp,?_⟩
    change (rowSetoid τ l s W.val).r (factorRow τ l (W.val.val z).1) (Sum.inr ⟨b,0⟩)
    have he : (rowSetoid τ l s W.val).r (factorRow τ l (W.val.val z).1) (factorRow τ l z.1):=
      rowSetoid_mate τ l s W.val z
    exact Eq.mp (congrArg (fun a : Row τ l =>
      (rowSetoid τ l s W.val).r (factorRow τ l (W.val.val z).1) a) hz) he

 theorem mixed_source_row_has_other_generated (b : I) (q : Fin (τ b).squares) :
    ∃ r : Row τ l,r≠Sum.inl ⟨b,q⟩ ∧
      (rowSetoid τ l (fun b => (x b).1) W.val).r r (Sum.inl ⟨b,q⟩):=by
  let a:=sourceParentSlotsEquiv (hshape b) q 0
  let z:=sourceRawSlot τ l (fun b => (x b).1) b q a.val
  exact ⟨factorRow τ l (W.val.val z).1,
    source_slot_mate_row_ne τ l S C A D x W b q a.val,
    rowSetoid_mate τ l (fun b => (x b).1) W.val z⟩

 theorem noSingletonPhysicalRows_of_no_later_singletons
    (hfree : ∀ b (q : Fin (l b)),¬∀ r : Row τ l,
      (rowSetoid τ l (fun b => (x b).1) W.val).r r (Sum.inr ⟨b,q.succ⟩) → r=Sum.inr ⟨b,q.succ⟩) :
    NoSingletonPhysicalRows τ l (fun b => (x b).1) W.val:=by
  intro r
  cases r with
  | inl r=>exact mixed_source_row_has_other_generated τ l S C A D x W hshape hD r.1 r.2
  | inr r=>
    rcases r with ⟨b,q⟩
    induction q using Fin.cases with
    | zero=>exact mixed_output_row_has_other_generated τ l S C A D x W hshape hD b
    | succ q=>
      have h:=hfree b q
      push Not at h
      obtain ⟨r,hr,hne⟩:=h
      exact ⟨r,hne,hr⟩

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
