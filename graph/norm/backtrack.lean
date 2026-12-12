import graph.weighted.offdiag_measurement_response
import graph.horizontal.space_support
import graph.trace.overlap
import graph.labeling_isomorphism

/-!
# Backtrack

This module collects the following parts, each in its own section:

- `backtrack_levels`: The exact variance-normalized norm-sector correction
- `backtrack_invariance`: Collected signed coefficients and uniform norm-sector depletion
-/

/-! ## `backtrack_levels` -/

section

/-!
# The exact variance-normalized norm-sector correction

The matched source/first-piece pair is summed before any absolute-value
bound. Its coefficient is the class-weighted extension ratio. Thus the
previous recurrence level cancels exactly with its leading covariance mass.
The terminal correction also has its actual even trace moment bound.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open Quantitative ProperRecursion BipartiteShape FramedShape OriginalEstimatesProof

private theorem sum_subtype {A B : Type*} [AddCommMonoid B] (S : Finset A) (F : A → B) :
    (∑ t : S, F t.val)=∑ t ∈ S, F t := by
  classical
  simpa only [Finset.univ_eq_attach] using S.sum_attach F

theorem normTailCoefficient_supported (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (ν : FramedShape) (d m : ℕ) :
    normTailCoefficient γ f ν d m =
      ∑ t : f.support, ∑ u : f.support, f t.val*f u.val*Cactus.leadingCovariance γ t.val u.val*
        backtrackExtensionRatio (Cactus.encode u.val) ν d m := by
  unfold normTailCoefficient weightedCovariance
  symm
  rw [sum_subtype f.support (fun t => ∑ u : f.support,
    f t*f u.val*Cactus.leadingCovariance γ t u.val*
      backtrackExtensionRatio (Cactus.encode u.val) ν d m)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [sum_subtype f.support (fun u => f t*f u*Cactus.leadingCovariance γ t u*
    backtrackExtensionRatio (Cactus.encode u) ν d m)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [classBacktrackRatio_mk]

theorem normTerminalCoefficient_supported (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (d m : ℕ) :
    normTerminalCoefficient γ f d m =
      ∑ t : f.support, ∑ u : f.support, f t.val*f u.val*Cactus.leadingCovariance γ t.val u.val*
        terminalBacktrackRatio (Cactus.encode u.val) d m := by
  unfold normTerminalCoefficient weightedCovariance
  symm
  rw [sum_subtype f.support (fun t => ∑ u : f.support,
    f t*f u.val*Cactus.leadingCovariance γ t u.val*
      terminalBacktrackRatio (Cactus.encode u.val) d m)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [sum_subtype f.support (fun u => f t*f u*Cactus.leadingCovariance γ t u*
    terminalBacktrackRatio (Cactus.encode u) d m)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [classTerminalRatio_mk]

theorem normBacktrackLevel_one_eq_scalar {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    normBacktrackLevel f 1 v=normTerminalCoefficient γ f d m • (1 : Mat d) := by
  rw [normTerminalCoefficient_supported]
  unfold normBacktrackLevel terminalWordSum
  dsimp only
  simp_rw [normBacktrackMatrix_eq,terminalBacktrackFactor_encode _ _ hd hm hcal,smul_smul]
  simp only [← Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro u hu
  ring

theorem backtrackNormCorrection_one_eq_scalar {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    backtrackNormCorrection f 1 v=(normTerminalCoefficient γ f d m-1) • (1 : Mat d) := by
  rw [backtrackNormCorrection,normBacktrackLevel_one_eq_scalar hd hm hcal]
  simp only [Nat.sub_self,horizontalRecurrenceLevel,ite_true]
  rw [sub_smul,one_smul]

theorem normBacktrackLevel_firstTail {d m n : ℕ} (hd : 0 < d) (hm : 0 < m)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    normBacktrackLevel f (n+2) v = ∑ tail : Fin (n+1) → f.support,
      ((∏ i, f (tail i).val)*normTailCoefficient γ f
        (chain (List.ofFn (fun i => Cactus.encode (tail i).val))) d m) •
          (chain (List.ofFn (fun i => Cactus.encode (tail i).val))).toShape.matrix v := by
  unfold normBacktrackLevel firstTailWordSum
  dsimp only
  simp_rw [normBacktrackFirstMatrix_encode _ _ _ hd hm hcal,smul_smul]
  calc
    _ = ∑ t : f.support, ∑ tail : Fin (n+1) → f.support, ∑ u : f.support,
        ((f t.val*f u.val*∏ i, f (tail i).val)*
          (Cactus.leadingCovariance γ t.val u.val*
            backtrackExtensionRatio (Cactus.encode u.val)
              (chain (List.ofFn (fun i => Cactus.encode (tail i).val))) d m)) •
          (chain (List.ofFn (fun i => Cactus.encode (tail i).val))).toShape.matrix v := by
      apply Finset.sum_congr rfl
      intro t ht
      exact Finset.sum_comm
    _ = ∑ tail : Fin (n+1) → f.support, ∑ t : f.support, ∑ u : f.support,
        ((f t.val*f u.val*∏ i, f (tail i).val)*
          (Cactus.leadingCovariance γ t.val u.val*
            backtrackExtensionRatio (Cactus.encode u.val)
              (chain (List.ofFn (fun i => Cactus.encode (tail i).val))) d m)) •
          (chain (List.ofFn (fun i => Cactus.encode (tail i).val))).toShape.matrix v :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro tail ht
      rw [normTailCoefficient_supported]
      simp only [← Finset.sum_smul,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro u hu
      ring

/-- Exact previous-level cancellation with all signed tail coefficients
and the actual random tail matrix retained. -/
theorem backtrackNormCorrection_firstTail {d m n : ℕ} (hd : 0 < d) (hm : 0 < m)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    backtrackNormCorrection f (n+2) v = ∑ tail : Fin (n+1) → f.support,
      ((∏ i, f (tail i).val)*(normTailCoefficient γ f
        (chain (List.ofFn (fun i => Cactus.encode (tail i).val))) d m-1)) •
          (chain (List.ofFn (fun i => Cactus.encode (tail i).val))).toShape.matrix v := by
  rw [backtrackNormCorrection,normBacktrackLevel_firstTail hd hm hcal]
  have hn : n+2-1=n+1 := by omega
  rw [hn]
  simp only [horizontalRecurrenceLevel,show n+1≠0 by omega,ite_false]
  rw [evaluate_horizontal_tuple]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro tail ht
  rw [← sub_smul]
  congr 1
  ring

/-- The finite terminal correction has its actual Gaussian even trace
moment, controlled by the variance-normalized birthday-collision radius. -/
theorem terminalNormCorrection_trace_moment_le {d m D q : ℕ}
    (hd : 0 < d) (hm : 0 < m) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hvar : leadingVariance γ f=1)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) :
    (∫ v : Fin m → Fin d → ℝ, (backtrackNormCorrection f 1 v^(2*q)).trace
      ∂gaussianSample d m) ≤ (d:ℝ)*((D:ℝ)^2/d+(D:ℝ)^2/m)^(2*q) := by
  have hh := normTerminalCoefficient_depletion hγ f hvar hd hm hsize
  have hc : |normTerminalCoefficient γ f d m-1| ≤ (D:ℝ)^2/d+(D:ℝ)^2/m := by
    rw [abs_sub_comm,abs_of_nonneg hh.2.1]
    exact hh.2.2
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hc (2*q)
  rw [Even.pow_abs (show Even (2*q) from ⟨q,by omega⟩)] at hpow
  have he : (∫ v : Fin m → Fin d → ℝ, (backtrackNormCorrection f 1 v^(2*q)).trace
      ∂gaussianSample d m) = (d:ℝ)*(normTerminalCoefficient γ f d m-1)^(2*q) := by
    simp_rw [backtrackNormCorrection_one_eq_scalar hd hm hcal f]
    simp [smul_pow,Matrix.trace_smul,smul_eq_mul,mul_comm]
  rw [he]
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg d)

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `backtrack_invariance` -/

section

/-!
# Collected signed coefficients and uniform norm-sector depletion

The norm coefficients depend on graph-class coefficient sums and the two
tail vertex counts. Thus graph-isomorphism collection preserves them. For
an actual supported horizontal tail the birthday-collision radius is
uniform over every signed word.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open Quantitative ProperRecursion FramedShape

theorem weightedCovariance_eq_classSum (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (r : Cactus.GraphClass → ℝ) :
    weightedCovariance γ f r=(Finsupp.mapDomain Cactus.graphClass f).sum
      (fun C a => Cactus.classWeight γ C*a^2*r C) := by
  rw [weightedCovariance_eq_classes,
    Finsupp.sum_of_support_subset _ Finsupp.mapDomain_support _ (by simp)]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
  rw [Finsupp.mapDomain_apply_eq_sum]
  ring

theorem weightedCovariance_collect (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (r : Cactus.GraphClass → ℝ) :
    weightedCovariance γ (IsomorphismReduction.collect f) r=weightedCovariance γ f r := by
  simp only [weightedCovariance_eq_classSum,IsomorphismReduction.collect_classes]

theorem normTailCoefficient_collect (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (ν : FramedShape) (d m : ℕ) :
    normTailCoefficient γ (IsomorphismReduction.collect f) ν d m=normTailCoefficient γ f ν d m :=
  weightedCovariance_collect γ f (classBacktrackRatio ν d m)

theorem normTerminalCoefficient_collect (γ : ℝ) (f : DerivationTree →₀ ℝ) (d m : ℕ) :
    normTerminalCoefficient γ (IsomorphismReduction.collect f) d m=normTerminalCoefficient γ f d m :=
  weightedCovariance_collect γ f (classTerminalRatio d m)

theorem normTailCoefficient_congr_counts (γ : ℝ) (f : DerivationTree →₀ ℝ)
    {ν μ : FramedShape} (hs : ν.toShape.squares=μ.toShape.squares)
    (hc : ν.toShape.circles=μ.toShape.circles) (d m : ℕ) :
    normTailCoefficient γ f ν d m=normTailCoefficient γ f μ d m := by
  unfold normTailCoefficient classBacktrackRatio
  rw [hs,hc]

/-- A supported nonempty chain uses at most the sum of its child budgets.
This also retains the one-circle improvement at every horizontal join. -/
theorem horizontalChain_vertexCount_le_vertex_budget {D s : ℕ}
    (f : DerivationTree →₀ ℝ) (hs : 0 < s)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (tail : Fin s → f.support) :
    (chain (List.ofFn (fun i => Cactus.encode (tail i).val))).toShape.vertexCount ≤ s*D := by
  have hb (i : Fin s) : 3*(tail i).val.cost+1 ≤ D := by
    have hh := hsize (tail i).val (tail i).property
    simpa only [Cactus.encode_vertexCount] using hh
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  have hsum : 3*(∑ i, (tail i).val.cost)+s ≤ s*D := by
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using hh
  rw [horizontalChain_vertexCount f s hs tail]
  omega

/-- The exact signed norm coefficient is uniformly close to one on every
actual tail, with no absolute-coefficient loss. -/
theorem normTailCoefficient_actual_tail_depletion {γ : ℝ} (hγ : 0 ≤ γ)
    (f : DerivationTree →₀ ℝ) (hvar : leadingVariance γ f=1) {D d m s : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hs : 0 < s)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (tail : Fin s → f.support) :
    0 ≤ normTailCoefficient γ f (chain (List.ofFn (fun i => Cactus.encode (tail i).val))) d m ∧
    0 ≤ 1-normTailCoefficient γ f (chain (List.ofFn (fun i => Cactus.encode (tail i).val))) d m ∧
    |normTailCoefficient γ f (chain (List.ofFn (fun i => Cactus.encode (tail i).val))) d m-1| ≤
      (((s+1)*D:ℕ):ℝ)^2/d+(((s+1)*D:ℕ):ℝ)^2/m := by
  let ν := chain (List.ofFn (fun i => Cactus.encode (tail i).val))
  have hh := normTailCoefficient_depletion hγ f hvar hd hm hsize ν
  refine ⟨hh.1,hh.2.1,?_⟩
  rw [abs_sub_comm,abs_of_nonneg hh.2.1]
  apply hh.2.2.trans
  have hv := horizontalChain_vertexCount_le_vertex_budget f hs hsize tail
  change ν.toShape.squares+ν.toShape.circles ≤ s*D at hv
  have hc : ν.toShape.circles+D ≤ (s+1)*D := by rw [Nat.add_mul]; omega
  have hsq : ν.toShape.squares+D ≤ (s+1)*D := by rw [Nat.add_mul]; omega
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hc) 2
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsq) 2

end EllipsoidFitting.Graph.HorizontalJoin

end
