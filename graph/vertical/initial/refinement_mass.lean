import graph.exact_horizontal_chain_labels
import graph.vertical.initial.rooted.weight_bound
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Refinement mass

This module collects the following parts, each in its own section:

- `copy_major_row_support`: Literal original rooted rows have a stable copy/local support alphabet
- `extension_mass`: Geometric mass of actual sparse rooted quotient extensions
- `refinement_weight`: The exact extra-deficit cost of rooted refinements
- `refinement_mass`: Summed label weight above a fixed genuine rooted pattern
-/

/-! ## `copy_major_row_support` -/

section

/-! # Literal original rooted rows have a stable copy/local support alphabet

The root of copy b has local index zero. The original source row q has
local index q+1. These coordinates retain the original root/source split,
are injective, and do not depend on a source-tree enumeration.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof

/-- Roots use zero and old source rows use positive local indices. -/
def rowCopyLocalAddress {K B : ℕ} (τ : Fin K → FramedShape)
    (hB : ∀ b,(τ b).squares+1≤ B) : RowOccurrence τ ↪ Fin K × Fin B where
  toFun x := match x with
    | Sum.inl ⟨b,q⟩ => (b,⟨q.val+1,by
        have hb := hB b
        have hq := q.isLt
        omega⟩)
    | Sum.inr b => (b,⟨0,by have hb := hB b;omega⟩)
  inj' := by
    intro x y h
    cases x with
    | inl x =>
      rcases x with ⟨b,q⟩
      cases y with
      | inl y =>
        rcases y with ⟨c,r⟩
        have hc : b=c := congrArg Prod.fst h
        subst c
        have hl := congrArg (fun z : Fin K × Fin B => z.2.val) h
        change q.val+1=r.val+1 at hl
        have hqr : q=r := Fin.ext (by omega)
        subst r
        rfl
      | inr c =>
        have hl := congrArg (fun z : Fin K × Fin B => z.2.val) h
        change q.val+1=0 at hl
        omega
    | inr b =>
      cases y with
      | inl y =>
        rcases y with ⟨c,r⟩
        have hl := congrArg (fun z : Fin K × Fin B => z.2.val) h
        change 0=r.val+1 at hl
        omega
      | inr c =>
        have hc : b=c := congrArg Prod.fst h
        subst c
        rfl

@[simp] theorem rowCopyLocalAddress_copy {K B : ℕ} (τ : Fin K → FramedShape)
    (hB : ∀ b,(τ b).squares+1≤ B) (x : RowOccurrence τ) :
    (rowCopyLocalAddress τ hB x).1=rowCopy τ x := by
  cases x <;> rfl

@[simp] theorem rowCopyLocalAddress_root_local {K B : ℕ} (τ : Fin K → FramedShape)
    (hB : ∀ b,(τ b).squares+1≤ B) (b : Fin K) :
    (rowCopyLocalAddress τ hB (Sum.inr b)).2.val=0 := rfl

@[simp] theorem rowCopyLocalAddress_old_local {K B : ℕ} (τ : Fin K → FramedShape)
    (hB : ∀ b,(τ b).squares+1≤ B) (b : Fin K) (q : Fin (τ b).squares) :
    (rowCopyLocalAddress τ hB (Sum.inl ⟨b,q⟩)).2.val=q.val+1 := rfl

/-- The encoded support is in the common fixed copy/local alphabet. -/
noncomputable def originalRowSupportCode {K B M : ℕ} (τ : Fin K → FramedShape)
    (hB : ∀ b,(τ b).squares+1≤ B)
    (S : {S : Finset (RowOccurrence τ) // S.card=M}) :
    CopyMajorSupport.FixedCardSupport K B M :=
  CopyMajorSupport.addressedSupport (rowCopyLocalAddress τ hB) S

theorem originalRowSupportCode_injective {K B M : ℕ} (τ : Fin K → FramedShape)
    (hB : ∀ b,(τ b).squares+1≤ B) :
    Function.Injective (originalRowSupportCode (M := M) τ hB) :=
  CopyMajorSupport.addressedSupport_injective (rowCopyLocalAddress τ hB)

/-- Literal original-row supports pay local positions and unordered copy
entropy, without one independent global-copy choice per supported row. -/
theorem originalRowSupport_card_le_multichoose {K B M : ℕ}
    (τ : Fin K → FramedShape) (hB : ∀ b,(τ b).squares+1≤ B) :
    Nat.card {S : Finset (RowOccurrence τ) // S.card=M}≤
      Nat.multichoose K M*B^M :=
  CopyMajorSupport.addressedSupport_card_le_multichoose (rowCopyLocalAddress τ hB)

theorem originalRowSupport_card_le {K B M : ℕ}
    (τ : Fin K → FramedShape) (hB : ∀ b,(τ b).squares+1≤ B) :
    Nat.card {S : Finset (RowOccurrence τ) // S.card=M}≤2^(K+M)*B^M :=
  CopyMajorSupport.addressedSupport_card_le (rowCopyLocalAddress τ hB)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `extension_mass` -/

section

/-! # Geometric mass of actual sparse rooted quotient extensions

The already checked sparse-anchor injection bounds cumulative extension
counts. Partitioning the finite family by its exact weighted class loss
then sums the dimension payment geometrically, without a cutoff factor.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick

/-- Cumulative rank counts suffice for a geometric bound on the exact
rank-weighted finite mass. No estimate on the final mass is a premise. -/
theorem finite_rank_power_mass_le_two {α : Type*} (s : Finset α) (rank : α → ℕ)
    {B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) (hsmall : B*x ≤ 1/2)
    (hcount : ∀ e : ℕ,((s.filter (fun a => rank a ≤ e)).card : ℝ) ≤ B^e) :
    (∑ a ∈ s,x^(rank a)) ≤ 2 := by
  classical
  let N : ℕ := s.sup rank+1
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := Finset.range N) (g := rank)
    (fun a ha => Finset.mem_range.mpr (by
      have hh : rank a ≤ s.sup rank := Finset.le_sup ha
      dsimp only [N]
      omega)) (fun a => x^(rank a))
  have hfiber (e : ℕ) :
      (∑ a ∈ s.filter (fun a => rank a=e),x^(rank a))=
        ((s.filter (fun a => rank a=e)).card : ℝ)*x^e := by
    calc
      _ = ∑ _a ∈ s.filter (fun a => rank a=e),x^e := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
  have hcard (e : ℕ) : ((s.filter (fun a => rank a=e)).card : ℝ) ≤ B^e := by
    have hsub : s.filter (fun a => rank a=e) ⊆ s.filter (fun a => rank a ≤ e) := by
      intro a ha
      have hh := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hh.1,hh.2.le⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount e)
  calc
    _ = ∑ e ∈ Finset.range N,∑ a ∈ s.filter (fun a => rank a=e),x^(rank a) := hpart.symm
    _ ≤ ∑ e ∈ Finset.range N,(B*x)^e := by
      apply Finset.sum_le_sum
      intro e _
      rw [hfiber,mul_pow]
      exact mul_le_mul_of_nonneg_right (hcard e) (pow_nonneg hx e)
    _ ≤ ∑ e ∈ Finset.range N,(1/2 : ℝ)^e := by
      apply Finset.sum_le_sum
      intro e _
      exact pow_le_pow_left₀ (mul_nonneg hB hx) hsmall e
    _ ≤ (1 : ℝ)/(1-1/2) := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero] using
        (geom_sum_Ico_le_of_lt_one (m := 0) (n := N)
          (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
    _ = 2 := by norm_num

/-- Only genuine extensions of p0 contribute. Exact row-weighted loss pays
for their checked sparse-anchor count, yielding an absolute factor two. -/
theorem rooted_extension_power_mass_le_two
    {K : ℕ} {τ : Fin K → FramedShape} (p0 : Pattern τ) {x : ℝ}
    (hx : 0 ≤ x)
    (hsmall : (((max 2 (occurrencePool τ) : ℕ) : ℝ)^3)*x ≤ 1/2) :
    (∑ p : Pattern τ,
      if p0.square ≤ p.square ∧ p0.circle ≤ p.circle
      then x^(weightedClassLoss p0 p) else 0) ≤ 2 := by
  classical
  let P : ℕ := max 2 (occurrencePool τ)
  let s : Finset (Pattern τ) :=
    Finset.univ.filter (fun p => p0.square ≤ p.square ∧ p0.circle ≤ p.circle)
  have hcount (e : ℕ) :
      ((s.filter (fun p => weightedClassLoss p0 p ≤ e)).card : ℝ) ≤ ((P : ℝ)^3)^e := by
    have heq : (s.filter (fun p => weightedClassLoss p0 p ≤ e)).card=
        Nat.card (BoundedPatternExtensions p0 e) := by
      simp only [BoundedPatternExtensions,Nat.card_eq_fintype_card,Fintype.card_subtype,
        s,Finset.filter_filter,and_assoc]
    have hc : (s.filter (fun p => weightedClassLoss p0 p ≤ e)).card ≤ P^(3*e) := by
      rw [heq]
      exact boundedPatternExtensions_natCard_le_pool p0 e
    have hcR : ((s.filter (fun p => weightedClassLoss p0 p ≤ e)).card : ℝ) ≤
        (P : ℝ)^(3*e) := by exact_mod_cast hc
    simpa only [pow_mul] using hcR
  have hm := finite_rank_power_mass_le_two s (weightedClassLoss p0)
    (B := (P : ℝ)^3) (by positivity) hx hsmall hcount
  simpa only [s,Finset.sum_filter] using hm

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `refinement_weight` -/

section

/-! # The exact extra-deficit cost of rooted refinements

At class ratio at least 1/8, every extra weighted class identification costs
at most 8/d relative to its actual least rooted pattern.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open OriginalEstimatesProof

theorem dimension_power_eq_refinement {K d : ℕ} {τ : Fin K → FramedShape}
    (p0 p : Pattern τ) (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle)
    (hd : 0 < d) :
    (d : ℝ)^(1-dimensionDeficit p)=(d : ℝ)^(1-dimensionDeficit p0)*
      (d : ℝ)⁻¹^(weightedClassLoss p0 p) := by
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have he := dimensionDeficit_sub_eq_weightedClassLoss p0 p hs hc
  have hexp : (1-dimensionDeficit p : ℤ)=
      (1-dimensionDeficit p0)-(weightedClassLoss p0 p : ℤ) := by omega
  rw [hexp,zpow_sub₀ hdne,zpow_natCast,div_eq_mul_inv,inv_pow]

theorem class_ratio_pow_le_refinement {K : ℕ} {τ : Fin K → FramedShape}
    (p0 p : Pattern τ) (hs : p0.square ≤ p.square) (ρ : ℝ) (hρ : 1/8 ≤ ρ) :
    ρ^Nat.card (Quotient p.square) ≤
      ρ^Nat.card (Quotient p0.square)*(8 : ℝ)^(weightedClassLoss p0 p) := by
  have hpos : 0 < ρ := by linarith
  have hne : ρ ≠ 0 := ne_of_gt hpos
  have hinv : ρ⁻¹ ≤ 8 := by
    have h : (1 : ℝ)*ρ⁻¹ ≤ 8 := (mul_inv_le_iff₀ hpos).mpr (by linarith)
    simpa only [one_mul] using h
  have hr := MinimalMarkedWick.quotient_card_antitone hs
  let a := Nat.card (Quotient p0.square)-Nat.card (Quotient p.square)
  have ha : a ≤ weightedClassLoss p0 p := by unfold a weightedClassLoss;omega
  have hsum : Nat.card (Quotient p.square)+a=Nat.card (Quotient p0.square) := by
    dsimp only [a]
    omega
  have hprod : ρ^Nat.card (Quotient p.square)*ρ^a=ρ^Nat.card (Quotient p0.square) := by
    rw [←pow_add,hsum]
  have hid : ρ^Nat.card (Quotient p.square)=
      ρ^Nat.card (Quotient p0.square)*(ρ⁻¹)^a := by
    rw [←hprod,mul_assoc,←mul_pow,mul_inv_cancel₀ hne,one_pow,mul_one]
  calc
    _ = ρ^Nat.card (Quotient p0.square)*(ρ⁻¹)^a := hid
    _ ≤ ρ^Nat.card (Quotient p0.square)*(8 : ℝ)^a :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv a)
        (pow_nonneg hpos.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) ha)
      (pow_nonneg hpos.le _)

/-- The aspect-ratio and dimension powers together retain a geometric
factor per actual weighted excess, rather than charging baseline entropy. -/
theorem rooted_weight_le_refinement {K d : ℕ} {τ : Fin K → FramedShape}
    (p0 p : Pattern τ) (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle)
    (ρ : ℝ) (hρ : 1/8 ≤ ρ) (hd : 0 < d) :
    ρ^Nat.card (Quotient p.square)*(d : ℝ)^(1-dimensionDeficit p) ≤
      (ρ^Nat.card (Quotient p0.square)*(d : ℝ)^(1-dimensionDeficit p0))*
        (8/(d : ℝ))^(weightedClassLoss p0 p) := by
  rw [dimension_power_eq_refinement p0 p hs hc hd]
  have hrow := class_ratio_pow_le_refinement p0 p hs ρ hρ
  have hbound := mul_le_mul_of_nonneg_right hrow
    (mul_nonneg (zpow_nonneg (Nat.cast_nonneg d) (1-dimensionDeficit p0))
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (weightedClassLoss p0 p)))
  apply hbound.trans_eq
  rw [div_eq_mul_inv,mul_pow]
  ring

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `refinement_mass` -/

section

/-! # Summed label weight above a fixed genuine rooted pattern

Sparse excess identifications cost an absolute factor two. The baseline
pattern and its original colored mate permutation still require sharp counting.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick

theorem rooted_refinement_weight_mass_le_two {K d : ℕ} {τ : Fin K → FramedShape}
    (p0 : Pattern τ) (ρ : ℝ) (hρ : 1/8 ≤ ρ) (hd : 0 < d)
    (hsmall : (((max 2 (occurrencePool τ) : ℕ) : ℝ)^3)*(8/(d : ℝ)) ≤ 1/2) :
    (∑ p : Pattern τ,if p0.square ≤ p.square ∧ p0.circle ≤ p.circle then
      ρ^Nat.card (Quotient p.square)*(d : ℝ)^(1-dimensionDeficit p) else 0) ≤
      2*(ρ^Nat.card (Quotient p0.square)*(d : ℝ)^(1-dimensionDeficit p0)) := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hbase : 0 ≤ ρ^Nat.card (Quotient p0.square)*(d : ℝ)^(1-dimensionDeficit p0) :=
    mul_nonneg (pow_nonneg hρ0 _) (zpow_nonneg (Nat.cast_nonneg d) _)
  have hmass := rooted_extension_power_mass_le_two p0
    (by positivity : (0 : ℝ) ≤ 8/(d : ℝ)) hsmall
  calc
    _ ≤ ∑ p : Pattern τ,
        (ρ^Nat.card (Quotient p0.square)*(d : ℝ)^(1-dimensionDeficit p0))*
          (if p0.square ≤ p.square ∧ p0.circle ≤ p.circle then
            (8/(d : ℝ))^(weightedClassLoss p0 p) else 0) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p0.square ≤ p.square ∧ p0.circle ≤ p.circle
      · simp only [ite_eq_left hp]
        exact rooted_weight_le_refinement p0 p hp.1 hp.2 ρ hρ hd
      · simp only [ite_eq_right hp,mul_zero,le_refl]
    _ = (ρ^Nat.card (Quotient p0.square)*(d : ℝ)^(1-dimensionDeficit p0))*
        (∑ p : Pattern τ,if p0.square ≤ p.square ∧ p0.circle ≤ p.circle then
          (8/(d : ℝ))^(weightedClassLoss p0 p) else 0) := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmass hbase).trans_eq (mul_comm _ _)

/-- A polynomial room condition on the original occurrence pool suffices
for the absolute extension factor; no additional baseline entropy is paid. -/
theorem rooted_refinement_weight_mass_le_two_of_size {K d : ℕ} {τ : Fin K → FramedShape}
    (p0 : Pattern τ) (ρ : ℝ) (hρ : 1/8 ≤ ρ) (hd : 0 < d)
    (hsize : 16*(max 2 (occurrencePool τ))^3 ≤ d) :
    (∑ p : Pattern τ,if p0.square ≤ p.square ∧ p0.circle ≤ p.circle then
      ρ^Nat.card (Quotient p.square)*(d : ℝ)^(1-dimensionDeficit p) else 0) ≤
      2*(ρ^Nat.card (Quotient p0.square)*(d : ℝ)^(1-dimensionDeficit p0)) := by
  apply rooted_refinement_weight_mass_le_two p0 ρ hρ hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsizeR : 16*(((max 2 (occurrencePool τ) : ℕ) : ℝ)^3) ≤ (d : ℝ) := by
    exact_mod_cast hsize
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hdR).mpr
  linarith

/-- The same factor two bounds the actual descending-factorial label
multiplicities, with their original Gaussian normalization. -/
theorem normalized_refinement_label_mass_le_two {K d m : ℕ} {τ : Fin K → FramedShape}
    (p0 : Pattern τ) (ρ : ℝ) (hρ : 1/8 ≤ ρ) (hd : 0 < d)
    (hcal : (m : ℝ)/(d : ℝ)^2=ρ)
    (hsize : 16*(max 2 (occurrencePool τ))^3 ≤ d) :
    (∑ p : Pattern τ,if p0.square ≤ p.square ∧ p0.circle ≤ p.circle then
      (m.descFactorial (Nat.card (Quotient p.square)) : ℝ)*
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑ b,((τ b).squares+1))) else 0) ≤
      2*(ρ^Nat.card (Quotient p0.square)*(d : ℝ)^(1-dimensionDeficit p0)) := by
  apply (Finset.sum_le_sum (fun p (_ : p∈(Finset.univ : Finset (Pattern τ))) => ?_)).trans
    (rooted_refinement_weight_mass_le_two_of_size p0 ρ hρ hd hsize)
  by_cases hp : p0.square ≤ p.square ∧ p0.circle ≤ p.circle
  · simp only [ite_eq_left hp]
    simpa only [hcal] using normalized_label_weight_le_ratio (m := m) p hd
  · simp only [ite_eq_right hp,le_refl]

end EllipsoidFitting.Graph.InitialRootedWick

end
