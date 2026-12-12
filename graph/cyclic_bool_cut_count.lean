import graph.finite.label.deficit
import graph.size_witness
import graph.core.physical_circle
import Mathlib.Data.ZMod.Basic

/-!
# Cyclic bool cut count

This module collects the following parts, each in its own section:

- `second_label_deficit`: Quantitative finite-label loss for the actual second moment
- `cyclic_bool_cut_count`: An alternating crossing forces four cyclic cut positions
-/

/-! ## `second_label_deficit` -/

section

/-!
# Quantitative finite-label loss for the actual second moment

The coefficients are collected over graph isomorphism classes before applying
the scalar injectivity bound. Consequently signed representations and multiple
encodings of the same graph create no extra coefficient loss. This bounds the
actual normalized second moment. It is not a bound for the full residual at
arbitrary arity.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

open Quantitative

namespace Cactus

theorem covarianceKernel_encode_eq_leading_mul_finiteLabelFactor
    (t u : DerivationTree) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {γ : ℝ}
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) :
    covarianceKernel (encode t).toShape (encode u).toShape d m =
      leadingCovariance γ t u * finiteLabelFactor d m (2 * t.cost + 1) t.cost := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [covarianceKernel_encode_eq, leadingCovariance, ← hratio]
  simp only [finiteLabelFactor, finiteLabelRatio, div_pow, pow_add, pow_mul', pow_one]
  field_simp [hdR, hmR]; ring

end Cactus

namespace ProperRecursion

theorem evaluate_second_trace_moment_eq_entry_second (f : DerivationTree →₀ ℝ)
    (d m : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, (evaluate v f ^ 2).trace ∂gaussianSample d m) =
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ v : Fin m → Fin d → ℝ, (evaluate v f i j) ^ 2 ∂gaussianSample d m := by
  have htrace (v : Fin m → Fin d → ℝ) :
      (evaluate v f ^ 2).trace = ∑ i : Fin d, ∑ j : Fin d, (evaluate v f i j) ^ 2 := by
    simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(evaluate_isSymm f v).apply j i]
  simp_rw [htrace]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ fun j _ => ((evaluate_isPolyFn f i j).pow 2).integrable
  · intro i _
    exact integrable_finsetSum _ fun j _ => ((evaluate_isPolyFn f i j).pow 2).integrable

/-- Actual signed graph expansions of leading variance one lose at most the
birthday-collision fraction in their normalized second moment. -/
theorem evaluate_second_moment_deficit_le
    (f : DerivationTree →₀ ℝ) {d m Dv : ℕ} (hd : 0 < d) (hm : 0 < m) {γ : ℝ}
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hvar : leadingVariance γ f = 1) :
    0 ≤ 1 - (∑ i : Fin d, ∑ j : Fin d,
        ∫ v : Fin m → Fin d → ℝ, (evaluate v f i j) ^ 2 ∂gaussianSample d m) / d ∧
      1 - (∑ i : Fin d, ∑ j : Fin d,
        ∫ v : Fin m → Fin d → ℝ, (evaluate v f i j) ^ 2 ∂gaussianSample d m) / d ≤
        (Dv : ℝ) ^ 2 / d + (Dv : ℝ) ^ 2 / m := by
  classical
  have hγ : 0 ≤ γ := by
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) / (d : ℝ) ^ 2 := by positivity
    rw [hratio] at hnonneg
    linarith
  let S := f.support.image Cactus.graphClass
  let rep : S → DerivationTree := fun C => Classical.choose (Finset.mem_image.mp C.property)
  have hrep (C : S) : rep C ∈ f.support ∧ Cactus.graphClass (rep C) = C.val :=
    Classical.choose_spec (Finset.mem_image.mp C.property)
  let w : S → ℝ := fun C => Cactus.classWeight γ C.val *
    (∑ t ∈ f.support with Cactus.graphClass t = C.val, f t) ^ 2
  have hw (C : S) : 0 ≤ w C :=
    mul_nonneg (Cactus.classWeight_nonneg hγ C.val) (sq_nonneg _)
  have hnorm : ∑ C : S, w C = 1 := by
    change (∑ C : S, Cactus.classWeight γ C.val *
      (∑ t ∈ f.support with Cactus.graphClass t = C.val, f t) ^ 2) = 1
    rw [Finset.univ_eq_attach]
    exact (S.sum_attach (fun C => Cactus.classWeight γ C *
      (∑ t ∈ f.support with Cactus.graphClass t = C, f t) ^ 2)).trans
        ((leadingVariance_eq_sum_class_squares γ f).symm.trans hvar)
  have ha (C : S) : 2 * (rep C).cost + 1 ≤ Dv := by
    have h := hsize (rep C) (hrep C).1
    rw [Cactus.encode_vertexCount] at h
    omega
  have hb (C : S) : (rep C).cost ≤ Dv := by
    have h := hsize (rep C) (hrep C).1
    rw [Cactus.encode_vertexCount] at h
    omega
  have hnormalized := normalized_finiteLabel_deficit_le hd hm w
    (fun C => 2 * (rep C).cost + 1) (fun C => (rep C).cost) hw hnorm ha hb
  have hactual :
      (∑ i : Fin d, ∑ j : Fin d,
        ∫ v : Fin m → Fin d → ℝ, (evaluate v f i j) ^ 2 ∂gaussianSample d m) / d =
        ∑ C : S, w C * finiteLabelFactor d m (2 * (rep C).cost + 1) (rep C).cost := by
    rw [evaluate_second_moment_eq_sum_class_squares]
    have hsum : (∑ C ∈ f.support.image Cactus.graphClass,
        Cactus.exactClassWeight d m C *
          (∑ t ∈ f.support with Cactus.graphClass t = C, f t) ^ 2) =
        ∑ C : S, Cactus.exactClassWeight d m C.val *
          (∑ t ∈ f.support with Cactus.graphClass t = C.val, f t) ^ 2 := by
      simpa only [S, Finset.univ_eq_attach] using
        (S.sum_attach (fun C => Cactus.exactClassWeight d m C *
          (∑ t ∈ f.support with Cactus.graphClass t = C, f t) ^ 2)).symm
    rw [hsum]
    apply Finset.sum_congr rfl
    intro C _
    have hrepc := (hrep C).2
    have heq : Cactus.exactClassWeight d m C.val =
        Cactus.classWeight γ C.val *
          finiteLabelFactor d m (2 * (rep C).cost + 1) (rep C).cost := by
      rw [← hrepc, Cactus.exactClassWeight_graphClass, Cactus.classWeight_graphClass]
      exact Cactus.covarianceKernel_encode_eq_leading_mul_finiteLabelFactor
        (rep C) (rep C) hd hm hratio
    rw [heq]
    dsimp [w]
    ring
  simpa only [hactual] using hnormalized

theorem evaluate_second_trace_deficit_le
    (f : DerivationTree →₀ ℝ) {d m Dv : ℕ} (hd : 0 < d) (hm : 0 < m) {γ : ℝ}
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hvar : leadingVariance γ f = 1) :
    0 ≤ 1 - (∫ v : Fin m → Fin d → ℝ,
        (evaluate v f ^ 2).trace ∂gaussianSample d m) / d ∧
      1 - (∫ v : Fin m → Fin d → ℝ,
        (evaluate v f ^ 2).trace ∂gaussianSample d m) / d ≤
        (Dv : ℝ) ^ 2 / d + (Dv : ℝ) ^ 2 / m := by
  simpa only [evaluate_second_trace_moment_eq_entry_second] using
    evaluate_second_moment_deficit_le f hd hm hratio hsize hvar

end ProperRecursion
end EllipsoidFitting.Graph

end

/-! ## `cyclic_bool_cut_count` -/

section

/-! # An alternating crossing forces four cyclic cut positions

This is a finite word lemma, independent of a graph or a noncrossing
partition premise. Three disjoint linear intervals force three different
cut positions. A cyclic Boolean word has an even number of cuts, so it has
at least four. A tree bridge can subsequently supply the two-color word.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CyclicCutCount

noncomputable def cyclicBoolCutEdges {k : ℕ} (f : Fin k → Bool) : Finset (Fin k) :=
  Finset.univ.filter (fun i => f i ≠ f (nextIndex i))

theorem mem_cyclicBoolCutEdges {k : ℕ} (f : Fin k → Bool) (i : Fin k) :
    i∈cyclicBoolCutEdges f ↔ f i ≠ f (nextIndex i) := by
  simp only [cyclicBoolCutEdges,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The two endpoint indicators cancel in characteristic two around the
literal cyclic successor, including the empty cyclic word. -/
theorem cyclicBoolCutEdges_card_even {k : ℕ} (f : Fin k → Bool) :
    Even (cyclicBoolCutEdges f).card := by
  let e : Fin k ≃ Fin k := Equiv.ofBijective nextIndex
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨traceNextIndex_injective,rfl⟩)
  have hcomp : (∑ i : Fin k,if f (nextIndex i) then (1 : ZMod 2) else 0)=
      ∑ i : Fin k,if f i then (1 : ZMod 2) else 0 :=
    e.sum_comp (fun i => if f i then (1 : ZMod 2) else 0)
  have hlocal (i : Fin k) :
      (if f i ≠ f (nextIndex i) then (1 : ZMod 2) else 0)=
        (if f i then 1 else 0)+(if f (nextIndex i) then 1 else 0) := by
    generalize f i=a
    generalize f (nextIndex i)=b
    cases a <;> cases b <;> decide
  apply ZMod.natCast_eq_zero_iff_even.mp
  have hcast : ((cyclicBoolCutEdges f).card : ZMod 2)=
      ∑ i : Fin k,if f i ≠ f (nextIndex i) then (1 : ZMod 2) else 0 := by
    rw [cyclicBoolCutEdges,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hcast]
  simp_rw [hlocal]
  rw [Finset.sum_add_distrib,hcomp]
  have htwo : (2 : ZMod 2)=0 := ZMod.natCast_self 2
  calc
    _=2*(∑ i : Fin k,if f i then (1 : ZMod 2) else 0) := by ring
    _=0 := by rw [htwo,zero_mul]

/-- Different colors at two linearly ordered positions force a cut before
 the second position. This helper permits an arbitrary color type. -/
theorem exists_color_change_between {A : Type*} {k : ℕ} (f : Fin k → A)
    (a b : Fin k) (hab : a< b) (hne : f a ≠ f b) :
    ∃ i : Fin k,a ≤ i ∧ i< b ∧ f i ≠ f (nextIndex i) := by
  classical
  by_contra hnone
  have hstep (i : Fin k) (hai : a ≤ i) (hib : i< b) : f i=f (nextIndex i) := by
    by_contra h
    exact hnone ⟨i,hai,hib,h⟩
  have hchain : ∀ n : ℕ,∀ hn : n< k,a.val ≤ n → n ≤ b.val → f a=f ⟨n,hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn han _
      have ha0 : a.val=0 := by omega
      have hfin : a=(⟨0,hn⟩ : Fin k) := Fin.ext ha0
      exact congrArg f hfin
    | succ n ih =>
      intro hn han hnb
      by_cases hae : a.val=n+1
      · exact congrArg f (Fin.ext hae)
      · have hn0 : n< k := by omega
        have han0 : a.val ≤ n := by omega
        have hnb0 : n< b.val := by omega
        have hs := hstep ⟨n,hn0⟩ han0 hnb0
        have hnext : nextIndex (⟨n,hn0⟩ : Fin k)=⟨n+1,hn⟩ := by
          apply Fin.ext
          exact Nat.mod_eq_of_lt hn
        exact (ih hn0 han0 (by omega)).trans (hs.trans (congrArg f hnext))
  exact hne (hchain b.val b.isLt (by omega) (by omega))

/-- Three successive color changes on disjoint line intervals require
four cyclic cut positions, because the total cut count is even. -/
theorem cyclicBoolCut_card_ge_four_of_three_changes {k : ℕ} (f : Fin k → Bool)
    (a b c d : Fin k) (hab : a< b) (hbc : b< c) (hcd : c< d)
    (hcolab : f a ≠ f b) (hcolbc : f b ≠ f c) (hcolcd : f c ≠ f d) :
    4 ≤ (cyclicBoolCutEdges f).card := by
  obtain ⟨x,hax,hxb,hx⟩ := exists_color_change_between f a b hab hcolab
  obtain ⟨y,hby,hyc,hy⟩ := exists_color_change_between f b c hbc hcolbc
  obtain ⟨z,hcz,hzd,hz⟩ := exists_color_change_between f c d hcd hcolcd
  have hxy : x ≠ y := by intro h;subst y;omega
  have hxz : x ≠ z := by intro h;subst z;omega
  have hyz : y ≠ z := by intro h;subst z;omega
  have hcard : ({x,y,z} : Finset (Fin k)).card=3 := by simp [hxy,hxz,hyz]
  have hsub : ({x,y,z} : Finset (Fin k))⊆cyclicBoolCutEdges f := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h|h|h
    · rw [h]
      exact (mem_cyclicBoolCutEdges f x).mpr hx
    · rw [h]
      exact (mem_cyclicBoolCutEdges f y).mpr hy
    · rw [h]
      exact (mem_cyclicBoolCutEdges f z).mpr hz
  have hle := Finset.card_le_card hsub
  obtain ⟨n,hn⟩ := cyclicBoolCutEdges_card_even f
  omega

/-- A genuine alternating crossing is detected by any Boolean separation
of the two classes. No graph, connectivity, or noncrossing hypothesis is
part of this finite-word theorem. -/
theorem cyclicBoolCut_card_ge_four_of_crossing {k : ℕ} (f : Fin k → Bool)
    (a b c d : Fin k) (hab : a< b) (hbc : b< c) (hcd : c< d)
    (hac : f a=f c) (hbd : f b=f d) (hne : f a ≠ f b) :
    4 ≤ (cyclicBoolCutEdges f).card := by
  apply cyclicBoolCut_card_ge_four_of_three_changes f a b c d hab hbc hcd hne
  · rw [←hac]
    exact Ne.symm hne
  · rw [←hac,←hbd]
    exact hne

end EllipsoidFitting.Graph.OriginalEstimatesProof.CyclicCutCount

end
