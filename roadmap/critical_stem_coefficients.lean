import graph.polynomial.terminal_chain
import graph.norm.backtrack
import graph.weighted.offdiag_measurement_response
import graph.sharpened_truncation

/-! # Exact retained coefficients supported on bare stems -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.Backtrack
open Quantitative EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion

open EllipsoidFitting.Graph.HorizontalJoin EllipsoidFitting.Graph.BipartiteShape
open EllipsoidFitting.Graph.OriginalEstimatesProof

/-- The covariance of a retained family with an arbitrary graph-class multiplier
is its ordered squared coefficient measure with that same multiplier. -/
theorem retained_covariance (γ : ℝ) (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1 = 0)
    (r : Cactus.GraphClass → ℝ) :
    let f := retained b L D S
    weightedCovariance γ f r = ∑ t ∈ f.support, (γ^t.cost*(f t)^2)*r (Cactus.graphClass t) := by
  intro f
  have hp := retained_support_proper b L D S hb
  apply Finset.sum_congr rfl
  intro t ht
  have hclosed : ∀ u, Cactus.Proper u →
      Nonempty (Iso (Cactus.encode t).toShape (Cactus.encode u).toShape) → u ∈ f.support := by
    rintro u hu ⟨e⟩
    apply Finsupp.mem_support_iff.mpr
    rw [←show f t = f u from Cactus.retainedCoefficient_eq_of_iso (hp t ht) hu e b L D S]
    exact Finsupp.mem_support_iff.mp ht
  calc
    _ = ∑ u ∈ f.support, ((f t)^2*r (Cactus.graphClass t))*Cactus.leadingCovariance γ t u := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h : Nonempty (Iso (Cactus.encode t).toShape (Cactus.encode u).toShape)
      · rw [←show f t = f u from Cactus.retainedCoefficient_eq_of_iso (hp t ht) (hp u hu) h.some b L D S,
          show Cactus.graphClass t = Cactus.graphClass u from Quotient.sound h]
        ring
      · have hz := Fintype.card_eq_zero_iff.mpr (show IsEmpty (Iso (Cactus.encode t).toShape
            (Cactus.encode u).toShape) from ⟨fun e => h ⟨e⟩⟩)
        simp [Cactus.leadingCovariance,hz]
    _ = _ := by rw [←Finset.mul_sum,Cactus.leadingCovariance_row_eq γ t f.support hp hclosed]; ring

def bareStem (l : ℕ) : DerivationTree := .node l []

def bareCoefficients (a : ℝ) (s : ℕ) : ℝ := if s = 0 then a else 0

private theorem bareStem_injective : Function.Injective bareStem := by
  intro i j h
  exact (DerivationTree.node.inj h).1

theorem retained_bareStem (a : ℝ) (k D l : ℕ) :
    retained (bareCoefficients a) (k+1) D (k+1) (bareStem l) =
      if l ≤ k then a * (-1)^l else 0 := by
  change retainedCoefficient _ _ _ _ _ = _
  by_cases h : l ≤ k
  · have h' : 1+l ≤ k+1 := by omega
    simp [retainedCoefficient,fullCoefficient,bareStem,bareCoefficients,h,h',show l ≤ k+1 by omega]
  · have h' : ¬ 1+l ≤ k+1 := by omega
    simp [retainedCoefficient,bareStem,h,h']

theorem retained_branched_zero (a : ℝ) (L D S l : ℕ) (t : DerivationTree)
    (ts : List DerivationTree) : retained (bareCoefficients a) L D S (.node l (t::ts)) = 0 := by
  change retainedCoefficient _ _ _ _ _ = _
  simp [retainedCoefficient,fullCoefficient,bareCoefficients]

theorem bare_support {a : ℝ} (ha : a ≠ 0) (k D : ℕ) :
    (retained (bareCoefficients a) (k+1) D (k+1)).support =
      (Finset.range (k+1)).image bareStem := by
  classical
  ext t
  cases t with
  | node l ts =>
    cases ts with
    | nil =>
      change bareStem l ∈ _ ↔ _
      rw [Finsupp.mem_support_iff,retained_bareStem]
      have ht : bareStem l ∈ (Finset.range (k+1)).image bareStem ↔ l ≤ k := by
        simp [bareStem_injective.eq_iff]
      change (if l ≤ k then a * (-1)^l else 0) ≠ 0 ↔ bareStem l ∈ _
      rw [ht]
      by_cases h : l ≤ k <;> simp [h,ha]
    | cons x xs => simp [Finsupp.mem_support_iff,retained_branched_zero,bareStem]

theorem bare_variance {a : ℝ} (ha : a ≠ 0) (k D : ℕ) (γ : ℝ) :
    leadingVariance γ (retained (bareCoefficients a) (k+1) D (k+1)) =
      (∑ i ∈ Finset.range (k+1), γ^(k+1-i)) * a^2 := by
  classical
  rw [retained_leadingVariance_eq _ _ _ _ (by simp [bareCoefficients]),bare_support ha,
    Finset.sum_image bareStem_injective.injOn,Finset.sum_mul]
  have flip := Finset.sum_range_reflect (fun i => γ^(1+i) * a^2) (k+1)
  apply (Finset.sum_congr rfl ?_).trans (flip.symm.trans (Finset.sum_congr rfl ?_))
  · intro l hl
    have h : l ≤ k := by simpa using Finset.mem_range.mp hl
    rw [retained_bareStem,ite_eq_left h,mul_pow,← pow_mul,Nat.mul_comm l 2,pow_mul]
    simp [bareStem]
  · intro i hi
    have h := Finset.mem_range.mp hi
    congr 2
    omega


/-- The full class covariance reduces to a sum over costs for the
family whose only nonzero offspring coefficient is the constant. -/
theorem bare_tail_coefficient {a : ℝ} (ha : a ≠ 0) (k D d m : ℕ) (γ : ℝ) (ν : FramedShape) :
    HorizontalJoin.normTailCoefficient γ (retained (bareCoefficients a) (k+1) D (k+1)) ν d m =
    ∑ i ∈ Finset.range (k+1), (γ^(1+i)*a^2) *
      (finiteExtensionRatio m ν.toShape.squares (1+i) *
       finiteExtensionRatio d ν.toShape.circles (2*(1+i))) := by
  classical
  rw [HorizontalJoin.normTailCoefficient,retained_covariance _ _ _ _ _ (by simp [bareCoefficients]),
    bare_support ha,Finset.sum_image bareStem_injective.injOn]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ k := by simpa using Finset.mem_range.mp hi
  rw [retained_bareStem,ite_eq_left h,mul_pow,← pow_mul,Nat.mul_comm i 2,pow_mul]
  simp [bareStem, HorizontalJoin.classBacktrackRatio,graphClassCost_mk]

noncomputable def bareEnumeration {a : ℝ} (ha : a ≠ 0) (k D : ℕ) :
    Fin (k+1) ≃ (retained (bareCoefficients a) (k+1) D (k+1)).support := by
  classical
  let e : Fin (k+1) → (retained (bareCoefficients a) (k+1) D (k+1)).support :=
    fun i => ⟨bareStem i.val,by rw [bare_support ha]; exact Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩⟩
  apply Equiv.ofBijective e
  constructor
  · intro i j he
    exact Fin.ext (bareStem_injective (congrArg Subtype.val he))
  · rintro ⟨t,ht⟩
    rw [bare_support ha] at ht
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨⟨l,Finset.mem_range.mp hl⟩,rfl⟩

@[simp] theorem bareEnumeration_val {a : ℝ} (ha : a ≠ 0) (k D : ℕ) (i : Fin (k+1)) :
    (bareEnumeration ha k D i).val = bareStem i.val := rfl

def bareWordFrame {J k : ℕ} (w : Fin J → Fin (k+1)) : FramedShape :=
  FramedShape.chain (List.ofFn (fun h => Cactus.encode (bareStem (w h).val)))

def bareWordCost {J k : ℕ} (w : Fin J → Fin (k+1)) : ℕ := ∑ h, (1+(w h).val)

def bareWordSign {J k : ℕ} (w : Fin J → Fin (k+1)) : ℝ := ∏ h, (-1 : ℝ)^(w h).val

theorem bareWordCost_le {J k : ℕ} (w : Fin J → Fin (k+1)) : bareWordCost w ≤ (k+1)*J := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J)))
    (f := fun h => 1+(w h).val) (g := fun _ => k+1)
    (fun h _ => by have := (w h).isLt; omega)
  simpa [bareWordCost,mul_comm] using h

theorem bareWordCost_eq_iff {J k : ℕ} (w : Fin J → Fin (k+1)) :
    bareWordCost w = (k+1)*J ↔ w = fun _ => Fin.last k := by
  constructor
  · intro he
    funext h
    apply Fin.ext
    change (w h).val = k
    by_contra hn
    have hlt : 1+(w h).val < k+1 := by have := (w h).isLt; omega
    have hh := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin J)))
      (f := fun h => 1+(w h).val) (g := fun _ => k+1)
      (fun u _ => by have := (w u).isLt; omega) ⟨h,Finset.mem_univ _,hlt⟩
    have := (show ¬ bareWordCost w < (k+1)*J by omega)
    exact this (by simpa [bareWordCost,mul_comm] using hh)
  · rintro rfl
    simp [bareWordCost,Nat.add_comm 1,mul_comm]

theorem bareWord_top (J k : ℕ) :
    bareWordFrame (fun _ : Fin J => Fin.last k) =
      FramedShape.chain (List.replicate J (FramedShape.stem k FramedShape.leaf)) := by
  simp [bareWordFrame,bareStem,Cactus.encode,FramedShape.terminal]


theorem bareWord_geometry {J k : ℕ} (hJ : 0 < J) (w : Fin J → Fin (k+1)) :
    let τ := (bareWordFrame w).toShape
    (∀ u v, τ.index u v ≤ 2) ∧ (∀ u, ∃ v, τ.index u v ≠ 0) ∧
    τ.squares = bareWordCost w ∧ τ.circles = 2*bareWordCost w+1 := by
  let e := bareEnumeration (one_ne_zero : (1 : ℝ) ≠ 0) k 0
  have hh := Graph.ProperRecursion.TerminalChain.word_fourier_geometry hJ (fun i => e (w i))
  have he (i : Fin J) : (e (w i)).val = bareStem (w i).val := rfl
  dsimp only at hh ⊢
  simp only [he] at hh
  refine ⟨hh.1,hh.2.1,?_,?_⟩
  · simpa [bareWordCost,bareWordFrame,bareStem] using hh.2.2.2.1
  · simpa [bareWordCost,bareWordFrame,bareStem] using hh.2.2.2.2

/-- This identity keeps all the signed terms of the original backtrack
correction. Its word index has a fixed finite type independent of the
number of sample rows. -/
theorem bare_correction_expansion {a : ℝ} (ha : a ≠ 0) (k D j : ℕ) {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) {γ : ℝ} (hγ : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (x : Fin m → Fin d → ℝ) :
    let f := retained (bareCoefficients a) (k+1) D (k+1)
    HorizontalJoin.backtrackNormCorrection f (j+2) x =
      ∑ w : Fin (j+1) → Fin (k+1),
        ((a^(j+1)*bareWordSign w)*(HorizontalJoin.normTailCoefficient γ f (bareWordFrame w) d m-1)) •
          (bareWordFrame w).toShape.matrix x := by
  classical
  intro f
  rw [HorizontalJoin.backtrackNormCorrection_firstTail hd hm hγ]
  let e := Equiv.piCongrRight (fun _ : Fin (j+1) => bareEnumeration ha k D)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  have hw (i : Fin (j+1)) : (e w i).val = bareStem (w i).val := rfl
  simp only [hw]
  have hc (i : Fin (j+1)) : f (bareStem (w i).val) = a*(-1)^(w i).val :=
    (retained_bareStem a k D _).trans (ite_eq_left (Nat.lt_succ_iff.mp (w i).isLt))
  simp only [hc,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    bareWordSign,bareWordFrame]

end EllipsoidFitting.Roadmap.Backtrack
