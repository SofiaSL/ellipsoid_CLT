import proof.geometric.word
import graph.overlap.rough_count

/-!
# Generic geometric word bound: the weight of one overlap pattern

The scalar Gaussian moment of a coordinate class is its number of Wick pairings times
`d^(-index/2)`. So for `m ≤ γd²/2` a nonzero pattern of an admissible word weighs at most
`(γ/2)^S · wickCount · d^((V − μ − W)/2)`, where `S` counts square classes,
`V = Σᵢ (2 squaresᵢ + circlesᵢ)` is the weighted vertex count, `μ` the weighted middle total and
`W` the total index. A coordinate class with two edges of index `a` has at most `a!` pairings,
which is `√(a!)` per edge; classes with three or more edges sit at square classes with a middle
occurrence.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.GeometricWord
open OriginalEstimatesProof

variable {k : ℕ} {τ : Fin k → BipartiteShape}

private noncomputable local instance (p : TraceOverlapPattern τ) : Fintype (Quotient p.square) :=
  Fintype.ofFinite _

private noncomputable local instance (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) :=
  Fintype.ofFinite _

/-- The Hermite degree an edge of the word contributes to the coordinate class `(s, c)`. -/
noncomputable def classDegree (p : TraceOverlapPattern τ) (s : Quotient p.square)
    (c : Quotient p.circle) (a : Σ i, Fin (τ i).squares × Fin (τ i).circles) : ℕ :=
  if Quotient.mk p.square ⟨a.1, a.2.1⟩ = s ∧ Quotient.mk p.circle ⟨a.1, a.2.2⟩ = c
  then (τ a.1).index a.2.1 a.2.2 else 0

/-- The product over coordinate classes of their numbers of Wick pairings. -/
noncomputable def wickCount (p : TraceOverlapPattern τ) : ℕ :=
  ∏ s : Quotient p.square, ∏ c : Quotient p.circle,
    Nat.card (Wick.Pairing (fun x : Σ a, Fin (classDegree p s c a) => x.1))

/-- Total Hermite index of a word. -/
noncomputable def wordIndex (τ : Fin k → BipartiteShape) : ℕ := ∑ i, totalIndex (τ i)

/-- A colored Wick pairing is a fixed-point-free involution, so the slot count is even. -/
private theorem even_card_of_pairing {α ι : Type*} [Fintype α] {color : α → ι}
    (P : Wick.Pairing color) : Even (Fintype.card α) := by
  have hsupp : P.val.support = Finset.univ := Finset.eq_univ_of_forall fun x =>
    Equiv.Perm.mem_support.mpr fun h => P.property.2 x (congrArg color h)
  rw [even_iff_two_dvd, ← Finset.card_univ, ← hsupp]
  exact Equiv.Perm.two_dvd_card_support (Equiv.ext P.property.1)

/-- The Gaussian moment of one coordinate class, by the finite Wick formula. -/
private theorem integral_class_eq_card_pairing (d : ℕ) (p : TraceOverlapPattern τ)
    (s : Quotient p.square) (c : Quotient p.circle) :
    (∫ x : ℝ, ∏ i, ∏ b : Fin (τ i).squares, ∏ e : Fin (τ i).circles,
      if Quotient.mk p.square ⟨i, b⟩ = s ∧ Quotient.mk p.circle ⟨i, e⟩ = c
      then (sampleHermite d ((τ i).index b e)).eval x else 1
      ∂gaussianReal 0 (d : ℝ≥0)⁻¹) =
    (Nat.card (Wick.Pairing (fun x : Σ a, Fin (classDegree p s c a) => x.1)) : ℝ) *
      (d : ℝ)⁻¹ ^ ((∑ a, classDegree p s c a) / 2) := by
  calc
    _ = ∫ x : ℝ, ∏ a : Σ i, Fin (τ i).squares × Fin (τ i).circles,
        (sampleHermite d (classDegree p s c a)).eval x ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
      simp only [classDegree, Fintype.prod_sigma, Fintype.prod_prod_type, apply_ite,
        sampleHermite_zero, eval_one]
    _ = _ := Wick.hermite_product_wick_expansion_fintype d (classDegree p s c)

/-- Every edge lies in exactly one coordinate class, so the class degrees add up to the total
index of the word. -/
private theorem sum_classDegree_eq_wordIndex (p : TraceOverlapPattern τ) :
    ∑ s : Quotient p.square, ∑ c : Quotient p.circle, ∑ a, classDegree p s c a =
      wordIndex τ := by
  have h1 : ∀ a : Σ i, Fin (τ i).squares × Fin (τ i).circles,
      ∑ s : Quotient p.square, ∑ c : Quotient p.circle, classDegree p s c a =
        (τ a.1).index a.2.1 a.2.2 := by
    intro a
    rw [Finset.sum_eq_single (Quotient.mk p.square ⟨a.1, a.2.1⟩)]
    · rw [Finset.sum_eq_single (Quotient.mk p.circle ⟨a.1, a.2.2⟩)]
      · unfold classDegree
        exact ite_eq_left ⟨rfl, rfl⟩
      · intro c _ hc
        unfold classDegree
        exact ite_eq_right (fun hh => hc hh.2.symm)
      · intro hc
        exact absurd (Finset.mem_univ _) hc
    · intro s _ hs
      apply Finset.sum_eq_zero
      intro c _
      unfold classDegree
      exact ite_eq_right (fun hh => hs hh.1.symm)
    · intro hs
      exact absurd (Finset.mem_univ _) hs
  calc ∑ s : Quotient p.square, ∑ c : Quotient p.circle, ∑ a, classDegree p s c a
      = ∑ s : Quotient p.square, ∑ a, ∑ c : Quotient p.circle, classDegree p s c a :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
    _ = ∑ a, ∑ s : Quotient p.square, ∑ c : Quotient p.circle, classDegree p s c a :=
        Finset.sum_comm
    _ = ∑ a : Σ i, Fin (τ i).squares × Fin (τ i).circles, (τ a.1).index a.2.1 a.2.2 :=
        Finset.sum_congr rfl (fun a _ => h1 a)
    _ = wordIndex τ := by
        simp only [wordIndex, totalIndex, Fintype.sum_sigma, Fintype.sum_prod_type]

/-- Wick expansion: the overlap moment of a nonzero pattern is `wickCount · d^(−W/2)`, with `W` the
total index of the word. -/
theorem overlapMoment_eq_wickCount {d : ℕ} (hd : 0 < d) (p : TraceOverlapPattern τ)
    (h : overlapMoment d p ≠ 0) :
    overlapMoment d p = (wickCount p : ℝ) * (d : ℝ) ^ (-(wordIndex τ : ℝ) / 2) := by
  have hfac : overlapMoment d p = ∏ s : Quotient p.square, ∏ c : Quotient p.circle,
      (Nat.card (Wick.Pairing (fun x : Σ a, Fin (classDegree p s c a) => x.1)) : ℝ) *
        (d : ℝ)⁻¹ ^ ((∑ a, classDegree p s c a) / 2) := by
    unfold overlapMoment
    exact Finset.prod_congr rfl (fun s _ => Finset.prod_congr rfl
      (fun c _ => integral_class_eq_card_pairing d p s c))
  have hN : ∀ s c,
      Nat.card (Wick.Pairing (fun x : Σ a, Fin (classDegree p s c a) => x.1)) ≠ 0 := by
    intro s c hz
    apply h
    rw [hfac]
    exact Finset.prod_eq_zero (Finset.mem_univ s)
      (Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hz]))
  have heven : ∀ s c, Even (∑ a, classDegree p s c a) := by
    intro s c
    obtain ⟨P⟩ := (Nat.card_ne_zero.mp (hN s c)).1
    have hP := even_card_of_pairing P
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hP
  have hn : 2 * (∑ s : Quotient p.square, ∑ c : Quotient p.circle,
      (∑ a, classDegree p s c a) / 2) = wordIndex τ := by
    rw [← sum_classDegree_eq_wordIndex p, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => Nat.mul_div_cancel' (heven s c).two_dvd)
  have hcast : (wickCount p : ℝ) = ∏ s : Quotient p.square, ∏ c : Quotient p.circle,
      (Nat.card (Wick.Pairing (fun x : Σ a, Fin (classDegree p s c a) => x.1)) : ℝ) := by
    simp only [wickCount, Nat.cast_prod]
  rw [hfac, hcast]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  generalize (∑ s : Quotient p.square, ∑ c : Quotient p.circle,
    (∑ a, classDegree p s c a) / 2) = n at hn ⊢
  rw [← hn, Nat.cast_mul, Nat.cast_ofNat, show -(2 * (n : ℝ)) / 2 = -(n : ℝ) by ring,
    Real.rpow_neg (Nat.cast_pos.mpr hd).le, Real.rpow_natCast, inv_pow]

/-- For `m ≤ γd²/2`, the weight of a nonzero pattern of an admissible word is at most
`(γ/2)^S · wickCount · d^((V − μ − W)/2)`. -/
theorem overlapWeight_le {d m : ℕ} (hd : 0 < d) (p : TraceOverlapPattern τ)
    (h : overlapMoment d p ≠ 0) (hadm : ∀ i, Admissible (τ i)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hm : (m : ℝ) ≤ γ / 2 * (d : ℝ) ^ 2) :
    overlapWeight d m p ≤ (γ / 2) ^ Nat.card (Quotient p.square) * (wickCount p : ℝ) *
      (d : ℝ) ^ ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (weightedMiddleTotal p : ℝ) - (wordIndex τ : ℝ)) / 2) := by
  have hmom := overlapMoment_eq_wickCount hd p h
  have hcount := weightedMiddleTotal_class_count_generic d p hadm h
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hweight : overlapWeight d m p =
      (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p := by
    unfold overlapWeight
    rfl
  have hX : (0 : ℝ) ≤ (wickCount p : ℝ) * (d : ℝ) ^ (-(wordIndex τ : ℝ) / 2) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hdpos.le _)
  have hS : (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) ≤
      (γ / 2 * (d : ℝ) ^ 2) ^ Nat.card (Quotient p.square) := by
    calc (m.descFactorial (Nat.card (Quotient p.square)) : ℝ)
        ≤ ((m ^ Nat.card (Quotient p.square) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.descFactorial_le_pow m _)
      _ = (m : ℝ) ^ Nat.card (Quotient p.square) := Nat.cast_pow m _
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg m) hm _
  have hC : (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) ≤
      (d : ℝ) ^ Nat.card (Quotient p.circle) := by
    calc (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ)
        ≤ ((d ^ Nat.card (Quotient p.circle) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.descFactorial_le_pow d _)
      _ = (d : ℝ) ^ Nat.card (Quotient p.circle) := Nat.cast_pow d _
  have hexp : ((((∑ i, (2 * (τ i).squares + (τ i).circles) : ℕ) : ℝ) -
        (weightedMiddleTotal p : ℝ) - (wordIndex τ : ℝ)) / 2) =
      ((2 * Nat.card (Quotient p.square) + Nat.card (Quotient p.circle) : ℕ) : ℝ) +
        (-(wordIndex τ : ℝ) / 2) := by
    rw [← hcount]
    push_cast
    ring
  rw [hexp, Real.rpow_add hdpos, Real.rpow_natCast, pow_add, pow_mul, hweight, hmom]
  calc (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
        (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
        ((wickCount p : ℝ) * (d : ℝ) ^ (-(wordIndex τ : ℝ) / 2))
      ≤ (γ / 2 * (d : ℝ) ^ 2) ^ Nat.card (Quotient p.square) *
          (d : ℝ) ^ Nat.card (Quotient p.circle) *
          ((wickCount p : ℝ) * (d : ℝ) ^ (-(wordIndex τ : ℝ) / 2)) := by
        apply mul_le_mul_of_nonneg_right _ hX
        exact mul_le_mul hS hC (Nat.cast_nonneg _)
          (pow_nonneg (mul_nonneg (div_nonneg hγ zero_le_two) (sq_nonneg _)) _)
    _ = _ := by rw [mul_pow]; ring

/-- Two edges of indices `a, b` admit at most `√(a!)·√(b!)` pairings. -/
theorem card_pairing_two_le {α : Type*} [Fintype α] (color : α → Bool) :
    (Nat.card (Wick.Pairing color) : ℝ) ≤
      Real.sqrt ((Finset.univ.filter (fun x => color x = true)).card.factorial) *
        Real.sqrt ((Finset.univ.filter (fun x => color x = false)).card.factorial) := by
  rcases isEmpty_or_nonempty (Wick.Pairing color) with hE | hne
  · rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · obtain ⟨e₀⟩ := hne
    -- a pairing swaps the two colours, so it restricts to a bijection between them
    have hflip : ∀ (e : Wick.Pairing color) (x : α), color (e.val x) = !color x := by
      intro e x
      have h := e.property.2 x
      cases hx : color x <;> cases hy : color (e.val x) <;> simp_all
    let toEquiv : Wick.Pairing color → ({x // color x = true} ≃ {x // color x = false}) :=
      fun e =>
        { toFun := fun a => ⟨e.val a.1, by simp [hflip, a.2]⟩
          invFun := fun b => ⟨e.val b.1, by simp [hflip, b.2]⟩
          left_inv := fun a => Subtype.ext (e.property.1 a.1)
          right_inv := fun b => Subtype.ext (e.property.1 b.1) }
    have hinj : Function.Injective toEquiv := by
      intro e₁ e₂ h
      apply Wick.Pairing.ext
      intro x
      cases hx : color x
      · exact congrArg (fun f => ((f.symm ⟨x, hx⟩ : {x // color x = true}) : α)) h
      · exact congrArg (fun f => ((f ⟨x, hx⟩ : {x // color x = false}) : α)) h
    have h1 : Nat.card (Wick.Pairing color) ≤
        Nat.card ({x // color x = true} ≃ {x // color x = false}) :=
      Nat.card_le_card_of_injective toEquiv hinj
    have h2 : Nat.card ({x // color x = true} ≃ {x // color x = false}) =
        (Nat.card {x // color x = true}).factorial := by
      rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl {x // color x = true}) (toEquiv e₀).symm),
        Nat.card_perm]
    have hA : Nat.card {x // color x = true} =
        (Finset.univ.filter (fun x => color x = true)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hB : Nat.card {x // color x = false} =
        (Finset.univ.filter (fun x => color x = false)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hAB : Nat.card {x // color x = true} = Nat.card {x // color x = false} :=
      Nat.card_congr (toEquiv e₀)
    rw [← hA, ← hB, ← hAB]
    have h3 : (Nat.card (Wick.Pairing color) : ℝ) ≤
        ((Nat.card {x // color x = true}).factorial : ℝ) := by
      exact_mod_cast h1.trans h2.le
    have h4 : Real.sqrt ((Nat.card {x // color x = true}).factorial : ℝ) *
        Real.sqrt ((Nat.card {x // color x = true}).factorial : ℝ) =
        ((Nat.card {x // color x = true}).factorial : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [h4]
    exact h3

/-- The fiber of `Sigma.fst` over `a` has `d a` elements. -/
private theorem card_filter_sigma_fst_eq {β : Type*} [Fintype β] [DecidableEq β] (d : β → ℕ)
    (a : β) : (Finset.univ.filter (fun x : (Σ b, Fin (d b)) => x.1 = a)).card = d a := by
  rw [Finset.card_filter, Fintype.sum_sigma, Fintype.sum_eq_single a fun b hb => by simp [hb]]
  simp

/-- A coordinate class with at most two edges of positive degree has at most `∏ √(deg!)`
pairings. -/
private theorem card_pairing_le_prod_sqrt_factorial {β : Type*} [Fintype β] [DecidableEq β]
    (d : β → ℕ) (h2 : (Finset.univ.filter (fun a => 0 < d a)).card ≤ 2) :
    (Nat.card (Wick.Pairing (fun x : (Σ a, Fin (d a)) => x.1)) : ℝ) ≤
      ∏ a, Real.sqrt ((d a).factorial) := by
  have hmem : ∀ x : (Σ a, Fin (d a)), x.1 ∈ Finset.univ.filter (fun a => 0 < d a) :=
    fun x => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Nat.zero_le _) x.2.isLt⟩
  rcases (show (Finset.univ.filter (fun a => 0 < d a)).card = 0 ∨
      (Finset.univ.filter (fun a => 0 < d a)).card = 1 ∨
      (Finset.univ.filter (fun a => 0 < d a)).card = 2 by omega) with h0 | h1 | h2'
  · -- no slots at all
    have hd0 : ∀ a, d a = 0 := by
      intro a
      by_contra hne
      have ha : a ∈ Finset.univ.filter (fun a => 0 < d a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [Finset.card_eq_zero.mp h0] at ha
      simp at ha
    have hcard : Fintype.card (Σ a, Fin (d a)) = 0 := by
      rw [Fintype.card_sigma]
      simp [hd0]
    have hN := Wick.pairing_card_le_pow (fun x : (Σ a, Fin (d a)) => x.1)
    rw [hcard, pow_zero] at hN
    have hR : ∏ a, Real.sqrt ((d a).factorial) = 1 := by
      simp [hd0]
    rw [hR]
    exact_mod_cast hN
  · -- a single edge of positive degree admits no pairing
    obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp h1
    have hpos : 0 < d a₁ := by
      have : a₁ ∈ Finset.univ.filter (fun a => 0 < d a) := by
        rw [ha₁]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp this).2
    have hempty : IsEmpty (Wick.Pairing (fun x : (Σ a, Fin (d a)) => x.1)) := by
      refine ⟨fun e => ?_⟩
      let x : (Σ a, Fin (d a)) := ⟨a₁, ⟨0, hpos⟩⟩
      have hx := hmem (e.val x)
      rw [ha₁, Finset.mem_singleton] at hx
      exact e.property.2 x hx
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact Finset.prod_nonneg (fun a _ => Real.sqrt_nonneg _)
  · -- two edges: transport to a two-colouring
    obtain ⟨a₁, a₂, hne, hE⟩ := Finset.card_eq_two.mp h2'
    have hmem2 : ∀ x : (Σ a, Fin (d a)), x.1 = a₁ ∨ x.1 = a₂ := by
      intro x
      have hx := hmem x
      rw [hE] at hx
      simpa using hx
    let c' : (Σ a, Fin (d a)) → Bool := fun x => decide (x.1 = a₁)
    have hcol : ∀ (e : Wick.Pairing (fun x : (Σ a, Fin (d a)) => x.1)) (x : Σ a, Fin (d a)),
        c' (e.val x) ≠ c' x := by
      intro e x
      have hx : (e.val x).1 ≠ x.1 := e.property.2 x
      rcases hmem2 x with h | h <;> rcases hmem2 (e.val x) with h' | h'
      · exact absurd (h'.trans h.symm) hx
      · simp [c', h, h', hne.symm]
      · simp [c', h, h', hne.symm]
      · exact absurd (h'.trans h.symm) hx
    have hle : Nat.card (Wick.Pairing (fun x : (Σ a, Fin (d a)) => x.1)) ≤
        Nat.card (Wick.Pairing c') :=
      Nat.card_le_card_of_injective
        (fun e => (⟨e.val, e.property.1, hcol e⟩ : Wick.Pairing c'))
        (fun e₁ e₂ h => by
          have h' := congrArg Subtype.val h
          exact Subtype.ext h')
    have hT : (Finset.univ.filter (fun x => c' x = true)).card = d a₁ := by
      rw [← card_filter_sigma_fst_eq d a₁]
      congr 1
    have hF : (Finset.univ.filter (fun x => c' x = false)).card = d a₂ := by
      rw [← card_filter_sigma_fst_eq d a₂]
      congr 1
      ext x
      simp only [c', Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
      rcases hmem2 x with h | h
      · simp [h, hne]
      · simp [h, hne.symm]
    have htwo := card_pairing_two_le c'
    rw [hT, hF] at htwo
    have hprod : ∏ a, Real.sqrt ((d a).factorial) =
        Real.sqrt ((d a₁).factorial) * Real.sqrt ((d a₂).factorial) := by
      apply Fintype.prod_eq_mul a₁ a₂ hne
      intro x hx
      have hdx : d x = 0 := by
        by_contra hd
        have hxE : x ∈ Finset.univ.filter (fun a => 0 < d a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hd⟩
        rw [hE] at hxE
        rcases Finset.mem_insert.mp hxE with h | h
        · exact hx.1 h
        · exact hx.2 (Finset.mem_singleton.mp h)
      simp [hdx]
    rw [hprod]
    have hle' : (Nat.card (Wick.Pairing (fun x : (Σ a, Fin (d a)) => x.1)) : ℝ) ≤
        (Nat.card (Wick.Pairing c') : ℝ) := by
      exact_mod_cast hle
    exact hle'.trans htwo

/-- An edge has positive degree in the coordinate class `(s, c)` iff it lies in that class and
has positive index. -/
private theorem classDegree_pos_iff {p : TraceOverlapPattern τ} {s : Quotient p.square}
    {c : Quotient p.circle} {a : Σ i, Fin (τ i).squares × Fin (τ i).circles} :
    0 < classDegree p s c a ↔ Quotient.mk p.square ⟨a.1, a.2.1⟩ = s ∧
      Quotient.mk p.circle ⟨a.1, a.2.2⟩ = c ∧ 0 < (τ a.1).index a.2.1 a.2.2 := by
  unfold classDegree
  split_ifs with hc
  · exact ⟨fun h => ⟨hc.1, hc.2, h⟩, fun h => h.2.2⟩
  · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd ⟨h.1, h.2.1⟩ hc⟩

/-- A coordinate class has at most one edge of positive degree in each block. -/
private theorem card_filter_classDegree_pos_le (p : TraceOverlapPattern τ)
    (s : Quotient p.square) (c : Quotient p.circle) :
    (Finset.univ.filter (fun a => 0 < classDegree p s c a)).card ≤ k := by
  have h := Finset.card_le_card_of_injOn
    (fun a : (Σ i, Fin (τ i).squares × Fin (τ i).circles) => a.1)
    (s := Finset.univ.filter (fun a => 0 < classDegree p s c a))
    (t := (Finset.univ : Finset (Fin k))) (fun a _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  · simpa using h
  · rintro ⟨i, b₁, e₁⟩ hm₁ ⟨j, b₂, e₂⟩ hm₂ hij
    simp only at hij
    subst hij
    obtain ⟨hs₁, hc₁, -⟩ :=
      classDegree_pos_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
    obtain ⟨hs₂, hc₂, -⟩ :=
      classDegree_pos_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
    have hb : b₁ = b₂ := p.square_injective i b₁ b₂ (Quotient.exact (hs₁.trans hs₂.symm))
    have he : e₁ = e₂ := p.circle_injective i e₁ e₂ (Quotient.exact (hc₁.trans hc₂.symm))
    subst hb
    subst he
    rfl

/-- The degrees in one coordinate class add up to at most `k I`. -/
private theorem sum_classDegree_le (p : TraceOverlapPattern τ) {I : ℕ}
    (hidx : ∀ i s c, (τ i).index s c ≤ I) (s : Quotient p.square) (c : Quotient p.circle) :
    ∑ a, classDegree p s c a ≤ k * I := by
  calc ∑ a, classDegree p s c a
      = ∑ a ∈ Finset.univ.filter (fun a => 0 < classDegree p s c a), classDegree p s c a := by
        rw [Finset.sum_filter_of_ne]
        intro a _ ha
        exact Nat.pos_of_ne_zero ha
    _ ≤ ∑ _ ∈ Finset.univ.filter (fun a => 0 < classDegree p s c a), I := by
        apply Finset.sum_le_sum
        intro a _
        unfold classDegree
        split_ifs
        · exact hidx _ _ _
        · exact Nat.zero_le _
    _ = (Finset.univ.filter (fun a => 0 < classDegree p s c a)).card * I := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k * I := Nat.mul_le_mul_right _ (card_filter_classDegree_pos_le p s c)

/-- A coordinate class with three edges of positive degree sits at a square class with a
middle occurrence. -/
private theorem exists_isMiddle_of_three_le_card (p : TraceOverlapPattern τ)
    (s : Quotient p.square) (c : Quotient p.circle)
    (hbig : 3 ≤ (Finset.univ.filter (fun a => 0 < classDegree p s c a)).card)
    (a : Σ i, Fin (τ i).squares × Fin (τ i).circles) (ha : 0 < classDegree p s c a) :
    ∃ y, Same p y ⟨a.1, .inl a.2.1⟩ ∧ IsMiddle p y := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have h2 := card_class_le_two_of_not_middle p ⟨a.1, .inl a.2.1⟩ hcon
  have hle : (Finset.univ.filter (fun a => 0 < classDegree p s c a)).card ≤
      (Finset.univ.filter (fun y => Same p y ⟨a.1, .inl a.2.1⟩)).card := by
    apply Finset.card_le_card_of_injOn (fun a' : (Σ i, Fin (τ i).squares × Fin (τ i).circles) =>
      (⟨a'.1, .inl a'.2.1⟩ : Occ τ))
    · intro a' ha'
      rw [Finset.mem_coe, Finset.mem_filter] at ha' ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hs' := (classDegree_pos_iff.mp ha'.2).1
      have hs := (classDegree_pos_iff.mp ha).1
      show p.square.r ⟨a'.1, a'.2.1⟩ ⟨a.1, a.2.1⟩
      exact Quotient.exact (hs'.trans hs.symm)
    · rintro ⟨i, b₁, e₁⟩ h₁ ⟨j, b₂, e₂⟩ h₂ h12
      simp only [Sigma.mk.inj_iff] at h12
      obtain ⟨rfl, h⟩ := h12
      have hb : b₁ = b₂ := Sum.inl_injective (eq_of_heq h)
      subst hb
      have hc₁ := (classDegree_pos_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2).2.1
      have hc₂ := (classDegree_pos_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2).2.1
      have he : e₁ = e₂ := p.circle_injective _ e₁ e₂ (Quotient.exact (hc₁.trans hc₂.symm))
      subst he
      rfl
  omega

/-- Edges whose square occurrence satisfies `P` number at most `Δ` per such occurrence. -/
private theorem card_filter_index_pos_le {Δ : ℕ} (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ)
    (P : Occ τ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a : (Σ i, Fin (τ i).squares × Fin (τ i).circles) =>
      P ⟨a.1, .inl a.2.1⟩ ∧ 0 < (τ a.1).index a.2.1 a.2.2)).card ≤
      Δ * (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sigma, Fintype.sum_sigma,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, mul_add, Finset.mul_sum]
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply Finset.sum_le_sum
  intro b _
  by_cases hP : P ⟨i, .inl b⟩
  · simp only [hP, true_and, ite_true, mul_one]
    rw [← Finset.card_filter]
    calc (Finset.univ.filter (fun e => 0 < (τ i).index b e)).card
        ≤ activeDegree (τ i) (.inl b) := by
          unfold activeDegree
          apply Finset.card_le_card_of_injOn Sum.inr
          · intro e he
            rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
            exact ⟨Finset.mem_univ _, show (τ i).index b e ≠ 0 from Nat.pos_iff_ne_zero.mp he.2⟩
          · exact Sum.inr_injective.injOn
      _ ≤ Δ := hdeg i _
  · simp [hP]

/-- Coordinate classes with three or more edges number at most `3Δ` per middle occurrence. -/
private theorem card_big_classes_le (p : TraceOverlapPattern τ) {Δ : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) :
    (Finset.univ.filter (fun sc : Quotient p.square × Quotient p.circle =>
      3 ≤ (Finset.univ.filter (fun a => 0 < classDegree p sc.1 sc.2 a)).card)).card ≤
      3 * Δ * midCount p := by
  have hsub : Finset.univ.filter (fun sc : Quotient p.square × Quotient p.circle =>
      3 ≤ (Finset.univ.filter (fun a => 0 < classDegree p sc.1 sc.2 a)).card) ⊆
      (Finset.univ.filter (fun a : (Σ i, Fin (τ i).squares × Fin (τ i).circles) =>
        (∃ y, Same p y ⟨a.1, .inl a.2.1⟩ ∧ IsMiddle p y) ∧
          0 < (τ a.1).index a.2.1 a.2.2)).image
        (fun a => (Quotient.mk p.square ⟨a.1, a.2.1⟩, Quotient.mk p.circle ⟨a.1, a.2.2⟩)) := by
    intro sc hsc
    have hbig := (Finset.mem_filter.mp hsc).2
    obtain ⟨a, ha⟩ : (Finset.univ.filter (fun a => 0 < classDegree p sc.1 sc.2 a)).Nonempty := by
      rw [← Finset.card_pos]
      omega
    have ha' := (Finset.mem_filter.mp ha).2
    obtain ⟨hs, hc, hpos⟩ := classDegree_pos_iff.mp ha'
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hpos⟩, ?_⟩
    · exact exists_isMiddle_of_three_le_card p sc.1 sc.2 hbig a ha'
    · exact Prod.ext hs hc
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ ≤ Δ * (Finset.univ.filter (fun x : Occ τ => ∃ y, Same p y x ∧ IsMiddle p y)).card :=
        card_filter_index_pos_le hdeg (fun x : Occ τ => ∃ y, Same p y x ∧ IsMiddle p y)
    _ ≤ Δ * (3 * midCount p) := Nat.mul_le_mul_left _ (card_big_occurrences_le p)
    _ = 3 * Δ * midCount p := by ring

/-- Every edge lies in exactly one coordinate class, so the factorial weights of the classes
multiply to those of the shapes. -/
private theorem prod_sqrt_factorial_classDegree_eq (p : TraceOverlapPattern τ) :
    ∏ sc : Quotient p.square × Quotient p.circle,
      ∏ a, Real.sqrt ((classDegree p sc.1 sc.2 a).factorial) =
      ∏ i, Real.sqrt (hermiteFactorialWeight (τ i)) := by
  rw [Finset.prod_comm]
  have h1 : ∀ a : (Σ i, Fin (τ i).squares × Fin (τ i).circles),
      ∏ sc : Quotient p.square × Quotient p.circle,
        Real.sqrt ((classDegree p sc.1 sc.2 a).factorial) =
        Real.sqrt (((τ a.1).index a.2.1 a.2.2).factorial) := by
    intro a
    rw [Fintype.prod_eq_single
      (Quotient.mk p.square ⟨a.1, a.2.1⟩, Quotient.mk p.circle ⟨a.1, a.2.2⟩)]
    · rw [classDegree, ite_eq_left (And.intro rfl rfl)]
    · intro sc hsc
      have h0 : classDegree p sc.1 sc.2 a = 0 := by
        unfold classDegree
        rw [ite_eq_right]
        rintro ⟨h₁, h₂⟩
        exact hsc (Prod.ext h₁.symm h₂.symm)
      rw [h0, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one]
  simp only [h1]
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [hermiteFactorialWeight, Nat.cast_prod, Real.sqrt_prod _ fun _ _ => by positivity,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  rw [Nat.cast_prod, Real.sqrt_prod _ fun _ _ => by positivity]

/-- The Wick count is at most `∏ᵢ √(∏ index!)`, times a loss `((kI)^{kI})^{3Δ}` per middle
occurrence. -/
theorem wickCount_le (p : TraceOverlapPattern τ) {Δ I : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) (hidx : ∀ i s c, (τ i).index s c ≤ I) :
    (wickCount p : ℝ) ≤ (∏ i, Real.sqrt (hermiteFactorialWeight (τ i))) *
      ((((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ)) ^ midCount p := by
  have hM1 : (1 : ℝ) ≤ ((k * I : ℕ) : ℝ) ^ (k * I) := by exact_mod_cast Nat.pow_self_pos
  have hclass : ∀ sc : Quotient p.square × Quotient p.circle,
      (Nat.card (Wick.Pairing (fun x : Σ a, Fin (classDegree p sc.1 sc.2 a) => x.1)) : ℝ) ≤
        (∏ a, Real.sqrt ((classDegree p sc.1 sc.2 a).factorial)) *
          (((k * I : ℕ) : ℝ) ^ (k * I)) ^
            (if 3 ≤ (Finset.univ.filter (fun a => 0 < classDegree p sc.1 sc.2 a)).card
              then 1 else 0) := by
    intro sc
    by_cases hbig : 3 ≤ (Finset.univ.filter (fun a => 0 < classDegree p sc.1 sc.2 a)).card
    · rw [ite_eq_left hbig, pow_one]
      have hN := Wick.pairing_card_le_pow (fun x : Σ a, Fin (classDegree p sc.1 sc.2 a) => x.1)
      simp only [Fintype.card_sigma, Fintype.card_fin] at hN
      have hN' : (Nat.card (Wick.Pairing
          (fun x : Σ a, Fin (classDegree p sc.1 sc.2 a) => x.1)) : ℝ) ≤
          ((k * I : ℕ) : ℝ) ^ (k * I) := by
        rw [← Nat.cast_pow]
        exact Nat.cast_le.mpr (hN.trans (Nat.pow_self_mono (sum_classDegree_le p hidx sc.1 sc.2)))
      exact hN'.trans (le_mul_of_one_le_left (by positivity) (Finset.one_le_prod₀ fun _ _ =>
        Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Nat.factorial_pos _))))
    · rw [ite_eq_right hbig, pow_zero, mul_one]
      exact card_pairing_le_prod_sqrt_factorial _ (by omega)
  have hprod : (wickCount p : ℝ) = ∏ sc : Quotient p.square × Quotient p.circle,
      (Nat.card (Wick.Pairing (fun x : Σ a, Fin (classDegree p sc.1 sc.2 a) => x.1)) : ℝ) := by
    rw [Fintype.prod_prod_type, wickCount, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun s _ => ?_)
    rw [Nat.cast_prod]
  rw [hprod]
  calc _ ≤ ∏ sc : Quotient p.square × Quotient p.circle,
        ((∏ a, Real.sqrt ((classDegree p sc.1 sc.2 a).factorial)) *
          (((k * I : ℕ) : ℝ) ^ (k * I)) ^
            (if 3 ≤ (Finset.univ.filter (fun a => 0 < classDegree p sc.1 sc.2 a)).card
              then 1 else 0)) :=
        Finset.prod_le_prod₀ (fun sc _ => Nat.cast_nonneg _) (fun sc _ => hclass sc)
    _ = (∏ sc : Quotient p.square × Quotient p.circle,
          ∏ a, Real.sqrt ((classDegree p sc.1 sc.2 a).factorial)) *
          (((k * I : ℕ) : ℝ) ^ (k * I)) ^
            (Finset.univ.filter (fun sc : Quotient p.square × Quotient p.circle =>
              3 ≤ (Finset.univ.filter (fun a => 0 < classDegree p sc.1 sc.2 a)).card)).card := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.card_filter]
    _ ≤ (∏ sc : Quotient p.square × Quotient p.circle,
          ∏ a, Real.sqrt ((classDegree p sc.1 sc.2 a).factorial)) *
          (((k * I : ℕ) : ℝ) ^ (k * I)) ^ (3 * Δ * midCount p) := by
        apply mul_le_mul_of_nonneg_left _
          (Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)))
        exact pow_le_pow_right₀ hM1 (card_big_classes_le p hdeg)
    _ = _ := by rw [prod_sqrt_factorial_classDegree_eq, pow_mul]

end EllipsoidFitting.Graph.GeometricWord
