import graph.finite.label.deficit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-! # Pairing limit for independent sample rows

For a fixed finite set of slots, this module computes each centered joint
row moment as the number of independent rows tends to infinity. An arbitrary
weight on row equality partitions can require distinct rows inside each word.
For orthonormal row polynomials, only pairs of the same type contribute. -/

open MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace EllipsoidFitting.Roadmap.RowMoments

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
local instance : Fintype (Setoid I) :=
  Fintype.ofInjective (fun r : Setoid I => fun p : I × I => decide (r.r p.1 p.2))
    (by intro r s h; ext i j; simpa using congrFun h (i,j))
local instance (r : Setoid I) : Fintype (Quotient r) := Fintype.ofFinite _

/-- Assignments of sample rows with the given equality partition are
exactly injections of its quotient into the available row labels. -/
noncomputable def assignments (r : Setoid I) (m : ℕ) :
    (Quotient r ↪ Fin m) ≃ {f : I → Fin m // Setoid.ker f = r} where
  toFun e := ⟨fun i => e (Quotient.mk r i),by
    ext i j
    exact e.injective.eq_iff.trans Quotient.eq⟩
  invFun b :=
    ⟨Quotient.lift b.val (by intro i j h; change (Setoid.ker b.val).r i j; rwa [b.property]),
      by
        rintro ⟨i⟩ ⟨j⟩ h
        apply Quotient.sound
        rw [← b.property]
        exact h⟩
  left_inv e := by ext ⟨i⟩; rfl
  right_inv b := by ext i; rfl

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)

noncomputable def blockMoment (r : Setoid I) : ℝ := by
  classical
  exact ∏ c : Quotient r, ∫ x, ∏ i ∈ Finset.univ.filter (fun i => Quotient.mk r i=c), X i x ∂μ

private theorem embedded_moment (r : Setoid I) {m : ℕ} (e : Quotient r ↪ Fin m) :
    (∫ x : Fin m → Ω, ∏ i, X i (x (e (Quotient.mk r i))) ∂Measure.pi (fun _ => μ)) =
      blockMoment μ X r := by
  classical
  let f := fun i => e (Quotient.mk r i)
  let G := fun (j : Fin m) (y : Ω) => ∏ i ∈ Finset.univ.filter (fun i => f i=j), X i y
  have he (x : Fin m → Ω) : (∏ i, X i (x (f i))) = ∏ j, G j (x j) := by
    rw [← Finset.prod_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ)
      (g:=f) (by simp) (fun i => X i (x (f i)))]
    apply Finset.prod_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  change (∫ x : Fin m → Ω, ∏ i, X i (x (f i)) ∂Measure.pi (fun _ => μ)) = _
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod]
  let U := Finset.univ.image e
  have hU : U ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
  rw [← Finset.prod_subset hU (f:=fun j => ∫ y, G j y ∂μ) (by
    intro j _ hj
    have hz (i : I) : f i ≠ j := fun h => hj (Finset.mem_image.mpr ⟨Quotient.mk r i,Finset.mem_univ _,h⟩)
    simp [G,hz])]
  unfold U
  rw [Finset.prod_image e.injective.injOn]
  simp only [G,f,e.injective.eq_iff, blockMoment]

theorem fixed_assignment_moment {m : ℕ} (f : I → Fin m) :
    (∫ x : Fin m → Ω, ∏ i, X i (x (f i)) ∂Measure.pi (fun _ => μ)) =
      blockMoment μ X (Setoid.ker f) :=
  embedded_moment μ X _ ((assignments (Setoid.ker f) m).symm ⟨f,rfl⟩)

/-- A mask on the equality partition permits arbitrary prescribed
inequalities between sample rows inside each word. -/
theorem row_moment_expansion (m : ℕ) (A : Setoid I → ℝ) :
    (∑ f : I → Fin m, A (Setoid.ker f) *
      ∫ x : Fin m → Ω, ∏ i, X i (x (f i)) ∂Measure.pi (fun _ => μ)) =
    ∑ r : Setoid I, (m.descFactorial (Nat.card (Quotient r)) : ℝ) * (A r * blockMoment μ X r) := by
  classical
  simp_rw [fixed_assignment_moment]
  rw [← Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ)
    (g:=fun f : I → Fin m => Setoid.ker f) (by simp) (fun f => A (Setoid.ker f) * blockMoment μ X (Setoid.ker f))]
  apply Finset.sum_congr rfl
  intro r _
  let U := Finset.univ.filter (fun f : I → Fin m => Setoid.ker f = r)
  have hcard : U.card = m.descFactorial (Nat.card (Quotient r)) := by
    calc _ = Fintype.card {f : I → Fin m // Setoid.ker f = r} := by simp [U,Fintype.card_subtype]
         _ = Fintype.card (Quotient r ↪ Fin m) := Fintype.card_congr (assignments r m).symm
         _ = _ := by rw [Fintype.card_embedding_eq,Fintype.card_fin,Nat.card_eq_fintype_card]
  change (∑ f ∈ U, _) = _
  calc _ = ∑ _f ∈ U, A r * blockMoment μ X r := Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
       _ = _ := by simp [hcard]


private noncomputable def block (r : Setoid I) (c : Quotient r) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => Quotient.mk r i = c)

/-- Every block contains precisely two slots. -/
def IsPairPartition (r : Setoid I) : Prop := ∀ c : Quotient r, (block r c).card = 2

private theorem sum_block_card (r : Setoid I) :
    (∑ c : Quotient r, (block r c).card) = Fintype.card I := by
  classical
  simpa [block] using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset I) (Finset.univ : Finset (Quotient r)) (Quotient.mk r)

omit [IsProbabilityMeasure μ] in
private theorem two_le_blocks (hX : ∀ i, ∫ x, X i x ∂μ = 0)
    (r : Setoid I) (hr : blockMoment μ X r ≠ 0) (c : Quotient r) :
    2 ≤ (block r c).card := by
  classical
  obtain ⟨i,rfl⟩ := Quotient.exists_rep c
  have hi : i ∈ block r (Quotient.mk r i) := by simp [block]
  by_contra h
  have hcard : (block r (Quotient.mk r i)).card = 1 := by
    have := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hcard
  apply hr
  change (∏ c : Quotient r, ∫ x, ∏ k ∈ block r c, X k x ∂μ) = 0
  apply Finset.prod_eq_zero (i := Quotient.mk r i) (Finset.mem_univ _)
  simpa [hj] using hX j

omit [IsProbabilityMeasure μ] in
private theorem block_count_le (hX : ∀ i, ∫ x, X i x ∂μ = 0)
    (r : Setoid I) (hr : blockMoment μ X r ≠ 0) :
    2 * Nat.card (Quotient r) ≤ Fintype.card I := by
  classical
  rw [← sum_block_card r]
  simpa [Nat.card_eq_fintype_card, mul_comm] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Quotient r)))
      (fun c _ => two_le_blocks μ X hX r hr c))

omit [IsProbabilityMeasure μ] in
private theorem pair_iff_block_count (hX : ∀ i, ∫ x, X i x ∂μ = 0)
    (r : Setoid I) (hr : blockMoment μ X r ≠ 0) :
    IsPairPartition r ↔ 2 * Nat.card (Quotient r) = Fintype.card I := by
  classical
  have he : (∑ _c : Quotient r, (2 : ℕ)) = 2 * Nat.card (Quotient r) := by
    simp [Nat.card_eq_fintype_card, mul_comm]
  constructor
  · intro h
    rw [← sum_block_card r, ← he]
    exact Finset.sum_congr rfl (fun c _ => (h c).symm)
  · intro h c
    have hl := two_le_blocks μ X hX r hr
    by_contra hc
    have hs := Finset.sum_lt_sum (s := (Finset.univ : Finset (Quotient r)))
      (fun q _ => hl q) ⟨c, Finset.mem_univ _, (hl c).lt_of_ne (Ne.symm hc)⟩
    rw [sum_block_card, he, h] at hs
    exact (lt_irrefl _ hs)

private theorem ratio_tendsto_one (p : ℕ) :
    Tendsto (fun m => EllipsoidFitting.Graph.finiteLabelRatio m p) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => 1 - EllipsoidFitting.Graph.finiteLabelRatio m p) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_gt_atTop (0 : ℕ)).mono fun m hm =>
      (EllipsoidFitting.Graph.finiteLabelRatio_deficit_le hm p).1)
      ((eventually_gt_atTop (0 : ℕ)).mono fun m hm =>
        (EllipsoidFitting.Graph.finiteLabelRatio_deficit_le hm p).2)
      (tendsto_const_div_atTop_nhds_zero_nat ((p : ℝ)^2))
  simpa using h.const_sub 1

private theorem scaled_descFactorial_lt {p : ℕ} {a : ℝ} (hp : (p : ℝ) < a) :
    Tendsto (fun m : ℕ => (m.descFactorial p : ℝ) / (m : ℝ)^a) atTop (𝓝 0) := by
  have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (ratio_tendsto_one p).mul hpow
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  change EllipsoidFitting.Graph.finiteLabelRatio m p * (m : ℝ)^(-(a-p)) = _
  rw [neg_sub, Real.rpow_sub hm', Real.rpow_natCast]
  unfold EllipsoidFitting.Graph.finiteLabelRatio
  field_simp [hm'.ne', (Real.rpow_pos_of_pos hm' a).ne']

/-- In the centered row sum normalized by the square root of the number of
rows per slot, only pair partitions survive. The mask can impose distinct
row indices within each individual word without changing this limit. -/
theorem row_pairing_limit (A : Setoid I → ℝ) (hX : ∀ i, ∫ x, X i x ∂μ = 0) :
    Tendsto (fun m : ℕ =>
      (∑ f : I → Fin m, A (Setoid.ker f) *
        ∫ x : Fin m → Ω, ∏ i, X i (x (f i)) ∂Measure.pi (fun _ => μ)) /
        (m : ℝ)^((Fintype.card I : ℝ) / 2)) atTop
      (𝓝 (∑ r : Setoid I, if IsPairPartition r then A r * blockMoment μ X r else 0)) := by
  classical
  simp_rw [row_moment_expansion, Finset.sum_div]
  apply tendsto_finsetSum
  intro r _
  by_cases hz : blockMoment μ X r = 0
  · simp [hz]
  have he := pair_iff_block_count μ X hX r hz
  have hl := block_count_le μ X hX r hz
  by_cases hp : IsPairPartition r
  · rw [ite_eq_left hp]
    have ha : ((Fintype.card I : ℝ) / 2) = (Nat.card (Quotient r) : ℝ) := by
      have hc : (2 : ℝ) * Nat.card (Quotient r) = Fintype.card I := by exact_mod_cast he.mp hp
      linarith
    simp only [ha, Real.rpow_natCast]
    simpa only [EllipsoidFitting.Graph.finiteLabelRatio, div_mul_eq_mul_div, one_mul] using
      (ratio_tendsto_one (Nat.card (Quotient r))).mul_const (A r * blockMoment μ X r)
  · rw [ite_eq_right hp]
    have hlt : 2 * Nat.card (Quotient r) < Fintype.card I := lt_of_le_of_ne hl (fun h => hp (he.mpr h))
    have hlt' : (Nat.card (Quotient r) : ℝ) < (Fintype.card I : ℝ) / 2 := by
      have hc : (2 : ℝ) * Nat.card (Quotient r) < Fintype.card I := by exact_mod_cast hlt
      linarith
    simpa only [div_mul_eq_mul_div, zero_mul] using
      (scaled_descFactorial_lt hlt').mul_const (A r * blockMoment μ X r)


section Orthonormal

variable {T : Type*} (F : T → Ω → ℝ)

/-- For an orthonormal row family, a pair partition contributes its
full weight exactly when both slots in each pair have the same type. -/
theorem blockMoment_orthonormal (g : I → T) (r : Setoid I) (hr : IsPairPartition r)
    (hF : ∀ u v, ∫ x, F u x * F v x ∂μ = if u = v then 1 else 0) :
    blockMoment μ (fun i => F (g i)) r = if r ≤ Setoid.ker g then 1 else 0 := by
  classical
  change (∏ c : Quotient r, ∫ x, ∏ i ∈ block r c, F (g i) x ∂μ) = _
  by_cases h : r ≤ Setoid.ker g
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro c _
    obtain ⟨i,j,hij,hb⟩ := Finset.card_eq_two.mp (hr c)
    have hmem (k : I) (hk : k ∈ block r c) : Quotient.mk r k = c := (Finset.mem_filter.mp hk).2
    have hi := hmem i (by simp [hb])
    have hj := hmem j (by simp [hb])
    have hg : g i = g j := h (Quotient.exact (hi.trans hj.symm))
    simp [hb,hij,hF,hg]
  · rw [ite_eq_right h]
    obtain ⟨i,j,hij,hg⟩ : ∃ i j, r.r i j ∧ g i ≠ g j := by
      by_contra! h'
      exact h (fun {i j} hij => h' i j hij)
    have hne : i ≠ j := fun e => hg (congrArg g e)
    let c := Quotient.mk r i
    have hi : i ∈ block r c := by simp [block,c]
    have hj : j ∈ block r c := by simp [block,c,(Quotient.sound hij).symm]
    have hb : block r c = {i,j} := by
      exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
        (by simp [hr c,hne])).symm
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    simp [hb,hne,hF,hg]

/-- The surviving row pairings of an orthonormal family retain the mask
on sample-row equalities and require equality of the row types. -/
theorem orthonormal_pairing_limit (g : I → T) (A : Setoid I → ℝ)
    (h0 : ∀ i, ∫ x, F (g i) x ∂μ = 0)
    (hF : ∀ u v, ∫ x, F u x * F v x ∂μ = if u = v then 1 else 0) :
    Tendsto (fun m : ℕ => (∑ f : I → Fin m, A (Setoid.ker f) *
      ∫ x : Fin m → Ω, ∏ i, F (g i) (x (f i)) ∂Measure.pi (fun _ => μ)) /
      (m : ℝ)^((Fintype.card I : ℝ)/2)) atTop
      (𝓝 (∑ r : Setoid I, if IsPairPartition r ∧ r ≤ Setoid.ker g then A r else 0)) := by
  classical
  convert row_pairing_limit μ (fun i => F (g i)) A h0 using 3
  rename_i r _
  by_cases hr : IsPairPartition r
  · rw [ite_eq_left hr, blockMoment_orthonormal μ F g r hr hF]
    by_cases ht : r ≤ Setoid.ker g <;> simp [hr,ht]
  · simp [hr]

end Orthonormal


section Pairings

/-- A fixed-point-free involution of the set of slots. -/
abbrev Matching (I : Type*) := {p : Equiv.Perm I // ∀ i, p i ≠ i ∧ p (p i) = i}

private theorem exists_unique_partner {r : Setoid I} (h : IsPairPartition r) (i : I) :
    ∃! j, j ≠ i ∧ r.r i j := by
  classical
  let c := Quotient.mk r i
  obtain ⟨a,b,hab,hb⟩ := Finset.card_eq_two.mp (h c)
  have mem (j : I) : j ∈ block r c ↔ r.r i j := by
    change (_ ∈ Finset.univ.filter _) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,c,Quotient.eq]
    exact ⟨r.symm,r.symm⟩
  have hi := (mem i).mpr (r.refl _)
  rw [hb,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hia | hib
  · subst a
    refine ⟨b,⟨Ne.symm hab,(mem b).mp (by simp [hb])⟩,?_⟩
    intro z hz
    have hm := (mem z).mpr hz.2
    simpa [hb,hz.1] using hm
  · subst b
    refine ⟨a,⟨hab,(mem a).mp (by simp [hb])⟩,?_⟩
    intro z hz
    have hm := (mem z).mpr hz.2
    simpa [hb,hz.1] using hm

private noncomputable def toMatching (r : {r : Setoid I // IsPairPartition r}) : Matching I := by
  classical
  let q := fun i => (exists_unique_partner r.property i).exists.choose
  have hq (i : I) : q i ≠ i ∧ r.val.r i (q i) := (exists_unique_partner r.property i).exists.choose_spec
  have invol (i : I) : q (q i) = i :=
    (exists_unique_partner r.property (q i)).unique (hq _) ⟨Ne.symm (hq i).1,r.val.symm (hq i).2⟩
  exact ⟨⟨q,q,invol,invol⟩,fun i => ⟨(hq i).1,invol i⟩⟩

private theorem toMatching_related (r : {r : Setoid I // IsPairPartition r}) (i : I) :
    r.val.r i ((toMatching r).val i) := (exists_unique_partner r.property i).exists.choose_spec.2

private def matchingRel (p : Matching I) : Setoid I where
  r i j := i = j ∨ p.val i = j
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro i j h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (p.property i).2
    trans := by
      intro i j k h₁ h₂
      rcases h₁ with rfl | rfl
      · exact h₂
      rcases h₂ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (p.property i).2.symm }

private theorem matchingRel_pairs (p : Matching I) : IsPairPartition (matchingRel p) := by
  classical
  intro c
  obtain ⟨i,rfl⟩ := Quotient.exists_rep c
  have he : block (matchingRel p) (Quotient.mk _ i) = {i,p.val i} := by
    ext j
    change j ∈ Finset.univ.filter _ ↔ _
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ,true_and,Quotient.eq]
    change (j = i ∨ p.val j = i) ↔ j = i ∨ j = p.val i
    have hh : p.val j = i ↔ j = p.val i := ⟨fun e => by rw [← e,(p.property j).2], fun e => by rw [e,(p.property i).2]⟩
    rw [hh]
  simp [he,Ne.symm (p.property i).1]

/-- Erasing the ordering within every pair gives an equivalence with
partitions into blocks of size two. -/
noncomputable def matchingEquiv : {r : Setoid I // IsPairPartition r} ≃ Matching I where
  toFun := toMatching
  invFun p := ⟨matchingRel p, matchingRel_pairs p⟩
  left_inv r := by
    apply Subtype.ext
    ext i j
    change (i = j ∨ (toMatching r).val i = j) ↔ r.val.r i j
    constructor
    · rintro (rfl | rfl)
      · exact r.val.refl _
      · exact toMatching_related r i
    · intro h
      by_cases e : i = j
      · exact Or.inl e
      · exact Or.inr ((exists_unique_partner r.property i).unique
          ⟨((toMatching r).property i).1,toMatching_related r i⟩ ⟨Ne.symm e,h⟩)
  right_inv p := by
    apply Subtype.ext
    ext i
    let r := (⟨matchingRel p,matchingRel_pairs p⟩ : {r : Setoid I // IsPairPartition r})
    exact (exists_unique_partner r.property i).unique
      ⟨((toMatching r).property i).1,toMatching_related r i⟩
      ⟨(p.property i).1,Or.inr rfl⟩

theorem matching_preserves_types {T : Type*} (g : I → T)
    (r : {r : Setoid I // IsPairPartition r}) :
    r.val ≤ Setoid.ker g ↔ ∀ i, g i = g ((matchingEquiv r).val i) := by
  constructor
  · intro h i
    exact h (toMatching_related r i)
  · intro h i j hij
    by_cases he : i = j
    · exact congrArg g he
    · have hj := (exists_unique_partner r.property i).unique
        ⟨((toMatching r).property i).1,toMatching_related r i⟩ ⟨Ne.symm he,hij⟩
      change g i = g j
      exact (h i).trans (congrArg g hj)

end Pairings


section Words

variable {H : Type*} [Fintype H] (U : H → Type*) [∀ h, Fintype (U h)]
variable (Y : (Σ h, U h) → Ω → ℝ)

/-- An individual word uses distinct sample rows at all of its slots.
Distinct words can use the same row. -/
def AdmissibleRows (r : Setoid (Σ h, U h)) : Prop :=
  ∀ h (i j : U h), r.r ⟨h,i⟩ ⟨h,j⟩ → i = j

private def wordAssignments (m : ℕ) :
    ((h : H) → U h ↪ Fin m) ≃ {f : (Σ h, U h) → Fin m // AdmissibleRows U (Setoid.ker f)} where
  toFun s := ⟨fun z => s z.1 z.2, fun h _ _ e => (s h).injective e⟩
  invFun f h := ⟨fun i => f.val ⟨h,i⟩, fun {i j} => f.property h i j⟩
  left_inv f := by ext; rfl
  right_inv f := by ext; rfl

/-- Expanding a product of row-injective word sums gives the equality
mask used in the row-partition limit. -/
theorem word_moment_expansion (m : ℕ)
    (hint : ∀ f : (Σ h, U h) → Fin m, Integrable
      (fun x : Fin m → Ω => ∏ z, Y z (x (f z))) (Measure.pi (fun _ => μ))) :
    (∫ x : Fin m → Ω, ∏ h : H, ∑ e : U h ↪ Fin m, ∏ i : U h, Y ⟨h,i⟩ (x (e i))
      ∂Measure.pi (fun _ => μ)) =
      ∑ f : (Σ h, U h) → Fin m, (if AdmissibleRows U (Setoid.ker f) then (1 : ℝ) else 0) *
        ∫ x : Fin m → Ω, ∏ z, Y z (x (f z)) ∂Measure.pi (fun _ => μ) := by
  classical
  let T := fun (f : (Σ h, U h) → Fin m) (x : Fin m → Ω) => ∏ z, Y z (x (f z))
  have he (x : Fin m → Ω) : (∏ h : H, ∑ e : U h ↪ Fin m, ∏ i : U h, Y ⟨h,i⟩ (x (e i))) =
      ∑ s : ((h : H) → U h ↪ Fin m), T ((wordAssignments U m) s).val x := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro s _
    exact (Fintype.prod_sigma (fun z : (Σ h, U h) => Y z (x (s z.1 z.2)))).symm
  simp_rw [he]
  rw [integral_finsetSum _ (fun s _ => hint _)]
  rw [(wordAssignments U m).sum_comp (fun s => ∫ x, T s.val x ∂Measure.pi (fun _ => μ))]
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (p:=fun f : (Σ h, U h) → Fin m => AdmissibleRows U (Setoid.ker f))
    (Finset.univ.filter (fun f : (Σ h, U h) → Fin m => AdmissibleRows U (Setoid.ker f)))
    (fun f => by simp only [Finset.mem_filter,Finset.mem_univ,true_and])
    (fun f => ∫ x, T f x ∂Measure.pi (fun _ => μ))).symm

end Words


section Count

variable {T : Type*} (g : I → T)

/-- Pairings that match equal row types. -/
abbrev CompatibleMatching := {p : Matching I // ∀ i, g i = g (p.val i)}

private theorem sum_matching_count :
    (∑ r : Setoid I, if IsPairPartition r ∧ r ≤ Setoid.ker g then (1 : ℝ) else 0) =
      Nat.card (CompatibleMatching g) := by
  classical
  let e : {r : Setoid I // IsPairPartition r ∧ r ≤ Setoid.ker g} ≃ CompatibleMatching g :=
    (Equiv.subtypeSubtypeEquivSubtypeInter IsPairPartition (fun r : Setoid I => r ≤ Setoid.ker g)).symm.trans
      (Equiv.subtypeEquiv matchingEquiv (fun r => matching_preserves_types g r))
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

end Count

section CountWords

variable {H T : Type*} [Fintype H] (U : H → Type*) [∀ h, Fintype (U h)]
variable (g : (Σ h, U h) → T) (F : T → Ω → ℝ)

/-- The normalized mixed moment of row-injective words with centered
orthonormal, pairwise distinct types inside each word. Its limit is
the number of fixed-point-free involutions matching equal types.
The word sizes can vary from word to word. -/
theorem word_wick_limit
    (hg : ∀ h, Function.Injective (fun u : U h => g ⟨h,u⟩))
    (h0 : ∀ i, ∫ x, F (g i) x ∂μ = 0)
    (hF : ∀ u v, ∫ x, F u x * F v x ∂μ = if u = v then 1 else 0)
    (hint : ∀ m (f : (Σ h, U h) → Fin m), Integrable
      (fun x : Fin m → Ω => ∏ z, F (g z) (x (f z))) (Measure.pi (fun _ => μ))) :
    Tendsto (fun m : ℕ => (∫ x : Fin m → Ω, ∏ h : H, ∑ e : U h ↪ Fin m,
      ∏ i : U h, F (g ⟨h,i⟩) (x (e i)) ∂Measure.pi (fun _ => μ)) /
      (m : ℝ)^((Fintype.card (Σ h, U h) : ℝ)/2)) atTop
      (𝓝 (Nat.card (CompatibleMatching g) : ℝ)) := by
  classical
  simp_rw [word_moment_expansion μ U (fun z => F (g z)) _ (hint _)]
  rw [← sum_matching_count g]
  have hlim := orthonormal_pairing_limit μ F g
    (fun r => if AdmissibleRows U r then 1 else 0) h0 hF
  have he (r : Setoid (Σ h, U h)) :
      (if IsPairPartition r ∧ r ≤ Setoid.ker g then (if AdmissibleRows U r then (1 : ℝ) else 0) else 0)
        = if IsPairPartition r ∧ r ≤ Setoid.ker g then 1 else 0 := by
    by_cases h : IsPairPartition r ∧ r ≤ Setoid.ker g
    · have ha : AdmissibleRows U r := fun i u v e => hg i (h.2 e)
      simp [h,ha]
    · simp [h]
  simp only [he] at hlim
  apply hlim.congr'
  refine .of_forall fun m => ?_
  congr! 5

end CountWords


section Reindex

variable {J T : Type*}

/-- Simultaneous relabeling of all slots preserves the admissible
involutions and their matching of row types. -/
noncomputable def compatibleMatchingCongr (e : I ≃ J) (g : J → T) :
    CompatibleMatching (g ∘ e) ≃ CompatibleMatching g := by
  let M : Matching I ≃ Matching J :=
    Equiv.subtypeEquiv e.permCongr (fun p => by
      constructor
      · intro h y
        obtain ⟨i,rfl⟩ := e.surjective y
        simpa [Equiv.permCongr_apply] using
          And.intro (show e (p i) ≠ e i from fun he => (h i).1 (e.injective he))
            (congrArg e (h i).2)
      · intro h i
        have hi := h (e i)
        simpa [Equiv.permCongr_apply] using hi)
  refine Equiv.subtypeEquiv M (fun p => ?_)
  constructor
  · intro h y
    obtain ⟨i,rfl⟩ := e.surjective y
    simpa [M,Equiv.permCongr_apply] using h i
  · intro h i
    simpa [M,Equiv.permCongr_apply] using h (e i)

theorem constant_word_wick_limit {H V : Type*} [Fintype H] [Fintype V]
    (g : H × V → T) (F : T → Ω → ℝ)
    (hg : ∀ h, Function.Injective (fun v => g (h,v)))
    (h0 : ∀ i, ∫ x, F (g i) x ∂μ = 0)
    (hF : ∀ u v, ∫ x, F u x * F v x ∂μ = if u = v then 1 else 0)
    (hint : ∀ m (f : H × V → Fin m), Integrable
      (fun x : Fin m → Ω => ∏ z, F (g z) (x (f z))) (Measure.pi (fun _ => μ))) :
    Tendsto (fun m : ℕ => (∫ x : Fin m → Ω, ∏ h : H, ∑ e : V ↪ Fin m,
      ∏ i : V, F (g (h,i)) (x (e i)) ∂Measure.pi (fun _ => μ)) /
      (m : ℝ)^((Fintype.card H : ℝ)*Fintype.card V/2)) atTop
      (𝓝 (Nat.card (CompatibleMatching g) : ℝ)) := by
  let e := Equiv.sigmaEquivProd H V
  have h := word_wick_limit μ (fun _ : H => V) (g ∘ e) F hg (fun z => h0 (e z)) hF
    (fun m f => by
      have hprod (x : Fin m → Ω) : (∏ z, F ((g ∘ e) z) (x (f z))) =
          ∏ y : H × V, F (g y) (x (f (e.symm y))) := by
        rw [← e.prod_comp (fun y => F (g y) (x (f (e.symm y))))]
        simp
      simp_rw [hprod]
      exact hint m _)
  rw [Nat.card_congr (compatibleMatchingCongr e g)] at h
  simpa [e,Equiv.sigmaEquivProd,Fintype.card_sigma] using h

end Reindex

end EllipsoidFitting.Roadmap.RowMoments
