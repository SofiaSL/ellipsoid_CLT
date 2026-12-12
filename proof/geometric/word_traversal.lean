import proof.geometric.word_count
import proof.geometric.word_basic

/-!
# Word traversal

This module collects the following parts, each in its own section:

- `word_branch_count`
- `word_traversal`: Generic geometric word bound: traversal surgery
-/

/-! ## `word_branch_count` -/

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted
open OriginalEstimatesProof
variable {k : ℕ} {τ : Fin k → BipartiteShape}

/-- Positive vertex costs that dominate the actual branching. The factor two at squares is
paid by the square-class normalization in the word count. -/
structure BranchWeights {σ : BipartiteShape} (T : Traversal σ) where
  weight : σ.Vertex → ℕ
  positive : ∀ x, 1 ≤ weight x
  branching_le : ∀ x, T.branching x ≤ weight x * (if x.isLeft then 2 else 1)

noncomputable def BranchWeights.factor {σ : BipartiteShape} {T : Traversal σ}
    (W : BranchWeights T) : ℕ := ∏ x,W.weight x

private theorem prod_laterFrom_le_weight_mul_two_pow {σ : BipartiteShape}
    (T : Traversal σ) (W : BranchWeights T) (E : Finset σ.Vertex)
    (hE : ∀v∈E,v∉T.roots) :
    ∏ v∈E,T.laterFrom v ≤ W.factor *
      2 ^ ((E.image T.parent).filter (fun w => w.isLeft)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := E) (t := E.image T.parent) (g := T.parent)
    (fun v hv => Finset.mem_image_of_mem T.parent hv) T.laterFrom]
  calc ∏ w∈E.image T.parent,∏ v∈E with T.parent v=w,T.laterFrom v
      ≤ ∏ w∈E.image T.parent,T.branching w := by
        refine Finset.prod_le_prod (fun w _ => ?_)
        refine T.prod_laterFrom_children_le w _ (fun v hv => ?_)
        rw [Finset.mem_filter] at hv
        exact ⟨hE v hv.1,hv.2⟩
    _ ≤ ∏ w∈E.image T.parent,(W.weight w*(if w.isLeft then 2 else 1)) :=
        Finset.prod_le_prod fun w _ => W.branching_le w
    _ = (∏ w∈E.image T.parent,W.weight w)*
        2 ^ ((E.image T.parent).filter (fun w => w.isLeft)).card := by
        rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.prod_le_prod_of_subset_of_one_le
        (Finset.subset_univ _) (fun x _ _ => W.positive x))

/-- The small-edge choices retain the actual vertex costs. -/
theorem prod_laterFrom_edgeSmall_le (p : TraceOverlapPattern τ)
    (T : ∀i,Traversal (τ i)) (W : ∀i,BranchWeights (T i)) :
    ∏ x∈Finset.univ.filter (fun x : Occ τ => letter p T x=.edgeSmall),
      (T x.1).laterFrom x.2 ≤
    2 ^ Nat.card (Quotient p.square) * ∏ i,(W i).factor := by
  let E : ∀i,Finset (τ i).Vertex := fun i =>
    Finset.univ.filter (fun v : (τ i).Vertex => letter p T ⟨i,v⟩=.edgeSmall)
  have hE : ∀i,∀v∈E i,letter p T ⟨i,v⟩=.edgeSmall := fun i v hv =>
    (Finset.mem_filter.mp hv).2
  have h1 : ∏ x∈Finset.univ.filter (fun x : Occ τ => letter p T x=.edgeSmall),
      (T x.1).laterFrom x.2 = ∏ i,∏ v∈E i,(T i).laterFrom v := by
    rw [Finset.prod_filter,Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ => (Finset.prod_filter _ _).symm
  rw [h1]
  have hsq : ∑ i,(((E i).image (T i).parent).filter (fun w => w.isLeft)).card ≤
      Nat.card (Quotient p.square) := by
    rw [← Finset.card_sigma]
    apply GeometricWord.card_le_nat_card_quotient_square T
    rintro ⟨i,w⟩ hu
    simp only [Finset.mem_sigma,Finset.mem_univ,true_and,Finset.mem_filter,
      Finset.mem_image] at hu
    obtain ⟨⟨v,hv,hpv⟩,hleft⟩ := hu
    subst hpv
    have hx := hE i v hv
    exact ⟨hleft,old_parent_of_edgeSeen p T (edgeSeen_of_letter p T (Or.inl hx)).2.2,
      fun hb => by simpa [hx] using (letter_eq_edgeBig_iff (Or.inl hx)).mpr hb⟩
  calc ∏ i,∏ v∈E i,(T i).laterFrom v
      ≤ ∏ i,((W i).factor *
        2 ^ (((E i).image (T i).parent).filter (fun w => w.isLeft)).card) := by
        refine Finset.prod_le_prod fun i _ => ?_
        exact prod_laterFrom_le_weight_mul_two_pow (T i) (W i) (E i)
          (fun v hv => (edgeSeen_of_letter p T (Or.inl (hE i v hv))).1)
    _ = (∏ i,(W i).factor)*
        2 ^ (∑ i,(((E i).image (T i).parent).filter (fun w => w.isLeft)).card) := by
        rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    _ ≤ (∏ i,(W i).factor)*2 ^ Nat.card (Quotient p.square) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hsq)
    _ = _ := mul_comm _ _

/-- For a word with active degrees `≤ Δ`, `1/4 ≤ γ ≤ 1` and a pattern with repeated edge classes and
`M` middle occurrences, the weighted choice bound retains `∏ᵢ (W i).factor`. The factor two
per square is paid by the square-class normalization; the remaining losses depend on middle
occurrences and roots. -/
theorem weighted_choiceBound_le {p : TraceOverlapPattern τ} (hp : EdgeRepeats p)
    (T : ∀ i, Traversal (τ i)) (W : ∀i,BranchWeights (T i))
    {Δ : ℕ} (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ)
    {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1) :
    (γ / 2) ^ Nat.card (Quotient p.square) * (∏ x, (choiceBound T Δ (letter p T) x : ℝ)) ≤
      (8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * Fintype.card (Occ τ)) ^ midCount p *
        γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
        ((∏ i, (W i).factor : ℕ) : ℝ) *
        (Fintype.card (Occ τ) : ℝ) ^ rootCount T := by
  classical
  -- the product of the choice bounds, letter by letter
  have hfac : ∀ x, choiceBound T Δ (letter p T) x =
      (if letter p T x = .edgeSmall then (T x.1).laterFrom x.2 else 1) *
        (if letter p T x = .edgeBig then Δ * k else 1) *
        (if letter p T x = .skip then Fintype.card (Occ τ) else 1) := by
    intro x
    unfold choiceBound
    cases letter p T x <;> simp
  have hprod : ∏ x, choiceBound T Δ (letter p T) x =
      (∏ x ∈ Finset.univ.filter (fun x : Occ τ => letter p T x = .edgeSmall),
          (T x.1).laterFrom x.2) *
        (Δ * k) ^ (Finset.univ.filter (fun x : Occ τ => letter p T x = .edgeBig)).card *
        Fintype.card (Occ τ) ^
          (Finset.univ.filter (fun x : Occ τ => letter p T x = .skip)).card := by
    rw [Finset.prod_congr rfl (fun x _ => hfac x), Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter, ← Finset.prod_filter,
      Finset.prod_const, Finset.prod_const]
  -- the exponents of the `edgeBig` and `skip` factors
  have hM_le : midCount p ≤ Fintype.card (Occ τ) := Finset.card_le_univ _
  have hD : (Δ * k) ^ (Finset.univ.filter (fun x : Occ τ => letter p T x = .edgeBig)).card ≤
      (Δ * k) ^ (3 * Δ * midCount p) := by
    have heB := card_edgeBig_le (p := p) T hdeg
    rcases Nat.eq_zero_or_pos (Δ * k) with hD0 | hD0
    · have h0 : 3 * Δ * midCount p = 0 := by
        rcases Nat.mul_eq_zero.mp hD0 with hΔ | hk
        · rw [hΔ, Nat.mul_zero, Nat.zero_mul]
        · have hM0 : midCount p = 0 := by
            unfold midCount
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _
            exact absurd x.1.isLt (by omega)
          rw [hM0, Nat.mul_zero]
      rw [h0] at heB ⊢
      rw [Nat.le_zero.mp heB]
    · exact Nat.pow_le_pow_right hD0 heB
  have hn : Fintype.card (Occ τ) ^
        (Finset.univ.filter (fun x : Occ τ => letter p T x = .skip)).card ≤
      Fintype.card (Occ τ) ^ (midCount p + rootCount T) := by
    have hsk := card_skip_le hp T
    rcases Nat.eq_zero_or_pos (Fintype.card (Occ τ)) with hn0 | hn0
    · have hM0 : midCount p + rootCount T = 0 := by
        have := rootCount_le_card T
        omega
      rw [hM0] at hsk ⊢
      rw [Nat.le_zero.mp hsk]
    · exact Nat.pow_le_pow_right hn0 hsk
  have hnat : ∏ x, choiceBound T Δ (letter p T) x ≤
      2 ^ Nat.card (Quotient p.square) * (∏ i, (W i).factor) *
        (Δ * k) ^ (3 * Δ * midCount p) * Fintype.card (Occ τ) ^ (midCount p + rootCount T) := by
    rw [hprod]
    exact Nat.mul_le_mul (Nat.mul_le_mul (prod_laterFrom_edgeSmall_le _ T W) hD) hn
  have hreal : (∏ x, (choiceBound T Δ (letter p T) x : ℝ)) ≤
      (2 : ℝ) ^ Nat.card (Quotient p.square) *
        ((∏ i, (W i).factor : ℕ) : ℝ) *
        ((Δ * k : ℕ) : ℝ) ^ (3 * Δ * midCount p) *
        (Fintype.card (Occ τ) : ℝ) ^ (midCount p + rootCount T) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  -- the square weights: `γ^S ≤ 8^M γ^(Σ squares / 2)`
  have hγ0 : 0 < γ := by linarith
  have hkey : γ ^ Nat.card (Quotient p.square) ≤
      8 ^ midCount p * γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) := by
    have hsq := sum_squares_le p
    have hs0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
    have hs2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
    have hs1 : Real.sqrt γ ≤ 1 := by nlinarith
    have hshalf : 1 / 2 ≤ Real.sqrt γ := by nlinarith
    have hrpow : γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) =
        Real.sqrt γ ^ (∑ i, (τ i).squares) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hγ0.le]
      congr 1
      ring
    have h3 : (1 / 8 : ℝ) ≤ Real.sqrt γ ^ 3 := by
      calc (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
        _ ≤ Real.sqrt γ ^ 3 := pow_le_pow_left₀ (by norm_num) hshalf 3
    have h4 : (1 / 8 : ℝ) ^ midCount p ≤ (Real.sqrt γ ^ 3) ^ midCount p :=
      pow_le_pow_left₀ (by norm_num) h3 _
    have h5 : Real.sqrt γ ^ (2 * Nat.card (Quotient p.square) + 3 * midCount p) ≤
        Real.sqrt γ ^ (∑ i, (τ i).squares) := pow_le_pow_of_le_one hs0 hs1 hsq
    have h6 : Real.sqrt γ ^ (2 * Nat.card (Quotient p.square) + 3 * midCount p) =
        γ ^ Nat.card (Quotient p.square) * (Real.sqrt γ ^ 3) ^ midCount p := by
      rw [pow_add, pow_mul, pow_mul, hs2]
    have h8 : (8 : ℝ) ^ midCount p * (1 / 8) ^ midCount p = 1 := by
      rw [← mul_pow]; norm_num
    rw [hrpow]
    calc γ ^ Nat.card (Quotient p.square)
        = 8 ^ midCount p * (γ ^ Nat.card (Quotient p.square) * (1 / 8 : ℝ) ^ midCount p) := by
          rw [mul_left_comm, h8, mul_one]
      _ ≤ 8 ^ midCount p *
            (γ ^ Nat.card (Quotient p.square) * (Real.sqrt γ ^ 3) ^ midCount p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity))
            (by positivity)
      _ = 8 ^ midCount p *
            Real.sqrt γ ^ (2 * Nat.card (Quotient p.square) + 3 * midCount p) := by
          rw [h6]
      _ ≤ 8 ^ midCount p * Real.sqrt γ ^ (∑ i, (τ i).squares) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
  have hS2 : (γ / 2) ^ Nat.card (Quotient p.square) * (2 : ℝ) ^ Nat.card (Quotient p.square) =
      γ ^ Nat.card (Quotient p.square) := by
    rw [← mul_pow, div_mul_cancel₀ γ two_ne_zero]
  calc (γ / 2) ^ Nat.card (Quotient p.square) * (∏ x, (choiceBound T Δ (letter p T) x : ℝ))
      ≤ (γ / 2) ^ Nat.card (Quotient p.square) *
          ((2 : ℝ) ^ Nat.card (Quotient p.square) *
            ((∏ i, (W i).factor : ℕ) : ℝ) *
            ((Δ * k : ℕ) : ℝ) ^ (3 * Δ * midCount p) *
            (Fintype.card (Occ τ) : ℝ) ^ (midCount p + rootCount T)) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = γ ^ Nat.card (Quotient p.square) *
          (((∏ i, (W i).factor : ℕ) : ℝ) *
            ((Δ * k : ℕ) : ℝ) ^ (3 * Δ * midCount p) *
            (Fintype.card (Occ τ) : ℝ) ^ (midCount p + rootCount T)) := by
        rw [← hS2]; ring
    _ ≤ (8 ^ midCount p * γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2)) *
          (((∏ i, (W i).factor : ℕ) : ℝ) *
            ((Δ * k : ℕ) : ℝ) ^ (3 * Δ * midCount p) *
            (Fintype.card (Occ τ) : ℝ) ^ (midCount p + rootCount T)) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = (8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * Fintype.card (Occ τ)) ^ midCount p *
          γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
          ((∏ i, (W i).factor : ℕ) : ℝ) *
          (Fintype.card (Occ τ) : ℝ) ^ rootCount T := by
        rw [pow_add, mul_pow, mul_pow, ← pow_mul]; ring

/-- **The weighted pattern count.** For a word with active degrees `≤ Δ` and `1/4 ≤ γ ≤ 1`, the
patterns with repeated edge classes and `M` middle occurrences, weighted by `γ/2` per square class,
sum to at most `countLoss^M γ^(Σ squares / 2) (∏ᵢ (W i).factor) ((4N+1)N)^R`, with `N` the
number of occurrences and `R` the number of roots. -/
theorem sum_edgeRepeats_midCount_le (T : ∀ i, Traversal (τ i))
    (W : ∀i,BranchWeights (T i)) {Δ : ℕ}
    (hdeg : ∀ i x, activeDegree (τ i) x ≤ Δ) {γ : ℝ} (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 1)
    (M : ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M),
        (γ / 2) ^ Nat.card (Quotient p.square) ≤
      countLoss k (Fintype.card (Occ τ)) Δ ^ M *
        γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
        ((∏ i, (W i).factor : ℕ) : ℝ) *
        ((4 * (Fintype.card (Occ τ) : ℝ) + 1) * Fintype.card (Occ τ)) ^ rootCount T := by
  classical
  set F := Finset.univ.filter
    (fun p : TraceOverlapPattern τ => EdgeRepeats p ∧ midCount p = M)
  set B : ℝ := (8 * ((Δ * k : ℕ) : ℝ) ^ (3 * Δ) * Fintype.card (Occ τ)) ^ M *
      γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
      ((∏ i, (W i).factor : ℕ) : ℝ) *
      (Fintype.card (Occ τ) : ℝ) ^ rootCount T with hB
  have hB0 : 0 ≤ B := by positivity
  -- each letter fiber contributes at most `B`
  have hfib : ∀ ℓ ∈ F.image (fun p => letter p T),
      ∑ p ∈ F.filter (fun p => letter p T = ℓ), (γ / 2) ^ Nat.card (Quotient p.square) ≤ B := by
    intro ℓ hℓ
    obtain ⟨p₀, hp₀F, hp₀ℓ⟩ := Finset.mem_image.mp hℓ
    have hp₀ : EdgeRepeats p₀ ∧ midCount p₀ = M := (Finset.mem_filter.mp hp₀F).2
    have hS : ∀ p ∈ F.filter (fun p => letter p T = ℓ),
        (γ / 2) ^ Nat.card (Quotient p.square) = (γ / 2) ^ Nat.card (Quotient p₀.square) := by
      intro p hp
      have hpℓ : letter p T = ℓ := (Finset.mem_filter.mp hp).2
      rw [card_square_classes_eq p T, card_square_classes_eq p₀ T, hpℓ, hp₀ℓ]
    rw [Finset.sum_congr rfl hS, Finset.sum_const, nsmul_eq_mul]
    have hcard : (F.filter (fun p => letter p T = ℓ)).card ≤ ∏ x, choiceBound T Δ ℓ x := by
      refine le_trans (Finset.card_le_card ?_) (card_letter_fiber_le T hdeg ℓ)
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpF : EdgeRepeats p ∧ midCount p = M := (Finset.mem_filter.mp hp.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpF.1, hp.2⟩
    have hw := weighted_choiceBound_le hp₀.1 T W hdeg hγ hγ1
    rw [hp₀.2, hp₀ℓ] at hw
    calc ((F.filter (fun p => letter p T = ℓ)).card : ℝ) *
          (γ / 2) ^ Nat.card (Quotient p₀.square)
        ≤ (∏ x, (choiceBound T Δ ℓ x : ℝ)) * (γ / 2) ^ Nat.card (Quotient p₀.square) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Nat.cast_prod]
          exact_mod_cast hcard
      _ = (γ / 2) ^ Nat.card (Quotient p₀.square) * (∏ x, (choiceBound T Δ ℓ x : ℝ)) :=
          mul_comm _ _
      _ ≤ B := hw
  calc ∑ p ∈ F, (γ / 2) ^ Nat.card (Quotient p.square)
      = ∑ ℓ ∈ F.image (fun p => letter p T),
          ∑ p ∈ F.filter (fun p => letter p T = ℓ), (γ / 2) ^ Nat.card (Quotient p.square) :=
        (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ _ℓ ∈ F.image (fun p => letter p T), B := Finset.sum_le_sum hfib
    _ = ((F.image (fun p => letter p T)).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((4 * Fintype.card (Occ τ) + 1) ^ ((4 * Δ + 1) * M + rootCount T) : ℕ) : ℝ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact_mod_cast card_letter_image_le T hdeg M
    _ = countLoss k (Fintype.card (Occ τ)) Δ ^ M *
          γ ^ (((∑ i, (τ i).squares : ℕ) : ℝ) / 2) *
          ((∏ i, (W i).factor : ℕ) : ℝ) *
          ((4 * (Fintype.card (Occ τ) : ℝ) + 1) * Fintype.card (Occ τ)) ^ rootCount T := by
        have hX : (((4 * Fintype.card (Occ τ) + 1) ^ ((4 * Δ + 1) * M + rootCount T) : ℕ) : ℝ) =
            ((4 * (Fintype.card (Occ τ) : ℝ) + 1) ^ (4 * Δ + 1)) ^ M *
              (4 * (Fintype.card (Occ τ) : ℝ) + 1) ^ rootCount T := by
          rw [pow_add, pow_mul]; norm_cast
        have alg : ∀ X Z Y N G Fc : ℝ,
            X ^ M * Z ^ rootCount T * ((8 * Y * N) ^ M * G * Fc * N ^ rootCount T) =
              (X * 8 * Y * N) ^ M * G * Fc * (Z * N) ^ rootCount T := by
          intro X Z Y N G Fc; ring
        rw [hB, hX]
        unfold countLoss
        exact alg _ _ _ _ _ _


end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end

/-! ## `word_traversal` -/

section

/-!
# Generic geometric word bound: traversal surgery

Tools to build forest traversals of modified shapes. `exceptionalCount_le_of_dominated` compares
two traversals vertex by vertex. `Traversal.transfer` carries a traversal of `τ` to a shape `σ`
obtained by deleting vertices, adding and deleting edges, changing indices and adding vertices:
old vertices keep rank and parent (or become roots when the parent edge died), new vertices are
ranked last. Only new vertices and old endpoints of new edges can become exceptional
(`transfer_exceptionalCount_le`), and only orphans and parentless new vertices become roots
(`transfer_roots_card_le`).
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GeometricWord

namespace Traversal

variable {τ σ : BipartiteShape}

/-- Squares are exceptional above branching two, circles above branching one. -/
def threshold : τ.Vertex → ℕ
  | .inl _ => 2
  | .inr _ => 1

theorem isExceptional_iff (T : Traversal τ) (u : τ.Vertex) :
    T.IsExceptional u ↔ threshold u < T.branching u := by
  cases u <;> rfl

/-- A vertex with at most `threshold` later neighbors is not exceptional. -/
theorem not_isExceptional_of_laterDegree_le (T : Traversal τ) (u : τ.Vertex)
    (h : T.laterDegree u ≤ threshold u) : ¬T.IsExceptional u := by
  rw [isExceptional_iff, not_lt]
  unfold branching
  rcases Nat.lt_or_ge (T.laterDegree u) (T.childCount u) with hlt | hge
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    exact Nat.zero_le _
  · have h1 : (T.laterDegree u).descFactorial (T.childCount u) ≤ (T.laterDegree u).factorial := by
      rw [← Nat.factorial_mul_descFactorial hge]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    calc (T.laterDegree u).descFactorial (T.childCount u) ≤ (T.laterDegree u).factorial := h1
      _ ≤ (threshold u).factorial := Nat.factorial_le h
      _ = threshold u := by cases u <;> rfl

/-- Branching is monotone in the later degree and in the number of children. -/
theorem branching_le_of_le (T : Traversal τ) (T' : Traversal σ) {v : τ.Vertex} {w : σ.Vertex}
    (hL : T'.laterDegree w ≤ T.laterDegree v) (hc : T'.childCount w ≤ T.childCount v) :
    T'.branching w ≤ T.branching v := by
  unfold branching
  have h1 : (T'.laterDegree w).descFactorial (T'.childCount w) ≤
      (T.laterDegree v).descFactorial (T'.childCount w) := Nat.descFactorial_le _ hL
  have hcv := T.childCount_le_laterDegree v
  have h2 : (T.laterDegree v).descFactorial (T'.childCount w) ≤
      (T.laterDegree v).descFactorial (T.childCount v) := by
    rw [← Nat.descFactorial_mul_descFactorial hc]
    exact Nat.le_mul_of_pos_left _ (Nat.descFactorial_pos.mpr (by omega))
  exact h1.trans h2

/-- **Domination.** If every vertex of `T'` outside `B` corresponds (injectively, kind-preserving)
to a vertex of `T` with at least as many later neighbors and children, then only exceptional
vertices of `B` can be new exceptional vertices. -/
theorem exceptionalCount_le_of_dominated (T : Traversal τ) (T' : Traversal σ)
    (φ : σ.Vertex → Option τ.Vertex) (B : Finset σ.Vertex)
    (hinj : ∀ w w' v, φ w = some v → φ w' = some v → w = w')
    (hdom : ∀ w, w ∉ B → ∃ v, φ w = some v ∧ (v.isLeft ↔ w.isLeft) ∧
      T'.laterDegree w ≤ T.laterDegree v ∧ T'.childCount w ≤ T.childCount v) :
    T'.exceptionalCount ≤ T.exceptionalCount + (B.filter T'.IsExceptional).card := by
  have hsub : Finset.univ.filter T'.IsExceptional ⊆
      B.filter T'.IsExceptional ∪ (Finset.univ.filter T'.IsExceptional).filter (· ∉ B) := by
    intro w hw
    by_cases hb : w ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp hw).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hb⟩)
  have hout : ((Finset.univ.filter T'.IsExceptional).filter (· ∉ B)).card ≤
      T.exceptionalCount := by
    unfold exceptionalCount
    rw [← Finset.card_map (s := Finset.univ.filter T.IsExceptional)
      ⟨Option.some, Option.some_injective _⟩]
    apply Finset.card_le_card_of_injOn φ
    · intro w hw
      have hw' := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
      obtain ⟨v, hv, hk, hL, hc⟩ := hdom w hw'.2
      have hexc := (Finset.mem_filter.mp hw'.1).2
      rw [Finset.mem_coe, Finset.mem_map]
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hv]⟩
      rw [isExceptional_iff] at hexc ⊢
      rw [show threshold v = threshold w by revert hk; cases v <;> cases w <;> simp [threshold]]
      exact lt_of_lt_of_le hexc (branching_le_of_le T T' hL hc)
    · intro w hw w' _ h
      obtain ⟨v, hv, -⟩ := hdom w (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact hinj w w' v hv (h.symm.trans hv)
  have hcard := Finset.card_le_card hsub
  have hu := Finset.card_union_le (B.filter T'.IsExceptional)
    ((Finset.univ.filter T'.IsExceptional).filter (· ∉ B))
  have hdef : T'.exceptionalCount = (Finset.univ.filter T'.IsExceptional).card := rfl
  omega

end Traversal

/-! ## The generic transfer (compositional lemma) -/

/-- A vertex correspondence from `σ` back to `τ`: `old w = some v` says that `w` is the surviving
copy of `v`. Vertices with `old w = none` are new; vertices of `τ` outside the image are
deleted. -/
structure Transfer (τ σ : BipartiteShape) where
  old : σ.Vertex → Option τ.Vertex
  old_inj : ∀ w w' v, old w = some v → old w' = some v → w = w'
  old_kind : ∀ w v, old w = some v → (v.isLeft ↔ w.isLeft)

namespace Transfer

variable {τ σ : BipartiteShape} (e : Transfer τ σ)

/-- Ranks (after all old vertices) and parents of the new vertices. -/
structure NewData where
  rank : σ.Vertex → ℕ
  parent : σ.Vertex → Option σ.Vertex
  rank_inj : ∀ w w', e.old w = none → e.old w' = none → rank w = rank w' → w = w'
  parent_adj : ∀ w u, e.old w = none → parent w = some u → σ.Adjacent u w
  parent_lt : ∀ w u, e.old w = none → parent w = some u → e.old u = none → rank u < rank w

/-- Greedy parents for the new vertices: some active neighbor that is old or has a smaller new
rank, if there is one (otherwise the new vertex becomes a root). -/
noncomputable def NewData.greedy (rank : σ.Vertex → ℕ)
    (hrank : ∀ w w', e.old w = none → e.old w' = none → rank w = rank w' → w = w') :
    e.NewData where
  rank := rank
  parent w := if h : ∃ u, σ.Adjacent u w ∧ (e.old u ≠ none ∨ rank u < rank w) then
    some (Classical.choose h) else none
  rank_inj := hrank
  parent_adj := by
    intro w u _ h
    by_cases hex : ∃ u, σ.Adjacent u w ∧ (e.old u ≠ none ∨ rank u < rank w)
    · rw [dite_eq_left hex] at h
      obtain rfl := Option.some.inj h
      exact (Classical.choose_spec hex).1
    · rw [dite_eq_right hex] at h
      cases h
  parent_lt := by
    intro w u _ h hu
    by_cases hex : ∃ u, σ.Adjacent u w ∧ (e.old u ≠ none ∨ rank u < rank w)
    · rw [dite_eq_left hex] at h
      obtain rfl := Option.some.inj h
      rcases (Classical.choose_spec hex).2 with h1 | h1
      · exact absurd hu h1
      · exact h1
    · rw [dite_eq_right hex] at h
      cases h

/-- `w` keeps its parent: it copies a non-root `v` whose parent survives as an active neighbor
of `w`. -/
def Keeps (T : Traversal τ) (w : σ.Vertex) : Prop :=
  ∃ v u, e.old w = some v ∧ v ∉ T.roots ∧ e.old u = some (T.parent v) ∧ σ.Adjacent u w

/-- New vertices, and old vertices with an active edge that is not a surviving old edge. -/
noncomputable def changed : Finset σ.Vertex :=
  Finset.univ.filter (fun w => e.old w = none ∨
    ∃ u, σ.Adjacent w u ∧ ¬∃ v v', e.old w = some v ∧ e.old u = some v' ∧ τ.Adjacent v v')

/-- Old vertices that lost their parent (the parent was deleted or the parent edge died). -/
noncomputable def orphans (T : Traversal τ) : Finset σ.Vertex :=
  Finset.univ.filter (fun w => ∃ v, e.old w = some v ∧ v ∉ T.roots ∧ ¬e.Keeps T w)

variable (T : Traversal τ) (N : e.NewData)

/-- The rank in the transferred traversal: old vertices keep their rank, and new vertices come after
all old ones, in the order of `N`. -/
noncomputable def rank' (w : σ.Vertex) : ℕ :=
  (e.old w).elim (Finset.univ.sup T.rank + 1 + N.rank w) T.rank

theorem rank'_old {w : σ.Vertex} {v : τ.Vertex} (h : e.old w = some v) :
    e.rank' T N w = T.rank v := by
  simp [rank', h]

theorem rank'_new {w : σ.Vertex} (h : e.old w = none) :
    e.rank' T N w = Finset.univ.sup T.rank + 1 + N.rank w := by
  simp [rank', h]

theorem rank'_old_lt_new {w w' : σ.Vertex} {v : τ.Vertex} (h : e.old w = some v)
    (h' : e.old w' = none) : e.rank' T N w < e.rank' T N w' := by
  rw [rank'_old e T N h, rank'_new e T N h']
  have := Finset.le_sup (f := T.rank) (Finset.mem_univ v)
  omega

theorem rank'_injective : Function.Injective (e.rank' T N) := by
  intro w w' h
  cases hw : e.old w with
  | none =>
    cases hw' : e.old w' with
    | none =>
      rw [rank'_new e T N hw, rank'_new e T N hw'] at h
      exact N.rank_inj w w' hw hw' (by omega)
    | some v' => exact absurd h (ne_of_gt (rank'_old_lt_new e T N hw' hw))
  | some v =>
    cases hw' : e.old w' with
    | none => exact absurd h (ne_of_lt (rank'_old_lt_new e T N hw hw'))
    | some v' =>
      rw [rank'_old e T N hw, rank'_old e T N hw'] at h
      have hvv := T.rank_injective h
      subst hvv
      exact e.old_inj w w' v hw hw'

/-- The parent in the transferred traversal: the copy of the old parent if `w` keeps it, otherwise
the prescribed parent of a new vertex (or `w` itself). -/
noncomputable def parent' (w : σ.Vertex) : σ.Vertex :=
  if h : e.Keeps T w then Classical.choose (Classical.choose_spec h) else (N.parent w).getD w

theorem parent'_of_keeps {w : σ.Vertex} (h : e.Keeps T w) :
    ∃ v, e.old w = some v ∧ v ∉ T.roots ∧ e.old (e.parent' T N w) = some (T.parent v) ∧
      σ.Adjacent (e.parent' T N w) w := by
  refine ⟨Classical.choose h, ?_⟩
  have hs := Classical.choose_spec (Classical.choose_spec h)
  simp only [parent', dite_eq_left h]
  exact hs

theorem parent'_of_new {w u : σ.Vertex} (hk : ¬e.Keeps T w) (h : N.parent w = some u) :
    e.parent' T N w = u := by
  simp [parent', dite_eq_right hk, h]

theorem not_keeps_of_new {w : σ.Vertex} (h : e.old w = none) : ¬e.Keeps T w := by
  rintro ⟨v, u, hv, -⟩
  rw [h] at hv
  cases hv

/-- The roots of the transferred traversal: the vertices that do not keep their parent, except new
vertices with a prescribed parent. -/
noncomputable def roots' : Finset σ.Vertex :=
  Finset.univ.filter (fun w => ¬e.Keeps T w ∧ (e.old w = none → N.parent w = none))

theorem keeps_or_new_of_not_mem {w : σ.Vertex} (h : w ∉ e.roots' T N) :
    e.Keeps T w ∨ (e.old w = none ∧ ∃ u, N.parent w = some u) := by
  by_cases hk : e.Keeps T w
  · exact Or.inl hk
  · right
    have h' : ¬(¬e.Keeps T w ∧ (e.old w = none → N.parent w = none)) := fun hh =>
      h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    have hnew : e.old w = none ∧ N.parent w ≠ none := by
      by_contra hc
      apply h'
      refine ⟨hk, fun ho => ?_⟩
      by_contra hp
      exact hc ⟨ho, hp⟩
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hnew.2
    exact ⟨hnew.1, u, hu⟩

end Transfer

/-- **The transferred traversal.** Old vertices keep their rank, and keep their parent when it
survives as an active neighbor; otherwise they become roots. New vertices are ranked after all
old vertices and hang at their prescribed parent (or are roots). -/
noncomputable def Traversal.transfer {τ σ : BipartiteShape} (T : Traversal τ) (e : Transfer τ σ)
    (N : e.NewData) : Traversal σ where
  roots := e.roots' T N
  rank := e.rank' T N
  rank_injective := e.rank'_injective T N
  parent := e.parent' T N
  parent_adj := by
    intro w hw
    rcases e.keeps_or_new_of_not_mem T N hw with hk | ⟨hn, u, hu⟩
    · obtain ⟨v, -, -, -, hadj⟩ := e.parent'_of_keeps T N hk
      exact hadj
    · rw [e.parent'_of_new T N (e.not_keeps_of_new T hn) hu]
      exact N.parent_adj w u hn hu
  parent_lt := by
    intro w hw
    rcases e.keeps_or_new_of_not_mem T N hw with hk | ⟨hn, u, hu⟩
    · obtain ⟨v, hv, hvr, hp, -⟩ := e.parent'_of_keeps T N hk
      rw [e.rank'_old T N hv, e.rank'_old T N hp]
      exact T.parent_lt v hvr
    · rw [e.parent'_of_new T N (e.not_keeps_of_new T hn) hu]
      cases hou : e.old u with
      | none =>
        rw [e.rank'_new T N hou, e.rank'_new T N hn]
        have := N.parent_lt w u hn hu hou
        omega
      | some v => exact e.rank'_old_lt_new T N hou hn

namespace Transfer

variable {τ σ : BipartiteShape} (e : Transfer τ σ) (T : Traversal τ) (N : e.NewData)

theorem not_changed {w : σ.Vertex} (h : w ∉ e.changed) :
    (∃ v, e.old w = some v) ∧ ∀ u, σ.Adjacent w u →
      ∃ v v', e.old w = some v ∧ e.old u = some v' ∧ τ.Adjacent v v' := by
  have h' : ¬(e.old w = none ∨ ∃ u, σ.Adjacent w u ∧
      ¬∃ v v', e.old w = some v ∧ e.old u = some v' ∧ τ.Adjacent v v') := fun hh =>
    h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
  push Not at h'
  obtain ⟨h1, h2⟩ := h'
  exact ⟨Option.ne_none_iff_exists'.mp h1, h2⟩

/-- Outside `changed`, later degrees can only decrease. -/
theorem laterDegree_transfer_le {w : σ.Vertex} {v : τ.Vertex} (hw : w ∉ e.changed)
    (hv : e.old w = some v) : (T.transfer e N).laterDegree w ≤ T.laterDegree v := by
  obtain ⟨-, hall⟩ := e.not_changed hw
  unfold Traversal.laterDegree
  apply Finset.card_le_card_of_injOn (fun y => (e.old y).getD v)
  · intro y hy
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    obtain ⟨v₁, v', h1, h2, hadj⟩ := hall y hy'.1
    rw [hv] at h1
    cases h1
    have hr : (T.transfer e N).rank w < (T.transfer e N).rank y := hy'.2
    change e.rank' T N w < e.rank' T N y at hr
    rw [e.rank'_old T N hv, e.rank'_old T N h2] at hr
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [h2, Option.getD_some]
    exact ⟨Finset.mem_univ _, hadj, hr⟩
  · intro y hy y' hy' hyy
    obtain ⟨_, v', -, h2, -⟩ := hall y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
    obtain ⟨_, v'', -, h2', -⟩ := hall y' (Finset.mem_filter.mp (Finset.mem_coe.mp hy')).2.1
    simp only [h2, h2', Option.getD_some] at hyy
    subst hyy
    exact e.old_inj y y' v' h2 h2'

theorem childCount_transfer_le {w : σ.Vertex} {v : τ.Vertex} (hw : w ∉ e.changed)
    (hv : e.old w = some v) : (T.transfer e N).childCount w ≤ T.childCount v := by
  obtain ⟨-, hall⟩ := e.not_changed hw
  have key : ∀ x, x ∉ (T.transfer e N).roots → (T.transfer e N).parent x = w →
      ∃ vx, e.old x = some vx ∧ vx ∉ T.roots ∧ T.parent vx = v := by
    intro x hx hpx
    rcases e.keeps_or_new_of_not_mem T N hx with hk | ⟨hn, u, hu⟩
    · obtain ⟨vx, hvx, hvr, hp, -⟩ := e.parent'_of_keeps T N hk
      have hp' : e.old w = some (T.parent vx) := by
        have : e.parent' T N x = w := hpx
        rw [this] at hp
        exact hp
      rw [hv] at hp'
      exact ⟨vx, hvx, hvr, (Option.some.inj hp').symm⟩
    · exfalso
      have hpu : e.parent' T N x = u := e.parent'_of_new T N (e.not_keeps_of_new T hn) hu
      have hwx : w = u := by
        have : e.parent' T N x = w := hpx
        rw [← this, hpu]
      have hadj : σ.Adjacent w x := by
        rw [hwx]
        exact N.parent_adj x u hn hu
      obtain ⟨_, _, -, hx', -⟩ := hall x hadj
      rw [hn] at hx'
      cases hx'
  unfold Traversal.childCount
  apply Finset.card_le_card_of_injOn (fun x => (e.old x).getD v)
  · intro x hx
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    obtain ⟨vx, hvx, hvr, hp⟩ := key x hx'.1 hx'.2
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [hvx, Option.getD_some]
    exact ⟨Finset.mem_univ _, hvr, hp⟩
  · intro x hx x' hx' hxx
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx')).2
    obtain ⟨vx, hvx, -, -⟩ := key x h1.1 h1.2
    obtain ⟨vx', hvx', -, -⟩ := key x' h2.1 h2.2
    simp only [hvx, hvx', Option.getD_some] at hxx
    subst hxx
    exact e.old_inj x x' vx hvx hvx'

/-- **Compositional lemma.** Only the changed vertices (new vertices and old endpoints of new
active edges) can create exceptional vertices. -/
theorem transfer_exceptionalCount_le :
    (T.transfer e N).exceptionalCount ≤
      T.exceptionalCount + (e.changed.filter (T.transfer e N).IsExceptional).card := by
  refine Traversal.exceptionalCount_le_of_dominated T (T.transfer e N) e.old e.changed
    e.old_inj ?_
  intro w hw
  obtain ⟨⟨v, hv⟩, -⟩ := e.not_changed hw
  exact ⟨v, hv, e.old_kind w v hv, e.laterDegree_transfer_le T N hw hv,
    e.childCount_transfer_le T N hw hv⟩

/-- Roots of the transfer: old roots, orphans, and new vertices without a parent. -/
theorem transfer_roots_card_le :
    (T.transfer e N).roots.card ≤ T.roots.card + (e.orphans T).card +
      (Finset.univ.filter (fun w => e.old w = none ∧ N.parent w = none)).card := by
  have hsub : (T.transfer e N).roots ⊆
      (Finset.univ.filter (fun w => ∃ v ∈ T.roots, e.old w = some v)) ∪ e.orphans T ∪
        Finset.univ.filter (fun w => e.old w = none ∧ N.parent w = none) := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    cases ho : e.old w with
    | none =>
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hw'.2 ho⟩)
    | some v =>
      by_cases hv : v ∈ T.roots
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, ho⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, ho, hv, hw'.1⟩))
  have hA : (Finset.univ.filter (fun w => ∃ v ∈ T.roots, e.old w = some v)).card ≤
      T.roots.card := by
    rw [← Finset.card_map (s := T.roots) ⟨Option.some, Option.some_injective _⟩]
    apply Finset.card_le_card_of_injOn e.old
    · intro w hw
      obtain ⟨v, hv, hw'⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      rw [Finset.mem_coe, Finset.mem_map]
      exact ⟨v, hv, by simp [hw']⟩
    · intro w hw w' _ h
      obtain ⟨v, -, hw'⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact e.old_inj w w' v hw' (h.symm.trans hw')
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((Finset.univ.filter (fun w => ∃ v ∈ T.roots, e.old w = some v)) ∪ e.orphans T)
    (Finset.univ.filter (fun w => e.old w = none ∧ N.parent w = none))
  have h3 := Finset.card_union_le
    (Finset.univ.filter (fun w => ∃ v ∈ T.roots, e.old w = some v)) (e.orphans T)
  omega

end Transfer

end EllipsoidFitting.Graph.GeometricWord

end
