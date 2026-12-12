import graph.regular.mate_transport
import graph.regular.aspect_damping
import graph.overlap.wick_witness
import graph.small_coefficient_word_budget
import graph.overlap.rough_count
import random_matrix.hermite_wick
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Matching edge chart

This module collects the following parts, each in its own section:

- `mate_recovery`: Recovery of all actual mates from one orientation of each regular row
- `deficit_mass`: Actual deficit masses as sums over complete Wick witnesses
- `half_card_bound`: A half-degree bound for finite colored Wick pairings
- `matching_edge_chart`: Literal two-endpoint edges of an original perfect matching
-/

/-! ## `mate_recovery` -/

section

/-!
# Recovery of all actual mates from one orientation of each regular row

Exceptional-square slots are retained explicitly. For a regular square class,
its earlier occurrence is the endpoint with smaller block index, independently
of which Fourier slot in that row is chosen. The involution then recovers the
mate on the later occurrence. No condition on the second witness's earlier
occurrences is needed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof
namespace OverlapWickWitness

private theorem exceptional_square_slot_mate_iff
    {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    (⟨(W.mate a).1.1, (W.mate a).1.2.1⟩ : SquareOccurrence τ) ∈
        exceptionalSquareOccurrences p ↔
      (⟨a.1.1, a.1.2.1⟩ : SquareOccurrence τ) ∈ exceptionalSquareOccurrences p := by
  simp only [exceptionalSquareOccurrences, exceptionalOccurrences,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [W.mate_square_class a]

/-- For an actual regular square slot, its first-occurrence predicate is
exactly the smaller-block orientation of its actual mate pair. -/
theorem regularSquare_first_iff_block_lt_mate
    {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ)
    (hregular : (⟨a.1.1, a.1.2.1⟩ : SquareOccurrence τ) ∉
      exceptionalSquareOccurrences p) :
    squareFirst p ⟨a.1.1, a.1.2.1⟩ = a.1.1 ↔ a.1.1 < (W.mate a).1.1 := by
  let A := appearanceBlocks p.square Sigma.fst
    (Quotient.mk p.square ⟨a.1.1, a.1.2.1⟩)
  have ha : a.1.1 ∈ A :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr ⟨⟨a.1.1, a.1.2.1⟩, rfl, rfl⟩
  have hb : (W.mate a).1.1 ∈ A :=
    (mem_appearanceBlocks_iff _ _ _ _).mpr
      ⟨⟨(W.mate a).1.1, (W.mate a).1.2.1⟩, rfl, W.mate_square_class a⟩
  have hlo : 2 ≤ A.card := by
    have hh := Finset.one_lt_card.mpr
      ⟨a.1.1, ha, (W.mate a).1.1, hb, (W.mate_block_ne a).symm⟩
    omega
  have hhi : ¬3 ≤ A.card := by
    simpa only [exceptionalSquareOccurrences, exceptionalOccurrences, exceptionalSquares,
      exceptionalClasses, Finset.mem_filter, Finset.mem_univ, true_and, A] using hregular
  have hcard : A.card = 2 := by omega
  have hsubset : ({a.1.1, (W.mate a).1.1} : Finset (Fin k)) ⊆ A := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · simpa only [hi] using ha
    · simpa only [Finset.mem_singleton.mp hi] using hb
  have hset : ({a.1.1, (W.mate a).1.1} : Finset (Fin k)) = A :=
    Finset.eq_of_subset_of_card_le hsubset
      (by simp [hcard, (W.mate_block_ne a).symm])
  have hfirstmem : squareFirst p ⟨a.1.1, a.1.2.1⟩ ∈
      ({a.1.1, (W.mate a).1.1} : Finset (Fin k)) := by
    rw [hset]
    exact Finset.min'_mem _ (appearanceBlocks_nonempty _ _ _)
  have hfirstle : squareFirst p ⟨a.1.1, a.1.2.1⟩ ≤ a.1.1 :=
    firstAppearance_le p.square Sigma.fst ⟨a.1.1, a.1.2.1⟩
  have hfirstlemate : squareFirst p ⟨a.1.1, a.1.2.1⟩ ≤ (W.mate a).1.1 := by
    have hh := firstAppearance_le p.square Sigma.fst
      (⟨(W.mate a).1.1, (W.mate a).1.2.1⟩ : SquareOccurrence τ)
    rw [W.mate_square_class a] at hh
    exact hh
  constructor
  · intro hfirst
    have hle : a.1.1 ≤ (W.mate a).1.1 := hfirst ▸ hfirstlemate
    exact lt_of_le_of_ne hle (W.mate_block_ne a).symm
  · intro hlt
    rcases Finset.mem_insert.mp hfirstmem with hi | hi
    · exact hi
    · have hi' := Finset.mem_singleton.mp hi
      have hle : (W.mate a).1.1 ≤ a.1.1 := hi' ▸ hfirstle
      exact (not_lt_of_ge hle hlt).elim

/-- The count module's earlier-row occurrence is precisely the source of
an increasing-block mate pair, for every physical slot at that row. -/
theorem mem_earlierRegularSquareOccurrences_iff_block_lt_mate
    {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ)
    (hregular : (⟨a.1.1, a.1.2.1⟩ : SquareOccurrence τ) ∉
      exceptionalSquareOccurrences p) :
    (⟨a.1.1, a.1.2.1⟩ : SquareOccurrence τ) ∈ earlierRegularSquareOccurrences p ↔
      a.1.1 < (W.mate a).1.1 := by
  have hn : Quotient.mk p.square ⟨a.1.1, a.1.2.1⟩ ∉ exceptionalSquares p := by
    simpa only [exceptionalSquareOccurrences, exceptionalOccurrences,
      Finset.mem_filter, Finset.mem_univ, true_and, exceptionalSquares] using hregular
  constructor
  · intro ha
    exact (W.regularSquare_first_iff_block_lt_mate a hregular).mp
      (Finset.mem_filter.mp ha).2.2
  · intro ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn,
      (W.regularSquare_first_iff_block_lt_mate a hregular).mpr ha⟩

/-- Values on exceptional-square slots and on increasing-block regular slots
recover the complete global mate permutation. The second witness may belong
to a different actual overlap pattern. -/
theorem mate_eq_of_exceptional_and_forward
    {k : ℕ} {τ : Fin k → BipartiteShape} {p q : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hexceptional : ∀ a : FourierSlotOccurrence τ,
      (⟨a.1.1, a.1.2.1⟩ : SquareOccurrence τ) ∈ exceptionalSquareOccurrences p →
        W.mate a = V.mate a)
    (hforward : ∀ a : FourierSlotOccurrence τ,
      (⟨a.1.1, a.1.2.1⟩ : SquareOccurrence τ) ∉ exceptionalSquareOccurrences p →
      a.1.1 < (W.mate a).1.1 → W.mate a = V.mate a) : W.mate = V.mate := by
  apply Equiv.ext
  intro a
  by_cases hex : (⟨a.1.1, a.1.2.1⟩ : SquareOccurrence τ) ∈ exceptionalSquareOccurrences p
  · exact hexceptional a hex
  · by_cases hlt : a.1.1 < (W.mate a).1.1
    · exact hforward a hex hlt
    · have hyregular : (⟨(W.mate a).1.1, (W.mate a).1.2.1⟩ : SquareOccurrence τ) ∉
          exceptionalSquareOccurrences p := by
        exact fun hy => hex ((exceptional_square_slot_mate_iff W a).mp hy)
      have hylt : (W.mate a).1.1 < (W.mate (W.mate a)).1.1 := by
        rw [W.mate_involutive a]
        exact lt_of_le_of_ne (le_of_not_gt hlt) (W.mate_block_ne a)
      have hy : V.mate (W.mate a) = a :=
        (hforward (W.mate a) hyregular hylt).symm.trans (W.mate_involutive a)
      have hh := congrArg V.mate hy
      rw [V.mate_involutive (W.mate a)] at hh
      exact hh

/-- Actual earlier row maps and the explicit exceptional mate data suffice;
no late-row map is stored or counted separately. -/
theorem mate_eq_of_exceptional_and_earlier
    {k : ℕ} {τ : Fin k → BipartiteShape} {p q : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hexceptional : ∀ a : FourierSlotOccurrence τ,
      (⟨a.1.1, a.1.2.1⟩ : SquareOccurrence τ) ∈ exceptionalSquareOccurrences p →
        W.mate a = V.mate a)
    (hearlier : ∀ a : FourierSlotOccurrence τ,
      (⟨a.1.1, a.1.2.1⟩ : SquareOccurrence τ) ∈ earlierRegularSquareOccurrences p →
        W.mate a = V.mate a) : W.mate = V.mate := by
  apply W.mate_eq_of_exceptional_and_forward V hexceptional
  intro a hregular hlt
  exact hearlier a
    ((W.mem_earlierRegularSquareOccurrences_iff_block_lt_mate a hregular).mpr hlt)

end OverlapWickWitness
end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `deficit_mass` -/

section

/-!
# Actual deficit masses as sums over complete Wick witnesses

The contraction multiplicity is expanded into its actual finite witness
family. At positive dimension every such witness gives a nonzero Gaussian
moment, so the physical nonzero-pattern encoder applies to every summand.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

noncomputable local instance wickDeficitWitnessFintype
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

noncomputable def deficitPatternSet {k : ℕ} (ts : Fin k → DerivationTree) (r : ℕ) :
    Finset (TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) :=
  Finset.univ.filter (fun p => (dimensionDeficit ts p).toNat = r)

abbrev DeficitWickFamily {k : ℕ} (ts : Fin k → DerivationTree) (r : ℕ) :=
  Σ p : deficitPatternSet ts r, OverlapWickWitness p.val

noncomputable instance deficitWickFamilyFintype {k : ℕ}
    (ts : Fin k → DerivationTree) (r : ℕ) : Fintype (DeficitWickFamily ts r) :=
  inferInstanceAs (Fintype (Σ p : deficitPatternSet ts r, OverlapWickWitness p.val))

/-- A genuine global Wick witness has nonzero Gaussian moment for `d>0`. -/
theorem overlapMoment_ne_zero_of_witness {k : ℕ}
    (ts : Fin k → DerivationTree) {d : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (W : OverlapWickWitness p) : overlapMoment d p ≠ 0 := by
  let : Nonempty (OverlapWickWitness p) := ⟨W⟩
  have hcount : overlapContractionCount p ≠ 0 := by
    have hh := (Nat.card_pos (α := OverlapWickWitness p)).ne'
    simpa only [overlapWickWitness_card] using hh
  rw [overlapMoment_encoded_eq_contractionCount]
  apply mul_ne_zero (Nat.cast_ne_zero.mpr hcount)
  exact pow_ne_zero _ (inv_ne_zero (by exact_mod_cast Nat.ne_of_gt hd))

/-- This is the complete actual positive-aspect mass, with each contraction
represented exactly once by its original coordinate Wick witness. -/
theorem deficitContractionMass_eq_wick_sum {k : ℕ}
    (ts : Fin k → DerivationTree) (z : ℝ) (r : ℕ) :
    deficitContractionMass ts z r =
      ∑ P : DeficitWickFamily ts r, z ^ Nat.card (Quotient P.1.val.square) := by
  classical
  let F := deficitPatternSet ts r
  have hsub : deficitContractionMass ts z r =
      ∑ p : F, z ^ Nat.card (Quotient p.val.square) * (overlapContractionCount p.val : ℝ) := by
    unfold deficitContractionMass
    rw [← Finset.sum_filter]
    change (∑ p ∈ F, _) = _
    rw [Finset.univ_eq_attach]
    exact (F.sum_attach (fun p => z ^ Nat.card (Quotient p.square) *
      (overlapContractionCount p : ℝ))).symm
  rw [hsub, Fintype.sum_sigma]
  change _ = ∑ p : F, ∑ _W : OverlapWickWitness p.val,
    z ^ Nat.card (Quotient p.val.square)
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    overlapWickWitness_card]
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `half_card_bound` -/

section

/-! # A half-degree bound for finite colored Wick pairings

Choosing and deleting the partner of one slot spends one choice for each
contracted pair, rather than one choice for each slot.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.Wick

private theorem pairing_card_le_cap_pow_half_aux (N : ℕ) :
    ∀ (α : Type*) [Fintype α], Fintype.card α = N →
      ∀ {ι : Type*} (color : α → ι) (B : ℕ), N ≤ B →
        Nat.card (Pairing color) ≤ B ^ (N / 2) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro α _ hcard ι color B hB
    classical
    by_cases hz : N = 0
    · have hh := pairing_card_le_factorial color
      simpa only [hcard, hz, Nat.factorial_zero, Nat.zero_div, pow_zero] using hh
    by_cases hzero : Nat.card (Pairing color) = 0
    · simp only [hzero, Nat.zero_le]
    obtain ⟨P⟩ := (Nat.card_ne_zero.mp hzero).1
    have heven := pairing_card_even P
    rw [hcard] at heven
    have htwo : 2 ≤ N := by obtain ⟨r, hr⟩ := heven; omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    have hremaining (b : {b : α // color b ≠ color a}) :
        Nat.card (Pairing (fun x : Remaining a b.val => color x)) ≤
          B ^ ((N - 2) / 2) := by
      have hab : a ≠ b.val := fun hh => b.property (congrArg color hh.symm)
      have hc : Fintype.card (Remaining a b.val) = N - 2 := by
        rw [card_remaining hab, hcard]
      exact ih (N - 2) (by omega) (Remaining a b.val) hc
        (fun x => color x) B (by omega)
    rw [card_eq_sum color a]
    calc
      _ ≤ ∑ _b : {b : α // color b ≠ color a}, B ^ ((N - 2) / 2) :=
        Finset.sum_le_sum (fun b _ => hremaining b)
      _ = Fintype.card {b : α // color b ≠ color a} * B ^ ((N - 2) / 2) := by simp
      _ ≤ B * B ^ ((N - 2) / 2) := by
        apply Nat.mul_le_mul_right
        exact (Fintype.card_subtype_le _).trans (by simpa only [hcard] using hB)
      _ = B ^ (N / 2) := by
        rw [← pow_succ']
        congr 1
        omega

/-- The legal colored involutions are bounded by one arbitrary target-slot
choice for each of the contracted pairs. -/
theorem pairing_card_le_cap_pow_half {α ι : Type*} [Fintype α]
    (color : α → ι) (B : ℕ) (hB : Fintype.card α ≤ B) :
    Nat.card (Pairing color) ≤ B ^ (Fintype.card α / 2) :=
  pairing_card_le_cap_pow_half_aux (Fintype.card α) α rfl color B hB

theorem pairing_card_le_pow_half {α ι : Type*} [Fintype α] (color : α → ι) :
    Nat.card (Pairing color) ≤ Fintype.card α ^ (Fintype.card α / 2) :=
  pairing_card_le_cap_pow_half color _ le_rfl

end EllipsoidFitting.Graph.Wick

end

/-! ## `matching_edge_chart` -/

section

/-! # Literal two-endpoint edges of an original perfect matching

The edge relation is exactly equality or one application of the actual
fixed-point-free involution. Endpoints are selected from the quotient
itself; their chart recovers every original slot once. No cycle data or
cardinality estimate is supplied.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
variable {V : Type*} (P : Wick.Pairing (id : V→ V))

def matchingSetoid : Setoid V where
  r x y:=x=y ∨x=P.val y
  iseqv:=by
    refine ⟨fun _=>Or.inl rfl,?_,?_⟩
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr ((P.property.1 y).symm.trans (congrArg P.val h.symm))
    · intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (hxy.trans hyz)
      · exact Or.inr (hxy.trans (congrArg P.val hyz))
      · exact Or.inl (hxy.trans ((congrArg P.val hyz).trans (P.property.1 z)))

abbrev Edge:=Quotient (matchingSetoid P)
def edgeOf (v : V) : Edge P:=Quotient.mk (matchingSetoid P) v

@[simp] theorem edgeOf_eq_iff (v w : V) :
    edgeOf P v=edgeOf P w ↔ v=w ∨v=P.val w:=Quotient.eq

@[simp] theorem edgeOf_mate (v : V) : edgeOf P (P.val v)=edgeOf P v:=
  Quotient.sound (Or.inr rfl)

noncomputable def endpoint0 (q : Edge P) : V:=Quotient.out q
noncomputable def endpoint1 (q : Edge P) : V:=P.val (endpoint0 P q)

@[simp] theorem edgeOf_endpoint0 (q : Edge P) : edgeOf P (endpoint0 P q)=q:=
  Quotient.out_eq q

@[simp] theorem edgeOf_endpoint1 (q : Edge P) : edgeOf P (endpoint1 P q)=q:=by
  rw [endpoint1,edgeOf_mate,edgeOf_endpoint0]

 theorem endpoint1_ne_endpoint0 (q : Edge P) : endpoint1 P q≠endpoint0 P q:=
  P.property.2 _

 theorem endpoint0_ne_endpoint1 (q : Edge P) : endpoint0 P q≠endpoint1 P q:=
  (endpoint1_ne_endpoint0 P q).symm

 theorem edgeOf_eq_iff_endpoints (v : V) (q : Edge P) :
    edgeOf P v=q ↔ v=endpoint0 P q ∨v=endpoint1 P q:=by
  constructor
  · intro h
    exact Quotient.exact (h.trans (edgeOf_endpoint0 P q).symm)
  · rintro (rfl | rfl)
    · exact edgeOf_endpoint0 P q
    · exact edgeOf_endpoint1 P q

noncomputable def endpoint (q : Edge P) (i : Fin 2) : V:=
  if i=0 then endpoint0 P q else endpoint1 P q

@[simp] theorem endpoint_zero (q : Edge P) : endpoint P q 0=endpoint0 P q:=by
  simp [endpoint]
@[simp] theorem endpoint_one (q : Edge P) : endpoint P q 1=endpoint1 P q:=by
  simp [endpoint]
@[simp] theorem edgeOf_endpoint (q : Edge P) (i : Fin 2) : edgeOf P (endpoint P q i)=q:=by
  fin_cases i <;> simp

noncomputable def endpointsEquiv : Edge P × Fin 2≃V where
  toFun z:=endpoint P z.1 z.2
  invFun v:=(edgeOf P v,if v=endpoint0 P (edgeOf P v) then 0 else 1)
  left_inv z:=by
    rcases z with ⟨q,i⟩
    fin_cases i
    · change (edgeOf P (endpoint P q 0),
        if endpoint P q 0=endpoint0 P (edgeOf P (endpoint P q 0)) then (0 : Fin 2) else 1)=(q,0)
      simp only [endpoint_zero,edgeOf_endpoint0,ite_true]
    · change (edgeOf P (endpoint P q 1),
        if endpoint P q 1=endpoint0 P (edgeOf P (endpoint P q 1)) then (0 : Fin 2) else 1)=(q,1)
      simp only [endpoint_one,edgeOf_endpoint1,endpoint1_ne_endpoint0,ite_false]
  right_inv v:=by
    change endpoint P (edgeOf P v)
      (if v=endpoint0 P (edgeOf P v) then 0 else 1)=v
    by_cases h : v=endpoint0 P (edgeOf P v)
    · rw [ite_eq_left h,endpoint_zero]
      exact h.symm
    · rw [ite_eq_right h,endpoint_one]
      exact (((edgeOf_eq_iff_endpoints P v (edgeOf P v)).mp rfl).resolve_left h).symm

@[simp] theorem endpointsEquiv_apply (q : Edge P) (i : Fin 2) :
    endpointsEquiv P (q,i)=endpoint P q i:=rfl

@[simp] theorem endpointsEquiv_symm_edge (v : V) :
    ((endpointsEquiv P).symm v).1=edgeOf P v:=rfl

noncomputable def edgeFiberEquiv (q : Edge P) : {v : V //edgeOf P v=q}≃Fin 2 where
  toFun v:=((endpointsEquiv P).symm v.val).2
  invFun i:=⟨endpoint P q i,edgeOf_endpoint P q i⟩
  left_inv v:=by
    apply Subtype.ext
    have he:= (endpointsEquiv P).apply_symm_apply v.val
    change endpoint P (edgeOf P v.val) ((endpointsEquiv P).symm v.val).2=v.val at he
    simpa only [v.property] using he
  right_inv i:=by
    have he:=congrArg Prod.snd ((endpointsEquiv P).symm_apply_apply (q,i))
    exact he

 theorem edgeFiber_card (q : Edge P) : Nat.card {v : V //edgeOf P v=q}=2:=by
  rw [Nat.card_congr (edgeFiberEquiv P q),Nat.card_fin]

 theorem twice_edge_card [Finite V] : 2*Nat.card (Edge P)=Nat.card V:=by
  have h:=Nat.card_congr (endpointsEquiv P)
  rw [Nat.card_prod,Nat.card_fin] at h
  omega

section Finite
variable [Fintype V]
noncomputable local instance matchingEdgeFintype : Fintype (Edge P):=Fintype.ofFinite _

/-- Each original slot occurs exactly once in the literal endpoint sum. -/
theorem sum_endpoints {R : Type*} [AddCommMonoid R] (f : V→ R) :
    (∑q : Edge P,(f (endpoint0 P q)+f (endpoint1 P q)))=∑v : V,f v:=by
  have h:=Equiv.sum_comp (endpointsEquiv P) f
  simpa only [Fintype.sum_prod_type,Fin.sum_univ_two,endpointsEquiv_apply,
    endpoint_zero,endpoint_one] using h

/-- Weighted endpoint incidence at a fixed actual original slot. -/
theorem sum_endpoint_incidence {R : Type*} [AddCommMonoid R]
    (F : Edge P→ R) (v : V) :
    (∑q : Edge P,((if endpoint0 P q=v then F q else 0)+
      (if endpoint1 P q=v then F q else 0)))=F (edgeOf P v):=by
  have h:=sum_endpoints P (fun w=>if w=v then F (edgeOf P w) else 0)
  simpa only [edgeOf_endpoint0,edgeOf_endpoint1,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    using h

end Finite
end EllipsoidFitting.Graph.MatchingEdges

end
