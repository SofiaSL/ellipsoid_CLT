import graph.vertical.root.pair.normalized.retained_collision_kernel
import graph.vertical.root.pair.terminal.gaussian_fresh_weight
import graph.multi.walk.clean.marked
import graph.finite.forbidden

/-!
# Hit rank bound

This module collects the following parts, each in its own section:

- `gaussian_collision_kernel`: The complete original exact-hit collision kernel after its literal Gaussian edge normalization. All signs and joint rank weights remain in the canonical terminal/hit-count mass. The remaining fresh-un
- `hit_rank_bound`: Canonical retained hit support is rank funded. The scalar Code cap keeps both ranks, numerical quotient cardinalities and the exact Gaussian normalization. It is not applied to an unsummed gap/respons
-/

/-! ## `gaussian_collision_kernel` -/

section

/-! The complete original exact-hit collision kernel after its literal
Gaussian edge normalization. All signs and joint rank weights remain in
the canonical terminal/hit-count mass. The remaining fresh-unit factor is
computed before any orientation sum or absolute value. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision CompressedLiftGram
open MultiWalkSource.RawCleanUnitState
variable {K N : ℕ}
noncomputable local instance normalizedGaussianQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _

private theorem normalizedGaussian_jointSignedTerm_mul
    {AR AC : Type} [Finite AR] [Finite AC] {r : Setoid AR} {s : Setoid AC}
    {rs : List (AR × AR)} {cs : List (AC × AC)} {d m : ℕ}
    (F : (Quotient r → Fin m) → (Quotient s → Fin d) → ℝ)
    (b : ℝ) (c : Code AR r rs) (e : Code AC s cs) :
    jointSignedTerm (fun f g => F f g * b) c e = jointSignedTerm F c e * b := by
  unfold jointSignedTerm
  simp_rw [← Finset.sum_mul]
  ring

variable (σ : Fin K → FramedShape) (κ : Fin K → Fin 3) (next : Fin K → Fin K)

theorem normalizedRetainedHitMass_mul
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : Fin N → ℕ) (d m : ℕ) (weight : ℕ → ℕ → ℝ) (a b : ℝ) :
    normalizedRetainedHitMass σ κ next T h d m weight (a * b) =
      normalizedRetainedHitMass σ κ next T h d m weight a * b := by
  unfold normalizedRetainedHitMass jointFilteredSignedSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : normalizedRetainedAllHits σ κ next T h (terminal c) (terminal e)
  · simp only [ht, ite_true]
    have he :
        (fun (_ : Quotient (⊥ : Setoid (NormalizedRetainedRow σ κ T h)) → Fin m)
          (g : Quotient (⊥ : Setoid (NormalizedRetainedCircle σ κ next T h)) → Fin d) =>
            if normalizedRetainedProper σ κ next T h g then a * b else 0) =
        (fun (_ : Quotient (⊥ : Setoid (NormalizedRetainedRow σ κ T h)) → Fin m)
          (g : Quotient (⊥ : Setoid (NormalizedRetainedCircle σ κ next T h)) → Fin d) =>
            (if normalizedRetainedProper σ κ next T h g then a else 0) * b) := by
      funext f g
      by_cases hp : normalizedRetainedProper σ κ next T h g <;>
        simp only [hp, ite_true, ite_false, zero_mul]
    rw [he, normalizedGaussian_jointSignedTerm_mul]
    ring
  · simp only [ht, ite_false, zero_mul]

/-- The retained edge count uses the same actual terminal and the number
of hit units on each original strand. -/
noncomputable def normalizedGaussianRetainedHitMass
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : Fin N → ℕ) (d m : ℕ) (weight : ℕ → ℕ → ℝ) : ℝ :=
  normalizedRetainedHitMass σ κ next T h d m weight
    ((d : ℝ)⁻¹ ^ (2 * (edgeCountAt σ T.length + 2 * ∑ i, h i)))

private theorem normalizedGaussian_edge_factor (a : ℝ) (E F : ℕ) :
    a ^ (2 * (E + 2 * F)) = a ^ (2 * E) * (a ^ 4) ^ F := by
  have hn : 2 * (E + 2 * F) = 2 * E + 4 * F := by omega
  rw [hn, pow_add]
  simp only [pow_mul]

variable (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (H : Finset (IntrinsicUnit X))

/-- The complete retained signed mass has no dependence on discarded
positions or orientations after Gaussian normalization. -/
theorem terminalRetainedHitMass_gaussian_eq_normalized
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (d m : ℕ) (weight : ℕ → ℕ → ℝ) :
    terminalRetainedHitMass σ κ next X H d m weight
        ((d : ℝ)⁻¹ ^ (2 * edgeCountAt σ X.length)) =
      normalizedGaussianRetainedHitMass σ κ next (cleanStreamEquiv X).1.val
        (hitUnitCount X H) d m weight *
          ((d : ℝ)⁻¹ ^ 4) ^ Fintype.card {z : IntrinsicUnit X // z ∉ H} := by
  rw [terminalRetainedHitMass_eq_normalizedRetainedHitMass σ κ next X H hs]
  have hE : terminalRetainedEdgeCount σ κ X H =
      edgeCountAt σ (cleanStreamEquiv X).1.val.length + 2 * ∑ i, hitUnitCount X H i := by
    rw [hitUnitCount_sum]
    rfl
  have ha : (d : ℝ)⁻¹ ^ (2 * edgeCountAt σ X.length) =
      (d : ℝ)⁻¹ ^ (2 * (edgeCountAt σ (cleanStreamEquiv X).1.val.length +
        2 * ∑ i, hitUnitCount X H i)) *
          ((d : ℝ)⁻¹ ^ 4) ^ Fintype.card {z : IntrinsicUnit X // z ∉ H} := by
    rw [terminalRetainedEdgeCount_add_fresh σ κ X H, hE]
    exact normalizedGaussian_edge_factor _ _ _
  rw [ha, normalizedRetainedHitMass_mul]
  rfl

/-- Exact original source-code factorization with Gaussian normalization.
The untouched unit weight is the honest HALF-orientation aspect factor;
all retained collision signs and rank weights remain in the first factor. -/
theorem compactSourceHitValue_normalized_gaussian
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2 * ((m : ℝ) / (d : ℝ)^2) = γ) (weight : ℕ → ℕ → ℝ) :
    compactSourceHitValue σ κ next X d m H weight
        (fun _ _ => (d : ℝ)⁻¹ ^ (2 * edgeCountAt σ X.length)) =
      normalizedGaussianRetainedHitMass σ κ next (cleanStreamEquiv X).1.val
        (hitUnitCount X H) d m weight *
          (gramFiniteFeatureScale d * γ / 2) ^ Fintype.card {z : IntrinsicUnit X // z ∉ H} := by
  rw [compactSourceHitValue_eq_terminalRetainedHitMass σ κ next X H hs,
    terminalRetainedHitMass_gaussian_eq_normalized σ κ next X H hs]
  rw [mul_assoc, ← mul_pow]
  have hw : (d : ℝ)⁻¹^4 * ((m : ℝ) * (d.descFactorial 2 : ℝ)) =
      gramFiniteFeatureScale d * γ / 2 := by
    rw [mul_comm]
    exact normalizedFreshUnitWeight_aspect d m hd hcal
  rw [hw]

/-- Count every discarded actual unit once across its original shared
strand; the gap parser does not duplicate source and target incidences. -/
theorem freshUnit_card_eq_markedGap_unmarkedLength :
    Fintype.card {z : IntrinsicUnit X // z ∉ H} =
      ∑ i : Fin N, MarkedWordGaps.unmarkedLength
        ((cleanMarkedGapEquiv ⟨X, H⟩).2 i) := by
  have hc : Fintype.card (IntrinsicUnit X) = ∑ i : Fin N, X.units i := by
    simp only [IntrinsicUnit, Fintype.card_sigma, Fintype.card_fin]
  have hf := Fintype.card_subtype_compl (fun z : IntrinsicUnit X => z ∈ H)
  rw [Fintype.card_coe] at hf
  have hu : (∑ i : Fin N, X.units i) = H.card +
      ∑ i : Fin N, MarkedWordGaps.unmarkedLength
        ((cleanMarkedGapEquiv ⟨X, H⟩).2 i) := by
    simp_rw [cleanMarkedGapEquiv_units X H]
    rw [Finset.sum_add_distrib, cleanMarkedGapEquiv_total_marks]
  omega

/-- The numerical factor on the literal marked-gap chart is independent
of every orientation letter. Only the genuine terminal, hit counts and
total unmarked gap length remain; all signs are still inside the mass. -/
theorem compactSourceHitValue_eq_markedGap_gaussian_kernel
    (hs : StructurallyAdmissibleAt σ κ X.length next X.raw)
    (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2 * ((m : ℝ) / (d : ℝ)^2) = γ) (weight : ℕ → ℕ → ℝ) :
    compactSourceHitValue σ κ next X d m H weight
        (fun _ _ => (d : ℝ)⁻¹ ^ (2 * edgeCountAt σ X.length)) =
      normalizedGaussianRetainedHitMass σ κ next (cleanMarkedGapEquiv ⟨X, H⟩).1.val
        (fun i => ((cleanMarkedGapEquiv ⟨X, H⟩).2 i).2.length) d m weight *
          (gramFiniteFeatureScale d * γ / 2) ^
            (∑ i : Fin N, MarkedWordGaps.unmarkedLength
              ((cleanMarkedGapEquiv ⟨X, H⟩).2 i)) := by
  have ht : (cleanMarkedGapEquiv ⟨X, H⟩).1.val = (cleanStreamEquiv X).1.val := rfl
  have hh : (fun i => ((cleanMarkedGapEquiv ⟨X, H⟩).2 i).2.length) = hitUnitCount X H := by
    funext i
    exact cleanMarkedGapEquiv_hit_count X H i
  rw [ht, hh, ← freshUnit_card_eq_markedGap_unmarkedLength σ κ X H]
  exact compactSourceHitValue_normalized_gaussian σ κ next X H hs d m hd hcal weight

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `hit_rank_bound` -/

section

/-! Canonical retained hit support is rank funded. The scalar Code cap
keeps both ranks, numerical quotient cardinalities and the exact Gaussian
normalization. It is not applied to an unsummed gap/response profile. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FiniteCollision

private theorem tracked_support_card_le_two_ranks
    {AR AC J V : Type} [Fintype J] [Fintype V]
    {rR : Setoid AR} {rC : Setoid AC}
    {rs : List (AR×AR)} {cs : List (AC×AC)}
    (row : J→ Quotient rR) (circle : J×V→ Quotient rC)
    (hr : Function.Injective row) (hc : Function.Injective circle)
    (c : Code AR rR rs) (e : Code AC rC cs)
    (hall : ∀z : J,row z∈support c ∨∃u : V,circle (z,u)∈support e) :
    Fintype.card J ≤ 2*rank c+2*rank e := by
  let R : Finset J:=Finset.univ.filter (fun z=>row z∈support c)
  let C : Finset (J×V):=Finset.univ.filter (fun z=>circle z∈support e)
  have hR : R.card ≤ (support c).card:=by
    apply Finset.card_le_card_of_injOn row
    · intro z hz
      exact (Finset.mem_filter.mp hz).2
    · exact hr.injOn
  have hC : C.card ≤ (support e).card:=by
    apply Finset.card_le_card_of_injOn circle
    · intro z hz
      exact (Finset.mem_filter.mp hz).2
    · exact hc.injOn
  have hcover : (Finset.univ : Finset J)⊆R∪C.image Prod.fst:=by
    intro z _
    rcases hall z with hz|hz
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
    · obtain ⟨u,hu⟩:=hz
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(z,u),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩)
  calc
    _=(Finset.univ : Finset J).card:=(Finset.card_univ).symm
    _≤(R∪C.image Prod.fst).card:=Finset.card_le_card hcover
    _≤ R.card+(C.image Prod.fst).card:=Finset.card_union_le _ _
    _≤(support c).card+(support e).card:=
      Nat.add_le_add hR (Finset.card_image_le.trans hC)
    _≤2*rank c+2*rank e:=
      Nat.add_le_add (support_card_le c) (support_card_le e)

section Scalar
variable {AR AC : Type} [Finite AR] [Finite AC]
noncomputable local instance rankCapQuotientFintype {A : Type} [Finite A]
    (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

/-- This generic finite-label cap is valid even in empty dimensions.
No independence of any retained proper coordinates is asserted. -/
theorem jointSignedTerm_proper_abs_le_color_mass
    {r : Setoid AR} {s : Setoid AC}
    {rs : List (AR×AR)} {cs : List (AC×AC)} {d m : ℕ}
    (P : (Quotient s→ Fin d)→ Prop) [DecidablePred P]
    (a : ℝ) (ha : 0≤ a) (c : Code AR r rs) (e : Code AC s cs) :
    |jointSignedTerm (fun (_ : Quotient r→ Fin m) g=>if P g then a else 0) c e| ≤
      (m : ℝ)^Nat.card (Quotient (terminal c)) *
        (d : ℝ)^Nat.card (Quotient (terminal e))*a := by
  have hn : 0≤∑_f : Quotient (terminal c)→ Fin m,
      ∑g : Quotient (terminal e)→ Fin d,if P (g∘classMap e) then a else 0 := by
    apply Finset.sum_nonneg
    intro f _
    apply Finset.sum_nonneg
    intro g _
    split_ifs <;> positivity
  calc
    _=∑_f : Quotient (terminal c)→ Fin m,
      ∑g : Quotient (terminal e)→ Fin d,if P (g∘classMap e) then a else 0 := by
      unfold jointSignedTerm
      rw [abs_mul,abs_mul,abs_pow,abs_pow]
      simp only [abs_neg,abs_one,one_pow,one_mul]
      exact abs_of_nonneg hn
    _≤∑_f : Quotient (terminal c)→ Fin m,
        ∑_g : Quotient (terminal e)→ Fin d,a := by
      apply Finset.sum_le_sum
      intro f _
      apply Finset.sum_le_sum
      intro g _
      split_ifs <;> first | exact le_rfl | exact ha
    _=_:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.card_eq_fintype_card]
      ring
end Scalar
end EllipsoidFitting.Graph.FiniteCollision

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision
open MultiWalkSource.RawCleanUnitState
variable {K N : ℕ}
noncomputable local instance normalizedRankQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)
  (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (h : Fin N→ℕ)

abbrev NormalizedRetainedRowCode :=
  Code (NormalizedRetainedRow σ κ T h) ⊥ (normalizedHitRowPairs σ κ T h)
abbrev NormalizedRetainedCircleCode :=
  Code (NormalizedRetainedCircle σ κ next T h) ⊥ (normalizedHitCirclePairs σ κ next T h)

private theorem normalizedRank_bottom_support_iff {A : Type} {ps : List (A×A)}
    (c : Code A ⊥ ps) (x : A) :
    Quotient.mk (⊥ : Setoid A) x∈support c ↔ NontrivialRetainedTag (terminal c) x := by
  rw [mk_mem_support_iff]
  change (∃y,¬x=y ∧(terminal c).r x y) ↔ ∃y,y≠x ∧(terminal c).r x y
  constructor
  · rintro ⟨y,hne,ht⟩
    exact ⟨y,fun he=>hne he.symm,ht⟩
  · rintro ⟨y,hne,ht⟩
    exact ⟨y,fun he=>hne he.symm,ht⟩

/-- Every retained normalized tag is distinct at the genuine bottom
initial quotient. The all-hit filter therefore has sharp rank support,
without an original witness, source injection or actual Code inverse. -/
theorem normalizedRetainedAllHits_sum_le_two_ranks
    (c : NormalizedRetainedRowCode σ κ T h)
    (e : NormalizedRetainedCircleCode σ κ next T h)
    (hall : normalizedRetainedAllHits σ κ next T h (terminal c) (terminal e)) :
    (∑i : Fin N,h i) ≤ 2*rank c+2*rank e := by
  let row : (Σi : Fin N,Fin (h i))→ Quotient (⊥ : Setoid (NormalizedRetainedRow σ κ T h)):=
    fun z=>Quotient.mk _ (.inr z)
  let circle : ((Σi : Fin N,Fin (h i))×Fin 2)→
      Quotient (⊥ : Setoid (NormalizedRetainedCircle σ κ next T h)):=
    fun z=>Quotient.mk _ (.inr z)
  have hr : Function.Injective row:=by
    intro x y he
    have hh : (Sum.inr x : NormalizedRetainedRow σ κ T h)=Sum.inr y:=Quotient.exact he
    exact Sum.inr.inj hh
  have hc : Function.Injective circle:=by
    intro x y he
    have hh : (Sum.inr x : NormalizedRetainedCircle σ κ next T h)=Sum.inr y:=Quotient.exact he
    exact Sum.inr.inj hh
  have hs (z : Σi : Fin N,Fin (h i)) :
      row z∈support c ∨∃u : Fin 2,circle (z,u)∈support e := by
    rcases hall z with hz|hz
    · exact Or.inl ((normalizedRank_bottom_support_iff c (.inr z)).mpr hz)
    · obtain ⟨u,hu⟩:=hz
      exact Or.inr ⟨u,(normalizedRank_bottom_support_iff e (.inr (z,u))).mpr hu⟩
  simpa only [Fintype.card_sigma,Fintype.card_fin] using
    tracked_support_card_le_two_ranks row circle hr hc c e hs

theorem normalizedRetainedAllHits_false_of_rank_lt
    (c : NormalizedRetainedRowCode σ κ T h)
    (e : NormalizedRetainedCircleCode σ κ next T h)
    (hr : 2*rank c+2*rank e < ∑i : Fin N,h i) :
    ¬normalizedRetainedAllHits σ κ next T h (terminal c) (terminal e) := by
  intro hall
  have hh:=normalizedRetainedAllHits_sum_le_two_ranks σ κ next T h c e hall
  omega

theorem normalizedRetainedAllHits_orientation_factor_le
    (c : NormalizedRetainedRowCode σ κ T h)
    (e : NormalizedRetainedCircleCode σ κ next T h)
    (hall : normalizedRetainedAllHits σ κ next T h (terminal c) (terminal e)) :
    (2 : ℝ)^(∑i : Fin N,h i) ≤ 4^(rank c+rank e) := by
  have hh:=normalizedRetainedAllHits_sum_le_two_ranks σ κ next T h c e hall
  have hn : (∑i : Fin N,h i)≤2*(rank c+rank e):=by omega
  calc
    _≤(2 : ℝ)^(2*(rank c+rank e)):=pow_le_pow_right₀ (by norm_num) hn
    _=_:=by rw [pow_mul];norm_num

/-- A scalar canonical Code summand. Its cap below is a reusable finite
fact; it is not an absolute-value step on an unsummed gap response. -/
noncomputable def normalizedGaussianCodeTerm (d m : ℕ) (weight : ℕ→ℕ→ℝ)
    (c : NormalizedRetainedRowCode σ κ T h)
    (e : NormalizedRetainedCircleCode σ κ next T h) : ℝ :=
  if normalizedRetainedAllHits σ κ next T h (terminal c) (terminal e) then
    weight (rank c) (rank e) *
      jointSignedTerm
        (fun (_ : Quotient (⊥ : Setoid (NormalizedRetainedRow σ κ T h))→ Fin m)
          (g : Quotient (⊥ : Setoid (NormalizedRetainedCircle σ κ next T h))→ Fin d)=>
          if normalizedRetainedProper σ κ next T h g then
            (d : ℝ)⁻¹^(2*(edgeCountAt σ T.length+2*∑i,h i)) else 0) c e
  else 0

theorem normalizedGaussianRetainedHitMass_eq_code_sum (d m : ℕ) (weight : ℕ→ℕ→ℝ) :
    normalizedGaussianRetainedHitMass σ κ next T h d m weight=
      ∑c : NormalizedRetainedRowCode σ κ T h,
        ∑e : NormalizedRetainedCircleCode σ κ next T h,
          normalizedGaussianCodeTerm σ κ next T h d m weight c e := rfl

/-- Honest color-cardinality and Gaussian normalization bound, with both
rank weights and the proved finite hit/rank filter retained. It asserts
no independent retained coordinate fibers and requires no positive d. -/
theorem normalizedGaussianCodeTerm_abs_le (d m : ℕ) (weight : ℕ→ℕ→ℝ)
    (c : NormalizedRetainedRowCode σ κ T h)
    (e : NormalizedRetainedCircleCode σ κ next T h) :
    |normalizedGaussianCodeTerm σ κ next T h d m weight c e| ≤
      if (∑i : Fin N,h i)≤2*rank c+2*rank e then
        |weight (rank c) (rank e)| *
          (m : ℝ)^Nat.card (Quotient (terminal c)) *
          (d : ℝ)^Nat.card (Quotient (terminal e)) *
            (d : ℝ)⁻¹^(2*(edgeCountAt σ T.length+2*∑i,h i))
      else 0 := by
  by_cases hall : normalizedRetainedAllHits σ κ next T h (terminal c) (terminal e)
  · have hh:=normalizedRetainedAllHits_sum_le_two_ranks σ κ next T h c e hall
    rw [normalizedGaussianCodeTerm,ite_eq_left hall,ite_eq_left hh,abs_mul]
    have he:=jointSignedTerm_proper_abs_le_color_mass (d:=d) (m:=m)
      (normalizedRetainedProper σ κ next T h)
      ((d : ℝ)⁻¹^(2*(edgeCountAt σ T.length+2*∑i,h i))) (by positivity) c e
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he (abs_nonneg (weight (rank c) (rank e)))
  · rw [normalizedGaussianCodeTerm,ite_eq_right hall,abs_zero]
    split_ifs <;> positivity
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
