import graph.vertical.root.pair.normalized.hit_rank_bound
import graph.vertical.root.pair.weighted_aspect_reserve
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.multi.walk.clean.marked_gap
import graph.horizontal.source
import graph.vertical.root.pair.retained.unit_compact_proper

/-!
# Marker pair bounds

This module collects the following parts, each in its own section:

- `gaussian_dimension_ledger`: Canonical per-Code Gaussian dimension bookkeeping. The full proper circle family is bounded by its actual numerical color power; this cap is distinguished from the exact unrestricted color-mass identi
- `marker_pair_bounds`: Uniform canonical source-marker and pair-list sizes on a GENUINE nonempty bounded terminal/hit fiber. Empty artificial boxes supply no base or palette bound. No numerical source independence is assert
-/

/-! ## `gaussian_dimension_ledger` -/

section

/-! Canonical per-Code Gaussian dimension bookkeeping. The full proper
circle family is bounded by its actual numerical color power; this cap
is distinguished from the exact unrestricted color-mass identity. The
row reserve uses the SAME terminal's no-singleton rows, with no Code
inverse and no continuation-cost invariance. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision
open MultiWalkSource.RawCleanUnitState
variable {K n : ℕ}
noncomputable local instance canonical60QuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)
  (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) n)
  (h : Fin n→ℕ)

theorem normalizedRetainedRow_initial_card :
    Nat.card (Quotient (⊥ : Setoid (NormalizedRetainedRow σ κ T h)))=
      rowClassCountAt σ κ T.length T.raw+∑i : Fin n,h i := by
  rw [Nat.card_congr (Setoid.quotientBotEquiv :
    Quotient (⊥ : Setoid (NormalizedRetainedRow σ κ T h))≃
      NormalizedRetainedRow σ κ T h),Nat.card_sum,Nat.card_sigma]
  simp only [Nat.card_fin]
  rfl

theorem normalizedRetainedCircle_initial_card :
    Nat.card (Quotient (⊥ : Setoid (NormalizedRetainedCircle σ κ next T h)))=
      circleClassCountAt σ κ T.length next T.raw+2*∑i : Fin n,h i := by
  rw [Nat.card_congr (Setoid.quotientBotEquiv :
    Quotient (⊥ : Setoid (NormalizedRetainedCircle σ κ next T h))≃
      NormalizedRetainedCircle σ κ next T h),Nat.card_sum,Nat.card_prod,Nat.card_sigma]
  simp only [Nat.card_fin]
  change circleClassCountAt σ κ T.length next T.raw+(∑i : Fin n,h i)*2=_
  omega

theorem normalizedRetainedRow_card_add_rank
    (c : NormalizedRetainedRowCode σ κ T h) :
    Nat.card (Quotient (terminal c))+rank c=
      rowClassCountAt σ κ T.length T.raw+∑i : Fin n,h i :=
  (terminal_card_add_rank c).trans (normalizedRetainedRow_initial_card σ κ T h)

theorem normalizedRetainedCircle_card_add_rank
    (e : NormalizedRetainedCircleCode σ κ next T h) :
    Nat.card (Quotient (terminal e))+rank e=
      circleClassCountAt σ κ T.length next T.raw+2*∑i : Fin n,h i :=
  (terminal_card_add_rank e).trans (normalizedRetainedCircle_initial_card σ κ next T h)

noncomputable def normalizedRetainedEdgeCount : ℕ :=
  edgeCountAt σ T.length+2*∑i : Fin n,h i

noncomputable def normalizedRetainedCollisionDeficit
    (c : NormalizedRetainedRowCode σ κ T h)
    (e : NormalizedRetainedCircleCode σ κ next T h) : ℤ :=
  2*(normalizedRetainedEdgeCount σ κ T h : ℤ)+1-
    (2*(Nat.card (Quotient (terminal c)) : ℤ)+(Nat.card (Quotient (terminal e)) : ℤ))

/-- The exact rank loss is measured against the full SAME terminal,
including all fixed, outer and ghost circle classes. -/
theorem normalizedRetainedCollisionDeficit_eq_add_rank
    (c : NormalizedRetainedRowCode σ κ T h)
    (e : NormalizedRetainedCircleCode σ κ next T h) :
    normalizedRetainedCollisionDeficit σ κ next T h c e=
      classDeficitAt σ κ T.length next T.raw+2*(rank c : ℤ)+(rank e : ℤ) := by
  have hr:=normalizedRetainedRow_card_add_rank σ κ T h c
  have hc:=normalizedRetainedCircle_card_add_rank σ κ next T h e
  unfold normalizedRetainedCollisionDeficit normalizedRetainedEdgeCount classDeficitAt
  omega

/-- Exact UNRESTRICTED numerical color mass, not the proper circle sum.
The d exponent is signed integer arithmetic; no deficit is Nat-clipped. -/
theorem normalizedRetained_color_weight_aspect
    (c : NormalizedRetainedRowCode σ κ T h)
    (e : NormalizedRetainedCircleCode σ κ next T h)
    (d m : ℕ) (hd : 0< d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (m : ℝ)^Nat.card (Quotient (terminal c)) *
      (d : ℝ)^Nat.card (Quotient (terminal e)) *
        (d : ℝ)⁻¹^(2*normalizedRetainedEdgeCount σ κ T h)=
      (γ/2)^Nat.card (Quotient (terminal c)) *
        (d : ℝ)^(1-classDeficitAt σ κ T.length next T.raw-
          2*(rank c : ℤ)-(rank e : ℤ)) := by
  have hw:=normalizedGeneratedColorWeight_aspect (normalizedRetainedEdgeCount σ κ T h)
    (Nat.card (Quotient (terminal c))) (Nat.card (Quotient (terminal e))) d m hd hcal
  change _=(γ/2)^Nat.card (Quotient (terminal c))*
    (d : ℝ)^(1-normalizedRetainedCollisionDeficit σ κ next T h c e) at hw
  have hz : 1-normalizedRetainedCollisionDeficit σ κ next T h c e=
      1-classDeficitAt σ κ T.length next T.raw-2*(rank c : ℤ)-(rank e : ℤ) := by
    rw [normalizedRetainedCollisionDeficit_eq_add_rank]
    ring
  rw [hz] at hw
  exact hw

/-- Honest canonical proper-Code cap after the exact dimension
factorization. The coupled properness condition has only been bounded,
not replaced by an independent label family or a numerical equality. -/
theorem normalizedGaussianCodeTerm_abs_le_aspect
    (d m : ℕ) (hd : 0< d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (weight : ℕ→ℕ→ℝ)
    (c : NormalizedRetainedRowCode σ κ T h)
    (e : NormalizedRetainedCircleCode σ κ next T h) :
    |normalizedGaussianCodeTerm σ κ next T h d m weight c e|≤
      |weight (rank c) (rank e)| *
        ((γ/2)^Nat.card (Quotient (terminal c)) *
          (d : ℝ)^(1-classDeficitAt σ κ T.length next T.raw-
            2*(rank c : ℤ)-(rank e : ℤ))) := by
  have hw:=normalizedRetained_color_weight_aspect σ κ next T h c e d m hd hcal
  have hn : 0≤(γ/2)^Nat.card (Quotient (terminal c)) *
      (d : ℝ)^(1-classDeficitAt σ κ T.length next T.raw-
        2*(rank c : ℤ)-(rank e : ℤ)) := by
    rw [←hw]
    positivity
  have hc : |normalizedGaussianCodeTerm σ κ next T h d m weight c e|≤
      if (∑i : Fin n,h i)≤2*rank c+2*rank e then
        |weight (rank c) (rank e)| *
          ((m : ℝ)^Nat.card (Quotient (terminal c)) *
            (d : ℝ)^Nat.card (Quotient (terminal e)) *
              (d : ℝ)⁻¹^(2*normalizedRetainedEdgeCount σ κ T h))
      else 0 := by
    simpa only [normalizedRetainedEdgeCount,mul_assoc] using
      normalizedGaussianCodeTerm_abs_le σ κ next T h d m weight c e
  split_ifs at hc with hh
  · rw [hw] at hc
    exact hc
  · exact hc.trans (mul_nonneg (abs_nonneg _) hn)

noncomputable def normalizedRetainedPairedBase : ℕ :=
  (∑j : Fin K⊕Fin K,T.length j)+2*∑i : Fin n,h i

noncomputable def normalizedRetainedRowReserve
    (c : NormalizedRetainedRowCode σ κ T h) : ℤ :=
  ((∑b : Fin K,(σ b).squares : ℕ) : ℤ)+2*(K : ℤ)-
    (quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
      T.length T.raw) : ℤ)-2*(rank c : ℤ)

/-- Exact canonical physical-row ledger from T.rows. No assertion about
the continuation costs of a larger original State is needed. -/
theorem normalizedRetained_paired_base_ledger
    (c : NormalizedRetainedRowCode σ κ T h) :
    2*Nat.card (Quotient (terminal c))+
      quotientContinuationCost (rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        T.length T.raw)+2*rank c=
      (∑b : Fin K,(σ b).squares)+(∑j : Fin K⊕Fin K,T.length j)+2*K+2*∑i : Fin n,h i := by
  have ht:=compact_noSingleton_row_ledger σ κ T.length T.raw T.rows
  have hc:=normalizedRetainedRow_card_add_rank σ κ T h c
  omega

theorem normalizedRetained_double_row_eq_full_base_reserve
    (c : NormalizedRetainedRowCode σ κ T h) :
    2*(Nat.card (Quotient (terminal c)) : ℤ)=
      (normalizedRetainedPairedBase σ κ T h : ℤ)+normalizedRetainedRowReserve σ κ T h c := by
  have hh:=normalizedRetained_paired_base_ledger σ κ T h c
  unfold normalizedRetainedPairedBase normalizedRetainedRowReserve
  omega

/-- The aspect contributes precisely a HALF-base before squaring.
The reserve is a signed integer, without a nonnegativity assumption. -/
theorem normalizedRetained_squared_aspect_split
    (c : NormalizedRetainedRowCode σ κ T h) (β : ℝ) (hβ : β≠0) :
    (β^Nat.card (Quotient (terminal c)))^2=
      β^(normalizedRetainedPairedBase σ κ T h)*β^(normalizedRetainedRowReserve σ κ T h c) := by
  have he:=normalizedRetained_double_row_eq_full_base_reserve σ κ T h c
  have hn : ((Nat.card (Quotient (terminal c))*2 : ℕ) : ℤ)=
      2*(Nat.card (Quotient (terminal c)) : ℤ) := by omega
  calc
    _=β^(Nat.card (Quotient (terminal c))*2):=(pow_mul β _ _).symm
    _=β^((Nat.card (Quotient (terminal c))*2 : ℕ) : ℤ):=(zpow_natCast β _).symm
    _=_:=by rw [hn,he,zpow_add₀ hβ,zpow_natCast]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `marker_pair_bounds` -/

section

/-! Uniform canonical source-marker and pair-list sizes on a GENUINE
nonempty bounded terminal/hit fiber. Empty artificial boxes supply no
base or palette bound. No numerical source independence is asserted. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision HorizontalSpaceSupport
open MultiWalkSource.RawCleanUnitState
variable {K n M : ℕ}
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3)
  (T : BoundedMarkedGapTerminal (retainedDegree σ κ) (retainedAttachment σ) n M)
  (h : Fin n→ℕ)

theorem normalizedHits_sum_le_copy_cap
    (s : BoundedTerminalHitSkeleton T.val h M) : (∑i : Fin n,h i) ≤ K*M := by
  have hb:=terminal_length_add_twice_hits_le_cap_of_boundedTerminalHit T.val h M s
  have hc : Fintype.card (Fin K⊕Fin K)*M=2*(K*M) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    ring
  rw [hc] at hb
  omega

private theorem canonicalHitTag_card : Nat.card (Σi : Fin n,Fin (h i))=∑i : Fin n,h i := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]

/-- A per-copy normalized marker is an old marker or a true hit tag.
Bounding the actual hit subtype does not assert independent labels. -/
theorem normalizedHitRowMarker_card_le_uniform
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    (s : BoundedTerminalHitSkeleton T.val h M) (a : Fin K) :
    Nat.card (NormalizedHitRowMarker σ κ T.val h a) ≤ Dv+(K+1)*M+2 := by
  have hH:=normalizedHits_sum_le_copy_cap σ κ T h s
  have hs : (σ a).squares ≤ Dv := by
    have hv:=(hσ a).vertexCount_eq_three_mul_squares_add_one
    have hd:=hDv a
    omega
  have hl:=T.property (.inr a)
  have ho : Nat.card (SourceRowMarker (σ a) (T.val.val.length (.inr a)))=
      T.val.val.length (.inr a)+(σ a).squares+2 := by
    rw [Nat.card_eq_fintype_card]
    simp only [SourceRowMarker,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
    omega
  have hf : Nat.card {z : (Σi : Fin n,Fin (h i)) //cleanRunSourceOccurs T.val.val z.1 a} ≤
      ∑i : Fin n,h i :=
    (Nat.card_le_card_of_injective (Subtype.val :
      {z : (Σi : Fin n,Fin (h i)) //cleanRunSourceOccurs T.val.val z.1 a}→
        (Σi : Fin n,Fin (h i))) Subtype.val_injective).trans_eq (canonicalHitTag_card h)
  rw [Nat.card_sum,ho]
  rw [show (K+1)*M=K*M+M by ring]
  omega

theorem normalizedHitCircleMarker_card_le_uniform
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    (s : BoundedTerminalHitSkeleton T.val h M) (a : Fin K) :
    Nat.card (NormalizedHitCircleMarker σ κ T.val h a) ≤ 2*Dv+2*(K+1)*M+5 := by
  have hH:=normalizedHits_sum_le_copy_cap σ κ T h s
  have hs : (σ a).squares ≤ Dv := by
    have hv:=(hσ a).vertexCount_eq_three_mul_squares_add_one
    have hd:=hDv a
    omega
  have hi:=VerticalRootPairGramWick.properHorizontalShape_balanced (hσ a)
  unfold FramedShape.Balanced at hi
  have hl:=T.property (.inr a)
  have ho : Nat.card (SourceCircleMarker (σ a) (T.val.val.length (.inr a)))=
      (σ a).interior+6+2*T.val.val.length (.inr a) := by
    simp only [SourceCircleMarker,Nat.card_sum,Nat.card_prod,Nat.card_fin]
    omega
  have hf : Nat.card {z : (Σi : Fin n,Fin (h i))×Fin 2 //
      cleanRunSourceOccurs T.val.val z.1.1 a} ≤ 2*∑i : Fin n,h i := by
    have he:=Nat.card_le_card_of_injective (Subtype.val :
      {z : (Σi : Fin n,Fin (h i))×Fin 2 //cleanRunSourceOccurs T.val.val z.1.1 a}→
        ((Σi : Fin n,Fin (h i))×Fin 2)) Subtype.val_injective
    rw [Nat.card_prod,Nat.card_fin,canonicalHitTag_card h] at he
    omega
  rw [Nat.card_sum,ho]
  rw [show 2*(K+1)*M=2*(K*M)+2*M by ring]
  omega

private theorem canonicalOrderedDistinctPair_card_le (A : Type) [Fintype A] :
    Nat.card {p : A×A //p.1≠p.2} ≤ (Nat.card A)^2 := by
  calc
    _ ≤ Nat.card (A×A):=Nat.card_le_card_of_injective
      (Subtype.val : {p : A×A //p.1≠p.2}→ A×A) Subtype.val_injective
    _=_:=by rw [Nat.card_prod,pow_two]

/-- The complete indexed ordered-pair list keeps every occurrence,
including repeated class endpoints; its actual index size is bounded. -/
theorem normalizedHitRowPairs_length_le_uniform
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    (s : BoundedTerminalHitSkeleton T.val h M) :
    (normalizedHitRowPairs σ κ T.val h).length ≤ K*(Dv+(K+1)*M+2)^2 := by
  have he : (normalizedHitRowPairs σ κ T.val h).length=
      ∑a : Fin K,Nat.card {p : NormalizedHitRowMarker σ κ T.val h a×
        NormalizedHitRowMarker σ κ T.val h a //p.1≠p.2} := by
    rw [normalizedHitRowPairs,indexedEdges_length]
    change Fintype.card (Σa : Fin K,{p : NormalizedHitRowMarker σ κ T.val h a×
      NormalizedHitRowMarker σ κ T.val h a //p.1≠p.2})=_
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro a _
    exact Nat.card_eq_fintype_card.symm
  rw [he]
  calc
    _ ≤ ∑_a : Fin K,(Dv+(K+1)*M+2)^2 := by
      apply Finset.sum_le_sum
      intro a _
      exact (canonicalOrderedDistinctPair_card_le _).trans
        (Nat.pow_le_pow_left (normalizedHitRowMarker_card_le_uniform σ κ T h hσ Dv hDv s a) 2)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem normalizedHitCirclePairs_length_le_uniform (next : Fin K→ Fin K)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (Dv : ℕ)
    (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    (s : BoundedTerminalHitSkeleton T.val h M) :
    (normalizedHitCirclePairs σ κ next T.val h).length ≤ K*(2*Dv+2*(K+1)*M+5)^2 := by
  have he : (normalizedHitCirclePairs σ κ next T.val h).length=
      ∑a : Fin K,Nat.card {p : NormalizedHitCircleMarker σ κ T.val h a×
        NormalizedHitCircleMarker σ κ T.val h a //p.1≠p.2} := by
    rw [normalizedHitCirclePairs,indexedEdges_length]
    change Fintype.card (Σa : Fin K,{p : NormalizedHitCircleMarker σ κ T.val h a×
      NormalizedHitCircleMarker σ κ T.val h a //p.1≠p.2})=_
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro a _
    exact Nat.card_eq_fintype_card.symm
  rw [he]
  calc
    _ ≤ ∑_a : Fin K,(2*Dv+2*(K+1)*M+5)^2 := by
      apply Finset.sum_le_sum
      intro a _
      exact (canonicalOrderedDistinctPair_card_le _).trans
        (Nat.pow_le_pow_left (normalizedHitCircleMarker_card_le_uniform σ κ T h hσ Dv hDv s a) 2)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
