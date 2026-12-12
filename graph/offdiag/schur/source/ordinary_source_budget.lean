import graph.offdiag.schur.source.boundary_angular_pair
import graph.offdiag.schur.component.dimension_mass
import graph.wick.matching_edge_chart
import graph.horizontal.source
import Mathlib.Algebra.Order.Ring.Pow
import graph.offdiag.schur.source.only_circle

/-!
# Ordinary source budget

This module collects the following parts, each in its own section:

- `angular_faces`: A genuine quotient map from original angular faces onto all source cycle owners, Gram rectangles, and output-H₂ faces. This proves the needed face lower bound without a supplied contour classification
- `finite_feature_funding`
- `ordinary_source_budget`
-/

/-! ## `angular_faces` -/

section

/-! A genuine quotient map from original angular faces onto all source
cycle owners, Gram rectangles, and output-H₂ faces. This proves the needed
face lower bound without a supplied contour classification. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type*} [Fintype I]

@[simp] theorem sourceAngularOwnership_left {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    (sourceAngularOwnership hτ).owner (0 : Fin (τ.interior+2))=none :=
  (sourceAngularOwnership hτ).left_none
@[simp] theorem sourceAngularOwnership_right {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    (sourceAngularOwnership hτ).owner (1 : Fin (τ.interior+2))=none :=
  (sourceAngularOwnership hτ).right_none

abbrev AngularFaceOwner (τ : I→ FramedShape) (l : I→ℕ) :=
  Σb : I,Option (Fin (τ b).squares)⊕(Fin (l b)⊕Unit)

noncomputable def physicalAngularFaceOwner (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Circle τ l→ AngularFaceOwner τ l
  | Sum.inl ⟨b,c⟩=>⟨b,Sum.inl ((sourceAngularOwnership (hshape b)).owner c)⟩
  | Sum.inr (Sum.inl ⟨b,e,_⟩)=>⟨b,Sum.inr (Sum.inl e)⟩
  | Sum.inr (Sum.inr b)=>⟨b,Sum.inr (Sum.inr ())⟩

noncomputable def slotAngularFaceOwner (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) : AngularFaceOwner τ l :=
  physicalAngularFaceOwner τ l hshape (factorCircle τ l z.1)

omit [Fintype I] in
private theorem natCard_optionFin (n : ℕ) : Nat.card (Option (Fin n))=n+1:=by
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]

 theorem angularFaceOwner_card (τ : I→ FramedShape) (l : I→ℕ) :
    Nat.card (AngularFaceOwner τ l)=Nat.card (Row τ l)+Fintype.card I := by
  simp only [AngularFaceOwner,Row,VerticalRootPairGramWick.SourceRows,VerticalRootPairGramWick.WalkRows,Nat.card_sigma,Nat.card_sum,natCard_optionFin,Nat.card_fin,
    Nat.card_unique,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_id,mul_one]
  omega

 omit [Fintype I] in
 theorem slotAngularFaceOwner_source_constant (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (q : Fin (τ b).squares)
    (e v w : Fin 2) :
    slotAngularFaceOwner τ l hshape (sourceAngularEnumeration τ l hshape b q (e,v)).val=
      slotAngularFaceOwner τ l hshape (sourceAngularEnumeration τ l hshape b q (e,w)).val := by
  fin_cases e
  · obtain ⟨p,_,hp⟩:=sourceAngularOwner_parent (hshape b) q
    change (⟨b,Sum.inl ((sourceAngularOwnership (hshape b)).owner
      (sourceParentSlotsEquiv (hshape b) q v).val.1)⟩ : AngularFaceOwner τ l)=
        ⟨b,Sum.inl ((sourceAngularOwnership (hshape b)).owner
          (sourceParentSlotsEquiv (hshape b) q w).val.1)⟩
    exact congrArg (fun a : Option (Fin (τ b).squares)=>(⟨b,Sum.inl a⟩ : AngularFaceOwner τ l))
      ((hp (sourceParentSlotsEquiv (hshape b) q v)).trans (hp (sourceParentSlotsEquiv (hshape b) q w)).symm)
  · change (⟨b,Sum.inl ((sourceAngularOwnership (hshape b)).owner
      (sourceDescendantSlotsEquiv (hshape b) q v).val.1)⟩ : AngularFaceOwner τ l)=
        ⟨b,Sum.inl ((sourceAngularOwnership (hshape b)).owner
          (sourceDescendantSlotsEquiv (hshape b) q w).val.1)⟩
    exact congrArg (fun a : Option (Fin (τ b).squares)=>(⟨b,Sum.inl a⟩ : AngularFaceOwner τ l))
      ((sourceAngularOwner_descendant (hshape b) q (sourceDescendantSlotsEquiv (hshape b) q v)).trans
        (sourceAngularOwner_descendant (hshape b) q (sourceDescendantSlotsEquiv (hshape b) q w)).symm)

 omit [Fintype I] in
 theorem slotAngularFaceOwner_walk_constant (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (q : Fin (l b+1))
    (e v w : Fin 2) :
    slotAngularFaceOwner τ l hshape (rowEndpointSlot τ l hshape (Sum.inr ⟨b,q⟩) e v)=
      slotAngularFaceOwner τ l hshape (rowEndpointSlot τ l hshape (Sum.inr ⟨b,q⟩) e w) := by
  induction q using Fin.cases with
  | zero =>
    change physicalAngularFaceOwner τ l hshape (factorCircle τ l (outputRowEndpointSlot τ l b e v).1)=
      physicalAngularFaceOwner τ l hshape (factorCircle τ l (outputRowEndpointSlot τ l b e w).1)
    fin_cases e
    · rfl
    · change physicalAngularFaceOwner τ l hshape (factorCircle τ l (outputNeighborFactor τ l b v))=
        physicalAngularFaceOwner τ l hshape (factorCircle τ l (outputNeighborFactor τ l b w))
      by_cases hl : l b=0
      · fin_cases v <;> fin_cases w <;>
          simp [outputNeighborFactor,hl,factorCircle,physicalAngularFaceOwner]
      · fin_cases v <;> fin_cases w <;>
          simp [outputNeighborFactor,hl,factorCircle,physicalAngularFaceOwner]
  | succ q =>
    change physicalAngularFaceOwner τ l hshape
      (factorCircle τ l (freeRowFactor τ l b q (finProdFinEquiv (e,v))))=
      physicalAngularFaceOwner τ l hshape
        (factorCircle τ l (freeRowFactor τ l b q (finProdFinEquiv (e,w))))
    by_cases hq : q.val+1=l b
    · fin_cases e <;> fin_cases v <;> fin_cases w <;>
        simp [finProdFinEquiv,freeRowFactor,hq,factorCircle,physicalAngularFaceOwner]
    · fin_cases e <;> fin_cases v <;> fin_cases w <;>
        simp [finProdFinEquiv,freeRowFactor,hq,factorCircle,physicalAngularFaceOwner]

 omit [Fintype I] in
 theorem sourceAngularMatching_faceOwner (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    slotAngularFaceOwner τ l hshape ((sourceAngularMatching τ l hshape).val z)=
      slotAngularFaceOwner τ l hshape z := by
  obtain ⟨⟨r,e,v⟩,rfl⟩:=(angularGlobalSlotEquiv τ l hshape).surjective z
  rw [sourceAngularMatching_chart]
  cases r with
  | inl r =>
    rcases r with ⟨b,q⟩
    exact slotAngularFaceOwner_source_constant τ l hshape b q e (Equiv.swap 0 1 v) v
  | inr r =>
    rcases r with ⟨b,q⟩
    exact slotAngularFaceOwner_walk_constant τ l hshape b q e (Equiv.swap 0 1 v) v

 omit [Fintype I] in
 theorem slotAngularFaceOwner_surjective (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Surjective (slotAngularFaceOwner τ l hshape) := by
  rintro ⟨b,(q|(e|u))⟩
  · cases q with
    | none =>
      refine ⟨⟨Sum.inl ⟨b,Sum.inl (Sum.inr 0)⟩,⟨0,by change 0 < 1;omega⟩⟩,?_⟩
      change (⟨b,Sum.inl ((sourceAngularOwnership (hshape b)).owner (τ b).toShape.left)⟩ : AngularFaceOwner τ l)=_
      exact congrArg (fun a : Option (Fin (τ b).squares)=>(⟨b,Sum.inl a⟩ : AngularFaceOwner τ l))
        (sourceAngularOwnership (hshape b)).left_none
    | some q =>
      let a:=sourceDescendantSlotsEquiv (hshape b) q 0
      refine ⟨sourceRawSlot τ l (fun _=>0) b q a.val,?_⟩
      change (⟨b,Sum.inl ((sourceAngularOwnership (hshape b)).owner a.val.1)⟩ : AngularFaceOwner τ l)=_
      rw [sourceAngularOwner_descendant]
  · refine ⟨⟨Sum.inl ⟨b,Sum.inr (e,0)⟩,⟨0,by change 0 < 1;omega⟩⟩,rfl⟩
  · cases u
    exact ⟨rootCircleSlot τ l (fun _=>0) b ⟨0,by change 0 < 2;omega⟩,rfl⟩

noncomputable def angularPhysicalFaceSetoid (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Setoid (GlobalSlots (sectorDegree τ l (fun _=>0))) :=
  Setoid.ker (fun z=>factorCircle τ l z.1)⊔matchingSetoid (sourceAngularMatching τ l hshape)

 omit [Fintype I] in
 theorem angularPhysicalFaceSetoid_le_owner (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    angularPhysicalFaceSetoid τ l hshape≤ Setoid.ker (slotAngularFaceOwner τ l hshape) := by
  apply sup_le
  · intro a b h
    exact congrArg (physicalAngularFaceOwner τ l hshape) h
  · rintro a b (h|h)
    · exact congrArg (slotAngularFaceOwner τ l hshape) h
    · change a=(sourceAngularMatching τ l hshape).val b at h
      rw [h]
      exact sourceAngularMatching_faceOwner τ l hshape b

noncomputable def angularPhysicalFaceOwnerMap (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Quotient (angularPhysicalFaceSetoid τ l hshape)→ AngularFaceOwner τ l :=
  Quotient.lift (slotAngularFaceOwner τ l hshape)
    (fun _ _ h=>angularPhysicalFaceSetoid_le_owner τ l hshape h)

 omit [Fintype I] in
 theorem angularPhysicalFaceOwnerMap_surjective (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Surjective (angularPhysicalFaceOwnerMap τ l hshape) := by
  intro u
  obtain ⟨z,hz⟩:=slotAngularFaceOwner_surjective τ l hshape u
  exact ⟨Quotient.mk _ z,hz⟩

 theorem angularPhysicalFace_count_ge_rows_add_copies (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (Row τ l)+Fintype.card I≤ Nat.card (Quotient (angularPhysicalFaceSetoid τ l hshape)) := by
  rw [←angularFaceOwner_card τ l]
  exact Nat.card_le_card_of_surjective (angularPhysicalFaceOwnerMap τ l hshape)
    (angularPhysicalFaceOwnerMap_surjective τ l hshape)
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `finite_feature_funding` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport

/-- A literal finite-feature estimate at the fixed dimension threshold.
There is no cutoff or walk-length premise in this Bernoulli bound. -/
theorem sourceFiniteFeature_inverse_pow_256 (d : ℕ) (hd : 2000  ≤  d) :
    ((1 - 1 / (d : ℝ))⁻¹) ^ 256  ≤  (2 : ℝ) := by
  have hdR : (2000 : ℝ)  ≤  d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hi0 : (0 : ℝ)  ≤  1 / (d : ℝ) := by positivity
  have hi : 1 / (d : ℝ)  ≤  (1 / 2000 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hdR
  let a : ℝ := 1 - 1 / (d : ℝ)
  have ha : 0 < a := by dsimp only [a]; linarith
  have hb := one_add_mul_sub_le_pow (a := a) (by linarith : (-1 : ℝ)  ≤  a) 256
  have hh : (1 / 2 : ℝ)  ≤  a ^ 256 := by
    dsimp only [a] at hb ⊢
    norm_num only [Nat.cast_ofNat] at hb
    linarith
  change (a⁻¹) ^ 256  ≤  (2 : ℝ)
  calc
    _ = 1 / a ^ 256 := by rw [inv_pow, one_div]
    _  ≤  1 / (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hh
    _ = 2 := by norm_num

/-- The actual own terminal-length reserve is enough to control the
finite-feature correction. This consumes precisely the displayed length
bound; it neither supplies that bound nor counts a terminal family. -/
theorem sourceFiniteFeature_inverse_profile_le
    (d S j u F : ℕ) (hd : 2000  ≤  d)
    (hF : F  ≤  8 * S + 9 * j + 212 * u) :
    1 / (1 - 1 / (d : ℝ)) ^ F  ≤  (2 : ℝ) ^ (S + j + u) := by
  have hdR : (2000 : ℝ)  ≤  d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hi0 : (0 : ℝ)  ≤  1 / (d : ℝ) := by positivity
  have hi : 1 / (d : ℝ)  ≤  (1 / 2000 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hdR
  let a : ℝ := 1 - 1 / (d : ℝ)
  have ha : 0 < a := by dsimp only [a]; linarith
  have ha1 : a  ≤  1 := by dsimp only [a]; linarith
  have hbase : (1 : ℝ)  ≤  a⁻¹ := by
    have hdiv : (1 : ℝ)  ≤  1 / a :=
      (le_div_iff₀ ha).mpr (by simpa only [one_mul] using ha1)
    simpa only [one_div] using hdiv
  have hF' : F  ≤  256 * (S + j + u) := by omega
  change 1 / a ^ F  ≤  (2 : ℝ) ^ (S + j + u)
  calc
    _ = (a⁻¹) ^ F := by rw [inv_pow, one_div]
    _  ≤  (a⁻¹) ^ (256 * (S + j + u)) := pow_le_pow_right₀ hbase hF'
    _ = ((a⁻¹) ^ 256) ^ (S + j + u) := by rw [pow_mul]
    _  ≤  (2 : ℝ) ^ (S + j + u) :=
      pow_le_pow_left₀ (by positivity)
        (sourceFiniteFeature_inverse_pow_256 d hd) _

/-- The original fixed source vertex allowance pays the exact two-run
cost, the 2^5 choices per square, AND the additional 2 per square from
the finite-feature correction. Only a universal 2^(copies+excess) remains.
The numerical base is 2^6*17^2=18496 < 19683. -/
theorem sourceFiniteFeature_original_vertex_funding {K : ℕ}
    (τ : Fin K  →  FramedShape) (hτ : ∀ b, ProperHorizontalShape (τ b))
    (Dv d u F : ℕ) (hDv : ∀ b, (τ b).toShape.vertexCount  ≤  Dv)
    (hd : 2000  ≤  d)
    (hF : F  ≤  8 * (∑ b : Fin K, (τ b).squares) + 9 * K + 212 * u) :
    (2 : ℝ) ^ (5 * (∑ b : Fin K, (τ b).squares)) *
        (17 : ℝ) ^ (2 * (∑ b : Fin K, (τ b).squares)) /
          (1 - 1 / (d : ℝ)) ^ F * (27 : ℝ) ^ K  ≤ 
      (27 : ℝ) ^ (K * Dv) * (2 : ℝ) ^ (K + u) := by
  let S := ∑ b : Fin K, (τ b).squares
  have hfeature := sourceFiniteFeature_inverse_profile_le d S K u F hd hF
  have hfactor : (2 : ℝ) ^ (5 * S) * (17 : ℝ) ^ (2 * S) *
      (2 : ℝ) ^ (S + K + u) = (18496 : ℝ) ^ S * (2 : ℝ) ^ (K + u) := by
    rw [show S + K + u = S + (K + u) by omega, pow_add, pow_mul, pow_mul]
    calc
      _ = ((2 : ℝ) ^ 5 * (17 : ℝ) ^ 2 * 2) ^ S * (2 : ℝ) ^ (K + u) := by
        rw [mul_pow, mul_pow]
        ring
      _ = _ := by norm_num
  change (2 : ℝ) ^ (5 * S) * (17 : ℝ) ^ (2 * S) /
      (1 - 1 / (d : ℝ)) ^ F * (27 : ℝ) ^ K  ≤  _
  calc
    _ = ((2 : ℝ) ^ (5 * S) * (17 : ℝ) ^ (2 * S) *
        (1 / (1 - 1 / (d : ℝ)) ^ F)) * (27 : ℝ) ^ K := by ring
    _  ≤  ((2 : ℝ) ^ (5 * S) * (17 : ℝ) ^ (2 * S) *
        (2 : ℝ) ^ (S + K + u)) * (27 : ℝ) ^ K := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfeature (by positivity)) (by positivity)
    _ = (18496 : ℝ) ^ S * (27 : ℝ) ^ K * (2 : ℝ) ^ (K + u) := by
      rw [hfactor]
      ring
    _  ≤  (19683 : ℝ) ^ S * (27 : ℝ) ^ K * (2 : ℝ) ^ (K + u) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (by norm_num : (18496 : ℝ)  ≤  19683) S)
          (by positivity)) (by positivity)
    _  ≤  _ := mul_le_mul_of_nonneg_right
      (properHorizontalFamily_exponential_vertex_budget τ hτ Dv hDv) (by positivity)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `ordinary_source_budget` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Scalar
open InitialWrapHermite HorizontalSpaceSupport

noncomputable def perSourceRadiusConstant : ℝ := 4*1922*17^3*10240
noncomputable def sourceRadiusConstant : ℝ := 4*perSourceRadiusConstant

theorem sourceRadiusConstant_pos : 0 < sourceRadiusConstant := by
  unfold sourceRadiusConstant perSourceRadiusConstant
  positivity

/-- The baseline contains only the original source size and source count.
Neither the cutoff nor the maximal surplus-address pool occurs here. -/
theorem twice_baseline_le_original_budget (S j Dv : ℕ) (hj : 0 < j)
    (hb : 3*S+j  ≤  j*Dv) :
    2*baseline S j  ≤ 
      (perSourceRadiusConstant*(27 : ℝ)^Dv*((j*Dv : ℕ) : ℝ)^2)^j := by
  have hs : S+j  ≤  j*Dv := by omega
  have hP : 8*S+10*j  ≤  10*(j*Dv) := by omega
  have hR : 1024*S+512*j+1  ≤  1024*(j*Dv) := by omega
  have hp : ((profilePool S j 0 : ℕ) : ℝ)^j  ≤  (10*((j*Dv : ℕ) : ℝ))^j := by
    have he : ((profilePool S j 0 : ℕ) : ℝ)  ≤  10*((j*Dv : ℕ) : ℝ) := by
      exact_mod_cast (by simpa only [profilePool,mul_zero,add_zero] using hP)
    exact pow_le_pow_left₀ (by positivity) he j
  have hr : ((1024*S+512*j+1 : ℕ) : ℝ)^j  ≤  (1024*((j*Dv : ℕ) : ℝ))^j := by
    have he : ((1024*S+512*j+1 : ℕ) : ℝ)  ≤  1024*((j*Dv : ℕ) : ℝ) := by exact_mod_cast hR
    exact pow_le_pow_left₀ (by positivity) he j
  have hpoly := mul_le_mul hp hr (by positivity) (by positivity)
  have htwo : (2 : ℝ)  ≤  (2 : ℝ)^j := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ)  ≤  2)
      (show 1  ≤  j by omega)
  have hsource : (578 : ℝ)^S  ≤  (27 : ℝ)^(j*Dv) := by
    calc
      _  ≤  (19683 : ℝ)^S := pow_le_pow_left₀ (by norm_num) (by norm_num) S
      _ = (27 : ℝ)^(3*S) := by rw [pow_mul];norm_num
      _  ≤  _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfront := mul_le_mul htwo hsource (by positivity) (by positivity)
  have hprod := mul_le_mul hfront hpoly (by positivity) (by positivity)
  have he : (17 : ℝ)^(2*S+3*j)*(2 : ℝ)^(S+j)=
      ((17 : ℝ)^3*2)^j*(578 : ℝ)^S := by
    rw [pow_add (17 : ℝ) (2*S) (3*j),pow_mul (17 : ℝ) 2 S,
      pow_mul (17 : ℝ) 3 j,pow_add (2 : ℝ) S j]
    have h578 : (578 : ℝ)=(17 : ℝ)^2*2 := by norm_num
    rw [h578,mul_pow,mul_pow]
    ring
  let c : ℝ := (1922 : ℝ)^j*((17 : ℝ)^3*2)^j
  have hc : 0  ≤  c := by dsimp [c];positivity
  have h27 : (27 : ℝ)^(j*Dv)=((27 : ℝ)^Dv)^j := by
    rw [←pow_mul,Nat.mul_comm j Dv]
  have hconstant : perSourceRadiusConstant=2*1922*((17 : ℝ)^3*2)*10*1024 := by
    unfold perSourceRadiusConstant
    ring
  calc
    _ = c*((2*(578 : ℝ)^S)*
        (((profilePool S j 0 : ℕ) : ℝ)^j*((1024*S+512*j+1 : ℕ) : ℝ)^j)) := by
      unfold baseline
      rw [show (1922 : ℝ)^j*(17 : ℝ)^(2*S+3*j)*((profilePool S j 0 : ℕ) : ℝ)^j*
        ((1024*S+512*j+1 : ℕ) : ℝ)^j*(2 : ℝ)^(S+j)=
        (1922 : ℝ)^j*((17 : ℝ)^(2*S+3*j)*(2 : ℝ)^(S+j))*
          ((profilePool S j 0 : ℕ) : ℝ)^j*((1024*S+512*j+1 : ℕ) : ℝ)^j by ring,he]
      dsimp only [c]
      ring
    _  ≤  c*(((2 : ℝ)^j*(27 : ℝ)^(j*Dv))*
        ((10*((j*Dv : ℕ) : ℝ))^j*(1024*((j*Dv : ℕ) : ℝ))^j)) :=
      mul_le_mul_of_nonneg_left hprod hc
    _ = _ := by
      rw [h27,hconstant]
      dsimp only [c]
      simp only [mul_pow,pow_two]
      ring

/-- Exact budget from every ORIGINAL proper source, for arbitrary finite
source index. No independent square-count premise is used. -/
theorem actual_source_square_vertex_budget {I : Type} [Fintype I]
    (τ : I  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i)) (Dv : ℕ)
    (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv) :
    3*(∑i : I,(τ i).squares)+Fintype.card I  ≤  Fintype.card I*Dv := by
  calc
    _ = ∑i : I,(3*(τ i).squares+1) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ = ∑i : I,(τ i).toShape.vertexCount :=
      Finset.sum_congr rfl (fun i _=>(hshape i).vertexCount_eq_three_mul_squares_add_one.symm)
    _  ≤  ∑_i : I,Dv := Finset.sum_le_sum (fun i _=>hDv i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- j=2q is substituted only AFTER the genuine original vertex budget.
Its j^2 source radius costs exactly a universal4 times (q*Dv)^2. -/
theorem actual_even_source_finite_envelope_bound {I : Type} [Fintype I]
    (q : ℕ) (hq : 0 < q) (τ : I  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv E d : ℕ) (hcopies : Fintype.card I=2*q)
    (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv) (hd : 0 < d)
    (hroom : ratio (∑i : I,(τ i).squares) (Fintype.card I) E d  ≤  1/2) :
    (∑u : Fin (E+1),envelope (∑i : I,(τ i).squares) (Fintype.card I) q u.val d)  ≤ 
      (d : ℝ)^(-(q : ℤ))*
        (sourceRadiusConstant*(27 : ℝ)^Dv*((q*Dv : ℕ) : ℝ)^2)^(2*q) := by
  have hj : 0 < Fintype.card I := by omega
  have h := finite_envelope_sum_le_two_baseline (∑i : I,(τ i).squares)
    (Fintype.card I) q E d hj hd hroom
  have hb := twice_baseline_le_original_budget (∑i : I,(τ i).squares)
    (Fintype.card I) Dv hj (actual_source_square_vertex_budget τ hshape Dv hDv)
  have hf : 2*baseline (∑i : I,(τ i).squares) (Fintype.card I)  ≤ 
      (sourceRadiusConstant*(27 : ℝ)^Dv*((q*Dv : ℕ) : ℝ)^2)^(2*q) := by
    apply hb.trans_eq
    rw [hcopies]
    congr 1
    unfold sourceRadiusConstant
    push_cast
    ring
  have hdim : 0  ≤  (d : ℝ)^(-(q : ℤ)) := zpow_nonneg (Nat.cast_nonneg d) _
  have hp := mul_le_mul_of_nonneg_left hf hdim
  calc
    _  ≤  2*(d : ℝ)^(-(q : ℤ))*baseline (∑i : I,(τ i).squares) (Fintype.card I) := h
    _ = (d : ℝ)^(-(q : ℤ))*(2*baseline (∑i : I,(τ i).squares) (Fintype.card I)) := by ring
    _  ≤  _ := hp

end EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Scalar

end
