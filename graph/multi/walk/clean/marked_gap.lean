import graph.multi.walk.clean.marked_skeleton_run_bound
import graph.offdiag.schur.coupled.source_finite_tensor
import graph.vertical.root.pair.weighted_aspect_reserve

/-!
# Marked gap

This module collects the following parts, each in its own section:

- `marked_gap_response_box`: The actual bounded terminal/hit skeleton family is reindexed by a complete shared-coordinate box. Its profile predicate is removed only where the true signed coupled coefficient vanishes. In the actua
- `marked_gap_geometric_bound`: The complete actual bounded terminal/hit skeleton response has a geometric shared-coordinate bound, uniform in the cutoff. The source is the original inr copy and the response is inl; all signs are su
- `marked_gap_tensor_bound`: The actual bounded terminal/hit skeleton response satisfies the coupled tensor bound. The cap is its literal canonically enumerated physical incidence cap; no claim about the final budget is made.
- `marked_gap_base_budget`: The finite-feature reserve uses the genuine bounded skeleton domain. The base is derived from its actual terminal/hit fiber, including every hit incidence twice, rather than supplied as an independent
-/

/-! ## `marked_gap_response_box` -/

section

/-! The actual bounded terminal/hit skeleton family is reindexed by a
complete shared-coordinate box. Its profile predicate is removed only
where the true signed coupled coefficient vanishes. In the actual chart,
source is inr and response is inl. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteUniformAverage
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {n : ℕ}

abbrev BoundedTerminalHitSkeleton (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :=
  {s : BoundedMarkedGapSkeleton r α n M // s.val.1=T ∧ markedSkeletonHitProfile s.val=h}

abbrev ModeBoundedGapTuple (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :=
  {u : MarkedGapCoordinate h→ℕ // ∀b,gapLengthProfile T h u b ≤ M}

abbrev ProfileBoundedFinGapTuple (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :=
  {u : MarkedGapCoordinate h→ Fin (M+1) //
    ∀b,gapLengthProfile T h (fun z=>(u z).val) b ≤ M}

private def boundedTerminalHitRegroup (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    BoundedTerminalHitSkeleton T h M ≃
      {s : FixedTerminalHitSkeleton T h // ∀b,markedGapSkeletonProfile s.val b ≤ M} where
  toFun s := ⟨⟨s.val.val,s.property⟩,s.val.property⟩
  invFun s := ⟨⟨s.val.val,s.property⟩,s.val.property⟩
  left_inv _s := rfl
  right_inv _s := rfl

/-- Actual bounded skeletons and mode-bounded natural gap coordinates
are complete inverse fibers of the SAME fixed terminal and hit profile. -/
noncomputable def boundedTerminalHitSkeletonGapEquiv
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    BoundedTerminalHitSkeleton T h M ≃ ModeBoundedGapTuple T h M :=
  (boundedTerminalHitRegroup T h M).trans
    ((fixedTerminalHitGapEquiv T h).subtypeEquiv (fun s=>by
      have hs : gapLengthSkeleton T h (fixedTerminalHitGapEquiv T h s)=s.val :=
        congrArg Subtype.val ((fixedTerminalHitGapEquiv T h).symm_apply_apply s)
      have hp : gapLengthProfile T h (fixedTerminalHitGapEquiv T h s)=
          markedGapSkeletonProfile s.val :=
        (gapLengthSkeleton_profile_fun T h _).symm.trans (congrArg markedGapSkeletonProfile hs)
      rw [hp]))

omit [Fintype F] in
theorem coordinate_le_of_mode_bounds (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ)
    (u : ModeBoundedGapTuple T h M) (z : MarkedGapCoordinate h) : u.val z ≤ M := by
  have hz:=gapLength_le_source_of_profile T h (gapLengthProfile T h u.val) u.val rfl z
  exact hz.trans (u.property (markedGapSource T h z))

/-- The coordinate bound is DERIVED from true endpoint mode bounds.
The inverse retains every original natural gap length. -/
noncomputable def modeBoundedGapBoxEquiv
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    ModeBoundedGapTuple T h M ≃ ProfileBoundedFinGapTuple T h M where
  toFun u := ⟨fun z=>⟨u.val z,Nat.lt_succ_of_le (coordinate_le_of_mode_bounds T h M u z)⟩,
    u.property⟩
  invFun u := ⟨fun z=>(u.val z).val,u.property⟩
  left_inv u := by
    apply Subtype.ext
    funext z
    rfl
  right_inv u := by
    apply Subtype.ext
    funext z
    apply Fin.ext
    rfl

noncomputable def boundedTerminalHitSkeletonGapBoxEquiv
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    BoundedTerminalHitSkeleton T h M ≃ ProfileBoundedFinGapTuple T h M :=
  (boundedTerminalHitSkeletonGapEquiv T h M).trans (modeBoundedGapBoxEquiv T h M)

omit [Fintype F] in
theorem boundedTerminalHitSkeletonGapBoxEquiv_symm_skeleton
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ)
    (u : ProfileBoundedFinGapTuple T h M) :
    ((boundedTerminalHitSkeletonGapBoxEquiv T h M).symm u).val.val=
      gapLengthSkeleton T h (fun z=>(u.val z).val) := rfl

noncomputable local instance unique_multi_walk_gap_response_box_1
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T h M) := Fintype.ofFinite _

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteUniformAverage CompressedLiftGram
variable {F R V : Type} [Fintype F] [Fintype R] [Fintype V]
variable {r : F→ℕ} {α : F→ Attachment R (V⊕V)} {n : ℕ}

/-- Literal actual source/response order: the fixed source chart has
source-depth inr and original response-length inl. -/
noncomputable def actualGapTupleResponseProduct
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (d m : ℕ) (γ : ℝ) (M : ℕ)
    (u : MarkedGapCoordinate h→ℕ) : ℝ :=
  ∏v : V,coupledRawPrimitiveTensorMode true d m γ M
    (gapLengthProfile T h u (.inr v)) (gapLengthProfile T h u (.inl v))

noncomputable def actualSkeletonResponseProduct
    (d m : ℕ) (γ : ℝ) (M : ℕ) (s : MarkedGapSkeleton r α n) : ℝ :=
  ∏v : V,coupledRawPrimitiveTensorMode true d m γ M
    (markedGapSkeletonProfile s (.inr v)) (markedGapSkeletonProfile s (.inl v))

omit [Fintype F] in
theorem actualSkeletonResponseProduct_gapLengthSkeleton
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (d m : ℕ) (γ : ℝ) (M : ℕ)
    (u : MarkedGapCoordinate h→ℕ) :
    actualSkeletonResponseProduct d m γ M (gapLengthSkeleton T h u)=
      actualGapTupleResponseProduct T h d m γ M u := by
  unfold actualSkeletonResponseProduct actualGapTupleResponseProduct
  simp only [gapLengthSkeleton_profile]

omit [Fintype F] in
/-- Outside the genuine copy-mode box, a true signed local coefficient
vanishes. This uses triangular support, not a supplied zero-extension rule. -/
theorem actualGapTupleResponseProduct_eq_zero_of_not_bounded
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (d m : ℕ) (γ : ℝ) (M : ℕ)
    (u : MarkedGapCoordinate h→ℕ) (hu : ¬∀b,gapLengthProfile T h u b ≤ M) :
    actualGapTupleResponseProduct T h d m γ M u=0 := by
  obtain ⟨b,hb⟩:=not_forall.mp hu
  unfold actualGapTupleResponseProduct
  cases b with
  | inl v =>
    exact Finset.prod_eq_zero (Finset.mem_univ v)
      (coupledRawPrimitiveTensorMode_true_eq_zero_of_large_joint d m γ M _ _ (by omega))
  | inr v =>
    exact Finset.prod_eq_zero (Finset.mem_univ v)
      (coupledRawPrimitiveTensorMode_true_eq_zero_of_large_joint d m γ M _ _ (by omega))

omit [Fintype F] in
/-- The complete profile-filtered finite box equals the complete
independent box because precisely the excluded true coefficients are zero.
W is an arbitrary real number; every sign is retained. -/
theorem sum_profileBoundedGapResponse_eq_fullBox
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (d m : ℕ) (γ W : ℝ) (M : ℕ) :
    (∑u : ProfileBoundedFinGapTuple T h M,
      W^(∑z : MarkedGapCoordinate h,(u.val z).val)*
        actualGapTupleResponseProduct T h d m γ M (fun z=>(u.val z).val))=
    ∑u : MarkedGapCoordinate h→ Fin (M+1),
      W^(∑z : MarkedGapCoordinate h,(u z).val)*
        actualGapTupleResponseProduct T h d m γ M (fun z=>(u z).val) := by
  have hs:=Fintype.sum_subtype_add_sum_subtype
    (fun u : MarkedGapCoordinate h→ Fin (M+1)=>
      ∀b,gapLengthProfile T h (fun z=>(u z).val) b ≤ M)
    (fun u : MarkedGapCoordinate h→ Fin (M+1)=>
      W^(∑z : MarkedGapCoordinate h,(u z).val)*
        actualGapTupleResponseProduct T h d m γ M (fun z=>(u z).val))
  have hz : (∑u : {u : MarkedGapCoordinate h→ Fin (M+1) //
      ¬∀b,gapLengthProfile T h (fun z=>(u z).val) b ≤ M},
      W^(∑z : MarkedGapCoordinate h,(u.val z).val)*
        actualGapTupleResponseProduct T h d m γ M (fun z=>(u.val z).val))=0 := by
    apply Finset.sum_eq_zero
    intro u _
    rw [actualGapTupleResponseProduct_eq_zero_of_not_bounded T h d m γ M _ u.property,mul_zero]
  rw [hz,add_zero] at hs
  exact hs

noncomputable local instance unique_multi_walk_gap_response_box_2
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T h M) := Fintype.ofFinite _

/-- Exact signed finite-family input for the tensor contraction: the
GENUINE bounded joint-profile skeleton fiber becomes the FULL independent
gap box. No kernel independence or positivity premise is added. -/
theorem sum_boundedTerminalHitSkeleton_response_eq_fullBox
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (d m : ℕ) (γ W : ℝ) (M : ℕ) :
    (∑s : BoundedTerminalHitSkeleton T h M,
      W^markedSkeletonFreshCount s.val.val*
        actualSkeletonResponseProduct d m γ M s.val.val)=
    ∑u : MarkedGapCoordinate h→ Fin (M+1),
      W^(∑z : MarkedGapCoordinate h,(u z).val)*
        actualGapTupleResponseProduct T h d m γ M (fun z=>(u z).val) := by
  calc
    _=∑u : ProfileBoundedFinGapTuple T h M,
      W^markedSkeletonFreshCount
          ((boundedTerminalHitSkeletonGapBoxEquiv T h M).symm u).val.val*
        actualSkeletonResponseProduct d m γ M
          ((boundedTerminalHitSkeletonGapBoxEquiv T h M).symm u).val.val := by
      exact ((boundedTerminalHitSkeletonGapBoxEquiv T h M).symm.sum_comp
        (fun s : BoundedTerminalHitSkeleton T h M=>
          W^markedSkeletonFreshCount s.val.val*
            actualSkeletonResponseProduct d m γ M s.val.val)).symm
    _=∑u : ProfileBoundedFinGapTuple T h M,
      W^(∑z : MarkedGapCoordinate h,(u.val z).val)*
        actualGapTupleResponseProduct T h d m γ M (fun z=>(u.val z).val) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [boundedTerminalHitSkeletonGapBoxEquiv_symm_skeleton,
        gapLengthSkeleton_freshCount,actualSkeletonResponseProduct_gapLengthSkeleton]
    _=_:=sum_profileBoundedGapResponse_eq_fullBox T h d m γ W M

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_gap_geometric_bound` -/

section

/-! The complete actual bounded terminal/hit skeleton response has a
geometric shared-coordinate bound, uniform in the cutoff. The source is
the original inr copy and the response is inl; all signs are summed first. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite CompressedLiftGram
variable {F R V : Type} [Fintype F] [Fintype R] [Fintype V]
variable {r : F→ℕ} {α : F→ Attachment R (V⊕V)} {n : ℕ}

noncomputable local instance markedGeometricBoundSkeletonFintype
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T h M) := Fintype.ofFinite _

private theorem markedGeometric_abs_sum_instance
    {X : Type*} {FX GX : Fintype X} (f : X→ℝ) (A C : ℝ)
    (h : |A*(∑x∈@Finset.univ X FX,f x)| ≤ C) :
    |A*(∑x∈@Finset.univ X GX,f x)| ≤ C := by
  have hx : FX=GX:=Subsingleton.elim _ _
  cases hx
  exact h

private theorem markedGeometric_square_bound (W B ρ z : ℝ)
    (hW : 0 ≤ W) (hρ : 0 ≤ ρ) (a b c : ℕ)
    (h : |(Real.sqrt W)^a*z| ≤ B^b*(Real.sqrt ρ)^a*7^c) :
    W^a*z^2 ≤ B^(2*b)*ρ^a*49^c := by
  have hs:=pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  have hp (x : ℝ) (k : ℕ) : (x^k)^2=(x^2)^k := by
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul]
  have hL : ((Real.sqrt W)^a*z)^2=W^a*z^2 := by
    rw [mul_pow,hp,Real.sq_sqrt hW]
  have hB : (B^b)^2=B^(2*b) := by rw [←pow_mul,Nat.mul_comm b 2]
  have h7 : ((7 : ℝ)^c)^2=(49 : ℝ)^c := by rw [hp];norm_num
  have hR : (B^b*(Real.sqrt ρ)^a*7^c)^2=B^(2*b)*ρ^a*49^c := by
    rw [mul_pow,mul_pow,hB,hp,Real.sq_sqrt hρ,h7]
  calc
    _=((Real.sqrt W)^a*z)^2:=hL.symm
    _ ≤ (B^b*(Real.sqrt ρ)^a*7^c)^2:=hs
    _=_:=hR

/-- The exact full signed skeleton response has geometric cost7 per
actual gap coordinate, with the genuine triangular source cutoff. -/
theorem sum_boundedTerminalHitSkeleton_response_geometric_abs_le
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (M : ℕ) :
    |(Real.sqrt (gramFiniteFeatureScale d*γ))^(∑b : V⊕V,markedHitCopyBase T h b)*
      (∑s : BoundedTerminalHitSkeleton T h M,
        (gramFiniteFeatureScale d*γ)^markedSkeletonFreshCount s.val.val*
          actualSkeletonResponseProduct d m γ M s.val.val)| ≤
      coupledRawPrimitiveGeometricRadius^Fintype.card V*
        (Real.sqrt (6/7 : ℝ))^(∑b : V⊕V,markedHitCopyBase T h b)*
          7^(n+∑i : Fin n,h i) := by
  rw [sum_boundedTerminalHitSkeleton_response_eq_fullBox T h d m γ
    (gramFiniteFeatureScale d*γ) M]
  apply markedGeometric_abs_sum_instance
  have hh:=coupledRawPrimitiveTensorMode_finite_actual_geometric_contraction hd hm hcal hγ hγ1 M
    (markedGapSource T h) (markedGapTarget T h) (markedHitCopyBase T h) true M
  simpa only [actualGapTupleResponseProduct,gapLengthProfile,markedGapCoordinate_card] using hh

/-- Squared actually weighted response, uniform in its cutoff. The
base damping and exact number of shared coordinates are preserved. -/
theorem sum_boundedTerminalHitSkeleton_response_geometric_weighted_sq_le
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (M : ℕ) :
    (gramFiniteFeatureScale d*γ)^(∑b : V⊕V,markedHitCopyBase T h b)*
      (∑s : BoundedTerminalHitSkeleton T h M,
        (gramFiniteFeatureScale d*γ)^markedSkeletonFreshCount s.val.val*
          actualSkeletonResponseProduct d m γ M s.val.val)^2 ≤
      coupledRawPrimitiveGeometricRadius^(2*Fintype.card V)*
        (6/7 : ℝ)^(∑b : V⊕V,markedHitCopyBase T h b)*49^(n+∑i : Fin n,h i) := by
  have hW : 0 ≤ gramFiniteFeatureScale d*γ:=mul_nonneg
    (gramFiniteFeatureScale_pos (by omega : 1 < d)).le (by linarith)
  exact markedGeometric_square_bound _ _ _ _ hW (by norm_num)
    (∑b : V⊕V,markedHitCopyBase T h b) (Fintype.card V) (n+∑i : Fin n,h i)
    (sum_boundedTerminalHitSkeleton_response_geometric_abs_le T h hd hm hcal hγ hγ1 M)

/-- The same bound with the actual terminal-plus-hit base ledger
shown on both sides. No source-budget absorption is asserted here. -/
theorem sum_boundedTerminalHitSkeleton_response_geometric_base_sq_le
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) {d m : ℕ}
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (M : ℕ) :
    (gramFiniteFeatureScale d*γ)^((∑b : V⊕V,T.val.length b)+2*(∑i : Fin n,h i))*
      (∑s : BoundedTerminalHitSkeleton T h M,
        (gramFiniteFeatureScale d*γ)^markedSkeletonFreshCount s.val.val*
          actualSkeletonResponseProduct d m γ M s.val.val)^2 ≤
      coupledRawPrimitiveGeometricRadius^(2*Fintype.card V)*
        (6/7 : ℝ)^((∑b : V⊕V,T.val.length b)+2*(∑i : Fin n,h i))*
          49^(n+∑i : Fin n,h i) := by
  have hh:=sum_boundedTerminalHitSkeleton_response_geometric_weighted_sq_le T h hd hm hcal hγ hγ1 M
  rw [markedHitCopyBase_sum] at hh
  exact hh

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_gap_tensor_bound` -/

section

/-! The actual bounded terminal/hit skeleton response satisfies the
coupled tensor bound. The cap is its literal canonically enumerated
physical incidence cap; no claim about the final budget is made. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteUniformAverage CompressedLiftGram
variable {F R V : Type} [Fintype F] [Fintype R] [Fintype V]
variable {r : F→ℕ} {α : F→ Attachment R (V⊕V)} {n : ℕ}

noncomputable local instance markedTensorBoundSkeletonFintype
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T h M) := Fintype.ofFinite _

/-- The exact physical loop/excess-incidence exponent after the
constructed canonical enumeration of the actual Sigma gap carrier. -/
noncomputable def markedGapTensorCap (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) : ℕ :=
  (loopCoordinates
    ((Sum.elim id id)∘(markedGapSource T h∘(Fintype.equivFin (MarkedGapCoordinate h)).symm))
    ((Sum.elim id id)∘(markedGapTarget T h∘(Fintype.equivFin (MarkedGapCoordinate h)).symm))).card+
      ∑v : V,((incidentCoordinates
        ((Sum.elim id id)∘(markedGapSource T h∘(Fintype.equivFin (MarkedGapCoordinate h)).symm))
        ((Sum.elim id id)∘(markedGapTarget T h∘(Fintype.equivFin (MarkedGapCoordinate h)).symm)) v).card-1)

private theorem markedTensor_square_sum_instance
    {X : Type*} {FX GX : Fintype X} (f : X→ℝ) (A C : ℝ)
    (h : A*(∑x∈@Finset.univ X FX,f x)^2≤ C) :
    A*(∑x∈@Finset.univ X GX,f x)^2≤ C := by
  have hx : FX=GX:=Subsingleton.elim _ _
  cases hx
  exact h

/-- This is an application to the COMPLETE actual bounded skeleton
fiber, after exact zero extension to its true independent coordinate
box. Source is inr and response is inl. -/
theorem sum_boundedTerminalHitSkeleton_response_weighted_sq_le
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (M : ℕ) :
    (gramFiniteFeatureScale d*γ)^(∑b : V⊕V,markedHitCopyBase T h b)*
      (∑s : BoundedTerminalHitSkeleton T h M,
        (gramFiniteFeatureScale d*γ)^markedSkeletonFreshCount s.val.val*
          actualSkeletonResponseProduct d m γ M s.val.val)^2≤
      (M+1 : ℝ)^markedGapTensorCap T h*(16*17440^2 : ℝ)^Fintype.card V := by
  rw [sum_boundedTerminalHitSkeleton_response_eq_fullBox T h d m γ
    (gramFiniteFeatureScale d*γ) M]
  apply markedTensor_square_sum_instance
  have hh:=coupledRawPrimitiveMode_finite_actual_paired_contraction hd hm hcal hγ hγ1 M
    (markedGapSource T h) (markedGapTarget T h) (markedHitCopyBase T h) true M
  simpa only [actualGapTupleResponseProduct,gapLengthProfile,markedGapTensorCap] using hh

/-- The same actually weighted bound with the checked terminal-plus-hit
base ledger displayed. This supplies no numeric finite-base assumption. -/
theorem sum_boundedTerminalHitSkeleton_response_base_sq_le
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) {d m : ℕ}
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (M : ℕ) :
    (gramFiniteFeatureScale d*γ)^((∑b : V⊕V,T.val.length b)+2*(∑i : Fin n,h i))*
      (∑s : BoundedTerminalHitSkeleton T h M,
        (gramFiniteFeatureScale d*γ)^markedSkeletonFreshCount s.val.val*
          actualSkeletonResponseProduct d m γ M s.val.val)^2≤
      (M+1 : ℝ)^markedGapTensorCap T h*(16*17440^2 : ℝ)^Fintype.card V := by
  have hh:=sum_boundedTerminalHitSkeleton_response_weighted_sq_le T h hd hm hcal hγ hγ1 M
  rw [markedHitCopyBase_sum] at hh
  exact hh

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_gap_base_budget` -/

section

/-! The finite-feature reserve uses the genuine bounded skeleton domain.
The base is derived from its actual terminal/hit fiber, including every
hit incidence twice, rather than supplied as an independent parameter. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteUniformAverage CompressedLiftGram
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {n : ℕ}

omit [Fintype F] in
theorem markedHitCopyBase_le_gapLengthProfile
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ)
    (u : MarkedGapCoordinate h→ℕ) (b : I) :
    markedHitCopyBase T h b ≤ gapLengthProfile T h u b := by
  rw [gapLengthProfile,incidentMode_eq_full_sum]
  exact Nat.le_add_right _ _

omit [Fintype F] in
/-- The complete inverse fiber identifies the base of the same actual
bounded skeleton. No independent terminal or hit bound is assumed. -/
theorem markedHitCopyBase_le_boundedTerminalHit_profile
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ)
    (s : BoundedTerminalHitSkeleton T h M) (b : I) :
    markedHitCopyBase T h b ≤ markedGapSkeletonProfile s.val.val b := by
  let e:=boundedTerminalHitSkeletonGapEquiv T h M
  have hs : gapLengthSkeleton T h (e s).val=s.val.val := by
    have hv:=congrArg (fun x : BoundedTerminalHitSkeleton T h M=>x.val.val)
      (e.symm_apply_apply s)
    exact hv
  have hp:=gapLengthSkeleton_profile T h (e s).val b
  rw [hs] at hp
  exact (markedHitCopyBase_le_gapLengthProfile T h (e s).val b).trans_eq hp.symm

omit [Fintype F] in
theorem markedHitCopyBase_le_cap_of_boundedTerminalHit
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ)
    (s : BoundedTerminalHitSkeleton T h M) (b : I) :
    markedHitCopyBase T h b ≤ M :=
  (markedHitCopyBase_le_boundedTerminalHit_profile T h M s b).trans (s.val.property b)

omit [Fintype F] in
theorem markedHitCopyBase_sum_le_cap_of_boundedTerminalHit
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ)
    (s : BoundedTerminalHitSkeleton T h M) :
    (∑b : I,markedHitCopyBase T h b) ≤ Fintype.card I*M := by
  calc
    _ ≤ ∑_b : I,M:=Finset.sum_le_sum (fun b _=>
      markedHitCopyBase_le_cap_of_boundedTerminalHit T h M s b)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

omit [Fintype F] in
/-- Actual terminal length and all marked hit incidences fit the original
copy-profile box. In particular this cap is independent of the gap tuple. -/
theorem terminal_length_add_twice_hits_le_cap_of_boundedTerminalHit
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ)
    (s : BoundedTerminalHitSkeleton T h M) :
    (∑b : I,T.val.length b)+2*(∑i : Fin n,h i) ≤ Fintype.card I*M := by
  rw [←markedHitCopyBase_sum]
  exact markedHitCopyBase_sum_le_cap_of_boundedTerminalHit T h M s

omit [Fintype F] in
/-- On its genuine finite domain the complete base loses at most two
under finite-feature normalization. Empty fibers require no such bound. -/
theorem finiteFeatureScale_base_ge_half_of_boundedTerminalHit
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ)
    (s : BoundedTerminalHitSkeleton T h M) {d : ℕ}
    (hd : 2 ≤ d) (hcap : 2*(Fintype.card I*M) ≤ d) :
    (1/2 : ℝ) ≤ (gramFiniteFeatureScale d)^(∑b : I,markedHitCopyBase T h b) := by
  apply VerticalRootPairGramWick.FixedSourceWalk.finiteFeatureScale_pow_ge_half hd
  exact (Nat.mul_le_mul_left 2
    (markedHitCopyBase_sum_le_cap_of_boundedTerminalHit T h M s)).trans hcap

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
