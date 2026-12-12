import graph.offdiag.gram.two.trace_reduced_flat_residual_mass
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.offdiag.gram.two.trace_one_held_root_kernel
import graph.offdiag.gram.two.trace_original

/-!
# Trace clean covariance family

This module collects the following parts, each in its own section:

- `trace_flat_clean_root_boxes`
- `trace_original_clean_root_family`
- `trace_clean_covariance_family`
-/

/-! ## `trace_flat_clean_root_boxes` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState FiniteUniformAverage MPInverse
open Polynomial
variable {N d m : ℕ}

noncomputable def originalRootResponseProduct (p : Fin 2  →  ℝ[X]) (l : Fin 2  →  ℕ) : ℝ :=
  ∏b : Fin 2,mpSeriesRootFunctional (p b)
    ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(l b+1))

private theorem originalRootResponse_zero (p : ℝ[X]) (n : ℕ)
    (hn : p.derivative.natDegree < n) :
    mpSeriesRootFunctional p ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(n+1)) = 0 := by
  rw [← OneHeldRoot.polynomial_adjoint_original_root]
  unfold mpSeriesCoefficientFunctional
  apply Finset.sum_eq_zero
  intro j hj
  rw [OneHeldRoot.responseSeries_eq_shift,PowerSeries.coeff_X_pow_mul',
    ite_eq_right (by have h := Finset.mem_range.mp hj; omega),mul_zero]

private theorem originalRootResponseProduct_zero (p : Fin 2  →  ℝ[X]) (M : ℕ)
    (hp : ∀b,(p b).derivative.natDegree  ≤  M) (l : Fin 2  →  ℕ)
    (hl : ¬∀b,l b  ≤  M) : originalRootResponseProduct (d:=d) (m:=m) p l = 0 := by
  obtain ⟨b,hb⟩ := not_forall.mp hl
  exact Finset.prod_eq_zero (Finset.mem_univ b)
    (originalRootResponse_zero (p b) (l b) ((hp b).trans_lt (by omega)))

abbrev BoundedZeroSkeleton (N M : ℕ) :=
  {s : BoundedMarkedGapSkeleton sourceDegree sourceAttachment N M // markedSkeletonHitProfile s.val = 0}
abbrev BoundedTerminal (N M : ℕ) := BoundedMarkedGapTerminal sourceDegree sourceAttachment N M

private def zeroHitProfileSigmaRegroup (M : ℕ) :
    (Σl : Fin 2  →  Fin (M+1),ProfileZeroSkeleton N (fun b => (l b).val)) ≃
      {z : (Σl : Fin 2  →  Fin (M+1),
        {s : Skeleton N // markedGapSkeletonProfile s = fun b => (l b).val}) //
          markedSkeletonHitProfile z.2.val = 0} where
  toFun z := ⟨⟨z.1,z.2.val⟩,z.2.property⟩
  invFun z := ⟨z.val.1,⟨z.val.2,z.property⟩⟩
  left_inv _z := rfl
  right_inv _z := rfl

private noncomputable def zeroHitProfileBoxEquiv (M : ℕ) :
    (Σl : Fin 2  →  Fin (M+1),ProfileZeroSkeleton N (fun b => (l b).val)) ≃
      BoundedZeroSkeleton N M :=
  (zeroHitProfileSigmaRegroup M).trans
    ((markedGapSkeletonProfileBoxEquiv (r:=sourceDegree) (α:=sourceAttachment) (N:=N) M).subtypeEquiv
      (fun z => by rcases z with ⟨l,s⟩; rw [markedGapSkeletonProfileBoxEquiv_val]))

private theorem zeroHitProfileBoxEquiv_val (M : ℕ)
    (z : Σl : Fin 2  →  Fin (M+1),ProfileZeroSkeleton N (fun b => (l b).val)) :
    (zeroHitProfileBoxEquiv M z).val.val = z.2.val.val := rfl

noncomputable local instance rootBoxes78ProfileCodeFintype (N : ℕ) (l : Fin 2  →  ℕ) :
    Fintype {c : StreamCode N // cleanStreamProfile c = l} := Fintype.ofFinite _
noncomputable local instance rootBoxes78ProfileSkeletonFintype (N : ℕ) (l : Fin 2  →  ℕ) :
    Fintype {s : Skeleton N // markedGapSkeletonProfile s = l} := Fintype.ofFinite _
noncomputable local instance rootBoxes78BoundedSkeletonFintype (N M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton sourceDegree sourceAttachment N M) := Fintype.ofFinite _
noncomputable local instance rootBoxes78BoundedTerminalFintype (N M : ℕ) :
    Fintype (BoundedTerminal N M) := Fintype.ofFinite _
noncomputable local instance rootBoxes78RawFintype (l : Fin 2  →  ℕ) :
    Fintype (NativeRaw l) := Fintype.ofFinite _

/-- All original length profiles and their actual orientation fibers. -/
theorem sum_pointedProfiles_eq_boundedZeroSkeleton (M : ℕ)
    (F : (Fin 2  →  ℕ)  →  ℝ) (a a' : SourceFactor) :
    (∑l : Fin 2  →  Fin (M+1),F (fun b => (l b).val) *
      (∑c : {c : StreamCode N // cleanStreamProfile c = fun b => (l b).val},
        profilePointedWeight c.val d m a a')) =
    ∑s : BoundedZeroSkeleton N M,skeletonPointedKernel s.val.val d m a a' *
      (2*SchurSourcePhysical.SourceClean.orientedUnitMass d m)^markedSkeletonFreshCount s.val.val *
        F (markedGapSkeletonProfile s.val.val) := by
  simp_rw [sum_profilePointedWeight_eq_oriented_skeleton,Finset.mul_sum]
  calc
    _ = ∑z : (Σl : Fin 2  →  Fin (M+1),ProfileZeroSkeleton N (fun b => (l b).val)),
        skeletonPointedKernel z.2.val.val d m a a' *
          (2*SchurSourcePhysical.SourceClean.orientedUnitMass d m)^markedSkeletonFreshCount z.2.val.val *
            F (markedGapSkeletonProfile z.2.val.val) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro s _
      rw [s.val.property]
      ring
    _ = _ := by
      have he := (zeroHitProfileBoxEquiv (N:=N) M).sum_comp
        (fun s => skeletonPointedKernel s.val.val d m a a' *
          (2*SchurSourcePhysical.SourceClean.orientedUnitMass d m)^markedSkeletonFreshCount s.val.val *
            F (markedGapSkeletonProfile s.val.val))
      simpa only [zeroHitProfileBoxEquiv_val] using he

private noncomputable def boundedZeroTerminalEquiv (M : ℕ) :
    BoundedZeroSkeleton N M ≃
      (ΣT : BoundedTerminal N M,BoundedTerminalHitSkeleton T.val 0 M) where
  toFun s := ⟨⟨s.val.val.1,fun b =>
      (Nat.le_add_right _ _).trans (s.val.property b)⟩,⟨s.val,⟨rfl,s.property⟩⟩⟩
  invFun z := ⟨z.2.val,z.2.property.2⟩
  left_inv s := by apply Subtype.ext; rfl
  right_inv z := by
    rcases z with ⟨⟨T,hT⟩,⟨⟨⟨U,g⟩,hM⟩,hterm,hhit⟩⟩
    change U = T at hterm
    subst U
    rfl

noncomputable def coordinateCrossUnits (T : MarkedGapTerminal sourceDegree sourceAttachment N)
    (u : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  ℕ) : ℕ :=
  ∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),if T.val.source z.1  ≠  T.val.target z.1 then u z else 0

private theorem skeletonCrossUnits_gapLengthSkeleton
    (T : MarkedGapTerminal sourceDegree sourceAttachment N)
    (u : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  ℕ) :
    skeletonCrossUnits (gapLengthSkeleton T 0 u) = coordinateCrossUnits T u := by
  unfold skeletonCrossUnits coordinateCrossUnits
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (if T.val.source i ≠ T.val.target i then u ⟨i,0⟩ else 0) =
    ∑x : Fin 1,if T.val.source i ≠ T.val.target i then u ⟨i,x⟩ else 0
  rw [Fin.sum_univ_one]

noncomputable def terminalRootBox (T : MarkedGapTerminal sourceDegree sourceAttachment N)
    (p : Fin 2  →  ℝ[X]) (M : ℕ) (W : ℝ) : ℝ :=
  ∑u : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1),
    ((A T.val+4*coordinateCrossUnits T (fun z => (u z).val) : ℕ) : ℝ)⁻¹ *
      W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(u z).val) *
        originalRootResponseProduct (d:=d) (m:=m) p (gapLengthProfile T 0 (fun z => (u z).val))


/-- Literal two-endpoint profile on the SAME terminal strand index. -/
noncomputable def fullLengthProfile (T : MarkedGapTerminal sourceDegree sourceAttachment N)
    (f : Fin N  →  ℕ) (b : Fin 2) : ℕ :=
  T.val.length b + ∑i : Fin N,
    ((if T.val.source i=b then 1 else 0)+(if T.val.target i=b then 1 else 0))*f i

/-- PURE signed response box. The actual terminal palette/residual mass
is a separate multiplier in the complete-family identity. -/
noncomputable def terminalFullLengthBox (T : MarkedGapTerminal sourceDegree sourceAttachment N)
    (p : Fin 2  →  ℝ[X]) (M : ℕ) (W : ℝ) : ℝ :=
  ∑f : Fin N  →  Fin (M+1),
    ((A T.val+4*(∑i : Fin N,if T.val.source i  ≠  T.val.target i then (f i).val else 0) : ℕ) : ℝ)⁻¹ *
      W^(∑i : Fin N,(f i).val) *
        originalRootResponseProduct (d:=d) (m:=m) p (fullLengthProfile T (fun i => (f i).val))

private def zeroGapFunctionsEquiv (Y : Type) :
    (Fin N  →  Y) ≃ (MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Y) where
  toFun f z := f z.1
  invFun f i := f ⟨i,0⟩
  left_inv f := rfl
  right_inv f := by
    funext z
    rcases z with ⟨i,k⟩
    change Fin 1 at k
    have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
    subst k
    rfl

private theorem sum_zeroGap_fst (f : Fin N  →  ℕ) :
    (∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),f z.1) = ∑i : Fin N,f i := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑x : Fin 1,f i) = f i
  rw [Fin.sum_univ_one]

private theorem zeroGap_fullLengthProfile (T : MarkedGapTerminal sourceDegree sourceAttachment N)
    (f : Fin N  →  ℕ) : gapLengthProfile T 0 (fun z => f z.1) = fullLengthProfile T f := by
  have hb : markedHitCopyBase T (0 : Fin N  →  ℕ) = T.val.length := by
    funext b
    rw [markedHitCopyBase_eq_full_sum]
    simp
  funext b
  unfold gapLengthProfile
  rw [hb]
  have hm := incidentMode_eq_full_sum (markedGapSource T 0) (markedGapTarget T 0)
    T.val.length b (fun z : MarkedGapCoordinate (0 : Fin N → ℕ) => f z.1)
  refine hm.trans ?_
  unfold fullLengthProfile
  apply congrArg (fun n : ℕ => T.val.length b+n)
  calc
    _ = ∑z : MarkedGapCoordinate (0 : Fin N → ℕ),
        ((if T.val.source z.1=b then 1 else 0)+(if T.val.target z.1=b then 1 else 0))*f z.1 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hs : T.val.source z.1=b <;> by_cases ht : T.val.target z.1=b
      all_goals simp only [incidentMultiplicity,markedGapSource,markedGapTarget,hs,ht,ite_true,ite_false]
    _ = _ := sum_zeroGap_fst
      (fun i => ((if T.val.source i=b then 1 else 0)+(if T.val.target i=b then 1 else 0))*f i)

/-- A literal index regrouping, not an independent-coordinate premise. -/
theorem terminalRootBox_eq_fullLengthBox
    (T : MarkedGapTerminal sourceDegree sourceAttachment N)
    (p : Fin 2  →  ℝ[X]) (M : ℕ) (W : ℝ) :
    terminalRootBox (d:=d) (m:=m) T p M W = terminalFullLengthBox (d:=d) (m:=m) T p M W := by
  let E := zeroGapFunctionsEquiv (N:=N) (Fin (M+1))
  have he := E.sum_comp (fun u =>
    ((A T.val+4*coordinateCrossUnits T (fun z => (u z).val) : ℕ) : ℝ)⁻¹ *
      W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(u z).val) *
        originalRootResponseProduct (d:=d) (m:=m) p (gapLengthProfile T 0 (fun z => (u z).val)))
  unfold terminalRootBox terminalFullLengthBox
  apply he.symm.trans
  apply Finset.sum_congr rfl
  intro f _
  have hc : coordinateCrossUnits T (fun z => (f z.1).val) =
      ∑i : Fin N,if T.val.source i  ≠  T.val.target i then (f i).val else 0 := by
    unfold coordinateCrossUnits
    exact sum_zeroGap_fst (fun i : Fin N =>
      if T.val.source i ≠ T.val.target i then (f i).val else 0)
  change ((A T.val+4*coordinateCrossUnits T (fun z => (f z.1).val) : ℕ) : ℝ)⁻¹ *
      W^(∑z : MarkedGapCoordinate (0 : Fin N → ℕ),(f z.1).val) *
        originalRootResponseProduct (d:=d) (m:=m) p
          (gapLengthProfile T 0 (fun z => (f z.1).val)) = _
  rw [sum_zeroGap_fst (fun i : Fin N => (f i).val),hc,
    zeroGap_fullLengthProfile T (fun i => (f i).val)]

/-- Fixed true terminal. The profile predicate is removed ONLY because
the actual original polynomial response product vanishes outside it. -/
theorem sum_terminalZeroSkeleton_rootResponses_eq_fullBox
    (T : MarkedGapTerminal sourceDegree sourceAttachment N)
    (p : Fin 2  →  ℝ[X]) (M : ℕ) (hp : ∀b,(p b).derivative.natDegree  ≤  M)
    (W : ℝ) (a a' : SourceFactor) :
    (∑s : BoundedTerminalHitSkeleton T 0 M,skeletonPointedKernel s.val.val d m a a' *
      W^markedSkeletonFreshCount s.val.val *
        originalRootResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile s.val.val)) =
      residualMass T.val d m a a' * terminalRootBox (d:=d) (m:=m) T p M W := by
  have hb :
      (∑s : BoundedTerminalHitSkeleton T 0 M,skeletonPointedKernel s.val.val d m a a' *
        W^markedSkeletonFreshCount s.val.val *
          originalRootResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile s.val.val)) =
      residualMass T.val d m a a' *
        ∑u : ProfileBoundedFinGapTuple T 0 M,
          ((A T.val+4*coordinateCrossUnits T (fun z => (u.val z).val) : ℕ) : ℝ)⁻¹ *
            W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(u.val z).val) *
              originalRootResponseProduct (d:=d) (m:=m) p
                (gapLengthProfile T 0 (fun z => (u.val z).val)) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑u : ProfileBoundedFinGapTuple T 0 M,
          skeletonPointedKernel ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm u).val.val d m a a' *
            W^markedSkeletonFreshCount ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm u).val.val *
              originalRootResponseProduct (d:=d) (m:=m) p
                (markedGapSkeletonProfile ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm u).val.val) :=
        ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm.sum_comp _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        rw [boundedTerminalHitSkeletonGapBoxEquiv_symm_skeleton,
          gapLengthSkeleton_freshCount,gapLengthSkeleton_profile_fun]
        unfold skeletonPointedKernel
        rw [gapLengthSkeleton_terminal,skeletonCrossUnits_gapLengthSkeleton]
        ring
  rw [hb]
  congr 1
  have hs := Fintype.sum_subtype_add_sum_subtype
    (fun u : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1) =>
      ∀b,gapLengthProfile T 0 (fun z => (u z).val) b  ≤  M)
    (fun u : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1) =>
      ((A T.val+4*coordinateCrossUnits T (fun z => (u z).val) : ℕ) : ℝ)⁻¹ *
        W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(u z).val) *
          originalRootResponseProduct (d:=d) (m:=m) p (gapLengthProfile T 0 (fun z => (u z).val)))
  have hz : (∑u : {u : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1) //
      ¬∀b,gapLengthProfile T 0 (fun z => (u z).val) b  ≤  M},
      ((A T.val+4*coordinateCrossUnits T (fun z => (u.val z).val) : ℕ) : ℝ)⁻¹ *
        W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(u.val z).val) *
          originalRootResponseProduct (d:=d) (m:=m) p (gapLengthProfile T 0 (fun z => (u.val z).val))) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    rw [originalRootResponseProduct_zero p M hp _ u.property,mul_zero]
  rw [hz,add_zero] at hs
  exact hs

/-- Complete finite signed response identity. Same actual terminal,
full shared-coordinate box, real reciprocal A and unique run labels. -/
theorem sum_pointedProfiles_rootResponses_eq_terminal_fullBoxes
    (M : ℕ) (p : Fin 2  →  ℝ[X]) (hp : ∀b,(p b).derivative.natDegree  ≤  M)
    (a a' : SourceFactor) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    (∑l : Fin 2  →  Fin (M+1),originalRootResponseProduct (d:=d) (m:=m) p (fun b => (l b).val) *
      (∑c : {c : StreamCode N // cleanStreamProfile c = fun b => (l b).val},
        profilePointedWeight c.val d m a a')) =
    ∑T : BoundedTerminal N M,residualMass T.val.val d m a a' *
      terminalRootBox (d:=d) (m:=m) T.val p M (gramFiniteFeatureScale d*γ) := by
  rw [sum_pointedProfiles_eq_boundedZeroSkeleton]
  rw [orientedUnitMass_eq_featureScale d m hd hcal]
  have htwo : 2*(gramFiniteFeatureScale d*γ/2) = gramFiniteFeatureScale d*γ := by ring
  rw [htwo]
  calc
    _ = ∑z : (ΣT : BoundedTerminal N M,BoundedTerminalHitSkeleton T.val 0 M),
        skeletonPointedKernel z.2.val.val d m a a' *
          (gramFiniteFeatureScale d*γ)^markedSkeletonFreshCount z.2.val.val *
            originalRootResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile z.2.val.val) :=
      ((boundedZeroTerminalEquiv (N:=N) M).symm.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro T _
      exact sum_terminalZeroSkeleton_rootResponses_eq_fullBox T.val p M hp _ a a'

/-- Concrete finite signed-family input to the reciprocal geometric box:
both ORIGINAL polynomial functionals have been evaluated, the same raw
clean-run slice is retained, and the unique label divisor appears once. -/
theorem sum_rawSlice_rootResponses_eq_terminal_fullBoxes
    (M : ℕ) (p : Fin 2  →  ℝ[X]) (hp : ∀b,(p b).derivative.natDegree  ≤  M)
    (a a' : SourceFactor) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    (∑l : Fin 2  →  Fin (M+1),originalRootResponseProduct (d:=d) (m:=m) p (fun b => (l b).val) *
      (∑P : NativeRaw (fun b => (l b).val),
        if NoSingletonRows sourceDegree sourceAttachment (fun b => (l b).val) P ∧
          cleanRunCount sourceDegree sourceAttachment (fun b => (l b).val) P = N
        then pointedRawResidualMass (fun b => (l b).val) P d m a a' else 0)) =
    (∑T : BoundedTerminal N M,residualMass T.val.val d m a a' *
      terminalRootBox (d:=d) (m:=m) T.val p M (gramFiniteFeatureScale d*γ)) /
        ((2^N*N.factorial : ℕ) : ℝ) := by
  calc
    _ = (∑l : Fin 2  →  Fin (M+1),originalRootResponseProduct (d:=d) (m:=m) p (fun b => (l b).val) *
        (∑c : {c : StreamCode N // cleanStreamProfile c = fun b => (l b).val},
          profilePointedWeight c.val d m a a')) / ((2^N*N.factorial : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      rw [← normalized_sum_profilePointedWeight (N:=N) (fun b => (l b).val) d m a a']
      ring
    _ = _ := congrArg (fun x : ℝ => x / ((2^N*N.factorial : ℕ) : ℝ))
      (sum_pointedProfiles_rootResponses_eq_terminal_fullBoxes M p hp a a' hd hcal)


private theorem sum_countSlices_extend (l : Fin 2  →  ℕ) (D : ℕ)
    (hD : (∑b : Fin 2,l b)  ≤  D) (H : NativeRaw l  →  ℝ) :
    (∑P : NativeRaw l,if NoSingletonRows sourceDegree sourceAttachment l P then H P else 0) =
    ∑n : Fin (D+1),∑P : NativeRaw l,
      if NoSingletonRows sourceDegree sourceAttachment l P ∧
        cleanRunCount sourceDegree sourceAttachment l P = n.val then H P else 0 := by
  rw [sum_raw_rows_eq_count_slices (r:=sourceDegree) (α:=sourceAttachment) l H]
  let f := fun n : ℕ => ∑P : NativeRaw l,
    if NoSingletonRows sourceDegree sourceAttachment l P ∧
      cleanRunCount sourceDegree sourceAttachment l P = n then H P else 0
  change (∑n : Fin ((∑b : Fin 2,l b)+1),f n.val) = ∑n : Fin (D+1),f n.val
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro n _ hn
  have hn' : (∑b : Fin 2,l b) < n := by
    have hnot : ¬n < (∑b : Fin 2,l b)+1 := fun h => hn (Finset.mem_range.mpr h)
    omega
  apply Finset.sum_eq_zero
  intro P _
  have hc := twice_cleanRunCount_le_original_length sourceDegree sourceAttachment l P
  have hne : cleanRunCount sourceDegree sourceAttachment l P  ≠  n := by omega
  rw [ite_eq_right (fun h => hne h.2)]

/-- ALL run counts are reindexed before any absolute value. The common
finite range is justified by actual raw run-count support, not a guessed
terminal budget and not a histogram assumption. -/
theorem sum_allRaw_rootResponses_eq_terminal_fullBoxes
    (M : ℕ) (p : Fin 2  →  ℝ[X]) (hp : ∀b,(p b).derivative.natDegree  ≤  M)
    (a a' : SourceFactor) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    (∑l : Fin 2  →  Fin (M+1),originalRootResponseProduct (d:=d) (m:=m) p (fun b => (l b).val) *
      (∑P : NativeRaw (fun b => (l b).val),
        if NoSingletonRows sourceDegree sourceAttachment (fun b => (l b).val) P
        then pointedRawResidualMass (fun b => (l b).val) P d m a a' else 0)) =
    ∑n : Fin (2*M+1),
      (∑T : BoundedTerminal n.val M,residualMass T.val.val d m a a' *
        terminalRootBox (d:=d) (m:=m) T.val p M (gramFiniteFeatureScale d*γ)) /
          ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  have hs (l : Fin 2  →  Fin (M+1)) :
      (∑P : NativeRaw (fun b => (l b).val),
        if NoSingletonRows sourceDegree sourceAttachment (fun b => (l b).val) P
        then pointedRawResidualMass (fun b => (l b).val) P d m a a' else 0) =
      ∑n : Fin (2*M+1),∑P : NativeRaw (fun b => (l b).val),
        if NoSingletonRows sourceDegree sourceAttachment (fun b => (l b).val) P ∧
          cleanRunCount sourceDegree sourceAttachment (fun b => (l b).val) P = n.val
        then pointedRawResidualMass (fun b => (l b).val) P d m a a' else 0 := by
    apply sum_countSlices_extend _ (2*M) _
    simp only [Fin.sum_univ_two]
    have h0 := (l 0).isLt
    have h1 := (l 1).isLt
    omega
  simp_rw [hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simpa only [Finset.mul_sum] using
    (sum_rawSlice_rootResponses_eq_terminal_fullBoxes (N:=n.val) (d:=d) (m:=m)
      M p hp a a' hd hcal)

private def finTwoFunctionEquiv (A : Type) : (Fin 2  →  A) ≃ A×A where
  toFun f := (f 0,f 1)
  invFun p := ![p.1,p.2]
  left_inv f := by funext b; fin_cases b <;> rfl
  right_inv p := rfl

private theorem sum_rootResponse_extend (p : ℝ[X]) (M : ℕ)
    (hp : p.derivative.natDegree  ≤  M) (H : ℕ  →  ℝ) :
    (∑k : Fin (p.derivative.natDegree+1),
      mpSeriesRootFunctional p ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k.val+1))*H k.val) =
    ∑k : Fin (M+1),
      mpSeriesRootFunctional p ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k.val+1))*H k.val := by
  let f : ℕ → ℝ := fun k =>
    mpSeriesRootFunctional p ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k+1))*H k
  change (∑k : Fin (p.derivative.natDegree+1),f k.val) = ∑k : Fin (M+1),f k.val
  rw [Fin.sum_univ_eq_sum_range f (p.derivative.natDegree+1),Fin.sum_univ_eq_sum_range f (M+1)]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  have hlt : p.derivative.natDegree < k := by
    have hnot : ¬k < p.derivative.natDegree+1 := fun h => hk (Finset.mem_range.mpr h)
    omega
  change mpSeriesRootFunctional p ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k+1))*H k = 0
  rw [originalRootResponse_zero p k hlt,zero_mul]

/-- The literal derivative-degree rectangle from double pointing is
extended to the true common copy-profile box solely by response zeros. -/
theorem sum_rootResponse_rectangle_eq_profileBox
    (p0 p1 : ℝ[X]) (M : ℕ)
    (h0 : p0.derivative.natDegree  ≤  M) (h1 : p1.derivative.natDegree  ≤  M)
    (H : (Fin 2  →  ℕ)  →  ℝ) :
    (∑k : Fin (p0.derivative.natDegree+1),∑l : Fin (p1.derivative.natDegree+1),
      mpSeriesRootFunctional p0 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k.val+1))*
        mpSeriesRootFunctional p1 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(l.val+1))*
          H ![k.val,l.val]) =
    ∑l : Fin 2  →  Fin (M+1),originalRootResponseProduct (d:=d) (m:=m) ![p0,p1]
      (fun b => (l b).val)*H (fun b => (l b).val) := by
  have hl (k : ℕ) := sum_rootResponse_extend (d:=d) (m:=m) p1 M h1 (fun l => H ![k,l])
  have hstart :
      (∑k : Fin (p0.derivative.natDegree+1),∑l : Fin (p1.derivative.natDegree+1),
        mpSeriesRootFunctional p0 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k.val+1))*
          mpSeriesRootFunctional p1 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(l.val+1))*
            H ![k.val,l.val]) =
      ∑k : Fin (M+1),∑l : Fin (M+1),
        mpSeriesRootFunctional p0 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(k.val+1))*
          mpSeriesRootFunctional p1 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(l.val+1))*
            H ![k.val,l.val] := by
    simp only [mul_assoc,← Finset.mul_sum]
    simp_rw [hl]
    exact sum_rootResponse_extend (d:=d) (m:=m) p0 M h0
      (fun k => ∑l : Fin (M+1),
        mpSeriesRootFunctional p1 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(l.val+1))*
          H ![k,l.val])
  rw [hstart]
  have he := (finTwoFunctionEquiv (Fin (M+1))).sum_comp
    (fun z : Fin (M+1)×Fin (M+1) =>
      mpSeriesRootFunctional p0 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(z.1.val+1))*
        mpSeriesRootFunctional p1 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^(z.2.val+1))*
          H ![z.1.val,z.2.val])
  rw [Fintype.sum_prod_type] at he
  apply he.symm.trans
  apply Finset.sum_congr rfl
  intro l _
  have ht : ![(l 0).val,(l 1).val] = fun b => (l b).val := by
    funext b
    fin_cases b <;> rfl
  change mpSeriesRootFunctional p0 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^((l 0).val+1))*
      mpSeriesRootFunctional p1 ((PowerSeries.X*gramIndependentGapWeightSeries d m)^((l 1).val+1))*
        H ![(l 0).val,(l 1).val] = _
  simp only [originalRootResponseProduct,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,ht]

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end

/-! ## `trace_original_clean_root_family` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
open ProtectedPath.SingletonJoin MPInverse
open Polynomial
variable {d m : ℕ}
noncomputable local instance originalClean78RawFintype (l : Fin 2  →  ℕ) :
    Fintype (NativeRaw l) := Fintype.ofFinite _
noncomputable local instance originalClean78TerminalFintype (n M : ℕ) :
    Fintype (BoundedTerminal n M) := Fintype.ofFinite _

noncomputable def nativePointedRawFamilyMass (l : Fin 2  →  ℕ) (d m : ℕ) (u v : Fin 4) : ℝ :=
  ∑P : NativeRaw l,if NoSingletonRows sourceDegree sourceAttachment l P then
    pointedRawResidualMass l P d m (0,u) (1,v) else 0

private theorem reducedTwoCopyGaussianMass_eq_profile_mass (k r : ℕ) (u v : Fin 4) :
    reducedTwoCopyGaussianMass (d:=d) (m:=m) k r u v (fun A => (A : ℝ)⁻¹) =
      nativePointedRawFamilyMass ![k,r] d m u v := by
  have he : reducedPairLengths k r = ![k,r] := by
    funext b
    fin_cases b <;> rfl
  have hs := reducedTwoCopyGaussianMass_eq_flat_raw_residual (d:=d) (m:=m) k r u v
  change reducedTwoCopyGaussianMass (d:=d) (m:=m) k r u v (fun A => (A : ℝ)⁻¹) =
    nativePointedRawFamilyMass (reducedPairLengths k r) d m u v at hs
  exact hs.trans (congrArg (fun l => nativePointedRawFamilyMass l d m u v) he)

/-- Genuine full signed family. Every true clean unit contributes to
BOTH endpoint lengths; OPEN contributes twice to its own copy. The
actual reciprocal remains A_terminal+4cross on the full box. -/
theorem pointedDerivativeGaussianMass_eq_complete_clean_root_family
    (p0 p1 : ℝ[X]) (u v : Fin 4) (M : ℕ)
    (hp0 : p0.derivative.natDegree  ≤  M) (hp1 : p1.derivative.natDegree  ≤  M)
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) :
    pointedDerivativeGaussianMass (d:=d) (m:=m) p0 p1 u v =
      ∑n : Fin (2*M+1),
        (∑T : BoundedTerminal n.val M,residualMass T.val.val d m (0,u) (1,v) *
          terminalFullLengthBox (d:=d) (m:=m) T.val ![p0,p1] M (gramFiniteFeatureScale d*γ)) /
            ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  rw [pointedDerivativeGaussianMass_eq_original_root_functionals]
  simp_rw [reducedTwoCopyGaussianMass_eq_profile_mass]
  rw [sum_rootResponse_rectangle_eq_profileBox p0 p1 M hp0 hp1
    (fun l => nativePointedRawFamilyMass l d m u v)]
  have hp : ∀b : Fin 2,(![p0,p1] b).derivative.natDegree  ≤  M := by
    intro b
    fin_cases b
    · exact hp0
    · exact hp1
  have hs := sum_allRaw_rootResponses_eq_terminal_fullBoxes (d:=d) (m:=m)
    M ![p0,p1] hp (0,u) (1,v) hd hcal
  simp_rw [terminalRootBox_eq_fullLengthBox] at hs
  exact hs
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end

/-! ## `trace_clean_covariance_family` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite OriginalEstimatesProof OrdinaryCenteredTrace
open ProtectedPath.SingletonJoin MPInverse
variable {d m : ℕ}

noncomputable local instance covarianceCleanTerminalFintype (N M : ℕ) :
    Fintype (BoundedTerminal N M):=Fintype.ofFinite _

noncomputable def cleanTerminalAbsoluteMass (d m : ℕ) (p0 p1 : Polynomial ℝ)
    (M : ℕ) (γ : ℝ) : ℝ :=
  ∑uv : Fin 4×Fin 4,∑n : Fin (2*M+1),
    (∑T : BoundedTerminal n.val M,
      |(2*(d : ℝ)⁻¹^2)^2*(residualMass T.val.val d m (0,uv.1) (1,uv.2)*
        terminalFullLengthBox (d:=d) (m:=m) T.val ![p0,p1] M (gramFiniteFeatureScale d*γ))|)/
          ((2^n.val*n.val.factorial : ℕ) : ℝ)

/-- Exact whole signed source identity, with the exterior covariance
normalizer moved inside each actual terminal term exactly once. -/
theorem integral_randomTraceCenter_covariance_eq_complete_clean_terminals
    (p0 p1 : Polynomial ℝ) (M : ℕ)
    (hp0 : p0.derivative.natDegree  ≤  M) (hp1 : p1.derivative.natDegree  ≤  M)
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∫v : Fin m → Fin d → ℝ,
      (schurRandomTraceCenter v p0-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w p0 ∂gaussianSample d m)*
      (schurRandomTraceCenter v p1-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w p1 ∂gaussianSample d m)
      ∂gaussianSample d m)=
    ∑uv : Fin 4×Fin 4,∑n : Fin (2*M+1),
      (∑T : BoundedTerminal n.val M,
        (2*(d : ℝ)⁻¹^2)^2*(residualMass T.val.val d m (0,uv.1) (1,uv.2)*
          terminalFullLengthBox (d:=d) (m:=m) T.val ![p0,p1] M (gramFiniteFeatureScale d*γ)))/
            ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  rw [integral_randomTraceCenter_covariance_eq_pointed_derivatives]
  simp_rw [pointedDerivativeGaussianMass_eq_complete_clean_root_family p0 p1 _ _ M hp0 hp1 hd hcal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro uv _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have ht :
      (∑T : BoundedTerminal n.val M,
        (2*(d : ℝ)⁻¹^2)^2*(residualMass T.val.val d m (0,uv.1) (1,uv.2)*
          terminalFullLengthBox (d:=d) (m:=m) T.val ![p0,p1] M (gramFiniteFeatureScale d*γ)))=
      (2*(d : ℝ)⁻¹^2)^2*(∑T : BoundedTerminal n.val M,
        residualMass T.val.val d m (0,uv.1) (1,uv.2)*
          terminalFullLengthBox (d:=d) (m:=m) T.val ![p0,p1] M (gramFiniteFeatureScale d*γ)) :=
    (Finset.mul_sum _ _ _).symm
  rw [ht]
  ring

/-- Triangle inequality is used on fully evaluated terminal boxes. No
coefficient or partially selected numerical-family majorant precedes it. -/
theorem abs_integral_randomTraceCenter_covariance_le_cleanTerminalAbsoluteMass
    (p0 p1 : Polynomial ℝ) (M : ℕ)
    (hp0 : p0.derivative.natDegree  ≤  M) (hp1 : p1.derivative.natDegree  ≤  M)
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    |∫v : Fin m → Fin d → ℝ,
      (schurRandomTraceCenter v p0-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w p0 ∂gaussianSample d m)*
      (schurRandomTraceCenter v p1-
        ∫w : Fin m → Fin d → ℝ,schurRandomTraceCenter w p1 ∂gaussianSample d m)
      ∂gaussianSample d m|  ≤  cleanTerminalAbsoluteMass d m p0 p1 M γ := by
  rw [integral_randomTraceCenter_covariance_eq_complete_clean_terminals p0 p1 M hp0 hp1 hd hcal]
  unfold cleanTerminalAbsoluteMass
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro uv _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro n _
  have hden : (0 : ℝ) < ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) n.val) (Nat.factorial_pos n.val)
  rw [abs_div,abs_of_pos hden]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hden.le

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end
