import graph.multi.walk.unmarked_clean_orientation_sum
import graph.offdiag.schur.source.clean
import graph.offdiag.gram.two.trace_reduced_flat_residual_mass
import graph.offdiag.schur.source.paired_root_component_cancellation
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.vertical.initial.hermite_wick

/-!
# Clean response boxes

This module collects the following parts, each in its own section:

- `clean_orientation_family`
- `clean_response_boxes`
-/

/-! ## `clean_orientation_family` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean
open InitialWrapHermite MultiWalkSource.RawCleanUnitState
variable {I : Type} [Fintype I] {N d m : ℕ}

noncomputable local instance sourceOrientation79ProfileFintype (τ : I  →  FramedShape)
    (s : I  →  Fin 2) (l : I  →  ℕ) :
    Fintype {c : StreamCode τ s N // cleanStreamProfile c=l} := Fintype.ofFinite _
noncomputable local instance sourceOrientation79SkeletonFintype (τ : I  →  FramedShape)
    (s : I  →  Fin 2) (l : I  →  ℕ) :
    Fintype {c : MarkedGapSkeleton (MultiWalkChart.sourceDegree τ s)
      (MultiWalkChart.sourceAttachment τ) N // markedGapSkeletonProfile c=l} := Fintype.ofFinite _

/-- The original proper palette and root weights stay together inside
one terminal signed mass. All orientation words occur exactly once. -/
theorem source_stream_signedMass_eq_oriented_skeleton (τ : I  →  FramedShape)
    (s : I  →  Fin 2) (l : I  →  ℕ) (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    (∑c : {c : StreamCode τ s N // cleanStreamProfile c=l},
      (orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
        signedMass (m:=m) τ s c.val.1.val kind)=
      ∑T : UnmarkedOrientation.ProfileZeroSkeleton (MultiWalkChart.sourceDegree τ s)
        (MultiWalkChart.sourceAttachment τ) N l,
        signedMass (m:=m) τ s T.val.val.1.val kind*
          (2*orientedUnitMass d m)^markedSkeletonFreshCount T.val.val := by
  have h := UnmarkedOrientation.sum_profile_terminal_weight
    (r:=MultiWalkChart.sourceDegree τ s) (α:=MultiWalkChart.sourceAttachment τ) (N:=N) l
    (fun T => signedMass (m:=m) τ s T.val kind) (orientedUnitMass d m)
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The actual two-orientation clean weight is exactly W=a*gamma,
independently of source size, endpoint kinds, and all polynomial cutoffs. -/
theorem source_two_orientedUnitMass_eq_physical (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    2*orientedUnitMass d m=gramFiniteFeatureScale d*γ := by
  rw [EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric.orientedUnitMass_eq_featureScale d m hd hcal]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean

end

/-! ## `clean_response_boxes` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean.ResponseBoxes
open InitialWrapHermite HorizontalSpaceSupport MPInverse MultiWalkSource
open MultiWalkSource.RawCleanUnitState FiniteUniformAverage
variable {I : Type} [Fintype I] {N d m : ℕ}
variable (τ : I  →  FramedShape) (s : I  →  Fin 2)
local notation "r" => MultiWalkChart.sourceDegree τ s
local notation "a" => MultiWalkChart.sourceAttachment τ

/-- The actual source kernel is ORDINARY Lambda_p[G*(XG)^l]. There is
no protected ROOT-functional shift and no extra +1 in the mode exponent. -/
noncomputable def ordinarySourceResponseProduct (p : I  →  Polynomial ℝ) (l : I  →  ℕ) : ℝ :=
  ∏b : I,mpSeriesCoefficientFunctional (p b)
    (gramIndependentGapWeightSeries d m*
      (PowerSeries.X*gramIndependentGapWeightSeries d m)^(l b))

theorem ordinarySourceResponseProduct_zero (p : I  →  Polynomial ℝ) (M : ℕ)
    (hp : ∀b,(p b).natDegree  ≤  M) (l : I  →  ℕ) (hl : ¬∀b,l b  ≤  M) :
    ordinarySourceResponseProduct (d:=d) (m:=m) p l=0 := by
  obtain ⟨b,hb⟩ := not_forall.mp hl
  exact Finset.prod_eq_zero (Finset.mem_univ b)
    (mpSeriesCoefficientFunctional_independent_gap_mode_eq_zero (p b)
      (gramIndependentGapWeightSeries d m) (l b) ((hp b).trans_lt (by omega)))

abbrev BoundedSourceZeroSkeleton (N M : ℕ) :=
  {z : BoundedMarkedGapSkeleton r a N M //markedSkeletonHitProfile z.val=0}
abbrev BoundedSourceTerminal (N M : ℕ) := BoundedMarkedGapTerminal r a N M

private def zeroProfileSigmaRegroup (M : ℕ) :
    (Σl : I  →  Fin (M+1),UnmarkedOrientation.ProfileZeroSkeleton r a N (fun b=>(l b).val)) ≃
      {z : (Σl : I  →  Fin (M+1),
        {z : MarkedGapSkeleton r a N //markedGapSkeletonProfile z=fun b=>(l b).val}) //
          markedSkeletonHitProfile z.2.val=0} where
  toFun z := ⟨⟨z.1,z.2.val⟩,z.2.property⟩
  invFun z := ⟨z.val.1,⟨z.val.2,z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def zeroProfileBoxEquiv (M : ℕ) :
    (Σl : I  →  Fin (M+1),UnmarkedOrientation.ProfileZeroSkeleton r a N (fun b=>(l b).val)) ≃
      BoundedSourceZeroSkeleton τ s N M :=
  (zeroProfileSigmaRegroup τ s M).trans
    ((markedGapSkeletonProfileBoxEquiv («r» := MultiWalkChart.sourceDegree τ s) (α := MultiWalkChart.sourceAttachment τ) (N := N) M).subtypeEquiv
      (fun z=>by rcases z with ⟨l,z⟩;rw [markedGapSkeletonProfileBoxEquiv_val]))

private theorem zeroProfileBoxEquiv_val (M : ℕ)
    (z : Σl : I  →  Fin (M+1),UnmarkedOrientation.ProfileZeroSkeleton r a N (fun b=>(l b).val)) :
    (zeroProfileBoxEquiv τ s M z).val.val=z.2.val.val := rfl

noncomputable local instance sourceBoxes79ProfileCodeFintype (N : ℕ) (l : I  →  ℕ) :
    Fintype {c : StreamCode τ s N //cleanStreamProfile c=l} := Fintype.ofFinite _
noncomputable local instance sourceBoxes79ProfileSkeletonFintype (N : ℕ) (l : I  →  ℕ) :
    Fintype {z : MarkedGapSkeleton r a N //markedGapSkeletonProfile z=l} := Fintype.ofFinite _
noncomputable local instance sourceBoxes79BoundedSkeletonFintype (N M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton r a N M) := Fintype.ofFinite _
noncomputable local instance sourceBoxes79BoundedTerminalFintype (N M : ℕ) :
    Fintype (BoundedSourceTerminal τ s N M) := Fintype.ofFinite _

/-- Every original profile and every actual orientation is included. The
terminal multiplier contains the WHOLE signed original numerical palette. -/
theorem sum_sourceProfiles_eq_boundedZeroSkeleton (M : ℕ) (F : (I  →  ℕ)  →  ℝ)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    (∑l : I  →  Fin (M+1),F (fun b=>(l b).val)*
      (∑c : {c : StreamCode τ s N //cleanStreamProfile c=fun b=>(l b).val},
        (orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
          signedMass (m:=m) τ s c.val.1.val kind))=
      ∑z : BoundedSourceZeroSkeleton τ s N M,
        signedMass (m:=m) τ s z.val.val.1.val kind*
          (2*orientedUnitMass d m)^markedSkeletonFreshCount z.val.val*
            F (markedGapSkeletonProfile z.val.val) := by
  simp_rw [source_stream_signedMass_eq_oriented_skeleton,Finset.mul_sum]
  calc
    _=∑z : (Σl : I  →  Fin (M+1),
        UnmarkedOrientation.ProfileZeroSkeleton r a N (fun b=>(l b).val)),
      signedMass (m:=m) τ s z.2.val.val.1.val kind*
        (2*orientedUnitMass d m)^markedSkeletonFreshCount z.2.val.val*
          F (markedGapSkeletonProfile z.2.val.val) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro z _
      rw [z.val.property]
      ring
    _=_ := by
      have he := (zeroProfileBoxEquiv τ s (N:=N) M).sum_comp
        (fun z=>signedMass (m:=m) τ s z.val.val.1.val kind*
          (2*orientedUnitMass d m)^markedSkeletonFreshCount z.val.val*
            F (markedGapSkeletonProfile z.val.val))
      simpa only [zeroProfileBoxEquiv_val] using he

private noncomputable def boundedZeroTerminalEquiv (M : ℕ) :
    BoundedSourceZeroSkeleton τ s N M ≃
      ΣT : BoundedSourceTerminal τ s N M,BoundedTerminalHitSkeleton T.val 0 M where
  toFun z := ⟨⟨z.val.val.1,fun b=>
    (markedSkeleton_terminal_length_le_profile z.val.val b).trans (z.val.property b)⟩,
      ⟨z.val,⟨rfl,z.property⟩⟩⟩
  invFun z := ⟨z.2.val,z.2.property.2⟩
  left_inv z := by apply Subtype.ext;rfl
  right_inv z := by
    rcases z with ⟨⟨T,hT⟩,⟨⟨⟨U,g⟩,hM⟩,hterm,hhit⟩⟩
    change U=T at hterm
    subst U
    rfl

noncomputable def sourceFullLengthProfile (T : MarkedGapTerminal r a N)
    (f : Fin N  →  ℕ) (b : I) : ℕ :=
  T.val.length b+∑i : Fin N,
    ((if T.val.source i=b then 1 else 0)+(if T.val.target i=b then 1 else 0))*f i

/-- A pure ordinary-polynomial response box on the SAME terminal strands.
Each coordinate contributes at both genuine copy endpoints, including
returning units. The ordinary physical base is SUM(T.length), not +j. -/
noncomputable def terminalSourceResponseBox (T : MarkedGapTerminal r a N)
    (p : I  →  Polynomial ℝ) (M : ℕ) (W : ℝ) : ℝ :=
  ∑f : Fin N  →  Fin (M+1),W^(∑i : Fin N,(f i).val)*
    ordinarySourceResponseProduct (d:=d) (m:=m) p
      (sourceFullLengthProfile τ s T (fun i=>(f i).val))

private noncomputable def terminalSourceGapBox (T : MarkedGapTerminal r a N)
    (p : I  →  Polynomial ℝ) (M : ℕ) (W : ℝ) : ℝ :=
  ∑f : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1),
    W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(f z).val)*
      ordinarySourceResponseProduct (d:=d) (m:=m) p
        (gapLengthProfile T 0 (fun z=>(f z).val))

private def zeroGapFunctionsEquiv (Y : Type) :
    (Fin N  →  Y) ≃ (MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Y) where
  toFun f z := f z.1
  invFun f i := f ⟨i,0⟩
  left_inv _ := rfl
  right_inv f := by
    funext z
    rcases z with ⟨i,k⟩
    have hk : k=0 := by
      apply Fin.ext
      change k.val=0
      have hi := k.isLt
      change k.val < 1 at hi
      omega
    subst k
    rfl

private theorem sum_zeroGap_fst (f : Fin N  →  ℕ) :
    (∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),f z.1)=∑i : Fin N,f i := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ _k : Fin 1, f i)=f i
  exact Fin.sum_univ_one _

private theorem sum_eq_instance_transport {X : Type} {FX GX : Fintype X}
    (f : X → ℕ) (C : ℕ) (h : (∑ x ∈ @Finset.univ X FX, f x)=C) :
    (∑ x ∈ @Finset.univ X GX, f x)=C := by
  have hx : FX=GX := Subsingleton.elim _ _
  cases hx
  exact h

private theorem zeroGap_sourceFullLengthProfile (T : MarkedGapTerminal r a N)
    (f : Fin N  →  ℕ) :
    gapLengthProfile T 0 (fun z=>f z.1)=sourceFullLengthProfile τ s T f := by
  have hb : markedHitCopyBase T (0 : Fin N  →  ℕ)=T.val.length := by
    funext b
    rw [markedHitCopyBase_eq_full_sum]
    simp
  funext b
  unfold gapLengthProfile
  rw [hb,incidentMode_eq_full_sum (markedGapSource T 0) (markedGapTarget T 0)
    T.val.length b (fun z : MarkedGapCoordinate (0 : Fin N → ℕ) => f z.1)]
  unfold sourceFullLengthProfile
  congr 1
  simp only [incidentMultiplicity,markedGapSource,markedGapTarget]
  apply sum_eq_instance_transport
  exact sum_zeroGap_fst
    (fun i=>((if T.val.source i=b then 1 else 0)+(if T.val.target i=b then 1 else 0))*f i)

private theorem terminalSourceGapBox_eq_responseBox (T : MarkedGapTerminal r a N)
    (p : I  →  Polynomial ℝ) (M : ℕ) (W : ℝ) :
    terminalSourceGapBox (d:=d) (m:=m) τ s T p M W=terminalSourceResponseBox (d:=d) (m:=m) τ s T p M W := by
  let E := zeroGapFunctionsEquiv (N:=N) (Fin (M+1))
  have he := E.sum_comp (fun f=>
    W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(f z).val)*
      ordinarySourceResponseProduct (d:=d) (m:=m) p
        (gapLengthProfile T 0 (fun z=>(f z).val)))
  unfold terminalSourceGapBox terminalSourceResponseBox
  apply he.symm.trans
  apply Finset.sum_congr rfl
  intro f _
  change W^(∑ z : MarkedGapCoordinate (0 : Fin N → ℕ), (f z.1).val)*
      ordinarySourceResponseProduct (d:=d) (m:=m) p
        (gapLengthProfile T 0 (fun z => (f z.1).val))=
    W^(∑ i : Fin N, (f i).val)*
      ordinarySourceResponseProduct (d:=d) (m:=m) p
        (sourceFullLengthProfile τ s T (fun i => (f i).val))
  rw [sum_zeroGap_fst (fun i : Fin N => (f i).val),
    zeroGap_sourceFullLengthProfile τ s T (fun i => (f i).val)]

/-- The genuine degree-zero rule removes ONLY excluded profile terms,
after the full ordinary functionals have been evaluated with their signs. -/
theorem sum_terminalZeroSkeleton_sourceResponses_eq_fullBox
    (T : MarkedGapTerminal r a N) (p : I  →  Polynomial ℝ)
    (M : ℕ) (hp : ∀b,(p b).natDegree  ≤  M) (W : ℝ)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    (∑z : BoundedTerminalHitSkeleton T 0 M,
      signedMass (m:=m) τ s z.val.val.1.val kind*
        W^markedSkeletonFreshCount z.val.val*
          ordinarySourceResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile z.val.val))=
      signedMass (m:=m) τ s T.val kind*terminalSourceResponseBox (d:=d) (m:=m) τ s T p M W := by
  have hb :
      (∑z : BoundedTerminalHitSkeleton T 0 M,
        signedMass (m:=m) τ s z.val.val.1.val kind*
          W^markedSkeletonFreshCount z.val.val*
            ordinarySourceResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile z.val.val))=
      signedMass (m:=m) τ s T.val kind*
        ∑f : ProfileBoundedFinGapTuple T 0 M,
          W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(f.val z).val)*
            ordinarySourceResponseProduct (d:=d) (m:=m) p
              (gapLengthProfile T 0 (fun z=>(f.val z).val)) := by
    rw [Finset.mul_sum]
    calc
      _=∑f : ProfileBoundedFinGapTuple T 0 M,
        signedMass (m:=m) τ s
            ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm f).val.val.1.val kind*
          W^markedSkeletonFreshCount ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm f).val.val*
            ordinarySourceResponseProduct (d:=d) (m:=m) p
              (markedGapSkeletonProfile ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm f).val.val) :=
        ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm.sum_comp _).symm
      _=_ := by
        apply Finset.sum_congr rfl
        intro f _
        rw [boundedTerminalHitSkeletonGapBoxEquiv_symm_skeleton,
          gapLengthSkeleton_freshCount,gapLengthSkeleton_profile_fun,gapLengthSkeleton_terminal]
        ring
  rw [hb,←terminalSourceGapBox_eq_responseBox]
  congr 1
  have hs := Fintype.sum_subtype_add_sum_subtype
    (fun f : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1)=>
      ∀b,gapLengthProfile T 0 (fun z=>(f z).val) b  ≤  M)
    (fun f : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1)=>
      W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(f z).val)*
        ordinarySourceResponseProduct (d:=d) (m:=m) p (gapLengthProfile T 0 (fun z=>(f z).val)))
  have hz : (∑f : {f : MarkedGapCoordinate (0 : Fin N  →  ℕ)  →  Fin (M+1) //
      ¬∀b,gapLengthProfile T 0 (fun z=>(f z).val) b  ≤  M},
      W^(∑z : MarkedGapCoordinate (0 : Fin N  →  ℕ),(f.val z).val)*
        ordinarySourceResponseProduct (d:=d) (m:=m) p
          (gapLengthProfile T 0 (fun z=>(f.val z).val)))=0 := by
    apply Finset.sum_eq_zero
    intro f _
    rw [ordinarySourceResponseProduct_zero p M hp _ f.property,mul_zero]
  rw [hz,add_zero] at hs
  exact hs

/-- Fixed-N complete actual signed family, with the WHOLE same terminal
mass factored only after its real orientation/numerical clean law. -/
theorem sum_sourceProfiles_responses_eq_terminal_boxes
    (M : ℕ) (p : I  →  Polynomial ℝ) (hp : ∀b,(p b).natDegree  ≤  M)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    (∑l : I  →  Fin (M+1),ordinarySourceResponseProduct (d:=d) (m:=m) p (fun b=>(l b).val)*
      (∑c : {c : StreamCode τ s N //cleanStreamProfile c=fun b=>(l b).val},
        (orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
          signedMass (m:=m) τ s c.val.1.val kind))=
      ∑T : BoundedSourceTerminal τ s N M,signedMass (m:=m) τ s T.val.val kind*
        terminalSourceResponseBox (d:=d) (m:=m) τ s T.val p M (2*orientedUnitMass d m) := by
  rw [sum_sourceProfiles_eq_boundedZeroSkeleton]
  calc
    _=∑z : (ΣT : BoundedSourceTerminal τ s N M,BoundedTerminalHitSkeleton T.val 0 M),
      signedMass (m:=m) τ s z.2.val.val.1.val kind*
        (2*orientedUnitMass d m)^markedSkeletonFreshCount z.2.val.val*
          ordinarySourceResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile z.2.val.val) :=
      ((boundedZeroTerminalEquiv τ s (N:=N) M).symm.sum_comp _).symm
    _=_ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro T _
      exact sum_terminalZeroSkeleton_sourceResponses_eq_fullBox τ s T.val p M hp _ kind

/-- A real fixed-profile code carries N paired run labels, so branches
N>sum l are literally empty before any scalar kernel is considered. -/
theorem streamRunIndex_le_profile (l : I  →  ℕ)
    (c : {c : StreamCode τ s N //cleanStreamProfile c=l}) : N  ≤  ∑b : I,l b := by
  let X : State τ s N := cleanStreamEquiv.symm c.val
  have hL : X.length=l := (cleanStreamProfile_decode c.val).trans c.property
  have hc := cleanRunLabels_count r a X.length X.raw X.labels
  have hb := twice_cleanRunCount_le_original_length r a X.length X.raw
  have hs := congrArg (fun f : I  →  ℕ=>∑b : I,f b) hL
  omega

private theorem actualMass_eq_common_stream_horizon
    (hshape : ∀b,ProperHorizontalShape (τ b)) (l : I  →  ℕ) (D : ℕ)
    (hD : (∑b : I,l b)  ≤  D) (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    Stationary.actualNoLeadingRowsSignedMass (m:=m) τ l s Finset.univ kind=
      ∑n : Fin (D+1),
        (∑c : {c : StreamCode τ s n.val //cleanStreamProfile c=l},
          (orientedUnitMass d m)^(∑i : Fin n.val,(c.val.2 i).length)*
            signedMass (m:=m) τ s c.val.1.val kind)/((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  rw [actualNoLeadingRowsSignedMass_eq_complete_cleanStreams τ s hshape]
  let F : ℕ → ℝ := fun n =>
    (∑c : {c : StreamCode τ s n // cleanStreamProfile c=l},
      (orientedUnitMass d m)^(∑i : Fin n,(c.val.2 i).length)*
        signedMass (m:=m) τ s c.val.1.val kind)/((2^n*n.factorial : ℕ) : ℝ)
  change (∑n : Fin ((∑b : I,l b)+1),F n.val)=∑n : Fin (D+1),F n.val
  rw [Fin.sum_univ_eq_sum_range F ((∑b : I,l b)+1),
    Fin.sum_univ_eq_sum_range F (D+1)]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro n _ hn
  have hlt : (∑b : I,l b) < n := by
    have hnot : ¬n < (∑b : I,l b)+1 := fun h=>hn (Finset.mem_range.mpr h)
    omega
  let : IsEmpty {c : StreamCode τ s n //cleanStreamProfile c=l} :=
    ⟨fun c=>by have h:=streamRunIndex_le_profile τ s l c;omega⟩
  dsimp only [F]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_div]

/-- Full Gaussian glue. Polynomial signs, original source/root sectors,
the actual common profile and all clean words remain inside ONE identity.
The divisor2^N*N! occurs once; extending N uses only empty true fibers. -/
theorem integral_sourcePolynomialProduct_eq_terminal_response_boxes
    (hd : d  ≠  0) (hshape : ∀b,ProperHorizontalShape (τ b))
    (p : I  →  Polynomial ℝ) (M : ℕ) (hp : ∀b,(p b).natDegree  ≤  M)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      (∏b : I,diagonalSchurSourcePolynomial v (p b) (kind b) (τ b)) ∂gaussianSample d m)=
      ∑s : I  →  Fin 2,∑n : Fin (Fintype.card I*M+1),
        (∑T : BoundedSourceTerminal τ s n.val M,signedMass (m:=m) τ s T.val.val kind*
          terminalSourceResponseBox (d:=d) (m:=m) τ s T.val p M (2*orientedUnitMass d m))/
            ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  have hrows (b : I) (q : Fin (τ b).squares) :
      (∑c : Fin ((τ b).interior+2),(τ b).edge q c)=4 :=
    degreeFourRows_of_horizontalShape (hshape b) q.val q.isLt
  rw [integral_diagonalSchurSourcePolynomialProduct_eq_common_box_response hd τ p M hp hrows kind]
  apply Finset.sum_congr rfl
  intro s _
  have hD (l : I  →  Fin (M+1)) : (∑b : I,(l b).val)  ≤  Fintype.card I*M := by
    calc
      _ ≤ ∑_b : I,M := Finset.sum_le_sum (fun b _=>Nat.le_of_lt_succ (l b).isLt)
      _=_ := by simp
  simp_rw [actualMass_eq_common_stream_horizon τ s hshape _ (Fintype.card I*M) (hD _) kind,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  calc
    _=(∑l : I  →  Fin (M+1),ordinarySourceResponseProduct (d:=d) (m:=m) p
        (fun b=>(l b).val)*
        (∑c : {c : StreamCode τ s n.val //cleanStreamProfile c=fun b=>(l b).val},
          (orientedUnitMass d m)^(∑i : Fin n.val,(c.val.2 i).length)*
            signedMass (m:=m) τ s c.val.1.val kind))/((2^n.val*n.val.factorial : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      change (_/_)*ordinarySourceResponseProduct (d:=d) (m:=m) p (fun b=>(l b).val)=_
      ring
    _=_ := congrArg (fun x : ℝ=>x/((2^n.val*n.val.factorial : ℕ) : ℝ))
      (sum_sourceProfiles_responses_eq_terminal_boxes τ s M p hp kind)

/-- Calibrated physical weight is W=a*gamma, while the response remains
ORDINARY Lambda_p[G*(XG)^l] at its real original finite polynomial degree. -/
theorem integral_sourcePolynomialProduct_eq_physical_terminal_response_boxes
    (hd : 0 < d) (hshape : ∀b,ProperHorizontalShape (τ b))
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (p : I  →  Polynomial ℝ) (M : ℕ) (hp : ∀b,(p b).natDegree  ≤  M)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      (∏b : I,diagonalSchurSourcePolynomial v (p b) (kind b) (τ b)) ∂gaussianSample d m)=
      ∑s : I  →  Fin 2,∑n : Fin (Fintype.card I*M+1),
        (∑T : BoundedSourceTerminal τ s n.val M,signedMass (m:=m) τ s T.val.val kind*
          terminalSourceResponseBox (d:=d) (m:=m) τ s T.val p M (gramFiniteFeatureScale d*γ))/
            ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  have h := integral_sourcePolynomialProduct_eq_terminal_response_boxes (m := m) τ
    hd.ne' hshape p M hp kind
  simpa only [source_two_orientedUnitMass_eq_physical hd hcal] using h

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean.ResponseBoxes

end
