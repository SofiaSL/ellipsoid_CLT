import graph.offdiag.schur.endpoint.clean
import graph.multi.walk.clean.marked_gap
import graph.mp.rescaled_root_coefficient_bessel

/-! The whole actual clean stream, not a selected collection of
words, is turned into the h=0 marked-gap family. Newest-first words are
reversed exactly once. All orientations are summed before any estimate;
the original joint profile is removed only by genuine polynomial support. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointClean
open InitialWrapHermite MultiWalkSource.RawCleanUnitState FiniteUniformAverage MPInverse
variable {j N d m : ℕ}
local notation "endpointDegree" => endpointSourceDegree j
local notation "endpointAttach" => endpointSourceAttachment j

abbrev EndpointTerminal (j N : ℕ) :=
  MarkedGapTerminal (endpointSourceDegree j) (endpointSourceAttachment j) N
abbrev ZeroHitGapCode (j N : ℕ) :=
  {c : MarkedCleanGapCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
    markedSkeletonHitProfile (eraseMarkedGapCode c)=0}

/-- Every original unmarked orientation is retained. The reverse is the
literal conversion from the last-writer codec to chronological order. -/
noncomputable def cleanCodeZeroHitGapEquiv : CleanStreamCode endpointDegree endpointAttach N ≃ ZeroHitGapCode j N where
  toFun c:=⟨(c.1,fun i=>((c.2 i).reverse,[])),by funext i;rfl⟩
  invFun c:=(c.val.1,fun i=>(c.val.2 i).1.reverse)
  left_inv c:=by
    change (c.1,fun i=>((c.2 i).reverse).reverse)=c
    refine Prod.ext rfl ?_
    funext i
    exact List.reverse_reverse _
  right_inv c:=by
    apply Subtype.ext
    change (c.val.1,fun i=>(((c.val.2 i).1.reverse).reverse,[]))=c.val
    refine Prod.ext rfl ?_
    funext i
    apply Prod.ext
    · exact List.reverse_reverse _
    · have hi:=congrFun c.property i
      have hz : (c.val.2 i).2.length=0 := by
        simpa only [markedSkeletonHitProfile,eraseMarkedGapCode,literalGapShape,
          List.length_map,Pi.zero_apply] using hi
      exact (List.length_eq_zero_iff.mp hz).symm

private theorem cleanCodeZeroHitGapEquiv_apply (c : CleanStreamCode endpointDegree endpointAttach N) :
    (cleanCodeZeroHitGapEquiv c).val=(c.1,fun i=>((c.2 i).reverse,[])) := rfl

theorem cleanCodeZeroHitGapEquiv_terminal (c : CleanStreamCode endpointDegree endpointAttach N) :
    (cleanCodeZeroHitGapEquiv c).val.1=c.1 := rfl

theorem cleanCodeZeroHitGapEquiv_profile (c : CleanStreamCode endpointDegree endpointAttach N) :
    markedGapProfile (cleanCodeZeroHitGapEquiv c).val=cleanStreamProfile c := by
  rw [cleanCodeZeroHitGapEquiv_apply]
  funext b
  unfold markedGapProfile cleanStreamProfile
  simp only [MarkedWordGaps.unmarkedLength,List.map_nil,List.sum_nil,List.length_nil,
    List.length_reverse,Nat.zero_add,Nat.add_zero]

theorem cleanCodeZeroHitGapEquiv_fresh (c : CleanStreamCode endpointDegree endpointAttach N) :
    markedSkeletonFreshCount (eraseMarkedGapCode (cleanCodeZeroHitGapEquiv c).val)=
      ∑i : Fin N,(c.2 i).length := by
  rw [cleanCodeZeroHitGapEquiv_apply]
  unfold markedSkeletonFreshCount eraseMarkedGapCode literalGapShape
  simp only [List.map_nil,List.sum_nil,List.length_reverse,Nat.add_zero]

private def zeroHitProfileRegroup (l : Fin j→ℕ) :
    {g : ZeroHitGapCode j N // markedGapProfile g.val=l} ≃
      {g : {g : MarkedCleanGapCode endpointDegree endpointAttach N // markedGapProfile g=l} //
        markedSkeletonHitProfile (eraseMarkedGapCode g.val)=0} where
  toFun g:=⟨⟨g.val.val,g.property⟩,g.val.property⟩
  invFun g:=⟨⟨g.val.val,g.property⟩,g.val.property⟩
  left_inv _g:=rfl
  right_inv _g:=rfl

noncomputable def cleanCodeZeroHitGapEquiv_fixedProfile (l : Fin j→ℕ) :
    {c : CleanStreamCode endpointDegree endpointAttach N // cleanStreamProfile c=l} ≃
      {g : {g : MarkedCleanGapCode endpointDegree endpointAttach N // markedGapProfile g=l} //
        markedSkeletonHitProfile (eraseMarkedGapCode g.val)=0} :=
  ((cleanCodeZeroHitGapEquiv (j:=j) (N:=N)).subtypeEquiv
    (fun c=>by rw [cleanCodeZeroHitGapEquiv_profile])).trans (zeroHitProfileRegroup l)

private theorem cleanCodeZeroHitGapEquiv_fixedProfile_val (l : Fin j→ℕ)
    (c : {c : CleanStreamCode endpointDegree endpointAttach N // cleanStreamProfile c=l}) :
    (cleanCodeZeroHitGapEquiv_fixedProfile l c).val.val=
      (cleanCodeZeroHitGapEquiv c.val).val := rfl

private theorem round71_sum_fintype_transport {X Y : Type*}
    {FX GX : Fintype X} {FY GY : Fintype Y} (f : X→ℝ) (g : Y→ℝ)
    (h : (∑x∈@Finset.univ X FX,f x)=∑y∈@Finset.univ Y FY,g y) :
    (∑x∈@Finset.univ X GX,f x)=∑y∈@Finset.univ Y GY,g y := by
  have hx : FX=GX:=Subsingleton.elim _ _
  have hy : FY=GY:=Subsingleton.elim _ _
  cases hx
  cases hy
  exact h

private theorem sum_ite_subtype {A : Type*} [Fintype A] (p : A→ Prop)
    [DecidablePred p] (f : A→ℝ) : (∑a : A,if p a then f a else 0)=∑a : {a // p a},f a.val := by
  calc
    _=∑a∈Finset.univ.filter p,f a:=(Finset.sum_filter (s:=Finset.univ) p f).symm
    _=_:=Finset.sum_subtype _ (fun a=>by simp) f

noncomputable local instance round71CircleCodeProfile (l : Fin j→ℕ) :
    Fintype {c : CleanStreamCode endpointDegree endpointAttach N // cleanStreamProfile c=l}:=Fintype.ofFinite _
noncomputable local instance round71CircleGapProfile (l : Fin j→ℕ) :
    Fintype {c : MarkedCleanGapCode endpointDegree endpointAttach N // markedGapProfile c=l}:=Fintype.ofFinite _
noncomputable local instance round71CircleSkeletonProfile (l : Fin j→ℕ) :
    Fintype {s : MarkedGapSkeleton endpointDegree endpointAttach N // markedGapSkeletonProfile s=l}:=Fintype.ofFinite _

/-- Complete orientation sum at the actual shared profile. The factor
2^fresh is the true two-letter alphabet cardinal, not an extra mark sum. -/
theorem sum_cleanProfile_eq_zeroHitSkeleton (l : Fin j→ℕ)
    (K : EndpointTerminal j N→ℝ) (k : ℝ) :
    (∑c : {c : CleanStreamCode endpointDegree endpointAttach N // cleanStreamProfile c=l},
      K c.val.1*k^(∑i : Fin N,(c.val.2 i).length))=
    ∑s : {s : {s : MarkedGapSkeleton endpointDegree endpointAttach N // markedGapSkeletonProfile s=l} //
      markedSkeletonHitProfile s.val=0},
      K s.val.val.1*(2*k)^markedSkeletonFreshCount s.val.val := by
  let C : EndpointTerminal j N→(Fin N→ℕ)→ℝ:=fun T h=>if h=0 then K T else 0
  have ho:=sum_fixedProfile_markedGap_orientations (r := endpointDegree) (α := endpointAttach) (N:=N) l C k
  have hleft :
      (∑c : {c : CleanStreamCode endpointDegree endpointAttach N // cleanStreamProfile c=l},
        K c.val.1*k^(∑i : Fin N,(c.val.2 i).length))=
      ∑g : {g : MarkedCleanGapCode endpointDegree endpointAttach N // markedGapProfile g=l},
        C (eraseMarkedGapCode g.val).1
          (markedSkeletonHitProfile (eraseMarkedGapCode g.val))*
            k^markedSkeletonFreshCount (eraseMarkedGapCode g.val) := by
    calc
      _=∑g : {g : {g : MarkedCleanGapCode endpointDegree endpointAttach N // markedGapProfile g=l} //
          markedSkeletonHitProfile (eraseMarkedGapCode g.val)=0},
        K g.val.val.1*k^markedSkeletonFreshCount (eraseMarkedGapCode g.val.val) := by
        let e:=cleanCodeZeroHitGapEquiv_fixedProfile (j:=j) (N:=N) l
        calc
          _=∑c : {c : CleanStreamCode endpointDegree endpointAttach N // cleanStreamProfile c=l},
            K (e c).val.val.1*k^markedSkeletonFreshCount (eraseMarkedGapCode (e c).val.val) := by
              apply Finset.sum_congr rfl
              intro c _
              dsimp only [e]
              rw [cleanCodeZeroHitGapEquiv_fixedProfile_val,
                cleanCodeZeroHitGapEquiv_terminal,cleanCodeZeroHitGapEquiv_fresh]
          _=_:=by
            have he:=e.sum_comp
              (fun g : {g : {g : MarkedCleanGapCode endpointDegree endpointAttach N //
                markedGapProfile g=l} // markedSkeletonHitProfile (eraseMarkedGapCode g.val)=0}=>
                K g.val.val.1*k^markedSkeletonFreshCount (eraseMarkedGapCode g.val.val))
            exact round71_sum_fintype_transport _ _ he
      _=∑g : {g : MarkedCleanGapCode endpointDegree endpointAttach N // markedGapProfile g=l},
          if markedSkeletonHitProfile (eraseMarkedGapCode g.val)=0 then
            K g.val.1*k^markedSkeletonFreshCount (eraseMarkedGapCode g.val) else 0 :=
        (sum_ite_subtype
          (fun g : {g : MarkedCleanGapCode endpointDegree endpointAttach N // markedGapProfile g=l}=>
            markedSkeletonHitProfile (eraseMarkedGapCode g.val)=0)
          (fun g=>K g.val.1*k^markedSkeletonFreshCount (eraseMarkedGapCode g.val))).symm
      _=_:=by
        apply Finset.sum_congr rfl
        intro g _
        rw [show (eraseMarkedGapCode g.val).1=g.val.1 from rfl]
        by_cases hh : markedSkeletonHitProfile (eraseMarkedGapCode g.val)=0 <;>
          simp only [C,hh,ite_true,ite_false,zero_mul]
  rw [hleft,ho]
  calc
    _=∑s : {s : MarkedGapSkeleton endpointDegree endpointAttach N // markedGapSkeletonProfile s=l},
        if markedSkeletonHitProfile s.val=0 then
          K s.val.1*(2*k)^markedSkeletonFreshCount s.val else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hh : markedSkeletonHitProfile s.val=0
      · have hz : markedSkeletonHitCount s.val=0 := by
          unfold markedSkeletonHitCount
          rw [hh]
          simp
        simp only [C,hh,hz,ite_true,pow_zero,one_mul]
      · simp only [C,hh,ite_false,mul_zero,zero_mul]
    _=_:=sum_ite_subtype _ _

abbrev BoundedZeroHitSkeleton (j N M : ℕ) :=
  {s : BoundedMarkedGapSkeleton (endpointSourceDegree j) (endpointSourceAttachment j) N M //
    markedSkeletonHitProfile s.val=0}

private def zeroHitSigmaRegroup (M : ℕ) :
    (ΣL : Fin j→ Fin (M+1),
      {s : {s : MarkedGapSkeleton endpointDegree endpointAttach N //
        markedGapSkeletonProfile s=(fun b=>(L b).val)} //
        markedSkeletonHitProfile s.val=0}) ≃
    {z : (ΣL : Fin j→ Fin (M+1),
      {s : MarkedGapSkeleton endpointDegree endpointAttach N //
        markedGapSkeletonProfile s=(fun b=>(L b).val)}) //
      markedSkeletonHitProfile z.2.val=0} where
  toFun z:=⟨⟨z.1,z.2.val⟩,z.2.property⟩
  invFun z:=⟨z.val.1,⟨z.val.2,z.property⟩⟩
  left_inv _z:=rfl
  right_inv _z:=rfl

private noncomputable def zeroHitProfileBoxEquiv (M : ℕ) :
    (ΣL : Fin j→ Fin (M+1),
      {s : {s : MarkedGapSkeleton endpointDegree endpointAttach N //
        markedGapSkeletonProfile s=(fun b=>(L b).val)} //
        markedSkeletonHitProfile s.val=0}) ≃ BoundedZeroHitSkeleton j N M :=
  (zeroHitSigmaRegroup M).trans
    ((markedGapSkeletonProfileBoxEquiv (r := endpointDegree) (α := endpointAttach) (N:=N) M).subtypeEquiv (fun z=>by
        rcases z with ⟨L,s⟩
        rw [markedGapSkeletonProfileBoxEquiv_val]))

private theorem zeroHitProfileBoxEquiv_val (M : ℕ)
    (z : ΣL : Fin j→ Fin (M+1),
      {s : {s : MarkedGapSkeleton endpointDegree endpointAttach N //
        markedGapSkeletonProfile s=(fun b=>(L b).val)} // markedSkeletonHitProfile s.val=0}) :
    (zeroHitProfileBoxEquiv M z).val.val=z.2.val.val := rfl

noncomputable local instance round71CircleBoundedSkeleton (M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton endpointDegree endpointAttach N M):=Fintype.ofFinite _

/-- All genuine original joint profiles and every orientation appear
once. A profile-dependent factor is evaluated on the SAME actual profile. -/
theorem sum_cleanProfileBox_eq_zeroHitSkeleton (M : ℕ)
    (K : EndpointTerminal j N→ℝ) (A : (Fin j→ℕ)→ℝ) (k : ℝ) :
    (∑L : Fin j→ Fin (M+1),A (fun b=>(L b).val)*
      (∑c : {c : CleanStreamCode endpointDegree endpointAttach N // cleanStreamProfile c=(fun b=>(L b).val)},
        K c.val.1*k^(∑i : Fin N,(c.val.2 i).length)))=
    ∑s : BoundedZeroHitSkeleton j N M,
      K s.val.val.1*(2*k)^markedSkeletonFreshCount s.val.val*
        A (markedGapSkeletonProfile s.val.val) := by
  simp_rw [sum_cleanProfile_eq_zeroHitSkeleton,Finset.mul_sum]
  calc
    _=∑z : (ΣL : Fin j→ Fin (M+1),
        {s : {s : MarkedGapSkeleton endpointDegree endpointAttach N // markedGapSkeletonProfile s=(fun b=>(L b).val)} //
          markedSkeletonHitProfile s.val=0}),
        K z.2.val.val.1*(2*k)^markedSkeletonFreshCount z.2.val.val*
          A (markedGapSkeletonProfile z.2.val.val) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro L _
      apply Finset.sum_congr rfl
      intro s _
      rw [s.val.property]
      ring
    _=_:=by
      have he:= (zeroHitProfileBoxEquiv (j:=j) (N:=N) M).sum_comp
        (fun s=>K s.val.val.1*(2*k)^markedSkeletonFreshCount s.val.val*
          A (markedGapSkeletonProfile s.val.val))
      simp only [zeroHitProfileBoxEquiv_val] at he
      exact round71_sum_fintype_transport _ _ he

private theorem rootResponse_eq_zero_of_large_mode (p : ℝ[X]) (T G : PowerSeries ℝ)
    (q : ℕ) (hq : p.natDegree< q) :
    mpSeriesCoefficientFunctional p (T*(PowerSeries.X*G)^q)=0 := by
  have he : T*(PowerSeries.X*G)^q=PowerSeries.X^q*(T*G^q) := by rw [mul_pow];ring
  unfold mpSeriesCoefficientFunctional
  apply Finset.sum_eq_zero
  intro k hk
  have hnot : ¬q≤ k := by have hh:=Finset.mem_range.mp hk;omega
  rw [he,PowerSeries.coeff_X_pow_mul',ite_eq_right hnot,mul_zero]

noncomputable def endpointRootResponseProduct (p : Fin j→ℝ[X]) (L : Fin j→ℕ) : ℝ :=
  ∏b : Fin j,mpSeriesCoefficientFunctional (p b)
    (gramLocalTreeWeightSeries d m*(PowerSeries.X*gramIndependentGapWeightSeries d m)^(L b))

private theorem endpointRootResponseProduct_zero (p : Fin j→ℝ[X]) (M : ℕ)
    (hp : ∀b,(p b).natDegree≤ M) (L : Fin j→ℕ) (hL : ¬∀b,L b≤ M) :
    endpointRootResponseProduct (d:=d) (m:=m) p L=0 := by
  obtain ⟨b,hb⟩:=not_forall.mp hL
  exact Finset.prod_eq_zero (Finset.mem_univ b)
    (rootResponse_eq_zero_of_large_mode (p b) _ _ (L b) ((hp b).trans_lt (by omega)))

noncomputable local instance round71CircleTerminalSkeleton
    (T : EndpointTerminal j N) (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T 0 M):=Fintype.ofFinite _

theorem markedHitCopyBase_zero (T : EndpointTerminal j N) :
    markedHitCopyBase T (0 : Fin N→ℕ)=T.val.length := by
  funext b
  rw [markedHitCopyBase_eq_full_sum]
  simp

theorem gapLengthProfile_zero_incident (T : EndpointTerminal j N)
    (u : MarkedGapCoordinate (0 : Fin N→ℕ)→ℕ) :
    gapLengthProfile T 0 u=
      (fun b=>incidentMode (markedGapSource T 0) (markedGapTarget T 0) T.val.length b
        (fun z=>u z.val)) := by
  unfold gapLengthProfile
  rw [markedHitCopyBase_zero]

theorem zeroGapCoordinate_card : Fintype.card (MarkedGapCoordinate (0 : Fin N→ℕ))=N := by
  rw [markedGapCoordinate_card]
  simp

/-- Fixed actual terminal: the COMPLETE h=0 skeleton fiber is the full
independent gap box. Only impossible polynomial modes are removed. -/
theorem sum_zeroHitTerminal_rootResponse_eq_fullBox
    (T : EndpointTerminal j N) (p : Fin j→ℝ[X]) (M : ℕ)
    (hp : ∀b,(p b).natDegree≤ M) (W : ℝ) :
    (∑s : BoundedTerminalHitSkeleton T 0 M,
      W^markedSkeletonFreshCount s.val.val*
        endpointRootResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile s.val.val))=
    ∑u : MarkedGapCoordinate (0 : Fin N→ℕ)→ Fin (M+1),
      W^(∑z : MarkedGapCoordinate (0 : Fin N→ℕ),(u z).val)*
        endpointRootResponseProduct (d:=d) (m:=m) p
          (gapLengthProfile T 0 (fun z=>(u z).val)) := by
  have hb :
      (∑s : BoundedTerminalHitSkeleton T 0 M,
        W^markedSkeletonFreshCount s.val.val*
          endpointRootResponseProduct (d:=d) (m:=m) p (markedGapSkeletonProfile s.val.val))=
      ∑u : ProfileBoundedFinGapTuple T 0 M,
        W^(∑z : MarkedGapCoordinate (0 : Fin N→ℕ),(u.val z).val)*
          endpointRootResponseProduct (d:=d) (m:=m) p
            (gapLengthProfile T 0 (fun z=>(u.val z).val)) := by
    calc
      _=∑u : ProfileBoundedFinGapTuple T 0 M,
        W^markedSkeletonFreshCount ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm u).val.val*
          endpointRootResponseProduct (d:=d) (m:=m) p
            (markedGapSkeletonProfile ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm u).val.val) :=
        ((boundedTerminalHitSkeletonGapBoxEquiv T 0 M).symm.sum_comp _).symm
      _=_:=by
        apply Finset.sum_congr rfl
        intro u _
        rw [boundedTerminalHitSkeletonGapBoxEquiv_symm_skeleton,
          gapLengthSkeleton_freshCount,gapLengthSkeleton_profile_fun]
  rw [hb]
  have hs:=Fintype.sum_subtype_add_sum_subtype
    (fun u : MarkedGapCoordinate (0 : Fin N→ℕ)→ Fin (M+1)=>
      ∀b,gapLengthProfile T 0 (fun z=>(u z).val) b≤ M)
    (fun u : MarkedGapCoordinate (0 : Fin N→ℕ)→ Fin (M+1)=>
      W^(∑z : MarkedGapCoordinate (0 : Fin N→ℕ),(u z).val)*
        endpointRootResponseProduct (d:=d) (m:=m) p
          (gapLengthProfile T 0 (fun z=>(u z).val)))
  have hz : (∑u : {u : MarkedGapCoordinate (0 : Fin N→ℕ)→ Fin (M+1) //
      ¬∀b,gapLengthProfile T 0 (fun z=>(u z).val) b≤ M},
      W^(∑z : MarkedGapCoordinate (0 : Fin N→ℕ),(u.val z).val)*
        endpointRootResponseProduct (d:=d) (m:=m) p
          (gapLengthProfile T 0 (fun z=>(u.val z).val)))=0 := by
    apply Finset.sum_eq_zero
    intro u _
    rw [endpointRootResponseProduct_zero p M hp _ u.property,mul_zero]
  rw [hz,add_zero] at hs
  exact hs

/-- Actual original signed sector family. No word-dependent gate is
removed: the exact SAME native unit mass theorem factors it first. -/
theorem sum_endpointResidualProfiles_eq_zeroHitSkeleton
    (S : Finset (Fin j)) (M : ℕ) (A : (Fin j→ℕ)→ℝ)
    (hd : 0< d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑L : Fin j→ Fin (M+1),A (fun b=>(L b).val)*
      (∑c : {c : CleanStreamCode endpointDegree endpointAttach N // cleanStreamProfile c=(fun b=>(L b).val)},
        endpointResidualSectorKernel (decodedEndpointRaw (fun b=>(L b).val) c) S d m))=
    ∑s : BoundedZeroHitSkeleton j N M,
      stateResidualSectorKernel s.val.val.1.val S d m*
        (gramFiniteFeatureScale d*γ)^markedSkeletonFreshCount s.val.val*
          A (markedGapSkeletonProfile s.val.val) := by
  simp_rw [sum_fixedProfile_residualSectorKernel_calibrated _ S hd hcal]
  have hs:=sum_cleanProfileBox_eq_zeroHitSkeleton (j:=j) (N:=N) M
    (fun T=>stateResidualSectorKernel T.val S d m) A (gramFiniteFeatureScale d*γ/2)
  convert hs using 1
  · apply Finset.sum_congr rfl
    intro L _
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    ring
  · apply Finset.sum_congr rfl
    intro s _
    congr 1
    ring

abbrev BoundedEndpointTerminal (j N M : ℕ) :=
  {T : EndpointTerminal j N // ∀b,T.val.length b≤ M}

private noncomputable def endpointZeroSkeleton (T : EndpointTerminal j N) :
    MarkedGapSkeleton endpointDegree endpointAttach N := (T,fun _=>(0,[]))

private theorem endpointZeroSkeleton_profile (T : EndpointTerminal j N) :
    markedGapSkeletonProfile (endpointZeroSkeleton T)=T.val.length := by
  funext b
  simp only [markedGapSkeletonProfile,endpointZeroSkeleton,
    MarkedWordGaps.orientationLetterCount_eq,List.length_nil,List.sum_nil,
    Nat.mul_zero,Finset.sum_const_zero,Nat.add_zero]

private noncomputable def boundedTerminalSkeletonSection (M : ℕ)
    (T : BoundedEndpointTerminal j N M) : BoundedMarkedGapSkeleton endpointDegree endpointAttach N M :=
  ⟨endpointZeroSkeleton T.val,by rw [endpointZeroSkeleton_profile];exact T.property⟩

private theorem boundedTerminalSkeletonSection_injective (M : ℕ) :
    Function.Injective (boundedTerminalSkeletonSection (j:=j) (N:=N) M) := by
  intro T U h
  apply Subtype.ext
  exact congrArg (fun s : BoundedMarkedGapSkeleton endpointDegree endpointAttach N M=>s.val.1) h

instance boundedEndpointTerminal_finite (M : ℕ) :
    Finite (BoundedEndpointTerminal j N M) :=
  Finite.of_injective (boundedTerminalSkeletonSection M)
    (boundedTerminalSkeletonSection_injective M)

noncomputable local instance round71CircleTerminalBox (M : ℕ) :
    Fintype (BoundedEndpointTerminal j N M):=Fintype.ofFinite _

/-- The actual bounded terminal projection exhausts the h=0 skeleton
family. Terminal finiteness follows from its literal zero-gap section. -/
noncomputable def boundedZeroHitTerminalEquiv (M : ℕ) :
    BoundedZeroHitSkeleton j N M ≃
      (ΣT : BoundedEndpointTerminal j N M,BoundedTerminalHitSkeleton T.val 0 M) where
  toFun s:=by
    have hb : ∀b,s.val.val.1.val.length b≤ M := by
      intro b
      exact (Nat.le_add_right _ _).trans (s.val.property b)
    exact ⟨⟨s.val.val.1,hb⟩,⟨s.val,rfl,s.property⟩⟩
  invFun z:=⟨z.2.val,z.2.property.2⟩
  left_inv s:=by apply Subtype.ext;rfl
  right_inv:=by
    rintro ⟨⟨T,hT⟩,⟨⟨⟨U,g⟩,hM⟩,hterm,hhit⟩⟩
    change U=T at hterm
    subst U
    rfl

/-- Complete original signed ROOT-response family, grouped by the SAME
actual ALL-labeled terminal and the FULL independent unmarked gap box.
No length histogram, terminal-gate oracle or extra 2^N*N! occurs. -/
theorem sum_endpointResidual_rootResponses_eq_terminal_fullBoxes
    (S : Finset (Fin j)) (M : ℕ) (p : Fin j→ℝ[X])
    (hp : ∀b,(p b).natDegree≤ M) (hd : 0< d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑L : Fin j→ Fin (M+1),
      endpointRootResponseProduct (d:=d) (m:=m) p (fun b=>(L b).val)*
        (∑c : {c : CleanStreamCode endpointDegree endpointAttach N // cleanStreamProfile c=(fun b=>(L b).val)},
          endpointResidualSectorKernel (decodedEndpointRaw (fun b=>(L b).val) c) S d m))=
    ∑T : BoundedEndpointTerminal j N M,stateResidualSectorKernel T.val.val S d m*
      (∑u : MarkedGapCoordinate (0 : Fin N→ℕ)→ Fin (M+1),
        (gramFiniteFeatureScale d*γ)^(∑z : MarkedGapCoordinate (0 : Fin N→ℕ),(u z).val)*
          endpointRootResponseProduct (d:=d) (m:=m) p
            (gapLengthProfile T.val 0 (fun z=>(u z).val))) := by
  rw [sum_endpointResidualProfiles_eq_zeroHitSkeleton S M _ hd hcal]
  let W:=gramFiniteFeatureScale d*γ
  calc
    _=∑z : (ΣT : BoundedEndpointTerminal j N M,BoundedTerminalHitSkeleton T.val 0 M),
      stateResidualSectorKernel z.2.val.val.1.val S d m*
        W^markedSkeletonFreshCount z.2.val.val*
          endpointRootResponseProduct (d:=d) (m:=m) p
            (markedGapSkeletonProfile z.2.val.val) :=
      ((boundedZeroHitTerminalEquiv (j:=j) (N:=N) M).symm.sum_comp
        (fun s : BoundedZeroHitSkeleton j N M=>
          stateResidualSectorKernel s.val.val.1.val S d m*
            W^markedSkeletonFreshCount s.val.val*
              endpointRootResponseProduct (d:=d) (m:=m) p
                (markedGapSkeletonProfile s.val.val))).symm
    _=∑T : BoundedEndpointTerminal j N M,stateResidualSectorKernel T.val.val S d m*
      (∑s : BoundedTerminalHitSkeleton T.val 0 M,
        W^markedSkeletonFreshCount s.val.val*
          endpointRootResponseProduct (d:=d) (m:=m) p
            (markedGapSkeletonProfile s.val.val)) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [s.property.1]
      ring
    _=_:=by
      apply Finset.sum_congr rfl
      intro T _
      rw [sum_zeroHitTerminal_rootResponse_eq_fullBox T.val p M hp W]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointClean
