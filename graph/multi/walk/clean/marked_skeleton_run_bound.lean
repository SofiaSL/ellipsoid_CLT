import graph.multi.walk.clean.marked
import graph.multi.walk.clean.full_signed_family
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Prod
import graph.multi.walk.clean.open_writer_boundary

/-!
# Marked skeleton run bound

This module collects the following parts, each in its own section:

- `marked_gap_lengths`: Literal independent gap lengths in the actual marked skeleton. A single gap coordinate is shared at both terminal strand endpoints; returning strands retain multiplicity two.
- `marked_skeleton_profile_box`: Complete finite profile-box reindexing of the actual orientation-free marked skeleton family. The original source and response boxes are joined before any absolute value or removal of a signed profile
- `marked_skeleton_run_bound`: Genuine run-index bounds and zero extension for the complete actual bounded-profile skeleton family. The original profile-dependent index range is changed only across fibers proved empty by the origin
-/

/-! ## `marked_gap_lengths` -/

section

/-! Literal independent gap lengths in the actual marked skeleton.
A single gap coordinate is shared at both terminal strand endpoints;
returning strands retain multiplicity two. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MarkedWordGaps

abbrev HitShape (h : ℕ) := {s : Shape // s.2.length=h}

private def hitShapeSplit (h : ℕ) : HitShape h ≃ ℕ × List.Vector ℕ h where
  toFun s := (s.val.1,⟨s.val.2,s.property⟩)
  invFun s := ⟨(s.1,s.2.val),s.2.property⟩
  left_inv := by rintro ⟨⟨a,ns⟩,hp⟩; rfl
  right_inv := by rintro ⟨a,⟨ns,hp⟩⟩; rfl

/-- Coordinate zero is the initial gap; successive coordinates are the
literal following gaps, including the sole initial gap when h=0. -/
noncomputable def hitShapeGapEquiv (h : ℕ) : HitShape h ≃ (Fin (h+1)→ℕ) :=
  (hitShapeSplit h).trans
    ((Equiv.prodCongr (Equiv.refl ℕ) (Equiv.vectorEquivFin ℕ h)).trans
      (Fin.consEquiv (fun _ : Fin (h+1)=>ℕ)))

theorem hitShapeGapEquiv_zero (h : ℕ) (s : HitShape h) :
    hitShapeGapEquiv h s 0=s.val.1 := rfl

theorem hitShapeGapEquiv_succ (h : ℕ) (s : HitShape h) (k : Fin h) :
    hitShapeGapEquiv h s k.succ=List.Vector.get (⟨s.val.2,s.property⟩ : List.Vector ℕ h) k := rfl

theorem hitShapeGapEquiv_symm_initial (h : ℕ) (u : Fin (h+1)→ℕ) :
    ((hitShapeGapEquiv h).symm u).val.1=u 0 := rfl

theorem hitShapeGapEquiv_symm_trailing (h : ℕ) (u : Fin (h+1)→ℕ) :
    ((hitShapeGapEquiv h).symm u).val.2=List.ofFn (fun k : Fin h=>u k.succ) := by
  exact List.Vector.toList_ofFn (fun k : Fin h=>u k.succ)

theorem hitShapeGapEquiv_symm_fresh_sum (h : ℕ) (u : Fin (h+1)→ℕ) :
    ((hitShapeGapEquiv h).symm u).val.1+
      ((hitShapeGapEquiv h).symm u).val.2.sum=∑k : Fin (h+1),u k := by
  rw [hitShapeGapEquiv_symm_initial,hitShapeGapEquiv_symm_trailing,
    List.sum_ofFn,Fin.sum_univ_succ]

theorem hitShapeGapEquiv_symm_letter_sum (h : ℕ) (u : Fin (h+1)→ℕ) :
    orientationLetterCount ((hitShapeGapEquiv h).symm u).val=
      h+∑k : Fin (h+1),u k := by
  rw [orientationLetterCount_eq,((hitShapeGapEquiv h).symm u).property,
    hitShapeGapEquiv_symm_fresh_sum]

end EllipsoidFitting.Graph.MarkedWordGaps
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite FiniteUniformAverage
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

abbrev MarkedGapCoordinate (h : Fin N→ℕ) := Σi : Fin N,Fin (h i+1)

abbrev FixedTerminalHitSkeleton (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) :=
  {s : MarkedGapSkeleton r α N // s.1=T ∧ markedSkeletonHitProfile s=h}

noncomputable def gapLengthSkeleton (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) : MarkedGapSkeleton r α N :=
  (T,fun i=>((MarkedWordGaps.hitShapeGapEquiv (h i)).symm (fun k=>u ⟨i,k⟩)).val)

omit [Fintype F] in
theorem gapLengthSkeleton_terminal (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) : (gapLengthSkeleton T h u).1=T := rfl

omit [Fintype F] in
theorem gapLengthSkeleton_hitProfile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) : markedSkeletonHitProfile (gapLengthSkeleton T h u)=h := by
  funext i
  exact ((MarkedWordGaps.hitShapeGapEquiv (h i)).symm (fun k=>u ⟨i,k⟩)).property

/-- A complete fixed-terminal, fixed-hit-profile inverse for the actual
skeleton. The tuple carrier remembers its strand and actual gap ordinal. -/
noncomputable def fixedTerminalHitGapEquiv (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) :
    FixedTerminalHitSkeleton T h ≃ (MarkedGapCoordinate h→ℕ) where
  toFun s z := MarkedWordGaps.hitShapeGapEquiv (h z.1)
    ⟨s.val.2 z.1,congrFun s.property.2 z.1⟩ z.2
  invFun u := ⟨gapLengthSkeleton T h u,⟨rfl,gapLengthSkeleton_hitProfile T h u⟩⟩
  left_inv s := by
    apply Subtype.ext
    refine Prod.ext s.property.1.symm ?_
    funext i
    exact congrArg Subtype.val ((MarkedWordGaps.hitShapeGapEquiv (h i)).symm_apply_apply
      ⟨s.val.2 i,congrFun s.property.2 i⟩)
  right_inv u := by
    funext z
    exact congrFun ((MarkedWordGaps.hitShapeGapEquiv (h z.1)).apply_symm_apply
      (fun k=>u ⟨z.1,k⟩)) z.2

omit [Fintype F] in
theorem fixedTerminalHitGapEquiv_symm_val (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) :
    ((fixedTerminalHitGapEquiv T h).symm u).val=gapLengthSkeleton T h u := rfl

omit [Fintype F] in
theorem gapLengthSkeleton_hitCount (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) :
    markedSkeletonHitCount (gapLengthSkeleton T h u)=∑i : Fin N,h i := by
  unfold markedSkeletonHitCount
  rw [gapLengthSkeleton_hitProfile]

omit [Fintype F] in
theorem gapLengthSkeleton_freshCount (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) :
    markedSkeletonFreshCount (gapLengthSkeleton T h u)=∑z : MarkedGapCoordinate h,u z := by
  unfold markedSkeletonFreshCount
  calc
    _=∑i : Fin N,∑k : Fin (h i+1),u ⟨i,k⟩ := by
      apply Finset.sum_congr rfl
      intro i _
      exact MarkedWordGaps.hitShapeGapEquiv_symm_fresh_sum (h i) (fun k=>u ⟨i,k⟩)
    _=_:=(Fintype.sum_sigma _).symm

theorem markedGapCoordinate_card (h : Fin N→ℕ) :
    Fintype.card (MarkedGapCoordinate h)=N+∑i : Fin N,h i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

noncomputable def markedGapSource (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (z : MarkedGapCoordinate h) : I := T.val.source z.1

noncomputable def markedGapTarget (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (z : MarkedGapCoordinate h) : I := T.val.target z.1

noncomputable def markedHitCopyBase (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) (b : I) : ℕ :=
  incidentMode T.val.source T.val.target T.val.length b (fun i=>h i.val)

omit [Fintype F] in
theorem markedHitCopyBase_eq_full_sum (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) (b : I) :
    markedHitCopyBase T h b=T.val.length b+
      ∑i : Fin N,incidentMultiplicity T.val.source T.val.target b i*h i := by
  exact incidentMode_eq_full_sum T.val.source T.val.target T.val.length b h

omit [Fintype F] in
theorem markedHitCopyBase_sum (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) :
    (∑b : I,markedHitCopyBase T h b)=(∑b : I,T.val.length b)+2*(∑i : Fin N,h i) := by
  exact sum_incident_modes T.val.source T.val.target T.val.length h

noncomputable def gapLengthProfile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) (b : I) : ℕ :=
  incidentMode (markedGapSource T h) (markedGapTarget T h) (markedHitCopyBase T h) b
    (fun z=>u z.val)

omit [Fintype F] in
private theorem skeletonProfile_full_incidence (s : MarkedGapSkeleton r α N) (b : I) :
    markedGapSkeletonProfile s b=s.1.val.length b+
      ∑i : Fin N,incidentMultiplicity s.1.val.source s.1.val.target b i*
        MarkedWordGaps.orientationLetterCount (s.2 i) := by
  unfold markedGapSkeletonProfile
  apply congrArg (fun n : ℕ=>s.1.val.length b+n)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : s.1.val.source i=b <;> by_cases ht : s.1.val.target i=b <;>
    simp only [incidentMultiplicity,hs,ht,ite_true,ite_false]

omit [Fintype F] in
private theorem gapMultiplicity (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (b : I) (z : MarkedGapCoordinate h) :
    incidentMultiplicity (markedGapSource T h) (markedGapTarget T h) b z=
      incidentMultiplicity T.val.source T.val.target b z.1 := by
  unfold incidentMultiplicity markedGapSource markedGapTarget
  by_cases hs : T.val.source z.1=b <;> by_cases ht : T.val.target z.1=b <;>
    simp only [hs,ht,ite_true,ite_false]

omit [Fintype F] in
/-- The literal original copy profile is exactly the shared gap-index
incident mode. In particular a returning coordinate has multiplicity2. -/
theorem gapLengthSkeleton_profile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) (b : I) :
    markedGapSkeletonProfile (gapLengthSkeleton T h u) b=gapLengthProfile T h u b := by
  have hshape (i : Fin N) :
      MarkedWordGaps.orientationLetterCount ((gapLengthSkeleton T h u).2 i)=
        h i+∑k : Fin (h i+1),u ⟨i,k⟩ :=
    MarkedWordGaps.hitShapeGapEquiv_symm_letter_sum (h i) (fun k=>u ⟨i,k⟩)
  have hsigma :
      (∑z : MarkedGapCoordinate h,
        incidentMultiplicity (markedGapSource T h) (markedGapTarget T h) b z*u z)=
      ∑i : Fin N,incidentMultiplicity T.val.source T.val.target b i*
        (∑k : Fin (h i+1),u ⟨i,k⟩) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [gapMultiplicity]
  rw [skeletonProfile_full_incidence]
  change T.val.length b+∑i : Fin N,incidentMultiplicity T.val.source T.val.target b i*
      MarkedWordGaps.orientationLetterCount ((gapLengthSkeleton T h u).2 i)=_
  simp_rw [hshape]
  rw [gapLengthProfile,incidentMode_eq_full_sum,hsigma,markedHitCopyBase_eq_full_sum]
  simp only [Nat.mul_add,Finset.sum_add_distrib]
  omega

omit [Fintype F] in
theorem gapLengthSkeleton_profile_fun (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) :
    markedGapSkeletonProfile (gapLengthSkeleton T h u)=gapLengthProfile T h u :=
  funext (gapLengthSkeleton_profile T h u)

omit [Fintype F] in
theorem gapLengthProfile_sum (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (u : MarkedGapCoordinate h→ℕ) :
    (∑b : I,gapLengthProfile T h u b)=
      (∑b : I,T.val.length b)+2*(∑i : Fin N,h i)+2*(∑z : MarkedGapCoordinate h,u z) := by
  unfold gapLengthProfile
  rw [sum_incident_modes,markedHitCopyBase_sum]

/-- Restricting the real profile gives a complete fiber equivalence;
there is no supplied coordinate-bound or independence hypothesis. -/
noncomputable def fixedTerminalHitGapEquiv_fullProfile
    (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) (L : I→ℕ) :
    {s : FixedTerminalHitSkeleton T h // markedGapSkeletonProfile s.val=L} ≃
      {u : MarkedGapCoordinate h→ℕ // gapLengthProfile T h u=L} :=
  (fixedTerminalHitGapEquiv T h).subtypeEquiv (fun s=>by
    have hs : gapLengthSkeleton T h (fixedTerminalHitGapEquiv T h s)=s.val :=
      congrArg Subtype.val ((fixedTerminalHitGapEquiv T h).symm_apply_apply s)
    have hp : gapLengthProfile T h (fixedTerminalHitGapEquiv T h s)=
        markedGapSkeletonProfile s.val :=
      (gapLengthSkeleton_profile_fun T h _).symm.trans (congrArg markedGapSkeletonProfile hs)
    rw [hp])

private theorem coordinate_le_mode {E V : Type*} [Fintype E] [Fintype V]
    (src tgt : E→ V) (base : V→ℕ) (u : E→ℕ) (b : V) (e : E)
    (he : src e=b ∨ tgt e=b) :
    u e ≤ incidentMode src tgt base b (fun z=>u z.val) := by
  let z : incidentCoordinates src tgt b := ⟨e,by simp [incidentCoordinates,he]⟩
  have hp : 1 ≤ incidentMultiplicity src tgt b e := incidentMultiplicity_pos src tgt b z
  have hm : u e ≤ incidentMultiplicity src tgt b e*u e := by
    simpa only [one_mul] using Nat.mul_le_mul_right (u e) hp
  have hs : incidentMultiplicity src tgt b e*u e ≤ 
      ∑e' : E,incidentMultiplicity src tgt b e'*u e' :=
    Finset.single_le_sum (f:=fun e' : E=>incidentMultiplicity src tgt b e'*u e')
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ e)
  rw [incidentMode_eq_full_sum]
  omega

omit [Fintype F] in
theorem gapLength_le_source_of_profile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (L : I→ℕ) (u : MarkedGapCoordinate h→ℕ) (hu : gapLengthProfile T h u=L)
    (z : MarkedGapCoordinate h) : u z ≤ L (markedGapSource T h z) := by
  have hb:=congrFun hu (markedGapSource T h z)
  exact (coordinate_le_mode (markedGapSource T h) (markedGapTarget T h)
    (markedHitCopyBase T h) u _ z (Or.inl rfl)).trans_eq hb

omit [Fintype F] in
theorem gapLength_le_target_of_profile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (L : I→ℕ) (u : MarkedGapCoordinate h→ℕ) (hu : gapLengthProfile T h u=L)
    (z : MarkedGapCoordinate h) : u z ≤ L (markedGapTarget T h z) := by
  have hb:=congrFun hu (markedGapTarget T h z)
  exact (coordinate_le_mode (markedGapSource T h) (markedGapTarget T h)
    (markedHitCopyBase T h) u _ z (Or.inr rfl)).trans_eq hb

omit [Fintype F] in
theorem gapLength_twice_le_of_loop_profile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (L : I→ℕ) (u : MarkedGapCoordinate h→ℕ) (hu : gapLengthProfile T h u=L)
    (z : MarkedGapCoordinate h) (hz : markedGapSource T h z=markedGapTarget T h z) :
    2*u z ≤ L (markedGapSource T h z) := by
  have hm : incidentMultiplicity (markedGapSource T h) (markedGapTarget T h)
      (markedGapSource T h z) z=2 := by simp [incidentMultiplicity,hz]
  have hs : incidentMultiplicity (markedGapSource T h) (markedGapTarget T h)
      (markedGapSource T h z) z*u z ≤ 
      ∑z' : MarkedGapCoordinate h,incidentMultiplicity (markedGapSource T h)
        (markedGapTarget T h) (markedGapSource T h z) z'*u z' :=
    Finset.single_le_sum (f:=fun z' : MarkedGapCoordinate h=>
      incidentMultiplicity (markedGapSource T h) (markedGapTarget T h)
        (markedGapSource T h z) z'*u z')
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ z)
  have hb:=congrFun hu (markedGapSource T h z)
  change incidentMode _ _ _ _ _=_ at hb
  rw [incidentMode_eq_full_sum] at hb
  rw [hm] at hs
  omega

omit [Fintype F] in
theorem gapLengths_total_le_of_profile (T : MarkedGapTerminal r α N) (h : Fin N→ℕ)
    (L : I→ℕ) (u : MarkedGapCoordinate h→ℕ) (hu : gapLengthProfile T h u=L) :
    2*(∑z : MarkedGapCoordinate h,u z) ≤ ∑b : I,L b := by
  have hs:=gapLengthProfile_sum T h u
  have he : (∑b : I,gapLengthProfile T h u b)=∑b : I,L b :=
    Finset.sum_congr rfl (fun b _=>congrFun hu b)
  omega

noncomputable def boundedGapTuple (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) (L : I→ℕ)
    (u : {u : MarkedGapCoordinate h→ℕ // gapLengthProfile T h u=L}) :
    ∀z : MarkedGapCoordinate h,Fin (L (markedGapSource T h z)+1) :=
  fun z=>⟨u.val z,Nat.lt_succ_of_le (gapLength_le_source_of_profile T h L u.val u.property z)⟩

omit [Fintype F] in
theorem boundedGapTuple_injective (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) (L : I→ℕ) :
    Function.Injective (boundedGapTuple T h L) := by
  intro u v huv
  apply Subtype.ext
  funext z
  exact congrArg Fin.val (congrFun huv z)

/-- Actual endpoint bounds give a finite full-profile gap fiber. -/
instance markedGapLengthProfile_finite (T : MarkedGapTerminal r α N) (h : Fin N→ℕ) (L : I→ℕ) :
    Finite {u : MarkedGapCoordinate h→ℕ // gapLengthProfile T h u=L} :=
  Finite.of_injective (boundedGapTuple T h L) (boundedGapTuple_injective T h L)

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_skeleton_profile_box` -/

section

/-! Complete finite profile-box reindexing of the actual orientation-free
marked skeleton family. The original source and response boxes are joined
before any absolute value or removal of a signed profile selector. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

private theorem profileBox_sum_eq_transport {X Y A : Type*} [AddCommMonoid A]
    {FX GX : Fintype X} {FY GY : Fintype Y} (f : X→ A) (g : Y→ A)
    (h : (∑x∈@Finset.univ X FX,f x)=∑y∈@Finset.univ Y FY,g y) :
    (∑x∈@Finset.univ X GX,f x)=∑y∈@Finset.univ Y GY,g y := by
  have hx : FX=GX:=Subsingleton.elim _ _
  have hy : FY=GY:=Subsingleton.elim _ _
  cases hx
  cases hy
  exact h

private def natLeFinEquiv (M : ℕ) : {n : ℕ // n≤ M} ≃ Fin (M+1) where
  toFun n := ⟨n.val,Nat.lt_succ_of_le n.property⟩
  invFun n := ⟨n.val,Nat.le_of_lt_succ n.isLt⟩
  left_inv _n := rfl
  right_inv _n := rfl

private def boundedProfileEquiv (M : ℕ) :
    {L : I→ℕ // ∀b,L b≤ M} ≃ (I→ Fin (M+1)) :=
  Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight (fun _=>natLeFinEquiv M))

abbrev BoundedMarkedGapSkeleton
    (r : F→ℕ) (α : F→ Attachment R I) (N M : ℕ) :=
  {s : MarkedGapSkeleton r α N // ∀b,markedGapSkeletonProfile s b≤ M}

/-- Every skeleton in the true bounded joint profile appears exactly
once in its original profile fiber, with its full terminal and hit data. -/
noncomputable def markedGapSkeletonProfileBoxEquiv (M : ℕ) :
    (ΣL : I→ Fin (M+1),
      {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=(fun b=>(L b).val)}) ≃
        BoundedMarkedGapSkeleton r α N M :=
  (Equiv.sigmaCongr (boundedProfileEquiv (I:=I) M) (fun _=>Equiv.refl _)).symm.trans
    (Equiv.sigmaSubtypeFiberEquivSubtype markedGapSkeletonProfile
      (p:=fun s=>∀b,markedGapSkeletonProfile s b≤ M)
      (q:=fun L=>∀b,L b≤ M) (fun _=>Iff.rfl))

omit [Fintype F] in
@[simp] theorem markedGapSkeletonProfileBoxEquiv_val (M : ℕ)
    (L : I→ Fin (M+1))
    (s : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=(fun b=>(L b).val)}) :
    (markedGapSkeletonProfileBoxEquiv M ⟨L,s⟩).val=s.val := rfl

instance boundedMarkedGapSkeleton_finite (M : ℕ) :
    Finite (BoundedMarkedGapSkeleton r α N M) :=
  Finite.of_injective (markedGapSkeletonProfileBoxEquiv M).symm
    (markedGapSkeletonProfileBoxEquiv M).symm.injective

noncomputable local instance unique_multi_walk_marked_skeleton_box_1 (M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton r α N M) := Fintype.ofFinite _
noncomputable local instance unique_multi_walk_marked_skeleton_box_2 (L : I→ℕ) :
    Fintype {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=L} := Fintype.ofFinite _

/-- Complete signed summation over every original joint profile. There
is no independence or positivity premise on the numerical summand. -/
theorem sum_profileBox_markedGapSkeleton {A : Type*} [AddCommMonoid A]
    (M : ℕ) (f : MarkedGapSkeleton r α N→ A) :
    (∑L : I→ Fin (M+1),
      ∑s : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=(fun b=>(L b).val)},f s.val)=
        ∑s : BoundedMarkedGapSkeleton r α N M,f s.val := by
  let D:=ΣL : I→ Fin (M+1),
    {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=(fun b=>(L b).val)}
  have hv (z : D) : (markedGapSkeletonProfileBoxEquiv M z).val=z.2.val := by
    rcases z with ⟨L,s⟩
    rfl
  calc
    _=∑z : D,f z.2.val := (Fintype.sum_sigma (fun z : D=>f z.2.val)).symm
    _=_:=by
      have he := (markedGapSkeletonProfileBoxEquiv (r:=r) (α:=α) (N:=N) M).sum_comp
        (fun s=>f s.val)
      simpa only [hv] using he

/-- Splitting the joint box back into source and response profiles is a
literal full finite reindex; both sides keep the same actual skeleton. -/
theorem sum_twoProfileBox_markedGapSkeleton {J : Type} [Fintype J]
    {r : F→ℕ} {α : F→ Attachment R (J⊕J)}
    {A : Type*} [AddCommMonoid A] (M : ℕ)
    (f : MarkedGapSkeleton r α N→ A) :
    (∑p : J→ Fin (M+1),∑q : J→ Fin (M+1),
      ∑s : {s : MarkedGapSkeleton r α N //
        markedGapSkeletonProfile s=Sum.elim (fun j=>(p j).val) (fun j=>(q j).val)},f s.val)=
      ∑s : BoundedMarkedGapSkeleton r α N M,f s.val := by
  let e := Equiv.sumArrowEquivProdArrow J J (Fin (M+1))
  calc
    _=∑z : (J→ Fin (M+1))×(J→ Fin (M+1)),
        ∑s : {s : MarkedGapSkeleton r α N //
          markedGapSkeletonProfile s=Sum.elim (fun j=>(z.1 j).val) (fun j=>(z.2 j).val)},f s.val :=
      (Fintype.sum_prod_type _).symm
    _=∑L : J⊕J→ Fin (M+1),
        ∑s : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=(fun b=>(L b).val)},f s.val := by
      let g := fun z : (J→ Fin (M+1))×(J→ Fin (M+1))=>
        ∑s : {s : MarkedGapSkeleton r α N //
          markedGapSkeletonProfile s=Sum.elim (fun j=>(z.1 j).val) (fun j=>(z.2 j).val)},f s.val
      calc
        _=∑L : J⊕J→ Fin (M+1),g (e L) := (e.sum_comp g).symm
        _=_:=by
          apply Finset.sum_congr rfl
          intro L _
          have hL : Sum.elim (fun j=>((e L).1 j).val) (fun j=>((e L).2 j).val)=
              (fun b=>(L b).val) := by
            funext b
            cases b <;> rfl
          dsimp only [g]
          rw [hL]
    _=_:=by
      have ht := sum_profileBox_markedGapSkeleton M f
      exact profileBox_sum_eq_transport _ _ ht


end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_skeleton_run_bound` -/

section

/-! Genuine run-index bounds and zero extension for the complete actual
bounded-profile skeleton family. The original profile-dependent index
range is changed only across fibers proved empty by the original labels. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I}

omit [Fintype F] in
theorem markedSkeleton_terminal_length_le_profile {N : ℕ}
    (s : MarkedGapSkeleton r α N) (b : I) :
    s.1.val.length b ≤ markedGapSkeletonProfile s b := by
  unfold markedGapSkeletonProfile
  omega

omit [Fintype F] in
/-- The actual run labels have two primary cells per run. The terminal
cells and all marked/unmarked gaps remain in the same total profile. -/
theorem markedSkeleton_twice_index_le_profile {N : ℕ}
    (s : MarkedGapSkeleton r α N) : 2*N ≤ ∑b : I,markedGapSkeletonProfile s b := by
  have hn:=cleanRunLabels_count r α s.1.val.length s.1.val.raw s.1.val.labels
  have hc:=twice_cleanRunCount_le_original_length r α s.1.val.length s.1.val.raw
  rw [←hn] at hc
  exact hc.trans (Finset.sum_le_sum (fun b _=>markedSkeleton_terminal_length_le_profile s b))

theorem finiteProfile_sum_le_cap (M : ℕ) (L : I→ Fin (M+1)) :
    (∑b : I,(L b).val) ≤ Fintype.card I*M := by
  calc
    _ ≤ ∑_b : I,M:=Finset.sum_le_sum (fun b _=>Nat.le_of_lt_succ (L b).isLt)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

omit [Fintype F] in
theorem boundedMarkedSkeleton_twice_index_le_cap {N M : ℕ}
    (s : BoundedMarkedGapSkeleton r α N M) : 2*N ≤ Fintype.card I*M := by
  have hc:=markedSkeleton_twice_index_le_profile s.val
  have hb : (∑b : I,markedGapSkeletonProfile s.val b) ≤ Fintype.card I*M := by
    calc
      _ ≤ ∑_b : I,M:=Finset.sum_le_sum (fun b _=>s.property b)
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  exact hc.trans hb

omit [Fintype F] in
/-- The zero extension is justified by an impossible original labeled
fiber, rather than a positivity argument on its signed numerical kernel. -/
theorem fixedProfileSkeleton_isEmpty_of_large_index {N : ℕ} (L : I→ℕ)
    (hN : (∑b : I,L b)< N) :
    IsEmpty {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=L} := by
  refine ⟨?_⟩
  intro s
  have hn:=markedSkeleton_twice_index_le_profile s.val
  rw [s.property] at hn
  omega

noncomputable local instance unique_skeleton_run_bound_1 (N : ℕ) (L : I→ℕ) :
    Fintype {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=L} := Fintype.ofFinite _
noncomputable local instance unique_skeleton_run_bound_2 (N M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton r α N M) := Fintype.ofFinite _

/-- An arbitrary signed function permits the genuine common run range;
no selector or nonempty original fiber is removed. -/
theorem sum_fixedProfile_runIndex_extend {A : Type*} [AddCommMonoid A]
    (L : I→ℕ) (cap : ℕ) (hcap : (∑b : I,L b) ≤ cap)
    (f : (n : ℕ)→ MarkedGapSkeleton r α n→ A) :
    (∑n : Fin ((∑b : I,L b)+1),
      ∑s : {s : MarkedGapSkeleton r α n.val // markedGapSkeletonProfile s=L},f n.val s.val)=
    ∑n : Fin (cap+1),
      ∑s : {s : MarkedGapSkeleton r α n.val // markedGapSkeletonProfile s=L},f n.val s.val := by
  let g : ℕ→ A:=fun n=>
    ∑s : {s : MarkedGapSkeleton r α n // markedGapSkeletonProfile s=L},f n s.val
  have hz (n : ℕ) (hn : (∑b : I,L b)< n) : g n=0 := by
    let:=fixedProfileSkeleton_isEmpty_of_large_index (r:=r) (α:=α) L hn
    simp [g]
  change (∑n : Fin ((∑b : I,L b)+1),g n.val)=∑n : Fin (cap+1),g n.val
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hcap))
  intro n _ hn
  exact hz n (by
    have h : ¬n<(∑b : I,L b)+1 := fun hlt=>hn (Finset.mem_range.mpr hlt)
    omega)

/-- Every original finite profile and its original run range occur once
in one complete actual bounded family. This is a signed identity with
all source and response dependence retained inside the summand. -/
theorem sum_profileBox_complete_run_family {A : Type*} [AddCommMonoid A]
    (M : ℕ) (f : (n : ℕ)→ MarkedGapSkeleton r α n→ A) :
    (∑L : I→ Fin (M+1),∑n : Fin ((∑b : I,(L b).val)+1),
      ∑s : {s : MarkedGapSkeleton r α n.val //
        markedGapSkeletonProfile s=(fun b=>(L b).val)},f n.val s.val)=
    ∑n : Fin (Fintype.card I*M+1),
      ∑s : BoundedMarkedGapSkeleton r α n.val M,f n.val s.val := by
  calc
    _=∑L : I→ Fin (M+1),∑n : Fin (Fintype.card I*M+1),
      ∑s : {s : MarkedGapSkeleton r α n.val //
        markedGapSkeletonProfile s=(fun b=>(L b).val)},f n.val s.val := by
      apply Finset.sum_congr rfl
      intro L _
      exact sum_fixedProfile_runIndex_extend (fun b=>(L b).val) _ (finiteProfile_sum_le_cap M L) f
    _=∑n : Fin (Fintype.card I*M+1),∑L : I→ Fin (M+1),
      ∑s : {s : MarkedGapSkeleton r α n.val //
        markedGapSkeletonProfile s=(fun b=>(L b).val)},f n.val s.val := Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro n _
      exact sum_profileBox_markedGapSkeleton M (f n.val)

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end
