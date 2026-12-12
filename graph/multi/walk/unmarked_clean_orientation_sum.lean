import graph.multi.walk.clean.full_signed_family
import graph.multi.walk.clean.marked

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState.UnmarkedOrientation
open InitialWrapHermite
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F  →  ℕ} {α : F  →  Attachment R I} {N : ℕ}
local notation "Code" => CleanStreamCode r α N
local notation "Gap" => MarkedCleanGapCode r α N
local notation "Skeleton" => MarkedGapSkeleton r α N
local notation "Terminal" => MarkedGapTerminal r α N

abbrev ZeroGapCode (r : F  →  ℕ) (α : F  →  Attachment R I) (N : ℕ) :=
  {g : MarkedCleanGapCode r α N // markedSkeletonHitProfile (eraseMarkedGapCode g)=0}
abbrev ProfileZeroSkeleton (r : F  →  ℕ) (α : F  →  Attachment R I) (N : ℕ) (l : I  →  ℕ) :=
  {s : {s : MarkedGapSkeleton r α N // markedGapSkeletonProfile s=l} // markedSkeletonHitProfile s.val=0}

noncomputable def codeZeroGapEquiv : Code ≃ ZeroGapCode r α N where
  toFun c := ⟨(c.1,fun i => ((c.2 i).reverse,[])),by funext i;rfl⟩
  invFun c := (c.val.1,fun i => (c.val.2 i).1.reverse)
  left_inv c := by
    change (c.1,fun i=>((c.2 i).reverse).reverse)=c
    apply Prod.ext
    · rfl
    · funext i
      exact List.reverse_reverse _
  right_inv c := by
    apply Subtype.ext
    change (c.val.1,fun i=>(((c.val.2 i).1.reverse).reverse,[]))=c.val
    apply Prod.ext
    · rfl
    · funext i
      apply Prod.ext
      · exact List.reverse_reverse _
      · have hi := congrFun c.property i
        have hz : (c.val.2 i).2.length=0 := by
          simpa only [markedSkeletonHitProfile,eraseMarkedGapCode,literalGapShape,
            List.length_map,Pi.zero_apply] using hi
        exact (List.length_eq_zero_iff.mp hz).symm

omit [Fintype F] in
theorem codeZeroGapEquiv_profile (c : Code) :
    markedGapProfile (codeZeroGapEquiv c).val=cleanStreamProfile c := by
  funext b
  change markedGapProfile (c.1,fun i=>((c.2 i).reverse,[])) b=cleanStreamProfile c b
  unfold markedGapProfile cleanStreamProfile
  simp only [MarkedWordGaps.unmarkedLength,List.map_nil,List.sum_nil,List.length_nil,
    List.length_reverse,Nat.zero_add,Nat.add_zero]

private def zeroGapProfileRegroup (l : I  →  ℕ) :
    {g : ZeroGapCode r α N // markedGapProfile g.val=l} ≃
      {g : {g : Gap // markedGapProfile g=l} // markedSkeletonHitProfile (eraseMarkedGapCode g.val)=0} where
  toFun g := ⟨⟨g.val.val,g.property⟩,g.val.property⟩
  invFun g := ⟨⟨g.val.val,g.property⟩,g.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def fixedProfileZeroGapEquiv (l : I  →  ℕ) :
    {c : Code // cleanStreamProfile c=l} ≃
      {g : {g : Gap // markedGapProfile g=l} // markedSkeletonHitProfile (eraseMarkedGapCode g.val)=0} :=
  ((codeZeroGapEquiv (r:=r) (α:=α) (N:=N)).subtypeEquiv
    (fun c => by rw [codeZeroGapEquiv_profile])).trans (zeroGapProfileRegroup l)

private def skeletonOrientationsRegroup (l : I  →  ℕ) :
    {z : (Σs : {s : Skeleton // markedGapSkeletonProfile s=l},SkeletonOrientations s.val) //
      markedSkeletonHitProfile z.1.val=0} ≃
      Σs : ProfileZeroSkeleton r α N l,SkeletonOrientations s.val.val where
  toFun z := ⟨⟨z.val.1,z.property⟩,z.val.2⟩
  invFun z := ⟨⟨z.1.val,z.2⟩,z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Complete fixed-profile orientation fiber of the original codec. -/
noncomputable def profileOrientationEquiv (l : I  →  ℕ) :
    {c : Code // cleanStreamProfile c=l} ≃
      Σs : ProfileZeroSkeleton r α N l,SkeletonOrientations s.val.val :=
  (fixedProfileZeroGapEquiv l).trans
    (((markedGapSkeletonEquiv_fixedProfile (r:=r) (α:=α) (N:=N) l).subtypeEquiv
      (fun g => by
        have he := (markedGapSkeletonEquiv_fixedProfile (r:=r) (α:=α) (N:=N) l).symm_apply_apply g
        have her := markedGapSkeletonEquiv_fixedProfile_symm_erase l
          ((markedGapSkeletonEquiv_fixedProfile l g).1)
          ((markedGapSkeletonEquiv_fixedProfile l g).2)
        rw [he] at her
        exact (congrArg (fun f : Fin N  →  ℕ => f=0)
          (congrArg markedSkeletonHitProfile her)).to_iff)).trans (skeletonOrientationsRegroup l))

omit [Fintype F] in
theorem profileOrientationEquiv_symm_terminal (l : I  →  ℕ)
    (s : ProfileZeroSkeleton r α N l) (v : SkeletonOrientations s.val.val) :
    ((profileOrientationEquiv l).symm ⟨s,v⟩).val.1=s.val.val.1 := rfl

omit [Fintype F] in
theorem profileOrientationEquiv_symm_length (l : I  →  ℕ)
    (s : ProfileZeroSkeleton r α N l) (v : SkeletonOrientations s.val.val) (i : Fin N) :
    (((profileOrientationEquiv l).symm ⟨s,v⟩).val.2 i).length=(s.val.val.2 i).1 := by
  change ((v i).val.1.reverse).length=_
  rw [List.length_reverse]
  exact (v i).property.1

omit [Fintype F] in
private theorem zeroSkeleton_trailing (l : I  →  ℕ) (s : ProfileZeroSkeleton r α N l) (i : Fin N) :
    (s.val.val.2 i).2=[] := by
  have hi := congrFun s.property i
  change (s.val.val.2 i).2.length=0 at hi
  exact List.length_eq_zero_iff.mp hi

omit [Fintype F] in
private theorem orientation_freshCount (l : I  →  ℕ) (s : ProfileZeroSkeleton r α N l)
    (v : SkeletonOrientations s.val.val) :
    (∑i : Fin N,(((profileOrientationEquiv l).symm ⟨s,v⟩).val.2 i).length)=
      markedSkeletonFreshCount s.val.val := by
  unfold markedSkeletonFreshCount
  apply Finset.sum_congr rfl
  intro i _
  rw [profileOrientationEquiv_symm_length,zeroSkeleton_trailing]
  simp only [List.sum_nil,Nat.add_zero]

noncomputable local instance orientation79CodeFintype (l : I  →  ℕ) :
    Fintype {c : Code // cleanStreamProfile c=l} := Fintype.ofFinite _
noncomputable local instance orientation79SkeletonFintype (l : I  →  ℕ) :
    Fintype {s : Skeleton // markedGapSkeletonProfile s=l} := Fintype.ofFinite _

/-- The fixed terminal value may contain the WHOLE signed proper source
palette. It is unchanged throughout the complete actual orientation fiber. -/
theorem sum_profile_terminal_weight (l : I  →  ℕ) (B : Terminal  →  ℝ) (μ : ℝ) :
    (∑c : {c : Code // cleanStreamProfile c=l},B c.val.1*μ^(∑i : Fin N,(c.val.2 i).length))=
      ∑s : ProfileZeroSkeleton r α N l,B s.val.val.1*(2*μ)^markedSkeletonFreshCount s.val.val := by
  calc
    _=∑z : (Σs : ProfileZeroSkeleton r α N l,SkeletonOrientations s.val.val),
      B ((profileOrientationEquiv l).symm z).val.1*
        μ^(∑i : Fin N,(((profileOrientationEquiv l).symm z).val.2 i).length) := by
      simpa only [Equiv.symm_apply_apply] using
        (profileOrientationEquiv l).sum_comp (fun z =>
          B ((profileOrientationEquiv l).symm z).val.1*
            μ^(∑i : Fin N,(((profileOrientationEquiv l).symm z).val.2 i).length))
    _=∑s : ProfileZeroSkeleton r α N l,∑_v : SkeletonOrientations s.val.val,
      B s.val.val.1*μ^markedSkeletonFreshCount s.val.val := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro v _
      rw [profileOrientationEquiv_symm_terminal,orientation_freshCount]
    _=_ := by
      apply Finset.sum_congr rfl
      intro s _
      have hh : markedSkeletonHitCount s.val.val=0 := by
        unfold markedSkeletonHitCount
        rw [s.property]
        simp
      rw [Finset.sum_const,Finset.card_univ,skeletonOrientations_card,hh,
        Nat.zero_add,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      ring

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState.UnmarkedOrientation
