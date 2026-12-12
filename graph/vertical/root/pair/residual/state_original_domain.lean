import graph.vertical.root.pair.joint_free_euler
import graph.vertical.root.pair.actual.independent_gap
import graph.vertical.root.pair.maximal.forest_circle_quotient
import graph.vertical.root.pair.no_leading_unit_invariant
import graph.multi.walk.clean.full_signed_family
import graph.vertical.root.pair.fixed.source

/-!
# State original domain

This module collects the following parts, each in its own section:

- `collision_sum`: Exact complete source-collision expansion of the actual residual family. NoLeading and free-row selectors depend on the original raw word. Every original source injection is expanded by the full signe
- `clean_stream_equiv`: The complete genuine clean-stream equivalence restricts to the exact original structural AND no-leading residual domain. Every actual external stream remains present; no source numerical independence 
- `signed_stream_family`: The COMPLETE actual structural/no-leading signed raw family is a zero-unit residual terminal and all oriented streams, with the SAME joint original length fiber. Numerical source/collision kernels rem
- `state_original_domain`: On the SAME original coupled numerical labels, the external intrinsic residual predicate is exactly original NoLeading plus the genuine original free-singleton flags. Structural properness and source/
-/

/-! ## `collision_sum` -/

section

/-! Exact complete source-collision expansion of the actual residual
family. NoLeading and free-row selectors depend on the original raw word.
Every original source injection is expanded by the full signed collision
sum; contracted labels are not required to recover those injections.
The kernel theorem retains arbitrary signed functions of both original
class-label maps. No termwise absolute-value estimate is asserted. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite ProtectedFreeEar FreeLinearInterval SingletonStrip ActualIndependentGap
variable {B : Type} [Fintype B]

noncomputable local instance residualCollisionRawFintype
    (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) :
    Fintype (RawPairing τ κ l):=Fintype.ofFinite _
noncomputable local instance residualCollisionNoLeadingFintype
    (τ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) (d m : ℕ) (l : B→ℕ) :
    Fintype (NoLeadingWords τ κ next d m l):=Fintype.ofFinite _

/-- A raw selector, with no chosen numerical witness. On every occupied
original fiber it is equivalent to its actual NoLeading predicate. -/
def RawNoLeading (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) : Prop:=
  ∀d m : ℕ,∀X : SameRawNumericLabels τ κ l next P d m,
    NoLeadingWord τ κ next (⟨P,X⟩ : Word τ κ next d m l)

def RawNoFree (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (R : Finset B) (P : RawPairing τ κ l) : Prop:=
  ∀b∈R,∀q : Fin (l b),¬GeneratedFreeSingleton τ κ l P b q

omit [Fintype B] in
theorem rawNoLeading_iff (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) {d m : ℕ}
    (X : SameRawNumericLabels τ κ l next P d m) :
    RawNoLeading τ κ l next P↔NoLeadingWord τ κ next (⟨P,X⟩ : Word τ κ next d m l):=by
  constructor
  · intro h
    exact h d m X
  · intro h d' m' Y I hI
    exact h I ((leadingAt_numeric_independent τ κ next P Y X I).mp hI)

omit [Fintype B] in
theorem rawNoFree_iff (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) {d m : ℕ}
    (X : SameRawNumericLabels τ κ l next P d m) (R : Finset B) :
    RawNoFree τ κ l R P↔NoFreeOn τ κ next R (⟨P,X⟩ : Word τ κ next d m l):=Iff.rfl

noncomputable def rawResidualIndicator (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (R : Finset B) (P : RawPairing τ κ l) : ℝ:=
  if RawNoLeading τ κ l next P∧RawNoFree τ κ l R P then 1 else 0

omit [Fintype B] in
theorem rawResidualIndicator_eq_word (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ κ l) {d m : ℕ}
    (X : SameRawNumericLabels τ κ l next P d m) (R : Finset B) :
    rawResidualIndicator τ κ l next R P=
      if NoLeadingWord τ κ next (⟨P,X⟩ : Word τ κ next d m l)
      then noFreeIndicator τ κ next R (⟨P,X⟩ : Word τ κ next d m l) else 0:=by
  unfold rawResidualIndicator
  rw [rawNoLeading_iff τ κ l next P X,rawNoFree_iff τ κ l next P X R]
  by_cases hn : NoLeadingWord τ κ next (⟨P,X⟩ : Word τ κ next d m l) <;>
    by_cases hf : NoFreeOn τ κ next R (⟨P,X⟩ : Word τ κ next d m l) <;>
      simp only [hn,hf,noFreeIndicator,and_self,and_false,false_and,ite_true,ite_false]

/-- The actual numerical residual sum regrouped at the SAME original raw
minimum, for an arbitrary signed kernel on both class-label maps. -/
theorem residual_kernel_sum_eq_filtered_generated
    (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) (next : B→ B) (d m : ℕ) (R : Finset B)
    (F : ∀P : RawPairing τ κ l,RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑X : NoLeadingWords τ κ next d m l,
      noFreeIndicator τ κ next R X.val*
        F X.val.1 X.val.2.rowClassLabels X.val.2.circleClassLabels)=
      ∑P : RawPairing τ κ l,∑Y : GeneratedClassLabels τ κ l next P d m,
        rawResidualIndicator τ κ l next R P*F P Y.row Y.circle:=by
  classical
  let f (X : Word τ κ next d m l):=
    noFreeIndicator τ κ next R X*F X.1 X.2.rowClassLabels X.2.circleClassLabels
  calc
    _=∑X : Word τ κ next d m l,if NoLeadingWord τ κ next X then f X else 0:=by
      symm
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype
        (Finset.univ.filter (NoLeadingWord τ κ next)) (fun X=>by simp) f
    _=∑X : Word τ κ next d m l,
        rawResidualIndicator τ κ l next R X.1*
          F X.1 X.2.rowClassLabels X.2.circleClassLabels:=by
      apply Finset.sum_congr rfl
      intro X _
      rw [rawResidualIndicator_eq_word τ κ l next X.1 X.2 R]
      by_cases hn : NoLeadingWord τ κ next X <;>
        simp only [f,hn,ite_true,ite_false,zero_mul]
    _=∑P : RawPairing τ κ l,∑X : SameRawNumericLabels τ κ l next P d m,
        rawResidualIndicator τ κ l next R P*F P X.rowClassLabels X.circleClassLabels:=by
      rw [Fintype.sum_sigma]
    _=_:=by
      apply Finset.sum_congr rfl
      intro P _
      exact (sameRawGeneratedLabelEquiv (τ:=τ) (k:=κ) (l:=l) (next:=next) (P:=P)
        (d:=d) (m:=m)).sum_comp
          (fun Y=>rawResidualIndicator τ κ l next R P*F P Y.row Y.circle)

/-- Only the COMPLETE signed collision sum replaces each original
source-injective numerical fiber, including empty-fiber cancellation. -/
theorem filtered_generated_sum_eq_eligible_collision
    (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) (next : B→ B) (d m : ℕ) (R : Finset B)
    (F : ∀P : RawPairing τ κ l,RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑P : RawPairing τ κ l,∑Y : GeneratedClassLabels τ κ l next P d m,
      rawResidualIndicator τ κ l next R P*F P Y.row Y.circle)=
      ∑P : EligibleRaw τ κ l next d m,∑c : RowCodes τ κ l P.val,
        sourceCollisionTerm τ κ l next P.val d m
          (fun f g=>rawResidualIndicator τ κ l next R P.val*F P.val f g) c:=
  original_raw_sum_eq_eligible_collision τ κ l next d m
    (fun P f g=>rawResidualIndicator τ κ l next R P*F P f g)

theorem residual_kernel_sum_eq_eligible_collision
    (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) (next : B→ B) (d m : ℕ) (R : Finset B)
    (F : ∀P : RawPairing τ κ l,RowLabels τ κ l P m→ CircleLabels τ κ l next P d→ℝ) :
    (∑X : NoLeadingWords τ κ next d m l,
      noFreeIndicator τ κ next R X.val*
        F X.val.1 X.val.2.rowClassLabels X.val.2.circleClassLabels)=
      ∑P : EligibleRaw τ κ l next d m,∑c : RowCodes τ κ l P.val,
        sourceCollisionTerm τ κ l next P.val d m
          (fun f g=>rawResidualIndicator τ κ l next R P.val*F P.val f g) c:=by
  rw [residual_kernel_sum_eq_filtered_generated]
  exact filtered_generated_sum_eq_eligible_collision τ κ l next d m R F

/-- Specialization to the genuine residual mass used in the original
Fin3 polynomial-response moment. This is an equality, not a bound for
other signed kernels. -/
theorem noLeadingFreeSignedMass_one_eq_eligible_collision
    (τ : B→ FramedShape) (κ : B→ Fin 3) (l : B→ℕ) (next : B→ B) (d m : ℕ) (R : Finset B) :
    noLeadingFreeSignedMass τ κ next d m R l (fun _=>1)=
      ∑P : EligibleRaw τ κ l next d m,∑c : RowCodes τ κ l P.val,
        sourceCollisionTerm τ κ l next P.val d m
          (fun _ _=>rawResidualIndicator τ κ l next R P.val*
            (d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l)) c:=by
  simpa only [noLeadingFreeSignedMass,one_mul] using
    residual_kernel_sum_eq_eligible_collision τ κ l next d m R
      (fun _ _ _=>(d : ℝ)⁻¹^(2*generatedClassEdgeCount τ l))

end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end

/-! ## `clean_stream_equiv` -/

section

/-! The complete genuine clean-stream equivalence restricts to the exact
original structural AND no-leading residual domain. Every actual external
stream remains present; no source numerical independence is inferred. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
local notation "r₀" => retainedDegree σ κ
local notation "α₀" => retainedAttachment σ
local notation "State" => RawCleanUnitState r₀ α₀ N

 theorem cleanStreamEquiv_residualAdmissible_iff (X : State) :
    ResidualAdmissibleState σ κ next X ↔
      ResidualAdmissibleState σ κ next (cleanStreamEquiv X).1.val := by
  let f : State→ Prop:=ResidualAdmissibleState σ κ next
  have he:=(cleanStripSystem (r:=r₀) (α:=α₀) (N:=N)).encodeEquiv_invariant f
    (fun i π a=>propext (unitEquiv_residualAdmissible_iff σ κ next a.val i π)) X
  change f X=f (cleanStreamEquiv X).1.val at he
  change f X↔f (cleanStreamEquiv X).1.val
  exact ⟨Eq.mp he,Eq.mpr he⟩

private noncomputable def residualCodeProduct :
    {c : ({Y : State // ∀i,Y.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))) //
      ResidualAdmissibleState σ κ next c.1.val}≃
    ({Y : State // (∀i,Y.units i=0) ∧ResidualAdmissibleState σ κ next Y}×
      (Fin N→ List (Equiv.Perm (Fin 2)))) where
  toFun:=fun c=>(⟨c.val.1.val,c.val.1.property,c.property⟩,c.val.2)
  invFun:=fun c=>⟨(⟨c.1.val,c.1.property.1⟩,c.2),c.1.property.2⟩
  left_inv:=by
    intro c
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  right_inv:=by
    intro c
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

noncomputable def residualCleanStreamEquiv :
    {X : State // ResidualAdmissibleState σ κ next X}≃
      ({t : State // (∀i,t.units i=0) ∧ResidualAdmissibleState σ κ next t}×
        (Fin N→ List (Equiv.Perm (Fin 2)))):=
  (Equiv.subtypeEquiv (cleanStreamEquiv (r:=r₀) (α:=α₀) (N:=N))
    (cleanStreamEquiv_residualAdmissible_iff σ κ next)).trans (residualCodeProduct σ κ next)

 theorem residualCleanStreamEquiv_units
    (X : {X : State // ResidualAdmissibleState σ κ next X}) (i : Fin N) :
    X.val.units i=((residualCleanStreamEquiv σ κ next X).2 i).length:=cleanStreamEquiv_units X.val i

 theorem residualCleanStreamEquiv_source
    (X : {X : State // ResidualAdmissibleState σ κ next X}) (i : Fin N) :
    X.val.source i=(residualCleanStreamEquiv σ κ next X).1.val.source i:=cleanStreamEquiv_source X.val i

 theorem residualCleanStreamEquiv_target
    (X : {X : State // ResidualAdmissibleState σ κ next X}) (i : Fin N) :
    X.val.target i=(residualCleanStreamEquiv σ κ next X).1.val.target i:=cleanStreamEquiv_target X.val i
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `signed_stream_family` -/

section

/-! The COMPLETE actual structural/no-leading signed raw family is a
zero-unit residual terminal and all oriented streams, with the SAME
joint original length fiber. Numerical source/collision kernels remain
inside the arbitrary signed summand. No moment estimate is asserted. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
local notation "r₀" => retainedDegree σ κ
local notation "α₀" => retainedAttachment σ

noncomputable def ResidualRawAdmissible (L : B⊕B→ℕ) (P : MultiWalkSource.RawPairing r₀ L) : Prop:=
  StructurallyAdmissibleAt σ κ L next P ∧AllNoLeading r₀ L P

theorem fixedLengthRaw_residualAdmissible_iff {N : ℕ} (L : B⊕B→ℕ)
    (X : {X : RawCleanUnitState r₀ α₀ N // X.length=L}) :
    ResidualRawAdmissible σ κ next L (fixedLengthRaw L X)↔
      ResidualAdmissibleState σ κ next X.val:=by
  rcases X with ⟨⟨k,P,E,hrows⟩,hk⟩
  cases hk
  rfl

theorem decoded_residualAdmissible_iff {N : ℕ} (L : B⊕B→ℕ)
    (c : {c : CleanStreamCode r₀ α₀ N //cleanStreamProfile c=L}) :
    ResidualRawAdmissible σ κ next L
      (fixedLengthRaw L ((cleanStreamEquiv_fixedLength L).symm c))↔
      ResidualAdmissibleState σ κ next c.val.1.val:=by
  have he : cleanStreamEquiv (((cleanStreamEquiv_fixedLength L).symm c).val)=c.val:=
    congrArg Subtype.val ((cleanStreamEquiv_fixedLength L).apply_symm_apply c)
  have h:=cleanStreamEquiv_residualAdmissible_iff σ κ next
    (((cleanStreamEquiv_fixedLength L).symm c).val)
  rw [he] at h
  exact (fixedLengthRaw_residualAdmissible_iff σ κ next L _).trans h

noncomputable local instance (L : B⊕B→ℕ) : Fintype (MultiWalkSource.RawPairing r₀ L):=Fintype.ofFinite _
noncomputable local instance (N : ℕ) (L : B⊕B→ℕ) :
    Fintype {c : CleanStreamCode r₀ α₀ N //cleanStreamProfile c=L}:=Fintype.ofFinite _

/-- All labels, run counts and streams are summed before an analytic
    absolute-value bound; the original numerical kernel is arbitrary. -/
theorem sum_residual_raw_eq_complete_cleanStreams (L : B⊕B→ℕ)
    (f : MultiWalkSource.RawPairing r₀ L→ℝ) :
    (∑P : MultiWalkSource.RawPairing r₀ L,if NoSingletonRows r₀ α₀ L P ∧
      ResidualRawAdmissible σ κ next L P then f P else 0)=
    ∑n : Fin ((∑b,L b)+1),
      (∑c : {c : CleanStreamCode r₀ α₀ n.val //cleanStreamProfile c=L},
        if ResidualAdmissibleState σ κ next c.val.1.val
        then f (fixedLengthRaw L ((cleanStreamEquiv_fixedLength L).symm c)) else 0)/
        ((2^n.val*n.val.factorial : ℕ) : ℝ):=by
  calc
    _=∑P : MultiWalkSource.RawPairing r₀ L,if NoSingletonRows r₀ α₀ L P then
        (if ResidualRawAdmissible σ κ next L P then f P else 0) else 0:=by
      apply Finset.sum_congr rfl
      intro P _
      by_cases hr : NoSingletonRows r₀ α₀ L P <;>
        by_cases hp : ResidualRawAdmissible σ κ next L P <;> simp [hr,hp]
    _=∑n : Fin ((∑b,L b)+1),
        (∑c : {c : CleanStreamCode r₀ α₀ n.val //cleanStreamProfile c=L},
          if ResidualRawAdmissible σ κ next L
            (fixedLengthRaw L ((cleanStreamEquiv_fixedLength L).symm c)) then
            f (fixedLengthRaw L ((cleanStreamEquiv_fixedLength L).symm c)) else 0)/
          ((2^n.val*n.val.factorial : ℕ) : ℝ):=
      sum_raw_rows_eq_complete_cleanStreams L (fun P=>if ResidualRawAdmissible σ κ next L P then f P else 0)
    _=_:=by
      apply Finset.sum_congr rfl
      intro n _
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      rw [decoded_residualAdmissible_iff σ κ next L c]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `state_original_domain` -/

section

/-! On the SAME original coupled numerical labels, the external intrinsic
residual predicate is exactly original NoLeading plus the genuine original
free-singleton flags. Structural properness and source/root row exclusions
are derived; neither is silently weakened by the raw stream codec. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite HorizontalSpaceSupport MultiWalkSource
variable {B : Type} [Fintype B] {d m N : ℕ}

 theorem rawState_residualAdmissible_iff_original
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (hL : X.length=walkLength r l)
    (Y : SameRawNumericLabels (stemFamily σ r) κ l next
      (rawPairingEquiv σ r κ l hσ (rawLengthCast (retainedDegree σ κ) hL X.raw)) d m) :
    ResidualAdmissibleState σ κ next X ↔
      (∀J : FreeInterval.LinearSite l,¬FreeLinearInterval.LeadingAt (stemFamily σ r) κ next
        (rawPairingEquiv σ r κ l hσ (rawLengthCast (retainedDegree σ κ) hL X.raw)) Y J) ∧
      ∀b (q : Fin (l b)),¬GeneratedFreeSingleton (stemFamily σ r) κ l
        (rawPairingEquiv σ r κ l hσ (rawLengthCast (retainedDegree σ κ) hL X.raw)) b q := by
  let P:=rawLengthCast (retainedDegree σ κ) hL X.raw
  have hs : StructurallyAdmissibleAt σ κ X.length next X.raw :=
    (structurallyAdmissibleAt_lengthCast_iff σ κ hL next X.raw).mp
      ((structurallyAdmissibleAt_iff_original σ r κ l hσ next P).mpr
        (SourceCollision.structurallyAdmissible_of_original_labels (stemFamily σ r) κ l next
          (rawPairingEquiv σ r κ l hσ P) Y.toGenerated))
  have hn : AllNoLeading (retainedDegree σ κ) X.length X.raw ↔
      ∀J : FreeInterval.LinearSite l,¬FreeLinearInterval.LeadingAt (stemFamily σ r) κ next
        (rawPairingEquiv σ r κ l hσ P) Y J :=
    (allNoLeading_lengthCast_iff (retainedDegree σ κ) hL X.raw).symm.trans
      (allNoLeading_iff_original σ r κ l hσ next P Y)
  have hf:=rawState_original_freeFlags σ r κ l hσ next X hL Y
  constructor
  · rintro ⟨_,hno⟩
    exact ⟨hn.mp hno,hf⟩
  · rintro ⟨hno,_⟩
    exact ⟨hs,hn.mpr hno⟩
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
