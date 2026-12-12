import graph.finite.forbidden
import graph.vertical.root.pair.source.collision_expansion
import graph.vertical.root.pair.stem.entry_recovery
import graph.vertical.root.pair.source.partial_collision
import graph.vertical.root.pair.compact.source
import graph.vertical.root.pair.compact.port_pairs

/-!
# Complete compact source collision

This module collects the following parts, each in its own section:

- `collision_support_cuts`: Collision-induced cuts in the ORIGINAL generated physical carriers. A rank-h row code touches at most 4h normal physical rows; a circle code touches at most 4h normal circles and 8h adjacent introduce
- `complete_full_compact_collision`: Insert genuine full compact Gram properness in the COMPLETE original source collision sum before any hit/rank decomposition or absolute value. The full original ordered circle-Code family is retained.
- `complete_compact_source_collision`: Complete ORIGINAL coupled signed source collisions are transported to the actual compact full source lists. Full properness is inserted only after the complete signed cancellation, and original labels
-/

/-! ## `collision_support_cuts` -/

section

/-! Collision-induced cuts in the ORIGINAL generated physical carriers.
A rank-h row code touches at most 4h normal physical rows; a circle code
touches at most 4h normal circles and 8h adjacent introduced depths.
Existing abnormal classes remain in the original continuation budget.
No signed-family or response-kernel estimate is asserted here. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite VerticalRepeatedRowSplit OriginalEstimatesProof FiniteCollision
variable {K d m : ℕ}
variable (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
  (P : RawPairing (stemFamily σ r) κ l)

noncomputable def touchedNormalRows (c : RowCodes (stemFamily σ r) κ l P) :
    Finset (PhysicalRow (stemFamily σ r) l):=
  Finset.univ.filter (fun a=>Quotient.mk (generatedRowSetoid (stemFamily σ r) κ l P) a∈support c ∧
    (quotientPhysicalSupport (generatedRowSetoid (stemFamily σ r) κ l P)
      (Quotient.mk _ a)).card=2)

noncomputable def touchedNormalCircles (e : CircleCodes (stemFamily σ r) κ l nextIndex P) :
    Finset (PhysicalCircle (stemFamily σ r) l):=
  Finset.univ.filter (fun a=>Quotient.mk (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P) a∈support e ∧
    (quotientPhysicalSupport (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P)
      (Quotient.mk _ a)).card=2)

 theorem touchedNormalRows_card_le_four_rank (c : RowCodes (stemFamily σ r) κ l P) :
    (touchedNormalRows σ r κ l P c).card ≤ 4*rank c := by
  have h:=QuotientNormalCut.normal_rows_in_classes_card_le
    (generatedRowSetoid (stemFamily σ r) κ l P) (support c)
  have hs:=support_card_le c
  change (touchedNormalRows σ r κ l P c).card ≤ 2*(support c).card at h
  omega

 theorem touchedNormalCircles_card_le_four_rank (e : CircleCodes (stemFamily σ r) κ l nextIndex P) :
    (touchedNormalCircles σ r κ l P e).card ≤ 4*rank e := by
  have h:=QuotientNormalCut.normal_rows_in_classes_card_le
    (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P) (support e)
  have hs:=support_card_le e
  change (touchedNormalCircles σ r κ l P e).card ≤ 2*(support e).card at h
  omega

noncomputable def collisionRowDepths (c : RowCodes (stemFamily σ r) κ l P) :
    Finset (NormalStemRows.Index r):=
  Finset.univ.filter (fun z=>NormalStemRows.physical σ r l z∈touchedNormalRows σ r κ l P c)

 theorem collisionRowDepths_card_le_four_rank (c : RowCodes (stemFamily σ r) κ l P) :
    (collisionRowDepths σ r κ l P c).card ≤ 4*rank c := by
  have h : (collisionRowDepths σ r κ l P c).card ≤ (touchedNormalRows σ r κ l P c).card:=
    Finset.card_le_card_of_injOn (NormalStemRows.physical σ r l)
      (fun _ hz=>(Finset.mem_filter.mp hz).2)
      (fun z _ w _ he=>NormalStemRows.physical_injective σ r l he)
  exact h.trans (touchedNormalRows_card_le_four_rank σ r κ l P c)

noncomputable def collisionCircleDepths (e : CircleCodes (stemFamily σ r) κ l nextIndex P) :
    Finset (NormalStemRows.Index r):=
  Finset.univ.filter (fun z=>∃u : Fin 4,
    StemCircleCut.portCircle σ r l z u∈touchedNormalCircles σ r κ l P e)

noncomputable def collisionCirclePort (e : CircleCodes (stemFamily σ r) κ l nextIndex P)
    (z : NormalStemRows.Index r) (hz : z∈collisionCircleDepths σ r κ l P e) : Fin 4:=
  Classical.choose (Finset.mem_filter.mp hz).2

 theorem collisionCirclePort_spec (e : CircleCodes (stemFamily σ r) κ l nextIndex P)
    (z : NormalStemRows.Index r) (hz : z∈collisionCircleDepths σ r κ l P e) :
    StemCircleCut.portCircle σ r l z (collisionCirclePort σ r κ l P e z hz)∈
      touchedNormalCircles σ r κ l P e:=
  Classical.choose_spec (Finset.mem_filter.mp hz).2

private theorem collision_circle_address_eq (z w : NormalStemRows.Index r) (u v : Fin 4)
    (hc : StemCircleCut.portCircle σ r l z u=StemCircleCut.portCircle σ r l w v)
    (hb : u.val/2=v.val/2) : z=w := by
  rcases z with ⟨b,a⟩
  rcases w with ⟨c,a'⟩
  have hcir : (⟨b,(backboneColumn (σ b) (r b) a u).succ.succ⟩ : SourceCircles (stemFamily σ r))=
      ⟨c,(backboneColumn (σ c) (r c) a' v).succ.succ⟩:=Sum.inl.inj hc
  have hcopy:=congrArg Sigma.fst hcir
  change b=c at hcopy
  subst c
  have hval:=congrArg (fun x : SourceCircles (stemFamily σ r)=>x.2.val) hcir
  change 2*a.val+u.val+1+1=2*a'.val+v.val+1+1 at hval
  have hu:=u.isLt
  have hv:=v.isLt
  have ha : a=a':=Fin.ext (by omega)
  subst a'
  rfl

noncomputable def collisionCircleDepthCode (e : CircleCodes (stemFamily σ r) κ l nextIndex P)
    (z : {z : NormalStemRows.Index r //z∈collisionCircleDepths σ r κ l P e}) :
    {a : PhysicalCircle (stemFamily σ r) l //a∈touchedNormalCircles σ r κ l P e}×Fin 2:=
  let u:=collisionCirclePort σ r κ l P e z.val z.property
  (⟨StemCircleCut.portCircle σ r l z.val u,collisionCirclePort_spec σ r κ l P e z.val z.property⟩,
    ⟨u.val/2,by have hu:=u.isLt;omega⟩)

 theorem collisionCircleDepthCode_injective (e : CircleCodes (stemFamily σ r) κ l nextIndex P) :
    Function.Injective (collisionCircleDepthCode σ r κ l P e) := by
  intro z w he
  apply Subtype.ext
  exact collision_circle_address_eq σ r l z.val w.val _ _
    (congrArg (fun q=>q.1.val) he) (congrArg (fun q=>q.2.val) he)

 theorem collisionCircleDepths_card_le_eight_rank (e : CircleCodes (stemFamily σ r) κ l nextIndex P) :
    (collisionCircleDepths σ r κ l P e).card ≤ 8*rank e := by
  have h:=Nat.card_le_card_of_injective (collisionCircleDepthCode σ r κ l P e)
    (collisionCircleDepthCode_injective σ r κ l P e)
  have hb : (collisionCircleDepths σ r κ l P e).card ≤
      (touchedNormalCircles σ r κ l P e).card*2:=by
    simpa only [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using h
  have hc:=touchedNormalCircles_card_le_four_rank σ r κ l P e
  omega

noncomputable def collisionAugmentedCut (c : RowCodes (stemFamily σ r) κ l P)
    (e : CircleCodes (stemFamily σ r) κ l nextIndex P) : Finset (NormalStemRows.Index r):=
  (NormalStemRuns.cutDepths σ r κ l P ∪ collisionRowDepths σ r κ l P c) ∪
    collisionCircleDepths σ r κ l P e

 theorem collisionAugmentedCut_card_le_original_budget
    (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)
    (c : RowCodes (stemFamily σ r) κ l P) (e : CircleCodes (stemFamily σ r) κ l nextIndex P) :
    (collisionAugmentedCut σ r κ l P c e).card ≤
      3*quotientContinuationCost (generatedRowSetoid (stemFamily σ r) κ l P)+
      2*(K+∑b : Fin K,(σ b).squares)+
      6*quotientContinuationCost (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P)+
      4*rank c+8*rank e := by
  have h0:=NormalStemRuns.cutDepths_card_le_original_budget σ r κ l P X
  have hR:=collisionRowDepths_card_le_four_rank σ r κ l P c
  have hC:=collisionCircleDepths_card_le_eight_rank σ r κ l P e
  have h1:=Finset.card_union_le (NormalStemRuns.cutDepths σ r κ l P)
    (collisionRowDepths σ r κ l P c)
  have h2:=Finset.card_union_le
    (NormalStemRuns.cutDepths σ r κ l P ∪ collisionRowDepths σ r κ l P c)
    (collisionCircleDepths σ r κ l P e)
  change ((NormalStemRuns.cutDepths σ r κ l P ∪ collisionRowDepths σ r κ l P c) ∪
    collisionCircleDepths σ r κ l P e).card ≤ _
  omega
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end

/-! ## `complete_full_compact_collision` -/

section

/-! Insert genuine full compact Gram properness in the COMPLETE original
source collision sum before any hit/rank decomposition or absolute value.
The full original ordered circle-Code family is retained. The identity
uses source injection on actual numerical labels, and is not termwise. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite FiniteCollision VerticalRepeatedRowSplit
variable {B : Type} [Fintype B]
noncomputable local instance fullCompactCollisionQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s) := Fintype.ofFinite _

theorem generatedLabel_sourceGramProper
    (σ : B → FramedShape) (r : B → ℕ) (κ : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing (stemFamily σ r) κ l) (d m : ℕ)
    (X : GeneratedClassLabels (stemFamily σ r) κ l next P d m) :
    SourceGramProper σ r κ l next P X.circle := by
  have ha := (circleForbiddenPairs_avoids_iff (stemFamily σ r) κ l next P X.circle).mpr
    X.sourceCircle_injective
  intro b e
  exact ha _ (sourceGramPair_mem_forbidden σ r l b e)

noncomputable def fullCompactSourceCollisionTerm
    (σ : B → FramedShape) (r : B → ℕ) (κ : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing (stemFamily σ r) κ l) (d m : ℕ)
    (F : RowLabels (stemFamily σ r) κ l P m → CircleLabels (stemFamily σ r) κ l next P d → ℝ)
    (c : RowCodes (stemFamily σ r) κ l P) : ℝ :=
  (-1 : ℝ)^rank c * ∑ f : Quotient (terminal c) → Fin m,
    ∑ e : CircleCodes (stemFamily σ r) κ l next P,
      (-1 : ℝ)^rank e * ∑ g : Quotient (terminal e) → Fin d,
        if FullCompactPortProper σ r κ l next P (g ∘ classMap e)
        then F (f ∘ classMap c) (g ∘ classMap e) else 0

theorem sourceCollisionTerm_insert_sourceGramProper
    (σ : B → FramedShape) (r : B → ℕ) (κ : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing (stemFamily σ r) κ l) (d m : ℕ)
    (F : RowLabels (stemFamily σ r) κ l P m → CircleLabels (stemFamily σ r) κ l next P d → ℝ)
    (c : RowCodes (stemFamily σ r) κ l P) :
    sourceCollisionTerm (stemFamily σ r) κ l next P d m
      (fun f g => if SourceGramProper σ r κ l next P g then F f g else 0) c =
      fullCompactSourceCollisionTerm σ r κ l next P d m F c := by
  unfold sourceCollisionTerm fullCompactSourceCollisionTerm
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  rw [fullCompactPortProper_iff]
  by_cases hp : PortProper (stemFamily σ r) κ l next P (g ∘ classMap e) <;>
    by_cases hs : SourceGramProper σ r κ l next P (g ∘ classMap e) <;>
      simp only [hp, hs, and_true, and_false  , ite_true, ite_false]

theorem complete_source_collision_sum_eq_full_compact
    (σ : B → FramedShape) (r : B → ℕ) (κ : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing (stemFamily σ r) κ l) (d m : ℕ)
    (F : RowLabels (stemFamily σ r) κ l P m → CircleLabels (stemFamily σ r) κ l next P d → ℝ) :
    (∑ c : RowCodes (stemFamily σ r) κ l P,
      sourceCollisionTerm (stemFamily σ r) κ l next P d m F c) =
      ∑ c : RowCodes (stemFamily σ r) κ l P,
        fullCompactSourceCollisionTerm σ r κ l next P d m F c := by
  calc
    _ = ∑ X : GeneratedClassLabels (stemFamily σ r) κ l next P d m, F X.row X.circle :=
      (generated_source_collision_expansion _ _ _ _ _ _ _ _).symm
    _ = ∑ X : GeneratedClassLabels (stemFamily σ r) κ l next P d m,
        if SourceGramProper σ r κ l next P X.circle then F X.row X.circle else 0 := by
      apply Finset.sum_congr rfl
      intro X hX
      rw [ite_eq_left (generatedLabel_sourceGramProper σ r κ l next P d m X)]
    _ = ∑ c : RowCodes (stemFamily σ r) κ l P,
        sourceCollisionTerm (stemFamily σ r) κ l next P d m
          (fun f g => if SourceGramProper σ r κ l next P g then F f g else 0) c :=
      generated_source_collision_expansion (stemFamily σ r) κ l next P d m
        (fun f g => if SourceGramProper σ r κ l next P g then F f g else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      exact sourceCollisionTerm_insert_sourceGramProper σ r κ l next P d m F c
end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end

/-! ## `complete_compact_source_collision` -/

section

/-! Complete ORIGINAL coupled signed source collisions are transported
to the actual compact full source lists. Full properness is inserted only
after the complete signed cancellation, and original labels remain shared. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite FiniteCollision HorizontalSpaceSupport
variable {B : Type} [Fintype B] {d m : ℕ}
variable (σ : B → FramedShape) (r : B → ℕ) (κ : B → Fin 3) (l : B → ℕ)
  (hσ : ∀ b, ProperHorizontalShape (σ b)) (next : B → B)
  (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
local notation "Q" => rawPairingEquiv σ r κ l hσ P
local notation "ER" => protectedRowQuotientEquiv σ r κ l hσ P
local notation "EC" => circleAtActualQuotientEquiv σ r κ l hσ next P
local notation "Rcompact" => MultiWalkSource.rowSetoid (retainedDegree σ κ)
  (retainedAttachment σ) (walkLength r l) P
local notation "Ccompact" => circleSetoidAt σ κ (walkLength r l) next P

/-- The inverse pullback uses the SAME actual original circle colors.
No contracted source injectivity is asserted. -/
theorem fullCompactPortProper_actual_pullback_iff
    (g : Quotient Ccompact → Fin d) :
    SourceCollision.FullCompactPortProper σ r κ l next Q (g ∘ (EC).symm) ↔
      CompactPortProperAt σ κ (walkLength r l) next P g := by
  have h := compactPortProperAt_actual_iff σ r κ l hσ next P (g ∘ (EC).symm)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h.symm

/-- Arbitrary coupled original numerical kernel, including its signs.
The lower row/circle codes remain the complete actual compact source
lists; this is a signed VALUE equality, not an individual-code permutation. -/
theorem complete_original_collision_sum_eq_compact_full
    (F : SourceCollision.RowLabels (stemFamily σ r) κ l Q m →
      SourceCollision.CircleLabels (stemFamily σ r) κ l next Q d → ℝ) :
    (∑ rc : SourceCollision.RowCodes (stemFamily σ r) κ l Q,
      SourceCollision.sourceCollisionTerm (stemFamily σ r) κ l next Q d m F rc) =
      ∑ rc : Code _ Rcompact (sourceRowForbiddenAt σ (walkLength r l)),
        signedTerm (fun FR =>
          ∑ cc : Code _ Ccompact (sourceCircleForbiddenAt σ (walkLength r l)),
            signedTerm (fun FC =>
              if CompactPortProperAt σ κ (walkLength r l) next P FC
              then F (FR ∘ (ER).symm) (FC ∘ (EC).symm) else 0) cc) rc := by
  have hc (FR : Quotient Rcompact → Fin m) :
      (∑ cc : Code _ Ccompact (sourceCircleForbiddenAt σ (walkLength r l)),
        signedTerm (fun FC =>
          if CompactPortProperAt σ κ (walkLength r l) next P FC
          then F (FR ∘ (ER).symm) (FC ∘ (EC).symm) else 0) cc) =
      ∑ cc : SourceCollision.CircleCodes (stemFamily σ r) κ l next Q,
        signedTerm (fun GC =>
          if SourceCollision.FullCompactPortProper σ r κ l next Q GC
          then F (FR ∘ (ER).symm) GC else 0) cc := by
    let G : SourceCollision.CircleLabels (stemFamily σ r) κ l next Q d → ℝ :=
      fun GC => if SourceCollision.FullCompactPortProper σ r κ l next Q GC
        then F (FR ∘ (ER).symm) GC else 0
    calc
      _ = ∑ cc : Code _ Ccompact (sourceCircleForbiddenAt σ (walkLength r l)),
          signedTerm (fun FC => G (FC ∘ (EC).symm)) cc := by
        apply Finset.sum_congr rfl
        intro cc hcc
        apply congrArg (fun H => signedTerm H cc)
        funext FC
        have hp := fullCompactPortProper_actual_pullback_iff σ r κ l hσ next P FC
        dsimp only [G]
        by_cases h : CompactPortProperAt σ κ (walkLength r l) next P FC
        · simp only [ite_eq_left h, ite_eq_left (hp.mpr h)]
        · have hh : ¬ SourceCollision.FullCompactPortProper σ r κ l next Q (FC ∘ (EC).symm) :=
            fun hh => h (hp.mp hh)
          simp only [ite_eq_right h, ite_eq_right hh]
      _ = _ := sourceCircleForbiddenAt_complete_signed_eq_original
        (Z := Fin d) σ r κ l hσ next P G
  rw [SourceCollision.complete_source_collision_sum_eq_full_compact σ r κ l next Q d m F]
  change
    (∑ rc : SourceCollision.RowCodes (stemFamily σ r) κ l Q,
      signedTerm (fun FR =>
        ∑ cc : SourceCollision.CircleCodes (stemFamily σ r) κ l next Q,
          signedTerm (fun GC =>
            if SourceCollision.FullCompactPortProper σ r κ l next Q GC
            then F FR GC else 0) cc) rc) = _
  symm
  calc
    _ = ∑ rc : Code _ Rcompact (sourceRowForbiddenAt σ (walkLength r l)),
        signedTerm (fun FR =>
          ∑ cc : SourceCollision.CircleCodes (stemFamily σ r) κ l next Q,
            signedTerm (fun GC =>
              if SourceCollision.FullCompactPortProper σ r κ l next Q GC
              then F (FR ∘ (ER).symm) GC else 0) cc) rc := by
      apply Finset.sum_congr rfl
      intro rc hrc
      apply congrArg (fun H => signedTerm H rc)
      funext FR
      exact hc FR
    _ = _ := sourceRowForbiddenAt_complete_signed_eq_original
      (Z := Fin m) σ r κ l hσ P
      (fun FR => ∑ cc : SourceCollision.CircleCodes (stemFamily σ r) κ l next Q,
        signedTerm (fun GC =>
          if SourceCollision.FullCompactPortProper σ r κ l next Q GC
          then F FR GC else 0) cc)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
