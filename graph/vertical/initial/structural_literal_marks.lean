import graph.vertical.initial.literal.root_marks
import graph.vertical.initial.root.pairing_inflation
import graph.vertical.initial.rooted.trace_count

/-!
# Structural literal marks

This module collects the following parts, each in its own section:

- `inflation_circle_generators`: Literal circle congruence of completed root addresses
- `marked_minimal_pattern`: Actual sector admissibility survives the least rooted Wick quotient
- `structural_literal_marks`: Literal marks selected directly from actual rooted kernels
-/

/-! ## `inflation_circle_generators` -/

section

/-! # Literal circle congruence of completed root addresses

These are local generator transport statements for an arbitrary circle
setoid. The matched boundary relations are explicit hypotheses and can be
supplied by the same stored literal marks in either generated quotient.
No all-zero sector marker is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival InitialRootInflation

theorem rootAddress_active_circle_rel
    {K : ℕ} {τ : Fin K → FramedShape} (S : Setoid (CircleOccurrence τ))
    (b : Fin K) (k : Fin 5) (flip : Bool)
    (hport : k=0 ∨ k=4 ∨ ∀ u : Fin 2,
      S.r (outerCircle τ b u) (sourceCircle τ b (matchedPort (τ b) flip u)))
    (x : ActiveRoot k) :
    S.r (⟨b,rootCircle (τ b) (rootAddress k flip (Sum.inl x))⟩)
      (⟨b,rootCircle (τ b) x.1⟩) := by
  rcases hport with hk | hk | hp
  · subst k
    exact S.refl _
  · subst k
    exact S.refl _
  · rcases x with ⟨u,r⟩
    have hr := r.isLt
    fin_cases k <;> fin_cases u <;> cases flip <;>
      simp [extraDegree] at hr <;> fin_cases r <;>
      first
      | exact S.refl _
      | simpa [rootAddress,matchingPort,rootCircle,matchedPort,sourceCircle,outerCircle] using S.symm (hp 0)
      | simpa [rootAddress,matchingPort,rootCircle,matchedPort,sourceCircle,outerCircle] using S.symm (hp 1)

theorem rootAddress_missing_circle_rel
    {K : ℕ} {τ : Fin K → FramedShape} (S : Setoid (CircleOccurrence τ))
    (b : Fin K) (k : Fin 5) (flip : Bool)
    (hport : k=0 ∨ k=4 ∨ ∀ u : Fin 2,
      S.r (outerCircle τ b u) (sourceCircle τ b (matchedPort (τ b) flip u)))
    (x : MissingRoot k) :
    S.r (⟨b,rootCircle (τ b) (rootAddress k flip (Sum.inr (missingSwap k x)))⟩)
      (⟨b,rootCircle (τ b) (rootAddress k flip (Sum.inr x))⟩) := by
  rcases hport with hk | hk | hp
  · subst k
    exact Fin.elim0 x
  · subst k
    exact Fin.elim0 x
  · have hpair : ∀ (j : Fin 5) (f : Bool) (y : MissingRoot j),
        (j=2 ∧
          ((rootAddress j f (Sum.inr (missingSwap j y))=1 ∧
            rootAddress j f (Sum.inr y)=matchingPort f false) ∨
           (rootAddress j f (Sum.inr (missingSwap j y))=matchingPort f false ∧
            rootAddress j f (Sum.inr y)=1))) ∨
        (j=3 ∧
          ((rootAddress j f (Sum.inr (missingSwap j y))=0 ∧
            rootAddress j f (Sum.inr y)=matchingPort f true) ∨
           (rootAddress j f (Sum.inr (missingSwap j y))=matchingPort f true ∧
            rootAddress j f (Sum.inr y)=0))) := by
      intro j f
      fin_cases j <;> cases f <;> decide
    rcases hpair k flip x with ⟨_,h⟩ | ⟨_,h⟩
    · rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [ha,hb]
        cases flip <;>
          simpa [rootCircle,matchingPort,matchedPort,sourceCircle,outerCircle] using hp 1
      · rw [ha,hb]
        cases flip <;>
          simpa [rootCircle,matchingPort,matchedPort,sourceCircle,outerCircle] using S.symm (hp 1)
    · rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [ha,hb]
        cases flip <;>
          simpa [rootCircle,matchingPort,matchedPort,sourceCircle,outerCircle] using hp 0
      · rw [ha,hb]
        cases flip <;>
          simpa [rootCircle,matchingPort,matchedPort,sourceCircle,outerCircle] using S.symm (hp 0)


/-- Each completed active address has the SAME circle modulo the literal
matched-port relations. Original h2 ordinals may occupy distinct physical
nodes, so the relations cannot be replaced by literal address equality. -/
theorem completed_active_circle_rel
    {K : ℕ} (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (flip : Fin K → Bool)
    (S : Setoid (CircleOccurrence τ))
    (hport : ∀ b,k b=0 ∨ k b=4 ∨ ∀ u : Fin 2,
      S.r (outerCircle τ b u) (sourceCircle τ b (matchedPort (τ b) (flip b) u)))
    (x : GlobalSlots (copyDegree τ k)) :
    S.r (factorCircle τ (completedCopiesSlotsEquiv τ k flip (Sum.inl x)).1)
      (factorCircle τ x.1) := by
  rcases x with ⟨⟨b,f⟩,r⟩
  cases f with
  | inl y => exact S.refl _
  | inr u => exact rootAddress_active_circle_rel S b (k b) (flip b) (hport b) ⟨u,r⟩

/-- The restored pair in sectors2/3 is related by the same actual literal
marks. These endpoints are not assumed equal in an unrelated quotient. -/
theorem completed_missing_circle_rel
    {K : ℕ} (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (flip : Fin K → Bool)
    (S : Setoid (CircleOccurrence τ))
    (hport : ∀ b,k b=0 ∨ k b=4 ∨ ∀ u : Fin 2,
      S.r (outerCircle τ b u) (sourceCircle τ b (matchedPort (τ b) (flip b) u)))
    (x : Σ b : Fin K,MissingRoot (k b)) :
    S.r (factorCircle τ (completedCopiesSlotsEquiv τ k flip
      (Sum.inr ((missingCopiesPairing τ k flip).val x))).1)
      (factorCircle τ (completedCopiesSlotsEquiv τ k flip (Sum.inr x)).1) := by
  rcases x with ⟨b,x⟩
  exact rootAddress_missing_circle_rel S b (k b) (flip b) (hport b) x

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `marked_minimal_pattern` -/

section

/-! # Actual sector admissibility survives the least rooted Wick quotient

Positive collisions and boundary matches are retained by the sparse literal
marks. Fresh-root inequalities and the excluded leading match are inherited
under refinement from the actual kernels. No marked deficit is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof

def CompatibleLiteralMark (τ : FramedShape) (k : Fin 5) : LiteralMark τ → Prop
  | Sum.inl _ => k=0
  | Sum.inr (Sum.inl _) => k=4
  | Sum.inr (Sum.inr _) => k ≠ 0 ∧ k ≠ 4

theorem validLiteralMark_compatible {d m : ℕ} (τ : FramedShape) (k : Fin 5)
    (a : Fin m) (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (i j : Fin d) (z : LiteralMark τ) (hz : ValidLiteralMark τ k a s c i j z) :
    CompatibleLiteralMark τ k z := by
  rcases z with u | z
  · exact hz.1
  · rcases z with z | rev
    · exact hz.1
    · exact ⟨hz.1,hz.2.1⟩

theorem RootIsOld.mono {K : ℕ} {τ : Fin K → FramedShape} {p q : Pattern τ}
    (hs : q.square ≤ p.square) {b : Fin K} (h : RootIsOld q b) : RootIsOld p b := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,hs hu⟩

theorem SourceBoundaryMatch.mono {K : ℕ} {τ : Fin K → FramedShape} {p q : Pattern τ}
    (hc : q.circle ≤ p.circle) {b : Fin K} (h : SourceBoundaryMatch q b) : SourceBoundaryMatch p b := by
  rcases h with h | h
  · exact Or.inl ⟨hc h.1,hc h.2⟩
  · exact Or.inr ⟨hc h.1,hc h.2⟩

private theorem literal_row_realized {K : ℕ} {τ : Fin K → FramedShape}
    (q : Pattern τ) (z : ∀ b,LiteralMark (τ b)) (hM : (literalMarks τ z).Realized q)
    (b : Fin K) (u : Fin (τ b).squares) (hz : z b=Sum.inl u) :
    q.square.r (Sum.inr b) (Sum.inl ⟨b,u⟩) := by
  refine hM.1 (Sum.inr b,Sum.inl ⟨b,u⟩) ?_
  apply Finset.mem_biUnion.mpr
  exact ⟨b,Finset.mem_univ _,by simp [rowMarks,hz]⟩

private theorem literal_circle_realized {K : ℕ} {τ : Fin K → FramedShape}
    (q : Pattern τ) (z : ∀ b,LiteralMark (τ b)) (hM : (literalMarks τ z).Realized q)
    (b : Fin K) (x : CircleOccurrence τ × CircleOccurrence τ) (hx : x∈circleMarks τ b (z b)) :
    q.circle.r x.1 x.2 := by
  exact hM.2 x (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hx⟩)

/-- Every literal sector condition survives: required positive relations
are stored, while every required inequality is inherited from the old pattern. -/
theorem allSectorMarked_of_realized_literal_refinement {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (k : Fin K → Fin 5) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized q)
    (hs : q.square ≤ p.square) (hc : q.circle ≤ p.circle)
    (hp : AllSectorMarked p k) : AllSectorMarked q k := by
  intro b
  have hkind := hk b
  rcases hz : z b with u | z'
  · have h0 : k b=0 := by simpa only [hz,CompatibleLiteralMark] using hkind
    simp only [SectorMarked,h0,ite_true]
    exact ⟨u,q.square.symm (literal_row_realized q z hM b u hz)⟩
  · rcases hz' : z' with x | rev
    · have h4 : k b=4 := by simpa only [hz,hz',CompatibleLiteralMark] using hkind
      have hold : ¬RootIsOld p b ∧ OuterSourceCollision p b ∧ ¬SourceBoundaryMatch p b := by
        simpa only [SectorMarked,h4,show (4 : Fin 5) ≠ 0 by decide,ite_false,ite_true] using hp b
      simp only [SectorMarked,h4,show (4 : Fin 5) ≠ 0 by decide,ite_false,ite_true]
      refine ⟨fun h => hold.1 (h.mono hs),?_,fun h => hold.2.2 (h.mono hc)⟩
      have hm : q.circle.r (outerCircle τ b x.1) (sourceCircle τ b x.2) := by
        refine literal_circle_realized q z hM b (outerCircle τ b x.1,sourceCircle τ b x.2) ?_
        simp only [hz,hz',circleMarks,Finset.mem_singleton]
      rcases x with ⟨p',u⟩
      fin_cases p'
      · exact Or.inl ⟨u,q.circle.symm hm⟩
      · exact Or.inr ⟨u,q.circle.symm hm⟩
    · have hkind' : k b ≠ 0 ∧ k b ≠ 4 := by
        simpa only [hz,hz',CompatibleLiteralMark] using hkind
      have hold : ¬RootIsOld p b ∧ SourceBoundaryMatch p b := by
        simpa only [SectorMarked,hkind'.1,hkind'.2,ite_false] using hp b
      simp only [SectorMarked,hkind'.1,hkind'.2,ite_false]
      refine ⟨fun h => hold.1 (h.mono hs),?_⟩
      have h0 : q.circle.r (outerCircle τ b 0) (sourceCircle τ b (matchedPort (τ b) rev 0)) := by
        refine literal_circle_realized q z hM b
          (outerCircle τ b 0,sourceCircle τ b (matchedPort (τ b) rev 0)) ?_
        simp [hz,hz',circleMarks]
      have h1 : q.circle.r (outerCircle τ b 1) (sourceCircle τ b (matchedPort (τ b) rev 1)) := by
        refine literal_circle_realized q z hM b
          (outerCircle τ b 1,sourceCircle τ b (matchedPort (τ b) rev 1)) ?_
        simp [hz,hz',circleMarks]
      cases rev
      · exact Or.inl ⟨q.circle.symm h0,q.circle.symm h1⟩
      · exact Or.inr ⟨q.circle.symm h1,q.circle.symm h0⟩

/-- This is an actual marked quotient of the original numerical data, with
unchanged source injections and mates, not a presumed admissible diagram. -/
theorem actual_minimalPattern_allSectorMarked {K d m : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (a : Fin K → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (hij : ∀ b,i b ≠ j b) (ht : ∀ b,j b=i (nextIndex b))
    (hm : ∀ b,Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b))
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (z : ∀ b,LiteralMark (τ b))
    (hz : ∀ b,ValidLiteralMark (τ b) (k b) (a b) (s b) (c b) (i b) (j b) (z b)) :
    AllSectorMarked (minimalPattern (actualPairing τ k a s c i j hij ht W) (literalMarks τ z)
      (literalMarks_realized τ k a s c i j hij ht z hz)) k := by
  let P := actualPairing τ k a s c i j hij ht W
  let M := literalMarks τ z
  have hreal : M.Realized (actualPattern τ a s c i j hij ht) :=
    literalMarks_realized τ k a s c i j hij ht z hz
  exact allSectorMarked_of_realized_literal_refinement
    (actualPattern τ a s c i j hij ht) _ k z
    (fun b => validLiteralMark_compatible _ _ _ _ _ _ _ _ (hz b))
    (marks_realized_minimalPattern P M hreal)
    (squareSetoid_le P M hreal) (circleSetoid_le P M hreal)
    (by intro b;change Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b);exact hm b)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `structural_literal_marks` -/

section

/-! # Literal marks selected directly from actual rooted kernels -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival

def LocalLiteralRealized {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (z : LiteralMark (τ b)) : Prop :=
  (∀ x∈rowMarks τ b z,p.square.r x.1 x.2) ∧
    (∀ x∈circleMarks τ b z,p.circle.r x.1 x.2)

private theorem row_literal_realized {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (u : Fin (τ b).squares)
    (hu : p.square.r (Sum.inr b) (Sum.inl ⟨b,u⟩)) :
    LocalLiteralRealized p b (Sum.inl u) := by
  constructor
  · intro x hx
    have he := Finset.mem_singleton.mp hx
    subst x
    exact hu
  · intro x hx
    simp [circleMarks] at hx

private theorem collision_literal_realized {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (u : Fin 2) (e : Fin ((τ b).interior+2))
    (hu : p.circle.r (outerCircle τ b u) (sourceCircle τ b e)) :
    LocalLiteralRealized p b (Sum.inr (Sum.inl (u,e))) := by
  constructor
  · intro x hx
    simp [rowMarks] at hx
  · intro x hx
    have he := Finset.mem_singleton.mp hx
    subst x
    exact hu

private theorem boundary_literal_realized {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (rev : Bool)
    (h0 : p.circle.r (outerCircle τ b 0) (sourceCircle τ b (matchedPort (τ b) rev 0)))
    (h1 : p.circle.r (outerCircle τ b 1) (sourceCircle τ b (matchedPort (τ b) rev 1))) :
    LocalLiteralRealized p b (Sum.inr (Sum.inr rev)) := by
  constructor
  · intro x hx
    simp [rowMarks] at hx
  · intro x hx
    rcases Finset.mem_insert.mp hx with he | hx
    · subst x
      exact h0
    · have he := Finset.mem_singleton.mp hx
      subst x
      exact h1

theorem exists_compatible_localLiteral {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k) (b : Fin K) :
    ∃ z : LiteralMark (τ b),CompatibleLiteralMark (τ b) (k b) z ∧ LocalLiteralRealized p b z := by
  have hb := hm b
  by_cases hk0 : k b=0
  · rw [SectorMarked,ite_eq_left hk0] at hb
    obtain ⟨u,hu⟩ := hb
    exact ⟨Sum.inl u,hk0,row_literal_realized p b u (p.square.symm hu)⟩
  · by_cases hk4 : k b=4
    · rw [SectorMarked,ite_eq_right hk0,ite_eq_left hk4] at hb
      rcases hb.2.1 with ⟨e,he⟩ | ⟨e,he⟩
      · exact ⟨Sum.inr (Sum.inl (0,e)),hk4,
          collision_literal_realized p b 0 e (p.circle.symm he)⟩
      · exact ⟨Sum.inr (Sum.inl (1,e)),hk4,
          collision_literal_realized p b 1 e (p.circle.symm he)⟩
    · rw [SectorMarked,ite_eq_right hk0,ite_eq_right hk4] at hb
      rcases hb.2 with h | h
      · refine ⟨Sum.inr (Sum.inr false),⟨hk0,hk4⟩,boundary_literal_realized p b false ?_ ?_⟩
        · exact p.circle.symm h.1
        · exact p.circle.symm h.2
      · refine ⟨Sum.inr (Sum.inr true),⟨hk0,hk4⟩,boundary_literal_realized p b true ?_ ?_⟩
        · exact p.circle.symm h.2
        · exact p.circle.symm h.1

theorem localLiteral_realized_packet {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (z : ∀ b,LiteralMark (τ b)) (hz : ∀ b,LocalLiteralRealized p b (z b)) :
    (literalMarks τ z).Realized p := by
  constructor
  · intro x hx
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hx
    exact (hz b).1 x hb
  · intro x hx
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hx
    exact (hz b).2 x hb

noncomputable def chosenLiteralPacket {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k) : ∀ b,LiteralMark (τ b) :=
  fun b => Classical.choose (exists_compatible_localLiteral p k hm b)

theorem chosenLiteralPacket_compatible {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k) :
    ∀ b,CompatibleLiteralMark (τ b) (k b) (chosenLiteralPacket p k hm b) :=
  fun b => (Classical.choose_spec (exists_compatible_localLiteral p k hm b)).1

theorem chosenLiteralPacket_realized {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k) :
    (literalMarks τ (chosenLiteralPacket p k hm)).Realized p :=
  localLiteral_realized_packet p _
    (fun b => (Classical.choose_spec (exists_compatible_localLiteral p k hm b)).2)

/-- The actual least kernel from these chosen packets keeps every sector
condition; no numerical-label realization is assumed in the interface. -/
theorem structural_minimalPattern_allSectorMarked {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hm : AllSectorMarked p k) :
    AllSectorMarked (minimalPattern W (literalMarks τ (chosenLiteralPacket p k hm))
      (chosenLiteralPacket_realized p k hm)) k :=
  allSectorMarked_of_realized_literal_refinement p _ k _
    (chosenLiteralPacket_compatible p k hm)
    (marks_realized_minimalPattern W _ (chosenLiteralPacket_realized p k hm))
    (squareSetoid_le W _ (chosenLiteralPacket_realized p k hm))
    (circleSetoid_le W _ (chosenLiteralPacket_realized p k hm)) hm

end EllipsoidFitting.Graph.InitialRootedWick

end
