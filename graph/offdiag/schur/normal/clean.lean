import graph.offdiag.schur.normal.row_return_charge
import graph.offdiag.schur.free.singleton_loop_mates
import graph.offdiag.gram.core.path
import graph.offdiag.schur.mixed.row_join_euler
import graph.offdiag.schur.source.label_equiv
import graph.offdiag.schur.two.walk_clean
import graph.stationary.two_walk_clean

/-!
# Clean

This module collects the following parts, each in its own section:

- `clean_entered_cell`: One entered original mate, actual small PT component, and true C2 classes determine the complete clean two-edge cell. Angular commutation first pairs the other coordinate, and C2 complement propagatio
- `clean_raw_reader`: An actual admissible Schur word supplies its own angular no-common mate law. Actual normal entered mates then produce the eight literal fresh laws in the genuine two-walk chart, so restriction and reb
-/

/-! ## `clean_entered_cell` -/

section

/-! One entered original mate, actual small PT component, and true C2
classes determine the complete clean two-edge cell. Angular commutation
first pairs the other coordinate, and C2 complement propagation pairs
both remaining endpoints with the very same port permutation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

private theorem fin_two_eq_or_rev (u v : Fin 2) : u=v ∨ u=v.rev := by
  fin_cases u <;> fin_cases v <;> decide

private theorem sidePerm_one (s : Fin 2) : gramCorePathSidePerm s 1=s.rev := by
  fin_cases s <;> rfl

 theorem normal_gram_entered_clean_cell
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l s)
    (hPT : ∀z,(rawSlotMatching τ l s P).val z≠(mixedAngularMatching τ l s hshape).val z)
    (b c : I) (e : Fin (l b)) (f : Fin (l c))
    (hEdge : (⟨b,e⟩ : Σj : I,Fin (l j))≠⟨c,f⟩) (u v t r : Fin 2)
    (hn : gramCircleSlot τ l s b e u t∉largePairSlots (rawSlotMatching τ l s P)
      (mixedAngularMatching τ l s hshape))
    (hC : ∀w : Fin 2,(quotientPhysicalSupport (circleSetoid τ l s P)
      (Quotient.mk _ (.inr (.inl ⟨b,(e,w)⟩)))).card=2)
    (hm : P.val (gramCircleSlot τ l s b e u t)=gramCircleSlot τ l s c f v r) :
    (∀w a : Fin 2,P.val (gramCircleSlot τ l s b e w (gramCorePathSidePerm t a))=
      gramCircleSlot τ l s c f ((Equiv.swap u v) w) (gramCorePathSidePerm r a)) ∧
    (∀w a : Fin 2,P.val (gramCircleSlot τ l s c f w (gramCorePathSidePerm r a))=
      gramCircleSlot τ l s b e ((Equiv.swap u v).symm w) (gramCorePathSidePerm t a)) := by
  have hcomm:=pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape) hPT
    (gramCircleSlot τ l s b e u t) hn
  change P.val ((mixedAngularMatching τ l s hshape).val (gramCircleSlot τ l s b e u t))=
    (mixedAngularMatching τ l s hshape).val (P.val (gramCircleSlot τ l s b e u t)) at hcomm
  rw [mixedAngularMatching_gram_flip,hm,mixedAngularMatching_gram_flip] at hcomm
  have hp0 : (Equiv.swap u v) u=v:=Equiv.swap_apply_left _ _
  have hp1 : (Equiv.swap u v) u.rev=v.rev := by fin_cases u <;> fin_cases v <;> rfl
  have hfirst (w : Fin 2) : P.val (gramCircleSlot τ l s b e w t)=
      gramCircleSlot τ l s c f ((Equiv.swap u v) w) r := by
    rcases fin_two_eq_or_rev w u with rfl|rfl
    · simpa only [hp0] using hm
    · simpa only [hp1] using hcomm
  have hsecond (w : Fin 2) : P.val (gramCircleSlot τ l s b e w t.rev)=
      gramCircleSlot τ l s c f ((Equiv.swap u v) w) r.rev := by
    apply normal_gram_mate_complement τ l s P b c e f w ((Equiv.swap u v) w) t r
      (fun he=>hEdge (congrArg (fun z : VerticalRootPairGramWick.GramCircles l=>
        (⟨z.1,z.2.1⟩ : Σj : I,Fin (l j))) (Sum.inl.inj (Sum.inr.inj he)))) (hC w) (hfirst w)
  have hforward (w a : Fin 2) : P.val (gramCircleSlot τ l s b e w (gramCorePathSidePerm t a))=
      gramCircleSlot τ l s c f ((Equiv.swap u v) w) (gramCorePathSidePerm r a) := by
    fin_cases a
    · change P.val (gramCircleSlot τ l s b e w (gramCorePathSidePerm t 0))=
        gramCircleSlot τ l s c f ((Equiv.swap u v) w) (gramCorePathSidePerm r 0)
      simpa only [gramCorePathSidePerm_zero] using hfirst w
    · change P.val (gramCircleSlot τ l s b e w (gramCorePathSidePerm t 1))=
        gramCircleSlot τ l s c f ((Equiv.swap u v) w) (gramCorePathSidePerm r 1)
      simpa only [sidePerm_one] using hsecond w
  refine ⟨hforward,?_⟩
  intro w a
  have hh:=hforward ((Equiv.swap u v).symm w) a
  rw [Equiv.apply_symm_apply] at hh
  have hi:=congrArg P.val hh
  rw [P.property.1] at hi
  exact hi.symm

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `clean_raw_reader` -/

section

/-! An actual admissible Schur word supplies its own angular no-common
mate law. Actual normal entered mates then produce the eight literal
fresh laws in the genuine two-walk chart, so restriction and rebuilding
recover the complete original raw word. No forward row kernel is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I] {d m : ℕ}

theorem GeneratedLabels.mixedAngular_no_common (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (P : RawPairing τ l s) (X : GeneratedLabels τ l s P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    ∀z,(rawSlotMatching τ l s P).val z≠(mixedAngularMatching τ l s hshape).val z := by
  let Z:=X.toNumeric
  exact mixedAngular_no_common_mate τ l Z.sourceRows Z.sourceCircles Z.walkRows
    Z.gramCircles (fun b=>(s b,Z.rootCircle b)) Z.pairing hshape Z.gram_distinct

namespace TwoWalk
variable {n k : ℕ}

omit [Fintype I] in
theorem readerSlot_ext {τ : I→ FramedShape} {l : I→ℕ} {s : I→ Fin 2}
    (z w : GlobalSlots (sectorDegree τ l s)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b:=Fin.ext hv
  subst b
  rfl

private theorem newPort_value (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    (gramCorePathNewSlotEquiv side ((j,t),u)).1.2.val=
      u.val+2*(gramCorePathSidePerm (side j) t).val := by
  rw [gramCorePathNewSlotEquiv_apply]
  generalize gramCorePathSidePerm (side j) t=v
  fin_cases v <;> fin_cases u <;> rfl

theorem newSlot_factor {F : Type} (r : F→ℕ) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    (StationaryTwoWalkSource.slotEquiv r p q (.inr (gramCorePathNewSlotEquiv side ((j,t),u)))).1=
      .inr (StationaryTwoWalkSource.edgeEquiv p q (.inr j),(gramCorePathNewSlotEquiv side ((j,t),u)).1.2) := by
  rw [StationaryTwoWalkSource.slotEquiv_new_factor,StationaryTwoWalkSource.factorEquiv_new]
  simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot_edge]

section Reader
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b c : I) (hbc : b≠c)
  (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2)
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "ep" => Fin.cast (Eq.symm (setLengths_left l b c hbc (n+1) (k+1))) p
local notation "fq" => Fin.cast (Eq.symm (setLengths_right l b c (n+1) (k+1))) q
local notation "E" => slotEquiv τ l s b c hbc (n+1) (k+1)
local notation "S" => StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q

omit [Fintype I] in
theorem freshSlot_left_circle (t u : Fin 2) :
    E (S (.inr (gramCorePathNewSlotEquiv side ((0,t),u))))=
      gramCircleSlot τ up s b ep u (gramCorePathSidePerm (side 0) t) := by
  apply readerSlot_ext
  · rw [slotEquiv_factor,newSlot_factor]
    change factorForward τ l b c hbc (n+1) (k+1)
      (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inr 0),_))=_
    rw [StationaryTwoWalkSource.edgeEquiv_new_zero]
    change (Sum.inl (⟨b,Sum.inr (ep,(gramCorePathNewSlotEquiv side ((0,t),u)).1.2)⟩ : SchurSourceProductFactor τ up))=_
    exact congrArg (fun v : Fin 4=>(Sum.inl (⟨b,Sum.inr (ep,v)⟩ : SchurSourceProductFactor τ up) : Factor τ up))
      (Fin.ext (newPort_value side 0 t u))
  · change (gramCorePathNewSlotEquiv side ((0,t),u)).2.val=0
    simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot]
    split_ifs <;> rfl

omit [Fintype I] in
theorem freshSlot_right_circle (t u : Fin 2) :
    E (S (.inr (gramCorePathNewSlotEquiv side ((1,t),u))))=
      gramCircleSlot τ up s c fq u (gramCorePathSidePerm (side 1) t) := by
  apply readerSlot_ext
  · rw [slotEquiv_factor,newSlot_factor]
    change factorForward τ l b c hbc (n+1) (k+1)
      (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inr 1),_))=_
    rw [StationaryTwoWalkSource.edgeEquiv_new_one]
    change (Sum.inl (⟨c,Sum.inr (fq,(gramCorePathNewSlotEquiv side ((1,t),u)).1.2)⟩ : SchurSourceProductFactor τ up))=_
    exact congrArg (fun v : Fin 4=>(Sum.inl (⟨c,Sum.inr (fq,v)⟩ : SchurSourceProductFactor τ up) : Factor τ up))
      (Fin.ext (newPort_value side 1 t u))
  · change (gramCorePathNewSlotEquiv side ((1,t),u)).2.val=0
    simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot]
    split_ifs <;> rfl

omit [Fintype I] in
theorem actualCleanFreshMates_of_eight (π : Equiv.Perm (Fin 2)) (U : RawPairing τ up s)
    (hf : ∀u t : Fin 2,U.val (gramCircleSlot τ up s b ep u (gramCorePathSidePerm (side 0) t))=
      gramCircleSlot τ up s c fq (π u) (gramCorePathSidePerm (side 1) t))
    (hr : ∀u t : Fin 2,U.val (gramCircleSlot τ up s c fq u (gramCorePathSidePerm (side 1) t))=
      gramCircleSlot τ up s b ep (π.symm u) (gramCorePathSidePerm (side 0) t)) :
    StationaryTwoWalkSource.CleanFreshMates (retainedDegree τ l s b c) p q side π
      ((rawPairingEquiv τ l s b c hbc (n+1) (k+1)).symm U) := by
  let Q:=(rawPairingEquiv τ l s b c hbc (n+1) (k+1)).symm U
  have hQ : rawPairingEquiv τ l s b c hbc (n+1) (k+1) Q=U:=Equiv.apply_symm_apply _ _
  intro z
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv side).surjective z
  apply (slotEquiv τ l s b c hbc (n+1) (k+1)).injective
  have hm:=rawPairingEquiv_mate τ l s b c hbc (n+1) (k+1) Q
    (S (.inr (gramCorePathNewSlotEquiv side ((j,t),u))))
  rw [hQ] at hm
  rw [←hm,gramCorePathNewRawPairing_apply]
  fin_cases j
  · change U.val (E (S (.inr (gramCorePathNewSlotEquiv side ((0,t),u)))))=
      E (S (.inr (gramCorePathNewSlotEquiv side ((1,t),π u))))
    rw [freshSlot_left_circle,freshSlot_right_circle]
    exact hf u t
  · change U.val (E (S (.inr (gramCorePathNewSlotEquiv side ((1,t),u)))))=
      E (S (.inr (gramCorePathNewSlotEquiv side ((0,t),π.symm u))))
    rw [freshSlot_right_circle,freshSlot_left_circle]
    exact hr u t

noncomputable def actualRawEraseClean (π : Equiv.Perm (Fin 2)) (U : RawPairing τ up s)
    (hnew : StationaryTwoWalkSource.CleanFreshMates (retainedDegree τ l s b c) p q side π
      ((rawPairingEquiv τ l s b c hbc (n+1) (k+1)).symm U)) :
    RawPairing τ (setLengths l b c n k) s :=
  rawPairingEquiv τ l s b c hbc n k
    (StationaryTwoWalkSource.rawEraseClean (retainedDegree τ l s b c) p q side π
      ((rawPairingEquiv τ l s b c hbc (n+1) (k+1)).symm U) hnew)

omit [Fintype I] in
theorem actualRawEraseClean_rebuild (π : Equiv.Perm (Fin 2)) (U : RawPairing τ up s)
    (hnew : StationaryTwoWalkSource.CleanFreshMates (retainedDegree τ l s b c) p q side π
      ((rawPairingEquiv τ l s b c hbc (n+1) (k+1)).symm U)) :
    rawInsert τ l s b c hbc p q side π (actualRawEraseClean τ l s b c hbc p q side π U hnew)=U := by
  unfold rawInsert actualRawEraseClean
  rw [Equiv.symm_apply_apply,StationaryTwoWalkSource.rawEraseClean_rebuild,Equiv.apply_symm_apply]

theorem normal_entered_actual_freshMates (U : RawPairing τ up s)
    (X : GeneratedLabels τ up s U d m) (hshape : ∀j,ProperHorizontalShape (τ j)) (u v : Fin 2)
    (hn : gramCircleSlot τ up s b ep u (side 0)∉largePairSlots (rawSlotMatching τ up s U)
      (mixedAngularMatching τ up s hshape))
    (hC : ∀w : Fin 2,(quotientPhysicalSupport (circleSetoid τ up s U)
      (Quotient.mk _ (.inr (.inl ⟨b,(ep,w)⟩)))).card=2)
    (hm : U.val (gramCircleSlot τ up s b ep u (side 0))=gramCircleSlot τ up s c fq v (side 1)) :
    StationaryTwoWalkSource.CleanFreshMates (retainedDegree τ l s b c) p q side (Equiv.swap u v)
      ((rawPairingEquiv τ l s b c hbc (n+1) (k+1)).symm U) := by
  have h8:=normal_gram_entered_clean_cell τ up s hshape U
    (GeneratedLabels.mixedAngular_no_common τ up s U X hshape) b c ep fq
    (fun h=>hbc (congrArg Sigma.fst h)) u v (side 0) (side 1) hn hC hm
  exact actualCleanFreshMates_of_eight τ l s b c hbc p q side (Equiv.swap u v) U h8.1 h8.2
end Reader
end TwoWalk
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
