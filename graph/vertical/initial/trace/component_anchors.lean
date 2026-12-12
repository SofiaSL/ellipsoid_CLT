import graph.vertical.initial.full.trace
import graph.vertical.initial.forced_trace_seed

/-! # Every completed component starts at a trace seed or actual cut slot

The global anchor is a literal trace circle, whose mate is forced when it
is regular. Re-rooting the proved connected network there removes any free
root target address from the geometric component-cover statement.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

abbrev TraceComponent {K : ℕ} (τ : Fin K → FramedShape)
    (D : Finset (NetworkVertex τ)) :=
  TraceCut.Component (NetworkAdjacent τ) (fun _ _ h => networkAdjacent_symm τ h) D

abbrev traceComponentSetoid {K : ℕ} (τ : Fin K → FramedShape)
    (D : Finset (NetworkVertex τ)) :=
  TraceCut.componentSetoid (NetworkAdjacent τ) (fun _ _ h => networkAdjacent_symm τ h) D

theorem network_connected_from_trace_zero {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0 < K) (hshape : ∀ b,ProperHorizontalShape (τ b)) (x : NetworkVertex τ) :
    Relation.ReflTransGen (NetworkAdjacent τ) (Sum.inr (Sum.inr ⟨0,hK⟩)) x := by
  have hstep : NetworkAdjacent τ (Sum.inr (Sum.inr ⟨0,hK⟩))
      (Sum.inl (Sum.inr ⟨0,hK⟩)) := NetworkIncidence.traceRight ⟨0,hK⟩
  exact (Relation.ReflTransGen.single hstep).trans (network_connected τ hK hshape x)

/-- The alternative to a cut boundary is the literal trace-zero fiber,
not an arbitrarily supplied target-slot seed. -/
theorem trace_component_has_anchor {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0 < K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (D : Finset (NetworkVertex τ)) (C : TraceComponent τ D) :
    ∃ a : TraceCut.Retained D,
      Quotient.mk (traceComponentSetoid τ D) a=C ∧
      (a.val=Sum.inr (Sum.inr ⟨0,hK⟩) ∨ ∃ d∈D,NetworkAdjacent τ d a.val) := by
  induction C using Quotient.inductionOn with
  | h x =>
    obtain ⟨a,ha,hpath⟩ := TraceCut.exists_component_start D (Sum.inr (Sum.inr ⟨0,hK⟩))
      (network_connected_from_trace_zero τ hK hshape x.val) x.property
    exact ⟨a,Quotient.sound hpath,ha⟩

/-- Every physical cut edge in the component cover has an exact original
Fourier-slot witness. No surrogate graph edge is introduced. -/
theorem networkAdjacent_iff_actual_slot {K : ℕ} (τ : Fin K → FramedShape)
    (x y : NetworkVertex τ) :
    NetworkAdjacent τ x y ↔ ∃ z : RootSkeleton.FullSlots τ,
      (x=Sum.inl (slotRow τ z) ∧ y=Sum.inr (slotCircle τ z)) ∨
      (x=Sum.inr (slotCircle τ z) ∧ y=Sum.inl (slotRow τ z)) := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      constructor
      · exact False.elim
      · rintro ⟨z,hz⟩
        rcases hz with ⟨_,he⟩ | ⟨he,_⟩ <;> cases he
    | inr c =>
      constructor
      · intro h
        obtain ⟨z,hr,hc⟩ := networkIncidence_exists_slot τ h
        exact ⟨z,Or.inl ⟨congrArg Sum.inl hr.symm,congrArg Sum.inr hc.symm⟩⟩
      · rintro ⟨z,hz⟩
        rcases hz with ⟨hr,hc⟩ | ⟨he,_⟩
        · have h := networkIncidence_actual_slot τ z
          rw [←Sum.inl.inj hr,←Sum.inr.inj hc] at h
          exact h
        · cases he
  | inr c =>
    cases y with
    | inl a =>
      constructor
      · intro h
        obtain ⟨z,hr,hc⟩ := networkIncidence_exists_slot τ h
        exact ⟨z,Or.inr ⟨congrArg Sum.inr hc.symm,congrArg Sum.inl hr.symm⟩⟩
      · rintro ⟨z,hz⟩
        rcases hz with ⟨he,_⟩ | ⟨hc,hr⟩
        · cases he
        · have h := networkIncidence_actual_slot τ z
          rw [←Sum.inl.inj hr,←Sum.inr.inj hc] at h
          exact h
    | inr d =>
      constructor
      · exact False.elim
      · rintro ⟨z,hz⟩
        rcases hz with ⟨he,_⟩ | ⟨_,he⟩ <;> cases he

theorem trace_component_has_actual_slot_anchor {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0 < K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (D : Finset (NetworkVertex τ)) (C : TraceComponent τ D) :
    ∃ a : TraceCut.Retained D,
      Quotient.mk (traceComponentSetoid τ D) a=C ∧
      (a.val=Sum.inr (Sum.inr ⟨0,hK⟩) ∨
        ∃ d∈D,∃ z : RootSkeleton.FullSlots τ,
          (d=Sum.inl (slotRow τ z) ∧ a.val=Sum.inr (slotCircle τ z)) ∨
          (d=Sum.inr (slotCircle τ z) ∧ a.val=Sum.inl (slotRow τ z))) := by
  obtain ⟨a,ha,hanchor⟩ := trace_component_has_anchor τ hK hshape D C
  refine ⟨a,ha,?_⟩
  rcases hanchor with htrace | ⟨d,hd,hda⟩
  · exact Or.inl htrace
  · exact Or.inr ⟨d,hd,(networkAdjacent_iff_actual_slot τ d a.val).mp hda⟩

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
