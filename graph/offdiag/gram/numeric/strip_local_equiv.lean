import graph.finite.strip
import graph.offdiag.gram.numeric.dirty_step_metadata

/-! # A genuine clean-or-dirty local strip equivalence

The actual original edge determines the branch. Restriction to the
preserved least-label predicate turns each real enabled/long primitive
into a scheduled unit step; complementary literal statuses are then
combined. Neither a branch symbol nor a cyclic chart is stored.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {N : ℕ} (r i : Fin N)

private theorem cleanStep_source_iff (X : GramNumericStripState N r) :
    (X.allowed i ∧ X.clean i) ↔
      (GramNumericCleanStepEnabled i X ∧ X.representative i = i) := by
  rw [X.cleanStepEnabled_iff]
  change ((X.representative i = i ∧ 2 < X.physicalLength i) ∧ X.clean i) ↔ _
  tauto

private theorem cleanStep_target_iff (X : GramNumericStripState N r) :
    (GramNumericCleanStepLong i X ∧ X.representative i = i) ↔
      (0 < X.unit i ∧ X.clean i) := by
  rw [X.cleanStepLong_iff,X.unit_pos_iff]
  tauto

private theorem dirtyStep_source_iff (X : GramNumericStripState N r) :
    (X.allowed i ∧ ¬ X.clean i) ↔
      (GramNumericDirtyStepEnabled i X ∧ X.representative i = i) := by
  rw [X.dirtyStepEnabled_iff]
  change ((X.representative i = i ∧ 2 < X.physicalLength i) ∧ ¬ X.clean i) ↔ _
  tauto

private theorem dirtyStep_target_iff (X : GramNumericStripState N r) :
    (GramNumericDirtyStepLong i X ∧ X.representative i = i) ↔
      (0 < X.unit i ∧ ¬ X.clean i) := by
  rw [X.dirtyStepLong_iff,X.unit_pos_iff]
  tauto

noncomputable def gramNumericCleanScheduledStepEquiv :
    (Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i ∧ X.clean i}) ≃
      {X : GramNumericStripState N r // 0 < X.unit i ∧ X.clean i} :=
  FiniteStripLocal.refinementCongr
    (GramNumericCleanStepEnabled i) (GramNumericCleanStepLong i)
    (fun X => X.representative i = i)
    (fun X => X.allowed i ∧ X.clean i) (fun X => 0 < X.unit i ∧ X.clean i)
    (gramNumericCleanStripStepEquiv r i)
    (fun u => Iff.of_eq (congrArg (fun j : Fin N => j=i)
      (gramNumericCleanStripStepRead_representative r i u i)))
    (cleanStep_source_iff r i) (cleanStep_target_iff r i)

noncomputable def gramNumericDirtyScheduledStepEquiv :
    (Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i ∧ ¬ X.clean i}) ≃
      {X : GramNumericStripState N r // 0 < X.unit i ∧ ¬ X.clean i} :=
  FiniteStripLocal.refinementCongr
    (GramNumericDirtyStepEnabled i) (GramNumericDirtyStepLong i)
    (fun X => X.representative i = i)
    (fun X => X.allowed i ∧ ¬ X.clean i) (fun X => 0 < X.unit i ∧ ¬ X.clean i)
    (gramNumericDirtyStripStepEquiv r i)
    (fun u => Iff.of_eq (congrArg (fun j : Fin N => j=i)
      (gramNumericDirtyStripStepRead_representative r i u i)))
    (dirtyStep_source_iff r i) (dirtyStep_target_iff r i)

 theorem gramNumericCleanScheduledStepEquiv_val
    (u : Equiv.Perm (Fin 2) ×
      {X : GramNumericStripState N r // X.allowed i ∧ X.clean i}) :
    (gramNumericCleanScheduledStepEquiv r i u).val =
      (gramNumericCleanStripStepRead r i
        (u.1,⟨u.2.val,((cleanStep_source_iff r i u.2.val).mp u.2.property).1⟩)).val := by
  exact FiniteStripLocal.refinementCongr_val
    (GramNumericCleanStepEnabled i) (GramNumericCleanStepLong i)
    (fun X : GramNumericStripState N r => X.representative i = i)
    (fun X => X.allowed i ∧ X.clean i) (fun X => 0 < X.unit i ∧ X.clean i)
    (gramNumericCleanStripStepEquiv r i)
    (fun v => Iff.of_eq (congrArg (fun j : Fin N => j=i)
      (gramNumericCleanStripStepRead_representative r i v i)))
    (cleanStep_source_iff r i) (cleanStep_target_iff r i) u

 theorem gramNumericDirtyScheduledStepEquiv_val
    (u : Equiv.Perm (Fin 2) ×
      {X : GramNumericStripState N r // X.allowed i ∧ ¬ X.clean i}) :
    (gramNumericDirtyScheduledStepEquiv r i u).val =
      (gramNumericDirtyStripStepRead r i
        (u.1,⟨u.2.val,((dirtyStep_source_iff r i u.2.val).mp u.2.property).1⟩)).val := by
  exact FiniteStripLocal.refinementCongr_val
    (GramNumericDirtyStepEnabled i) (GramNumericDirtyStepLong i)
    (fun X : GramNumericStripState N r => X.representative i = i)
    (fun X => X.allowed i ∧ ¬ X.clean i) (fun X => 0 < X.unit i ∧ ¬ X.clean i)
    (gramNumericDirtyStripStepEquiv r i)
    (fun v => Iff.of_eq (congrArg (fun j : Fin N => j=i)
      (gramNumericDirtyStripStepRead_representative r i v i)))
    (dirtyStep_source_iff r i) (dirtyStep_target_iff r i) u

noncomputable def gramNumericActualStripStepEquiv :
    (Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) ≃
      {X : GramNumericStripState N r // 0 < X.unit i} :=
  FiniteStripLocal.casesEquiv (fun X : GramNumericStripState N r => X.allowed i) (fun X => 0 < X.unit i)
    (fun X => X.clean i) (gramNumericCleanScheduledStepEquiv r i)
      (gramNumericDirtyScheduledStepEquiv r i)

 theorem gramNumericActualStripStepEquiv_val_clean
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i})
    (hc : u.2.val.clean i) :
    (gramNumericActualStripStepEquiv r i u).val =
      (gramNumericCleanStripStepRead r i
        (u.1,⟨u.2.val,(u.2.val.cleanStepEnabled_iff i).mpr ⟨hc,u.2.property.2⟩⟩)).val := by
  exact (FiniteStripLocal.casesEquiv_val_pos
    (fun X : GramNumericStripState N r => X.allowed i) (fun X => 0 < X.unit i)
    (fun X => X.clean i) (gramNumericCleanScheduledStepEquiv r i)
    (gramNumericDirtyScheduledStepEquiv r i) u hc).trans
      (gramNumericCleanScheduledStepEquiv_val r i (u.1,⟨u.2.val,u.2.property,hc⟩))

 theorem gramNumericActualStripStepEquiv_val_dirty
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i})
    (hc : ¬ u.2.val.clean i) :
    (gramNumericActualStripStepEquiv r i u).val =
      (gramNumericDirtyStripStepRead r i
        (u.1,⟨u.2.val,(u.2.val.dirtyStepEnabled_iff i).mpr ⟨hc,u.2.property.2⟩⟩)).val := by
  exact (FiniteStripLocal.casesEquiv_val_neg
    (fun X : GramNumericStripState N r => X.allowed i) (fun X => 0 < X.unit i)
    (fun X => X.clean i) (gramNumericCleanScheduledStepEquiv r i)
    (gramNumericDirtyScheduledStepEquiv r i) u hc).trans
      (gramNumericDirtyScheduledStepEquiv_val r i (u.1,⟨u.2.val,u.2.property,hc⟩))

 theorem gramNumericActualStripStepEquiv_unit
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) (j : Fin N) :
    (gramNumericActualStripStepEquiv r i u).val.unit j =
      u.2.val.unit j + if i=j then 1 else 0 := by
  by_cases hc : u.2.val.clean i
  · exact (congrArg (fun X : GramNumericStripState N r => X.unit j)
      (gramNumericActualStripStepEquiv_val_clean r i u hc)).trans
        (gramNumericCleanStripStepRead_unit r i _ j u.2.property.1)
  · exact (congrArg (fun X : GramNumericStripState N r => X.unit j)
      (gramNumericActualStripStepEquiv_val_dirty r i u hc)).trans
        (gramNumericDirtyStripStepRead_unit r i _ j u.2.property.1)

 theorem gramNumericActualStripStepEquiv_allowed_iff
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) (j : Fin N) :
    (gramNumericActualStripStepEquiv r i u).val.allowed j ↔ u.2.val.allowed j := by
  by_cases hc : u.2.val.clean i
  · exact (Iff.of_eq (congrArg (fun X : GramNumericStripState N r => X.allowed j)
      (gramNumericActualStripStepEquiv_val_clean r i u hc))).trans
        (gramNumericCleanStripStepRead_allowed_iff r i _ j)
  · exact (Iff.of_eq (congrArg (fun X : GramNumericStripState N r => X.allowed j)
      (gramNumericActualStripStepEquiv_val_dirty r i u hc))).trans
        (gramNumericDirtyStripStepRead_allowed_iff r i _ j)

 theorem gramNumericActualStripStepEquiv_clean_iff
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) (j : Fin N) :
    (gramNumericActualStripStepEquiv r i u).val.clean j ↔ u.2.val.clean j := by
  by_cases hc : u.2.val.clean i
  · exact (Iff.of_eq (congrArg (fun X : GramNumericStripState N r => X.clean j)
      (gramNumericActualStripStepEquiv_val_clean r i u hc))).trans
        (gramNumericCleanStripStepRead_clean_iff r i _ j)
  · exact (Iff.of_eq (congrArg (fun X : GramNumericStripState N r => X.clean j)
      (gramNumericActualStripStepEquiv_val_dirty r i u hc))).trans
        (gramNumericDirtyStripStepRead_clean_iff r i _ j)

 theorem gramNumericActualStripStepEquiv_deficit
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) :
    (gramNumericActualStripStepEquiv r i u).val.deficit = u.2.val.deficit := by
  by_cases hc : u.2.val.clean i
  · exact (congrArg (fun X : GramNumericStripState N r => X.deficit)
      (gramNumericActualStripStepEquiv_val_clean r i u hc)).trans
        (gramNumericCleanStripStepRead_deficit r i _)
  · exact (congrArg (fun X : GramNumericStripState N r => X.deficit)
      (gramNumericActualStripStepEquiv_val_dirty r i u hc)).trans
        (gramNumericDirtyStripStepRead_deficit r i _)

 theorem gramNumericActualStripStepEquiv_index
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) :
    (gramNumericActualStripStepEquiv r i u).val.index =
      u.2.val.index + if u.2.val.clean i then 2 else 1 := by
  by_cases hc : u.2.val.clean i
  · have h := (congrArg (fun X : GramNumericStripState N r => X.index)
      (gramNumericActualStripStepEquiv_val_clean r i u hc)).trans
        (gramNumericCleanStripStepRead_index r i _)
    simpa only [ite_eq_left hc] using h
  · have h := (congrArg (fun X : GramNumericStripState N r => X.index)
      (gramNumericActualStripStepEquiv_val_dirty r i u hc)).trans
        (gramNumericDirtyStripStepRead_index r i _)
    simpa only [ite_eq_right hc] using h

end
end EllipsoidFitting.Graph.CompressedLiftGram
