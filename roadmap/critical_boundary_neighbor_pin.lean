import roadmap.critical_escape_anchor_price

/-! # Prescribed labels adjacent to an exterior column of a Fourier table -/

namespace EllipsoidFitting.Graph.HorizontalPins

/-- At the unique incidence of some exterior column there is either a prescribed row,
or that row also meets a prescribed column. -/
def HasBoundaryNeighborPin {a b d m : ℕ} (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (F : FourierIndex d m) : Prop :=
  ∃ e r, isExteriorColumn F e ∧ 0 < (F r e).val ∧
    ((∃ k, P k = r) ∨ ∃ k, 0 < (F r (Q k)).val)

end EllipsoidFitting.Graph.HorizontalPins
