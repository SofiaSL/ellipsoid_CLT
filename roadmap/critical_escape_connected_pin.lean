import roadmap.critical_profile_incidence

/-! # An exceptional label in a group meeting two distinct partners

If every vertex in a connected horizontal group is regular, the Wick
matching gives the same partner throughout that group. Any two different
neighbors therefore force a native row or column pin. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C flip : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

/-- Two groups occur together on an exceptional physical row or column. -/
def ShareNativePin {r c : ℕ} (M : PinMembership r c) (u v : ProfileGroup) : Prop :=
  (∃ i, u ∈ M.rows i ∧ v ∈ M.rows i) ∨ ∃ j, u ∈ M.cols j ∧ v ∈ M.cols j

open private slot_groups from graph.polynomial.horizontal.chain_pairs

/-- If a connected group has a pin, every group meeting it shares a pin with
it. The Wick mate propagates the partner across each regular vertex up to
the first exceptional vertex along a path. -/
theorem shareNativePin_of_neighbor (h : recoveredPatternSector ts C flip p)
    (W : OverlapWickWitness p) (u v : ProfileGroup) (huv : u ≠ v)
    (x : ChainGroupVertex (p:=p) flip u) (hx : v ∈ chainVertexGroups flip x.val)
    (hp : 0 < rowCount (nativePinMembership (p:=p) flip) u + colCount (nativePinMembership (p:=p) flip) u) :
    ShareNativePin (nativePinMembership (p:=p) flip) u v := by
  let M := nativePinMembership (p:=p) flip
  by_contra hno
  have hreg (a : ChainGroupVertex (p:=p) flip u) (hv : v ∈ chainVertexGroups flip a.val) :
      (chainVertexGroups flip a.val).card ≤ 2 := by
    by_contra! hg
    rcases a with ⟨s|t,hu⟩
    · obtain ⟨i,hi⟩ := (numberedClasses_range (nativeRowGroups (p:=p) flip) s).mpr hg
      apply hno; left; refine ⟨i,?_⟩
      change u ∈ nativeRowGroups flip (numberedClasses (nativeRowGroups (p:=p) flip) i) ∧ _
      simpa only [nativePinMembership,hi] using And.intro hu hv
    · obtain ⟨i,hi⟩ := (numberedClasses_range (nativeColGroups (p:=p) flip) t).mpr hg
      apply hno; right; refine ⟨i,?_⟩
      change u ∈ nativeColGroups flip (numberedClasses (nativeColGroups (p:=p) flip) i) ∧ _
      simpa only [nativePinMembership,hi] using And.intro hu hv
  have step {a b : ChainGroupVertex (p:=p) flip u}
      (hv : v ∈ chainVertexGroups flip a.val) (hab : ChainGroupAdjacent flip u a b) :
      v ∈ chainVertexGroups flip b.val := by
    obtain ⟨s,hg,he⟩ := hab
    have ha : a.val = .inl (chainRow s) ∨ a.val = .inr (chainColumn s) := he.elim (fun z => Or.inl z.1) (fun z => Or.inr z.2)
    have heq := chainSlot_regular_groups h W s a.val ha (hreg a hv)
    rw [heq, hg, Finset.mem_insert, Finset.mem_singleton] at hv
    have hm := hv.resolve_left huv.symm
    have hb := slot_groups (p:=p) (flip:=flip) (W.mate s)
    rw [show chainRow (p:=p) (W.mate s) = chainRow s from W.mate_square_class s,
      show chainColumn (p:=p) (W.mate s) = chainColumn s from W.mate_circle_class s] at hb
    rw [hm]
    rcases he with hl|hr
    · rw [hl.2]; exact hb.2
    · rw [hr.1]; exact hb.1
  obtain ⟨o,ho⟩ := chainGroup_connected (p:=p) flip u
  have hos : ∀ (a : ChainGroupVertex (p:=p) flip u), v ∈ chainVertexGroups flip a.val →
      v ∈ chainVertexGroups flip o.val := by
    intro a
    induction ho a with
    | refl => exact id
    | tail _ hab ih => exact fun hv => ih (step hv (chainGroupAdjacent_symm flip u hab))
  have hall (a : ChainGroupVertex (p:=p) flip u) : v ∈ chainVertexGroups flip a.val := by
    induction ho a with
    | refl => exact hos x hx
    | tail _ hab ih => exact step ih hab
  have hlarge : ∃ a : ChainGroupVertex (p:=p) flip u, 3 ≤ (chainVertexGroups flip a.val).card := by
    change 0 < Fintype.card (M.Rows u) + Fintype.card (M.Cols u) at hp
    rcases Nat.add_pos_iff_pos_or_pos.mp hp with hrow|hcol
    · obtain ⟨⟨i,hi⟩⟩ := Fintype.card_pos_iff.mp hrow
      exact ⟨⟨.inl (numberedClasses (nativeRowGroups (p:=p) flip) i),hi⟩,
        (numberedClasses_range (nativeRowGroups (p:=p) flip) _).mp ⟨i,rfl⟩⟩
    · obtain ⟨⟨i,hi⟩⟩ := Fintype.card_pos_iff.mp hcol
      exact ⟨⟨.inr (numberedClasses (nativeColGroups (p:=p) flip) i),hi⟩,
        (numberedClasses_range (nativeColGroups (p:=p) flip) _).mp ⟨i,rfl⟩⟩
  obtain ⟨a,ha⟩ := hlarge
  have := hreg a (hall a)
  omega

/-- A connected group meeting two distinct other groups contains an exceptional
row or column of the original overlap pattern. -/
theorem chainGroup_has_pin_of_neighbors (h : recoveredPatternSector ts C flip p)
    (W : OverlapWickWitness p) (u : Fin 4 × Bool) (x y : ChainGroupVertex (p:=p) flip u)
    (v w : Fin 4 × Bool) (hv : v ∈ chainVertexGroups flip x.val) (hw : w ∈ chainVertexGroups flip y.val)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    1 ≤ rowCount (nativePinMembership (p:=p) flip) u + colCount (nativePinMembership (p:=p) flip) u := by
  let M := nativePinMembership (p:=p) flip
  by_contra hzero
  have hreg (g : ChainGroupVertex (p:=p) flip u) : (chainVertexGroups flip g.val).card ≤ 2 := by
    by_contra! hg
    rcases g with ⟨r|t,hm⟩
    · obtain ⟨i,hi⟩ := (numberedClasses_range (nativeRowGroups (p:=p) flip) r).mpr hg
      have hmem : u ∈ M.rows i := by
        change u ∈ nativeRowGroups flip (numberedClasses (nativeRowGroups (p:=p) flip) i)
        rwa [hi]
      have hpos : 0 < Fintype.card (M.Rows u) := Fintype.card_pos_iff.mpr ⟨⟨i,hmem⟩⟩
      change ¬ 1 ≤ rowCount M u + colCount M u at hzero
      change 0 < rowCount M u at hpos
      omega
    · obtain ⟨i,hi⟩ := (numberedClasses_range (nativeColGroups (p:=p) flip) t).mpr hg
      have hmem : u ∈ M.cols i := by
        change u ∈ nativeColGroups flip (numberedClasses (nativeColGroups (p:=p) flip) i)
        rwa [hi]
      have hpos : 0 < Fintype.card (M.Cols u) := Fintype.card_pos_iff.mpr ⟨⟨i,hmem⟩⟩
      change ¬ 1 ≤ rowCount M u + colCount M u at hzero
      change 0 < colCount M u at hpos
      omega
  obtain ⟨root,hroot⟩ := chainGroup_connected (p:=p) flip u
  have hconst (a : ChainGroupVertex (p:=p) flip u) : chainVertexGroups flip root.val = chainVertexGroups flip a.val := by
    have hp := hroot a
    induction hp with
    | refl => rfl
    | tail _ hs ih =>
      rcases hs with ⟨slot,_,hadj⟩
      exact ih.trans (chain_component_same_groups h W (.single ⟨hreg _,hreg _,slot,hadj⟩))
  have hsub : ({u,v,w} : Finset (Fin 4 × Bool)) ⊆ chainVertexGroups flip x.val := by
    refine Finset.insert_subset x.property (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr ?_))
    simpa only [← hconst x, hconst y] using hw
  have hcard := Finset.card_le_card hsub
  simp [huv,huw,hvw] at hcard
  have := hreg x
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof
