import roadmap.critical_source_contacts

/-! # Wick partners at physical columns of bounded multiplicity

The Hermite slots of an interior column occur twice. Pairing both with
one other group excludes a third group unless a fourth is also present.
Two unit boundary groups likewise cannot pair in a three-group column.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion ActualMixedCollision CorePhysical HorizontalPins HorizontalChainMoments
open private slot_groups from graph.polynomial.horizontal.chain_pairs

private abbrev PhysColumnSlots {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} (flip : Fin c → Bool) (u : Fin c × Bool) (z : Quotient p.circle) :=
  {s : FourierSlotOccurrence (Shapes ts) // chainSlotGroup flip s=u ∧ chainColumn (p:=p) s=z}

private theorem column_pair_at_capacity {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (u g : Fin c × Bool) (z : Quotient p.circle)
    (nonempty : Nonempty (PhysColumnSlots flip u z))
    (size : Nat.card (PhysColumnSlots flip g z)≤ Nat.card (PhysColumnSlots flip u z))
    (partner : ∀a : PhysColumnSlots flip u z,chainSlotGroup flip (W.mate a.val)=g)
    (exc : 3≤(chainVertexGroups flip (.inr z : ChainVertex p)).card) :
    4≤(chainVertexGroups flip (.inr z : ChainVertex p)).card := by
  let D := chainVertexGroups flip (.inr z : ChainVertex p)
  let U := PhysColumnSlots (p:=p) flip u z
  let G := PhysColumnSlots (p:=p) flip g z
  let send (x : U) : G := ⟨W.mate x.val,partner x,(W.mate_circle_class x.val).trans x.property.2⟩
  have inj : Function.Injective send := fun _ _ he => Subtype.ext (W.mate.injective (congrArg Subtype.val he))
  have inv (x : G) : chainSlotGroup flip (W.mate x.val)=u := by
    obtain ⟨s,hs⟩ := (inj.bijective_of_nat_card_le size).2 x
    subst x
    exact (congrArg (chainSlotGroup flip) (W.mate_involutive s.val)).trans s.property.1
  obtain ⟨x⟩ := nonempty
  have mem {v} (s : PhysColumnSlots flip v z) : v∈D := by
    have hm := (slot_groups (p:=p) (flip:=flip) s.val).2
    rwa [s.property.1,s.property.2] at hm
  have xy : u≠g := fun he => (recoveredPatternSector_mate_group_ne h W x.val)
    ((partner x).trans (he.symm.trans x.property.1.symm))
  have extra : ∃v∈D,v≠u ∧ v≠g := by
    by_contra! hn
    have sub : D⊆{u,g} := fun v hv => by
      by_cases h : v=u
      · simp [h]
      · simp [hn v hv h]
    have hc := (Finset.card_le_card sub).trans Finset.card_le_two
    change 3≤ D.card at exc
    omega
  obtain ⟨v,hv,hvu,hvg⟩ := extra
  obtain ⟨⟨k,b⟩,hcol,group⟩ := (mem_vertexGroups ..).mp hv
  obtain ⟨a,ha⟩ := Cactus.encode_circle_not_isolated (ts k) b
  let s : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,a,b⟩,⟨0,Nat.pos_of_ne_zero ha⟩⟩
  let q := chainSlotGroup flip (W.mate s)
  have cell : chainColumn (p:=p) (W.mate s)=z := (W.mate_circle_class s).trans hcol
  have qv : q≠v := fun hq => recoveredPatternSector_mate_group_ne h W s (hq.trans group.symm)
  have qu : q≠u := by
    intro hq
    have H := partner ⟨W.mate s,hq,cell⟩
    rw [W.mate_involutive] at H
    exact hvg (group.symm.trans H)
  have qg : q≠g := by
    intro hq
    have H := inv ⟨W.mate s,hq,cell⟩
    rw [W.mate_involutive] at H
    exact hvu (group.symm.trans H)
  have S : ({q,v,u,g}:Finset (Fin c × Bool))⊆D :=
    Finset.insert_subset (mem (v:=q) ⟨W.mate s,rfl,cell⟩)
      (Finset.insert_subset hv (Finset.insert_subset (mem x) (Finset.singleton_subset_iff.mpr (mem (send x)))))
  simpa [qv,qu,qg,hvu,hvg,xy] using Finset.card_le_card S

/-- Once the two slots at a physical column of a group both mate with
one and the same other group, that pair has consumed both groups there.
Every further incident group requires a fourth distinct group. -/
theorem saturated_column_pair {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (u g : Fin c × Bool) (z : Quotient p.circle)
    (two : 2≤ Nat.card (PhysColumnSlots flip u z))
    (partner : ∀a : PhysColumnSlots flip u z,chainSlotGroup flip (W.mate a.val)=g)
    (exc : 3≤(chainVertexGroups flip (.inr z : ChainVertex p)).card) :
    4≤(chainVertexGroups flip (.inr z : ChainVertex p)).card := by
  apply column_pair_at_capacity h W u g z _ ((recoveredPatternSector_group_column_slots_le_two h g z).trans two) partner exc
  exact (Nat.card_pos_iff.mp (by omega : 0< Nat.card (PhysColumnSlots flip u z))).1

/-- A single internal circle of any original tree already contributes
two different slots at its physical coordinate. -/
theorem source_interior_pair_forces_four {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (k : Fin (c*(n+2))) (b : Fin (Shapes ts k).circles)
    (hL : b≠(Shapes ts k).left) (hR : b≠(Shapes ts k).right)
    (g : Fin c × Bool)
    (mates : ∀s : FourierSlotOccurrence (Shapes ts),chainSlotGroup flip s=horizontalChainGroup flip k →
      chainSlotGroup flip (W.mate s)=g)
    (three : 3≤(chainVertexGroups flip (.inr (Quotient.mk p.circle ⟨k,b⟩) : ChainVertex p)).card) :
    4≤(chainVertexGroups flip (.inr (Quotient.mk p.circle ⟨k,b⟩) : ChainVertex p)).card := by
  apply saturated_column_pair h W _ g _ _ (fun s => mates s.val s.property.1) three
  let enc (x : ColumnSlot ts ⟨k,b⟩) : PhysColumnSlots (p:=p) flip (horizontalChainGroup flip k) (Quotient.mk p.circle ⟨k,b⟩) :=
    ⟨⟨⟨k,x.1,b⟩,x.2⟩,rfl,rfl⟩
  have hinj : Function.Injective enc := by
    rintro ⟨a,x⟩ ⟨q,y⟩ he
    have ar : a=q := Fin.ext (congrArg (fun s => s.val.1.2.1.val) he)
    subst q
    congr 1
    exact Fin.ext (congrArg (fun s => s.val.2.val) he)
  have size := Nat.card_le_card_of_injective enc hinj
  rwa [columnSlot_card,ite_eq_right (fun hh => hh.elim hL hR)] at size
open private filtered_column_card from graph.polynomial.horizontal.chain

/-- If a column occurs only at a specified original tree address in its
group, its native quotient multiplicity is the column degree of that tree. -/
theorem unique_column_slot_count {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} (flip : Fin c → Bool) (u : Fin c × Bool)
    (a : CircleOccurrence (Shapes ts))
    (hu : horizontalChainGroup flip a.1=u)
    (unique : ∀v : CircleOccurrence (Shapes ts),horizontalChainGroup flip v.1=u →
      Quotient.mk p.circle v=Quotient.mk p.circle a → v=a) :
    Nat.card (PhysColumnSlots flip u (Quotient.mk p.circle a))=
      if a.2=(Shapes ts a.1).left ∨ a.2=(Shapes ts a.1).right then 1 else 2 := by
  let P (v : CircleOccurrence (Shapes ts)) :=
    horizontalChainGroup flip v.1=u ∧ Quotient.mk p.circle v=Quotient.mk p.circle a
  change Nat.card {s : FourierSlotOccurrence (Shapes ts) // P (slotCircle ts s)}=_
  rw [filtered_column_card ts P,Finset.sum_eq_single a,ite_eq_left (show P a from ⟨hu,rfl⟩)]
  · exact columnSlot_card ts a
  · intro v _ hv
    exact ite_eq_right (fun h => hv (unique v h.1 h.2))
  · simp

/-- A source position carries its physical boundary once. -/
theorem source_boundary_slot_count {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} (flip : Fin c → Bool)
    (k : Fin (c*(n+2))) (i : Fin c) (hk : horizontalChainGroup flip k=(i,true))
    (b : Fin (Shapes ts k).circles) (boundary : b=(Shapes ts k).left ∨ b=(Shapes ts k).right)
    (one : ∀j,horizontalChainGroup flip j=(i,true) → j=k) :
    Nat.card (PhysColumnSlots flip (i,true) (Quotient.mk p.circle ⟨k,b⟩))=1 := by
  have uniq (v : CircleOccurrence (Shapes ts)) (hg : horizontalChainGroup flip v.1=(i,true))
      (he : Quotient.mk p.circle v=Quotient.mk p.circle ⟨k,b⟩) : v=⟨k,b⟩ := by
    obtain ⟨j,w⟩ := v
    have eq := one j hg
    subst j
    exact congrArg (Sigma.mk k) (p.circle_injective k w b (Quotient.exact he))
  simpa only [ite_eq_left boundary] using unique_column_slot_count flip (i,true) ⟨k,b⟩ hk uniq

/-- At an exceptional column shared by two groups of degree one,
their two unique slots cannot pair together if there are only three
groups at that column. -/
theorem three_groups_unit_slots_do_not_pair {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (u g : Fin c × Bool) (z : Quotient p.circle) (s : PhysColumnSlots flip u z)
    (one : Nat.card (PhysColumnSlots flip u z)=1)
    (one' : Nat.card (PhysColumnSlots flip g z)≤1)
    (three : (chainVertexGroups flip (.inr z : ChainVertex p)).card=3) :
    chainSlotGroup flip (W.mate s.val)≠g := by
  intro bad
  have eq (v : PhysColumnSlots flip u z) : v=s := by
    have h1 : Fintype.card (PhysColumnSlots flip u z)≤1 := by simpa only [←Nat.card_eq_fintype_card] using one.le
    exact Fintype.card_le_one_iff.mp h1 v s
  have H := column_pair_at_capacity h W u g z ⟨s⟩ (one'.trans one.ge) (fun v => by rw [eq v];exact bad) three.ge
  omega
/-- In a diagram whose columns have group multiplicity at most three,
an internally paired source column has no third incident group. -/
theorem source_interior_only_partners {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (k : Fin (c*(n+2))) (b : Fin (Shapes ts k).circles)
    (hL : b≠(Shapes ts k).left) (hR : b≠(Shapes ts k).right)
    (g : Fin c × Bool)
    (mates : ∀s : FourierSlotOccurrence (Shapes ts),chainSlotGroup flip s=horizontalChainGroup flip k →
      chainSlotGroup flip (W.mate s)=g)
    (small : (chainVertexGroups flip (.inr (Quotient.mk p.circle ⟨k,b⟩) : ChainVertex p)).card≤3) :
    chainVertexGroups flip (.inr (Quotient.mk p.circle ⟨k,b⟩) : ChainVertex p)={horizontalChainGroup flip k,g} := by
  obtain ⟨a,ha⟩ := Cactus.encode_circle_not_isolated (ts k) b
  let s : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,a,b⟩,⟨0,Nat.pos_of_ne_zero ha⟩⟩
  have m := mates s rfl
  have hreg : (chainVertexGroups flip (.inr (Quotient.mk p.circle ⟨k,b⟩) : ChainVertex p)).card≤2 := by
    by_contra! hex
    have large := source_interior_pair_forces_four h W k b hL hR g mates hex
    omega
  simpa only [m] using chainSlot_regular_groups h W s _ (Or.inr rfl) hreg
/-- Across an actual common boundary of two singleton groups the two
exterior slots cannot mate when a third group also occupies that
coordinate and its multiplicity is at most three. -/
theorem exterior_source_neighbors_cannot_pair {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {C flip : Fin c → Bool}
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (k l : Fin (c*(n+2))) (i j : Fin c) (hk : horizontalChainGroup flip k=(i,true))
    (hl : horizontalChainGroup flip l=(j,true)) (b : Fin (Shapes ts k).circles) (x : Fin (Shapes ts l).circles)
    (hb : b=(Shapes ts k).left ∨ b=(Shapes ts k).right) (hx : x=(Shapes ts l).left ∨ x=(Shapes ts l).right)
    (glue : Quotient.mk p.circle ⟨k,b⟩=Quotient.mk p.circle ⟨l,x⟩)
    (one : ∀v,horizontalChainGroup flip v=(i,true) → v=k)
    (one' : ∀v,horizontalChainGroup flip v=(j,true) → v=l)
    (three : (chainVertexGroups flip (.inr (Quotient.mk p.circle ⟨k,b⟩) : ChainVertex p)).card=3)
    (s : FourierSlotOccurrence (Shapes ts)) (hs : chainSlotGroup flip s=(i,true))
    (hz : chainColumn (p:=p) s=Quotient.mk p.circle ⟨k,b⟩) :
    chainSlotGroup flip (W.mate s)≠(j,true) := by
  apply three_groups_unit_slots_do_not_pair h W (i,true) (j,true) _ ⟨s,hs,hz⟩
    (source_boundary_slot_count flip k i hk b hb one) _ three
  rw [glue]
  exact (source_boundary_slot_count flip l j hl x hx one').le

end EllipsoidFitting.Graph.OriginalEstimatesProof
