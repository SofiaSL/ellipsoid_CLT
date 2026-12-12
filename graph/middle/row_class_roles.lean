import graph.joint.row
import graph.exceptional.square_excess

/-!
# Actual middle rows and their two endpoint rows

Within-block injectivity makes the first and last rows unique.  For each
class meeting a fixed literal middle set, its whole original row fiber is
exactly its middle fiber and these two endpoints.  This proves the row
roles used in the joint Wick packet; it assumes no reconstruction theorem.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition

variable {A : Type*} [Fintype A] {k M : ℕ}

private theorem exists_firstRow (r : Setoid A) (block : A → Fin k) (s : Quotient r) :
    ∃ a, block a = firstAppearance r block s ∧ Quotient.mk r a = s :=
  (mem_appearanceBlocks_iff r block s (firstAppearance r block s)).mp
    (Finset.min'_mem (appearanceBlocks r block s) (appearanceBlocks_nonempty r block s))

noncomputable def firstRow (r : Setoid A) (block : A → Fin k) (s : Quotient r) : A :=
  Classical.choose (exists_firstRow r block s)

theorem firstRow_spec (r : Setoid A) (block : A → Fin k) (s : Quotient r) :
    block (firstRow r block s) = firstAppearance r block s ∧
      Quotient.mk r (firstRow r block s) = s :=
  Classical.choose_spec (exists_firstRow r block s)

private theorem exists_lastRow (r : Setoid A) (block : A → Fin k) (s : Quotient r) :
    ∃ a, block a = lastAppearance r block s ∧ Quotient.mk r a = s :=
  (mem_appearanceBlocks_iff r block s (lastAppearance r block s)).mp
    (Finset.max'_mem (appearanceBlocks r block s) (appearanceBlocks_nonempty r block s))

noncomputable def lastRow (r : Setoid A) (block : A → Fin k) (s : Quotient r) : A :=
  Classical.choose (exists_lastRow r block s)

theorem lastRow_spec (r : Setoid A) (block : A → Fin k) (s : Quotient r) :
    block (lastRow r block s) = lastAppearance r block s ∧
      Quotient.mk r (lastRow r block s) = s :=
  Classical.choose_spec (exists_lastRow r block s)

abbrev middleRelation (r : Setoid A) {X : Finset A} (e : Fin M ≃ X) : Setoid (Fin M) :=
  Setoid.comap (fun i => (e i).val) r

def middleClassMap (r : Setoid A) {X : Finset A} (e : Fin M ≃ X) :
    Quotient (middleRelation r e) ↪ Quotient r where
  toFun := Quotient.map (fun i => (e i).val) (fun _ _ h => h)
  inj' := by
    intro q t
    refine Quotient.inductionOn₂ q t ?_
    intro a b h
    have hr : r (e a).val (e b).val := Quotient.exact h
    apply Quotient.sound
    exact hr

omit [Fintype A] in
@[simp] theorem middleClassMap_mk (r : Setoid A) {X : Finset A} (e : Fin M ≃ X) (i : Fin M) :
    middleClassMap r e (Quotient.mk (middleRelation r e) i) = Quotient.mk r (e i).val := rfl

theorem enum_middle (r : Setoid A) (block : A → Fin k) {X : Finset A}
    (e : Fin M ≃ X) (hX : middleOccurrences r block = X) (i : Fin M) :
    MiddleAppearance r block (Quotient.mk r (e i).val) (block (e i).val) := by
  have hx : (e i).val ∈ middleOccurrences r block := by
    rw [hX]
    exact (e i).property
  exact (Finset.mem_filter.mp hx).2

theorem middleClass_endpoints_lt (r : Setoid A) (block : A → Fin k) {X : Finset A}
    (e : Fin M ≃ X) (hX : middleOccurrences r block = X)
    (q : Quotient (middleRelation r e)) :
    firstAppearance r block (middleClassMap r e q) <
      lastAppearance r block (middleClassMap r e q) := by
  obtain ⟨i, rfl⟩ := Quotient.exists_rep q
  exact (enum_middle r block e hX i).1.trans (enum_middle r block e hX i).2

noncomputable def endpointRow (r : Setoid A) (block : A → Fin k) (s : Quotient r) : Fin 2 → A :=
  Fin.cases (firstRow r block s) (fun _ => lastRow r block s)

noncomputable def roleRow (r : Setoid A) (block : A → Fin k) {X : Finset A}
    (e : Fin M ≃ X) (q : Quotient (middleRelation r e)) :
    MiddleFiber (middleRelation r e) q ⊕ Fin 2 → A :=
  Sum.elim (fun a => (e a.val).val) (endpointRow r block (middleClassMap r e q))

theorem roleRow_class (r : Setoid A) (block : A → Fin k) {X : Finset A}
    (e : Fin M ≃ X) (q : Quotient (middleRelation r e))
    (a : MiddleFiber (middleRelation r e) q ⊕ Fin 2) :
    Quotient.mk r (roleRow r block e q a) = middleClassMap r e q := by
  cases a with
  | inl a => simpa only [roleRow, Sum.elim_inl, middleClassMap_mk] using
      congrArg (middleClassMap r e) a.property
  | inr a =>
      fin_cases a
      · exact (firstRow_spec r block _).2
      · exact (lastRow_spec r block _).2

theorem middle_ne_endpoint (r : Setoid A) (block : A → Fin k) {X : Finset A}
    (e : Fin M ≃ X) (hX : middleOccurrences r block = X)
    (q : Quotient (middleRelation r e)) (a : MiddleFiber (middleRelation r e) q)
    (j : Fin 2) :
    (e a.val).val ≠ endpointRow r block (middleClassMap r e q) j := by
  have hm := enum_middle r block e hX a.val
  have hcl : Quotient.mk r (e a.val).val = middleClassMap r e q :=
    roleRow_class r block e q (Sum.inl a)
  rw [hcl] at hm
  intro h
  fin_cases j
  · have hb : block (e a.val).val = firstAppearance r block (middleClassMap r e q) :=
      (congrArg block h).trans (firstRow_spec r block _).1
    exact (ne_of_gt hm.1) hb
  · have hb : block (e a.val).val = lastAppearance r block (middleClassMap r e q) :=
      (congrArg block h).trans (lastRow_spec r block _).1
    exact (ne_of_lt hm.2) hb

theorem endpointRow_injective (r : Setoid A) (block : A → Fin k) {X : Finset A}
    (e : Fin M ≃ X) (hX : middleOccurrences r block = X)
    (q : Quotient (middleRelation r e)) :
    Function.Injective (endpointRow r block (middleClassMap r e q)) := by
  intro i j h
  have hlt := middleClass_endpoints_lt r block e hX q
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    exact (ne_of_lt hlt) ((firstRow_spec r block _).1.symm.trans
      ((congrArg block h).trans (lastRow_spec r block _).1))
  · exfalso
    exact (ne_of_lt hlt) ((firstRow_spec r block _).1.symm.trans
      ((congrArg block h.symm).trans (lastRow_spec r block _).1))
  · rfl

theorem roleRow_injective (r : Setoid A) (block : A → Fin k) {X : Finset A}
    (e : Fin M ≃ X) (hX : middleOccurrences r block = X)
    (q : Quotient (middleRelation r e)) : Function.Injective (roleRow r block e q) := by
  intro a b h
  cases a with
  | inl a =>
      cases b with
      | inl b =>
          have hab : a.val = b.val := e.injective (Subtype.ext h)
          exact congrArg Sum.inl (Subtype.ext hab)
      | inr b => exact (middle_ne_endpoint r block e hX q a b h).elim
  | inr a =>
      cases b with
      | inl b => exact (middle_ne_endpoint r block e hX q b a h.symm).elim
      | inr b => exact congrArg Sum.inr (endpointRow_injective r block e hX q h)

/-- Every original row of the class is one of its middle rows or one of
its two endpoint rows.  Only actual within-block injectivity is needed. -/
theorem roleRow_covers (r : Setoid A) (block : A → Fin k) {X : Finset A}
    (e : Fin M ≃ X) (hX : middleOccurrences r block = X)
    (hinj : ∀ a b, block a = block b → r a b → a = b)
    (q : Quotient (middleRelation r e)) (a : A)
    (ha : Quotient.mk r a = middleClassMap r e q) :
    ∃ u, roleRow r block e q u = a := by
  let s := middleClassMap r e q
  by_cases hf : block a = firstAppearance r block s
  · refine ⟨Sum.inr 0, ?_⟩
    apply hinj
    · exact (firstRow_spec r block s).1.trans hf.symm
    · exact Quotient.exact ((firstRow_spec r block s).2.trans ha.symm)
  by_cases hl : block a = lastAppearance r block s
  · refine ⟨Sum.inr 1, ?_⟩
    apply hinj
    · exact (lastRow_spec r block s).1.trans hl.symm
    · exact Quotient.exact ((lastRow_spec r block s).2.trans ha.symm)
  have hm : MiddleAppearance r block (Quotient.mk r a) (block a) := by
    have hfirst := firstAppearance_le r block a
    have hlast := le_lastAppearance r block a
    rw [ha] at hfirst hlast ⊢
    exact ⟨lt_of_le_of_ne hfirst (Ne.symm hf), lt_of_le_of_ne hlast hl⟩
  have hmem : a ∈ X := hX ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  let i := e.symm ⟨a,hmem⟩
  have he : (e i).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a,hmem⟩)
  have hi : Quotient.mk (middleRelation r e) i = q := by
    apply (middleClassMap r e).injective
    rw [middleClassMap_mk]
    exact (congrArg (Quotient.mk r) he).trans ha
  exact ⟨Sum.inl ⟨i,hi⟩, he⟩

noncomputable def roleRowEquiv (r : Setoid A) (block : A → Fin k) {X : Finset A}
    (e : Fin M ≃ X) (hX : middleOccurrences r block = X)
    (hinj : ∀ a b, block a = block b → r a b → a = b)
    (q : Quotient (middleRelation r e)) :
    (MiddleFiber (middleRelation r e) q ⊕ Fin 2) ≃
      {a : A // Quotient.mk r a = middleClassMap r e q} :=
  Equiv.ofBijective (fun a => ⟨roleRow r block e q a, roleRow_class r block e q a⟩) (by
    constructor
    · intro a b h
      exact roleRow_injective r block e hX q (congrArg Subtype.val h)
    · intro a
      obtain ⟨u,hu⟩ := roleRow_covers r block e hX hinj q a.val a.property
      exact ⟨u,Subtype.ext hu⟩)

end EllipsoidFitting.Graph.OriginalEstimatesProof.JointRowPartition
