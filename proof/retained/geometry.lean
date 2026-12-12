import proof.common
import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.clean.active_pair
import graph.multi.walk.open.clean_slot_rows
import graph.multi.walk.two.walk_clean

/-!
# Endpoint-correct geometry for retained clean terminals

This optional lower-level work package addresses a specific obstruction
to applying the existing global-NoSingletonRows clean codec.  Removing
all STRICT-INTERIOR singleton rows does not remove possible singleton
H1 endpoints.  The physical source rows and BOTH endpoints of EVERY
original arm are therefore protected explicitly.

The two insertion charts below are the actual strict OPEN and DISTINCT
charts, with their actual CrossMates hypotheses.  No generic decoder,
arbitrary clean-unit Equiv, numerical-label independence, or terminal
count is asserted or stored in the state.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained

open MultiWalkSource

/-- A finite generated class contains another row exactly when its
cardinality is at least two. The distinguished row belongs by reflexivity. -/
theorem exists_related_ne_iff_two_le_card {X : Type*} [Finite X]
    (s : Setoid X) (x : X) :
    (∃y : X,y≠x ∧ s.r y x) ↔ 2 ≤ Nat.card {y : X //s.r y x} := by
  have hc : (2 ≤ Nat.card {y : X //s.r y x}) ↔
      Nontrivial {y : X //s.r y x} := by
    rw [←Finite.one_lt_card_iff_nontrivial]
    omega
  rw [hc,Subtype.nontrivial_iff_exists_ne (fun y=>s.r y x) ⟨x,s.refl x⟩]
  constructor
  · rintro ⟨y,hne,hy⟩
    exact ⟨y,hy,hne⟩
  · rintro ⟨y,hy,hne⟩
    exact ⟨y,hne,hy⟩

variable {F R I : Type} [Fintype R] [Fintype I]

/-- The mask is GLOBAL: all original fixed source rows and both actual
endpoints of each original walk.  At length zero the two endpoints are
the same row.  Other walks' interior rows remain unprotected. -/
def protectedRow (l : I → ℕ) : Row R I l → Prop
  | .inl _ => True
  | .inr ⟨a,j⟩ => j=0 ∨ j=Fin.last (l a)

/-- Every unprotected physical row has a genuinely different physical
row in its SAME generated row class.  This is weaker than the existing
global `MultiWalkSource.NoSingletonRows`. -/
def NoSingletonOutsideProtected (r : F → ℕ) (α : F → Attachment R I)
    (l : I → ℕ) (P : RawPairing r l) : Prop :=
  ∀x : Row R I l, ¬protectedRow l x →
    ∃y : Row R I l, y≠x ∧ (rowSetoid r α l P).r y x

/-- Only positions STRICTLY between zero and the actual last position
are tested.  In particular lengths zero and one have no tested row. -/
def InteriorNonSingleton (r : F → ℕ) (α : F → Attachment R I)
    (l : I → ℕ) (P : RawPairing r l) : Prop :=
  ∀a : I, ∀j : Fin (l a+1), 0< j.val → j.val< l a →
    ∃y : Row R I l, y≠.inr ⟨a,j⟩ ∧ (rowSetoid r α l P).r y (.inr ⟨a,j⟩)

omit [Fintype R] [Fintype I] in
/-- Exact equivalence between the protected physical-row condition and
the all-arm strict-interior condition; no endpoint exclusion is inferred. -/
theorem noSingletonOutsideProtected_iff_interior
    (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l) :
    NoSingletonOutsideProtected r α l P ↔ InteriorNonSingleton r α l P := by
  constructor
  · intro h a j hzero hlast
    apply h (.inr ⟨a,j⟩)
    change ¬(j=0 ∨ j=Fin.last (l a))
    rintro (hj|hj)
    · have hv:=congrArg Fin.val hj
      change j.val=0 at hv
      omega
    · have hv:=congrArg Fin.val hj
      change j.val=l a at hv
      omega
  · intro h x hx
    rcases x with x|⟨a,j⟩
    · exact False.elim (hx True.intro)
    · have hzero : 0< j.val := by
        by_contra hn
        apply hx
        change j=0 ∨ j=Fin.last (l a)
        left
        apply Fin.ext
        change j.val=0
        omega
      have hlast : j.val< l a := by
        by_contra hn
        apply hx
        change j=0 ∨ j=Fin.last (l a)
        right
        apply Fin.ext
        change j.val=l a
        have hj:=j.isLt
        omega
      exact h a j hzero hlast

/-- The protected replacement stores the actual original word and its
actual commuting run labels.  It stores neither a unit count nor a
reader/decoder nor a presumed clean insertion chart. -/
structure actualProtectedCleanState (r : F → ℕ) (α : F → Attachment R I) (N : ℕ) where
  length : I → ℕ
  raw : RawPairing r length
  labels : CleanRunLabels r α length raw N
  rows : NoSingletonOutsideProtected r α length raw

namespace actualProtectedCleanState
variable {r : F → ℕ} {α : F → Attachment R I} {N : ℕ}

noncomputable def units (X : actualProtectedCleanState r α N) (i : Fin N) : ℕ :=
  cleanRunUnits r α X.length X.raw X.labels i

noncomputable def source (X : actualProtectedCleanState r α N) (i : Fin N) : I :=
  cleanRunSource r α X.length X.raw X.labels i

noncomputable def target (X : actualProtectedCleanState r α N) (i : Fin N) : I :=
  cleanRunTarget r α X.length X.raw X.labels i

theorem interior (X : actualProtectedCleanState r α N) :
    InteriorNonSingleton r α X.length X.raw :=
  (noSingletonOutsideProtected_iff_interior r α X.length X.raw).mp X.rows
end actualProtectedCleanState

/-- Use the literal surjection from
R ⊕ (I × Fin 2), sending a source row to itself and (a,0)/(a,1) to
the two endpoints.  Equal endpoints of a zero-length walk decrease the
image cardinal.  This is a finite mask bound, not a terminal count. -/
theorem protectedRow_card_le (l : I → ℕ) :
    Nat.card {x : Row R I l //protectedRow l x} ≤ Nat.card R+2*Nat.card I := by
  classical
  let f : R ⊕ (I × Fin 2) → {x : Row R I l //protectedRow l x}
    | .inl x => ⟨.inl x, True.intro⟩
    | .inr (a,j) => if j=0 then
        ⟨.inr ⟨a,0⟩, Or.inl rfl⟩ else
        ⟨.inr ⟨a,Fin.last (l a)⟩, Or.inr rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨x,hx⟩
    rcases x with x|⟨a,j⟩
    · exact ⟨.inl x,rfl⟩
    · change j=0 ∨ j=Fin.last (l a) at hx
      rcases hx with rfl|rfl
      · refine ⟨.inr (a,0),?_⟩
        apply Subtype.ext
        simp [f]
      · refine ⟨.inr (a,1),?_⟩
        apply Subtype.ext
        simp [f]
  simpa only [Nat.card_sum,Nat.card_prod,Nat.card_fin,Nat.mul_comm] using
    Nat.card_le_card_of_surjective f hf

namespace OpenTransport
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {n : ℕ}

omit [Fintype R] [Fintype I] in
/-- The actual selected-path row chart preserves the global mask.
Source rows and other-arm rows retain their global tags.  On the
selected walk, Boundary.section_zero/last and the strict monotone
section show that an old row is an endpoint iff its image is one.
Do NOT protect every locally retained row in the selected-path model. -/
theorem oldRowMap_protected_iff (l : I → ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n) (x : Row R I (setLength l b n)) :
    protectedRow (setLength l b (n+2)) (OpenClean.oldRowMap (R:=R) l b B x) ↔
      protectedRow (setLength l b n) x := by
  obtain ⟨y,rfl⟩ := (OpenClean.rowEquiv (R:=R) l b n).surjective x
  unfold OpenClean.oldRowMap
  rw [Equiv.symm_apply_apply,StationaryGramSource.OpenClean.rowEquiv_old]
  cases y with
  | inl y =>
    cases y with
    | inl q => rfl
    | inr y =>
      rcases y with ⟨c,j⟩
      simp only [StationaryGramSource.OpenClean.rowMap,Sum.map_inl,id_eq,
        OpenClean.rowEquiv,Equiv.coe_fn_mk,OpenClean.rowForward,protectedRow,
        Fin.ext_iff,Fin.val_zero,Fin.val_last,
        CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_other l b c.val
          (n+2) c.property,
        CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_other l b c.val
          n c.property]
  | inr j =>
    have hz : B.oldPosition j=0 ↔ j=0 := by
      constructor
      · intro h
        exact B.section_injective (h.trans B.section_zero.symm)
      · rintro rfl
        exact B.section_zero
    have hl : B.oldPosition j=Fin.last (n+2) ↔ j=Fin.last n := by
      constructor
      · intro h
        exact B.section_injective (h.trans B.section_last.symm)
      · rintro rfl
        exact B.section_last
    simpa only [StationaryGramSource.OpenClean.rowMap,Sum.map_inr,
      OpenClean.rowEquiv,Equiv.coe_fn_mk,OpenClean.rowForward,protectedRow,
      Fin.ext_iff,Fin.val_zero,Fin.val_last,
      CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_same] using
      (or_congr hz hl)

omit [Fintype R] [Fintype I] in
/-- The two actual fresh rows lie strictly
between the selected endpoints; use fresh_ne_zero/last in the strict
boundary chart, not a numerical sample-freshness assertion. -/
theorem freshRow_not_protected (l : I → ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n) (j : Fin 2) :
    ¬protectedRow (setLength l b (n+2)) (OpenClean.freshRow (R:=R) l b B j) := by
  intro h
  dsimp only [OpenClean.freshRow] at h
  rw [StationaryGramSource.OpenClean.rowEquiv_new] at h
  dsimp only [OpenClean.rowEquiv,Equiv.coe_fn_mk,OpenClean.rowForward,protectedRow] at h
  rcases h with h|h
  · apply B.fresh_ne_zero j
    apply Fin.ext
    have hv:=congrArg Fin.val h
    exact hv
  · apply B.fresh_ne_last j
    apply Fin.ext
    have hv:=congrArg Fin.val h
    simpa only [Fin.val_last,
      CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_same] using hv

/-- The actual lower CrossMates condition preserves old class sizes;
each fresh class has cardinality two. Together with the actual row chart
and old-row mask law, this proves the protected domain equivalence. -/
theorem rawInsert_domain_iff
    (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (b : I)
    (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (OpenClean.retainedDegree r l b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates (OpenClean.retainedDegree r l b) B P) :
    NoSingletonOutsideProtected r α (setLength l b (n+2))
      (OpenClean.rawInsert r l b B.layout B.side π (OpenClean.rawPairingEquiv r l b n P)) ↔
    NoSingletonOutsideProtected r α (setLength l b n)
      (OpenClean.rawPairingEquiv r l b n P) := by
  let low:=setLength l b n
  let up:=setLength l b (n+2)
  let P₀:=OpenClean.rawPairingEquiv r l b n P
  let Q:=OpenClean.rawInsert r l b B.layout B.side π P₀
  have hold (x : Row R I low) :=
    OpenClean.inserted_old_rowFiber_card r α l b B π P hP x
  have hfresh (j : Fin 2) :=
    OpenClean.inserted_fresh_rowFiber_card r α l b B π P hP j
  unfold NoSingletonOutsideProtected
  simp_rw [exists_related_ne_iff_two_le_card]
  constructor
  · intro h x hx
    have hx' : ¬protectedRow up (OpenClean.oldRowMap (R:=R) l b B x) := by
      intro hp
      exact hx ((oldRowMap_protected_iff l b B x).mp hp)
    exact (h _ hx').trans_eq (hold x)
  · intro h x hx
    obtain ⟨y,rfl⟩ := (OpenClean.cleanPhysicalRowEquiv (R:=R) l b B).surjective x
    cases y with
    | inl x =>
      change ¬protectedRow up (OpenClean.oldRowMap (R:=R) l b B x) at hx
      change 2 ≤ Nat.card {w : Row R I up //
        (rowSetoid r α up Q).r w (OpenClean.oldRowMap (R:=R) l b B x)}
      have hx' : ¬protectedRow low x := by
        intro hp
        exact hx ((oldRowMap_protected_iff l b B x).mpr hp)
      exact (h x hx').trans_eq (hold x).symm
    | inr j =>
      change 2 ≤ Nat.card {w : Row R I up //
        (rowSetoid r α up Q).r w (OpenClean.freshRow (R:=R) l b B j)}
      exact (hfresh j).ge
end OpenTransport

namespace DistinctTransport
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {n m : ℕ}

omit [Fintype R] [Fintype I] in
/-- The actual two selected edge sections
preserve old zero/last rows; all other arms keep the SAME global mask.
Use the strict StationaryTwoWalkSource oldPosition_zero/last laws. -/
theorem oldRowMap_protected_iff (l : I → ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin m) (x : Row R I (setLengths l b c n m)) :
    protectedRow (setLengths l b c (n+1) (m+1))
      (TwoWalk.oldRowMap (R:=R) l b c hbc e f x) ↔
    protectedRow (setLengths l b c n m) x := by
  have hend {k : ℕ} (g : Fin k) (j : Fin (k+1)) :
      (StationaryTwoWalkSource.oldPosition g j=0 ∨
        StationaryTwoWalkSource.oldPosition g j=Fin.last (k+1)) ↔
      (j=0 ∨ j=Fin.last k) := by
    have hz : StationaryTwoWalkSource.oldPosition g j=0 ↔ j=0 := by
      constructor
      · intro h
        exact StationaryTwoWalkSource.oldPosition_injective g
          (h.trans (StationaryTwoWalkSource.oldPosition_zero g).symm)
      · rintro rfl
        exact StationaryTwoWalkSource.oldPosition_zero g
    have hl : StationaryTwoWalkSource.oldPosition g j=Fin.last (k+1) ↔
        j=Fin.last k := by
      constructor
      · intro h
        exact StationaryTwoWalkSource.oldPosition_injective g
          (h.trans (StationaryTwoWalkSource.oldPosition_last g).symm)
      · rintro rfl
        exact StationaryTwoWalkSource.oldPosition_last g
    exact or_congr hz hl
  obtain ⟨y,rfl⟩ := (TwoWalk.rowEquiv (R:=R) l b c hbc n m).surjective x
  unfold TwoWalk.oldRowMap
  rw [Equiv.symm_apply_apply]
  cases y with
  | inl y =>
    rw [StationaryTwoWalkSource.rowEquiv_old_source]
    cases y with
    | inl q => rfl
    | inr y =>
      rcases y with ⟨a,j⟩
      simp only [TwoWalk.rowEquiv,Equiv.coe_fn_mk,TwoWalk.rowForward,protectedRow,
        Fin.ext_iff,Fin.val_zero,Fin.val_last,
        CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_other l b c a.val
          (n+1) (m+1) a.property.1 a.property.2,
        CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_other l b c a.val
          n m a.property.1 a.property.2]
  | inr y =>
    cases y with
    | inl j =>
      rw [StationaryTwoWalkSource.rowEquiv_old_left]
      simpa only [TwoWalk.rowEquiv,Equiv.coe_fn_mk,TwoWalk.rowForward,protectedRow,
        Fin.ext_iff,Fin.val_zero,Fin.val_last,
        CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_left l b c hbc] using
        (hend e j)
    | inr j =>
      rw [StationaryTwoWalkSource.rowEquiv_old_right]
      simpa only [TwoWalk.rowEquiv,Equiv.coe_fn_mk,TwoWalk.rowForward,protectedRow,
        Fin.ext_iff,Fin.val_zero,Fin.val_last,
        CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_right] using
        (hend f j)

omit [Fintype R] [Fintype I] in
/-- Both actual inserted rows are strict
interiors of their respective selected arms, never source/endpoints. -/
theorem freshRow_not_protected (l : I → ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin m) (j : Fin 2) :
    ¬protectedRow (setLengths l b c (n+1) (m+1))
      (TwoWalk.freshRow (R:=R) l b c hbc e f j) := by
  by_cases hj : j=0
  · subst j
    intro h
    dsimp only [TwoWalk.freshRow] at h
    rw [StationaryTwoWalkSource.rowEquiv_fresh_zero
      (R:=TwoWalk.RetainedRow (R:=R) l b c) e f] at h
    dsimp only [TwoWalk.rowEquiv,Equiv.coe_fn_mk,TwoWalk.rowForward,protectedRow] at h
    rcases h with h|h
    · have hv:=congrArg Fin.val h
      change e.val+1=0 at hv
      omega
    · have hv:=congrArg Fin.val h
      simp only [Fin.val_last,
        CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_left l b c hbc] at hv
      change e.val+1=n+1 at hv
      have he:=e.isLt
      omega
  · have hj1 : j=1 := by
      apply Fin.ext
      have hlt:=j.isLt
      have hn : j.val≠0 := fun hv=>hj (Fin.ext hv)
      change j.val=1
      omega
    subst j
    intro h
    dsimp only [TwoWalk.freshRow] at h
    rw [StationaryTwoWalkSource.rowEquiv_fresh_one
      (R:=TwoWalk.RetainedRow (R:=R) l b c) e f] at h
    dsimp only [TwoWalk.rowEquiv,Equiv.coe_fn_mk,TwoWalk.rowForward,protectedRow] at h
    rcases h with h|h
    · have hv:=congrArg Fin.val h
      change f.val+1=0 at hv
      omega
    · have hv:=congrArg Fin.val h
      simp only [Fin.val_last,
        CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths_right] at hv
      change f.val+1=m+1 at hv
      have hf:=f.isLt
      omega

/-- The actual side-dependent CrossMates preserve old class sizes and
give cardinality two for every fresh class. The literal row chart and
mask law therefore preserve the protected domain of the raw insertion. -/
theorem rawInsert_domain_iff
    (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin m)
    (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (TwoWalk.retainedDegree r l b c) n m)
    (hP : StationaryTwoWalkSource.CrossMates (TwoWalk.retainedDegree r l b c) e f side P) :
    NoSingletonOutsideProtected r α (setLengths l b c (n+1) (m+1))
      (TwoWalk.rawInsert r l b c hbc
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π
        (TwoWalk.rawPairingEquiv r l b c hbc n m P)) ↔
    NoSingletonOutsideProtected r α (setLengths l b c n m)
      (TwoWalk.rawPairingEquiv r l b c hbc n m P) := by
  let low:=setLengths l b c n m
  let up:=setLengths l b c (n+1) (m+1)
  let P₀:=TwoWalk.rawPairingEquiv r l b c hbc n m P
  let p:=StationaryTwoWalkSource.endpointIndex e (side 0)
  let q:=StationaryTwoWalkSource.endpointIndex f (side 1)
  let Q:=TwoWalk.rawInsert r l b c hbc p q side π P₀
  have hold (x : Row R I low) :=
    TwoWalk.inserted_old_rowFiber_card r α l b c hbc e f side π P hP x
  have hfresh (j : Fin 2) :=
    TwoWalk.inserted_fresh_rowFiber_card r α l b c hbc e f side π P hP j
  unfold NoSingletonOutsideProtected
  simp_rw [exists_related_ne_iff_two_le_card]
  constructor
  · intro h x hx
    have hx' : ¬protectedRow up (TwoWalk.oldRowMap (R:=R) l b c hbc e f x) := by
      intro hp
      exact hx ((oldRowMap_protected_iff l b c hbc e f x).mp hp)
    exact (h _ hx').trans_eq (hold x)
  · intro h x hx
    obtain ⟨y,rfl⟩ :=
      (TwoWalk.cleanPhysicalRowEquiv (R:=R) l b c hbc e f).surjective x
    cases y with
    | inl x =>
      change ¬protectedRow up (TwoWalk.oldRowMap (R:=R) l b c hbc e f x) at hx
      change 2 ≤ Nat.card {w : Row R I up //
        (rowSetoid r α up Q).r w (TwoWalk.oldRowMap (R:=R) l b c hbc e f x)}
      have hx' : ¬protectedRow low x := by
        intro hp
        exact hx ((oldRowMap_protected_iff l b c hbc e f x).mpr hp)
      exact (h x hx').trans_eq (hold x).symm
    | inr j =>
      change 2 ≤ Nat.card {w : Row R I up //
        (rowSetoid r α up Q).r w (TwoWalk.freshRow (R:=R) l b c hbc e f j)}
      exact (hfresh j).ge
end DistinctTransport

/-!
## Obligations deliberately NOT packaged as arbitrary equivalences

* The current OPEN `cleanPendantStrandEquiv`/run-label proofs use global
  NoSingletonRows.  Their genuine use is the no-shared-clean-end/gap
  argument.  A protected replacement must prove that a physical end
  shared by two DISTINCT clean edges is an adjacent STRICT-INTERIOR row
  in the SAME original arm, and that the shared clean cell forces this
  row singleton.  The protected condition above then excludes it.
  This needs actual clean edge/end relations, not a supplied gap oracle.

* Only after those literal raw gap/end laws should the OPEN pendant
  relation, labels, erasure/rebuild and protected primitive be proved.
  DISTINCT transport must likewise preserve actual old/fresh mates and
  labels.  No theorem here asserts an arbitrary clean unit is insertable
  or that a stream decoder exists from the state fields alone.

* The eventual protected stream parser must charge the GLOBAL mask
  `Nat.card R + 2*Nat.card I`.  When I=Fin K ⊕ Fin K this is the original
  fixed-source-row cost plus 4K.  Other-arm interiors in a local retained
  chart use the pullback of this mask, never the entire local R carrier.

* Actual numerical labels/projector weights, the gamma response, the
  original signed polynomial functional and terminal reconstruction/count
  remain further steps.  The optional round95 workspace batch is not
  silently used as an applied dependency here.

No direct admissions remain in this module. The protected primitive,
decoder and terminal counting described above remain further proof obligations.
-/

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained
