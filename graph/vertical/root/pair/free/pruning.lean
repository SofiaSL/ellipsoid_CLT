import graph.vertical.root.pair.free.squeeze_word
import graph.vertical.root.pair.free.boundary_primitive_mass

/-!
# Pruning

This module collects the following parts, each in its own section:

- `pruning_step`: Canonical genuine loop and arbitrary-singleton pruning step
- `pruning_normalization`: Actual canonical protected free-ear normalization
-/

/-! ## `pruning_step` -/

section

/-! # Canonical genuine loop and arbitrary-singleton pruning step

Every free singleton position is eligible, including the first position
whose surgery retains the literal outer pair. No coordinate-support
bound is imposed on a singleton. A step keeps a proper original raw
matching and admissible labels, preserves the true signed deficit, and
strictly reduces the total chronological free length.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreePruning
open ProtectedFreeEar

def Reduced (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}
    {l : B → ℕ} (X : Word τ k next d m l) : Prop :=
  (∀ b e,¬loopAt τ k next X b e) ∧
    (∀ b q,¬GeneratedFreeSingleton τ k l X.1 b q)

abbrev Site (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}
    {l : B → ℕ} (X : Word τ k next d m l) :=
  (Σ b,{e : Fin (l b) // loopAt τ k next X b e}) ⊕
    (Σ b,{q : Fin (l b) // GeneratedFreeSingleton τ k l X.1 b q})

omit [Fintype B] in
theorem reduced_iff_site_isEmpty (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) :
    Reduced τ k next X ↔ IsEmpty (Site τ k next X) := by
  constructor
  · intro h
    refine ⟨?_⟩
    intro s
    rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
    · exact h.1 b e he
    · exact h.2 b q hq
  · intro h
    constructor
    · intro b e he;exact h.false (Sum.inl ⟨b,e,he⟩)
    · intro b q hq;exact h.false (Sum.inr ⟨b,q,hq⟩)

omit [Fintype B] in
theorem reduced_old (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} {X : Word τ k next d m l} (h : Reduced τ k next X) :
    ProtectedFreeEar.Reduced τ k next X :=
  ⟨h.1,fun b q hq =>h.2 b q hq.2.1⟩

def positionAllowed (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) : Position l → Prop
  | Sum.inl ⟨b,e⟩ => loopAt τ k next X b e
  | Sum.inr ⟨b,q⟩ => GeneratedFreeSingleton τ k l X.1 b q

def sitePosition (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} {X : Word τ k next d m l} : Site τ k next X → Position l
  | Sum.inl ⟨b,e,_⟩ => Sum.inl ⟨b,e⟩
  | Sum.inr ⟨b,q,_⟩ => Sum.inr ⟨b,q⟩

omit [Fintype B] in
theorem sitePosition_allowed (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} {X : Word τ k next d m l} (s : Site τ k next X) :
    positionAllowed τ k next X (sitePosition τ k next s) := by
  rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
  · exact he
  · exact hq

def positionSite (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (z : Position l)
    (hz : positionAllowed τ k next X z) : Site τ k next X :=
  match z with
  | Sum.inl ⟨b,e⟩ => Sum.inl ⟨b,e,hz⟩
  | Sum.inr ⟨b,q⟩ => Sum.inr ⟨b,q,hz⟩

omit [Fintype B] in
theorem sitePosition_positionSite (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (z : Position l)
    (hz : positionAllowed τ k next X z) :
    sitePosition τ k next (positionSite τ k next X z hz)=z := by
  rcases z with ⟨b,e⟩|⟨b,q⟩ <;> rfl

noncomputable def siteIndices (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) : Finset (Fin (Fintype.card (Position l))) :=
  Finset.univ.filter (fun i => positionAllowed τ k next X ((Fintype.equivFin (Position l)).symm i))

theorem siteIndices_nonempty (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (h : Nonempty (Site τ k next X)) :
    (siteIndices τ k next X).Nonempty := by
  obtain ⟨s⟩:=h
  refine ⟨Fintype.equivFin (Position l) (sitePosition τ k next s),?_⟩
  simp only [siteIndices,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]
  exact sitePosition_allowed τ k next s

noncomputable def canonicalSite (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (h : Nonempty (Site τ k next X)) :
    Site τ k next X :=
  positionSite τ k next X ((Fintype.equivFin (Position l)).symm
    ((siteIndices τ k next X).min' (siteIndices_nonempty τ k next X h)))
      ((Finset.mem_filter.mp ((siteIndices τ k next X).min'_mem
        (siteIndices_nonempty τ k next X h))).2)

theorem canonicalSite_first (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (h : Nonempty (Site τ k next X))
    (s : Site τ k next X) :
    Fintype.equivFin (Position l) (sitePosition τ k next (canonicalSite τ k next X h))≤
      Fintype.equivFin (Position l) (sitePosition τ k next s) := by
  simp only [canonicalSite,sitePosition_positionSite,Equiv.apply_symm_apply]
  apply Finset.min'_le
  simp only [siteIndices,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]
  exact sitePosition_allowed τ k next s

omit [Fintype B] in
theorem not_reduced_site_nonempty (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (h : ¬Reduced τ k next X) :
    Nonempty (Site τ k next X) := by
  by_contra hn
  apply h
  apply (reduced_iff_site_isEmpty τ k next X).mpr
  exact ⟨fun s => hn ⟨s⟩⟩

noncomputable def deleteAt (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (s : Site τ k next X.2) :
    Configuration τ k next d m :=
  match s with
  | Sum.inl ⟨b,e,he⟩ => ⟨loopLowerLength X.1 b,eraseLoopWord τ k next X.2 b e he⟩
  | Sum.inr ⟨b,q,hq⟩ => if h0:q.val=0 then
      ⟨loopLowerLength X.1 b,eraseBoundaryWord τ k next X.2 b q h0 hq⟩ else
      ⟨loopLowerLength X.1 b,eraseSqueezeWord τ k next X.2 b q (Nat.pos_of_ne_zero h0) hq⟩

theorem deleteAt_size_lt (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (s : Site τ k next X.2) :
    size τ k next (deleteAt τ k next X s)< size τ k next X := by
  rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
  · change (∑c,loopLowerLength X.1 b c)<∑c,X.1 c
    have h:=loopLowerLength_sum X.1 b e
    omega
  · by_cases h0:q.val=0
    · simp only [deleteAt,dite_eq_left h0]
      change (∑c,loopLowerLength X.1 b c)<∑c,X.1 c
      have h:=loopLowerLength_sum X.1 b q
      omega
    · simp only [deleteAt,dite_eq_right h0]
      change (∑c,loopLowerLength X.1 b c)<∑c,X.1 c
      have h:=loopLowerLength_sum X.1 b q
      omega

theorem deleteAt_originalData (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (s : Site τ k next X.2) :
    originalData τ k next (deleteAt τ k next X s).2=originalData τ k next X.2 := by
  rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
  · exact eraseLoopWord_originalData τ k next X.2 b e he
  · by_cases h0:q.val=0
    · have he : deleteAt τ k next X (Sum.inr ⟨b,q,hq⟩)=
          (⟨loopLowerLength X.1 b,eraseBoundaryWord τ k next X.2 b q h0 hq⟩ : Configuration τ k next d m) := by
        simp only [deleteAt,dite_eq_left h0]
      exact (congrArg (fun Y : Configuration τ k next d m => originalData τ k next Y.2) he).trans
        (eraseBoundaryWord_originalData τ k next X.2 b q h0 hq)
    · have he : deleteAt τ k next X (Sum.inr ⟨b,q,hq⟩)=
          (⟨loopLowerLength X.1 b,eraseSqueezeWord τ k next X.2 b q (Nat.pos_of_ne_zero h0) hq⟩ :
            Configuration τ k next d m) := by
        simp only [deleteAt,dite_eq_right h0]
      exact (congrArg (fun Y : Configuration τ k next d m => originalData τ k next Y.2) he).trans
        (eraseSqueezeWord_originalData τ k next X.2 b q (Nat.pos_of_ne_zero h0) hq)

theorem deleteAt_deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (s : Site τ k next X.2) :
    deficit τ k next (deleteAt τ k next X s)=deficit τ k next X := by
  rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
  · exact eraseLoopWord_deficit τ k next X.2 b e he
  · by_cases h0:q.val=0
    · simp only [deleteAt,dite_eq_left h0]
      exact eraseBoundaryWord_deficit τ k next X.2 b q h0 hq
    · simp only [deleteAt,dite_eq_right h0]
      exact eraseSqueezeWord_deficit τ k next X.2 b q (Nat.pos_of_ne_zero h0) hq

noncomputable def canonicalNext (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (h : ¬Reduced τ k next X.2) :
    Configuration τ k next d m :=
  deleteAt τ k next X (canonicalSite τ k next X.2 (not_reduced_site_nonempty τ k next X.2 h))

theorem canonicalNext_size_lt (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (h : ¬Reduced τ k next X.2) :
    size τ k next (canonicalNext τ k next X h)< size τ k next X :=
  deleteAt_size_lt τ k next X _

end ProtectedFreePruning
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `pruning_normalization` -/

section

/-! # Actual canonical protected free-ear normalization

The computed first physical ear is deleted until none remains. Every
step is the checked literal original-word surgery, so all intermediate
states are genuine numeric Wick words with the same original source
labels. This proves terminal normalization, not independent global fibers
or a signed resummation identity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreePruning
open ProtectedFreeEar

inductive CanonicalPeels (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) (d m : ℕ) :
    Configuration τ k next d m → Configuration τ k next d m → Prop
  | refl (X) : CanonicalPeels τ k next d m X X
  | step (X) (h : ¬Reduced τ k next X.2) (Y)
      (tail : CanonicalPeels τ k next d m (canonicalNext τ k next X h) Y) :
      CanonicalPeels τ k next d m X Y

section Facts
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}

theorem CanonicalPeels.size_le {X Y : Configuration τ k next d m}
    (h : CanonicalPeels τ k next d m X Y) : size τ k next Y≤ size τ k next X := by
  induction h with
  | refl X => exact le_rfl
  | step X hx Y tail ih => exact ih.trans (Nat.le_of_lt (canonicalNext_size_lt τ k next X hx))

theorem CanonicalPeels.originalData {X Y : Configuration τ k next d m}
    (h : CanonicalPeels τ k next d m X Y) : originalData τ k next Y.2=originalData τ k next X.2 := by
  induction h with
  | refl X => rfl
  | step X hx Y tail ih => exact ih.trans (deleteAt_originalData τ k next X _)

theorem exists_reduced (X : Configuration τ k next d m) :
    ∃ Y, CanonicalPeels τ k next d m X Y ∧ Reduced τ k next Y.2 := by
  have main : ∀ n, ∀ Z : Configuration τ k next d m, size τ k next Z=n →
      ∃ Y, CanonicalPeels τ k next d m Z Y ∧ Reduced τ k next Y.2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Z hZ
      by_cases hr : Reduced τ k next Z.2
      · exact ⟨Z,CanonicalPeels.refl Z,hr⟩
      · let U:=canonicalNext τ k next Z hr
        have hu : size τ k next U< n := by
          rw [←hZ]
          exact canonicalNext_size_lt τ k next Z hr
        obtain ⟨Y,hp,hy⟩:=ih (size τ k next U) hu U rfl
        exact ⟨Y,CanonicalPeels.step Z hr Y hp,hy⟩
  exact main (size τ k next X) X rfl

theorem CanonicalPeels.terminal_unique {X Y Z : Configuration τ k next d m}
    (hY : CanonicalPeels τ k next d m X Y) (hZ : CanonicalPeels τ k next d m X Z)
    (hrY : Reduced τ k next Y.2) (hrZ : Reduced τ k next Z.2) : Y=Z := by
  induction hY generalizing Z with
  | refl X =>
    cases hZ with
    | refl => rfl
    | step X hx Z tail => exact False.elim (hx hrY)
  | step X hx Y tail ih =>
    cases hZ with
    | refl => exact False.elim (hx hrZ)
    | step X hz Z tailZ => exact ih tailZ hrY hrZ

noncomputable def normalize (X : Configuration τ k next d m) : Configuration τ k next d m :=
  Classical.choose (exists_reduced τ k next X)

theorem normalize_peels (X : Configuration τ k next d m) :
    CanonicalPeels τ k next d m X (normalize τ k next X) :=
  (Classical.choose_spec (exists_reduced τ k next X)).1

theorem normalize_reduced (X : Configuration τ k next d m) :
    Reduced τ k next (normalize τ k next X).2 :=
  (Classical.choose_spec (exists_reduced τ k next X)).2

theorem normalize_originalData (X : Configuration τ k next d m) :
    originalData τ k next (normalize τ k next X).2=originalData τ k next X.2 :=
  CanonicalPeels.originalData τ k next (normalize_peels τ k next X)

theorem normalize_size_le (X : Configuration τ k next d m) :
    size τ k next (normalize τ k next X)≤ size τ k next X :=
  CanonicalPeels.size_le τ k next (normalize_peels τ k next X)

theorem CanonicalPeels.deficit {X Y : Configuration τ k next d m}
    (h : CanonicalPeels τ k next d m X Y) :
    deficit τ k next Y=deficit τ k next X := by
  induction h with
  | refl X => rfl
  | step X hx Y tail ih => exact ih.trans (deleteAt_deficit τ k next X _)

theorem normalize_deficit (X : Configuration τ k next d m) :
    deficit τ k next (normalize τ k next X)=deficit τ k next X :=
  CanonicalPeels.deficit τ k next (normalize_peels τ k next X)

theorem normalize_eq_self_of_reduced (X : Configuration τ k next d m) (h : Reduced τ k next X.2) :
    normalize τ k next X=X :=
  CanonicalPeels.terminal_unique τ k next (normalize_peels τ k next X) (CanonicalPeels.refl X)
    (normalize_reduced τ k next X) h
end Facts

end ProtectedFreePruning
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
