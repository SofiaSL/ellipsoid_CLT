import graph.vertical.root.pair.free.bubble_row_transport
import graph.vertical.root.pair.free.loop_numeric_erasure
import graph.vertical.root.pair.generated.continuation_ledger
import graph.vertical.root.pair.free.bubble_forward_regular

/-!
# Ear

This module collects the following parts, each in its own section:

- `ear_state`: Actual mixed words and genuine protected free-ear sites
- `ear_length_charts`: Computed lower-word charts for every genuine physical free ear
- `ear_deletion`: Actual shorter admissible words at every physical free-ear site
- `ear_canonical_step`: Canonical actual protected free-ear step
- `ear_normalization`: Actual canonical protected free-ear normalization
- `ear_deficit`: The true generated deficit is invariant under protected free-ear pruning
-/

/-! ## `ear_state` -/

section

/-! # Actual mixed words and genuine protected free-ear sites

A state retains the original raw matching and its admissible numeric
labels. Sites are tested on generated physical row/circle supports.
No-erasure means absence of both genuine physical ear types, including
loops attached at original source or retained root sample classes.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

abbrev Word (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) (d m : ℕ) (l : B → ℕ) :=
  Σ P : RawPairing τ k l, SameRawNumericLabels τ k l next P d m

abbrev Configuration (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) (d m : ℕ) :=
  Σ l : B → ℕ, Word τ k next d m l

def loopAt (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}
    {l : B → ℕ} (X : Word τ k next d m l) (b : B) (e : Fin (l b)) : Prop :=
  ∀ u : Fin 2, ∀ x : PhysicalCircle τ l,
    (generatedCircleSetoid τ k l next X.1).r x (Sum.inr (Sum.inr ⟨b,e,u⟩)) →
      x=Sum.inr (Sum.inr ⟨b,e,u⟩)

def bubbleAt (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}
    {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b)) : Prop :=
  0< q.val ∧ GeneratedFreeSingleton τ k l X.1 b q ∧
    ∀ u : Fin 2, Nat.card {x : PhysicalCircle τ l //
      (generatedCircleSetoid τ k l next X.1).r x (Sum.inr (Sum.inr ⟨b,q,u⟩))}=2

def Reduced (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}
    {l : B → ℕ} (X : Word τ k next d m l) : Prop :=
  (∀ b e, ¬loopAt τ k next X b e) ∧ (∀ b q, ¬bubbleAt τ k next X b q)

abbrev Site (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}
    {l : B → ℕ} (X : Word τ k next d m l) :=
  (Σ b, {e : Fin (l b) // loopAt τ k next X b e}) ⊕
    (Σ b, {q : Fin (l b) // bubbleAt τ k next X b q})

noncomputable instance siteFintype (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) : Fintype (Site τ k next X) :=
  Fintype.ofFinite _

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
    · intro b e he
      exact h.false (Sum.inl ⟨b,e,he⟩)
    · intro b q hq
      exact h.false (Sum.inr ⟨b,q,hq⟩)

noncomputable def wordCast (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) (X : Word τ k next d m l) : Word τ k next d m r :=
  cast (congrArg (Word τ k next d m) h) X

omit [Fintype B] in
theorem wordCast_loopAt (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) (X : Word τ k next d m l) (b : B) (e : Fin (l b)) :
    loopAt τ k next (wordCast τ k next h X) b (Fin.cast (congrFun h b) e) ↔ loopAt τ k next X b e := by
  cases h
  rfl

omit [Fintype B] in
theorem wordCast_bubbleAt (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) (X : Word τ k next d m l) (b : B) (q : Fin (l b)) :
    bubbleAt τ k next (wordCast τ k next h X) b (Fin.cast (congrFun h b) q) ↔ bubbleAt τ k next X b q := by
  cases h
  rfl

def size (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}
    (X : Configuration τ k next d m) : ℕ := ∑ b, X.1 b

theorem sum_grow_loop (l : B → ℕ) (b : B) : ∑ c, FreeLoop.growLength l b c=(∑ c,l c)+1 := by
  calc
    ∑ c, FreeLoop.growLength l b c=∑ c,(l c+if c=b then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c=b
      · subst c;simp [FreeLoop.growLength]
      · simp [FreeLoop.growLength,hc]
    _=(∑ c,l c)+(∑ c : B,if c=b then 1 else 0) := Finset.sum_add_distrib
    _=(∑ c,l c)+1 := by simp

theorem sum_grow_bubble (l : B → ℕ) (b : B) : ∑ c, FreeBubble.growLength l b c=(∑ c,l c)+2 := by
  calc
    ∑ c, FreeBubble.growLength l b c=∑ c,(l c+if c=b then 2 else 0) := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c=b
      · subst c;simp [FreeBubble.growLength]
      · simp [FreeBubble.growLength,hc]
    _=(∑ c,l c)+(∑ c : B,if c=b then 2 else 0) := Finset.sum_add_distrib
    _=(∑ c,l c)+2 := by simp

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ear_length_charts` -/

section

/-! # Computed lower-word charts for every genuine physical free ear

An arbitrary loop edge or positive-index bubble determines its actual
shorter copy length and literal linear insertion gap. Recharting the
state transports the physical generated support predicate exactly.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

noncomputable def loopLowerLength (l : B → ℕ) (b c : B) : ℕ := if c=b then l b-1 else l c
noncomputable def bubbleLowerLength (l : B → ℕ) (b c : B) : ℕ := if c=b then l b-2 else l c

omit [Fintype B] in
theorem loopGrow_eq (l : B → ℕ) (b : B) (e : Fin (l b)) :
    FreeLoop.growLength (loopLowerLength l b) b=l := by
  funext c
  by_cases hc : c=b
  · subst c
    simp only [FreeLoop.growLength,loopLowerLength,ite_true]
    have he:=e.isLt
    omega
  · simp [FreeLoop.growLength,loopLowerLength,hc]

omit [Fintype B] in
theorem bubbleGrow_eq (l : B → ℕ) (b : B) (q : Fin (l b)) (hq : 0< q.val) :
    FreeBubble.growLength (bubbleLowerLength l b) b=l := by
  funext c
  by_cases hc : c=b
  · subst c
    simp only [FreeBubble.growLength,bubbleLowerLength,ite_true]
    have he:=q.isLt
    omega
  · simp [FreeBubble.growLength,bubbleLowerLength,hc]

noncomputable def loopGap (l : B → ℕ) (b : B) (e : Fin (l b)) : Fin (loopLowerLength l b b+1) :=
  ⟨e.val,by simp only [loopLowerLength,ite_true];have he:=e.isLt;omega⟩

noncomputable def bubbleGap (l : B → ℕ) (b : B) (q : Fin (l b)) (hq : 0< q.val) :
    Fin (bubbleLowerLength l b b+1) :=
  ⟨q.val-1,by simp only [bubbleLowerLength,ite_true];have he:=q.isLt;omega⟩

omit [Fintype B] in
theorem loopGap_edge (l : B → ℕ) (b : B) (e : Fin (l b)) :
    Fin.cast (congrFun (loopGrow_eq l b e).symm b) e=
      FreeLoop.upperEdge (loopLowerLength l b) b (loopGap l b e) 0 := by
  apply Fin.ext
  change e.val=e.val+0
  omega

omit [Fintype B] in
theorem bubbleGap_edge (l : B → ℕ) (b : B) (q : Fin (l b)) (hq : 0< q.val) :
    Fin.cast (congrFun (bubbleGrow_eq l b q hq).symm b) q=
      FreeBubble.upperEdge (bubbleLowerLength l b) b (bubbleGap l b q hq) 1 := by
  apply Fin.ext
  change q.val=q.val-1+1
  omega

noncomputable def loopUpperWord (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (e : Fin (l b)) :
    Word τ k next d m (FreeLoop.growLength (loopLowerLength l b) b) :=
  wordCast τ k next (loopGrow_eq l b e).symm X

noncomputable def bubbleUpperWord (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b)) (hq : 0< q.val) :
    Word τ k next d m (FreeBubble.growLength (bubbleLowerLength l b) b) :=
  wordCast τ k next (bubbleGrow_eq l b q hq).symm X

omit [Fintype B] in
theorem loopUpperWord_at (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (e : Fin (l b))
    (he : loopAt τ k next X b e) :
    loopAt τ k next (loopUpperWord τ k next X b e) b
      (FreeLoop.upperEdge (loopLowerLength l b) b (loopGap l b e) 0) := by
  have h:=(wordCast_loopAt τ k next (loopGrow_eq l b e).symm X b e).mpr he
  rw [loopGap_edge] at h
  exact h

omit [Fintype B] in
theorem bubbleUpperWord_at (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b))
    (hq : bubbleAt τ k next X b q) :
    bubbleAt τ k next (bubbleUpperWord τ k next X b q hq.1) b
      (FreeBubble.upperEdge (bubbleLowerLength l b) b (bubbleGap l b q hq.1) 1) := by
  have h:=(wordCast_bubbleAt τ k next (bubbleGrow_eq l b q hq.1).symm X b q).mpr hq
  rw [bubbleGap_edge] at h
  exact h

theorem loopLowerLength_sum (l : B → ℕ) (b : B) (e : Fin (l b)) :
    (∑ c,loopLowerLength l b c)+1=∑ c,l c := by
  have h:=sum_grow_loop (loopLowerLength l b) b
  rw [loopGrow_eq l b e] at h
  exact h.symm

theorem bubbleLowerLength_sum (l : B → ℕ) (b : B) (q : Fin (l b)) (hq : 0< q.val) :
    (∑ c,bubbleLowerLength l b c)+2=∑ c,l c := by
  have h:=sum_grow_bubble (bubbleLowerLength l b) b
  rw [bubbleGrow_eq l b q hq] at h
  exact h.symm

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ear_deletion` -/

section

/-! # Actual shorter admissible words at every physical free-ear site

Both deletion functions compute the proper lower original matching and
its inherited numeric labels. Their full raw reconstruction uses the
literal insertion chart, while original source/trace labels are retained.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

abbrev OriginalData (τ : B → FramedShape) (d m : ℕ) :=
  (∀ b,Fin ((τ b).squares+1) ↪ Fin m) × (∀ b,Fin ((τ b).interior+4) ↪ Fin d) ×
    (B → Fin d) × (B → Fin d)

def originalData (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) : OriginalData τ d m :=
  (X.2.sourceRows,X.2.sourceCircles,X.2.outerLeft,X.2.outerRight)

omit [Fintype B] in
theorem wordCast_originalData (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) (X : Word τ k next d m l) :
    originalData τ k next (wordCast τ k next h X)=originalData τ k next X := by
  cases h
  rfl

noncomputable def eraseLoopWord (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (e : Fin (l b))
    (he : loopAt τ k next X b e) : Word τ k next d m (loopLowerLength l b) := by
  let L:=loopLowerLength l b
  let p:=loopGap l b e
  let Y:=loopUpperWord τ k next X b e
  have hs:=loopUpperWord_at τ k next X b e he
  exact ⟨FreeLoop.erasedRaw τ k L b p next Y.1 hs,
    FreeLoop.erasedNumericLabels τ k L b p next Y.2.sourceRows Y.2.sourceCircles
      Y.2.walkRows Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing Y.2.anchor hs
      Y.2.trace Y.2.outer_distinct Y.2.gram_distinct⟩

noncomputable def bubbleOrientation (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b))
    (hq : bubbleAt τ k next X b q) : Equiv.Perm (Fin 2) := by
  let L:=bubbleLowerLength l b
  let p:=bubbleGap l b q hq.1
  let Y:=bubbleUpperWord τ k next X b q hq.1
  let v:=FreeBubble.upperEdge L b p 1
  have hs:=bubbleUpperWord_at τ k next X b q hq
  exact freeSingletonPortEquiv τ k (FreeBubble.growLength L b) Y.2.sourceRows Y.2.sourceCircles
    Y.2.walkRows Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing b v hs.2.1
      (Y.2.gram_distinct b v)

noncomputable def eraseBubbleWord (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b))
    (hq : bubbleAt τ k next X b q) : Word τ k next d m (bubbleLowerLength l b) := by
  let L:=bubbleLowerLength l b
  let p:=bubbleGap l b q hq.1
  let Y:=bubbleUpperWord τ k next X b q hq.1
  let v:=FreeBubble.upperEdge L b p 1
  have hs:=bubbleUpperWord_at τ k next X b q hq
  exact ⟨FreeBubble.erasedRaw τ k L b p next Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
    Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing hs.2.1 (Y.2.gram_distinct b v) hs.2.2,
    FreeBubble.erasedNumericLabels τ k L b p next Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
      Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing Y.2.anchor hs.2.1
        (Y.2.gram_distinct b v) hs.2.2 Y.2.trace Y.2.outer_distinct Y.2.gram_distinct⟩

section Facts
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B)

omit [Fintype B] in
theorem eraseLoopWord_originalData (e : Fin (l b)) (he : loopAt τ k next X b e) :
    originalData τ k next (eraseLoopWord τ k next X b e he)=originalData τ k next X :=
  wordCast_originalData τ k next (loopGrow_eq l b e).symm X

theorem eraseBubbleWord_originalData (q : Fin (l b)) (hq : bubbleAt τ k next X b q) :
    originalData τ k next (eraseBubbleWord τ k next X b q hq)=originalData τ k next X :=
  wordCast_originalData τ k next (bubbleGrow_eq l b q hq.1).symm X

omit [Fintype B] in
theorem eraseLoopWord_raw_rebuild (e : Fin (l b)) (he : loopAt τ k next X b e) :
    FreeLoop.rawInsert τ k (loopLowerLength l b) b (loopGap l b e)
      (eraseLoopWord τ k next X b e he).1=(loopUpperWord τ k next X b e).1 :=
  FreeLoop.erasedRaw_rebuild τ k (loopLowerLength l b) b (loopGap l b e) next
    (loopUpperWord τ k next X b e).1 (loopUpperWord_at τ k next X b e he)

theorem eraseBubbleWord_raw_rebuild (q : Fin (l b)) (hq : bubbleAt τ k next X b q) :
    FreeBubble.rawInsert τ k (bubbleLowerLength l b) b (bubbleGap l b q hq.1)
      (bubbleOrientation τ k next X b q hq) (eraseBubbleWord τ k next X b q hq).1=
        (bubbleUpperWord τ k next X b q hq.1).1 := by
  let L:=bubbleLowerLength l b
  let p:=bubbleGap l b q hq.1
  let Y:=bubbleUpperWord τ k next X b q hq.1
  let v:=FreeBubble.upperEdge L b p 1
  have hs:=bubbleUpperWord_at τ k next X b q hq
  exact FreeBubble.erasedRaw_rebuild τ k L b p next Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
    Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing hs.2.1 (Y.2.gram_distinct b v) hs.2.2
end Facts

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ear_canonical_step` -/

section

/-! # Canonical actual protected free-ear step

A common finite enumeration of literal copy/position/kind sites is fixed
before inspecting the matching. The first genuine ear determines a
proper shorter state; total free-walk length decreases and every original
source/trace label remains exactly the same.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

abbrev Position (l : B → ℕ) := (Σ b,Fin (l b)) ⊕ (Σ b,Fin (l b))

def positionAllowed (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) : Position l → Prop
  | Sum.inl ⟨b,e⟩ => loopAt τ k next X b e
  | Sum.inr ⟨b,q⟩ => bubbleAt τ k next X b q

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
    {d m : ℕ} (X : Configuration τ k next d m) (s : Site τ k next X.2) : Configuration τ k next d m :=
  match s with
  | Sum.inl ⟨b,e,he⟩ => ⟨loopLowerLength X.1 b,eraseLoopWord τ k next X.2 b e he⟩
  | Sum.inr ⟨b,q,hq⟩ => ⟨bubbleLowerLength X.1 b,eraseBubbleWord τ k next X.2 b q hq⟩

theorem deleteAt_size_lt (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (s : Site τ k next X.2) :
    size τ k next (deleteAt τ k next X s)< size τ k next X := by
  rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
  · change (∑ c,loopLowerLength X.1 b c)<∑ c,X.1 c
    have h:=loopLowerLength_sum X.1 b e
    omega
  · change (∑ c,bubbleLowerLength X.1 b c)<∑ c,X.1 c
    have h:=bubbleLowerLength_sum X.1 b q hq.1
    omega

theorem deleteAt_originalData (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (s : Site τ k next X.2) :
    originalData τ k next (deleteAt τ k next X s).2=originalData τ k next X.2 := by
  rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
  · exact eraseLoopWord_originalData τ k next X.2 b e he
  · exact eraseBubbleWord_originalData τ k next X.2 b q hq

noncomputable def canonicalNext (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (h : ¬Reduced τ k next X.2) :
    Configuration τ k next d m :=
  deleteAt τ k next X (canonicalSite τ k next X.2 (not_reduced_site_nonempty τ k next X.2 h))

theorem canonicalNext_size_lt (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (h : ¬Reduced τ k next X.2) :
    size τ k next (canonicalNext τ k next X h)< size τ k next X :=
  deleteAt_size_lt τ k next X _

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ear_normalization` -/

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
namespace ProtectedFreeEar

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

theorem normalize_eq_self_of_reduced (X : Configuration τ k next d m) (h : Reduced τ k next X.2) :
    normalize τ k next X=X :=
  CanonicalPeels.terminal_unique τ k next (normalize_peels τ k next X) (CanonicalPeels.refl X)
    (normalize_reduced τ k next X) h
end Facts

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ear_deficit` -/

section

/-! # The true generated deficit is invariant under protected free-ear pruning

The loop has exact increments (E,R,C)=(1,0,2), and the regular bubble
has increments (2,1,2). Both preserve the actual signed dimension deficit.
This is proved from original raw reconstruction and quotient counts.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

theorem loop_edgeCount (τ : B → FramedShape) (l : B → ℕ) (b : B) :
    generatedClassEdgeCount τ (FreeLoop.growLength l b)=generatedClassEdgeCount τ l+1 := by
  simp only [generatedClassEdgeCount,Finset.sum_add_distrib]
  rw [sum_grow_loop]
  omega

theorem bubble_edgeCount (τ : B → FramedShape) (l : B → ℕ) (b : B) :
    generatedClassEdgeCount τ (FreeBubble.growLength l b)=generatedClassEdgeCount τ l+2 := by
  simp only [generatedClassEdgeCount,Finset.sum_add_distrib]
  rw [sum_grow_bubble]
  omega

theorem loop_rawInsert_deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (l : B → ℕ) (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) :
    generatedClassDeficit τ k (FreeLoop.growLength l b) next (FreeLoop.rawInsert τ k l b p P)=
      generatedClassDeficit τ k l next P := by
  have hr:=FreeLoop.rowQuotient_card τ k l b p P
  have hc:=FreeLoop.circleQuotient_card τ k l next b p P
  change generatedRowCount τ k (FreeLoop.growLength l b) (FreeLoop.rawInsert τ k l b p P)=
    generatedRowCount τ k l P at hr
  change generatedCircleCount τ k (FreeLoop.growLength l b) next (FreeLoop.rawInsert τ k l b p P)=
    generatedCircleCount τ k l next P+2 at hc
  unfold generatedClassDeficit
  rw [hr,hc,loop_edgeCount]
  push_cast
  ring

theorem bubble_rawInsert_deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    (l : B → ℕ) (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    generatedClassDeficit τ k (FreeBubble.growLength l b) next (FreeBubble.rawInsert τ k l b p π P)=
      generatedClassDeficit τ k l next P := by
  have hr:=FreeBubble.rowQuotient_card τ k l b p π P
  have hc:=FreeBubble.circleQuotient_card τ k l next b p π P
  change generatedRowCount τ k (FreeBubble.growLength l b) (FreeBubble.rawInsert τ k l b p π P)=
    generatedRowCount τ k l P+1 at hr
  change generatedCircleCount τ k (FreeBubble.growLength l b) next (FreeBubble.rawInsert τ k l b p π P)=
    generatedCircleCount τ k l next P+2 at hc
  unfold generatedClassDeficit
  rw [hr,hc,bubble_edgeCount]
  push_cast
  ring

theorem wordCast_deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) (X : Word τ k next d m l) :
    generatedClassDeficit τ k r next (wordCast τ k next h X).1=generatedClassDeficit τ k l next X.1 := by
  cases h
  rfl

theorem eraseLoopWord_deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (e : Fin (l b))
    (he : loopAt τ k next X b e) :
    generatedClassDeficit τ k (loopLowerLength l b) next (eraseLoopWord τ k next X b e he).1=
      generatedClassDeficit τ k l next X.1 := by
  have h:=loop_rawInsert_deficit τ k next (loopLowerLength l b) b (loopGap l b e)
    (eraseLoopWord τ k next X b e he).1
  rw [eraseLoopWord_raw_rebuild τ k next X b e he] at h
  exact h.symm.trans (wordCast_deficit τ k next (loopGrow_eq l b e).symm X)

theorem eraseBubbleWord_deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b))
    (hq : bubbleAt τ k next X b q) :
    generatedClassDeficit τ k (bubbleLowerLength l b) next (eraseBubbleWord τ k next X b q hq).1=
      generatedClassDeficit τ k l next X.1 := by
  have h:=bubble_rawInsert_deficit τ k next (bubbleLowerLength l b) b (bubbleGap l b q hq.1)
    (bubbleOrientation τ k next X b q hq) (eraseBubbleWord τ k next X b q hq).1
  rw [eraseBubbleWord_raw_rebuild τ k next X b q hq] at h
  exact h.symm.trans (wordCast_deficit τ k next (bubbleGrow_eq l b q hq.1).symm X)

noncomputable def deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) : ℤ := generatedClassDeficit τ k X.1 next X.2.1

theorem deleteAt_deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) (s : Site τ k next X.2) :
    deficit τ k next (deleteAt τ k next X s)=deficit τ k next X := by
  rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
  · exact eraseLoopWord_deficit τ k next X.2 b e he
  · exact eraseBubbleWord_deficit τ k next X.2 b q hq

theorem CanonicalPeels.deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {X Y : Configuration τ k next d m} (h : CanonicalPeels τ k next d m X Y) :
    deficit τ k next Y=deficit τ k next X := by
  induction h with
  | refl X => rfl
  | step X hx Y tail ih => exact ih.trans (deleteAt_deficit τ k next X _)

theorem normalize_deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X : Configuration τ k next d m) :
    deficit τ k next (normalize τ k next X)=deficit τ k next X :=
  CanonicalPeels.deficit τ k next (normalize_peels τ k next X)

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
