import graph.offdiag.schur.collision.trace_singleton
import graph.wrap

/-!
# Wrap

This module collects the following parts, each in its own section:

- `wrap_root_receiver`: Literal wrapped-source root locality. Every constructor and label map below is shape-generic; no wrapped source is declared to be an original proper horizontal chain, and no normal P/T chart is assume
- `wrap_source_cut`: The literal source-color/slot cut of ONE wrap. All source Hermite colors remain in the original product, including its degree-zero colors. Only the Gaussian SLOT carrier splits into four new slots and
-/

/-! ## `wrap_root_receiver` -/

section

/-! Literal wrapped-source root locality. Every constructor and label
map below is shape-generic; no wrapped source is declared to be an
original proper horizontal chain, and no normal P/T chart is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.WrappedSource
open InitialWrapHermite SingletonGeometry
variable {K d m : ℕ}

def wrappedSources (τ : Fin K → FramedShape) : Fin K → FramedShape := fun b=>(τ b).wrap

def wrapRoot (τ : FramedShape) : Fin τ.wrap.squares := ⟨0,by change 0 < τ.squares+1;omega⟩

theorem wrapRoot_eq_zero (τ : FramedShape) : wrapRoot τ=(0 : Fin (τ.squares+1)) := rfl

/-- Old wrapped rows have zero incidence at BOTH new outer columns.
The literal root has degree1 at either outer boundary, for every shape. -/
theorem wrap_outer_edge_eq (τ : FramedShape) (q : Fin τ.wrap.squares) (u : Fin 2) :
    τ.wrap.edge q (SchurSourcePhysical.sourceBoundaryCircle τ.wrap u)=
      if q=wrapRoot τ then 1 else 0 := by
  have hu : u.val < 2 := u.isLt
  by_cases hq : q=wrapRoot τ
  · rw [ite_eq_left hq]
    subst q
    simp only [wrapRoot,SchurSourcePhysical.sourceBoundaryCircle,FramedShape.wrap,
      ite_true,show u.val < 4 by omega]
  · rw [ite_eq_right hq]
    have hq0 : q.val ≠ 0 := by
      intro h
      exact hq (Fin.ext h)
    simp only [SchurSourcePhysical.sourceBoundaryCircle,FramedShape.wrap,
      hq0,ite_false,show ¬2 ≤ u.val by omega]

theorem wrap_outer_edge_positive_iff_root (τ : FramedShape) (q : Fin τ.wrap.squares) (u : Fin 2) :
    0 < τ.wrap.edge q (SchurSourcePhysical.sourceBoundaryCircle τ.wrap u)  ↔  q=wrapRoot τ := by
  rw [wrap_outer_edge_eq]
  by_cases hq : q=wrapRoot τ <;> simp only [hq,ite_true,ite_false,Nat.zero_lt_one,Nat.lt_irrefl]

theorem boundarySlot_row (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) (u : Fin 2) :
    slotRow τ l (SingletonGeometry.boundarySlot τ l b u)=.inr ⟨b,Fin.last (l b)⟩ := rfl

/-- ONE actual boundary mate on a source row already forces the literal
new wrapped root. C injectivity identifies its original column; numerical
coincidence never becomes an assumed generated-class identification. -/
theorem boundary_mate_source_row_eq_wrapRoot
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (u : Fin 2) (q : Fin (τ b).wrap.squares)
    (hrow : slotRow (wrappedSources τ) l
      (P.val (SingletonGeometry.boundarySlot (wrappedSources τ) l b u))=.inl ⟨b,q⟩) :
    q=wrapRoot (τ b) := by
  obtain ⟨c,hpos,hcoord⟩ := source_row_slot_coordinate_exists (wrappedSources τ) l X.data X.query b q
    (P.val (SingletonGeometry.boundarySlot (wrappedSources τ) l b u)) hrow
  have he := X.preserving (SingletonGeometry.boundarySlot (wrappedSources τ) l b u)
  rw [hcoord,SingletonGeometry.boundarySlot_coordinate] at he
  have hcol : c=SchurSourcePhysical.sourceBoundaryCircle (τ b).wrap u :=
    (Terminal.circles (X.data b)).injective (congrArg Prod.snd he)
  have hp : 0 < (τ b).wrap.edge q (SchurSourcePhysical.sourceBoundaryCircle (τ b).wrap u) := by
    simpa only [wrappedSources,hcol] using hpos
  exact (wrap_outer_edge_positive_iff_root (τ b) q u).mp hp

/-- The complete receiver predicate is stated on the actual physical
last row, without an invented four-port/normal-matching interface. -/
def FullSourceRowReceiver (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (b : Fin K) (q : Fin (τ b).squares) : Prop :=
  ∀z : Slot τ l,slotRow τ l z=.inr ⟨b,Fin.last (l b)⟩ → slotRow τ l (P.val z)=.inl ⟨b,q⟩

theorem full_source_row_receiver_eq_wrapRoot
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (q : Fin (τ b).wrap.squares)
    (hR : FullSourceRowReceiver (wrappedSources τ) l P b q) : q=wrapRoot (τ b) := by
  exact boundary_mate_source_row_eq_wrapRoot τ l P X b 0 q
    (hR (SingletonGeometry.boundarySlot (wrappedSources τ) l b 0) (boundarySlot_row _ _ _ _))

theorem full_source_row_receiver_wrapRoot
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (q : Fin (τ b).wrap.squares)
    (hR : FullSourceRowReceiver (wrappedSources τ) l P b q) :
    FullSourceRowReceiver (wrappedSources τ) l P b (wrapRoot (τ b)) := by
  rw [←full_source_row_receiver_eq_wrapRoot τ l P X b q hR]
  exact hR

/-- Even the weaker two-boundary premise determines the same original
root address. No freshness or additional row/coordinate tag is supplied. -/
theorem boundary_pair_receiver_eq_wrapRoot
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing (wrappedSources τ) l) (X : SameRawLabels (wrappedSources τ) l P d m)
    (b : Fin K) (q : Fin (τ b).wrap.squares)
    (hR : ∀u : Fin 2,slotRow (wrappedSources τ) l
      (P.val (SingletonGeometry.boundarySlot (wrappedSources τ) l b u))=.inl ⟨b,q⟩) :
    q=wrapRoot (τ b) := boundary_mate_source_row_eq_wrapRoot τ l P X b 0 q (hR 0)

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.WrappedSource

end

/-! ## `wrap_source_cut` -/

section

/-! The literal source-color/slot cut of ONE wrap. All source Hermite
colors remain in the original product, including its degree-zero colors.
Only the Gaussian SLOT carrier splits into four new slots and old slots.
No normal matching, free-path freshness, or dense-middle identification
is asserted by this local chart. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.WrappedSource
open InitialWrapHermite
variable {d m : ℕ}

abbrev SourceColor (τ : FramedShape) := Fin τ.squares × Fin (τ.interior+2)
def sourceDegree (τ : FramedShape) (f : SourceColor τ) : ℕ := τ.edge f.1 f.2
abbrev SourceSlot (τ : FramedShape) := Σ f : SourceColor τ,Fin (sourceDegree τ f)

def rootColumn (τ : FramedShape) (u : Fin 4) : Fin (τ.wrap.interior+2) :=
  ⟨u.val,by have hu:=u.isLt;change u.val < τ.interior+4;omega⟩
def rootColor (τ : FramedShape) (u : Fin 4) : SourceColor τ.wrap :=
  (wrapRoot τ,rootColumn τ u)
def oldColor (τ : FramedShape) (f : SourceColor τ) : SourceColor τ.wrap :=
  (f.1.succ,f.2.succ.succ)

theorem rootColor_injective (τ : FramedShape) : Function.Injective (rootColor τ) := by
  intro u v h
  apply Fin.ext
  exact congrArg (fun f : SourceColor τ.wrap=>f.2.val) h

theorem oldColor_injective (τ : FramedShape) : Function.Injective (oldColor τ) := by
  intro f g h
  apply Prod.ext
  · apply Fin.ext
    have hh:=congrArg (fun f : SourceColor τ.wrap=>f.1.val) h
    change f.1.val+1=g.1.val+1 at hh
    omega
  · apply Fin.ext
    have hh:=congrArg (fun f : SourceColor τ.wrap=>f.2.val) h
    change f.2.val+1+1=g.2.val+1+1 at hh
    omega

theorem rootColor_ne_oldColor (τ : FramedShape) (u : Fin 4) (f : SourceColor τ) :
    rootColor τ u ≠ oldColor τ f := by
  intro h
  have hh:=congrArg (fun f : SourceColor τ.wrap=>f.1.val) h
  change 0=f.1.val+1 at hh
  omega

theorem rootColor_degree (τ : FramedShape) (u : Fin 4) :
    sourceDegree τ.wrap (rootColor τ u)=1 := by
  have hu:=u.isLt
  simp only [sourceDegree,rootColor,rootColumn,wrapRoot,FramedShape.wrap,ite_true,hu]

theorem oldColor_degree (τ : FramedShape) (f : SourceColor τ) :
    sourceDegree τ.wrap (oldColor τ f)=sourceDegree τ f := by
  have hq : f.1.val+1 ≠ 0 := by omega
  have hc : 2  ≤  f.2.val+1+1 := by omega
  have hs : f.2.val+1+1-2=f.2.val := by omega
  change (if f.1.val+1=0 then if f.2.val+1+1 < 4 then 1 else 0 else
    if 2  ≤  f.2.val+1+1 then τ.value (f.1.val+1-1) (f.2.val+1+1-2) else 0)=_
  simp only [hq,hc,hs,ite_false,ite_true,Nat.add_sub_cancel]
  change (if f.1.val < τ.squares ∧ f.2.val < τ.interior+2 then τ.edge f.1 f.2 else 0)=_
  exact ite_eq_left ⟨f.1.isLt,f.2.isLt⟩

/-- These original Hermite colors are NOT deleted from the factor array.
Their empty slot fibers, rather than a false factor bijection, justify
why they do not appear in wrapSourceSlotsEquiv. -/
theorem old_outer_degree_zero (τ : FramedShape) (q : Fin τ.squares) (u : Fin 2) :
    sourceDegree τ.wrap (q.succ,⟨u.val,by have hu:=u.isLt;change u.val < τ.interior+4;omega⟩)=0 := by
  have hq : q.val+1 ≠ 0 := by omega
  have hu : ¬2  ≤  u.val := by have hh:=u.isLt;omega
  simp only [sourceDegree,FramedShape.wrap,Fin.val_succ,hq,hu,ite_false]

theorem root_after_four_degree_zero (τ : FramedShape) (c : Fin (τ.wrap.interior+2))
    (hc : 4  ≤  c.val) : sourceDegree τ.wrap (wrapRoot τ,c)=0 := by
  have hn : ¬c.val < 4 := by omega
  simp only [sourceDegree,wrapRoot,FramedShape.wrap,ite_true,hn,ite_false]

def rootSourceSlot (τ : FramedShape) (u : Fin 4) : SourceSlot τ.wrap :=
  ⟨rootColor τ u,⟨0,by rw [rootColor_degree];omega⟩⟩
def oldSourceSlot (τ : FramedShape) (z : SourceSlot τ) : SourceSlot τ.wrap :=
  ⟨oldColor τ z.1,Fin.cast (oldColor_degree τ z.1).symm z.2⟩
def wrapSourceSlotMap (τ : FramedShape) : Fin 4 ⊕ SourceSlot τ → SourceSlot τ.wrap :=
  Sum.elim (rootSourceSlot τ) (oldSourceSlot τ)

private theorem sourceSlot_ext (τ : FramedShape) (z w : SourceSlot τ)
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,v⟩
  rcases w with ⟨g,w⟩
  dsimp only at hf hv
  subst g
  have hh : v=w := Fin.ext hv
  cases hh
  rfl

private theorem wrapSourceSlotMap_injective (τ : FramedShape) :
    Function.Injective (wrapSourceSlotMap τ) := by
  intro z w h
  cases z with
  | inl u=>
      cases w with
      | inl v=>exact congrArg Sum.inl (rootColor_injective τ (congrArg Sigma.fst h))
      | inr v=>exact False.elim (rootColor_ne_oldColor τ u v.1 (congrArg Sigma.fst h))
  | inr u=>
      cases w with
      | inl v=>exact False.elim (rootColor_ne_oldColor τ v u.1 (congrArg Sigma.fst h).symm)
      | inr v=>
          apply congrArg Sum.inr
          apply sourceSlot_ext τ u v
          · exact oldColor_injective τ (congrArg Sigma.fst h)
          · exact congrArg (fun z : SourceSlot τ.wrap=>z.2.val) h

private theorem wrapSourceSlotMap_surjective (τ : FramedShape) :
    Function.Surjective (wrapSourceSlotMap τ) := by
  rintro ⟨⟨q,c⟩,v⟩
  revert c v
  refine Fin.cases ?_ (fun q=>?_) q
  · intro c v
    have hv:=v.isLt
    change v.val < (if c.val < 4 then 1 else 0) at hv
    have hc : c.val < 4 := by
      by_contra hn
      simp only [hn,ite_false] at hv
      omega
    have hv1 : v.val < 1 := by simpa only [hc,ite_true] using hv
    let u : Fin 4:=⟨c.val,hc⟩
    refine ⟨.inl u,?_⟩
    apply sourceSlot_ext τ.wrap
    · apply Prod.ext
      · rfl
      · exact Fin.ext rfl
    · change 0=v.val
      omega
  · intro c v
    have hc : 2  ≤  c.val := by
      by_contra hn
      have hz : sourceDegree τ.wrap (q.succ,c)=0 := by
        have hq : q.val+1 ≠ 0 := by omega
        simp only [sourceDegree,FramedShape.wrap,Fin.val_succ,hq,hn,ite_false]
      have hv:=v.isLt
      omega
    let c' : Fin (τ.interior+2):=⟨c.val-2,by
      have hh:=c.isLt
      change c.val < τ.interior+4 at hh
      omega⟩
    let f : SourceColor τ:=(q,c')
    have hf : oldColor τ f=(q.succ,c) := by
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change c.val-2+1+1=c.val
        omega
    have hdeg : sourceDegree τ.wrap (q.succ,c)=sourceDegree τ f := by
      exact (congrArg (sourceDegree τ.wrap) hf).symm.trans (oldColor_degree τ f)
    refine ⟨.inr ⟨f,Fin.cast hdeg v⟩,?_⟩
    apply sourceSlot_ext τ.wrap
    · exact hf
    · rfl

/-- The forward map retains every actual old color and every slot index.
The inverse exists because an ORIGINAL positive degree forces a root
column below4 or an old column at least2. No cardinal-choice chart is used. -/
noncomputable def wrapSourceSlotsEquiv (τ : FramedShape) :
    Fin 4 ⊕ SourceSlot τ ≃ SourceSlot τ.wrap :=
  Equiv.ofBijective (wrapSourceSlotMap τ)
    ⟨wrapSourceSlotMap_injective τ,wrapSourceSlotMap_surjective τ⟩

theorem wrapSourceSlotsEquiv_root (τ : FramedShape) (u : Fin 4) :
    wrapSourceSlotsEquiv τ (.inl u)=rootSourceSlot τ u := rfl
theorem wrapSourceSlotsEquiv_old (τ : FramedShape) (z : SourceSlot τ) :
    wrapSourceSlotsEquiv τ (.inr z)=oldSourceSlot τ z := rfl
theorem oldSourceSlot_index (τ : FramedShape) (z : SourceSlot τ) :
    (oldSourceSlot τ z).2.val=z.2.val := rfl

/-- Actual color injections into the existing Terminal factor array. -/
def sourceFactor (τ : FramedShape) (N : ℕ) (f : SourceColor τ) : Terminal.Factor τ N :=
  .inr (.inl (.inl f))
theorem sourceFactor_degree (τ : FramedShape) (N : ℕ) (f : SourceColor τ) :
    Terminal.degree τ N (sourceFactor τ N f)=sourceDegree τ f := rfl

def restrictRows (τ : FramedShape) (S : Fin τ.wrap.squares ↪ Fin m) : Fin τ.squares ↪ Fin m :=
  Fin.Embedding.tail S
def restrictCircles (τ : FramedShape) (C : Fin (τ.wrap.interior+2) ↪ Fin d) :
    Fin (τ.interior+2) ↪ Fin d := Fin.Embedding.tail (Fin.Embedding.tail C)

theorem restrictRows_apply (τ : FramedShape) (S : Fin τ.wrap.squares ↪ Fin m) (q : Fin τ.squares) :
    restrictRows τ S q=S q.succ := rfl
theorem restrictCircles_apply (τ : FramedShape) (C : Fin (τ.wrap.interior+2) ↪ Fin d)
    (c : Fin (τ.interior+2)) : restrictCircles τ C c=C c.succ.succ := rfl

theorem root_sample_not_mem_old (τ : FramedShape) (S : Fin τ.wrap.squares ↪ Fin m) :
    S (wrapRoot τ)∉Set.range (restrictRows τ S) := by
  rintro ⟨q,hq⟩
  have hh:=congrArg Fin.val (S.injective hq)
  change q.val+1=0 at hh
  omega

theorem outer_labels_ne (τ : FramedShape) (C : Fin (τ.wrap.interior+2) ↪ Fin d) : C 0 ≠ C 1 := by
  intro h
  have hh:=congrArg Fin.val (C.injective h)
  change 0=1 at hh
  omega

theorem outer_label_not_mem_old (τ : FramedShape) (C : Fin (τ.wrap.interior+2) ↪ Fin d)
    (u : Fin 2) : C ⟨u.val,by have hu:=u.isLt;change u.val < τ.interior+4;omega⟩∉
      Set.range (restrictCircles τ C) := by
  rintro ⟨c,hc⟩
  have hh:=congrArg Fin.val (C.injective hc)
  change c.val+1+1=u.val at hh
  have hu:=u.isLt
  omega

/-- Only source embeddings are restricted. A,D and both output queries
remain arbitrary, so every allowed coincidence with them is retained. -/
def cutData (τ : FramedShape) (N : ℕ) (Y : Terminal.Data τ.wrap N d m) : Terminal.Data τ N d m :=
  (Terminal.path Y,Terminal.pairs Y,restrictRows τ (Terminal.rows Y),restrictCircles τ (Terminal.circles Y))

theorem cutData_path (τ : FramedShape) (N : ℕ) (Y : Terminal.Data τ.wrap N d m) :
    Terminal.path (cutData τ N Y)=Terminal.path Y := rfl
theorem cutData_pairs (τ : FramedShape) (N : ℕ) (Y : Terminal.Data τ.wrap N d m) :
    Terminal.pairs (cutData τ N Y)=Terminal.pairs Y := rfl

theorem sourceFactor_coordinate_old (τ : FramedShape) (N : ℕ)
    (Y : Terminal.Data τ.wrap N d m) (i j : Fin d) (f : SourceColor τ) :
    Terminal.coordinate Y i j (sourceFactor τ.wrap N (oldColor τ f))=
      Terminal.coordinate (cutData τ N Y) i j (sourceFactor τ N f) := rfl

theorem sourceFactor_coordinate_root (τ : FramedShape) (N : ℕ)
    (Y : Terminal.Data τ.wrap N d m) (i j : Fin d) (u : Fin 4) :
    Terminal.coordinate Y i j (sourceFactor τ.wrap N (rootColor τ u))=
      (Terminal.rows Y (wrapRoot τ),Terminal.circles Y (rootColumn τ u)) := rfl

noncomputable def rootHermiteProduct (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (S : Fin τ.wrap.squares ↪ Fin m) (C : Fin (τ.wrap.interior+2) ↪ Fin d) : ℝ :=
  ∏u : Fin 4,(sampleHermite d (sourceDegree τ.wrap (rootColor τ u))).eval
    (v (S (wrapRoot τ)) (C (rootColumn τ u)))

theorem rootHermiteProduct_eq_four (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (S : Fin τ.wrap.squares ↪ Fin m) (C : Fin (τ.wrap.interior+2) ↪ Fin d) :
    rootHermiteProduct τ v S C=
      v (S (wrapRoot τ)) (C 0)*v (S (wrapRoot τ)) (C 1)*v (S (wrapRoot τ)) (C 2)*v (S (wrapRoot τ)) (C 3) := by
  unfold rootHermiteProduct
  simp only [rootColor_degree,sampleHermite_one,Polynomial.eval_X]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  change v (S (wrapRoot τ)) (C 0)*(v (S (wrapRoot τ)) (C 1)*(v (S (wrapRoot τ)) (C 2)*v (S (wrapRoot τ)) (C 3)))=_
  ring

/-- The COMPLETE original signed Hermite product, including all degree0
colors, factors exactly. The only freshness is that already enforced by
its original injective S,C; no free path/query exclusion is introduced. -/
theorem wrap_source_product_cut (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (S : Fin τ.wrap.squares ↪ Fin m) (C : Fin (τ.wrap.interior+2) ↪ Fin d) :
    τ.wrap.toShape.labelingWeight v S C=
      rootHermiteProduct τ v S C*
        τ.toShape.labelingWeight v (restrictRows τ S) (restrictCircles τ C) := by
  rw [rootHermiteProduct_eq_four]
  exact WrapProductBridge.wrap_labelingWeight τ v S C

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.WrappedSource

end
