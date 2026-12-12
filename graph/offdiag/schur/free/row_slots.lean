import graph.offdiag.schur.source.label_equiv
import graph.vertical.diagonal_mixed_root_wick

/-!
# Row slots

This module collects the following parts, each in its own section:

- `root_label_sum`: Signed free-root class sums in the actual Schur source quotient
- `label_fiber`: Exact exterior/free numerical-label splitting at the actual matching
- `row_slots`: Four literal H₁ slots at every later Schur walk position
-/

/-! ## `root_label_sum` -/

section

/-! # Signed free-root class sums in the actual Schur source quotient

Free classes are computed as the complement of the images of all original
source and Gram circles. Every remaining class has an actual output-root
representative. Its original numerical-label sum is bounded before taking
absolute values; no factor of d is charged for such a class.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalTraceFreeDiagonalWick
open GramRankOne

variable {B Q : Type*} [Fintype B] [Fintype Q] {d : ℕ}

theorem rootClassLabelSum_eq_product (a : Fin d) (r : B→ Q) :
    (∑c : Q→ Fin d,∏b : B,traceFreeDiagonalWeight a (c (r b)))=
      ∏q : Q,rootOnlyCircleLabelSum a (Fintype.card {b : B // r b=q}) := by
  classical
  have hp (c : Q→ Fin d) : (∏b : B,traceFreeDiagonalWeight a (c (r b)))=
      ∏q : Q,(traceFreeDiagonalWeight a (c q))^(Fintype.card {b : B // r b=q}) := by
    simpa only [Finset.prod_const,Finset.card_univ] using
      (Fintype.prod_fiberwise' r (fun q=>traceFreeDiagonalWeight a (c q))).symm
  simp_rw [hp]
  symm
  simpa only [rootOnlyCircleLabelSum] using
    (Fintype.prod_sum (fun q : Q=>fun c : Fin d=>
      (traceFreeDiagonalWeight a c)^(Fintype.card {b : B // r b=q})))

/-- This is a signed sum of the coupled root labels, rather than a product
of independent expectations or an absolute-value Wick envelope. -/
theorem abs_rootClassLabelSum_le_one (hd : d≠0) (a : Fin d) (r : B→ Q)
    (hr : Function.Surjective r) :
    |∑c : Q→ Fin d,∏b : B,traceFreeDiagonalWeight a (c (r b))|≤1 := by
  rw [rootClassLabelSum_eq_product,Finset.abs_prod]
  calc
    _≤∏_q : Q,(1 : ℝ):=by
      apply Finset.prod_le_prod₀
      · intro q _
        exact abs_nonneg _
      · intro q _
        obtain ⟨b,hb⟩:=hr q
        have hc : 0< Fintype.card {b : B // r b=q}:=
          Fintype.card_pos_iff.mpr ⟨⟨b,hb⟩⟩
        exact abs_rootOnlyCircleLabelSum_le_one hd a hc
    _=1:=by simp

end EllipsoidFitting.Graph.VerticalTraceFreeDiagonalWick

namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open GramRankOne InitialWrapHermite
variable {I : Type*} [Fintype I]

noncomputable local instance freeRootCircleQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def externalCircleClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : SourceCircles τ ⊕ VerticalRootPairGramWick.GramCircles l→ Quotient (circleSetoid τ l s P):=
  Sum.elim (fun c=>Quotient.mk _ (.inl c)) (fun c=>Quotient.mk _ (.inr (.inl c)))

noncomputable def externalCircleClasses (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Finset (Quotient (circleSetoid τ l s P)):=
  Finset.univ.image (externalCircleClass τ l s P)

def rootCircleClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) : Quotient (circleSetoid τ l s P):=
  Quotient.mk _ (.inr (.inr b))

abbrev FreeCircleClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s):=
  {c : Quotient (circleSetoid τ l s P) // c∉externalCircleClasses τ l s P}

abbrev FreeRoot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s):=
  {b : I // rootCircleClass τ l s P b∉externalCircleClasses τ l s P}

noncomputable def freeRootClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : FreeRoot τ l s P) : FreeCircleClass τ l s P:=
  ⟨rootCircleClass τ l s P b.val,b.property⟩

/-- No extra unlabeled component is supplied: every free circle class
has a literal output-root representative in the actual generated quotient. -/
theorem freeRootClass_surjective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Function.Surjective (freeRootClass τ l s P):=by
  intro C
  rcases C with ⟨C,hC⟩
  obtain ⟨c,hc⟩:=Quotient.exists_rep C
  subst C
  cases c with
  | inl c=>
    exfalso
    exact hC (Finset.mem_image.mpr ⟨.inl c,Finset.mem_univ _,rfl⟩)
  | inr c=>
    cases c with
    | inl c=>
      exfalso
      exact hC (Finset.mem_image.mpr ⟨.inr c,Finset.mem_univ _,rfl⟩)
    | inr b=>
      exact ⟨⟨b,hC⟩,rfl⟩

/-- At a tested diagonal coordinate, the COMPLETE label sum of all actual
free output-circle classes has absolute value at most one. -/
theorem abs_actual_freeRootClassLabelSum_le_one {d : ℕ} (hd : d≠0) (a : Fin d)
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s) :
    |∑c : FreeCircleClass τ l s P→ Fin d,
      ∏b : FreeRoot τ l s P,traceFreeDiagonalWeight a (c (freeRootClass τ l s P b))|≤1:=by
  have hh:=VerticalTraceFreeDiagonalWick.abs_rootClassLabelSum_le_one hd a
    (freeRootClass τ l s P) (freeRootClass_surjective τ l s P)
  convert hh using 1
  apply congrArg abs
  apply Finset.sum_congr
  · ext c
    simp only [Finset.mem_univ]
  · intro c _
    rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `label_fiber` -/

section

/-! # Exact exterior/free numerical-label splitting at the actual matching

All embedding and unequal-Gram-port constraints involve only exterior
circle classes. Thus the free-root coordinate labels form a full function
fiber over the genuine remaining row and circle labels.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} [Fintype I]

noncomputable local instance schurFreeSplitQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

abbrev ExternalCircleClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s):=
  {c : Quotient (circleSetoid τ l s P) // c∈externalCircleClasses τ l s P}

noncomputable def externalClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (c : SourceCircles τ ⊕ VerticalRootPairGramWick.GramCircles l) : ExternalCircleClass τ l s P:=
  ⟨externalCircleClass τ l s P c,Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩⟩

structure ExternalLabels (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (d m : ℕ) where
  row : Quotient (rowSetoid τ l s P)→ Fin m
  circle : ExternalCircleClass τ l s P→ Fin d
  sourceRow_injective : ∀b,Function.Injective
    (fun q : Fin (τ b).squares=>row (Quotient.mk _ (.inl ⟨b,q⟩)))
  sourceCircle_injective : ∀b,Function.Injective
    (fun c : Fin ((τ b).interior+2)=>circle (externalClass τ l s P (.inl ⟨b,c⟩)))
  gram_distinct : ∀b (e : Fin (l b)),
    circle (externalClass τ l s P (.inr ⟨b,(e,0)⟩))≠
      circle (externalClass τ l s P (.inr ⟨b,(e,1)⟩))

section Fixed
variable {τ : I→ FramedShape} {l : I→ℕ} {s : I→ Fin 2}
  {P : RawPairing τ l s} {d m : ℕ}

@[ext] theorem ExternalLabels.ext {X Y : ExternalLabels τ l s P d m}
    (hr : X.row=Y.row) (hc : X.circle=Y.circle) : X=Y:=by
  cases X
  cases Y
  cases hr
  cases hc
  rfl

noncomputable instance externalLabelsFintype : Fintype (ExternalLabels τ l s P d m):=
  Fintype.ofInjective (fun X=>(X.row,X.circle)) (fun _ _ h=>
    ExternalLabels.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

noncomputable def ExternalLabels.fullCircle (X : ExternalLabels τ l s P d m)
    (f : FreeCircleClass τ l s P→ Fin d) (C : Quotient (circleSetoid τ l s P)) : Fin d:=
  if hC : C∈externalCircleClasses τ l s P then X.circle ⟨C,hC⟩ else f ⟨C,hC⟩

@[simp] theorem ExternalLabels.fullCircle_external (X : ExternalLabels τ l s P d m)
    (f : FreeCircleClass τ l s P→ Fin d) (C : ExternalCircleClass τ l s P) :
    X.fullCircle f C.val=X.circle C:=by
  simp only [ExternalLabels.fullCircle,dite_eq_left C.property]

@[simp] theorem ExternalLabels.fullCircle_free (X : ExternalLabels τ l s P d m)
    (f : FreeCircleClass τ l s P→ Fin d) (C : FreeCircleClass τ l s P) :
    X.fullCircle f C.val=f C:=by
  simp only [ExternalLabels.fullCircle,dite_eq_right C.property]

noncomputable def ExternalLabels.assemble (X : ExternalLabels τ l s P d m)
    (f : FreeCircleClass τ l s P→ Fin d) : GeneratedLabels τ l s P d m where
  row:=X.row
  circle:=X.fullCircle f
  sourceRow_injective:=X.sourceRow_injective
  sourceCircle_injective:=by
    intro b a c h
    have h' : X.circle (externalClass τ l s P (.inl ⟨b,a⟩))=
        X.circle (externalClass τ l s P (.inl ⟨b,c⟩)):=by
      simpa only [←ExternalLabels.fullCircle_external X f,externalClass,externalCircleClass,Sum.elim_inl,Sum.elim_inr] using h
    exact X.sourceCircle_injective b h'
  gram_distinct:=by
    intro b e h
    apply X.gram_distinct b e
    simpa only [←ExternalLabels.fullCircle_external X f,externalClass,externalCircleClass,Sum.elim_inl,Sum.elim_inr] using h

noncomputable def GeneratedLabels.externalLabels (X : GeneratedLabels τ l s P d m) :
    ExternalLabels τ l s P d m where
  row:=X.row
  circle:=fun C=>X.circle C.val
  sourceRow_injective:=X.sourceRow_injective
  sourceCircle_injective:=X.sourceCircle_injective
  gram_distinct:=X.gram_distinct

noncomputable def GeneratedLabels.freeLabels (X : GeneratedLabels τ l s P d m) :
    FreeCircleClass τ l s P→ Fin d:=fun C=>X.circle C.val

theorem GeneratedLabels.assemble_split (X : GeneratedLabels τ l s P d m) :
    X.externalLabels.assemble X.freeLabels=X:=by
  apply GeneratedLabels.ext
  · rfl
  · funext C
    change (if hC : C∈externalCircleClasses τ l s P then X.circle C else X.circle C)=X.circle C
    split_ifs <;> rfl

theorem ExternalLabels.split_assemble (X : ExternalLabels τ l s P d m)
    (f : FreeCircleClass τ l s P→ Fin d) :
    ((X.assemble f).externalLabels,(X.assemble f).freeLabels)=(X,f):=by
  apply Prod.ext
  · apply ExternalLabels.ext
    · rfl
    · funext C
      exact X.fullCircle_external f C
  · funext C
    exact X.fullCircle_free f C

noncomputable def generatedLabelsFreeFiberEquiv : GeneratedLabels τ l s P d m ≃
    ExternalLabels τ l s P d m×(FreeCircleClass τ l s P→ Fin d) where
  toFun X:=(X.externalLabels,X.freeLabels)
  invFun X:=X.1.assemble X.2
  left_inv:=GeneratedLabels.assemble_split
  right_inv X:=ExternalLabels.split_assemble X.1 X.2

noncomputable def sameRawLabelsFreeFiberEquiv : SameRawLabels τ l s P d m ≃
    ExternalLabels τ l s P d m×(FreeCircleClass τ l s P→ Fin d):=
  sameRawGeneratedLabelsEquiv.trans generatedLabelsFreeFiberEquiv

/-- This full function fiber is an actual inverse equivalence, rather
than a relaxation to numerical labels that fail source injectivity. -/
theorem sameRawLabelsFreeFiber_card : Nat.card (SameRawLabels τ l s P d m)=
    Nat.card (ExternalLabels τ l s P d m)*d^(Nat.card (FreeCircleClass τ l s P)):=by
  rw [Nat.card_congr sameRawLabelsFreeFiberEquiv,Nat.card_prod,Nat.card_fun,Nat.card_fin]

end Fixed
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `row_slots` -/

section

/-! # Four literal H₁ slots at every later Schur walk position

The output H₂ row is excluded by construction. A later position receives
the previous Gram edge and either the next Gram edge or the actual source
boundary. All original colors and every numerical collision are retained.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*}

def rowCopy (τ : I→ FramedShape) (l : I→ℕ) : Row τ l→ I:=Sum.elim Sigma.fst Sigma.fst
def factorCopy (τ : I→ FramedShape) (l : I→ℕ) : Factor τ l→ I:=Sum.elim Sigma.fst id

theorem rowCopy_factorRow (τ : I→ FramedShape) (l : I→ℕ) (f : Factor τ l) :
    rowCopy τ l (factorRow τ l f)=factorCopy τ l f:=by
  cases f with
  | inr b=>rfl
  | inl f=>rcases f with ⟨b,f⟩;cases f with
    | inr g=>rfl
    | inl f=>cases f <;> rfl

def freeRowFactor (τ : I→ FramedShape) (l : I→ℕ) (b : I) (q : Fin (l b)) (u : Fin 4) : Factor τ l:=
  if hu : u.val<2 then .inl ⟨b,.inr (q,⟨u.val+2,by omega⟩)⟩
  else if hq : q.val+1=l b then .inl ⟨b,.inl (.inr ⟨u.val-2,by have h:=u.isLt;omega⟩)⟩
  else .inl ⟨b,.inr (⟨q.val+1,by have h:=q.isLt;omega⟩,⟨u.val-2,by have h:=u.isLt;omega⟩)⟩

theorem freeRowFactor_degree (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (l b)) (u : Fin 4) : sectorDegree τ l s (freeRowFactor τ l b q u)=1:=by
  unfold freeRowFactor
  split_ifs <;> rfl

def freeRowSlot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (l b)) (u : Fin 4) : GlobalSlots (sectorDegree τ l s):=
  ⟨freeRowFactor τ l b q u,⟨0,by rw [freeRowFactor_degree];omega⟩⟩

theorem freeRowSlot_row (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (l b)) (u : Fin 4) :
    factorRow τ l (freeRowSlot τ l s b q u).1=.inr ⟨b,q.succ⟩:=by
  change factorRow τ l (freeRowFactor τ l b q u)=_
  unfold freeRowFactor
  split_ifs with hu hq
  · simp only [factorRow,show ¬u.val+2<2 by omega,ite_false]
  · apply congrArg (fun a : Fin (l b+1)=>(Sum.inr (⟨b,a⟩ : VerticalRootPairGramWick.WalkRows l) : Row τ l))
    exact Fin.ext hq.symm
  · have hv : u.val-2<2:=by have h:=u.isLt;omega
    simp only [factorRow,hv,ite_true]
    rfl

private def freeFactorCode (τ : I→ FramedShape) (l : I→ℕ) (b : I) (q : Fin (l b)) : Factor τ l→ℕ
  | .inl ⟨_,.inl (.inr u)⟩=>u.val+2
  | .inl ⟨_,.inr f⟩=>if f.1.val=q.val then f.2.val-2 else f.2.val+2
  | _=>0

private theorem freeFactorCode_apply (τ : I→ FramedShape) (l : I→ℕ)
    (b : I) (q : Fin (l b)) (u : Fin 4) :
    freeFactorCode τ l b q (freeRowFactor τ l b q u)=u.val:=by
  unfold freeRowFactor
  split_ifs with hu hq
  · simp only [freeFactorCode,ite_true]
    omega
  · change u.val-2+2=u.val
    omega
  · simp only [freeFactorCode,show q.val+1≠q.val by omega,ite_false]
    have h:=u.isLt
    omega

theorem freeRowSlot_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (l b)) : Function.Injective (freeRowSlot τ l s b q):=by
  intro u v h
  have he:=congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>freeFactorCode τ l b q z.1) h
  simp only [freeRowSlot,freeFactorCode_apply] at he
  exact Fin.ext he

theorem freeRowFactor_covers (τ : I→ FramedShape) (l : I→ℕ)
    (b : I) (q : Fin (l b)) (f : Factor τ l)
    (hr : factorRow τ l f=.inr ⟨b,q.succ⟩) :
    ∃u : Fin 4,freeRowFactor τ l b q u=f:=by
  have hb:=congrArg (rowCopy τ l) hr
  rw [rowCopy_factorRow] at hb
  cases f with
  | inr b'=>
    change b'=b at hb
    subst b'
    change (Sum.inr (⟨b,0⟩ : VerticalRootPairGramWick.WalkRows l) : Row τ l)=.inr ⟨b,q.succ⟩ at hr
    have hh:=congrArg (fun r : VerticalRootPairGramWick.WalkRows l=>r.2.val) (Sum.inr.inj hr)
    change 0=q.val+1 at hh
    omega
  | inl f=>
    rcases f with ⟨b',f⟩
    change b'=b at hb
    subst b'
    cases f with
    | inl f=>
      cases f with
      | inl f=>cases hr
      | inr v=>
        change (Sum.inr (⟨b,Fin.last (l b)⟩ : VerticalRootPairGramWick.WalkRows l) : Row τ l)=.inr ⟨b,q.succ⟩ at hr
        have hh:=congrArg (fun r : VerticalRootPairGramWick.WalkRows l=>r.2.val) (Sum.inr.inj hr)
        change l b=q.val+1 at hh
        let u : Fin 4:=⟨v.val+2,by have h:=v.isLt;omega⟩
        refine ⟨u,?_⟩
        simp only [freeRowFactor,show ¬u.val<2 by dsimp [u];omega,
          hh.symm,dite_eq_left]
        apply congrArg (fun z : Fin 2=>(Sum.inl ⟨b,Sum.inl (Sum.inr z)⟩ : Factor τ l))
        exact Fin.ext (by dsimp [u];omega)
    | inr f=>
      rcases f with ⟨e,v⟩
      change (Sum.inr (⟨b,if v.val<2 then e.castSucc else e.succ⟩ : VerticalRootPairGramWick.WalkRows l) : Row τ l)=
        .inr ⟨b,q.succ⟩ at hr
      have hh:=congrArg (fun r : VerticalRootPairGramWick.WalkRows l=>r.2.val) (Sum.inr.inj hr)
      by_cases hv : v.val<2
      · simp only [hv,ite_true] at hh
        change e.val=q.val+1 at hh
        have hq : q.val+1≠l b:=by have h:=e.isLt;omega
        let u : Fin 4:=⟨v.val+2,by omega⟩
        refine ⟨u,?_⟩
        simp only [freeRowFactor,show ¬u.val<2 by dsimp [u];omega,hq]
        apply congrArg (fun z : Fin (l b)×Fin 4=>(Sum.inl ⟨b,Sum.inr z⟩ : Factor τ l))
        apply Prod.ext <;> apply Fin.ext
        · exact hh.symm
        · dsimp [u];omega
      · simp only [hv,ite_false] at hh
        change e.val+1=q.val+1 at hh
        have he : e=q:=Fin.ext (by omega)
        subst e
        let u : Fin 4:=⟨v.val-2,by have h:=v.isLt;omega⟩
        have hu : u.val<2:=by dsimp [u];have h:=v.isLt;omega
        refine ⟨u,?_⟩
        simp only [freeRowFactor,hu,dite_eq_left]
        apply congrArg (fun z : Fin (l b)×Fin 4=>(Sum.inl ⟨b,Sum.inr z⟩ : Factor τ l))
        apply Prod.ext
        · rfl
        · exact Fin.ext (by dsimp [u];omega)

theorem freeSlot_ext {τ : I→ FramedShape} {l : I→ℕ} {s : I→ Fin 2}
    (z w : GlobalSlots (sectorDegree τ l s)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  have hu : u=v:=Fin.ext hv
  subst v
  rfl

theorem freeRowSlot_covers (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (l b)) (z : GlobalSlots (sectorDegree τ l s))
    (hz : factorRow τ l z.1=.inr ⟨b,q.succ⟩) :
    ∃u : Fin 4,freeRowSlot τ l s b q u=z:=by
  obtain ⟨u,hu⟩:=freeRowFactor_covers τ l b q z.1 hz
  refine ⟨u,freeSlot_ext _ _ hu ?_⟩
  have hd:=congrArg (sectorDegree τ l s) hu
  rw [freeRowFactor_degree] at hd
  have hz:=lt_of_lt_of_eq z.2.isLt hd.symm
  change 0=z.2.val
  omega

noncomputable def freeRowSlotsEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (l b)) :
    Fin 4≃{z : GlobalSlots (sectorDegree τ l s) // factorRow τ l z.1=.inr ⟨b,q.succ⟩}:=
  Equiv.ofBijective (fun u=>⟨freeRowSlot τ l s b q u,freeRowSlot_row τ l s b q u⟩) (by
    constructor
    · intro u v h
      exact freeRowSlot_injective τ l s b q (congrArg Subtype.val h)
    · intro z
      obtain ⟨u,hu⟩:=freeRowSlot_covers τ l s b q z.val z.property
      exact ⟨u,Subtype.ext hu⟩)

theorem freeRowSlots_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (q : Fin (l b)) :
    Nat.card {z : GlobalSlots (sectorDegree τ l s) // factorRow τ l z.1=.inr ⟨b,q.succ⟩}=4:=by
  rw [←Nat.card_congr (freeRowSlotsEquiv τ l s b q),Nat.card_fin]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
