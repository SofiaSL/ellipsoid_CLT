import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.root.pair.gram.generated_kernels
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival

/-!
# Root survival

This module collects the following parts, each in its own section:

- `neighbor_transport`: Actual normal source adjacency continues along the Gram path
- `protected_free_classes`: Actual protected source classes and unrestricted free sample labels
- `root_survival`: The actual marked h2 survives outside its physical root row
-/

/-! ## `neighbor_transport` -/

section

/-! # Actual normal source adjacency continues along the Gram path

A physical Gram circle has only its two original edge endpoints. Two
distinct original source rows sharing a normal column therefore map to the
two consecutive literal Gram positions, in one of the two genuine
orientations. No partner-depth or path-continuation premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite

variable {B : Type*} {d m : ℕ}

/-- The original Gram-factor chart determines every physical circle endpoint. -/
theorem factorCircle_gram_rows (τ : B→ FramedShape) (l : B→ℕ)
    (f : ProductFactor τ l) (b : B) (e : Fin (l b)) (u : Fin 2)
    (hc : factorCircle τ l f=Sum.inr (Sum.inr ⟨b,e,u⟩)) :
    factorRow τ l f=Sum.inr ⟨b,e.castSucc⟩ ∨
      factorRow τ l f=Sum.inr ⟨b,e.succ⟩ := by
  rcases f with ⟨b',f⟩
  cases f with
  | inl f=>
    cases f with
    | inl x=>
      change (Sum.inl _ : PhysicalCircle τ l)=Sum.inr _ at hc
      cases hc
    | inr v=>fin_cases v <;> simp [factorCircle] at hc
  | inr x=>
    rcases x with ⟨e',v⟩
    have hh : (⟨b',e',⟨v.val%2,Nat.mod_lt _ (by omega)⟩⟩ : GramCircles l)=⟨b,e,u⟩:=
      Sum.inr.inj (Sum.inr.inj hc)
    have hb:=congrArg Sigma.fst hh
    change b'=b at hb
    subst b'
    have he:=congrArg (fun x : GramCircles l=>x.2.1.val) hh
    change e'.val=e.val at he
    have he' : e'=e:=Fin.ext he
    subst e'
    by_cases hv : v.val<2
    · exact Or.inl (by simp only [factorRow,hv,ite_true])
    · exact Or.inr (by simp only [factorRow,hv,ite_false])

/-- The literal other physical circle, rather than a supplied factor image,
is forced by the full numerical two-point fiber. -/
theorem source_circle_mate_of_twoPhysicalFiber (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q : Fin (τ b).squares) (u : SourceRowSlots (τ b) q)
    (t : PhysicalCircle τ l)
    (ht : TwoPhysicalCircleFiber τ l C D i j (sourcePhysicalCircle τ l ⟨b,u.1⟩) t) :
    factorCircle τ l (W.val.val (sourceSlot τ k l b q u)).1=t := by
  have hc : circleLabel τ l C D i j (factorCircle τ l (W.val.val (sourceSlot τ k l b q u)).1)=
      circleLabel τ l C D i j (sourcePhysicalCircle τ l ⟨b,u.1⟩) :=
    (circleLabel_factorCircle τ l S C A D i j _).trans
      (congrArg Prod.snd (W.property (sourceSlot τ k l b q u)))
  rcases ht.cover _ hc with he|he
  · exact False.elim (source_slot_mate_circle_ne τ k l S C A D i j W b q u he)
  · exact he

/-- Distinct neighboring source rows exhaust the two exact Gram endpoints.
The target direction is derived from the original Wick configuration. -/
theorem normal_source_neighbors_gram_endpoints (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q q' : Fin (τ b).squares) (hqq : q≠q')
    (c : Fin ((τ b).interior+2)) (hc : 0<(τ b).edge q c) (hc' : 0<(τ b).edge q' c)
    (r r' : PhysicalRow τ l)
    (hr : TwoPhysicalRowFiber τ l S A (Sum.inl ⟨b,q⟩) r)
    (hr' : TwoPhysicalRowFiber τ l S A (Sum.inl ⟨b,q'⟩) r')
    (b' : B) (e : Fin (l b')) (u : Fin 2)
    (ht : TwoPhysicalCircleFiber τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩)
      (Sum.inr (Sum.inr ⟨b',e,u⟩))) :
    (r=Sum.inr ⟨b',e.castSucc⟩ ∧ r'=Sum.inr ⟨b',e.succ⟩) ∨
      (r=Sum.inr ⟨b',e.succ⟩ ∧ r'=Sum.inr ⟨b',e.castSucc⟩) := by
  let x : SourceRowSlots (τ b) q:=⟨c,⟨0,hc⟩⟩
  let y : SourceRowSlots (τ b) q':=⟨c,⟨0,hc'⟩⟩
  have hrow:=source_row_mate_of_twoPhysicalFiber τ k l S C A D i j hanchor W ⟨b,q⟩ r hr x
  have hrow':=source_row_mate_of_twoPhysicalFiber τ k l S C A D i j hanchor W ⟨b,q'⟩ r' hr' y
  have hcol:=source_circle_mate_of_twoPhysicalFiber τ k l S C A D i j W b q x _ ht
  have hcol':=source_circle_mate_of_twoPhysicalFiber τ k l S C A D i j W b q' y _ ht
  have hends:=factorCircle_gram_rows τ l (W.val.val (sourceSlot τ k l b q x)).1 b' e u hcol
  have hends':=factorCircle_gram_rows τ l (W.val.val (sourceSlot τ k l b q' y)).1 b' e u hcol'
  rw [hrow] at hends
  rw [hrow'] at hends'
  have hne : r≠r' := by
    intro he
    have hs:=hr.sameLabel.trans ((congrArg (rowLabel τ l S A) he).trans hr'.sameLabel.symm)
    change (S b) q.succ=(S b) q'.succ at hs
    have hh:=congrArg Fin.val ((S b).injective hs)
    change q.val+1=q'.val+1 at hh
    exact hqq (Fin.ext (by omega))
  rcases hends with ha|ha <;> rcases hends' with hb|hb
  · exact False.elim (hne (ha.trans hb.symm))
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact False.elim (hne (ha.trans hb.symm))

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `protected_free_classes` -/

section

/-! # Actual protected source classes and unrestricted free sample labels

Original source rows and marked roots are protected against deletion on
the GENERATED quotient. Every other physical row is a true free walk
position. Arbitrary numerical coincidences with retained labels remain
allowed; one removed free generated sample therefore contributes exactly
m choices, rather than a depleted descending-factorial factor.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

noncomputable instance generatedRowQuotientFintype (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (P : RawPairing τ k l) :
    Fintype (Quotient (generatedRowSetoid τ k l P)) := Fintype.ofFinite _

noncomputable instance generatedCircleQuotientFintype (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (next : B → B) (P : RawPairing τ k l) :
    Fintype (Quotient (generatedCircleSetoid τ k l next P)) := Fintype.ofFinite _

noncomputable def protectedGeneratedRows (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (P : RawPairing τ k l) :
    Finset (Quotient (generatedRowSetoid τ k l P)) :=
  Finset.univ.image (fun x : Σ b : B, Fin ((τ b).squares+1) =>
    generatedSourceRowClass τ k l P x.1 x.2)

 theorem generatedSourceRowClass_mem_protected (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (P : RawPairing τ k l) (b : B)
    (a : Fin ((τ b).squares+1)) :
    generatedSourceRowClass τ k l P b a ∈ protectedGeneratedRows τ k l P :=
  Finset.mem_image.mpr ⟨⟨b,a⟩,Finset.mem_univ _,rfl⟩

 theorem protectedGeneratedRows_card_le (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (P : RawPairing τ k l) :
    (protectedGeneratedRows τ k l P).card ≤ ∑ b : B, ((τ b).squares+1) := by
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Σ b : B, Fin ((τ b).squares+1))))
    (f := fun x => generatedSourceRowClass τ k l P x.1 x.2)
  simpa only [protectedGeneratedRows,Finset.card_univ,Fintype.card_sigma,Fintype.card_fin] using h

 theorem unprotectedGeneratedRow_free (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (P : RawPairing τ k l)
    (R : Quotient (generatedRowSetoid τ k l P)) (hR : R ∉ protectedGeneratedRows τ k l P) :
    ∃ b : B, ∃ q : Fin (l b), Quotient.mk (generatedRowSetoid τ k l P)
      (Sum.inr ⟨b,q.castSucc⟩)=R := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep R
  cases x with
  | inl x =>
    rcases x with ⟨b,q⟩
    apply False.elim
    apply hR
    exact generatedSourceRowClass_mem_protected τ k l P b q.succ
  | inr x =>
    rcases x with ⟨b,q⟩
    induction q using Fin.lastCases with
    | last =>
      apply False.elim
      apply hR
      exact generatedSourceRowClass_mem_protected τ k l P b 0
    | cast q => exact ⟨b,q,rfl⟩

noncomputable def protectedGeneratedCircles (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (next : B → B) (P : RawPairing τ k l) :
    Finset (Quotient (generatedCircleSetoid τ k l next P)) :=
  (Finset.univ.image (fun x : Σ b : B, Fin ((τ b).interior+4) =>
    generatedSourceCircleClass τ k l next P x.1 x.2)) ∪
      (Finset.univ.image (fun x : B × Fin 2 =>
        Quotient.mk (generatedCircleSetoid τ k l next P) (Sum.inr (Sum.inl x))))

 theorem generatedSourceCircleClass_mem_protected (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (next : B → B) (P : RawPairing τ k l)
    (b : B) (a : Fin ((τ b).interior+4)) :
    generatedSourceCircleClass τ k l next P b a ∈ protectedGeneratedCircles τ k l next P :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨b,a⟩,Finset.mem_univ _,rfl⟩)

 theorem generatedOuterCircleClass_mem_protected (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (next : B → B) (P : RawPairing τ k l)
    (x : B × Fin 2) : Quotient.mk (generatedCircleSetoid τ k l next P)
      (Sum.inr (Sum.inl x)) ∈ protectedGeneratedCircles τ k l next P :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

 theorem unprotectedGeneratedCircle_free (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (next : B → B) (P : RawPairing τ k l)
    (R : Quotient (generatedCircleSetoid τ k l next P))
    (hR : R ∉ protectedGeneratedCircles τ k l next P) :
    ∃ b : B, ∃ e : Fin (l b), ∃ u : Fin 2,
      Quotient.mk (generatedCircleSetoid τ k l next P) (Sum.inr (Sum.inr ⟨b,e,u⟩))=R := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep R
  cases x with
  | inl x =>
    rcases x with ⟨b,a⟩
    exact False.elim (hR (generatedSourceCircleClass_mem_protected τ k l next P b a))
  | inr x =>
    cases x with
    | inl x => exact False.elim (hR (generatedOuterCircleClass_mem_protected τ k l next P x))
    | inr x => exact ⟨x.1,x.2.1,x.2.2,rfl⟩

/-- Fixed labels on protected classes impose no exclusion on the values
of genuinely free sample classes. -/
noncomputable def fixedProtectedLabelsEquiv {α β : Type*} (P : Finset α) (g : α → β) :
    {f : α → β // ∀ a ∈ P, f a=g a} ≃ ({a : α // a ∉ P} → β) where
  toFun f a := f.val a.val
  invFun f := ⟨fun a => if h : a ∈ P then g a else f ⟨a,h⟩,by
    intro a ha
    exact dite_eq_left ha⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    by_cases ha : a ∈ P
    · exact (dite_eq_left ha).trans (f.property a ha).symm
    · exact dite_eq_right ha
  right_inv f := by
    funext a
    exact dite_eq_right a.property

 theorem fixedProtectedLabels_card {α : Type*} [Fintype α] (P : Finset α) (m : ℕ)
    (g : α → Fin m) :
    Nat.card {f : α → Fin m // ∀ a ∈ P, f a=g a} =
      m ^ Nat.card {a : α // a ∉ P} := by
  rw [Nat.card_congr (fixedProtectedLabelsEquiv P g)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

 theorem generatedFreeSampleLabels_card (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (P : RawPairing τ k l) (m : ℕ)
    (g : Quotient (generatedRowSetoid τ k l P) → Fin m) :
    Nat.card {f : Quotient (generatedRowSetoid τ k l P) → Fin m //
      ∀ R ∈ protectedGeneratedRows τ k l P, f R=g R} =
      m ^ Nat.card {R : Quotient (generatedRowSetoid τ k l P) //
        R ∉ protectedGeneratedRows τ k l P} :=
  fixedProtectedLabels_card (protectedGeneratedRows τ k l P) m g

 theorem fixedOutsideLabels_card {α : Type*} [Fintype α] (F : Finset α) (m : ℕ)
    (g : α → Fin m) :
    Nat.card {f : α → Fin m // ∀ a ∉ F, f a=g a} = m ^ F.card := by
  have h := fixedProtectedLabels_card (Finset.univ \ F) m g
  have he : {a : α // a ∉ (Finset.univ \ F)} ≃ {a : α // a ∈ F} :=
    Equiv.subtypeEquivRight (fun a => by simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,not_not])
  have hc : Nat.card {a : α // a ∉ (Finset.univ \ F)} = F.card := by
    rw [Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hc] at h
  simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and] using h

 theorem generatedSourceRow_labels_preserved_outside_free (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) (P : RawPairing τ k l)
    (F : Finset (Quotient (generatedRowSetoid τ k l P)))
    (hF : Disjoint F (protectedGeneratedRows τ k l P))
    {β : Type*} (f g : Quotient (generatedRowSetoid τ k l P) → β)
    (he : ∀ R ∉ F, f R=g R) (b : B) (a : Fin ((τ b).squares+1)) :
    f (generatedSourceRowClass τ k l P b a)=g (generatedSourceRowClass τ k l P b a) := by
  apply he
  intro hm
  exact (Finset.disjoint_left.mp hF) hm (generatedSourceRowClass_mem_protected τ k l P b a)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `root_survival` -/

section

/-! # The actual marked h2 survives outside its physical root row

The final walk endpoint has only two distinct-coordinate h1 factors. In the
zero-length case these are the two offdiagonal outer ports. Every other
root-row factor has a different injective source coordinate. Thus both slots
of the retained h2 cannot fit inside that one physical row. Free walk labels
may repeat; no assertion across responded copies is made.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram

variable {B : Type*} {d m : ℕ}

def markedRootRow (τ : B→ FramedShape) (l : B→ℕ) (b : B) : PhysicalRow τ l:=
  Sum.inr ⟨b,Fin.last (l b)⟩

def markedFactor (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) : ProductFactor τ l:=
  ⟨b,Sum.inl (Sum.inr (VerticalRootPairWick.highPort (k b)))⟩

def markedSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (r : Fin 2) :
    GlobalSlots (productDegree τ k l):=⟨markedFactor τ k l b,⟨r.val,by
      change r.val< VerticalRootPairWick.extraDegree (k b) (VerticalRootPairWick.highPort (k b))
      rw [VerticalRootPairWick.highPort_degree]
      exact r.isLt⟩⟩

def rootLowFactor (τ : B→ FramedShape) (l : B→ℕ) (b : B) (u : Fin 2) : ProductFactor τ l:=
  if h : l b=0 then
    ⟨b,Sum.inl (Sum.inr ⟨u.val,by have hu:=u.isLt;omega⟩)⟩
  else
    ⟨b,Sum.inr (⟨l b-1,by omega⟩,⟨u.val+2,by have hu:=u.isLt;omega⟩)⟩

private def rowCopy (τ : B→ FramedShape) (l : B→ℕ) : PhysicalRow τ l→ B:=
  Sum.elim Sigma.fst Sigma.fst

private theorem factorRow_copy (τ : B→ FramedShape) (l : B→ℕ) (f : ProductFactor τ l) :
    rowCopy τ l (factorRow τ l f)=f.1 := by
  rcases f with ⟨b,f⟩
  cases f with
  | inr f=>rfl
  | inl f=>cases f <;> rfl

private def rootColumn (τ : FramedShape) (C : Fin (τ.interior+4)↪Fin d)
    (i j : Fin d) : Fin 6→ Fin d:=![i,j,C 0,C 1,C 2,C 3]

private theorem movingExtra_snd (τ : FramedShape) (S : Fin (τ.squares+1)↪Fin m)
    (C : Fin (τ.interior+4)↪Fin d) (a : Fin m) (i j : Fin d) (u : Fin 6) :
    (movingExtraCoordinate τ S C a i j u).2=rootColumn τ C i j u := by
  fin_cases u <;> rfl

private theorem compatible_root_extra_lt_two (τ : FramedShape) (k : Fin 3)
    (C : Fin (τ.interior+4)↪Fin d) (i j : Fin d) (u : Fin 6)
    (hne : u≠VerticalRootPairWick.highPort k)
    (hc : rootColumn τ C i j u=rootColumn τ C i j (VerticalRootPairWick.highPort k)) :
    u.val<2 := by
  fin_cases k <;> fin_cases u <;>
    simp_all [VerticalRootPairWick.highPort,rootColumn,C.injective.eq_iff]
  all_goals
    have hh:=congrArg Fin.val hc
    norm_num at hh
    simp only [Nat.mod_eq_of_lt (show 2<τ.interior+4 by omega),
      Nat.mod_eq_of_lt (show 3<τ.interior+4 by omega)] at hh
    omega

/-- The true physical-root/coordinate conditions determine an actual low
factor; no mate identity is supplied. -/
private theorem internal_other_factor_is_low (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (b : B) (f : ProductFactor τ l)
    (hr : factorRow τ l f=markedRootRow τ l b)
    (hcoord : productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) f=
      productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) (markedFactor τ k l b))
    (hne : f≠markedFactor τ k l b) : ∃u : Fin 2,f=rootLowFactor τ l b u := by
  rcases f with ⟨b',f⟩
  have hb:=congrArg (rowCopy τ l) hr
  rw [factorRow_copy] at hb
  change b'=b at hb
  subst b'
  cases f with
  | inl f=>
    cases f with
    | inl x=>
      change (Sum.inl _ : PhysicalRow τ l)=Sum.inr _ at hr
      cases hr
    | inr v=>
      have hv : v≠VerticalRootPairWick.highPort (k b) := by
        intro h
        subst v
        exact hne rfl
      have hc:=congrArg Prod.snd hcoord
      change (movingExtraCoordinate (τ b) (S b) (C b) (walkOutput l A b) (i b) (j b) v).2=
        (movingExtraCoordinate (τ b) (S b) (C b) (walkOutput l A b) (i b) (j b)
          (VerticalRootPairWick.highPort (k b))).2 at hc
      rw [movingExtra_snd,movingExtra_snd] at hc
      have hlt:=compatible_root_extra_lt_two (τ b) (k b) (C b) (i b) (j b) v hv hc
      change (Sum.inr (⟨b,if v.val<2 then 0 else Fin.last (l b)⟩ : WalkRows l) :
        PhysicalRow τ l)=Sum.inr ⟨b,Fin.last (l b)⟩ at hr
      have hwalk:=Sum.inr.inj hr
      have hz:=congrArg (fun x : WalkRows l=>x.2.val) hwalk
      simp only [hlt,ite_true] at hz
      change 0=l b at hz
      have hl : l b=0:=hz.symm
      refine ⟨⟨v.val,hlt⟩,?_⟩
      simp only [rootLowFactor,dite_eq_left hl]
  | inr x=>
    rcases x with ⟨e,u⟩
    change (Sum.inr (⟨b,if u.val<2 then e.castSucc else e.succ⟩ : WalkRows l) :
      PhysicalRow τ l)=Sum.inr ⟨b,Fin.last (l b)⟩ at hr
    have hv:=congrArg (fun x : WalkRows l=>x.2.val) (Sum.inr.inj hr)
    by_cases hu : u.val<2
    · simp only [hu,ite_true] at hv
      change e.val=l b at hv
      have he:=e.isLt
      omega
    · simp only [hu,ite_false] at hv
      change e.val+1=l b at hv
      have hl : l b≠0:=by omega
      let u' : Fin 2:=⟨u.val-2,by have h:=u.isLt;omega⟩
      refine ⟨u',?_⟩
      simp only [rootLowFactor,dite_eq_right hl]
      apply congrArg (fun z : Fin (l b)×Fin 4=>(⟨b,Sum.inr z⟩ : ProductFactor τ l))
      apply Prod.ext
      · apply Fin.ext
        dsimp
        omega
      · apply Fin.ext
        dsimp [u']
        have h:=u.isLt
        omega

private theorem rootLowFactor_degree (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (u : Fin 2) : productDegree τ k l (rootLowFactor τ l b u)=1 := by
  by_cases hl : l b=0
  · simp only [rootLowFactor,dite_eq_left hl]
    fin_cases u <;> simp [productDegree,degree,VerticalRootPairWick.degree,VerticalRootPairWick.extraDegree]
  · rw [rootLowFactor,dite_eq_right hl]
    rfl

private theorem rootLowCoordinate_injective (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (b : B) (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2) :
    Function.Injective (fun u : Fin 2=>
      productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) (rootLowFactor τ l b u)) := by
  intro u v h
  have hc:=congrArg Prod.snd h
  by_cases hl : l b=0
  · simp only [rootLowFactor,dite_eq_left hl] at hc
    fin_cases u <;> fin_cases v <;>
      simp_all [productCoordinate,coordinate,movingRootCoordinate,movingExtraCoordinate]
  · have hd : (D b ⟨l b-1,by omega⟩).1≠(D b ⟨l b-1,by omega⟩).2:=hD _
    simp only [rootLowFactor,dite_eq_right hl] at hc
    fin_cases u <;> fin_cases v <;>
      simp_all [productCoordinate,coordinate,gramTraceCoordinate,pathLabels]
    all_goals exact False.elim ((hD _) hc.symm)

private theorem globalSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have hrs : r=s:=Fin.ext hv
  subst s
  rfl

/-- The retained h2 has a true external PHYSICAL-row mate in the augmented
source/walk configuration. No path-label injectivity is assumed. -/
theorem marked_root_has_external_slot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2) :
    ∃r : Fin 2,factorRow τ l (W.val.val (markedSlot τ k l b r)).1≠markedRootRow τ l b := by
  by_contra h
  push Not at h
  obtain ⟨u,hu⟩:=internal_other_factor_is_low τ k l S C A D i j b
    (W.val.val (markedSlot τ k l b 0)).1 (h 0) (W.property _) (W.val.property.2 _)
  obtain ⟨v,hv⟩:=internal_other_factor_is_low τ k l S C A D i j b
    (W.val.val (markedSlot τ k l b 1)).1 (h 1) (W.property _) (W.val.property.2 _)
  have hc:=(W.property (markedSlot τ k l b 0)).trans (W.property (markedSlot τ k l b 1)).symm
  change productCoordinate τ l S C (walkOutput l A) i j
      (fun b=>pathLabels (A b) (D b)) (W.val.val (markedSlot τ k l b 0)).1=
    productCoordinate τ l S C (walkOutput l A) i j
      (fun b=>pathLabels (A b) (D b)) (W.val.val (markedSlot τ k l b 1)).1 at hc
  rw [hu,hv] at hc
  have huv:=rootLowCoordinate_injective τ l S C A D i j b hij hD hc
  subst v
  have hd:=rootLowFactor_degree τ k l b u
  have hz0:=lt_of_lt_of_eq (W.val.val (markedSlot τ k l b 0)).2.isLt
    ((congrArg (productDegree τ k l) hu).trans hd)
  have hz1:=lt_of_lt_of_eq (W.val.val (markedSlot τ k l b 1)).2.isLt
    ((congrArg (productDegree τ k l) hv).trans hd)
  have he:=globalSlot_ext _ _ (hu.trans hv.symm) (by omega)
  have hs:=(W.val.val).injective he
  have hn:=congrArg (fun x : GlobalSlots (productDegree τ k l)=>x.2.val) hs
  change (0 : ℕ)=1 at hn
  omega

/-- The actual marked sample has another physical occurrence, including
when this occurrence is inside the same responded copy. -/
theorem marked_root_has_other_sample (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2) :
    ∃x : PhysicalRow τ l,rowLabel τ l S A x=S b 0 ∧ x≠markedRootRow τ l b := by
  obtain ⟨r,hr⟩:=marked_root_has_external_slot τ k l S C A D i j W b hij hD
  refine ⟨factorRow τ l (W.val.val (markedSlot τ k l b r)).1,?_,hr⟩
  have hc:=congrArg Prod.fst (W.property (markedSlot τ k l b r))
  have hm : (productCoordinate τ l S C (walkOutput l A) i j
      (fun b=>pathLabels (A b) (D b)) (markedSlot τ k l b r).1).1=S b 0 := by
    change (movingExtraCoordinate (τ b) (S b) (C b) (walkOutput l A b) (i b) (j b)
      (VerticalRootPairWick.highPort (k b))).1=S b 0
    generalize hk : k b=t
    fin_cases t <;> rfl
  exact (rowLabel_factorRow τ l S C A D i j hanchor _).trans (hc.trans hm)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
