import graph.vertical.root.pair.selected.clean_circle_classes
import graph.vertical.root.pair.structural.source_at_length
import graph.multi.walk.two.walk_clean

/-!
# Clean

This module collects the following parts, each in its own section:

- `clean_source_circles`: The original protected source-circle injection is preserved and reflected by the actual distinct-walk clean primitive. Every fixed circle, including isolated ghost metadata, is retained. At most one s
- `clean_source_row_chart`: Literal protected source-row transport in the actual distinct-walk clean primitive. The source root is the LAST original Gram position, which the interior insertion fixes. A source copy contains at mo
- `clean_source_row_classes`: Exact original protected source-row injection through the genuine selected clean primitive. Literal old selected endpoint mates supply the row quotient; no source-domain or numerical independence prem
- `clean_structural_stability`: Genuine original structural source admissibility is preserved and reflected by a distinct-walk clean primitive. The retained outer trace, all protected source positions and ghost circles are included.
-/

/-! ## `clean_source_circles` -/

section

/-! The original protected source-circle injection is preserved and
reflected by the actual distinct-walk clean primitive. Every fixed circle,
including isolated ghost metadata, is retained. At most one selected
source walk belongs to any one source copy. No numerical fiber is split. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {B : Type}

def sourceWalkCopy : B⊕B→ Option B
  | .inl _=>none
  | .inr b=>some b

def sourceCircleCopyAt (σ : B→ FramedShape) (L : B⊕B→ℕ) : CircleAt σ L→ Option B
  | .inl (.inl ⟨b,_⟩)=>some b
  | .inl (.inr _)=>none
  | .inr ⟨j,_,_⟩=>sourceWalkCopy j

 theorem sourceWalkCopy_eq_some_iff (j : B⊕B) (b : B) :
    sourceWalkCopy j=some b ↔ j=.inr b := by
  cases j <;> simp [sourceWalkCopy]

 theorem sourceCircleCopyAt_marker (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B)
    (z : SourceCircleMarker (σ b) (L (.inr b))) :
    sourceCircleCopyAt σ L (sourceCircleMarkerAt σ L b z)=some b := by
  cases z <;> rfl

 theorem sourceCircleMarkerAt_injective (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B) :
    Function.Injective (sourceCircleMarkerAt σ L b) := by
  intro z w he
  cases z <;> cases w <;> simp_all [sourceCircleMarkerAt]

 theorem sourceCircleCopyAt_exists_marker (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B)
    (x : CircleAt σ L) (hx : sourceCircleCopyAt σ L x=some b) :
    ∃z,sourceCircleMarkerAt σ L b z=x := by
  cases x with
  | inl x=>cases x with
    | inl x=>
      rcases x with ⟨a,u⟩
      have ha : a=b:=Option.some.inj hx
      subst a
      exact ⟨.inl u,rfl⟩
    | inr x=>cases hx
  | inr x=>
    rcases x with ⟨j,e,u⟩
    have hj : j=.inr b:=(sourceWalkCopy_eq_some_iff j b).mp hx
    subst j
    exact ⟨.inr (e,u),rfl⟩

 theorem sourceCircleMarkerAt_injective_class_iff (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b : B) {Q : Type*} (f : CircleAt σ L→ Q) :
    Function.Injective (fun z=>f (sourceCircleMarkerAt σ L b z)) ↔
      ∀x y,sourceCircleCopyAt σ L x=some b→ sourceCircleCopyAt σ L y=some b→ f x=f y→ x=y := by
  constructor
  · intro h x y hx hy he
    obtain ⟨z,rfl⟩:=sourceCircleCopyAt_exists_marker σ L b x hx
    obtain ⟨w,rfl⟩:=sourceCircleCopyAt_exists_marker σ L b y hy
    exact congrArg (sourceCircleMarkerAt σ L b) (h he)
  · intro h z w he
    exact sourceCircleMarkerAt_injective σ L b
      (h _ _ (sourceCircleCopyAt_marker σ L b z) (sourceCircleCopyAt_marker σ L b w) he)

/-- A literal old/fresh quotient chart transfers protected injectivity.
The fresh-label condition is checked below from the actual two distinct
selected walk indices; it is not a domain-invariance hypothesis. -/
 theorem protectedCopy_injective_coproduct_iff {A A' J Q Q' K : Type*}
    (E : A⊕J≃A') (D : Q'≃Q⊕K) (f : A→ Q) (f' : A'→ Q')
    (copy : A→ Option B) (copy' : A'→ Option B) (freshCopy : J→ Option B)
    (freshLabel : J→ K) (b : B)
    (ho : ∀x,D (f' (E (.inl x)))=.inl (f x))
    (hn : ∀j,D (f' (E (.inr j)))=.inr (freshLabel j))
    (hco : ∀x,copy' (E (.inl x))=copy x)
    (hcn : ∀j,copy' (E (.inr j))=freshCopy j)
    (hf : ∀j k,freshCopy j=some b→ freshCopy k=some b→ freshLabel j=freshLabel k→ j=k) :
    (∀x y,copy' x=some b→ copy' y=some b→ f' x=f' y→ x=y) ↔
      ∀x y,copy x=some b→ copy y=some b→ f x=f y→ x=y := by
  constructor
  · intro h x y hx hy he
    have hu:=h (E (.inl x)) (E (.inl y)) (by rw [hco];exact hx) (by rw [hco];exact hy)
      (D.injective (by rw [ho,ho,he]))
    exact Sum.inl.inj (E.injective hu)
  · intro h x y hx hy he
    obtain ⟨z,rfl⟩:=E.surjective x
    obtain ⟨w,rfl⟩:=E.surjective y
    have he':=congrArg D he
    cases z with
    | inl z=>cases w with
      | inl w=>
        rw [ho,ho] at he'
        exact congrArg (fun a=>E (.inl a)) (h z w (by rwa [hco] at hx) (by rwa [hco] at hy) (Sum.inl.inj he'))
      | inr w=>rw [ho,hn] at he';cases he'
    | inr z=>cases w with
      | inl w=>rw [hn,ho] at he';cases he'
      | inr w=>
        rw [hn,hn] at he'
        exact congrArg (fun a=>E (.inr a)) (hf z w (by rwa [hcn] at hx) (by rwa [hcn] at hy) (Sum.inr.inj he'))

namespace SelectedCircles
variable {n m : ℕ}
noncomputable def cleanPhysicalCircleEquiv (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (m+1)) :
    CircleAt σ (setLengths L b c n m)⊕(Fin 2×Fin 2)≃
      CircleAt σ (setLengths L b c (n+1) (m+1)) :=
  (Equiv.sumCongr (circleEquiv σ L b c hbc n m).symm (Equiv.refl _)).trans
    ((StationaryTwoWalkSource.circleEquiv p q).trans (circleEquiv σ L b c hbc (n+1) (m+1)))

 theorem cleanOldCircle_sourceCopy (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (m+1))
    (x : CircleAt σ (setLengths L b c n m)) :
    sourceCircleCopyAt σ (setLengths L b c (n+1) (m+1))
      (cleanOldCircle σ L b c hbc p q x)=sourceCircleCopyAt σ (setLengths L b c n m) x := by
  obtain ⟨z,rfl⟩:=(circleEquiv σ L b c hbc n m).surjective x
  unfold cleanOldCircle
  rw [Equiv.symm_apply_apply]
  cases z with
  | inl z=>cases z with
    | inl z=>cases z <;> rfl
    | inr z=>rfl
  | inr z=>rcases z with ⟨ed,u⟩;cases ed <;> rfl

 theorem cleanFreshCircle_sourceCopy (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (m+1)) (j u : Fin 2) :
    sourceCircleCopyAt σ (setLengths L b c (n+1) (m+1))
      (cleanFreshCircle σ L b c hbc p q j u)=sourceWalkCopy (if j=0 then b else c) := by
  fin_cases j <;> rfl

 theorem fresh_sourceCircle_label_injective (b c : B⊕B) (hbc : b≠c) (a : B)
    (π : Equiv.Perm (Fin 2)) (x y : Fin 2×Fin 2)
    (hx : sourceWalkCopy (if x.1=0 then b else c)=some a)
    (hy : sourceWalkCopy (if y.1=0 then b else c)=some a)
    (he : gramCorePathNewCoordinateLabel π x=gramCorePathNewCoordinateLabel π y) : x=y := by
  have hj : x.1=y.1 := by
    have hxy : (if x.1=0 then b else c)=(if y.1=0 then b else c):=
      ((sourceWalkCopy_eq_some_iff _ a).mp hx).trans ((sourceWalkCopy_eq_some_iff _ a).mp hy).symm
    rcases x with ⟨j,u⟩
    rcases y with ⟨k,v⟩
    fin_cases j <;> fin_cases k <;> simp_all
  rcases x with ⟨j,u⟩
  rcases y with ⟨k,v⟩
  dsimp only at hj
  subst k
  have hu : u=v := by
    fin_cases j
    · exact he
    · exact π.symm.injective he
  exact congrArg (Prod.mk j) hu

section Kernel
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (next : B→ B)
  (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n m)
local notation "P₀" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n m P
local notation "Q₀" => StationaryTwoWalkSource.rawInsert
  (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) p q side π P
local notation "Q" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc (n+1) (m+1) Q₀

 theorem inserted_sourceCircle_injective_iff (a : B) :
    Function.Injective (fun z : SourceCircleMarker (σ a) ((setLengths L b c (n+1) (m+1)) (.inr a))=>
      Quotient.mk (circleSetoidAt σ κ (setLengths L b c (n+1) (m+1)) next Q)
        (sourceCircleMarkerAt σ (setLengths L b c (n+1) (m+1)) a z)) ↔
    Function.Injective (fun z : SourceCircleMarker (σ a) ((setLengths L b c n m) (.inr a))=>
      Quotient.mk (circleSetoidAt σ κ (setLengths L b c n m) next P₀)
        (sourceCircleMarkerAt σ (setLengths L b c n m) a z)) := by
  rw [sourceCircleMarkerAt_injective_class_iff,sourceCircleMarkerAt_injective_class_iff]
  exact protectedCopy_injective_coproduct_iff
    (cleanPhysicalCircleEquiv σ L b c hbc p q)
    (insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P)
    (Quotient.mk _) (Quotient.mk _)
    (sourceCircleCopyAt σ (setLengths L b c n m))
    (sourceCircleCopyAt σ (setLengths L b c (n+1) (m+1)))
    (fun z : Fin 2×Fin 2=>sourceWalkCopy (if z.1=0 then b else c))
    (gramCorePathNewCoordinateLabel π) a
    (insertedCircleQuotientEquiv_old σ κ L b c hbc next p q side π P)
    (fun z=>insertedCircleQuotientEquiv_fresh σ κ L b c hbc next p q side π P z.1 z.2)
    (cleanOldCircle_sourceCopy σ L b c hbc p q)
    (fun z=>cleanFreshCircle_sourceCopy σ L b c hbc p q z.1 z.2)
    (fresh_sourceCircle_label_injective b c hbc a π)
end Kernel
end SelectedCircles
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `clean_source_row_chart` -/

section

/-! Literal protected source-row transport in the actual distinct-walk
clean primitive. The source root is the LAST original Gram position,
which the interior insertion fixes. A source copy contains at most one
fresh protected physical row, although both fresh rows share one class. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right setLengths_other)
variable {B : Type}

def walkSourceRowCopy (j : B⊕B) (k : ℕ) (i : Fin (k+1)) : Option B:=
  match j with
  | .inl b=>if i.val=k then some b else none
  | .inr b=>some b

def sourceRowCopyAt (σ : B→ FramedShape) (L : B⊕B→ℕ) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) L→ Option B
  | .inl ⟨b,_⟩=>some b
  | .inr ⟨j,i⟩=>walkSourceRowCopy j (L j) i

 theorem sourceRowCopyAt_marker (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B)
    (z : SourceRowMarker (σ b) (L (.inr b))) :
    sourceRowCopyAt σ L (sourceRowMarkerAt σ L b z)=some b := by
  cases z with
  | none=>simp [sourceRowMarkerAt,sourceRowCopyAt,walkSourceRowCopy]
  | some z=>cases z <;> rfl

 theorem sourceRowMarkerAt_injective (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B) :
    Function.Injective (sourceRowMarkerAt σ L b) := by
  intro z w he
  cases z with
  | none=>cases w with
    | none=>rfl
    | some w=>cases w <;> simp_all [sourceRowMarkerAt]
  | some z=>cases w with
    | none=>cases z <;> simp_all [sourceRowMarkerAt]
    | some w=>cases z <;> cases w <;> simp_all [sourceRowMarkerAt]

 theorem sourceRowCopyAt_exists_marker (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B)
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) L) (hx : sourceRowCopyAt σ L x=some b) :
    ∃z,sourceRowMarkerAt σ L b z=x := by
  cases x with
  | inl x=>
    rcases x with ⟨a,q⟩
    have ha : a=b:=Option.some.inj hx
    subst a
    exact ⟨some (.inr q),rfl⟩
  | inr x=>
    rcases x with ⟨j,i⟩
    cases j with
    | inl a=>
      change (if i.val=L (.inl a) then some a else none)=some b at hx
      split_ifs at hx with hi
      · have ha : a=b:=Option.some.inj hx
        subst a
        have he : i=Fin.last (L (.inl b)):=Fin.ext hi
        subst i
        exact ⟨none,rfl⟩
    | inr a=>
      have ha : a=b:=Option.some.inj hx
      subst a
      exact ⟨some (.inl i),rfl⟩

 theorem sourceRowMarkerAt_injective_class_iff (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b : B) {Q : Type*} (f : MultiWalkSource.Row (SourceRows σ) (B⊕B) L→ Q) :
    Function.Injective (fun z=>f (sourceRowMarkerAt σ L b z)) ↔
      ∀x y,sourceRowCopyAt σ L x=some b→ sourceRowCopyAt σ L y=some b→ f x=f y→ x=y := by
  constructor
  · intro h x y hx hy he
    obtain ⟨z,rfl⟩:=sourceRowCopyAt_exists_marker σ L b x hx
    obtain ⟨w,rfl⟩:=sourceRowCopyAt_exists_marker σ L b y hy
    exact congrArg (sourceRowMarkerAt σ L b) (h he)
  · intro h z w he
    exact sourceRowMarkerAt_injective σ L b
      (h _ _ (sourceRowCopyAt_marker σ L b z) (sourceRowCopyAt_marker σ L b w) he)

 theorem walkSourceRowCopy_oldPosition (j : B⊕B) {k : ℕ} (e : Fin k) (i : Fin (k+1)) :
    walkSourceRowCopy j (k+1) (StationaryTwoWalkSource.oldPosition e i)=walkSourceRowCopy j k i := by
  cases j with
  | inr b=>rfl
  | inl b=>
    have hi : StationaryTwoWalkSource.oldPosition e i=Fin.last (k+1) ↔ i=Fin.last k := by
      constructor
      · intro he
        exact StationaryTwoWalkSource.oldPosition_injective e
          (he.trans (StationaryTwoWalkSource.oldPosition_last e).symm)
      · rintro rfl
        exact StationaryTwoWalkSource.oldPosition_last e
    have hv : (StationaryTwoWalkSource.oldPosition e i).val=k+1 ↔ i.val=k := by
      simpa only [Fin.ext_iff,Fin.val_last] using hi
    simp only [walkSourceRowCopy,hv]

 theorem walkSourceRowCopy_freshIndex (j : B⊕B) {k : ℕ} (e : Fin k) :
    walkSourceRowCopy j (k+1) (StationaryTwoWalkSource.freshIndex e)=sourceWalkCopy j := by
  cases j with
  | inr b=>rfl
  | inl b=>
    have hn : (StationaryTwoWalkSource.freshIndex e).val≠k+1 := by
      have he:=e.isLt
      change e.val+1≠k+1
      omega
    simp [walkSourceRowCopy,sourceWalkCopy,hn]

namespace SelectedCircles
variable {n m : ℕ}

def selectedRowCopy (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B) (n m : ℕ) :
    StationaryTwoWalkSource.PhysicalRow (MultiWalkSource.TwoWalk.RetainedRow (R:=SourceRows σ) L b c) n m→ Option B
  | .inl (.inl ⟨a,_⟩)=>some a
  | .inl (.inr ⟨j,i⟩)=>walkSourceRowCopy j.val (L j.val) i
  | .inr (.inl i)=>walkSourceRowCopy b n i
  | .inr (.inr i)=>walkSourceRowCopy c m i

 theorem selectedRowCopy_chart (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (hbc : b≠c) (n m : ℕ)
    (x : StationaryTwoWalkSource.PhysicalRow (MultiWalkSource.TwoWalk.RetainedRow (R:=SourceRows σ) L b c) n m) :
    sourceRowCopyAt σ (setLengths L b c n m)
      (MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc n m x)=selectedRowCopy σ L b c n m x := by
  cases x with
  | inl x=>cases x with
    | inl x=>rfl
    | inr x=>
      rcases x with ⟨⟨j,hj⟩,i⟩
      cases j <;>
        simp [selectedRowCopy,sourceRowCopyAt,walkSourceRowCopy,MultiWalkSource.TwoWalk.rowEquiv,
          MultiWalkSource.TwoWalk.rowForward,setLengths_other L b c _ n m hj.1 hj.2]
  | inr x=>cases x with
    | inl i=>cases b <;>
        simp [selectedRowCopy,sourceRowCopyAt,walkSourceRowCopy,MultiWalkSource.TwoWalk.rowEquiv,
          MultiWalkSource.TwoWalk.rowForward,setLengths_left L _ c hbc n m]
    | inr i=>cases c <;>
        simp [selectedRowCopy,sourceRowCopyAt,walkSourceRowCopy,MultiWalkSource.TwoWalk.rowEquiv,
          MultiWalkSource.TwoWalk.rowForward,setLengths_right]

noncomputable def cleanOldRow (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (hbc : b≠c) (e : Fin n) (f : Fin m) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLengths L b c n m)→
      MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLengths L b c (n+1) (m+1)):=fun x=>
  MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc (n+1) (m+1)
    (StationaryTwoWalkSource.rowEquiv e f
      (.inl ((MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc n m).symm x)))

noncomputable def cleanFreshRow (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (hbc : b≠c) (e : Fin n) (f : Fin m) (j : Fin 2) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLengths L b c (n+1) (m+1)):=
  MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc (n+1) (m+1)
    (StationaryTwoWalkSource.rowEquiv e f (.inr j))

noncomputable def cleanPhysicalRowEquiv (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (b c : B⊕B) (hbc : b≠c) (e : Fin n) (f : Fin m) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLengths L b c n m)⊕Fin 2≃
      MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLengths L b c (n+1) (m+1)):=
  (Equiv.sumCongr (MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc n m).symm
    (Equiv.refl _)).trans ((StationaryTwoWalkSource.rowEquiv e f).trans
      (MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc (n+1) (m+1)))

 theorem cleanOldRow_sourceCopy (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (hbc : b≠c) (e : Fin n) (f : Fin m)
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLengths L b c n m)) :
    sourceRowCopyAt σ (setLengths L b c (n+1) (m+1)) (cleanOldRow σ L b c hbc e f x)=
      sourceRowCopyAt σ (setLengths L b c n m) x := by
  obtain ⟨z,rfl⟩:=(MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc n m).surjective x
  unfold cleanOldRow
  rw [Equiv.symm_apply_apply,selectedRowCopy_chart,selectedRowCopy_chart]
  cases z with
  | inl z=>cases z <;> rfl
  | inr z=>cases z <;> exact walkSourceRowCopy_oldPosition _ _ _

 theorem cleanFreshRow_sourceCopy (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (hbc : b≠c) (e : Fin n) (f : Fin m) (j : Fin 2) :
    sourceRowCopyAt σ (setLengths L b c (n+1) (m+1)) (cleanFreshRow σ L b c hbc e f j)=
      sourceWalkCopy (if j=0 then b else c) := by
  unfold cleanFreshRow
  rw [selectedRowCopy_chart]
  fin_cases j <;> exact walkSourceRowCopy_freshIndex _ _

 theorem fresh_sourceRow_label_injective (b c : B⊕B) (hbc : b≠c) (a : B)
    (j k : Fin 2) (hj : sourceWalkCopy (if j=0 then b else c)=some a)
    (hk : sourceWalkCopy (if k=0 then b else c)=some a) (_he : (0 : Fin 1)=0) : j=k := by
  have hxy : (if j=0 then b else c)=(if k=0 then b else c):=
    ((sourceWalkCopy_eq_some_iff _ a).mp hj).trans ((sourceWalkCopy_eq_some_iff _ a).mp hk).symm
  fin_cases j <;> fin_cases k <;> simp_all

end SelectedCircles
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `clean_source_row_classes` -/

section

/-! Exact original protected source-row injection through the genuine
selected clean primitive. Literal old selected endpoint mates supply the
row quotient; no source-domain or numerical independence premise does. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {B : Type} {n m : ℕ}
section Kernel
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (e : Fin n) (f : Fin m)
  (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n m)
  (hP : StationaryTwoWalkSource.CrossMates
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) e f side P)
local notation "D" => MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c
local notation "α" => MultiWalkSource.TwoWalk.retainedAttachment (retainedAttachment σ) L b c
local notation "P₀" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n m P
local notation "Q₀" => StationaryTwoWalkSource.rawInsert D (StationaryTwoWalkSource.endpointIndex e (side 0))
  (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P
local notation "Q" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc (n+1) (m+1) Q₀
include hP

noncomputable def insertedRowQuotientEquiv :
    Quotient (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
      (setLengths L b c (n+1) (m+1)) Q)≃
      Quotient (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        (setLengths L b c n m) P₀)⊕Fin 1:=
  (MultiWalkSource.TwoWalk.rowQuotientChartEquiv (retainedDegree σ κ) (retainedAttachment σ)
    L b c hbc (n+1) (m+1) Q₀).symm.trans
    ((StationaryTwoWalkSource.rowQuotientEquiv D α e f side π P hP).trans
      (Equiv.sumCongr (MultiWalkSource.TwoWalk.rowQuotientChartEquiv (retainedDegree σ κ)
        (retainedAttachment σ) L b c hbc n m P) (Equiv.refl _)))

 theorem insertedRowQuotientEquiv_old
    (x : MultiWalkSource.Row (SourceRows σ) (B⊕B) (setLengths L b c n m)) :
    insertedRowQuotientEquiv σ κ L b c hbc e f side π P hP
      (Quotient.mk _ (cleanOldRow σ L b c hbc e f x))=.inl (Quotient.mk _ x) := by
  change (Equiv.sumCongr (MultiWalkSource.TwoWalk.rowQuotientChartEquiv (retainedDegree σ κ)
    (retainedAttachment σ) L b c hbc n m P) (Equiv.refl _))
    (StationaryTwoWalkSource.rowQuotientEquiv D α e f side π P hP
      (Quotient.mk _ ((MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc (n+1) (m+1)).symm
        (cleanOldRow σ L b c hbc e f x))))=_
  unfold cleanOldRow
  rw [Equiv.symm_apply_apply,StationaryTwoWalkSource.rowQuotientEquiv_old]
  change Sum.inl (Quotient.mk _ ((MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc n m)
    ((MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc n m).symm x)))=_
  rw [Equiv.apply_symm_apply]

 theorem insertedRowQuotientEquiv_fresh (j : Fin 2) :
    insertedRowQuotientEquiv σ κ L b c hbc e f side π P hP
      (Quotient.mk _ (cleanFreshRow σ L b c hbc e f j))=.inr 0 := by
  change (Equiv.sumCongr (MultiWalkSource.TwoWalk.rowQuotientChartEquiv (retainedDegree σ κ)
    (retainedAttachment σ) L b c hbc n m P) (Equiv.refl _))
    (StationaryTwoWalkSource.rowQuotientEquiv D α e f side π P hP
      (Quotient.mk _ ((MultiWalkSource.TwoWalk.rowEquiv (R:=SourceRows σ) L b c hbc (n+1) (m+1)).symm
        (cleanFreshRow σ L b c hbc e f j))))=_
  unfold cleanFreshRow
  rw [Equiv.symm_apply_apply,StationaryTwoWalkSource.rowQuotientEquiv_fresh]
  rfl

 theorem inserted_sourceRow_injective_iff (a : B) :
    Function.Injective (fun z : SourceRowMarker (σ a) ((setLengths L b c (n+1) (m+1)) (.inr a))=>
      Quotient.mk (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        (setLengths L b c (n+1) (m+1)) Q)
        (sourceRowMarkerAt σ (setLengths L b c (n+1) (m+1)) a z)) ↔
    Function.Injective (fun z : SourceRowMarker (σ a) ((setLengths L b c n m) (.inr a))=>
      Quotient.mk (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        (setLengths L b c n m) P₀)
        (sourceRowMarkerAt σ (setLengths L b c n m) a z)) := by
  rw [sourceRowMarkerAt_injective_class_iff,sourceRowMarkerAt_injective_class_iff]
  exact protectedCopy_injective_coproduct_iff
    (cleanPhysicalRowEquiv σ L b c hbc e f)
    (insertedRowQuotientEquiv σ κ L b c hbc e f side π P hP)
    (Quotient.mk _) (Quotient.mk _)
    (sourceRowCopyAt σ (setLengths L b c n m))
    (sourceRowCopyAt σ (setLengths L b c (n+1) (m+1)))
    (fun j : Fin 2=>sourceWalkCopy (if j=0 then b else c))
    (fun _ : Fin 2=>(0 : Fin 1)) a
    (insertedRowQuotientEquiv_old σ κ L b c hbc e f side π P hP)
    (insertedRowQuotientEquiv_fresh σ κ L b c hbc e f side π P hP)
    (cleanOldRow_sourceCopy σ L b c hbc e f)
    (cleanFreshRow_sourceCopy σ L b c hbc e f)
    (fresh_sourceRow_label_injective b c hbc a)
end Kernel
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.SelectedCircles

end

/-! ## `clean_structural_stability` -/

section

/-! Genuine original structural source admissibility is preserved and
reflected by a distinct-walk clean primitive. The retained outer trace,
all protected source positions and ghost circles are included. This is a
raw-domain theorem; no independent numerical-label factorization follows. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk
  (setLengths setLengths_left setLengths_right setLengths_other cleanOldEdge cleanOldEdge_left cleanOldEdge_right cleanOldEdge_other
    cleanFreshEdge cleanFreshEdge_zero cleanFreshEdge_one cleanOriginalEdgeEquiv cleanOriginalEdgeEquiv_old cleanOriginalEdgeEquiv_new)
variable {B : Type} [Fintype B]

omit [Fintype B] in
def AllGramProperAt (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) : Prop:=
  ∀j (e : Fin (L j)),(Quotient.mk (circleSetoidAt σ κ L next P) (.inr ⟨j,e,0⟩))≠
    Quotient.mk _ (.inr ⟨j,e,1⟩)

 omit [Fintype B] in
 theorem structurallyAdmissibleAt_allGramProper (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (h : StructurallyAdmissibleAt σ κ L next P) : AllGramProperAt σ κ L next P := by
  intro j e
  cases j with
  | inl b=>exact h.2.2.2 b e
  | inr b=>exact structurallyAdmissibleAt_sourceGram_proper σ κ L next P h b e

namespace SelectedCircles
variable {n m : ℕ}
 omit [Fintype B] in
 theorem cleanOldCircle_gram (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (hbc : b≠c) (p : Fin (n+1)) (q : Fin (m+1))
    (a : MultiWalkSource.Edge (setLengths L b c n m)) (u : Fin 2) :
    cleanOldCircle σ L b c hbc p q (.inr ⟨a.1,a.2,u⟩)=
      .inr ⟨(cleanOldEdge L b c hbc p q a).1,(cleanOldEdge L b c hbc p q a).2,u⟩ := by
  rcases a with ⟨j,e⟩
  by_cases hjb : j=b
  · subst j
    let e0 : Fin n:=⟨e.val,by simpa only [setLengths_left L b c hbc] using e.isLt⟩
    have ha : (⟨b,e⟩ : MultiWalkSource.Edge (setLengths L b c n m))=
        ⟨b,⟨e0.val,by simpa only [setLengths_left L b c hbc] using e0.isLt⟩⟩:=rfl
    change cleanOldCircle σ L b c hbc p q (.inr ⟨(⟨b,e⟩ : MultiWalkSource.Edge _).1,(⟨b,e⟩ : MultiWalkSource.Edge _).2,u⟩)=_
    rw [ha,cleanOldEdge_left]
    change cleanOldCircle σ L b c hbc p q
      (circleEquiv σ L b c hbc n m (.inr (.inl e0,u)))=_
    unfold cleanOldCircle
    rw [Equiv.symm_apply_apply]
    rfl
  · by_cases hjc : j=c
    · subst j
      let e0 : Fin m:=⟨e.val,by simpa only [setLengths_right] using e.isLt⟩
      have ha : (⟨c,e⟩ : MultiWalkSource.Edge (setLengths L b c n m))=
          ⟨c,⟨e0.val,by simpa only [setLengths_right] using e0.isLt⟩⟩:=rfl
      change cleanOldCircle σ L b c hbc p q (.inr ⟨(⟨c,e⟩ : MultiWalkSource.Edge _).1,(⟨c,e⟩ : MultiWalkSource.Edge _).2,u⟩)=_
      rw [ha,cleanOldEdge_right]
      change cleanOldCircle σ L b c hbc p q
        (circleEquiv σ L b c hbc n m (.inr (.inr e0,u)))=_
      unfold cleanOldCircle
      rw [Equiv.symm_apply_apply]
      rfl
    · let e0 : Fin (L j):=⟨e.val,by simpa only [setLengths_other L b c j n m hjb hjc] using e.isLt⟩
      have ha : (⟨j,e⟩ : MultiWalkSource.Edge (setLengths L b c n m))=
          ⟨j,⟨e0.val,by simpa only [setLengths_other L b c j n m hjb hjc] using e0.isLt⟩⟩:=rfl
      change cleanOldCircle σ L b c hbc p q (.inr ⟨(⟨j,e⟩ : MultiWalkSource.Edge _).1,(⟨j,e⟩ : MultiWalkSource.Edge _).2,u⟩)=_
      rw [ha,cleanOldEdge_other L b c hbc p q j hjb hjc e0]
      change cleanOldCircle σ L b c hbc p q
        (circleEquiv σ L b c hbc n m (.inl (.inr ⟨⟨j,hjb,hjc⟩,e0,u⟩)))=_
      unfold cleanOldCircle
      rw [Equiv.symm_apply_apply]
      rfl

 omit [Fintype B] in
 theorem cleanFreshCircle_gram (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (hbc : b≠c) (p : Fin (n+1)) (q : Fin (m+1)) (j u : Fin 2) :
    cleanFreshCircle σ L b c hbc p q j u=
      .inr ⟨(cleanFreshEdge L b c hbc p q j).1,(cleanFreshEdge L b c hbc p q j).2,u⟩ := by
  have hj : j=0∨j=1 := by
    have h:=j.isLt
    by_cases hz : j.val=0
    · exact Or.inl (Fin.ext hz)
    · exact Or.inr (Fin.ext (by omega))
  rcases hj with rfl|rfl
  · rw [cleanFreshEdge_zero];rfl
  · rw [cleanFreshEdge_one];rfl

 theorem fresh_coordinate_label_injective (π : Equiv.Perm (Fin 2)) (j : Fin 2) :
    Function.Injective (fun u : Fin 2=>gramCorePathNewCoordinateLabel π (j,u)) := by
  intro u v he
  fin_cases j
  · exact he
  · exact π.symm.injective he

section CircleKernel
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (next : B→ B)
  (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n m)
local notation "P₀" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n m P
local notation "Q₀" => StationaryTwoWalkSource.rawInsert
  (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) p q side π P
local notation "Q" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc (n+1) (m+1) Q₀

 omit [Fintype B] in
 theorem inserted_oldCircle_ne_iff (x y : CircleAt σ (setLengths L b c n m)) :
    (Quotient.mk (circleSetoidAt σ κ (setLengths L b c (n+1) (m+1)) next Q)
      (cleanOldCircle σ L b c hbc p q x))≠Quotient.mk _ (cleanOldCircle σ L b c hbc p q y) ↔
    (Quotient.mk (circleSetoidAt σ κ (setLengths L b c n m) next P₀) x)≠Quotient.mk _ y := by
  constructor
  · intro h he
    apply h
    apply (insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P).injective
    rw [insertedCircleQuotientEquiv_old,insertedCircleQuotientEquiv_old,he]
  · intro h he
    have hh:=congrArg (insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P) he
    rw [insertedCircleQuotientEquiv_old,insertedCircleQuotientEquiv_old] at hh
    exact h (Sum.inl.inj hh)

 omit [Fintype B] in
 theorem inserted_freshCircle_ne (j : Fin 2) :
    (Quotient.mk (circleSetoidAt σ κ (setLengths L b c (n+1) (m+1)) next Q)
      (cleanFreshCircle σ L b c hbc p q j 0))≠Quotient.mk _ (cleanFreshCircle σ L b c hbc p q j 1) := by
  intro he
  have hh:=congrArg (insertedCircleQuotientEquiv σ κ L b c hbc next p q side π P) he
  rw [insertedCircleQuotientEquiv_fresh,insertedCircleQuotientEquiv_fresh] at hh
  exact (by decide : (0 : Fin 2)≠1) (fresh_coordinate_label_injective π j (Sum.inr.inj hh))

 omit [Fintype B] in
 theorem inserted_allGramProper_iff :
    AllGramProperAt σ κ (setLengths L b c (n+1) (m+1)) next Q ↔
      AllGramProperAt σ κ (setLengths L b c n m) next P₀ := by
  constructor
  · intro h j e
    have hh:=h (cleanOldEdge L b c hbc p q ⟨j,e⟩).1 (cleanOldEdge L b c hbc p q ⟨j,e⟩).2
    rw [←cleanOldCircle_gram,←cleanOldCircle_gram] at hh
    exact (inserted_oldCircle_ne_iff σ κ L b c hbc next p q side π P _ _).mp hh
  · intro h j e
    have hh : ∀a : MultiWalkSource.Edge (setLengths L b c (n+1) (m+1)),
        (Quotient.mk (circleSetoidAt σ κ (setLengths L b c (n+1) (m+1)) next Q) (.inr ⟨a.1,a.2,0⟩))≠
          Quotient.mk _ (.inr ⟨a.1,a.2,1⟩) := by
      intro a
      obtain ⟨z,rfl⟩:=(cleanOriginalEdgeEquiv L b c hbc p q).surjective a
      cases z with
      | inl z=>
        rw [cleanOriginalEdgeEquiv_old,←cleanOldCircle_gram,←cleanOldCircle_gram]
        exact (inserted_oldCircle_ne_iff σ κ L b c hbc next p q side π P _ _).mpr (h z.1 z.2)
      | inr z=>
        rw [cleanOriginalEdgeEquiv_new,←cleanFreshCircle_gram,←cleanFreshCircle_gram]
        exact inserted_freshCircle_ne σ κ L b c hbc next p q side π P z
    exact hh ⟨j,e⟩

 omit [Fintype B] in
 theorem inserted_outerProper_iff :
    (∀a,(Quotient.mk (circleSetoidAt σ κ (setLengths L b c (n+1) (m+1)) next Q) (.inl (.inr (a,0))))≠
      Quotient.mk _ (.inl (.inr (a,1)))) ↔
    ∀a,(Quotient.mk (circleSetoidAt σ κ (setLengths L b c n m) next P₀) (.inl (.inr (a,0))))≠
      Quotient.mk _ (.inl (.inr (a,1))) := by
  constructor
  · intro h a
    have hh:=(inserted_oldCircle_ne_iff σ κ L b c hbc next p q side π P (.inl (.inr (a,0))) (.inl (.inr (a,1))))
    rw [cleanOldCircle_metadata,cleanOldCircle_metadata] at hh
    exact hh.mp (h a)
  · intro h a
    have hh:=(inserted_oldCircle_ne_iff σ κ L b c hbc next p q side π P (.inl (.inr (a,0))) (.inl (.inr (a,1))))
    rw [cleanOldCircle_metadata,cleanOldCircle_metadata] at hh
    exact hh.mpr (h a)
end CircleKernel

section Structural
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (next : B→ B) (e : Fin n) (f : Fin m)
  (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n m)
  (hP : StationaryTwoWalkSource.CrossMates (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) e f side P)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n m P
local notation "Q₀" => StationaryTwoWalkSource.rawInsert (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) p q side π P
local notation "Q" => MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc (n+1) (m+1) Q₀
include hP

 omit [Fintype B] in
 theorem inserted_structurallyAdmissibleAt_iff :
    StructurallyAdmissibleAt σ κ (setLengths L b c (n+1) (m+1)) next Q ↔
      StructurallyAdmissibleAt σ κ (setLengths L b c n m) next P₀ := by
  constructor
  · intro h
    refine ⟨fun a=>(inserted_sourceRow_injective_iff σ κ L b c hbc e f side π P hP a).mp (h.1 a),
      fun a=>(inserted_sourceCircle_injective_iff σ κ L b c hbc next p q side π P a).mp (h.2.1 a),
      (inserted_outerProper_iff σ κ L b c hbc next p q side π P).mp h.2.2.1,?_⟩
    exact fun a d=>(inserted_allGramProper_iff σ κ L b c hbc next p q side π P).mp
      (structurallyAdmissibleAt_allGramProper σ κ _ next Q h) (.inl a) d
  · intro h
    refine ⟨fun a=>(inserted_sourceRow_injective_iff σ κ L b c hbc e f side π P hP a).mpr (h.1 a),
      fun a=>(inserted_sourceCircle_injective_iff σ κ L b c hbc next p q side π P a).mpr (h.2.1 a),
      (inserted_outerProper_iff σ κ L b c hbc next p q side π P).mpr h.2.2.1,?_⟩
    exact fun a d=>(inserted_allGramProper_iff σ κ L b c hbc next p q side π P).mpr
      (structurallyAdmissibleAt_allGramProper σ κ _ next P₀ h) (.inl a) d
end Structural
end SelectedCircles
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
