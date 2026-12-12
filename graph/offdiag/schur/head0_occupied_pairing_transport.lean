import graph.offdiag.schur.head0_occupied_carrier
import graph.vertical.initial.entry_count
import graph.offdiag.schur.collision.atom_arrays

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.Head0Occupied
open InitialWrapHermite ProperRecursion VerticalRootPairGramWick
variable {d m n : ℕ}

abbrev NativePathFactor (τ : FramedShape) (n : ℕ) :=
  Fin 4 ⊕ (GramTraceFactor n ⊕ (CompensatedHeadPath.CollisionHead.Arrays.SourceFactor τ ⊕ Fin 4))

private def pathFactorTo (τ : FramedShape) (n : ℕ) :
    NativePathFactor τ n  →  OccupiedSourcePath.Factor τ (n+1)
  | .inl u=>if h : u.val < 2 then .inl ⟨u.val,h⟩ else
      .inr (.inr (Fin.last n,⟨u.val-2,by have hu:=u.isLt;omega⟩))
  | .inr (.inl (e,u))=>.inr (.inr (e.castSucc,u))
  | .inr (.inr (.inl f))=>.inr (.inl (.inl f))
  | .inr (.inr (.inr u))=>if h : u.val < 2 then
      .inr (.inr (Fin.last n,⟨u.val+2,by omega⟩)) else
      .inr (.inl (.inr ⟨u.val-2,by have hu:=u.isLt;omega⟩))

private def pathFactorFrom (τ : FramedShape) (n : ℕ) :
    OccupiedSourcePath.Factor τ (n+1)  →  NativePathFactor τ n
  | .inl u=>.inl ⟨u.val,by have hu:=u.isLt;omega⟩
  | .inr (.inl (.inl f))=>.inr (.inr (.inl f))
  | .inr (.inl (.inr u))=>.inr (.inr (.inr ⟨u.val+2,by have hu:=u.isLt;omega⟩))
  | .inr (.inr (e,u))=>if he : e.val < n then .inr (.inl (⟨e.val,he⟩,u)) else
      if hu : u.val < 2 then .inl ⟨u.val+2,by omega⟩ else
        .inr (.inr (.inr ⟨u.val-2,by have hu':=u.isLt;omega⟩))

/-- The two closing H1 factors and the first two head H1 factors are the
four original colors of the appended Gram edge. Every old color survives. -/
def nativePathFactorEquiv (τ : FramedShape) (n : ℕ) :
    NativePathFactor τ n ≃ OccupiedSourcePath.Factor τ (n+1) where
  toFun:=pathFactorTo τ n
  invFun:=pathFactorFrom τ n
  left_inv f:=by
    rcases f with u|⟨e,u⟩|f|u
    · fin_cases u <;> simp [pathFactorTo,pathFactorFrom]
    · simp [pathFactorTo,pathFactorFrom,e.isLt]
    · rfl
    · fin_cases u <;> simp [pathFactorTo,pathFactorFrom]
  right_inv f:=by
    rcases f with u|(f|u)|⟨e,u⟩
    · fin_cases u <;> simp [pathFactorTo,pathFactorFrom]
    · rfl
    · fin_cases u <;> simp [pathFactorTo,pathFactorFrom]
    · by_cases he : e.val < n
      · have heq : (⟨e.val,he⟩ : Fin n).castSucc=e := Fin.ext rfl
        simp only [pathFactorFrom,he,dite_eq_left,pathFactorTo,heq]
      · have heq : e=Fin.last n := by
          apply Fin.ext
          change e.val=n
          have he':=e.isLt
          omega
        subst e
        fin_cases u <;> simp [pathFactorFrom,pathFactorTo]

/-- Constant head0 has only the original source and four H1 colors.
Its output and source-boundary pairs give occupied length0. -/
private def headFactorTo (τ : FramedShape) :
    InitialWrapHermite.Factor τ  →  OccupiedSourcePath.Factor τ 0
  | .inl f=>.inr (.inl (.inl f))
  | .inr u=>if h : u.val < 2 then .inl ⟨u.val,h⟩ else
      .inr (.inl (.inr ⟨u.val-2,by have hu:=u.isLt;omega⟩))

private def headFactorFrom (τ : FramedShape) :
    OccupiedSourcePath.Factor τ 0  →  InitialWrapHermite.Factor τ
  | .inl u=>.inr ⟨u.val,by have hu:=u.isLt;omega⟩
  | .inr (.inl (.inl f))=>.inl f
  | .inr (.inl (.inr u))=>.inr ⟨u.val+2,by have hu:=u.isLt;omega⟩
  | .inr (.inr (e,_))=>Fin.elim0 e

def nativeHeadFactorEquiv (τ : FramedShape) :
    InitialWrapHermite.Factor τ ≃ OccupiedSourcePath.Factor τ 0 where
  toFun:=headFactorTo τ
  invFun:=headFactorFrom τ
  left_inv f:=by
    rcases f with f|u
    · rfl
    · fin_cases u <;> simp [headFactorTo,headFactorFrom]
  right_inv f:=by
    rcases f with u|(f|u)|⟨e,u⟩
    · fin_cases u <;> simp [headFactorTo,headFactorFrom]
    · rfl
    · fin_cases u <;> simp [headFactorTo,headFactorFrom]
    · exact Fin.elim0 e

private theorem left_boundary (τ : FramedShape) :
    τ.toShape.left=(0 : Fin (τ.interior+2)) := by apply Fin.ext;rfl
private theorem right_boundary (τ : FramedShape) :
    τ.toShape.right=(1 : Fin (τ.interior+2)) := by
  apply Fin.ext
  change 1=1%(τ.interior+2)
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem old_gram_coordinate
    (A : Fin (n+1)  →  Fin m) (D : Fin n  →  Fin d×Fin d)
    (a : Fin m) (qr : Fin d×Fin d) (e : Fin n) (u : Fin 4) :
    gramTraceCoordinate (pathLabels (Fin.snoc A a) (Fin.snoc D qr)) (e.castSucc,u)=
      gramTraceCoordinate (pathLabels A D) (e,u) := by
  have hs : e.castSucc.succ=e.succ.castSucc := Fin.ext rfl
  simp only [gramTraceCoordinate,pathLabels,hs,Fin.snoc_castSucc]

private theorem last_gram_coordinate
    (A : Fin (n+1)  →  Fin m) (D : Fin n  →  Fin d×Fin d)
    (a : Fin m) (q r : Fin d) (u : Fin 4) :
    gramTraceCoordinate (pathLabels (Fin.snoc A a) (Fin.snoc D (q,r))) (Fin.last n,u)=
      ![(A (Fin.last n),q),(A (Fin.last n),r),(a,q),(a,r)] u := by
  have hs : (Fin.last n).succ=Fin.last (n+1) := Fin.ext rfl
  fin_cases u <;>
    simp [gramTraceCoordinate,pathLabels,hs,Fin.snoc_last,Fin.snoc_castSucc]

/-- Literal Hermite degree preservation, including original degree-zero
source colors. -/
theorem nativePathFactorEquiv_degree (τ : FramedShape) {i j : Fin d}
    (x : NativePath (m:=m) τ n i j) (f : NativePathFactor τ n) :
    OccupiedSourcePath.degree τ (n+1) (nativePathFactorEquiv τ n f)=
      CompensatedHeadPath.pathDegree τ (asPath τ x.val) f := by
  rcases f with u|⟨e,u⟩|f|u
  · fin_cases u <;> rfl
  · rfl
  · rfl
  · fin_cases u <;> rfl

theorem nativePathFactorEquiv_coordinate (τ : FramedShape) {i j : Fin d}
    (x : NativePath (m:=m) τ n i j) (f : NativePathFactor τ n) :
    OccupiedSourcePath.coordinate (appendPath τ x) i j (nativePathFactorEquiv τ n f)=
      CompensatedHeadPath.pathCoordinate τ (asPath τ x.val) i j f := by
  rcases x with ⟨⟨A,D,q,r,a,S,C⟩,hx⟩
  rcases f with u|⟨e,u⟩|f|u
  · fin_cases u <;>
      simp [nativePathFactorEquiv,pathFactorTo,OccupiedSourcePath.coordinate,
        schurSourceCoordinate,OccupiedSourcePath.dataPath,OccupiedSourcePath.dataPairs,
        CompensatedHeadPath.pathCoordinate,CompensatedHeadPath.pathRows,
        CompensatedHeadPath.pathFirstClose,CompensatedHeadPath.pathSecondClose,asPath,
        appendPath,last_gram_coordinate] <;> rfl
  · exact old_gram_coordinate A D a (q,r) e u
  · rfl
  · fin_cases u <;>
      simp [nativePathFactorEquiv,pathFactorTo,OccupiedSourcePath.coordinate,
        schurSourceCoordinate,OccupiedSourcePath.dataPath,OccupiedSourcePath.dataPairs,
        OccupiedSourcePath.dataRows,OccupiedSourcePath.dataCircles,
        CompensatedHeadPath.pathCoordinate,CompensatedHeadPath.headCoordinate,
        CompensatedHeadPath.pathHead,CompensatedHeadPath.pathFirstClose,
        CompensatedHeadPath.pathSecondClose,InitialWrapHermite.coordinate,extraCoordinate,
        asPath,headIndex,appendPath,last_gram_coordinate,left_boundary,right_boundary] <;> rfl

theorem nativeHeadFactorEquiv_degree (τ : FramedShape) {i j : Fin d}
    (x : NativeHead (m:=m) τ i j) (f : InitialWrapHermite.Factor τ) :
    OccupiedSourcePath.degree τ 0 (nativeHeadFactorEquiv τ f)=
      CompensatedHeadPath.headDegree τ (headIndex τ x.val) f := by
  rcases f with f|u
  · rfl
  · fin_cases u <;> rfl

theorem nativeHeadFactorEquiv_coordinate (τ : FramedShape) {i j : Fin d}
    (x : NativeHead (m:=m) τ i j) (f : InitialWrapHermite.Factor τ) :
    OccupiedSourcePath.coordinate (occupiedZero τ x) i j (nativeHeadFactorEquiv τ f)=
      CompensatedHeadPath.headCoordinate τ i j (headIndex τ x.val) f := by
  rcases x with ⟨⟨a,S,C⟩,hx⟩
  rcases f with f|u
  · rfl
  · fin_cases u <;>
      simp [nativeHeadFactorEquiv,headFactorTo,OccupiedSourcePath.coordinate,
        schurSourceCoordinate,OccupiedSourcePath.dataPath,OccupiedSourcePath.dataRows,
        OccupiedSourcePath.dataCircles,CompensatedHeadPath.headCoordinate,
        InitialWrapHermite.coordinate,extraCoordinate,headIndex,occupiedZero,
        left_boundary,right_boundary]

/-- These charts are defined on the ACTUAL valid path/head subtypes.
They are not supplied numerical or pairing equivalences. -/
noncomputable def pathFactorEquiv (τ : FramedShape) {i j : Fin d}
    (x : ActualPath (m:=m) τ n i j) :
    CompensatedHeadPath.PathFactor τ x.val ≃ OccupiedSourcePath.Factor τ (n+1) := by
  rcases x with ⟨⟨A,D,q,r,h⟩,hv,h0⟩
  cases h with
  | inl h=>
    rcases h with ⟨a,S,C,k⟩
    change k=0 at h0
    subst k
    exact nativePathFactorEquiv τ n
  | inr h=>exact False.elim h0

theorem pathFactorEquiv_degree (τ : FramedShape) {i j : Fin d}
    (x : ActualPath (m:=m) τ n i j) (f : CompensatedHeadPath.PathFactor τ x.val) :
    OccupiedSourcePath.degree τ (n+1) (pathFactorEquiv τ x f)=
      CompensatedHeadPath.pathDegree τ x.val f := by
  rcases x with ⟨⟨A,D,q,r,h⟩,hv,h0⟩
  cases h with
  | inl h=>
    rcases h with ⟨a,S,C,k⟩
    change k=0 at h0
    subst k
    exact nativePathFactorEquiv_degree τ ⟨(A,D,q,r,a,S,C),hv⟩ f
  | inr h=>exact False.elim h0

theorem pathFactorEquiv_coordinate (τ : FramedShape) {i j : Fin d}
    (x : ActualPath (m:=m) τ n i j) (f : CompensatedHeadPath.PathFactor τ x.val) :
    OccupiedSourcePath.coordinate (head0PathOccupiedEquiv τ n i j x).val i j
        (pathFactorEquiv τ x f)=CompensatedHeadPath.pathCoordinate τ x.val i j f := by
  rcases x with ⟨⟨A,D,q,r,h⟩,hv,h0⟩
  cases h with
  | inl h=>
    rcases h with ⟨a,S,C,k⟩
    change k=0 at h0
    subst k
    exact nativePathFactorEquiv_coordinate τ ⟨(A,D,q,r,a,S,C),hv⟩ f
  | inr h=>exact False.elim h0

noncomputable def headFactorEquiv (τ : FramedShape) {i j : Fin d}
    (x : ActualHead (m:=m) τ i j) :
    CompensatedHeadPath.HeadFactor τ x.val ≃ OccupiedSourcePath.Factor τ 0 := by
  rcases x with ⟨h,hv,h0⟩
  cases h with
  | inl h=>
    rcases h with ⟨a,S,C,k⟩
    change k=0 at h0
    subst k
    exact nativeHeadFactorEquiv τ
  | inr h=>exact False.elim h0

theorem headFactorEquiv_degree (τ : FramedShape) {i j : Fin d}
    (x : ActualHead (m:=m) τ i j) (f : CompensatedHeadPath.HeadFactor τ x.val) :
    OccupiedSourcePath.degree τ 0 (headFactorEquiv τ x f)=
      CompensatedHeadPath.headDegree τ x.val f := by
  rcases x with ⟨h,hv,h0⟩
  cases h with
  | inl h=>
    rcases h with ⟨a,S,C,k⟩
    change k=0 at h0
    subst k
    exact nativeHeadFactorEquiv_degree τ ⟨(a,S,C),hv⟩ f
  | inr h=>exact False.elim h0

theorem headFactorEquiv_coordinate (τ : FramedShape) {i j : Fin d}
    (x : ActualHead (m:=m) τ i j) (f : CompensatedHeadPath.HeadFactor τ x.val) :
    OccupiedSourcePath.coordinate (head0OccupiedZeroEquiv τ i j x).val i j
        (headFactorEquiv τ x f)=CompensatedHeadPath.headCoordinate τ i j x.val f := by
  rcases x with ⟨h,hv,h0⟩
  cases h with
  | inl h=>
    rcases h with ⟨a,S,C,k⟩
    change k=0 at h0
    subst k
    exact nativeHeadFactorEquiv_coordinate τ ⟨(a,S,C),hv⟩ f
  | inr h=>exact False.elim h0

noncomputable def pathSlotEquiv (τ : FramedShape) {i j : Fin d}
    (x : ActualPath (m:=m) τ n i j) :
    GlobalSlots (CompensatedHeadPath.pathDegree τ x.val) ≃
      GlobalSlots (OccupiedSourcePath.degree τ (n+1)) :=
  Equiv.sigmaCongr (pathFactorEquiv τ x)
    (fun f=>finCongr (pathFactorEquiv_degree τ x f).symm)

noncomputable def headSlotEquiv (τ : FramedShape) {i j : Fin d}
    (x : ActualHead (m:=m) τ i j) :
    GlobalSlots (CompensatedHeadPath.headDegree τ x.val) ≃
      GlobalSlots (OccupiedSourcePath.degree τ 0) :=
  Equiv.sigmaCongr (headFactorEquiv τ x)
    (fun f=>finCongr (headFactorEquiv_degree τ x f).symm)

theorem pathSlotEquiv_factor (τ : FramedShape) {i j : Fin d}
    (x : ActualPath (m:=m) τ n i j) (z : GlobalSlots (CompensatedHeadPath.pathDegree τ x.val)) :
    (pathSlotEquiv τ x z).1=pathFactorEquiv τ x z.1 := rfl

theorem headSlotEquiv_factor (τ : FramedShape) {i j : Fin d}
    (x : ActualHead (m:=m) τ i j) (z : GlobalSlots (CompensatedHeadPath.headDegree τ x.val)) :
    (headSlotEquiv τ x z).1=headFactorEquiv τ x z.1 := rfl

noncomputable def pathNumericPairingEquiv (τ : FramedShape) {i j : Fin d}
    (x : ActualPath (m:=m) τ n i j) :
    GlobalNumericPairing (CompensatedHeadPath.pathDegree τ x.val)
      (CompensatedHeadPath.pathCoordinate τ x.val i j) ≃
    GlobalNumericPairing (OccupiedSourcePath.degree τ (n+1))
      (OccupiedSourcePath.coordinate (head0PathOccupiedEquiv τ n i j x).val i j) :=
  ChildTransport.globalPairingEquivOfSlots _ _ _ _ (pathSlotEquiv τ x)
    (fun _a _b=>(pathFactorEquiv τ x).injective.eq_iff)
    (fun z=>pathFactorEquiv_coordinate τ x z.1)

noncomputable def headNumericPairingEquiv (τ : FramedShape) {i j : Fin d}
    (x : ActualHead (m:=m) τ i j) :
    GlobalNumericPairing (CompensatedHeadPath.headDegree τ x.val)
      (CompensatedHeadPath.headCoordinate τ i j x.val) ≃
    GlobalNumericPairing (OccupiedSourcePath.degree τ 0)
      (OccupiedSourcePath.coordinate (head0OccupiedZeroEquiv τ i j x).val i j) :=
  ChildTransport.globalPairingEquivOfSlots _ _ _ _ (headSlotEquiv τ x)
    (fun _a _b=>(headFactorEquiv τ x).injective.eq_iff)
    (fun z=>headFactorEquiv_coordinate τ x z.1)

theorem pathNumericPairingEquiv_mate (τ : FramedShape) {i j : Fin d}
    (x : ActualPath (m:=m) τ n i j)
    (P : GlobalNumericPairing (CompensatedHeadPath.pathDegree τ x.val)
      (CompensatedHeadPath.pathCoordinate τ x.val i j))
    (z : GlobalSlots (CompensatedHeadPath.pathDegree τ x.val)) :
    (pathNumericPairingEquiv τ x P).val.val (pathSlotEquiv τ x z)=
      pathSlotEquiv τ x (P.val.val z) :=
  ChildTransport.globalPairingEquivOfSlots_mate _ _ _ _ _ _ _ P z

theorem headNumericPairingEquiv_mate (τ : FramedShape) {i j : Fin d}
    (x : ActualHead (m:=m) τ i j)
    (P : GlobalNumericPairing (CompensatedHeadPath.headDegree τ x.val)
      (CompensatedHeadPath.headCoordinate τ i j x.val))
    (z : GlobalSlots (CompensatedHeadPath.headDegree τ x.val)) :
    (headNumericPairingEquiv τ x P).val.val (headSlotEquiv τ x z)=
      headSlotEquiv τ x (P.val.val z) :=
  ChildTransport.globalPairingEquivOfSlots_mate _ _ _ _ _ _ _ P z

private theorem head84_prod_dictionary {A : Type*} {F G : Fintype A}
    (f g : A → ℝ) (h : ∀a,f a=g a) :
    (∏a∈@Finset.univ A F,f a)=(∏a∈@Finset.univ A G,g a) := by
  have he : F=G := Subsingleton.elim _ _
  cases he
  exact Finset.prod_congr rfl (fun a _=>h a)

/-- The literal complete Hermite monomial follows the same factor chart;
this preserves all scalar signs when polynomial coefficients are attached. -/
theorem pathHermite_eq_occupied (τ : FramedShape) {i j : Fin d}
    (x : ActualPath (m:=m) τ n i j) (v : Fin m → Fin d → ℝ) :
    CompensatedHeadPath.pathHermite τ x.val i j v=
      OccupiedSourcePath.hermiteProduct (head0PathOccupiedEquiv τ n i j x).val i j v := by
  let g : OccupiedSourcePath.Factor τ (n+1) → ℝ := fun f=>
    (sampleHermite d (OccupiedSourcePath.degree τ (n+1) f)).eval
      (v (OccupiedSourcePath.coordinate (head0PathOccupiedEquiv τ n i j x).val i j f).1
        (OccupiedSourcePath.coordinate (head0PathOccupiedEquiv τ n i j x).val i j f).2)
  have he := (pathFactorEquiv τ x).prod_comp g
  unfold CompensatedHeadPath.pathHermite OccupiedSourcePath.hermiteProduct
  calc
    _ = ∏f : CompensatedHeadPath.PathFactor τ x.val,g (pathFactorEquiv τ x f) := by
      apply head84_prod_dictionary
      intro f
      dsimp only [g]
      rw [pathFactorEquiv_degree,pathFactorEquiv_coordinate]
    _ = ∏f : OccupiedSourcePath.Factor τ (n+1),g f := he
    _ = _ := head84_prod_dictionary _ _ (fun f=>rfl)

theorem headHermite_eq_occupied (τ : FramedShape) {i j : Fin d}
    (x : ActualHead (m:=m) τ i j) (v : Fin m → Fin d → ℝ) :
    CompensatedHeadPath.headHermite τ x.val i j v=
      OccupiedSourcePath.hermiteProduct (head0OccupiedZeroEquiv τ i j x).val i j v := by
  let g : OccupiedSourcePath.Factor τ 0 → ℝ := fun f=>
    (sampleHermite d (OccupiedSourcePath.degree τ 0 f)).eval
      (v (OccupiedSourcePath.coordinate (head0OccupiedZeroEquiv τ i j x).val i j f).1
        (OccupiedSourcePath.coordinate (head0OccupiedZeroEquiv τ i j x).val i j f).2)
  have he := (headFactorEquiv τ x).prod_comp g
  unfold CompensatedHeadPath.headHermite OccupiedSourcePath.hermiteProduct
  calc
    _ = ∏f : CompensatedHeadPath.HeadFactor τ x.val,g (headFactorEquiv τ x f) := by
      apply head84_prod_dictionary
      intro f
      dsimp only [g]
      rw [headFactorEquiv_degree,headFactorEquiv_coordinate]
    _ = ∏f : OccupiedSourcePath.Factor τ 0,g f := he
    _ = _ := head84_prod_dictionary _ _ (fun f=>rfl)

/-- Actual constant and nonconstant head0 packets may be mixed in one
single Wick pairing. No copywise expectation or independence is asserted. -/
abbrev ActualPacket (τ : FramedShape) (i j : Fin d) :=
  ActualHead (m:=m) τ i j ⊕ (Σn : ℕ,ActualPath (m:=m) τ n i j)

def packetLength {τ : FramedShape} {i j : Fin d} : ActualPacket (m:=m) τ i j  →  ℕ
  | .inl _=>0
  | .inr x=>x.1+1

noncomputable def packetOccupied (τ : FramedShape) {i j : Fin d} :
    (x : ActualPacket (m:=m) τ i j)  →  Occupied (m:=m) τ (packetLength x) i j
  | .inl x=>head0OccupiedZeroEquiv τ i j x
  | .inr ⟨n,x⟩=>head0PathOccupiedEquiv τ n i j x

def PacketFactor {τ : FramedShape} {i j : Fin d} : ActualPacket (m:=m) τ i j  →  Type
  | .inl x=>CompensatedHeadPath.HeadFactor τ x.val
  | .inr x=>CompensatedHeadPath.PathFactor τ x.2.val

def packetDegree {τ : FramedShape} {i j : Fin d} :
    (x : ActualPacket (m:=m) τ i j)  →  PacketFactor x  →  ℕ
  | .inl x=>CompensatedHeadPath.headDegree τ x.val
  | .inr x=>CompensatedHeadPath.pathDegree τ x.2.val

def packetCoordinate {τ : FramedShape} {i j : Fin d} :
    (x : ActualPacket (m:=m) τ i j)  →  PacketFactor x  →  Fin m×Fin d
  | .inl x=>CompensatedHeadPath.headCoordinate τ i j x.val
  | .inr x=>CompensatedHeadPath.pathCoordinate τ x.2.val i j

noncomputable def packetFactorEquiv (τ : FramedShape) {i j : Fin d} :
    (x : ActualPacket (m:=m) τ i j)  → 
      PacketFactor x ≃ OccupiedSourcePath.Factor τ (packetLength x)
  | .inl x=>headFactorEquiv τ x
  | .inr ⟨_n,x⟩=>pathFactorEquiv τ x

theorem packetFactorEquiv_degree (τ : FramedShape) {i j : Fin d}
    (x : ActualPacket (m:=m) τ i j) (f : PacketFactor x) :
    OccupiedSourcePath.degree τ (packetLength x) (packetFactorEquiv τ x f)=packetDegree x f := by
  cases x with
  | inl x=>exact headFactorEquiv_degree τ x f
  | inr x=>exact pathFactorEquiv_degree τ x.2 f

theorem packetFactorEquiv_coordinate (τ : FramedShape) {i j : Fin d}
    (x : ActualPacket (m:=m) τ i j) (f : PacketFactor x) :
    OccupiedSourcePath.coordinate (packetOccupied τ x).val i j (packetFactorEquiv τ x f)=
      packetCoordinate x f := by
  cases x with
  | inl x=>exact headFactorEquiv_coordinate τ x f
  | inr x=>exact pathFactorEquiv_coordinate τ x.2 f

section Mixed
variable {B : Type*}

abbrev MixedFactor {τ : B  →  FramedShape} {i j : B  →  Fin d}
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) := Σb : B,PacketFactor (x b)
abbrev MixedOccupiedFactor (τ : B  →  FramedShape) {i j : B  →  Fin d}
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) :=
  Σb : B,OccupiedSourcePath.Factor (τ b) (packetLength (x b))

def mixedDegree {τ : B  →  FramedShape} {i j : B  →  Fin d}
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) : MixedFactor x  →  ℕ :=
  fun f=>packetDegree (x f.1) f.2

def mixedCoordinate {τ : B  →  FramedShape} {i j : B  →  Fin d}
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) : MixedFactor x  →  Fin m×Fin d :=
  fun f=>packetCoordinate (x f.1) f.2

def mixedOccupiedDegree (τ : B  →  FramedShape) {i j : B  →  Fin d}
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) : MixedOccupiedFactor τ x  →  ℕ :=
  fun f=>OccupiedSourcePath.degree (τ f.1) (packetLength (x f.1)) f.2

noncomputable def mixedOccupiedCoordinate (τ : B  →  FramedShape) (i j : B  →  Fin d)
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) :
    MixedOccupiedFactor τ x  →  Fin m×Fin d :=
  fun f=>OccupiedSourcePath.coordinate (packetOccupied (τ f.1) (x f.1)).val
    (i f.1) (j f.1) f.2

noncomputable def mixedFactorEquiv (τ : B  →  FramedShape) {i j : B  →  Fin d}
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) :
    MixedFactor x ≃ MixedOccupiedFactor τ x :=
  Equiv.sigmaCongrRight (fun b=>packetFactorEquiv (τ b) (x b))

theorem mixedFactorEquiv_degree (τ : B  →  FramedShape) {i j : B  →  Fin d}
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) (f : MixedFactor x) :
    mixedOccupiedDegree τ x (mixedFactorEquiv τ x f)=mixedDegree x f :=
  packetFactorEquiv_degree (τ f.1) (x f.1) f.2

theorem mixedFactorEquiv_coordinate (τ : B  →  FramedShape) (i j : B  →  Fin d)
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) (f : MixedFactor x) :
    mixedOccupiedCoordinate τ i j x (mixedFactorEquiv τ x f)=mixedCoordinate x f :=
  packetFactorEquiv_coordinate (τ f.1) (x f.1) f.2

noncomputable def mixedSlotEquiv (τ : B  →  FramedShape) {i j : B  →  Fin d}
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) :
    GlobalSlots (mixedDegree x) ≃ GlobalSlots (mixedOccupiedDegree τ x) :=
  Equiv.sigmaCongr (mixedFactorEquiv τ x)
    (fun f=>finCongr (mixedFactorEquiv_degree τ x f).symm)

theorem mixedSlotEquiv_copy (τ : B  →  FramedShape) {i j : B  →  Fin d}
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b))
    (z : GlobalSlots (mixedDegree x)) : (mixedSlotEquiv τ x z).1.1=z.1.1 := rfl

/-- One complete numerical pairing, including pairings between different
copies. Only factor colors and their literal sample-coordinate labels are
renamed; every allowed numerical coincidence is retained. -/
noncomputable def mixedNumericPairingEquiv (τ : B  →  FramedShape) (i j : B  →  Fin d)
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b)) :
    GlobalNumericPairing (mixedDegree x) (mixedCoordinate x) ≃
      GlobalNumericPairing (mixedOccupiedDegree τ x) (mixedOccupiedCoordinate τ i j x) :=
  ChildTransport.globalPairingEquivOfSlots _ _ _ _ (mixedSlotEquiv τ x)
    (fun _a _b=>(mixedFactorEquiv τ x).injective.eq_iff)
    (fun z=>mixedFactorEquiv_coordinate τ i j x z.1)

theorem mixedNumericPairingEquiv_mate (τ : B  →  FramedShape) (i j : B  →  Fin d)
    (x : ∀b,ActualPacket (m:=m) (τ b) (i b) (j b))
    (P : GlobalNumericPairing (mixedDegree x) (mixedCoordinate x))
    (z : GlobalSlots (mixedDegree x)) :
    (mixedNumericPairingEquiv τ i j x P).val.val (mixedSlotEquiv τ x z)=
      mixedSlotEquiv τ x (P.val.val z) :=
  ChildTransport.globalPairingEquivOfSlots_mate _ _ _ _ _ _ _ P z

end Mixed
end EllipsoidFitting.Graph.CompressedLiftGram.Head0Occupied
