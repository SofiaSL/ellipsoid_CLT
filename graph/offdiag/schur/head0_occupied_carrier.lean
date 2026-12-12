import graph.offdiag.schur.compensated_head_path_family
import graph.offdiag.schur.occupied_source_path_family

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.Head0Occupied
open InitialWrapHermite ProperRecursion
variable {d m n : ℕ}

abbrev HeadData (τ : FramedShape) (d m : ℕ) :=
  Fin m × (Fin τ.squares ↪ Fin m) × (Fin (τ.interior+2) ↪ Fin d)

def headIndex (τ : FramedShape) (x : HeadData τ d m) : CompensatedHeadPath.HeadIndex τ d m :=
  .inl (x.1,x.2.1,x.2.2,0)

def IsHead0 (τ : FramedShape) : CompensatedHeadPath.HeadIndex τ d m  →  Prop
  | .inl x=>x.2.2.2=0
  | .inr _=>False

def eraseHead (τ : FramedShape) (h : CompensatedHeadPath.HeadIndex τ d m) (h0 : IsHead0 τ h) :
    HeadData τ d m := by
  cases h with
  | inl x=>exact (x.1,x.2.1,x.2.2.1)
  | inr x=>exact False.elim h0

theorem headIndex_eraseHead (τ : FramedShape) (h : CompensatedHeadPath.HeadIndex τ d m)
    (h0 : IsHead0 τ h) : headIndex τ (eraseHead τ h h0)=h := by
  cases h with
  | inl x=>
    rcases x with ⟨a,S,C,k⟩
    change k=0 at h0
    subst k
    rfl
  | inr x=>exact False.elim h0

@[simp] theorem eraseHead_headIndex (τ : FramedShape) (x : HeadData τ d m) :
    eraseHead τ (headIndex τ x) rfl=x := rfl

abbrev NativeHead (τ : FramedShape) (i j : Fin d) :=
  {x : HeadData τ d m // CompensatedHeadPath.headValid τ i j (headIndex τ x)}
abbrev ActualHead (τ : FramedShape) (i j : Fin d) :=
  {h : CompensatedHeadPath.HeadIndex τ d m // CompensatedHeadPath.headValid τ i j h ∧ IsHead0 τ h}

theorem headValid_iff (τ : FramedShape) (x : HeadData τ d m) (i j : Fin d) :
    CompensatedHeadPath.headValid τ i j (headIndex τ x)  ↔  i ≠ j ∧ x.1∈Set.range x.2.1 := by
  simp [headIndex,CompensatedHeadPath.headValid,ValidAssignment,Marked]

def nativeHeadActualEquiv (τ : FramedShape) (i j : Fin d) :
    NativeHead (m:=m) τ i j ≃ ActualHead (m:=m) τ i j where
  toFun x:=⟨headIndex τ x.val,x.property,rfl⟩
  invFun h:=⟨eraseHead τ h.val h.property.2,by
    rw [headIndex_eraseHead]
    exact h.property.1⟩
  left_inv x:=Subtype.ext rfl
  right_inv h:=Subtype.ext (headIndex_eraseHead τ h.val h.property.2)

abbrev PathData (τ : FramedShape) (n d m : ℕ) :=
  (Fin (n+1)  →  Fin m) × (Fin n  →  Fin d×Fin d) × Fin d × Fin d × HeadData τ d m

def asPath (τ : FramedShape) (x : PathData τ n d m) : CompensatedHeadPath.PathData τ n d m :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,headIndex τ x.2.2.2.2)

def erasePath (τ : FramedShape) (x : CompensatedHeadPath.PathData τ n d m)
    (h0 : IsHead0 τ (CompensatedHeadPath.pathHead x)) : PathData τ n d m :=
  (CompensatedHeadPath.pathRows x,CompensatedHeadPath.pathPairs x,CompensatedHeadPath.pathFirstClose x,CompensatedHeadPath.pathSecondClose x,
    eraseHead τ (CompensatedHeadPath.pathHead x) h0)

theorem asPath_erasePath (τ : FramedShape) (x : CompensatedHeadPath.PathData τ n d m)
    (h0 : IsHead0 τ (CompensatedHeadPath.pathHead x)) : asPath τ (erasePath τ x h0)=x := by
  rcases x with ⟨A,D,q,r,h⟩
  change IsHead0 τ h at h0
  change (A,D,q,r,headIndex τ (eraseHead τ h h0))=(A,D,q,r,h)
  exact congrArg (fun z=>(A,D,q,r,z)) (headIndex_eraseHead τ h h0)

@[simp] theorem erasePath_asPath (τ : FramedShape) (x : PathData τ n d m) :
    erasePath τ (asPath τ x) rfl=x := by
  rcases x with ⟨A,D,q,r,a,S,C⟩
  rfl

abbrev NativePath (τ : FramedShape) (n : ℕ) (i j : Fin d) :=
  {x : PathData τ n d m // CompensatedHeadPath.pathValid τ (asPath τ x) i j}
abbrev ActualPath (τ : FramedShape) (n : ℕ) (i j : Fin d) :=
  {x : CompensatedHeadPath.PathData τ n d m // CompensatedHeadPath.pathValid τ x i j ∧ IsHead0 τ (CompensatedHeadPath.pathHead x)}
abbrev Occupied (τ : FramedShape) (n : ℕ) (i j : Fin d) :=
  {x : OccupiedSourcePath.Data τ n d m // OccupiedSourcePath.Valid i j x}

theorem pathValid_iff (τ : FramedShape) (x : PathData τ n d m) (i j : Fin d) :
    CompensatedHeadPath.pathValid τ (asPath τ x) i j  ↔ 
      i ≠ j ∧ (∀e,(x.2.1 e).1 ≠ (x.2.1 e).2) ∧
        x.2.2.1 ≠ x.2.2.2.1 ∧ x.2.2.2.2.1∈Set.range x.2.2.2.2.2.1 := by
  simp only [CompensatedHeadPath.pathValid,asPath,CompensatedHeadPath.pathPairs,CompensatedHeadPath.pathFirstClose,CompensatedHeadPath.pathSecondClose,
    CompensatedHeadPath.pathHead,headValid_iff]

def nativePathActualEquiv (τ : FramedShape) (n : ℕ) (i j : Fin d) :
    NativePath (m:=m) τ n i j ≃ ActualPath (m:=m) τ n i j where
  toFun x:=⟨asPath τ x.val,x.property,rfl⟩
  invFun x:=⟨erasePath τ x.val x.property.2,by
    rw [asPath_erasePath]
    exact x.property.1⟩
  left_inv x:=Subtype.ext (erasePath_asPath τ x.val)
  right_inv x:=Subtype.ext (asPath_erasePath τ x.val x.property.2)

noncomputable def pathSquare (τ : FramedShape) {i j : Fin d}
    (x : NativePath (m:=m) τ n i j) : Fin τ.squares :=
  Classical.choose ((pathValid_iff τ x.val i j).mp x.property).2.2.2

theorem pathSquare_spec (τ : FramedShape) {i j : Fin d}
    (x : NativePath (m:=m) τ n i j) :
    x.val.2.2.2.2.2.1 (pathSquare τ x)=x.val.2.2.2.2.1 :=
  Classical.choose_spec ((pathValid_iff τ x.val i j).mp x.property).2.2.2

/-- Append the actual occupied sample and its actual proper closing pair.
The new final sample is allowed to equal any earlier path position. -/
noncomputable def appendPath (τ : FramedShape) {i j : Fin d}
    (x : NativePath (m:=m) τ n i j) : OccupiedSourcePath.Data τ (n+1) d m :=
  (Fin.snoc x.val.1 x.val.2.2.2.2.1,
    Fin.snoc x.val.2.1 (x.val.2.2.1,x.val.2.2.2.1),
    x.val.2.2.2.2.2.1,pathSquare τ x,x.val.2.2.2.2.2.2)

theorem appendPath_valid (τ : FramedShape) {i j : Fin d}
    (x : NativePath (m:=m) τ n i j) : OccupiedSourcePath.Valid i j (appendPath τ x) := by
  have hx:=(pathValid_iff τ x.val i j).mp x.property
  refine ⟨hx.1,?_,?_⟩
  · intro e
    refine Fin.lastCases ?_ (fun e=>?_) e
    · simpa only [appendPath,OccupiedSourcePath.dataPairs,Fin.snoc_last] using hx.2.2.1
    · simpa only [appendPath,OccupiedSourcePath.dataPairs,Fin.snoc_castSucc] using hx.2.1 e
  · simpa only [appendPath,OccupiedSourcePath.dataPath,OccupiedSourcePath.dataRows,OccupiedSourcePath.dataSquare,Fin.snoc_last] using
      (pathSquare_spec τ x).symm

def eraseOccupiedPath (τ : FramedShape) {i j : Fin d}
    (y : Occupied (m:=m) τ (n+1) i j) : PathData τ n d m :=
  ((fun e=>OccupiedSourcePath.dataPath y.val e.castSucc),(fun e=>OccupiedSourcePath.dataPairs y.val e.castSucc),
    (OccupiedSourcePath.dataPairs y.val (Fin.last n)).1,(OccupiedSourcePath.dataPairs y.val (Fin.last n)).2,
    OccupiedSourcePath.dataPath y.val (Fin.last (n+1)),OccupiedSourcePath.dataRows y.val,OccupiedSourcePath.dataCircles y.val)

theorem eraseOccupiedPath_valid (τ : FramedShape) {i j : Fin d}
    (y : Occupied (m:=m) τ (n+1) i j) :
    CompensatedHeadPath.pathValid τ (asPath τ (eraseOccupiedPath τ y)) i j := by
  rw [pathValid_iff]
  refine ⟨y.property.1,(fun e=>y.property.2.1 e.castSucc),
    y.property.2.1 (Fin.last n),?_⟩
  exact ⟨OccupiedSourcePath.dataSquare y.val,y.property.2.2.symm⟩

noncomputable def nativePathOccupiedEquiv (τ : FramedShape) (n : ℕ) (i j : Fin d) :
    NativePath (m:=m) τ n i j ≃ Occupied (m:=m) τ (n+1) i j where
  toFun x:=⟨appendPath τ x,appendPath_valid τ x⟩
  invFun y:=⟨eraseOccupiedPath τ y,eraseOccupiedPath_valid τ y⟩
  left_inv x:=by
    apply Subtype.ext
    rcases x with ⟨⟨A,D,q,r,a,S,C⟩,hx⟩
    simp only [eraseOccupiedPath,appendPath,OccupiedSourcePath.dataPath,OccupiedSourcePath.dataPairs,OccupiedSourcePath.dataRows,
      OccupiedSourcePath.dataCircles,Fin.snoc_castSucc,Fin.snoc_last]
  right_inv y:=by
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
    · change Fin.snoc (Fin.init (OccupiedSourcePath.dataPath y.val))
        (OccupiedSourcePath.dataPath y.val (Fin.last (n+1)))=OccupiedSourcePath.dataPath y.val
      exact Fin.snoc_init_self _
    · change Fin.snoc (Fin.init (OccupiedSourcePath.dataPairs y.val))
        (OccupiedSourcePath.dataPairs y.val (Fin.last n))=OccupiedSourcePath.dataPairs y.val
      exact Fin.snoc_init_self _
    · apply (OccupiedSourcePath.dataRows y.val).injective
      exact (pathSquare_spec τ ⟨eraseOccupiedPath τ y,eraseOccupiedPath_valid τ y⟩).trans
        y.property.2.2

/-- The main chart is on the literal valid sector0 PathData subtype. -/
noncomputable def head0PathOccupiedEquiv (τ : FramedShape) (n : ℕ) (i j : Fin d) :
    ActualPath (m:=m) τ n i j ≃ Occupied (m:=m) τ (n+1) i j :=
  (nativePathActualEquiv τ n i j).symm.trans (nativePathOccupiedEquiv τ n i j)

noncomputable def headSquare (τ : FramedShape) {i j : Fin d}
    (x : NativeHead (m:=m) τ i j) : Fin τ.squares :=
  Classical.choose ((headValid_iff τ x.val i j).mp x.property).2

theorem headSquare_spec (τ : FramedShape) {i j : Fin d}
    (x : NativeHead (m:=m) τ i j) : x.val.2.1 (headSquare τ x)=x.val.1 :=
  Classical.choose_spec ((headValid_iff τ x.val i j).mp x.property).2

noncomputable def occupiedZero (τ : FramedShape) {i j : Fin d}
    (x : NativeHead (m:=m) τ i j) : OccupiedSourcePath.Data τ 0 d m :=
  ((fun _=>x.val.1),(fun e=>Fin.elim0 e),x.val.2.1,headSquare τ x,x.val.2.2)

theorem occupiedZero_valid (τ : FramedShape) {i j : Fin d}
    (x : NativeHead (m:=m) τ i j) : OccupiedSourcePath.Valid i j (occupiedZero τ x) := by
  refine ⟨((headValid_iff τ x.val i j).mp x.property).1,(fun e=>Fin.elim0 e),?_⟩
  exact (headSquare_spec τ x).symm

def eraseOccupiedZero (τ : FramedShape) {i j : Fin d}
    (y : Occupied (m:=m) τ 0 i j) : HeadData τ d m :=
  (OccupiedSourcePath.dataPath y.val 0,OccupiedSourcePath.dataRows y.val,OccupiedSourcePath.dataCircles y.val)

theorem eraseOccupiedZero_valid (τ : FramedShape) {i j : Fin d}
    (y : Occupied (m:=m) τ 0 i j) : CompensatedHeadPath.headValid τ i j (headIndex τ (eraseOccupiedZero τ y)) := by
  rw [headValid_iff]
  exact ⟨y.property.1,OccupiedSourcePath.dataSquare y.val,y.property.2.2.symm⟩

noncomputable def nativeHeadOccupiedZeroEquiv (τ : FramedShape) (i j : Fin d) :
    NativeHead (m:=m) τ i j ≃ Occupied (m:=m) τ 0 i j where
  toFun x:=⟨occupiedZero τ x,occupiedZero_valid τ x⟩
  invFun y:=⟨eraseOccupiedZero τ y,eraseOccupiedZero_valid τ y⟩
  left_inv x:=Subtype.ext rfl
  right_inv y:=by
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
    · funext e
      have he : (0 : Fin (0+1))=e := by
        apply Fin.ext
        have he:=e.isLt
        omega
      exact congrArg (OccupiedSourcePath.dataPath y.val) he
    · funext e
      exact Fin.elim0 e
    · apply (OccupiedSourcePath.dataRows y.val).injective
      exact (headSquare_spec τ ⟨eraseOccupiedZero τ y,eraseOccupiedZero_valid τ y⟩).trans
        y.property.2.2

/-- The constant head is occupied length0, separate from transferred n=0. -/
noncomputable def head0OccupiedZeroEquiv (τ : FramedShape) (i j : Fin d) :
    ActualHead (m:=m) τ i j ≃ Occupied (m:=m) τ 0 i j :=
  (nativeHeadActualEquiv τ i j).symm.trans (nativeHeadOccupiedZeroEquiv τ i j)

@[simp] theorem appendPath_rows_old (τ : FramedShape) {i j : Fin d}
    (x : NativePath (m:=m) τ n i j) (e : Fin (n+1)) :
    OccupiedSourcePath.dataPath (appendPath τ x) e.castSucc=x.val.1 e := by
  simp only [appendPath,OccupiedSourcePath.dataPath,Fin.snoc_castSucc]
@[simp] theorem appendPath_rows_last (τ : FramedShape) {i j : Fin d}
    (x : NativePath (m:=m) τ n i j) :
    OccupiedSourcePath.dataPath (appendPath τ x) (Fin.last (n+1))=x.val.2.2.2.2.1 := by
  simp only [appendPath,OccupiedSourcePath.dataPath,Fin.snoc_last]
@[simp] theorem appendPath_pairs_old (τ : FramedShape) {i j : Fin d}
    (x : NativePath (m:=m) τ n i j) (e : Fin n) :
    OccupiedSourcePath.dataPairs (appendPath τ x) e.castSucc=x.val.2.1 e := by
  simp only [appendPath,OccupiedSourcePath.dataPairs,Fin.snoc_castSucc]
@[simp] theorem appendPath_pairs_last (τ : FramedShape) {i j : Fin d}
    (x : NativePath (m:=m) τ n i j) :
    OccupiedSourcePath.dataPairs (appendPath τ x) (Fin.last n)=(x.val.2.2.1,x.val.2.2.2.1) := by
  simp only [appendPath,OccupiedSourcePath.dataPairs,Fin.snoc_last]

theorem head0_coefficient (τ : FramedShape) (x : HeadData τ d m) :
    CompensatedHeadPath.headCoefficient τ (headIndex τ x)=1 := by
  simp only [headIndex,CompensatedHeadPath.headCoefficient,coefficient]
  norm_num

theorem actualHead0_coefficient (τ : FramedShape) {i j : Fin d}
    (x : ActualHead (m:=m) τ i j) : CompensatedHeadPath.headCoefficient τ x.val=1 := by
  rw [←headIndex_eraseHead τ x.val x.property.2]
  exact head0_coefficient τ _

theorem actualPathHead0_coefficient (τ : FramedShape) {i j : Fin d}
    (x : ActualPath (m:=m) τ n i j) :
    CompensatedHeadPath.headCoefficient τ (CompensatedHeadPath.pathHead x.val)=1 := by
  rw [←headIndex_eraseHead τ (CompensatedHeadPath.pathHead x.val) x.property.2]
  exact head0_coefficient τ _

/-- The genuine transferred coefficient belongs to occupied mode n+1.
The separate constant mode remains p.coeff 0. -/
theorem actualPathHead0_polynomial_coefficient (τ : FramedShape) (p : ℝ[X])
    {i j : Fin d} (x : ActualPath (m:=m) τ n i j) :
    p.divX.coeff n*CompensatedHeadPath.headCoefficient τ (CompensatedHeadPath.pathHead x.val)=
      p.coeff (n+1) := by
  rw [actualPathHead0_coefficient,mul_one,Polynomial.coeff_divX]

theorem actualHead0_polynomial_coefficient (τ : FramedShape) (p : ℝ[X])
    {i j : Fin d} (x : ActualHead (m:=m) τ i j) :
    p.coeff 0*CompensatedHeadPath.headCoefficient τ x.val=p.coeff 0 := by
  rw [actualHead0_coefficient,mul_one]

/-- Only nonzero transferred coefficients imply this cutoff. This is
not a false equivalence of the complete divX and polynomial index types. -/
theorem transferred_nonzero_coefficient_cap (p : ℝ[X]) (n : ℕ)
    (h : p.divX.coeff n  ≠  0) : n+1  ≤  p.natDegree := by
  rw [Polynomial.coeff_divX] at h
  exact Polynomial.le_natDegree_of_ne_zero h

end EllipsoidFitting.Graph.CompressedLiftGram.Head0Occupied
