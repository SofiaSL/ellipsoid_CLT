import graph.offdiag.schur.collision.atom_arrays
import graph.offdiag.schur.head0_occupied_pairing_transport
import graph.offdiag.schur.collision.marked_head_wick

/-!
# Terminal

This module collects the following parts, each in its own section:

- `terminal_carrier`
- `terminal_pairing_transport`
-/

/-! ## `terminal_carrier` -/

section

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal
open InitialWrapHermite
variable {d m n : ℕ}

/-- Original source embeddings with a completely unrestricted sample path.
There is no occupied-square tag and no path-sample injectivity condition. -/
abbrev Data (τ : FramedShape) (N d m : ℕ) :=
  (Fin (N+1) → Fin m) × (Fin N → Fin d × Fin d) ×
    (Fin τ.squares ↪ Fin m) × (Fin (τ.interior+2) ↪ Fin d)

def path {τ : FramedShape} {N : ℕ} (y : Data τ N d m) := y.1
def pairs {τ : FramedShape} {N : ℕ} (y : Data τ N d m) := y.2.1
def rows {τ : FramedShape} {N : ℕ} (y : Data τ N d m) := y.2.2.1
def circles {τ : FramedShape} {N : ℕ} (y : Data τ N d m) := y.2.2.2

def appendPath (τ : FramedShape) (x : CollisionPathData τ n d m) : Data τ (n+1) d m :=
  (Fin.snoc x.1 x.2.2.2.2.1,Fin.snoc x.2.1 (x.2.2.1,x.2.2.2.1),
    x.2.2.2.2.2.1,x.2.2.2.2.2.2)

def erasePath (τ : FramedShape) (y : Data τ (n+1) d m) : CollisionPathData τ n d m :=
  ((fun e=>path y e.castSucc),(fun e=>pairs y e.castSucc),
    (pairs y (Fin.last n)).1,(pairs y (Fin.last n)).2,
    path y (Fin.last (n+1)),rows y,circles y)

@[simp] theorem appendPath_rows_old (τ : FramedShape)
    (x : CollisionPathData τ n d m) (e : Fin (n+1)) :
    path (appendPath τ x) e.castSucc=x.1 e := by simp [appendPath,path]

@[simp] theorem appendPath_rows_last (τ : FramedShape) (x : CollisionPathData τ n d m) :
    path (appendPath τ x) (Fin.last (n+1))=x.2.2.2.2.1 := by simp [appendPath,path]

@[simp] theorem appendPath_pairs_old (τ : FramedShape)
    (x : CollisionPathData τ n d m) (e : Fin n) :
    pairs (appendPath τ x) e.castSucc=x.2.1 e := by simp [appendPath,pairs]

@[simp] theorem appendPath_pairs_last (τ : FramedShape) (x : CollisionPathData τ n d m) :
    pairs (appendPath τ x) (Fin.last n)=(x.2.2.1,x.2.2.2.1) := by simp [appendPath,pairs]

@[simp] theorem erasePath_appendPath (τ : FramedShape) (x : CollisionPathData τ n d m) :
    erasePath τ (appendPath τ x)=x := by
  rcases x with ⟨A,D,q,r,a,S,C⟩
  simp [erasePath,appendPath,path,pairs,rows,circles]

@[simp] theorem appendPath_erasePath (τ : FramedShape) (y : Data τ (n+1) d m) :
    appendPath τ (erasePath τ y)=y := by
  rcases y with ⟨A,D,S,C⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change Fin.snoc (Fin.init A) (A (Fin.last (n+1)))=A
    exact Fin.snoc_init_self A
  · change Fin.snoc (Fin.init D) (D (Fin.last n))=D
    exact Fin.snoc_init_self D

/-- A genuine raw-label inverse on the FULL collision path carrier. -/
def pathEquiv (τ : FramedShape) (n : ℕ) : CollisionPathData τ n d m ≃ Data τ (n+1) d m where
  toFun:=appendPath τ
  invFun:=erasePath τ
  left_inv:=erasePath_appendPath τ
  right_inv:=appendPath_erasePath τ

def constantHead (τ : FramedShape) (x : Head0Occupied.HeadData τ d m) : Data τ 0 d m :=
  ((fun _=>x.1),(fun e=>Fin.elim0 e),x.2.1,x.2.2)

def eraseConstantHead (τ : FramedShape) (y : Data τ 0 d m) : Head0Occupied.HeadData τ d m :=
  (path y 0,rows y,circles y)

def headEquiv (τ : FramedShape) : Head0Occupied.HeadData τ d m ≃ Data τ 0 d m where
  toFun:=constantHead τ
  invFun:=eraseConstantHead τ
  left_inv x:=rfl
  right_inv y:=by
    rcases y with ⟨A,D,S,C⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext e
      have he : e=(0 : Fin (0+1)) := Fin.ext (by have h:=e.isLt;omega)
      exact congrArg A he.symm
    · funext e
      exact Fin.elim0 e

/-- The new final sample is constrained only by the ORIGINAL collision
OR; it need not lie in the original source embedding. -/
def pathValid (τ : FramedShape) (n : ℕ) (i j : Fin d) (y : Data τ (n+1) d m) : Prop :=
  i  ≠  j ∧ (∀e : Fin (n+1),(pairs y e).1  ≠  (pairs y e).2) ∧
    collisionGate τ (path y (Fin.last (n+1))) (rows y) (circles y)
      (pairs y (Fin.last n)).1 (pairs y (Fin.last n)).2

def headValid (τ : FramedShape) (i j : Fin d) (y : Data τ 0 d m) : Prop :=
  i  ≠  j ∧ collisionGate τ (path y 0) (rows y) (circles y) i j

theorem appendPath_valid_iff (τ : FramedShape) (x : CollisionPathData τ n d m)
    (i j : Fin d) : pathValid τ n i j (appendPath τ x)  ↔  collisionPathValid τ x i j := by
  constructor
  · intro h
    refine ⟨⟨h.1,fun e=>?_⟩,?_,?_⟩
    · simpa only [appendPath_pairs_old] using h.2.1 e.castSucc
    · simpa only [appendPath_pairs_last] using h.2.1 (Fin.last n)
    · simpa only [appendPath,path,pairs,rows,circles,Fin.snoc_last] using h.2.2
  · intro h
    refine ⟨h.1.1,?_,?_⟩
    · intro e
      refine Fin.lastCases ?_ (fun e=>?_) e
      · simpa only [appendPath_pairs_last] using h.2.1
      · simpa only [appendPath_pairs_old] using h.1.2 e
    · simpa only [appendPath,path,pairs,rows,circles,Fin.snoc_last] using h.2.2

@[simp] theorem constantHead_valid_iff (τ : FramedShape)
    (x : Head0Occupied.HeadData τ d m) (i j : Fin d) :
    headValid τ i j (constantHead τ x)  ↔ 
      i  ≠  j ∧ collisionGate τ x.1 x.2.1 x.2.2 i j := Iff.rfl

/-- The implemented finite branch type is retained literally, including
any zero-coefficient dummy positive branch of a constant polynomial. -/
abbrev Branch (p : ℝ[X]) := Unit ⊕ Fin (p.divX.natDegree+1)

def length (p : ℝ[X]) : Branch p → ℕ
  | .inl _=>0
  | .inr k=>k.val+1

abbrev AtomIndex (τ : FramedShape) (p : ℝ[X]) (d m : ℕ) :=
  Σb : Branch p,Data τ (length p b) d m

def atomEquiv (τ : FramedShape) (p : ℝ[X]) :
    CollisionAtomIndex τ p d m ≃ AtomIndex τ p d m where
  toFun
    | .inl x=>⟨.inl (),headEquiv τ x⟩
    | .inr ⟨k,x⟩=>⟨.inr k,pathEquiv τ k.val x⟩
  invFun
    | ⟨.inl _,y⟩=>.inl ((headEquiv τ).symm y)
    | ⟨.inr k,y⟩=>.inr ⟨k,(pathEquiv τ k.val).symm y⟩
  left_inv x:=by
    cases x with
    | inl x=>simp only [Equiv.symm_apply_apply]
    | inr x=>rcases x with ⟨k,x⟩;simp only [Equiv.symm_apply_apply]
  right_inv y:=by
    rcases y with ⟨b,y⟩
    cases b with
    | inl u=>
        cases u
        exact congrArg (fun z : Data τ 0 d m=>(⟨.inl (),z⟩ : AtomIndex τ p d m))
          ((headEquiv τ).apply_symm_apply y)
    | inr k=>
        exact congrArg (fun z : Data τ (k.val+1) d m=>(⟨.inr k,z⟩ : AtomIndex τ p d m))
          ((pathEquiv τ k.val).apply_symm_apply y)

def valid (τ : FramedShape) (p : ℝ[X]) (i j : Fin d) : AtomIndex τ p d m → Prop
  | ⟨.inl _,y⟩=>headValid τ i j y
  | ⟨.inr k,y⟩=>pathValid τ k.val i j y

noncomputable def coefficient (p : ℝ[X]) : Branch p → ℝ
  | .inl _=>p.coeff 0
  | .inr k=>p.divX.coeff k.val

noncomputable def gatedCoefficient (τ : FramedShape) (p : ℝ[X]) (i j : Fin d)
    (y : AtomIndex τ p d m) : ℝ := if valid τ p i j y then coefficient p y.1 else 0

noncomputable def headMean (τ : FramedShape) (p : ℝ[X]) (i j : Fin d) :
    AtomIndex τ p d m → ℝ
  | ⟨.inl _,y⟩=>headFourMean τ (circles y) i j
  | ⟨.inr k,y⟩=>headFourMean τ (circles y)
      (pairs y (Fin.last k.val)).1 (pairs y (Fin.last k.val)).2

theorem atomEquiv_valid (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) :
    valid τ p i j (atomEquiv τ p x)  ↔  Arrays.valid τ p i j x := by
  cases x with
  | inl x=>rfl
  | inr x=>rcases x with ⟨k,x⟩;exact appendPath_valid_iff τ x i j

theorem atomEquiv_coefficient (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) : coefficient p (atomEquiv τ p x).1=Arrays.coefficient τ p x := by
  cases x <;> rfl

theorem atomEquiv_gatedCoefficient (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) :
    gatedCoefficient τ p i j (atomEquiv τ p x)=Arrays.gatedCoefficient τ p x i j := by
  unfold gatedCoefficient Arrays.gatedCoefficient
  rw [atomEquiv_coefficient]
  by_cases h : Arrays.valid τ p i j x
  · rw [ite_eq_left ((atomEquiv_valid τ p x i j).mpr h),ite_eq_left h]
  · rw [ite_eq_right (fun h'=>h ((atomEquiv_valid τ p x i j).mp h')),ite_eq_right h]

theorem atomEquiv_headMean (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) :
    headMean τ p i j (atomEquiv τ p x)=Arrays.headMean τ p x i j := by
  cases x with
  | inl x=>rfl
  | inr x=>rcases x with ⟨k,x⟩;simp [headMean,atomEquiv,pathEquiv,appendPath,pairs,circles,Arrays.headMean,
      Arrays.headData,Arrays.firstClose,Arrays.secondClose]

theorem atomEquiv_rows (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m) :
    rows (atomEquiv τ p x).2=(Arrays.headData τ p x).2.1 := by cases x <;> rfl

theorem atomEquiv_circles (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m) :
    circles (atomEquiv τ p x).2=(Arrays.headData τ p x).2.2 := by cases x <;> rfl

theorem atomEquiv_last_row (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m) :
    path (atomEquiv τ p x).2 (Fin.last (length p (atomEquiv τ p x).1))=
      (Arrays.headData τ p x).1 := by
  cases x with
  | inl x=>rfl
  | inr x=>
      rcases x with ⟨k,x⟩
      change path (appendPath τ x) (Fin.last (k.val+1))=x.2.2.2.2.1
      exact appendPath_rows_last τ x

theorem positive_coefficient (p : ℝ[X]) (k : Fin (p.divX.natDegree+1)) :
    coefficient p (.inr k)=p.coeff (k.val+1) := Polynomial.coeff_divX

theorem positive_nonzero_cap (p : ℝ[X]) (k : Fin (p.divX.natDegree+1))
    (h : coefficient p (.inr k)  ≠  0) : length p (.inr k)  ≤  p.natDegree := by
  change k.val+1 ≤ p.natDegree
  exact Polynomial.le_natDegree_of_ne_zero (by simpa only [positive_coefficient] using h)

/-- The target is the actual H1-output/source-path array, not a tracefree
H2-output-root RAW model. The label carrier has no occupied tag. -/
abbrev Factor (τ : FramedShape) (N : ℕ) := OccupiedSourcePath.Factor τ N
abbrev degree (τ : FramedShape) (N : ℕ) := OccupiedSourcePath.degree τ N

def coordinate {τ : FramedShape} {N : ℕ} (y : Data τ N d m) (i j : Fin d) :
    Factor τ N → Fin m × Fin d :=
  Sum.elim (fun u=>(path y 0,if u=0 then i else j))
    (schurSourceCoordinate τ (rows y) (circles y) (path y) (pairs y))

abbrev Slot (τ : FramedShape) (N : ℕ) := GlobalSlots (degree τ N)

noncomputable def hermiteProduct {τ : FramedShape} {N : ℕ}
    (y : Data τ N d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : Factor τ N,(sampleHermite d (degree τ N f)).eval
    (v (coordinate y i j f).1 (coordinate y i j f).2)

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal

end

/-! ## `terminal_pairing_transport` -/

section

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal
open InitialWrapHermite VerticalRootPairGramWick
variable {d m : ℕ}

/-- Only parentheses change before applying the checked unrestricted
nativePathFactorEquiv. No source or head color is merged or removed. -/
def pathFactorReassoc (τ : FramedShape) (n : ℕ) :
    ((Fin 4 ⊕ GramTraceFactor n) ⊕ Arrays.SourceFactor τ) ⊕ Fin 4 ≃
      Head0Occupied.NativePathFactor τ n where
  toFun
    | .inl (.inl (.inl u))=>.inl u
    | .inl (.inl (.inr g))=>.inr (.inl g)
    | .inl (.inr f)=>.inr (.inr (.inl f))
    | .inr u=>.inr (.inr (.inr u))
  invFun
    | .inl u=>.inl (.inl (.inl u))
    | .inr (.inl g)=>.inl (.inl (.inr g))
    | .inr (.inr (.inl f))=>.inl (.inr f)
    | .inr (.inr (.inr u))=>.inr u
  left_inv f:=by rcases f with ((u|g)|f)|u <;> rfl
  right_inv f:=by rcases f with u|(g|(f|u)) <;> rfl

def factorEquiv (τ : FramedShape) (p : ℝ[X]) :
    (x : CollisionAtomIndex τ p d m) →
      Arrays.Factor τ p x ≃ Factor τ (length p (atomEquiv τ p x).1)
  | .inl _=>Head0Occupied.nativeHeadFactorEquiv τ
  | .inr ⟨k,_⟩=>(pathFactorReassoc τ k.val).trans (Head0Occupied.nativePathFactorEquiv τ k.val)

theorem factorEquiv_constant_source (τ : FramedShape) (p : ℝ[X])
    (h : Head0Occupied.HeadData τ d m) (f : Arrays.SourceFactor τ) :
    factorEquiv τ p (.inl h) (.inl f)=.inr (.inl (.inl f)) := rfl

theorem factorEquiv_constant_head (τ : FramedShape) (p : ℝ[X])
    (h : Head0Occupied.HeadData τ d m) (u : Fin 4) :
    factorEquiv τ p (.inl h) (.inr u)=
      if hu : u.val < 2 then .inl ⟨u.val,hu⟩ else
        .inr (.inl (.inr ⟨u.val-2,by have _h:=u.isLt;omega⟩)) := rfl

theorem factorEquiv_path_attachment (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m) (u : Fin 4) :
    factorEquiv τ p (.inr ⟨k,x⟩) (.inl (.inl (.inl u)))=
      if hu : u.val < 2 then .inl ⟨u.val,hu⟩ else
        .inr (.inr (Fin.last k.val,⟨u.val-2,by have _h:=u.isLt;omega⟩)) := rfl

theorem factorEquiv_path_gram (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m)
    (e : Fin k.val) (u : Fin 4) :
    factorEquiv τ p (.inr ⟨k,x⟩) (.inl (.inl (.inr (e,u))))=.inr (.inr (e.castSucc,u)) := rfl

theorem factorEquiv_path_source (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m) (f : Arrays.SourceFactor τ) :
    factorEquiv τ p (.inr ⟨k,x⟩) (.inl (.inr f))=.inr (.inl (.inl f)) := rfl

theorem factorEquiv_path_head (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m) (u : Fin 4) :
    factorEquiv τ p (.inr ⟨k,x⟩) (.inr u)=
      if hu : u.val < 2 then .inr (.inr (Fin.last k.val,⟨u.val+2,by omega⟩)) else
        .inr (.inl (.inr ⟨u.val-2,by have _h:=u.isLt;omega⟩)) := rfl

theorem factorEquiv_degree (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (f : Arrays.Factor τ p x) :
    degree τ (length p (atomEquiv τ p x).1) (factorEquiv τ p x f)=Arrays.degree τ p x f := by
  cases x with
  | inl h=>
      rcases f with f|u
      · rfl
      · fin_cases u <;> rfl
  | inr x=>
      rcases x with ⟨k,x⟩
      rcases f with ((u|g)|f)|u
      · fin_cases u <;> rfl
      · rfl
      · rfl
      · fin_cases u <;> rfl

private theorem left_boundary (τ : FramedShape) :
    τ.toShape.left=(0 : Fin (τ.interior+2)) := by apply Fin.ext;rfl
private theorem right_boundary (τ : FramedShape) :
    τ.toShape.right=(1 : Fin (τ.interior+2)) := by
  apply Fin.ext
  change 1=1%(τ.interior+2)
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem old_gram_coordinate {n : ℕ}
    (A : Fin (n+1) → Fin m) (D : Fin n → Fin d × Fin d)
    (a : Fin m) (qr : Fin d × Fin d) (e : Fin n) (u : Fin 4) :
    gramTraceCoordinate (pathLabels (Fin.snoc A a) (Fin.snoc D qr)) (e.castSucc,u)=
      gramTraceCoordinate (pathLabels A D) (e,u) := by
  have hs : e.castSucc.succ=e.succ.castSucc := Fin.ext rfl
  simp only [gramTraceCoordinate,pathLabels,hs,Fin.snoc_castSucc]

private theorem last_gram_coordinate {n : ℕ}
    (A : Fin (n+1) → Fin m) (D : Fin n → Fin d × Fin d)
    (a : Fin m) (q r : Fin d) (u : Fin 4) :
    gramTraceCoordinate (pathLabels (Fin.snoc A a) (Fin.snoc D (q,r))) (Fin.last n,u)=
      ![(A (Fin.last n),q),(A (Fin.last n),r),(a,q),(a,r)] u := by
  have hs : (Fin.last n).succ=Fin.last (n+1) := Fin.ext rfl
  fin_cases u <;>
    simp [gramTraceCoordinate,pathLabels,hs,Fin.snoc_last,Fin.snoc_castSucc]

/-- Computed numerical labels, with no occupied-square or validity premise. -/
theorem factorEquiv_coordinate (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (f : Arrays.Factor τ p x) :
    coordinate (atomEquiv τ p x).2 i j (factorEquiv τ p x f)=Arrays.coordinate τ p x i j f := by
  cases x with
  | inl h=>
      rcases f with f|u
      · rfl
      · rw [factorEquiv_constant_head]
        change coordinate (constantHead τ h) i j _ = _
        fin_cases u <;>
          simp [coordinate,schurSourceCoordinate,atomEquiv,headEquiv,constantHead,path,rows,circles,
            Arrays.coordinate,Arrays.headCoordinate,Arrays.headData,Arrays.firstClose,Arrays.secondClose,
            left_boundary,right_boundary,Sum.elim]
  | inr x=>
      rcases x with ⟨k,x⟩
      have hLast (u : Fin 4) :
          gramTraceCoordinate (pathLabels (Fin.snoc x.1 x.2.2.2.2.1)
            (Fin.snoc x.2.1 (x.2.2.1,x.2.2.2.1))) (Fin.last k.val,u)=
            ![(x.1 (Fin.last k.val),x.2.2.1),(x.1 (Fin.last k.val),x.2.2.2.1),
              (x.2.2.2.2.1,x.2.2.1),(x.2.2.2.2.1,x.2.2.2.1)] u :=
        last_gram_coordinate x.1 x.2.1 x.2.2.2.2.1 x.2.2.1 x.2.2.2.1 u
      rcases f with ((u|⟨e,u⟩)|f)|u
      · rw [factorEquiv_path_attachment]
        change coordinate (appendPath τ x) i j _ = _
        fin_cases u <;>
          simp [coordinate,schurSourceCoordinate,atomEquiv,pathEquiv,appendPath,path,pairs,rows,circles,
            Arrays.coordinate,Arrays.retainedCoordinate,Fin.snoc_apply_zero,Sum.elim] <;>
          first
          | exact hLast (0 : Fin 4)
          | exact hLast (1 : Fin 4)
          | exact hLast (2 : Fin 4)
          | exact hLast (3 : Fin 4)
      · rw [factorEquiv_path_gram]
        exact old_gram_coordinate x.1 x.2.1 x.2.2.2.2.1 (x.2.2.1,x.2.2.2.1) e u
      · rfl
      · rw [factorEquiv_path_head]
        change coordinate (appendPath τ x) i j _ = _
        fin_cases u <;>
          simp [coordinate,schurSourceCoordinate,atomEquiv,pathEquiv,appendPath,path,pairs,rows,circles,
            Arrays.coordinate,Arrays.headCoordinate,Arrays.headData,Arrays.firstClose,Arrays.secondClose,
            left_boundary,right_boundary,Sum.elim] <;>
          first
          | exact hLast (0 : Fin 4)
          | exact hLast (1 : Fin 4)
          | exact hLast (2 : Fin 4)
          | exact hLast (3 : Fin 4)

noncomputable def slotEquiv (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m) :
    Arrays.Slot τ p x ≃ Slot τ (length p (atomEquiv τ p x).1) :=
  Equiv.sigmaCongr (factorEquiv τ p x) (fun f=>finCongr (factorEquiv_degree τ p x f).symm)

theorem slotEquiv_factor (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m)
    (z : Arrays.Slot τ p x) : (slotEquiv τ p x z).1=factorEquiv τ p x z.1 := rfl

private theorem terminal87_prod_congr {A : Type*} {F G : Fintype A}
    (f g : A → ℝ) (h : ∀a,f a=g a) :
    (∏a∈@Finset.univ A F,f a)=(∏a∈@Finset.univ A G,g a) := by
  have he : F=G := Subsingleton.elim _ _
  cases he
  exact Finset.prod_congr rfl (fun a _=>h a)

theorem hermiteProduct_eq_terminal (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    Arrays.hermiteProduct τ p x i j v=hermiteProduct (atomEquiv τ p x).2 i j v := by
  let g : Factor τ (length p (atomEquiv τ p x).1) → ℝ := fun f=>
    (sampleHermite d (degree τ _ f)).eval
      (v (coordinate (atomEquiv τ p x).2 i j f).1 (coordinate (atomEquiv τ p x).2 i j f).2)
  have he:=(factorEquiv τ p x).prod_comp g
  unfold Arrays.hermiteProduct hermiteProduct
  calc
    _=∏f : Arrays.Factor τ p x,g (factorEquiv τ p x f) := by
      apply terminal87_prod_congr
      intro f
      dsimp only [g]
      rw [factorEquiv_degree,factorEquiv_coordinate]
    _=_ := he

/-- The actual marked quartet is a color predicate, not a new H4 factor. -/
def headQuartet (τ : FramedShape) : Factor τ 0 → Prop
  | .inl _=>True
  | .inr (.inl (.inl _))=>False
  | .inr (.inl (.inr _))=>True
  | .inr (.inr _)=>False

def pathQuartet (τ : FramedShape) (n : ℕ) : Factor τ (n+1) → Prop
  | .inl _=>False
  | .inr (.inl (.inl _))=>False
  | .inr (.inl (.inr _))=>True
  | .inr (.inr (e,u))=>e.val=n ∧ 2  ≤  u.val

def quartet (τ : FramedShape) (p : ℝ[X]) :
    (y : AtomIndex τ p d m) → Factor τ (length p y.1) → Prop
  | ⟨.inl _,_⟩=>headQuartet τ
  | ⟨.inr k,_⟩=>pathQuartet τ k.val

def isHead (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m) :
    Arrays.Factor τ p x → Prop := Sum.elim (fun _=>False) (fun _=>True)

theorem quartet_factorEquiv_iff (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (f : Arrays.Factor τ p x) :
    quartet τ p (atomEquiv τ p x) (factorEquiv τ p x f)  ↔  isHead τ p x f := by
  cases x with
  | inl h=>
      rcases f with f|u
      · rfl
      · rw [factorEquiv_constant_head]
        fin_cases u <;> simp [quartet,headQuartet,isHead,atomEquiv,Sum.elim]
  | inr x=>
      rcases x with ⟨k,x⟩
      rcases f with ((u|⟨e,u⟩)|f)|u
      · rw [factorEquiv_path_attachment]
        fin_cases u <;> simp [quartet,pathQuartet,isHead,atomEquiv,Sum.elim]
      · rw [factorEquiv_path_gram]
        simp [quartet,pathQuartet,isHead,atomEquiv,ne_of_lt e.isLt,Sum.elim]
      · rfl
      · rw [factorEquiv_path_head]
        fin_cases u <;> simp [quartet,pathQuartet,isHead,atomEquiv,Sum.elim]

section Mixed
variable {I : Type*} [Fintype I] {τ : I → FramedShape} {p : I → ℝ[X]}

abbrev FamilyIndex (τ : I → FramedShape) (p : I → ℝ[X]) (d m : ℕ) :=
  ∀b,AtomIndex (τ b) (p b) d m

def familyIndexEquiv (τ : I → FramedShape) (p : I → ℝ[X]) :
    CollisionFamilyIndex τ p d m ≃ FamilyIndex τ p d m :=
  Equiv.piCongrRight (fun b=>atomEquiv (τ b) (p b))

abbrev FamilyFactor (y : FamilyIndex τ p d m) := Σb : I,Factor (τ b) (length (p b) (y b).1)

def familyDegree (y : FamilyIndex τ p d m) : FamilyFactor y → ℕ :=
  fun f=>degree (τ f.1) (length (p f.1) (y f.1).1) f.2

def familyCoordinate (y : FamilyIndex τ p d m) (i j : I → Fin d) : FamilyFactor y → Fin m × Fin d :=
  fun f=>coordinate (y f.1).2 (i f.1) (j f.1) f.2

abbrev FamilySlot (y : FamilyIndex τ p d m) := GlobalSlots (familyDegree y)

noncomputable def familyMark (y : FamilyIndex τ p d m) : FamilyFactor y → Option I :=
  fun f=>if quartet (τ f.1) (p f.1) (y f.1) f.2 then some f.1 else none

def familyFactorEquiv (x : CollisionFamilyIndex τ p d m) :
    Arrays.FamilyFactor x ≃ FamilyFactor (familyIndexEquiv τ p x) :=
  Equiv.sigmaCongrRight (fun b=>factorEquiv (τ b) (p b) (x b))

omit [Fintype I] in
theorem familyFactorEquiv_degree (x : CollisionFamilyIndex τ p d m) (f : Arrays.FamilyFactor x) :
    familyDegree (familyIndexEquiv τ p x) (familyFactorEquiv x f)=Arrays.familyDegree x f :=
  factorEquiv_degree (τ f.1) (p f.1) (x f.1) f.2

omit [Fintype I] in
theorem familyFactorEquiv_coordinate (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) (f : Arrays.FamilyFactor x) :
    familyCoordinate (familyIndexEquiv τ p x) i j (familyFactorEquiv x f)=Arrays.familyCoordinate x i j f :=
  factorEquiv_coordinate (τ f.1) (p f.1) (x f.1) (i f.1) (j f.1) f.2

omit [Fintype I] in
theorem familyFactorEquiv_mark (x : CollisionFamilyIndex τ p d m) (f : Arrays.FamilyFactor x) :
    familyMark (familyIndexEquiv τ p x) (familyFactorEquiv x f)=Arrays.familyMark x f := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f=>
      have hn : ¬quartet (τ b) (p b) (atomEquiv (τ b) (p b) (x b))
          (factorEquiv (τ b) (p b) (x b) (.inl f)) :=
        fun h=>(quartet_factorEquiv_iff (τ b) (p b) (x b) (.inl f)).mp h
      exact ite_eq_right hn
  | inr u=>
      have hy : quartet (τ b) (p b) (atomEquiv (τ b) (p b) (x b))
          (factorEquiv (τ b) (p b) (x b) (.inr u)) :=
        (quartet_factorEquiv_iff (τ b) (p b) (x b) (.inr u)).mpr True.intro
      exact ite_eq_left hy

noncomputable def familySlotEquiv (x : CollisionFamilyIndex τ p d m) :
    Arrays.FamilySlot x ≃ FamilySlot (familyIndexEquiv τ p x) :=
  Equiv.sigmaCongr (familyFactorEquiv x) (fun f=>finCongr (familyFactorEquiv_degree x f).symm)

omit [Fintype I] in
theorem familySlotEquiv_factor (x : CollisionFamilyIndex τ p d m) (z : Arrays.FamilySlot x) :
    (familySlotEquiv x z).1=familyFactorEquiv x z.1 := rfl

omit [Fintype I] in
theorem familySlotEquiv_mark (x : CollisionFamilyIndex τ p d m) (z : Arrays.FamilySlot x) :
    familyMark (familyIndexEquiv τ p x) (familySlotEquiv x z).1=Arrays.familyMark x z.1 :=
  familyFactorEquiv_mark x z.1

/-- One global numerical pairing, retaining every allowed cross-copy mate. -/
noncomputable def familyNumericPairingEquiv (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) :
    GlobalNumericPairing (Arrays.familyDegree x) (Arrays.familyCoordinate x i j) ≃
      GlobalNumericPairing (familyDegree (familyIndexEquiv τ p x))
        (familyCoordinate (familyIndexEquiv τ p x) i j) :=
  ChildTransport.globalPairingEquivOfSlots _ _ _ _ (familySlotEquiv x)
    (fun _a _b=>(familyFactorEquiv x).injective.eq_iff)
    (fun z=>familyFactorEquiv_coordinate x i j z.1)

omit [Fintype I] in
theorem familyNumericPairingEquiv_mate (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d)
    (P : GlobalNumericPairing (Arrays.familyDegree x) (Arrays.familyCoordinate x i j))
    (z : Arrays.FamilySlot x) :
    (familyNumericPairingEquiv x i j P).val.val (familySlotEquiv x z)=
      familySlotEquiv x (P.val.val z) :=
  ChildTransport.globalPairingEquivOfSlots_mate _ _ _ _ _ _ _ P z

omit [Fintype I] in
theorem copyIsolated_iff (x : CollisionFamilyIndex τ p d m) (i j : I → Fin d)
    (P : GlobalNumericPairing (Arrays.familyDegree x) (Arrays.familyCoordinate x i j)) (c : Option I) :
    Wick.CopyIsolated (fun z=>Arrays.familyMark x z.1) P.val c  ↔ 
      Wick.CopyIsolated (fun z=>familyMark (familyIndexEquiv τ p x) z.1)
        (familyNumericPairingEquiv x i j P).val c := by
  constructor
  · intro h z hz
    obtain ⟨w,rfl⟩:=(familySlotEquiv x).surjective z
    rw [familyNumericPairingEquiv_mate]
    have hw : Arrays.familyMark x w.1=c := (familySlotEquiv_mark x w).symm.trans hz
    exact (familySlotEquiv_mark x (P.val.val w)).trans (h w hw)
  · intro h w hw
    have hh:=h (familySlotEquiv x w) ((familySlotEquiv_mark x w).trans hw)
    rw [familyNumericPairingEquiv_mate] at hh
    exact (familySlotEquiv_mark x (P.val.val w)).symm.trans hh

theorem isolatedCopies_eq (x : CollisionFamilyIndex τ p d m) (i j : I → Fin d)
    (P : GlobalNumericPairing (Arrays.familyDegree x) (Arrays.familyCoordinate x i j)) :
    Wick.isolatedCopies (fun z=>familyMark (familyIndexEquiv τ p x) z.1)
      (familyNumericPairingEquiv x i j P).val=
      Wick.isolatedCopies (fun z=>Arrays.familyMark x z.1) P.val := by
  ext c
  simp only [Wick.isolatedCopies,Finset.mem_filter,Finset.mem_univ,true_and,copyIsolated_iff]

/-- This transports precisely quartet nonisolation; escape into a retained
factor of the SAME original copy remains admissible. -/
noncomputable def familyMarkedNumericPairingEquiv (x : CollisionFamilyIndex τ p d m)
    (i j : I → Fin d) :
    {P : GlobalNumericPairing (Arrays.familyDegree x) (Arrays.familyCoordinate x i j) //
      Disjoint (Arrays.markedHeads I) (Wick.isolatedCopies (fun z=>Arrays.familyMark x z.1) P.val)} ≃
    {P : GlobalNumericPairing (familyDegree (familyIndexEquiv τ p x))
        (familyCoordinate (familyIndexEquiv τ p x) i j) //
      Disjoint (Arrays.markedHeads I)
        (Wick.isolatedCopies (fun z=>familyMark (familyIndexEquiv τ p x) z.1) P.val)} :=
  Equiv.subtypeEquiv (familyNumericPairingEquiv x i j) (fun P=>by rw [isolatedCopies_eq])

theorem familyCoefficient_transport (x : CollisionFamilyIndex τ p d m) (i j : I → Fin d) :
    (∏b : I,gatedCoefficient (τ b) (p b) (i b) (j b) (familyIndexEquiv τ p x b))=
      Arrays.familyCoefficient x i j := by
  apply Finset.prod_congr rfl
  intro b _
  exact atomEquiv_gatedCoefficient (τ b) (p b) (x b) (i b) (j b)

end Mixed
end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal

end
