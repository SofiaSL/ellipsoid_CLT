import graph.offdiag.schur.collision.head

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Arrays
open InitialWrapHermite VerticalRootPairGramWick
variable {d m : ℕ}

/-- Every original source color is retained, even when its degree is zero. -/
abbrev SourceFactor (τ : FramedShape) := Fin τ.squares × Fin (τ.interior+2)

def headData (τ : FramedShape) (p : ℝ[X]) :
    CollisionAtomIndex τ p d m → Head0Occupied.HeadData τ d m
  | .inl x=>x
  | .inr x=>x.2.2.2.2.2

def firstClose (τ : FramedShape) (p : ℝ[X]) (i : Fin d) :
    CollisionAtomIndex τ p d m → Fin d
  | .inl _=>i
  | .inr x=>x.2.2.2.1

def secondClose (τ : FramedShape) (p : ℝ[X]) (j : Fin d) :
    CollisionAtomIndex τ p d m → Fin d
  | .inl _=>j
  | .inr x=>x.2.2.2.2.1

/-- Constant atoms have their true source tail. A transferred n=0 atom
still has its four attachment colors; no negative-length path is invented. -/
def RetainedFactor (τ : FramedShape) (p : ℝ[X]) :
    CollisionAtomIndex τ p d m → Type
  | .inl _=>SourceFactor τ
  | .inr x=>(Fin 4 ⊕ GramTraceFactor x.1.val) ⊕ SourceFactor τ

instance retainedFactorFintype (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) : Fintype (RetainedFactor τ p x) := by
  cases x <;> dsimp only [RetainedFactor] <;> infer_instance

abbrev Factor (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m) :=
  RetainedFactor τ p x ⊕ Fin 4

def retainedDegree (τ : FramedShape) (p : ℝ[X]) :
    (x : CollisionAtomIndex τ p d m) → RetainedFactor τ p x → ℕ
  | .inl _=>fun f=>τ.edge f.1 f.2
  | .inr _=>Sum.elim (Sum.elim (fun _=>1) (fun _=>1)) (fun f=>τ.edge f.1 f.2)

def retainedCoordinate (τ : FramedShape) (p : ℝ[X]) (i j : Fin d) :
    (x : CollisionAtomIndex τ p d m) → RetainedFactor τ p x → Fin m × Fin d
  | .inl x=>fun f=>(x.2.1 f.1,x.2.2 f.2)
  | .inr x=>Sum.elim
      (Sum.elim ![(x.2.1 0,i),(x.2.1 0,j),
        (x.2.1 (Fin.last x.1.val),x.2.2.2.1),
        (x.2.1 (Fin.last x.1.val),x.2.2.2.2.1)]
        (gramTraceCoordinate (pathLabels x.2.1 x.2.2.1)))
      (fun f=>(x.2.2.2.2.2.2.1 f.1,x.2.2.2.2.2.2.2 f.2))

/-- Four ORIGINAL H1 colors, with numerical coincidences allowed. -/
def headCoordinate (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m)
    (i j : Fin d) : Fin 4 → Fin m × Fin d :=
  let h:=headData τ p x
  ![(h.1,firstClose τ p i x),(h.1,secondClose τ p j x),
    (h.1,h.2.2 τ.toShape.left),(h.1,h.2.2 τ.toShape.right)]

def degree (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m) :
    Factor τ p x → ℕ := Sum.elim (retainedDegree τ p x) (fun _=>1)

def coordinate (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m)
    (i j : Fin d) : Factor τ p x → Fin m × Fin d :=
  Sum.elim (retainedCoordinate τ p i j x) (headCoordinate τ p x i j)

@[simp] theorem degree_retained (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (f : RetainedFactor τ p x) :
    degree τ p x (.inl f)=retainedDegree τ p x f := rfl

@[simp] theorem degree_head (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (u : Fin 4) : degree τ p x (.inr u)=1 := rfl

@[simp] theorem coordinate_retained (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (f : RetainedFactor τ p x) :
    coordinate τ p x i j (.inl f)=retainedCoordinate τ p i j x f := rfl

@[simp] theorem coordinate_head (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (u : Fin 4) :
    coordinate τ p x i j (.inr u)=headCoordinate τ p x i j u := rfl

/-- Computed embedding of ALL original source colors into the same array. -/
def retainedSourceFactor (τ : FramedShape) (p : ℝ[X]) :
    (x : CollisionAtomIndex τ p d m) → SourceFactor τ → RetainedFactor τ p x
  | .inl _=>id
  | .inr _=>Sum.inr

def sourceFactor (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m)
    (f : SourceFactor τ) : Factor τ p x := .inl (retainedSourceFactor τ p x f)

theorem degree_sourceFactor (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (f : SourceFactor τ) :
    degree τ p x (sourceFactor τ p x f)=τ.edge f.1 f.2 := by cases x <;> rfl

theorem coordinate_sourceFactor (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (f : SourceFactor τ) :
    coordinate τ p x i j (sourceFactor τ p x f)=
      ((headData τ p x).2.1 f.1,(headData τ p x).2.2 f.2) := by cases x <;> rfl

def attachmentFactor (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m) (u : Fin 4) :
    Factor τ p (.inr ⟨k,x⟩) := .inl (.inl (.inl u))

def gramFactor (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m)
    (g : GramTraceFactor k.val) : Factor τ p (.inr ⟨k,x⟩) := .inl (.inl (.inr g))

@[simp] theorem degree_attachmentFactor (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m) (u : Fin 4) :
    degree τ p (.inr ⟨k,x⟩) (attachmentFactor τ p k x u)=1 := rfl

@[simp] theorem degree_gramFactor (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m)
    (g : GramTraceFactor k.val) : degree τ p (.inr ⟨k,x⟩) (gramFactor τ p k x g)=1 := rfl

theorem coordinate_attachmentFactor (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m)
    (i j : Fin d) (u : Fin 4) :
    coordinate τ p (.inr ⟨k,x⟩) i j (attachmentFactor τ p k x u)=
      ![(x.1 0,i),(x.1 0,j),(x.1 (Fin.last k.val),x.2.2.1),
        (x.1 (Fin.last k.val),x.2.2.2.1)] u := rfl

theorem coordinate_gramFactor (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m)
    (i j : Fin d) (g : GramTraceFactor k.val) :
    coordinate τ p (.inr ⟨k,x⟩) i j (gramFactor τ p k x g)=
      gramTraceCoordinate (pathLabels x.1 x.2.1) g := rfl

noncomputable def retainedHermite (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : RetainedFactor τ p x,(sampleHermite d (retainedDegree τ p x f)).eval
    (v (retainedCoordinate τ p i j x f).1 (retainedCoordinate τ p i j x f).2)

noncomputable def headHermite (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏u : Fin 4,(sampleHermite d 1).eval
    (v (headCoordinate τ p x i j u).1 (headCoordinate τ p x i j u).2)

noncomputable def headMean (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) : ℝ :=
  headFourMean τ (headData τ p x).2.2 (firstClose τ p i x) (secondClose τ p j x)

noncomputable def hermiteProduct (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : Factor τ p x,(sampleHermite d (degree τ p x f)).eval
    (v (coordinate τ p x i j f).1 (coordinate τ p x i j f).2)

theorem hermiteProduct_eq (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    hermiteProduct τ p x i j v=retainedHermite τ p x i j v*headHermite τ p x i j v := by
  unfold hermiteProduct
  rw [Fintype.prod_sum_type]
  rfl

theorem headHermite_eq_headFour (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    headHermite τ p x i j v=
      headFour τ (headData τ p x).1 (headData τ p x).2.2
        (firstClose τ p i x) (secondClose τ p j x) v := by
  simp [headHermite,headCoordinate,sampleHermite_one,Fin.prod_univ_four,headFour]

theorem retainedHermite_constant (τ : FramedShape) (p : ℝ[X])
    (x : Head0Occupied.HeadData τ d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    retainedHermite τ p (.inl x) i j v=τ.toShape.labelingWeight v x.2.1 x.2.2 := by
  change (∏f : Fin τ.squares × Fin (τ.interior+2),
    (sampleHermite d (τ.edge f.1 f.2)).eval (v (x.2.1 f.1) (x.2.2 f.2)))=_
  exact Fintype.prod_prod_type _

theorem retainedHermite_path (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m)
    (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    retainedHermite τ p (.inr ⟨k,x⟩) i j v=
      retainedPathProduct x.1 x.2.1 x.2.2.1 x.2.2.2.1 i j v*
        τ.toShape.labelingWeight v x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
  change (∏f : (Fin 4 ⊕ GramTraceFactor k.val) ⊕ SourceFactor τ,
      (sampleHermite d (retainedDegree τ p (.inr ⟨k,x⟩) f)).eval
        (v (retainedCoordinate τ p i j (.inr ⟨k,x⟩) f).1
          (retainedCoordinate τ p i j (.inr ⟨k,x⟩) f).2))=
    retainedPathProduct x.1 x.2.1 x.2.2.1 x.2.2.2.1 i j v*
      (∏a : Fin τ.squares,∏b : Fin (τ.interior+2),
        (sampleHermite d (τ.edge a b)).eval (v (x.2.2.2.2.2.1 a) (x.2.2.2.2.2.2 b)))
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [retainedDegree,retainedCoordinate,Sum.elim_inl,Sum.elim_inr,
    sampleHermite_one,Polynomial.eval_X]
  have hs : (∏f : SourceFactor τ,(sampleHermite d (τ.edge f.1 f.2)).eval
      (v (x.2.2.2.2.2.1 f.1) (x.2.2.2.2.2.2 f.2)))=
      (∏a : Fin τ.squares,∏b : Fin (τ.interior+2),
        (sampleHermite d (τ.edge a b)).eval (v (x.2.2.2.2.2.1 a) (x.2.2.2.2.2.2 b))) :=
    Fintype.prod_prod_type _
  rw [hs,Fin.prod_univ_four]
  change (v (x.1 0) i*v (x.1 0) j*
      v (x.1 (Fin.last k.val)) x.2.2.1*v (x.1 (Fin.last k.val)) x.2.2.2.1)*
      gramTraceMonomial v (pathLabels x.1 x.2.1)*
        (∏a : Fin τ.squares,∏b : Fin (τ.interior+2),
          (sampleHermite d (τ.edge a b)).eval (v (x.2.2.2.2.2.1 a) (x.2.2.2.2.2.2 b)))=_
  unfold retainedPathProduct
  ring

def valid (τ : FramedShape) (p : ℝ[X]) (i j : Fin d) :
    CollisionAtomIndex τ p d m → Prop
  | .inl x=>i  ≠  j ∧ collisionGate τ x.1 x.2.1 x.2.2 i j
  | .inr x=>collisionPathValid τ x.2 i j

noncomputable def coefficient (τ : FramedShape) (p : ℝ[X]) :
    CollisionAtomIndex τ p d m → ℝ
  | .inl _=>p.coeff 0
  | .inr x=>p.divX.coeff x.1.val

noncomputable def gatedCoefficient (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) : ℝ :=
  if valid τ p i j x then coefficient τ p x else 0

theorem valid_head_ne (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (h : valid τ p i j x) :
    firstClose τ p i x  ≠  secondClose τ p j x := by
  cases x with
  | inl x=>exact h.1
  | inr x=>exact h.2.1

/-- The actual consolidated atom, including every scalar gate and the SAME
constant/divX coefficient, is a centered HEAD times its uncentered random tail. -/
theorem collisionAtom_eq (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    collisionAtom τ p i j x v=gatedCoefficient τ p x i j*
      (retainedHermite τ p x i j v*(headHermite τ p x i j v-headMean τ p x i j)) := by
  cases x with
  | inl x=>
      rw [retainedHermite_constant,headHermite_eq_headFour]
      by_cases h : i  ≠  j ∧ collisionGate τ x.1 x.2.1 x.2.2 i j <;>
        simp [collisionAtom,collisionHeadTerm,gatedCoefficient,valid,
          coefficient,headData,firstClose,secondClose,headMean,h]
  | inr x=>
      rcases x with ⟨k,x⟩
      rw [retainedHermite_path,headHermite_eq_headFour]
      by_cases h : collisionPathValid τ x i j <;>
        simp [collisionAtom,collisionPathTerm,gatedCoefficient,valid,
          coefficient,headData,firstClose,secondClose,headMean,h]

abbrev Slot (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m) :=
  Σf : Factor τ p x,Fin (degree τ p x f)

def color (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m) :
    Slot τ p x → Factor τ p x := Sigma.fst

def headSlot (τ : FramedShape) (p : ℝ[X]) (x : CollisionAtomIndex τ p d m)
    (u : Fin 4) : Slot τ p x := ⟨.inr u,(0 : Fin 1)⟩

@[simp] theorem headSlot_color (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (u : Fin 4) : color τ p x (headSlot τ p x u)=.inr u := rfl

theorem headSlot_injective (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) : Function.Injective (headSlot τ p x) := by
  intro u v h
  exact Sum.inr.inj (congrArg Sigma.fst h)

theorem headSlot_coordinate (τ : FramedShape) (p : ℝ[X])
    (x : CollisionAtomIndex τ p d m) (i j : Fin d) (u : Fin 4) :
    coordinate τ p x i j (color τ p x (headSlot τ p x u))=headCoordinate τ p x i j u := rfl

private theorem array86_sum_congr {A : Type*} {F G : Fintype A}
    (f g : A → ℕ) (h : ∀a,f a=g a) :
    (∑a∈@Finset.univ A F,f a)=(∑a∈@Finset.univ A G,g a) := by
  have he : F=G := Subsingleton.elim _ _
  cases he
  exact Finset.sum_congr rfl (fun a _=>h a)

/-- Literal degree counts: no zero-degree original source color is removed. -/
theorem slot_card_constant (τ : FramedShape) (p : ℝ[X])
    (x : Head0Occupied.HeadData τ d m) :
    Fintype.card (Slot τ p (.inl x))=(∑f : SourceFactor τ,τ.edge f.1 f.2)+4 := by
  change Fintype.card (Sigma (fun f : Factor τ p (.inl x)=>Fin (degree τ p (.inl x) f)))=_
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hs : (∑f : SourceFactor τ ⊕ Fin 4,
      Sum.elim (fun g : SourceFactor τ=>τ.edge g.1 g.2) (fun _ : Fin 4=>1) f)=
      (∑f : SourceFactor τ,τ.edge f.1 f.2)+4 := by
    rw [Fintype.sum_sum_type]
    simp
  exact (array86_sum_congr (fun f : SourceFactor τ ⊕ Fin 4=>degree τ p (.inl x) f)
    (Sum.elim (fun g : SourceFactor τ=>τ.edge g.1 g.2) (fun _ : Fin 4=>1))
    (fun _=>rfl)).trans hs

theorem slot_card_path (τ : FramedShape) (p : ℝ[X])
    (k : Fin (p.divX.natDegree+1)) (x : CollisionPathData τ k.val d m) :
    Fintype.card (Slot τ p (.inr ⟨k,x⟩))=
      (∑f : SourceFactor τ,τ.edge f.1 f.2)+8+4*k.val := by
  change Fintype.card (Sigma (fun f : Factor τ p (.inr ⟨k,x⟩)=>
    Fin (degree τ p (.inr ⟨k,x⟩) f)))=_
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hs : (∑f : ((Fin 4 ⊕ GramTraceFactor k.val) ⊕ SourceFactor τ) ⊕ Fin 4,
      Sum.elim (Sum.elim (Sum.elim (fun _ : Fin 4=>1) (fun _ : GramTraceFactor k.val=>1))
        (fun g : SourceFactor τ=>τ.edge g.1 g.2)) (fun _ : Fin 4=>1) f)=
      (∑f : SourceFactor τ,τ.edge f.1 f.2)+8+4*k.val := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [GramTraceFactor]
    omega
  exact (array86_sum_congr
    (fun f : ((Fin 4 ⊕ GramTraceFactor k.val) ⊕ SourceFactor τ) ⊕ Fin 4=>
      degree τ p (.inr ⟨k,x⟩) f)
    (Sum.elim (Sum.elim (Sum.elim (fun _ : Fin 4=>1) (fun _ : GramTraceFactor k.val=>1))
      (fun g : SourceFactor τ=>τ.edge g.1 g.2)) (fun _ : Fin 4=>1))
    (fun _=>rfl)).trans hs

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Arrays
