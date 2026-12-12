import graph.vertical.initial.entry_count
import graph.offdiag.lift
import graph.offdiag.schur.source.polynomial_moment
import graph.vertical.root.pair.gram.normal_trace_circles

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath
open InitialWrapHermite VerticalRootPairGramWick WrapTelescope VerticalMPCollision
variable {d m : ℕ}

private theorem head80_sum_congr {A : Type*} {F G : Fintype A}
    (f g : A → ℝ) (h : ∀a,f a=g a) :
    (∑a∈@Finset.univ A F,f a)=(∑a∈@Finset.univ A G,g a) := by
  have hFG : F=G := Subsingleton.elim _ _
  cases hFG
  exact Finset.sum_congr rfl (fun a _=>h a)

private theorem head80_sum_rotate_four {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    (∑a,∑b,∑c,∑z,f a b c z)=(∑z,∑a,∑b,∑c,f a b c z) := by
  calc
    _=(∑a,∑b,∑z,∑c,f a b c z) := by
      apply head80_sum_congr
      intro a
      apply head80_sum_congr
      intro b
      exact Finset.sum_comm
    _=(∑a,∑z,∑b,∑c,f a b c z) := by
      apply head80_sum_congr
      intro a
      exact Finset.sum_comm
    _=_ := Finset.sum_comm

abbrev SourceEntryIndex (τ : FramedShape) (d m : ℕ) :=
  Bool × (Fin τ.squares ↪ Fin m) × (Fin (τ.interior+2) ↪ Fin d)
abbrev HeadIndex (τ : FramedShape) (d m : ℕ) :=
  InitialAssignment τ d m ⊕ SourceEntryIndex τ d m

def sourceEntryValid (τ : FramedShape) (x : SourceEntryIndex τ d m)
    (i j : Fin d) : Prop :=
  if x.1 then x.2.2 τ.toShape.left=j ∧ x.2.2 τ.toShape.right=i
  else x.2.2 τ.toShape.left=i ∧ x.2.2 τ.toShape.right=j

/-- The correction keeps the original source Hermite colors. It does not
replace a source factor by its numerical value or drop degree-zero colors. -/
def HeadFactor (τ : FramedShape) : HeadIndex τ d m → Type
  | .inl _=>InitialWrapHermite.Factor τ
  | .inr _=>Fin τ.squares×Fin (τ.interior+2)

instance headFactorFintype (τ : FramedShape) (x : HeadIndex τ d m) :
    Fintype (HeadFactor τ x) := by
  cases x <;> dsimp only [HeadFactor] <;> infer_instance

def headDegree (τ : FramedShape) : (x : HeadIndex τ d m) → HeadFactor τ x → ℕ
  | .inl x=>InitialWrapHermite.degree τ x.2.2.2
  | .inr _=>fun f=>τ.edge f.1 f.2

def headCoordinate (τ : FramedShape) (i j : Fin d) :
    (x : HeadIndex τ d m) → HeadFactor τ x → Fin m×Fin d
  | .inl x=>InitialWrapHermite.coordinate τ x.1 x.2.1 x.2.2.1 i j
  | .inr x=>fun f=>(x.2.1 f.1,x.2.2 f.2)

def headValid (τ : FramedShape) (i j : Fin d) : HeadIndex τ d m → Prop
  | .inl x=>ValidAssignment τ x i j
  | .inr x=>sourceEntryValid τ x i j

noncomputable def headCoefficient (τ : FramedShape) : HeadIndex τ d m → ℝ
  | .inl x=>coefficient d x.2.2.2
  | .inr _=>-((τ.squares : ℝ)/(d : ℝ)^2)

noncomputable def headHermite (τ : FramedShape) (x : HeadIndex τ d m)
    (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : HeadFactor τ x,(sampleHermite d (headDegree τ x f)).eval
    (v (headCoordinate τ i j x f).1 (headCoordinate τ i j x f).2)

noncomputable def headAtom (τ : FramedShape) (x : HeadIndex τ d m)
    (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  if headValid τ i j x then headCoefficient τ x*headHermite τ x i j v else 0

private theorem headHermite_source (τ : FramedShape)
    (x : SourceEntryIndex τ d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    headHermite τ (.inr x) i j v=τ.toShape.labelingWeight v x.2.1 x.2.2 := by
  change (∏f : Fin τ.squares×Fin (τ.interior+2),
    (sampleHermite d (τ.edge f.1 f.2)).eval (v (x.2.1 f.1) (x.2.2 f.2)))=
      ∏a : Fin τ.squares,∏b : Fin (τ.interior+2),
        (sampleHermite d (τ.edge a b)).eval (v (x.2.1 a) (x.2.2 b))
  exact Fintype.prod_prod_type _

private theorem sum_sourceEntry_orientation (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (∑x : SourceEntryIndex τ d m,
      if sourceEntryValid τ x i j then τ.toShape.labelingWeight v x.2.1 x.2.2 else 0)=
      (τ.toShape.matrix v+(τ.toShape.matrix v).transpose) i j := by
  simp only [SourceEntryIndex,Fintype.sum_prod_type,Fintype.sum_bool,sourceEntryValid,
    Bool.false_eq_true,ite_false,ite_true,Matrix.add_apply,Matrix.transpose_apply,
    BipartiteShape.matrix]
  rw [add_comm]
  congr 1

/-- Complete actual head. The two negative correction orientations each
occur once with coefficient -squares/d²; the five initial sectors retain
all original Marked gates and their 1/d coefficients in sectors 2 and 3. -/
theorem compensatedWrap_entry_eq_head_atoms (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    compensatedWrapCollision τ v i j=∑x : HeadIndex τ d m,headAtom τ x i j v := by
  have hi (x : InitialAssignment τ d m) :
      headAtom τ (.inl x) i j v=assignmentTerm τ v x i j := rfl
  have hs (x : SourceEntryIndex τ d m) :
      headAtom τ (.inr x) i j v=
        -((τ.squares : ℝ)/(d : ℝ)^2)*
          (if sourceEntryValid τ x i j then τ.toShape.labelingWeight v x.2.1 x.2.2 else 0) := by
    unfold headAtom
    rw [headHermite_source]
    by_cases h : sourceEntryValid τ x i j <;> simp [headValid,headCoefficient,h]
  rw [compensatedWrapCollision_eq_marked_terms]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,HeadIndex,
    Fintype.sum_sum_type,hi,hs]
  rw [←positiveInitialSum_eq_assignments,←Finset.mul_sum,sum_sourceEntry_orientation]
  ring

/-- Literal nonconstant open walk: original sample positions may repeat,
and both closing coordinate labels remain free finite sums. -/
abbrev PathData (τ : FramedShape) (n d m : ℕ) :=
  (Fin (n+1) → Fin m) × (Fin n → Fin d×Fin d) × Fin d × Fin d × HeadIndex τ d m

def pathRows {τ : FramedShape} {n : ℕ} (x : PathData τ n d m) := x.1
def pathPairs {τ : FramedShape} {n : ℕ} (x : PathData τ n d m) := x.2.1
def pathFirstClose {τ : FramedShape} {n : ℕ} (x : PathData τ n d m) := x.2.2.1
def pathSecondClose {τ : FramedShape} {n : ℕ} (x : PathData τ n d m) := x.2.2.2.1
def pathHead {τ : FramedShape} {n : ℕ} (x : PathData τ n d m) := x.2.2.2.2

abbrev PathFactor (τ : FramedShape) {n : ℕ} (x : PathData τ n d m) :=
  Fin 4 ⊕ (GramTraceFactor n ⊕ HeadFactor τ (pathHead x))

def pathDegree (τ : FramedShape) {n : ℕ} (x : PathData τ n d m) : PathFactor τ x → ℕ :=
  Sum.elim (fun _=>1) (Sum.elim (fun _=>1) (headDegree τ (pathHead x)))

def pathCoordinate (τ : FramedShape) {n : ℕ} (x : PathData τ n d m)
    (i j : Fin d) : PathFactor τ x → Fin m×Fin d :=
  Sum.elim
    ![(pathRows x 0,i),(pathRows x 0,j),
      (pathRows x (Fin.last n),pathFirstClose x),
      (pathRows x (Fin.last n),pathSecondClose x)]
    (Sum.elim (gramTraceCoordinate (pathLabels (pathRows x) (pathPairs x)))
      (headCoordinate τ (pathFirstClose x) (pathSecondClose x) (pathHead x)))

def pathValid (τ : FramedShape) {n : ℕ} (x : PathData τ n d m) (i j : Fin d) : Prop :=
  i ≠ j ∧ (∀e,(pathPairs x e).1 ≠ (pathPairs x e).2) ∧
    headValid τ (pathFirstClose x) (pathSecondClose x) (pathHead x)

noncomputable def pathHermite (τ : FramedShape) {n : ℕ} (x : PathData τ n d m)
    (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : PathFactor τ x,(sampleHermite d (pathDegree τ x f)).eval
    (v (pathCoordinate τ x i j f).1 (pathCoordinate τ x i j f).2)

private theorem pathHermite_factor (τ : FramedShape) {n : ℕ} (x : PathData τ n d m)
    (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    pathHermite τ x i j v=
      (v (pathRows x 0) i*v (pathRows x 0) j)*
        gramTraceMonomial v (pathLabels (pathRows x) (pathPairs x))*
        (v (pathRows x (Fin.last n)) (pathFirstClose x)*
          v (pathRows x (Fin.last n)) (pathSecondClose x))*
        headHermite τ (pathHead x) (pathFirstClose x) (pathSecondClose x) v := by
  unfold pathHermite
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [pathDegree,pathCoordinate,Sum.elim_inl,Sum.elim_inr,
    sampleHermite_one,Polynomial.eval_X]
  rw [Fin.prod_univ_four]
  change (v (pathRows x 0) i*v (pathRows x 0) j*
      v (pathRows x (Fin.last n)) (pathFirstClose x)*
      v (pathRows x (Fin.last n)) (pathSecondClose x))*
      (gramTraceMonomial v (pathLabels (pathRows x) (pathPairs x))*
        headHermite τ (pathHead x) (pathFirstClose x) (pathSecondClose x) v)=_
  ring

private theorem lift_entry (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (i j : Fin d) :
    offdiagLift v w i j=if i=j then 0 else ∑a : Fin m,(v a i*v a j)*w a := by
  rw [offdiagLift_eq_sum]
  by_cases hij : i=j
  · simp [Matrix.sum_apply,Matrix.smul_apply,offdiagFeature,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,hij]
  · simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,offdiagFeature,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,ite_eq_right hij,vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring

private theorem constraint_head_family (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (a : Fin m) :
    constraintMap v (compensatedWrapCollision τ v) a=
      ∑q : Fin d,∑r : Fin d,∑h : HeadIndex τ d m,
        (v a q*v a r)*headAtom τ h q r v := by
  rw [constraintMap_apply]
  simp only [Matrix.mulVec,dotProduct]
  simp_rw [compensatedWrap_entry_eq_head_atoms]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- The genuine n=0 transferred mode still has four attachment H1 colors;
the separate constant mode below has no invented negative-length walk. -/
theorem compensated_power_lift_eq_path_family (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (n : ℕ) (i j : Fin d) :
    offdiagLift v ((offdiagGram v)^n*ᵥconstraintMap v (compensatedWrapCollision τ v)) i j=
      ∑x : PathData τ n d m,
        if pathValid τ x i j then headCoefficient τ (pathHead x)*pathHermite τ x i j v else 0 := by
  rw [lift_entry]
  by_cases hij : i=j
  · simp [hij,pathValid]
  · rw [ite_eq_right hij,←matrix_open_walk_sum (offdiagGram v)
      (fun a=>v a i*v a j) (constraintMap v (compensatedWrapCollision τ v)) n]
    have hp (A : Fin (n+1) → Fin m) :
        (∏e : Fin n,offdiagGram v (A e.castSucc) (A e.succ))=
          ∑D : Fin n → Fin d×Fin d,
            if ∀e,(D e).1 ≠ (D e).2 then gramTraceMonomial v (pathLabels A D) else 0 :=
      product_offdiagGram_entries v (fun e : Fin n=>(A e.castSucc,A e.succ))
    simp_rw [hp,constraint_head_family]
    simp only [PathData,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [head80_sum_rotate_four]
    apply head80_sum_congr
    intro D
    apply head80_sum_congr
    intro q
    apply head80_sum_congr
    intro r
    apply head80_sum_congr
    intro h
    by_cases hD : ∀e : Fin n,(D e).1 ≠ (D e).2
    · by_cases hh : headValid τ q r h
      · simp [headAtom,pathValid,pathHead,pathPairs,pathFirstClose,pathSecondClose,
          pathHermite_factor,pathRows,hij,hD,hh]; ring
      · simp [headAtom,pathValid,pathHead,pathPairs,pathFirstClose,pathSecondClose,hh]
    · simp [pathValid,pathPairs,hD]

abbrev AtomIndex (τ : FramedShape) (p : ℝ[X]) (d m : ℕ) :=
  HeadIndex τ d m ⊕ (Σn : Fin (p.divX.natDegree+1),PathData τ n.val d m)

def AtomFactor (τ : FramedShape) (p : ℝ[X]) : AtomIndex τ p d m → Type
  | .inl h=>HeadFactor τ h
  | .inr x=>PathFactor τ x.2

instance atomFactorFintype (τ : FramedShape) (p : ℝ[X]) (x : AtomIndex τ p d m) :
    Fintype (AtomFactor τ p x) := by
  cases x <;> dsimp only [AtomFactor] <;> infer_instance

def atomDegree (τ : FramedShape) (p : ℝ[X]) :
    (x : AtomIndex τ p d m) → AtomFactor τ p x → ℕ
  | .inl h=>headDegree τ h
  | .inr x=>pathDegree τ x.2

def atomCoordinate (τ : FramedShape) (p : ℝ[X]) (i j : Fin d) :
    (x : AtomIndex τ p d m) → AtomFactor τ p x → Fin m×Fin d
  | .inl h=>headCoordinate τ i j h
  | .inr x=>pathCoordinate τ x.2 i j

def atomValid (τ : FramedShape) (p : ℝ[X]) (i j : Fin d) : AtomIndex τ p d m → Prop
  | .inl h=>headValid τ i j h
  | .inr x=>pathValid τ x.2 i j

noncomputable def atomCoefficient (τ : FramedShape) (p : ℝ[X]) : AtomIndex τ p d m → ℝ
  | .inl h=>p.coeff 0*headCoefficient τ h
  | .inr x=>p.divX.coeff x.1.val*headCoefficient τ (pathHead x.2)

noncomputable def atomHermite (τ : FramedShape) (p : ℝ[X]) (x : AtomIndex τ p d m)
    (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : AtomFactor τ p x,(sampleHermite d (atomDegree τ p x f)).eval
    (v (atomCoordinate τ p i j x f).1 (atomCoordinate τ p i j x f).2)

noncomputable def atom (τ : FramedShape) (p : ℝ[X]) (x : AtomIndex τ p d m)
    (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  if atomValid τ p i j x then atomCoefficient τ p x*atomHermite τ p x i j v else 0

/-- A complete finite numerical family for the IMPLEMENTED full-input
polynomial response, with the true constant mode and every coefficient
of p.divX exactly once. No path profile or selected subfamily is supplied. -/
theorem propagated_compensated_entry_eq_atom_family (τ : FramedShape)
    (p : ℝ[X]) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    aeval (offdiagLiftConstraint v) p (compensatedWrapCollision τ v) i j=
      ∑x : AtomIndex τ p d m,atom τ p x i j v := by
  rw [offdiagLiftConstraint_polynomial_split]
  have ht : offdiagLift v ((aeval (offdiagGram v) p.divX)*ᵥ
      constraintMap v (compensatedWrapCollision τ v)) i j=
      ∑n : Fin (p.divX.natDegree+1),p.divX.coeff n.val*
        offdiagLift v ((offdiagGram v)^n.val*ᵥ
          constraintMap v (compensatedWrapCollision τ v)) i j := by
    simp only [Polynomial.aeval_eq_sum_range,Matrix.sum_mulVec,Matrix.smul_mulVec,
      map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact (Fin.sum_univ_eq_sum_range (fun n : ℕ=>p.divX.coeff n*
      offdiagLift v ((offdiagGram v)^n*ᵥ
        constraintMap v (compensatedWrapCollision τ v)) i j)
      (p.divX.natDegree+1)).symm
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Fintype.sum_sum_type]
  rw [compensatedWrap_entry_eq_head_atoms,Finset.mul_sum,ht,Fintype.sum_sigma]
  congr 1
  · apply Finset.sum_congr rfl
    intro h _
    by_cases hv : headValid τ i j h <;>
      simp [atom,atomValid,atomCoefficient,atomHermite,AtomFactor,atomDegree,
        atomCoordinate,headAtom,headHermite,hv,mul_assoc]
  · apply Finset.sum_congr rfl
    intro n _
    rw [compensated_power_lift_eq_path_family,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hv : pathValid τ x i j <;>
      simp [atom,atomValid,atomCoefficient,atomHermite,AtomFactor,atomDegree,
        atomCoordinate,pathHermite,hv,mul_assoc]

private theorem literalHermite_isPolyFn {F : Type*} [Fintype F]
    (r : F → ℕ) (c : F → Fin m×Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      ∏f : F,(sampleHermite d (r f)).eval (v (c f).1 (c f).2)) := by
  apply IsPolyFn.prod
  intro f hf
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro k hk
  exact ((IsPolyFn.coord (c f).1 (c f).2).pow k).smul _

theorem atom_isPolyFn (τ : FramedShape) (p : ℝ[X]) (x : AtomIndex τ p d m)
    (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ=>atom τ p x i j v) := by
  unfold atom
  by_cases hv : atomValid τ p i j x
  · simp only [ite_eq_left hv]
    exact (literalHermite_isPolyFn (atomDegree τ p x) (atomCoordinate τ p i j x)).smul _
  · simpa only [ite_eq_right hv] using (IsPolyFn.const (d:=d) (m:=m) 0)

section Global
variable {I : Type*} [Fintype I]
abbrev FamilyIndex (τ : I → FramedShape) (p : I → ℝ[X]) (d m : ℕ) :=
  ∀b,AtomIndex (τ b) (p b) d m
abbrev FamilyFactor {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) := Σb : I,AtomFactor (τ b) (p b) (x b)

def familyDegree {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) : FamilyFactor x → ℕ :=
  fun f=>atomDegree (τ f.1) (p f.1) (x f.1) f.2

def familyCoordinate {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) (i j : I → Fin d) : FamilyFactor x → Fin m×Fin d :=
  fun f=>atomCoordinate (τ f.1) (p f.1) (i f.1) (j f.1) (x f.1) f.2

def familyValid {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) (i j : I → Fin d) : Prop :=
  ∀b,atomValid (τ b) (p b) (i b) (j b) (x b)

noncomputable def familyCoefficient {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) : ℝ := ∏b,atomCoefficient (τ b) (p b) (x b)

noncomputable def familyHermite {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) (i j : I → Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : FamilyFactor x,(sampleHermite d (familyDegree x f)).eval
    (v (familyCoordinate x i j f).1 (familyCoordinate x i j f).2)

/-- All original sources share one sample. There is ONE Sigma of the
actual retained Hermite colors and ONE global numerical pairing, allowing
arbitrary coincidences across branches, paths, roots and source copies. -/
theorem product_atoms_eq_global_hermite (τ : I → FramedShape) (p : I → ℝ[X])
    (i j : I → Fin d) (x : FamilyIndex τ p d m) (v : Fin m → Fin d → ℝ) :
    (∏b,atom (τ b) (p b) (x b) (i b) (j b) v)=
      if familyValid x i j then familyCoefficient x*familyHermite x i j v else 0 := by
  simp only [atom,Fintype.prod_ite_zero,Finset.prod_mul_distrib]
  by_cases hv : ∀b,atomValid (τ b) (p b) (i b) (j b) (x b)
  · simp [familyValid,hv,familyCoefficient,familyHermite,atomHermite,
      Fintype.prod_sigma,familyDegree,familyCoordinate]
  · simp [familyValid,hv]

/-- Literal Gaussian normalization, including missing sector slots and
all explicit 1/d and negative used-row coefficients. No absolute value,
shape-size estimate, independent expectation or family count is used. -/
theorem integral_product_atoms_eq_global_pairing (τ : I → FramedShape) (p : I → ℝ[X])
    (i j : I → Fin d) (x : FamilyIndex τ p d m) :
    (∫v : Fin m → Fin d → ℝ,(∏b,atom (τ b) (p b) (x b) (i b) (j b) v)
      ∂gaussianSample d m)=
      if familyValid x i j then
        familyCoefficient x*(Nat.card (GlobalNumericPairing
          (familyDegree x) (familyCoordinate x i j)) : ℝ)*
            (d : ℝ)⁻¹^((∑f : FamilyFactor x,familyDegree x f)/2)
      else 0 := by
  simp_rw [product_atoms_eq_global_hermite]
  by_cases hv : familyValid x i j
  · simp only [ite_eq_left hv]
    rw [integral_const_mul]
    have h := integral_numeric_hermite_product_global (familyDegree x) (familyCoordinate x i j)
    change (∫v : Fin m → Fin d → ℝ,familyHermite x i j v ∂gaussianSample d m)=_ at h
    rw [h]
    ring
  · simp [hv]

/-- Complete actual propagated compensated-head mixed moment. The outer
coefficient/source sum can specialize the displayed p_b to every literal
B_(L+2), B_(L+1), B_(L-r) with their original signs, but no normal family
has been identified or deleted by this finite expansion. -/
theorem integral_propagated_compensated_product_eq_complete_family
    (τ : I → FramedShape) (p : I → ℝ[X]) (i j : I → Fin d) :
    (∫v : Fin m → Fin d → ℝ,
      (∏b,aeval (offdiagLiftConstraint v) (p b) (compensatedWrapCollision (τ b) v)
        (i b) (j b)) ∂gaussianSample d m)=
      ∑x : FamilyIndex τ p d m,
        if familyValid x i j then
          familyCoefficient x*(Nat.card (GlobalNumericPairing
            (familyDegree x) (familyCoordinate x i j)) : ℝ)*
              (d : ℝ)⁻¹^((∑f : FamilyFactor x,familyDegree x f)/2)
        else 0 := by
  simp_rw [propagated_compensated_entry_eq_atom_family,Fintype.prod_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x hx
    exact integral_product_atoms_eq_global_pairing τ p i j x
  · intro x hx
    exact (IsPolyFn.prod Finset.univ
      (fun b _=>atom_isPolyFn (τ b) (p b) (x b) (i b) (j b))).integrable

end Global
end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath
