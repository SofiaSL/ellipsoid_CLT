import graph.vertical.root.pair.survival
import graph.vertical.root.pair.paired_cover_root_coverage
import graph.three
import graph.vertical.root.pair.exact_cut_mark_ledger

/-!
# Join jacket

This module collects the following parts, each in its own section:

- `deficit`: Literal sample-row loss for the root-pair sectors
- `join_jacket`: Actual row joining removes the global three-matching component term. The computed outer-copy classes cover the remaining original-slot join, so Euler has precisely one outer-copy term and no supplied 
-/

/-! ## `deficit` -/

section

/-! # Literal sample-row loss for the root-pair sectors

Every original source slot has an actual mate outside its copy. The retained
h2 supplies the same fact for the repeated root sample. Counting the original
numerical sample fibers loses one of the two formal root rows per copy.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open InitialWrapHermite

variable {B : Type*} {d m : ℕ}

abbrev PhysicalRow (τ : B→ FramedShape) := Σb : B,Fin ((τ b).squares+1)

abbrev OldRowSlots (τ : FramedShape) (q : Fin τ.squares) :=
  Σc : Fin (τ.interior+2),Fin (τ.edge q c)

def oldSlot (τ : B→ FramedShape) (k : B→ Fin 3) (b : B)
    (q : Fin (τ b).squares) (u : OldRowSlots (τ b) q) :
    GlobalSlots (productDegree τ k) := ⟨⟨b,Sum.inl (q,u.1)⟩,u.2⟩

def factorPhysicalRow (τ : B→ FramedShape) (x : ProductFactor τ) : PhysicalRow τ :=
  match x with
  | ⟨b,Sum.inl a⟩=>⟨b,a.1.succ⟩
  | ⟨b,Sum.inr _⟩=>⟨b,0⟩

def physicalRowLabel (τ : B→ FramedShape)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (x : PhysicalRow τ) : Fin m:=S x.1 x.2

@[simp] theorem factorPhysicalRow_copy (τ : B→ FramedShape) (x : ProductFactor τ) :
    (factorPhysicalRow τ x).1=x.1 := by
  rcases x with ⟨b,f⟩
  cases f <;> rfl

theorem physicalRowLabel_factor (τ : B→ FramedShape)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d) (x : ProductFactor τ) :
    physicalRowLabel τ S (factorPhysicalRow τ x)=(productCoordinate τ S C i j x).1 := by
  rcases x with ⟨b,f⟩
  cases f with
  | inl a=>rfl
  | inr u=>fin_cases u <;> rfl

/-- Source injectivity forces every original source-slot mate into another copy. -/
theorem old_slot_mate_external (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (b : B) (q : Fin (τ b).squares) (u : OldRowSlots (τ b) q) :
    (W.val.val (oldSlot τ k b q u)).1.1≠b := by
  intro hcopy
  have hc:=W.property (oldSlot τ k b q u)
  have hcolor:=W.val.property.2 (oldSlot τ k b q u)
  rcases hm : W.val.val (oldSlot τ k b q u) with ⟨⟨b',f⟩,z⟩
  rw [hm] at hcopy hc hcolor
  change b'=b at hcopy
  subst b'
  cases f with
  | inl a=>
    rcases a with ⟨q',c'⟩
    have hs:=congrArg Prod.fst hc
    change (S b) q'.succ=(S b) q.succ at hs
    have hq : q'=q := by
      apply Fin.ext
      have h:=congrArg Fin.val ((S b).injective hs)
      change q'.val+1=q.val+1 at h
      omega
    subst q'
    have hc':=congrArg Prod.snd hc
    change (C b) c'.succ.succ=(C b) u.1.succ.succ at hc'
    have hcol : c'=u.1 := by
      apply Fin.ext
      have h:=congrArg Fin.val ((C b).injective hc')
      change c'.val+1+1=u.1.val+1+1 at h
      omega
    subst c'
    exact hcolor rfl
  | inr v=>
    have hs:=congrArg Prod.fst hc
    have hr : (extraCoordinate (τ b) (S b) (C b) (i b) (j b) v).1=(S b) 0 := by
      fin_cases v <;> rfl
    change (extraCoordinate (τ b) (S b) (C b) (i b) (j b) v).1=(S b) q.succ at hs
    rw [hr] at hs
    have h:=congrArg Fin.val ((S b).injective hs)
    change 0=q.val+1 at h
    omega

/-- Each literal physical row has the same numerical sample in another copy. -/
theorem physical_row_has_external_sample (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (hrows : ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hij : ∀b,i b≠j b) (x : PhysicalRow τ) :
    ∃z : PhysicalRow τ,physicalRowLabel τ S z=physicalRowLabel τ S x ∧ z.1≠x.1 := by
  rcases x with ⟨b,q⟩
  refine Fin.cases ?_ (fun q=>?_) q
  · obtain ⟨z,hz,hcopy⟩:=root_pair_sample_occurs_externally τ k S C i j W b (hij b)
    refine ⟨factorPhysicalRow τ z.1,(physicalRowLabel_factor τ S C i j z.1).trans hz,?_⟩
    simpa only [factorPhysicalRow_copy] using hcopy
  · have hslots : 0< Fintype.card (OldRowSlots (τ b) q) := by
      simpa only [OldRowSlots,Fintype.card_sigma,Fintype.card_fin] using hrows b q
    obtain ⟨u⟩:=Fintype.card_pos_iff.mp hslots
    refine ⟨factorPhysicalRow τ (W.val.val (oldSlot τ k b q u)).1,?_,?_⟩
    · exact (physicalRowLabel_factor τ S C i j _).trans
        (congrArg Prod.fst (W.property (oldSlot τ k b q u)))
    · simpa only [factorPhysicalRow_copy] using old_slot_mate_external τ k S C i j W b q u

abbrev PhysicalSampleFiber [Fintype B] (τ : B→ FramedShape)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (y : Fin m) :=
  {x : PhysicalRow τ // physicalRowLabel τ S x=y}

noncomputable def usedPhysicalSamples [Fintype B] (τ : B→ FramedShape)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) : Finset (Fin m):=
  Finset.univ.filter (fun y=>0< Fintype.card (PhysicalSampleFiber τ S y))

private theorem physicalSampleFiber_two_le [Fintype B] (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (hrows : ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hij : ∀b,i b≠j b) (y : Fin m) (hy : 0< Fintype.card (PhysicalSampleFiber τ S y)) :
    2≤ Fintype.card (PhysicalSampleFiber τ S y) := by
  obtain ⟨x⟩:=Fintype.card_pos_iff.mp hy
  obtain ⟨z,hz,hcopy⟩:=physical_row_has_external_sample τ k S C i j W hrows hij x.val
  let z' : PhysicalSampleFiber τ S y:=⟨z,hz.trans x.property⟩
  have hxz : x≠z' := by
    intro h
    exact hcopy (congrArg (fun t : PhysicalSampleFiber τ S y=>t.val.1) h).symm
  have h:=Finset.one_lt_card.mpr ⟨x,Finset.mem_univ _,z',Finset.mem_univ _,hxz⟩
  simp only [Finset.card_univ] at h
  omega

/-- A real Wick witness has at least two physical rows per used numerical sample. -/
theorem twice_usedPhysicalSamples_le [Fintype B] (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (hrows : ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hij : ∀b,i b≠j b) :
    2*(usedPhysicalSamples τ S).card≤∑b : B,((τ b).squares+1) := by
  have hfiber (y : Fin m) :
      (if 0< Fintype.card (PhysicalSampleFiber τ S y) then 2 else 0)≤
        Fintype.card (PhysicalSampleFiber τ S y) := by
    by_cases hy : 0< Fintype.card (PhysicalSampleFiber τ S y)
    · simp only [hy,ite_true]
      exact physicalSampleFiber_two_le τ k S C i j W hrows hij y hy
    · simp only [hy,ite_false]
      omega
  have hsum:=Finset.sum_le_sum (fun y (_ : y∈(Finset.univ : Finset (Fin m)))=>hfiber y)
  have hn : (∑y : Fin m,Fintype.card (PhysicalSampleFiber τ S y))=Fintype.card (PhysicalRow τ) := by
    simpa only [Fintype.card_sigma,PhysicalSampleFiber] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv (physicalRowLabel τ S))
  have hu : (∑y : Fin m,if 0< Fintype.card (PhysicalSampleFiber τ S y) then 2 else 0)=
      2*(usedPhysicalSamples τ S).card := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    simp only [Nat.cast_id]
    conv_rhs=>rw [Nat.mul_comm]
    congr 1
  rw [hn,hu] at hsum
  simpa only [PhysicalRow,Fintype.card_sigma,Fintype.card_fin] using hsum

/-- Relative to the two formal root rows in the Gaussian normalization,
one row is lost per original copy. No circle-count estimate is assumed. -/
theorem root_pair_sample_class_deficit [Fintype B] (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (hrows : ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hij : ∀b,i b≠j b) :
    2*(usedPhysicalSamples τ S).card+Fintype.card B≤∑b : B,((τ b).squares+2) := by
  have h:=twice_usedPhysicalSamples_le τ k S C i j W hrows hij
  have hs : (∑b : B,((τ b).squares+2))=(∑b : B,((τ b).squares+1))+Fintype.card B := by
    calc
      _=∑b : B,(((τ b).squares+1)+1):=by rfl
      _=_:=by rw [Finset.sum_add_distrib];simp
  omega

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `join_jacket` -/

section

/-! Actual row joining removes the global three-matching component term.
The computed outer-copy classes cover the remaining original-slot join,
so Euler has precisely one outer-copy term and no supplied genus bound. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges ThreeMatching OuterTransfer
variable {B : Type} [Fintype B]

 theorem actual_row_join_jacket (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (T : ThreeMatching.Matching (GlobalSlots (productDegree τ k l)))
    (hT : ∀z,factorRow τ l (T.val z).1=factorRow τ l z.1) :
    2*generatedRowCount τ k l P+Nat.card (Quotient (pretraceCircleSetoid τ k l P))+
      Nat.card (Quotient (pairSetoid (physicalCircleMatching τ k l hshape) T))≤
        2*generatedClassEdgeCount τ l+Fintype.card B+
          Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) T))+
            Nat.card (Quotient (outerCopySetoid (actualOuterMatching τ k l hshape P))):=by
  have he:=row_join_euler (rawSlotMatching τ k l P) (physicalCircleMatching τ k l hshape) T
    (Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1))
  have hr:=actual_row_join_card τ k l hshape P T hT
  have hg:=actual_full_join_classes_le_outerCopies τ k l hshape P T
  have hc:=actual_circle_jacket_copy_identity τ k l hshape P
  have hs:=originalSlot_card_add_ghosts τ k l hshape
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
