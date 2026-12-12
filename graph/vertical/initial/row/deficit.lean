import graph.vertical.initial.repeated_survival

/-! # An actual numerical sample-row deficit in the pure repeated sector

Rows are the original old source squares and the separate new root of each
copy. The Wick pairing, source injectivity, and repeated-root marker give
the class-count inequality; no assumed graph deficit is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapSurvival
open InitialWrapHermite HorizontalSpaceSupport

variable {B : Type*} {d m : ℕ}

abbrev RowOccurrence (τ : B → FramedShape) := (Σ b : B,Fin (τ b).squares) ⊕ B

def rowCopy (τ : B → FramedShape) : RowOccurrence τ → B :=
  Sum.elim Sigma.fst id

def sampleRowLabel (τ : B → FramedShape) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m) : RowOccurrence τ → Fin m :=
  Sum.elim (fun x => s x.1 x.2) a

def factorRow (τ : B → FramedShape) : CopyFactor τ → RowOccurrence τ :=
  fun x => match x.2 with
  | Sum.inl y => Sum.inl ⟨x.1,y.1⟩
  | Sum.inr _ => Sum.inr x.1

@[simp] theorem factorRow_copy (τ : B → FramedShape) (x : CopyFactor τ) :
    rowCopy τ (factorRow τ x)=x.1 := by
  rcases x with ⟨b,x⟩
  cases x <;> rfl

theorem sampleRowLabel_factorRow (τ : B → FramedShape) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (x : CopyFactor τ) :
    sampleRowLabel τ a s (factorRow τ x)=(copyCoordinate τ a s c i j x).1 := by
  rcases x with ⟨b,x⟩
  cases x with
  | inl x => rfl
  | inr u => fin_cases u <;> rfl

theorem old_slot_mate_row_ne (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    factorRow τ (W.val.val (sourceRowSlot τ k b q x)).1 ≠ Sum.inl ⟨b,q⟩ := by
  intro he
  have hcopy : (W.val.val (sourceRowSlot τ k b q x)).1.1=b := by
    have hh := congrArg (rowCopy τ) he
    rw [factorRow_copy] at hh
    exact hh
  obtain ⟨z,hz⟩ := source_row_mate_is_root_of_same_copy τ k a s c i j W b q x hcopy
  rw [hz] at he
  change (Sum.inr b : RowOccurrence τ)=Sum.inl ⟨b,q⟩ at he
  cases he

theorem sourceRowSlots_card (τ : FramedShape) (hτ : ProperHorizontalShape τ)
    (q : Fin τ.squares) : Fintype.card (VerticalRootPairGramWick.SourceRowSlots τ q)=4 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact degreeFourRows_of_horizontalShape hτ q q.isLt

abbrev RowFiber [Fintype B] (τ : B → FramedShape) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m) (y : Fin m) :=
  {x : RowOccurrence τ // sampleRowLabel τ a s x=y}

abbrev RootFiber [Fintype B] (a : B → Fin m) (y : Fin m) := {b : B // a b=y}

noncomputable def usedSampleRows [Fintype B] (τ : B → FramedShape)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun y => 0 < Fintype.card (RowFiber τ a s y))

/-- A source square cannot be the only occurrence of its numerical sample.
A repeated root already comes with a different same-copy old occurrence. -/
theorem row_has_other_same_sample (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hrepeat : ∀ b,a b ∈ Set.range (s b))
    (x : RowOccurrence τ) : ∃ z : RowOccurrence τ,
      sampleRowLabel τ a s z=sampleRowLabel τ a s x ∧ z ≠ x := by
  cases x with
  | inl x =>
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp
      (show 0 < Fintype.card (VerticalRootPairGramWick.SourceRowSlots (τ x.1) x.2) by
        rw [sourceRowSlots_card _ (hshape _)]; decide)
    refine ⟨factorRow τ (W.val.val (sourceRowSlot τ k x.1 x.2 u)).1,?_,
      old_slot_mate_row_ne τ k a s c i j W x.1 x.2 u⟩
    exact (sampleRowLabel_factorRow τ a s c i j _).trans
      (congrArg Prod.fst (W.property (sourceRowSlot τ k x.1 x.2 u)))
  | inr b =>
    obtain ⟨q,hq⟩ := hrepeat b
    exact ⟨Sum.inl ⟨b,q⟩,hq,by simp⟩

private theorem rowFiber_two_le [Fintype B] (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hrepeat : ∀ b,a b ∈ Set.range (s b))
    (y : Fin m) (hy : 0 < Fintype.card (RowFiber τ a s y)) :
    2 ≤ Fintype.card (RowFiber τ a s y) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hy
  obtain ⟨z,hz,hne⟩ := row_has_other_same_sample τ k a s c i j W hshape hrepeat x.val
  let z' : RowFiber τ a s y := ⟨z,hz.trans x.property⟩
  have hn : x ≠ z' := fun h => hne (congrArg Subtype.val h).symm
  have h := Finset.one_lt_card.mpr ⟨x,Finset.mem_univ _,z',Finset.mem_univ _,hn⟩
  simp only [Finset.card_univ] at h
  omega

private theorem repeated_rowFiber_three_le [Fintype B] (τ : B → FramedShape)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ (fun _ => 0)) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hrepeat : ∀ b,a b ∈ Set.range (s b))
    (b : B) : 3 ≤ Fintype.card (RowFiber τ a s (a b)) := by
  obtain ⟨q,hq⟩ := hrepeat b
  obtain ⟨z,hz,hcopy⟩ := repeated_root_has_external_sample_slot τ (fun _ => 0)
    a s c i j W b rfl (hshape b) (hrepeat b)
  let u : RowFiber τ a s (a b) := ⟨Sum.inr b,rfl⟩
  let v : RowFiber τ a s (a b) := ⟨Sum.inl ⟨b,q⟩,hq⟩
  let w : RowFiber τ a s (a b) :=
    ⟨factorRow τ z.1,(sampleRowLabel_factorRow τ a s c i j z.1).trans hz⟩
  have huv : u ≠ v := by intro h; cases congrArg Subtype.val h
  have huw : u ≠ w := by
    intro h
    apply hcopy
    have he := congrArg (rowCopy τ) (congrArg Subtype.val h)
    rw [factorRow_copy] at he
    exact he.symm
  have hvw : v ≠ w := by
    intro h
    apply hcopy
    have he := congrArg (rowCopy τ) (congrArg Subtype.val h)
    rw [factorRow_copy] at he
    exact he.symm
  have hh := Finset.two_lt_card_iff.mpr
    ⟨u,v,w,Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _,huv,huw,hvw⟩
  simp only [Finset.card_univ] at hh
  omega

/-- Every marked root has a distinct old occurrence in its own copy. -/
private theorem twice_rootFiber_le_rowFiber [Fintype B] (τ : B → FramedShape)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (hrepeat : ∀ b,a b ∈ Set.range (s b)) (y : Fin m) :
    2*Fintype.card (RootFiber a y) ≤ Fintype.card (RowFiber τ a s y) := by
  classical
  let f : RootFiber a y × Fin 2 → RowFiber τ a s y := fun x =>
    if x.2=0 then ⟨Sum.inr x.1.val,x.1.property⟩ else
      ⟨Sum.inl ⟨x.1.val,(hrepeat x.1.val).choose⟩,
        (hrepeat x.1.val).choose_spec.trans x.1.property⟩
  have hf : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨z,v⟩ h
    have hxz : x=z := by
      apply Subtype.ext
      have he := congrArg (fun z : RowFiber τ a s y => rowCopy τ z.val) h
      dsimp only [f] at he
      split_ifs at he <;> simpa only [rowCopy,Sum.elim_inl,Sum.elim_inr,id_eq] using he
    subst z
    have huv : u=v := by
      fin_cases u <;> fin_cases v
      · rfl
      · have hh := congrArg Subtype.val h
        change (Sum.inr x.val : RowOccurrence τ)=
          Sum.inl ⟨x.val,(hrepeat x.val).choose⟩ at hh
        cases hh
      · have hh := congrArg Subtype.val h
        change (Sum.inl ⟨x.val,(hrepeat x.val).choose⟩ : RowOccurrence τ)=
          Sum.inr x.val at hh
        cases hh
      · rfl
    exact Prod.ext rfl huv
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using
    Fintype.card_le_of_injective f hf

/-- The actual numeric sample-class count loses one old/new row pair per
repeated initial copy. This is a genuine finite row deficit, not a premise
about an overlap-pattern deficit. -/
theorem pure_repeated_sample_class_deficit [Fintype B] (τ : B → FramedShape)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ (fun _ => 0)) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hrepeat : ∀ b,a b ∈ Set.range (s b)) :
    2*(usedSampleRows τ a s).card+Fintype.card B ≤ Fintype.card (RowOccurrence τ) := by
  classical
  have hpair (y : Fin m) := twice_rootFiber_le_rowFiber τ a s hrepeat y
  have hfiber (y : Fin m) :
      Fintype.card (RootFiber a y)+(if 0 < Fintype.card (RowFiber τ a s y) then 2 else 0) ≤
        Fintype.card (RowFiber τ a s y) := by
    have hpr := hpair y
    by_cases hy : 0 < Fintype.card (RowFiber τ a s y)
    · have hn := rowFiber_two_le τ (fun _ => 0) a s c i j W hshape hrepeat y hy
      by_cases hr : 0 < Fintype.card (RootFiber a y)
      · obtain ⟨b⟩ := Fintype.card_pos_iff.mp hr
        have hthree := repeated_rowFiber_three_le τ a s c i j W hshape hrepeat b.val
        rw [b.property] at hthree
        simp only [hy,ite_true]
        omega
      · simp only [hy,ite_true]
        omega
    · simp only [hy,ite_false]
      omega
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset (Fin m))) => hfiber y)
  have hn : (∑ y : Fin m,Fintype.card (RowFiber τ a s y))=Fintype.card (RowOccurrence τ) := by
    simpa only [Fintype.card_sigma,RowFiber] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv (sampleRowLabel τ a s))
  have hr : (∑ y : Fin m,Fintype.card (RootFiber a y))=Fintype.card B := by
    simpa only [Fintype.card_sigma,RootFiber] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv a)
  have hu : (∑ y : Fin m,if 0 < Fintype.card (RowFiber τ a s y) then 2 else 0)=
      2*(usedSampleRows τ a s).card := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    simp only [Nat.cast_id]
    conv_rhs => rw [Nat.mul_comm]
    congr 1
  rw [Finset.sum_add_distrib,hn,hr,hu] at hsum
  omega

/-- Equivalently the number of used numerical samples is paid entirely by
the old source rows, although every copy also contains a new four-slot root. -/
theorem pure_repeated_sample_class_le_old_rows [Fintype B] (τ : B → FramedShape)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ (fun _ => 0)) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hrepeat : ∀ b,a b ∈ Set.range (s b)) :
    2*(usedSampleRows τ a s).card ≤ ∑ b : B,(τ b).squares := by
  have h := pure_repeated_sample_class_deficit τ a s c i j W hshape hrepeat
  simp only [RowOccurrence,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at h
  omega

end EllipsoidFitting.Graph.InitialWrapSurvival
