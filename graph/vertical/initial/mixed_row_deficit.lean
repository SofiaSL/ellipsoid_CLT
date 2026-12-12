import graph.vertical.initial.row.deficit

/-! # Actual numerical sample-row deficit for mixed initial sectors

The row occurrences retain each original source square and a separate new
root. Every used sample occurs at least twice. Repeated-root copies supply
an additional charge, established using their actual external Wick mates.
No weighted circle deficit or norm estimate is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapSurvival
open InitialWrapHermite HorizontalSpaceSupport

variable {B : Type*} {d m : ℕ}

/-- Only sector0 copies carry the repeated-sample charge. -/
abbrev RepeatedCopy (k : B → Fin 5) := {b : B // k b=0}

abbrev RepeatedRootFiber [Fintype B] (k : B → Fin 5) (a : B → Fin m)
    (y : Fin m) := {b : RepeatedCopy k // a b.val=y}

/-- Every fresh marked sector has a positive root factor with an actual
mate in another copy. The original Hermite colors remain distinct. -/
theorem fresh_marked_external_root_factor (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (hk : k b ≠ 0) (hij : i b ≠ j b)
    (hmarked : Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b)) :
    ∃ u : Fin 4,ExternalRootFactor τ k a s c i j W b u := by
  by_cases hfour : k b=4
  · obtain ⟨u,v,_,hu,_⟩ := otherFresh_two_external_root_factors
      τ k a s c i j W b hfour hij hmarked
    exact ⟨u,hu⟩
  · have hfresh : a b ∉ Set.range (s b) := by
      have hm : a b ∉ Set.range (s b) ∧
          FreshBoundaryPairContractions.boundaryPairMatch (τ b) (c b) (i b) (j b) := by
        simpa only [Marked,hk,ite_false,hfour] using hmarked
      exact hm.1
    have hhigher : k b=1 ∨ k b=2 ∨ k b=3 := by
      have hzero : (k b).val ≠ 0 := fun h => hk (Fin.ext h)
      have hfour' : (k b).val ≠ 4 := fun h => hfour (Fin.ext h)
      have hlt : (k b).val < 5 := (k b).isLt
      have hv : (k b).val=1 ∨ (k b).val=2 ∨ (k b).val=3 := by omega
      exact hv.elim (fun h => Or.inl (Fin.ext h))
        (fun h => h.elim (fun h => Or.inr (Or.inl (Fin.ext h)))
          (fun h => Or.inr (Or.inr (Fin.ext h))))
    obtain ⟨u,hu⟩ : ∃ u : Fin 4,0 < extraDegree (k b) u := by
      rcases hhigher with h | h | h
      · exact ⟨0,by simp [extraDegree,h]⟩
      · exact ⟨0,by simp [extraDegree,h]⟩
      · exact ⟨1,by simp [extraDegree,h]⟩
    exact ⟨u,⟨⟨0,hu⟩,higher_fresh_root_mates_external
      τ k a s c i j W b hhigher hfresh hij u hu ⟨0,hu⟩⟩⟩

/-- A true surviving mixed-sector pairing has no singleton numeric
sample class, even though root and source labels need not be injective
when combined in one copy. -/
theorem mixed_row_has_other_same_sample (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hij : ∀ b,i b ≠ j b)
    (hmarked : ∀ b,Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b))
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
    by_cases hk : k b=0
    · have hrepeat : a b ∈ Set.range (s b) := by
        simpa only [Marked,hk,ite_true] using hmarked b
      obtain ⟨q,hq⟩ := hrepeat
      exact ⟨Sum.inl ⟨b,q⟩,hq,by simp⟩
    · obtain ⟨u,r,hcopy⟩ := fresh_marked_external_root_factor
        τ k a s c i j W b hk (hij b) (hmarked b)
      refine ⟨factorRow τ (W.val.val (rootSlot τ k b u r)).1,?_,?_⟩
      · calc
          sampleRowLabel τ a s (factorRow τ (W.val.val (rootSlot τ k b u r)).1) =
              (copyCoordinate τ a s c i j (W.val.val (rootSlot τ k b u r)).1).1 :=
            sampleRowLabel_factorRow τ a s c i j _
          _ = (copyCoordinate τ a s c i j (rootSlot τ k b u r).1).1 :=
            congrArg Prod.fst (W.property (rootSlot τ k b u r))
          _ = a b := extraCoordinate_fst (τ b) (a b) (c b) (i b) (j b) u
      · intro he
        apply hcopy
        have hh := congrArg (rowCopy τ) he
        rw [factorRow_copy] at hh
        exact hh

private theorem mixed_rowFiber_two_le [Fintype B] (τ : B → FramedShape)
    (k : B → Fin 5) (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hij : ∀ b,i b ≠ j b)
    (hmarked : ∀ b,Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b))
    (y : Fin m) (hy : 0 < Fintype.card (RowFiber τ a s y)) :
    2 ≤ Fintype.card (RowFiber τ a s y) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hy
  obtain ⟨z,hz,hne⟩ := mixed_row_has_other_same_sample
    τ k a s c i j W hshape hij hmarked x.val
  let z' : RowFiber τ a s y := ⟨z,hz.trans x.property⟩
  have hn : x ≠ z' := fun h => hne (congrArg Subtype.val h).symm
  have h := Finset.one_lt_card.mpr ⟨x,Finset.mem_univ _,z',Finset.mem_univ _,hn⟩
  simp only [Finset.card_univ] at h
  omega

private theorem mixed_repeated_rowFiber_three_le [Fintype B] (τ : B → FramedShape)
    (k : B → Fin 5) (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : B) (hk : k b=0)
    (hrepeat : a b ∈ Set.range (s b)) :
    3 ≤ Fintype.card (RowFiber τ a s (a b)) := by
  obtain ⟨q,hq⟩ := hrepeat
  obtain ⟨z,hz,hcopy⟩ := repeated_root_has_external_sample_slot
    τ k a s c i j W b hk (hshape b) ⟨q,hq⟩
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

private theorem twice_repeatedRootFiber_le_rowFiber [Fintype B] (τ : B → FramedShape)
    (k : B → Fin 5) (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (hmarked : ∀ b,k b=0 → a b ∈ Set.range (s b)) (y : Fin m) :
    2*Fintype.card (RepeatedRootFiber k a y) ≤ Fintype.card (RowFiber τ a s y) := by
  classical
  let hrepeat (b : RepeatedCopy k) : a b.val ∈ Set.range (s b.val) :=
    hmarked b.val b.property
  let f : RepeatedRootFiber k a y × Fin 2 → RowFiber τ a s y := fun x =>
    if x.2=0 then ⟨Sum.inr x.1.val.val,x.1.property⟩ else
      ⟨Sum.inl ⟨x.1.val.val,(hrepeat x.1.val).choose⟩,
        (hrepeat x.1.val).choose_spec.trans x.1.property⟩
  have hf : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨z,v⟩ h
    have hxz : x=z := by
      apply Subtype.ext
      apply Subtype.ext
      have he := congrArg (fun z : RowFiber τ a s y => rowCopy τ z.val) h
      dsimp only [f] at he
      split_ifs at he <;> simpa only [rowCopy,Sum.elim_inl,Sum.elim_inr,id_eq] using he
    subst z
    have huv : u=v := by
      fin_cases u <;> fin_cases v
      · rfl
      · have hh := congrArg Subtype.val h
        change (Sum.inr x.val.val : RowOccurrence τ)=
          Sum.inl ⟨x.val.val,(hrepeat x.val).choose⟩ at hh
        cases hh
      · have hh := congrArg Subtype.val h
        change (Sum.inl ⟨x.val.val,(hrepeat x.val).choose⟩ : RowOccurrence τ)=
          Sum.inr x.val.val at hh
        cases hh
      · rfl
    exact Prod.ext rfl huv
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using
    Fintype.card_le_of_injective f hf

/-- The actual numeric sample classes in an arbitrary mixture of the five
initial positive sectors lose one extra row per repeated-root copy. -/
theorem mixed_sample_class_deficit [Fintype B] (τ : B → FramedShape)
    (k : B → Fin 5) (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hij : ∀ b,i b ≠ j b)
    (hmarked : ∀ b,Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b)) :
    2*(usedSampleRows τ a s).card+Fintype.card (RepeatedCopy k) ≤
      Fintype.card (RowOccurrence τ) := by
  classical
  have hrepeat (b : B) (hk : k b=0) : a b ∈ Set.range (s b) := by
    simpa only [Marked,hk,ite_true] using hmarked b
  have hpair (y : Fin m) := twice_repeatedRootFiber_le_rowFiber τ k a s hrepeat y
  have hfiber (y : Fin m) :
      Fintype.card (RepeatedRootFiber k a y)+
        (if 0 < Fintype.card (RowFiber τ a s y) then 2 else 0) ≤
          Fintype.card (RowFiber τ a s y) := by
    have hpr := hpair y
    by_cases hy : 0 < Fintype.card (RowFiber τ a s y)
    · have hn := mixed_rowFiber_two_le τ k a s c i j W hshape hij hmarked y hy
      by_cases hr : 0 < Fintype.card (RepeatedRootFiber k a y)
      · obtain ⟨b⟩ := Fintype.card_pos_iff.mp hr
        have hthree := mixed_repeated_rowFiber_three_le τ k a s c i j W
          hshape b.val.val b.val.property (hrepeat b.val.val b.val.property)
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
  have hr : (∑ y : Fin m,Fintype.card (RepeatedRootFiber k a y))=
      Fintype.card (RepeatedCopy k) := by
    simpa only [Fintype.card_sigma,RepeatedRootFiber] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv (fun b : RepeatedCopy k => a b.val))
  have hu : (∑ y : Fin m,if 0 < Fintype.card (RowFiber τ a s y) then 2 else 0)=
      2*(usedSampleRows τ a s).card := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    simp only [Nat.cast_id]
    conv_rhs => rw [Nat.mul_comm]
    congr 1
  rw [Finset.sum_add_distrib,hn,hr,hu] at hsum
  omega

end EllipsoidFitting.Graph.InitialWrapSurvival
