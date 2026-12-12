import graph.offdiag.gram.cyclic.permutation_uniqueness
import graph.offdiag.gram.active_sample_support

/-! INERT72, uncompiled. Literal two-closed-copy rotate/concatenate chart.
The only seam hypothesis is equality of the TWO ACTUAL source rows; the
original escaping Wick mate derives this equality on its sample quotient.
No independent numerical labels, generated-minimality claim, or dimension
charge is inserted here. Both positive trace lengths are written n₀+1,n₁+1;
an actual cross-copy slot witnesses positivity before this leaf is applied. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

abbrev GramTwoCycleEdge (n₀ n₁ : ℕ) := Fin (n₀+1) ⊕ Fin (n₁+1)
abbrev GramTwoCycleFactor (n₀ n₁ : ℕ) := GramTwoCycleEdge n₀ n₁ × Fin 4
abbrev GramTwoCycleCircle (n₀ n₁ : ℕ) := GramTwoCycleEdge n₀ n₁ × Fin 2

def gramTwoCycleNext {n₀ n₁ : ℕ} : GramTwoCycleEdge n₀ n₁→ GramTwoCycleEdge n₀ n₁
  | .inl i=>.inl (nextIndex i)
  | .inr i=>.inr (nextIndex i)

def gramTwoCycleSample {n₀ n₁ : ℕ} (x : GramTwoCycleFactor n₀ n₁) :
    GramTwoCycleEdge n₀ n₁ :=
  if x.2.val < 2 then x.1 else gramTwoCycleNext x.1

def gramTwoCycleCoordinate {n₀ n₁ : ℕ} (x : GramTwoCycleFactor n₀ n₁) :
    GramTwoCycleCircle n₀ n₁ :=
  (x.1,if x.2.val=0 ∨ x.2.val=2 then 0 else 1)

def gramTwoCycleEdgeJoin {n₀ n₁ : ℕ} (a : Fin (n₀+1)) (b : Fin (n₁+1)) :
    Fin ((n₀+1)+(n₁+1))≃GramTwoCycleEdge n₀ n₁ :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (finCycle a) (finCycle b))

@[simp] theorem gramTwoCycleEdgeJoin_left {n₀ n₁ : ℕ}
    (a : Fin (n₀+1)) (b : Fin (n₁+1)) (i : Fin (n₀+1)) :
    gramTwoCycleEdgeJoin a b (Fin.castAdd (n₁+1) i)=.inl (finCycle a i) := by
  simp only [gramTwoCycleEdgeJoin,Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_apply,Sum.map_inl]

@[simp] theorem gramTwoCycleEdgeJoin_right {n₀ n₁ : ℕ}
    (a : Fin (n₀+1)) (b : Fin (n₁+1)) (i : Fin (n₁+1)) :
    gramTwoCycleEdgeJoin a b (Fin.natAdd (n₀+1) i)=.inr (finCycle b i) := by
  simp only [gramTwoCycleEdgeJoin,Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inr]

private theorem gramTwoNext_left_nonlast (n₀ n₁ : ℕ) (i : Fin n₀) :
    nextIndex (Fin.castAdd (n₁+1) i.castSucc)=Fin.castAdd (n₁+1) i.succ := by
  apply Fin.ext
  simp only [nextIndex,Fin.val_mk,Fin.val_castAdd,Fin.val_castSucc,Fin.val_succ]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem gramTwoNext_left_last (n₀ n₁ : ℕ) :
    nextIndex (Fin.castAdd (n₁+1) (Fin.last n₀))=
      Fin.natAdd (n₀+1) (0 : Fin (n₁+1)) := by
  apply Fin.ext
  simp only [nextIndex,Fin.val_mk,Fin.val_castAdd,Fin.val_last,Fin.val_natAdd,Fin.val_zero]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem gramTwoNext_right_nonlast (n₀ n₁ : ℕ) (i : Fin n₁) :
    nextIndex (Fin.natAdd (n₀+1) i.castSucc)=Fin.natAdd (n₀+1) i.succ := by
  apply Fin.ext
  simp only [nextIndex,Fin.val_mk,Fin.val_natAdd,Fin.val_castSucc,Fin.val_succ]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem gramTwoNext_right_last (n₀ n₁ : ℕ) :
    nextIndex (Fin.natAdd (n₀+1) (Fin.last n₁))=
      Fin.castAdd (n₁+1) (0 : Fin (n₀+1)) := by
  apply Fin.ext
  simp only [nextIndex,Fin.val_mk,Fin.val_natAdd,Fin.val_last,Fin.val_castAdd,Fin.val_zero]
  have he : n₀+1+n₁+1=(n₀+1)+(n₁+1) := by omega
  rw [he,Nat.mod_self]

/-- Successor commutes after the two ORIGINAL roots are identified. It is
not asserted to commute in the disjoint physical row carrier itself. -/
theorem gramTwoCycleEdgeJoin_next_label {n₀ n₁ : ℕ} {Y : Type*}
    (a : Fin (n₀+1)) (b : Fin (n₁+1)) (s : GramTwoCycleEdge n₀ n₁→ Y)
    (hab : s (.inl a)=s (.inr b)) (i : Fin ((n₀+1)+(n₁+1))) :
    s (gramTwoCycleEdgeJoin a b (nextIndex i))=
      s (gramTwoCycleNext (gramTwoCycleEdgeJoin a b i)) := by
  refine Fin.addCases (fun q=>?_) (fun q=>?_) i
  · refine Fin.lastCases ?_ (fun q=>?_) q
    · rw [gramTwoNext_left_last,gramTwoCycleEdgeJoin_right,gramTwoCycleEdgeJoin_left]
      change s (.inr (finCycle b 0))=s (.inl (nextIndex (finCycle a (Fin.last n₀))))
      rw [←finCycle_nextIndex,nextIndex_last]
      simpa only [finCycle_apply,zero_add] using hab.symm
    · rw [gramTwoNext_left_nonlast,gramTwoCycleEdgeJoin_left,gramTwoCycleEdgeJoin_left]
      change s (.inl (finCycle a q.succ))=s (.inl (nextIndex (finCycle a q.castSucc)))
      rw [←finCycle_nextIndex,nextIndex_castSucc]
  · refine Fin.lastCases ?_ (fun q=>?_) q
    · rw [gramTwoNext_right_last,gramTwoCycleEdgeJoin_left,gramTwoCycleEdgeJoin_right]
      change s (.inl (finCycle a 0))=s (.inr (nextIndex (finCycle b (Fin.last n₁))))
      rw [←finCycle_nextIndex,nextIndex_last]
      simpa only [finCycle_apply,zero_add] using hab
    · rw [gramTwoNext_right_nonlast,gramTwoCycleEdgeJoin_right,gramTwoCycleEdgeJoin_right]
      change s (.inr (finCycle b q.succ))=s (.inr (nextIndex (finCycle b q.castSucc)))
      rw [←finCycle_nextIndex,nextIndex_castSucc]

def gramTwoCycleFactorJoin {n₀ n₁ : ℕ} (a : Fin (n₀+1)) (b : Fin (n₁+1)) :
    GramTraceFactor ((n₀+1)+(n₁+1))≃GramTwoCycleFactor n₀ n₁ :=
  Equiv.prodCongr (gramTwoCycleEdgeJoin a b) (Equiv.refl _)

def gramTwoCycleCircleJoin {n₀ n₁ : ℕ} (a : Fin (n₀+1)) (b : Fin (n₁+1)) :
    GramCoordinateOccurrence ((n₀+1)+(n₁+1))≃GramTwoCycleCircle n₀ n₁ :=
  Equiv.prodCongr (gramTwoCycleEdgeJoin a b) (Equiv.refl _)

def gramTwoCycleSlotJoin {n₀ n₁ : ℕ} (a : Fin (n₀+1)) (b : Fin (n₁+1)) :
    GramWickSlot ((n₀+1)+(n₁+1))≃
      GlobalSlots (fun _ : GramTwoCycleFactor n₀ n₁=>1) :=
  Equiv.sigmaCongrLeft (β:=fun _ : GramTwoCycleFactor n₀ n₁=>Fin 1)
    (gramTwoCycleFactorJoin a b)

@[simp] theorem gramTwoCycleFactorJoin_coordinate {n₀ n₁ : ℕ}
    (a : Fin (n₀+1)) (b : Fin (n₁+1))
    (x : GramTraceFactor ((n₀+1)+(n₁+1))) :
    gramTwoCycleCoordinate (gramTwoCycleFactorJoin a b x)=
      gramTwoCycleCircleJoin a b (gramFactorCoordinate x) := rfl

/-- SAME actual numerical labels, pulled back through the edge equivalence.
The source equality is exactly the numerical consequence of the selected
original cross-copy mate, including a mate on a target-side port. -/
theorem gramTwoCycleFactorJoin_numericCoordinate {n₀ n₁ : ℕ} {A C : Type*}
    (a : Fin (n₀+1)) (b : Fin (n₁+1))
    (s : GramTwoCycleEdge n₀ n₁→ A) (c : GramTwoCycleCircle n₀ n₁→ C)
    (hab : s (.inl a)=s (.inr b))
    (x : GramTraceFactor ((n₀+1)+(n₁+1))) :
    (s (gramTwoCycleEdgeJoin a b (gramFactorSample x)),
      c (gramTwoCycleCircleJoin a b (gramFactorCoordinate x)))=
    (s (gramTwoCycleSample (gramTwoCycleFactorJoin a b x)),
      c (gramTwoCycleCoordinate (gramTwoCycleFactorJoin a b x))) := by
  apply Prod.ext
  · rcases x with ⟨i,u⟩
    change s (gramTwoCycleEdgeJoin a b (if u.val < 2 then i else nextIndex i))=
      s (if u.val < 2 then gramTwoCycleEdgeJoin a b i else
        gramTwoCycleNext (gramTwoCycleEdgeJoin a b i))
    split_ifs
    · rfl
    · exact gramTwoCycleEdgeJoin_next_label a b s hab i
  · rw [gramTwoCycleFactorJoin_coordinate]

/-- Pullback proper pairs are literal original proper pairs. All parallel
coordinate edges are preserved by the TOTAL circle equivalence. -/
def gramTwoCycleJoinedPattern {n₀ n₁ : ℕ}
    (a : Fin (n₀+1)) (b : Fin (n₁+1))
    (r : Setoid (GramTwoCycleEdge n₀ n₁))
    (q : Setoid (GramTwoCycleCircle n₀ n₁))
    (hq : ∀i,¬q.r (i,0) (i,1)) : GramWickPattern ((n₀+1)+(n₁+1)) where
  sample:=Setoid.comap (gramTwoCycleEdgeJoin a b) r
  coordinate:=Setoid.comap (gramTwoCycleCircleJoin a b) q
  coordinate_distinct i:=hq (gramTwoCycleEdgeJoin a b i)


abbrev GramTwoCycleSlot (n₀ n₁ : ℕ) :=
  GlobalSlots (fun _ : GramTwoCycleFactor n₀ n₁=>1)
abbrev GramTwoCycleRawPairing (n₀ n₁ : ℕ) :=
  Wick.Pairing (fun z : GramTwoCycleSlot n₀ n₁=>z.1)

def gramTwoCyclePatternCoordinate {n₀ n₁ : ℕ}
    (r : Setoid (GramTwoCycleEdge n₀ n₁))
    (q : Setoid (GramTwoCycleCircle n₀ n₁)) (x : GramTwoCycleFactor n₀ n₁) :
    Quotient r×Quotient q :=
  (Quotient.mk r (gramTwoCycleSample x),Quotient.mk q (gramTwoCycleCoordinate x))

/-- The seam relation is DERIVED from the same original crossing mate.
The roots are actual Sample(z),Sample(Pz), not the factor edge indices. -/
theorem gramTwoCycle_crossing_source_relation {n₀ n₁ : ℕ}
    (r : Setoid (GramTwoCycleEdge n₀ n₁))
    (q : Setoid (GramTwoCycleCircle n₀ n₁)) (P : GramTwoCycleRawPairing n₀ n₁)
    (hP : Wick.PreservesPartition (fun z=>gramTwoCyclePatternCoordinate r q z.1) P)
    (z : GramTwoCycleSlot n₀ n₁) (a : Fin (n₀+1)) (b : Fin (n₁+1))
    (hz : gramTwoCycleSample z.1=.inl a)
    (hm : gramTwoCycleSample (P.val z).1=.inr b) : r.r (.inl a) (.inr b) := by
  have h:=congrArg Prod.fst (hP z)
  change Quotient.mk r (gramTwoCycleSample (P.val z).1)=
    Quotient.mk r (gramTwoCycleSample z.1) at h
  rw [hz,hm] at h
  exact r.symm (Quotient.exact h)

def gramTwoCycleRawJoin {n₀ n₁ : ℕ} (a : Fin (n₀+1)) (b : Fin (n₁+1))
    (P : GramTwoCycleRawPairing n₀ n₁) : GramRawPairing ((n₀+1)+(n₁+1)) := by
  let E:=gramTwoCycleSlotJoin a b
  refine ⟨E.trans (P.val.trans E.symm),?_,?_⟩
  · intro z
    change E.symm (P.val (E (E.symm (P.val (E z)))))=z
    rw [Equiv.apply_symm_apply,P.property.1,Equiv.symm_apply_apply]
  · intro z he
    have hh:=congrArg (gramTwoCycleFactorJoin a b) he
    have hE (v : GramTwoCycleSlot n₀ n₁) :
        gramTwoCycleFactorJoin a b (E.symm v).1=v.1 := by
      change (E (E.symm v)).1=v.1
      rw [Equiv.apply_symm_apply]
    change gramTwoCycleFactorJoin a b (E.symm (P.val (E z))).1=
      gramTwoCycleFactorJoin a b z.1 at hh
    rw [hE] at hh
    exact P.property.2 (E z) hh

@[simp] theorem gramTwoCycleRawJoin_conjugate {n₀ n₁ : ℕ}
    (a : Fin (n₀+1)) (b : Fin (n₁+1)) (P : GramTwoCycleRawPairing n₀ n₁)
    (z : GramWickSlot ((n₀+1)+(n₁+1))) :
    gramTwoCycleSlotJoin a b ((gramTwoCycleRawJoin a b P).val z)=
      P.val (gramTwoCycleSlotJoin a b z) := Equiv.apply_symm_apply _ _

/-- Pullback of the SAME actual matching through all original factor and
slot colors. No independent one-trace label family is substituted. -/
def gramTwoCycleJoinedPairing {n₀ n₁ : ℕ}
    (a : Fin (n₀+1)) (b : Fin (n₁+1))
    (r : Setoid (GramTwoCycleEdge n₀ n₁))
    (q : Setoid (GramTwoCycleCircle n₀ n₁))
    (hq : ∀i,¬q.r (i,0) (i,1)) (hab : r.r (.inl a) (.inr b))
    (P : GramTwoCycleRawPairing n₀ n₁)
    (hP : Wick.PreservesPartition (fun z=>gramTwoCyclePatternCoordinate r q z.1) P) :
    GramPatternPairing (gramTwoCycleJoinedPattern a b r q hq) := by
  let E:=gramTwoCycleSlotJoin a b
  let F:=gramTwoCycleFactorJoin a b
  let Q:=gramTwoCycleRawJoin a b P
  have hs : Quotient.mk r (.inl a)=Quotient.mk r (.inr b) := Quotient.sound hab
  have hc (z : GramWickSlot ((n₀+1)+(n₁+1))) :
      (Quotient.mk r (gramTwoCycleEdgeJoin a b (gramFactorSample z.1)),
        Quotient.mk q (gramTwoCycleCircleJoin a b (gramFactorCoordinate z.1)))=
      gramTwoCyclePatternCoordinate r q (F z.1) :=
    gramTwoCycleFactorJoin_numericCoordinate a b (Quotient.mk r) (Quotient.mk q) hs z.1
  have hmate (z : GramWickSlot ((n₀+1)+(n₁+1))) : F (Q.val z).1=(P.val (E z)).1 :=
    congrArg Sigma.fst (gramTwoCycleRawJoin_conjugate a b P z)
  refine ⟨Q,?_⟩
  intro z
  have he :
      (Quotient.mk r (gramTwoCycleEdgeJoin a b (gramFactorSample (Q.val z).1)),
        Quotient.mk q (gramTwoCycleCircleJoin a b (gramFactorCoordinate (Q.val z).1)))=
      (Quotient.mk r (gramTwoCycleEdgeJoin a b (gramFactorSample z.1)),
        Quotient.mk q (gramTwoCycleCircleJoin a b (gramFactorCoordinate z.1))) := by
    calc
      _=gramTwoCyclePatternCoordinate r q (F (Q.val z).1) := hc (Q.val z)
      _=gramTwoCyclePatternCoordinate r q (P.val (E z)).1 := congrArg _ (hmate z)
      _=gramTwoCyclePatternCoordinate r q (E z).1 := hP (E z)
      _=_ := (hc z).symm
  apply Prod.ext
  · apply Quotient.sound
    change r.r (gramTwoCycleEdgeJoin a b (gramFactorSample (Q.val z).1))
      (gramTwoCycleEdgeJoin a b (gramFactorSample z.1))
    exact Quotient.exact (congrArg Prod.fst he)
  · apply Quotient.sound
    change q.r (gramTwoCycleCircleJoin a b (gramFactorCoordinate (Q.val z).1))
      (gramTwoCycleCircleJoin a b (gramFactorCoordinate z.1))
    exact Quotient.exact (congrArg Prod.snd he)

/-- The actual row and circle quotient cardinalities do not change under
concatenation. Joined generated-minimality is neither required nor claimed. -/
theorem gramTwoCycleJoinedPattern_class_cards {n₀ n₁ : ℕ}
    (a : Fin (n₀+1)) (b : Fin (n₁+1))
    (r : Setoid (GramTwoCycleEdge n₀ n₁))
    (q : Setoid (GramTwoCycleCircle n₀ n₁))
    (hq : ∀i,¬q.r (i,0) (i,1)) :
    Nat.card (Quotient (gramTwoCycleJoinedPattern a b r q hq).sample)=Nat.card (Quotient r) ∧
      Nat.card (Quotient (gramTwoCycleJoinedPattern a b r q hq).coordinate)=Nat.card (Quotient q) := by
  constructor
  · exact Nat.card_congr (Quotient.congr (gramTwoCycleEdgeJoin a b) (fun _ _=>Iff.rfl))
  · exact Nat.card_congr (Quotient.congr (gramTwoCycleCircleJoin a b) (fun _ _=>Iff.rfl))



def gramTwoCycleOnLeft {n₀ n₁ : ℕ} : GramTwoCycleEdge n₀ n₁→ Prop
  | .inl _=>True
  | .inr _=>False

/-- The literal full first closed copy has even sample boundary. Its two
seam contributions cancel because the ORIGINAL crossing mate identified
those roots; no graph connectivity statement is supplied as a premise. -/
theorem gramTwoCycle_left_boundary_sum {n₀ n₁ : ℕ} {Y : Type*}
    (a : Fin (n₀+1)) (b : Fin (n₁+1)) (s : GramTwoCycleEdge n₀ n₁→ Y)
    (hab : s (.inl a)=s (.inr b)) (φ : Y→ ZMod 2) :
    (∑i : Fin ((n₀+1)+(n₁+1)),if gramTwoCycleOnLeft (gramTwoCycleEdgeJoin a b i) then
      φ (s (gramTwoCycleEdgeJoin a b i))+
        φ (s (gramTwoCycleEdgeJoin a b (nextIndex i))) else 0)=0 := by
  have hnext : (∑i : Fin (n₀+1),φ (s (.inl (nextIndex i))))=
      ∑i : Fin (n₀+1),φ (s (.inl i)) := by
    simpa only [finCycle_apply,nextIndex_eq_add_one] using
      (Equiv.sum_comp (finCycle (1 : Fin (n₀+1))) (fun i=>φ (s (.inl i))))
  calc
    _=(∑i : Fin ((n₀+1)+(n₁+1)),if gramTwoCycleOnLeft (gramTwoCycleEdgeJoin a b i) then
        φ (s (gramTwoCycleEdgeJoin a b i))+
          φ (s (gramTwoCycleNext (gramTwoCycleEdgeJoin a b i))) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [gramTwoCycleEdgeJoin_next_label a b s hab i]
    _=(∑e : GramTwoCycleEdge n₀ n₁,if gramTwoCycleOnLeft e then
        φ (s e)+φ (s (gramTwoCycleNext e)) else 0) :=
      (gramTwoCycleEdgeJoin a b).sum_comp (fun e : GramTwoCycleEdge n₀ n₁=>
        if gramTwoCycleOnLeft e then φ (s e)+φ (s (gramTwoCycleNext e)) else 0)
    _=(∑i : Fin (n₀+1),(φ (s (.inl i))+φ (s (.inl (nextIndex i))))) := by
      rw [Fintype.sum_sum_type]
      have hright : (∑i : Fin (n₁+1),if gramTwoCycleOnLeft (.inr i : GramTwoCycleEdge n₀ n₁) then
          φ (s (.inr i))+φ (s (gramTwoCycleNext (.inr i))) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact ite_eq_right (show ¬gramTwoCycleOnLeft (.inr i : GramTwoCycleEdge n₀ n₁) from fun h=>h)
      rw [hright,add_zero]
      apply Finset.sum_congr rfl
      intro i _
      exact ite_eq_left (show gramTwoCycleOnLeft (.inl i : GramTwoCycleEdge n₀ n₁) from True.intro)
    _=0 := by
      rw [Finset.sum_add_distrib,hnext]
      exact CharTwo.add_self_eq_zero _

/-- This is precisely the existing actual `gramSupportBoundary` predicate
needed by zero-deficit rigidity, on the SAME joined physical pattern. -/
theorem gramTwoCycleJoinedPattern_left_even {n₀ n₁ : ℕ}
    (a : Fin (n₀+1)) (b : Fin (n₁+1))
    (r : Setoid (GramTwoCycleEdge n₀ n₁))
    (q : Setoid (GramTwoCycleCircle n₀ n₁))
    (hq : ∀i,¬q.r (i,0) (i,1)) (hab : r.r (.inl a) (.inr b)) :
    ∀C : Quotient (gramTwoCycleJoinedPattern a b r q hq).sample,
      gramSupportBoundary (gramTwoCycleJoinedPattern a b r q hq)
        (Finset.univ.filter (fun i=>gramTwoCycleOnLeft (gramTwoCycleEdgeJoin a b i))) C=0 := by
  intro C
  refine Quotient.inductionOn C (fun v=>?_) 
  let p:=gramTwoCycleJoinedPattern a b r q hq
  have hclass (i : Fin ((n₀+1)+(n₁+1))) :
      (Quotient.mk p.sample i=Quotient.mk p.sample v)↔
        Quotient.mk r (gramTwoCycleEdgeJoin a b i)=Quotient.mk r (gramTwoCycleEdgeJoin a b v) := by
    rw [Quotient.eq,Quotient.eq]
    rfl
  have he:=gramTwoCycle_left_boundary_sum a b (Quotient.mk r) (Quotient.sound hab)
    (fun A=>if A=Quotient.mk r (gramTwoCycleEdgeJoin a b v) then (1 : ZMod 2) else 0)
  change gramSupportBoundary p _ (Quotient.mk p.sample v)=0
  rw [←he]
  unfold gramSupportBoundary gramEdgeIncidence
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,hclass]
  by_cases hi : gramTwoCycleOnLeft (gramTwoCycleEdgeJoin a b i)
  · simp only [hi,ite_true,one_mul]
  · simp only [hi,ite_false,zero_mul]

end EllipsoidFitting.Graph.CompressedLiftGram
