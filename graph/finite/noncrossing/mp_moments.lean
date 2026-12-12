import graph.finite.noncrossing.root
import graph.mp.series_coefficient_support

/-!
# Mp moments

This module collects the following parts, each in its own section:

- `first_return_join`: A literal noncrossing first-return join
- `first_return_classes`: The actual class count of the first-return join
- `first_return_split`: Actual least-positive-root first-return split and reconstruction
- `first_return_equiv`: The exact noncrossing first-return equivalence
- `mp_moments`: Actual noncrossing weights satisfy the exact MP recurrence
-/

/-! ## `first_return_join` -/

section

/-! # A literal noncrossing first-return join

Place a new root at0, a left partition in positions1 through l, and a right
partition in positions l+1 through n. Join the new root to the first right
class when it exists; otherwise leave the root singleton. The left classes
are kept separate. Every position and relation is explicitly constructed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing

abbrev NCPart (k : ℕ) := {r : Setoid (Fin k) // Noncrossing r}

abbrev FirstReturnPosition (n : ℕ) (l : Fin (n+1)) :=
  Unit ⊕ (Fin l.val ⊕ Fin (n-l.val))

def firstReturnPosition (n : ℕ) (l : Fin (n+1)) : FirstReturnPosition n l → Fin (n+1)
  | Sum.inl _ => ⟨0,Nat.succ_pos n⟩
  | Sum.inr (Sum.inl a) => ⟨a.val+1,by have ha := a.isLt;have hl := l.isLt;omega⟩
  | Sum.inr (Sum.inr b) => ⟨l.val+1+b.val,by have hb := b.isLt;have hl := l.isLt;omega⟩

theorem firstReturnPosition_injective (n : ℕ) (l : Fin (n+1)) :
    Function.Injective (firstReturnPosition n l) := by
  intro A B h
  have hv := congrArg Fin.val h
  cases A with
  | inl a =>
    cases B with
    | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
    | inr b =>
      cases b with
      | inl b => simp only [firstReturnPosition] at hv;omega
      | inr b => simp only [firstReturnPosition] at hv;omega
  | inr a =>
    cases a with
    | inl a =>
      cases B with
      | inl b => simp only [firstReturnPosition] at hv;omega
      | inr b =>
        cases b with
        | inl b =>
          have he : a=b := Fin.ext (by simp only [firstReturnPosition] at hv;omega)
          subst b
          rfl
        | inr b =>
          have ha := a.isLt
          simp only [firstReturnPosition] at hv
          omega
    | inr a =>
      cases B with
      | inl b => simp only [firstReturnPosition] at hv;omega
      | inr b =>
        cases b with
        | inl b =>
          have hb := b.isLt
          simp only [firstReturnPosition] at hv
          omega
        | inr b =>
          have he : a=b := Fin.ext (by simp only [firstReturnPosition] at hv;omega)
          subst b
          rfl

theorem firstReturnPosition_surjective (n : ℕ) (l : Fin (n+1)) :
    Function.Surjective (firstReturnPosition n l) := by
  intro x
  have hx := x.isLt
  have hl := l.isLt
  by_cases hz : x.val=0
  · exact ⟨Sum.inl (),Fin.ext hz.symm⟩
  · by_cases hleft : x.val ≤ l.val
    · let a : Fin l.val := ⟨x.val-1,by omega⟩
      exact ⟨Sum.inr (Sum.inl a),Fin.ext (by change x.val-1+1=x.val;omega)⟩
    · let b : Fin (n-l.val) := ⟨x.val-(l.val+1),by omega⟩
      exact ⟨Sum.inr (Sum.inr b),Fin.ext (by change l.val+1+(x.val-(l.val+1))=x.val;omega)⟩

noncomputable def firstReturnPositionEquiv (n : ℕ) (l : Fin (n+1)) :
    FirstReturnPosition n l ≃ Fin (n+1) :=
  Equiv.ofBijective (firstReturnPosition n l)
    ⟨firstReturnPosition_injective n l,firstReturnPosition_surjective n l⟩

noncomputable def firstReturnRootLabel {n : ℕ} (l : Fin (n+1))
    (Q : NCPart (n-l.val)) : Option (Quotient Q.val) :=
  if h : 0 < n-l.val then some (Quotient.mk Q.val ⟨0,h⟩) else none

noncomputable def firstReturnLabel {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) :
    FirstReturnPosition n l → Quotient P.val ⊕ Option (Quotient Q.val)
  | Sum.inl _ => Sum.inr (firstReturnRootLabel l Q)
  | Sum.inr (Sum.inl a) => Sum.inl (Quotient.mk P.val a)
  | Sum.inr (Sum.inr b) => Sum.inr (some (Quotient.mk Q.val b))

noncomputable def firstReturnJoinSetoid {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) : Setoid (Fin (n+1)) :=
  Setoid.comap (firstReturnPositionEquiv n l).symm (Setoid.ker (firstReturnLabel l P Q))

theorem firstReturnJoin_rel_positions {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) (A B : FirstReturnPosition n l) :
    (firstReturnJoinSetoid l P Q).r (firstReturnPosition n l A) (firstReturnPosition n l B) ↔
      firstReturnLabel l P Q A=firstReturnLabel l P Q B := by
  change firstReturnLabel l P Q ((firstReturnPositionEquiv n l).symm
      (firstReturnPositionEquiv n l A))=
    firstReturnLabel l P Q ((firstReturnPositionEquiv n l).symm
      (firstReturnPositionEquiv n l B)) ↔ _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

/-- A noncrossing root class may close after three later positions without
crossing another class, even when the first of them is the root itself. -/
theorem noncrossing_root_three {k : ℕ} (r : Setoid (Fin k)) (hNC : Noncrossing r)
    (hk : 0 < k) (b c d : Fin k) (hbc : b < c) (hcd : c < d)
    (h0c : r.r (rootIndex hk) c) (hbd : r.r b d) : r.r (rootIndex hk) b := by
  by_cases hb : b=rootIndex hk
  · subst b
    exact r.refl _
  · have h0b : rootIndex hk < b :=
      lt_of_le_of_ne (rootIndex_le hk b) (fun h => hb h.symm)
    exact hNC _ b c d h0b hbc hcd h0c hbd

 theorem firstReturnJoinSetoid_noncrossing {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) : Noncrossing (firstReturnJoinSetoid l P Q) := by
  intro a b c d hab hbc hcd hac hbd
  obtain ⟨A,rfl⟩ := firstReturnPosition_surjective n l a
  obtain ⟨B,rfl⟩ := firstReturnPosition_surjective n l b
  obtain ⟨C,rfl⟩ := firstReturnPosition_surjective n l c
  obtain ⟨D,rfl⟩ := firstReturnPosition_surjective n l d
  rw [firstReturnJoin_rel_positions] at hac hbd ⊢
  by_cases hR : 0 < n-l.val
  all_goals rcases A with a | a | a
  all_goals rcases B with b | b | b
  all_goals rcases C with c | c | c
  all_goals rcases D with d | d | d
  all_goals simp only [firstReturnPosition,Fin.lt_def] at hab
  all_goals simp only [firstReturnPosition,Fin.lt_def] at hbc
  all_goals simp only [firstReturnPosition,Fin.lt_def] at hcd
  all_goals simp only [firstReturnLabel,firstReturnRootLabel,hR,dite_eq_left,
    Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
    Option.some.injEq] at hac
  all_goals simp only [firstReturnLabel,firstReturnRootLabel,hR,dite_eq_left,
    Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
    Option.some.injEq] at hbd
  all_goals simp only [firstReturnLabel,firstReturnRootLabel,hR,dite_eq_left,
    Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
    Option.some.injEq]
  all_goals try omega
  all_goals first
    | exact Quotient.sound (P.property _ _ _ _ (by omega) (by omega) (by omega)
        (Quotient.exact hac) (Quotient.exact hbd))
    | exact Quotient.sound (Q.property _ _ _ _ (by omega) (by omega) (by omega)
        (Quotient.exact hac) (Quotient.exact hbd))
    | exact Quotient.sound (noncrossing_root_three Q.val Q.property hR _ _ _
        (by omega) (by omega) (Quotient.exact hac) (Quotient.exact hbd))

noncomputable def firstReturnJoin {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) : NCPart (n+1) :=
  ⟨firstReturnJoinSetoid l P Q,firstReturnJoinSetoid_noncrossing l P Q⟩

end EllipsoidFitting.Graph.FiniteNoncrossing

end

/-! ## `first_return_classes` -/

section

/-! # The actual class count of the first-return join

A nonempty right suffix already contains the new root class. When the
suffix is empty, the new singleton contributes one additional class.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing

noncomputable def firstReturnPositiveClassLabel {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) (hR : 0 < n-l.val) :
    FirstReturnPosition n l → Quotient P.val ⊕ Quotient Q.val
  | Sum.inl _ => Sum.inr (Quotient.mk Q.val ⟨0,hR⟩)
  | Sum.inr (Sum.inl a) => Sum.inl (Quotient.mk P.val a)
  | Sum.inr (Sum.inr b) => Sum.inr (Quotient.mk Q.val b)

theorem firstReturnPositiveClassLabel_rel {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) (hR : 0 < n-l.val)
    (A B : FirstReturnPosition n l) :
    firstReturnLabel l P Q A=firstReturnLabel l P Q B ↔
      firstReturnPositiveClassLabel l P Q hR A=firstReturnPositiveClassLabel l P Q hR B := by
  rcases A with a | a | a <;> rcases B with b | b | b <;>
    simp only [firstReturnLabel,firstReturnRootLabel,dite_eq_left hR,
      firstReturnPositiveClassLabel,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Option.some.injEq]

theorem firstReturnPositiveClassLabel_surjective {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) (hR : 0 < n-l.val) :
    Function.Surjective (firstReturnPositiveClassLabel l P Q hR) := by
  intro C
  cases C with
  | inl C =>
    induction C using Quotient.inductionOn with
    | h a => exact ⟨Sum.inr (Sum.inl a),rfl⟩
  | inr C =>
    induction C using Quotient.inductionOn with
    | h b => exact ⟨Sum.inr (Sum.inr b),rfl⟩

noncomputable def firstReturnPositiveClassEquiv {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) (hR : 0 < n-l.val) :
    Quotient (firstReturnJoinSetoid l P Q) ≃ Quotient P.val ⊕ Quotient Q.val := by
  let f := firstReturnPositiveClassLabel l P Q hR ∘ (firstReturnPositionEquiv n l).symm
  have hs : Function.Surjective f :=
    (firstReturnPositiveClassLabel_surjective l P Q hR).comp
      (firstReturnPositionEquiv n l).symm.surjective
  have hh : ∀x y,(firstReturnJoinSetoid l P Q).r x y ↔ f x=f y := by
    intro x y
    obtain ⟨A,rfl⟩ := firstReturnPosition_surjective n l x
    obtain ⟨B,rfl⟩ := firstReturnPosition_surjective n l y
    have he := (firstReturnJoin_rel_positions l P Q A B).trans
      (firstReturnPositiveClassLabel_rel l P Q hR A B)
    change (firstReturnJoinSetoid l P Q).r (firstReturnPosition n l A)
      (firstReturnPosition n l B) ↔
      firstReturnPositiveClassLabel l P Q hR ((firstReturnPositionEquiv n l).symm
        (firstReturnPositionEquiv n l A))=
      firstReturnPositiveClassLabel l P Q hR ((firstReturnPositionEquiv n l).symm
        (firstReturnPositionEquiv n l B))
    simpa only [Equiv.symm_apply_apply] using he
  exact (Quotient.congrRight hh).trans (Setoid.quotientKerEquivOfSurjective f hs)

theorem firstReturnJoin_class_card_of_positive {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) (hR : 0 < n-l.val) :
    Nat.card (Quotient (firstReturnJoinSetoid l P Q))=
      Nat.card (Quotient P.val)+Nat.card (Quotient Q.val) := by
  simpa only [Nat.card_sum] using Nat.card_congr (firstReturnPositiveClassEquiv l P Q hR)

noncomputable def firstReturnTerminalClassLabel {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (_Q : NCPart (n-l.val)) :
    FirstReturnPosition n l → Quotient P.val ⊕ Unit
  | Sum.inl _ => Sum.inr ()
  | Sum.inr (Sum.inl a) => Sum.inl (Quotient.mk P.val a)
  | Sum.inr (Sum.inr _) => Sum.inr ()

theorem firstReturnTerminalClassLabel_rel {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) (hR : n-l.val=0)
    (A B : FirstReturnPosition n l) :
    firstReturnLabel l P Q A=firstReturnLabel l P Q B ↔
      firstReturnTerminalClassLabel l P Q A=firstReturnTerminalClassLabel l P Q B := by
  have he : IsEmpty (Fin (n-l.val)) := by rw [hR];infer_instance
  let := he
  have hn : ¬0 < n-l.val := by omega
  rcases A with a | a | a <;> rcases B with b | b | b
  all_goals first
    | exact isEmptyElim a
    | exact isEmptyElim b
    | simp only [firstReturnLabel,firstReturnRootLabel,dite_eq_right hn,
        firstReturnTerminalClassLabel,Sum.inl.injEq,
        Sum.inl_ne_inr,Sum.inr_ne_inl]

theorem firstReturnTerminalClassLabel_surjective {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) :
    Function.Surjective (firstReturnTerminalClassLabel l P Q) := by
  intro C
  cases C with
  | inl C =>
    induction C using Quotient.inductionOn with
    | h a => exact ⟨Sum.inr (Sum.inl a),rfl⟩
  | inr C => exact ⟨Sum.inl (),congrArg Sum.inr (Subsingleton.elim () C)⟩

noncomputable def firstReturnTerminalClassEquiv {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) (hR : n-l.val=0) :
    Quotient (firstReturnJoinSetoid l P Q) ≃ Quotient P.val ⊕ Unit := by
  let f := firstReturnTerminalClassLabel l P Q ∘ (firstReturnPositionEquiv n l).symm
  have hs : Function.Surjective f :=
    (firstReturnTerminalClassLabel_surjective l P Q).comp
      (firstReturnPositionEquiv n l).symm.surjective
  have hh : ∀x y,(firstReturnJoinSetoid l P Q).r x y ↔ f x=f y := by
    intro x y
    obtain ⟨A,rfl⟩ := firstReturnPosition_surjective n l x
    obtain ⟨B,rfl⟩ := firstReturnPosition_surjective n l y
    have he := (firstReturnJoin_rel_positions l P Q A B).trans
      (firstReturnTerminalClassLabel_rel l P Q hR A B)
    change (firstReturnJoinSetoid l P Q).r (firstReturnPosition n l A)
      (firstReturnPosition n l B) ↔
      firstReturnTerminalClassLabel l P Q ((firstReturnPositionEquiv n l).symm
        (firstReturnPositionEquiv n l A))=
      firstReturnTerminalClassLabel l P Q ((firstReturnPositionEquiv n l).symm
        (firstReturnPositionEquiv n l B))
    simpa only [Equiv.symm_apply_apply] using he
  exact (Quotient.congrRight hh).trans (Setoid.quotientKerEquivOfSurjective f hs)

theorem firstReturnJoin_class_card_of_zero {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) (hR : n-l.val=0) :
    Nat.card (Quotient (firstReturnJoinSetoid l P Q))=Nat.card (Quotient P.val)+1 := by
  simpa only [Nat.card_sum,Nat.card_unique] using
    Nat.card_congr (firstReturnTerminalClassEquiv l P Q hR)

end EllipsoidFitting.Graph.FiniteNoncrossing

end

/-! ## `first_return_split` -/

section

/-! # Actual least-positive-root first-return split and reconstruction

The boundary is the first positive root member, or the literal endpoint
n+1 when the root is singleton. Restrictions to the left gap and right
suffix are actual noncrossing partitions. Their explicit first-return join
recovers the original relation, including its original root class.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing

noncomputable def firstRootFollowers {n : ℕ} (r : Setoid (Fin (n+1))) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun x => r.r (rootIndex (Nat.succ_pos n)) x ∧ 0 < x.val)

theorem mem_firstRootFollowers {n : ℕ} (r : Setoid (Fin (n+1))) (x : Fin (n+1)) :
    x∈firstRootFollowers r ↔ r.r (rootIndex (Nat.succ_pos n)) x ∧ 0 < x.val := by
  simp only [firstRootFollowers,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def firstRootEnd {n : ℕ} (r : Setoid (Fin (n+1))) : ℕ :=
  if h : (firstRootFollowers r).Nonempty then ((firstRootFollowers r).min' h).val else n+1

theorem firstRootEnd_bounds {n : ℕ} (r : Setoid (Fin (n+1))) :
    1 ≤ firstRootEnd r ∧ firstRootEnd r ≤ n+1 := by
  unfold firstRootEnd
  split_ifs with h
  · have hm := (mem_firstRootFollowers r _).mp (Finset.min'_mem _ h)
    have hi := ((firstRootFollowers r).min' h).isLt
    omega
  · omega

theorem firstRootEnd_le_of_root {n : ℕ} (r : Setoid (Fin (n+1)))
    (x : Fin (n+1)) (hx : r.r (rootIndex (Nat.succ_pos n)) x) (hpos : 0 < x.val) :
    firstRootEnd r ≤ x.val := by
  have hm := (mem_firstRootFollowers r x).mpr ⟨hx,hpos⟩
  have hn : (firstRootFollowers r).Nonempty := ⟨x,hm⟩
  rw [firstRootEnd,dite_eq_left hn]
  exact Finset.min'_le _ _ hm

theorem firstRootEnd_attained {n : ℕ} (r : Setoid (Fin (n+1)))
    (h : firstRootEnd r < n+1) :
    ∃ t : Fin (n+1),t.val=firstRootEnd r ∧ r.r (rootIndex (Nat.succ_pos n)) t ∧ 0 < t.val := by
  by_cases hn : (firstRootFollowers r).Nonempty
  · refine ⟨(firstRootFollowers r).min' hn,?_,?_⟩
    · simp only [firstRootEnd,dite_eq_left hn]
    · exact (mem_firstRootFollowers r _).mp (Finset.min'_mem _ hn)
  · simp only [firstRootEnd,dite_eq_right hn] at h
    omega

theorem nonroot_before_firstRootEnd {n : ℕ} (r : Setoid (Fin (n+1)))
    (x : Fin (n+1)) (hpos : 0 < x.val) (hx : x.val < firstRootEnd r) :
    ¬r.r (rootIndex (Nat.succ_pos n)) x := by
  intro hr
  have hh := firstRootEnd_le_of_root r x hr hpos
  omega

noncomputable def firstReturnLength {n : ℕ} (r : Setoid (Fin (n+1))) : Fin (n+1) :=
  ⟨firstRootEnd r-1,by have hb := firstRootEnd_bounds r;omega⟩

theorem firstReturnLength_start {n : ℕ} (r : Setoid (Fin (n+1))) :
    (firstReturnLength r).val+1=firstRootEnd r := by
  have hb := firstRootEnd_bounds r
  change firstRootEnd r-1+1=firstRootEnd r
  omega

def firstReturnLeftEmbedding (n : ℕ) (l : Fin (n+1)) : Fin l.val ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (fun a => firstReturnPosition n l (Sum.inr (Sum.inl a))) (by
    intro a b hab
    change a.val+1 < b.val+1
    change a.val < b.val at hab
    omega)

def firstReturnRightEmbedding (n : ℕ) (l : Fin (n+1)) : Fin (n-l.val) ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (fun b => firstReturnPosition n l (Sum.inr (Sum.inr b))) (by
    intro a b hab
    change l.val+1+a.val < l.val+1+b.val
    change a.val < b.val at hab
    omega)

noncomputable def firstReturnLeftPart {n : ℕ} (p : NCPart (n+1)) :
    NCPart (firstReturnLength p.val).val :=
  ⟨Setoid.comap (firstReturnLeftEmbedding n (firstReturnLength p.val)) p.val,
    noncrossing_orderEmbedding p.val p.property (firstReturnLeftEmbedding n (firstReturnLength p.val))⟩

noncomputable def firstReturnRightPart {n : ℕ} (p : NCPart (n+1)) :
    NCPart (n-(firstReturnLength p.val).val) :=
  ⟨Setoid.comap (firstReturnRightEmbedding n (firstReturnLength p.val)) p.val,
    noncrossing_orderEmbedding p.val p.property (firstReturnRightEmbedding n (firstReturnLength p.val))⟩

abbrev FirstReturnData (n : ℕ) := Σ l : Fin (n+1),NCPart l.val × NCPart (n-l.val)

noncomputable def firstReturnSplit {n : ℕ} (p : NCPart (n+1)) : FirstReturnData n :=
  ⟨firstReturnLength p.val,firstReturnLeftPart p,firstReturnRightPart p⟩

noncomputable def firstReturnDataJoin (n : ℕ) (D : FirstReturnData n) : NCPart (n+1) :=
  firstReturnJoin D.1 D.2.1 D.2.2

theorem firstReturn_left_nonroot {n : ℕ} (r : Setoid (Fin (n+1)))
    (a : Fin (firstReturnLength r).val) :
    ¬r.r (rootIndex (Nat.succ_pos n))
      (firstReturnLeftEmbedding n (firstReturnLength r) a) := by
  apply nonroot_before_firstRootEnd r
  · change 0 < a.val+1
    omega
  · change a.val+1 < firstRootEnd r
    have ha := a.isLt
    have hs := firstReturnLength_start r
    omega

theorem firstReturn_root_rel_right_zero {n : ℕ} (r : Setoid (Fin (n+1)))
    (hR : 0 < n-(firstReturnLength r).val) :
    r.r (rootIndex (Nat.succ_pos n))
      (firstReturnRightEmbedding n (firstReturnLength r) ⟨0,hR⟩) := by
  have hs := firstReturnLength_start r
  have he : firstRootEnd r < n+1 := by omega
  obtain ⟨t,ht,hr,_⟩ := firstRootEnd_attained r he
  have ht' : t=firstReturnRightEmbedding n (firstReturnLength r) ⟨0,hR⟩ := by
    apply Fin.ext
    change t.val=(firstReturnLength r).val+1+0
    omega
  exact ht' ▸ hr

theorem firstReturn_left_not_right {n : ℕ} (p : NCPart (n+1))
    (a : Fin (firstReturnLength p.val).val) (b : Fin (n-(firstReturnLength p.val).val)) :
    ¬p.val.r (firstReturnLeftEmbedding n (firstReturnLength p.val) a)
      (firstReturnRightEmbedding n (firstReturnLength p.val) b) := by
  intro h
  have hR : 0 < n-(firstReturnLength p.val).val := lt_of_le_of_lt (Nat.zero_le _) b.isLt
  let t := firstReturnRightEmbedding n (firstReturnLength p.val) ⟨0,hR⟩
  have hrt := firstReturn_root_rel_right_zero p.val hR
  have hconf := nonroot_block_confined p.val p.property (rootIndex (Nat.succ_pos n)) t
    (firstReturnLeftEmbedding n (firstReturnLength p.val) a)
    (firstReturnRightEmbedding n (firstReturnLength p.val) b)
    (by change 0 < (firstReturnLength p.val).val+1+0;omega) hrt
    (by change 0 < a.val+1;omega)
    (by change a.val+1 < (firstReturnLength p.val).val+1+0;have ha := a.isLt;omega)
    (firstReturn_left_nonroot p.val a) h
  have hh := hconf.2
  change (firstReturnLength p.val).val+1+b.val < (firstReturnLength p.val).val+1+0 at hh
  omega

/-- The literal classes used by the join are exactly the original classes
under the actual first-return split. -/
theorem firstReturnSplit_label_rel {n : ℕ} (p : NCPart (n+1))
    (A B : FirstReturnPosition n (firstReturnLength p.val)) :
    firstReturnLabel (firstReturnLength p.val) (firstReturnLeftPart p) (firstReturnRightPart p) A=
      firstReturnLabel (firstReturnLength p.val) (firstReturnLeftPart p) (firstReturnRightPart p) B ↔
      p.val.r (firstReturnPosition n (firstReturnLength p.val) A)
        (firstReturnPosition n (firstReturnLength p.val) B) := by
  cases A with
  | inl a =>
    cases B with
    | inl b => exact ⟨fun _ => p.val.refl _,fun _ => rfl⟩
    | inr b =>
      cases b with
      | inl b =>
        simp only [firstReturnLabel,Sum.inr_ne_inl]
        exact ⟨False.elim,firstReturn_left_nonroot p.val b⟩
      | inr b =>
        have hR : 0 < n-(firstReturnLength p.val).val := lt_of_le_of_lt (Nat.zero_le _) b.isLt
        simp only [firstReturnLabel,firstReturnRootLabel,dite_eq_left hR,Sum.inr.injEq,
          Option.some.injEq,Quotient.eq]
        change p.val.r (firstReturnRightEmbedding n (firstReturnLength p.val) ⟨0,hR⟩)
          (firstReturnRightEmbedding n (firstReturnLength p.val) b) ↔
          p.val.r (rootIndex (Nat.succ_pos n)) (firstReturnRightEmbedding n (firstReturnLength p.val) b)
        have hr := firstReturn_root_rel_right_zero p.val hR
        exact ⟨fun h => p.val.trans hr h,fun h => p.val.trans (p.val.symm hr) h⟩
  | inr a =>
    cases a with
    | inl a =>
      cases B with
      | inl b =>
        simp only [firstReturnLabel,Sum.inl_ne_inr]
        exact ⟨False.elim,fun h => firstReturn_left_nonroot p.val a (p.val.symm h)⟩
      | inr b =>
        cases b with
        | inl b =>
          simp only [firstReturnLabel,Sum.inl.injEq,Quotient.eq]
          rfl
        | inr b =>
          simp only [firstReturnLabel,Sum.inl_ne_inr]
          exact ⟨False.elim,firstReturn_left_not_right p a b⟩
    | inr a =>
      cases B with
      | inl b =>
        have hR : 0 < n-(firstReturnLength p.val).val := lt_of_le_of_lt (Nat.zero_le _) a.isLt
        simp only [firstReturnLabel,firstReturnRootLabel,dite_eq_left hR,Sum.inr.injEq,
          Option.some.injEq,Quotient.eq]
        change p.val.r (firstReturnRightEmbedding n (firstReturnLength p.val) a)
          (firstReturnRightEmbedding n (firstReturnLength p.val) ⟨0,hR⟩) ↔
          p.val.r (firstReturnRightEmbedding n (firstReturnLength p.val) a) (rootIndex (Nat.succ_pos n))
        have hr := firstReturn_root_rel_right_zero p.val hR
        exact ⟨fun h => p.val.trans h (p.val.symm hr),fun h => p.val.trans h hr⟩
      | inr b =>
        cases b with
        | inl b =>
          simp only [firstReturnLabel,Sum.inr_ne_inl]
          exact ⟨False.elim,fun h => firstReturn_left_not_right p b a (p.val.symm h)⟩
        | inr b =>
          simp only [firstReturnLabel,Sum.inr.injEq,Option.some.injEq,Quotient.eq]
          rfl

theorem firstReturnJoin_split {n : ℕ} (p : NCPart (n+1)) :
    firstReturnDataJoin n (firstReturnSplit p)=p := by
  apply Subtype.ext
  apply Setoid.ext
  intro x y
  obtain ⟨A,rfl⟩ := firstReturnPosition_surjective n (firstReturnLength p.val) x
  obtain ⟨B,rfl⟩ := firstReturnPosition_surjective n (firstReturnLength p.val) y
  exact (firstReturnJoin_rel_positions _ _ _ A B).trans (firstReturnSplit_label_rel p A B)

theorem firstReturnSplit_injective (n : ℕ) : Function.Injective (firstReturnSplit (n := n)) := by
  intro p q h
  have hh := congrArg (firstReturnDataJoin n) h
  simpa only [firstReturnJoin_split] using hh

end EllipsoidFitting.Graph.FiniteNoncrossing

end

/-! ## `first_return_equiv` -/

section

/-! # The exact noncrossing first-return equivalence

The inverse joins two literal interval partitions. Its first positive root
member is exactly the chosen boundary; hence both restrictions recover the
input partitions. No enumeration of arbitrary deletion choices is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing

theorem firstReturnJoin_positive_root_bound {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) (x : Fin (n+1))
    (hr : (firstReturnJoinSetoid l P Q).r (rootIndex (Nat.succ_pos n)) x)
    (hx : 0 < x.val) : l.val+1 ≤ x.val := by
  obtain ⟨A,rfl⟩ := firstReturnPosition_surjective n l x
  have hh := (firstReturnJoin_rel_positions l P Q (Sum.inl ()) A).mp hr
  cases A with
  | inl a => change 0 < 0 at hx;omega
  | inr a =>
    cases a with
    | inl a => simp only [firstReturnLabel,Sum.inr_ne_inl] at hh
    | inr a => change l.val+1 ≤ l.val+1+a.val;omega

theorem firstRootEnd_firstReturnJoin {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) :
    firstRootEnd (firstReturnJoinSetoid l P Q)=l.val+1 := by
  let r := firstReturnJoinSetoid l P Q
  have hb := firstRootEnd_bounds r
  have hl := l.isLt
  have hlow : l.val+1 ≤ firstRootEnd r := by
    by_contra hn
    have he : firstRootEnd r < n+1 := by omega
    obtain ⟨t,ht,hrt,hpos⟩ := firstRootEnd_attained r he
    have h := firstReturnJoin_positive_root_bound l P Q t hrt hpos
    omega
  have hupp : firstRootEnd r ≤ l.val+1 := by
    by_cases hR : 0 < n-l.val
    · let t := firstReturnPosition n l (Sum.inr (Sum.inr (⟨0,hR⟩ : Fin (n-l.val))))
      have hrt : r.r (rootIndex (Nat.succ_pos n)) t := by
        apply (firstReturnJoin_rel_positions l P Q (Sum.inl ()) (Sum.inr (Sum.inr ⟨0,hR⟩))).mpr
        simp only [firstReturnLabel,firstReturnRootLabel,dite_eq_left hR]
      have htpos : 0 < t.val := by change 0 < l.val+1+0;omega
      have h := firstRootEnd_le_of_root r t hrt htpos
      change firstRootEnd r ≤ l.val+1+0 at h
      omega
    · omega
  exact le_antisymm hupp hlow

theorem firstReturnLength_firstReturnJoin {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) :
    firstReturnLength (firstReturnJoinSetoid l P Q)=l := by
  apply Fin.ext
  change firstRootEnd (firstReturnJoinSetoid l P Q)-1=l.val
  rw [firstRootEnd_firstReturnJoin]
  omega

theorem firstReturnSplit_eq_of_length {n : ℕ} (p : NCPart (n+1)) (l : Fin (n+1))
    (hl : firstReturnLength p.val=l) :
    firstReturnSplit p=⟨l,
      ⟨Setoid.comap (firstReturnLeftEmbedding n l) p.val,
        noncrossing_orderEmbedding p.val p.property (firstReturnLeftEmbedding n l)⟩,
      ⟨Setoid.comap (firstReturnRightEmbedding n l) p.val,
        noncrossing_orderEmbedding p.val p.property (firstReturnRightEmbedding n l)⟩⟩ := by
  subst l
  rfl

theorem firstReturnSplit_join {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) :
    firstReturnSplit (firstReturnJoin l P Q)=⟨l,P,Q⟩ := by
  rw [firstReturnSplit_eq_of_length (firstReturnJoin l P Q) l
    (firstReturnLength_firstReturnJoin l P Q)]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    apply Setoid.ext
    intro a b
    change (firstReturnJoinSetoid l P Q).r
      (firstReturnPosition n l (Sum.inr (Sum.inl a)))
      (firstReturnPosition n l (Sum.inr (Sum.inl b))) ↔ P.val.r a b
    rw [firstReturnJoin_rel_positions]
    simp only [firstReturnLabel,Sum.inl.injEq,Quotient.eq]
  · apply Subtype.ext
    apply Setoid.ext
    intro a b
    change (firstReturnJoinSetoid l P Q).r
      (firstReturnPosition n l (Sum.inr (Sum.inr a)))
      (firstReturnPosition n l (Sum.inr (Sum.inr b))) ↔ Q.val.r a b
    rw [firstReturnJoin_rel_positions]
    simp only [firstReturnLabel,Sum.inr.injEq,Option.some.injEq,Quotient.eq]

noncomputable def firstReturnEquiv (n : ℕ) : NCPart (n+1) ≃ FirstReturnData n where
  toFun := firstReturnSplit
  invFun := firstReturnDataJoin n
  left_inv := firstReturnJoin_split
  right_inv := by
    rintro ⟨l,P,Q⟩
    exact firstReturnSplit_join l P Q

end EllipsoidFitting.Graph.FiniteNoncrossing

end

/-! ## `mp_moments` -/

section

/-! # Actual noncrossing weights satisfy the exact MP recurrence

The first-return equivalence partitions actual setoids, and its proved
quotient equivalences supply the exact class weights, including empty
intervals. This identifies the finite noncrossing sum with the canonical
orthogonal moment functional without division by the aspect ratio.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FiniteNoncrossing
open MPInverse

private instance ncMomentFiniteSetoid (α : Type*) [Finite α] : Finite (Setoid α) := by
  apply Finite.of_injective (fun r : Setoid α => r.r)
  intro r s h
  cases r
  cases s
  cases h
  rfl

noncomputable local instance ncMomentFintype (k : ℕ) : Fintype (NCPart k) := Fintype.ofFinite _

private instance ncPartZeroUnique : Unique (NCPart 0) where
  default := ⟨⊥,by intro a;exact isEmptyElim a⟩
  uniq p := by
    apply Subtype.ext
    apply Setoid.ext
    intro a
    exact isEmptyElim a

theorem ncPart_class_card_zero (p : NCPart 0) : Nat.card (Quotient p.val)=0 := Nat.card_of_isEmpty

theorem ncPart_class_card_pos {k : ℕ} (hk : 0 < k) (p : NCPart k) :
    0 < Nat.card (Quotient p.val) := by
  let : Nonempty (Quotient p.val) := ⟨Quotient.mk p.val ⟨0,hk⟩⟩
  exact Nat.card_pos

noncomputable def ncPartWeight (γ : ℝ) {k : ℕ} (p : NCPart k) : ℝ :=
  γ^(Nat.card (Quotient p.val)-1)

noncomputable def ncMPMoment (γ : ℝ) (k : ℕ) : ℝ := ∑ p : NCPart k,ncPartWeight γ p

@[simp] theorem ncPartWeight_zero (γ : ℝ) (p : NCPart 0) : ncPartWeight γ p=1 := by
  simp only [ncPartWeight,ncPart_class_card_zero,Nat.zero_sub,pow_zero]

@[simp] theorem ncMPMoment_zero (γ : ℝ) : ncMPMoment γ 0=1 := by
  simp only [ncMPMoment,ncPartWeight_zero,Finset.sum_const,Finset.card_univ,Fintype.card_unique,
    one_smul]

/-- The root contributes one aspect factor exactly when the left interval
has a genuine sample class. Empty right intervals retain their root class. -/
theorem ncPartWeight_firstReturnJoin (γ : ℝ) {n : ℕ} (l : Fin (n+1))
    (P : NCPart l.val) (Q : NCPart (n-l.val)) :
    ncPartWeight γ (firstReturnJoin l P Q)=
      (if l.val=0 then 1 else γ)*ncPartWeight γ P*ncPartWeight γ Q := by
  have hP0 : l.val=0 → Nat.card (Quotient P.val)=0 := by
    intro hl
    have he : IsEmpty (Fin l.val) := by rw [hl];infer_instance
    let := he
    exact Nat.card_of_isEmpty
  have hQ0 : n-l.val=0 → Nat.card (Quotient Q.val)=0 := by
    intro hR
    have he : IsEmpty (Fin (n-l.val)) := by rw [hR];infer_instance
    let := he
    exact Nat.card_of_isEmpty
  unfold ncPartWeight
  change γ^(Nat.card (Quotient (firstReturnJoinSetoid l P Q))-1)=_
  by_cases hl : l.val=0
  · rw [ite_eq_left hl]
    by_cases hR : 0 < n-l.val
    · rw [firstReturnJoin_class_card_of_positive l P Q hR,hP0 hl]
      simp
    · rw [firstReturnJoin_class_card_of_zero l P Q (by omega),hP0 hl,hQ0 (by omega)]
      simp
  · rw [ite_eq_right hl]
    have hP : 0 < Nat.card (Quotient P.val) := ncPart_class_card_pos (by omega) P
    by_cases hR : 0 < n-l.val
    · have hQ := ncPart_class_card_pos hR Q
      rw [firstReturnJoin_class_card_of_positive l P Q hR,
        show Nat.card (Quotient P.val)+Nat.card (Quotient Q.val)-1=
          1+(Nat.card (Quotient P.val)-1)+(Nat.card (Quotient Q.val)-1) by omega,
        pow_add,pow_add,pow_one]
    · rw [firstReturnJoin_class_card_of_zero l P Q (by omega),hQ0 (by omega)]
      simp only [Nat.add_sub_cancel,Nat.zero_sub,pow_zero,mul_one]
      rw [show Nat.card (Quotient P.val)=1+(Nat.card (Quotient P.val)-1) by omega,pow_add,pow_one]
      simp only [Nat.one_add_sub_one]

theorem ncMPMoment_firstReturn (γ : ℝ) (n : ℕ) :
    ncMPMoment γ (n+1)=∑ l : Fin (n+1),
      (if l.val=0 then 1 else γ)*ncMPMoment γ l.val*ncMPMoment γ (n-l.val) := by
  classical
  calc
    _=∑ D : FirstReturnData n,ncPartWeight γ (firstReturnDataJoin n D) :=
      ((firstReturnEquiv n).symm.sum_comp (ncPartWeight γ)).symm
    _=∑ l : Fin (n+1),∑ P : NCPart l.val,∑ Q : NCPart (n-l.val),
        (if l.val=0 then 1 else γ)*ncPartWeight γ P*ncPartWeight γ Q := by
      simp only [Fintype.sum_sigma,Fintype.sum_prod_type,firstReturnDataJoin,ncPartWeight_firstReturnJoin]
    _=_ := by
      simp only [ncMPMoment,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]

/-- The exact convolution identity includes k=0 with the genuine normalized
zeroth moment1. No gamma division is needed at the empty interval. -/
theorem ncMPMoment_isMPRecurrence (γ : ℝ) : IsMPMomentRecurrence γ (ncMPMoment γ) := by
  refine ⟨ncMPMoment_zero γ,?_⟩
  intro n
  rw [ncMPMoment_firstReturn,Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (if i=0 then 1 else γ)*ncMPMoment γ i*ncMPMoment γ (n-i))]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero,ite_false,Nat.sub_zero,ite_true,ncMPMoment_zero,one_mul,mul_add]
  rw [Finset.mul_sum]
  simp only [mul_assoc]
  ring

/-- Exact identification of the finite noncrossing sum with the MP Jacobi
functional, ready for actual leading Wick-count assembly. -/
theorem ncMPMoment_eq_functional (γ : ℝ) (k : ℕ) :
    ncMPMoment γ k=mpMomentFunctional γ (X^k) :=
  mpRecurrence_monomial_eq_functional (ncMPMoment_isMPRecurrence γ) k

end EllipsoidFitting.Graph.FiniteNoncrossing

end
