import roadmap.critical_first_external_row

/-! # Internal slot contractions at a shared external root

In each tree of a copy with an external shared row, all interior columns
have the same internal-mating status. The root has two interior slots,
and parity forces both to be contracted on the same side. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ProfileEscape CactusSeparatorProof
open private copy_eq_iff copy_trees_ne from roadmap.critical_first_copy_columns

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Shape {k} (ts : Fin k → DerivationTree) (j : Fin k) := Shapes ts j
private def IsInterior (T : BipartiteShape) (c : Fin T.circles) : Prop := c ≠ T.left ∧ c ≠ T.right

/-- If each nonroot row has a single color on its incident interior columns,
all interior columns of the encoded tree have a common color. -/
theorem first_interior_column_color {k} (ts : Fin k → DerivationTree) (j : Fin k)
    (color : Fin (Shape ts j).circles → Bool)
    (pure : ∀ s : Fin (Shape ts j).squares, s ≠ encodedRootRow ts j →
      ∀ c d, IsInterior (Shape ts j) c → IsInterior (Shape ts j) d →
        0 < (Shape ts j).index s c → 0 < (Shape ts j).index s d → color c = color d) :
    ∃ b : Bool, ∀ c, IsInterior (Shape ts j) c → color c = b := by
  let T := Shape ts j
  let root := encodedRootRow ts j
  let B : Finset (Fin T.circles) := {T.left,T.right}
  let I := Finset.univ \ B
  have hin (c : Fin T.circles) : c ∈ I ↔ IsInterior T c := by simp [I,B,IsInterior]
  have lr : T.left ≠ T.right := by
    intro eq
    have := congrArg Fin.val eq
    exact (by decide : (0:ℕ) ≠ 1) this
  let N (s : Fin T.squares) (c : I) := T.index s c.val
  let K := fun c : I => color c.val
  have rowtotal (s : Fin T.squares) : (∑ c : I, N s c) = if s = root then 2 else 4 := by
    rw [show (∑ c : I, N s c) = ∑ c ∈ I, T.index s c from Finset.sum_coe_sort I (T.index s)]
    have h := Finset.sum_sdiff (f:=T.index s) (Finset.subset_univ B)
    change (∑ c ∈ I,T.index s c) + ∑ c ∈ ({T.left,T.right}:Finset _),T.index s c = _ at h
    rw [Finset.sum_pair lr, encoded_boundary_circle_index ts j _ (Or.inl rfl),
      encoded_boundary_circle_index ts j _ (Or.inr rfl),
      show (∑ x,T.index s x) = 4 from Cactus.encode_row_sum (ts j) s] at h
    change (∑ c ∈ I,T.index s c) + ((if s=root then 1 else 0)+(if s=root then 1 else 0)) = 4 at h
    split_ifs at * <;> omega
  have cols (c : I) : (∑ s, N s c) = 2 :=
    (encoded_circle_column_sum ts j c.val).trans (ite_eq_right (not_or_intro ((hin _).mp c.property).1 ((hin _).mp c.property).2))
  have mono (s : Fin T.squares) (hs : s ≠ root) : ¬ ColorMixed (N s) K := by
    rintro ⟨c,d,hc,hd,hn⟩
    exact hn (pure s hs _ _ ((hin _).mp c.property) ((hin _).mp d.property) hc hd)
  have totalEven : 2 ∣ ∑ s, colorSum (N s) K := by
    simp only [colorSum]
    rw [Finset.sum_comm]
    apply Finset.dvd_sum
    intro c _
    by_cases hc : K c = true
    · simp only [hc,ite_true,cols]; exact dvd_refl _
    · simp [hc]
  have restEven : 2 ∣ ∑ s ∈ Finset.univ.erase root, colorSum (N s) K := by
    apply Finset.dvd_sum
    intro s hs
    have hn := (Finset.mem_erase.mp hs).1
    obtain he | he := colorSum_eq_zero_or_total (N s) K (mono s hn)
    · rw [he]; exact dvd_zero _
    · rw [he,rowtotal s,ite_eq_right hn]; decide
  have rootEven : 2 ∣ colorSum (N root) K := by
    have hs := Finset.sum_erase_add Finset.univ (fun s => colorSum (N s) K) (Finset.mem_univ root)
    rw [←hs] at totalEven
    exact (Nat.dvd_add_right restEven).mp totalEven
  have noMix (s : Fin T.squares) : ¬ColorMixed (N s) K := by
    by_cases hs : s=root
    · subst s
      intro mix
      have he := (colorSum_eq_one_iff _ _ ((rowtotal root).trans (ite_eq_left rfl))).mpr mix
      omega
    · exact mono s hs
  have nonempty (s : Fin T.squares) : ∃ c : I, 0 < N s c := by
    have hsum : 0 < ∑ c : I, N s c := by rw [rowtotal]; split <;> decide
    obtain ⟨c,_,hc⟩ := Finset.sum_pos_iff.mp hsum
    exact ⟨c,hc⟩
  let b (s : Fin T.squares) := K (nonempty s).choose
  have value (s : Fin T.squares) (c : I) (hc : 0 < N s c) : K c = b s := by
    by_contra hn
    exact noMix s ⟨c,(nonempty s).choose,hc,(nonempty s).choose_spec,hn⟩
  have same (s : Fin T.squares) : b s = b root := by
    by_contra hn
    let paint := fun s : Fin T.squares => fun _ : Fin T.circles => b s
    have mixed := encode_exists_mixed (ts j) paint
      ⟨s,(nonempty s).choose.val,root,(nonempty root).choose.val,(nonempty s).choose_spec,(nonempty root).choose_spec,hn⟩
    rcases mixed with ⟨s,c,d,_,_,h⟩ | ⟨c,s,t,hs,ht,h⟩
    · exact h rfl
    · by_cases hc : IsInterior T c
      · let u : I := ⟨c,(hin _).mpr hc⟩
        exact h ((value s u hs).symm.trans (value t u ht))
      · have hb : c=T.left ∨ c=T.right := by by_contra! hh; exact hc hh
        have hr (a : Fin T.squares) (ha : 0 < T.index a c) : a=root := by
          by_contra he
          rw [encoded_boundary_circle_index ts j c hb a,ite_eq_right he] at ha
          omega
        exact h (congrArg b ((hr s hs).trans (hr t ht).symm))
  refine ⟨b root,fun c hc => ?_⟩
  obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated (ts j) c
  exact (value s ⟨c,(hin _).mpr hc⟩ (Nat.pos_of_ne_zero hs)).trans (same s)

variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun j => (w j).val
private abbrev T := Shapes (ts w)
private abbrev Sl := FourierSlotOccurrence (T w)
variable (p : TraceOverlapPattern (T w)) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
private noncomputable abbrev root (j : Pos) := encodedRootRow (ts w) j

private def SharedCol (e : Fin 8) (x : Quotient p.circle) :=
  (∃ c : Fin (T w (copyFirstTree e)).circles, Quotient.mk p.circle ⟨copyFirstTree e,c⟩ = x) ∧
    ∃ c : Fin (T w (copySecondTree e)).circles, Quotient.mk p.circle ⟨copySecondTree e,c⟩ = x

private theorem slot_shared_iff (e : Fin 8) (W : OverlapWickWitness p) (none : firstExternalSharedClasses p.circle e = ∅)
    (a : Sl w) (ha : copyOf a.1.1 = e) :
    SharedCol w p e (Quotient.mk p.circle (slotCircle (ts w) a)) ↔ copyOf (W.mate a).1.1 = e := by
  let u := slotCircle (ts w) a
  let v := slotCircle (ts w) (W.mate a)
  let x := Quotient.mk p.circle u
  have hv : Quotient.mk p.circle v = x := W.mate_circle_class a
  constructor
  · intro h
    by_contra he
    have mem : x ∈ firstExternalSharedClasses p.circle e :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,h.2,v,hv,he⟩
    simp only [none,Finset.notMem_empty] at mem
  · intro he
    have rep (c : CircleOccurrence (T w)) (i : Pos) (hc : c.1=i) (hx : Quotient.mk p.circle c=x) :
        ∃ z : Fin (T w i).circles, Quotient.mk p.circle ⟨i,z⟩=x := by
      subst i; exact ⟨_,hx⟩
    rcases (copy_eq_iff _ e).mp ha with h | h
    · have hm := ((copy_eq_iff _ e).mp he).resolve_left (fun hm => W.mate_block_ne a (hm.trans h.symm))
      exact ⟨rep u _ h rfl,rep v _ hm hv⟩
    · have hm := ((copy_eq_iff _ e).mp he).resolve_right (fun hm => W.mate_block_ne a (hm.trans h.symm))
      exact ⟨rep v _ hm hv,rep u _ h rfl⟩

private abbrev atSlot (j : Pos) (s : Fin (T w j).squares) (c : Fin (T w j).circles) (n : Fin ((T w j).index s c)) : Sl w :=
  ⟨⟨j,s,c⟩,n⟩

include hp in
/-- Both slots at any internal vertex of any tree in this copy have the
same internal-mating status, uniformly over all interior vertices. -/
theorem first_external_row_tree_interiors (e : Fin 8) (hex : (firstExternalSharedClasses p.square e).Nonempty)
    (W : OverlapWickWitness p) (j : Pos) (hj : copyOf j = e) :
    ∃ b : Bool, ∀ (s : Fin (T w j).squares) (c : Fin (T w j).circles) (n : Fin ((T w j).index s c)),
      IsInterior (T w j) c → (copyOf (W.mate (atSlot w j s c n)).1.1 = e ↔ b = true) := by
  let color (c : Fin (T w j).circles) := decide (SharedCol w p e (Quotient.mk p.circle ⟨j,c⟩))
  have none : firstExternalSharedClasses p.circle e = ∅ := by
    have ht := first_shared_interface_weight w p hp e
    have pos := Finset.card_pos.mpr hex
    exact Finset.card_eq_zero.mp (by omega)
  have matchColor (s c n) : color c = true ↔ copyOf (W.mate (atSlot w j s c n)).1.1 = e := by
    rw [show color c = decide (SharedCol w p e (Quotient.mk p.circle ⟨j,c⟩)) from rfl,decide_eq_true_eq]
    exact slot_shared_iff w p e W none (atSlot w j s c n) hj
  have step (s : Fin (T w j).squares) (hs : s ≠ root w j) (c d : Fin (T w j).circles)
      (hc : 0 < (T w j).index s c) (hd : 0 < (T w j).index s d)
      (cs : color c = true) : color d = true := by
    by_contra ds
    let u := atSlot w j s c ⟨0,hc⟩
    let v := atSlot w j s d ⟨0,hd⟩
    have hc' := (matchColor s c ⟨0,hc⟩).mp cs
    have hd'' : copyOf (W.mate v).1.1 ≠ e := fun h => ds ((matchColor s d _).mpr h)
    exact hs (first_external_shared_row_is_root w p hp (slotSquare (ts w) u)
      (slotSquare (ts w) (W.mate u)) (slotSquare (ts w) (W.mate v))
      (Quotient.exact (W.mate_square_class u).symm) (Quotient.exact (W.mate_square_class v).symm)
      (hj.trans hc'.symm) (W.mate_block_ne u).symm (fun h => hd'' (h.trans hj)))
  obtain ⟨b,hb⟩ := first_interior_column_color (ts w) j color (by
    intro s hs c d _ _ hc hd
    by_cases h : color c = true
    · exact h.trans (step s hs c d hc hd h).symm
    · have h' : color d ≠ true := fun hd' => h (step s hs d c hd hc hd')
      cases he : color c <;> cases he' : color d <;> simp_all)
  exact ⟨b,fun s c n hc => (matchColor s c n).symm.trans (by rw [hb c hc])⟩

/-- Slots on the two original root rows whose mates leave the copy. -/
noncomputable def firstExternalRootSlots (W : OverlapWickWitness p) (e : Fin 8) : Finset (Sl w) :=
  Finset.univ.filter fun a => copyOf a.1.1 = e ∧ a.1.2.1 = root w a.1.1 ∧ copyOf (W.mate a).1.1 ≠ e

private noncomputable abbrev left (j : Pos) := criticalLeftBoundarySlot (ts w) j
private noncomputable abbrev right (j : Pos) := criticalRightBoundarySlot (ts w) j
private noncomputable abbrev rootSlots (j : Pos) :=
  Finset.univ.filter (fun a : Sl w => slotSquare (ts w) a = ⟨j,root w j⟩)

private theorem root_lr_ne (j : Pos) : left w j ≠ right w j := by
  intro h
  exact (by decide : (0:ℕ) ≠ 1) (congrArg (fun a : Sl w => a.1.2.2.val) h)

private theorem boundary_cases (a : Sl w) :
    IsInterior (T w a.1.1) a.1.2.2 ∨ a = left w a.1.1 ∨ a = right w a.1.1 := by
  rcases a with ⟨⟨j,s,c⟩,n⟩
  by_cases h : IsInterior (T w j) c
  · exact Or.inl h
  have hb : c=(T w j).left ∨ c=(T w j).right := by by_contra! hn; exact h hn
  have hidx := encoded_boundary_circle_index (ts w) j c hb s
  have hr : s=root w j := by
    by_contra h
    exact (Nat.not_lt_zero _ ((n.isLt).trans_eq (hidx.trans (ite_eq_right h))))
  subst s
  have one : (T w j).index (root w j) c = 1 := criticalBoundary_root_index (ts w) j c hb
  have hn : n.val = 0 := Nat.lt_one_iff.mp ((n.isLt).trans_eq one)
  rcases hb with rfl | rfl
  · apply Or.inr (Or.inl ?_)
    exact congrArg (fun r : Fin ((T w j).index (root w j) (T w j).left) => atSlot w j _ _ r) (Fin.ext hn)
  · apply Or.inr (Or.inr ?_)
    exact congrArg (fun r : Fin ((T w j).index (root w j) (T w j).right) => atSlot w j _ _ r) (Fin.ext hn)

private theorem inside_block_of_stays (e : Fin 8) (W : OverlapWickWitness p) (j : Pos)
    (b : Bool) (mode : ∀ (a : Sl w), a.1.1=j → IsInterior (T w a.1.1) a.1.2.2 → (copyOf (W.mate a).1.1 = e ↔ b=true))
    (seam outer : Sl w) (labels : ({left w j,right w j} : Finset _) = {seam,outer})
    (ins : copyOf (W.mate seam).1.1=e) (outs : copyOf (W.mate outer).1.1≠e)
    (hseam : seam ∈ rootSlots w j) (houter : outer ∈ rootSlots w j) :
    let R := rootSlots w j
    let F := R.filter fun a => copyOf (W.mate a).1.1 = e
    F.card = if b then 3 else 1 := by
  intro R F
  have block {a : Sl w} (ha : a ∈ R) : a.1.1=j := congrArg Sigma.fst (Finset.mem_filter.mp ha).2
  have alt {a : Sl w} (ha : a ∈ R) : IsInterior (T w a.1.1) a.1.2.2 ∨ a=seam ∨ a=outer := by
    rcases boundary_cases w a with h | h
    · exact Or.inl h
    · rw [block ha] at h
      have mem : a ∈ ({left w j,right w j} : Finset _) := by simpa only [Finset.mem_insert,Finset.mem_singleton] using h
      rw [labels] at mem
      exact Or.inr (by simpa only [Finset.mem_insert,Finset.mem_singleton] using mem)
  cases b with
  | false =>
    have eq : F={seam} := by
      ext a
      constructor
      · intro ha
        obtain ⟨ha,hi⟩ := Finset.mem_filter.mp ha
        apply Finset.mem_singleton.mpr
        rcases alt ha with hm | hs | ho
        · exact (Bool.false_ne_true ((mode a (block ha) hm).mp hi)).elim
        · exact hs
        · exact (outs (ho ▸ hi)).elim
      · intro h
        obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_filter.mpr ⟨hseam,ins⟩
    rw [eq]; rfl
  | true =>
    have eq : F=R.erase outer := by
      ext a
      constructor
      · intro ha
        obtain ⟨ha,h⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_erase.mpr ⟨fun he => outs (he ▸ h),ha⟩
      · intro ha
        obtain ⟨hn,hr⟩ := Finset.mem_erase.mp ha
        apply Finset.mem_filter.mpr ⟨hr,?_⟩
        rcases alt hr with hi | hs | ho
        · exact (mode a (block hr) hi).mpr rfl
        · exact hs ▸ ins
        · exact (hn ho).elim
    rw [eq,Finset.card_erase_of_mem houter,first_row_slot_card w]
    decide

private theorem mem_root_slots (j : Pos) (a : Sl w) :
    a ∈ rootSlots w j ↔ a.1.1=j ∧ a.1.2.1=root w a.1.1 := by
  rcases a with ⟨⟨k,s,c⟩,n⟩
  simp only [rootSlots,Finset.mem_filter,Finset.mem_univ,true_and]
  change (⟨k,s⟩ : SquareOccurrence (T w)) = ⟨j,root w j⟩ ↔ k=j ∧ s=root w k
  constructor
  · intro he
    cases he
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem root_boundary_mem (j : Pos) :
    left w j ∈ rootSlots w j ∧ right w j ∈ rootSlots w j :=
  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

include hp in
private theorem copy_bit (W : OverlapWickWitness p) (e : Fin 8)
    (hex : (firstExternalSharedClasses p.square e).Nonempty) :
    ∃ b : Bool,
      (∀ a : Sl w, copyOf a.1.1 = e → IsInterior (T w a.1.1) a.1.2.2 →
        (copyOf (W.mate a).1.1 = e ↔ b=true)) ∧
      (firstExternalRootSlots w p W e).card = if b then 2 else 6 := by
  let A := copyFirstTree e
  let B := copySecondTree e
  have hA : copyOf A = e := (copy_eq_iff A e).mpr (Or.inl rfl)
  have hB : copyOf B = e := (copy_eq_iff B e).mpr (Or.inr rfl)
  have hg (j : Pos) (hj : copyOf j=e) : ∃ b : Bool, ∀ a : Sl w, a.1.1=j →
      IsInterior (T w a.1.1) a.1.2.2 → (copyOf (W.mate a).1.1=e ↔ b=true) := by
    obtain ⟨b,h⟩ := first_external_row_tree_interiors w p hp e hex W j hj
    refine ⟨b,?_⟩
    rintro ⟨⟨j',s,c⟩,n⟩ hj'
    change j'=j at hj'
    subst j'
    exact h s c n
  obtain ⟨bA,modeA⟩ := hg A hA
  obtain ⟨bB,modeB⟩ := hg B hB
  obtain ⟨seam,exitA,exitB⟩ := first_external_row_boundary_mates w p hp e hex W
  change W.mate (right w A) = left w B at seam
  have rev : W.mate (left w B) = right w A := by rw [←seam,W.mate_involutive]
  let F (j : Pos) := (rootSlots w j).filter fun a => copyOf (W.mate a).1.1=e
  have cA : (F A).card = if bA then 3 else 1 :=
    inside_block_of_stays w p e W A bA modeA (right w A) (left w A) (Finset.pair_comm ..)
      (by rw [seam]; exact hB) exitA (root_boundary_mem w A).2 (root_boundary_mem w A).1
  have cB : (F B).card = if bB then 3 else 1 :=
    inside_block_of_stays w p e W B bB modeB (left w B) (right w B) rfl
      (by rw [rev]; exact hA) exitB (root_boundary_mem w B).1 (root_boundary_mem w B).2
  let name (j : Pos) := Quotient.mk p.square (⟨j,root w j⟩ : SquareOccurrence (T w))
  obtain ⟨x,hx⟩ := hex
  obtain ⟨ha,hb⟩ := first_external_shared_roots w p hp e x hx
  have rel : name A = name B := ha.trans hb.symm
  have bound (i j : Pos) (hi : copyOf i=e) (eqn : name i = name j)
      (next : ∀ k : Pos, copyOf k=e → k ≠ i → k=j) : (F i).card ≤ (F j).card := by
    apply Finset.card_le_card_of_injOn W.mate _ W.mate_involutive.injective.injOn
    intro a h
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp h
    have hs := (Finset.mem_filter.mp hr).2
    have ht := (mem_root_slots w i a).mp hr
    have hm := W.mate_square_class a
    change Quotient.mk p.square (slotSquare (ts w) (W.mate a)) = Quotient.mk p.square (slotSquare (ts w) a) at hm
    rw [hs] at hm
    have hblock := next _ he (fun eq => W.mate_block_ne a (eq.trans ht.1.symm))
    have roweq (u : SquareOccurrence (T w)) (hj : u.1=j) (hu : Quotient.mk p.square u = name j) :
        u=⟨j,root w j⟩ := by
      rcases u with ⟨k,r⟩
      change k=j at hj
      subst k
      exact congrArg (Sigma.mk j) (p.square_injective j _ _ (Quotient.exact hu))
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,roweq _ hblock (hm.trans eqn)⟩,
      by rw [W.mate_involutive,ht.1]; exact hi⟩
  have equal := le_antisymm
    (bound A B hA rel fun k h hn => ((copy_eq_iff k e).mp h).resolve_left hn)
    (bound B A hB rel.symm fun k h hn => ((copy_eq_iff k e).mp h).resolve_right hn)
  have bit : bA=bB := by rw [cA,cB] at equal; cases bA <;> cases bB <;> first | rfl | contradiction
  refine ⟨bA,fun a he hi => ?_,?_⟩
  · rcases (copy_eq_iff a.1.1 e).mp he with h | h
    · exact modeA a h hi
    · rw [bit]; exact modeB a h hi
  · have eqn : firstExternalRootSlots w p W e =
        (rootSlots w A \ F A) ∪ (rootSlots w B \ F B) := by
      ext a
      simp only [firstExternalRootSlots,F,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
      have mem (j : Pos) : slotSquare (ts w) a = ⟨j,root w j⟩ ↔ a.1.1=j ∧ a.1.2.1=root w a.1.1 :=
        by simpa only [rootSlots,Finset.mem_filter,Finset.mem_univ,true_and] using mem_root_slots w j a
      rw [mem A,mem B,copy_eq_iff a.1.1 e]
      dsimp only [A,B]
      tauto
    have dis : Disjoint (rootSlots w A \ F A) (rootSlots w B \ F B) := by
      apply Finset.disjoint_left.mpr
      intro a hu hv
      exact copy_trees_ne e (((mem_root_slots w _ _).mp (Finset.mem_sdiff.mp hu).1).1.symm.trans
        ((mem_root_slots w _ _).mp (Finset.mem_sdiff.mp hv).1).1)
    rw [eqn,Finset.card_union_of_disjoint dis,Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _),first_row_slot_card w,first_row_slot_card w,cA,cB,←bit]
    cases bA <;> decide

include hp in
/-- Both trees agree on one status for every interior slot. They export
exactly two root slots when their interiors pair internally and six when
their interiors pair externally. -/
theorem first_external_row_copy_interiors (e : Fin 8) (hex : (firstExternalSharedClasses p.square e).Nonempty)
    (W : OverlapWickWitness p) :
    ∃ b : Bool, (∀ a : Sl w, copyOf a.1.1 = e → (a.1.2.2 ≠ (T w a.1.1).left ∧ a.1.2.2 ≠ (T w a.1.1).right) →
      (copyOf (W.mate a).1.1 = e ↔ b=true)) ∧ (firstExternalRootSlots w p W e).card = if b then 2 else 6 :=
  copy_bit w p hp W e hex

include hp in
theorem first_external_root_slots_card_two_or_six (e : Fin 8) (hex : (firstExternalSharedClasses p.square e).Nonempty)
    (W : OverlapWickWitness p) : (firstExternalRootSlots w p W e).card = 2 ∨ (firstExternalRootSlots w p W e).card = 6 := by
  obtain ⟨b,_,hc⟩ := first_external_row_copy_interiors w p hp e hex W
  cases b <;> simp_all

end EllipsoidFitting.Roadmap.ShortCollision
