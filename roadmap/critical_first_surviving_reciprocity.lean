import roadmap.critical_first_pair_reduced_trace

/-! # Reciprocity within a surviving set of original copies

A column through which two external destinations differ meets three copies
that are still present. Thus, in a mate-closed subset of the original
eight copies, a single branching column on the surviving support suffices
to force a reciprocal partner on the original Fourier slots.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ProfileEscape
open private mem_copySupport row_disjoint_common_circle two_blocks_exhaust from roadmap.critical_first_regular_ears
open private row_copy_mate partial_cut_two_le from roadmap.critical_first_copy_peeling

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev T := Shapes (fun i => (w i).val)
private abbrev Slot := FourierSlotOccurrence (T w)
private abbrev atSlot (k : Pos) (s : Fin (T w k).squares) (c : Fin (T w k).circles)
    (l : Fin ((T w k).index s c)) : Slot w := ⟨⟨k,s,c⟩,l⟩
variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)
private noncomputable abbrev dest (a : Slot w) := copyOf (W.mate a).1.1
private abbrev col (a : Slot w) := Quotient.mk p.circle (slotCircle (fun i => (w i).val) a)
private noncomputable abbrev supp (y : Quotient p.circle) := classCopies p.circle (fun a => copyOf a.1) y

/-- A surviving copy set is closed under every original Wick mate. -/
def FirstSurvivingCopies (J : Finset (Fin 8)) : Prop :=
  ∀ a : Slot w, copyOf a.1.1 ∈ J → dest w p W a ∈ J

/-- Every surviving branching column touching the selected copy coincides with x. -/
def FirstSurvivingBranch (J : Finset (Fin 8)) (e : Fin 8) (x : Quotient p.circle) : Prop :=
  ∀ y, e ∈ supp w p y → 2 < (supp w p y ∩ J).card → y = x

variable (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (rows : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    {J : Finset (Fin 8)} (closed : FirstSurvivingCopies w p W J)

include rows in
private theorem dest_ne (a : Slot w) : dest w p W a ≠ copyOf a.1.1 := fun eq =>
  W.mate_block_ne a (rows _ _ (Quotient.exact (W.mate_square_class a)) eq)

private theorem dest_touch (a : Slot w) : dest w p W a ∈ supp w p (col w p a) := by
  have h := mem_copySupport p.circle Sigma.fst (slotCircle (fun i => (w i).val) (W.mate a))
  rw [show Quotient.mk p.circle (slotCircle (fun i => (w i).val) (W.mate a)) = col w p a from W.mate_circle_class a] at h
  exact h

include closed rows in
private theorem mixed_three {a b : Slot w} (ha : copyOf a.1.1 ∈ J) (hab : copyOf a.1.1 = copyOf b.1.1)
    (hc : col w p a = col w p b) (hd : dest w p W a ≠ dest w p W b) :
    2 < (supp w p (col w p a) ∩ J).card := by
  apply Finset.two_lt_card_iff.mpr
  refine ⟨copyOf a.1.1,dest w p W a,dest w p W b,
    Finset.mem_inter.mpr ⟨mem_copySupport p.circle Sigma.fst _,ha⟩,
    Finset.mem_inter.mpr ⟨dest_touch w p W a,closed a ha⟩,
    Finset.mem_inter.mpr ⟨hc ▸ dest_touch w p W b,closed b (hab ▸ ha)⟩,
    (dest_ne w p W rows a).symm,?_,hd⟩
  exact hab ▸ (dest_ne w p W rows b).symm

include hp closed rows in
private theorem full_if_meets {k : Pos} (hk : copyOf k ∈ J) (j e : Fin 8) {x : Quotient p.circle}
    (hx : FirstSurvivingBranch w p J e x) (hbranch : copyOf k = e ∨ j = e)
    (hit : ∃ s c l, dest w p W (atSlot w k s c l) = j) :
    ∀ s c l, dest w p W (atSlot w k s c l) = j := by
  intro s c l
  by_contra ne
  have hr {v : Fin 8} (a b) (h : p.square.r a b) (ha : copyOf a.1 = v) (hb : copyOf b.1 = v) :=
    rows a b h (ha.trans hb.symm)
  have two := partial_cut_two_le w p W hr rfl hp j ⟨hit,s,c,l,ne⟩
  let B := firstPartnerRowBit w p W j k
  let D := firstRowCut (w k).val B
  have bit (s c l) : B s = decide (dest w p W (atSlot w k s c l) = j) :=
    congrArg (fun v : Fin 8 => decide (v = j)) (row_copy_mate w p W hr rfl hp s _ c _ l)
  have pin (t : Fin (T w k).circles) (ht : t ∈ D) : Quotient.mk p.circle ⟨k,t⟩ = x := by
    obtain ⟨r,u,hr',hu,hd⟩ := (Finset.mem_filter.mp ht).2
    change B r ≠ B u at hd
    let a := atSlot w k r t ⟨0,hr'⟩
    let b := atSlot w k u t ⟨0,hu⟩
    have ha := bit r t (⟨0,hr'⟩ : Fin ((T w k).index r t))
    have hb := bit u t (⟨0,hu⟩ : Fin ((T w k).index u t))
    change B r = decide (dest w p W a = j) at ha
    change B u = decide (dest w p W b = j) at hb
    have diff : dest w p W a ≠ dest w p W b := fun eq => hd (by rw [ha,hb,eq])
    apply hx _ _ (mixed_three w p W rows closed (a:=a) (b:=b) hk rfl rfl diff)
    rcases hbranch with h | rfl
    · exact h ▸ mem_copySupport p.circle Sigma.fst ⟨k,t⟩
    · by_cases h : dest w p W a = j
      · exact h ▸ dest_touch w p W a
      · have eq : dest w p W b = j := by by_contra hn; exact hd (by simp [ha,hb,h,hn])
        exact eq ▸ dest_touch w p W b
  have one : D.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    p.circle_injective k a b (Quotient.exact ((pin a ha).trans (pin b hb).symm))
  change 2 ≤ D.card at two
  omega

include hp closed rows in
/-- In any mate-closed subset of the eight copies, a surviving ear has a
different surviving reciprocal partner in the original pattern. -/
theorem first_surviving_branch_reciprocal {e : Fin 8} (he : e ∈ J) {x : Quotient p.circle}
    (hx : FirstSurvivingBranch w p J e x) :
    ∃ v ∈ J, v ≠ e ∧ (∀ a : Slot w, copyOf a.1.1 = e → dest w p W a = v) ∧
      ∀ a : Slot w, copyOf a.1.1 = v → dest w p W a = e := by
  have hr {v : Fin 8} (a b) (h : p.square.r a b) (ha : copyOf a.1 = v) (hb : copyOf b.1 = v) :=
    rows a b h (ha.trans hb.symm)
  obtain ⟨⟨k,c⟩,⟨k',c'⟩,hk,hk',hne,hrel,haway⟩ := row_disjoint_common_circle w p e x hr hp
  change copyOf k = e at hk
  change copyOf k' = e at hk'
  change k ≠ k' at hne
  obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated (w k).val c
  obtain ⟨s',hs'⟩ := Cactus.encode_circle_not_isolated (w k').val c'
  let a := atSlot w k s c ⟨0,Nat.pos_of_ne_zero hs⟩
  let b := atSlot w k' s' c' ⟨0,Nat.pos_of_ne_zero hs'⟩
  let v := dest w p W a
  have hv : v ∈ J := closed a (hk ▸ he)
  have hve : v ≠ e := hk ▸ dest_ne w p W rows a
  have eq : dest w p W b = v := by
    by_contra hn
    exact haway (hx _ (hk ▸ mem_copySupport p.circle Sigma.fst ⟨k,c⟩)
      (mixed_three w p W rows closed (a:=a) (b:=b) (hk ▸ he) (hk.trans hk'.symm) (Quotient.sound hrel) (Ne.symm hn)))
  have send (z : Slot w) (hz : copyOf z.1.1 = e) : dest w p W z = v := by
    rcases z with ⟨⟨u,t,d⟩,n⟩
    rcases two_blocks_exhaust (hk.trans hk'.symm) (hk.trans hz.symm) hne with rfl | rfl
    · exact full_if_meets w p W hp rows closed (hk ▸ he) v e hx (.inl hk) ⟨s,c,_,rfl⟩ t d n
    · exact full_if_meets w p W hp rows closed (hk' ▸ he) v e hx (.inl hk') ⟨s',c',_,eq⟩ t d n
  refine ⟨v,hv,hve,send,?_⟩
  rintro ⟨⟨m,t,d⟩,n⟩ hm
  have meet := (first_minimum_copy_full_target_tree w p W hp e v hve send hr).1 m hm
  exact full_if_meets w p W hp rows closed (hm ▸ hv) e e hx (.inr rfl) meet t d n

include hp rows in
/-- At the initial step an arbitrary original Wick witness has a separated
ear whose two confinement identities hold for that same witness. -/
theorem first_separated_ear_for_witness :
    ∃ e v : Fin 8, FirstSeparatedEar w p e v ∧
      (∀ a : Slot w, copyOf a.1.1 = e → dest w p W a = v) ∧
      (∀ a : Slot w, copyOf a.1.1 = v → dest w p W a = e) := by
  obtain ⟨e,i,_,ears⟩ := first_minimum_two_single_branch_copies w p hp
  obtain ⟨x,_,_,_,hx⟩ := ears e (Finset.mem_insert_self ..)
  have closed : FirstSurvivingCopies w p W Finset.univ := fun _ _ => Finset.mem_univ _
  have branch : FirstSurvivingBranch w p Finset.univ e x := by
    intro y hy hsize
    exact hx _ hy (by simpa only [Finset.inter_univ] using hsize)
  obtain ⟨v,_,hv,send,back⟩ := first_surviving_branch_reciprocal w p W hp rows closed (Finset.mem_univ e) branch
  exact ⟨e,v,⟨hp,rows,hv,W,send,back,x,hx⟩,send,back⟩

section Six
open private remaining_bounds liftOcc from roadmap.critical_first_pair_reduced_trace
open private inside from roadmap.critical_first_pair_gluing

private abbrev Rem := Fin (2*3*(0+2))

/-- The old label of a copy in the ordered twelve-tree exterior. -/
def firstSurvivingCopy (u v : Fin 8) (i : Fin 6) : Fin 8 :=
  copyOf (firstRemainingPosition u v (finProdFinEquiv (i,(0 : Fin 2))))

private theorem survivor_layout : ∀ u v : Fin 8, v ≠ u →
    Function.Injective (firstSurvivingCopy u v) ∧
    (∀ i : Rem, firstSurvivingCopy u v (copyOf i) = copyOf (firstRemainingPosition u v i)) ∧
    (∀ i : Fin 8, (∃ j, firstSurvivingCopy u v j = i) ↔ i ≠ u ∧ i ≠ v) := by
  unfold Function.Injective
  decide

/-- The original six copy labels left by a pair deletion. -/
def firstSixSurvivors (u v : Fin 8) := Finset.univ.filter (fun i => i ≠ u ∧ i ≠ v)

theorem first_six_survivors_card : ∀ u v : Fin 8, v ≠ u → (firstSixSurvivors u v).card = 6 := by decide

theorem first_six_survivors_closed (u v : Fin 8)
    (send : ∀ a : Slot w, copyOf a.1.1 = u → dest w p W a = v)
    (back : ∀ a : Slot w, copyOf a.1.1 = v → dest w p W a = u) :
    FirstSurvivingCopies w p W (firstSixSurvivors u v) := by
  intro a ha
  simp only [firstSixSurvivors,Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
  constructor
  · intro eq
    have hh := send _ eq
    change copyOf (W.mate (W.mate a)).1.1 = v at hh
    exact ha.2 (W.mate_involutive a ▸ hh)
  · intro eq
    have hh := back _ eq
    change copyOf (W.mate (W.mate a)).1.1 = u at hh
    exact ha.1 (W.mate_involutive a ▸ hh)

variable {u v : Fin 8} (h : FirstSeparatedEar w p u v)
private abbrev q := firstSixCopyPattern w p u v h
private abbrev up (a : CircleOccurrence (Shapes ((fun i => (w i).val) ∘ firstRemainingPosition u v))) :
    CircleOccurrence (T w) := liftOcc (a:=fun i => (T w i).circles) u v a
private def upClass (y : Quotient (q w p h).circle) : Quotient p.circle :=
  Quotient.map (up w (u:=u) (v:=v)) (fun _ _ hr => hr) y

private theorem up_inj : Function.Injective (upClass w p h) := by
  rintro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      exact fun hh => Quotient.sound (show p.circle.r (up w a) (up w b) from Quotient.exact hh)

private theorem up_support (y : Quotient (q w p h).circle) :
    (classCopies (q w p h).circle (fun a => copyOf a.1) y).image (firstSurvivingCopy u v) =
      supp w p (upClass w p h y) ∩ firstSixSurvivors u v := by
  obtain ⟨inj,layout,range⟩ := survivor_layout u v h.2.2.1
  ext z
  simp only [classCopies,Finset.mem_image,Finset.mem_inter,firstSixSurvivors,Finset.mem_univ,
    Finset.mem_filter,true_and]
  constructor
  · rintro ⟨j,⟨a,ha,rfl⟩,rfl⟩
    refine ⟨?_,(range _).mp ⟨_,rfl⟩⟩
    exact ⟨up w a,congrArg (upClass w p h) ha,(layout a.1).symm⟩
  · rintro ⟨⟨⟨k,c⟩,he,rfl⟩,hk⟩
    have ho : ¬inside u v k := fun h' => h'.elim hk.1 hk.2
    obtain ⟨j,rfl⟩ := ((remaining_bounds u v h.2.2.1).2.1 k).mpr ho
    let a : CircleOccurrence (Shapes ((fun i => (w i).val) ∘ firstRemainingPosition u v)) := ⟨j,c⟩
    exact ⟨copyOf j,⟨a,up_inj w p h he,rfl⟩,layout j⟩

/-- A literal six-copy branch lifts to the required branch hypothesis on
the original eight-copy pattern intersected with the surviving labels. -/
theorem first_six_branch_lifts (i : Fin 6) (x : Quotient (q w p h).circle)
    (hx : ∀ y, i ∈ classCopies (q w p h).circle (fun a => copyOf a.1) y →
      2 < (classCopies (q w p h).circle (fun a => copyOf a.1) y).card → y=x) :
    firstSurvivingCopy u v i ∈ firstSixSurvivors u v ∧
    ∃ z, FirstSurvivingBranch w p (firstSixSurvivors u v) (firstSurvivingCopy u v i) z := by
  obtain ⟨inj,layout,range⟩ := survivor_layout u v h.2.2.1
  have hin := (range _).mp ⟨i,rfl⟩
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hin⟩,upClass w p h x,?_⟩
  intro y hy hlarge
  simp only [supp,classCopies,Finset.mem_filter,Finset.mem_univ,true_and] at hy
  obtain ⟨⟨k,c⟩,hk,hi⟩ := hy
  have ho : ¬inside u v k := fun h' => h'.elim (fun e => hin.1 (hi.symm.trans e)) (fun e => hin.2 (hi.symm.trans e))
  obtain ⟨j,rfl⟩ := ((remaining_bounds u v h.2.2.1).2.1 k).mpr ho
  let a : CircleOccurrence (Shapes ((fun i => (w i).val) ∘ firstRemainingPosition u v)) := ⟨j,c⟩
  let a' := Quotient.mk (q w p h).circle a
  change upClass w p h a' = y at hk
  rw [←hk,←up_support w p h a',Finset.card_image_of_injective _ inj] at hlarge
  have hi' : copyOf j = i := inj ((layout j).trans hi)
  have hi'' : i ∈ classCopies (q w p h).circle (fun z => copyOf z.1) a' := by
    simpa only [classCopies,Finset.mem_filter,Finset.mem_univ,true_and] using
      (show ∃ z, Quotient.mk (q w p h).circle z = a' ∧ copyOf z.1 = i from ⟨a,rfl,hi'⟩)
  exact hk.symm.trans (congrArg (upClass w p h) (hx a' hi'' hlarge))

end Six
/-- Erasing both ends of a reciprocal pair preserves closure of the
remaining original slots. -/
theorem first_survivors_erase_pair {J : Finset (Fin 8)} (closed : FirstSurvivingCopies w p W J) {e v : Fin 8}
    (send : ∀ a : Slot w, copyOf a.1.1 = e → dest w p W a = v)
    (back : ∀ a : Slot w, copyOf a.1.1 = v → dest w p W a = e) :
    FirstSurvivingCopies w p W ((J.erase e).erase v) := by
  intro a ha
  simp only [Finset.mem_erase] at ha ⊢
  have out := first_six_survivors_closed w p W e v send back a
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha.2.1,ha.1⟩)
  obtain ⟨hne,hne'⟩ := (Finset.mem_filter.mp out).2
  exact ⟨hne',hne,closed a ha.2.2⟩

/-- On a closed final pair, row-disjointness excludes the only
alternative destination. -/
theorem first_last_two_reciprocal {J : Finset (Fin 8)} (size : J.card=2)
    (closed : FirstSurvivingCopies w p W J) (rows : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    ∃ e v : Fin 8, e ≠ v ∧ J = {e,v} ∧
      (∀ a : Slot w, copyOf a.1.1 = e → dest w p W a = v) ∧
      (∀ a : Slot w, copyOf a.1.1 = v → dest w p W a = e) := by
  obtain ⟨e,v,hev,eq⟩ := Finset.card_eq_two.mp size
  subst J
  have move {s t : Fin 8} (hJ : ({e,v}:Finset _)={s,t}) (z : Slot w) (hz : copyOf z.1.1 = s) :
      dest w p W z = t := by
    have src : copyOf z.1.1 ∈ ({e,v}:Finset _) := hJ ▸ (hz ▸ Finset.mem_insert_self ..)
    have dst := closed z src
    rw [hJ,Finset.mem_insert,Finset.mem_singleton] at dst
    exact dst.resolve_left (fun h => dest_ne w p W rows z (h.trans hz.symm))
  exact ⟨e,v,hev,rfl,fun z => move rfl z,fun z => move (Finset.pair_comm ..) z⟩

end EllipsoidFitting.Roadmap.ShortCollision
