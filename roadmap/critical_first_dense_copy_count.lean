import roadmap.critical_first_dense_copy_alignment
import roadmap.critical_first_confined_rows
import roadmap.critical_first_minimum_matchings

/-! # Counting dense row-sharing minima by the eight local alignments

Within each copy the reversed tree isomorphism fixes the relation at
every row and every nonouter column. Between copies only root rows and
outer columns can be identified. Their finite relation tables give a
dimension-independent price in the full matching budget.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private copy_eq_iff copy_trees_ne from roadmap.critical_first_copy_columns
open private external_of_mates from roadmap.critical_first_confined_rows
open private isoTargetEquiv from graph.backtrack_leading_covariance
private abbrev Pos := Fin (2*4*(0+2))
private abbrev Occ (n : Pos → ℕ) := Σ k, Fin (n k)
private abbrev A := copyFirstTree
private abbrev B := copySecondTree
private abbrev Isos (ts : Pos → DerivationTree) :=
  ∀ e : Fin 8, BipartiteShape.Iso (Shapes ts (A e)).transpose (Shapes ts (B e))

private def outer (ts : Pos → DerivationTree) (k : Pos) : Fin (Shapes ts k).circles :=
  if (finProdFinEquiv.symm k : Fin 8 × Fin 2).2=0 then (Shapes ts k).left else (Shapes ts k).right

private theorem outer_A (ts : Pos → DerivationTree) (e : Fin 8) : outer ts (A e)=(Shapes ts (A e)).left := by
  simp [outer,A,copyFirstTree]
  rfl

private theorem outer_B (ts : Pos → DerivationTree) (e : Fin 8) : outer ts (B e)=(Shapes ts (B e)).right := by
  simp [outer,B,copySecondTree]
  rfl

private theorem opposite (e : Fin 8) (k : Pos) (hk : copyOf k=e) :
    ∃ j : Pos, copyOf j=e ∧ j≠k := by
  rcases (copy_eq_iff _ _).mp hk with rfl|rfl
  · exact ⟨B e,(copy_eq_iff _ _).mpr (Or.inr rfl),(copy_trees_ne _).symm⟩
  · exact ⟨A e,(copy_eq_iff _ _).mpr (Or.inl rfl),copy_trees_ne _⟩

section Local
variable {ts : Pos → DerivationTree} {p q : TraceOverlapPattern (Shapes ts)} {e : Fin 8}
  {E : BipartiteShape.Iso (Shapes ts (A e)).transpose (Shapes ts (B e))}
  (h : FirstDenseAlignment ts p e E) (h' : FirstDenseAlignment ts q e E)
include h h'

private theorem rows_agree {i j : Pos} (hi : copyOf i=e) (hj : copyOf j=e) (ne : i≠j)
    (r : Fin (Shapes ts i).squares) :
    ∃ s : Fin (Shapes ts j).squares, p.square.r ⟨i,r⟩ ⟨j,s⟩ ∧ q.square.r ⟨i,r⟩ ⟨j,s⟩ := by
  rcases (copy_eq_iff _ _).mp hi with rfl|rfl <;> rcases (copy_eq_iff _ _).mp hj with rfl|rfl
  · exact (ne rfl).elim
  · exact ⟨E.square r,h.1 r,h'.1 r⟩
  · obtain ⟨s,rfl⟩ := E.square.surjective r
    exact ⟨s,p.square.symm (h.1 s),q.square.symm (h'.1 s)⟩
  · exact (ne rfl).elim

private theorem columns_agree {i j : Pos} (hi : copyOf i=e) (hj : copyOf j=e) (ne : i≠j)
    (c : Fin (Shapes ts i).circles) (hc : c≠outer ts i) :
    ∃ s : Fin (Shapes ts j).circles, p.circle.r ⟨i,c⟩ ⟨j,s⟩ ∧ q.circle.r ⟨i,c⟩ ⟨j,s⟩ := by
  rcases (copy_eq_iff _ _).mp hi with rfl|rfl <;> rcases (copy_eq_iff _ _).mp hj with rfl|rfl
  · exact (ne rfl).elim
  · rw [outer_A] at hc
    exact ⟨E.circle c,h.2 c hc,h'.2 c hc⟩
  · rw [outer_B] at hc
    obtain ⟨d,rfl⟩ := E.circle.surjective c
    have hd : d≠(Shapes ts (A e)).left := fun he => hc (he ▸ E.right)
    exact ⟨d,p.circle.symm (h.2 d hd),q.circle.symm (h'.2 d hd)⟩
  · exact (ne rfl).elim

end Local

private noncomputable def markedTable {n : Pos → ℕ} (r : Setoid (Occ n)) (mark : ∀ i, Fin (n i)) :
    Pos → Pos → Bool := fun i j => decide (r.r ⟨i,mark i⟩ ⟨j,mark j⟩)

private theorem reconstruct_on {n : Pos → ℕ} (r s : Setoid (Occ n)) (I : Fin 8 → Prop) (mark : ∀ i, Fin (n i))
    (inj : ∀ i a b, r.r ⟨i,a⟩ ⟨i,b⟩ → a=b)
    (table : markedTable r mark = markedTable s mark)
    (partner : ∀ (i j : Pos), I (copyOf i) → copyOf i=copyOf j → i≠j → ∀ a, a≠mark i →
      ∃ b : Fin (n j), r.r ⟨i,a⟩ ⟨j,b⟩ ∧ s.r ⟨i,a⟩ ⟨j,b⟩)
    (cross : ∀ a b : Occ n, I (copyOf a.1) → copyOf a.1≠copyOf b.1 → r.r a b → a.2=mark a.1)
    (a b : Occ n) (hi : I (copyOf a.1)) (hj : I (copyOf b.1)) (hab : r.r a b) : s.r a b := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  by_cases he : i=j
  · subst j
    rw [inj i a b hab]
  have onMark (ha : a=mark i) (hb : b=mark j) : s.r ⟨i,a⟩ ⟨j,b⟩ := by
    subst a
    subst b
    have hh := congrFun (congrFun table i) j
    exact of_decide_eq_true ((decide_eq_true hab).symm.trans hh).symm
  by_cases hcopy : copyOf i=copyOf j
  · by_cases ha : a=mark i
    · by_cases hb : b=mark j
      · exact onMark ha hb
      · obtain ⟨a',hra,hsa⟩ := partner j i hj hcopy.symm (Ne.symm he) b hb
        have eq : a'=a := inj i _ _ (r.trans (r.symm hra) (r.symm hab))
        exact eq ▸ s.symm hsa
    · obtain ⟨b',hrb,hsb⟩ := partner i j hi hcopy he a ha
      have eq : b'=b := inj j _ _ (r.trans (r.symm hrb) hab)
      exact eq ▸ hsb
  · exact onMark (cross _ _ hi hcopy hab) (cross _ _ hj (Ne.symm hcopy) (r.symm hab))

private theorem reconstruct {n : Pos → ℕ} (r s : Setoid (Occ n)) (mark : ∀ i, Fin (n i))
    (inj : ∀ i a b, r.r ⟨i,a⟩ ⟨i,b⟩ → a=b)
    (table : markedTable r mark = markedTable s mark)
    (partner : ∀ (i j : Pos), copyOf i=copyOf j → i≠j → ∀ a, a≠mark i →
      ∃ b : Fin (n j), r.r ⟨i,a⟩ ⟨j,b⟩ ∧ s.r ⟨i,a⟩ ⟨j,b⟩)
    (cross : ∀ a b : Occ n, copyOf a.1≠copyOf b.1 → r.r a b → a.2=mark a.1)  : r ≤ s :=
  fun a b => reconstruct_on r s (fun _ => True) mark inj table (fun i j _ => partner i j)
    (fun u v _ => cross u v) a b trivial trivial

section Supported
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev trees := fun i => (w i).val
private abbrev T := Shapes (trees w)
private abbrev Pat := TraceOverlapPattern (T w)
variable (p : Pat w) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
  (hex : ∀ e, (firstExternalSharedClasses p.square e).Nonempty)
  {E : Isos (trees w)} (hal : ∀ e, FirstDenseAlignment (trees w) p e (E e))

include hp hal in
private theorem cross_root (a b : SquareOccurrence (T w)) (hc : copyOf a.1≠copyOf b.1) (hr : p.square.r a b) :
    a.2=encodedRootRow (trees w) a.1 := by
  obtain ⟨j,hj,hne⟩ := opposite (copyOf a.1) a.1 rfl
  obtain ⟨s,hs,_⟩ := rows_agree (hal (copyOf a.1)) (hal _) rfl hj hne.symm a.2
  exact first_external_shared_row_is_root w p hp a ⟨j,s⟩ b hs hr hj.symm hne.symm hc.symm

include hp hal hex in
private theorem cross_outer (a b : CircleOccurrence (T w)) (hc : copyOf a.1≠copyOf b.1) (hr : p.circle.r a b) :
    a.2=outer (trees w) a.1 := by
  by_contra hin
  let e := copyOf (q:=4) a.1
  obtain ⟨j,hj,hne⟩ := opposite e a.1 rfl
  obtain ⟨c,hc',_⟩ := columns_agree (hal e) (hal e) rfl hj hne.symm a.2 hin
  have hmem := external_of_mates p.circle (a:=a) (b:=⟨j,c⟩) (z:=b) (e:=e) rfl hj hne
    (p.circle.symm hc') hc.symm (p.circle.symm hr)
  have wt := first_shared_interface_weight w p hp e
  have pos := Finset.card_pos.mpr (hex e)
  have colpos := Finset.card_pos.mpr (show (firstExternalSharedClasses p.circle e).Nonempty from ⟨_,hmem⟩)
  omega

private abbrev Tab := Pos → Pos → Bool
private noncomputable def code (p : Pat w) : Tab × Tab :=
  (markedTable p.square (encodedRootRow (trees w)),markedTable p.circle (outer (trees w)))

private theorem reconstruct_dense {p q : Pat w} (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hq : q ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (he : ∀ e, (firstExternalSharedClasses p.square e).Nonempty) (hf : ∀ e, (firstExternalSharedClasses q.square e).Nonempty)
    {E : Isos (trees w)} (hal : ∀ e, FirstDenseAlignment (trees w) p e (E e))
    (hbl : ∀ e, FirstDenseAlignment (trees w) q e (E e)) (tab : code w p = code w q) : p=q := by
  have part (p q : Pat w) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
      (he : ∀ e, (firstExternalSharedClasses p.square e).Nonempty)
      (hal : ∀ e, FirstDenseAlignment (trees w) p e (E e)) (hbl : ∀ e, FirstDenseAlignment (trees w) q e (E e))
      (tab : code w p = code w q) : p.square ≤ q.square ∧ p.circle ≤ q.circle := by
    refine ⟨reconstruct p.square q.square _ p.square_injective (congrArg Prod.fst tab) ?_ (cross_root w p hp hal),
      reconstruct p.circle q.circle _ p.circle_injective (congrArg Prod.snd tab) ?_ (cross_outer w p hp he hal)⟩
    · exact fun i _ h hne a _ => rows_agree (hal _) (hbl _) rfl h.symm hne a
    · exact fun i _ h hne a ha => columns_agree (hal _) (hbl _) rfl h.symm hne a ha
  have hu := part p q hp he hal hbl tab
  have hv := part q p hq hf hbl hal tab.symm
  have hs := le_antisymm hu.1 hv.1
  have hc := le_antisymm hu.2 hv.2
  cases p
  cases q
  congr

end Supported

private noncomputable def pairOrder : Equiv.Perm Pos := Equiv.ofBijective (Fin.append A B) (by decide)

private theorem iso_budget (ts : Pos → DerivationTree) :
    Fintype.card (Isos ts) ≤ firstMatchingBudget ts := by
  apply le_trans _ (Finset.single_le_sum (f:=fun e : Equiv.Perm Pos => firstHalfIsoBudget (ts ∘ e))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ pairOrder))
  rw [Fintype.card_pi]
  unfold firstHalfIsoBudget
  apply Finset.prod_le_prod (fun i _ => ?_)
  have ha : pairOrder (Fin.castAdd 8 i) = A i := Fin.append_left _ _ _
  have hb : pairOrder (Fin.natAdd 8 i) = B i := Fin.append_right _ _ _
  simp only [Function.comp_apply,ha,hb]
  let S := Shapes ts (A i)
  let T := Shapes ts (B i)
  change Fintype.card (BipartiteShape.Iso S.transpose T) ≤ Fintype.card (BipartiteShape.Iso S T)
  rw [BipartiteShape.Iso.card_comm S.transpose T,BipartiteShape.Iso.card_comm S T]
  exact (Fintype.card_congr (isoTargetEquiv (τ:=T) ((Cactus.encode (ts (A i))).transposeIso
    (Cactus.encode_boundarySymmetric _)))).ge

/-- The number of all-dense patterns is bounded by a constant times the
within-copy summand of the original sixteen-tree matching budget. -/
theorem first_dense_copies_count {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
    (F : Finset (Pat w)) (hmin : ∀ p∈F, p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hall : ∀ p∈F, ∀ e, (firstExternalSharedClasses p.square e).Nonempty ∧
      ∃ E, FirstDenseAlignment (trees w) p e E) :
    F.card ≤ 2^512*firstMatchingBudget (trees w) := by
  let align (p : F) (e : Fin 8) := ((hall p.val p.property e).2).choose
  have good (p : F) (e : Fin 8) := ((hall p.val p.property e).2).choose_spec
  let enc (p : F) : Isos (trees w) × (Tab × Tab) := (align p,code w p.val)
  have inj : Function.Injective enc := by
    intro p q eq
    have he : align p=align q := congrArg Prod.fst eq
    have ht := congrArg (fun t : Isos (trees w) × (Tab × Tab) => t.2) eq
    apply Subtype.ext
    exact reconstruct_dense w (hmin p.val p.property) (hmin q.val q.property)
      (fun i => (hall p.val p.property i).1) (fun i => (hall q.val q.property i).1)
      (E:=align p) (good p) (by rw [he]; exact good q) ht
  have bound := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_prod,Fintype.card_coe] at bound
  have hc : Fintype.card (Tab × Tab) = 2^512 := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [←pow_mul,←pow_add]
  rw [hc,Nat.mul_comm] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (iso_budget _))

/-- Bare-word form, for use in the signed matching-budget estimate. -/
theorem first_dense_copies_bare_count (ts : Pos → DerivationTree)
    (F : Finset (TraceOverlapPattern (Shapes ts))) (hmin : ∀ p∈F, p ∈ minimumNativePatterns (q:=4) (n:=0) ts)
    (hall : ∀ p∈F, ∀ e, (firstExternalSharedClasses p.square e).Nonempty ∧
      ∃ E, FirstDenseAlignment ts p e E) :
    F.card ≤ 2^512*firstMatchingBudget ts := by
  let U := Finset.univ.image ts
  let f : DerivationTree →₀ ℝ := Finsupp.indicator U (fun _ _ => 1)
  have hs (i : Pos) : ts i ∈ f.support := by
    apply Finsupp.mem_support_iff.mpr
    change Finsupp.indicator U _ (ts i) ≠ 0
    rw [Finsupp.indicator_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩ : ts i ∈ U)]
    exact one_ne_zero
  exact first_dense_copies_count (fun i => (⟨ts i,hs i⟩ : f.support)) F hmin hall

end EllipsoidFitting.Roadmap.ShortCollision
