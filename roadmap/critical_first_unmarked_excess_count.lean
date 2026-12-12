import roadmap.critical_first_generated_excess_window

/-! # Removing the eight collision choices from the generator count

Choose one Wick witness per generator, minimizing the number of distinct equivalence
relations forced by mates and trace seams at each original deficit. Over any fixed quotient,
one row or column contact per copy recovers the generator. Their joint alphabet
has size at most ten to the eighth times the product of the sixteen tree costs,
which is exactly the tree factor in the cost-weighted matching budget. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision MinimalMarkedWick HorizontalInterval
open private noMarks noMarks_realized from roadmap.critical_nonback_deficit_mass
private abbrev Trees := Fin 16 → DerivationTree
private abbrev Pat (ts : Trees) := TraceOverlapPattern (Shapes ts)
private abbrev A := copyFirstTree
private abbrev B := copySecondTree
private abbrev Contact (ts : Trees) (e : Fin 8) :=
  (Fin (Shapes ts (A e)).squares × Fin (Shapes ts (B e)).squares) ⊕
    (Fin (Shapes ts (A e)).circles × Fin (Shapes ts (B e)).circles)
private abbrev Book (ts : Trees) := (e : Fin 8) → Contact ts e
private def mark {ts : Trees} (e : Fin 8) : Contact ts e → LiteralCollisionMark (Shapes ts)
  | .inl (a,b) => .inl (⟨A e,a⟩,⟨B e,b⟩)
  | .inr (a,b) => .inr (⟨A e,a⟩,⟨B e,b⟩)

private theorem book_card (ts : Trees) : Fintype.card (Book ts) ≤ 10^8*∏ i, (ts i).cost := by
  let cost (e : Fin 8) := (ts (A e)).cost*(ts (B e)).cost
  have pair (e : Fin 8) : Fintype.card (Contact ts e) ≤ 10*cost e := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
    simp only [Fintype.card_fin]
    have sq (i) : (Shapes ts i).squares = (ts i).cost := Cactus.encode_squares _
    have ci (i) : (Shapes ts i).circles = 2*(ts i).cost+1 := Cactus.encode_circles _
    rw [sq,sq,ci,ci]
    let a := (ts (A e)).cost
    let b := (ts (B e)).cost
    have ha : 1 ≤ a := (ts (A e)).cost_pos
    have hb : 1 ≤ b := (ts (B e)).cost_pos
    change a*b+(2*a+1)*(2*b+1) ≤ 10*(a*b)
    exact (Nat.add_le_add_left (Nat.mul_le_mul (show 2*a+1 ≤ 3*a by omega) (show 2*b+1 ≤ 3*b by omega)) _).trans_eq (by ring)
  have eqn : (∏ e, cost e) = ∏ i, (ts i).cost := by
    rw [←Equiv.prod_comp (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16) (fun i : Fin 16 => (ts i).cost),Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two]; rfl
  rw [Fintype.card_pi]
  exact (Finset.prod_le_prod (fun e _ => pair e)).trans_eq (by rw [Finset.prod_mul_distrib,eqn]; simp)

private abbrev Valid {ts : Trees} (p : Pat ts) (book : Book ts) :=
  ∀ e, (mark e (book e)).RealizedIn p (A e) (B e) (B e)

private theorem exists_book {ts : Trees} {p : Pat ts} (hp : p ∈ firstLivePatterns ts) :
    ∃ book : Book ts, Valid p book := by
  have adj : ∀ e : Fin 8, A e < B e := by decide
  have one (e : Fin 8) : ∃ a : Contact ts e, (mark e a).RealizedIn p (A e) (B e) (B e) := by
    have h := ((recoveredPatternSector_iff_trace ..).mp (Finset.mem_filter.mp hp).2.1 e).1
    change PairNonfresh p (A e) (B e) at h
    rcases h with ⟨a,b,h⟩|⟨a,b,h,ne⟩
    · exact ⟨.inl (a,b),rfl,adj e,le_rfl,h⟩
    · exact ⟨.inr (a,b),rfl,adj e,le_rfl,h,ne.imp_right Or.inr⟩
  exact ⟨fun e => (one e).choose,fun e => (one e).choose_spec⟩

/-- Quotient forced by the trace seams and the given Wick mates, with no
copy contacts or identifications inherited from the original relations. -/
noncomputable def firstUnmarkedWickQuotient {ts : Trees} {p : Pat ts} (W : OverlapWickWitness p) : Pat ts :=
  pattern W (noMarks ts) (noMarks_realized ts p)

private theorem reconstruct {ts : Trees} {p q : Pat ts} (hp : p ∈ firstPrimitiveIn (firstLivePatterns ts))
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    {book : Book ts} (hbook : Valid p book) (hq : Valid q book)
    (same : firstUnmarkedWickQuotient W = firstUnmarkedWickQuotient V) : FirstPatternRefines p q := by
  have inCopy : ∀ (e : Fin 8) (i : Fin 16), A e ≤ i → i ≤ B e → copyOf (q:=4) i=e := by decide
  let M := marksOfIntervals (copyOf (q:=4)) A B B (fun e => mark e (book e)) hbook inCopy
  have hM : M.Realized p := marksOfIntervals_realized
  have qM : M.Realized q := marksOfIntervals_realized (hmark:=hq) (hcopy:=inCopy)
  have eqn := first_live_primitive_generated hp W M hM (fun e => marksOfIntervals_marks_interval e)
  have ref : FirstPatternRefines (firstUnmarkedWickQuotient V) q := pattern_le_original ..
  rw [←same] at ref
  rw [←eqn]
  exact pattern_le_of_generators W M hM q
    (fun a => ref.1 (Relation.EqvGen.rel _ _ (SquareStep.mate a)))
    (fun a => ref.2 (Relation.EqvGen.rel _ _ (CircleStep.mate a))) qM

/-- A cover may choose any one witness for each generator in its stratum. -/
def FirstUnmarkedWickCover {ts : Trees} (F I : Finset (Pat ts)) : Prop :=
  ∀ p ∈ F, ∃ W : OverlapWickWitness p, firstUnmarkedWickQuotient W ∈ I

/-- The least number of distinct unmarked quotients covering this finite family. -/
noncomputable def firstUnmarkedCoverCount {ts : Trees} (F : Finset (Pat ts)) : ℕ :=
  if h : ∃ n : ℕ, ∃ I, FirstUnmarkedWickCover F I ∧ I.card=n then Nat.find h else 0

theorem first_unmarked_cover_count_le {ts : Trees} {F I : Finset (Pat ts)} (h : FirstUnmarkedWickCover F I) :
    firstUnmarkedCoverCount F ≤ I.card := by
  have witness : ∃ J, FirstUnmarkedWickCover F J ∧ J.card=I.card := ⟨I,h,rfl⟩
  rw [firstUnmarkedCoverCount,dite_eq_left (show ∃ n, ∃ J, FirstUnmarkedWickCover F J ∧ J.card=n from ⟨_,witness⟩)]
  exact Nat.find_min' _ witness

/-- Wordwise cardinality bound after optimizing the witness choices. -/
theorem first_unmarked_generator_card (ts : Trees) (F : Finset (Pat ts))
    (live : F ⊆ firstPrimitiveIn (firstLivePatterns ts)) :
    F.card ≤ (10^8*∏ i, (ts i).cost)*firstUnmarkedCoverCount F := by
  have possible : ∃ n : ℕ, ∃ I, FirstUnmarkedWickCover F I ∧ I.card=n := by
    refine ⟨_,Finset.univ,?_,rfl⟩
    intro p hp
    obtain ⟨W⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp (live hp)).1).2.2
    exact ⟨W,Finset.mem_univ _⟩
  obtain ⟨I,cover,card⟩ := Nat.find_spec possible
  have pick (p : F) := exists_book (Finset.mem_filter.mp (live p.property)).1
  let wick (p : F) := (cover p.val p.property).choose
  let code (p : F) : Book ts × I := ⟨(pick p).choose,⟨firstUnmarkedWickQuotient (wick p),(cover p.val p.property).choose_spec⟩⟩
  have inj : Function.Injective code := by
    intro p q eq
    have same := congrArg (fun z : Book ts × I => z.2.val) eq
    have books : (pick p).choose=(pick q).choose := congrArg Prod.fst eq
    have pq := reconstruct (live p.property) (wick p) (wick q) (pick p).choose_spec (books.symm ▸ (pick q).choose_spec) same
    have qp := reconstruct (live q.property) (wick q) (wick p) (pick q).choose_spec (books ▸ (pick p).choose_spec) same.symm
    exact Subtype.ext (traceOverlapPattern_ext (le_antisymm pq.1 qp.1) (le_antisymm pq.2 qp.2))
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_coe,card] at h
  rw [firstUnmarkedCoverCount,dite_eq_left possible]
  exact h.trans (Nat.mul_le_mul_right _ (book_card ts))

private noncomputable abbrev gap (ts : Trees) (p : Pat ts) := (dimensionDeficit ts p).toNat-5

/-- Count distinct unmarked quotients once per original deficit, with its
original matching discount. -/
noncomputable def firstUnmarkedExcessWeight {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (w : Fin 16 → f.support) : ℝ :=
  let ts := fun i => (w i).val
  let F := firstGeneratedExcessResidual ε d T w
  ∑ j ∈ F.image (gap ts), ((2:ℝ)^68/d)^j *
    (firstUnmarkedCoverCount (F.filter (fun p => gap ts p=j)):ℝ)

/-- Summing the eight contacts consumes exactly the available product of tree
costs. This holds for every dimension and includes every positive deficit. -/
theorem first_generated_excess_weight_le_unmarked (ε : ℝ) (d T : ℕ) {f : DerivationTree →₀ ℝ}
    (w : Fin 16 → f.support) :
    (∑ p ∈ firstGeneratedExcessResidual ε d T w, firstExcessMatchingWeight d (fun i => (w i).val) p) ≤
      ((10^8:ℕ):ℝ)*(∏ i, ((w i).val.cost:ℝ))*firstUnmarkedExcessWeight ε d T w := by
  let ts := fun i => (w i).val
  let F := firstGeneratedExcessResidual ε d T w
  let α := (2:ℝ)^68/d
  let K : ℕ := 10^8*∏ i, (ts i).cost
  have hK : (K:ℝ) = ((10^8:ℕ):ℝ)*(∏ i, ((w i).val.cost:ℝ)) := by dsimp only [K,ts]; rw [Nat.cast_mul,Nat.cast_prod]
  change (∑ p ∈ F, α^(gap ts p)) ≤ _
  rw [←Finset.sum_fiberwise_of_maps_to (s:=F) (t:=F.image (gap ts)) (g:=gap ts)
    (fun p hp => Finset.mem_image_of_mem _ hp),←hK]
  unfold firstUnmarkedExcessWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let G := F.filter (fun p => gap ts p=j)
  have card := first_unmarked_generator_card ts G (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hc : (G.card:ℝ) ≤ (K:ℝ)*(firstUnmarkedCoverCount G:ℝ) := by exact_mod_cast card
  change (∑ p ∈ G, α^(gap ts p)) ≤ (K:ℝ)*(α^j*(firstUnmarkedCoverCount G:ℝ))
  rw [Finset.sum_congr rfl (fun p hp => congrArg (α^·) (Finset.mem_filter.mp hp).2),Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by dsimp [α]; positivity)).trans_eq (by ring)

end EllipsoidFitting.Roadmap.ProfileEscape
