import roadmap.critical_first_minimum_coarsenings

/-! # Splitting the row and column classes of a minimum before coarsening

Every quotient class has at most one occurrence in each of the sixteen
trees. A fixed table on tree positions therefore records its entire
partition after a split. Only classes that actually split need a table,
and each such class costs one original address. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open MinimalMarkedWick
open private pool_le from roadmap.critical_nonback_deficit_mass

private abbrev Pos := Fin 16
private abbrev Trees := Pos → DerivationTree
private abbrev Pat (ts : Trees) := TraceOverlapPattern (Shapes ts)
private abbrev Table := Pos → Pos → Bool
private abbrev Codes {α : Type} (b : Setoid α) (s : ℕ) := BoundedExceptionalSubset (Quotient b × Table) s
private noncomputable def tableFactor := Nat.card Table + 1
private def X (ts : Trees) := 64*(1+∑ i,(ts i).cost)

private def decodes {α : Type} (b : Setoid α) (idx : α → Pos) {s : ℕ} (D : Codes b s) (a c : α) : Prop :=
  b.r a c ∧ ∀ t ∈ D.val, t.1 = Quotient.mk b a → t.2 (idx a) (idx c) = true

private theorem refinement_table {α : Type} [Fintype α] (b q : Setoid α) (idx : α → Pos)
    (inj : ∀ a c, b.r a c → idx a=idx c → a=c) (le : q ≤ b) {s : ℕ}
    (budget : Nat.card (Quotient q) ≤ Nat.card (Quotient b)+s) :
    ∃ D : Codes b s, ∀ a c, q.r a c ↔ decodes b idx D a c := by
  let : Fintype (Quotient q) := Fintype.ofFinite _
  let : Fintype (Quotient b) := Fintype.ofFinite _
  let g := quotientProjection le
  have onto := quotientProjection_surjective le
  let U := ExcessAnchors.support g onto
  let bad := U.image g
  let tab (x : Quotient b) : Table := fun i j => decide (∃ u v, Quotient.mk b u=x ∧
    Quotient.mk b v=x ∧ idx u=i ∧ idx v=j ∧ q.r u v)
  let D := bad.image fun x => (x,tab x)
  have size : D.card ≤ s :=
    Finset.card_image_le.trans (Finset.card_image_le.trans ((ExcessAnchors.support_card g onto).le.trans (by omega)))
  refine ⟨⟨D,size⟩,fun a c => ?_⟩
  let x := Quotient.mk b a
  constructor
  · intro h
    refine ⟨le h,?_⟩
    rintro t ht hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht
    change y=x at hx
    subst y
    exact decide_eq_true ⟨a,c,rfl,(Quotient.sound (le h)).symm,rfl,rfl,h⟩
  · rintro ⟨base,h⟩
    have hc : Quotient.mk b c = x := (Quotient.sound base).symm
    by_cases split : x ∈ bad
    · have ht := h (x,tab x) (Finset.mem_image_of_mem _ split) rfl
      obtain ⟨u,v,hu,hv,iu,iv,uv⟩ := of_decide_eq_true ht
      exact (inj u a (Quotient.exact hu) iu) ▸ (inj v c (Quotient.exact (hv.trans hc.symm)) iv) ▸ uv
    · have fixed (u : Quotient q) (hu : g u=x) : ExcessAnchors.anchor g onto u=u := by
        by_contra hn
        apply split (Finset.mem_image.mpr ⟨u,?_,hu⟩)
        simpa only [U,ExcessAnchors.support,Finset.mem_filter,Finset.mem_univ,true_and] using hn
      exact Quotient.exact ((fixed (Quotient.mk q a) rfl).symm.trans
        (((ExcessAnchors.anchor_eq_iff g onto (Quotient.mk q a) (Quotient.mk q c)).mpr hc.symm).trans (fixed (Quotient.mk q c) hc)))

/-- The intermediate trace pattern is obtained by splitting the original
row and column partitions. Its two class-count increments are bounded
separately. -/
noncomputable def firstPatternSplits {ts : Trees} (b : Pat ts) (s c : ℕ) :=
  Finset.univ.filter fun q : Pat ts => q.square ≤ b.square ∧ q.circle ≤ b.circle ∧
    Nat.card (Quotient q.square) ≤ Nat.card (Quotient b.square)+s ∧
    Nat.card (Quotient q.circle) ≤ Nat.card (Quotient b.circle)+c

private theorem positional_inj {n : Pos → ℕ} (b : Setoid (Σ i, Fin (n i)))
    (h : ∀ i a c, b.r ⟨i,a⟩ ⟨i,c⟩ → a=c) (a c : Σ i, Fin (n i)) (rel : b.r a c) (hi : a.1=c.1) : a=c := by
  rcases a with ⟨i,x⟩
  rcases c with ⟨j,y⟩
  change i=j at hi
  subst j
  exact congrArg (Sigma.mk i) (h i x y rel)

theorem first_pattern_splits_card (ts : Trees) (b : Pat ts) (s c : ℕ) :
    (firstPatternSplits b s c).card ≤ (tableFactor*X ts)^(s+c) := by
  let F := firstPatternSplits b s c
  have codes (q : F) : ∃ sr : Codes b.square s, ∃ sc : Codes b.circle c,
      (∀ a d, q.val.square.r a d ↔ decodes b.square Sigma.fst sr a d) ∧
      ∀ a d, q.val.circle.r a d ↔ decodes b.circle Sigma.fst sc a d := by
    obtain ⟨hr,hc,sr,sc⟩ := (Finset.mem_filter.mp q.property).2
    obtain ⟨u,hu⟩ := refinement_table b.square q.val.square Sigma.fst (positional_inj _ b.square_injective) hr sr
    obtain ⟨v,hv⟩ := refinement_table b.circle q.val.circle Sigma.fst (positional_inj _ b.circle_injective) hc sc
    exact ⟨u,v,hu,hv⟩
  choose row col spec using codes
  let enc (q : F) := (row q,col q)
  have injective : Function.Injective enc := by
    intro p q same
    have hs : row p = row q := congrArg Prod.fst same
    have hc : col p = col q := congrArg Prod.snd same
    apply Subtype.ext
    apply traceOverlapPattern_ext
    · exact Setoid.ext fun a d => ((spec p).1 a d).trans (hs ▸ ((spec q).1 a d).symm)
    · exact Setoid.ext fun a d => ((spec p).2 a d).trans (hc ▸ ((spec q).2 a d).symm)
  have pool := (pooledClass_card_le_occurrencePool b).trans (pool_le ts)
  simp only [PooledClass,Nat.card_sum] at pool
  change Nat.card (Quotient b.square) + Nat.card (Quotient b.circle) ≤ 4*(∑ i : Pos, (ts i).cost) at pool
  have cap {α : Type} [Fintype α] (r : Setoid α) [Fintype (Quotient r)] (n : ℕ)
      (small : Nat.card (Quotient r)+1 ≤ X ts) :
      Nat.card (Codes r n) ≤ (tableFactor*X ts)^n := by
    apply (card_boundedExceptionalSubset_le n).trans
    apply Nat.pow_le_pow_left
    rw [Fintype.card_prod,←Nat.card_eq_fintype_card (α:=Quotient r)]
    rw [←Nat.card_eq_fintype_card (α:=Table)]
    have factor (m n : ℕ) : m*n+1 ≤ (n+1)*(m+1) := by nlinarith
    exact (factor _ _).trans (Nat.mul_le_mul_left _ small)
  have h := Nat.card_le_card_of_injective enc injective
  rw [Nat.card_prod] at h
  rw [←Nat.card_eq_finsetCard,pow_add]
  apply h.trans (Nat.mul_le_mul (cap _ _ ?_) (cap _ _ ?_)) <;> unfold X <;> omega


/-- At most s additional row classes and c additional column classes
may be created before any number of identifications in the same word. -/
noncomputable def firstSplitMinimumCoarsenings (ts : Trees) (s c : ℕ) :=
  Finset.univ.filter fun p : Pat ts => ∃ b ∈ minimumNativePatterns (q:=4) (n:=0) ts,
    ∃ a ∈ firstPatternSplits b s c, a.square ≤ p.square ∧ a.circle ≤ p.circle

private theorem base_deficit {ts : Trees} {b a : Pat ts} {s c : ℕ} (h : a ∈ firstPatternSplits b s c) :
    dimensionDeficit ts b ≤ dimensionDeficit ts a + (2*s+c : ℕ) := by
  obtain ⟨_,_,hr,hc⟩ := (Finset.mem_filter.mp h).2
  unfold dimensionDeficit
  omega

/-- Two addresses per final merge and one address per preliminary split.
A row split can permit two extra final column merges, while a column
split can permit one. -/
theorem first_excess_split_minimum_coarsenings_card (ts : Trees) (j s c : ℕ) :
    ((firstSplitMinimumCoarsenings ts s c).filter (fun p => dimensionDeficit ts p ≤ (5+j:ℕ))).card ≤
      (minimumNativePatterns (q:=4) (n:=0) ts).card * tableFactor^(s+c) *
        (64*(1+∑ i,(ts i).cost))^(2*(1+j)+5*s+3*c) := by
  let B := minimumNativePatterns (q:=4) (n:=0) ts
  let e := 1+j+2*s+c
  let ext (a : Pat ts) := Finset.univ.filter (fun p : Pat ts =>
    a.square ≤ p.square ∧ a.circle ≤ p.circle ∧ dimensionDeficit ts p ≤ dimensionDeficit ts a+(e:ℤ))
  let fam (b : Pat ts) := (firstPatternSplits b s c).biUnion ext
  have cover : (firstSplitMinimumCoarsenings ts s c).filter (fun p => dimensionDeficit ts p ≤ (5+j:ℕ)) ⊆ B.biUnion fam := by
    intro p hp
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hp
    obtain ⟨b,hb,a,ha,hs,hc⟩ := (Finset.mem_filter.mp hm).2
    have h₀ := (Finset.mem_filter.mp hb).2.1
    have h₁ := base_deficit ha
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_biUnion.mpr ⟨a,ha,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hc,by dsimp only [e]; omega⟩⟩⟩
  have one (b : Pat ts) : (fam b).card ≤ (tableFactor*X ts)^(s+c)*(X ts)^(2*e) := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _a ∈ firstPatternSplits b s c, (X ts)^(2*e) :=
        Finset.sum_le_sum (fun a _ => first_pattern_coarsenings_card ts a e)
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (first_pattern_splits_card ts b s c)
  apply ((Finset.card_le_card cover).trans Finset.card_biUnion_le).trans
  calc
    _ ≤ ∑ _b ∈ B, (tableFactor*X ts)^(s+c)*(X ts)^(2*e) := Finset.sum_le_sum (fun b _ => one b)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_pow,mul_assoc (tableFactor^(s+c)),←pow_add,
        show s+c+2*e = 2*(1+j)+5*s+3*c by dsimp only [e]; omega]
      exact (Nat.mul_assoc ..).symm

/-- Intersecting both equivalence relations gives the coarsest common refinement
of two trace patterns. Every required trace seam belongs to the intersection. -/
def firstCommonRefinement {ts : Trees} (b p : Pat ts) : Pat ts where
  square := b.square ⊓ p.square
  circle := b.circle ⊓ p.circle
  square_injective := fun i a c h => b.square_injective i a c h.1
  circle_injective := fun i a c h => b.circle_injective i a c h.1
  trace_boundary := fun i => ⟨b.trace_boundary i,p.trace_boundary i⟩

private noncomputable abbrev rows {ts : Trees} (p : Pat ts) := Nat.card (Quotient p.square)
private noncomputable abbrev cols {ts : Trees} (p : Pat ts) := Nat.card (Quotient p.circle)
private noncomputable def increases {ts : Trees} (b p : Pat ts) :=
  let q := firstCommonRefinement b p
  (rows q-rows b)+(cols q-cols b)

/-- The total split count bounds the number of class tables. Charging each
actual final merge once adds twice the net increase in row classes to three
times the split count, with a credit when the target has fewer rows. -/
noncomputable def firstSplitPrice {ts : Trees} (b p : Pat ts) : ℕ :=
  let a := increases b p
  max a (3*a+2*rows p-2*rows b)

/-- All patterns affordable from a minimum within r extra address powers. -/
noncomputable def firstAffordableSplitCoarsenings (ts : Trees) (r : ℕ) :=
  Finset.univ.filter fun p : Pat ts =>
    ∃ b ∈ minimumNativePatterns (q:=4) (n:=0) ts, firstSplitPrice b p ≤ r

/-- The two intersection ranks and the observed row rank determine affordability. -/
theorem first_mem_affordableSplit_iff (ts : Trees) (p : Pat ts) (r : ℕ) :
    p ∈ firstAffordableSplitCoarsenings ts r ↔
      ∃ b ∈ minimumNativePatterns (q:=4) (n:=0) ts, firstSplitPrice b p ≤ r := by
  simp only [firstAffordableSplitCoarsenings,Finset.mem_filter,Finset.mem_univ,true_and]

theorem firstAffordableSplitCoarsenings_mono (ts : Trees) {r t : ℕ} (h : r ≤ t) :
    firstAffordableSplitCoarsenings ts r ⊆ firstAffordableSplitCoarsenings ts t := by
  intro p hp
  obtain ⟨b,hb,price⟩ := (first_mem_affordableSplit_iff ..).mp hp
  exact (first_mem_affordableSplit_iff ..).mpr ⟨b,hb,price.trans h⟩

/-- Zero preliminary splits cover every direct coarsening of a native minimum. -/
theorem firstMinimumCoarsenings_subset_affordableSplit (ts : Trees) (r : ℕ) :
    firstMinimumCoarsenings ts ⊆ firstAffordableSplitCoarsenings ts r := by
  intro p hp
  obtain ⟨b,hb,hr,hc⟩ := (Finset.mem_filter.mp hp).2
  apply (first_mem_affordableSplit_iff ..).mpr
  refine ⟨b,hb,?_⟩
  have row := quotient_card_antitone hr
  simp only [firstSplitPrice,increases,firstCommonRefinement,rows,cols,inf_eq_left.mpr hr,
    inf_eq_left.mpr hc,Nat.sub_self,Nat.zero_add,Nat.mul_zero]
  omega

/-- Further identifications preserve all previously affordable bases. -/
theorem firstAffordableSplitCoarsenings_of_refines {ts : Trees} {p q : Pat ts} {r : ℕ}
    (hp : p ∈ firstAffordableSplitCoarsenings ts r) (hr : p.square ≤ q.square) (hc : p.circle ≤ q.circle) :
    q ∈ firstAffordableSplitCoarsenings ts r := by
  obtain ⟨b,hb,price⟩ := (first_mem_affordableSplit_iff ..).mp hp
  apply (first_mem_affordableSplit_iff ..).mpr
  refine ⟨b,hb,?_⟩
  have a : rows (firstCommonRefinement b q) ≤ rows (firstCommonRefinement b p) :=
    quotient_card_antitone (le_inf inf_le_left (inf_le_right.trans hr))
  have c : cols (firstCommonRefinement b q) ≤ cols (firstCommonRefinement b p) :=
    quotient_card_antitone (le_inf inf_le_left (inf_le_right.trans hc))
  have u : rows q ≤ rows p := quotient_card_antitone hr
  dsimp only [firstSplitPrice,increases] at price ⊢
  omega

/-- The earlier 5s+3c allowance always applies. With no net increase in
row classes, s+c splits cost at most three address powers each. -/
theorem first_split_price_bounds {ts : Trees} {b p a : Pat ts} {s c : ℕ}
    (split : a ∈ firstPatternSplits b s c) (hr : a.square ≤ p.square) (hc : a.circle ≤ p.circle) :
    firstSplitPrice b p ≤ 5*s+3*c ∧
      (rows p ≤ rows b → firstSplitPrice b p ≤ 3*(s+c)) := by
  obtain ⟨ar,ac,rs,cs⟩ := (Finset.mem_filter.mp split).2
  have qr : rows (firstCommonRefinement b p) ≤ rows a := quotient_card_antitone (le_inf ar hr)
  have qc : cols (firstCommonRefinement b p) ≤ cols a := quotient_card_antitone (le_inf ac hc)
  have pr : rows p ≤ rows a := quotient_card_antitone hr
  change rows a ≤ rows b+s at rs
  change cols a ≤ cols b+c at cs
  dsimp only [firstSplitPrice,increases]
  omega

private theorem rank_cost {ts : Trees} (b p : Pat ts) :
    let q := firstCommonRefinement b p
    ((increases b p+2*extraClassLoss q p : ℕ):ℤ) =
      2*(dimensionDeficit ts p-dimensionDeficit ts b)+3*(increases b p:ℤ)+2*((rows p:ℤ)-rows b) := by
  let q := firstCommonRefinement b p
  have hr : rows b ≤ rows q := quotient_card_antitone inf_le_left
  have hc : cols b ≤ cols q := quotient_card_antitone inf_le_left
  have rr : rows p ≤ rows q := quotient_card_antitone inf_le_right
  have rc : cols p ≤ cols q := quotient_card_antitone inf_le_right
  change ((increases b p+2*((rows q-rows p)+(cols q-cols p)) : ℕ):ℤ) = _
  dsimp only [increases,dimensionDeficit]
  dsimp only [q,rows,cols] at *
  omega

/-- The dimension-independent constant grows only exponentially with the
number of extra addresses. Thus the preliminary split allowance can rise
with the observed deficit. -/
theorem first_excess_affordable_split_coarsenings_uniform :
    ∃ H : ℕ, 0 < H ∧ ∀ (r : ℕ) (ts : Trees) (j : ℕ),
      ((firstAffordableSplitCoarsenings ts r).filter (fun p => dimensionDeficit ts p ≤ (5+j:ℕ))).card ≤
        (H^(r+1)*(64*(1+∑ i,(ts i).cost))^r*(minimumNativePatterns (q:=4) (n:=0) ts).card) *
          (64*(1+∑ i,(ts i).cost))^(2*(1+j)) := by
  let Q := 4*tableFactor
  have pos : 0 < tableFactor := Nat.zero_lt_succ _
  have hQ : 0 < Q := Nat.mul_pos (by decide) pos
  refine ⟨Q,hQ,?_⟩
  intro r ts j
  let B := minimumNativePatterns (q:=4) (n:=0) ts
  let X' := X ts
  let E := fun sc : ℕ × ℕ => (2*(1+j)+r-(sc.1+sc.2))/2
  let U := ((Finset.range (r+1)) ×ˢ (Finset.range (r+1))).filter (fun sc => sc.1+sc.2 ≤ r)
  let G := fun (sc : ℕ × ℕ) (a : Pat ts) => Finset.univ.filter (fun p : Pat ts =>
    a.square ≤ p.square ∧ a.circle ≤ p.circle ∧ extraClassLoss a p ≤ E sc)
  let F := fun sc : ℕ × ℕ => B.biUnion (fun b => (firstPatternSplits b sc.1 sc.2).biUnion (G sc))
  have sub : (firstAffordableSplitCoarsenings ts r).filter (fun p => dimensionDeficit ts p ≤ (5+j:ℕ)) ⊆ U.biUnion F := by
    intro p hp
    obtain ⟨ha,hz⟩ := Finset.mem_filter.mp hp
    obtain ⟨b,hb,price⟩ := (first_mem_affordableSplit_iff ..).mp ha
    let q := firstCommonRefinement b p
    let s := rows q-rows b
    let c := cols q-cols b
    have cost := rank_cost b p
    have z := (Finset.mem_filter.mp hb).2.1
    change s+c+2*extraClassLoss q p = 2*(dimensionDeficit ts p-dimensionDeficit ts b) +
      3*((s+c:ℕ):ℤ)+2*((rows p:ℤ)-rows b) at cost
    change max (s+c) (3*(s+c)+2*rows p-2*rows b) ≤ r at price
    have split : q ∈ firstPatternSplits b s c := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,inf_le_left,inf_le_left,?_,?_⟩
      · change rows q ≤ rows b + (rows q-rows b); omega
      · change cols q ≤ cols b + (cols q-cols b); omega
    have mem : (s,c) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,le_trans (le_max_left ..) price⟩
    refine Finset.mem_biUnion.mpr ⟨(s,c),mem,Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_biUnion.mpr ⟨q,split,?_⟩⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,inf_le_right,inf_le_right,?_⟩
    change extraClassLoss q p ≤ (2*(1+j)+r-(s+c))/2
    omega
  have hu : U.card ≤ 4^r := calc
    _ ≤ ((Finset.range (r+1)) ×ˢ (Finset.range (r+1))).card := Finset.card_le_card (Finset.filter_subset ..)
    _ = (r+1)*(r+1) := by simp
    _ ≤ 2^r * 2^r := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
    _ = _ := by rw [←mul_pow]; rfl
  have hx : 0 < X' := by dsimp only [X',X]; positivity
  have one (sc : ℕ × ℕ) (mem : sc ∈ U) : (F sc).card ≤ B.card * tableFactor^r * X'^(2*(1+j)+r) := by
    have h := (Finset.mem_filter.mp mem).2
    have hsc : sc.1+sc.2 ≤ r := h
    have onebase (b : Pat ts) : ((firstPatternSplits b sc.1 sc.2).biUnion (G sc)).card ≤
        tableFactor^r * X'^(2*(1+j)+r) := by
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _a ∈ firstPatternSplits b sc.1 sc.2, X'^(2*E sc) :=
          Finset.sum_le_sum (fun a _ => first_pattern_coarsenings_unweighted_card ts a (E sc))
        _ ≤ (tableFactor*X')^(sc.1+sc.2) * X'^(2*E sc) := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ (first_pattern_splits_card ts b sc.1 sc.2)
        _ ≤ _ := by
          rw [mul_pow,mul_assoc,←pow_add]
          apply Nat.mul_le_mul (Nat.pow_le_pow_right pos hsc) (Nat.pow_le_pow_right hx ?_)
          dsimp only [E]; omega
    apply Finset.card_biUnion_le.trans
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_assoc] using
      Finset.sum_le_sum (s:=B) (fun b _ => onebase b)
  apply ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans
  calc _ ≤ ∑ _sc ∈ U, B.card * tableFactor^r * X'^(2*(1+j)+r) := Finset.sum_le_sum one
       _ ≤ 4^r * (B.card * tableFactor^r * X'^(2*(1+j)+r)) := by
         rw [Finset.sum_const,nsmul_eq_mul]
         exact Nat.mul_le_mul_right _ hu
       _ = (Q^r*X'^r*B.card)*X'^(2*(1+j)) := by dsimp only [Q]; rw [mul_pow,pow_add]; ring
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hQ (Nat.le_succ r))))

theorem first_excess_affordable_split_coarsenings_card (r : ℕ) :
    ∃ K : ℕ, ∀ (ts : Trees) (j : ℕ),
      ((firstAffordableSplitCoarsenings ts r).filter (fun p => dimensionDeficit ts p ≤ (5+j:ℕ))).card ≤
        (K*(64*(1+∑ i,(ts i).cost))^r*(minimumNativePatterns (q:=4) (n:=0) ts).card) *
          (64*(1+∑ i,(ts i).cost))^(2*(1+j)) := by
  obtain ⟨H,_,bound⟩ := first_excess_affordable_split_coarsenings_uniform
  exact ⟨H^(r+1),bound r⟩

end EllipsoidFitting.Roadmap.ShortCollision
