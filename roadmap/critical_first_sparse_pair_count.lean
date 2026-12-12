import roadmap.critical_first_minimum_pair_layout
import roadmap.critical_first_sparse_tree_partners

/-! # Counting a sparse reciprocal pair on the original word

After choosing the bijection between the two pairs of trees and their
interior isomorphisms, the only remaining relation data are the original
roots and the boundary columns. Their address tables have constant size,
independent of the tree costs. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open private external_of_mates from roadmap.critical_first_confined_rows
open private inside from roadmap.critical_first_pair_gluing

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Occ (n : Pos → ℕ) := Σ k, Fin (n k)
private abbrev Block (e : Fin 8) (i : Fin 2) : Pos := finProdFinEquiv (e,i)

private theorem block_copy (e : Fin 8) (i : Fin 2) : copyOf (q:=4) (Block e i) = e := by simp [Block,copyOf]

private theorem locate {k : Pos} {e : Fin 8} (he : copyOf k=e) : ∃ b, k=Block e b := by
  use (finProdFinEquiv.symm k : Fin 8 × Fin 2).2
  rw [←he]
  exact (finProdFinEquiv.apply_symm_apply k).symm

/-- The correspondence of the two labeled trees and their boundary-reversed
isomorphisms. The reversal fixes the interior shape. -/
abbrev FirstSparsePairCode (ts : Pos → DerivationTree) (e v : Fin 8) :=
  Σ π : Equiv.Perm (Fin 2), ∀ b : Fin 2, BipartiteShape.Iso
    (Shapes ts (Block e b)).transpose (Shapes ts (Block v (π b)))

/-- The two isomorphisms align all row occurrences and all interior column
occurrences across the pair of copies. -/
def FirstSparsePairAlignment (ts : Pos → DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (e v : Fin 8) (C : FirstSparsePairCode ts e v) : Prop :=
  ∀ i : Fin 2, (∀ r, p.square.r ⟨Block e i,r⟩ ⟨Block v (C.1 i),(C.2 i).square r⟩) ∧
    ∀ c, c ≠ (Shapes ts (Block e i)).left → c ≠ (Shapes ts (Block e i)).right →
      p.circle.r ⟨Block e i,c⟩ ⟨Block v (C.1 i),(C.2 i).circle c⟩

private abbrev Interior {ts : Pos → DerivationTree} (k : Pos) (c : Fin (Shapes ts k).circles) :=
  c ≠ (Shapes ts k).left ∧ c ≠ (Shapes ts k).right

private theorem links {n : Pos → ℕ} {e v : Fin 8} (ne : v≠e)
    (D : (k : Pos) → Fin (n k) → Prop) (r s : Setoid (Occ n)) (π : Equiv.Perm (Fin 2))
    (E : ∀ i : Fin 2, Fin (n (Block e i)) ≃ Fin (n (Block v (π i))))
    (pres : ∀ i c, D (Block v (π i)) (E i c) → D (Block e i) c)
    (match' : ∀ i c, D (Block e i) c →
      r.r ⟨Block e i,c⟩ ⟨Block v (π i),E i c⟩ ∧ s.r ⟨Block e i,c⟩ ⟨Block v (π i),E i c⟩)
    (a : Occ n) (ha : inside e v a.1) (da : D a.1 a.2) :
    ∃ z : Occ n, inside e v z.1 ∧ copyOf z.1≠copyOf a.1 ∧ r.r a z ∧ s.r a z := by
  obtain ⟨k,t⟩ := a
  rcases ha with hk|hk
  · obtain ⟨i,rfl⟩ := locate hk
    exact ⟨⟨_,E i t⟩,.inr (block_copy ..),by simpa only [block_copy] using ne,match' i t da⟩
  · obtain ⟨j,hj⟩ := locate hk
    obtain ⟨i,rfl⟩ := π.surjective j
    change k=Block v (π i) at hj
    subst k
    obtain ⟨c,rfl⟩ := (E i).surjective t
    obtain ⟨pr,ps⟩ := match' i c (pres i c da)
    exact ⟨⟨_,c⟩,.inl (block_copy ..),by simpa only [block_copy] using ne.symm,r.symm pr,s.symm ps⟩

private theorem shared_class {n : Pos → ℕ} (r : Setoid (Occ n)) [Fintype (Quotient r)]
    {e v : Fin 8} (a b z : Occ n)
    (ha : inside e v a.1) (hb : inside e v b.1) (hz : inside e v z.1) (opp : copyOf z.1 ≠ copyOf a.1)
    (ba : b.1 ≠ a.1) (bz : b.1 ≠ z.1) (ab : r.r a b) (az : r.r a z) :
    ∃ u, (u=e ∨ u=v) ∧ Quotient.mk r a ∈ firstExternalSharedClasses r u := by
  by_cases same : copyOf b.1=copyOf a.1
  · exact ⟨_,ha,external_of_mates r rfl same ba (r.symm ab) opp (r.symm az)⟩
  have bside : copyOf b.1=copyOf z.1 := by
    rcases ha with h|h <;> rcases hb with u|u <;> rcases hz with t|t <;> solve | exact u.trans t.symm | exact (same (u.trans h.symm)).elim | exact (opp (t.trans h.symm)).elim
  refine ⟨_,hz,?_⟩
  rw [Quotient.sound az]
  exact external_of_mates r rfl bside bz (r.trans (r.symm ab) az) opp.symm az

private theorem transfer {n : Pos → ℕ} {e v : Fin 8} (r s : Setoid (Occ n)) [Fintype (Quotient r)]
    (marked : Occ n → Prop) (inj : ∀ i a b, r.r ⟨i,a⟩ ⟨i,b⟩ → a=b)
    (neighbor : ∀ a : Occ n, inside e v a.1 → ¬ marked a →
      ∃ z : Occ n, inside e v z.1 ∧ copyOf z.1≠copyOf a.1 ∧ r.r a z ∧ s.r a z)
    (shared : ∀ (a : Occ n) u, (u=e ∨ u=v) → Quotient.mk r a ∈ firstExternalSharedClasses r u → marked a)
    (table : ∀ a b, marked a → marked b → r.r a b → s.r a b)
    (a b : Occ n) (ha : inside e v a.1) (hb : inside e v b.1) (ab : r.r a b) : s.r a b := by
  have same_block {a b : Occ n} (eq : a.1=b.1) (ab : r.r a b) : a=b := by
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    change i=j at eq
    subst j
    exact congrArg (Sigma.mk i) (inj _ _ _ ab)
  have one {a b : Occ n} (ha : inside e v a.1) (hb : inside e v b.1) (ab : r.r a b) (h : ¬ marked a) : s.r a b := by
    obtain ⟨z,hz,opp,az,both⟩ := neighbor a ha h
    by_cases ba : b.1=a.1
    · exact same_block ba (r.symm ab) ▸ s.refl a
    by_cases bz : b.1=z.1
    · exact same_block bz (r.trans (r.symm ab) az) ▸ both
    obtain ⟨u,hu,x⟩ := shared_class r a b z ha hb hz opp ba bz ab az
    exact (h (shared a u hu x)).elim
  by_cases ma : marked a
  · by_cases mb : marked b
    · exact table a b ma mb ab
    · exact s.symm (one hb ha (r.symm ab) mb)
  · exact one ha hb ab ma

private abbrev RootTable := Pos → Pos → Bool
private abbrev BoundaryTable := (Pos × Bool) → (Pos × Bool) → Bool
private abbrev boundary (ts : Pos → DerivationTree) (k : Pos) (b : Bool) : Fin (Shapes ts k).circles :=
  if b then (Shapes ts k).right else (Shapes ts k).left

private noncomputable def tables {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) : RootTable × BoundaryTable :=
  (fun i j => decide (p.square.r ⟨i,encodedRootRow ts i⟩ ⟨j,encodedRootRow ts j⟩),
   fun i j => decide (p.circle.r ⟨i.1,boundary ts i.1 i.2⟩ ⟨j.1,boundary ts j.1 j.2⟩))

variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Pat := TraceOverlapPattern (T w)

private theorem aligned_le {p q : Pat w} (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e v : Fin 8} (ne : v≠e) (none : ∀ i, (i=e ∨ i=v) → firstExternalSharedClasses p.circle i = ∅)
    {C : FirstSparsePairCode (ts w) e v} (ap : FirstSparsePairAlignment (ts w) p e v C)
    (aq : FirstSparsePairAlignment (ts w) q e v C) (eq : tables p=tables q) :
    (firstPatternRestriction p (inside e v)).1 ≤ (firstPatternRestriction q (inside e v)).1 ∧
    (firstPatternRestriction p (inside e v)).2 ≤ (firstPatternRestriction q (inside e v)).2 := by
  constructor
  · intro a b ab
    apply transfer p.square q.square (fun a => a.2=encodedRootRow (ts w) a.1) p.square_injective _ _ _ a.val b.val a.property b.property ab
    · intro a ha _
      apply links ne (fun _ _ => True) p.square q.square C.1 (fun i => (C.2 i).square) (fun _ _ _ => trivial) _ a ha trivial
      exact fun i r _ => ⟨(ap i).1 r,(aq i).1 r⟩
    · exact fun a i _ h => first_external_class_all_roots w p hp i _ h a rfl
    · rintro ⟨i,a⟩ ⟨j,b⟩ ha hb h
      dsimp only at ha hb
      subst a
      subst b
      have tab := congrFun (congrFun (congrArg Prod.fst eq) i) j
      exact of_decide_eq_true (tab.symm.trans (decide_eq_true h))
  · intro a b ab
    apply transfer p.circle q.circle (fun a => ¬ Interior a.1 a.2) p.circle_injective _ _ _ a.val b.val a.property b.property ab
    · intro a ha marked
      apply links ne (Interior (ts:=ts w)) p.circle q.circle C.1 (fun i => (C.2 i).circle) _ _ a ha (not_not.mp marked)
      · intro i c h
        exact ⟨fun eq => h.2 (eq ▸ (C.2 i).right),fun eq => h.1 (eq ▸ (C.2 i).left)⟩
      · exact fun i c hc => ⟨(ap i).2 c hc.1 hc.2,(aq i).2 c hc.1 hc.2⟩
    · intro a i hi hx
      rw [none i hi] at hx
      exact (Finset.notMem_empty _ hx).elim
    · have chooseBoundary (a : CircleOccurrence (T w)) (h : ¬ Interior a.1 a.2) : ∃ d : Bool, a.2 = boundary (ts w) a.1 d := by
        by_cases hl : a.2=(T w a.1).left
        · exact ⟨false,hl⟩
        · exact ⟨true,Classical.not_not.mp (fun hr => h ⟨hl,hr⟩)⟩
      intro a b ha hb hab
      obtain ⟨d,hd⟩ := chooseBoundary a ha
      obtain ⟨j,hj⟩ := chooseBoundary b hb
      have tab := congrFun (congrFun (congrArg Prod.snd eq) (a.1,d)) (b.1,j)
      obtain ⟨ia,ca⟩ := a
      obtain ⟨ib,cb⟩ := b
      dsimp only at hd hj
      subst ca
      subst cb
      exact of_decide_eq_true (tab.symm.trans (decide_eq_true hab))

/-- For an arbitrary family of projected sparse pairs, its number of distinct
two-copy restrictions costs only the two-tree isomorphisms and a constant. -/
theorem first_sparse_pair_restrictions_card {A : Type} [Fintype A] (pat : A → Pat w)
    (e v : Fin 8) (ne : v≠e)
    (mins : ∀ a, pat a ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (none : ∀ a i, (i=e ∨ i=v) → firstExternalSharedClasses (pat a).circle i = ∅)
    (align : ∀ a, ∃ C : FirstSparsePairCode (ts w) e v, FirstSparsePairAlignment (ts w) (pat a) e v C)
    (inj : ∀ a b, firstPatternRestriction (pat a) (inside e v) = firstPatternRestriction (pat b) (inside e v) → a=b) :
    Fintype.card A ≤ 2^1280 * Fintype.card (FirstSparsePairCode (ts w) e v) := by
  choose code align' using align
  let record (a : A) := (tables (pat a),code a)
  have unique : Function.Injective record := by
    intro a b h
    have tab := congrArg Prod.fst h
    have same : code a=code b := congrArg Prod.snd h
    have hab := aligned_le w (mins a) ne (none a) (align' a) (same ▸ align' b) tab
    have hba := aligned_le w (mins b) ne (none b) (same ▸ align' b) (align' a) tab.symm
    exact inj a b (Prod.ext (le_antisymm hab.1 hba.1) (le_antisymm hab.2 hba.2))
  have h := Fintype.card_le_of_injective record unique
  rw [Fintype.card_prod] at h
  have card : Fintype.card (RootTable × BoundaryTable) = 2^1280 := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [←pow_mul,←pow_mul,←pow_add]
  rwa [card] at h

/-- The two matchings of the two source trees with the two destination trees,
weighted by their ordinary boundary-preserving tree-isomorphism counts. -/
noncomputable def firstSparsePairCapacity (s t : CopyTrees) : ℕ :=
  ∑ π : Equiv.Perm (Fin 2), ∏ i, Fintype.card (BipartiteShape.Iso
    (Cactus.encode (s i)).toShape (Cactus.encode (t (π i))).toShape)

open private isoTargetEquiv from graph.backtrack_leading_covariance in
theorem first_sparse_pair_code_card (e v : Fin 8) :
    Fintype.card (FirstSparsePairCode (ts w) e v) =
      firstSparsePairCapacity (firstSourceTrees w e) (firstSourceTrees w v) := by
  rw [Fintype.card_sigma]
  unfold firstSparsePairCapacity
  apply Finset.sum_congr rfl
  intro π _
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let S := T w (Block e i)
  let U := T w (Block v (π i))
  change Fintype.card (BipartiteShape.Iso S.transpose U) = Fintype.card (BipartiteShape.Iso S U)
  rw [BipartiteShape.Iso.card_comm S.transpose U,BipartiteShape.Iso.card_comm S U]
  exact (Fintype.card_congr (isoTargetEquiv (τ:=U) ((Cactus.encode ((w (Block e i)).val)).transposeIso
    (Cactus.encode_boundarySymmetric _)))).symm

/-- The sparse-pair count applies to the sparse mode of the global minimum
pair layout, with no input isomorphisms or column restrictions. -/
theorem first_sparse_matched_restrictions_card {A : Type} [Fintype A] (pat : A → Pat w)
    (e v : Fin 8) (ne : v≠e)
    (mins : ∀ a, pat a ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (matched : ∀ a, ∃ W : OverlapWickWitness (pat a),
      FirstExternalMatesTo w (pat a) W e v ∧ FirstExternalMatesTo w (pat a) W v e ∧
      FirstSharedInteriorMode w (pat a) W e false ∧ FirstSharedInteriorMode w (pat a) W v false)
    (inj : ∀ a b, firstPatternRestriction (pat a) (inside e v) = firstPatternRestriction (pat b) (inside e v) → a=b) :
    Fintype.card A ≤ 2^1280 * firstSparsePairCapacity (firstSourceTrees w e) (firstSourceTrees w v) := by
  rw [←first_sparse_pair_code_card w e v]
  apply first_sparse_pair_restrictions_card w pat e v ne mins _ _ inj
  · intro a i hi
    obtain ⟨W,_,_,he,hv⟩ := matched a
    have pos : 0 < (firstExternalSharedClasses (pat a).square i).card := by
      rcases hi with rfl|rfl
      · exact Finset.card_pos.mpr he.1
      · exact Finset.card_pos.mpr hv.1
    have weight := first_shared_interface_weight w (pat a) (mins a) i
    exact Finset.card_eq_zero.mp (by omega)
  · intro a
    obtain ⟨W,fw,bw,he,hv⟩ := matched a
    have six : (firstExternalRootSlots w (pat a) W e).card=6 := he.2.2
    have nd : ¬ FirstDenseCopy w (pat a) W e := fun h => by
      have two := (first_dense_iff_two_root_exports w (pat a) W (mins a) he.1).mp h
      omega
    obtain ⟨π,hπ⟩ := first_sparse_reciprocal_alignments w (pat a) W (mins a) ne he.1 nd fw bw
    choose E eq using hπ
    exact ⟨⟨π,E⟩,eq⟩

end EllipsoidFitting.Roadmap.ShortCollision
