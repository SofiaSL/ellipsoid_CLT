import roadmap.critical_first_ordered_columns

/-! # Ordered column matchings up to independent tree symmetries

On each exact matching of the sixteen trees, one tree in each pair may be
relabeled by any boundary-preserving automorphism. Composition with a fixed
isomorphism to its partner injects these choices into the existing matching
budget. The union over all matchings therefore incurs the same dimension
power as the ordered sector. A second count allows arbitrary boundary gluing
and exceptional interior addresses while matching every other column by its
paired-tree isomorphism. Both families fit the same budget simultaneously. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision ProperRecursion

/-! ## Transport on one side of a matching -/

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Trees := Pos → DerivationTree
private abbrev Cols (ts : Trees) := CircleOccurrence (Shapes ts)
private abbrev Pairing := Equiv.Perm Pos
private abbrev Source (e : Pairing) (i : Fin 8) := e (Fin.castAdd 8 i)
private abbrev Target (e : Pairing) (i : Fin 8) := e (Fin.natAdd 8 i)
private abbrev Isos (ts : Trees) (e : Pairing) :=
  (i : Fin 8) → BipartiteShape.Iso (Shapes ts (Source e i)) (Shapes ts (Target e i))
private abbrev Autos (ts : Trees) (e : Pairing) :=
  (i : Fin 8) → BipartiteShape.Iso (Shapes ts (Source e i)) (Shapes ts (Source e i))

private noncomputable def indexedAction {ts : Trees} {e : Pairing} (g : Autos ts e) (k : Pos) :
    Equiv.Perm (Fin (Shapes ts (e k)).circles) :=
  Fin.addCases (motive := fun j : Fin (8+8) => Equiv.Perm (Fin (Shapes ts (e j)).circles))
    (fun i => (g i).circle) (fun _ => Equiv.refl _) k

/-- Act by the specified automorphisms on the first side of a pairing, fixing its second side. -/
noncomputable def firstMatchingColumnRenaming {ts : Trees} {e : Pairing} (g : Autos ts e) : Equiv.Perm (Cols ts) :=
  Equiv.sigmaCongrRight (Equiv.piCongrLeft (fun k => Equiv.Perm (Fin (Shapes ts k).circles)) e (indexedAction g))

theorem first_matching_column_renaming_source {ts : Trees} {e : Pairing} (g : Autos ts e) (i : Fin 8)
    (c : Fin (Shapes ts (Source e i)).circles) :
    firstMatchingColumnRenaming g ⟨Source e i,c⟩ = ⟨Source e i,(g i).circle c⟩ := by
  change Sigma.mk (β := fun k => Fin (Shapes ts k).circles) (Source e i)
    ((Equiv.piCongrLeft (fun k => Equiv.Perm (Fin (Shapes ts k).circles))
      e (indexedAction g) (e (Fin.castAdd 8 i))) c) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rw [show indexedAction g (Fin.castAdd 8 i) = (g i).circle from
    Fin.addCases_left (motive := fun j : Fin (8+8) => Equiv.Perm (Fin (Shapes ts (e j)).circles))
      (left := fun j => (g j).circle) (right := fun _ => Equiv.refl _) i]

theorem first_matching_column_renaming_target {ts : Trees} {e : Pairing} (g : Autos ts e) (i : Fin 8)
    (c : Fin (Shapes ts (Target e i)).circles) :
    firstMatchingColumnRenaming g ⟨Target e i,c⟩ = ⟨Target e i,c⟩ := by
  change Sigma.mk (β := fun k => Fin (Shapes ts k).circles) (Target e i)
    ((Equiv.piCongrLeft (fun k => Equiv.Perm (Fin (Shapes ts k).circles))
      e (indexedAction g) (e (Fin.natAdd 8 i))) c) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rw [show indexedAction g (Fin.natAdd 8 i) = Equiv.refl _ from
    Fin.addCases_right (motive := fun j : Fin (8+8) => Equiv.Perm (Fin (Shapes ts (e j)).circles))
      (left := fun j => (g j).circle) (right := fun _ => Equiv.refl _) i]
  rfl

/-- The column relation is ordered after independent boundary-preserving
symmetries on the source trees of a perfect matching by encoded tree isomorphisms. -/
def FirstMatchedOrderedColumnRelation (r : ℕ) {ts : Trees} (s : Setoid (Cols ts)) : Prop :=
  ∃ e : Pairing, Nonempty (Isos ts e) ∧ ∃ g : Autos ts e, ∃ t : Setoid (Cols ts),
    FirstOrderedColumnRelation r t ∧ s = Setoid.comap (firstMatchingColumnRenaming g) t

private theorem autos_card {ts : Trees} {e : Pairing} (a : Isos ts e) :
    Fintype.card (Autos ts e) ≤ firstHalfIsoBudget (ts ∘ e) := by
  let f (g : Autos ts e) : Isos ts e := fun i => (g i).trans (a i)
  have inj : Function.Injective f := by
    intro g h he
    funext i
    apply BipartiteShape.Iso.ext
    · apply Equiv.ext
      intro j
      apply (a i).square.injective
      exact congrArg (fun u : Isos ts e => (u i).square j) he
    · apply Equiv.ext
      intro j
      apply (a i).circle.injective
      exact congrArg (fun u : Isos ts e => (u i).circle j) he
  exact (Fintype.card_le_of_injective f inj).trans_eq (by rw [Fintype.card_pi]; rfl)

/-- Summing over the pairings and their independent source symmetries costs at
most the matching budget times the number of ordered relations. -/
theorem first_matched_ordered_column_count (r : ℕ) :
    ∃ K : ℕ, ∀ ts (C : Finset (Setoid (Cols ts))),
      (∀ s ∈ C, FirstMatchedOrderedColumnRelation r s) →
      C.card ≤ K*(1+∑ i, (ts i).cost)^r*firstMatchingBudget ts := by
  obtain ⟨K,hK⟩ := first_ordered_column_count r
  refine ⟨K,?_⟩
  intro ts C hC
  let : Fintype (Setoid (Cols ts)) := Fintype.ofFinite _
  let O := Finset.univ.filter (fun t : Setoid (Cols ts) => FirstOrderedColumnRelation r t)
  let H := K*(1+∑ i, (ts i).cost)^r
  have hO : O.card ≤ H := hK ts O fun _ ht => (Finset.mem_filter.mp ht).2
  let D (e : Pairing) := if Nonempty (Isos ts e) then
    Finset.univ.biUnion (fun g : Autos ts e => O.image (Setoid.comap (firstMatchingColumnRenaming g))) else ∅
  have sub : C ⊆ Finset.univ.biUnion D := by
    intro s hs
    obtain ⟨e,he,g,t,ho,rfl⟩ := hC _ hs
    refine Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,?_⟩
    simp only [D,ite_eq_left he]
    exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩)⟩
  have one (e : Pairing) : (D e).card ≤ H*firstHalfIsoBudget (ts ∘ e) := by
    by_cases he : Nonempty (Isos ts e)
    · simp only [D,ite_eq_left he]
      apply Finset.card_biUnion_le.trans
      calc _ ≤ ∑ _ : Autos ts e, H := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans hO
           _ = H*Fintype.card (Autos ts e) := by simp [Nat.mul_comm]
           _ ≤ _ := Nat.mul_le_mul_left _ (autos_card he.some)
    · simp [D,he]
  apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans _)
  exact (Finset.sum_le_sum fun e _ => one e).trans_eq (Finset.mul_sum ..).symm

open private calibrated_priced_column_removal from roadmap.critical_first_ordered_columns

/-- The entire transported sector, at all positive deficits and on all words,
can be subtracted from the positive-excess orbit mass. A word with no exact
matching has an empty transported sector. -/
theorem calibrated_first_matched_ordered_excess_removal (r : ℕ) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hr : (10+(r:ℝ))*exponent ε < 4-p) (hκ : 9*exponent ε < 1) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (w : Pos → f.support),
      let S := firstUnpaidExcessPatterns ε d T w
      let V := S.filter fun a => FirstMatchedOrderedColumnRelation r a.circle
      firstExcessOrbitMass d w (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊ w) ≤
        firstExcessOrbitMass d w S-firstExcessOrbitMass d w V := by
  have h := calibrated_priced_column_removal r (fun _ => FirstMatchedOrderedColumnRelation r) firstMatchingBudget
    (first_matched_ordered_column_count r) hε hu fam hr hκ
  filter_upwards [h] with d hd f₀ f hf T w
  exact hd f hf T w (Nat.le_add_right ..)

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision ProperRecursion

/-! ## Paired interiors and arbitrary boundary gluings -/

private abbrev PairMaps (ts : Trees) := Σ e : Pairing, Isos ts e
private abbrev Exceptions (ts : Trees) (r : ℕ) := BoundedExceptionalSubset (Cols ts) r

private theorem pairMaps_card (ts : Trees) : Fintype.card (PairMaps ts) = firstMatchingBudget ts := by
  rw [Fintype.card_sigma]
  unfold firstMatchingBudget
  exact Finset.sum_congr rfl fun e _ => (Fintype.card_pi).trans (by rfl)

/-- The two copies of any column under the chosen matching isomorphisms. -/
private def prescribed {ts : Trees} (P : PairMaps ts) (a b : Cols ts) : Prop :=
  a=b ∨ ∃ (i : Fin 8) (c : Fin (Shapes ts (Source P.1 i)).circles),
    let u : Cols ts := ⟨Source P.1 i,c⟩
    let v : Cols ts := ⟨Target P.1 i,(P.2 i).circle c⟩
    (a=u ∧ b=v) ∨ (a=v ∧ b=u)

private noncomputable def boundaryPool (ts : Trees) (E : Finset (Cols ts)) : Finset (Cols ts) :=
  E ∪ Finset.univ.image (fun a : Pos × Bool => (⟨a.1,
    if a.2 then (Shapes ts a.1).left else (Shapes ts a.1).right⟩ : Cols ts))

private theorem pool_card {ts : Trees} {r : ℕ} (E : Exceptions ts r) : (boundaryPool ts E.val).card ≤ 32+r := by
  apply (Finset.card_union_le ..).trans
  let col (a : Pos × Bool) : Cols ts := ⟨a.1,if a.2 then (Shapes ts a.1).left else (Shapes ts a.1).right⟩
  have h : (Finset.univ.image col).card ≤ (Finset.univ : Finset (Pos × Bool)).card := Finset.card_image_le
  exact (Nat.add_le_add E.property h).trans_eq (by simp [Pos,Nat.add_comm])


private def agreesOutside {ts : Trees} (P : PairMaps ts) (U : Finset (Cols ts)) (s : Setoid (Cols ts)) : Prop :=
  ∀ a b, a ∉ U ∨ b ∉ U → (s.r a b ↔ prescribed P a b)

/-- All interior columns except at most r agree with a specified tree-pair
isomorphism. The exceptional columns and all 32 boundary positions may be
glued to each other arbitrarily. The paired trees may have different encodings. -/
def FirstPairedInteriorColumnRelation (r : ℕ) {ts : Trees} (s : Setoid (Cols ts)) : Prop :=
  ∃ P : PairMaps ts, ∃ E : Exceptions ts r, agreesOutside P (boundaryPool ts E.val) s

private theorem pool_fiber_card {ts : Trees} {r : ℕ} (P : PairMaps ts) (E : Exceptions ts r)
    (G : Finset (Setoid (Cols ts))) (hG : ∀ s ∈ G, agreesOutside P (boundaryPool ts E.val) s) :
    G.card ≤ (32+r)^(32+r) := by
  let U := boundaryPool ts E.val
  let code (s : G) : Setoid U := Setoid.comap Subtype.val s.val
  have inj : Function.Injective code := by
    intro s t he
    apply Subtype.ext
    ext a b
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · exact Setoid.ext_iff.mp he ⟨a,ha⟩ ⟨b,hb⟩
    · exact (hG _ s.property _ _ (.inr hb)).trans (hG _ t.property _ _ (.inr hb)).symm
    · exact (hG _ s.property _ _ (.inl ha)).trans (hG _ t.property _ _ (.inl ha)).symm
    · exact (hG _ s.property _ _ (.inl ha)).trans (hG _ t.property _ _ (.inl ha)).symm
  have hh := (Nat.card_le_card_of_injective code inj).trans (card_setoid_le_pow (α:=U))
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hh
  have hU : U.card ≤ 32+r := pool_card E
  exact hh.trans ((Nat.pow_le_pow_left hU _).trans (Nat.pow_le_pow_right (by omega) hU))

open private cuts_card from roadmap.critical_first_ordered_columns

/-- Pairing isomorphisms absorb arbitrary interior orientations. The only
dimension-dependent factor counts the extra interior addresses. -/
theorem first_paired_interior_column_count (r : ℕ) :
    ∃ K : ℕ, ∀ ts (C : Finset (Setoid (Cols ts))),
      (∀ s ∈ C, FirstPairedInteriorColumnRelation r s) →
      C.card ≤ K*(1+∑ i, (ts i).cost)^r*firstMatchingBudget ts := by
  let H := (32+r)^(32+r)
  refine ⟨H*17^r,?_⟩
  intro ts C hC
  let G (a : PairMaps ts × Exceptions ts r) := C.filter fun s => agreesOutside a.1 (boundaryPool ts a.2.val) s
  have sub : C ⊆ Finset.univ.biUnion G := by
    intro s hs
    obtain ⟨P,E,h⟩ := hC s hs
    exact Finset.mem_biUnion.mpr ⟨(P,E),Finset.mem_univ _,Finset.mem_filter.mpr ⟨hs,h⟩⟩
  apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans _)
  calc _ ≤ ∑ _ : PairMaps ts × Exceptions ts r, H := Finset.sum_le_sum fun a _ =>
            pool_fiber_card a.1 a.2 (G a) (fun _ hs => (Finset.mem_filter.mp hs).2)
       _ = firstMatchingBudget ts * (Fintype.card (Exceptions ts r)*H) := by
            rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,pairMaps_card]
            exact Nat.mul_assoc ..
       _ ≤ firstMatchingBudget ts * ((17^r*(1+∑ i, (ts i).cost)^r)*H) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (cuts_card ts r))
       _ = _ := by
           exact (show ∀ a b c n : ℕ, a*(b*c*n) = n*b*c*a from by intros; ring) _ _ _ _

open private calibrated_priced_column_removal from roadmap.critical_first_ordered_columns

/-- Remove all words' positive-excess patterns with paired interior columns
and up to r additional exceptional columns, allowing arbitrary boundary gluing. -/
theorem calibrated_first_paired_interior_excess_removal (r : ℕ) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hr : (10+(r:ℝ))*exponent ε < 4-p) (hκ : 9*exponent ε < 1) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (w : Pos → f.support),
      let S := firstUnpaidExcessPatterns ε d T w
      let V := S.filter fun a => FirstPairedInteriorColumnRelation r a.circle
      firstExcessOrbitMass d w (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊ w) ≤
        firstExcessOrbitMass d w S-firstExcessOrbitMass d w V := by
  have h := calibrated_priced_column_removal r (fun _ => FirstPairedInteriorColumnRelation r) firstMatchingBudget
    (first_paired_interior_column_count r) hε hu fam hr hκ
  filter_upwards [h] with d hd f₀ f hf T w
  exact hd f hf T w (Nat.le_add_right ..)

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision ProperRecursion

/-! ## The explicit unpaid complement -/

/-- The union removed in one application of the existing matching budget. -/
def FirstPaidMatchingColumnRelation (r : ℕ) {ts : Trees} (s : Setoid (Cols ts)) : Prop :=
  FirstMatchedOrderedColumnRelation r s ∨ FirstPairedInteriorColumnRelation r s ∨
    (0 < firstStemMatchingBudget ts ∧ FirstOrderedColumnRelation r s)

private theorem union_count {α : Type*} [DecidableEq α] (C : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a ∈ C, P a ∨ Q a) : C.card ≤ (C.filter P).card+(C.filter Q).card := by
  apply (Finset.card_le_card (show C ⊆ C.filter P ∪ C.filter Q from fun _ ha =>
    (h _ ha).elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,h⟩))
      (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,h⟩)))).trans
  exact Finset.card_union_le ..

private theorem paid_union_count (r : ℕ) :
    ∃ K : ℕ, ∀ ts (C : Finset (Setoid (Cols ts))),
      (∀ s ∈ C, FirstPaidMatchingColumnRelation r s) →
      C.card ≤ K*(1+∑ i, (ts i).cost)^r*(firstMatchingBudget ts+firstStemMatchingBudget ts) := by
  obtain ⟨A,hA⟩ := first_matched_ordered_column_count r
  obtain ⟨B,hB⟩ := first_paired_interior_column_count r
  obtain ⟨D,hD⟩ := first_ordered_column_count r
  refine ⟨A+B+D,?_⟩
  intro ts C hC
  let P := @FirstMatchedOrderedColumnRelation r ts
  let Q := @FirstPairedInteriorColumnRelation r ts
  let Z (s : Setoid (Cols ts)) := 0 < firstStemMatchingBudget ts ∧ FirstOrderedColumnRelation r s
  let E := C.filter (fun s => Q s ∨ Z s)
  let H := firstMatchingBudget ts
  let J := firstStemMatchingBudget ts
  let X := (1+∑ i, (ts i).cost)^r
  have h₁ := union_count C P (fun s => Q s ∨ Z s) hC
  have h₂ := union_count E Q Z (fun _ he => (Finset.mem_filter.mp he).2)
  have h₃ : (C.filter P).card ≤ A*X*H := hA ts _ (fun _ hs => (Finset.mem_filter.mp hs).2)
  have h₄ : (E.filter Q).card ≤ B*X*H := hB ts _ (fun _ hs => (Finset.mem_filter.mp hs).2)
  have h₅ : (E.filter Z).card ≤ D*X*J := by
    by_cases hj : 0 < J
    · exact (hD ts _ (fun _ hs => (Finset.mem_filter.mp hs).2.2)).trans (Nat.le_mul_of_pos_right _ hj)
    · have hz : E.filter Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun _ hs => hj (Finset.mem_filter.mp hs).2.1
      simp [hz]
  change C.card ≤ (C.filter P).card+E.card at h₁
  change C.card ≤ (A+B+D)*X*(H+J)
  apply (h₁.trans (Nat.add_le_add h₃ (h₂.trans (Nat.add_le_add h₄ h₅)))).trans
  calc _ ≤ A*X*(H+J)+(B*X*(H+J)+D*X*(H+J)) := Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) (Nat.add_le_add
            (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))
       _ = _ := by
          exact (show ∀ a b c x h : ℕ, a*x*h+(b*x*h+c*x*h)=(a+b+c)*x*h from by intros; ring) _ _ _ _ _

open private calibrated_priced_column_removal from roadmap.critical_first_ordered_columns

/-- Subtract the whole union simultaneously from the positive-excess orbit
mass at no additional dimension power. -/
theorem calibrated_first_paid_matching_columns_removal (r : ℕ) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hr : (10+(r:ℝ))*exponent ε < 4-p) (hκ : 9*exponent ε < 1) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (w : Pos → f.support),
      let S := firstUnpaidExcessPatterns ε d T w
      let V := S.filter fun a => FirstPaidMatchingColumnRelation r a.circle
      firstExcessOrbitMass d w (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊ w) ≤
        firstExcessOrbitMass d w S-firstExcessOrbitMass d w V := by
  have h := calibrated_priced_column_removal r (fun _ => FirstPaidMatchingColumnRelation r)
    (fun ts => firstMatchingBudget ts+firstStemMatchingBudget ts) (paid_union_count r) hε hu fam hr hκ
  filter_upwards [h] with d hd f₀ f hf T w
  exact hd f hf T w le_rfl

/-- The explicit complement of the paid column families on each supported word. -/
noncomputable def firstMatchingColumnsResidual {f : DerivationTree →₀ ℝ} (r : ℕ) (ε : ℝ) (d T : ℕ) :
    FirstExcessSelector f := fun w =>
  let S := firstUnpaidExcessPatterns ε d T w
  S \ S.filter (fun p => FirstPaidMatchingColumnRelation r p.circle)

/-- A bound on the explicit complement suffices for the optimized physical
orbit count, with the original coefficient weight for every word. -/
theorem calibrated_first_matching_columns_residual_count (r : ℕ) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hr : (10+(r:ℝ))*exponent ε < 4-p) (hκ : 9*exponent ε < 1) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ,
      firstSelectedExcessCount d f (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊) ≤
        firstSelectedExcessCount d f (firstMatchingColumnsResidual r ε d T) := by
  filter_upwards [calibrated_first_paid_matching_columns_removal r hε hu fam hr hκ] with d hd f₀ f hf T
  unfold firstSelectedExcessCount
  apply Finset.sum_le_sum
  intro w _
  let S := firstUnpaidExcessPatterns ε d T w
  let V := S.filter (fun p => FirstPaidMatchingColumnRelation r p.circle)
  have ht : firstExcessOrbitMass d w (S \ V) + firstExcessOrbitMass d w V = firstExcessOrbitMass d w S :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  exact mul_le_mul_of_nonneg_left ((hd f hf T w).trans_eq (sub_eq_of_eq_add ht.symm)) (by positivity)

/-- The first positive-excess test may count only distinct column relations
on the explicit unpaid complement, with the same ten powers of the tree scale. -/
theorem calibrated_first_matching_columns_residual_circles (r : ℕ) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hr : (10+(r:ℝ))*exponent ε < 4-p) (hκ : 9*exponent ε < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ,
      firstSelectedExcessCount d f (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊) ≤
        A*(d:ℝ)^(10*exponent ε)*firstSelectedExcessCircleCount d f (firstMatchingColumnsResidual r ε d T) := by
  obtain ⟨A,hA,ht⟩ := calibrated_first_excess_circle_transfer hε hu fam
  refine ⟨A,hA,?_⟩
  filter_upwards [ht,calibrated_first_matching_columns_residual_count r hε hu fam hr hκ]
    with d ht hc f₀ f hf T
  apply (hc f hf T).trans (ht f hf _ ?_)
  intro w a ha
  have hs : a ∈ firstUnpaidExcessPatterns ε d T w := Finset.sdiff_subset ha
  simp only [firstUnpaidExcessPatterns,Finset.mem_filter,Finset.mem_univ,true_and] at hs
  obtain ⟨_,W,_⟩ := hs
  exact ⟨W⟩

end EllipsoidFitting.Roadmap.ProfileEscape
