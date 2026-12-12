import roadmap.critical_first_excess_root_rows

/-! # Ordered column matchings at the first positive excess

On each pair of trees the common columns can be matched in increasing or
decreasing order. Once the sets of partner trees are given, these matchings
are determined by rank. Boundary columns need no address, and splitting the
interiors at r positions costs only r powers of total word cost.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Cols (ts : Pos → DerivationTree) := CircleOccurrence (Shapes ts)
private abbrev Masks (ts : Pos → DerivationTree) := Cols ts → Finset Pos

private noncomputable def partners {ts : Pos → DerivationTree} (s : Setoid (Cols ts)) : Masks ts :=
  fun a => Finset.univ.filter (fun j => ∃ b, s.r a ⟨j,b⟩)

private noncomputable def rank {ts : Pos → DerivationTree} (M : Masks ts) (a : Cols ts) (j : Pos)
    (rev : Bool) := (Finset.univ.filter (fun b : Fin (Shapes ts a.1).circles =>
      j ∈ M ⟨a.1,b⟩ ∧ (if rev then a.2 < b else b < a.2))).card

private def orderedBy {ts : Pos → DerivationTree} (M : Masks ts) (O : Pos → Pos → Bool)
    (a b : Cols ts) : Prop :=
  b.1 ∈ M a ∧ a.1 ∈ M b ∧ rank M a b.1 false = rank M b a.1 (O a.1 b.1)

private abbrev Piece (r : ℕ) := Bool ⊕ Fin (r+1)
private abbrev Labels (r : ℕ) := Pos → Piece r → Finset Pos
private abbrev Cuts (ts : Pos → DerivationTree) (r : ℕ) := BoundedExceptionalSubset (Cols ts) r

private noncomputable def piece {ts : Pos → DerivationTree} {r : ℕ} (E : Cuts ts r) (a : Cols ts) : Piece r :=
  if a.2 = (Shapes ts a.1).left then Sum.inl false
  else if a.2 = (Shapes ts a.1).right then Sum.inl true
  else Sum.inr ⟨(E.val.filter fun b => b.1 = a.1 ∧ b.2.val ≤ a.2.val).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le ..).trans E.property)⟩

/-- Within each pair of trees the common columns match by increasing or decreasing rank.
After omitting the two boundary columns, the set of partner trees is constant on
intervals cut out by at most r interior addresses over the entire word. -/
def FirstOrderedColumnRelation {ts : Pos → DerivationTree} (r : ℕ) (s : Setoid (Cols ts)) : Prop :=
  (∃ O : Pos → Pos → Bool, ∀ a b, s.r a b ↔ orderedBy (partners s) O a b) ∧
  ∃ E : Cuts ts r, ∀ a b : Cols ts, a.1 = b.1 → piece E a = piece E b → partners s a = partners s b

private theorem labels_exist {ts : Pos → DerivationTree} {r : ℕ} (E : Cuts ts r) (M : Masks ts)
    (h : ∀ a b : Cols ts, a.1=b.1 → piece E a=piece E b → M a=M b) :
    ∃ L : Labels r, ∀ a : Cols ts, M a = L a.1 (piece E a) := by
  let L (i : Pos) (v : Piece r) := if hs : ∃ a : Cols ts, a.1=i ∧ piece E a=v then M hs.choose else ∅
  refine ⟨L, fun a => ?_⟩
  have hs : ∃ b : Cols ts, b.1 = a.1 ∧ piece E b = piece E a := ⟨a,rfl,rfl⟩
  simp only [L,dite_eq_left hs]
  exact h _ _ hs.choose_spec.1.symm hs.choose_spec.2.symm

private theorem encode_ordered {ts : Pos → DerivationTree} {r : ℕ} (s : Setoid (Cols ts))
    (h : FirstOrderedColumnRelation r s) :
    ∃ E : Cuts ts r, ∃ L : Labels r, ∃ O : Pos → Pos → Bool, ∀ a b,
      s.r a b ↔ orderedBy (fun u => L u.1 (piece E u)) O a b := by
  obtain ⟨⟨O,hO⟩,E,hE⟩ := h
  obtain ⟨L,hL⟩ := labels_exist E (partners s) hE
  exact ⟨E,L,O,fun a b => (hO a b).trans (by rw [funext hL])⟩

private theorem cuts_card (ts : Pos → DerivationTree) (r : ℕ) :
    Fintype.card (Cuts ts r) ≤ 17^r*(1+∑ i, (ts i).cost)^r := by
  have ncols : Fintype.card (Cols ts) = 2*(∑ i, (ts i).cost)+16 := by
    change Fintype.card (Σ i, Fin (Shapes ts i).circles) = _
    simp only [Fintype.card_sigma,Fintype.card_fin]
    change (∑ i, (Cactus.encode (ts i)).toShape.circles) = _
    simp only [Cactus.encode_circles,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rfl
  have he := card_boundedExceptionalSubset_le (α:=Cols ts) r
  rw [ncols,Nat.card_eq_fintype_card] at he
  have bound (n : ℕ) : 2*n+16+1 ≤ 17*(1+n) := by omega
  have hc := he.trans (Nat.pow_le_pow_left (bound _) r)
  exact hc.trans_eq (mul_pow ..)

/-- The count applies to actual distinct column relations, including their branch classes. -/
theorem first_ordered_column_count (r : ℕ) :
    ∃ K : ℕ, ∀ (ts : Pos → DerivationTree) (C : Finset (Setoid (Cols ts))),
      (∀ s ∈ C, FirstOrderedColumnRelation r s) →
      C.card ≤ K*(1+∑ i, (ts i).cost)^r := by
  let Data := Labels r × (Pos → Pos → Bool)
  refine ⟨Fintype.card Data * 17^r,?_⟩
  intro ts C hC
  let enc (s : C) := encode_ordered s.val (hC _ s.property)
  let E (s : C) := (enc s).choose
  let L (s : C) := (enc s).choose_spec.choose
  let O (s : C) := (enc s).choose_spec.choose_spec.choose
  let code (s : C) : Data × Cuts ts r := ((L s,O s),E s)
  have inj : Function.Injective code := by
    intro s t h
    have hL : L s=L t := congrArg (fun v => v.1.1) h
    have hO : O s=O t := congrArg (fun v => v.1.2) h
    have hE : E s=E t := congrArg Prod.snd h
    apply Subtype.ext
    ext a b
    have h₁ := (enc s).choose_spec.choose_spec.choose_spec a b
    have h₂ := (enc t).choose_spec.choose_spec.choose_spec a b
    change s.val.r a b ↔ orderedBy (fun u => L s u.1 (piece (E s) u)) (O s) a b at h₁
    rw [hL,hE,hO] at h₁
    exact h₁.trans h₂.symm
  have hc := cuts_card ts r
  have hi := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_prod] at hi
  exact hi.trans ((Nat.mul_le_mul_left _ hc).trans_eq (Nat.mul_assoc ..).symm)

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision ProperRecursion

private abbrev Pos := Fin (2*4*(0+2))
private noncomputable def gap (ts : Pos → DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :=
  (dimensionDeficit ts p).toNat-5

private theorem geom (S : Finset ℕ) : (∑ j ∈ S, (1/2:ℝ)^j) ≤ 2 := by
  have hs : S ⊆ Finset.range (S.sup id+1) := fun j hj => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (sum_geometric_two_le _)

private abbrev Sector := ∀ ts : Pos → DerivationTree, Setoid (CircleOccurrence (Shapes ts)) → Prop

private theorem priced_column_matching_cost_of_extensions (a : ℕ)
    (Q : ∀ {ts : Pos → DerivationTree}, TraceOverlapPattern (Shapes ts) → Prop)
    (hExt : ∃ A : ℕ, ∀ (j : ℕ) {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, Q p ∧ dimensionDeficit (fun i => (w i).val) p ≤ (5+j : ℕ)) →
      let X := 1+∑ i, (w i).val.cost
      F.card ≤ A*X^a*(16^3*X^9)^j*(F.image TraceOverlapPattern.circle).card) (r : ℕ) (P : Sector) (cap : (Pos → DerivationTree) → ℕ)
    (hcount : ∃ B : ℕ, ∀ ts (C : Finset (Setoid (CircleOccurrence (Shapes ts)))),
      (∀ s ∈ C, P ts s) → C.card ≤ B*(1+∑ i, (ts i).cost)^r*cap ts) :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (d : ℕ) (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      let ts := fun i => (w i).val
      let X := 1+∑ i, ((ts i).cost:ℝ)
      (2:ℝ)^80/d * X^9 ≤ 1/2 →
      (∀ p ∈ F, Q p ∧ P ts p.circle) →
      (∑ p ∈ F, firstExcessMatchingWeight d ts p) ≤ K*X^(a+r)*cap ts := by
  obtain ⟨A,hA⟩ := hExt
  obtain ⟨B,hB⟩ := hcount
  refine ⟨2*(A*B),?_⟩
  intro f d w F ts X hratio hF
  let S := F.image (gap ts)
  let q := (2:ℝ)^68/d
  let M : ℝ := (A:ℝ)*(B:ℝ)*X^(a+r)*cap ts
  let G (j : ℕ) := F.filter (fun p => gap ts p = j)
  have hx : 0 ≤ X := by dsimp [X]; positivity
  have hm : 0 ≤ M := by dsimp [M]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have price (j : ℕ) : (G j).card ≤
      A*(1+∑ i, (ts i).cost)^a*(16^3*(1+∑ i, (ts i).cost)^9)^j *
        (B*(1+∑ i, (ts i).cost)^r*cap ts) := by
    apply (hA j w (G j) (fun p hp => ?_)).trans
    · apply Nat.mul_le_mul_left
      apply hB ts
      rintro _ hs
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
      exact (hF _ (Finset.mem_filter.mp hp).1).2
    · obtain ⟨hf,hj⟩ := Finset.mem_filter.mp hp
      exact ⟨(hF _ hf).1,by dsimp [gap] at hj; change dimensionDeficit ts p ≤ _; omega⟩
  have hratio' : q*(16^3*X^9) ≤ 1/2 := by
    apply le_trans _ hratio
    dsimp only [q]
    rw [show (2:ℝ)^80=2^68*16^3 by norm_num]
    apply le_of_eq
    ring
  have one (j : ℕ) : (∑ p ∈ G j, firstExcessMatchingWeight d ts p) ≤ M*(1/2:ℝ)^j := by
    have he : (G j).card*(q^j) = ∑ p ∈ G j, firstExcessMatchingWeight d ts p := by
      calc _ = ∑ _ ∈ G j, q^j := by simp
           _ = _ := Finset.sum_congr rfl (fun p hp => congrArg (q^·) (Finset.mem_filter.mp hp).2.symm)
    have hc : ((G j).card:ℝ) ≤ A*X^a*(16^3*X^9)^j*(B*X^r*cap ts) := by
      dsimp only [X,ts]
      exact_mod_cast price j
    rw [←he]
    apply (mul_le_mul_of_nonneg_right hc (pow_nonneg hq j)).trans
    calc _ = M*(q*(16^3*X^9))^j := by dsimp [M]; rw [mul_pow q,pow_add]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hq (by positivity)) hratio' j) hm
  have tally := Finset.sum_fiberwise_of_maps_to (s:=F) (t:=S) (g:=gap ts)
    (fun p hp => Finset.mem_image_of_mem _ hp) (firstExcessMatchingWeight d ts)
  rw [←tally]
  calc _ ≤ ∑ j ∈ S, M*(1/2:ℝ)^j := Finset.sum_le_sum fun j _ => one j
       _ ≤ M*2 := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geom S) hm
       _ = _ := by dsimp [M]; push_cast; ring

private theorem priced_column_matching_cost (r : ℕ) (P : Sector) (cap : (Pos → DerivationTree) → ℕ)
    (hcount : ∃ B : ℕ, ∀ ts (C : Finset (Setoid (CircleOccurrence (Shapes ts)))),
      (∀ s ∈ C, P ts s) → C.card ≤ B*(1+∑ i, (ts i).cost)^r*cap ts) :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (d : ℕ) (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      let ts := fun i => (w i).val
      let X := 1+∑ i, ((ts i).cost:ℝ)
      (2:ℝ)^80/d * X^9 ≤ 1/2 →
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ P ts p.circle) →
      (∑ p ∈ F, firstExcessMatchingWeight d ts p) ≤ K*X^(10+r)*cap ts :=
  priced_column_matching_cost_of_extensions 10 (fun p => Nonempty (OverlapWickWitness p))
    first_excess_extensions_per_deficit r P cap hcount

/-- The discounted matching cost of the entire ordered sector, at all deficits,
has degree 10+r in total word cost whenever the per-deficit ratio is at most one half. -/
theorem first_ordered_excess_matching_cost (r : ℕ) :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (d : ℕ) (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      let ts := fun i => (w i).val
      let X := 1+∑ i, ((ts i).cost:ℝ)
      (2:ℝ)^80/d * X^9 ≤ 1/2 →
      (∀ p ∈ F, Nonempty (OverlapWickWitness p) ∧ FirstOrderedColumnRelation r p.circle) →
      (∑ p ∈ F, firstExcessMatchingWeight d ts p) ≤ K*X^(10+r) := by
  obtain ⟨B,hB⟩ := first_ordered_column_count r
  have h := priced_column_matching_cost r (fun _ => FirstOrderedColumnRelation r) (fun _ => 1)
    ⟨B,fun ts C hC => (hB ts C hC).trans_eq (Nat.mul_one _).symm⟩
  simpa only [Nat.cast_one,mul_one] using h

open private scheduled_cost from roadmap.critical_first_circle_window

private theorem calibrated_priced_column_removal_of_extensions (a : ℕ)
    (Q : ∀ {ts : Pos → DerivationTree}, TraceOverlapPattern (Shapes ts) → Prop)
    (hExt : ∃ A : ℕ, ∀ (j : ℕ) {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (F : Finset (TraceOverlapPattern (Shapes (fun i => (w i).val)))),
      (∀ p ∈ F, Q p ∧ dimensionDeficit (fun i => (w i).val) p ≤ (5+j : ℕ)) →
      let X := 1+∑ i, (w i).val.cost
      F.card ≤ A*X^a*(16^3*X^9)^j*(F.image TraceOverlapPattern.circle).card)
    (live : ∀ {ε : ℝ} {d T : ℕ} {f : DerivationTree →₀ ℝ} (w : Pos → f.support) p,
      p ∈ firstUnpaidExcessPatterns ε d T w → Q p) (r : ℕ) (P : Sector) (cap : (Pos → DerivationTree) → ℕ)
    (hcount : ∃ B : ℕ, ∀ ts (C : Finset (Setoid (CircleOccurrence (Shapes ts)))),
      (∀ s ∈ C, P ts s) → C.card ≤ B*(1+∑ i, (ts i).cost)^r*cap ts) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hr : ((a:ℝ)+(r:ℝ))*exponent ε < 4-p) (hκ : 9*exponent ε < 1) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (w : Pos → f.support),
      let ts := fun i => (w i).val
      let S := firstUnpaidExcessPatterns ε d T w
      let V := S.filter fun a => P ts a.circle
      cap ts ≤ firstMatchingBudget ts + firstStemMatchingBudget ts →
      firstExcessOrbitMass d w (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊ w) ≤
        firstExcessOrbitMass d w S-firstExcessOrbitMass d w V := by
  obtain ⟨K,hK⟩ := priced_column_matching_cost_of_extensions a Q hExt r P cap hcount
  obtain ⟨A,hA,hcost⟩ := scheduled_cost (a+r) hε hu fam
  obtain ⟨B,hB,hratio⟩ := calibrated_first_excess_circle_ratio hε hu fam
  have hsm := ((tendsto_rpow_atTop (sub_pos.mpr hκ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (8*B)
  have hbig := absorb_rpow_constant (p:= -(((a:ℝ)+(r:ℝ))*exponent ε)) (q:= -(4-p)) (by linarith) (K*A+1)
  filter_upwards [hcost,hratio,hsm,hbig,eventually_gt_atTop (0:ℕ)] with d hcost hratio hsm hbig hd f₀ f hf T w ts S V hmatch
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let X := 1+∑ i, ((ts i).cost:ℝ)
  have ht (i : Pos) : ts i ∈ f₀.support := hf (w i).property
  have hc := hcost ts ht
  have hb := hratio ts ht
  change (1+∑ i, ((ts i).cost:ℝ))^(a+r) ≤ A*(d:ℝ)^((↑(a+r:ℕ):ℝ)*exponent ε) at hc
  change (8*B:ℝ) ≤ (d:ℝ)^(1-9*exponent ε) at hsm
  have hhalf : (2:ℝ)^80/d*X^9 ≤ 1/2 := by
    change (2:ℝ)^78/d*X^9 ≤ B*(d:ℝ)^(9*exponent ε-1) at hb
    rw [show 9*exponent ε-1 = -(1-9*exponent ε) by ring,Real.rpow_neg hd'.le,←div_eq_mul_inv] at hb
    have hB' : B/(d:ℝ)^(1-9*exponent ε) ≤ 1/8 := (div_le_iff₀ (Real.rpow_pos_of_pos hd' _)).mpr (by linarith)
    have hpow : (2:ℝ)^80 = 4*2^78 := by norm_num
    rw [hpow,show (4*2^78/(d:ℝ))*X^9 = 4*(2^78/d*X^9) by ring]
    linarith only [hb,hB']
  apply firstExcessOrbitResidual_mass_le _ _ _ _ w V (Finset.filter_subset _ _)
  have hw := hK d w V hhalf (fun a ha => by
    obtain ⟨hs,hord⟩ := Finset.mem_filter.mp ha
    change a ∈ firstUnpaidExcessPatterns ε d T w at hs
    exact ⟨live w _ hs,hord⟩)
  have hprice := hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K)) (Nat.cast_nonneg (cap ts)))
  push_cast at hprice
  rw [←mul_assoc (K:ℝ) A] at hprice
  simp only [neg_neg] at hbig
  have hscale : 1 ≤ (d:ℝ)^(((a:ℝ)+(r:ℝ))*exponent ε) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ d by omega))
      (mul_nonneg (by positivity) (exponent_pos hu).le)
  have hfloor := Nat.lt_floor_add_one ((d:ℝ)^(4-p))
  have hslack : K*A*(d:ℝ)^(((a:ℝ)+(r:ℝ))*exponent ε) ≤ (⌊(d:ℝ)^(4-p)⌋₊:ℝ) := by
    nlinarith only [hbig,hscale,hfloor]
  apply (hprice.trans (mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg _))).trans
  exact_mod_cast Nat.mul_le_mul_left ⌊(d:ℝ)^(4-p)⌋₊ hmatch

private theorem calibrated_priced_column_removal (r : ℕ) (P : Sector) (cap : (Pos → DerivationTree) → ℕ)
    (hcount : ∃ B : ℕ, ∀ ts (C : Finset (Setoid (CircleOccurrence (Shapes ts)))),
      (∀ s ∈ C, P ts s) → C.card ≤ B*(1+∑ i, (ts i).cost)^r*cap ts) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hr : (10+(r:ℝ))*exponent ε < 4-p) (hκ : 9*exponent ε < 1) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (w : Pos → f.support),
      let ts := fun i => (w i).val
      let S := firstUnpaidExcessPatterns ε d T w
      let V := S.filter fun a => P ts a.circle
      cap ts ≤ firstMatchingBudget ts + firstStemMatchingBudget ts →
      firstExcessOrbitMass d w (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊ w) ≤
        firstExcessOrbitMass d w S-firstExcessOrbitMass d w V :=
  calibrated_priced_column_removal_of_extensions 10 (fun p => Nonempty (OverlapWickWitness p))
    first_excess_extensions_per_deficit (fun _ _ h => (first_unpaid_excess_middle h).1) r P cap hcount hε hu fam hr hκ

/-- The ordered columns make an affordable competitor for the actual positive-excess
orbit residual on each word admitting a tree or stem matching. -/
theorem calibrated_first_ordered_excess_removal (r : ℕ) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hr : (10+(r:ℝ))*exponent ε < 4-p) (hκ : 9*exponent ε < 1) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (w : Pos → f.support),
      let ts := fun i => (w i).val
      let S := firstUnpaidExcessPatterns ε d T w
      let V := S.filter fun a => FirstOrderedColumnRelation r a.circle
      0 < firstMatchingBudget ts + firstStemMatchingBudget ts →
      firstExcessOrbitMass d w (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊ w) ≤
        firstExcessOrbitMass d w S-firstExcessOrbitMass d w V := by
  obtain ⟨B,hB⟩ := first_ordered_column_count r
  exact calibrated_priced_column_removal r (fun _ => FirstOrderedColumnRelation r) (fun _ => 1)
    ⟨B,fun ts C hC => (hB ts C hC).trans_eq (Nat.mul_one _).symm⟩ hε hu fam hr hκ

/-- The 201/100 schedule pays thirteen interior cuts and all row extensions. -/
theorem first_ordered_excess_powers_at_201_100 :
    (10+(13:ℝ))*exponent (sevenFourthsMomentSlack (201/100)) < 4-(201/100:ℝ) ∧
      9*exponent (sevenFourthsMomentSlack (201/100)) < 1 := by
  norm_num [sevenFourthsMomentSlack,exponent,min_def]

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph

/-- Even a single stem level admits a rooted, boundary-preserving isomorphism
with neither orientation on its numbered columns. It fixes the two outer
boundaries and exchanges the two ports of its child. -/
theorem first_wrapped_column_order_obstruction (τ : FramedShape) (hs : τ.BoundarySymmetric) :
    ∃ e : BipartiteShape.Iso τ.wrap.toShape τ.wrap.toShape,
      ¬ Monotone e.circle ∧ ¬ Antitone e.circle := by
  let u := (τ.transposeIso hs).symm
  let e := FramedShape.wrapReverseIso u
  have ha : e.circle (τ.wrapEmbedding.circle τ.toShape.left) = τ.wrapEmbedding.circle τ.toShape.right :=
    (FramedShape.wrapReverseIso_circle_old u _).trans (congrArg _ u.right)
  have hb : e.circle (τ.wrapEmbedding.circle τ.toShape.right) = τ.wrapEmbedding.circle τ.toShape.left :=
    (FramedShape.wrapReverseIso_circle_old u _).trans (congrArg _ u.left)
  refine ⟨e,?_,?_⟩
  · intro h
    have hz := h (show τ.wrapEmbedding.circle τ.toShape.left ≤ τ.wrapEmbedding.circle τ.toShape.right from by
      change (2:ℕ) ≤ 3; decide)
    rw [ha,hb] at hz
    exact (by decide : ¬(3:ℕ) ≤ 2) hz
  · intro h
    have hz := h (show τ.wrap.toShape.left ≤ τ.wrap.toShape.right from by change (0:ℕ) ≤ 1; decide)
    rw [e.left,e.right] at hz
    exact (by decide : ¬(1:ℕ) ≤ 0) hz

end EllipsoidFitting.Roadmap.ShortCollision
