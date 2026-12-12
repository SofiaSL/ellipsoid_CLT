import roadmap.critical_glue_fiber_root_count
import roadmap.critical_glue_index
import roadmap.critical_glue

/-!
# Critical glue fiber unit tail

This module collects the following parts, each in its own section:

- `critical_nonback_pinned_relabel`: Multiplicity of the contracted glue coordinate
- `critical_nonback_pinned_orbit_sum`: Summing the contracted first-location field with the glue removed
- `critical_glue_fiber_canonical`: The canonical erased glue is the least empty Fourier column
- `critical_glue_fiber_unit`: Exact error from setting contracted orbit coefficients to one
- `critical_glue_fiber_unit_tail`: Negligible signed error from unit coefficients beyond one shared row
-/

/-! ## `critical_nonback_pinned_relabel` -/

section

/-! # Multiplicity of the contracted glue coordinate

After the shared boundary incidence is contracted, transposing the glue with
any unused physical column preserves the contracted Hermite array. All these
placements give the same signed coefficient and external entry. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private coordinate_card_balance from graph.horizontal.full_backtrack
open private shared_card from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (sharedCols mem_shared)

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

/-- Apply one permutation to the physical columns of both trees. -/
def permuteColumns (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) : PairRecord f d m :=
  ⟨z.1,z.2.1,⟨z.2.2.leftSquare,z.2.2.rightSquare,z.2.2.leftCircle.trans e.toEmbedding,
    z.2.2.rightCircle.trans e.toEmbedding,congrArg e z.2.2.glue⟩⟩

private theorem permute_placed (T : BipartiteShape) (hT : ∀ a b,T.index a b≤2)
    (s : Fin T.squares ↪ Fin m) (c : Fin T.circles ↪ Fin d) (e : Equiv.Perm (Fin d)) (r : Fin m) (j : Fin d) :
    T.placedIndex hT s (c.trans e.toEmbedding) r (e j)=T.placedIndex hT s c r j := by
  by_cases h : r∈Set.range s
  · obtain ⟨a,rfl⟩ := h
    by_cases hc : j∈Set.range c
    · obtain ⟨b,rfl⟩ := hc
      exact (T.placedIndex_apply hT s (c.trans e.toEmbedding) a b).trans (T.placedIndex_apply hT s c a b).symm
    · rw [T.placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hc]
      exact T.placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ (fun ⟨b,hb⟩ => hc ⟨b,e.injective hb⟩)
  · rw [T.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h,T.placedIndex_eq_zero_of_not_mem_squareRange _ _ _ h]

private theorem permute_left (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) (r : Fin m) (j : Fin d) :
    leftIndex (permuteColumns e z).2.2 r (e j)=leftIndex z.2.2 r j :=
  permute_placed _ _ _ _ _ _ _

private theorem permute_right (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) (r : Fin m) (j : Fin d) :
    rightIndex (permuteColumns e z).2.2 r (e j)=rightIndex z.2.2 r j :=
  permute_placed _ _ _ _ _ _ _

private theorem permute_contracted (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) (r s : Fin m) (j : Fin d) :
    replaceCell (pairIndex (permuteColumns e z).2.2) r (permuteColumns e z).glue 0 s (e j)=
      replaceCell (pairIndex z.2.2) r z.glue 0 s j := by
  have hg : (permuteColumns e z).glue=e z.glue := rfl
  simp only [replaceCell,Prod.mk.injEq,hg,e.injective.eq_iff,pairIndex,permute_left,permute_right]

private theorem permute_contacts (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) :
    circleRepeats (permuteColumns e z).2.2=circleRepeats z.2.2 := by
  have hF : sharedCols (permuteColumns e z)=(sharedCols z).map e.toEmbedding := by
    ext x
    obtain ⟨j,rfl⟩ := e.surjective x
    rw [mem_shared,Finset.mem_map]
    have hh (c : Finset (Fin d)) : (∃ j'∈c,e.toEmbedding j'=e j) ↔ j∈c := by simp
    rw [hh,mem_shared]
    have hrange {α : Type} (c : α ↪ Fin d) : e j∈Set.range (c.trans e.toEmbedding) ↔ j∈Set.range c := by
      constructor
      · rintro ⟨a,h⟩; exact ⟨a,e.injective h⟩
      · rintro ⟨a,h⟩; exact ⟨a,congrArg e h⟩
    exact and_congr (hrange _) (hrange _)
  have h := shared_card (permuteColumns e z)
  rw [hF,Finset.card_map,shared_card] at h
  omega

private theorem permute_nonback (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) :
    terminalNonback (permuteColumns e z) ↔ terminalNonback z := by
  have hF : (permuteColumns e z).2.2.Fresh ↔ z.2.2.Fresh := by
    constructor
    · exact fun h => ⟨h.1,fun a b hh => h.2 a b (congrArg e hh)⟩
    · exact fun h => ⟨h.1,fun a b hh => h.2 a b (e.injective hh)⟩
  have hB : (permuteColumns e z).2.2.Backtracks ↔ z.2.2.Backtracks := by
    constructor
    · rintro ⟨p,hs,hc⟩
      exact ⟨p,hs,fun j => e.injective (hc j)⟩
    · rintro ⟨p,hs,hc⟩
      exact ⟨p,hs,fun j => congrArg e (hc j)⟩
  exact and_congr (not_congr hF) (not_congr hB)

/-- The glue and every unused original column. -/
noncomputable def availableGlue (z : PairRecord f d m) : Finset (Fin d) :=
  insert z.glue z.2.2.coordinateLabelsᶜ

theorem labels_iff (z : PairRecord f d m) (j : Fin d) :
    j∈z.2.2.coordinateLabels ↔ j∈Set.range z.2.2.leftCircle ∨ j∈Set.range z.2.2.rightCircle := by
  simp only [PairLabeling.coordinateLabels,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range]

theorem availableGlue_card (z : PairRecord f d m) :
    (availableGlue z).card=d-z.2.2.coordinateLabels.card+1 := by
  have hg := (labels_iff z z.glue).mpr (Or.inl (Set.mem_range_self _))
  simp [availableGlue,hg,Finset.card_compl]

theorem unused_empty (z : PairRecord f d m) {b : Fin d} (h : b∉z.2.2.coordinateLabels) (r s : Fin m) :
    replaceCell (pairIndex z.2.2) r z.glue 0 s b=0 := by
  have hh := not_or.mp (fun h' => h ((labels_iff z _).mpr h'))
  have hl := (Cactus.encode z.1.val).toShape.placedIndex_eq_zero_of_not_mem_circleRange
    (Cactus.encode_index_le_two _) z.2.2.leftSquare z.2.2.leftCircle s hh.1
  have hr := (Cactus.encode z.2.1.val).toShape.placedIndex_eq_zero_of_not_mem_circleRange
    (Cactus.encode_index_le_two _) z.2.2.rightSquare z.2.2.rightCircle s hh.2
  have hl' : leftIndex z.2.2 s b=0 := hl
  have hr' : rightIndex z.2.2 s b=0 := hr
  simp only [replaceCell,pairIndex,hl',hr',ite_self]

/-- Every alternative glue gives a distinct labeled pair in the contracted fiber. -/
noncomputable def glueOrbit (z : PairRecord f d m) : Finset (PairRecord f d m) :=
  (availableGlue z).image fun j => permuteColumns (Equiv.swap z.glue j) z

theorem glueOrbit_card (z : PairRecord f d m) :
    (glueOrbit z).card=d-z.2.2.coordinateLabels.card+1 := by
  rw [glueOrbit,Finset.card_image_of_injective,availableGlue_card]
  intro a b h
  have hh := congrArg (fun w : PairRecord f d m => w.glue) h
  change Equiv.swap z.glue a z.glue=Equiv.swap z.glue b z.glue at hh
  simpa only [Equiv.swap_apply_left] using hh

private theorem permute_overlap (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) (h : glueOverlap z) :
    glueOverlap (permuteColumns e z) := by
  refine ⟨(permute_contacts e z).trans h.1,?_⟩
  intro hd
  obtain ⟨hl,hr,_⟩ := overlapRow_spec z h
  have hh := hd (overlapRow z h) (e z.glue)
  rw [permute_left,permute_right,hl,hr] at hh
  exact (by decide : ¬((1:Fin 3)=0 ∨ (1:Fin 3)=0)) hh

private theorem permute_row (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) (h : glueOverlap z) :
    overlapRow (permuteColumns e z) (permute_overlap e z h)=overlapRow z h := by
  obtain ⟨hl,hr,_⟩ := overlapRow_spec z h
  obtain ⟨_,_,ha⟩ := overlapRow_spec _ (permute_overlap e z h)
  by_contra hn
  have hk : (overlapRow z h,e z.glue) ≠
      (overlapRow (permuteColumns e z) (permute_overlap e z h),(permuteColumns e z).glue) :=
    fun he => hn (congrArg Prod.fst he).symm
  have hh := ha _ _ hk
  rw [permute_left,permute_right,hl,hr] at hh
  exact (by decide : ¬((1:Fin 3)=0 ∨ (1:Fin 3)=0)) hh

private theorem boundary_ne (z : PairRecord f d m) : z.source≠z.glue ∧ z.target≠z.glue := by
  constructor
  · intro h
    have hh := congrArg Fin.val (z.2.2.leftCircle.injective h)
    change 0=1 at hh
    omega
  · intro h
    have hh := congrArg Fin.val (z.2.2.rightCircle.injective (h.trans z.2.2.glue))
    change 1=0 at hh
    omega

private theorem swap_branch (z : PairRecord f d m) (h : glueOverlap z) {b : Fin d} (hb : b∈availableGlue z) :
    let e := Equiv.swap z.glue b
    glueBranch (permuteColumns e z) (permute_overlap e z h) 0 = glueBranch z h 0 ∧
      (permuteColumns e z).source=z.source ∧ (permuteColumns e z).target=z.target := by
  intro e
  have had := Finset.mem_insert.mp hb
  have sout := (labels_iff z z.source).mpr (Or.inl (Set.mem_range_self _))
  have tout := (labels_iff z z.target).mpr (Or.inr (Set.mem_range_self _))
  have fix (c : Fin d) (hc : c∈z.2.2.coordinateLabels) (hne : c≠z.glue) : e c=c := by
    rcases had with he|hu
    · simp [e,he]
    · exact Equiv.swap_apply_of_ne_of_ne hne (fun he => (Finset.mem_compl.mp hu) (he ▸ hc))
  refine ⟨?_,fix _ sout (boundary_ne z).1,fix _ tout (boundary_ne z).2⟩
  funext s x
  obtain ⟨j,rfl⟩ := e.surjective x
  unfold glueBranch
  rw [permute_row,permute_contracted]
  rcases had with he|hu
  · simp [e,he]
  · obtain ⟨hl,hr,_⟩ := overlapRow_spec z h
    have h₁ := contracted_glue_empty z (overlapRow z h) hl hr s
    have h₂ := unused_empty z (Finset.mem_compl.mp hu) (overlapRow z h) s
    by_cases hg : j=z.glue
    · rw [hg]
      simp only [e,Equiv.swap_apply_left,h₁,h₂]
    · by_cases hbj : j=b
      · rw [hbj]
        simp only [e,Equiv.swap_apply_right,h₁,h₂]
      · rw [show e j=j from Equiv.swap_apply_of_ne_of_ne hg hbj]

/-- Every placement in this orbit has identical endpoints, signed amplitude,
terminal predicate and *contracted* Hermite monomial. The number of members
is the number of unused coordinate labels plus the original glue. -/
theorem glueOrbit_same_contracted (ε : ℝ) (z : PairRecord f d m) (h : glueOverlap z)
    {y : PairRecord f d m} (hy : y∈glueOrbit z) :
    ∃ hy' : glueOverlap y, glueBranch y hy' 0=glueBranch z h 0 ∧ y.source=z.source ∧ y.target=z.target ∧
      (terminalNonback y ↔ terminalNonback z) ∧
      terminalAmplitude (d:=d) ε f y.1 y.2.1=terminalAmplitude (d:=d) ε f z.1 z.2.1 := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hF,hi,hj⟩ := swap_branch z h hb
  exact ⟨permute_overlap _ _ h,hF,hi,hj,permute_nonback _ _,rfl⟩

/-- At zero extra circle contacts the exact multiplicity is determined by
the two tree costs. -/
theorem glueOrbit_card_cost (z : PairRecord f d m) (hk : circleRepeats z.2.2=0) :
    (glueOrbit z).card=d-2*(z.1.val.cost+z.2.1.val.cost) := by
  have hh := coordinate_card_balance z.2.2
  change z.2.2.coordinateLabels.card+(sharedCols z).card=
    (Cactus.encode z.1.val).toShape.circles+(Cactus.encode z.2.1.val).toShape.circles at hh
  rw [shared_card,hk,Cactus.encode_circles,Cactus.encode_circles] at hh
  have hd := Finset.card_le_univ z.2.2.coordinateLabels
  rw [Fintype.card_fin] at hd
  rw [glueOrbit_card]
  omega

/-- Sum the actual signed contracted summands over the glue orbit at its
external entry. This accounts for the coefficient `1/d` and for all
physical columns that can play the role of the erased glue. -/
theorem contracted_orbit_contribution (ε : ℝ) (z : PairRecord f d m) (hz : glueOverlap z)
    (hn : terminalNonback z) (v : Fin m → Fin d → ℝ) :
    (1/(d:ℝ))*(∑ y ∈ glueOrbit z, if hy : glueOverlap y then
      if terminalNonback y ∧ y.source=z.source ∧ y.target=z.target then
        terminalAmplitude (d:=d) ε f y.1 y.2.1*coordinateHermite (glueBranch y hy 0) v else 0 else 0)=
      (((d-2*(z.1.val.cost+z.2.1.val.cost):ℕ):ℝ)/d)*
        terminalAmplitude (d:=d) ε f z.1 z.2.1 * coordinateHermite (glueBranch z hz 0) v := by
  let V := terminalAmplitude (d:=d) ε f z.1 z.2.1 * coordinateHermite (glueBranch z hz 0) v
  have he := Finset.sum_congr (s₁:=glueOrbit z) (s₂:=glueOrbit z) (g:=fun _ => V) rfl
    (f:=fun y => if hy : glueOverlap y then if terminalNonback y ∧ y.source=z.source ∧ y.target=z.target then
      terminalAmplitude (d:=d) ε f y.1 y.2.1*coordinateHermite (glueBranch y hy 0) v else 0 else 0) (by
      intro y hy
      obtain ⟨h,hF,hi,hj,hn',ha⟩ := glueOrbit_same_contracted ε z hz hy
      simp only [dite_eq_left h,hn'.mpr hn,hi,hj,and_self,ite_true,hF,ha,V])
  rw [he,Finset.sum_const,nsmul_eq_mul,glueOrbit_card_cost z hz.1]
  dsimp only [V]
  ring

open Filter Topology OriginalEstimatesProof ProperRecursion in
/-- At the full witness cutoff the contracted orbit's factor converges to
one uniformly over both trees, including at the largest permitted cost. -/
theorem calibrated_glue_orbit_fraction {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (b : ℕ → ℕ → ℝ) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (m : ℕ) (z : PairRecord f d m), circleRepeats z.2.2=0 →
        1-(d:ℝ)^(-(3/4:ℝ)) ≤ ((glueOrbit z).card:ℝ)/d ∧ ((glueOrbit z).card:ℝ)/d ≤ 1 := by
  filter_upwards [witness_pair_columns hε hu,eventually_ge_atTop (1:ℕ)] with d hcol hd f m z hk
  let S := (witness hε hu).size d
  let n := 2*(z.1.val.cost+z.2.1.val.cost)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have ht : z.1.val.cost ≤ S := retained_support_cost _ _ _ _ _ z.1.property
  have hu' : z.2.1.val.cost ≤ S := retained_support_cost _ _ _ _ _ z.2.1.property
  have hn : n≤4*S := by dsimp [n]; omega
  have hx : ((d:ℝ)^(1/4:ℝ))^2=(d:ℝ)^(1/2:ℝ) := by
    rw [←Real.rpow_mul_natCast hd0.le]; norm_num
  have hx0 := Real.rpow_nonneg hd0.le (1/4:ℝ)
  have hc : (n:ℝ)≤(d:ℝ)^(1/4:ℝ) := by
    have hh : (4*(S:ℝ)+1)^2≤((d:ℝ)^(1/4:ℝ))^2 := hx.symm ▸ hcol
    have h : (n:ℝ) ≤ 4*S := by exact_mod_cast hn
    nlinarith only [hh,h,hx0,Nat.cast_nonneg (α:=ℝ) S]
  have hnd : n≤ d := by
    exact_mod_cast hc.trans ((Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/4:ℝ)≤1)).trans_eq (Real.rpow_one _))
  rw [glueOrbit_card_cost z hk]
  change _ ≤ ((d-n:ℕ):ℝ)/d ∧ ((d-n:ℕ):ℝ)/d≤1
  rw [Nat.cast_sub hnd]
  have he : (d:ℝ)^(-(3/4:ℝ))*(d:ℝ)=(d:ℝ)^(1/4:ℝ) := by
    rw [←Real.rpow_add_one hd0.ne']; norm_num
  constructor
  · apply (le_div_iff₀ hd0).mpr
    rw [sub_mul,one_mul,he]
    linarith only [hc]
  · apply (div_le_iff₀ hd0).mpr
    linarith only [Nat.cast_nonneg (α:=ℝ) n]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_pinned_orbit_sum` -/

section

/-! # Summing the contracted first-location field with the glue removed

Each placement uses the least available column as its representative glue.
Summing its original orbit gives one signed summand in the external entry,
weighted by the exact number of available labels divided by the dimension. -/

open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (labels_iff)

variable {d m : ℕ} {f : DerivationTree →₀ ℝ}

abbrev move (z : PairRecord f d m) (b : Fin d) := permuteColumns (Equiv.swap z.glue b) z

theorem available_self (z : PairRecord f d m) : z.glue∈availableGlue z := Finset.mem_insert_self _ _

private theorem permute_label (e : Equiv.Perm (Fin d)) (z : PairRecord f d m) (j : Fin d) :
    e j∈(permuteColumns e z).2.2.coordinateLabels ↔ j∈z.2.2.coordinateLabels := by
  rw [labels_iff,labels_iff]
  have h {α : Type} (c : α ↪ Fin d) : e j∈Set.range (c.trans e.toEmbedding) ↔ j∈Set.range c := by
    exact ⟨fun ⟨a,h⟩ => ⟨a,e.injective h⟩,fun ⟨a,h⟩ => ⟨a,congrArg e h⟩⟩
  exact or_congr (h _) (h _)

theorem move_available (z : PairRecord f d m) {b : Fin d} (hb : b∈availableGlue z) :
    availableGlue (move z b)=availableGlue z := by
  ext x
  let e := Equiv.swap z.glue b
  obtain ⟨j,rfl⟩ := e.surjective x
  have h : e j∈availableGlue (move z b) ↔ j∈availableGlue z := by
    simp only [availableGlue,Finset.mem_insert,Finset.mem_compl]
    change e j=e z.glue ∨ e j∉(permuteColumns e z).2.2.coordinateLabels ↔ _
    rw [e.injective.eq_iff,permute_label]
  rw [h]
  by_cases ha : j=z.glue
  · simp [e,ha,hb,available_self]
  · by_cases hc : j=b
    · simp [e,hc,hb,available_self]
    · rw [show e j=j from Equiv.swap_apply_of_ne_of_ne ha hc]

private theorem fixed_ne (z : PairRecord f d m) {x b : Fin d} (hx : x∈z.2.2.coordinateLabels)
    (hxg : x≠z.glue) (hb : b∈availableGlue z) : x≠b := by
  rintro rfl
  rcases Finset.mem_insert.mp hb with h|h
  · exact hxg h
  · exact (Finset.mem_compl.mp h) hx

private theorem move_twice (z : PairRecord f d m) {b c : Fin d} (hb : b∈availableGlue z) (hc : c∈availableGlue z) :
    move (move z b) c=move z c := by
  have hgl : (move z b).glue=b := Equiv.swap_apply_left ..
  have hpoint (x : Fin d) (hx : x∈z.2.2.coordinateLabels) :
      Equiv.swap (move z b).glue c (Equiv.swap z.glue b x)=Equiv.swap z.glue c x := by
    rw [hgl]
    by_cases hh : x=z.glue
    · simp only [hh,Equiv.swap_apply_left]
    · have hxb := fixed_ne z hx hh hb
      have hxc := fixed_ne z hx hh hc
      rw [Equiv.swap_apply_of_ne_of_ne hh hxb,Equiv.swap_apply_of_ne_of_ne hxb hxc,Equiv.swap_apply_of_ne_of_ne hh hxc]
  apply congrArg (fun L : CactusPair z.1.val z.2.1.val d m => (⟨z.1,z.2.1,L⟩ : PairRecord f d m))
  apply PairLabeling.ext <;> apply Function.Embedding.ext <;> intro j
  · rfl
  · rfl
  · exact hpoint _ ((labels_iff z _).mpr (Or.inl (Set.mem_range_self j)))
  · exact hpoint _ ((labels_iff z _).mpr (Or.inr (Set.mem_range_self j)))

private theorem move_self (z : PairRecord f d m) : move z z.glue=z := by
  change permuteColumns (Equiv.swap z.glue z.glue) z=z
  rw [Equiv.swap_self]
  obtain ⟨t,u,L⟩ := z
  apply congrArg (fun K : CactusPair t.val u.val d m => (⟨t,u,K⟩ : PairRecord f d m))
  apply PairLabeling.ext <;> rfl

theorem mem_own_orbit (z : PairRecord f d m) : z∈glueOrbit z :=
  Finset.mem_image.mpr ⟨z.glue,available_self z,move_self z⟩

private theorem orbit_agrees (z : PairRecord f d m) {y : PairRecord f d m} (hy : y∈glueOrbit z) :
    glueOrbit y=glueOrbit z := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  unfold glueOrbit
  rw [move_available z hb]
  exact Finset.image_congr fun c hc => move_twice z hb hc

/-- The copy of a placement whose glue has the least possible physical label. -/
noncomputable def canonicalGlue (z : PairRecord f d m) : PairRecord f d m :=
  move z ((availableGlue z).min' ⟨_,available_self z⟩)

private theorem canonical_mem (z : PairRecord f d m) : canonicalGlue z∈glueOrbit z :=
  Finset.mem_image.mpr ⟨_,(availableGlue z).min'_mem _,rfl⟩

private theorem canonical_of_orbit (z : PairRecord f d m) {y : PairRecord f d m} (hy : y∈glueOrbit z) :
    canonicalGlue y=canonicalGlue z := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  have he := move_available z hb
  have hh : (availableGlue (move z b)).min' ⟨_,available_self _⟩=(availableGlue z).min' ⟨_,available_self _⟩ := by
    congr 1
  unfold canonicalGlue
  rw [hh]
  exact move_twice z hb (Finset.min'_mem _ _)

/-- One representative for each possible choice of labeled data after the glue is erased. -/
noncomputable def contractedRepresentatives (f : DerivationTree →₀ ℝ) (d m : ℕ) : Finset (PairRecord f d m) :=
  Finset.univ.image canonicalGlue

theorem canonicalGlue_fiber {z : PairRecord f d m} (hz : z∈contractedRepresentatives f d m) :
    Finset.univ.filter (fun y : PairRecord f d m => canonicalGlue y=z)=glueOrbit z := by
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
  have hw := canonical_mem w
  rw [orbit_agrees w hw]
  ext y
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨fun hy => ?_,fun h => canonical_of_orbit w h⟩
  have hm := canonical_mem y
  rw [hy] at hm
  have he := (orbit_agrees y hm).symm.trans (orbit_agrees w hw)
  exact he ▸ mem_own_orbit y

noncomputable def contractedSummand (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (z : PairRecord f d m) : ℝ :=
  if h : glueOverlap z then if terminalNonback z ∧ z.source=i ∧ z.target=j then
    terminalAmplitude (d:=d) ε f z.1 z.2.1*coordinateHermite (glueBranch z h 0) v else 0 else 0

theorem summand_on_orbit (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    (i j : Fin d) (z : PairRecord f d m) {y : PairRecord f d m} (hy : y∈glueOrbit z) :
    contractedSummand ε f v i j y=contractedSummand ε f v i j z := by
  by_cases h : glueOverlap z
  · obtain ⟨hy',hF,hi,hj,hn,ha⟩ := glueOrbit_same_contracted ε z h hy
    simp only [contractedSummand,dite_eq_left h,dite_eq_left hy',hF,hi,hj,hn,ha]
  · have hh : ¬glueOverlap y := by
      intro hg
      have hz : z∈glueOrbit y := (orbit_agrees z hy).symm ▸ mem_own_orbit z
      obtain ⟨h',_⟩ := glueOrbit_same_contracted ε y hg hz
      exact h h'
    simp only [contractedSummand,dite_eq_right h,dite_eq_right hh]

/-- The contracted first-location matrix using one placement per glue orbit.
Its signed terms retain the exact ratio of allowable glue labels to dimension. -/
noncomputable def contractedRepresentativeField (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d := fun i j =>
  ∑ z ∈ contractedRepresentatives f d m, (((d-2*(z.1.val.cost+z.2.1.val.cost):ℕ):ℝ)/d)*
    contractedSummand ε f v i j z

/-- On every sample the original contracted field, with its Gaussian factor
`1/d`, equals the signed sum over the actual canonical placements. -/
theorem contracted_glue_field_sum (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    (1/(d:ℝ)) • glueBranchField ε f 0 v=contractedRepresentativeField ε f v := by
  ext i j
  let V := contractedSummand ε f v i j
  change (1/(d:ℝ))*(∑ z,V z) = ∑ z∈contractedRepresentatives f d m, _*V z
  have hm (z : PairRecord f d m) (_ : z∈Finset.univ) : canonicalGlue z∈contractedRepresentatives f d m :=
    Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  rw [←Finset.sum_fiberwise_of_maps_to (g:=canonicalGlue) hm V,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [canonicalGlue_fiber hz,
    Finset.sum_congr rfl (fun y (hy : y∈glueOrbit z) => summand_on_orbit ε f v i j z hy),Finset.sum_const,nsmul_eq_mul]
  by_cases h : glueOverlap z
  · rw [glueOrbit_card_cost z h.1]
    ring
  · simp [V,contractedSummand,h]

/-- Exact split of the original remaining signed field with its contracted
part evaluated once per glue orbit. -/
theorem remaining_contacts_canonical_expansion (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    remainingPaidContacts ε f v =
      pairSector f (terminalAmplitude (d:=d) ε f) (fun z => (terminalNonback z ∧ ¬paidContacts z) ∧ ¬glueOverlap z) v +
      glueBranchField ε f 2 v + contractedRepresentativeField ε f v := by
  rw [remaining_contacts_glue_expansion,contracted_glue_field_sum]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_fiber_canonical` -/

section

/-! # The canonical erased glue is the least empty Fourier column

For a canonical contracted representative, the physical array itself fixes
the invisible glue. Consequently the representative fiber has dimension-free
orbit weight. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (labels_iff unused_empty)
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)
open private T from roadmap.critical_nonback_geometry
open private only_glue from roadmap.critical_nonback_geometry_orbits
open EllipsoidFitting.Roadmap.FirstFluctuation (available_self move_available move)
open private fixed_glue_orbit_sum price from roadmap.critical_glue_fiber_root_count

variable {f : DerivationTree →₀ ℝ} {d m h : ℕ}

theorem availableGlue_eq_empty_columns (z : PairRecord f d m) (hz : glueOverlap z) :
    availableGlue z=Finset.univ.filter (fun c => ∀ s,glueIndex z 0 s c=0) := by
  ext c
  simp only [availableGlue,Finset.mem_insert,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro (rfl|hc) s
    · rw [glueIndex,dite_eq_left hz]
      exact contracted_glue_empty z _ (overlapRow_spec z hz).1 (overlapRow_spec z hz).2.1 s
    · rw [glueIndex,dite_eq_left hz]
      exact unused_empty z hc _ s
  · intro he
    by_cases hc : c=z.glue
    · exact Or.inl hc
    right
    intro hlabel
    have hzero (s) : pairIndex z.2.2 s c=0 := by
      have h := he s
      simpa only [glueIndex,dite_eq_left hz,glueBranch,replaceCell,Prod.mk.injEq,hc,and_false,ite_false] using h
    rcases (labels_iff z c).mp hlabel with ⟨b,rfl⟩|⟨b,rfl⟩
    · obtain ⟨r,hr⟩ := Cactus.encode_circle_not_isolated z.1.val b
      have hpos : leftIndex z.2.2 (z.2.2.leftSquare r) (z.2.2.leftCircle b)≠0 :=
        fun h => hr (by simpa only [leftIndex,placedIndex_apply,Fin.val_zero] using congrArg Fin.val h)
      have hh := hzero (z.2.2.leftSquare r)
      exact hpos (by simpa only [pairIndex,ite_eq_right hpos] using hh)
    · have hnot : z.2.2.rightCircle b ∉ Set.range z.2.2.leftCircle :=
        fun hh => hc (only_glue z hz.1 hh (Set.mem_range_self b))
      obtain ⟨r,hr⟩ := Cactus.encode_circle_not_isolated z.2.1.val b
      have hL : leftIndex z.2.2 (z.2.2.rightSquare r) (z.2.2.rightCircle b)=0 :=
        (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hnot
      have hh := hzero (z.2.2.rightSquare r)
      simp only [pairIndex,hL,ite_true] at hh
      exact hr (by simpa only [rightIndex,placedIndex_apply,Fin.val_zero] using congrArg Fin.val hh)

private theorem canonical_min (z : PairRecord f d m) (hz : z∈contractedRepresentatives f d m) :
    z.glue=(availableGlue z).min' ⟨_,available_self z⟩ := by
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
  let p := (availableGlue w).min' ⟨_,available_self w⟩
  have h := move_available w (Finset.min'_mem (availableGlue w) ⟨_,available_self w⟩)
  have he : (canonicalGlue w).glue=p := Equiv.swap_apply_left ..
  apply he.trans
  change p=(availableGlue (move w p)).min' _
  simp only [show availableGlue (move w p)=availableGlue w from h,p]

theorem canonical_glue_orbit_sum_le (f : DerivationTree →₀ ℝ)
    (hf : ∀ t∈f.support,Cactus.Proper t) (P : PairRecord f d m → Prop)
    (hp : ∀ z,P z → glueOverlap z ∧ rowRepeats z.2.2=h ∧ z∈contractedRepresentatives f d m)
    (i j : Fin d) (F : FourierIndex d m) :
    (∑ z∈Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ glueIndex z 0=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ (32:ℝ)*2^(8*h+12) := by
  let E := Finset.univ.filter (fun z : PairRecord f d m => (P z ∧ z.source=i ∧ z.target=j) ∧ glueIndex z 0=F)
  change (∑ z∈E,price z)≤_
  by_cases he : E.Nonempty
  · obtain ⟨w,hw⟩ := he
    obtain ⟨⟨hwp,_,_⟩,hwF⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨hwo,_,hwr⟩ := hp w hwp
    apply fixed_glue_orbit_sum hf E i j w.glue F (n:=0)
    intro z hz
    obtain ⟨⟨hzp,hi,hj⟩,hzF⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨hzo,hh,hzr⟩ := hp z hzp
    refine ⟨hzo,hh,hi,hj,?_,hzF⟩
    have hs : availableGlue z=availableGlue w := by
      rw [availableGlue_eq_empty_columns z hzo,availableGlue_eq_empty_columns w hwo,hzF,hwF]
    rw [canonical_min z hzr,canonical_min w hwr]
    simp only [hs]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
    positivity

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_fiber_unit` -/

section

/-! # Exact error from setting contracted orbit coefficients to one

On representatives with at least a prescribed number of sample-row contacts,
replace the exact glue fraction by one. Summing the same placements before
quotienting identifies the difference as an ordinary signed glue sector
with a multiplier depending only on the two costs. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative OriginalEstimatesProof ProperRecursion
open EllipsoidFitting.Roadmap.FirstFluctuation (contractedSummand summand_on_orbit mem_own_orbit)

variable {d m : ℕ}

noncomputable def glueFraction (d : ℕ) (t u : DerivationTree) : ℝ :=
  ((d-2*(t.cost+u.cost):ℕ):ℝ)/d

/-- Replacement by the unit coefficient only above the chosen row-contact threshold. -/
noncomputable def unitContractedAbove (ε : ℝ) (f : DerivationTree →₀ ℝ) (H : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑ z∈contractedRepresentatives f d m,
    (if H≤ rowRepeats z.2.2 then 1 else glueFraction d z.1.val z.2.1.val)*contractedSummand ε f v i j z

noncomputable def glueCorrectionAmplitude (d : ℕ) (ε : ℝ) (f : DerivationTree →₀ ℝ) (t u : f.support) :=
  ((glueFraction d t.val u.val)⁻¹-1)*terminalAmplitude (d:=d) ε f t u

/-- The actual matrix error is a signed sum with the usual contraction
factor and a small correction on each original tree-pair coefficient. -/
theorem unitContractedAbove_error (hd : 0< d) (ε : ℝ) (f : DerivationTree →₀ ℝ) (H : ℕ) (v : Fin m → Fin d → ℝ) :
    unitContractedAbove ε f H v-contractedRepresentativeField ε f v =
      glueSector f (glueCorrectionAmplitude d ε f) (fun z => (terminalNonback z ∧ glueOverlap z) ∧ H≤ rowRepeats z.2.2) 0 v := by
  ext i j
  let D (z : PairRecord f d m) := glueFraction d z.1.val z.2.1.val
  let V := contractedSummand ε f v i j
  let A (z : PairRecord f d m) := if H≤ rowRepeats z.2.2 then ((D z)⁻¹-1)*V z else 0
  have stage : glueSector f (glueCorrectionAmplitude d ε f) (fun z => (terminalNonback z ∧ glueOverlap z) ∧ H≤ rowRepeats z.2.2) 0 v i j =
      (1/(d:ℝ))*(∑ z,A z) := by
    rw [glueSector,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : glueOverlap z <;> by_cases hg : H≤ rowRepeats z.2.2 <;>
      by_cases he : terminalNonback z ∧ z.source=i ∧ z.target=j <;>
      simp [A,D,V,glueCorrectionAmplitude,glueIndex,glueFactor,contractedSummand,h,hg,he,mul_assoc]
  have orbit (z : PairRecord f d m) {y : PairRecord f d m} (hy : y∈glueOrbit z) : A y=A z := by
    have he : V y=V z := summand_on_orbit ε f v i j z hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    dsimp only [A,D]
    rw [he]
    rfl
  have maps (z : PairRecord f d m) (_ : z∈Finset.univ) : canonicalGlue z∈contractedRepresentatives f d m :=
    Finset.mem_image_of_mem _ (Finset.mem_univ z)
  rw [stage,←Finset.sum_fiberwise_of_maps_to (g:=canonicalGlue) maps A,Finset.mul_sum]
  simp only [unitContractedAbove,contractedRepresentativeField,Matrix.sub_apply,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [canonicalGlue_fiber hz,Finset.sum_congr rfl (fun y (hy : y∈glueOrbit z) => orbit z hy),Finset.sum_const,nsmul_eq_mul]
  change (if H≤ rowRepeats z.2.2 then 1 else D z)*V z-D z*V z = 1/(d:ℝ)*((glueOrbit z).card*A z)
  by_cases hh : H≤ rowRepeats z.2.2
  · by_cases h : glueOverlap z
    · have hd0 : (0:ℝ)< d := by exact_mod_cast hd
      have hpos : (0:ℝ)<(glueOrbit z).card := by exact_mod_cast Finset.card_pos.mpr ⟨_,mem_own_orbit z⟩
      have he : D z=((glueOrbit z).card:ℝ)/d := by rw [glueOrbit_card_cost z h.1]; rfl
      simp only [A,hh,ite_true,he]
      field_simp
    · simp [V,contractedSummand,h,hh,A]
  · simp [hh,A]

/-- Uniform inverse-fraction correction for every pair at full witness size. -/
theorem witness_glue_inverse_error {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (b : ℕ → ℕ → ℝ) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ t u : f.support, |(glueFraction d t.val u.val)⁻¹-1| ≤ 2*(d:ℝ)^(-(3/4:ℝ)) := by
  filter_upwards [witness_pair_columns hε hu,eventually_ge_atTop (16:ℕ)] with d hcol hd f t u
  let S := (witness hε hu).size d
  let n := 2*(t.val.cost+u.val.cost)
  have hd16 : (16:ℝ)≤ d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by linarith
  have hd0 := zero_lt_one.trans_le hd1
  have ht : t.val.cost≤ S := retained_support_cost _ _ _ _ _ t.property
  have hu' : u.val.cost≤ S := retained_support_cost _ _ _ _ _ u.property
  have hn : n≤4*S := by dsimp [n]; omega
  have hx : ((d:ℝ)^(1/4:ℝ))^2=(d:ℝ)^(1/2:ℝ) := by rw [←Real.rpow_mul_natCast hd0.le]; norm_num
  have hx0 := Real.rpow_nonneg hd0.le (1/4:ℝ)
  have hc : (n:ℝ)≤(d:ℝ)^(1/4:ℝ) := by
    have hh : (4*(S:ℝ)+1)^2≤((d:ℝ)^(1/4:ℝ))^2 := hx.symm ▸ hcol
    have h : (n:ℝ) ≤ 4*S := by exact_mod_cast hn
    nlinarith only [hh,h,hx0,Nat.cast_nonneg (α:=ℝ) S]
  have hc' : (n:ℝ)≤(d:ℝ)^(1/2:ℝ) := hc.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
  have hx' : ((d:ℝ)^(1/2:ℝ))^2=(d:ℝ) := by rw [←Real.rpow_mul_natCast hd0.le]; norm_num
  have hhalf : 2*(n:ℝ)≤ d := by
    have hh : (d:ℝ)^(1/2:ℝ)≥2 := by nlinarith only [hx',hd16,Real.rpow_nonneg hd0.le (1/2:ℝ)]
    nlinarith only [hc',hx',mul_nonneg (sub_nonneg.mpr hh) (Real.rpow_nonneg hd0.le (1/2:ℝ))]
  have hnd : n≤ d := by exact_mod_cast (show (n:ℝ)≤ d by linarith only [hhalf,Nat.cast_nonneg (α:=ℝ) n])
  have hpow : (d:ℝ)^(-(3/4:ℝ))*(d:ℝ)=(d:ℝ)^(1/4:ℝ) := by rw [←Real.rpow_add_one hd0.ne']; norm_num
  have hQ : (0:ℝ)< d-n := by linarith only [hhalf,hd0]
  change |(((d-n:ℕ):ℝ)/d)⁻¹-1|≤_
  rw [Nat.cast_sub hnd,inv_div,show (d:ℝ)/(d-n)-1=(n:ℝ)/(d-n) by field_simp; ring,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) hQ.le)]
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity : (0:ℝ)<(d:ℝ)/2)
    (show (d:ℝ)/2≤ d-n by linarith only [hhalf])).trans
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(d:ℝ)/2)).mpr
  linarith only [hpow,hc]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_fiber_unit_tail` -/

section

/-! # Negligible signed error from unit coefficients beyond one shared row

The calibrated two-row contracted energy is inverse-square in dimension.
Uniformly over the full polynomial cutoff, changing its orbit fraction to
one costs a further inverse-three-quarters in the amplitude. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative OriginalEstimatesProof ProperRecursion
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

theorem calibrated_unit_contracted_two {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0< C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | C*(d:ℝ)^(-(3/4:ℝ)) <
        ‖unitContractedAbove ε f 2 v-contractedRepresentativeField ε f v‖} ≤ ENNReal.ofReal (1/(256*(d:ℝ)^2)) := by
  obtain ⟨K,hK,hE⟩ := calibrated_contracted_two_energy hε hu hs fam
  let R := 16*(K+1)
  have hR : 0< R := by dsimp [R]; linarith only [hK]
  refine ⟨2*R,by positivity,?_⟩
  filter_upwards [hE,witness_glue_inverse_error hε hu b,eventually_ge_atTop (1:ℕ)] with d hE hInv hd f
  let B := 2*(d:ℝ)^(-(3/4:ℝ))
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hB : 0< B := by dsimp [B]; positivity
  let a (t u : f.support) := (((glueFraction d t.val u.val)⁻¹-1)/B)*terminalAmplitude (d:=d) ε f t u
  let P := fun z : PairRecord f d (m d) => (terminalNonback z ∧ glueOverlap z) ∧ 2≤ rowRepeats z.2.2
  have ha (t u : f.support) : (a t u)^2≤(f t.val*f u.val)^2 := by
    have hh : |((glueFraction d t.val u.val)⁻¹-1)/B|≤1 := by
      rw [abs_div,abs_of_pos hB]
      exact (div_le_one hB).mpr (hInv t u)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,one_pow] at hsq
    change (_*_)^2≤_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans ((one_mul _).le.trans (terminalAmplitude_sq ε f t u))
  have hscale (v) : glueSector f (glueCorrectionAmplitude d ε f) P 0 v=B • glueSector f a P 0 v := by
    ext i j
    simp only [glueSector,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs
    · dsimp only [glueCorrectionAmplitude,a]
      field_simp
    · exact (mul_zero _).symm
  have H := glueSector_tail_of_energy f a P 0 hR (hE a P ha (fun z hz => ⟨hz.1.2,hz.2⟩))
  apply (measure_mono (t:={v | R<‖glueSector f a P 0 v‖}) ?_).trans (H.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv
    change _ < ‖unitContractedAbove ε f 2 v-contractedRepresentativeField ε f v‖ at hv
    rw [unitContractedAbove_error hd,hscale,norm_smul,Real.norm_eq_abs,abs_of_pos hB] at hv
    change R<_
    apply (lt_of_mul_lt_mul_left (a:=B) _ hB.le)
    exact (show B*R=(2*R)*(d:ℝ)^(-(3/4:ℝ)) by dsimp only [B]; ring) ▸ hv
  · apply (div_le_div_iff₀ (sq_pos_of_pos hR) (by positivity : 0<256*(d:ℝ)^2)).mpr
    have he : K/(d:ℝ)^2*(256*(d:ℝ)^2)=256*K := by field_simp
    rw [he,one_mul]
    dsimp only [R]
    nlinarith only [sq_nonneg K,hK]

end EllipsoidFitting.Roadmap.FirstFluctuation

end
