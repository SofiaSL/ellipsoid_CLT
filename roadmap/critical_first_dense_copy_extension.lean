import roadmap.critical_first_root_partners
import roadmap.critical_first_dense_copy_count
import roadmap.critical_first_ear_contraction

/-! # Reinserting one dense copy in an arbitrary exterior

The two outer column labels are fixed by the trace seams. One exterior
root position identifies the shared root. For a prescribed exterior the
remaining choices cost at most sixteen times the number of isomorphisms
between the two local trees.
-/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape VerticalTailVariance
open private copy_eq_iff from roadmap.critical_first_copy_columns
open private rel_of_local from roadmap.critical_first_pair_gluing
open private first_prev second_next from roadmap.critical_first_external_row
open private external_of_mates from roadmap.critical_first_confined_rows
open private rows_agree columns_agree outer outer_A outer_B opposite from roadmap.critical_first_dense_copy_count
open private isoTargetEquiv from graph.backtrack_leading_covariance

private abbrev Pos := Fin 16
private abbrev Occ (n : Pos → ℕ) := Σ k, Fin (n k)
private abbrev A := copyFirstTree
private abbrev B := copySecondTree
private abbrev LocalIso (ts : Pos → DerivationTree) (e : Fin 8) :=
  BipartiteShape.Iso (Shapes ts (A e)).transpose (Shapes ts (B e))

private theorem one_relation {n : Pos → ℕ} (r s : Setoid (Occ n)) (mark : ∀ i, Fin (n i))
    (I : Pos → Prop) (inj : ∀ i a b, r.r ⟨i,a⟩ ⟨i,b⟩ → a=b)
    (outside : ∀ a b : Occ n, ¬ I a.1 → ¬ I b.1 → r.r a b → s.r a b)
    (partner : ∀ i j, I i → I j → i≠j → ∀ a, a≠mark i → ∃ b : Fin (n j),
      r.r ⟨i,a⟩ ⟨j,b⟩ ∧ s.r ⟨i,a⟩ ⟨j,b⟩)
    (cross : ∀ a b : Occ n, I a.1 → ¬ I b.1 → r.r a b → a.2=mark a.1)
    (pin : ∀ i, I i → ∃ z : Occ n, ¬ I z.1 ∧ r.r ⟨i,mark i⟩ z ∧ s.r ⟨i,mark i⟩ z) : r ≤ s := by
  have out (a b : Occ n) (ha : I a.1) (hb : ¬ I b.1) (hr : r.r a b) : s.r a b := by
    obtain ⟨i,u⟩ := a
    have eq : u=mark i := cross ⟨i,u⟩ b ha hb hr
    subst u
    obtain ⟨z,hz,rz,sz⟩ := pin i ha
    exact s.trans sz (outside z b hz hb (r.trans (r.symm rz) hr))
  rintro ⟨i,a⟩ ⟨j,b⟩ hr
  by_cases hi : I i
  · by_cases hj : I j
    · by_cases h : i=j
      · subst j
        rw [inj _ _ _ hr]
      by_cases ha : a=mark i
      · subst a
        obtain ⟨z,hz,rz,sz⟩ := pin i hi
        exact s.trans sz (s.symm (out ⟨j,b⟩ z hj hz (r.trans (r.symm hr) rz)))
      · obtain ⟨b',rb,sb⟩ := partner i j hi hj h a ha
        have eq := inj j _ _ (r.trans (r.symm rb) hr)
        exact eq ▸ sb
    · exact out _ _ hi hj hr
  · by_cases hj : I j
    · exact s.symm (out _ _ hj hi (r.symm hr))
    · exact outside _ _ hi hj hr

variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
private abbrev Pat := TraceOverlapPattern (T w)

private theorem outer_ref (e : Fin 8) {k : Pos} (hk : copyOf (q:=4) k=e) :
    ∃ z : CircleOccurrence (T w), copyOf (q:=4) z.1≠e ∧ ∀ p : Pat w, p.circle.r ⟨k,outer (ts w) k⟩ z := by
  rcases (copy_eq_iff _ _).mp hk with rfl|rfl
  · obtain ⟨j,hj,ho⟩ := first_prev e
    refine ⟨⟨j,(T w j).right⟩,ho,fun p => ?_⟩
    have h := p.trace_boundary j
    rw [hj] at h
    rw [outer_A]
    exact p.circle.symm h
  · exact ⟨⟨_,_⟩,second_next e,fun p => by rw [outer_B]; exact p.trace_boundary _⟩

private def rootPin (p : Pat w) (e : Fin 8) (j : Pos) : Prop :=
  copyOf (q:=4) j≠e ∧ ∀ i : Pos, copyOf (q:=4) i=e →
    p.square.r ⟨i,encodedRootRow (ts w) i⟩ ⟨j,encodedRootRow (ts w) j⟩

private theorem row_cross {p : Pat w} (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e : Fin 8} {E : LocalIso (ts w) e} (hal : FirstDenseAlignment (ts w) p e E)
    (a b : SquareOccurrence (T w)) (ha : copyOf (q:=4) a.1=e) (hb : copyOf (q:=4) b.1≠e) (hr : p.square.r a b) :
    a.2=encodedRootRow (ts w) a.1 := by
  obtain ⟨j,hj,hne⟩ := opposite e a.1 ha
  obtain ⟨u,hu,_⟩ := rows_agree hal hal ha hj hne.symm a.2
  exact first_external_shared_row_is_root w p hp a ⟨j,u⟩ b hu hr (ha.trans hj.symm) hne.symm (fun h => hb (h.trans ha))

private theorem column_cross {p : Pat w} (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    {e : Fin 8} (hex : (firstExternalSharedClasses p.square e).Nonempty)
    {E : LocalIso (ts w) e} (hal : FirstDenseAlignment (ts w) p e E)
    (a b : CircleOccurrence (T w)) (ha : copyOf (q:=4) a.1=e) (hb : copyOf (q:=4) b.1≠e) (hr : p.circle.r a b) :
    a.2=outer (ts w) a.1 := by
  by_contra hin
  obtain ⟨j,hj,hne⟩ := opposite e a.1 ha
  obtain ⟨c,hc,_⟩ := columns_agree hal hal ha hj hne.symm a.2 hin
  have hmem := external_of_mates p.circle (a:=a) (b:=⟨j,c⟩) (z:=b) ha hj hne
    (p.circle.symm hc) hb (p.circle.symm hr)
  have wt := first_shared_interface_weight w p hp e
  have a := Finset.card_pos.mpr hex
  have b := Finset.card_pos.mpr (show (firstExternalSharedClasses p.circle e).Nonempty from ⟨_,hmem⟩)
  omega

private theorem dense_unique {e : Fin 8} {j : Pos} {p q : Pat w}
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) (hq : q ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (he : (firstExternalSharedClasses p.square e).Nonempty) (hf : (firstExternalSharedClasses q.square e).Nonempty)
    {E : LocalIso (ts w) e} (al : FirstDenseAlignment (ts w) p e E) (bl : FirstDenseAlignment (ts w) q e E)
    (pr : rootPin w p e j) (qr : rootPin w q e j)
    (outside : firstPatternRestriction p (fun i => copyOf (q:=4) i≠e) = firstPatternRestriction q (fun i => copyOf (q:=4) i≠e)) :
    p=q := by
  have part (p q : Pat w) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
      (he : (firstExternalSharedClasses p.square e).Nonempty)
      (al : FirstDenseAlignment (ts w) p e E) (bl : FirstDenseAlignment (ts w) q e E)
      (pr : rootPin w p e j) (qr : rootPin w q e j)
      (ho : firstPatternRestriction p (fun i => copyOf (q:=4) i≠e) = firstPatternRestriction q (fun i => copyOf (q:=4) i≠e)) :
      p.square ≤ q.square ∧ p.circle ≤ q.circle := by
    refine ⟨one_relation p.square q.square (encodedRootRow (ts w)) (fun i => copyOf (q:=4) i=e) p.square_injective
      (fun _ _ a b => (rel_of_local (congrArg Prod.fst ho) a b).mp) ?_ (row_cross w hp al) ?_,
      one_relation p.circle q.circle (outer (ts w)) (fun i => copyOf (q:=4) i=e) p.circle_injective
      (fun _ _ a b => (rel_of_local (congrArg Prod.snd ho) a b).mp) ?_ (column_cross w hp he al) ?_⟩
    · intro i k hi hk hn a _
      exact rows_agree al bl hi hk hn a
    · intro i hi
      exact ⟨⟨j,encodedRootRow (ts w) j⟩,pr.1,pr.2 i hi,qr.2 i hi⟩
    · exact fun _ _ hi hk hn a ha => columns_agree al bl hi hk hn a ha
    · intro i hi
      obtain ⟨z,hz,h⟩ := outer_ref w e hi
      exact ⟨z,hz,h p,h q⟩
  have u := part p q hp he al bl pr qr outside
  have v := part q p hq hf bl al qr pr outside.symm
  have hs := le_antisymm u.1 v.1
  have hc := le_antisymm u.2 v.2
  cases p
  cases q
  congr

/-- Number of distinct realized exterior relations after removing the two
trees of one copy; these retain their original row and column occurrences. -/
noncomputable def firstDenseOutsideCount {f : DerivationTree →₀ ℝ} {w : Pos → f.support}
    (e : Fin 8) (P : Finset (Pat w)) : ℕ :=
  (P.image (fun p => firstPatternRestriction p (fun i => copyOf (q:=4) i≠e))).card

private theorem count_of_root_pin (e : Fin 8) (P : Finset (Pat w))
    (hp : ∀ p∈P, p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (he : ∀ p∈P, (firstExternalSharedClasses p.square e).Nonempty)
    (al : ∀ p∈P, ∃ E, FirstDenseAlignment (ts w) p e E)
    (pin : ∀ p∈P, ∃ j, rootPin w p e j) :
    P.card ≤ firstDenseOutsideCount e P * (16*Fintype.card (LocalIso (ts w) e)) := by
  let key := fun p : Pat w => firstPatternRestriction p (fun i => copyOf (q:=4) i≠e)
  let U := P.image key
  let code (p : P) : U × (Pos × LocalIso (ts w) e) :=
    (⟨key p.val,Finset.mem_image_of_mem key p.property⟩,(pin p.val p.property).choose,(al p.val p.property).choose)
  have inj : Function.Injective code := by
    intro p q hh
    have ke := congrArg (fun u : U × (Pos × LocalIso (ts w) e) => u.1.val) hh
    have kj := congrArg (fun u : U × (Pos × LocalIso (ts w) e) => u.2.1) hh
    have kE := congrArg (fun u : U × (Pos × LocalIso (ts w) e) => u.2.2) hh
    change (al _ p.property).choose = (al _ q.property).choose at kE
    change (pin _ p.property).choose = (pin _ q.property).choose at kj
    apply Subtype.ext
    exact dense_unique w (hp _ p.property) (hp _ q.property) (he _ p.property) (he _ q.property)
      (al _ p.property).choose_spec (kE.symm ▸ (al _ q.property).choose_spec) (pin _ p.property).choose_spec
      (kj.symm ▸ (pin _ q.property).choose_spec) ke
  have ht := Fintype.card_le_of_injective code inj
  change P.card ≤ U.card*(16*Fintype.card (LocalIso (ts w) e))
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using ht


/-- At fixed exterior the only row attachment choice is a root of one
of the other tree positions. No choice of an address inside a tree is needed. -/
theorem first_dense_copy_extensions (e : Fin 8) (P : Finset (Pat w))
    (hp : ∀ p∈P, p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (he : ∀ p∈P, (firstExternalSharedClasses p.square e).Nonempty)
    (al : ∀ p∈P, ∃ E, FirstDenseAlignment (ts w) p e E) :
    P.card ≤ firstDenseOutsideCount e P * (16*Fintype.card (LocalIso (ts w) e)) := by
  apply count_of_root_pin w e P hp he al
  intro p h
  obtain ⟨x,hx⟩ := he p h
  obtain ⟨z,hz,ho⟩ := (Finset.mem_filter.mp hx).2.2.2
  obtain ⟨j,r⟩ := z
  have hr : r=encodedRootRow (ts w) j := first_external_class_all_roots w p (hp p h) e x hx ⟨j,r⟩ hz
  subst r
  obtain ⟨hA,hB⟩ := first_external_shared_roots w p (hp p h) e x hx
  refine ⟨j,ho,fun i hi => ?_⟩
  rcases (copy_eq_iff _ _).mp hi with rfl|rfl
  · exact Quotient.exact (hA.trans hz.symm)
  · exact Quotient.exact (hB.trans hz.symm)

open private halfword_schur treeIso treeIsoWeight treeIsoWeight_row treeIsoWeight_symm iso_stats from roadmap.critical_first_minimum_orbits
open private normTree from roadmap.critical_first_reciprocal_kernel

private theorem pair_mass {γ : ℝ} (hγ : 0 ≤ γ) (hf : ∀ t ∈ f.support, Cactus.Proper t) :
    (∑ x : f.support, ∑ y : f.support, firstTreeAmplitude γ f x.val*firstTreeAmplitude γ f y.val*
      Fintype.card (treeIso x.val y.val)) ≤ orderedMass γ f := by
  let a (x : f.support) := (Real.sqrt γ)^x.val.cost*|f x.val|
  let K (x y : f.support) := treeIsoWeight x.val y.val
  have row (x : f.support) : (∑ y, K x y) ≤ 1 := treeIsoWeight_row hf _
  have col (y : f.support) : (∑ x, K x y) ≤ 1 := by
    change (∑ x : f.support, treeIsoWeight x.val y.val) ≤ _
    simp_rw [fun x : f.support => treeIsoWeight_symm x.val y.val]
    exact row y
  have sch := halfword_schur a K 1 (fun x y => by dsimp [K,treeIsoWeight]; positivity) row col
  have entry (x y : f.support) : firstTreeAmplitude γ f x.val*firstTreeAmplitude γ f y.val*
        Fintype.card (treeIso x.val y.val) = a x*a y*K x y := by
    by_cases h : Nonempty (treeIso x.val y.val)
    · obtain ⟨hc,hl⟩ := iso_stats h.some
      have n : normTree y.val = normTree x.val := by simp only [normTree,hc,hl]
      have sq : (normTree x.val)^2 = (2:ℝ)^x.val.leafCount / (2:ℝ)^x.val.cost := by
        simp only [normTree,div_pow,pow_right_comm _ _ 2,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      unfold firstTreeAmplitude
      rw [n]
      dsimp only [a,K,treeIsoWeight]
      linear_combination ((Real.sqrt γ)^x.val.cost*|f x.val| *((Real.sqrt γ)^y.val.cost*|f y.val|)*
        (Fintype.card (treeIso x.val y.val):ℝ))*sq
    · have hz := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)
      simp only [K,treeIsoWeight,hz,Nat.cast_zero,zero_mul,zero_div,mul_zero]
  simp_rw [entry]
  apply sch.trans_eq
  rw [mul_one]
  change (∑ x : f.support, ((Real.sqrt γ)^x.val.cost*|f x.val|)^2) = _
  simp only [mul_pow,pow_right_comm _ _ 2,Real.sq_sqrt hγ,sq_abs]
  exact Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)

/-- Summing the two removed trees with their native unsigned amplitudes
and all extension multiplicities costs at most sixteen times the ordered
tree mass per distinct outside restriction. -/
theorem first_dense_copy_contraction {γ : ℝ} (hγ : 0 ≤ γ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (e : Fin 8) (w : f.support → f.support → Pos → f.support)
    (hA : ∀ x y, w x y (A e)=x) (hB : ∀ x y, w x y (B e)=y)
    (P : ∀ x y, Finset (Pat (w x y))) (hp : ∀ x y p, p∈P x y → p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (he : ∀ x y p, p∈P x y → (firstExternalSharedClasses p.square e).Nonempty)
    (al : ∀ x y p, p∈P x y → ∃ E, FirstDenseAlignment (ts (w x y)) p e E)
    (N : ℕ) (hN : ∀ x y, firstDenseOutsideCount e (P x y) ≤ N) :
    (∑ x : f.support, ∑ y : f.support, firstTreeAmplitude γ f x.val*firstTreeAmplitude γ f y.val*(P x y).card) ≤
      (16*N)*orderedMass γ f := by
  let a (x : f.support) := firstTreeAmplitude γ f x.val
  have ha (x : f.support) : 0 ≤ a x := by dsimp [a,firstTreeAmplitude,normTree]; positivity
  have card (x y : f.support) : ((P x y).card:ℝ) ≤ (16*N)*(Fintype.card (treeIso x.val y.val):ℝ) := by
    have H := (first_dense_copy_extensions (w x y) e (P x y) (hp x y) (he x y) (al x y)).trans (Nat.mul_le_mul_right _ (hN x y))
    let s := (Cactus.encode x.val).toShape
    let t := (Cactus.encode y.val).toShape
    have c : Fintype.card (LocalIso (ts (w x y)) e)=Fintype.card (treeIso x.val y.val) := by
      change Fintype.card (BipartiteShape.Iso (Cactus.encode (w x y (A e)).val).toShape.transpose (Cactus.encode (w x y (B e)).val).toShape) = _
      rw [hA,hB]
      change Fintype.card (BipartiteShape.Iso s.transpose t) = Fintype.card (BipartiteShape.Iso s t)
      rw [BipartiteShape.Iso.card_comm s.transpose t,BipartiteShape.Iso.card_comm s t]
      exact (Fintype.card_congr (isoTargetEquiv (τ:=t) ((Cactus.encode x.val).transposeIso (Cactus.encode_boundarySymmetric _)))).symm
    rw [c,←Nat.mul_assoc,Nat.mul_comm N 16] at H
    exact_mod_cast H
  change (∑ x, ∑ y, a x*a y*((P x y).card:ℝ)) ≤ _
  calc
    _ ≤ ∑ x, ∑ y, (16*(N:ℝ))*(a x*a y*Fintype.card (treeIso x.val y.val)) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      exact (mul_le_mul_of_nonneg_left (card x y) (mul_nonneg (ha x) (ha y))).trans_eq (by ring)
    _ = (16*(N:ℝ))*(∑ x, ∑ y, a x*a y*Fintype.card (treeIso x.val y.val)) := by simp_rw [←Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_mass hγ hf) (by positivity)


private def copyPositions (e : Fin 8) : Fin 2 ↪ Pos where
  toFun a := finProdFinEquiv (e,a)
  inj' _ _ h := congrArg Prod.snd (finProdFinEquiv.injective h)

/-- The fourteen positions in the seven remaining copies. -/
abbrev FirstDenseOutside (e : Fin 8) := {k : Pos // k ∉ Set.range (copyPositions e)}

private noncomputable def copyLayout (e : Fin 8) : Fin 2 ⊕ FirstDenseOutside e ≃ Pos :=
  ((copyPositions e).toEquivRange.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)

theorem first_dense_outside_card (e : Fin 8) : Fintype.card (FirstDenseOutside e)=14 := by
  have h := Fintype.card_congr (copyLayout e)
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  omega

private def pairEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun v := (v 0,v 1)
  invFun v := ![v.1,v.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private noncomputable def words (α : Type*) (e : Fin 8) :
    (Pos → α) ≃ (FirstDenseOutside e → α) × (α × α) :=
  ((copyLayout e).symm.arrowCongr (Equiv.refl α)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ α).trans ((Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr (pairEquiv α))))

private noncomputable def fill {α : Type*} (e : Fin 8) (r : FirstDenseOutside e → α) (x y : α) : Pos → α :=
  (words α e).symm (r,x,y)

private theorem position_specs {α : Type*} (e : Fin 8) (r : FirstDenseOutside e → α) (x y : α) :
    fill e r x y (A e)=x ∧ fill e r x y (B e)=y ∧ ∀ i : FirstDenseOutside e, fill e r x y i.val=r i := by
  have he : words α e (fill e r x y) = (r,x,y) := (words α e).apply_symm_apply _
  exact ⟨congrArg (fun a => a.2.1) he,congrArg (fun a => a.2.2) he,fun i => congrArg (fun a => a.1 i) he⟩

private theorem prod_fill {α : Type*} (v : α → ℝ) (e : Fin 8) (r : FirstDenseOutside e → α) (x y : α) :
    (∏ i, v (fill e r x y i)) = (∏ i, v (r i))*(v x*v y) := by
  let F := fill e r x y
  have hi (i : Fin 2) : F (copyLayout e (.inl i))=(pairEquiv α).symm (x,y) i := by
    fin_cases i
    · exact (position_specs e r x y).1
    · exact (position_specs e r x y).2.1
  have ho (i : FirstDenseOutside e) : F (copyLayout e (.inr i))=r i := (position_specs e r x y).2.2 i
  change (∏ i, v (F i)) = _
  rw [←(copyLayout e).prod_comp (fun i => v (F i)),Fintype.prod_sum_type]
  simp only [hi,ho,Fin.prod_univ_two]
  exact mul_comm _ _

private abbrev Word (f : DerivationTree →₀ ℝ) := Pos → f.support
private noncomputable def outsideMultiplicity (e : Fin 8) (P : ∀ w : Word f, Finset (Pat w))
    (r : FirstDenseOutside e → f.support) :=
  (Finset.univ : Finset (f.support × f.support)).sup fun z => firstDenseOutsideCount e (P (fill e r z.1 z.2))

/-- A fourteen-tree sum with the original amplitudes and the actual
number of distinct exterior restrictions, maximized over the omitted trees. -/
noncomputable def firstDenseExteriorMass (γ : ℝ) (e : Fin 8) (P : ∀ w : Word f, Finset (Pat w)) :=
  ∑ r : FirstDenseOutside e → f.support, (∏ i, firstTreeAmplitude γ f (r i).val)*outsideMultiplicity e P r

/-- Eliminating both trees from a designated dense copy leaves fourteen
trees and their exterior pattern counts. The other seven copies are unrestricted. -/
theorem first_dense_fourteen_tree_mass {γ : ℝ} (hγ : 0 ≤ γ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (e : Fin 8) (P : ∀ w : Word f, Finset (Pat w)) (hp : ∀ w p, p∈P w → p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (he : ∀ w p, p∈P w → (firstExternalSharedClasses p.square e).Nonempty)
    (al : ∀ w p, p∈P w → ∃ E, FirstDenseAlignment (ts w) p e E) :
    (∑ w : Word f, (∏ i, firstTreeAmplitude γ f (w i).val)*(P w).card) ≤
      (16*orderedMass γ f)*firstDenseExteriorMass γ e P := by
  let t := fun x : f.support => firstTreeAmplitude γ f x.val
  have hn (x : f.support) : 0 ≤ t x := by dsimp [t,firstTreeAmplitude,normTree]; positivity
  let G := fun w : Word f => (∏ i, t (w i))*((P w).card:ℝ)
  change (∑ w,G w) ≤ _
  rw [←(words f.support e).symm.sum_comp G,Fintype.sum_prod_type]
  unfold firstDenseExteriorMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  let w := fill e r
  let N := outsideMultiplicity e P r
  have H := first_dense_copy_contraction hγ hf e w (fun x y => (position_specs e r x y).1)
    (fun x y => (position_specs e r x y).2.1) (fun x y => P (w x y)) (fun x y => hp (w x y))
    (fun x y => he (w x y)) (fun x y => al (w x y)) N (fun x y =>
      Finset.le_sup (f:=fun z : f.support × f.support => firstDenseOutsideCount e (P (w z.1 z.2))) (b:=(x,y)) (Finset.mem_univ _))
  rw [Fintype.sum_prod_type]
  change (∑ x, ∑ y, (∏ i, t (fill e r x y i))*((P (w x y)).card:ℝ)) ≤ _
  simp_rw [prod_fill,mul_assoc (∏ i,t (r i)),←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left H (Finset.prod_nonneg fun i _ => hn (r i))).trans_eq (by dsimp only [t,N]; ring)

open private native_weight_le_product from roadmap.critical_first_ear_contraction
open private symmetricWeight selected_le_budget from roadmap.critical_first_minimum_matchings
open private orderedMass_filter_le from roadmap.critical_filtered_eighth_words

/-- On either calibrated sample, a signed selection supported on a dense
copy costs at most 16 times the exterior sum with the original d⁻³ prefactor. -/
theorem calibrated_first_dense_copy_fourteen_tree {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (e : Fin 8) (P : FirstPatternSelector), (∀ t, P t ⊆ minimumNativePatterns (q:=4) (n:=0) t) →
      (∀ (w : Word f) p, p∈P (ts w) → (firstExternalSharedClasses p.square e).Nonempty ∧
        ∃ E, FirstDenseAlignment (ts w) p e E) →
      |firstSelectedMinimum ε d (m d) T f P| ≤ (4:ℝ)^8/(d:ℝ)^3*(16*firstDenseExteriorMass (aspect d (m d)) e (fun w : Word f => P (ts w))) := by
  filter_upwards [calibrated_profile_inputs hε hu fam] with d h f₀ keep _ f T e P hp hal
  let γ := aspect d (m d)
  have hg : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have hm := (orderedMass_filter_le γ hg f₀ keep).trans h.2.2.2.2.2.1
  let Q := fun w : Word f => P (ts w)
  have hd := first_dense_fourteen_tree_mass hg (fun t ht => h.2.2.2.1 _ (Finset.mem_filter.mp ht).1)
    e Q (fun _ _ hu => hp _ hu) (fun w p hu => (hal w p hu).1) (fun w p hu => (hal w p hu).2)
  have hn : 0 ≤ firstDenseExteriorMass γ e Q := by
    unfold firstDenseExteriorMass
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by dsimp [firstTreeAmplitude,normTree]; positivity) (Nat.cast_nonneg _)
  have H := hd.trans (mul_le_mul_of_nonneg_right (show 16*orderedMass γ f ≤ 16 by linarith only [hm]) hn)
  simpa only [Nat.cast_one,one_mul] using selected_le_budget h.1 h.2.1 ε T f P hp (fun t => (P t).card) 1
    (fun _ => (one_mul _).ge) _ ((Finset.sum_le_sum (fun (w : Word f) _ =>
      mul_le_mul_of_nonneg_right (native_weight_le_product γ w) (Nat.cast_nonneg (Q w).card))).trans H)

end EllipsoidFitting.Roadmap.ShortCollision
