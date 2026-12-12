import roadmap.critical_first_circle_count
import roadmap.critical_first_regular_ears

/-! # Free rows and marked columns in the first minimum overlap

Each freely chosen first row has a middle root of its own class in the same
copy. That middle root lies in a different tree. The first row's tree can
therefore contribute only a boundary column to the six branch addresses.
This allows the row and column choices to use one cost factor per tree. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private first_row_exists ends_mem middle_budget from roadmap.critical_first_exceptional_rows
open private pair_exhausts from roadmap.critical_first_row_partners

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Rows (ts : Pos → DerivationTree) := SquareOccurrence (Shapes ts)
private abbrev Cols (ts : Pos → DerivationTree) := CircleOccurrence (Shapes ts)
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
  (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
  (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)

include hp

private theorem middle_root {a : Rows (fun i => (w i).val)}
    (ha : a ∈ middleOccurrences p.square Sigma.fst) :
    MiddleBlockStep p a.1 ∧ a.2 = encodedRootRow (fun i => (w i).val) a.1 := by
  obtain ⟨hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  have hn := overlapMoment_ne_zero_of_witness _ (by decide : 0 < 1) p W
  rw [middle_rows_eq_separator_roots _ p hn (by rw [hz,hm]; norm_num)] at ha
  obtain ⟨h,he⟩ := (mem_rootRowSupport_iff ..).mp ha
  exact ⟨(Finset.mem_filter.mp h).2.1,he⟩

private theorem middle_row_copy_inj {a b : Rows (fun i => (w i).val)}
    (ha : a ∈ middleOccurrences p.square Sigma.fst) (hb : b ∈ middleOccurrences p.square Sigma.fst)
    (h : copyOf a.1 = copyOf b.1) : a = b := by
  obtain ⟨sa,ra⟩ := middle_root w p hp ha
  obtain ⟨sb,rb⟩ := middle_root w p hp hb
  have he := (native_minimum_unique_middle_block w p hp (copyOf b.1)).unique ⟨h,sa⟩ ⟨rfl,sb⟩
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  change i = j at he
  subst j
  exact congrArg (Sigma.mk i) (ra.trans rb.symm)

/-- A free row is a first occurrence. In the other tree of the same copy its
class contains the copy's unique middle root. -/
theorem first_free_row_middle_partner {a : Rows (fun i => (w i).val)} (ha : a ∈ firstFreeRowEndpoints p) :
    a.1 = firstAppearance p.square Sigma.fst (Quotient.mk p.square a) ∧
    ∃ b ∈ middleOccurrences p.square Sigma.fst, copyOf b.1 = copyOf a.1 ∧
      Quotient.mk p.square b = Quotient.mk p.square a := by
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
  let a := (first_row_exists p c).choose
  obtain ⟨ha,hfirst⟩ := (first_row_exists p c).choose_spec
  have hclass : Quotient.mk p.square a = c := (ends_mem.mp ha).1
  change a.1 = _ ∧ _
  rw [hclass]
  refine ⟨hfirst,?_⟩
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp hc).2
  obtain ⟨hx,hxc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hyc⟩ := Finset.mem_filter.mp hy
  have hcne : copyOf x.1 ≠ copyOf y.1 := fun he => hne (middle_row_copy_inj w p hp hx hy he)
  let C := classCopies p.square (fun a => copyOf a.1) c
  have mem (u : Rows (fun i => (w i).val)) (hu : Quotient.mk p.square u = c) : copyOf u.1 ∈ C := by
    simp only [C,classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨u,hu,rfl⟩
  rcases pair_exhausts ((first_minimum_copy_budget w p hp).1 c) (mem x hxc) (mem y hyc) hcne _ (mem a hclass) with h | h
  · exact ⟨x,hx,h.symm,hxc⟩
  · exact ⟨y,hy,h.symm,hyc⟩

theorem first_free_rows_copy_injective :
    Set.InjOn (fun a : Rows (fun i => (w i).val) => copyOf a.1) (firstFreeRowEndpoints p) := by
  intro a ha b hb he
  obtain ⟨fa,x,hx,hxa,hcx⟩ := first_free_row_middle_partner w p hp ha
  obtain ⟨fb,y,hy,hyb,hcy⟩ := first_free_row_middle_partner w p hp hb
  have hxy := middle_row_copy_inj w p hp hx hy (hxa.trans (he.trans hyb.symm))
  have hc : Quotient.mk p.square a = Quotient.mk p.square b := hcx.symm.trans (hxy ▸ hcy)
  have hi := fa.trans ((congrArg (firstAppearance p.square Sigma.fst) hc).trans fb.symm)
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  change i = j at hi
  subst j
  exact congrArg (Sigma.mk i) (p.square_injective _ _ _ (Quotient.exact hc))

omit hp in
private theorem copy_lt_block_lt {a b : Pos} (h : copyOf a < copyOf b) : a < b :=
  Fin.lt_def.mpr (lt_of_lt_of_le ((block_lt_iff_copy_lt a (copyOf b).val).mpr h)
    (not_lt.mp (fun hc => (lt_irrefl _ : ¬copyOf b < copyOf b) ((block_lt_iff_copy_lt b (copyOf b).val).mp hc))))

/-- A branch address in the tree carrying a free row is a boundary circle. -/
theorem first_free_row_branch_boundary (A : Fin 6 → Cols (fun i => (w i).val))
    (hA : realizesBranchAddresses (fun i => (w i).val) p A) {a : Rows (fun i => (w i).val)}
    (ha : a ∈ firstFreeRowEndpoints p) (j : Fin 6) (he : (A j).1 = a.1) :
    (A j).2 = (Shapes (fun i => (w i).val) (A j).1).left ∨
      (A j).2 = (Shapes (fun i => (w i).val) (A j).1).right := by
  let k := (A j).1
  obtain ⟨fa,b,hb,hcopy,hclass⟩ := first_free_row_middle_partner w p hp ha
  have hbM := (middle_root w p hp hb).1
  have hlt : a.1 < b.1 := by
    rw [fa,←hclass]
    exact (Finset.mem_filter.mp hb).2.1
  have hnot : ¬MiddleBlockStep p k := by
    intro h
    exact hlt.ne ((native_minimum_unique_middle_block w p hp (copyOf a.1)).unique ⟨rfl,he ▸ h⟩ ⟨hcopy,hbM⟩)
  have hj := hA.2.1 j
  simp only [middleCopyClasses,Finset.mem_filter,Finset.mem_univ,true_and] at hj
  obtain ⟨⟨u,hu,hl⟩,_,v,hv,hr⟩ := hj
  have h₁ := copy_lt_block_lt hl
  have h₂ := copy_lt_block_lt hr
  have hM : (A j).2 ∈ middleCircles p k := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change firstAppearance p.circle Sigma.fst (Quotient.mk p.circle (A j)) < k ∧
      k < lastAppearance p.circle Sigma.fst (Quotient.mk p.circle (A j))
    exact ⟨hu ▸ (firstAppearance_le p.circle Sigma.fst u).trans_lt h₁,
      hv ▸ h₂.trans_le (le_lastAppearance p.circle Sigma.fst v)⟩
  obtain ⟨hz,hm,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  have hn := overlapMoment_ne_zero_of_witness _ (by decide : 0 < 1) p W
  have hs : 2*4*(0+2)+middleStepCount p = weightedMiddleTotal p+2 := by
    have h := weightedMiddleTotal_eq_deficit _ 1 p hn
    rw [hz] at h
    omega
  have hk : 0 < k.val := Nat.zero_lt_of_lt h₁
  have hk' : k.val+1 < 2*4*(0+2) := lt_of_le_of_lt (Nat.succ_le_of_lt h₂) v.1.isLt
  rcases blockStep_trichotomy p k with hF | hR | hS
  · rw [(saturated_first_step _ p hn (by decide) hs hk hk' hF).2] at hM
    exact Or.inl (Finset.mem_singleton.mp hM)
  · rw [(saturated_last_step _ p hn (by decide) hs hk hk' hR).2] at hM
    exact Or.inr (Finset.mem_singleton.mp hM)
  · exact (hnot hS).elim

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision
open private middle_budget from roadmap.critical_first_exceptional_rows
open private Addresses addressMask addressMask_some from roadmap.critical_first_branch_moments

private abbrev Pos := Fin (2*4*(0+2))
private abbrev Trees := Pos → DerivationTree
private abbrev Rows (ts : Trees) := SquareOccurrence (Shapes ts)
private abbrev Cols (ts : Trees) := CircleOccurrence (Shapes ts)
private abbrev Local (ts : Trees) (i : Pos) :=
  Option (Fin (Shapes ts i).circles) ⊕ (Fin (Shapes ts i).squares × Option Bool)
private abbrev AddressCode (ts : Trees) := (Fin 6 → Pos) × ((i : Pos) → Local ts i)

private def readRow {ts : Trees} {i : Pos} : Local ts i → Option (Fin (Shapes ts i).squares)
  | .inl _ => none
  | .inr (a,_) => some a

private def readColumn {ts : Trees} {i : Pos} : Local ts i → Option (Fin (Shapes ts i).circles)
  | .inl c => c
  | .inr (_,none) => none
  | .inr (_,some false) => some (Shapes ts i).left
  | .inr (_,some true) => some (Shapes ts i).right

private noncomputable def codeRows {ts : Trees} (v : AddressCode ts) : Finset (Rows ts) :=
  Finset.univ.filter (fun a => readRow (v.2 a.1) = some a.2)

private def names {ts : Trees} (v : AddressCode ts) (A : Fin 6 → Cols ts) : Prop :=
  ∀ j, (A j).1 = v.1 j ∧ readColumn (v.2 (A j).1) = some (A j).2

private theorem names_unique {ts : Trees} {v : AddressCode ts} {A B : Fin 6 → Cols ts}
    (ha : names v A) (hb : names v B) : A = B := by
  funext j
  have h₁ := (ha j).1.trans (hb j).1.symm
  have h₂ := (ha j).2
  have h₃ := (hb j).2
  generalize A j = a at h₁ h₂ ⊢
  generalize B j = b at h₁ h₃ ⊢
  obtain ⟨i,a⟩ := a
  obtain ⟨k,b⟩ := b
  change i = k at h₁
  subst k
  exact congrArg (Sigma.mk i) (Option.some.inj (h₂.symm.trans h₃))

private theorem encode_local {ts : Trees} {i : Pos} (r : Option (Fin (Shapes ts i).squares))
    (c : Option (Fin (Shapes ts i).circles)) (h : ∀ a z, r = some a → c = some z →
      z = (Shapes ts i).left ∨ z = (Shapes ts i).right) :
    ∃ v : Local ts i, readRow v = r ∧ readColumn v = c := by
  cases r with
  | none => exact ⟨.inl c,rfl,rfl⟩
  | some a =>
    cases c with
    | none => exact ⟨.inr (a,none),rfl,rfl⟩
    | some z =>
      rcases h a z rfl rfl with hl | hr
      · exact ⟨.inr (a,some false),rfl,hl ▸ rfl⟩
      · exact ⟨.inr (a,some true),rfl,hr ▸ rfl⟩

private theorem joint_code_exists {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
    (p : TraceOverlapPattern (Shapes (fun i => (w i).val)))
    (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _) :
    let ts := fun i => (w i).val
    ∃ (v : AddressCode ts) (A : Fin 6 → Cols ts),
      realizesBranchAddresses ts p A ∧ names v A ∧ codeRows v = firstFreeRowEndpoints p := by
  let ts := fun i => (w i).val
  let E := firstFreeRowEndpoints p
  obtain ⟨A,h₁,h₂,h₃⟩ := first_minimum_branch_addresses w p hp
  let addr : Addresses ts := ⟨A,h₁⟩
  have ha : realizesBranchAddresses ts p A := ⟨h₁,h₂,h₃⟩
  let r (i : Pos) : Option (Fin (Shapes ts i).squares) :=
    if h : ∃ a, (⟨i,a⟩ : Rows ts) ∈ E then some h.choose else none
  have row (i : Pos) (a : Fin (Shapes ts i).squares) : r i = some a ↔ (⟨i,a⟩ : Rows ts) ∈ E := by
    dsimp only [r]
    split_ifs with h
    · constructor
      · intro hz
        exact Option.some.inj hz ▸ h.choose_spec
      · intro hmem
        have he : (⟨i,h.choose⟩ : Rows ts) = ⟨i,a⟩ :=
          first_free_rows_copy_injective w p hp h.choose_spec hmem rfl
        exact congrArg some ((Sigma.mk.inj_iff.mp he).2 |> eq_of_heq)
    · simp only [false_iff]
      exact fun hm => h ⟨a,hm⟩
  have each (i : Pos) := encode_local (r i) (addressMask addr i) (fun a z hr hc => by
    obtain ⟨j,hj⟩ := (addressMask_some addr i z).mp hc
    change A j = ⟨i,z⟩ at hj
    have he := first_free_row_branch_boundary w p hp A ha ((row i a).mp hr) j (congrArg Sigma.fst hj)
    let boundary (b : Cols ts) := b.2 = (Shapes ts b.1).left ∨ b.2 = (Shapes ts b.1).right
    exact (congrArg boundary hj).mp he)
  choose g gr gc using each
  refine ⟨⟨fun j => (A j).1,g⟩,A,ha,fun j => ⟨rfl,?_⟩,?_⟩
  · dsimp only
    exact (gc _).trans ((addressMask_some addr _ _).mpr ⟨j,rfl⟩)
  · ext a
    simp only [codeRows,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (gr a.1 ▸ row a.1 a.2)

private theorem addressCode_card (ts : Trees) :
    Fintype.card (AddressCode ts) ≤ (16^6*3^16) * ∏ i, (2*(ts i).cost+2) := by
  have h (i : Pos) : Fintype.card (Local ts i) ≤ 3*(2*(ts i).cost+2) := by
    simp only [Local,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool]
    change (Cactus.encode (ts i)).toShape.circles+1+(Cactus.encode (ts i)).toShape.squares*(2+1) ≤ _
    rw [Cactus.encode_circles,FramedShape.toShape_squares,Cactus.encode_squares]
    omega
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_pi]
  change 16^6*(∏ i, Fintype.card (Local ts i)) ≤ _
  apply (Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun i _ => h i))).trans_eq
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (Nat.mul_assoc ..).symm

/-- Across the entire minimum sector, specifying the column relation and the
six branch addresses leaves a cost paid uniformly by the second tree-cost
moment. The single product covers the additional free row addresses too. -/
theorem first_selected_patterns_le_joint_circle_count :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support) (P : FirstPatternSelector),
    (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
    let ts := fun i => (w i).val
    (P ts).card ≤ K*(∏ i, (2*(ts i).cost+2))*firstSelectedCircleCompletions P ts := by
  obtain ⟨D,hD⟩ : ∃ D : ℕ, 129^2*(16+4) ≤ D := ⟨_,le_rfl⟩
  let H : ℕ := 2^(D*D)*16^33
  refine ⟨(16^6*3^16)*H,?_⟩
  intro f w P hP
  let ts := fun i => (w i).val
  let F := P ts
  let V := fun v : AddressCode ts => F.filter (fun p => codeRows v = firstFreeRowEndpoints p ∧
    ∃ A, names v A ∧ realizesBranchAddresses ts p A)
  have sub : F ⊆ Finset.univ.biUnion V := by
    intro p hp
    obtain ⟨v,A,hA,hv,hE⟩ := joint_code_exists w p (hP ts hp)
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,hE,A,hv,hA⟩⟩
  let N := firstSelectedCircleCompletions P ts
  have bound (v : AddressCode ts) : (V v).card ≤ H*N := by
    obtain h0 | ⟨p₀,hp₀⟩ := (V v).eq_empty_or_nonempty
    · simp [h0]
    have spec {p} (hp : p ∈ V v) : p ∈ F ∧ codeRows v = firstFreeRowEndpoints p ∧
        ∃ A, names v A ∧ realizesBranchAddresses ts p A := by
      simpa only [V,Finset.mem_filter] using hp
    obtain ⟨hf₀,hE,A,hA,_⟩ := spec hp₀
    have hmin := hP ts hf₀
    have h4 : (codeRows v).card ≤ 4 := by
      rw [hE]
      have h := (firstFreeRowEndpoints_spec w p₀ hmin).1
      have h' := (middle_budget p₀ hmin).2
      omega
    let C := (V v).image TraceOverlapPattern.circle
    have hC : C.card ≤ N := by
      let G := F.filter (fun p => realizesBranchAddresses ts p A)
      have hsup := Finset.le_sup (f:=fun B : Fin 6 → Cols ts =>
        (((P ts).filter fun p => realizesBranchAddresses ts p B).image TraceOverlapPattern.circle).card) (Finset.mem_univ A)
      apply le_trans (b:=(G.image TraceOverlapPattern.circle).card) _ hsup
      apply Finset.card_le_card (Finset.image_mono TraceOverlapPattern.circle (show V v ⊆ G from ?_))
      intro p hp
      obtain ⟨hf,_,A',hh',hr'⟩ := spec hp
      exact Finset.mem_filter.mpr ⟨hf,names_unique hh' hA ▸ hr'⟩
    have fiber (r) (hr : r ∈ C) : ((V v).filter (fun p => p.circle = r)).card ≤ H := by
      obtain ⟨p',_,rfl⟩ := Finset.mem_image.mp hr
      let U := firstExceptionalRowPool ts p'.circle (codeRows v)
      have hU : U.card ≤ D := (firstExceptionalRowPool_card ts p' _).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_left h4 16)).trans hD)
      apply le_trans _ (Nat.mul_le_mul_right (16^33) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hU hU)))
      apply first_patterns_le_localized_row_codes w _ p'.circle U
      intro p hp
      obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hf,he,_⟩ := spec hp
      have hm := hP ts hf
      exact ⟨hm,hr,by dsimp [U]; rw [←hr,he]; exact (firstFreeRowEndpoints_spec w p hm).2⟩
    calc (V v).card = ∑ r ∈ C, ((V v).filter (fun p => p.circle = r)).card :=
           Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
         _ ≤ ∑ _ ∈ C, H := Finset.sum_le_sum fiber
         _ = H*C.card := by simp [Nat.mul_comm]
         _ ≤ _ := Nat.mul_le_mul_left _ hC
  change F.card ≤ _
  calc _ ≤ ∑ v, (V v).card := (Finset.card_le_card sub).trans Finset.card_biUnion_le
       _ ≤ ∑ _ : AddressCode ts, H*N := Finset.sum_le_sum (fun v _ => bound v)
       _ = Fintype.card (AddressCode ts)*(H*N) := by simp
       _ ≤ _ := (Nat.mul_le_mul_right _ (addressCode_card ts)).trans_eq (by dsimp only [N]; ring)

end EllipsoidFitting.Roadmap.ProfileEscape
