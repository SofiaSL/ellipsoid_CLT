import graph.polynomial.vertical.created_fourth

/-! A fresh marked copy supplies a source incidence on a trace port. Trace
seams identify the outer-right ports with the next outer-left ports. A pinned
source boundary outside these trace classes has source incidences in at least
two different copies. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof
open private row_crosses occupied fresh two_of_mem_ne pin_size from graph.polynomial.vertical.initial_inventory

private noncomputable def addressFiber {A Q : Type*} [Fintype A] (f : A → Q) (q : Q) : Finset A :=
  Finset.univ.filter fun a => f a=q

private theorem address_mem {A Q : Type*} [Fintype A] {f : A → Q} {q : Q} {a : A} :
    a∈addressFiber f q ↔ f a=q := by simp [addressFiber]

private theorem count_addresses {A Q : Type*} [Fintype A] (f : A → Q) (pins : Finset Q)
    (hp : ∀a, f a∈pins) : (∑q∈pins,(addressFiber f q).card) = Fintype.card A := by
  classical
  simpa only [addressFiber,Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=pins) (f:=f) (fun a _ => hp a)).symm

variable {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
variable (W : Pairing p k) (g : ∀b,ProfileShape (τ b)) (hm : AllSectorMarked p k) (hf : ∀b,k b≠0)

private def rootRowAddr (b : Fin K) := Quotient.mk p.square (Sum.inr b)
private def traceAddr (b : Fin K) := Quotient.mk p.circle (outerCircle τ b 0)
private def boundaryAddr (x : Fin K × Fin 2) :=
  sourceCol p x.1 (![(τ x.1).toShape.left,(τ x.1).toShape.right] x.2)

private theorem trace_port {b : Fin K} {i : Fin 2} :
    ∃a, traceAddr p a = Quotient.mk p.circle (outerCircle τ b i) := by
  fin_cases i
  · exact ⟨b,rfl⟩
  · exact ⟨nextIndex b,(Quotient.sound (p.trace_boundary b)).symm⟩

private theorem rootCol_addresses {q : Quotient p.circle} (hq : q∈rootCols p) :
    (∃b,traceAddr p b=q) ∨ ∃x,boundaryAddr p x=q := by
  obtain ⟨⟨b,u⟩,_,rfl⟩ := Finset.mem_image.mp hq
  fin_cases u
  · exact Or.inl ⟨b,rfl⟩
  · exact Or.inl ⟨nextIndex b,(Quotient.sound (p.trace_boundary b)).symm⟩
  · exact Or.inr ⟨(b,0),rfl⟩
  · exact Or.inr ⟨(b,1),rfl⟩

private theorem trace_pin (b : Fin K) : traceAddr p b ∈ colPins p :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(b,0),Finset.mem_univ _,rfl⟩)

private theorem boundary_pin (x : Fin K × Fin 2) : boundaryAddr p x ∈ colPins p := by
  obtain ⟨b,i⟩ := x
  apply Finset.mem_union_left
  fin_cases i
  · exact Finset.mem_image.mpr ⟨(b,2),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨(b,3),Finset.mem_univ _,rfl⟩

include W g hm hf in
private theorem rows_with_root_address :
    3*(rowPins p).card ≤ pinnedRows p + 2*K ∧ 2*(rowPins p).card ≤ pinnedRows p+K := by
  let R := rootRowAddr p
  have hsum := count_addresses R (rowPins p) (fun a => Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  simp only [Fintype.card_fin] at hsum
  have hpt (q) (hq : q∈rowPins p) : 3 ≤ (rowGroups p q).card + 2*(addressFiber R q).card ∧
      2 ≤ (rowGroups p q).card + (addressFiber R q).card := by
    rcases Finset.mem_union.mp hq with hroot|hlarge
    · obtain ⟨b,_,he⟩ := Finset.mem_image.mp hroot
      have hb : b∈addressFiber R q := address_mem.mpr he
      obtain ⟨y,hy,hne⟩ := row_crosses p k W g hm hf (.inr b)
      cases y with
      | inl y =>
        have hgroup : y.1∈rowGroups p q := (rowGroups_mem p).mpr ⟨y.2,(Quotient.sound hy).trans he⟩
        have h1 := Finset.card_pos.mpr ⟨_,hgroup⟩
        have h2 := Finset.card_pos.mpr ⟨_,hb⟩
        omega
      | inr b' =>
        have hb' : b'∈addressFiber R q := address_mem.mpr ((Quotient.sound hy).trans he)
        have h2 := two_of_mem_ne _ hb' hb hne
        omega
    · have := (Finset.mem_filter.mp hlarge).2
      omega
  constructor
  · simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,←Finset.mul_sum,
      hsum,Nat.mul_comm (rowPins p).card 3,pinnedRows] using Finset.sum_le_sum (fun q hq => (hpt q hq).1)
  · simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,
      hsum,Nat.mul_comm (rowPins p).card 2,pinnedRows] using Finset.sum_le_sum (fun q hq => (hpt q hq).2)

include W g hm hf in
private theorem nontrace_source_two {q : Quotient p.circle} (htrace : ¬∃b,traceAddr p b=q)
    (b : Fin K) (e : Fin ((τ b).interior+2)) (he : sourceCol p b e=q) :
    2 ≤ (colGroups p q).card := by
  obtain ⟨r,hr⟩ := occupied g b e
  let s : SourceCircleSlots (τ b) e := ⟨r,⟨0,hr⟩⟩
  let x := sourceCircleSlot τ k b e s
  let y := (W.val.val x).1
  have hmate : Quotient.mk p.circle (factorCircle τ y)=q :=
    (congrArg Prod.snd (W.property x)).trans he
  have hext : y.1≠b := fresh_old_source_slot_external p k W b (fresh p k hm hf b) e s
  obtain ⟨a,o,ho⟩ : ∃a o, factorCircle τ y=⟨a,o⟩ := ⟨_,_,rfl⟩
  have ha : a≠b := by
    have hh := (factorCircle_copy τ y).symm.trans (congrArg Sigma.fst ho)
    exact fun h => hext (hh.trans h)
  rw [ho] at hmate
  cases o with
  | inl i =>
    exact two_of_mem_ne _ ((colGroups_mem p).mpr ⟨i,hmate⟩) ((colGroups_mem p).mpr ⟨e,he⟩) ha
  | inr i =>
    obtain ⟨h,hc⟩ := trace_port p (b:=a) (i:=i)
    exact (htrace ⟨h,hc.trans hmate⟩).elim

include hm hf in
private theorem marked_trace_incidence (b : Fin K) :
    ∃a,b∈colGroups p (traceAddr p a) := by
  have hh := hm b
  have ho : OuterSourceCollision p b := by
    by_cases h4 : k b=4
    · simp only [SectorMarked,ite_eq_right (hf b),ite_eq_left h4] at hh
      exact hh.2.1
    · have hmatch : SourceBoundaryMatch p b := (show ¬RootIsOld p b ∧ SourceBoundaryMatch p b by
        simpa only [SectorMarked,ite_eq_right (hf b),ite_eq_right h4] using hh).2
      rcases hmatch with h|h
      · exact Or.inl ⟨_,h.1⟩
      · exact Or.inr ⟨_,h.1⟩
  rcases ho with ⟨x,hx⟩|⟨x,hx⟩
  · exact ⟨b,(colGroups_mem p).mpr ⟨x,Quotient.sound hx⟩⟩
  · exact ⟨nextIndex b,(colGroups_mem p).mpr ⟨x,Quotient.sound (p.circle.trans hx (p.trace_boundary b))⟩⟩

include W g hm hf in
private theorem cols_with_marked_trace :
    3*(colPins p).card ≤ pinnedCols p + 4*K := by
  choose a ha using marked_trace_incidence p k hm hf
  let mark := fun b => traceAddr p (a b)
  have hc := count_addresses mark (colPins p) (fun b => trace_pin p (a b))
  have ht := count_addresses (traceAddr p) (colPins p) (trace_pin p)
  have hb := count_addresses (boundaryAddr p) (colPins p) (boundary_pin p)
  simp only [Fintype.card_prod,Fintype.card_fin] at hc ht hb
  have hpt (q) (hq : q∈colPins p) :
      3+(addressFiber mark q).card ≤ (colGroups p q).card + 3*(addressFiber (traceAddr p) q).card
        +(addressFiber (boundaryAddr p) q).card := by
    by_cases he : ∃b,traceAddr p b=q
    · obtain ⟨b,he⟩ := he
      have h1 := Finset.card_pos.mpr ⟨b,address_mem.mpr he⟩
      have h2 : (addressFiber mark q).card ≤ (colGroups p q).card := by
        apply Finset.card_le_card
        intro j hj
        exact (address_mem.mp hj : mark j=q) ▸ ha j
      omega
    · have hz : addressFiber mark q=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun j hj => he ⟨a j,(address_mem.mp hj : mark j=q)⟩
      rw [hz,Finset.card_empty,add_zero]
      rcases Finset.mem_union.mp hq with hroot|hlarge
      · obtain ⟨x,hx⟩ := (rootCol_addresses p hroot).resolve_left he
        have h1 := Finset.card_pos.mpr ⟨x,address_mem.mpr hx⟩
        have h2 := nontrace_source_two p k W g hm hf he x.1 _ hx
        omega
      · have := (Finset.mem_filter.mp hlarge).2
        omega
  have hs := Finset.sum_le_sum hpt
  simp only [Finset.sum_const,Finset.sum_add_distrib,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,hc,ht,hb] at hs
  unfold pinnedCols
  omega

include W g hm hf in
/-- In a fresh marked cyclic trace, the weighted source incidences at pinned
addresses have an additive cost of seven per copy, before the global offset. -/
theorem fresh_pinned_incidence_bound :
    2*(pinnedRows p : ℤ)+(pinnedCols p : ℤ) ≤ 6*dimensionDeficit p+7*(K:ℤ)-6 := by
  obtain ⟨hr,_⟩ := rows_with_root_address p k W g hm hf
  have hc := cols_with_marked_trace p k W g hm hf
  have he := exact_surplus p k W g hm
  omega

include W g hm hf in
/-- The unweighted incidence count saves one further cost per copy by
retaining the two appearances of a pinned row with few source occurrences. -/
theorem fresh_pinned_total_bound :
    (pinnedRows p : ℤ)+(pinnedCols p : ℤ) ≤ 6*dimensionDeficit p+6*(K:ℤ)-6 := by
  obtain ⟨hr,hr'⟩ := rows_with_root_address p k W g hm hf
  have hc := cols_with_marked_trace p k W g hm hf
  have he := exact_surplus p k W g hm
  omega

open HorizontalSpaceSupport Quantitative HorizontalPins

/-- A nonzero fresh four-copy term admits a covering record with both
the weighted and unweighted incidence bounds of its original pattern. -/
theorem fresh_record_with_incidence {d m j N S : ℕ} {f : DerivationTree →₀ ℝ}
    (hj : 0< j) (hg : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hN : 2*(j*S)+1≤ N) (k : Fin 4 → Fin 5) (hf : ∀b,k b≠0) (x : Raw f j d m)
    (hx : rawTerm k x≠0) :
    let z := (dimensionDeficit x.2.pattern).toNat
    2≤ z ∧ ∃ P : Record z d m, P.Covers N k hj x ∧
      2*P.R + (∑u,Fintype.card (Col P.M u)) ≤ 6*z+22 ∧
      P.R + (∑u,Fintype.card (Col P.M u)) ≤ 6*z+18 := by
  have hpos := positive_word_geometry hj hg
  have hgap (w : Fin 4 → Fin j → f.support) (p : Pattern (fun b => framedWord (w b)))
      (W : Pairing p k) (hm : AllSectorMarked p k) : 2 ≤ dimensionDeficit p := by
    have hh := fresh_dimensionDeficit p k W (fun b => hpos (w b)) hm hf (by decide)
    omega
  obtain ⟨hz,P,hP,hR,hC⟩ := record_of_source_geometry_with_counts hj hpos hs hN k hgap x hx
  have hm : AllSectorMarked x.2.pattern k := by
    by_contra hn
    exact hx (by simp [rawTerm,hn])
  have hcard : Nat.card (Pairing x.2.pattern k) ≠ 0 := by
    intro hzero
    exact hx (by simp [rawTerm,hm,hzero])
  obtain ⟨W⟩ := (Nat.card_ne_zero.mp hcard).1
  have hw := fresh_pinned_incidence_bound x.2.pattern k W (fun b => hpos (x.1 b)) hm hf
  have ht := fresh_pinned_total_bound x.2.pattern k W (fun b => hpos (x.1 b)) hm hf
  refine ⟨hz,P,hP,?_⟩
  rw [hR,hC]
  omega

private theorem cols_with_trace :
    3*(colPins p).card ≤ pinnedCols p + 7*K := by
  have ht := count_addresses (traceAddr p) (colPins p) (trace_pin p)
  have hb := count_addresses (boundaryAddr p) (colPins p) (boundary_pin p)
  simp only [Fintype.card_prod,Fintype.card_fin] at ht hb
  have hpt (q) (hq : q∈colPins p) :
      3 ≤ (colGroups p q).card + 3*(addressFiber (traceAddr p) q).card
        +2*(addressFiber (boundaryAddr p) q).card := by
    rcases Finset.mem_union.mp hq with hroot|hlarge
    · rcases rootCol_addresses p hroot with ⟨b,hb⟩|⟨x,hx⟩
      · have hp := Finset.card_pos.mpr ⟨b,address_mem.mpr hb⟩
        omega
      · have hp := Finset.card_pos.mpr ⟨x,address_mem.mpr hx⟩
        have hg := Finset.card_pos.mpr ⟨x.1,(colGroups_mem p).mpr ⟨_,hx⟩⟩
        omega
    · have := (Finset.mem_filter.mp hlarge).2
      omega
  have hs := Finset.sum_le_sum hpt
  simp only [Finset.sum_const,Finset.sum_add_distrib,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,ht,hb] at hs
  unfold pinnedCols
  omega

include W g hm in
/-- The cyclic trace and the two actual boundary incidences of each copy
also reduce the pin budget in sectors containing repeated source rows. -/
theorem mixed_pinned_incidence_bound :
    2*(pinnedRows p : ℤ)+(pinnedCols p : ℤ) ≤ 6*dimensionDeficit p+17*(K:ℤ)-6 := by
  have hr := pin_size (rowPins p) (rootRows p) (fun r => (rowGroups p r).card)
    (fun _ h hn => (Finset.mem_filter.mp ((Finset.mem_union.mp h).resolve_left hn)).2)
  change _ ≤ pinnedRows p+_ at hr
  have hrr := rootRows_card p
  have hc := cols_with_trace p
  have he := exact_surplus p k W g hm
  omega

/-- A nonzero term of any Hermite sector of an actual horizontal word
admits a covering record with at most 6z+62 weighted source incidences. -/
theorem mixed_record_with_incidence {d m j N S : ℕ} {f : DerivationTree →₀ ℝ}
    (hj : 2≤ j) (hg : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hN : 2*(j*S)+1≤ N) (k : Fin 4 → Fin 5) (x : Raw f j d m)
    (hx : rawTerm k x≠0) :
    let z := (dimensionDeficit x.2.pattern).toNat
    2≤ z ∧ ∃ P : Record z d m, P.Covers N k (by omega : 0< j) x ∧
      2*P.R + (∑u,Fintype.card (Col P.M u)) ≤ 6*z+62 := by
  have hshape (w : Fin j → f.support) : ProperHorizontalShape (framedWord w) :=
    ⟨j,hj,(fun i => (w i).val),(fun i => hg _ (w i).property),rfl⟩
  obtain ⟨hz,P,hP,hR,hC⟩ := record_of_source_geometry_with_counts (by omega : 0< j)
    (fun w => Or.inl (hshape w)) hs hN k (fun w p W hm =>
      dimensionDeficit_ge_traceOrder (q:=2) p k W (by decide) (fun b => hshape (w b)) hm) x hx
  have hm : AllSectorMarked x.2.pattern k := by
    by_contra hn
    exact hx (by simp [rawTerm,hn])
  have hcard : Nat.card (Pairing x.2.pattern k) ≠ 0 := by
    intro hzero
    exact hx (by simp [rawTerm,hm,hzero])
  obtain ⟨W⟩ := (Nat.card_ne_zero.mp hcard).1
  have hh := mixed_pinned_incidence_bound x.2.pattern k W (fun b => Or.inl (hshape (x.1 b))) hm
  refine ⟨hz,P,hP,?_⟩
  rw [hR,hC]
  omega

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins
