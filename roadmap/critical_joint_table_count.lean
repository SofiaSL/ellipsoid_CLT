import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-! # Joint supports of the exceptional fourth-moment tables

At a fixed row and column, every occupied Wick slot has a mate in a
different group. Encoding the set of occupied cells only once across the
eight groups reduces the cost of the exceptional table inventory. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins

private theorem sparse_vector_card {R A : Type} [Fintype R] [Fintype A] [Zero A] (k : ℕ) :
    Nat.card {v : R → A // (Finset.univ.filter (fun r => v r ≠ 0)).card ≤ k} ≤
      (1 + Fintype.card R * Fintype.card A)^k := by
  classical
  let V := {v : R → A // (Finset.univ.filter (fun r => v r ≠ 0)).card ≤ k}
  have enc (v : V) : ∃ code : Fin k → Option (R × A), ∀r a,
      (∃i,code i=some (r,a)) ↔ v.val r≠0 ∧ v.val r=a := by
    let S := Finset.univ.filter fun r => v.val r≠0
    have hS : Fintype.card S ≤ k := (Fintype.card_coe S).le.trans v.property
    let e : S ↪ Fin k := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hS)
    let f (r : S) := some (r.val,v.val r.val)
    let code := Function.extend e f (fun _ => none)
    have at' (r : S) : code (e r)=some (r.val,v.val r.val) := e.injective.extend_apply _ _ _
    refine ⟨code,fun r a => ⟨?_,?_⟩⟩
    · rintro ⟨i,hi⟩
      by_cases h : ∃x,e x=i
      · obtain ⟨x,rfl⟩ := h
        rw [at'] at hi
        obtain ⟨hh,ha⟩ := Prod.mk.inj (Option.some.inj hi)
        exact ⟨hh ▸ (Finset.mem_filter.mp x.property).2,hh ▸ ha⟩
      · have he : code i=none := Function.extend_apply' _ _ _ h
        rw [he] at hi
        contradiction
    · rintro ⟨hr,rfl⟩
      let t : S := ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
      exact ⟨e t,at' t⟩
  choose code h using enc
  have hi : Function.Injective code := by
    intro v w he
    apply Subtype.ext
    funext r
    by_cases hz : v.val r=0
    · by_contra hn
      have hw : w.val r≠0 := by intro h0;exact hn (hz.trans h0.symm)
      have hh := (h w r (w.val r)).2 ⟨hw,rfl⟩
      rw [←he] at hh
      exact (h v r (w.val r)).1 hh |>.1 hz
    · have hh := (h v r (v.val r)).2 ⟨hz,rfl⟩
      rw [he] at hh
      exact ((h w r (v.val r)).1 hh).2.symm
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_prod,
      Nat.add_comm _ 1] using Nat.card_le_card_of_injective code hi

noncomputable abbrev boundedSlices (R C A : Type) [Fintype R] [Zero A] (k : C → ℕ) :=
  {T : C → R → A // ∀j,(Finset.univ.filter (fun i => T j i≠0)).card ≤ k j}

/-- Encode the exceptional rows once per physical column. At most the
given number of different rows may occur in each column, regardless of
the number of groups that share one cell. -/
theorem column_support_inventory {R C A : Type} [Fintype R] [Fintype C] [Fintype A] [Zero A] (k : C → ℕ) :
    Nat.card (boundedSlices R C A k) ≤
      (1 + Fintype.card R * Fintype.card A)^(∑ j,k j) := by
  classical
  let f (T : boundedSlices R C A k) (j : C) :
      {v : R → A // (Finset.univ.filter (fun r => v r≠0)).card ≤ k j} := ⟨T.val j,T.property j⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j))
  apply (Nat.card_le_card_of_injective f hi).trans
  rw [Nat.card_pi,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun j _ => sparse_vector_card (R:=R) (A:=A) (k j))

/-- Every active physical cell uses two different groups. A section at
one column uses at most one address per group, and a section at one row
uses at most two, according to their slot-count bounds. -/
theorem paired_slice_support {G R : Type} [Fintype G] [Fintype R] (x : G → R → ℕ)
    (B : Finset G) (cap : ℕ) (hcol : ∀g, (∑i,x g i)≤ (if g∈B then 2*cap else 0))
    (mate : ∀g i,0< x g i → ∃h,h≠g ∧ 0< x h i) :
    (Finset.univ.filter (fun i => ∃g,0< x g i)).card ≤ cap*B.card := by
  classical
  let S := Finset.univ.filter fun i => ∃g,0< x g i
  have row (i : R) (hi : i∈S) : 2 ≤ ∑g,x g i := by
    obtain ⟨g,hg⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨h,hh,hp⟩ := mate g i hg
    have both := Finset.sum_le_sum_of_subset_of_nonneg (s:={g,h}) (Finset.subset_univ _)
      (f:=fun g => x g i) (fun _ _ _ => Nat.zero_le _)
    simp only [Finset.sum_insert (Finset.notMem_singleton.mpr hh.symm),Finset.sum_singleton] at both
    omega
  have h := (Finset.sum_le_sum row).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (f:=fun i => ∑g,x g i) (fun _ _ _ => Nat.zero_le _))
  rw [Finset.sum_comm] at h
  have ub := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => hcol g)
  have both := h.trans ub
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at both
  change S.card≤ cap*B.card
  nlinarith only [both]

/-- Joint table addresses and pinned square roots occupy at most seven
eighths of the total weighted exceptional incidences. -/
theorem joint_table_address_power (t s : ℕ) :
    4*(t+s)+8*min s (2*t) ≤ 7*(2*t+s) := by omega

/-- The three incidence conditions on the exceptional rectangles which
come from the original source and complete-tail Wick pairing. -/
def LiveTable {G R C : Type} [Fintype G] [Fintype R] [Fintype C]
    (rowGroups : R → Finset G) (colGroups : C → Finset G) (T : C → R → G → Fin 3) : Prop :=
  (∀i j u,0<(T j i u).val → ∃v,v≠u ∧ 0<(T j i v).val) ∧
  (∀i u,(∑j,(T j i u).val) ≤ (if u∈rowGroups i then 4 else 0)) ∧
  (∀j u,(∑i,(T j i u).val) ≤ (if u∈colGroups j then 2 else 0))

private theorem active_digit {G : Type} (x : G → Fin 3) :
    x≠0 ↔ ∃g,0<(x g).val := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    exact funext fun g => Fin.ext (Nat.eq_zero_of_le_zero (h g))
  · rintro ⟨g,hg⟩ rfl
    exact (Nat.lt_irrefl 0) hg

/-- The shared exceptional rectangles admit both a column encoding and
a row encoding. Each cell stores one vector of the eight Hermite digits;
its address is recorded only once. -/
theorem live_table_inventory {G R C : Type} [Fintype G] [Fintype R] [Fintype C]
    (B : R → Finset G) (D : C → Finset G) :
    Nat.card {T : C → R → G → Fin 3 // LiveTable B D T} ≤
      min ((1+Fintype.card R*3^Fintype.card G)^(∑j,(D j).card))
        ((1+Fintype.card C*3^Fintype.card G)^(2*∑i,(B i).card)) := by
  classical
  let V := {T : C → R → G → Fin 3 // LiveTable B D T}
  apply le_min
  · let f (T : V) : boundedSlices R C (G → Fin 3) (fun j => (D j).card) :=
      ⟨T.val,fun j => by
        simpa only [active_digit,one_mul] using paired_slice_support (fun u i => (T.val j i u).val)
          (D j) 1 (fun u => T.property.2.2 j u) (fun u i => T.property.1 i j u)⟩
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun T : boundedSlices R C (G → Fin 3) (fun j => (D j).card) => T.val) he)
    apply (Nat.card_le_card_of_injective f hi).trans
    simpa only [Fintype.card_fun,Fintype.card_fin] using
      column_support_inventory (R:=R) (A:=G → Fin 3) (fun j => (D j).card)
  · let f (T : V) : boundedSlices C R (G → Fin 3) (fun i => 2*(B i).card) :=
      ⟨fun i j => T.val j i,fun i => by
        simpa only [active_digit] using paired_slice_support (fun u j => (T.val j i u).val)
          (B i) 2 (fun u => T.property.2.1 i u) (fun u j => T.property.1 i j u)⟩
    have hi : Function.Injective f := by
      intro T U he
      exact Subtype.ext (funext fun j => funext fun i => congrFun (congrFun (congrArg Subtype.val he) i) j)
    apply (Nat.card_le_card_of_injective f hi).trans
    simpa only [Fintype.card_fun,Fintype.card_fin,Finset.mul_sum] using
      column_support_inventory (R:=C) (A:=G → Fin 3) (fun i => 2*(B i).card)

end EllipsoidFitting.Graph.HorizontalPins
