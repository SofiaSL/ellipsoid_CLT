import graph.cactus

/-! # Gluing the isomorphism factors of cut Fourier graphs

Each vertex belongs to a piece. Only the endpoints of edges crossing between
pieces and the two original boundaries carry names. Recording the nonzero
crossing entries produces a sparse table. A tuple of port-preserving
isomorphisms of the individual pieces determines a whole graph isomorphism
whenever these tables and the ordered boundary names agree. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalCut
open BipartiteShape

/-- Names may be chosen before the cut. They are read only at its ports. -/
structure Layout (τ : BipartiteShape) (I : Type*) where
  rows : Fin τ.squares → I
  cols : Fin τ.circles → I
  rowName : Fin τ.squares ↪ ℕ
  colName : Fin τ.circles ↪ ℕ

variable {I : Type*} {τ σ : BipartiteShape}

def Cross (A : Layout τ I) (a : Fin τ.squares) (c : Fin τ.circles) : Prop :=
  A.rows a ≠ A.cols c ∧ τ.index a c ≠ 0

noncomputable def rowPort (A : Layout τ I) (a : Fin τ.squares) : Option ℕ :=
  if ∃ c, Cross A a c then some (A.rowName a) else none

noncomputable def colPort (A : Layout τ I) (c : Fin τ.circles) : Option ℕ :=
  if c=τ.left ∨ c=τ.right ∨ ∃ a, Cross A a c then some (A.colName c) else none

structure Table where
  left : Option ℕ
  right : Option ℕ
  edges : Finset (Option ℕ × Option ℕ × ℕ)

/-- Empty entries are not recorded. Each crossing edge contributes one triple
of port names and its entire Fourier index. -/
noncomputable def table (A : Layout τ I) : Table where
  left := colPort A τ.left
  right := colPort A τ.right
  edges := ((Finset.univ.product Finset.univ).filter (fun q => Cross A q.1 q.2)).image
    (fun q => (rowPort A q.1,colPort A q.2,τ.index q.1 q.2))

private theorem row_of_pinned {A : Layout τ I} {a b : Fin τ.squares}
    (ha : ∃ c, Cross A a c) (h : rowPort A a = rowPort A b) : a=b := by
  unfold rowPort at h
  rw [ite_eq_left ha] at h
  split_ifs at h with hb
  exact A.rowName.injective (Option.some.inj h)

private theorem col_of_pinned {A : Layout τ I} {c q : Fin τ.circles}
    (hc : c=τ.left ∨ c=τ.right ∨ ∃ a, Cross A a c) (h : colPort A c = colPort A q) : c=q := by
  unfold colPort at h
  rw [ite_eq_left hc] at h
  split_ifs at h with hq
  exact A.colName.injective (Option.some.inj h)

private theorem cross_entry {A : Layout τ I} {a : Fin τ.squares} {c : Fin τ.circles}
    {n : ℕ} (hn : n≠0) (hg : A.rows a ≠ A.cols c) :
    (rowPort A a,colPort A c,n) ∈ (table A).edges ↔ τ.index a c = n := by
  constructor
  · intro h
    obtain ⟨⟨b,q⟩,hm,he⟩ := Finset.mem_image.mp h
    obtain ⟨hrow,hcol,hval⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have hcross := (Finset.mem_filter.mp hm).2
    obtain rfl := row_of_pinned ⟨q,hcross⟩ hrow
    obtain rfl := col_of_pinned (Or.inr (Or.inr ⟨b,hcross⟩)) hcol
    exact hval
  · intro he
    exact Finset.mem_image.mpr ⟨(a,c),Finset.mem_filter.mpr ⟨by simp, ⟨hg,he ▸ hn⟩⟩,by rw [he]⟩

/-- Each nonzero crossing entry is recorded exactly once. -/
theorem table_edges_card (A : Layout τ I) :
    (table A).edges.card = ∑ a, ∑ c, if Cross A a c then 1 else 0 := by
  classical
  unfold table
  rw [Finset.card_image_of_injOn,Finset.card_filter]
  · exact Finset.sum_product _ _ _
  rintro ⟨a,c⟩ hm ⟨b,q⟩ _ he
  have he' := (Finset.mem_filter.mp hm).2
  obtain ⟨hR,hC,_⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  exact Prod.ext (row_of_pinned ⟨c,he'⟩ hR) (col_of_pinned (Or.inr (Or.inr ⟨a,he'⟩)) hC)

/-- Cutting a set of exceptional rows and columns in a degree-(4,2)
cactus requires at most four table entries per cut row and two per cut
column, independently of the sizes of the remaining components. -/
theorem table_edges_card_le (A : Layout τ I) (R : Finset (Fin τ.squares)) (C : Finset (Fin τ.circles))
    (hcover : ∀ a c, Cross A a c → a ∈ R ∨ c ∈ C)
    (hR : ∀ a ∈ R, (∑ c, τ.index a c) ≤ 4) (hC : ∀ c ∈ C, (∑ a, τ.index a c) ≤ 2) :
    (table A).edges.card ≤ 4*R.card + 2*C.card := by
  classical
  have hr : (∑ a, ∑ c, if a∈R then τ.index a c else 0) ≤ 4*R.card := by
    simp_rw [Finset.sum_ite_irrel,Finset.sum_const_zero]
    rw [← Finset.sum_filter]
    simpa [Nat.mul_comm] using Finset.sum_le_card_nsmul R (fun a => ∑ c, τ.index a c) 4 hR
  have hc : (∑ a, ∑ c, if c∈C then τ.index a c else 0) ≤ 2*C.card := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_irrel,Finset.sum_const_zero]
    rw [← Finset.sum_filter]
    simpa [Nat.mul_comm] using Finset.sum_le_card_nsmul C (fun c => ∑ a, τ.index a c) 2 hC
  rw [table_edges_card]
  apply le_trans _ (add_le_add hr hc)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  by_cases hx : Cross A a c
  · rw [ite_eq_left hx]
    have hpos := Nat.pos_of_ne_zero hx.2
    rcases hcover a c hx with ha | hq
    · rw [ite_eq_left ha]; omega
    · rw [ite_eq_left hq]; omega
  · rw [ite_eq_right hx]; exact Nat.zero_le _

/-- An isomorphism of one cut piece. Every port carries its actual name. -/
structure PartIso (A : Layout τ I) (B : Layout σ I) (i : I) where
  square : {a // A.rows a=i} ≃ {b // B.rows b=i}
  circle : {c // A.cols c=i} ≃ {q // B.cols q=i}
  row_port : ∀ a, rowPort B (square a).val = rowPort A a.val
  col_port : ∀ c, colPort B (circle c).val = colPort A c.val
  entry : ∀ a c, σ.index (square a).val (circle c).val = τ.index a.val c.val

private theorem partIso_ext {A : Layout τ I} {B : Layout σ I} {i : I}
    (e f : PartIso A B i) (hr : e.square = f.square) (hc : e.circle = f.circle) : e=f := by
  cases e
  cases f
  cases hr
  cases hc
  rfl

private def joinFibers {X Y : Type*} (f : X → I) (g : Y → I)
    (e : ∀ i, {x // f x=i} ≃ {y // g y=i}) : X ≃ Y :=
  (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))

private theorem joinFibers_on {X Y : Type*} (f : X → I) (g : Y → I)
    (e : ∀ i, {x // f x=i} ≃ {y // g y=i}) {i : I} (x : {x // f x=i}) :
    joinFibers f g e x.val = (e i x).val := by
  obtain ⟨x,rfl⟩ := x
  rfl

/-- Glue the independent choices of cut-piece isomorphisms. Both full
index matrices, including their zero entries, and both boundaries agree. -/
noncomputable def glue {A : Layout τ I} {B : Layout σ I}
    (ht : table A = table B) (E : ∀ i, PartIso A B i) : Iso τ σ := by
  let R := joinFibers A.rows B.rows (fun i => (E i).square)
  let C := joinFibers A.cols B.cols (fun i => (E i).circle)
  have r (a : Fin τ.squares) : R a = ((E (A.rows a)).square ⟨a,rfl⟩).val := rfl
  have c (q : Fin τ.circles) : C q = ((E (A.cols q)).circle ⟨q,rfl⟩).val := rfl
  have pr (a) : rowPort B (R a) = rowPort A a := (E _).row_port ⟨a,rfl⟩
  have pc (q) : colPort B (C q) = colPort A q := (E _).col_port ⟨q,rfl⟩
  refine ⟨R,C,?_,?_,?_⟩
  · apply Eq.symm
    apply col_of_pinned (Or.inl rfl)
    exact (congrArg Table.left ht).symm.trans (pc _).symm
  · apply Eq.symm
    apply col_of_pinned (Or.inr (Or.inl rfl))
    exact (congrArg Table.right ht).symm.trans (pc _).symm
  · intro a q
    by_cases h : A.rows a = A.cols q
    · let aa : {b // A.rows b=A.cols q} := ⟨a,h⟩
      have ha := joinFibers_on A.rows B.rows (fun i => (E i).square) aa
      change R a = _ at ha
      rw [ha,c q]
      exact (E _).entry aa ⟨q,rfl⟩
    · have h' : B.rows (R a) ≠ B.cols (C q) := by
        rw [r,c]
        exact fun hh => h (((E _).square ⟨a,rfl⟩).property.symm.trans
          (hh.trans ((E _).circle ⟨q,rfl⟩).property))
      have he (n : ℕ) (hn : n ≠ 0) : τ.index a q = n ↔ σ.index (R a) (C q) = n := by
        rw [← cross_entry hn h,← cross_entry hn h',pr,pc,ht]
      by_cases hz : τ.index a q=0
      · by_contra hn
        have hpos : σ.index (R a) (C q) ≠ 0 := hz ▸ hn
        exact hn (((he _ hpos).mpr rfl).symm)
      · exact (he _ hz).mp rfl

/-- Distinct assignments of local isomorphisms remain distinct after gluing.
There is no extra internal numbering factor for a cut component. -/
theorem glue_injective {A : Layout τ I} {B : Layout σ I} (ht : table A=table B) :
    Function.Injective (glue ht) := by
  intro E F h
  funext i
  have hR : (E i).square = (F i).square := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    have he := congrArg (fun e : Iso τ σ => e.square a.val) h
    change joinFibers A.rows B.rows _ a.val = joinFibers A.rows B.rows _ a.val at he
    simpa only [joinFibers_on] using he
  have hC : (E i).circle = (F i).circle := by
    apply Equiv.ext
    intro c
    apply Subtype.ext
    have he := congrArg (fun e : Iso τ σ => e.circle c.val) h
    change joinFibers A.cols B.cols _ c.val = joinFibers A.cols B.cols _ c.val at he
    simpa only [joinFibers_on] using he
  exact partIso_ext _ _ hR hC

instance {A : Layout τ I} {B : Layout σ I} {i : I} : Finite (PartIso A B i) :=
  Finite.of_injective (fun e : PartIso A B i => (e.square,e.circle)) (by
    intro e f he
    exact partIso_ext _ _ (congrArg Prod.fst he) (congrArg Prod.snd he))

/-- The entire product of port-preserving component multiplicities is paid by
one original whole-source or whole-tail isomorphism multiplicity. -/
theorem prod_partIso_card_le [Fintype I] {A : Layout τ I} {B : Layout σ I} (ht : table A=table B) :
    (∏ i, Nat.card (PartIso A B i)) ≤ Fintype.card (Iso τ σ) := by
  simpa only [Nat.card_pi,Nat.card_eq_fintype_card (α := Iso τ σ)] using
    Nat.card_le_card_of_injective _ (glue_injective ht)

/-- All slot permutations at coordinates internal to a single component. -/
abbrev PartOrdinals (A : Layout τ I) (i : I) :=
  ∀ a : {a // A.rows a=i}, ∀ c : {c // A.cols c=i}, Equiv.Perm (Fin (τ.index a.val c.val))

private noncomputable def joinOrdinals (A : Layout τ I) (F : ∀ i, PartOrdinals A i) :
    ∀ a c, Equiv.Perm (Fin (τ.index a c)) := fun a c =>
  if h : A.rows a=A.cols c then F _ ⟨a,rfl⟩ ⟨c,h.symm⟩ else Equiv.refl _

private theorem joinOrdinals_injective (A : Layout τ I) :
    Function.Injective (joinOrdinals A) := by
  intro F G h
  funext i a c
  obtain ⟨a,ha⟩ := a
  obtain ⟨c,hc⟩ := c
  subst i
  have he := congrFun (congrFun h a) c
  simpa only [joinOrdinals, dite_eq_left hc.symm] using he

/-- After gluing, the internal Fourier-slot permutations also fit into the
single whole graph's Hermite norm. Crossing coordinates need no permutation
choices in this bound. -/
theorem prod_component_payload_card_le [Fintype I] {A : Layout τ I} {B : Layout σ I}
    (ht : table A=table B) :
    (∏ i, Nat.card (PartIso A B i) * Nat.card (PartOrdinals A i)) ≤
      Fintype.card (Iso τ σ) * (∏ a, ∏ c, (τ.index a c).factorial) := by
  classical
  rw [Finset.prod_mul_distrib]
  apply Nat.mul_le_mul (prod_partIso_card_le ht)
  have he := Nat.card_le_card_of_injective _ (joinOrdinals_injective A)
  have hperm (n : ℕ) : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  simpa only [Nat.card_pi,hperm] using he

end EllipsoidFitting.Graph.HorizontalCut
