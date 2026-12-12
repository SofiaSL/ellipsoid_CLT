import graph.exact_covariance
import graph.cut.partition

/-!
# Pinned labels

This module collects the following parts, each in its own section:

- `fourier_split`: Local multiplicity of a physical Fourier array split between partner groups
- `pinned_labels`: Cost of prescribed labels in the squared mass of one horizontal graph
-/

/-! ## `fourier_split` -/

section

/-! # Local multiplicity of a physical Fourier array split between partner groups -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalFourierSplit

variable {d m : ℕ} {P : Type*} [Fintype P]

/-- A nonzero local frequency on one exceptional row and one exceptional
column belongs to the fixed exceptional table. Every other frequency is
assigned to a partner, consistently on every unpinned row and column. -/
structure IsSplit (R : Finset (Fin m)) (C : Finset (Fin d)) (E F : FourierIndex d m)
    (X : P → FourierIndex d m) : Prop where
  exceptional : ∀ r c, r∉R ∨ c∉C → E r c=0
  outside : ∀ p r c, r∈R → c∈C → X p r c=0
  total : ∀ r c, (E r c).val + (∑ p, (X p r c).val) = (F r c).val
  row : ∀ {r}, r∉R → ∀ {p q c f}, X p r c≠0 → X q r f≠0 → p=q
  col : ∀ {c}, c∉C → ∀ {p q r s}, X p r c≠0 → X q s c≠0 → p=q

/-- Only labels in the physical Fourier support are vertices. -/
abbrev Rows (F : FourierIndex d m) := {r : Fin m // ∃ c, F r c ≠ 0}
abbrev Cols (F : FourierIndex d m) := {c : Fin d // ∃ r, F r c ≠ 0}
abbrev Vertex (F : FourierIndex d m) := Rows F ⊕ Cols F

def Adj (F : FourierIndex d m) : Vertex F → Vertex F → Prop
  | .inl r, .inr c => F r.val c.val ≠ 0
  | .inr c, .inl r => F r.val c.val ≠ 0
  | _, _ => False

theorem adj_symm (F : FourierIndex d m) : ∀ ⦃x y⦄, Adj F x y → Adj F y x := by
  intro x y h
  cases x <;> cases y <;> exact h

noncomputable def cut (R : Finset (Fin m)) (C : Finset (Fin d)) (F : FourierIndex d m) :
    Finset (Vertex F) := Finset.univ.filter (Sum.elim (fun r => r.val∈R) (fun c => c.val∈C))

abbrev Components (R : Finset (Fin m)) (C : Finset (Fin d)) (F : FourierIndex d m) :=
  TraceCut.Component (Adj F) (adj_symm F) (cut R C F)

variable {R : Finset (Fin m)} {C : Finset (Fin d)} {F : FourierIndex d m}

private theorem r_uncut (r : Rows F) :
    (Sum.inl r : Vertex F) ∉ cut R C F ↔ r.val∉R := by simp [cut]
private theorem c_uncut (c : Cols F) :
    (Sum.inr c : Vertex F) ∉ cut R C F ↔ c.val∉C := by simp [cut]

namespace IsSplit

variable {R : Finset (Fin m)} {C : Finset (Fin d)} {F E : FourierIndex d m} {X : P → FourierIndex d m}

private theorem active (H : IsSplit R C E F X) {r c} (hp : r∉R ∨ c∉C) (h : F r c≠0) :
    ∃ q, X q r c≠0 := by
  by_contra! hn
  have hz := H.total r c
  simp only [H.exceptional _ _ hp,hn,Fin.val_zero,Finset.sum_const_zero,Nat.zero_add] at hz
  exact h (Fin.ext hz.symm)

private theorem vertex_choice (H : IsSplit R C E F X) (v : TraceCut.Retained (cut R C F)) :
    ∃ p : P, match v.val with
      | .inl r => ∀ q c, X q r.val c≠0 → q=p
      | .inr c => ∀ q r, X q r c.val≠0 → q=p := by
  obtain ⟨r|c,hv⟩ := v
  · have hR := (r_uncut _).mp hv
    obtain ⟨c,hc⟩ := r.property
    obtain ⟨p,hp⟩ := H.active (Or.inl hR) hc
    exact ⟨p,fun _ _ hq => H.row hR hq hp⟩
  · have hC := (c_uncut _).mp hv
    obtain ⟨r,hr⟩ := c.property
    obtain ⟨p,hp⟩ := H.active (Or.inr hC) hr
    exact ⟨p,fun _ _ hq => H.col hC hq hp⟩

private noncomputable def vertexColor (H : IsSplit R C E F X) (v : TraceCut.Retained (cut R C F)) : P :=
  (H.vertex_choice v).choose

private theorem step_color (H : IsSplit R C E F X) {v w : TraceCut.Retained (cut R C F)}
    (h : TraceCut.retainedStep (Adj F) (cut R C F) v w) : H.vertexColor v = H.vertexColor w := by
  obtain ⟨r|c,hv⟩ := v <;> obtain ⟨s|q,hw⟩ := w
  · exact False.elim h
  · obtain ⟨p,hp⟩ := H.active (Or.inl ((r_uncut _).mp hv)) h
    exact ((H.vertex_choice ⟨.inl r,hv⟩).choose_spec p q.val hp).symm.trans
      ((H.vertex_choice ⟨.inr q,hw⟩).choose_spec p r.val hp)
  · obtain ⟨p,hp⟩ := H.active (Or.inr ((c_uncut _).mp hv)) h
    exact ((H.vertex_choice ⟨.inr c,hv⟩).choose_spec p s.val hp).symm.trans
      ((H.vertex_choice ⟨.inl s,hw⟩).choose_spec p c.val hp)
  · exact False.elim h

/-- The actual nonzero entries at a regular vertex determine a unique partner,
even when all of its neighbors are exceptional. This color descends to the
components of the active physical graph after the exceptional cut. -/
noncomputable def componentColor (H : IsSplit R C E F X) : Components R C F → P :=
  Quotient.lift H.vertexColor (by
    intro v w h
    change Relation.ReflTransGen (TraceCut.retainedStep _ _) v w at h
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (H.step_color hs))

private theorem zero_at_inactive (H : IsSplit R C E F X) {r c} (hf : F r c=0) (p : P) :
    X p r c=0 := by
  have hs := Finset.single_le_sum (s:=Finset.univ) (f:=fun q => (X q r c).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hz := H.total r c
  rw [hf,Fin.val_zero] at hz
  exact Fin.ext (show (X p r c).val = 0 by omega)

private theorem cell_at_color (H : IsSplit R C E F X) {r c} (hp : r∉R ∨ c∉C) (p₀ : P)
    (h : ∀ q, X q r c ≠ 0 → q=p₀) (q : P) :
    X q r c = if q=p₀ then F r c else 0 := by
  classical
  by_cases hq : q=p₀
  · subst q
    rw [ite_eq_left rfl]
    have hz := H.total r c
    rw [H.exceptional _ _ hp,Fin.val_zero,Nat.zero_add,Finset.sum_eq_single p₀] at hz
    · exact Fin.ext hz
    · intro a _ ha
      have hzero : X a r c=0 := by by_contra hn; exact ha (h a hn)
      rw [hzero,Fin.val_zero]
    · simp
  · rw [ite_eq_right hq]
    by_contra hn
    exact hq (h q hn)

end IsSplit

/-- The map from partner-indexed Fourier tables to the component colors loses
no information. A crossing edge with only one regular endpoint follows that
endpoint's color. -/
theorem splitColor_injective (R : Finset (Fin m)) (C : Finset (Fin d)) (E F : FourierIndex d m) :
    Function.Injective (fun X : {X : P → FourierIndex d m // IsSplit R C E F X} => X.property.componentColor) := by
  classical
  rintro ⟨X,H⟩ ⟨Y,J⟩ h
  apply Subtype.ext
  funext p r c
  by_cases hf : F r c=0
  · exact (H.zero_at_inactive hf p).trans (J.zero_at_inactive hf p).symm
  by_cases hr : r∈R
  · by_cases hc : c∈C
    · exact (H.outside p r c hr hc).trans (J.outside p r c hr hc).symm
    · let q : Cols F := ⟨c,r,hf⟩
      let v : TraceCut.Retained (cut R C F) := ⟨.inr q,(c_uncut _).mpr hc⟩
      have he : H.vertexColor v = J.vertexColor v := congrFun h (Quotient.mk _ v)
      have hX := H.cell_at_color (Or.inr hc) (H.vertexColor v)
        (fun i hi => (H.vertex_choice v).choose_spec i r hi) p
      have hY := J.cell_at_color (Or.inr hc) (J.vertexColor v)
        (fun i hi => (J.vertex_choice v).choose_spec i r hi) p
      exact hX.trans (he ▸ hY).symm
  · let a : Rows F := ⟨r,c,hf⟩
    let v : TraceCut.Retained (cut R C F) := ⟨.inl a,(r_uncut _).mpr hr⟩
    have he : H.vertexColor v = J.vertexColor v := congrFun h (Quotient.mk _ v)
    have hX := H.cell_at_color (Or.inl hr) (H.vertexColor v)
      (fun i hi => (H.vertex_choice v).choose_spec i c hi) p
    have hY := J.cell_at_color (Or.inl hr) (J.vertexColor v)
      (fun i hi => (J.vertex_choice v).choose_spec i c hi) p
    exact hX.trans (he ▸ hY).symm

/-- With seven potential partner groups, each physical component costs at most
seven regardless of its number of vertices, edges, or Wick slots. -/
theorem split_card_le (R : Finset (Fin m)) (C : Finset (Fin d)) (E F : FourierIndex d m) :
    Nat.card {X : P → FourierIndex d m // IsSplit R C E F X} ≤
      Fintype.card P ^ Nat.card (Components R C F) := by
  simpa only [Nat.card_fun,Nat.card_eq_fintype_card (α:=P)] using
    Nat.card_le_card_of_injective _ (splitColor_injective (P:=P) R C E F)

/-- The filtered univ form used when summing over partner-indexed Fourier arrays. -/
theorem split_filter_card_le (R : Finset (Fin m)) (C : Finset (Fin d)) (E F : FourierIndex d m) :
    ((Finset.univ : Finset (P → FourierIndex d m)).filter (IsSplit R C E F)).card ≤
      Fintype.card P ^ Nat.card (Components R C F) := by
  classical
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using (split_card_le (P:=P) R C E F)

private theorem boundaryPort_count (R : Finset (Fin m)) (C : Finset (Fin d)) (F : FourierIndex d m) :
    Nat.card (TraceCut.BoundaryPort (Adj F) (cut R C F)) ≤
      (∑ r : R, Nat.card {c : Fin d // F r.val c≠0}) +
      (∑ c : C, Nat.card {r : Fin m // F r c.val≠0}) := by
  classical
  let B := TraceCut.BoundaryPort (Adj F) (cut R C F)
  let T := (Σ r : R, {c : Fin d // F r.val c≠0}) ⊕ (Σ c : C, {r : Fin m // F r c.val≠0})
  let f : B → T := by
    rintro ⟨⟨⟨a|c,hx⟩,⟨b|q,hy⟩⟩,h⟩
    · exact False.elim h
    · exact .inl ⟨⟨a.val,by simpa [cut] using hx⟩,⟨q.val,h⟩⟩
    · exact .inr ⟨⟨c.val,by simpa [cut] using hx⟩,⟨b.val,h⟩⟩
    · exact False.elim h
  let raw : T → (Fin m ⊕ Fin d) × (Fin m ⊕ Fin d) :=
    Sum.elim (fun e => (.inl e.1.val,.inr e.2.val)) (fun e => (.inr e.1.val,.inl e.2.val))
  let val : Vertex F → Fin m ⊕ Fin d := Sum.map Subtype.val Subtype.val
  have hv : Function.Injective val := Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩
  have recover (x : B) : raw (f x) = (val x.val.1.val,val x.val.2.val) := by
    obtain ⟨⟨⟨a|c,hx⟩,⟨b|q,hy⟩⟩,h⟩ := x <;> first | exact False.elim h | rfl
  have hi : Function.Injective f := by
    intro x y he
    have h := (recover x).symm.trans ((congrArg raw he).trans (recover y))
    exact Subtype.ext (Prod.ext (Subtype.ext (hv (congrArg Prod.fst h))) (Subtype.ext (hv (congrArg Prod.snd h))))
  simpa only [T,Nat.card_sum,Nat.card_sigma] using Nat.card_le_card_of_injective _ hi

/-- For a connected physical Fourier support with at most four coordinates per
row and two per column, the local multiplicity depends only on the total
number of pinned labels. The bounds are needed only on the pins. -/
theorem components_card_le (R : Finset (Fin m)) (C : Finset (Fin d)) (F : FourierIndex d m)
    (root : Vertex F) (hconn : ∀ x, Relation.ReflTransGen (Adj F) root x)
    (hrow : ∀ r ∈ R, Nat.card {c : Fin d // F r c≠0} ≤ 4)
    (hcol : ∀ c ∈ C, Nat.card {r : Fin m // F r c≠0} ≤ 2) :
    Nat.card (Components R C F) ≤ 1 + 4*R.card + 2*C.card := by
  have h := (TraceCut.component_card_le (Adj F) (adj_symm F) (cut R C F) root hconn).trans
    (Nat.add_le_add_left (boundaryPort_count R C F) 1)
  have hr := Finset.sum_le_sum (s:=Finset.univ) fun (r : R) _ => hrow r.val r.property
  have hc := Finset.sum_le_sum (s:=Finset.univ) fun (c : C) _ => hcol c.val c.property
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,Nat.nsmul_eq_mul] at hr hc
  change Nat.card (TraceCut.Component (Adj F) (adj_symm F) (cut R C F)) ≤ _
  omega

end EllipsoidFitting.Graph.HorizontalFourierSplit

end

/-! ## `pinned_labels` -/

section

/-! # Cost of prescribed labels in the squared mass of one horizontal graph

In the Parseval expansion, the second labeling contributes the exact
isomorphism count once the first labeling is fixed. Prescribing physical
row and circle labels in that first labeling pays a falling factorial in
each dimension. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open BipartiteShape

private abbrev Covers {a r m : ℕ} (s : Fin r ↪ Fin m) (p : Fin a ↪ Fin m) :=
  ∀ i, p i ∈ Set.range s

private def transport {r m : ℕ} (e : Equiv.Perm (Fin m)) :
    (Fin r ↪ Fin m) ≃ (Fin r ↪ Fin m) where
  toFun := fun s => s.trans e.toEmbedding
  invFun := fun s => s.trans e.symm.toEmbedding
  left_inv := by intro s; apply Function.Embedding.ext; intro x; exact e.symm_apply_apply _
  right_inv := by intro s; apply Function.Embedding.ext; intro x; exact e.apply_symm_apply _

private theorem same_pin_count {a r m : ℕ} (p q : Fin a ↪ Fin m) :
    (Finset.univ.filter (fun s : Fin r ↪ Fin m => Covers s p)).card =
      (Finset.univ.filter (fun s : Fin r ↪ Fin m => Covers s q)).card := by
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
  have heq (s : Fin r ↪ Fin m) : Covers s p ↔ Covers (transport e s) q := by
    constructor
    · intro h i
      obtain ⟨x,hx⟩ := h i
      exact ⟨x,(congrArg e hx).trans (he i)⟩
    · intro h i
      obtain ⟨x,hx⟩ := h i
      exact ⟨x,e.injective (hx.trans (he i).symm)⟩
  exact Finset.card_equiv (transport e) (fun s => by simp [heq])

private theorem count_pins_in_range {a r m : ℕ} (s : Fin r ↪ Fin m) :
    (Finset.univ.filter (fun p : Fin a ↪ Fin m => Covers s p)).card = r.descFactorial a := by
  let E := {p : Fin a ↪ Fin m // p ∈ Finset.univ.filter (Covers s)}
  let f : (Fin a ↪ Fin r) → E := fun u =>
    ⟨u.trans s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ⟨u i,rfl⟩⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      apply Function.Embedding.ext
      intro i
      exact s.injective (congrArg (fun z : E => z.val i) he)
    · intro z
      have h := (Finset.mem_filter.mp z.property).2
      let u : Fin a ↪ Fin r := {
        toFun := fun i => (h i).choose
        inj' := fun i j hij => z.val.injective (((h i).choose_spec).symm.trans
          ((congrArg s hij).trans (h j).choose_spec)) }
      exact ⟨u,Subtype.ext (Function.Embedding.ext (fun i => (h i).choose_spec))⟩
  have hc := (Fintype.card_congr (Equiv.ofBijective f hf)).symm
  simpa only [E,Fintype.card_coe,Fintype.card_embedding_eq,Fintype.card_fin] using hc

/-- This is an integer identity, including empty labeling spaces. -/
theorem pinned_embedding_count {a m : ℕ} (p : Fin a ↪ Fin m) (r : ℕ) :
    m.descFactorial a * (Finset.univ.filter (fun s : Fin r ↪ Fin m => Covers s p)).card =
      r.descFactorial a * m.descFactorial r := by
  calc
    _ = ∑ q : Fin a ↪ Fin m, (Finset.univ.filter (fun s : Fin r ↪ Fin m => Covers s q)).card := by
      simp_rw [←same_pin_count p]
      simp [Fintype.card_embedding_eq]
    _ = ∑ s : Fin r ↪ Fin m, (Finset.univ.filter (fun q : Fin a ↪ Fin m => Covers s q)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by simp [count_pins_in_range,Fintype.card_embedding_eq,Nat.mul_comm]

/-- Pinned source/chain labelings. Both families of pins are injective. -/
noncomputable def pinnedLabelings {a b d m : ℕ} (τ : BipartiteShape)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) : Finset (τ.Labeling d m) :=
  (Finset.univ.filter (fun s => Covers s P)) ×ˢ (Finset.univ.filter (fun t => Covers t Q))

theorem pinned_labeling_count {a b d m : ℕ} (τ : BipartiteShape) (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) :
    (m.descFactorial a*d.descFactorial b) * (pinnedLabelings τ P Q).card =
      (τ.squares.descFactorial a*τ.circles.descFactorial b)*Fintype.card (τ.Labeling d m) := by
  rw [pinnedLabelings,Finset.card_product,BipartiteShape.card_labeling]
  have hr := pinned_embedding_count P τ.squares
  have hc := pinned_embedding_count Q τ.circles
  calc
    _ = (m.descFactorial a * (Finset.univ.filter (fun s : Fin τ.squares ↪ Fin m => Covers s P)).card) *
        (d.descFactorial b * (Finset.univ.filter (fun t : Fin τ.circles ↪ Fin d => Covers t Q)).card) := by ac_rfl
    _ = _ := by rw [hr,hc]; ac_rfl

/-- Exact squared Fourier cross-term with the two families of prescribed labels.
The boundary entries are summed at the actual placed labels. -/
theorem pinned_fourier_pair {a b d m : ℕ} (τ σ : BipartiteShape)
    (hτ : ∀ x y, τ.index x y ≤ 2) (hσ : ∀ x y, σ.index x y ≤ 2)
    (hrτ : ∀ x, ∃ y, τ.index x y ≠ 0) (hcτ : ∀ y, ∃ x, τ.index x y ≠ 0)
    (hrσ : ∀ x, ∃ y, σ.index x y ≠ 0) (hcσ : ∀ y, ∃ x, σ.index x y ≠ 0)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) :
    (m.descFactorial a*d.descFactorial b : ℕ) *
      (∑ l ∈ pinnedLabelings τ P Q,
        σ.matrixFourier hσ (l.2 τ.left) (l.2 τ.right) (τ.placedIndex hτ l.1 l.2) *
          fourierWeight (τ.placedIndex hτ l.1 l.2)) =
      (τ.squares.descFactorial a*τ.circles.descFactorial b : ℕ) *
        ((Fintype.card (τ.Labeling d m):ℝ) * Fintype.card (Iso τ σ) * τ.hermiteNorm d) := by
  simp_rw [matrixFourier_coeff_of_labeling τ σ hτ hσ hrτ hcτ hrσ hcσ,fourierWeight_placedIndex]
  rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc,←Nat.cast_mul,pinned_labeling_count]
  push_cast
  ring

end EllipsoidFitting.Graph.HorizontalPins

end
