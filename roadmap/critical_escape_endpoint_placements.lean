import roadmap.critical_escape_anchor_price

/-! # Counting placements with two prescribed exterior columns

Fixing the local addresses of a subset of the prescribed columns leaves
one arbitrary word address per remaining pin. Two distinct pins which are
both exterior have just two possible orders. -/

open MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open BipartiteShape Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open private regular_group_point from roadmap.critical_pinned_word_boundaries
open private regular from graph.polynomial.terminal_chain
open private bounded_word_energy from roadmap.critical_escape_anchor_price
open private Covers transport from graph.polynomial.horizontal.pinned_labels
open private placed_usesPins entryKernel from graph.polynomial.horizontal.fourier_contraction

private def MatchesAddresses {b d r : ℕ} (J : Finset (Fin b)) (x : J → Fin r)
    (p : Fin b ↪ Fin d) (s : Fin r ↪ Fin d) : Prop :=
  Covers s p ∧ ∀ j : J, p j.val = s (x j)

private theorem matches_transport {b r d : ℕ} (J : Finset (Fin b)) (x : J → Fin r)
    (p q : Fin b ↪ Fin d) :
    (Finset.univ.filter (MatchesAddresses J x p)).card = (Finset.univ.filter (MatchesAddresses J x q)).card := by
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
  apply Finset.card_equiv (transport e)
  intro s
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨fun i => by obtain ⟨u,hu⟩ := h i; exact ⟨u,(congrArg e hu).trans (he i)⟩,
      fun j => (he j.val).symm.trans (congrArg e (hx j))⟩
  · rintro ⟨h,hx⟩
    exact ⟨fun i => by obtain ⟨u,hu⟩ := h i; exact ⟨u,e.injective (hu.trans (he i).symm)⟩,
      fun j => e.injective ((he j.val).trans (hx j))⟩

private theorem matches_choices {b r d : ℕ} (J : Finset (Fin b)) (x : J → Fin r) (s : Fin r ↪ Fin d) :
    (Finset.univ.filter (fun p => MatchesAddresses J x p s)).card ≤ r^(b-J.card) := by
  let T := Finset.univ.filter (fun p => MatchesAddresses J x p s)
  let I := Finset.univ \ J
  let addr (p : T) (j : Fin b) := ((Finset.mem_filter.mp p.property).2.1 j).choose
  have haddr (p : T) (j : Fin b) : s (addr p j) = p.val j := ((Finset.mem_filter.mp p.property).2.1 j).choose_spec
  let key (p : T) (j : I) := addr p j.val
  have hinj : Function.Injective key := by
    intro p q h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    by_cases hj : j ∈ J
    · exact ((Finset.mem_filter.mp p.property).2.2 ⟨j,hj⟩).trans ((Finset.mem_filter.mp q.property).2.2 ⟨j,hj⟩).symm
    · have he := congrFun h ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩
      exact (haddr p j).symm.trans ((congrArg s he).trans (haddr q j))
  simpa only [T,I,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Finset.card_sdiff_of_subset (Finset.subset_univ J),
    Finset.card_univ] using Fintype.card_le_of_injective key hinj

private theorem address_embedding_count {b d r : ℕ} (J : Finset (Fin b)) (x : J → Fin r) (p : Fin b ↪ Fin d) :
    d.descFactorial b * (Finset.univ.filter (MatchesAddresses J x p)).card ≤
    r^(b-J.card) * d.descFactorial r := by
  calc
    _ = ∑ q : Fin b ↪ Fin d, (Finset.univ.filter (MatchesAddresses J x q)).card := by
      simp_rw [← matches_transport J x p]
      simp [Fintype.card_embedding_eq]
    _ = ∑ s : Fin r ↪ Fin d, (Finset.univ.filter (fun q => MatchesAddresses J x q s)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _s : Fin r ↪ Fin d, r^(b-J.card) := Finset.sum_le_sum fun s _ => matches_choices J x s
    _ = _ := by simp [Fintype.card_embedding_eq,Nat.mul_comm]

private theorem ordered_count {b d r : ℕ} (p : Fin b ↪ Fin d) {k l : Fin b} (hkl : k ≠ l) (x y : Fin r) :
    d.descFactorial b * (Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧ p k = s x ∧ p l = s y)).card ≤
    r^(b-2)*d.descFactorial r := by
  let J : Finset (Fin b) := {k,l}
  let a (j : J) := if j.val=k then x else y
  have he : Finset.univ.filter (MatchesAddresses J a p) =
      Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧ p k = s x ∧ p l = s y) := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,MatchesAddresses,and_congr_right_iff]
    intro _
    constructor
    · intro h
      exact ⟨by simpa [a] using h ⟨k,by simp [J]⟩,by simpa [a,hkl.symm] using h ⟨l,by simp [J]⟩⟩
    · rintro ⟨hk,hl⟩ ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with h | h
      · subst j; simpa [a] using hk
      · have h' : j=l := Finset.mem_singleton.mp h
        subst j; simpa [a,hkl.symm] using hl
  have h := address_embedding_count J a p
  rw [he] at h
  simpa [J,hkl] using h

/-- Two named distinct pins with exterior labels cost two orderings and leave
only `b-2` arbitrary local column addresses. -/
theorem two_exterior_embedding_count {b d r : ℕ} (p : Fin b ↪ Fin d) {k l : Fin b} (hkl : k ≠ l) (x y : Fin r) :
    d.descFactorial b * (Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧
      (p k = s x ∨ p k = s y) ∧ (p l = s x ∨ p l = s y))).card ≤ 2*r^(b-2)*d.descFactorial r := by
  let A (u v : Fin r) := Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧ p k=s u ∧ p l=s v)
  have hs : Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧
      (p k = s x ∨ p k = s y) ∧ (p l = s x ∨ p l = s y)) ⊆ A x y ∪ A y x := by
    intro s h
    obtain ⟨hc,hk,hl⟩ := (Finset.mem_filter.mp h).2
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · exact (hkl (p.injective (hk.trans hl.symm))).elim
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hk,hl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hk,hl⟩)
    · exact (hkl (p.injective (hk.trans hl.symm))).elim
  have h := Nat.mul_le_mul_left (d.descFactorial b) ((Finset.card_le_card hs).trans (Finset.card_union_le ..))
  rw [Nat.mul_add] at h
  exact h.trans ((Nat.add_le_add (ordered_count p hkl x y) (ordered_count p hkl y x)).trans_eq (by ring))

/-- For the actual Fourier tables, requiring two prescribed unit columns
removes two placement powers in the labeling count of a regular word. -/
theorem two_exterior_labeling_count {a b d m : ℕ} (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ i j, τ.toShape.index i j ≤ 2) (hr : ∀ i, ∃ j, τ.toShape.index i j ≠ 0)
    (hc : ∀ j, ∃ i, τ.toShape.index i j ≠ 0) (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    {k l : Fin b} (hkl : k ≠ l) :
    (m.descFactorial a*d.descFactorial b)*(Finset.univ.filter (fun w : τ.toShape.Labeling d m =>
      let F := τ.toShape.placedIndex ht w.1 w.2
      UsesPins P Q F ∧ isExteriorColumn F (Q k) ∧ isExteriorColumn F (Q l))).card ≤
    (τ.toShape.squares.descFactorial a*(2*τ.toShape.circles^(b-2)))*Fintype.card (τ.toShape.Labeling d m) := by
  let A := Finset.univ.filter (fun w : Fin τ.toShape.squares ↪ Fin m => Covers w P)
  let B := Finset.univ.filter (fun s : Fin τ.toShape.circles ↪ Fin d => Covers s Q ∧
    (Q k=s τ.toShape.left ∨ Q k=s τ.toShape.right) ∧ (Q l=s τ.toShape.left ∨ Q l=s τ.toShape.right))
  have he : Finset.univ.filter (fun w : τ.toShape.Labeling d m =>
      let F := τ.toShape.placedIndex ht w.1 w.2
      UsesPins P Q F ∧ isExteriorColumn F (Q k) ∧ isExteriorColumn F (Q l)) = A ×ˢ B := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,placed_usesPins P Q τ.toShape ht hr hc,
      placed_exterior_iff τ hτ ht,A,B,pinnedLabelings,Finset.mem_product,and_assoc]
  rw [he,Finset.card_product,BipartiteShape.card_labeling]
  have h := Nat.mul_le_mul (pinned_embedding_count P τ.toShape.squares).le
    (two_exterior_embedding_count Q hkl τ.toShape.left τ.toShape.right)
  convert h using 1 <;> ring

/-- Two distinct prescribed exterior columns save two powers of the active
word volume in the squared group-kernel estimate, uniformly in the word length. -/
theorem two_exterior_word_volume_square {d m j a b N : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 0 < j) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hv : orderedMass γ f ≤ 1) (v : (Fin j → f.support) → ℝ)
    (hv0 : ∀ w, 0 ≤ v w) (hdom : ∀ w, (v w)^2 ≤ (∏ i,f (w i).val)^2)
    (hvol : ∀ w, v w ≠ 0 → 2*(∑ i,(w i).val.cost)+1 ≤ N)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) {k l : Fin b} (hkl : k ≠ l) :
    8^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter (fun F => UsesPins P Q F ∧
      isExteriorColumn F (Q k) ∧ isExteriorColumn F (Q l)),
      (groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1) v F)^2) ≤
      8^(1+4*a+2*b)*(8*(d:ℝ))*(N:ℝ)^(a+b-2)/((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  let τ := fun w : Fin j → f.support => FramedShape.chain (List.ofFn (fun t => Cactus.encode (w t).val))
  have geom (w : Fin j → f.support) := TerminalChain.word_fourier_geometry hj w
  let h := fun w => (geom w).1
  let T := fun F : FourierIndex d m => UsesPins P Q F ∧ isExteriorColumn F (Q k) ∧ isExteriorColumn F (Q l)
  let A := Finset.univ.filter T
  let K := groupKernel wordShape h v (d:=d) (m:=m)
  let L := entryKernel wordShape h v (d:=d) (m:=m)
  have hk : (∑ F ∈ A,(K F)^2) ≤ 2*∑ i, ∑ t, ∑ F ∈ A, (L F i t)^2*fourierWeight F := by
    apply (Finset.sum_le_sum (s:=A) (fun F _ => regular_group_point τ (regular hj) h v F)).trans_eq
    rw [←Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    rfl
  let D := m.descFactorial a*d.descFactorial b
  let V := 2*N^(a+b-2)
  have ha := selected_entry_energy_le (D:=D) (V:=V) hd T wordShape h (fun w => (geom w).2.1)
    (fun w => (geom w).2.2.1) v hv0
  have hcount (w : Fin j → f.support) (hw : v w ≠ 0) :
      D*(Finset.univ.filter (fun s : (wordShape w).Labeling d m =>
        T ((wordShape w).placedIndex (h w) s.1 s.2))).card ≤ V*Fintype.card ((wordShape w).Labeling d m) := by
    apply (two_exterior_labeling_count (τ w) (regular hj w) (h w) (geom w).2.1 (geom w).2.2.1 P Q hkl).trans
      (Nat.mul_le_mul_right _ ?_)
    have htwo : 2 ≤ b := by
      have := Finset.card_le_card (Finset.subset_univ ({k,l} : Finset (Fin b)))
      simpa [hkl] using this
    obtain ⟨hr,hc⟩ := (geom w).2.2.2
    have hcap := hvol w hw
    have hrN : (τ w).toShape.squares ≤ N := hr.trans_le (by omega)
    have hcN : (τ w).toShape.circles ≤ N := hc.trans_le hcap
    apply (Nat.mul_le_mul ((Nat.descFactorial_le_pow _ a).trans (Nat.pow_le_pow_left hrN a))
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hcN (b-2)))).trans_eq
    dsimp only [V]
    rw [show a+b-2=a+(b-2) by omega,pow_add]
    ring
  have hb := bounded_word_energy hd hγ hcal hj f hf hv v hdom
  have hdD : 0 < (D:ℝ) := by
    have hr := Fintype.card_le_of_embedding P
    have hc := Fintype.card_le_of_embedding Q
    simp only [Fintype.card_fin] at hr hc
    exact_mod_cast Nat.mul_pos (Nat.descFactorial_pos.mpr hr) (Nat.descFactorial_pos.mpr hc)
  have hsum : (D:ℝ)*(∑ F ∈ A,(K F)^2) ≤ 8*d*(N:ℝ)^(a+b-2) := by
    apply (mul_le_mul_of_nonneg_left hk hdD.le).trans
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left ((ha hcount).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg V)))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    simp only [V,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    ring
  rw [←Nat.cast_mul]
  apply (le_div_iff₀ hdD).mpr
  calc
    _ = 8^(1+4*a+2*b)*((D:ℝ)*∑ F ∈ A,(K F)^2) := by dsimp only [D,A,T,K,h]; ring
    _ ≤ 8^(1+4*a+2*b)*(8*d*(N:ℝ)^(a+b-2)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end EllipsoidFitting.Graph.HorizontalPins
