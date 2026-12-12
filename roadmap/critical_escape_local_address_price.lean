import roadmap.critical_escape_endpoint_placements
import roadmap.critical_boundary_neighbor_pin

/-! # Pin prices for bounded sets of local word addresses

A Fourier-table selector can force several named pins into a small part of a
word without specifying the order of those pins. Each such pin costs at most
the size of its allowed address set, while each other pin costs the word volume.
The row and column constraints may be used simultaneously. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open BipartiteShape Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open private regular_group_point from roadmap.critical_pinned_word_boundaries
open private regular from graph.polynomial.terminal_chain
open private bounded_word_energy from roadmap.critical_escape_anchor_price
open private Covers transport from graph.polynomial.horizontal.pinned_labels
open private placed_usesPins entryKernel from graph.polynomial.horizontal.fourier_contraction

/-- The named pins in `J` have local addresses in `A`. -/
def PinsAtAddresses {b d r : ℕ} (J : Finset (Fin b)) (A : Finset (Fin r))
    (p : Fin b ↪ Fin d) (s : Fin r ↪ Fin d) : Prop :=
  ∀ i ∈ J, ∃ x ∈ A, p i = s x

theorem restricted_pin_embedding_count {b d r : ℕ} (J : Finset (Fin b)) (A : Finset (Fin r))
    (p : Fin b ↪ Fin d) :
    d.descFactorial b * (Finset.univ.filter (fun s : Fin r ↪ Fin d =>
      Covers s p ∧ PinsAtAddresses J A p s)).card ≤
    (A.card^J.card*r^(b-J.card))*d.descFactorial r := by
  let fits (q : Fin b ↪ Fin d) (s : Fin r ↪ Fin d) := Covers s q ∧ PinsAtAddresses J A q s
  have hunif (q : Fin b ↪ Fin d) :
      (Finset.univ.filter (fits p)).card = (Finset.univ.filter (fits q)).card := by
    obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
    apply Finset.card_equiv (transport e)
    intro s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,fits]
    constructor
    · rintro ⟨h,hA⟩
      refine ⟨fun i => by obtain ⟨u,hu⟩ := h i; exact ⟨u,(congrArg e hu).trans (he i)⟩,?_⟩
      intro i hi
      obtain ⟨x,hx,hpx⟩ := hA i hi
      exact ⟨x,hx,(he i).symm.trans (congrArg e hpx)⟩
    · rintro ⟨h,hA⟩
      refine ⟨fun i => by obtain ⟨u,hu⟩ := h i; exact ⟨u,e.injective (hu.trans (he i).symm)⟩,?_⟩
      intro i hi
      obtain ⟨x,hx,hpx⟩ := hA i hi
      exact ⟨x,hx,e.injective ((he i).trans hpx)⟩
  have hcount (s : Fin r ↪ Fin d) :
      (Finset.univ.filter (fun q => fits q s)).card ≤ A.card^J.card*r^(b-J.card) := by
    let T := Finset.univ.filter (fun q => fits q s)
    let I := Finset.univ \ J
    let addr (q : T) (i : Fin b) := ((Finset.mem_filter.mp q.property).2.1 i).choose
    have haddr (q : T) (i : Fin b) : s (addr q i)=q.val i := ((Finset.mem_filter.mp q.property).2.1 i).choose_spec
    have hmem (q : T) (i : J) : addr q i.val ∈ A := by
      obtain ⟨x,hx,he⟩ := (Finset.mem_filter.mp q.property).2.2 i.val i.property
      rwa [s.injective ((haddr q i.val).trans he)]
    let key (q : T) : (J → A) × (I → Fin r) :=
      ⟨fun i => ⟨addr q i.val,hmem q i⟩,fun i => addr q i.val⟩
    have hinj : Function.Injective key := by
      intro p q he
      apply Subtype.ext
      apply Function.Embedding.ext
      intro i
      apply (haddr p i).symm.trans
      apply (congrArg s _).trans (haddr q i)
      by_cases hi : i ∈ J
      · exact congrArg Subtype.val (congrFun (congrArg Prod.fst he) ⟨i,hi⟩)
      · exact congrFun (congrArg Prod.snd he) ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
    simpa only [T,I,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Finset.card_sdiff_of_subset (Finset.subset_univ J),Finset.card_univ] using Fintype.card_le_of_injective key hinj
  change d.descFactorial b*(Finset.univ.filter (fits p)).card ≤ _
  calc
    _ = ∑ q : Fin b ↪ Fin d,(Finset.univ.filter (fits q)).card := by
      simp_rw [←hunif]
      simp [Fintype.card_embedding_eq]
    _ = ∑ s : Fin r ↪ Fin d,(Finset.univ.filter (fun q => fits q s)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _s : Fin r ↪ Fin d,A.card^J.card*r^(b-J.card) := Finset.sum_le_sum fun s _ => hcount s
    _ = _ := by simp [Fintype.card_embedding_eq,Nat.mul_comm]

/-- A selected labeling can price its named rows and columns independently. -/
theorem local_address_labeling_count {d m a b : ℕ} (τ : BipartiteShape)
    (ht : ∀ i j,τ.index i j ≤ 2) (hr : ∀ i,∃ j,τ.index i j ≠ 0)
    (hc : ∀ j,∃ i,τ.index i j ≠ 0) (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (J : Finset (Fin a)) (L : Finset (Fin b)) (A : Finset (Fin τ.squares)) (B : Finset (Fin τ.circles))
    (T : FourierIndex d m → Prop) (hfit : ∀ w : τ.Labeling d m, T (τ.placedIndex ht w.1 w.2) →
      PinsAtAddresses J A P w.1 ∧ PinsAtAddresses L B Q w.2) :
    (m.descFactorial a*d.descFactorial b)*(Finset.univ.filter (fun w : τ.Labeling d m =>
      let F := τ.placedIndex ht w.1 w.2; UsesPins P Q F ∧ T F)).card ≤
      (A.card^J.card * B.card^L.card * (τ.squares^(a-J.card)*τ.circles^(b-L.card))) *
        Fintype.card (τ.Labeling d m) := by
  let R := Finset.univ.filter (fun s : Fin τ.squares ↪ Fin m => Covers s P ∧ PinsAtAddresses J A P s)
  let C := Finset.univ.filter (fun s : Fin τ.circles ↪ Fin d => Covers s Q ∧ PinsAtAddresses L B Q s)
  have hsub : Finset.univ.filter (fun w : τ.Labeling d m =>
      let F := τ.placedIndex ht w.1 w.2; UsesPins P Q F ∧ T F) ⊆ R ×ˢ C := by
    intro w hw
    obtain ⟨hp,hT⟩ := (Finset.mem_filter.mp hw).2
    have hpin := (placed_usesPins P Q τ ht hr hc w).mp hp
    simp only [pinnedLabelings,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and] at hpin
    obtain ⟨hP,hQ⟩ := hpin
    obtain ⟨hJ,hL⟩ := hfit w hT
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP,hJ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ,hL⟩⟩
  apply (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans
  rw [Finset.card_product,BipartiteShape.card_labeling]
  have h := Nat.mul_le_mul (restricted_pin_embedding_count J A P) (restricted_pin_embedding_count L B Q)
  dsimp only [R,C]
  convert h using 1 <;> ring

/-- A uniform word-labeling count transfers to the whole Fourier square sum. -/
theorem selected_word_volume_square {d m j a b V : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 0 < j) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support,Cactus.Proper t) (hv : orderedMass γ f ≤ 1) (v : (Fin j → f.support) → ℝ)
    (hv0 : ∀ w,0 ≤ v w) (hdom : ∀ w,(v w)^2 ≤ (∏ i,f (w i).val)^2)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (T : FourierIndex d m → Prop) [DecidablePred T]
    (hcount : ∀ w : Fin j → f.support,v w ≠ 0 →
      (m.descFactorial a*d.descFactorial b)*(Finset.univ.filter (fun s : (wordShape w).Labeling d m =>
        T ((wordShape w).placedIndex (TerminalChain.word_fourier_geometry hj w).1 s.1 s.2))).card ≤
        V*Fintype.card ((wordShape w).Labeling d m)) :
    8^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter T,
      (groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1) v F)^2) ≤
      8^(1+4*a+2*b)*(4*(d:ℝ))*(V:ℝ)/((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  let τ := fun w : Fin j → f.support => FramedShape.chain (List.ofFn (fun t => Cactus.encode (w t).val))
  have geom (w : Fin j → f.support) := TerminalChain.word_fourier_geometry hj w
  let h := fun w => (geom w).1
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
  have ha := selected_entry_energy_le (D:=D) (V:=V) hd T wordShape h (fun w => (geom w).2.1)
    (fun w => (geom w).2.2.1) v hv0 hcount
  have hb := bounded_word_energy hd hγ hcal hj f hf hv v hdom
  have hdD : 0 < (D:ℝ) := by
    have hr := Fintype.card_le_of_embedding P
    have hc := Fintype.card_le_of_embedding Q
    simp only [Fintype.card_fin] at hr hc
    exact_mod_cast Nat.mul_pos (Nat.descFactorial_pos.mpr hr) (Nat.descFactorial_pos.mpr hc)
  have hsum : (D:ℝ)*(∑ F ∈ A,(K F)^2) ≤ 4*d*(V:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hk hdD.le).trans
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg V)))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    ring
  rw [←Nat.cast_mul]
  apply (le_div_iff₀ hdD).mpr
  calc
    _ = 8^(1+4*a+2*b)*((D:ℝ)*∑ F ∈ A,(K F)^2) := by dsimp only [D,A,K,h]; ring
    _ ≤ 8^(1+4*a+2*b)*(4*d*(V:ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

private def touches {b d r : ℕ} (A : Finset (Fin r)) (p : Fin b ↪ Fin d) (s : Fin r ↪ Fin d) :=
  ∃ i x, x ∈ A ∧ p i = s x

private theorem touched_embedding_count {b d r : ℕ} (A : Finset (Fin r)) (p : Fin b ↪ Fin d) :
    d.descFactorial b * (Finset.univ.filter (fun s : Fin r ↪ Fin d =>
      Covers s p ∧ touches A p s)).card ≤ b*A.card*r^(b-1)*d.descFactorial r := by
  let U (i : Fin b) := Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧ PinsAtAddresses {i} A p s)
  have hs : Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧ touches A p s) ⊆ Finset.univ.biUnion U := by
    intro s h
    obtain ⟨hc,i,x,hx,he⟩ := (Finset.mem_filter.mp h).2
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,?_⟩⟩
    intro k hk
    exact ⟨x,hx,(Finset.mem_singleton.mp hk) ▸ he⟩
  have h := Nat.mul_le_mul_left (d.descFactorial b) ((Finset.card_le_card hs).trans Finset.card_biUnion_le)
  rw [Finset.mul_sum] at h
  apply h.trans
  calc
    _ ≤ ∑ _i : Fin b,A.card*r^(b-1)*d.descFactorial r := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [U,Finset.card_singleton,pow_one] using restricted_pin_embedding_count ({i} : Finset (Fin b)) A p
    _ = _ := by simp; ring

private def occupied {β : Type*} [Fintype β] (w : β → ℕ) := Finset.univ.filter (fun x => 0 < w x)

private theorem occupied_card {β : Type*} [Fintype β] (w : β → ℕ) : (occupied w).card ≤ ∑ x,w x := by
  classical
  unfold occupied
  rw [Finset.card_filter]
  exact Finset.sum_le_sum fun x _ => by split <;> omega

private def boundaryRows (τ : BipartiteShape) : Finset (Fin τ.squares) :=
  occupied (fun i => τ.index i τ.left) ∪ occupied (fun i => τ.index i τ.right)

private def boundaryNeighbors (τ : BipartiteShape) : Finset (Fin τ.circles) :=
  (boundaryRows τ).biUnion (fun i => occupied (τ.index i))

open private regular_column_total from roadmap.critical_boundary_columns

private theorem boundary_address_cards (τ : FramedShape) (hτ : τ.RegularColumns) (hf : τ.DegreeFourRows) :
    (boundaryRows τ.toShape).card ≤ 2 ∧ (boundaryNeighbors τ.toShape).card ≤ 8 := by
  have hL := regular_column_total τ hτ τ.toShape.left
  have hR := regular_column_total τ hτ τ.toShape.right
  rw [ite_eq_left (show τ.toShape.left.val<2 from by change 0<2; decide)] at hL
  rw [ite_eq_left (show τ.toShape.right.val<2 from by change 1<2; decide)] at hR
  have hr : (boundaryRows τ.toShape).card ≤ 2 :=
    (Finset.card_union_le ..).trans ((Nat.add_le_add (occupied_card _) (occupied_card _)).trans_eq (by rw [hL,hR]))
  refine ⟨hr,(Finset.card_biUnion_le).trans ?_⟩
  have hsum := Finset.sum_le_sum (s:=boundaryRows τ.toShape) (f:=fun i => (occupied (τ.toShape.index i)).card)
    (g:=fun _ => 4) (fun i _ => (occupied_card _).trans_eq (hf i i.isLt))
  exact hsum.trans (by simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_right 4 hr)

private theorem placed_boundary_touches {d m a b : ℕ} (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ i j,τ.toShape.index i j ≤ 2) (w : τ.toShape.Labeling d m) (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (h : HasBoundaryNeighborPin P Q (τ.toShape.placedIndex ht w.1 w.2)) :
    touches (boundaryRows τ.toShape) P w.1 ∨ touches (boundaryNeighbors τ.toShape) Q w.2 := by
  obtain ⟨e,r,he,hre,hpin⟩ := h
  have hr : r ∈ Set.range w.1 := by
    by_contra hn
    rw [τ.toShape.placedIndex_eq_zero_of_not_mem_squareRange ht w.1 w.2 hn e] at hre
    exact (Nat.lt_irrefl 0 hre)
  obtain ⟨i,rfl⟩ := hr
  have hi : i ∈ boundaryRows τ.toShape := by
    rcases (placed_exterior_iff τ hτ ht w e).mp he with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [placedIndex_apply] using hre⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [placedIndex_apply] using hre⟩)
  rcases hpin with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact Or.inl ⟨k,i,hi,hk⟩
  · have hc : Q k ∈ Set.range w.2 := by
      by_contra hn
      rw [τ.toShape.placedIndex_eq_zero_of_not_mem_circleRange ht w.1 w.2 (w.1 i) hn] at hk
      exact Nat.lt_irrefl 0 hk
    obtain ⟨x,hx⟩ := hc
    rw [←hx,placedIndex_apply] at hk
    exact Or.inr ⟨k,x,Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩,hx.symm⟩

/-- An arbitrary prescribed pin at distance at most two from an exterior
column removes one full power of the active word volume in the square price. -/
theorem boundary_neighbor_word_volume_square {d m j a b N : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 0 < j) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support,Cactus.Proper t) (hv : orderedMass γ f ≤ 1) (v : (Fin j → f.support) → ℝ)
    (hv0 : ∀ w,0 ≤ v w) (hdom : ∀ w,(v w)^2 ≤ (∏ i,f (w i).val)^2)
    (hvol : ∀ w, v w ≠ 0 → 2*(∑ i,(w i).val.cost)+1 ≤ N)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) :
    8^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter (fun F => UsesPins P Q F ∧ HasBoundaryNeighborPin P Q F),
      (groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1) v F)^2) ≤
      8^(1+4*a+2*b)*(4*(d:ℝ))*(2*a+8*b)*(N:ℝ)^(a+b-1)/((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  refine le_trans (selected_word_volume_square (V:=(2*a+8*b)*N^(a+b-1)) hd hγ hcal hj f hf hv v hv0 hdom P Q
    (fun F => UsesPins P Q F ∧ HasBoundaryNeighborPin P Q F) ?_) (le_of_eq ?_)
  · intro w hw
    let τ := FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val))
    have hτ : τ.RegularColumns := regular hj w
    have hd4 : τ.DegreeFourRows := by
      apply FramedShape.chain_degreeFourRows
      intro σ hσ
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hσ
      exact Cactus.encode_degreeFourRows _
    obtain ⟨hcR,hcC⟩ := boundary_address_cards τ hτ hd4
    have geom := TerminalChain.word_fourier_geometry hj w
    let G := τ.toShape
    let H := geom.1
    let R := boundaryRows G
    let C := boundaryNeighbors G
    let RA := Finset.univ.filter (fun s : Fin G.squares ↪ Fin m => Covers s P)
    let CA := Finset.univ.filter (fun s : Fin G.circles ↪ Fin d => Covers s Q)
    let RB := Finset.univ.filter (fun s : Fin G.squares ↪ Fin m => Covers s P ∧ touches R P s)
    let CB := Finset.univ.filter (fun s : Fin G.circles ↪ Fin d => Covers s Q ∧ touches C Q s)
    have hs : Finset.univ.filter (fun l : G.Labeling d m => UsesPins P Q (G.placedIndex H l.1 l.2) ∧
        HasBoundaryNeighborPin P Q (G.placedIndex H l.1 l.2)) ⊆ (RB ×ˢ CA) ∪ (RA ×ˢ CB) := by
      intro l hl
      obtain ⟨hp,hn⟩ := (Finset.mem_filter.mp hl).2
      have hpc := (placed_usesPins P Q G H geom.2.1 geom.2.2.1 l).mp hp
      simp only [pinnedLabelings,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and] at hpc
      rcases placed_boundary_touches τ hτ H l P Q hn with h | h
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpc.1,h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpc.2⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpc.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpc.2,h⟩⟩)
    have hrN : G.squares ≤ N := geom.2.2.2.1.trans_le (by have := hvol w hw; omega)
    have hcN : G.circles ≤ N := geom.2.2.2.2.trans_le (hvol w hw)
    have hrow := Nat.mul_le_mul (touched_embedding_count R P) (pinned_embedding_count Q G.circles).le
    have hcol := Nat.mul_le_mul (pinned_embedding_count P G.squares).le (touched_embedding_count C Q)
    have pr : a*R.card*G.squares^(a-1)*G.circles.descFactorial b ≤ (2*a)*N^(a+b-1) := by
      by_cases ha : a=0
      · simp [ha]
      rw [show a+b-1=(a-1)+b by omega,pow_add,Nat.mul_comm 2 a,←Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left a hcR) (Nat.pow_le_pow_left hrN _))
        ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left hcN _))
    have pc : G.squares.descFactorial a*(b*C.card*G.circles^(b-1)) ≤ (8*b)*N^(a+b-1) := by
      by_cases hb : b=0
      · simp [hb]
      rw [show a+b-1=a+(b-1) by omega,pow_add,Nat.mul_comm 8 b]
      calc
        _ ≤ N^a*(b*8*N^(b-1)) := Nat.mul_le_mul ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left hrN _))
          (Nat.mul_le_mul (Nat.mul_le_mul_left b hcC) (Nat.pow_le_pow_left hcN _))
        _ = _ := by ring
    have count := Nat.mul_le_mul_left (m.descFactorial a*d.descFactorial b)
      ((Finset.card_le_card hs).trans (Finset.card_union_le ..))
    rw [Finset.card_product,Finset.card_product] at count
    apply count.trans
    change _ ≤ (2*a+8*b)*N^(a+b-1)*Fintype.card (G.Labeling d m)
    rw [BipartiteShape.card_labeling]
    let L := m.descFactorial G.squares*d.descFactorial G.circles
    calc
      _ = (m.descFactorial a*RB.card)*(d.descFactorial b*CA.card) +
        (m.descFactorial a*RA.card)*(d.descFactorial b*CB.card) := by ring
      _ ≤ _ := Nat.add_le_add hrow hcol
      _ = (a*R.card*G.squares^(a-1)*G.circles.descFactorial b + G.squares.descFactorial a*(b*C.card*G.circles^(b-1)))*L := by dsimp [L]; ring
      _ ≤ ((2*a)*N^(a+b-1)+(8*b)*N^(a+b-1))*L := Nat.mul_le_mul_right _ (Nat.add_le_add pr pc)
      _ = _ := by dsimp [L]; ring
  · push_cast
    ring

end EllipsoidFitting.Graph.HorizontalPins
