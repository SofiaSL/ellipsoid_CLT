import roadmap.critical_signed_profile

/-! # Word energy with a prescribed exterior column

The two physical columns of total Hermite degree one are the exterior
endpoints of every matching labeled word. Requiring a prescribed pin to
hit one of them costs at most two local choices, while the other column
pins can occupy arbitrary word positions. -/

open MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open BipartiteShape Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance
open private Covers transport from graph.polynomial.horizontal.pinned_labels
open private sum_matrixFourier placed_usesPins entryKernel from graph.polynomial.horizontal.fourier_contraction
open private regular_group_point from roadmap.critical_pinned_word_boundaries
open private regular from graph.polynomial.terminal_chain

/-- An exterior column is identified from the physical Fourier table by
total degree one. -/
def isExteriorColumn {d m : ℕ} (F : FourierIndex d m) (s : Fin d) : Prop :=
  (∑ r, (F r s).val) = 1

/-- The complete word Fourier kernel with the prescribed physical pin
required to be an exterior endpoint. -/
noncomputable def exteriorPinnedKernel {d m j : ℕ} (hj : 0 < j) (f : DerivationTree →₀ ℝ)
    (v : (Fin j → f.support) → ℝ) (s : Fin d) (F : FourierIndex d m) : ℝ :=
  if isExteriorColumn F s then
    |groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1) v F| else 0

private theorem same_endpoint_count {b r d : ℕ} (k : Fin b) (x : Fin r) (p q : Fin b ↪ Fin d) :
    (Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧ p k = s x)).card =
    (Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s q ∧ q k = s x)).card := by
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
  apply Finset.card_equiv (transport e)
  intro s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h,hk⟩
    exact ⟨fun i => by obtain ⟨u,hu⟩ := h i; exact ⟨u,(congrArg e hu).trans (he i)⟩,
      (he k).symm.trans (congrArg e hk)⟩
  · rintro ⟨h,hk⟩
    exact ⟨fun i => by obtain ⟨u,hu⟩ := h i; exact ⟨u,e.injective (hu.trans (he i).symm)⟩,
      e.injective ((he k).trans hk)⟩

private theorem endpoint_choices {b r d : ℕ} (k : Fin b) (x : Fin r) (s : Fin r ↪ Fin d) :
    (Finset.univ.filter (fun p : Fin b ↪ Fin d => Covers s p ∧ p k = s x)).card ≤ r^(b-1) := by
  let T := Finset.univ.filter (fun p : Fin b ↪ Fin d => Covers s p ∧ p k = s x)
  let I := Finset.univ.erase k
  let addr (p : T) (j : Fin b) := ((Finset.mem_filter.mp p.property).2.1 j).choose
  have haddr (p : T) (j : Fin b) : s (addr p j) = p.val j := ((Finset.mem_filter.mp p.property).2.1 j).choose_spec
  let key (p : T) (j : I) := addr p j.val
  have hinj : Function.Injective key := by
    intro p q h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    by_cases hj : j = k
    · subst j; exact (Finset.mem_filter.mp p.property).2.2.trans (Finset.mem_filter.mp q.property).2.2.symm
    · have he := congrFun h ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
      exact (haddr p j).symm.trans ((congrArg s he).trans (haddr q j))
  simpa only [T,I,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ] using Fintype.card_le_of_injective key hinj

private theorem endpoint_embedding_count {b d r : ℕ} (p : Fin b ↪ Fin d) (k : Fin b) (x : Fin r) :
    d.descFactorial b * (Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧ p k = s x)).card ≤
    r^(b-1) * d.descFactorial r := by
  calc
    _ = ∑ q : Fin b ↪ Fin d, (Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s q ∧ q k = s x)).card := by
      simp_rw [← same_endpoint_count k x p]
      simp [Fintype.card_embedding_eq]
    _ = ∑ s : Fin r ↪ Fin d, (Finset.univ.filter (fun q : Fin b ↪ Fin d => Covers s q ∧ q k = s x)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _s : Fin r ↪ Fin d, r^(b-1) := Finset.sum_le_sum fun s _ => endpoint_choices k x s
    _ = _ := by simp [Fintype.card_embedding_eq, Nat.mul_comm]

private theorem exterior_embedding_count {b d r : ℕ} (p : Fin b ↪ Fin d) (k : Fin b) (x y : Fin r) :
    d.descFactorial b * (Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧ (p k = s x ∨ p k = s y))).card ≤
    2*r^(b-1) * d.descFactorial r := by
  let A (z : Fin r) := Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧ p k = s z)
  have he : Finset.univ.filter (fun s : Fin r ↪ Fin d => Covers s p ∧ (p k = s x ∨ p k = s y)) = A x ∪ A y := by
    ext s; simp [A, and_or_left]
  rw [he]
  have hle := Nat.mul_le_mul_left (d.descFactorial b) (Finset.card_union_le (A x) (A y))
  rw [Nat.mul_add] at hle
  exact hle.trans ((Nat.add_le_add (endpoint_embedding_count p k x) (endpoint_embedding_count p k y)).trans_eq (by ring))

private noncomputable def endpointLabelings {a b d m : ℕ} (τ : BipartiteShape)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (k : Fin b) : Finset (τ.Labeling d m) :=
  (Finset.univ.filter (fun s => Covers s P)) ×ˢ
    (Finset.univ.filter (fun t => Covers t Q ∧ (Q k=t τ.left ∨ Q k=t τ.right)))

private theorem endpoint_labeling_count {a b d m : ℕ} (τ : BipartiteShape)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (k : Fin b) :
    (m.descFactorial a*d.descFactorial b)*(endpointLabelings τ P Q k).card ≤
    (τ.squares.descFactorial a*(2*τ.circles^(b-1)))*Fintype.card (τ.Labeling d m) := by
  rw [endpointLabelings, Finset.card_product, BipartiteShape.card_labeling]
  have h := Nat.mul_le_mul (pinned_embedding_count P τ.squares).le (exterior_embedding_count Q k τ.left τ.right)
  convert h using 1 <;> ring

/-- The table predicate tests the two exterior labels of this very labeling. -/
theorem placed_exterior_iff {d m : ℕ} (τ : FramedShape) (hτ : τ.RegularColumns)
    (h : ∀ x y, τ.toShape.index x y ≤ 2) (l : τ.toShape.Labeling d m) (s : Fin d) :
    isExteriorColumn (τ.toShape.placedIndex h l.1 l.2) s ↔ s=l.2 τ.toShape.left ∨ s=l.2 τ.toShape.right := by
  apply EllipsoidFitting.Roadmap.ChainEnergy.matrixFourier_unit_columns τ hτ h
  rw [matrixFourier_coeff]
  apply Nat.cast_ne_zero.mpr
  apply Finset.card_ne_zero.mpr
  exact ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl,rfl⟩⟩

private noncomputable def pinnedExteriorTables {a b d m : ℕ} (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (k : Fin b) :=
  Finset.univ.filter (fun F : FourierIndex d m => UsesPins P Q F ∧ isExteriorColumn F (Q k))

/-- A bound on the number of labelings selected by a table predicate transfers
to its Fourier covariance with any second shape. -/
theorem selected_fourier_cross {d m D V : ℕ} (T : FourierIndex d m → Prop) [DecidablePred T]
    (τ σ : BipartiteShape) (hτ : ∀ x y, τ.index x y ≤ 2) (hσ : ∀ x y, σ.index x y ≤ 2)
    (hrτ : ∀ x, ∃ y, τ.index x y ≠ 0) (hcτ : ∀ y, ∃ x, τ.index x y ≠ 0)
    (hrσ : ∀ x, ∃ y, σ.index x y ≠ 0) (hcσ : ∀ y, ∃ x, σ.index x y ≠ 0)
    (hcount : D*(Finset.univ.filter (fun l : τ.Labeling d m => T (τ.placedIndex hτ l.1 l.2))).card ≤
      V*Fintype.card (τ.Labeling d m)) :
    (D:ℝ) * (∑ i,∑ j,∑ F ∈ Finset.univ.filter T,
      τ.matrixFourier hτ i j F*σ.matrixFourier hσ i j F*fourierWeight F) ≤
    (V:ℝ) * (∑ i : Fin d,∑ j : Fin d,∫ v, τ.matrix v i j*σ.matrix v i j ∂gaussianSample d m) := by
  rw [sum_integral_matrix_entry_mul _ _ hτ hσ hrτ hcτ hrσ hcσ]
  simp only [Finset.sum_filter,mul_assoc,← mul_ite_zero]
  rw [sum_matrixFourier]
  simp_rw [mul_ite_zero]
  rw [←Finset.sum_filter]
  simp_rw [matrixFourier_coeff_of_labeling _ _ hτ hσ hrτ hcτ hrσ hcσ,fourierWeight_placedIndex]
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr hcount)
    (mul_nonneg (Nat.cast_nonneg _) (τ.hermiteNorm_nonneg d))).trans_eq
  push_cast
  ring

private theorem table_energy_expand {I : Type*} [Fintype I] {d m : ℕ}
    (A : Finset (FourierIndex d m)) (τ : I → BipartiteShape)
    (h : ∀ w x y, (τ w).index x y ≤ 2) (v : I → ℝ) :
    (∑ i, ∑ j, ∑ F ∈ A, (entryKernel τ h v F i j)^2*fourierWeight F) =
      ∑ w, ∑ u, v w*v u*(∑ i, ∑ j, ∑ F ∈ A,
        (τ w).matrixFourier (h w) i j F*(τ u).matrixFourier (h u) i j F*fourierWeight F) := by
  simp only [entryKernel,pow_two,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => enter [2,i,2,j]; rw [Finset.sum_comm]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  conv_lhs => enter [2,i,2,j]; rw [Finset.sum_comm]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Uniform bounds for the selected labelings of each active shape combine
under an arbitrary nonnegative word weighting. -/
theorem selected_entry_energy_le {I : Type*} [Fintype I] {d m D V : ℕ} (hd : 0 < d)
    (T : FourierIndex d m → Prop) [DecidablePred T] (τ : I → BipartiteShape)
    (h : ∀ w x y,(τ w).index x y ≤ 2) (hr : ∀ w x, ∃ y,(τ w).index x y ≠ 0)
    (hc : ∀ w y, ∃ x,(τ w).index x y ≠ 0) (v : I → ℝ) (hv : ∀ w, 0 ≤ v w)
    (hcount : ∀ w, v w ≠ 0 → D*(Finset.univ.filter (fun l : (τ w).Labeling d m =>
      T ((τ w).placedIndex (h w) l.1 l.2))).card ≤ V*Fintype.card ((τ w).Labeling d m)) :
    (D:ℝ) * (∑ i, ∑ j, ∑ F ∈ Finset.univ.filter T, (entryKernel τ h v F i j)^2*fourierWeight F) ≤
      (V:ℝ)*(∑ i : Fin d,∑ j : Fin d,∫ x, (∑ w,v w*(τ w).matrix x i j)^2 ∂gaussianSample d m) := by
  let H w u := ∑ i : Fin d,∑ j : Fin d,∫ x, (τ w).matrix x i j*(τ u).matrix x i j ∂gaussianSample d m
  have hw := combination_second_moment Finset.univ v τ d m
  simp only [covarianceKernel,← mul_div_assoc,← Finset.sum_div] at hw
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hwhole : (∑ w,∑ u,v w*v u*H w u) =
      ∑ i : Fin d,∑ j : Fin d,∫ x, (∑ w,v w*(τ w).matrix x i j)^2 ∂gaussianSample d m :=
    (div_left_inj₀ hp.ne').mp hw.symm
  rw [←hwhole,table_energy_expand,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  by_cases hz : v w = 0
  · simp [hz]
  have hcross := selected_fourier_cross T (τ w) (τ u) (h w) (h u)
    (hr w) (hc w) (hr u) (hc u) (hcount w hz)
  rw [mul_left_comm _ (v w*v u)]
  exact (mul_le_mul_of_nonneg_left hcross (mul_nonneg (hv _) (hv _))).trans_eq (by ring)

private theorem anchored_energy_le {I : Type*} [Fintype I] {a b d m N : ℕ} (hd : 0 < d)
    (τ : I → FramedShape) (reg : ∀ w, (τ w).RegularColumns)
    (h : ∀ w x y,(τ w).toShape.index x y ≤ 2) (hr : ∀ w x, ∃ y,(τ w).toShape.index x y ≠ 0)
    (hc : ∀ w y, ∃ x,(τ w).toShape.index x y ≠ 0) (v : I → ℝ) (hv : ∀ w, 0 ≤ v w)
    (hN : ∀ w, v w ≠ 0 → (τ w).toShape.squares ≤ N ∧ (τ w).toShape.circles ≤ N)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (k : Fin b) :
    (m.descFactorial a*d.descFactorial b:ℕ) * (∑ i, ∑ j, ∑ F ∈ pinnedExteriorTables P Q k,
      (entryKernel (fun w => (τ w).toShape) h v F i j)^2*fourierWeight F) ≤
      2*(N:ℝ)^(a+b-1)*(∑ i : Fin d,∑ j : Fin d,∫ x, (∑ w,v w*(τ w).toShape.matrix x i j)^2 ∂gaussianSample d m) := by
  have h : ((m.descFactorial a*d.descFactorial b:ℕ):ℝ) * (∑ i, ∑ j, ∑ F ∈ pinnedExteriorTables P Q k,
      (entryKernel (fun w => (τ w).toShape) h v F i j)^2*fourierWeight F) ≤
      ((2*N^(a+b-1):ℕ):ℝ)*(∑ i : Fin d,∑ j : Fin d,∫ x, (∑ w,v w*(τ w).toShape.matrix x i j)^2 ∂gaussianSample d m) := by
    unfold pinnedExteriorTables
    apply selected_entry_energy_le (D:=m.descFactorial a*d.descFactorial b) (V:=2*N^(a+b-1)) hd (fun F => UsesPins P Q F ∧ isExteriorColumn F (Q k)) _ h hr hc v hv
    intro w hw
    obtain ⟨hs,hcN⟩ := hN w hw
    have he : Finset.univ.filter (fun l : (τ w).toShape.Labeling d m =>
        UsesPins P Q ((τ w).toShape.placedIndex (h w) l.1 l.2) ∧
        isExteriorColumn ((τ w).toShape.placedIndex (h w) l.1 l.2) (Q k)) =
        endpointLabelings (τ w).toShape P Q k := by
      ext l
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,placed_usesPins P Q _ (h w) (hr w) (hc w),
        endpointLabelings,pinnedLabelings,Finset.mem_product,and_assoc]
      exact and_congr_right' (and_congr_right' (placed_exterior_iff (τ w) (reg w) (h w) l (Q k)))
    rw [he]
    apply (endpoint_labeling_count (τ w).toShape P Q k).trans (Nat.mul_le_mul_right _ ?_)
    have hb : 0 < b := Nat.zero_lt_of_lt k.isLt
    have hsize : (τ w).toShape.squares.descFactorial a*(2*(τ w).toShape.circles^(b-1)) ≤ 2*N^(a+b-1) := by
      rw [show a+b-1=a+(b-1) by omega, pow_add]
      have h₁ := (Nat.descFactorial_le_pow _ a).trans (Nat.pow_le_pow_left hs a)
      have h₂ := Nat.pow_le_pow_left hcN (b-1)
      calc
        _ ≤ N^a*(2*N^(b-1)) := Nat.mul_le_mul h₁ (Nat.mul_le_mul_left 2 h₂)
        _ = _ := by ring
    exact hsize
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using h

private theorem bounded_word_energy {d m j : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 0 < j) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hv : orderedMass γ f ≤ 1) (v : (Fin j → f.support) → ℝ)
    (hdom : ∀ w, (v w)^2 ≤ (∏ i,f (w i).val)^2) :
    (∑ i : Fin d,∑ k : Fin d,∫ x : Fin m → Fin d → ℝ,
      (∑ w,v w*(wordShape w).matrix x i k)^2 ∂gaussianSample d m) ≤ 2*d := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  apply (div_le_iff₀ hp).mp
  apply (TerminalChain.arbitrary_word_second_moment hd hγ hcal f hf hj v).trans
  let q (t : f.support) := γ^t.val.cost*(f t.val)^2
  have hw (w : Fin j → f.support) : (v w)^2*(2*γ^(∑ l,(w l).val.cost)) ≤ 2*∏ i,q (w i) := by
    apply (mul_le_mul_of_nonneg_right (hdom w) (by positivity)).trans_eq
    simp only [q, Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    ring
  apply (Finset.sum_le_sum (fun w _ => hw w)).trans
  rw [← Finset.mul_sum, ← Fintype.sum_pow]
  have hq : ∑ t,q t ≤ 1 := (Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)).le.trans hv
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (Finset.sum_nonneg fun t _ =>
    mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) hq)

/-- Fixing one prescribed column at an actual exterior endpoint saves a
factor of the word volume in the squared physical group price. -/
theorem anchored_word_volume_square {d m j a b N : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 0 < j) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hv : orderedMass γ f ≤ 1) (v : (Fin j → f.support) → ℝ)
    (hv0 : ∀ w, 0 ≤ v w) (hdom : ∀ w, (v w)^2 ≤ (∏ i,f (w i).val)^2)
    (hvol : ∀ w, v w ≠ 0 → 2*(∑ i,(w i).val.cost)+1 ≤ N)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (k : Fin b) :
    8^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter (UsesPins P Q), (exteriorPinnedKernel hj f v (Q k) F)^2) ≤
      8^(1+4*a+2*b)*(8*(d:ℝ))*(N:ℝ)^(a+b-1)/((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  let τ := fun w : Fin j → f.support => FramedShape.chain (List.ofFn (fun l => Cactus.encode (w l).val))
  have geom (w : Fin j → f.support) := TerminalChain.word_fourier_geometry hj w
  let h := fun w => (geom w).1
  let A := pinnedExteriorTables P Q k
  let K := groupKernel wordShape h v (d:=d) (m:=m)
  let L := entryKernel wordShape h v (d:=d) (m:=m)
  have he : (∑ F ∈ Finset.univ.filter (UsesPins P Q), (exteriorPinnedKernel hj f v (Q k) F)^2) =
      ∑ F ∈ A, (K F)^2 := by
    dsimp only [A,pinnedExteriorTables]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro F _
    by_cases hp : UsesPins P Q F <;> by_cases ha : isExteriorColumn F (Q k) <;>
      simp [hp,ha,exteriorPinnedKernel,K,sq_abs]
  have hk : (∑ F ∈ A,(K F)^2) ≤ 2*∑ i, ∑ t, ∑ F ∈ A, (L F i t)^2*fourierWeight F := by
    apply (Finset.sum_le_sum (s:=A) (fun F _ => regular_group_point τ (regular hj) h v F)).trans_eq
    rw [←Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    rfl
  have hvN (w) (hw : v w ≠ 0) : (τ w).toShape.squares ≤ N ∧ (τ w).toShape.circles ≤ N := by
    obtain ⟨hr,hc⟩ := (geom w).2.2.2
    have hh := hvol w hw
    exact ⟨hr.trans_le (by omega),hc.trans_le hh⟩
  have ha := anchored_energy_le (m:=m) hd τ (regular hj) h (fun w => (geom w).2.1) (fun w => (geom w).2.2.1)
    v hv0 hvN P Q k
  have hb := bounded_word_energy hd hγ hcal hj f hf hv v hdom
  let D := ((m.descFactorial a*d.descFactorial b:ℕ):ℝ)
  have hdD : 0 < D := by
    have hr := Fintype.card_le_of_embedding P
    have hc := Fintype.card_le_of_embedding Q
    simp only [Fintype.card_fin] at hr hc
    dsimp only [D]
    exact_mod_cast Nat.mul_pos (Nat.descFactorial_pos.mpr hr) (Nat.descFactorial_pos.mpr hc)
  have hsum : D*(∑ F ∈ A,(K F)^2) ≤ 8*d*(N:ℝ)^(a+b-1) := by
    apply (mul_le_mul_of_nonneg_left hk hdD.le).trans
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hb (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    ring
  rw [he, ← Nat.cast_mul]
  apply (le_div_iff₀ hdD).mpr
  calc
    _ = 8^(1+4*a+2*b)*(D*∑ F ∈ A,(K F)^2) := by dsimp only [D]; ring
    _ ≤ 8^(1+4*a+2*b)*(8*d*(N:ℝ)^(a+b-1)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end EllipsoidFitting.Graph.HorizontalPins
