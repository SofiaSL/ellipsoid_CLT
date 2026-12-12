import graph.finite.paired
import graph.polynomial.horizontal.pinned_labels
import graph.polynomial.terminal_chain

/-!
# Fourier contraction

This module collects the following parts, each in its own section:

- `pair_network`: Counting-measure Finner inequality on one array per unordered pair
- `pinned_energy`: Pinned Fourier energy of an entire horizontal word
- `fourier_kernel`: Physical Fourier kernel of a source or an entire tail
- `fourier_contraction`: Summation of coupled horizontal Fourier fragments
-/

/-! ## `pair_network` -/

section

/-! # Counting-measure Finner inequality on one array per unordered pair -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalNetwork
open FiniteUniformAverage

variable (V : Type) [Fintype V]
private noncomputable abbrev key := Fintype.equivFin V

/-- One variable per unordered pair of distinct groups. -/
abbrev Edge := {p : V × V // key V p.1 < key V p.2}
private noncomputable abbrev edgeNumber := Fintype.equivFin (Edge V)
private abbrev E := Fin (Fintype.card (Edge V))
private noncomputable def src (i : E V) := ((edgeNumber V).symm i).val.1
private noncomputable def tgt (i : E V) := ((edgeNumber V).symm i).val.2

private noncomputable def join (u v : V) (hu : u ≠ v) : Edge V :=
  if h : key V u < key V v then ⟨(u,v),h⟩ else
    ⟨(v,u),lt_of_le_of_ne (le_of_not_gt h) (fun e => hu ((key V).injective e.symm))⟩

private theorem join_spec (u v : V) (h : u ≠ v) :
    ((join V u v h).val = (u,v)) ∨ ((join V u v h).val = (v,u)) := by
  unfold join; split <;> simp

private theorem join_comm (u v : V) (h : u ≠ v) :
    join V u v h = join V v u h.symm := by
  apply Subtype.ext
  unfold join
  have hn : key V u ≠ key V v := fun he => h ((key V).injective he)
  split_ifs <;> first | rfl | omega

private abbrev Incident (u : V) := ↥(incidentCoordinates (src V) (tgt V) u)
private noncomputable def localIndex (u v : V) (h : u ≠ v) : Incident V u := by
  let e := join V u v h
  refine ⟨edgeNumber V e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  simp only [src,tgt,Equiv.symm_apply_apply]
  rcases join_spec V u v h with he | he <;> rw [show e.val=_ from he] <;> simp

variable {A : Type} [Zero A]

/-- The array seen by a group, indexed by the other endpoint. Its diagonal is zero. -/
noncomputable def row (X : Edge V → A) (u v : V) : A :=
  if h : u=v then 0 else X (join V u v h)

@[simp] theorem row_self (X : Edge V → A) (u : V) : row V X u u=0 := by simp [row]

theorem row_symm (X : Edge V → A) (u v : V) : row V X u v = row V X v u := by
  by_cases h : u=v
  · subst v; rfl
  · simp only [row,dite_eq_right h,dite_eq_right (Ne.symm h),join_comm V u v h]

/-- Recover a symmetric zero-diagonal array of pair data from its upper triangle. -/
theorem row_restrict (Y : V → V → A) (hs : ∀ u v, Y u v=Y v u) (hd : ∀ u, Y u u=0)
    (u v : V) : row V (fun e => Y e.val.1 e.val.2) u v = Y u v := by
  by_cases h : u=v
  · subst v; simp [hd]
  · rw [row,dite_eq_right h]
    rcases join_spec V u v h with he | he
    · rw [he]
    · rw [he]; exact hs v u

private noncomputable def fullRow (u : V) (x : Incident V u → A) (v : V) :=
  if h : u=v then 0 else x (localIndex V u v h)

private theorem fullRow_injective (u : V) : Function.Injective (fullRow V (A:=A) u) := by
  intro x y hxy
  funext i
  let e := (edgeNumber V).symm i.val
  have he : key V e.val.1 < key V e.val.2 := e.property
  have hn : e.val.1 ≠ e.val.2 := fun h => (ne_of_lt he) (congrArg (key V) h)
  have hi : src V i.val=u ∨ tgt V i.val=u := (Finset.mem_filter.mp i.property).2
  rcases hi with hs | ht
  · change e.val.1=u at hs
    have hne : u ≠ e.val.2 := hs ▸ hn
    have heq : (localIndex V u e.val.2 hne).val=i.val := by
      change edgeNumber V (join V _ _ _) = i.val
      have hk : key V u < key V e.val.2 := hs ▸ he
      have hj : join V u e.val.2 hne=e := by
        apply Subtype.ext
        simp only [join,dite_eq_left hk]
        exact Prod.ext hs.symm rfl
      rw [hj,Equiv.apply_symm_apply]
    simpa only [fullRow,dite_eq_right hne,Subtype.ext heq] using congrFun hxy e.val.2
  · change e.val.2=u at ht
    have hne : u ≠ e.val.1 := ht ▸ hn.symm
    have heq : (localIndex V u e.val.1 hne).val=i.val := by
      change edgeNumber V (join V _ _ _) = i.val
      have hk : key V e.val.1 < key V u := ht ▸ he
      have hj : join V u e.val.1 hne=e := by
        apply Subtype.ext
        simp only [join,dite_eq_right (not_lt.mpr hk.le)]
        exact Prod.ext rfl ht.symm
      rw [hj,Equiv.apply_symm_apply]
    simpa only [fullRow,dite_eq_right hne,Subtype.ext heq] using congrFun hxy e.val.1

/-- A local squared norm runs over independent partner arrays. There is no
size-of-alphabet factor, regardless of the dimension of the Fourier arrays. -/
theorem pair_network_finner [Fintype A] (F : V → (V → A) → ℝ) :
    (∑ X : Edge V → A, ∏ v, F v (row V X v))^2 ≤ ∏ v, ∑ Y : V → A, F v Y ^2 := by
  let e := edgeNumber V
  let t := fun (u : V) (r : Incident V u → A) => F u (fullRow V u r)
  have hn (i : E V) : src V i ≠ tgt V i := fun h => (ne_of_lt (e.symm i).property) (congrArg (key V) h)
  have ht := paired_tensor_contraction_sq_le_of_no_loops _ (src V) (tgt V) hn t
  have hh : (∑ X : Edge V → A, ∏ v, F v (row V X v)) =
      ∑ x : E V → A, ∏ u, t u (fun i => x i.val) := by
    apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl A))
    intro X
    apply Finset.prod_congr rfl
    intro u _
    apply congrArg (F u)
    funext v
    by_cases h : u=v
    · subst v; simp [row,fullRow]
    · simp [row,fullRow,h,localIndex,e]
  rw [hh]
  apply ht.trans (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
  intro u _
  let f := fullRow V (A:=A) u
  change (∑ r, F u (f r)^2) ≤ _
  rw [←Finset.sum_image (f:=fun Y => F u Y ^2)
    (g:=f) (s:=Finset.univ) (fun x _ y _ he => fullRow_injective V u he)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

end EllipsoidFitting.Graph.HorizontalNetwork

end

/-! ## `pinned_energy` -/

section

/-! # Pinned Fourier energy of an entire horizontal word

The coefficient kernel is formed from the actual Gaussian Fourier arrays.
Requiring prescribed rows and columns in its support preserves the covariance
isomorphism count. Each prescribed label pays one falling-factorial ratio. -/

open scoped Classical BigOperators
open MeasureTheory
namespace EllipsoidFitting.Graph.HorizontalPins
open BipartiteShape Quantitative ProperRecursion

/-- Every prescribed physical label occurs at a positive Fourier coordinate. -/
def UsesPins {a b m d : ℕ} (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (F : FourierIndex d m) : Prop :=
  (∀ i, ∃ j, F (P i) j ≠ 0) ∧ ∀ j, ∃ i, F i (Q j) ≠ 0

private theorem placed_usesPins {a b m d : ℕ} (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (τ : BipartiteShape) (ht : ∀ i j, τ.index i j ≤ 2)
    (hr : ∀ x, ∃ y, τ.index x y ≠ 0) (hc : ∀ y, ∃ x, τ.index x y ≠ 0)
    (l : τ.Labeling d m) :
    UsesPins P Q (τ.placedIndex ht l.1 l.2) ↔ l ∈ pinnedLabelings τ P Q := by
  simp only [pinnedLabelings,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hs,ht'⟩
    constructor
    · intro i
      obtain ⟨j,hj⟩ := hs i
      by_contra hh
      exact hj (τ.placedIndex_eq_zero_of_not_mem_squareRange ht l.1 l.2 hh j)
    · intro j
      obtain ⟨i,hi⟩ := ht' j
      by_contra hh
      exact hi (τ.placedIndex_eq_zero_of_not_mem_circleRange ht l.1 l.2 i hh)
  · rintro ⟨hs,ht'⟩
    constructor
    · intro i
      obtain ⟨u,hu⟩ := hs i
      obtain ⟨v,hv⟩ := hr u
      exact ⟨l.2 v,by rw [←hu,placedIndex_apply]; exact fun he => hv (congrArg Fin.val he)⟩
    · intro j
      obtain ⟨v,hv⟩ := ht' j
      obtain ⟨u,hu⟩ := hc v
      exact ⟨l.1 u,by rw [←hv,placedIndex_apply]; exact fun he => hu (congrArg Fin.val he)⟩

private theorem sum_matrixFourier {d m : ℕ} (τ : BipartiteShape) (ht : ∀ i j, τ.index i j ≤ 2)
    (L : Fin d → Fin d → FourierIndex d m → ℝ) :
    (∑ i, ∑ j, ∑ F, τ.matrixFourier ht i j F * L i j F) =
      ∑ l : τ.Labeling d m, L (l.2 τ.left) (l.2 τ.right) (τ.placedIndex ht l.1 l.2) := by
  have h (i j : Fin d) (F : FourierIndex d m) :
      τ.matrixFourier ht i j F * L i j F = ∑ l : τ.Labeling d m,
      if l.2 τ.left = i ∧ l.2 τ.right = j ∧ τ.placedIndex ht l.1 l.2 = F then L i j F else 0 := by
    rw [matrixFourier_coeff,matchingLabelings,Finset.card_filter,Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    split_ifs <;> simp_all
  simp_rw [h]
  have swap {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) :
      (∑ i, ∑ j, f i j) = ∑ j, ∑ i, f i j := Finset.sum_comm
  calc
    _ = ∑ l : τ.Labeling d m, ∑ i, ∑ j, ∑ F,
        if l.2 τ.left = i ∧ l.2 τ.right = j ∧ τ.placedIndex ht l.1 l.2 = F then L i j F else 0 := by
      conv_lhs => enter [2,i,2,j]; rw [swap]
      conv_lhs => enter [2,i]; rw [swap]
      rw [swap]
    _ = _ := by simp [ite_and]

theorem pinned_matrix_cross {a b d m : ℕ} (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (τ σ : BipartiteShape) (hτ : ∀ x y, τ.index x y ≤ 2) (hσ : ∀ x y, σ.index x y ≤ 2)
    (hrτ : ∀ x, ∃ y, τ.index x y ≠ 0) (hcτ : ∀ y, ∃ x, τ.index x y ≠ 0)
    (hrσ : ∀ x, ∃ y, σ.index x y ≠ 0) (hcσ : ∀ y, ∃ x, σ.index x y ≠ 0) :
    (m.descFactorial a*d.descFactorial b : ℕ) *
        (∑ i, ∑ j, ∑ F ∈ Finset.univ.filter (UsesPins P Q),
          τ.matrixFourier hτ i j F * σ.matrixFourier hσ i j F * fourierWeight F) =
      (τ.squares.descFactorial a*τ.circles.descFactorial b : ℕ) *
        (∑ i : Fin d, ∑ j : Fin d, ∫ v, τ.matrix v i j * σ.matrix v i j ∂gaussianSample d m) := by
  rw [sum_integral_matrix_entry_mul τ σ hτ hσ hrτ hcτ hrσ hcσ]
  apply Eq.trans _ (pinned_fourier_pair τ σ hτ hσ hrτ hcτ hrσ hcσ P Q)
  congr 1
  simp_rw [Finset.sum_filter, mul_assoc, ←mul_ite_zero]
  rw [sum_matrixFourier]
  simp_rw [mul_ite_zero]
  rw [←Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext l
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,placed_usesPins P Q τ hτ hrτ hcτ]

/-- Squared Fourier energy summed over matrix entries and arrays using the pins. -/
noncomputable def pinnedEnergy {I : Type*} [Fintype I] {a b d m : ℕ}
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (τ : I → BipartiteShape)
    (h : ∀ w x y, (τ w).index x y ≤ 2) (v : I → ℝ) :=
  ∑ i, ∑ j, ∑ F ∈ Finset.univ.filter (UsesPins P Q),
    (∑ w, v w * (τ w).matrixFourier (h w) i j F)^2 * fourierWeight F

private theorem pinnedEnergy_expand {I : Type*} [Fintype I] {a b d m : ℕ}
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (τ : I → BipartiteShape)
    (h : ∀ w x y, (τ w).index x y ≤ 2) (v : I → ℝ) :
    pinnedEnergy P Q τ h v = ∑ w, ∑ u, v w * v u *
      (∑ i, ∑ j, ∑ F ∈ Finset.univ.filter (UsesPins P Q),
        (τ w).matrixFourier (h w) i j F * (τ u).matrixFourier (h u) i j F * fourierWeight F) := by
  unfold pinnedEnergy
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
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

theorem pinnedEnergy_le {I : Type*} [Fintype I] {a b d m R C : ℕ} (hd : 0 < d)
    (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) (τ : I → BipartiteShape)
    (h : ∀ w x y, (τ w).index x y ≤ 2) (v : I → ℝ) (hv : ∀ w, 0 ≤ v w)
    (hr : ∀ w x, ∃ y, (τ w).index x y ≠ 0) (hc : ∀ w y, ∃ x, (τ w).index x y ≠ 0)
    (hrange : ∀ w, (τ w).squares ≤ R ∧ (τ w).circles ≤ C) :
    (m.descFactorial a*d.descFactorial b : ℕ)*pinnedEnergy P Q τ h v ≤
      (R:ℝ)^a*C^b * (∑ i : Fin d, ∑ j : Fin d, ∫ x,
        (∑ w, v w * (τ w).matrix x i j)^2 ∂gaussianSample d m) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  let H := fun w u => ∑ i : Fin d, ∑ j : Fin d, ∫ x, (τ w).matrix x i j * (τ u).matrix x i j ∂gaussianSample d m
  have hwhole : (∑ w, ∑ u, v w*v u*H w u) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x, (∑ w, v w * (τ w).matrix x i j)^2 ∂gaussianSample d m := by
    have hh := combination_second_moment Finset.univ v τ d m
    simp only [covarianceKernel,←mul_div_assoc,←Finset.sum_div] at hh
    exact (div_left_inj' hp.ne').mp hh.symm
  rw [←hwhole,pinnedEnergy_expand,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  have hpos : 0 ≤ H w u := by
    dsimp only [H]
    rw [sum_integral_matrix_entry_mul _ _ (h w) (h u) (hr w) (hc w) (hr u) (hc u)]
    exact mul_nonneg (by positivity) ((τ w).hermiteNorm_nonneg d)
  have hsize : (((τ w).squares.descFactorial a*(τ w).circles.descFactorial b : ℕ):ℝ) ≤ (R:ℝ)^a*C^b := by
    exact_mod_cast Nat.mul_le_mul ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (hrange w).1 _))
      ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (hrange w).2 _))
  rw [mul_left_comm _ (v w*v u),pinned_matrix_cross P Q _ _ (h w) (h u) (hr w) (hc w) (hr u) (hc u)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsize hpos) (mul_nonneg (hv w) (hv u))).trans_eq
    (by ring)

/-- Shape of a whole positive horizontal level, including its ordered boundaries. -/
def wordShape {f : DerivationTree →₀ ℝ} {j : ℕ} (w : Fin j → f.support) :=
  (FramedShape.chain (List.ofFn (fun l => Cactus.encode (w l).val))).toShape

/-- Pinned Fourier energy of the nonnegative coefficient majorant of the
entire source or tail. The bound holds uniformly for every list of physical pins. -/
theorem pinned_word_energy {a b d m j S : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 0< j) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) :
    (m.descFactorial a*d.descFactorial b : ℕ) *
      pinnedEnergy P Q wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1)
        (fun w : Fin j → f.support => ∏ l, |f (w l).val|) ≤
      ((j*S:ℕ):ℝ)^a * ((2*(j*S)+1:ℕ):ℝ)^b * (2*d) := by
  let W := Fin j → f.support
  let v := fun w : W => ∏ l, |f (w l).val|
  have geom (w : W) := TerminalChain.word_fourier_geometry hj w
  have size (w : W) : (∑ l, (w l).val.cost) ≤ j*S :=
    (Finset.sum_le_sum (fun l _ => hs _ (w l).property)).trans_eq (by simp)
  have hcost (w : W) : (wordShape w).squares ≤ j*S ∧ (wordShape w).circles ≤ 2*(j*S)+1 := by
    have hh := (geom w).2.2.2
    exact ⟨hh.1.trans_le (size w),hh.2.trans_le (by gcongr; exact size w)⟩
  apply (pinnedEnergy_le hd P Q wordShape (fun w => (geom w).1) v (fun _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    (fun w => (geom w).2.1) (fun w => (geom w).2.2.1) hcost).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := TerminalChain.arbitrary_word_second_moment hd hγ hcal f hf hj v
  have mass : ∑ t : f.support, γ^t.val.cost*(f t.val)^2 = VerticalTailVariance.orderedMass γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
  have hw : (∑ w : W, (v w)^2 * (2*γ^(∑ l, (w l).val.cost))) =
      2*(VerticalTailVariance.orderedMass γ f)^j := by
    rw [←mass,Fintype.sum_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [v,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      ←Finset.prod_pow, sq_abs]
    ring
  rw [hw] at hm
  have hv0 : 0 ≤ VerticalTailVariance.orderedMass γ f := by
    unfold VerticalTailVariance.orderedMass
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have hle := hm.trans (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤2) (pow_le_one₀ hv0 hv))
  exact (div_le_iff₀ (show 0<(d:ℝ) by exact_mod_cast hd)).mp hle

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `fourier_kernel` -/

section

/-! # Physical Fourier kernel of a source or an entire tail

The group kernel sums all possible boundary labels. The price in its squared
norm is at most the square of the number of occupied columns. This bound
retains the falling-factorial gain for every prescribed row and column. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open BipartiteShape Quantitative ProperRecursion

noncomputable def occupiedColumns {d m : ℕ} (F : FourierIndex d m) : Finset (Fin d) :=
  Finset.univ.filter (fun j => ∃ i, F i j ≠ 0)

private theorem graph_boundary_support {d m : ℕ} (τ : BipartiteShape) (h : ∀ x y, τ.index x y ≤ 2)
    (hc : ∀ y, ∃ x, τ.index x y ≠ 0) (F : FourierIndex d m) {i j : Fin d}
    (hF : τ.matrixFourier h i j F ≠ 0) :
    (i ∈ occupiedColumns F ∧ j ∈ occupiedColumns F) ∧ (occupiedColumns F).card ≤ τ.circles := by
  rw [matrixFourier_coeff] at hF
  have hn : (τ.matchingLabelings h i j F).Nonempty := Finset.card_ne_zero.mp (by exact_mod_cast hF)
  obtain ⟨l,hl⟩ := hn
  obtain ⟨hl,hr,hp⟩ := (Finset.mem_filter.mp hl).2
  subst F i j
  have he : occupiedColumns (τ.placedIndex h l.1 l.2) = Finset.univ.map l.2 := by
    ext y
    simp only [occupiedColumns,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · rintro ⟨x,hx⟩
      by_contra! hy
      exact hx (τ.placedIndex_eq_zero_of_not_mem_circleRange h l.1 l.2 x (by simpa [Set.mem_range] using hy))
    · rintro ⟨y,rfl⟩
      obtain ⟨u,hu⟩ := hc y
      exact ⟨l.1 u,by rw [placedIndex_apply]; exact fun hz => hu (congrArg Fin.val hz)⟩
  rw [he]
  simp

private noncomputable def entryKernel {I : Type*} [Fintype I] {d m : ℕ} (τ : I → BipartiteShape)
    (h : ∀ w x y, (τ w).index x y ≤ 2) (v : I → ℝ) (F : FourierIndex d m) (i j : Fin d) :=
  ∑ w, v w * (τ w).matrixFourier (h w) i j F

/-- Absolute graph weights can be collected into a single normalized Fourier
kernel for each group. The square root supplies half the Hermite norm locally. -/
noncomputable def groupKernel {I : Type*} [Fintype I] {d m : ℕ} (τ : I → BipartiteShape)
    (h : ∀ w x y, (τ w).index x y ≤ 2) (v : I → ℝ) (F : FourierIndex d m) :=
  (∑ i, ∑ j, entryKernel τ h v F i j) * Real.sqrt (fourierWeight F)

private theorem groupKernel_point {I : Type*} [Fintype I] {d m C : ℕ} (τ : I → BipartiteShape)
    (h : ∀ w x y, (τ w).index x y ≤ 2) (v : I → ℝ) (F : FourierIndex d m)
    (hc : ∀ w y, ∃ x, (τ w).index x y ≠ 0) (hs : ∀ w, (τ w).circles ≤ C) :
    groupKernel τ h v F ^2 ≤ (C:ℝ)^2 *
      ∑ i, ∑ j, (entryKernel τ h v F i j)^2 * fourierWeight F := by
  let T := (occupiedColumns F) ×ˢ (occupiedColumns F)
  let e := fun u : Fin d × Fin d => entryKernel τ h v F u.1 u.2
  have hsupport (u : Fin d × Fin d) (hu : e u ≠ 0) : u ∈ T ∧ (occupiedColumns F).card ≤ C := by
    obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have hh := graph_boundary_support (τ w) (h w) (hc w) F (right_ne_zero_of_mul hw)
    exact ⟨Finset.mem_product.mpr hh.1,hh.2.trans (hs w)⟩
  have hx := Finset.sum_subset (Finset.subset_univ T) (f:=e)
    (fun u _ hnot => by_contra fun he => hnot (hsupport u he).1)
  have hb : (∑ u, e u)^2 ≤ (C:ℝ)^2 * ∑ u, (e u)^2 := by
    by_cases hz : ∀ u, e u = 0
    · simp [hz]
    obtain ⟨u,hu⟩ := not_forall.mp hz
    have hcR : ((occupiedColumns F).card : ℝ) ≤ C := by exact_mod_cast (hsupport u hu).2
    rw [←hx]
    apply (sq_sum_le_card_mul_sum_sq (s:=T) (f:=e)).trans
    apply mul_le_mul _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun t _ _ => sq_nonneg (e t)))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    simpa only [T,Finset.card_product,Nat.cast_mul,pow_two] using
      (mul_self_le_mul_self (Nat.cast_nonneg _) hcR)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hb
  unfold groupKernel
  rw [mul_pow,Real.sq_sqrt (fourierWeight_nonneg _)]
  simp_rw [←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hb (fourierWeight_nonneg _)).trans_eq (mul_assoc ..)

theorem groupKernel_pinned_sq_le {I : Type*} [Fintype I] {a b d m C : ℕ} (τ : I → BipartiteShape)
    (h : ∀ w x y, (τ w).index x y ≤ 2) (v : I → ℝ) (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d)
    (hc : ∀ w y, ∃ x, (τ w).index x y ≠ 0) (hs : ∀ w, (τ w).circles ≤ C) :
    (∑ F ∈ Finset.univ.filter (UsesPins P Q), (groupKernel τ h v F)^2) ≤ (C:ℝ)^2 * pinnedEnergy P Q τ h v := by
  apply (Finset.sum_le_sum (fun F _ => groupKernel_point τ h v F hc hs)).trans_eq
  rw [←Finset.mul_sum]
  congr 1
  unfold pinnedEnergy
  conv_lhs => rw [Finset.sum_comm]; enter [2,i]; rw [Finset.sum_comm]
  rfl

/-- The pinned, boundary-summed Fourier kernel for a source (j=1) or an
entire tail has squared mass at most the size powers times 2d. -/
theorem pinned_word_kernel {a b d m j S : ℕ} (hd : 0< d) {γ : ℝ} (hγ : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hj : 0< j) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (P : Fin a ↪ Fin m) (Q : Fin b ↪ Fin d) :
    let κ := groupKernel wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1)
      (fun w : Fin j → f.support => ∏ l, |f (w l).val|)
    (m.descFactorial a*d.descFactorial b : ℕ) *
        (∑ F ∈ Finset.univ.filter (UsesPins P Q), (κ F)^2) ≤
      ((j*S:ℕ):ℝ)^a * ((2*(j*S)+1:ℕ):ℝ)^(b+2) * (2*d) := by
  let C := 2*(j*S)+1
  let v := fun w : Fin j → f.support => ∏ l, |f (w l).val|
  have hcols (w : Fin j → f.support) : (wordShape w).circles ≤ C := by
    rw [wordShape,(TerminalChain.word_fourier_geometry hj w).2.2.2.2]
    have h : (∑ l, (w l).val.cost) ≤ j*S :=
      (Finset.sum_le_sum (fun l _ => hs _ (w l).property)).trans_eq (by simp)
    dsimp only [C]
    omega
  have hbound := groupKernel_pinned_sq_le wordShape (fun w => (TerminalChain.word_fourier_geometry hj w).1)
    v P Q (fun w => (TerminalChain.word_fourier_geometry hj w).2.2.1) hcols
  have hp := pinned_word_energy hd hγ hcal hj f hf hs hv P Q
  apply (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hp (sq_nonneg (C:ℝ))).trans_eq
  dsimp only [C]
  rw [pow_add]
  ring

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `fourier_contraction` -/

section

/-! # Summation of coupled horizontal Fourier fragments

An unordered pair of groups has one array, shared between its endpoints.
Within each group the array pieces reconstruct a single Fourier monomial.
Thus Cauchy--Schwarz counts colors of connected components once and uses
the full pinned Fourier energy of the source or tail at each endpoint. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open HorizontalFourierSplit FiniteUniformAverage Quantitative ProperRecursion

variable {m d : ℕ} {P : Type} [Fintype P]

private theorem split_whole_unique {R : Finset (Fin m)} {C : Finset (Fin d)} {E F H : FourierIndex d m}
    {X : P → FourierIndex d m} (hf : IsSplit R C E F X) (hh : IsSplit R C E H X) : F=H := by
  funext r c
  exact Fin.ext ((hf.total r c).symm.trans (hh.total r c))

/-- A local tensor sums only Fourier arrays that use the prescribed pins
and have at most B regular components under this cut. -/
noncomputable def splitResponse {a b : ℕ} (pr : Fin a ↪ Fin m) (pc : Fin b ↪ Fin d)
    (E : FourierIndex d m) (B : ℕ) (κ : FourierIndex d m → ℝ) (X : P → FourierIndex d m) :=
  let R := Finset.univ.map pr
  let C := Finset.univ.map pc
  ∑ F, if UsesPins pr pc F ∧ Nat.card (Components R C F) ≤ B ∧ IsSplit R C E F X then κ F else 0

theorem split_response_norm [Nonempty P] {a b : ℕ} (pr : Fin a ↪ Fin m) (pc : Fin b ↪ Fin d)
    (E : FourierIndex d m) (B : ℕ) (κ : FourierIndex d m → ℝ) :
    (∑ X : P → FourierIndex d m, (splitResponse pr pc E B κ X)^2) ≤
      (Fintype.card P:ℝ)^B * ∑ F ∈ Finset.univ.filter (UsesPins pr pc), (κ F)^2 := by
  let R := Finset.univ.map pr
  let C := Finset.univ.map pc
  let ok (F : FourierIndex d m) (X : P → FourierIndex d m) :=
    UsesPins pr pc F ∧ Nat.card (Components R C F) ≤ B ∧ IsSplit R C E F X
  have hs (X : P → FourierIndex d m) : (splitResponse pr pc E B κ X)^2 = ∑ F, if ok F X then (κ F)^2 else 0 := by
    change (∑ F, if ok F X then κ F else 0)^2 = _
    by_cases hx : ∃ F, ok F X
    · obtain ⟨F,hF⟩ := hx
      have hone (H : FourierIndex d m) (hn : H ≠ F) : ¬ ok H X := fun hh => hn (split_whole_unique hh.2.2 hF.2.2)
      rw [Finset.sum_eq_single F,Finset.sum_eq_single F] <;> simp_all
    · simp only [not_exists] at hx
      simp [hx]
  simp_rw [hs]
  rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro F _
  by_cases hp : UsesPins pr pc F
  · rw [ite_eq_left hp]
    by_cases hz : Nat.card (Components R C F) ≤ B
    · simp only [ok,hp,hz,true_and]
      rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (split_filter_card_le (P:=P) R C E F).trans (Nat.pow_le_pow_right Fintype.card_pos hz)
    · simp only [ok,hp,hz,false_and, and_false,ite_false,Finset.sum_const_zero]
      positivity
  · simp [ok,hp]

section Network
variable {V : Type} [Fintype V] [Nonempty V] {a b : V → ℕ}
    (pr : ∀ u, Fin (a u) ↪ Fin m) (pc : ∀ u, Fin (b u) ↪ Fin d)
    (E : V → FourierIndex d m) (B : V → ℕ)
    (κ : V → FourierIndex d m → ℝ)

def Fits (u : V) (F : FourierIndex d m) (X : V → FourierIndex d m) : Prop :=
  UsesPins (pr u) (pc u) F ∧
  Nat.card (Components (Finset.univ.map (pr u)) (Finset.univ.map (pc u)) F) ≤ B u ∧
  IsSplit (Finset.univ.map (pr u)) (Finset.univ.map (pc u)) (E u) F X

noncomputable def profileMass :=
  ∑ F : V → FourierIndex d m, if ∃ X : HorizontalNetwork.Edge V → FourierIndex d m,
      ∀ u, Fits pr pc E B u (F u) (HorizontalNetwork.row V X u) then ∏ u, κ u (F u) else 0

/-- At fixed exceptional data, every admissible tuple is paid by its shared
pair arrays. Each group uses its own pinned Fourier energy. -/
theorem profileMass_le_sqrt (hκ : ∀ u F, 0 ≤ κ u F) :
    profileMass pr pc E B κ ≤ Real.sqrt (∏ u, (Fintype.card V:ℝ)^(B u) *
      ∑ F ∈ Finset.univ.filter (UsesPins (pr u) (pc u)), (κ u F)^2) := by
  let R := fun u => splitResponse (P:=V) (pr u) (pc u) (E u) (B u) (κ u)
  let cell := fun (u : V) (Y : V → FourierIndex d m) (F : FourierIndex d m) =>
    if Fits pr pc E B u F Y then κ u F else 0
  have hc (u Y F) : 0 ≤ cell u Y F := by dsimp only [cell]; split <;> simp [hκ]
  let val := fun (F : V → FourierIndex d m) (X : HorizontalNetwork.Edge V → FourierIndex d m) =>
    ∏ u, cell u (HorizontalNetwork.row V X u) (F u)
  have hdom : profileMass pr pc E B κ ≤ ∑ F, ∑ X, val F X := by
    apply Finset.sum_le_sum
    intro F _
    split
    next hf =>
      obtain ⟨X,hX⟩ := hf
      have he : val F X = ∏ u, κ u (F u) := by simp [val,cell,hX]
      rw [←he]
      exact Finset.single_le_sum (f:=val F) (fun x _ => Finset.prod_nonneg fun u _ => hc ..) (Finset.mem_univ X)
    next =>
      exact Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun u _ => hc ..
  rw [Finset.sum_comm] at hdom
  have hv (X : HorizontalNetwork.Edge V → FourierIndex d m) :
      (∑ F, val F X) = ∏ u, R u (HorizontalNetwork.row V X u) := by
    calc
      _ = ∏ u, ∑ F, cell u (HorizontalNetwork.row V X u) F :=
        (Fintype.prod_sum (fun u F => cell u (HorizontalNetwork.row V X u) F)).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro F _
        by_cases h : Fits pr pc E B u F (HorizontalNetwork.row V X u)
        · simp only [cell,h,ite_true]; exact (ite_eq_left h).symm
        · simp only [cell,h,ite_false]; exact (ite_eq_right h).symm
  simp_rw [hv] at hdom
  apply hdom.trans (Real.le_sqrt_of_sq_le _)
  apply (HorizontalNetwork.pair_network_finner V R).trans
  exact Finset.prod_le_prod₀ (fun u _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun u _ => split_response_norm (P:=V) (pr u) (pc u) (E u) (B u) (κ u))
end Network
end EllipsoidFitting.Graph.HorizontalPins

end
