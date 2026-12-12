import graph.polynomial.vertical.rsc
import proof.lift.pattern_wrap
import proof.lift.pattern_traversal

/-!
# Rsc geometry

This module collects the following parts, each in its own section:

- `rsc_codes`: Finite forward and reverse fibers for an old-sample row edit
- `rsc_edits`: The Hermite energy cost of four row decorations
- `rsc_placement`: Physical locations of the edited row
- `rsc_transport`: Identification of actual pattern term labels with their physical edits
- `rsc_recover`: Recovery of a decorated labeling from its old labeling and four ports
- `rsc_support`: Occupied row and column labels of an edited Fourier table
- `rsc_fibers`: The forward and reverse dimension factors of labeled remainder terms
- `rsc_geometry`: Defect accounting on the physical forward and reverse edit codes
-/

/-! ## `rsc_codes` -/

section

/-! # Finite forward and reverse fibers for an old-sample row edit -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.DerivativeFourier

abbrev Edit (d m : ℕ) :=
  Fin m × Fin d × Fin d × Fin d × Fin d × (Fin 4 → Bool)

namespace Edit

variable {d m : ℕ}

def row (u : Edit d m) := u.1

def outerL (u : Edit d m) := u.2.1

def outerR (u : Edit d m) := u.2.2.1

def innerL (u : Edit d m) := u.2.2.2.1

def innerR (u : Edit d m) := u.2.2.2.2.1

def choices (u : Edit d m) := u.2.2.2.2.2

def ports (u : Edit d m) : Fin 4 → Fin d := ![outerL u,outerR u,innerL u,innerR u]

/-- The signed increment records the physical coordinate at each individual
raise or lowering. It suffices to recover the original table from the edit
and final table, even when ports coincide. -/
def delta (u : Edit d m) (r : Fin m) (c : Fin d) : ℤ :=
  if r = row u then ∑ t, if ports u t = c then PatternExpansion.choiceSign (choices u t) else 0
  else 0

end Edit

noncomputable def box {d m : ℕ} (R : Finset (Fin m)) (I J L Q : Finset (Fin d)) :
    Finset (Edit d m) := R ×ˢ I ×ˢ J ×ˢ L ×ˢ Q ×ˢ Finset.univ

theorem mem_box {d m : ℕ} (R : Finset (Fin m)) (I J L Q : Finset (Fin d)) (u : Edit d m) :
    u ∈ box R I J L Q ↔ u.row ∈ R ∧ u.outerL ∈ I ∧ u.outerR ∈ J ∧
      u.innerL ∈ L ∧ u.innerR ∈ Q := by simp [box,Edit.row,Edit.outerL,Edit.outerR,Edit.innerL,Edit.innerR]

theorem card_box {d m : ℕ} (R : Finset (Fin m)) (I J L Q : Finset (Fin d)) :
    (box R I J L Q).card = R.card * I.card * J.card * L.card * Q.card * 16 := by
  simp [box, mul_assoc]

abbrev Table (d m : ℕ) := Fin m → Fin d → ℤ

def editTarget {d m : ℕ} (z : FourierIndex d m × Edit d m) :
    Fin d × Fin d × Table d m := (z.2.outerL,z.2.outerR,fun r c => (z.1 r c).val + z.2.delta r c)

theorem reverse_injective {d m : ℕ} {z z' : FourierIndex d m × Edit d m}
    (ht : editTarget z = editTarget z') (hc : z.2 = z'.2) : z = z' := by
  apply Prod.ext _ hc
  funext r c
  apply Fin.ext
  have he := congrFun (congrFun (congrArg (fun p : Fin d × Fin d × Table d m => p.2.2) ht) r) c
  dsimp only [editTarget] at he
  rw [hc] at he
  omega

theorem card_forward_fiber {d m : ℕ} (E : Finset (FourierIndex d m × Edit d m))
    (F : FourierIndex d m) (B : Finset (Edit d m))
    (hB : ∀ z ∈ E, z.1 = F → z.2 ∈ B) :
    (E.filter fun z => z.1 = F).card ≤ B.card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro z hz
    exact hB z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  · intro z hz z' hz' he
    exact Prod.ext ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm) he

theorem card_reverse_fiber {d m : ℕ} (E : Finset (FourierIndex d m × Edit d m))
    (G : Fin d × Fin d × Table d m) (B : Finset (Edit d m))
    (hB : ∀ z ∈ E, editTarget z = G → z.2 ∈ B) :
    (E.filter fun z => editTarget z = G).card ≤ B.card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro z hz
    exact hB z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  · intro z hz z' hz' he
    exact reverse_injective ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm) he

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_edits` -/

section

/-! # The Hermite energy cost of four row decorations

Each raise or lower at degree at most five costs at most six times the
coordinate variance in squared, normalized Hermite coefficients. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape

noncomputable def rowMass (d : ℕ) {n : ℕ} (r : Fin n → ℕ) : ℝ := ∏ w, weight d (r w)

theorem weight_nonneg (d n : ℕ) : 0 ≤ weight d n := by unfold weight; positivity

private theorem weight_succ (d n : ℕ) : weight d (n+1) =
    ((n+1 : ℕ):ℝ) * (d : ℝ)⁻¹ * weight d n := by
  simp [weight, Nat.factorial_succ, pow_succ]
  ring

private theorem rowMass_edit {d n M : ℕ} (r : Fin n → ℕ) (x : Fin n) (b : Bool)
    (hM : r x + 1 ≤ M) :
    (if b then 1 else (r x : ℝ) / d)^2 *
      rowMass d (Function.update r x (if b then r x + 1 else r x - 1)) ≤
        (M:ℝ) * (d:ℝ)⁻¹ * rowMass d r := by
  let f := fun w : Fin n => weight d (r w)
  let z := if b then r x + 1 else r x - 1
  have ha : (fun w => weight d (Function.update r x z w)) = Function.update f x (weight d z) := by
    funext w
    by_cases h : w = x <;> simp [h, f]
  have hnew : rowMass d (Function.update r x z) =
      weight d z * ∏ w ∈ Finset.univ.erase x, f w := by
    unfold rowMass
    rw [show (∏ w, weight d (Function.update r x z w)) =
      ∏ w, (fun w => weight d (Function.update r x z w)) w from rfl, ha,
      Finset.prod_update_of_mem (Finset.mem_univ x)]
    rw [Finset.sdiff_singleton_eq_erase]
  have hold : rowMass d r = weight d (r x) * ∏ w ∈ Finset.univ.erase x, f w :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ x)).symm
  change _ * rowMass d (Function.update r x z) ≤ _
  rw [hnew, hold, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun w _ => weight_nonneg _ _)
  cases b with
  | true =>
    simp only [ite_true, one_pow, one_mul, z, weight_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)) (weight_nonneg _ _)
  | false =>
    simp only [Bool.false_eq_true, ite_false, z]
    generalize hn : r x = k at *
    cases k with
    | zero => simp [weight]; positivity
    | succ k =>
      simp only [Nat.add_sub_cancel, weight_succ]
      have hk : ((k+1:ℕ):ℝ) ≤ M := by exact_mod_cast (by omega : k+1 ≤ M)
      rw [show (((k+1 : ℕ):ℝ) / d)^2 * weight d k =
        ((k+1:ℕ):ℝ) * (d:ℝ)⁻¹ * (((k+1:ℕ):ℝ) * (d:ℝ)⁻¹ * weight d k) by
          rw [div_eq_mul_inv]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity))
        (mul_nonneg (by positivity) (weight_nonneg _ _))

theorem linCoeff_sq_rowMass {d n M : ℕ} (k : ℕ) (r : Fin n → ℕ)
    (D : Fin k → Fin n) (b : Fin k → Bool) (h : ∀ w, r w + k ≤ M) :
    (linCoeff d k r D b)^2 * rowMass d (linIndex k r D b) ≤
      ((M:ℝ) * (d:ℝ)⁻¹)^k * rowMass d r := by
  induction k generalizing r with
  | zero => simp [linCoeff, linIndex]
  | succ k ih =>
    let z := if b 0 then r (D 0) + 1 else r (D 0) - 1
    let R := Function.update r (D 0) z
    have hR w : R w + k ≤ M := by
      have := h w
      by_cases hw : w = D 0
      · subst w
        simp only [R, Function.update_self, z]
        split_ifs <;> omega
      · simp [R, hw]
        omega
    have hrec := ih R (Fin.tail D) (Fin.tail b) hR
    have hone := rowMass_edit r (D 0) (b 0) (show r (D 0) + 1 ≤ M by have := h (D 0); omega) (d:=d)
    simp only [linCoeff,linIndex]
    rw [mul_pow, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hrec (sq_nonneg _)).trans ?_
    rw [mul_left_comm, pow_succ ((M:ℝ) * (d:ℝ)⁻¹), mul_assoc]
    exact mul_le_mul_of_nonneg_left hone (pow_nonneg (mul_nonneg (Nat.cast_nonneg M) (inv_nonneg.mpr (Nat.cast_nonneg d))) k)

theorem four_edits_cost {d n : ℕ} (r : Fin n → ℕ) (D : Fin 4 → Fin n)
    (b : Fin 4 → Bool) (hr : ∀ w, r w ≤ 2) :
    (linCoeff d 4 r D b)^2 * rowMass d (linIndex 4 r D b) ≤
      (6 * (d:ℝ)⁻¹)^4 * rowMass d r := by
  exact linCoeff_sq_rowMass (M:=6) 4 r D b fun w => by have := hr w; omega

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_placement` -/

section

/-! # Physical locations of the edited row

Place natural-index tables at injective sample and coordinate labels.
The resulting Hermite factor and factorial norm agree with the two
symbolic graph products. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape
variable {d m n k : ℕ}

noncomputable def place (I : Fin n → Fin k → ℕ) (s : Fin n ↪ Fin m)
    (c : Fin k ↪ Fin d) (x : Fin m) (y : Fin d) : ℕ :=
  Function.extend s (fun u => Function.extend c (I u) (fun _ => 0) y) (fun _ => 0) x

@[simp] theorem place_apply (I : Fin n → Fin k → ℕ) (s : Fin n ↪ Fin m) (c : Fin k ↪ Fin d)
    (u : Fin n) (w : Fin k) : place I s c (s u) (c w) = I u w := by
  simp [place, s.injective.extend_apply, c.injective.extend_apply]

theorem place_away_row (I : Fin n → Fin k → ℕ) (s : Fin n ↪ Fin m) (c : Fin k ↪ Fin d)
    (x : Fin m) (hx : x ∉ Set.range s) (y : Fin d) : place I s c x y = 0 :=
  Function.extend_apply' _ _ _ hx

theorem place_away_col (I : Fin n → Fin k → ℕ) (s : Fin n ↪ Fin m) (c : Fin k ↪ Fin d)
    (x : Fin m) (y : Fin d) (hy : y ∉ Set.range c) : place I s c x y = 0 := by
  by_cases hx : x ∈ Set.range s
  · obtain ⟨u,rfl⟩ := hx
    simp only [place,s.injective.extend_apply]
    exact Function.extend_apply' _ _ _ hy
  · exact place_away_row I s c x hx y

theorem prod_place (I : Fin n → Fin k → ℕ) (s : Fin n ↪ Fin m) (c : Fin k ↪ Fin d)
    (v : Fin m → Fin d → ℕ → ℝ) (hv : ∀ i a, v i a 0 = 1) :
    (∏ i, ∏ a, v i a (place I s c i a)) = ∏ u, ∏ w, v (s u) (c w) (I u w) := by
  symm
  apply Fintype.prod_of_injective s s.injective
  · intro i hi
    apply Finset.prod_eq_one
    intro a _
    rw [place_away_row _ _ _ _ hi,hv]
  · intro u
    apply Fintype.prod_of_injective c c.injective
    · intro a ha
      rw [place_away_col _ _ _ _ _ ha,hv]
    · intro w
      rw [place_apply]

theorem basis_place (σ : BipartiteShape) (s : Fin σ.squares ↪ Fin m) (c : Fin σ.circles ↪ Fin d)
    (v : Fin m → Fin d → ℝ) : basis (place σ.index s c) v = σ.labelingWeight v s c :=
  prod_place σ.index s c (fun i a k => (sampleHermite d k).eval (v i a)) (by simp)

theorem mass_place (I : Fin n → Fin k → ℕ) (s : Fin n ↪ Fin m) (c : Fin k ↪ Fin d) :
    mass (place I s c) = ∏ u, rowMass d (I u) :=
  prod_place I s c (fun _ _ t => weight d t) (by simp [weight])

theorem place_eq_placedIndex (σ : BipartiteShape) (hσ : ∀ u w, σ.index u w ≤ 2)
    (s : Fin σ.squares ↪ Fin m) (c : Fin σ.circles ↪ Fin d) :
    place σ.index s c = fun i a => (σ.placedIndex hσ s c i a).val := by
  funext i a
  by_cases hi : i ∈ Set.range s
  · obtain ⟨u,rfl⟩ := hi
    by_cases ha : a ∈ Set.range c
    · obtain ⟨w,rfl⟩ := ha
      simp
    · rw [place_away_col _ _ _ _ _ ha, σ.placedIndex_eq_zero_of_not_mem_circleRange _ s c _ ha]
      rfl
  · rw [place_away_row _ _ _ _ hi, σ.placedIndex_eq_zero_of_not_mem_squareRange _ s c hi]
    rfl

theorem mass_input {F : FourierIndex d m} : mass (fun i a => (F i a).val) = fourierWeight F := by
  simp [mass, fourierWeight,weight,one_div]

theorem normalized_term_of_degree {M : ℕ} {σ : BipartiteShape} (t : Fin σ.squares) (D : Fin 4 → Fin σ.circles)
    (b : Fin 4 → Bool) (h : ∀ w, σ.index t w+4 ≤ M) (s : Fin σ.squares ↪ Fin m)
    (c : Fin σ.circles ↪ Fin d) :
    (linCoeff d 4 (σ.index t) D b)^2 *
      mass (place (σ.setRow t (linIndex 4 (σ.index t) D b)).index s c) ≤
      ((M:ℝ) * (d:ℝ)⁻¹)^4 * mass (place σ.index s c) := by
  let R := linIndex 4 (σ.index t) D b
  let I := fun (u : Fin σ.squares) (w : Fin σ.circles) => if u = t then R w else σ.index u w
  change _ * mass (place I s c) ≤ _ * mass (place σ.index s c)
  rw [mass_place I s c, mass_place σ.index s c,
    ← Finset.mul_prod_erase Finset.univ (fun u => rowMass d (I u)) (Finset.mem_univ t),
    ← Finset.mul_prod_erase Finset.univ (fun u => rowMass d (σ.index u)) (Finset.mem_univ t)]
  have hsame : (∏ u ∈ Finset.univ.erase t, rowMass d (I u)) =
        ∏ u ∈ Finset.univ.erase t, rowMass d (σ.index u) := by
    apply Finset.prod_congr rfl
    intro u hu
    simp [I, (Finset.mem_erase.mp hu).1]
  rw [hsame,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun u _ =>
    Finset.prod_nonneg fun _ _ => weight_nonneg _ _)
  simpa [I,R] using linCoeff_sq_rowMass (d:=d) 4 (σ.index t) D b h

theorem normalized_term {σ : BipartiteShape} (t : Fin σ.squares) (D : Fin 4 → Fin σ.circles)
    (b : Fin 4 → Bool) (h : ∀ w, σ.index t w ≤ 2) (s : Fin σ.squares ↪ Fin m)
    (c : Fin σ.circles ↪ Fin d) :
    (linCoeff d 4 (σ.index t) D b)^2 *
      mass (place (σ.setRow t (linIndex 4 (σ.index t) D b)).index s c) ≤
      (6 * (d:ℝ)⁻¹)^4 * mass (place σ.index s c) :=
  normalized_term_of_degree (M:=6) t D b (fun w => by have := h w;omega) s c

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_transport` -/

section

/-! # Identification of actual pattern term labels with their physical edits -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion
variable {d m : ℕ} (σ : BipartiteShape) (π : Pattern σ)

def srcRows : Fin σ.squares ↪ Fin (decorated σ π).shape.squares where
  toFun := liftSquare σ π
  inj' := by intro a b h; apply Fin.ext; have he := congrArg Fin.val h; simp [liftSquare] at he; exact he

def srcCols : Fin σ.circles ↪ Fin (decorated σ π).shape.circles where
  toFun := liftCircle σ π
  inj' := by intro a b h; apply Fin.ext; have he := congrArg Fin.val h; simp [liftCircle] at he; exact he

variable (s : Fin (decorated σ π).shape.squares ↪ Fin m)
  (c : Fin (decorated σ π).shape.circles ↪ Fin d)

def sourceRows := (srcRows σ π).trans s

def sourceCols := (srcCols σ π).trans c

theorem place_decorated :
    place (decorated σ π).shape.index s c = place σ.index (sourceRows σ π s) (sourceCols σ π c) := by
  funext i a
  by_cases hi : i ∈ Set.range s
  · obtain ⟨u,rfl⟩ := hi
    by_cases ha : a ∈ Set.range c
    · obtain ⟨w,rfl⟩ := ha
      rw [place_apply]
      rcases lt_freshSquares_or_eq_liftSquare σ π u with hu | ⟨u',rfl⟩
      · rw [decorated_index_eq_zero_of_fresh_square _ _ _ _ hu]
        symm
        apply place_away_row
        rintro ⟨z,hz⟩
        have he := congrArg Fin.val (s.injective hz)
        change z.val + freshSquares π = u.val at he
        omega
      rcases lt_freshCircles_or_eq_liftCircle σ π w with hw | ⟨w',rfl⟩
      · rw [decorated_index_eq_zero_of_fresh_circle _ _ _ _ hw]
        symm
        apply place_away_col
        rintro ⟨z,hz⟩
        have he := congrArg Fin.val (c.injective hz)
        change z.val + freshCircles π = w.val at he
        omega
      exact (decorated_index_lift σ π u' w').trans (place_apply σ.index _ _ u' w').symm
    · rw [place_away_col _ _ _ _ _ ha, place_away_col]
      rintro ⟨w,rfl⟩
      exact ha ⟨_,rfl⟩
  · rw [place_away_row _ _ _ _ hi, place_away_row]
    rintro ⟨u,rfl⟩
    exact hi ⟨_,rfl⟩

def physicalEdit (b : Fin 4 → Bool) : Edit d m :=
  let U := decorated σ π
  (s U.sq,c (U.dec 0),c (U.dec 1),c (U.dec 2),c (U.dec 3),b)

theorem physical_ports (b : Fin 4 → Bool) (i : Fin 4) :
    (physicalEdit σ π s c b).ports i = c ((decorated σ π).dec i) := by
  fin_cases i <;> rfl

theorem physical_increment (b : Fin 4 → Bool) (hv : TermValid σ π b) (i : Fin m) (a : Fin d) :
    (place (termRaw σ π b).index s c i a : ℤ) =
      place (decorated σ π).shape.index s c i a + (physicalEdit σ π s c b).delta i a := by
  let U := decorated σ π
  change (place (fun u w => if u = U.sq then termRow σ π b w else U.shape.index u w) s c i a : ℤ) =
    place U.shape.index s c i a + _
  by_cases hi : i ∈ Set.range s
  · obtain ⟨u,rfl⟩ := hi
    by_cases ha : a ∈ Set.range c
    · obtain ⟨w,rfl⟩ := ha
      rw [place_apply,place_apply]
      by_cases hu : u = U.sq
      · subst u
        rw [ite_eq_left rfl]
        simp only [Edit.delta,physical_ports]
        change _ = _ + (if s U.sq = s U.sq then _ else _)
        rw [ite_eq_left rfl]
        simp only [c.injective.eq_iff]
        exact linIndex_eq_add_sum_of_valid 4 _ _ b hv w
      · rw [ite_eq_right hu]
        have hn : s u ≠ (physicalEdit σ π s c b).row := fun h => hu (s.injective h)
        simp [Edit.delta,hn]
    · rw [place_away_col _ _ _ _ _ ha,place_away_col _ _ _ _ _ ha]
      simp only [Nat.cast_zero,zero_add,Edit.delta,physical_ports]
      split_ifs
      · symm
        exact Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => ha ⟨_,h⟩)
      · rfl
  · rw [place_away_row _ _ _ _ hi,place_away_row _ _ _ _ hi]
    have hn : i ≠ (physicalEdit σ π s c b).row := fun h => hi ⟨_, h.symm⟩
    simp [Edit.delta,hn]

theorem physical_target (hσ : ∀ u w, σ.index u w ≤ 2) (b : Fin 4 → Bool) (hv : TermValid σ π b) :
    editTarget (σ.placedIndex hσ (sourceRows σ π s) (sourceCols σ π c), physicalEdit σ π s c b) =
      (c (termRaw σ π b).left, c (termRaw σ π b).right,
        fun i a => (place (termRaw σ π b).index s c i a : ℤ)) := by
  have hb := decorated_boundary_eq_dec σ π
  refine Prod.ext (congrArg c hb.1.symm) (Prod.ext (congrArg c hb.2.symm) ?_)
  funext i a
  have h := physical_increment σ π s c b hv i a
  rw [place_decorated, place_eq_placedIndex _ hσ] at h
  exact h.symm

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_recover` -/

section

/-! # Recovery of a decorated labeling from its old labeling and four ports -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion

variable {d m : ℕ} (σ : BipartiteShape)

noncomputable def previous {α β : Type*} (s : α ↪ β) (i : β) : Option α :=
  if h : i ∈ Set.range s then some h.choose else none

theorem previous_apply {α β : Type*} (s : α ↪ β) (x : α) : previous s (s x) = some x := by
  have h : s x ∈ Set.range s := ⟨x,rfl⟩
  rw [previous,dite_eq_left h]
  exact congrArg some (s.injective h.choose_spec)

theorem previous_fresh {α β : Type*} (s : α ↪ β) (i : β) (h : i ∉ Set.range s) :
    previous s i = none := dite_eq_right h

theorem previous_composed {α β γ : Type*} (s : α ↪ β) (h : β ↪ γ) (x : β) :
    previous (s.trans h) (h x) = previous s x := by
  by_cases hx : x ∈ Set.range s
  · obtain ⟨y, rfl⟩ := hx
    exact (previous_apply (s.trans h) y).trans (previous_apply s y).symm
  · rw [previous_fresh _ _ hx,previous_fresh]
    rintro ⟨y,hy⟩
    exact hx ⟨y,h.injective hy⟩

theorem previous_pattern (π : Pattern σ) (s : Fin (decorated σ π).shape.squares ↪ Fin m)
    (c : Fin (decorated σ π).shape.circles ↪ Fin d) (b : Fin 4 → Bool) :
    let u := physicalEdit σ π s c b
    (previous (sourceRows σ π s) u.row, previous (sourceCols σ π c) u.outerL,
      previous (sourceCols σ π c) u.outerR) = π := by
  dsimp only [physicalEdit,Edit.row,Edit.outerL,Edit.outerR,sourceRows,sourceCols]
  simp only [previous_composed]
  have rr (p : Pattern σ) (z : Fin (decorated σ p).shape.squares) (hz : z.val < freshSquares p) :
      previous (srcRows σ p) z = none := by
    apply previous_fresh
    rintro ⟨y,hy⟩
    have he := congrArg Fin.val hy
    change y.val + freshSquares p = z.val at he
    omega
  have cc (p : Pattern σ) (z : Fin (decorated σ p).shape.circles) (hz : z.val < freshCircles p) :
      previous (srcCols σ p) z = none := by
    apply previous_fresh
    rintro ⟨y,hy⟩
    have he := congrArg Fin.val hy
    change y.val + freshCircles p = z.val at he
    omega
  rcases π with ⟨_ | t, _ | x, _ | y⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    dsimp only [Prod.fst,Prod.snd] <;>
    first
    | exact previous_apply _ _
    | (apply rr; change 0 < 1; decide)
    | (apply cc; first | (change 0 < 1; decide) | (change 0 < 2; decide) | (change 1 < 2; decide))

abbrev DecorLabels (d m : ℕ) :=
  Σ π : Pattern σ, (Fin 4 → Bool) × (decorated σ π).shape.Labeling d m

def packed (x : DecorLabels σ d m) : σ.Labeling d m × Edit d m :=
  ((sourceRows σ x.1 x.2.2.1,sourceCols σ x.1 x.2.2.2),
    physicalEdit σ x.1 x.2.2.1 x.2.2.2 x.2.1)

theorem packed_injective : Function.Injective (packed (d:=d) (m:=m) σ) := by
  rintro ⟨p,b,s,c⟩ ⟨p',b',s',c'⟩ he
  have hrow := congrArg (fun x : σ.Labeling d m × Edit d m => x.1.1) he
  have hcol := congrArg (fun x : σ.Labeling d m × Edit d m => x.1.2) he
  have hu := congrArg Prod.snd he
  change sourceRows σ p s = sourceRows σ p' s' at hrow
  change sourceCols σ p c = sourceCols σ p' c' at hcol
  change physicalEdit σ p s c b = physicalEdit σ p' s' c' b' at hu
  have hp := previous_pattern σ p s c b
  dsimp only at hp
  rw [hrow, hcol, hu, previous_pattern] at hp
  subst p'
  have hb : b = b' := congrArg Edit.choices hu
  subst b'
  have hs : s = s' := by
    apply Function.Embedding.ext
    intro a
    rcases lt_freshSquares_or_eq_liftSquare σ p a with hf | ⟨u,rfl⟩
    · rw [eq_sq_of_lt_freshSquares _ _ _ hf]
      exact congrArg Edit.row hu
    · exact DFunLike.congr_fun hrow u
  have hc : c = c' := by
    apply Function.Embedding.ext
    intro a
    rcases lt_freshCircles_or_eq_liftCircle σ p a with hf | ⟨w,rfl⟩
    · obtain ⟨t,rfl⟩ := exists_eq_dec_of_lt_freshCircles _ _ _ hf
      simpa only [physical_ports] using congrArg (fun e : Edit d m => e.ports t) hu
    · exact DFunLike.congr_fun hcol w
  subst s' c'
  rfl

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_support` -/

section

/-! # Occupied row and column labels of an edited Fourier table -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion

variable {d m : ℕ}

noncomputable def rows (G : Table d m) : Finset (Fin m) := Finset.univ.filter fun r => ∃ c, G r c ≠ 0
noncomputable def cols (G : Table d m) : Finset (Fin d) := Finset.univ.filter fun c => ∃ r, G r c ≠ 0
noncomputable def colsWith (G : Fin d × Fin d × Table d m) := insert G.1 (insert G.2.1 (cols G.2.2))
def inputTable (F : FourierIndex d m) : Table d m := fun r c => (F r c).val

section Graph
variable (σ : BipartiteShape) (s : Fin σ.squares ↪ Fin m) (c : Fin σ.circles ↪ Fin d)

noncomputable def placement : Table d m := fun x y => place σ.index s c x y

theorem rows_placement : rows (placement σ s c) = σ.keptSquares.map s := by
  ext x
  simp only [rows,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,keptSquares]
  by_cases h : x ∈ Set.range s
  · obtain ⟨u,rfl⟩ := h
    simp [s.injective.eq_iff]
    constructor
    · rintro ⟨a,ha⟩
      by_cases hc : a ∈ Set.range c
      · obtain ⟨w,rfl⟩ := hc
        exact ⟨w, by simpa [placement] using ha⟩
      exact False.elim (ha (by simp [placement,place_away_col _ _ _ _ _ hc]))
    · rintro ⟨w,hw⟩
      exact ⟨c w, by simpa [placement] using hw⟩
  · constructor
    · rintro ⟨a,ha⟩
      exact False.elim (ha (by simp [placement,place_away_row _ _ _ _ h]))
    · rintro ⟨u,_,hu⟩
      exact False.elim (h ⟨u,hu⟩)

theorem cols_placement : colsWith (c σ.left,c σ.right,placement σ s c) = σ.keptCircles.map c := by
  ext y
  simp only [colsWith,Finset.mem_insert,cols,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_map,keptCircles]
  by_cases h : y ∈ Set.range c
  · obtain ⟨w,rfl⟩ := h
    simp [c.injective.eq_iff]
    have h : (∃ x, placement σ s c x (c w) ≠ 0) ↔ ∃ u, σ.index u w ≠ 0 := by
      constructor
      · rintro ⟨x,hx⟩
        by_cases hs : x ∈ Set.range s
        · obtain ⟨u,rfl⟩ := hs
          exact ⟨u,by simpa [placement] using hx⟩
        exact False.elim (hx (by simp [placement,place_away_row _ _ _ _ hs]))
      · rintro ⟨u,hu⟩
        exact ⟨s u,by simpa [placement] using hu⟩
    rw [h]
    tauto
  · constructor
    · rintro (hl | hr | ⟨x,hx⟩)
      · exact False.elim (h ⟨_,hl.symm⟩)
      · exact False.elim (h ⟨_,hr.symm⟩)
      · exact False.elim (hx (by simp [placement,place_away_col _ _ _ _ _ h]))
    · rintro ⟨w,_,hw⟩
      exact False.elim (h ⟨_,hw⟩)

theorem rows_card : (rows (placement σ s c)).card ≤ σ.squares := by
  rw [rows_placement,Finset.card_map]
  exact Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _)

theorem cols_card : (colsWith (c σ.left,c σ.right,placement σ s c)).card ≤ σ.circles := by
  rw [cols_placement,Finset.card_map]
  exact Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _)

theorem active_rows (ha : ∀ u, ∃ w, σ.index u w ≠ 0) (u : Fin σ.squares) :
    s u ∈ rows (placement σ s c) := by
  rw [rows_placement]
  exact Finset.mem_map.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha u⟩,rfl⟩

theorem active_cols (ha : ∀ w, ∃ u, σ.index u w ≠ 0) (w : Fin σ.circles) :
    c w ∈ cols (placement σ s c) := by
  obtain ⟨u,hu⟩ := ha w
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s u,by simpa [placement] using hu⟩
end Graph

theorem input_placement (σ : BipartiteShape) (h : ∀ u w, σ.index u w ≤ 2)
    (s : Fin σ.squares ↪ Fin m) (c : Fin σ.circles ↪ Fin d) :
    inputTable (σ.placedIndex h s c) = placement σ s c := by
  funext x y
  exact (congrArg (fun f : Fin m → Fin d → ℕ => ((f x y : ℕ) : ℤ)) (place_eq_placedIndex σ h s c)).symm

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_fibers` -/

section

/-! # The forward and reverse dimension factors of labeled remainder terms -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier

variable {d m : ℕ}

abbrev Mask := Bool × Bool × Bool × Bool

namespace Mask

def newL (h : Mask) := h.1
def newR (h : Mask) := h.2.1
def lostL (h : Mask) := h.2.2.1
def lostR (h : Mask) := h.2.2.2
def bit (b : Bool) : ℕ := if b then 1 else 0
def forward (h : Mask) := bit h.newL + bit h.newR
def reverse (h : Mask) := bit h.lostL + bit h.lostR
end Mask

noncomputable def select (b : Bool) (C : Finset (Fin d)) := if b then Finset.univ else C

private theorem card_select {N : ℕ} (hN : 1 ≤ N) (b : Bool) (C : Finset (Fin d)) (hc : C.card ≤ N) :
    (select b C).card ≤ N * d^(Mask.bit b) := by
  cases b
  · simpa [select,Mask.bit] using hc
  · simpa [select,Mask.bit] using Nat.mul_le_mul_right d hN

noncomputable def forwardBox (h : Mask) (F : FourierIndex d m) :=
  let C := cols (inputTable F)
  box (rows (inputTable F)) (select h.newL C) (select h.newR C) C C

noncomputable def reverseBox (h : Mask) (G : Fin d × Fin d × Table d m) :=
  let C := colsWith G
  box (rows G.2.2) {G.1} {G.2.1} (select h.lostL C) (select h.lostR C)

theorem card_forwardBox {N : ℕ} (hN : 1 ≤ N) (h : Mask) (F : FourierIndex d m)
    (hr : (rows (inputTable F)).card ≤ N) (hc : (cols (inputTable F)).card ≤ N) :
    (forwardBox h F).card ≤ 16*N^5*d^h.forward := by
  rw [forwardBox,card_box]
  refine (Nat.mul_le_mul_right 16 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul hr (card_select hN _ _ hc)) (card_select hN _ _ hc)) hc) hc)).trans_eq ?_
  unfold Mask.forward
  rw [pow_add]
  ring

theorem card_reverseBox {N : ℕ} (hN : 1 ≤ N) (h : Mask) (G : Fin d × Fin d × Table d m)
    (hr : (rows G.2.2).card ≤ N) (hc : (colsWith G).card ≤ N) :
    (reverseBox h G).card ≤ 16*N^3*d^h.reverse := by
  rw [reverseBox,card_box]
  simp only [Finset.card_singleton, mul_one]
  refine (Nat.mul_le_mul_right 16 (Nat.mul_le_mul (Nat.mul_le_mul hr
    (card_select hN _ _ hc)) (card_select hN _ _ hc))).trans_eq ?_
  unfold Mask.reverse
  rw [pow_add]
  ring

theorem card_fiber_price {N : ℕ} (hd : 1 ≤ d) (h : Mask) (H : h.forward + h.reverse ≤ 2) :
    (16*N^5*d^h.forward) * (16*N^3*d^h.reverse) ≤ 256*N^8*d^2 := by
  calc _ = 256*N^8*d^(h.forward+h.reverse) := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd H)

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_geometry` -/

section

/-! # Defect accounting on the physical forward and reverse edit codes -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion

variable {d m : ℕ} (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)

noncomputable def editMask : Mask :=
  (π.2.1.isNone,π.2.2.isNone,decide ((decorated σ π).dec 2 ∉ (termRaw σ π b).keptCircles),
    decide ((decorated σ π).dec 3 ∉ (termRaw σ π b).keptCircles))

theorem innerPorts : (decorated σ π).dec 2 = liftCircle σ π σ.left ∧
    (decorated σ π).dec 3 = liftCircle σ π σ.right := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩ <;> exact ⟨rfl,rfl⟩

theorem mask_forward : (editMask σ π b).forward = freshCircles π := by
  rcases π with ⟨a,_ | x,_ | y⟩ <;> rfl

theorem mask_reverse (hne : σ.left ≠ σ.right) : (editMask σ π b).reverse ≤ removedCircles σ π b := by
  let T := (termRaw σ π b).keptCircles
  let L := (decorated σ π).dec 2
  let R := (decorated σ π).dec 3
  have hne' : L ≠ R := by
    have hp := innerPorts σ π
    exact fun he => hne ((srcCols σ π).injective (hp.1.symm.trans (he.trans hp.2)))
  let X : Finset (Fin (termRaw σ π b).circles) := {L,R}
  have H : (X \ T).card ≤ (Finset.univ \ T).card := Finset.card_le_card
    (Finset.sdiff_subset_sdiff_left T (Finset.subset_univ X))
  have Hcard : (Finset.univ \ T).card = removedCircles σ π b := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T)]
    simp [removedCircles,T]
  rw [← Hcard]
  apply le_trans _ H
  change (if decide (L ∉ T) then 1 else 0) + (if decide (R ∉ T) then 1 else 0) ≤ _
  have hLX : L ∈ X := Finset.mem_insert_self L {R}
  have hRX : R ∈ X := Finset.mem_insert_of_mem (Finset.mem_singleton_self R)
  by_cases hL : L ∈ T <;> by_cases hR : R ∈ T <;>
    simp only [hL,hR,not_true_eq_false,not_false_eq_true,decide_false,decide_true,
      Bool.false_eq_true,ite_false,ite_true,zero_add,add_zero,zero_le]
  · exact Finset.card_pos.mpr ⟨R,Finset.mem_sdiff.mpr ⟨hRX,hR⟩⟩
  · exact Finset.card_pos.mpr ⟨L,Finset.mem_sdiff.mpr ⟨hLX,hL⟩⟩
  · calc 1+1 = X.card := (Finset.card_pair hne').symm
      _ ≤ (X \ T).card := Finset.card_le_card fun x hx => Finset.mem_sdiff.mpr ⟨hx,fun hxT => by
          rcases Finset.mem_insert.mp hx with h | h
          · exact hL (h ▸ hxT)
          · exact hR (Finset.mem_singleton.mp h ▸ hxT)⟩

variable (s : Fin (decorated σ π).shape.squares ↪ Fin m)
  (c : Fin (decorated σ π).shape.circles ↪ Fin d)

theorem forward_member (hσ : ∀ u w, σ.index u w ≤ 2) (ha : GeometricWord.Admissible σ)
    (hold : π.1 ≠ none) :
    physicalEdit σ π s c b ∈ forwardBox (editMask σ π b)
      (σ.placedIndex hσ (sourceRows σ π s) (sourceCols σ π c)) := by
  rw [forwardBox,mem_box,input_placement]
  let S := sourceRows σ π s
  let C := sourceCols σ π c
  let u := physicalEdit σ π s c b
  have H := previous_pattern σ π s c b
  dsimp only at H
  have occ {A B : Type} (e : A ↪ B) (x : B) {y : A} (h : previous e x = some y) : e y = x := by
    by_cases hx : x ∈ Set.range e
    · obtain ⟨z,rfl⟩ := hx
      rw [previous_apply] at h
      exact congrArg e (Option.some.inj h).symm
    rw [previous_fresh _ _ hx] at h
    contradiction
  have R : previous S u.row = π.1 := congrArg Prod.fst H
  obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp hold
  have row : u.row ∈ rows (placement σ S C) := (occ S _ (R.trans ht)) ▸ active_rows σ S C ha.square_active t
  have inner := innerPorts σ π
  have hL : u.innerL = C σ.left := congrArg c inner.1
  have hR : u.innerR = C σ.right := congrArg c inner.2
  have sel (o : Option (Fin σ.circles)) (x : Fin d) (h : previous C x = o) :
      x ∈ select o.isNone (cols (placement σ S C)) := by
    cases o with
    | none => simp [select]
    | some y => simpa [select,← occ C _ h] using active_cols σ S C ha.circle_active y
  exact ⟨row,sel _ _ (congrArg (fun z : Pattern σ => z.2.1) H),
    sel _ _ (congrArg (fun z : Pattern σ => z.2.2) H),
    hL ▸ active_cols σ S C ha.circle_active _,hR ▸ active_cols σ S C ha.circle_active _⟩

theorem reverse_member (hσ : ∀ u w, σ.index u w ≤ 2) (hv : TermValid σ π b)
    (hr : removedSquares σ π b = 0) :
    let u := physicalEdit σ π s c b
    u ∈ reverseBox (editMask σ π b)
      (editTarget (σ.placedIndex hσ (sourceRows σ π s) (sourceCols σ π c),u)) := by
  dsimp only
  rw [physical_target σ π s c hσ b hv]
  let T := termRaw σ π b
  let G := (c T.left,c T.right,placement T s c)
  change physicalEdit σ π s c b ∈ reverseBox _ G
  rw [reverseBox,mem_box]
  have hrow : T.keptSquares = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ T.keptSquares
    change T.squares - T.keptSquares.card = 0 at hr
    rw [Fintype.card_fin] at hle ⊢
    omega
  have hrow' : s (decorated σ π).sq ∈ rows G.2.2 := by
    change _ ∈ rows (placement T s c)
    rw [rows_placement T s c,hrow]
    exact Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have hcol (w : Fin (decorated σ π).shape.circles) :
      c w ∈ select (decide (w ∉ (termRaw σ π b).keptCircles)) (colsWith G) := by
    by_cases hw : w ∈ (termRaw σ π b).keptCircles
    · simp only [hw,not_true_eq_false,decide_false,select,Bool.false_eq_true,ite_false]
      change _ ∈ colsWith (c T.left,c T.right,placement T s c)
      exact (cols_placement T s c).symm ▸ Finset.mem_map.mpr ⟨w,hw,rfl⟩
    · simp [hw,select]
  have hb := decorated_boundary_eq_dec σ π
  exact ⟨hrow',Finset.mem_singleton.mpr (congrArg c hb.1.symm),
    Finset.mem_singleton.mpr (congrArg c hb.2.symm),hcol ((decorated σ π).dec 2),
    hcol ((decorated σ π).dec 3)⟩

end EllipsoidFitting.Graph.DerivativeFourier

end
