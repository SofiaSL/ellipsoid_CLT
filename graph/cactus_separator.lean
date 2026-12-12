import graph.parent_pairs
import graph.hermite_geometry

/-! # Weighted two-color separators of the concrete cactus graphs

The proof uses parity, rather than a case split over the cycles. Every square
has Fourier degree four. Internal circles have Fourier degree two, and the
two boundary circles meet the same root. If no square is mixed, a double
count modulo two shows that the number of mixed circles is even.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
namespace FramedShape

def rowDegree (τ : FramedShape) (s : ℕ) : ℕ :=
  ∑ c : Fin (τ.interior + 2), τ.edge s c

def DegreeFourRows (τ : FramedShape) : Prop :=
  ∀ s, s < τ.squares → τ.rowDegree s = 4

theorem leaf_degreeFourRows : leaf.DegreeFourRows := by
  intro s hs
  have hs0 : s = 0 := by change s < 1 at hs; omega
  subst s
  decide

theorem wrap_degreeFourRows {τ : FramedShape} (hτ : τ.DegreeFourRows) :
    τ.wrap.DegreeFourRows := by
  intro s hs
  change s < τ.squares + 1 at hs
  by_cases hz : s = 0
  · subst s
    change (∑ c : Fin (τ.interior + 4), if (c : ℕ) < 4 then 1 else 0) = 4
    rw [sum_fin_add_two (τ.interior + 2) (fun c => if c < 4 then 1 else 0),
      sum_fin_add_two τ.interior (fun c => if c + 2 < 4 then 1 else 0)]
    have hz (c : Fin τ.interior) : ¬(c : ℕ) + 2 + 2 < 4 := by omega
    simp [hz]
  · have hs' : s - 1 < τ.squares := by omega
    have h := hτ (s - 1) hs'
    change (∑ c : Fin (τ.interior + 4), _) = 4
    rw [sum_fin_add_two (τ.interior + 2)]
    simpa [wrap, value, hz, rowDegree, hs'] using h

private theorem join_rowDegree_left (τ σ : FramedShape) (s : ℕ) (hs : s < τ.squares) :
    (join τ σ).rowDegree s = τ.rowDegree s := by
  unfold rowDegree
  change (∑ c : Fin (τ.interior + σ.interior + 3), _) = _
  rw [sum_fin_add_three_split τ.interior σ.interior,
    sum_fin_add_two τ.interior]
  have h0 : (join τ σ).edge s 0 = τ.edge s 0 := by simp [join, value, hs]
  have h1 : (join τ σ).edge s 1 = 0 := by simp [join, hs]
  have h2 : (join τ σ).edge s 2 = τ.edge s 1 := by simp [join, value, hs]
  have hleft (c : Fin τ.interior) : (join τ σ).edge s (c + 3) = τ.edge s (c + 2) := by
    have hc := c.isLt
    simp [join, hs, value, show (c : ℕ) + 3 ≠ 2 by omega, show 3 ≤ (c : ℕ) + 3 by omega,
      show (c : ℕ) + 3 < τ.interior + 3 by omega,
      show (c : ℕ) + 3 - 1 = (c : ℕ) + 2 by omega,
      show (c : ℕ) + 2 < τ.interior + 2 by omega]
  have hright (c : Fin σ.interior) : (join τ σ).edge s (τ.interior + c + 3) = 0 := by
    simp [join, hs, show τ.interior + (c : ℕ) + 3 ≠ 2 by omega]
  simp only [h0, h1, h2, hleft, hright]
  simp

private theorem join_rowDegree_right (τ σ : FramedShape) (s : ℕ) (hs : s < σ.squares) :
    (join τ σ).rowDegree (τ.squares + s) = σ.rowDegree s := by
  unfold rowDegree
  change (∑ c : Fin (τ.interior + σ.interior + 3), _) = _
  rw [sum_fin_add_three_split τ.interior σ.interior,
    sum_fin_add_two σ.interior]
  have hs' : ¬τ.squares + s < τ.squares := by omega
  have h0 : (join τ σ).edge (τ.squares + s) 0 = 0 := by simp [join, hs']
  have h1 : (join τ σ).edge (τ.squares + s) 1 = σ.edge s 1 := by
    simp [join, value, hs', hs]
  have h2 : (join τ σ).edge (τ.squares + s) 2 = σ.edge s 0 := by
    simp [join, value, hs', hs]
  have hleft (c : Fin τ.interior) : (join τ σ).edge (τ.squares + s) (c + 3) = 0 := by
    have hc := c.isLt
    simp [join, hs', show (c : ℕ) + 3 ≠ 1 by omega,
      show (c : ℕ) + 3 ≠ 2 by omega, show ¬τ.interior + 3 ≤ (c : ℕ) + 3 by omega]
  have hright (c : Fin σ.interior) :
      (join τ σ).edge (τ.squares + s) (τ.interior + c + 3) = σ.edge s (c + 2) := by
    have hc := c.isLt
    simp [join, value, hs', hs, show τ.interior + (c : ℕ) + 3 ≠ 1 by omega,
      show τ.interior + (c : ℕ) + 3 ≠ 2 by omega,
      show τ.interior + 3 ≤ τ.interior + (c : ℕ) + 3 by omega,
      show τ.interior + (c : ℕ) + 3 - (τ.interior + 1) = (c : ℕ) + 2 by omega,
      show (c : ℕ) + 2 < σ.interior + 2 by omega]
  simp only [h0, h1, h2, hleft, hright]
  simp [Nat.add_comm]

theorem join_degreeFourRows {τ σ : FramedShape}
    (hτ : τ.DegreeFourRows) (hσ : σ.DegreeFourRows) : (join τ σ).DegreeFourRows := by
  intro s hs
  change s < τ.squares + σ.squares at hs
  by_cases hleft : s < τ.squares
  · rw [join_rowDegree_left τ σ s hleft]
    exact hτ s hleft
  · have hs' : s - τ.squares < σ.squares := by omega
    have he : τ.squares + (s - τ.squares) = s := by omega
    rw [← he, join_rowDegree_right τ σ (s - τ.squares) hs']
    exact hσ _ hs'

theorem chain_degreeFourRows (ts : List FramedShape)
    (h : ∀ τ ∈ ts, τ.DegreeFourRows) : (chain ts).DegreeFourRows := by
  match ts with
  | [] => intro s hs; exact (Nat.not_lt_zero s hs).elim
  | [τ] => exact h τ (by simp)
  | τ :: σ :: ts =>
    exact join_degreeFourRows (h τ (by simp))
      (chain_degreeFourRows (σ :: ts) (by intro q hq; exact h q (by simp [hq])))
termination_by ts.length

theorem terminal_degreeFourRows (ts : List FramedShape)
    (h : ∀ τ ∈ ts, τ.DegreeFourRows) : (terminal ts).DegreeFourRows := by
  cases ts with
  | nil => exact leaf_degreeFourRows
  | cons τ ts => exact wrap_degreeFourRows (chain_degreeFourRows (τ :: ts) h)

theorem stem_degreeFourRows (l : ℕ) {τ : FramedShape} (hτ : τ.DegreeFourRows) :
    (stem l τ).DegreeFourRows := by
  induction l with
  | zero => exact hτ
  | succ l ih => exact wrap_degreeFourRows ih

end FramedShape

namespace Cactus
open Quantitative

theorem encode_degreeFourRows (t : DerivationTree) : (encode t).DegreeFourRows := by
  match t with
  | .node l ts =>
    rw [encode]
    apply FramedShape.stem_degreeFourRows
    apply FramedShape.terminal_degreeFourRows
    intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact encode_degreeFourRows u
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

theorem encode_row_sum (t : DerivationTree) (s : Fin (encode t).squares) :
    (∑ c : Fin (encode t).toShape.circles, (encode t).toShape.index s c) = 4 :=
  encode_degreeFourRows t s s.isLt

end Cactus

namespace CactusSeparatorProof

def ColorMixed {ι : Type*} (w : ι → ℕ) (b : ι → Bool) : Prop :=
  ∃ i j, 0 < w i ∧ 0 < w j ∧ b i ≠ b j

def colorSum {ι : Type*} [Fintype ι] (w : ι → ℕ) (b : ι → Bool) : ℕ :=
  ∑ i, if b i then w i else 0

theorem colorSum_complement {ι : Type*} [Fintype ι] (w : ι → ℕ) (b : ι → Bool) :
    colorSum w b + colorSum w (fun i => !b i) = ∑ i, w i := by
  unfold colorSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hbi : b i <;> simp [hbi]

theorem colorSum_eq_zero_or_total {ι : Type*} [Fintype ι] (w : ι → ℕ) (b : ι → Bool)
    (h : ¬ColorMixed w b) : colorSum w b = 0 ∨ colorSum w b = ∑ i, w i := by
  classical
  by_cases hex : ∃ i, 0 < w i
  · obtain ⟨i, hi⟩ := hex
    have hc (j : ι) (hj : 0 < w j) : b j = b i := by
      by_contra hne
      exact h ⟨j, i, hj, hi, hne⟩
    cases hbi : b i with
    | false =>
      left
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : 0 < w j
      · simp [hc j hj, hbi]
      · have hz : w j = 0 := by omega
        simp [hz]
    | true =>
      right
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : 0 < w j
      · simp [hc j hj, hbi]
      · have hz : w j = 0 := by omega
        simp [hz]
  · left
    apply Finset.sum_eq_zero
    intro i _
    have hz : w i = 0 := by
      have : ¬0 < w i := fun hi => hex ⟨i, hi⟩
      omega
    simp [hz]

private theorem colorSum_pos_of_true {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (b : ι → Bool) (i : ι) (hi : 0 < w i) (hb : b i = true) :
    0 < colorSum w b := by
  apply hi.trans_le
  calc
    w i = if b i then w i else 0 := by simp [hb]
    _ ≤ colorSum w b := by
      unfold colorSum
      exact Finset.single_le_sum (f := fun j => if b j then w j else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem colorSum_has_true {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (b : ι → Bool) (h : 0 < colorSum w b) :
    ∃ i, 0 < w i ∧ b i = true := by
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp h
  cases hbi : b i with
  | false => simp [hbi] at hi
  | true => exact ⟨i, by simpa [hbi] using hi, hbi⟩

theorem colorSum_eq_one_iff {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (b : ι → Bool) (hw : ∑ i, w i = 2) :
    colorSum w b = 1 ↔ ColorMixed w b := by
  constructor
  · intro h
    have hc := colorSum_complement w b
    rw [hw, h] at hc
    have hc' : colorSum w (fun i => !b i) = 1 := by omega
    obtain ⟨i, hi, hbi⟩ := colorSum_has_true w b (by omega)
    obtain ⟨j, hj, hbj⟩ := colorSum_has_true w (fun i => !b i) (by omega)
    refine ⟨i, j, hi, hj, ?_⟩
    cases hj' : b j <;> simp_all
  · rintro ⟨i, j, hi, hj, hij⟩
    have hc := colorSum_complement w b
    rw [hw] at hc
    have hp : 0 < colorSum w b ∧ 0 < colorSum w (fun i => !b i) := by
      cases hbi : b i <;> cases hbj : b j
      · exact (hij (by simp [hbi, hbj])).elim
      · exact ⟨colorSum_pos_of_true w b j hj hbj,
          colorSum_pos_of_true w (fun i => !b i) i hi (by simp [hbi])⟩
      · exact ⟨colorSum_pos_of_true w b i hi hbi,
          colorSum_pos_of_true w (fun i => !b i) j hj (by simp [hbj])⟩
      · exact (hij (by simp [hbi, hbj])).elim
    omega

theorem colorSum_cast_two {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (b : ι → Bool) (hw : ∑ i, w i = 2) :
    (colorSum w b : ZMod 2) = if ColorMixed w b then 1 else 0 := by
  classical
  by_cases hm : ColorMixed w b
  · simp only [hm, ite_true]
    rw [(colorSum_eq_one_iff w b hw).mpr hm]
    norm_num
  · simp only [hm, ite_false]
    rcases colorSum_eq_zero_or_total w b hm with hz | hz
    · rw [hz]; norm_num
    · rw [hz, hw]; decide

def SquareMixed (τ : BipartiteShape) (color : Fin τ.squares → Fin τ.circles → Bool)
    (s : Fin τ.squares) : Prop := ColorMixed (τ.index s) (color s)

def CircleMixed (τ : BipartiteShape) (color : Fin τ.squares → Fin τ.circles → Bool)
    (c : Fin τ.circles) : Prop := ColorMixed (fun s => τ.index s c) (fun s => color s c)

private theorem reach_of_reachAvoid {τ : BipartiteShape} {v x y : τ.Vertex}
    (h : τ.ReachAvoid v x y) : Relation.ReflTransGen τ.Adjacent x y := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.2.2

theorem encode_reaches_square (t : Quantitative.DerivationTree)
    (a : Fin (Cactus.encode t).squares) :
    Relation.ReflTransGen (Cactus.encode t).toShape.Adjacent
      (.inr (Cactus.encode t).toShape.left) (.inl a) := by
  obtain ⟨l, r, hlr, hl, hr, hp⟩ := Cactus.encode_parentPairs t a
  have hx := ((hp l).mpr (Or.inl rfl)).2
  have hreach : Relation.ReflTransGen (Cactus.encode t).toShape.Adjacent
      (.inr (Cactus.encode t).toShape.left) (.inr l) := by
    rcases hx with hx | hx
    · exact reach_of_reachAvoid hx
    · exact (Cactus.encode_boundaryConnected t).trans (reach_of_reachAvoid hx)
  exact hreach.tail (by change (Cactus.encode t).toShape.index a l ≠ 0; rw [hl]; decide)

theorem encode_connected (t : Quantitative.DerivationTree)
    (x : (Cactus.encode t).toShape.Vertex) :
    Relation.ReflTransGen (Cactus.encode t).toShape.Adjacent
      (.inr (Cactus.encode t).toShape.left) x := by
  cases x with
  | inl a => exact encode_reaches_square t a
  | inr c =>
    obtain ⟨a, ha⟩ := Cactus.encode_circle_not_isolated t c
    exact (encode_reaches_square t a).tail ha

theorem encode_exists_mixed (t : Quantitative.DerivationTree)
    (color : Fin (Cactus.encode t).toShape.squares → Fin (Cactus.encode t).toShape.circles → Bool)
    (hcolor : ∃ s b u c,
      0 < (Cactus.encode t).toShape.index s b ∧
      0 < (Cactus.encode t).toShape.index u c ∧ color s b ≠ color u c) :
    (∃ s, SquareMixed (Cactus.encode t).toShape color s) ∨
      ∃ c, CircleMixed (Cactus.encode t).toShape color c := by
  classical
  by_contra hnone
  push Not at hnone
  have hs := hnone.1
  have hc := hnone.2
  let τ := (Cactus.encode t).toShape
  let squareNeighbor (s : Fin τ.squares) : Fin τ.circles :=
    Classical.choose (Cactus.encode_square_not_isolated t s)
  let circleNeighbor (c : Fin τ.circles) : Fin τ.squares :=
    Classical.choose (Cactus.encode_circle_not_isolated t c)
  let squareColor (s : Fin τ.squares) : Bool := color s (squareNeighbor s)
  let circleColor (c : Fin τ.circles) : Bool := color (circleNeighbor c) c
  let vertexColor : τ.Vertex → Bool := Sum.elim squareColor circleColor
  have hes (s : Fin τ.squares) (c : Fin τ.circles) (he : τ.index s c ≠ 0) :
      color s c = squareColor s := by
    by_contra hn
    exact hs s ⟨c, squareNeighbor s, Nat.pos_of_ne_zero he,
      Nat.pos_of_ne_zero (Classical.choose_spec (Cactus.encode_square_not_isolated t s)), hn⟩
  have hec (s : Fin τ.squares) (c : Fin τ.circles) (he : τ.index s c ≠ 0) :
      color s c = circleColor c := by
    by_contra hn
    exact hc c ⟨s, circleNeighbor c, Nat.pos_of_ne_zero he,
      Nat.pos_of_ne_zero (Classical.choose_spec (Cactus.encode_circle_not_isolated t c)), hn⟩
  have hedge (x y : τ.Vertex) (hxy : τ.Adjacent x y) : vertexColor x = vertexColor y := by
    cases x with
    | inl s =>
      cases y with
      | inl u => exact hxy.elim
      | inr c => exact (hes s c hxy).symm.trans (hec s c hxy)
    | inr c =>
      cases y with
      | inl s => exact (hec s c hxy).symm.trans (hes s c hxy)
      | inr b => exact hxy.elim
  have hpath (x : τ.Vertex) : vertexColor (.inr τ.left) = vertexColor x := by
    induction encode_connected t x with
    | refl => rfl
    | tail _ hxy ih => exact ih.trans (hedge _ _ hxy)
  obtain ⟨s, b, u, c, hsb, huc, hne⟩ := hcolor
  apply hne
  exact (hes s b hsb.ne').trans
    ((hpath (.inl s)).symm.trans (hpath (.inl u))) |>.trans (hes u c huc.ne').symm

theorem encode_circleMixed_even (t : Quantitative.DerivationTree)
    (color : Fin (Cactus.encode t).toShape.squares → Fin (Cactus.encode t).toShape.circles → Bool)
    (hnosquare : ∀ s, ¬SquareMixed (Cactus.encode t).toShape color s) :
    Even ((Finset.univ.filter (CircleMixed (Cactus.encode t).toShape color)).card) := by
  classical
  let F := Cactus.encode t
  let τ := F.toShape
  have hrootpos : 0 < F.squares := by
    change 0 < (Cactus.encode t).squares
    rw [Cactus.encode_squares]
    exact t.cost_pos
  let root : Fin τ.squares := ⟨0, hrootpos⟩
  let csum (c : Fin τ.circles) : ℕ :=
    colorSum (fun s => τ.index s c) (fun s => color s c)
  have hrooted := Cactus.encode_rootedBoundary t
  have hidx0 (s : Fin τ.squares) : τ.index s τ.left =
      if (s : ℕ) = 0 then 1 else 0 := (hrooted s).1
  have hidx1 (s : Fin τ.squares) : τ.index s τ.right =
      if (s : ℕ) = 0 then 1 else 0 := (hrooted s).2
  have hn0 : ¬CircleMixed τ color τ.left := by
    rintro ⟨s, u, hs, hu, hne⟩
    have hs0 : (s : ℕ) = 0 := by by_contra hn; simp [hidx0 s, hn] at hs
    have hu0 : (u : ℕ) = 0 := by by_contra hn; simp [hidx0 u, hn] at hu
    exact hne (congrArg (fun s => color s τ.left) (Fin.ext (hs0.trans hu0.symm)))
  have hn1 : ¬CircleMixed τ color τ.right := by
    rintro ⟨s, u, hs, hu, hne⟩
    have hs0 : (s : ℕ) = 0 := by by_contra hn; simp [hidx1 s, hn] at hs
    have hu0 : (u : ℕ) = 0 := by by_contra hn; simp [hidx1 u, hn] at hu
    exact hne (congrArg (fun s => color s τ.right) (Fin.ext (hs0.trans hu0.symm)))
  have hrootcolor : color root τ.left = color root τ.right := by
    by_contra hn
    apply hnosquare root
    change ColorMixed (τ.index root) (color root)
    exact ⟨τ.left, τ.right, by rw [hidx0]; simp [root],
      by rw [hidx1]; simp [root], hn⟩
  have hsum0 : csum τ.left = if color root τ.left then 1 else 0 := by
    unfold csum colorSum
    rw [Finset.sum_eq_single root]
    · simp [hidx0, root]
    · intro s _ hs
      have hn : (s : ℕ) ≠ 0 := fun h => hs (Fin.ext h)
      simp [hidx0, hn]
    · intro hn
      exact (hn (Finset.mem_univ root)).elim
  have hsum1 : csum τ.right = if color root τ.right then 1 else 0 := by
    unfold csum colorSum
    rw [Finset.sum_eq_single root]
    · simp [hidx1, root]
    · intro s _ hs
      have hn : (s : ℕ) ≠ 0 := fun h => hs (Fin.ext h)
      simp [hidx1, hn]
    · intro hn
      exact (hn (Finset.mem_univ root)).elim
  have hboundary : csum τ.left = csum τ.right := by
    rw [hsum0, hsum1, hrootcolor]
  have hrow (s : Fin τ.squares) :
      (colorSum (τ.index s) (color s) : ZMod 2) = 0 := by
    rcases colorSum_eq_zero_or_total (τ.index s) (color s) (hnosquare s) with hz | hz
    · rw [hz]; norm_num
    · rw [hz, Cactus.encode_row_sum t s]; decide
  have htotal : (∑ c : Fin τ.circles, (csum c : ZMod 2)) = 0 := by
    have he : (∑ c : Fin τ.circles, (csum c : ZMod 2)) =
        ∑ s : Fin τ.squares, (colorSum (τ.index s) (color s) : ZMod 2) := by
      simp only [csum, colorSum, Nat.cast_sum]
      exact Finset.sum_comm
    rw [he]
    exact Finset.sum_eq_zero fun s _ => hrow s
  have hboundaryzero : (csum τ.left : ZMod 2) +
      (csum τ.right : ZMod 2) = 0 := by
    rw [hboundary]
    calc
      _ = (2 : ZMod 2) * (csum τ.right : ZMod 2) := by ring
      _ = 0 := by
        have ht : (2 : ZMod 2) = 0 := by decide
        rw [ht, zero_mul]
  have hinside : (∑ c : Fin F.interior, (csum c.succ.succ : ZMod 2)) = 0 := by
    change (∑ c : Fin (F.interior + 2), (csum c : ZMod 2)) = 0 at htotal
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at htotal
    change (csum τ.left : ZMod 2) + ((csum τ.right : ZMod 2) +
      ∑ c : Fin F.interior, (csum c.succ.succ : ZMod 2)) = 0 at htotal
    rw [← add_assoc, hboundaryzero, zero_add] at htotal
    exact htotal
  have hcolumn (c : Fin F.interior) : ∑ s : Fin τ.squares, τ.index s c.succ.succ = 2 := by
    change (∑ s : Fin F.squares, F.edge s c.succ.succ) = 2
    have h := Cactus.encode_regularColumns t c.succ.succ
    have hc : (c.succ.succ : ℕ) < F.interior + 2 := c.succ.succ.isLt
    have hc2 : ¬(c.succ.succ : ℕ) < 2 := by simp
    have hci : (c : ℕ) < (Cactus.encode t).interior := c.isLt
    simpa [FramedShape.column, FramedShape.value, FramedShape.toShape, hc, hc2, hci, τ, F] using h
  have hcard :
      ((Finset.univ.filter (CircleMixed τ color)).card : ZMod 2) =
        ∑ c : Fin τ.circles, if CircleMixed τ color c then (1 : ZMod 2) else 0 := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hcardinside :
      ((Finset.univ.filter (CircleMixed τ color)).card : ZMod 2) =
        ∑ c : Fin F.interior, if CircleMixed τ color c.succ.succ then (1 : ZMod 2) else 0 := by
    rw [hcard]
    change (∑ c : Fin (F.interior + 2), if CircleMixed τ color c then (1 : ZMod 2) else 0) = _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change (if CircleMixed τ color τ.left then (1 : ZMod 2) else 0) +
      ((if CircleMixed τ color τ.right then (1 : ZMod 2) else 0) +
        ∑ c : Fin F.interior, if CircleMixed τ color c.succ.succ then (1 : ZMod 2) else 0) = _
    simp only [hn0, hn1, ite_false, zero_add]
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [hcardinside]
  calc
    _ = ∑ c : Fin F.interior, (csum c.succ.succ : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro c _
      exact (colorSum_cast_two (fun s => τ.index s c.succ.succ)
        (fun s => color s c.succ.succ) (hcolumn c)).symm
    _ = 0 := hinside

/-- A nonmonochromatic coloring of the genuine graph has weighted separator
size at least two. In fact properness is not needed for this graph invariant. -/
theorem cactus_two_color_separator (t : Quantitative.DerivationTree)
    (color : Fin (Cactus.encode t).toShape.squares → Fin (Cactus.encode t).toShape.circles → Bool)
    (hcolor : ∃ s b u c,
      0 < (Cactus.encode t).toShape.index s b ∧
      0 < (Cactus.encode t).toShape.index u c ∧ color s b ≠ color u c) :
    2 * (Finset.univ.filter (SquareMixed (Cactus.encode t).toShape color)).card +
      (Finset.univ.filter (CircleMixed (Cactus.encode t).toShape color)).card ≥ 2 := by
  classical
  by_cases hs : ∃ s, SquareMixed (Cactus.encode t).toShape color s
  · obtain ⟨s, hs⟩ := hs
    have hpos : 0 < (Finset.univ.filter (SquareMixed (Cactus.encode t).toShape color)).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    omega
  · have hns (s) : ¬SquareMixed (Cactus.encode t).toShape color s := fun h => hs ⟨s, h⟩
    obtain hbad | ⟨c, hc⟩ := encode_exists_mixed t color hcolor
    · exact (hs hbad).elim
    have hpos : 0 < (Finset.univ.filter (CircleMixed (Cactus.encode t).toShape color)).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    obtain ⟨n, hn⟩ := encode_circleMixed_even t color hns
    omega

end CactusSeparatorProof

end EllipsoidFitting.Graph
