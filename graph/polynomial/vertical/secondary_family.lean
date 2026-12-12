import graph.polynomial.vertical.rsc_geometry
import proof.initial.pair_rsc_split
import graph.polynomial.vertical.rsc
import graph.polynomial.horizontal.group_degrees
import graph.polynomial.vertical.initial_expansion
import graph.polynomial.vertical.rsc_partition
import proof.initial.pair_derivative_family

/-!
# Secondary family

This module collects the following parts, each in its own section:

- `rsc_certificate`: The second-order degree budget for actual old-sample remainder terms
- `rsc_words`: Original signed words and the actual linearized remainder records
- `rsc_sector`: Energy of a single physical remainder sector of an ordered word
- `secondary_overlap`: Forward and reverse support costs for a second collision at the leading derivative root
- `secondary_energy`: A full inverse dimension in squared Hermite energy for a second nonleading insertion
- `secondary_physical`: The physical second insertion belongs to its counted sparse neighborhood
- `secondary_family`: Normalized squared energy of all labeled nonleading second collisions
-/

/-! ## `rsc_certificate` -/

section

/-! # The second-order degree budget for actual old-sample remainder terms -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport

theorem mask_budget {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (π : Pattern τ.toShape) (b : Fin 4 → Bool) (hp : (π,b) ∈ rscRestTerms τ.toShape)
    (hv : TermValid τ.toShape π b) :
    (editMask τ.toShape π b).forward + (editMask τ.toShape π b).reverse ≤ 2 := by
  have h := effTwice_le_of_mem_rscRestTerms hτ _ hp hv
  rw [effTwice_eq _ _ _ hv] at h
  have hc := mask_reverse τ.toShape π b (by intro he; have := congrArg Fin.val he; change (0:ℕ) = 1 at this; omega)
  rw [mask_forward]
  have hf : freshCircles π ≤ freshWeight π := by
    unfold freshCircles freshWeight
    omega
  omega

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_words` -/

section

/-! # Original signed words and the actual linearized remainder records -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion InitialSourceDerivative OriginalEstimatesProof
  HorizontalPins Quantitative ProperRecursion InitialRootedWick.SourcePins

variable {d m j : ℕ} {f : DerivationTree →₀ ℝ}

abbrev Record (f : DerivationTree →₀ ℝ) (j d m : ℕ) :=
  Σ w : Fin j → f.support, DecorLabels (wordShape w) d m

namespace Record

variable (x : Record f j d m)

def word : HorizontalLabeledWord f j d m := ⟨x.1,(packed _ x.2).1⟩

def edit := (packed _ x.2).2

noncomputable def encode (hj : 0 < j) : FourierIndex d m × Edit d m := (labeledWordTable hj x.word,x.edit)

noncomputable def output : Output d m :=
  let T := termRaw (wordShape x.1) x.2.1 x.2.2.1
  let s := x.2.2.2.1
  let c := x.2.2.2.2
  ((c T.left,c T.right),place T.index s c)

noncomputable def scalar : ℝ :=
  let U := decorated (wordShape x.1) x.2.1
  (∏ i, f (x.1 i).val) * linCoeff d 4 (U.shape.index U.sq) U.dec x.2.2.1

noncomputable def normalized := x.scalar * Real.sqrt (mass x.output.2)

def admitted : Prop :=
  (x.2.1,x.2.2.1) ∈ rscRestTerms (wordShape x.1) ∧
    TermValid (wordShape x.1) x.2.1 x.2.2.1 ∧
    (decorated (wordShape x.1) x.2.1).shape.left ≠ (decorated (wordShape x.1) x.2.1).shape.right

noncomputable def mask := editMask (wordShape x.1) x.2.1 x.2.2.1

theorem word_edit_injective : Function.Injective (fun x : Record f j d m => (x.word,x.edit)) := by
  rintro ⟨w,p⟩ ⟨w',q⟩ he
  have hw := congrArg Prod.fst he
  have hew : w = w' := congrArg Sigma.fst hw
  subst w'
  have hl := eq_of_heq (Sigma.mk.inj hw).2
  have hed := congrArg Prod.snd he
  exact congrArg (Sigma.mk w) (packed_injective _ (Prod.ext hl hed))

theorem target (hj : 0 < j) (h : x.admitted) : editTarget (x.encode hj) = integerOutput x.output :=
  physical_target (wordShape x.1) _ _ _ (TerminalChain.word_fourier_geometry hj x.1).1 x.2.2.1 h.2.1

theorem normalized_le (hj : 0 < j) :
    |x.normalized| ≤ (6*(d:ℝ)⁻¹)^2 * labeledWordCell hj (x.encode hj).1 x.word := by
  let σ := wordShape x.1
  let π := x.2.1
  let b := x.2.2.1
  let s := x.2.2.2.1
  let c := x.2.2.2.2
  let U := decorated σ π
  let hσ := (TerminalChain.word_fourier_geometry hj x.1).1
  have hU (u : Fin U.shape.squares) (w : Fin U.shape.circles) : U.shape.index u w ≤ 2 := by
    rcases lt_freshSquares_or_eq_liftSquare σ π u with h | ⟨u,rfl⟩
    · rw [decorated_index_eq_zero_of_fresh_square _ _ _ _ h];omega
    rcases lt_freshCircles_or_eq_liftCircle σ π w with h | ⟨w,rfl⟩
    · rw [decorated_index_eq_zero_of_fresh_circle _ _ _ _ h];omega
    rw [decorated_index_lift]
    exact hσ _ _
  let A := linCoeff d 4 (U.shape.index U.sq) U.dec b
  let F := (x.encode hj).1
  have M : mass (place U.shape.index s c) = fourierWeight F := by
    rw [place_decorated σ π s c,place_eq_placedIndex σ hσ,mass_input]
    rfl
  have H := normalized_term (σ:=U.shape) U.sq U.dec b (hU U.sq) s c
  change A^2 * mass x.output.2 ≤ (6*(d:ℝ)⁻¹)^4 * mass (place U.shape.index s c) at H
  rw [M] at H
  have hh : |A| * Real.sqrt (mass x.output.2) ≤ (6*(d:ℝ)⁻¹)^2 * Real.sqrt (fourierWeight F) := by
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mp
    simpa only [mul_pow,sq_abs,Real.sq_sqrt (mass_nonneg _),Real.sq_sqrt (fourierWeight_nonneg _),
      ←pow_mul] using H
  let a := ∏ i, f (x.1 i).val
  change |(a * A) * Real.sqrt (mass x.output.2)| ≤ _
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg a)).trans_eq ?_
  have hehe : labeledWordCell hj F x.word = |a| * Real.sqrt (fourierWeight F) := by
    unfold labeledWordCell
    rw [ite_eq_left (show labeledWordTable hj x.word = F from rfl)]
    simp [labeledWordCoefficient,a,word,Finset.abs_prod]
  rw [show (x.encode hj).1 = F from rfl,hehe]
  ring

end Record

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `rsc_sector` -/

section

/-! # Energy of a single physical remainder sector of an ordered word -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion InitialSourceDerivative OriginalEstimatesProof
  HorizontalPins Quantitative ProperRecursion InitialRootedWick.SourcePins HorizontalSpaceSupport

variable {d m j S N : ℕ} {f : DerivationTree →₀ ℝ}

theorem record_fits (hj : 2 ≤ j) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hs : ∀ t ∈ f.support,t.cost ≤ S) (hN : 2*(j*S)+3 ≤ N)
    (x : Record f j d m) (hx : x.admitted) :
    let z := x.encode (by omega : 0< j)
    (x.mask.forward+x.mask.reverse ≤ 2) ∧
    (z.2 ∈ forwardBox x.mask z.1 ∧ (rows (inputTable z.1)).card ≤ N ∧ (cols (inputTable z.1)).card ≤ N) ∧
    (z.2 ∈ reverseBox x.mask (editTarget z) ∧ (rows (editTarget z).2.2).card ≤ N ∧
      (colsWith (editTarget z)).card ≤ N) := by
  let σ := wordShape x.1
  let π := x.2.1
  let b := x.2.2.1
  let s := x.2.2.2.1
  let c := x.2.2.2.2
  let hgeom := TerminalChain.word_fourier_geometry (by omega : 0< j) x.1
  have hshape : ProperHorizontalShape (framedWord x.1) :=
    ⟨j,hj,(fun i => (x.1 i).val),(fun i => hf _ (x.1 i).property),rfl⟩
  have hold : π.1 ≠ none := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx.1).1).2
  have hrows : removedSquares σ π b = 0 := by
    obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp hold
    have hh : π = (some t,π.2.1,π.2.2) := Prod.ext ht rfl
    have hv : TermValid σ (some t,π.2.1,π.2.2) b := hh ▸ hx.2.1
    rw [hh]
    exact removedSquares_eq_zero_of_old_lift hshape _ _ _ _ hv
  have cost : (∑ i, (x.1 i).val.cost) ≤ j*S :=
    (Finset.sum_le_sum (fun i _ => hs _ (x.1 i).property)).trans_eq (by simp)
  have hsiz : σ.squares ≤ j*S := hgeom.2.2.2.1.trans_le cost
  have hcol : σ.circles ≤ 2*(j*S)+1 := by rw [show σ.circles = _ from hgeom.2.2.2.2];omega
  let T := termRaw σ π b
  have hts : T.squares ≤ N := by
    change (decorated σ π).shape.squares ≤ N
    rw [decorated_squares, freshSquares,ite_eq_right hold]
    omega
  have htc : T.circles ≤ N := by
    change (decorated σ π).shape.circles ≤ N
    rw [decorated_circles]
    have h : freshCircles π ≤ 2 := by unfold freshCircles;split_ifs <;> omega
    omega
  have hidx : ∀ u v, σ.index u v ≤ 2 := hgeom.1
  refine ⟨mask_budget hshape _ _ hx.1 hx.2.1,
    ⟨forward_member _ _ _ _ _ hgeom.1 hshape.admissible hold,?_,?_⟩,
    ⟨reverse_member _ _ _ _ _ hgeom.1 hx.2.1 hrows,?_,?_⟩⟩
  · change (rows (inputTable (σ.placedIndex hidx _ _))).card ≤ N
    refine (congrArg (fun F => (rows F).card) (input_placement σ hidx _ _)).trans_le ?_
    exact (rows_card _ _ _).trans (by omega)
  · change (cols (inputTable (σ.placedIndex hidx _ _))).card ≤ N
    refine (congrArg (fun F => (cols F).card) (input_placement σ hidx _ _)).trans_le ?_
    apply (Finset.card_le_card (show cols (placement σ _ _) ⊆
      colsWith ((sourceCols σ π c) σ.left,(sourceCols σ π c) σ.right,
        placement σ (sourceRows σ π s) (sourceCols σ π c)) from
        fun y hy => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))).trans
    exact (cols_card _ _ _).trans (by omega)
  · rw [x.target _ hx]
    exact (rows_card T s c).trans hts
  · rw [x.target _ hx]
    exact (cols_card T s c).trans htc

theorem sector_energy (hd : 1 ≤ d) (hj : 2 ≤ j) (hf : ∀ t ∈ f.support,Cactus.Proper t)
    (hs : ∀ t ∈ f.support,t.cost ≤ S) (hN : 2*(j*S)+3 ≤ N)
    (h : Mask) (D : Finset (Record f j d m))
    (hD : ∀ x ∈ D, x.admitted ∧ x.mask = h) :
    let Y := fun x : Record f j d m => integerOutput x.output
    (∑ y ∈ D.image Y,(∑ x ∈ D.filter (fun x => Y x=y),x.normalized)^2) ≤
      256*6^4*(N:ℝ)^8*(d:ℝ)⁻¹^2 * ∑ F : FourierIndex d m, (horizontalWordKernel f (by omega : 0< j) F)^2 := by
  let hj' : 0< j := by omega
  let p := fun x : Record f j d m => x.encode hj'
  let E := D.image p
  let q := (6*(d:ℝ)⁻¹)^2
  let a := fun z => ∑ x ∈ D.filter (fun x => p x=z),x.normalized
  let Y := fun x : Record f j d m => integerOutput x.output
  have hy (x) (hx : x ∈ D) : editTarget (p x) = Y x := x.target hj' (hD x hx).1
  have hcopies : D.image Y = E.image editTarget := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun x hx => (hy x hx).symm)
  dsimp only
  change (∑ y ∈ D.image Y,(∑ x ∈ D.filter (fun x => Y x=y),_)^2) ≤ _
  rw [hcopies]
  by_cases he : D.Nonempty
  · obtain ⟨w,hw⟩ := he
    have hb := (record_fits hj hf hs hN w (hD w hw).1).1
    rw [(hD _ hw).2] at hb
    have hh (z) (hz : z ∈ E) : z.2 ∈ forwardBox h z.1 ∧ (rows (inputTable z.1)).card ≤ N ∧
        (cols (inputTable z.1)).card ≤ N := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact (hD x hx).2 ▸ (record_fits hj hf hs hN x (hD x hx).1).2.1
    have hr (z) (hz : z ∈ E) : z.2 ∈ reverseBox h (editTarget z) ∧ (rows (editTarget z).2.2).card ≤ N ∧
        (colsWith (editTarget z)).card ≤ N := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact (hD x hx).2 ▸ (record_fits hj hf hs hN x (hD x hx).1).2.2
    have ha (z) (_ : z ∈ E) : |a z| ≤ q * horizontalWordKernel f hj' z.1 := by
      unfold horizontalWordKernel
      rw [←labeledWord_kernel (f:=f) hj' z.1,Finset.mul_sum]
      apply fiber_abs D p z Record.word (fun w => q*labeledWordCell hj' z.1 w) Record.normalized
      · intro w
        dsimp only [labeledWordCell,labeledWordCoefficient]
        split_ifs <;> dsimp [q] <;> positivity
      · intro x hx hz
        exact (congrArg Prod.fst hz) ▸ x.normalized_le hj'
      · intro x hx x' hx' hxz hxz' he
        have hed := congrArg Prod.snd (hxz.trans hxz'.symm)
        exact Record.word_edit_injective (Prod.ext he hed)
    refine (le_of_eq ?_).trans (normalized_edit_energy hd (by omega) h hb E a (horizontalWordKernel f hj') hh hr ha)
    apply Finset.sum_congr rfl
    intro y _
    apply congrArg (·^2)
    change _ = ∑ z ∈ (D.image p).filter (fun z => editTarget z = y),∑ x ∈ D.filter (fun x => p x=z),x.normalized
    rw [←fiber_trans D p editTarget y Record.normalized]
    apply Finset.sum_congr _ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx,he⟩ => ⟨hx,(hy x hx).trans he⟩,fun ⟨hx,he⟩ => ⟨hx,(hy x hx).symm.trans he⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp he] at *
    simp [E]
    positivity

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `secondary_overlap` -/

section

/-! # Forward and reverse support costs for a second collision at the leading derivative root -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion InitialSourceDerivative HorizontalSpaceSupport ProperRecursion

abbrev SecondaryMask := Bool × Bool × Mask

namespace SecondaryMask
def forward (h : SecondaryMask) := 2*Mask.bit h.1 + h.2.2.forward
def reverse (h : SecondaryMask) := 2*Mask.bit h.2.1 + h.2.2.reverse
end SecondaryMask

noncomputable def secondaryMask (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) : SecondaryMask :=
  (π.1.isNone,decide ((decorated σ π).sq ∉ (termRaw σ π b).keptSquares),editMask σ π b)

theorem secondary_budget (σ : BipartiteShape) (ha : GeometricWord.Admissible σ) (hne : σ.left≠σ.right)
    (π : Pattern σ) (b : Fin 4 → Bool) (hv : TermValid σ π b) (h : ¬IsLeading σ π b) :
    let M := secondaryMask σ π b
    M.forward + M.reverse ≤ 3 := by
  have he := effTwice_le_of_not_leading σ ha π b hv h
  rw [effTwice_eq _ _ _ hv] at he
  have hc := mask_reverse σ π b hne
  have hf : (secondaryMask σ π b).forward = freshWeight π := by
    rw [SecondaryMask.forward,secondaryMask,mask_forward]
    rcases π with ⟨_|x,_|y,_|z⟩ <;> rfl
  have hr : Mask.bit (secondaryMask σ π b).2.1 ≤ removedSquares σ π b := by
    let S := (termRaw σ π b).keptSquares
    have H : (Finset.univ \ S).card = removedSquares σ π b := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
      simp [S,removedSquares]
    change (if decide ((decorated σ π).sq ∉ S) then 1 else 0) ≤ _
    by_cases hs : (decorated σ π).sq ∈ S
    · simp [hs]
    · simp only [hs,not_false_eq_true,decide_true,ite_true]
      rw [←H]
      exact Finset.card_pos.mpr ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hs⟩⟩
  dsimp only
  rw [hf,SecondaryMask.reverse]
  change freshWeight π + (2*_ + (editMask σ π b).reverse) ≤ 3
  omega

theorem secondary_root_budget (H : FramedCombination) (hH : ∀τ∈H.support,ProperHorizontalShape τ)
    (i : RscLeadIndex H) (π : Pattern (rscLeadFrame H i).toShape) (b : Fin 4 → Bool)
    (hv : TermValid _ π b) (hnd : (decorated _ π).shape.left ≠ (decorated _ π).shape.right)
    (hp : (π,b) ∉ rootedLeading (rscLeadFrame H i) (rscLeadRoot H i)) :
    let M := secondaryMask (rscLeadFrame H i).toShape π b
    M.forward + M.reverse ≤ 3 := by
  let τ := rscLeadFrame H i
  have hτ := (rscLeadFrame_metadata H hH i).1
  obtain ⟨hL,hR,hu⟩ := rscLeadFrame_root_boundary H i
  have h := isLeading_rooted_iff τ hτ (rscLeadRoot H i) hL hR hu
    (Or.inl (by rw [rscLeadFrame_root_row_sum H hH i];decide)) π b hv hnd
  exact secondary_budget _ hτ (by intro he;have := congrArg Fin.val he;change (0:ℕ)=1 at this;omega) π b hv
    (fun he => hp (h.mp he))

abbrev PinnedTable (d m : ℕ) := Fin d × Fin d × Table d m

noncomputable def secondaryTarget {d m : ℕ} (z : PinnedTable d m × Edit d m) : PinnedTable d m :=
  (z.2.outerL,z.2.outerR,fun r c => z.1.2.2 r c+z.2.delta r c)

def boundaryMatch {d m : ℕ} (z : PinnedTable d m × Edit d m) := z.2.innerL = z.1.1 ∧ z.2.innerR = z.1.2.1

noncomputable def secondaryBox {d m : ℕ} (fwd : Bool) (h : SecondaryMask) (F : PinnedTable d m) :=
  let b := if fwd then h.1 else h.2.1
  let R : Finset (Fin m) := if b then Finset.univ else rows F.2.2
  let C := colsWith F
  if fwd then box R (select h.2.2.newL C) (select h.2.2.newR C) {F.1} {F.2.1}
  else box R {F.1} {F.2.1} (select h.2.2.lostL C) (select h.2.2.lostR C)

theorem secondary_reverse_injective {d m : ℕ} {x y : PinnedTable d m × Edit d m}
    (hx : boundaryMatch x) (hy : boundaryMatch y) (ht : secondaryTarget x=secondaryTarget y)
    (he : x.2=y.2) : x=y := by
  apply Prod.ext _ he
  refine Prod.ext (hx.1.symm.trans ((congrArg Edit.innerL he).trans hy.1)) (Prod.ext
    (hx.2.symm.trans ((congrArg Edit.innerR he).trans hy.2)) ?_)
  funext r c
  have hh := congrFun (congrFun (congrArg (fun z : PinnedTable d m => z.2.2) ht) r) c
  dsimp only [secondaryTarget] at hh
  rw [he] at hh
  omega

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `secondary_energy` -/

section

/-! # A full inverse dimension in squared Hermite energy for a second nonleading insertion -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier

variable {d m N : ℕ}

private theorem card_coordinate_choice (hN : 1 ≤ N) (b : Bool) (C : Finset (Fin d)) (hc : C.card ≤ N) :
    (select b C).card ≤ N*d^(Mask.bit b) := by
  cases b
  · simpa [select,Mask.bit] using hc
  · simpa [select,Mask.bit] using Nat.mul_le_mul_right d hN

private theorem card_row_choice (hN : 1 ≤ N) (hm : m≤ d^2) (b : Bool) (C : Finset (Fin m)) (hc : C.card≤ N) :
    (if b then (Finset.univ : Finset (Fin m)) else C).card ≤ N*d^(2*Mask.bit b) := by
  cases b
  · simpa [Mask.bit] using hc
  · simpa [Mask.bit] using hm.trans (Nat.le_mul_of_pos_left (d^2) hN)

theorem card_secondaryBox {N : ℕ} (hN : 1≤ N) (hm : m≤ d^2) (fwd : Bool) (h : SecondaryMask) (F : PinnedTable d m)
    (hr : (rows F.2.2).card ≤ N) (hc : (colsWith F).card ≤ N) :
    (secondaryBox fwd h F).card ≤ 16*N^3*d^(if fwd then h.forward else h.reverse) := by
  cases fwd
  · simp only [secondaryBox,Bool.false_eq_true,ite_false,card_box,Finset.card_singleton,mul_one]
    refine (Nat.mul_le_mul_right 16 (Nat.mul_le_mul (Nat.mul_le_mul
      (card_row_choice hN hm _ _ hr) (card_coordinate_choice hN _ _ hc)) (card_coordinate_choice hN _ _ hc))).trans_eq ?_
    simp only [SecondaryMask.reverse,Mask.reverse,pow_add]
    ring
  · simp only [secondaryBox,ite_true,card_box,Finset.card_singleton,mul_one]
    refine (Nat.mul_le_mul_right 16 (Nat.mul_le_mul (Nat.mul_le_mul
      (card_row_choice hN hm _ _ hr) (card_coordinate_choice hN _ _ hc)) (card_coordinate_choice hN _ _ hc))).trans_eq ?_
    simp only [SecondaryMask.forward,Mask.forward,pow_add]
    ring

theorem incidence_energy_support {I J X : Type*} [DecidableEq I] [DecidableEq J]
    (E : Finset X) (src : X→ I) (dst : X→ J) (a : X→ℝ) (K : I→ℝ)
    (A B : ℕ) (hf : ∀i,(E.filter (fun x=>src x=i)).card≤ A)
    (hr : ∀y,(E.filter (fun x=>dst x=y)).card≤ B) (ha : ∀x∈E,(a x)^2≤(K (src x))^2) :
    (∑ y∈E.image dst,(∑x∈E.filter (fun x=>dst x=y),a x)^2) ≤
      (A:ℝ)*B*∑i∈E.image src,(K i)^2 := by
  calc _ ≤ ∑ y∈E.image dst,(B:ℝ)*∑x∈E.filter (fun x=>dst x=y),(K (src x))^2 := by
        apply Finset.sum_le_sum
        intro y _
        exact (sq_sum_le_card_mul_sum_sq ..).trans (mul_le_mul (by exact_mod_cast hr y)
          (Finset.sum_le_sum (fun x hx => ha x (Finset.mem_filter.mp hx).1))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg B))
    _ = (B:ℝ)*∑x∈E,(K (src x))^2 := by
        rw [←Finset.mul_sum,Finset.sum_fiberwise_of_maps_to (g:=dst) (fun x hx => Finset.mem_image_of_mem _ hx)]
    _ ≤ (B:ℝ)*((A:ℝ)*∑i∈E.image src,(K i)^2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [← Finset.sum_fiberwise_of_maps_to (s:=E) (t:=E.image src) (g:=src) (fun x hx => Finset.mem_image_of_mem _ hx),Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        calc _ = ∑ x ∈ E.filter (fun x => src x = i), (K i)^2 := by
                exact Finset.sum_congr rfl fun x hx => congrArg (fun u => (K u)^2) (Finset.mem_filter.mp hx).2
          _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul];gcongr;exact_mod_cast hf i
    _ = _ := by ring

theorem secondary_edit_energy (hd : 1≤ d) (hN : 1≤ N) (hm : m≤ d^2) (M : ℝ) (h : SecondaryMask)
    (hb : h.forward+h.reverse≤3) (E : Finset (PinnedTable d m × Edit d m)) (a : PinnedTable d m × Edit d m → ℝ)
    (K : PinnedTable d m → ℝ)
    (hf : ∀z∈E,z.2∈secondaryBox true h z.1 ∧ (rows z.1.2.2).card≤ N ∧ (colsWith z.1).card≤ N)
    (hr : ∀z∈E,let G:=secondaryTarget z
      z.2∈secondaryBox false h G ∧ (rows G.2.2).card≤ N ∧ (colsWith G).card≤ N)
    (hmatch : ∀z∈E,boundaryMatch z)
    (ha : ∀z∈E,|a z|≤(M*(d:ℝ)⁻¹)^2*K z.1) :
    (∑ y∈E.image secondaryTarget,(∑ z∈E.filter (fun z=>secondaryTarget z=y),a z)^2) ≤
      (256*M^4*(N:ℝ)^6/(d:ℝ))*∑F∈E.image Prod.fst,(K F)^2 := by
  let A := 16*N^3*d^h.forward
  let B := 16*N^3*d^h.reverse
  have hF (F) : (E.filter (fun z => z.1=F)).card ≤ A := by
    by_cases he : (E.filter (fun z => z.1=F)).Nonempty
    · obtain ⟨z,hz⟩ := he
      obtain ⟨hze,rfl⟩ := Finset.mem_filter.mp hz
      refine le_trans ?_ (card_secondaryBox hN hm true h z.1 (hf _ hze).2.1 (hf _ hze).2.2)
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro x hx
        exact (Finset.mem_filter.mp hx).2 ▸ (hf x (Finset.mem_filter.mp hx).1).1
      · intro x hx y hy he
        exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hR (F) : (E.filter (fun z => secondaryTarget z=F)).card ≤ B := by
    by_cases he : (E.filter (fun z => secondaryTarget z=F)).Nonempty
    · obtain ⟨z,hz⟩ := he
      obtain ⟨hze,rfl⟩ := Finset.mem_filter.mp hz
      refine le_trans ?_ (card_secondaryBox hN hm false h _ (hr _ hze).2.1 (hr _ hze).2.2)
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro x hx
        exact (Finset.mem_filter.mp hx).2 ▸ (hr x (Finset.mem_filter.mp hx).1).1
      · intro x hx y hy he
        exact secondary_reverse_injective (hmatch _ (Finset.mem_filter.mp hx).1) (hmatch _ (Finset.mem_filter.mp hy).1)
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  let q := (M*(d:ℝ)⁻¹)^2
  have hn (z) (hz : z∈E) : (a z)^2≤(q*K z.1)^2 := by
    rw [←sq_abs (a z),pow_two,pow_two]
    exact mul_self_le_mul_self (abs_nonneg _) (ha z hz)
  have H := incidence_energy_support E Prod.fst secondaryTarget a (fun F => q*K F) A B hF hR hn
  simp only [mul_pow,←Finset.mul_sum] at H
  have hAB : A*B≤256*N^6*d^3 := by
    calc _ = 256*N^6*d^(h.forward+h.reverse) := by simp only [A,B,pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hb)
  have hAB' : (A:ℝ)*B≤256*(N:ℝ)^6*(d:ℝ)^3 := by exact_mod_cast hAB
  refine H.trans ((mul_le_mul_of_nonneg_right hAB' (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_eq ?_)
  have hdn : (d:ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
  dsimp only [q]
  field_simp

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `secondary_physical` -/

section

/-! # The physical second insertion belongs to its counted sparse neighborhood -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion

variable {d m : ℕ} (σ : BipartiteShape) (π : Pattern σ)
  (s : Fin (decorated σ π).shape.squares ↪ Fin m) (c : Fin (decorated σ π).shape.circles ↪ Fin d)
  (b : Fin 4 → Bool)

noncomputable def secondarySource : PinnedTable d m :=
  let S := sourceRows σ π s
  let C := sourceCols σ π c
  (C σ.left,C σ.right,placement σ S C)

theorem secondary_physical_target (hv : TermValid σ π b) :
    secondaryTarget (secondarySource σ π s c,physicalEdit σ π s c b) =
      let T := termRaw σ π b
      (c T.left,c T.right,placement T s c) := by
  have hb := decorated_boundary_eq_dec σ π
  refine Prod.ext (congrArg c hb.1.symm) (Prod.ext (congrArg c hb.2.symm) ?_)
  funext i a
  have h := physical_increment σ π s c b hv i a
  rw [place_decorated] at h
  exact h.symm

theorem secondary_physical_match :
    boundaryMatch (secondarySource σ π s c,physicalEdit σ π s c b) :=
  ⟨congrArg c (innerPorts σ π).1,congrArg c (innerPorts σ π).2⟩

private theorem old_port {A B : Type} (e : A ↪ B) (x : B) {y : A} (h : previous e x = some y) : e y = x := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨z,rfl⟩ := hx
    rw [previous_apply] at h
    exact congrArg e (Option.some.inj h).symm
  rw [previous_fresh _ _ hx] at h
  contradiction

theorem secondary_physical_forward (ha : GeometricWord.Admissible σ) :
    physicalEdit σ π s c b ∈ secondaryBox true (secondaryMask σ π b) (secondarySource σ π s c) := by
  let S := sourceRows σ π s
  let C := sourceCols σ π c
  let u := physicalEdit σ π s c b
  let F := secondarySource σ π s c
  have H := previous_pattern σ π s c b
  dsimp only at H
  have hrow : u.row ∈ (if π.1.isNone then Finset.univ else rows F.2.2) := by
    have h : previous S u.row=π.1 := congrArg Prod.fst H
    cases e : π.1 with
    | none => simp
    | some y => simpa [F,secondarySource,S,C,←old_port S u.row (h.trans e)] using active_rows σ S C ha.square_active y
  have sel (o : Option (Fin σ.circles)) (x : Fin d) (h : previous C x=o) : x ∈ select o.isNone (colsWith F) := by
    cases o with
    | none => simp [select]
    | some y =>
      simp only [Option.isNone_some,select,Bool.false_eq_true,ite_false]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((old_port C x h) ▸ active_cols σ S C ha.circle_active y))
  have hmatch := secondary_physical_match σ π s c b
  simp only [secondaryBox,ite_true,mem_box]
  exact ⟨hrow,sel _ _ (congrArg (fun z : Pattern σ => z.2.1) H),
    sel _ _ (congrArg (fun z : Pattern σ => z.2.2) H),Finset.mem_singleton.mpr hmatch.1,Finset.mem_singleton.mpr hmatch.2⟩

theorem secondary_physical_reverse (hv : TermValid σ π b) :
    let G := secondaryTarget (secondarySource σ π s c,physicalEdit σ π s c b)
    physicalEdit σ π s c b ∈ secondaryBox false (secondaryMask σ π b) G := by
  dsimp only
  rw [secondary_physical_target _ _ _ _ _ hv]
  let T := termRaw σ π b
  let G : PinnedTable d m := (c T.left,c T.right,placement T s c)
  have hr : s (decorated σ π).sq ∈
      (if decide ((decorated σ π).sq ∉ T.keptSquares) then Finset.univ else rows G.2.2) := by
    by_cases he : (decorated σ π).sq ∈ T.keptSquares
    · simp only [he,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
      change _ ∈ rows (placement T s c)
      rw [rows_placement T s c]
      exact Finset.mem_map.mpr ⟨_,he,rfl⟩
    · simp [he]
  have hc (w : Fin (decorated σ π).shape.circles) :
      c w ∈ select (decide (w ∉ (termRaw σ π b).keptCircles)) (colsWith G) := by
    by_cases he : w∈(termRaw σ π b).keptCircles
    · simp only [he,not_true_eq_false,decide_false,select,Bool.false_eq_true,ite_false]
      exact (cols_placement T s c).symm ▸ Finset.mem_map.mpr ⟨w,he,rfl⟩
    · simp [he,select]
  have hb := decorated_boundary_eq_dec σ π
  simp only [secondaryBox,Bool.false_eq_true,ite_false,mem_box]
  refine ⟨?_,Finset.mem_singleton.mpr (congrArg c hb.1.symm),Finset.mem_singleton.mpr (congrArg c hb.2.symm),
    hc ((decorated σ π).dec 2),hc ((decorated σ π).dec 3)⟩
  by_cases he : (decorated σ π).sq ∈ T.keptSquares <;> simpa [physicalEdit,Edit.row,secondaryMask,G,T] using hr

theorem secondary_normalized (M : ℕ) (hσ : ∀u w,σ.index u w + 4 ≤ M) (hM : 4≤ M) :
    let U := decorated σ π
    (linCoeff d 4 (U.shape.index U.sq) U.dec b)^2 * mass (place (termRaw σ π b).index s c)
      ≤ ((M:ℝ)*(d:ℝ)⁻¹)^4 * mass (place σ.index (sourceRows σ π s) (sourceCols σ π c)) := by
  let U := decorated σ π
  have hU (u : Fin U.shape.squares) (w : Fin U.shape.circles) : U.shape.index u w + 4 ≤ M := by
    rcases lt_freshSquares_or_eq_liftSquare σ π u with h | ⟨u,rfl⟩
    · rw [decorated_index_eq_zero_of_fresh_square _ _ _ _ h];omega
    rcases lt_freshCircles_or_eq_liftCircle σ π w with h | ⟨w,rfl⟩
    · rw [decorated_index_eq_zero_of_fresh_circle _ _ _ _ h];omega
    rw [decorated_index_lift]
    exact hσ _ _
  have H := normalized_term_of_degree (M:=M) (σ:=U.shape) U.sq U.dec b (hU U.sq) s c
  dsimp only
  rw [←place_decorated σ π s c]
  exact H

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `secondary_family` -/

section

/-! # Normalized squared energy of all labeled nonleading second collisions -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier.Secondary
open BipartiteShape PatternExpansion
variable {ι : Type*} [Fintype ι] (σ : ι → BipartiteShape) {d m N : ℕ}

abbrev Base := Σ i,(σ i).Labeling d m
abbrev Raw := Σ i,DecorLabels (σ i) d m

noncomputable def baseOutput (z : Base σ (d:=d) (m:=m)) : Output d m :=
  let T := σ z.1
  ((z.2.2 T.left,z.2.2 T.right),place T.index z.2.1 z.2.2)

noncomputable def baseWeight (w : ι→ℝ) (z : Base σ (d:=d) (m:=m)) := |w z.1| *Real.sqrt (mass (baseOutput σ z).2)
noncomputable def inputKernel (w : ι→ℝ) (F : PinnedTable d m) :=
  ∑z : Base σ (d:=d) (m:=m), if integerOutput (baseOutput σ z)=F then baseWeight σ w z else 0

noncomputable def base (x : Raw σ (d:=d) (m:=m)) : Base σ (d:=d) (m:=m) := ⟨x.1,(packed _ x.2).1⟩
noncomputable def edit (x : Raw σ (d:=d) (m:=m)) : Edit d m := (packed _ x.2).2
noncomputable def encode (x : Raw σ (d:=d) (m:=m)) := (integerOutput (baseOutput σ (base σ x)),edit σ x)
noncomputable def mask (x : Raw σ (d:=d) (m:=m)) := secondaryMask (σ x.1) x.2.1 x.2.2.1
noncomputable def output (x : Raw σ (d:=d) (m:=m)) : Output d m :=
  let T := termRaw (σ x.1) x.2.1 x.2.2.1
  let c := x.2.2.2.2
  ((c T.left,c T.right),place T.index x.2.2.2.1 c)
noncomputable def scalar (w : ι→ℝ) (x : Raw σ (d:=d) (m:=m)) : ℝ :=
  let U := decorated (σ x.1) x.2.1
  w x.1*linCoeff d 4 (U.shape.index U.sq) U.dec x.2.2.1
noncomputable def normalized (w : ι→ℝ) (x : Raw σ (d:=d) (m:=m)) :=
  scalar σ w x*Real.sqrt (mass (output σ x).2)

omit [Fintype ι] in
/-- The row and boundary coordinates for the unedited graph are recoverable from its original labels and four edits. -/
theorem base_edit_injective : Function.Injective (fun x : Raw σ (d:=d) (m:=m) => (base σ x,edit σ x)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hb := congrArg Prod.fst h
  have hi : i=j := congrArg Sigma.fst hb
  subst j
  have he := congrArg Prod.snd h
  exact congrArg (Sigma.mk i) (packed_injective _ (Prod.ext (eq_of_heq (Sigma.mk.inj hb).2) he))

omit [Fintype ι] in
theorem normalized_le (w : ι→ℝ) (M : ℕ) (hM : 4≤ M) (hσ : ∀i u a,(σ i).index u a+4≤ M)
    (x : Raw σ (d:=d) (m:=m)) : |normalized σ w x| ≤ ((M:ℝ)*(d:ℝ)⁻¹)^2*baseWeight σ w (base σ x) := by
  let U := decorated (σ x.1) x.2.1
  let A := linCoeff d 4 (U.shape.index U.sq) U.dec x.2.2.1
  have H := secondary_normalized (σ x.1) x.2.1 x.2.2.2.1 x.2.2.2.2 x.2.2.1 M (hσ x.1) hM
  change A^2*mass (output σ x).2 ≤ ((M:ℝ)*(d:ℝ)⁻¹)^4*mass (baseOutput σ (base σ x)).2 at H
  have hh : |A| *Real.sqrt (mass (output σ x).2) ≤ ((M:ℝ)*(d:ℝ)⁻¹)^2*Real.sqrt (mass (baseOutput σ (base σ x)).2) := by
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mp
    simpa only [mul_pow,sq_abs,Real.sq_sqrt (mass_nonneg _),←pow_mul] using H
  change |(w x.1*A)*Real.sqrt (mass (output σ x).2)| ≤ _*(|w x.1| *_)
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc,mul_left_comm _ |w x.1|]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

def valid (x : Raw σ (d:=d) (m:=m)) := TermValid (σ x.1) x.2.1 x.2.2.1

omit [Fintype ι] in
theorem target_eq (x : Raw σ (d:=d) (m:=m)) (hx : valid σ x) :
    secondaryTarget (encode σ x) = integerOutput (output σ x) :=
  secondary_physical_target (σ x.1) _ _ _ _ hx

theorem energy_of_code (w : ι→ℝ) (D : Finset (Raw σ (d:=d) (m:=m))) (q L : ℝ) (hq : 0≤ q) (hL : 0≤ L)
    (hD : ∀x∈D,valid σ x) (hnorm : ∀x∈D,|normalized σ w x|≤ q*baseWeight σ w (base σ x))
    (hprice : let E:=D.image (encode σ)
      ∀a : PinnedTable d m×Edit d m→ℝ,(∀z∈E,|a z|≤ q*inputKernel σ w z.1) →
        (∑y∈E.image secondaryTarget,(∑z∈E.filter (fun z=>secondaryTarget z=y),a z)^2)≤
        L*∑F∈E.image Prod.fst,(inputKernel σ w F)^2) :
    energy D (fun x=>integerOutput (output σ x)) (normalized σ w) ≤
      L*energy Finset.univ (fun z : Base σ (d:=d) (m:=m)=>integerOutput (baseOutput σ z)) (baseWeight σ w) := by
  let p := encode (d:=d) (m:=m) σ
  let E := D.image p
  let K := inputKernel σ w (d:=d) (m:=m)
  let Y := fun x : Raw σ (d:=d) (m:=m) => integerOutput (output σ x)
  let a := fun z => ∑x∈D.filter (fun x => p x=z),normalized σ w x
  have hbound z (_ : z∈E) : |a z| ≤ q*K z.1 := by
    change _ ≤ q*∑b,if integerOutput (baseOutput σ b)=z.1 then baseWeight σ w b else 0
    rw [Finset.mul_sum]
    apply fiber_abs D p z (base σ) _ (normalized σ w)
    · intro b
      split_ifs
      · exact mul_nonneg hq (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      · simp only [mul_zero,le_refl]
    · intro x hx h
      rw [ite_eq_left (show integerOutput (baseOutput σ (base σ x))=z.1 from congrArg Prod.fst h)]
      exact hnorm x hx
    · intro x hx y hy hxz hyz he
      have hed := congrArg Prod.snd (hxz.trans hyz.symm)
      exact base_edit_injective σ (Prod.ext he hed)
  have HH := hprice a hbound
  unfold energy
  have him : D.image Y=E.image secondaryTarget := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x hx => (target_eq σ _ (hD x hx)).symm
  change (∑ y∈D.image Y,(∑x∈D.filter (fun x=>Y x=y),_)^2)≤_
  rw [him]
  refine (le_of_eq ?_).trans (HH.trans (mul_le_mul_of_nonneg_left ?_ hL))
  · apply Finset.sum_congr rfl
    intro y _
    apply congrArg (·^2)
    dsimp only [a,E]
    change _ = ∑z∈(D.image p).filter (fun z=>secondaryTarget z=y),∑x∈D.filter (fun x=>p x=z),normalized σ w x
    rw [←fiber_trans]
    apply Finset.sum_congr _ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx,he⟩ => ⟨hx,(target_eq σ _ (hD _ hx)).trans he⟩,fun ⟨hx,he⟩ => ⟨hx,(target_eq σ _ (hD _ hx)).symm.trans he⟩⟩
  · have hs' : E.image Prod.fst ⊆ Finset.univ.image (fun z : Base σ (d:=d) (m:=m) => integerOutput (baseOutput σ z)) := by
      rintro F hF
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (base σ x))
    simp only [Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => sq_nonneg _)

theorem mask_energy (w : ι→ℝ) (M : ℕ) (hd : 1≤ d) (hN : 1≤ N) (hm : m≤ d^2)
    (hM : 4≤ M) (hσ : ∀i u a,(σ i).index u a+4≤ M) (ha : ∀i,GeometricWord.Admissible (σ i))
    (hs : ∀i,(σ i).squares+1≤ N) (hc : ∀i,(σ i).circles+2≤ N)
    (h : SecondaryMask) (hb : h.forward+h.reverse≤3) (D : Finset (Raw σ (d:=d) (m:=m)))
    (hD : ∀x∈D,valid σ x ∧ mask σ x=h) :
    energy D (fun x => integerOutput (output σ x)) (normalized σ w) ≤
      (256*(M:ℝ)^4*(N:ℝ)^6/(d:ℝ))*energy Finset.univ (fun z : Base σ (d:=d) (m:=m) => integerOutput (baseOutput σ z)) (baseWeight σ w) := by
  let p := encode (d:=d) (m:=m) σ
  let E := D.image p
  let Y := fun x : Raw σ (d:=d) (m:=m) => integerOutput (output σ x)
  have hF z (hz : z∈E) : z.2∈secondaryBox true h z.1 ∧ (rows z.1.2.2).card≤ N ∧ (colsWith z.1).card≤ N := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [←(hD x hx).2]
    exact ⟨secondary_physical_forward _ _ _ _ _ (ha x.1),
      (rows_card (σ x.1) _ _).trans (by have := hs x.1;omega),
      (cols_card (σ x.1) _ _).trans (by have := hc x.1;omega)⟩
  have hR z (hz : z∈E) : let G:=secondaryTarget z
      z.2∈secondaryBox false h G ∧ (rows G.2.2).card≤ N ∧ (colsWith G).card≤ N := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hfit := secondary_physical_reverse (σ x.1) x.2.1 x.2.2.2.1 x.2.2.2.2 x.2.2.1 (hD x hx).1
    rw [←(hD x hx).2]
    refine ⟨hfit,?_⟩
    rw [show secondaryTarget (p x)=Y x from target_eq σ _ (hD x hx).1]
    let T := termRaw (σ x.1) x.2.1 x.2.2.1
    have hts : T.squares≤ N := by
      change (decorated (σ x.1) x.2.1).shape.squares≤ N
      rw [decorated_squares];have hh := hs x.1;unfold freshSquares;split_ifs <;> omega
    have htc : T.circles≤ N := by
      change (decorated (σ x.1) x.2.1).shape.circles≤ N
      rw [decorated_circles];have hh := hc x.1;unfold freshCircles;split_ifs <;> omega
    exact ⟨(rows_card T _ _).trans hts,(cols_card T _ _).trans htc⟩
  have hmatch z (hz : z∈E) : boundaryMatch z := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact secondary_physical_match (σ x.1) x.2.1 x.2.2.2.1 x.2.2.2.2 x.2.2.1
  apply energy_of_code σ w D _ _ (sq_nonneg _) (by positivity) (fun x hx => (hD x hx).1)
    (fun x _ => normalized_le σ w M hM hσ x)
  dsimp only
  intro a hbound
  exact secondary_edit_energy hd hN hm M h hb E a (inputKernel σ w) hF hR hmatch hbound

end EllipsoidFitting.Graph.DerivativeFourier.Secondary

end
