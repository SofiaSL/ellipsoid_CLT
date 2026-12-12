import roadmap.critical_vertical_native_band

/-! The two centered inverse paths in a native cross moment can change the physical
Hermite array on at most their combined number of visited rows. The rows outside
these paths must match in every coordinate. -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Graph.BipartiteShape Quantitative ProperRecursion
  OriginalEstimatesProof Graph.HorizontalPins Graph.GramRankOne Graph.MPInverse
  Quantitative.polynomialWitness AngularProjection HorizontalSpaceSupport

open private usesRows sparseTestZero path_shift_zero pathEntry pathEntry_poly
  wordTerm wordTerm_poly sum_wordTerm from roadmap.critical_vertical_path_mean
open private piece_as_word pieceWeight nativeTerm_poly from roadmap.critical_vertical_native_band

variable {d m : ℕ}

/-- Number of original sample rows on which the two Hermite index arrays differ. -/
noncomputable def rowDistance (F G : FourierIndex d m) : ℕ :=
  (Finset.univ.filter (fun r => F r ≠ G r)).card

theorem rowDistance_comm (F G : FourierIndex d m) : rowDistance F G = rowDistance G F := by
  simp only [rowDistance,ne_comm]

private theorem pair_sparse_zero (F G : FourierIndex d m) :
    sparseTestZero (rowDistance F G) (fun v => coordinateHermite F v * coordinateHermite G v) := by
  classical
  intro S Q hQ hS hc
  obtain ⟨r,hr,hout⟩ := Finset.not_subset.mp
    (fun h => hc.not_ge (Finset.card_le_card h : rowDistance F G ≤ S.card))
  have hdiff : F r ≠ G r := (Finset.mem_filter.mp hr).2
  cases m with
  | zero => exact Fin.elim0 r
  | succ m =>
    apply integral_fresh_mul_zero (gaussianPoint d) r _ _
      (((coordinateHermite_isPolyFn F).mul (coordinateHermite_isPolyFn G)).mul hQ).integrable
    · intro w
      have hcut (A : FourierIndex d (m+1)) (x : Fin d → ℝ) :
          coordinateHermite A (r.insertNth x w) =
          RowMoments.rowHermite (A r) x * coordinateHermite (fun i => A (r.succAbove i)) w := by
        simp [coordinateHermite,Fin.prod_univ_succAbove _ r,RowMoments.rowHermite]
      simp only [hcut,mul_mul_mul_comm (RowMoments.rowHermite (F r) _) _ (RowMoments.rowHermite (G r) _) _,
        integral_mul_const,RowMoments.integral_rowHermite_mul,ite_eq_right hdiff,zero_mul]
    · intro w
      refine ⟨Q (r.insertNth 0 w),fun x => hS _ _ (fun t ht => ?_)⟩
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show t ≠ r from fun he => hout (he ▸ ht))
      simp

private theorem hermite_path_cross_zero (hd : 0 < d) (F G : FourierIndex d m) (p q : ℝ[X])
    (i j u v : Fin d) (r s : Fin m) (hc : p.natDegree + q.natDegree + 2 < rowDistance F G) :
    (∫ x : Fin m → Fin d → ℝ,
      (coordinateHermite F x * pathEntry p i j r x) * (coordinateHermite G x * pathEntry q u v s x)
        ∂gaussianSample d m) = 0 := by
  have hA := (coordinateHermite_isPolyFn F).mul (coordinateHermite_isPolyFn G)
  have h₁ := path_shift_zero hd hA (pair_sparse_zero F G) p i j r
  have h₂ := path_shift_zero hd (hA.mul (pathEntry_poly hd p i j r)) h₁ q u v s
  have he := h₂ ∅ (fun _ => 1) (IsPolyFn.const 1) (fun _ _ _ => rfl) (by simp; omega)
  convert he using 1
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- Compatibility compares the complete labeled row signatures, independently of the
two choices of matrix endpoints. -/
def pathTablesCompatible (τ σ : BipartiteShape) (hτ : ∀ x y, τ.index x y ≤ 2)
    (hσ : ∀ x y, σ.index x y ≤ 2) (d m W : ℕ) : Prop :=
  ∃ (F G : FourierIndex d m) (i j u v : Fin d),
    τ.matrixFourier hτ i j F ≠ 0 ∧ σ.matrixFourier hσ u v G ≠ 0 ∧ rowDistance F G ≤ W

private theorem term_as_fourier {k : ℕ} {f : DerivationTree →₀ ℝ} (w : Fin k → f.support)
    (h : ∀ x y, (wordShape w).index x y ≤ 2) (p : ℝ[X]) (i j : Fin d) (r : Fin m)
    (x : Fin m → Fin d → ℝ) :
    wordTerm w p (i,j,r) x = ∑ F ∈ ((wordShape w).matrixFourier h i j (m:=m)).support,
      (wordShape w).matrixFourier h i j F * (coordinateHermite F x * pathEntry p i j r x) := by
  change (wordShape w).matrix x i j * _ = _
  rw [←fourierEval_matrixFourier (wordShape w) h,fourierEval_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc ..)

/-- An incompatible pair of words has identically zero path cross moment, including
words of equal cost. No geometric restrictions on the trees enter the bound. -/
theorem word_path_cross_moment_zero_of_tables (hd : 0 < d) {j k : ℕ} {f g : DerivationTree →₀ ℝ}
    (hj : 0 < j) (hk : 0 < k) (w : Fin j → f.support) (u : Fin k → g.support)
    (γ θ : ℝ) (L R : ℕ)
    (hn : ¬pathTablesCompatible (wordShape w) (wordShape u) (TerminalChain.word_fourier_geometry hj w).1
      (TerminalChain.word_fourier_geometry hk u).1 d m (L+R+2)) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (centeredPath v γ L) ((wordShape w).matrix v) *
      frobInner (centeredPath v θ R) ((wordShape u).matrix v) ∂gaussianSample d m) = 0 := by
  let p := mpInversePolynomial γ L
  let q := mpInversePolynomial θ R
  let H := (TerminalChain.word_fourier_geometry hj w).1
  let T := (TerminalChain.word_fourier_geometry hk u).1
  simp_rw [sum_wordTerm,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ =>
    ((wordTerm_poly hd w p a).mul (wordTerm_poly hd u q b)).integrable))]
  apply Finset.sum_eq_zero
  rintro ⟨i,j',r⟩ _
  rw [integral_finsetSum _ (fun b _ => ((wordTerm_poly hd w p _).mul (wordTerm_poly hd u q b)).integrable)]
  apply Finset.sum_eq_zero
  rintro ⟨y,z,s⟩ _
  let A := (wordShape w).matrixFourier H i j' (m:=m)
  let B := (wordShape u).matrixFourier T y z (m:=m)
  let U := fun (F G : FourierIndex d m) (x : Fin m → Fin d → ℝ) =>
    (coordinateHermite F x*pathEntry p i j' r x)*(coordinateHermite G x*pathEntry q y z s x)
  have hI (F G : FourierIndex d m) : Integrable (U F G) (gaussianSample d m) :=
    (((coordinateHermite_isPolyFn F).mul (pathEntry_poly hd p ..)).mul
      ((coordinateHermite_isPolyFn G).mul (pathEntry_poly hd q ..))).integrable
  have he (x : Fin m → Fin d → ℝ) : wordTerm w p (i,j',r) x * wordTerm u q (y,z,s) x =
      ∑ F ∈ A.support, ∑ G ∈ B.support, (A F*B G)*U F G x := by
    rw [term_as_fourier w H,term_as_fourier u T,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro F _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun G _ => by dsimp only [A,B,U]; ring)
  change (∫ x, wordTerm w p (i,j',r) x * wordTerm u q (y,z,s) x ∂gaussianSample d m) = 0
  simp_rw [he]
  rw [integral_finsetSum _ (fun F _ => integrable_finsetSum _ (fun G _ => (hI F G).const_mul _))]
  apply Finset.sum_eq_zero
  intro F hF
  rw [integral_finsetSum _ (fun G _ => (hI F G).const_mul _)]
  apply Finset.sum_eq_zero
  intro G hG
  have hgap : L+R+2 < rowDistance F G := lt_of_not_ge fun h =>
    hn ⟨F,G,i,j',y,z,Finsupp.mem_support_iff.mp hF,Finsupp.mem_support_iff.mp hG,h⟩
  have hp := mpInversePolynomial_natDegree_le γ L
  have hq := mpInversePolynomial_natDegree_le θ R
  rw [integral_const_mul,show (∫ x, U F G x ∂gaussianSample d m) = 0 from
    hermite_path_cross_zero hd F G p q i j' y z r s (by dsimp [p,q]; omega),mul_zero]

/-- Two native pieces have labelings whose complete Hermite row arrays differ on at
most W sample rows. -/
def nativeTablesCompatible (τ σ : FramedShape) (d m W : ℕ) : Prop :=
  ∃ (hτ : ∀ x y, τ.toShape.index x y ≤ 2) (hσ : ∀ x y, σ.toShape.index x y ≤ 2),
    pathTablesCompatible τ.toShape σ.toShape hτ hσ d m W

theorem native_piece_cross_moment_zero_of_tables (hd : 0 < d) {N M : ℕ} {τ σ : FramedShape}
    (hτ : ProperHorizontalShape τ) (hσ : ProperHorizontalShape σ)
    (a : Option (Fin (N+1))) (b : Option (Fin (M+1))) (γ θ : ℝ) (L R : ℕ)
    (hn : ¬nativeTablesCompatible (nativePieceShape τ a) (nativePieceShape σ b) d m (L+R+2)) :
    (∫ v : Fin m → Fin d → ℝ,
      frobInner (centeredPath v γ L) ((nativePieceShape τ a).toShape.matrix v) *
      frobInner (centeredPath v θ R) ((nativePieceShape σ b).toShape.matrix v) ∂gaussianSample d m) = 0 := by
  obtain ⟨j,f,w,hj,hw,_⟩ := piece_as_word hτ a
  obtain ⟨k,g,u,hk,hu,_⟩ := piece_as_word hσ b
  rw [←hw,←hu]
  apply word_path_cross_moment_zero_of_tables hd hj hk
  intro h
  apply hn
  unfold nativeTablesCompatible
  rw [←hw,←hu]
  exact ⟨_,_,h⟩

/-- The full signed band equals the sum over the subset of shape pairs with
compatible labeled row arrays. -/
theorem nativeBandSum_eq_table_sum (hd : 0 < d) (γ : ℝ) (H : FramedCombination) (hH : H ∈ horizontalSpace) :
    let L := mpLongInverseCap 1280 d 0
    let n := fun a : NativeSlot H d => nativePieceCost a.2.val a.1
    let τ := fun a : NativeSlot H d => nativePieceShape a.2.val a.1
    nativeBandSum d m γ H =
      ∑ a : NativeSlot H d, ∑ b ∈ Finset.univ.filter (fun b : NativeSlot H d =>
          (n a ≤ n b+2*L+2 ∧ n b ≤ n a+2*L+2) ∧ nativeTablesCompatible (τ a) (τ b) d m (2*L+2)),
        ∫ v : Fin m → Fin d → ℝ, nativeTerm v γ H a * nativeTerm v γ H b ∂gaussianSample d m := by
  intro L n τ
  unfold nativeBandSum
  apply Finset.sum_congr rfl
  intro a _
  symm
  apply Finset.sum_subset (fun b hb => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩)
  intro b hb hn
  have hn' : ¬nativeTablesCompatible (τ a) (τ b) d m (2*L+2) := fun hh =>
    hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2,hh⟩)
  have he := native_piece_cross_moment_zero_of_tables (m:=m) hd (horizontalSpace_support hH _ a.2.property)
    (horizontalSpace_support hH _ b.2.property) a.1 b.1 γ γ L L (by simpa only [two_mul] using hn')
  simp only [nativeTerm,mul_mul_mul_comm (pieceWeight .. * H _) _ (pieceWeight .. * H _) _,integral_const_mul]
  rw [show mpLongInverseCap 1280 d 0 = L from rfl,he,mul_zero]

private def rowTwos (F : FourierIndex d m) (r : Fin m) : ℕ :=
  ∑ b, if (F r b).val = 2 then 1 else 0

private theorem placed_row_twos (τ : FramedShape) (hτ : ∀ x y, τ.toShape.index x y ≤ 2)
    (s : Fin τ.toShape.squares ↪ Fin m) (c : Fin τ.toShape.circles ↪ Fin d) (a : Fin τ.toShape.squares) :
    rowTwos (τ.toShape.placedIndex hτ s c) (s a) =
      ∑ b, if τ.toShape.index a b = 2 then 1 else 0 := by
  symm
  apply Fintype.sum_of_injective c c.injective
  · intro b hb
    rw [τ.toShape.placedIndex_eq_zero_of_not_mem_circleRange hτ s c _ hb]
    decide
  · intro b
    rw [placedIndex_apply]

private theorem rowTwos_of_not_mem (τ : FramedShape) (hτ : ∀ x y, τ.toShape.index x y ≤ 2)
    (s : Fin τ.toShape.squares ↪ Fin m) (c : Fin τ.toShape.circles ↪ Fin d) {r : Fin m} (hr : r ∉ Set.range s) :
    rowTwos (τ.toShape.placedIndex hτ s c) r = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  rw [τ.toShape.placedIndex_eq_zero_of_not_mem_squareRange hτ s c hr]
  decide

private theorem fourier_twos (τ : FramedShape) (hτ : ∀ x y, τ.toShape.index x y ≤ 2)
    (i j : Fin d) (F : FourierIndex d m) (hn : τ.toShape.matrixFourier hτ i j F ≠ 0) :
    (∑ r, rowTwos F r) = τ.secondCount := by
  rw [matrixFourier_coeff] at hn
  obtain ⟨⟨s,c⟩,hc⟩ := Finset.card_ne_zero.mp (by exact_mod_cast hn :
    (τ.toShape.matchingLabelings hτ i j F).card ≠ 0)
  rw [←(Finset.mem_filter.mp hc).2.2.2]
  symm
  apply Fintype.sum_of_injective s s.injective
  · exact fun _ hb => rowTwos_of_not_mem τ hτ s c hb
  · exact fun a => (placed_row_twos τ hτ s c a).symm

private theorem fourier_row_twos_le (τ : FramedShape) (hτ : ∀ x y, τ.toShape.index x y ≤ 2)
    (hp : τ.toShape.ParentPairs) (hr : τ.DegreeFourRows) (i j : Fin d) (F : FourierIndex d m)
    (hn : τ.toShape.matrixFourier hτ i j F ≠ 0) (r : Fin m) : rowTwos F r ≤ 1 := by
  rw [matrixFourier_coeff] at hn
  obtain ⟨⟨s,c⟩,hc⟩ := Finset.card_ne_zero.mp (by exact_mod_cast hn :
    (τ.toShape.matchingLabelings hτ i j F).card ≠ 0)
  rw [←(Finset.mem_filter.mp hc).2.2.2]
  by_cases hs : r ∈ Set.range s
  · obtain ⟨a,rfl⟩ := hs
    rw [placed_row_twos τ hτ s c a]
    obtain ⟨b,_,_,hb,_⟩ := hp a
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun (q : Fin τ.toShape.circles) _ =>
      show 2 * (if τ.toShape.index a q = 2 then 1 else 0) + (if q = b then 1 else 0)
          ≤ τ.toShape.index a q from by split_ifs <;> subst_vars <;> omega)
    rw [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
    have htotal : (∑ q, τ.toShape.index a q) = 4 := hr a a.isLt
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,htotal] at hsum
    omega
  · rw [rowTwos_of_not_mem τ hτ s c hs]
    decide

private theorem native_piece_row_geometry {N : ℕ} {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (a : Option (Fin (N+1))) :
    (nativePieceShape τ a).toShape.ParentPairs ∧ (nativePieceShape τ a).DegreeFourRows := by
  obtain ⟨j,f,w,hj,hw,_⟩ := piece_as_word hτ a
  let ts := List.ofFn (fun i => Cactus.encode (w i).val)
  have hpair : (FramedShape.chain ts).toShape.ParentPairs ∧ (FramedShape.chain ts).DegreeFourRows := by
    constructor
    · apply FramedShape.chain_parentPairs
      · intro he
        have := congrArg List.length he
        simp [ts] at this
        omega
      · intro σ hσ
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hσ
        exact Cactus.encode_parentPairs _
      · intro σ hσ
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hσ
        exact Cactus.encode_boundaryConnected _
    · apply FramedShape.chain_degreeFourRows
      intro σ hσ
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hσ
      exact Cactus.encode_degreeFourRows _
  refine ⟨hw ▸ hpair.1,?_⟩
  have he : ∀ r : Fin (nativePieceShape τ a).toShape.squares,
      (∑ b, (nativePieceShape τ a).toShape.index r b) = 4 := by
    rw [←hw]
    exact fun r => hpair.2 _ r.isLt
  exact fun r hr => he ⟨r,hr⟩

/-- A compatible pair of native pieces can change its number of second-Hermite
edges by at most one per visited row. This count is exactly the sum of the
terminal leaf counts and is unchanged on wrapping a stem. -/
theorem nativeTablesCompatible_leaf_band {N M W : ℕ} {τ σ : FramedShape}
    (hτ : ProperHorizontalShape τ) (hσ : ProperHorizontalShape σ)
    (a : Option (Fin (N+1))) (b : Option (Fin (M+1)))
    (hc : nativeTablesCompatible (nativePieceShape τ a) (nativePieceShape σ b) d m W) :
    τ.secondCount ≤ σ.secondCount + W ∧ σ.secondCount ≤ τ.secondCount + W := by
  obtain ⟨ht,hu,F,G,i,j,u,v,hF,hG,hD⟩ := hc
  let T := nativePieceShape τ a
  let U := nativePieceShape σ b
  have htgeom := native_piece_row_geometry hτ a
  have hugeom := native_piece_row_geometry hσ b
  have hft := fourier_twos T ht i j F hF
  have hgu := fourier_twos U hu u v G hG
  have htp : T.secondCount = τ.secondCount := by cases a <;> simp [T,nativePieceShape]
  have hup : U.secondCount = σ.secondCount := by cases b <;> simp [U,nativePieceShape]
  have count (A B : FourierIndex d m) (ha : ∀ r, rowTwos A r ≤ 1) :
      (∑ r, rowTwos A r) ≤ (∑ r, rowTwos B r) + rowDistance A B := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun (r : Fin m) _ =>
      show rowTwos A r ≤ rowTwos B r + (if A r ≠ B r then 1 else 0) from by
        by_cases h : A r = B r
        · simp [rowTwos,h]
        · have := ha r; simp only [ite_eq_left h]; omega
    simpa only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,rowDistance] using hh
  have ha := count F G (fourier_row_twos_le T ht htgeom.1 htgeom.2 _ _ _ hF)
  have hb := count G F (fourier_row_twos_le U hu hugeom.1 hugeom.2 _ _ _ hG)
  rw [rowDistance_comm G F] at hb
  omega

end EllipsoidFitting.Roadmap.VerticalPolynomial
