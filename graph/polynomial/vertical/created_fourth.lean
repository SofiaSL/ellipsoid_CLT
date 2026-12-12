import graph.polynomial.vertical.initial_expansion
import graph.polynomial.horizontal.profile
import graph.polynomial.vertical.initial_inventory

/-!
# Created fourth

This module collects the following parts, each in its own section:

- `initial_slices`: Labeled-word mass on a fixed initial vertical profile
- `initial_records`: Every nonzero labeled trace summand has an admissible finite profile
- `initial_fourth`: The fourth moment of the true initial vertical collision at polynomial arity
- `created_fourth`: Four fresh marked copies of a horizontal word of any positive arity
-/

/-! ## `initial_slices` -/

section

/-! # Labeled-word mass on a fixed initial vertical profile -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport HorizontalPins OriginalEstimatesProof Quantitative
variable {d m j : ℕ} {f : DerivationTree →₀ ℝ}

noncomputable def wordWeight (hj : 0< j) (w : HorizontalLabeledWord f j d m) : ℝ :=
  labeledWordCoefficient w * Real.sqrt (fourierWeight (labeledWordTable hj w))

private theorem wordWeight_nonneg (hj : 0< j) (w : HorizontalLabeledWord f j d m) :
    0 ≤ wordWeight hj w :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _)

noncomputable def rawFourierWeight (hj : 0< j) (x : Raw f j d m) :=
  ∏ b, wordWeight hj (words x b)

private theorem kernel_slice {J : Type} [Fintype J] (hj : 0< j) (F : J → FourierIndex d m) :
    (∑ w : J → HorizontalLabeledWord f j d m,
      if (fun u => labeledWordTable hj (w u)) = F then ∏ u,wordWeight hj (w u) else 0) =
      ∏ u, horizontalWordKernel f hj (F u) := by
  let cell := fun u (w : HorizontalLabeledWord f j d m) =>
    if labeledWordTable hj w=F u then wordWeight hj w else 0
  have row (u) : ∑ w, cell u w = horizontalWordKernel f hj (F u) := by
    unfold horizontalWordKernel
    rw [←labeledWord_kernel hj]
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : labeledWordTable hj w=F u <;> simp [cell,wordWeight,he]
  calc
    _ = ∑ w : J → HorizontalLabeledWord f j d m,∏ u,cell u (w u) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases he : (fun u => labeledWordTable hj (w u))=F
      · rw [ite_eq_left he]
        exact Finset.prod_congr rfl (fun u _ => (ite_eq_left (congrFun he u)).symm)
      · rw [ite_eq_right he]
        obtain ⟨u,hu⟩ : ∃ u,labeledWordTable hj (w u)≠F u := by
          by_contra! hn
          exact he (funext hn)
        exact (Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)).symm
    _ = ∏ u,∑ w,cell u w := (Fintype.prod_sum _).symm
    _ = _ := Finset.prod_congr rfl (fun u _ => row u)

abbrev FitsProfile {A C : Fin 4 → ℕ} (pr : ∀u,Fin (A u) ↪ Fin m) (pc : ∀u,Fin (C u) ↪ Fin d)
    (E : Fin 4 → FourierIndex d m) (B : Fin 4 → ℕ) (F : Fin 4 → FourierIndex d m) : Prop :=
  ∃ X : HorizontalNetwork.Edge (Fin 4) → FourierIndex d m, ∀ u,Fits pr pc E B u (F u) (HorizontalNetwork.row (Fin 4) X u)

theorem profile_word_mass (hj : 0< j) {A C : Fin 4 → ℕ} (pr : ∀u,Fin (A u) ↪ Fin m) (pc : ∀u,Fin (C u) ↪ Fin d)
    (E : Fin 4 → FourierIndex d m) (B : Fin 4 → ℕ) :
    (∑ w : Fin 4 → HorizontalLabeledWord f j d m,
      if FitsProfile pr pc E B (fun u => labeledWordTable hj (w u)) then ∏ u,wordWeight hj (w u) else 0) =
      profileMass pr pc E B (fun _ => horizontalWordKernel f hj) := by
  classical
  let cond := FitsProfile pr pc E B
  let V := fun w : Fin 4 → HorizontalLabeledWord f j d m => fun u => labeledWordTable hj (w u)
  let wt := fun w : Fin 4 → HorizontalLabeledWord f j d m => ∏ u,wordWeight hj (w u)
  let cell := fun w F => if cond F ∧ V w=F then wt w else 0
  calc
    _ = ∑ w,∑ F,cell w F := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_eq_single (V w)]
      · by_cases h : cond (V w)
        · exact (ite_eq_left h).trans (ite_eq_left ⟨h,rfl⟩).symm
        · exact (ite_eq_right h).trans (ite_eq_right (fun he => h he.1)).symm
      · intro F _ hn
        exact ite_eq_right (fun h => hn h.2.symm)
      · simp
    _ = ∑ F,∑ w,cell w F := Finset.sum_comm
    _ = _ := by
      unfold profileMass
      apply Finset.sum_congr (by ext; simp)
      intro F _
      by_cases h : cond F
      · rw [ite_eq_left h,←kernel_slice hj F]
        simp only [cell,h,true_and,V,wt]
        exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
      · rw [ite_eq_right h]
        simp only [cell,h,false_and,ite_false,Finset.sum_const_zero]

/-- A fixed symbolic root tuple and four independent labeled source words
recover the full rooted labeling. Summing the selected tuples therefore
pays only the cardinality of the recorded root addresses. -/
theorem fixed_slice_mass (hj : 0< j) (S : Finset (Raw f j d m))
    {r c : ℕ} (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d)
    {A C : Fin 4 → ℕ} (pr : ∀u,Fin (A u) ↪ Fin m) (pc : ∀u,Fin (C u) ↪ Fin d)
    (E : Fin 4 → FourierIndex d m) (B : Fin 4 → ℕ)
    (hroot : ∀ x∈S, ∃ a : RootData r c, placeRoots rs cs a=roots x)
    (hfit : ∀ x∈S,FitsProfile pr pc E B (fun u => labeledWordTable hj (words x u))) :
    (∑ x ∈ S,rawFourierWeight hj x) ≤ (r:ℝ)^4*(c:ℝ)^8 *
      profileMass pr pc E B (fun _ => horizontalWordKernel f hj) := by
  classical
  let pack (x : S) := ((hroot x.val x.property).choose,words x.val)
  have hi : Function.Injective pack := by
    intro a b he
    apply Subtype.ext
    apply words_and_roots_injective
    exact Prod.ext (congrArg Prod.snd he) ((hroot a.val a.property).choose_spec.symm.trans
      ((congrArg (placeRoots rs cs) (congrArg Prod.fst he)).trans (hroot b.val b.property).choose_spec))
  let wt := fun w : Fin 4 → HorizontalLabeledWord f j d m =>
    if FitsProfile pr pc E B (fun u => labeledWordTable hj (w u)) then ∏ u,wordWeight hj (w u) else 0
  have hw (w) : 0 ≤ wt w := by
    dsimp only [wt];split <;> first | exact Finset.prod_nonneg (fun _ _ => wordWeight_nonneg _ _) | exact le_rfl
  calc
    _ = ∑ x : S,rawFourierWeight hj x.val := (Finset.sum_coe_sort _ _).symm
    _ ≤ ∑ t : RootData r c × (Fin 4 → HorizontalLabeledWord f j d m),wt t.2 :=
      Finset.sum_le_sum_of_injOn pack hi.injOn (Finset.subset_univ _)
        (fun x _ => (ite_eq_left (hfit x.val x.property)).symm.le) (fun t _ _ => hw t.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : RootData r c,∑ w,wt w)=_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
        rootData_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
      exact congrArg (fun t => (r:ℝ)^4*(c:ℝ)^8*t) (profile_word_mass hj pr pc E B)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_records` -/

section

/-! # Every nonzero labeled trace summand has an admissible finite profile -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport HorizontalPins OriginalEstimatesProof Quantitative

abbrev Record (z d m : ℕ) := Σ r : Fin (2*z+59), Σ c : Fin (2*z+59), Σ M : Membership r.val c.val,
  ((Fin r.val ↪ Fin m) × (Fin c.val ↪ Fin d)) × Tables M

namespace Record
variable {z d m : ℕ} (P : Record z d m)
abbrev M := P.2.2.1
abbrev rs := P.2.2.2.1.1
abbrev cs := P.2.2.2.1.2
abbrev T := P.2.2.2.2
noncomputable abbrev R := ∑ u, Fintype.card (Row P.M u)
noncomputable abbrev B (u) := 1+4*Fintype.card (Row P.M u)+2*Fintype.card (Col P.M u)
noncomputable abbrev factor := (32:ℝ)^(4*P.R+16)*(d:ℝ)⁻¹^8

variable {j : ℕ} {f : DerivationTree →₀ ℝ}
def Covers (N : ℕ) (k : Fin 4 → Fin 5) (hj : 0< j) (x : Raw f j d m) : Prop :=
  InitialProfileValid N z P.M ∧
  (∃ a,placeRoots P.rs P.cs a=roots x) ∧
  FitsProfile (rowPin P.M P.rs) (colPin P.M P.cs) (placeTables P.M P.rs P.cs P.T) P.B
    (fun u => labeledWordTable hj (words x u)) ∧ rawTerm k x ≤ P.factor*rawFourierWeight hj x
end Record

variable {d m j N S : ℕ} {f : DerivationTree →₀ ℝ}

private theorem counts_of_range {a b k : ℕ} (P : Fin a ↪ Fin k) (Q : Fin b ↪ Fin k)
    (h : ∀ i,P i∈Set.range Q) : a≤ b := by
  choose g hg using h
  have hi : Function.Injective g := fun i i' he => P.injective ((hg i).symm.trans ((congrArg Q he).trans (hg i')))
  simpa using Fintype.card_le_of_injective g hi

private theorem word_cap (hj : 0< j) (P : Fin N ↪ Fin m) (Q : Fin S ↪ Fin d)
    (w : HorizontalLabeledWord f j d m) {U : ℕ} (hs : ∀ t∈f.support,t.cost≤ U)
    (h : UsesPins P Q (labeledWordTable hj w)) : N≤ j*U ∧ S≤2*(j*U)+1 := by
  let τ := wordShape w.1
  have ht := ProperRecursion.TerminalChain.word_fourier_geometry hj w.1
  have hr : N≤τ.squares := counts_of_range P w.2.1 (by
    intro i
    obtain ⟨k,hk⟩ := h.1 i
    exact by_contra fun hn => hk (τ.placedIndex_eq_zero_of_not_mem_squareRange ht.1 w.2.1 w.2.2 hn k))
  have hc : S≤τ.circles := counts_of_range Q w.2.2 (by
    intro i
    obtain ⟨k,hk⟩ := h.2 i
    exact by_contra fun hn => hk (τ.placedIndex_eq_zero_of_not_mem_circleRange ht.1 w.2.1 w.2.2 k hn))
  have hsize : (∑ i, (w.1 i).val.cost) ≤ j*U :=
    (Finset.sum_le_sum (fun i _ => hs _ (w.1 i).property)).trans_eq (by simp)
  exact ⟨hr.trans (ht.2.2.2.1.trans_le hsize),hc.trans (ht.2.2.2.2.trans_le (by omega))⟩

theorem record_of_source_geometry_with_counts (hj : 0< j)
    (hwordShape : ∀ w : Fin j → f.support,ProfileShape (framedWord w)) (hs : ∀t∈f.support,t.cost≤ S)
    (hN : 2*(j*S)+1≤ N) (k : Fin 4 → Fin 5)
    (hgap : ∀ (w : Fin 4 → Fin j → f.support) (p : Pattern (fun b => framedWord (w b))),
      Pairing p k → AllSectorMarked p k → 2≤ dimensionDeficit p) (x : Raw f j d m) (hx : rawTerm k x≠0) :
    let z := (dimensionDeficit x.2.pattern).toNat
    2≤ z ∧ ∃ P : Record z d m, P.Covers N k (by omega : 0< j) x ∧
      P.R = pinnedRows x.2.pattern ∧ (∑u,Fintype.card (Col P.M u)) = pinnedCols x.2.pattern := by
  rcases x with ⟨w,l⟩
  obtain ⟨⟨p,rs,cs⟩,hl⟩ := (classLabelingEquiv (fun b => framedWord (w b)) d m).surjective l
  change p.ofClassLabels rs cs=l at hl
  subst l
  let l := p.ofClassLabels rs cs
  let x : Raw f j d m := ⟨w,l⟩
  have he := Pattern.ofClassLabels_pattern p rs cs
  have hm : AllSectorMarked p k := by
    by_contra hn
    exact hx (by simp [rawTerm,he,hn])
  have hn : Nat.card (Pairing p k) ≠ 0 := fun hz => hx (by simp [rawTerm,he,hm,hz])
  obtain ⟨W⟩ := (Nat.card_ne_zero.mp hn).1
  have hshape (b) : ProfileShape (framedWord (w b)) := hwordShape (w b)
  let z := (dimensionDeficit p).toNat
  have hz := hgap w p W hm
  have hz' : (z:ℤ)=dimensionDeficit p := by dsimp only [z]; omega
  have ha := exact_surplus p k W hshape hm
  have hb := pinned_incidence_bound p k W hshape hm
  have hr : (rowPins p).card<2*z+59 := by omega
  have hc : (colPins p).card<2*z+59 := by omega
  let M := actualMembership p
  let rows := rootRowPlacement p rs
  let cols := rootColPlacement p cs
  let T := actualTables p k hshape rs cs
  let P : Record z d m := ⟨⟨_,hr⟩,⟨_,hc⟩,M,(rows,cols),T⟩
  let hpos : 0< j := by omega
  have hword (u) : labeledWordTable hpos (words x u)=sourceTable p hshape rs cs u := words_table_actual ..
  obtain ⟨Y,hY⟩ := actual_profile_fits p k hshape rs cs W hm
  have hsmall (u) : Fintype.card (Row M u)≤ N ∧ Fintype.card (Col M u)≤ N := by
    obtain ⟨h1,h2⟩ := word_cap hpos (rowPin M rows u) (colPin M cols u) (words x u) hs
      (by rw [hword];exact (hY u).1)
    omega
  have hR := actual_rows_sum p
  have hC := actual_cols_sum p
  dsimp only
  rw [he]
  refine ⟨by omega,P,⟨?_,actual_root_data w p rs cs,⟨Y,fun u => ?_⟩,?_⟩,hR,hC⟩
  · change InitialProfileValid N z M
    unfold InitialProfileValid
    simp only [M,actual_rows_sum,actual_cols_sum]
    exact ⟨by omega,by omega,fun u => (hsmall u).1,fun u => (hsmall u).2⟩
  · change Fits _ _ _ _ u (labeledWordTable hpos (words x u)) _
    rw [hword]
    exact hY u
  · have hB := normalized_pairing p k hshape rs cs (by decide) W hm
    let a := ∏ b,coeff (w b)
    have hnon : 0≤ a := Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    have hw : rawFourierWeight hpos x = a*∏ b,Real.sqrt (fourierWeight (sourceTable p hshape rs cs b)) := by
      simp only [rawFourierWeight,wordWeight,hword,Finset.prod_mul_distrib]
      rfl
    change rawTerm k x ≤ (32:ℝ)^(4*(∑ u,Fintype.card (Row M u))+16)*(d:ℝ)⁻¹^8 * rawFourierWeight hpos x
    rw [hw]
    unfold rawTerm
    change (if AllSectorMarked l.pattern k then a * _ * _ else 0) ≤ _
    rw [show l.pattern=p from he,ite_eq_left hm,show (∑u,Fintype.card (Row M u))=pinnedRows p from hR]
    norm_num only [Nat.cast_ofNat,Nat.reduceMul] at hB
    nlinarith only [mul_le_mul_of_nonneg_left hB hnon]

theorem record_of_source_geometry (hj : 0< j)
    (hwordShape : ∀ w : Fin j → f.support,ProfileShape (framedWord w)) (hs : ∀t∈f.support,t.cost≤ S)
    (hN : 2*(j*S)+1≤ N) (k : Fin 4 → Fin 5)
    (hgap : ∀ (w : Fin 4 → Fin j → f.support) (p : Pattern (fun b => framedWord (w b))),
      Pairing p k → AllSectorMarked p k → 2≤ dimensionDeficit p) (x : Raw f j d m) (hx : rawTerm k x≠0) :
    let z := (dimensionDeficit x.2.pattern).toNat
    2≤ z ∧ ∃ P : Record z d m, P.Covers N k (by omega : 0< j) x := by
  obtain ⟨hz,P,hP,_⟩ := record_of_source_geometry_with_counts hj hwordShape hs hN k hgap x hx
  exact ⟨hz,P,hP⟩

theorem actual_record (hj : 2≤ j) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hN : 2*(j*S)+1≤ N) (k : Fin 4 → Fin 5) (x : Raw f j d m) (hx : rawTerm k x≠0) :
    let z := (dimensionDeficit x.2.pattern).toNat
    2≤ z ∧ ∃ P : Record z d m, P.Covers N k (by omega : 0< j) x := by
  have hshape (w : Fin j → f.support) : ProperHorizontalShape (framedWord w) :=
    ⟨j,hj,(fun i => (w i).val),(fun i => hf _ (w i).property),rfl⟩
  exact record_of_source_geometry (by omega) (fun w => Or.inl (hshape w)) hs hN k
    (fun w p W hm => dimensionDeficit_ge_traceOrder (q:=2) p k W (by decide) (fun b => hshape (w b)) hm) x hx

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `initial_fourth` -/

section

/-! # The fourth moment of the true initial vertical collision at polynomial arity -/

open scoped BigOperators Classical Matrix.Norms.L2Operator
open MeasureTheory
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open InitialWrapHermite HorizontalPins Quantitative ProperRecursion HorizontalMPEvolution OriginalEstimatesProof
variable {d m j S N : ℕ} {f : DerivationTree →₀ ℝ}

private noncomputable def recordPrice {z : ℕ} (P : Record z d m) (N : ℕ) :=
  if InitialProfileValid N z P.M then P.factor * ((P.1.val:ℝ)^4*(P.2.1.val:ℝ)^8) *
    Real.sqrt (∏ u,sourceSquare 4 d m N (Fintype.card (Row P.M u)) (Fintype.card (Col P.M u))) else 0

private theorem fixed_record {z : ℕ} (P : Record z d m) (hd : 0< d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2  ≤  γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : VerticalTailVariance.orderedMass γ f ≤ 1)
    (hj : 0< j) (hN : 2*(j*S)+1 ≤ N) (k : Fin 4 → Fin 5) :
    (∑ x : Raw f j d m, if P.Covers N k hj x then rawTerm k x else 0)  ≤  recordPrice P N := by
  classical
  by_cases h : InitialProfileValid N z P.M
  · let L := Finset.univ.filter (fun x : Raw f j d m => P.Covers N k hj x)
    have hw := fixed_slice_mass hj L P.rs P.cs (rowPin P.M P.rs) (colPin P.M P.cs)
      (placeTables P.M P.rs P.cs P.T) P.B (fun x hx => (Finset.mem_filter.mp hx).2.2.1)
      (fun x hx => (Finset.mem_filter.mp hx).2.2.2.1)
    have hk := fixed_profile_kernel (K:=4) hd hγ hcal f hf hs hv (fun _ => j) (fun _ => hj)
      (fun _ => hN) (rowPin P.M P.rs) (colPin P.M P.cs) (placeTables P.M P.rs P.cs P.T)
    have hf0 : 0 ≤ P.factor := by dsimp only [Record.factor];positivity
    rw [←Finset.sum_filter,recordPrice,ite_eq_left h]
    calc
      _  ≤  ∑ x ∈ L,P.factor*rawFourierWeight hj x := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.2.2.2)
      _ = P.factor*(∑ x ∈ L,rawFourierWeight hj x) := (Finset.mul_sum ..).symm
      _  ≤  P.factor * (((P.1.val:ℝ)^4*(P.2.1.val:ℝ)^8) * _) :=
        mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hk (by positivity))) hf0
      _ = _ := (mul_assoc ..).symm
  · simp only [recordPrice,ite_eq_right h]
    apply le_of_eq (Finset.sum_eq_zero _)
    intro x _
    exact ite_eq_right (fun hc => h hc.1)

private theorem sum_record_prices (z d m N : ℕ) :
    (∑ P : Record z d m, recordPrice P N) = initialProfileStratum d m N z := by
  classical
  unfold initialProfileStratum
  rw [←Fin.sum_univ_eq_sum_range]
  simp_rw [←Fin.sum_univ_eq_sum_range]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr (by ext;simp)
  intro r _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr (by ext;simp)
  intro c _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr (by ext;simp)
  intro M _
  by_cases h : InitialProfileValid N z M
  · let F := (32:ℝ)^(4*(∑ u,Fintype.card (Row M u))+16)*(d:ℝ)⁻¹^8*
        ((r.val:ℝ)^4*(c.val:ℝ)^8)*Real.sqrt (∏u,sourceSquare 4 d m N (Fintype.card (Row M u)) (Fintype.card (Col M u)))
    change (∑ _ : ((Fin r.val ↪ Fin m) × (Fin c.val ↪ Fin d)) × Tables M,
      if InitialProfileValid N z M then F else 0) = _
    rw [ite_eq_left h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ite_eq_left h,initialProfilePrice]
    simp only [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fin,Nat.cast_mul,
      Nat.card_eq_fintype_card (α:=Tables M),F]
    ring
  · simp [recordPrice,Record.M,h]

theorem raw_sector_le_of_records {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : VerticalTailVariance.orderedMass γ f ≤ 1)
    (hj : 0< j) (hN : 2*(j*S)+1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hNm : 2*N ≤ m) (hNd : 2*N ≤ d) (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ))
    (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/420:ℝ)) (k : Fin 4 → Fin 5)
    (hcover : ∀ x : Raw f j d m, rawTerm k x≠0 →
      let z := (dimensionDeficit x.2.pattern).toNat
      2≤ z ∧ ∃ P : Record z d m,P.Covers N k hj x) :
    (∑ x : Raw f j d m,rawTerm k x) ≤ 2*(d:ℝ)^(-(1/3):ℝ) := by
  classical
  let deficit (x : Raw f j d m) := (dimensionDeficit x.2.pattern).toNat
  let Z := (Finset.univ.image deficit).filter (fun z => 2 ≤ z)
  have hbudget := initial_profile_budget hd (by omega : 1 ≤ N) hm hm' hNm hNd hvol hlarge Z
    (fun _ hz => (Finset.mem_filter.mp hz).2)
  let I := Σ z : Z,Record z.val d m
  let cover := fun (P : I) (x : Raw f j d m) => P.2.Covers N k hj x
  have hc (x : Raw f j d m) (hx : rawTerm k x≠0) : ∃ P : I, cover P x := by
    obtain ⟨hz,P,hP⟩ := hcover x hx
    have hmem : deficit x∈Z := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),hz⟩
    exact ⟨⟨⟨_,hmem⟩,P⟩,hP⟩
  have H := sum_le_cover (fun x : Raw f j d m => rawTerm k x≠0) cover (rawTerm k) (rawTerm_nonneg k) hc
  refine le_trans (b:=∑ P : I,∑ x : Raw f j d m, if cover P x then rawTerm k x else 0) ?_ ?_
  · apply le_trans (b:=_) _ H
    apply le_of_eq (Finset.sum_congr (by ext;simp) _)
    intro x _
    by_cases h : rawTerm k x=0 <;> simp [h]
  apply (Finset.sum_le_sum (fun P _ => fixed_record P.2 hd hγ hcal hf hs hv hj hN k)).trans
  rw [Fintype.sum_sigma]
  simp_rw [sum_record_prices]
  exact (Finset.sum_coe_sort Z (initialProfileStratum d m N)).le.trans hbudget

/-- Only original marked and paired rooted traces enter the sum. Every
one has deficit at least two and one of the counted finite profiles. -/
theorem integral_chain_fourth_le {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : VerticalTailVariance.orderedMass γ f ≤ 1)
    (hj : 2 ≤ j) (hN : 2*(j*S)+1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hNm : 2*N ≤ m) (hNd : 2*N ≤ d) (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ))
    (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/420:ℝ)) :
    (∫ v : Fin m → Fin d → ℝ,‖horizontalPositiveInitialCollision (properHorizontalChain f j) v‖^4
      ∂gaussianSample d m)  ≤  (5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ) := by
  classical
  apply (integral_chain_le_raw hj hf).trans
  have bound (k : Fin 4 → Fin 5) : (∑ x : Raw f j d m,rawTerm k x) ≤ 2*(d:ℝ)^(-(1/3):ℝ) :=
    raw_sector_le_of_records hd hγ hcal hf hs hv (by omega) hN hm hm' hNm hNd hvol hlarge k
      (actual_record hj hf hs hN k)
  exact (Finset.sum_le_sum (fun k _ => bound k)).trans_eq (by norm_num [mul_assoc];ring)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end

/-! ## `created_fourth` -/

section

/-! # Four fresh marked copies of a horizontal word of any positive arity

The source may be one encoded stem. At all other arities it is an actual
horizontal concatenation. All four source kernels use their polynomial
cutoffs and their original signed source coefficients.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open HorizontalSpaceSupport Quantitative
variable {d m j S N : ℕ} {f : DerivationTree →₀ ℝ}

theorem positive_word_geometry (hj : 0< j) (hf : ∀t∈f.support,Cactus.Proper t) (w : Fin j → f.support) :
    ProfileShape (framedWord w) := by
  by_cases hj2 : 2 ≤ j
  · exact Or.inl ⟨j,hj2,(fun i => (w i).val),(fun i => hf _ (w i).property),rfl⟩
  · obtain rfl : j=1 := by omega
    exact Or.inr ⟨(w 0).val,by simp [framedWord,List.ofFn_succ,FramedShape.chain]⟩

theorem fresh_raw_fourth_le {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hv : VerticalTailVariance.orderedMass γ f ≤ 1)
    (hj : 0< j) (hN : 2*(j*S)+1 ≤ N) (hm : d^2 ≤ 8*m) (hm' : m ≤ d^2)
    (hNm : 2*N ≤ m) (hNd : 2*N ≤ d) (hvol : (N:ℝ) ≤ (d:ℝ)^(1/100:ℝ))
    (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/420:ℝ)) :
    (∑ k : Fin 4 → Fin 5, if ∀ b,k b≠0 then ∑ x : Raw f j d m,rawTerm k x else 0) ≤
      (5:ℝ)^4*2*(d:ℝ)^(-(1/3):ℝ) := by
  classical
  have hpos := positive_word_geometry hj hf
  have H (k : Fin 4 → Fin 5) : (if ∀ b,k b≠0 then ∑ x : Raw f j d m,rawTerm k x else 0) ≤
      2*(d:ℝ)^(-(1/3):ℝ) := by
    split
    next hk =>
      apply raw_sector_le_of_records hd hγ hcal hf hs hv hj hN hm hm' hNm hNd hvol hlarge k
      apply record_of_source_geometry hj hpos hs hN
      intro w p W mark
      have hh := fresh_dimensionDeficit p k W (fun b => hpos (w b)) mark hk (by decide)
      omega
    next => positivity
  exact (Finset.sum_le_sum (fun k _ => H k)).trans_eq (by norm_num [mul_assoc];ring)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins

end
