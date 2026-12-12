import graph.polynomial.vertical.secondary_family
import proof.initial.pair_derivative_family
import graph.polynomial.vertical.rsc_partition
import proof.polynomial.vertical.created.trace
import proof.initial.pair_rsc_split

/-!
# Old trace

This module collects the following parts, each in its own section:

- `expansion`: Exact physical-word expansion of the remaining derivative matrix
- `energy`: Frobenius second moment of the actual signed old-row remainder
- `old_trace`: The repeated sample as the all-zero marked sector in a fourfold trace
-/

/-! ## `expansion` -/

section

/-! # Exact physical-word expansion of the remaining derivative matrix -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open BipartiteShape PatternExpansion InitialSourceDerivative OriginalEstimatesProof
  HorizontalPins Quantitative ProperRecursion InitialRootedWick.SourcePins

variable {d m j : ℕ} {f : DerivationTree →₀ ℝ}

noncomputable def singleRest (v : Fin m → Fin d → ℝ) (τ : FramedShape) : Mat d :=
  ∑ p ∈ rscRestTerms τ.toShape, termCoeff τ.toShape d m p.1 p.2 • (termShape τ.toShape p.1 p.2).matrix v

theorem field_linear (v : Fin m → Fin d → ℝ) (H : FramedCombination) :
    rscRestField H v = Finsupp.linearCombination ℝ (singleRest v) H := by
  rw [rscRestField_eq_sum]
  rfl

private theorem term_unprune (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)
    (v : Fin m → Fin d → ℝ) :
    termCoeff σ d m π b • (termShape σ π b).matrix v =
      if TermValid σ π b ∧ (decorated σ π).shape.left ≠ (decorated σ π).shape.right then
        linCoeff d 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b •
          (termRaw σ π b).matrix v else 0 := by
  by_cases hb : (decorated σ π).shape.left = (decorated σ π).shape.right
  · simp [termCoeff,hb]
  by_cases hv : TermValid σ π b
  · rw [ite_eq_left ⟨hv,hb⟩]
    simp only [termCoeff,ite_eq_right hb,termShape]
    rw [matrix_eq_prune (termRaw σ π b),smul_smul]
  · have he := linCoeff_eq_zero_of_not_valid d _ _ _ hv
    simp [termCoeff,he,hv]

def keptPattern (σ : BipartiteShape) (terms : Finset (Pattern σ × (Fin 4 → Bool))) (x : DecorLabels σ d m) :=
  (x.1,x.2.1) ∈ terms ∧ TermValid σ x.1 x.2.1 ∧ (decorated σ x.1).shape.left ≠ (decorated σ x.1).shape.right

noncomputable def decorOutput (σ : BipartiteShape) (x : DecorLabels σ d m) : Output d m :=
  let T := termRaw σ x.1 x.2.1
  ((x.2.2.2 T.left,x.2.2.2 T.right),place T.index x.2.2.1 x.2.2.2)

theorem selected_pattern_entry (σ : BipartiteShape) (terms : Finset (Pattern σ × (Fin 4 → Bool)))
    (wgt : ℝ) (v : Fin m → Fin d → ℝ) (p : Fin d × Fin d) :
    (∑ t ∈ terms,wgt * (termCoeff σ d m t.1 t.2 * (termShape σ t.1 t.2).matrix v p.1 p.2)) =
      ∑x : DecorLabels σ d m,if keptPattern σ terms x then
        (if (decorOutput σ x).1=p then wgt*linCoeff d 4 ((decorated σ x.1).shape.index (decorated σ x.1).sq)
          (decorated σ x.1).dec x.2.1 else 0)*basis (decorOutput σ x).2 v else 0 := by
  rw [Fintype.sum_sigma]
  have hL : (∑ t ∈ terms,wgt * (termCoeff σ d m t.1 t.2 * (termShape σ t.1 t.2).matrix v p.1 p.2)) =
      ∑ π : Pattern σ, ∑ b : Fin 4 → Bool,
        if (π,b) ∈ terms ∧ TermValid σ π b ∧ (decorated σ π).shape.left ≠ (decorated σ π).shape.right then
          wgt * (linCoeff d 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b *
            (termRaw σ π b).matrix v p.1 p.2) else 0 := by
    let g := fun t : Pattern σ × (Fin 4 → Bool) =>
      if t ∈ terms ∧ TermValid σ t.1 t.2 ∧
        (decorated σ t.1).shape.left ≠ (decorated σ t.1).shape.right then
        wgt * (linCoeff d 4 ((decorated σ t.1).shape.index (decorated σ t.1).sq) (decorated σ t.1).dec t.2 *
          (termRaw σ t.1 t.2).matrix v p.1 p.2) else 0
    change _ = ∑ π, ∑ b,g (π,b)
    refine Eq.trans ?_ (Fintype.sum_prod_type g)
    rw [← Finset.sum_subset (Finset.subset_univ (terms))
      (f:=g) (fun t _ ht => by simp [g,ht])]
    refine Finset.sum_congr rfl fun t ht => ?_
    dsimp only [g]
    have he := congrArg (fun A : Mat d => A p.1 p.2) (term_unprune σ t.1 t.2 v)
    by_cases ha : TermValid σ t.1 t.2 ∧ (decorated σ t.1).shape.left ≠ (decorated σ t.1).shape.right
    · rw [ite_eq_left ha] at he
      rw [ite_eq_left ⟨ht,ha⟩]
      exact congrArg (wgt*·) he
    · simp only [ha,ht,true_and,ite_false,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at he ⊢
      rw [he,mul_zero]
  rw [hL]
  apply Finset.sum_congr rfl
  intro π _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  let T := termRaw σ π b
  let A := linCoeff d 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b
  by_cases h : (π,b) ∈ terms ∧ TermValid σ π b ∧ (decorated σ π).shape.left ≠ (decorated σ π).shape.right
  · rw [ite_eq_left h,Fintype.sum_prod_type]
    change wgt * (A * ∑ s : Fin T.squares ↪ Fin m, ∑ c : Fin T.circles ↪ Fin d,
      if c T.left=p.1 ∧ c T.right=p.2 then T.labelingWeight v s c else 0) = _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    let x : DecorLabels σ d m := ⟨π,b,s,c⟩
    change _ = if keptPattern σ terms x then _ else _
    rw [ite_eq_left (show keptPattern σ terms x from h)]
    by_cases he : c T.left = p.1 ∧ c T.right = p.2
    · have hp : (decorOutput σ x).1 = p := Prod.ext he.1 he.2
      rw [ite_eq_left he,ite_eq_left hp]
      change _ = (wgt*A)*basis (place T.index s c) v
      rw [basis_place,mul_assoc]
    · have hp : (decorOutput σ x).1 ≠ p := fun e => he ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
      rw [ite_eq_right he,ite_eq_right hp,mul_zero,mul_zero,zero_mul]
  · rw [ite_eq_right h]
    symm
    exact Finset.sum_eq_zero fun z _ => ite_eq_right (show ¬ keptPattern σ terms (⟨π,b,z⟩ : DecorLabels σ d m) from h)

theorem field_entry (v : Fin m → Fin d → ℝ) (p : Fin d × Fin d) :
    rscRestField (properHorizontalChain f j) v p.1 p.2 =
      ∑ x : Record f j d m, if x.admitted then
        (if x.output.1 = p then x.scalar else 0) * basis x.output.2 v else 0 := by
  rw [field_linear]
  simp only [properHorizontalChain,map_sum,Finsupp.linearCombination_single,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,singleRest,Finset.mul_sum,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  let σ := wordShape w
  let wgt := ∏ i, f (w i).val
  have he := selected_pattern_entry σ (rscRestTerms σ) wgt v p
  rw [Fintype.sum_sigma] at he
  apply he.trans
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : keptPattern σ (rscRestTerms σ) ⟨π,y⟩
  · rw [ite_eq_left hx,ite_eq_left (show Record.admitted (⟨w,π,y⟩ : Record f j d m) from hx)]
    rfl
  · rw [ite_eq_right hx,ite_eq_right (show ¬ Record.admitted (⟨w,π,y⟩ : Record f j d m) from hx)]

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `energy` -/

section

/-! # Frobenius second moment of the actual signed old-row remainder -/

open MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open InitialSourceDerivative OriginalEstimatesProof HorizontalPins Quantitative ProperRecursion

private theorem energy_coe {X Y : Type*} [DecidableEq Y] (D : Finset X) (P : X → Y) (a : X → ℝ) :
    energy Finset.univ (fun t : D => P t.val) (fun t => a t.val) = energy D P a := by
  have hi : Finset.univ.image (fun t : D => P t.val) = D.image P := by
    ext y
    simp
  unfold energy
  rw [hi]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  rw [Finset.sum_filter,Finset.sum_filter]
  exact Finset.sum_coe_sort D (fun x => if P x=y then a x else 0)
  
/-- Parseval for an entrywise physical expansion, including its variable matrix endpoints. -/
theorem integral_matrix_energy {d m : ℕ} {ι : Type*} (D : Finset ι) (out : ι→ Output d m)
    (coef : ι→ℝ) (X : (Fin m→ Fin d→ℝ)→ Mat d)
    (hX : ∀ v (p : Fin d × Fin d),X v p.1 p.2 =
      ∑ x∈D,(if (out x).1=p then coef x else 0)*basis (out x).2 v) :
    (∫ v,frobInner (X v) (X v) ∂gaussianSample d m) =
      energy D (fun x => integerOutput (out x)) (fun x => coef x*Real.sqrt (mass (out x).2)) := by
  let Y := fun x : D => out x.val
  let a := fun x : D => coef x.val
  let entry := fun p : Fin d × Fin d => fun v : Fin m → Fin d → ℝ =>
    ∑ x : D,(if (Y x).1=p then a x else 0)*basis (Y x).2 v
  have hp p v : X v p.1 p.2=entry p v := by
    rw [hX]
    exact (Finset.sum_coe_sort D _).symm
  have hi p : IsPolyFn (entry p) := IsPolyFn.sum _ (fun x _ => (basis_poly (Y x).2).smul _)
  have hg v : frobInner (X v) (X v) = ∑ p : Fin d × Fin d,(entry p v)^2 := by
    rw [frobInner_eq_sum,Fintype.sum_prod_type]
    simp only [←pow_two]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun k _ => congrArg (·^2) (hp (i,k) v)
  simp_rw [hg]
  rw [integral_finsetSum _ (fun p _ => ((hi p).pow 2).integrable)]
  exact (matrix_parseval Y a).trans (energy_coe D (fun x => integerOutput (out x)) (fun x => coef x*Real.sqrt (mass (out x).2)))

theorem integral_rest_eq_energy {d m j : ℕ} (f : DerivationTree →₀ ℝ) :
    (∫ v : Fin m → Fin d → ℝ,
      frobInner (rscRestField (properHorizontalChain f j) v) (rscRestField (properHorizontalChain f j) v)
        ∂gaussianSample d m) =
    energy (Finset.univ.filter (fun x : Record f j d m => x.admitted))
      (fun x => integerOutput x.output) Record.normalized := by
  apply integral_matrix_energy _ Record.output Record.scalar
  intro v p
  rw [field_entry,Finset.sum_filter]

theorem integral_chain_rest_le {d m j S N : ℕ} {f : DerivationTree →₀ ℝ} {γ : ℝ}
    (hd : 1 ≤ d) (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2)
    (hf : ∀ t ∈ f.support,Cactus.Proper t) (hs : ∀ t ∈ f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hj : 2 ≤ j) (hN : 2*(j*S)+3 ≤ N) :
    (∫ v : Fin m → Fin d → ℝ,
      frobInner (rscRestField (properHorizontalChain f j) v) (rscRestField (properHorizontalChain f j) v)
        ∂gaussianSample d m) ≤ 2*16^2*256*6^4*(N:ℝ)^10/(d:ℝ) := by
  rw [integral_rest_eq_energy]
  let D := Finset.univ.filter (fun x : Record f j d m => x.admitted)
  let Y := fun x : Record f j d m => integerOutput x.output
  let U := (256:ℝ)*6^4*(N:ℝ)^8*(d:ℝ)⁻¹^2
  let κ := horizontalWordKernel f (by omega : 0< j) (d:=d) (m:=m)
  have H (h : Mask) : energy (D.filter (fun x => x.mask=h)) Y Record.normalized ≤ U * ∑ F,(κ F)^2 :=
    sector_energy hd hj hf hs hN _ _ (fun x hx =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2,(Finset.mem_filter.mp hx).2⟩)
  have hc : Fintype.card Mask = 16 := by decide
  have hh := energy_partition D Y Record.normalized Record.mask
  rw [hc] at hh
  have he := (Finset.sum_le_sum (fun h _ => H h)).trans_eq
    (show (∑ _ : Mask, U * ∑ F,(κ F)^2) = 16*(U*∑F,(κ F)^2) by simp [hc])
  refine hh.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  have hm := unpinned_word_mass (N:=N) hd hγ hcal hf hs hv (by omega : 0< j) (by omega)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (show 0≤ U by dsimp [U];positivity)) (by positivity)) (by positivity)).trans_eq ?_
  dsimp [U]
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp

end EllipsoidFitting.Graph.DerivativeFourier

end

/-! ## `old_trace` -/

section

/-! # The repeated sample as the all-zero marked sector in a fourfold trace -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.DerivativeFourier
open InitialWrapHermite InitialRootedWick.SourcePins SeedFirstWrapContractions WrapProductBridge
  HorizontalSpaceSupport OriginalEstimatesProof

variable {d m : ℕ}

private theorem old_entry (τ : FramedShape) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    repeatedSampleCollision τ v i j =
      ∑ x : InitialAssignment τ d m, (if x.2.2.2 = 0 then (1:ℝ) else 0) * assignmentTerm τ v x i j := by
  classical
  by_cases hij : i=j
  · simp [repeatedSampleCollision,assignmentTerm,ValidAssignment,hij]
  simp only [repeatedSampleCollision,ite_eq_right hij,InitialAssignment,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [assignmentTerm,ValidAssignment,hij,Marked,coefficient,termProduct_factor,extraDegree,Fin.prod_univ_four,
    extraCoordinate,interaction,mul_comm,mul_assoc,mul_left_comm]

private theorem weighted_assignments (τ : Fin 4 → FramedShape) (hrow : ∀ b,(τ b).DegreeFourRows)
    (i j : Fin 4 → Fin d) (wt : ∀ b, InitialAssignment (τ b) d m → ℝ) :
    (∫ v,∏ b, (∑ x : InitialAssignment (τ b) d m,wt b x * assignmentTerm (τ b) v x (i b) (j b)) ∂gaussianSample d m) =
      ∑ x : ∀ b, InitialAssignment (τ b) d m, (∏ b,wt b (x b)) *
        (if ∀b,ValidAssignment (τ b) (x b) (i b) (j b) then
          (Nat.card (GlobalNumericPairing (productDegree τ (fun b => (x b).2.2.2)) (productCoordinate τ
            (fun b => (x b).1) (fun b => (x b).2.1) (fun b => (x b).2.2.1) i j)):ℝ) *
            (d:ℝ)⁻¹^(2*∑ b,((τ b).squares+1)) else 0) := by
  simp only [Fintype.prod_sum,Finset.prod_mul_distrib]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,assigned_wick τ hrow]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> rfl
  · intro x _
    exact ((IsPolyFn.prod Finset.univ (fun b _ => assignmentTerm_poly (τ b) (x b) _ _)).smul _).integrable

private theorem old_product_le (τ : Fin 4 → FramedShape) (hrow : ∀ b,(τ b).DegreeFourRows)
    (i j : Fin 4 → Fin d) :
    (∫ v : Fin m → Fin d → ℝ,∏ b,repeatedSampleCollision (τ b) v (i b) (j b) ∂gaussianSample d m) ≤
      ∫ v,∏ b,positiveInitialSum (τ b) v (i b) (j b) ∂gaussianSample d m := by
  have H := weighted_assignments (m:=m) τ hrow i j (fun _ x => if x.2.2.2=0 then 1 else 0)
  have G := weighted_assignments (m:=m) τ hrow i j (fun _ _ => 1)
  simp only [one_mul,Finset.prod_const_one] at G
  simp_rw [old_entry,positiveInitialSum_eq_assignments]
  rw [H,G]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_of_le_one_left
  · split <;> positivity
  · rw [Fintype.prod_ite_zero]
    split_ifs <;> simp

theorem old_trace_le (τ : Fin 4 → FramedShape) (hτ : ∀b,ProperHorizontalShape (τ b)) :
    (∫ v : Fin m → Fin d → ℝ,(List.ofFn (fun b => repeatedSampleCollision (τ b) v)).prod.trace ∂gaussianSample d m) ≤
      initialTraceMass τ (fun _ => false) d m := by
  have H := integral_positiveInitialSum_trace_eq_count (d:=d) (m:=m) τ hτ (by decide)
  rw [←H]
  simp_rw [matrixProduct_trace_eq_cyclic_entries _ (by decide : 0<4)]
  have hp (τ : FramedShape) (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => repeatedSampleCollision τ v i j) := by
    simp_rw [old_entry]
    exact IsPolyFn.sum _ (fun x _ => (assignmentTerm_poly τ x i j).smul _)
  rw [integral_finsetSum,integral_finsetSum]
  · apply Finset.sum_le_sum
    intro e _
    by_cases h : CyclicTraceEndpoints e
    · simp only [h,ite_true]
      exact old_product_le τ (fun b => degreeFourRows_of_horizontalShape (hτ b)) _ _
    · simp [h]
  · intro e _
    by_cases h : CyclicTraceEndpoints e
    · simp only [h,ite_true]
      exact (IsPolyFn.prod _ (fun b _ => positiveInitialSum_isPolyFn _ _ _)).integrable
    · simp [h]
  · intro e _
    by_cases h : CyclicTraceEndpoints e
    · simp only [h,ite_true]
      exact (IsPolyFn.prod _ (fun b _ => hp _ _ _)).integrable
    · simp [h]

end EllipsoidFitting.Graph.DerivativeFourier

end
