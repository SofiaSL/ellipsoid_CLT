import roadmap.critical_boundary_columns

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion BipartiteShape
variable {d m : ℕ}

private noncomputable def block (u : Fin d → Fin 3) (x : Fin d → ℝ) : ℝ :=
  ∏ k, (sampleHermite d (u k)).eval (x k)

private theorem block_zero (x : Fin d → ℝ) : block (fun _ => 0) x = 1 := by
  simp [block]

private theorem block_mean (u : Fin d → Fin 3) (hu : ∃ k, u k ≠ 0) :
    (∫ x, block u x ∂gaussianPoint d) = 0 := by
  have hne : (fun _ : Fin 1 => u) ≠ (fun _ _ => 0) := by
    obtain ⟨k,hk⟩ := hu
    exact fun he => hk (congrFun (congrFun he 0) k)
  have h := coordinateHermite_orthogonal hne
  simp only [coordinateHermite,Fin.prod_univ_one,Fin.val_zero,sampleHermite_zero,
    Polynomial.eval_one,Finset.prod_const_one,mul_one] at h
  exact ((measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp' (block u)).symm.trans h

private theorem row_graph_block_zero (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ a b, τ.toShape.index a b ≤ 2) (i j : Fin d) (u : Fin d → Fin 3)
    (hu : u i=0 ∨ u j=0) :
    (∫ x, τ.toShape.matrix (fun _ : Fin 1 => x) i j * block u x ∂gaussianPoint d) = 0 := by
  let c := τ.toShape.matrixFourier (d:=d) (m:=1) ht i j
  let G : FourierIndex d 1 := fun _ => u
  have relation (x : Fin 1 → Fin d → ℝ) : (fun _ : Fin 1 => x 0) = x :=
    funext fun a => congrArg x (Subsingleton.elim _ _)
  rw [←(measurePreserving_funUnique (gaussianPoint d) (Fin 1)).integral_comp']
  change (∫ x : Fin 1 → Fin d → ℝ, τ.toShape.matrix (fun _ : Fin 1 => x 0) i j *
    block u (x 0) ∂gaussianSample d 1) = 0
  have hb (x : Fin 1 → Fin d → ℝ) : block u (x 0) = coordinateHermite G x := by
    simp [block,coordinateHermite,G]
  simp_rw [relation,←fourierEval_matrixFourier τ.toShape ht,hb]
  change (∫ x, fourierEval x c * coordinateHermite G x ∂gaussianSample d 1) = 0
  have he (x) : coordinateHermite G x = fourierEval x (Finsupp.single G 1) := by
    simp [fourierEval]
  simp_rw [he]
  rw [integral_fourierEval_mul]
  simp only [fourierPairing,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro F hF
  have hn := Finsupp.mem_support_iff.mp hF
  have hFG : F ≠ G := by
    intro eq
    subst F
    rcases hu with hi|hj
    · have ht1 := (matrixFourier_unit_columns τ hτ ht i j i G hn).2 (Or.inl rfl)
      simpa [G,hi] using ht1
    · have ht1 := (matrixFourier_unit_columns τ hτ ht i j j G hn).2 (Or.inr rfl)
      simpa [G,hj] using ht1
  simp [Finsupp.single_eq_of_ne hFG]

private noncomputable def markedFactor (a : Fin m) (L : (Fin d → ℝ) → ℝ) (F : FourierIndex d m)
    (u : Fin m) (x : Fin d → ℝ) : ℝ :=
  (if a=u then L x else 1)*block (F u) x

private theorem marked_prod (a : Fin m) (L : (Fin d → ℝ) → ℝ) (F : FourierIndex d m)
    (v : Fin m → Fin d → ℝ) :
    (∏ u, markedFactor a L F u (v u)) = L (v a)*coordinateHermite F v := by
  simp only [markedFactor,Finset.prod_mul_distrib]
  have only_mark : (∏ u, if a=u then L (v u) else 1) = L (v a) := by
    rw [Finset.prod_eq_single a]
    · simp
    · intro u _ hu
      rw [ite_eq_right hu.symm]
    · simp
  rw [only_mark]
  rfl

private theorem two_mask_inner (A B : Fin m → (Fin d → ℝ) → ℝ)
    (S T : Finset (Fin m)) (hne : S ≠ T)
    (a_out : ∀ u ∉ S, ∀ x, A u x=1) (b_out : ∀ u ∉ T, ∀ x, B u x=1)
    (a_in : ∀ u ∈ S, (∫ x, A u x ∂gaussianPoint d) = 0)
    (b_in : ∀ u ∈ T, (∫ x, B u x ∂gaussianPoint d) = 0) :
    (∫ v, (∏ u, A u (v u))*(∏ u, B u (v u)) ∂gaussianSample d m) = 0 := by
  simp_rw [←Finset.prod_mul_distrib]
  change (∫ v, ∏ u, A u (v u)*B u (v u) ∂Measure.pi (fun _ => gaussianPoint d)) = 0
  rw [integral_fintype_prod_eq_prod (fun u x => A u x * B u x)]
  by_cases hs : S ⊆ T
  · obtain ⟨u,hu,hn⟩ := Finset.not_subset.mp (fun ht : T ⊆ S => hne (Finset.Subset.antisymm hs ht))
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    simpa only [a_out u hn,one_mul] using b_in u hu
  · obtain ⟨u,hu,hn⟩ := Finset.not_subset.mp hs
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    simpa only [b_out u hn,mul_one] using a_in u hu

private def usedRows (F : FourierIndex d m) : Finset (Fin m) :=
  Finset.univ.filter fun r => ∃ c, F r c ≠ 0

private theorem markedFactor_out (a : Fin m) (L : (Fin d → ℝ) → ℝ) (F : FourierIndex d m)
    (ha : a ∈ usedRows F) (u : Fin m) (hu : u ∉ usedRows F) (x : Fin d → ℝ) :
    markedFactor a L F u x = 1 := by
  have hn : a ≠ u := fun e => hu (e ▸ ha)
  have hf : F u = fun _ => 0 := funext fun k => by
    by_contra hk
    exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hk⟩)
  simp only [markedFactor,ite_eq_right hn,one_mul,hf,block_zero]

private theorem markedFactor_in (a : Fin m) (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ u v, τ.toShape.index u v ≤ 2) (i j : Fin d) (F : FourierIndex d m)
    (miss : F a i = 0 ∨ F a j = 0) (u : Fin m) (hu : u ∈ usedRows F) :
    (∫ x, markedFactor a (fun y => τ.toShape.matrix (fun _ : Fin 1 => y) i j) F u x
      ∂gaussianPoint d) = 0 := by
  by_cases e : a=u
  · subst u
    simpa only [markedFactor,ite_true] using row_graph_block_zero τ hτ ht i j (F a) miss
  · simpa only [markedFactor,ite_eq_right e,one_mul] using block_mean (F u) (Finset.mem_filter.mp hu).2

/-- After inserting a one-row graph factor on an occupied row, Hermite
atoms on distinct row sets remain orthogonal if that row misses one of
the two exterior coordinates. This also holds when the marked rows differ. -/
theorem marked_graph_atoms_orthogonal (τ : FramedShape) (hτ : τ.RegularColumns)
    (ht : ∀ u v, τ.toShape.index u v ≤ 2) (a b : Fin m) (i j k l : Fin d)
    (F G : FourierIndex d m) (ha : ∃ c, F a c ≠ 0) (hb : ∃ c, G b c ≠ 0)
    (hf : F a i=0 ∨ F a j=0) (hg : G b k=0 ∨ G b l=0)
    (hne : (Finset.univ.filter fun u => ∃ c, F u c ≠ 0) ≠
      (Finset.univ.filter fun u => ∃ c, G u c ≠ 0)) :
    (∫ v, (τ.toShape.matrix (fun _ : Fin 1 => v a) i j * coordinateHermite F v) *
      (τ.toShape.matrix (fun _ : Fin 1 => v b) k l * coordinateHermite G v) ∂gaussianSample d m) = 0 := by
  let L := fun x : Fin d → ℝ => τ.toShape.matrix (fun _ : Fin 1 => x) i j
  let M := fun x : Fin d → ℝ => τ.toShape.matrix (fun _ : Fin 1 => x) k l
  have hin : a ∈ usedRows F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  have hjn : b ∈ usedRows G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  have h := two_mask_inner (markedFactor a L F) (markedFactor b M G) (usedRows F) (usedRows G) hne
    (markedFactor_out a L F hin) (markedFactor_out b M G hjn)
    (markedFactor_in a τ hτ ht i j F hf) (markedFactor_in b τ hτ ht k l G hg)
  simpa only [marked_prod,L,M] using h

end EllipsoidFitting.Roadmap.ChainEnergy
