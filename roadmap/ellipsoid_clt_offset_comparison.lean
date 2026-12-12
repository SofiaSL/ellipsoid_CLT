import tighter.gordon_escape_bilinear

/-!
# Gordon comparison for residuals with fixed offsets

Each row has a deterministic shift. Apply the threshold version of Gordon's
inequality, with one threshold per column direction. The comparison allows
the norm to vary over the set of trial matrices.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

abbrev V (κ : Type*) := EuclideanSpace ℝ κ
abbrev Design (κ : Type*) (n : ℕ) := (Fin n × κ) ⊕ Unit
abbrev Auxiliary (κ : Type*) (n : ℕ) := κ ⊕ Fin n

variable {κ I J : Type*} [Fintype κ] {n : ℕ}

private lemma inner_eq (x y : V κ) : ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

def evalRows (x : Design κ n → ℝ) (b : V κ) : V (Fin n) :=
  toLp 2 fun j => ∑ p, x (.inl (j,p)) * b p

def scalar (x : Design κ n → ℝ) := x (.inr ())

def probe (y : Auxiliary κ n → ℝ) : V κ := toLp 2 fun p => y (.inl p)
def normal (y : Auxiliary κ n → ℝ) : V (Fin n) := toLp 2 fun j => y (.inr j)

private def A (b : I → V κ) (v : J → V (Fin n)) : Matrix (I × J) (Design κ n) ℝ :=
  Matrix.of fun p => Sum.elim (fun jp => v p.2 jp.1 * b p.1 jp.2) (fun _ => ‖b p.1‖)

private def B (b : I → V κ) (v : J → V (Fin n)) : Matrix (I × J) (Auxiliary κ n) ℝ :=
  Matrix.of fun p => Sum.elim (fun k => b p.1 k) (fun j => ‖b p.1‖ * v p.2 j)

private lemma covA (b : I → V κ) (v : J → V (Fin n)) (p q : I × J) :
    (A b v * (A b v)ᵀ) p q =
      ⟪v p.2,v q.2⟫ * ⟪b p.1,b q.1⟫ + ‖b p.1‖ * ‖b q.1‖ := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,inner_eq,inner_eq,
    Finset.sum_mul_sum]
  simp only [A,transpose_apply,of_apply,Sum.elim_inl,Sum.elim_inr,Finset.univ_unique,
    Finset.sum_singleton]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma covB (b : I → V κ) (v : J → V (Fin n)) (p q : I × J) :
    (B b v * (B b v)ᵀ) p q =
      ⟪b p.1,b q.1⟫ + ‖b p.1‖ * ‖b q.1‖ * ⟪v p.2,v q.2⟫ := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,inner_eq,inner_eq,Finset.mul_sum]
  simp only [B,transpose_apply,of_apply,Sum.elim_inl,Sum.elim_inr]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma Ax (b : I → V κ) (v : J → V (Fin n)) (x : Design κ n → ℝ) (i : I) (j : J) :
    (A b v *ᵥ x) (i,j) = ⟪evalRows x (b i),v j⟫ + scalar x * ‖b i‖ := by
  rw [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,inner_eq]
  simp only [A,of_apply,Sum.elim_inl,Sum.elim_inr,Finset.univ_unique,Finset.sum_singleton,
    evalRows,WithLp.ofLp_toLp,scalar,Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ (mul_comm _ _)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

private lemma By (b : I → V κ) (v : J → V (Fin n)) (y : Auxiliary κ n → ℝ) (i : I) (j : J) :
    (B b v *ᵥ y) (i,j) = ⟪probe y,b i⟫ + ‖b i‖ * ⟪normal y,v j⟫ := by
  rw [mulVec,dotProduct,Fintype.sum_sum_type,inner_eq,inner_eq,Finset.mul_sum]
  simp only [B,of_apply,Sum.elim_inl,Sum.elim_inr,probe,normal,WithLp.ofLp_toLp]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

private lemma finite_threshold [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (b : I → V κ) (v : J → V (Fin n)) (hv : ∀ j, ‖v j‖ = 1) (z : V (Fin n)) (u : ℝ) :
    stdGaussianOn (Auxiliary κ n)
      {y | ∀ i, ∃ j, u ≤ ⟪probe y,b i⟫ + ⟪‖b i‖ • normal y + z,v j⟫} ≤
    stdGaussianOn (Design κ n)
      {x | ∀ i, ∃ j, u ≤ ⟪evalRows x (b i) + z,v j⟫ + scalar x * ‖b i‖} := by
  classical
  let e := Fintype.equivFin (Design κ n)
  let f := Fintype.equivFin (Auxiliary κ n)
  let c (p : I × J) := u - ⟪z,v p.2⟫
  have hh : ∀ i j j', (A b v * (A b v)ᵀ) (i,j) (i,j') = (B b v * (B b v)ᵀ) (i,j) (i,j') := by
    intro i j j'
    rw [covA,covB,real_inner_self_eq_norm_sq]
    ring
  have h := gordon_comparison (reindexMat e (A b v)) (reindexMat f (B b v))
    (by rw [mul_transpose_reindex,mul_transpose_reindex]; exact fun p => hh _ _ _)
    (by rw [mul_transpose_reindex,mul_transpose_reindex]; exact fun i j k => (hh i j k).le)
    (by
      rw [mul_transpose_reindex,mul_transpose_reindex]
      intro i i' j j' _
      rw [covA,covB]
      have hvv : ⟪v j,v j'⟫ ≤ 1 := by simpa only [hv,one_mul] using real_inner_le_norm (v j) (v j')
      nlinarith [mul_nonneg (sub_nonneg.mpr hvv) (sub_nonneg.mpr (real_inner_le_norm (b i) (b i')))])
    c
  rw [measure_reindex f,measure_reindex e]
  simp only [← mulVec_reindex,Ax,By,c,sub_le_iff_le_add] at h
  simpa only [Set.mem_ofPred_eq,inner_add_left,real_inner_smul_left,add_assoc,add_comm,add_left_comm] using h


/-! ## Dense directions -/

private abbrev UnitDirections (n : ℕ) := {v : V (Fin n) // ‖v‖ = 1}

private lemma exists_axis (hn : 0 < n) : Nonempty (UnitDirections n) :=
  ⟨⟨EuclideanSpace.single ⟨0,hn⟩ 1,by simp⟩⟩

private lemma witness {v : ℕ → UnitDirections n} (hv : DenseRange v)
    (x : V (Fin n)) {a u : ℝ} (hu : u < a + ‖x‖) : ∃ j, u ≤ a + ⟪x,(v j).val⟫ := by
  have hx : ∃ y : UnitDirections n, ⟪x,y.val⟫ = ‖x‖ := by
    by_cases h : x = 0
    · exact ⟨v 0,by simp [h]⟩
    have hh := norm_ne_zero_iff.mpr h
    refine ⟨⟨‖x‖⁻¹ • x, by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hh]⟩,?_⟩
    simp only [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  obtain ⟨y,hy⟩ := hx
  have ho : IsOpen {z : UnitDirections n | u < a + ⟪x,z.val⟫} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨j,hj⟩ := hv.exists_mem_open ho ⟨y,by change u < a + ⟪x,y.val⟫; rwa [hy]⟩
  exact ⟨j,le_of_lt hj⟩

def auxiliaryScore (z : V (Fin n)) (y : Auxiliary κ n → ℝ) (b : V κ) :=
  ⟪probe y,b⟫ + ‖‖b‖ • normal y + z‖

def designScore (z : V (Fin n)) (x : Design κ n → ℝ) (b : V κ) :=
  ‖evalRows x b + z‖ + scalar x * ‖b‖

private lemma finite_comparison [Fintype I] [Nonempty I] (hn : 0 < n)
    (b : I → V κ) (z : V (Fin n)) (u : ℝ) :
    stdGaussianOn (Auxiliary κ n) {y | ∀ i, u < auxiliaryScore z y (b i)} ≤
    stdGaussianOn (Design κ n) {x | ∀ i, u ≤ designScore z x (b i)} := by
  have := exists_axis hn
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq (UnitDirections n)
  let S := fun m : ℕ => {y : Auxiliary κ n → ℝ | ∀ i, ∃ j : Fin (m+1),
    u ≤ ⟪probe y,b i⟫ + ⟪‖b i‖ • normal y + z,(v j).val⟫}
  have hm : Monotone S := by
    intro m l h y hy i
    obtain ⟨j,hj⟩ := hy i
    exact ⟨⟨j.val,by omega⟩,hj⟩
  have hs : {y | ∀ i, u < auxiliaryScore z y (b i)} ⊆ ⋃ m, S m := by
    intro y hy
    have hw (i : I) := witness hv (‖b i‖ • normal y + z) (a := ⟪probe y,b i⟫) (u := u) (hy i)
    choose j hj using hw
    obtain ⟨m,h⟩ := Finite.bddAbove_range j
    refine mem_iUnion.mpr ⟨m,fun i => ⟨⟨j i,?_⟩,hj i⟩⟩
    exact Nat.lt_succ_of_le (h (mem_range_self i))
  refine (measure_mono hs).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun m => (finite_threshold b (fun j : Fin (m+1) => (v j).val)
    (fun j => (v j).property) z u).trans (measure_mono ?_)
  intro x hx i
  obtain ⟨j,hj⟩ := hx i
  exact hj.trans (add_le_add_left ((real_inner_le_norm _ _).trans_eq
    (by rw [(v j).property,mul_one])) _)

private lemma continuous_design (z : V (Fin n)) :
    Continuous (fun p : (Design κ n → ℝ) × V κ => designScore z p.1 p.2) := by
  unfold designScore evalRows scalar
  fun_prop

/-- A threshold version of the offset comparison. No compactness assumption
on the deterministic trial set is needed.
Paper: From three fixed levels to an unrestricted upper bound, (S5). -/
theorem comparison (hn : 0 < n) {S : Set (V κ)} (hS : S.Nonempty)
    (z : V (Fin n)) (u : ℝ) :
    stdGaussianOn (Auxiliary κ n) {y | ∀ b ∈ S, u < auxiliaryScore z y b} ≤
    stdGaussianOn (Design κ n) {x | ∀ b ∈ S, u ≤ designScore z x b} := by
  have := hS.to_subtype
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_dense_seq S
  let T := fun m : ℕ => {x : Design κ n → ℝ | ∀ i : Fin (m+1), u ≤ designScore z x (b i)}
  have ht : Antitone T := by
    intro m l h x hx i
    exact hx ⟨i.val,by omega⟩
  have hm (m : ℕ) : MeasurableSet (T m) := by
    unfold T
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (isClosed_le continuous_const
      ((continuous_design z).comp (continuous_id.prodMk (continuous_const (y := (b i).val))))).measurableSet
  have hs : (⋂ m, T m) ⊆ {x | ∀ v ∈ S, u ≤ designScore z x v} := by
    intro x hx v hv
    by_contra! hneg
    have hc : Continuous (fun v : S => designScore z x v) := by
      unfold designScore evalRows scalar
      fun_prop
    have ho : IsOpen {v : S | designScore z x v < u} :=
      isOpen_lt hc
        continuous_const
    obtain ⟨i,hi⟩ := hb.exists_mem_open ho ⟨⟨v,hv⟩,hneg⟩
    exact (not_lt.mpr ((mem_iInter.mp hx i) ⟨i,Nat.lt_succ_self i⟩)) hi
  refine le_trans ?_ (measure_mono hs)
  rw [ht.measure_iInter (fun m => (hm m).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  refine le_iInf fun m => le_trans (measure_mono ?_)
    (finite_comparison hn (fun i : Fin (m+1) => (b i).val) z u)
  exact fun y hy i => hy _ (b i).property

end EllipsoidFitting.CriticalCLT.Offset
