import proof.bounded_product_integration
import linalg.operators
import graph.projected.identity_source_feedback_probability
import random_matrix.trace_method
import graph.middle.tail_envelope

/-!
# Fourth matrix traces from variance of the matrix square and rotational isotropy.

Supporting estimates for the completed dual-side operator-gap proof.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

theorem frob_square_eq_trace_fourth {d : ℕ} {A : Mat d} (hA : A.IsSymm) :
    frobInner (A^2) (A^2)=(A^4).trace := by
  rw [frobInner,Matrix.transpose_pow,hA.eq,←pow_add]

theorem frob_product_eq_trace_squares {d : ℕ} {A B : Mat d}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    frobInner (A*B) (A*B)=(A^2*B^2).trace := by
  rw [frobInner,Matrix.transpose_mul,hB.eq,hA.eq]
  have he : (B*A)*(A*B)=B*(A^2)*B := by noncomm_ring
  rw [he,Matrix.trace_mul_cycle]
  simpa only [pow_two] using (Matrix.trace_mul_comm (B*B) (A*A))

theorem square_difference_frob_le {d : ℕ} {A B : Mat d}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    frobInner (A^2-B^2) (A^2-B^2) ≤
      6*(B^2*(A-B)^2).trace+3*((A-B)^4).trace := by
  let D := A-B
  have hD : D.IsSymm := hA.sub hB
  have he : A^2-B^2=B*D+D*B+D^2 := by dsimp only [D];noncomm_ring
  rw [he]
  apply (MiddleTailSourceVariance.frob_three_sum_le (B*D) (D*B) (D^2)).trans
  rw [frob_product_eq_trace_squares hB hD,
    frob_product_eq_trace_squares hD hB,frob_square_eq_trace_fourth hD,
    Matrix.trace_mul_comm (D^2) (B^2)]
  dsimp only [D]
  ring_nf
  exact le_rfl

theorem matrix_mul_abs_le {d : ℕ} {A B : Mat d} {a b : ℝ}
    (ha : ∀ i j,|A i j| ≤ a) (hb : ∀ i j,|B i j| ≤ b)
    (ha0 : 0 ≤ a) (_hb0 : 0 ≤ b) (i j : Fin d) :
    |(A*B) i j| ≤ (d : ℝ)*a*b := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Fin d,|A i k*B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d,a*b := Finset.sum_le_sum (fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ha0)
    _ = _ := by simp;ring

theorem matrix_power_abs_le {d : ℕ} {A : Mat d} {K : ℝ}
    (hK : 0 ≤ K) (hA : ∀ i j,|A i j| ≤ K) (p : ℕ) (i j : Fin d) :
    |(A^p) i j| ≤ ((d : ℝ)*K+1)^p := by
  induction p generalizing i j with
  | zero => simp only [pow_zero,Matrix.one_apply];split_ifs <;> norm_num
  | succ p ih =>
    rw [pow_succ]
    calc
      _ ≤ (d : ℝ)*(((d : ℝ)*K+1)^p)*K :=
        matrix_mul_abs_le ih hA (by positivity) hK i j
      _ = (((d : ℝ)*K+1)^p)*((d : ℝ)*K) := by ring
      _ ≤ (((d : ℝ)*K+1)^p)*((d : ℝ)*K+1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := (pow_succ _ _).symm

theorem matrix_trace_abs_le {d : ℕ} {A : Mat d} {K : ℝ}
    (hA : ∀ i j,|A i j| ≤ K) : |A.trace| ≤ (d : ℝ)*K := by
  change |∑ i : Fin d,A i i| ≤ _
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => hA i i)).trans_eq (by simp))

theorem measurable_matrix_power_entries {X : Type*} [MeasurableSpace X]
    {d : ℕ} (A : X → Mat d) (hA : ∀ i j,Measurable (fun x => A x i j))
    (p : ℕ) (i j : Fin d) : Measurable (fun x => (A x^p) i j) := by
  induction p generalizing i j with
  | zero => simp only [pow_zero];exact measurable_const
  | succ p ih =>
    simp only [pow_succ,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ (fun k _ => (ih i k).mul (hA k j))

theorem measurable_frob_self {X : Type*} [MeasurableSpace X] {d : ℕ}
    (A : X → Mat d) (hA : ∀ i j,Measurable (fun x => A x i j)) :
    Measurable (fun x => frobInner (A x) (A x)) := by
  simp only [frobInner_eq_sum]
  exact Finset.measurable_fun_sum _ (fun i _ =>
    Finset.measurable_fun_sum _ (fun j _ => (hA i j).mul (hA i j)))

theorem frob_self_abs_le {d : ℕ} {A : Mat d} {K : ℝ}
    (hA : ∀ i j,|A i j| ≤ K) :
    |frobInner A A| ≤ (d : ℝ)^2*K^2 := by
  rw [abs_of_nonneg (frobInner_self_nonneg _),frobInner_eq_sum]
  calc
    _ ≤ ∑ _i : Fin d,∑ _j : Fin d,K^2 := Finset.sum_le_sum (fun i _ =>
      Finset.sum_le_sum (fun j _ => by
        have h : (A i j)^2 ≤ K^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
        simpa only [pow_two] using h))
    _ = _ := by simp;ring

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Nonempty Ω] in
theorem integral_frob_self_eq_sum {d : ℕ} (A : Ω → Mat d)
    (hA : ∀ i j,Measurable (fun x => A x i j)) {K : ℝ}
    (hAb : ∀ x i j,|A x i j| ≤ K) :
    (∫ x,frobInner (A x) (A x) ∂μ) =
      ∑i : Fin d,∑j : Fin d,∫ x,(A x i j)^2 ∂μ := by
  simp only [frobInner_eq_sum,←pow_two]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j _ => integrable_bounded_sq (hA i j) (fun x => hAb x i j))
  · intro i _
    exact integrable_finsetSum _ (fun j _ => integrable_bounded_sq (hA i j) (fun x => hAb x i j))

theorem matrix_variance_pi_le_deleted {d n : ℕ}
    (A : (Fin n → Ω) → Mat d) (G : Fin n → (Fin n → Ω) → Mat d)
    (hA : ∀ a b,Measurable (fun x => A x a b))
    (hG : ∀ i a b,Measurable (fun x => G i x a b))
    (K : ℝ) (hK : 0 ≤ K)
    (hAb : ∀ x a b,|A x a b| ≤ K) (hGb : ∀ i x a b,|G i x a b| ≤ K)
    (hdel : ∀ i x z,G i (Function.update x i z)=G i x) :
    (∫ x,frobInner (A x) (A x) ∂Measure.pi (fun _ : Fin n => μ)) -
        frobInner (fun a b => ∫ x,A x a b ∂Measure.pi (fun _ : Fin n => μ))
          (fun a b => ∫ x,A x a b ∂Measure.pi (fun _ : Fin n => μ)) ≤
      ∑i,∫ x,frobInner (A x-G i x) (A x-G i x) ∂Measure.pi (fun _ : Fin n => μ) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let meanA : Mat d := fun a b => ∫ x,A x a b ∂ν
  have hmeanA : frobInner meanA meanA = ∑a : Fin d,∑b : Fin d,(∫ x,A x a b ∂ν)^2 := by
    rw [frobInner_eq_sum]
    simp only [meanA,←pow_two]
  have hES (a b : Fin d) := variance_pi_le_deleted (μ:=μ) n
    (fun x => A x a b) (fun i x => G i x a b) (hA a b) (fun i => hG i a b)
    K hK (fun x => hAb x a b) (fun i x => hGb i x a b)
    (fun i x z => congrArg (fun M : Mat d => M a b) (hdel i x z))
  have hdiff (i : Fin n) (x : Fin n → Ω) (a b : Fin d) :
      |(A x-G i x) a b| ≤ 2*K := by
    exact (abs_sub _ _).trans ((add_le_add (hAb x a b) (hGb i x a b)).trans_eq (by ring))
  change (∫ x,frobInner (A x) (A x) ∂ν)-frobInner meanA meanA ≤ _
  calc
    _ = ∑a : Fin d,∑b : Fin d,
        ((∫ x,(A x a b)^2 ∂ν)-(∫ x,A x a b ∂ν)^2) := by
      rw [integral_frob_self_eq_sum A hA hAb,hmeanA]
      simp only [Finset.sum_sub_distrib]
    _ ≤ ∑a : Fin d,∑b : Fin d,∑i : Fin n,∫ x,(A x a b-G i x a b)^2 ∂ν :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hES a b))
    _ = ∑a : Fin d,∑i : Fin n,∑b : Fin d,∫ x,(A x a b-G i x a b)^2 ∂ν :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑i : Fin n,∑a : Fin d,∑b : Fin d,∫ x,(A x a b-G i x a b)^2 ∂ν :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Matrix.sub_apply] using
        (integral_frob_self_eq_sum (μ:=ν) (fun x => A x-G i x)
          (fun a b => (hA a b).sub (hG i a b)) (hdiff i)).symm

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance
namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem fourth_trace_le_deleted_square {d n : ℕ}
    (F : (Fin n → Ω) → Mat d) (G : Fin n → (Fin n → Ω) → Mat d)
    (hF : ∀ x,(F x).IsSymm) (hG : ∀ i x,(G i x).IsSymm)
    (hFm : ∀ a b,Measurable (fun x => F x a b))
    (hGm : ∀ i a b,Measurable (fun x => G i x a b))
    (K : ℝ) (hK : 0 ≤ K)
    (hFb : ∀ x a b,|F x a b| ≤ K) (hGb : ∀ i x a b,|G i x a b| ≤ K)
    (hdel : ∀ i x z,G i (Function.update x i z)=G i x) :
    (∫ x,(F x^4).trace ∂Measure.pi (fun _ : Fin n => μ)) ≤
      frobInner (fun a b => ∫ x,(F x^2) a b ∂Measure.pi (fun _ : Fin n => μ))
        (fun a b => ∫ x,(F x^2) a b ∂Measure.pi (fun _ : Fin n => μ)) +
      6*(∑i,∫ x,(G i x^2*(F x-G i x)^2).trace ∂Measure.pi (fun _ : Fin n => μ)) +
      3*(∑i,∫ x,((F x-G i x)^4).trace ∂Measure.pi (fun _ : Fin n => μ)) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let Q := fun x => F x^2
  let H := fun i x => G i x^2
  let D := fun i x => F x-G i x
  let L : ℝ := (d : ℝ)*K+1
  let T : ℝ := (d : ℝ)*(2*K)+1
  have hL : 0 ≤ L := by dsimp only [L];positivity
  have hT : 0 ≤ T := by dsimp only [T];positivity
  have hQ (a b : Fin d) : Measurable (fun x => Q x a b) :=
    measurable_matrix_power_entries F hFm 2 a b
  have hH (i : Fin n) (a b : Fin d) : Measurable (fun x => H i x a b) :=
    measurable_matrix_power_entries (G i) (hGm i) 2 a b
  have hQb (x : Fin n → Ω) (a b : Fin d) : |Q x a b| ≤ L^2 :=
    matrix_power_abs_le hK (hFb x) 2 a b
  have hHb (i : Fin n) (x : Fin n → Ω) (a b : Fin d) : |H i x a b| ≤ L^2 :=
    matrix_power_abs_le hK (hGb i x) 2 a b
  have hDm (i : Fin n) (a b : Fin d) : Measurable (fun x => D i x a b) :=
    (hFm a b).sub (hGm i a b)
  have hDb (i : Fin n) (x : Fin n → Ω) (a b : Fin d) : |D i x a b| ≤ 2*K :=
    (abs_sub _ _).trans ((add_le_add (hFb x a b) (hGb i x a b)).trans_eq (by ring))
  have hD2m (i : Fin n) (a b : Fin d) : Measurable (fun x => (D i x^2) a b) :=
    measurable_matrix_power_entries (D i) (hDm i) 2 a b
  have hD2b (i : Fin n) (x : Fin n → Ω) (a b : Fin d) : |(D i x^2) a b| ≤ T^2 :=
    matrix_power_abs_le (by positivity : 0 ≤ 2*K) (hDb i x) 2 a b
  have hcross (i : Fin n) : Integrable (fun x => (G i x^2*D i x^2).trace) ν := by
    refine integrable_bounded (μ:=ν) (B:=(d : ℝ)*((d : ℝ)*(L^2)*(T^2))) ?_ ?_
    · simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
      exact Finset.measurable_fun_sum _ (fun a _ =>
        Finset.measurable_fun_sum _ (fun b _ => (hH i a b).mul (hD2m i b a)))
    · intro x
      exact matrix_trace_abs_le (matrix_mul_abs_le (hHb i x) (hD2b i x)
        (sq_nonneg _) (sq_nonneg _))
  have hfour (i : Fin n) : Integrable (fun x => (D i x^4).trace) ν := by
    refine integrable_bounded (μ:=ν) (B:=(d : ℝ)*T^4) ?_ ?_
    · simp only [Matrix.trace,Matrix.diag]
      exact Finset.measurable_fun_sum _ (fun a _ =>
        measurable_matrix_power_entries (D i) (hDm i) 4 a a)
    · intro x
      exact matrix_trace_abs_le (matrix_power_abs_le (by positivity : 0 ≤ 2*K) (hDb i x) 4)
  have hES := matrix_variance_pi_le_deleted (μ:=μ) Q H hQ hH (L^2) (sq_nonneg _)
    hQb hHb (fun i x z => congrArg (fun A : Mat d => A^2) (hdel i x z))
  have htrace : (∫ x,frobInner (Q x) (Q x) ∂ν) = ∫ x,(F x^4).trace ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => frob_square_eq_trace_fourth (hF x)))
  change (∫ x,frobInner (Q x) (Q x) ∂ν)-_ ≤ _ at hES
  rw [htrace] at hES
  have hpoint (i : Fin n) : (∫ x,frobInner (Q x-H i x) (Q x-H i x) ∂ν) ≤
      6*(∫ x,(G i x^2*D i x^2).trace ∂ν)+3*(∫ x,(D i x^4).trace ∂ν) := by
    have hm : ∀ a b,Measurable (fun x => (Q x-H i x) a b) := fun a b =>
      (hQ a b).sub (hH i a b)
    have hb (x : Fin n → Ω) (a b : Fin d) : |(Q x-H i x) a b| ≤ 2*(L^2) :=
      (abs_sub _ _).trans ((add_le_add (hQb x a b) (hHb i x a b)).trans_eq (by ring))
    have hi : Integrable (fun x => frobInner (Q x-H i x) (Q x-H i x)) ν :=
      integrable_bounded (μ:=ν) (measurable_frob_self _ hm)
        (fun x => frob_self_abs_le (hb x))
    calc
      _ ≤ ∫ x,6*(G i x^2*D i x^2).trace+3*(D i x^4).trace ∂ν :=
        integral_mono hi ((hcross i).const_mul 6 |>.add ((hfour i).const_mul 3))
          (fun x => square_difference_frob_le (hF x) (hG i x))
      _ = _ := by rw [integral_add ((hcross i).const_mul 6) ((hfour i).const_mul 3),
        integral_const_mul,integral_const_mul]
  calc
    _ ≤ frobInner (fun a b => ∫ x,(F x^2) a b ∂ν)
        (fun a b => ∫ x,(F x^2) a b ∂ν)+
        ∑i,∫ x,frobInner (Q x-H i x) (Q x-H i x) ∂ν := by linarith only [hES]
    _ ≤ frobInner (fun a b => ∫ x,(F x^2) a b ∂ν)
        (fun a b => ∫ x,(F x^2) a b ∂ν)+
        ∑i,(6*(∫ x,(G i x^2*D i x^2).trace ∂ν)+3*(∫ x,(D i x^4).trace ∂ν)) :=
      add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hpoint i))
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
      simp only [D,ν,add_assoc]

theorem fourth_trace_le_deleted_square_of_isotropic {d n : ℕ} (hd : 0 < d)
    (F : (Fin n → Ω) → Mat d) (G : Fin n → (Fin n → Ω) → Mat d)
    (hF : ∀ x,(F x).IsSymm) (hG : ∀ i x,(G i x).IsSymm)
    (hFm : ∀ a b,Measurable (fun x => F x a b))
    (hGm : ∀ i a b,Measurable (fun x => G i x a b))
    (K : ℝ) (hK : 0 ≤ K)
    (hFb : ∀ x a b,|F x a b| ≤ K) (hGb : ∀ i x a b,|G i x a b| ≤ K)
    (hdel : ∀ i x z,G i (Function.update x i z)=G i x)
    (c B : ℝ) (hB : 0 ≤ B)
    (hiso : (fun a b => ∫ x,(F x^2) a b ∂Measure.pi (fun _ : Fin n => μ)) = c • (1 : Mat d))
    (hsecond : (∫ x,(F x^2).trace ∂Measure.pi (fun _ : Fin n => μ)) ≤ B) :
    (∫ x,(F x^4).trace ∂Measure.pi (fun _ : Fin n => μ)) ≤ B^2/(d : ℝ) +
      6*(∑i,∫ x,(G i x^2*(F x-G i x)^2).trace ∂Measure.pi (fun _ : Fin n => μ)) +
      3*(∑i,∫ x,((F x-G i x)^4).trace ∂Measure.pi (fun _ : Fin n => μ)) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let M : Mat d := fun a b => ∫ x,(F x^2) a b ∂ν
  have hM : M=c • (1 : Mat d) := hiso
  have hmeantrace : (∫ x,(F x^2).trace ∂ν)=M.trace := by
    change (∫ x,∑a : Fin d,(F x^2) a a ∂ν)=∑a : Fin d,∫ x,(F x^2) a a ∂ν
    exact integral_finsetSum _ (fun a _ => integrable_bounded
      (measurable_matrix_power_entries F hFm 2 a a)
      (fun x => matrix_power_abs_le hK (hFb x) 2 a a))
  have hdc : (∫ x,(F x^2).trace ∂ν)=(d : ℝ)*c := by
    rw [hmeantrace,hM,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin]
    simp only [smul_eq_mul]
    ring
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 ≤ c := by
    have hp : 0 ≤ ∫ x,(F x^2).trace ∂ν := integral_nonneg (fun x => by
      have he : frobInner (F x) (F x)=(F x^2).trace := by
        rw [frobInner,(hF x).eq,pow_two]
      rw [←he]
      exact frobInner_self_nonneg _)
    rw [hdc] at hp
    by_contra hn
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hdR (lt_of_not_ge hn))
  have hdcB : (d : ℝ)*c ≤ B := by rw [←hdc];exact hsecond
  have hsq : ((d : ℝ)*c)^2 ≤ B^2 :=
    (sq_le_sq₀ (mul_nonneg hdR.le hc) hB).mpr hdcB
  have hbound : (d : ℝ)*c^2 ≤ B^2/(d : ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    nlinarith only [hsq]
  have hmean : frobInner M M=(d : ℝ)*c^2 := by
    rw [hM,frobInner_smul_left,frobInner_comm (1 : Mat d) (c • (1 : Mat d)),
      frobInner_smul_left,frobInner_one_one]
    ring
  have hfourth := fourth_trace_le_deleted_square (μ:=μ) F G hF hG hFm hGm K hK hFb hGb hdel
  change (∫ x,(F x^4).trace ∂ν) ≤ frobInner M M+_+_ at hfourth
  rw [hmean] at hfourth
  exact hfourth.trans (add_le_add (add_le_add hbound le_rfl) le_rfl)

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance
open ProjectedIdentityRotation

private theorem single_dot_matrix_single {d : ℕ} (A : Mat d) (i j : Fin d) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ (A*ᵥ Pi.single j (1 : ℝ))=A i j := by
  simp [Matrix.mulVec,dotProduct,Pi.single_apply]

theorem invariant_symmetric_matrix_scalar {d : ℕ} (hd : 0 < d) (A : Mat d)
    (hA : A.IsSymm) (hinv : ∀ U : Rotation d,conjugate U A=A) :
    ∃ c : ℝ,A=c • (1 : Mat d) := by
  let a0 : Fin d := ⟨0,hd⟩
  let c : ℝ := A a0 a0
  have hquad (x : Fin d → ℝ) : x ⬝ᵥ (A*ᵥ x)=c*(x ⬝ᵥ x) := by
    let r : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖
    let y : Fin d → ℝ := r • Pi.single a0 (1 : ℝ)
    obtain ⟨U,hU⟩ := exists_rotation_radial_coordinate a0 x
    change rotatePoint U y=x at hU
    have hr : r^2=x ⬝ᵥ x := by
      change ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖^2=_
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct,pow_two]
    have hrot := rotatePoint_dotProduct U y (A*ᵥ y)
    rw [←conjugate_mulVec_rotatePoint,hinv U,hU] at hrot
    calc
      _ = y ⬝ᵥ (A*ᵥ y) := hrot
      _ = r^2*c := by
        simp only [y,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
          smul_eq_mul,single_dot_matrix_single,c]
        ring
      _ = _ := by rw [hr];ring
  have hdiag (a : Fin d) : A a a=c := by
    have hh := hquad (Pi.single a (1 : ℝ))
    simpa [single_dot_matrix_single,dotProduct,Pi.single_apply] using hh
  have hoff (a b : Fin d) (hab : a≠b) : A a b=0 := by
    have hh := hquad (Pi.single a (1 : ℝ)+Pi.single b (1 : ℝ))
    have hnorm : (Pi.single a (1 : ℝ)+Pi.single b (1 : ℝ)) ⬝ᵥ
        (Pi.single a (1 : ℝ)+Pi.single b (1 : ℝ))=(2 : ℝ) := by
      norm_num [dotProduct,Pi.single_apply,mul_add,Finset.sum_add_distrib,hab,Ne.symm hab]
    rw [hnorm] at hh
    simp only [Matrix.mulVec_add,dotProduct_add,add_dotProduct,single_dot_matrix_single] at hh
    rw [hdiag a,hdiag b] at hh
    linarith only [hh,hA.apply a b]
  refine ⟨c,?_⟩
  ext a b
  by_cases hab : a=b
  · subst b
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,hdiag]
  · simp only [Matrix.smul_apply,Matrix.one_apply_ne hab,smul_eq_mul,mul_zero,hoff a b hab]

theorem integral_conjugate_entry {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {d : ℕ} (U : Rotation d) (Q : X → Mat d)
    (hQ : ∀ a b,Integrable (fun x => Q x a b) ν) (a b : Fin d) :
    (∫ x,conjugate U (Q x) a b ∂ν)=
      conjugate U (fun i j => ∫ x,Q x i j ∂ν) a b := by
  let M : Mat d := fun i j => ∫ x,Q x i j ∂ν
  change (∫ x,conjugate U (Q x) a b ∂ν)=conjugate U M a b
  simp only [conjugate,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [integral_mul_const,integral_const_mul]
    · intro k _
      exact ((hQ k j).const_mul _).mul_const _
  · intro j _
    exact integrable_finsetSum _ (fun k _ => ((hQ k j).const_mul _).mul_const _)

theorem gaussian_mean_square_isotropic {d m : ℕ} (hd : 0 < d)
    (F : (Fin m → Fin d → ℝ) → Mat d)
    (hF : ∀ v,(F v).IsSymm)
    (hm : ∀ a b,Measurable (fun v => F v a b))
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ v a b,|F v a b| ≤ K)
    (hrot : ∀ (U : Rotation d) v,F (rotateSample U v)=conjugate U (F v)) :
    ∃ c : ℝ,(fun a b => ∫ v,(F v^2) a b ∂gaussianSample d m)=c • (1 : Mat d) := by
  let H : Mat d := fun a b => ∫ v,(F v^2) a b ∂gaussianSample d m
  have hQ (a b : Fin d) : Integrable (fun v => (F v^2) a b) (gaussianSample d m) :=
    integrable_bounded (measurable_matrix_power_entries F hm 2 a b)
      (fun v => matrix_power_abs_le hK (hb v) 2 a b)
  have hH : H.IsSymm := by
    apply Matrix.IsSymm.ext
    intro a b
    exact integral_congr_ae (Filter.Eventually.of_forall (fun v => ((hF v).pow 2).apply a b))
  have hinv (U : Rotation d) : conjugate U H=H := by
    ext a b
    calc
      _ = ∫ v,conjugate U (F v^2) a b ∂gaussianSample d m :=
        (integral_conjugate_entry U (fun v => F v^2) hQ a b).symm
      _ = ∫ v,(F (rotateSample U v)^2) a b ∂gaussianSample d m := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun v => by
          have he : F (rotateSample U v)^2=conjugate U (F v^2) := by
            simp only [hrot U v,pow_two,conjugate_mul]
          exact congrArg (fun A : Mat d => A a b) he.symm)
      _ = _ := integral_rotateSample U (fun v => (F v^2) a b)
  exact invariant_symmetric_matrix_scalar hd H hH hinv

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Nonempty Ω] in
theorem integral_pi_le_of_refresh_le {n : ℕ} (f : (Fin n → Ω) → ℝ)
    (hf : Measurable f) {K C : ℝ} (hK : ∀v,|f v|≤ K) (i : Fin n)
    (hcond : ∀v,(∫z,f (Function.update v i z) ∂μ)≤ C) :
    (∫v,f v ∂Measure.pi (fun _ : Fin n => μ))≤ C := by
  have hprod : Measurable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) :=
    hf.comp (measurable_update_pair i)
  have hinner : Measurable (fun v : Fin n → Ω => ∫z,f (Function.update v i z) ∂μ) :=
    hprod.stronglyMeasurable.integral_prod_right'.measurable
  have hb (v : Fin n → Ω) : |∫z,f (Function.update v i z) ∂μ|≤ K :=
    integral_abs_le_bound (hprod.comp (measurable_const.prodMk measurable_id))
      (fun z => hK _)
  rw [integral_pi_refresh f hf hK i]
  calc
    _≤∫_v : Fin n → Ω,C ∂Measure.pi (fun _ : Fin n => μ) :=
      integral_mono (integrable_bounded hinner hb) (integrable_const _) hcond
    _=C := by simp

theorem fourth_trace_le_of_conditional_moments {d n : ℕ} (hd : 0< d)
    (F : (Fin n → Ω) → Mat d) (G : Fin n → (Fin n → Ω) → Mat d)
    (hF : ∀v,(F v).IsSymm) (hG : ∀i v,(G i v).IsSymm)
    (hFm : ∀a b,Measurable (fun v=>F v a b))
    (hGm : ∀i a b,Measurable (fun v=>G i v a b))
    (K : ℝ) (hK : 0≤ K)
    (hFb : ∀v a b,|F v a b|≤ K) (hGb : ∀i v a b,|G i v a b|≤ K)
    (hdel : ∀i v z,G i (Function.update v i z)=G i v)
    (c B : ℝ) (hB : 0≤ B)
    (hiso : (fun a b=>∫v,(F v^2) a b ∂Measure.pi (fun _ : Fin n => μ))=c • (1 : Mat d))
    (hsecond : (∫v,(F v^2).trace ∂Measure.pi (fun _ : Fin n => μ))≤ B)
    (a b : ℝ)
    (hcross : ∀i v,(∫z,(G i v^2*(F (Function.update v i z)-G i v)^2).trace ∂μ)≤ a)
    (hfour : ∀i v,(∫z,((F (Function.update v i z)-G i v)^4).trace ∂μ)≤ b) :
    (∫v,(F v^4).trace ∂Measure.pi (fun _ : Fin n => μ))≤
      B^2/(d : ℝ)+6*(n : ℝ)*a+3*(n : ℝ)*b := by
  let D := fun i v=>F v-G i v
  let L : ℝ:=(d : ℝ)*K+1
  let T : ℝ:=(d : ℝ)*(2*K)+1
  have hDm (i : Fin n) (a b : Fin d) : Measurable (fun v=>D i v a b) :=
    (hFm a b).sub (hGm i a b)
  have hDb (i : Fin n) (v : Fin n → Ω) (a b : Fin d) : |D i v a b|≤2*K :=
    (abs_sub _ _).trans ((add_le_add (hFb v a b) (hGb i v a b)).trans_eq (by ring))
  have hH (i : Fin n) (a b : Fin d) : Measurable (fun v=>(G i v^2) a b) :=
    measurable_matrix_power_entries (G i) (hGm i) 2 a b
  have hHb (i : Fin n) (v : Fin n → Ω) (a b : Fin d) : |(G i v^2) a b|≤ L^2 :=
    matrix_power_abs_le hK (hGb i v) 2 a b
  have hD2 (i : Fin n) (a b : Fin d) : Measurable (fun v=>(D i v^2) a b) :=
    measurable_matrix_power_entries (D i) (hDm i) 2 a b
  have hD2b (i : Fin n) (v : Fin n → Ω) (a b : Fin d) : |(D i v^2) a b|≤ T^2 :=
    matrix_power_abs_le (by positivity : 0≤2*K) (hDb i v) 2 a b
  have hcm (i : Fin n) : Measurable (fun v=>(G i v^2*D i v^2).trace) := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ (fun a _=>
      Finset.measurable_fun_sum _ (fun b _=>(hH i a b).mul (hD2 i b a)))
  have hcb (i : Fin n) (v : Fin n → Ω) : |(G i v^2*D i v^2).trace|≤
      (d : ℝ)*((d : ℝ)*(L^2)*(T^2)) :=
    matrix_trace_abs_le (matrix_mul_abs_le (hHb i v) (hD2b i v) (sq_nonneg _) (sq_nonneg _))
  have hfm (i : Fin n) : Measurable (fun v=>(D i v^4).trace) := by
    simp only [Matrix.trace,Matrix.diag]
    exact Finset.measurable_fun_sum _ (fun a _=>measurable_matrix_power_entries (D i) (hDm i) 4 a a)
  have hfb (i : Fin n) (v : Fin n → Ω) : |(D i v^4).trace|≤(d : ℝ)*T^4 :=
    matrix_trace_abs_le (matrix_power_abs_le (by positivity : 0≤2*K) (hDb i v) 4)
  have hcrossint (i : Fin n) : (∫v,(G i v^2*D i v^2).trace
      ∂Measure.pi (fun _ : Fin n => μ))≤ a := by
    apply integral_pi_le_of_refresh_le _ (hcm i) (hcb i) i
    intro v
    simpa only [D,hdel] using hcross i v
  have hfourint (i : Fin n) : (∫v,(D i v^4).trace
      ∂Measure.pi (fun _ : Fin n => μ))≤ b := by
    apply integral_pi_le_of_refresh_le _ (hfm i) (hfb i) i
    intro v
    simpa only [D,hdel] using hfour i v
  have ht:=fourth_trace_le_deleted_square_of_isotropic (μ:=μ) hd F G hF hG hFm hGm
    K hK hFb hGb hdel c B hB hiso hsecond
  calc
    _≤ B^2/(d : ℝ)+6*(∑i : Fin n,a)+3*(∑i : Fin n,b) :=
      ht.trans (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>hcrossint i)) (by norm_num)))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>hfourint i)) (by norm_num)))
    _=_ := by simp;ring

theorem ridge_fourth_moment_numerical_bound {d m : ℕ} (hd : 0< d)
    (hm : (m : ℝ)≤(d : ℝ)^2) {lam B C₁ C₂ : ℝ}
    (hlam : 0< lam) (hlam1 : lam≤1) (hC₁ : 0≤ C₁) (hC₂ : 0≤ C₂) :
    B^2/(d : ℝ)+6*(m : ℝ)*(C₁/(lam^2*(d : ℝ)^3))+
        3*(m : ℝ)*(C₂/(lam^4*(d : ℝ)^4))≤
      (B^2+6*C₁+3*C₂)/(lam^4*(d : ℝ)) := by
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ)< d := by linarith only [hd1]
  have hLam2 : lam^2≤1 := pow_le_one₀ hlam.le hlam1
  have hLam4 : lam^4≤1 := pow_le_one₀ hlam.le hlam1
  have hLam42 : lam^4≤ lam^2 := by nlinarith only [sq_nonneg (lam^2),hLam2]
  have h0 : B^2/(d : ℝ)≤ B^2/(lam^4*(d : ℝ)) := by
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (pow_pos hlam _) hdpos)
      (by nlinarith only [hLam4,hdpos])
  have h1 : (m : ℝ)*(C₁/(lam^2*(d : ℝ)^3))≤ C₁/(lam^4*(d : ℝ)) := by
    calc
      _≤(d : ℝ)^2*(C₁/(lam^2*(d : ℝ)^3)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _=C₁/(lam^2*(d : ℝ)) := by field_simp
      _≤ C₁/(lam^4*(d : ℝ)) := div_le_div_of_nonneg_left hC₁
        (by positivity) (mul_le_mul_of_nonneg_right hLam42 hdpos.le)
  have h2 : (m : ℝ)*(C₂/(lam^4*(d : ℝ)^4))≤ C₂/(lam^4*(d : ℝ)) := by
    calc
      _≤(d : ℝ)^2*(C₂/(lam^4*(d : ℝ)^4)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _=C₂/(lam^4*(d : ℝ)^2) := by field_simp
      _≤ C₂/(lam^4*(d : ℝ)) := div_le_div_of_nonneg_left hC₂
        (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith only [hd1]) (by positivity))
  calc
    _≤ B^2/(lam^4*(d : ℝ))+6*(C₁/(lam^4*(d : ℝ)))+3*(C₂/(lam^4*(d : ℝ))) := by
      nlinarith only [h0,h1,h2]
    _=_ := by ring

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

theorem frob_eq_sum_column_energy {d : ℕ} (A : Mat d) :
    frobInner A A=∑ j : Fin d,
      (A*ᵥPi.single j (1 : ℝ)) ⬝ᵥ (A*ᵥPi.single j (1 : ℝ)) := by
  simp only [Matrix.mulVec_single_one,Matrix.col_apply,dotProduct,frobInner_eq_sum]
  exact Finset.sum_comm

theorem trace_square_product_eq_column_energy {d : ℕ} {G D : Mat d}
    (hG : G.IsSymm) (hD : D.IsSymm) :
    (G^2*D^2).trace=∑j : Fin d,
      (D*ᵥ(G*ᵥPi.single j (1 : ℝ))) ⬝ᵥ (D*ᵥ(G*ᵥPi.single j (1 : ℝ))) := by
  have he : (G^2*D^2).trace=frobInner (D*G) (D*G) := by
    rw [frob_product_eq_trace_squares hD hG,Matrix.trace_mul_comm]
  rw [he,frob_eq_sum_column_energy]
  simp only [Matrix.mulVec_mulVec]

theorem integral_cross_trace_le_of_directional
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (G : Mat d) (D : Ω → Mat d)
    (hG : G.IsSymm) (hD : ∀ z,(D z).IsSymm)
    (hm : ∀ a b,Measurable (fun z => D z a b))
    (KG KD : ℝ) (hKG : 0 ≤ KG) (hKD : 0 ≤ KD)
    (hGb : ∀ a b,|G a b| ≤ KG) (hDb : ∀ z a b,|D z a b| ≤ KD)
    (t : ℝ)
    (hdir : ∀ x : Fin d → ℝ,
      (∫ z,(D z*ᵥx) ⬝ᵥ (D z*ᵥx) ∂μ) ≤ t*(x ⬝ᵥx)) :
    (∫ z,(G^2*D z^2).trace ∂μ) ≤ t*frobInner G G := by
  have hint (j : Fin d) : Integrable
      (fun z => (D z*ᵥ(G*ᵥPi.single j (1 : ℝ))) ⬝ᵥ
        (D z*ᵥ(G*ᵥPi.single j (1 : ℝ)))) μ := by
    simp only [Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_single_one,Matrix.col_apply,dotProduct]
    apply integrable_finsetSum
    intro a _
    have hmprod : Measurable (fun z => (D z*G) a j) := by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_fun_sum _ (fun b _ => (hm a b).mul_const _)
    simpa only [pow_two] using integrable_bounded_sq (μ:=μ) hmprod
      (fun z => matrix_mul_abs_le (hDb z) hGb hKD hKG a j)
  calc
    _ = ∫ z,∑j : Fin d,
        (D z*ᵥ(G*ᵥPi.single j (1 : ℝ))) ⬝ᵥ
          (D z*ᵥ(G*ᵥPi.single j (1 : ℝ))) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (fun z =>
        trace_square_product_eq_column_energy hG (hD z)))
    _ = ∑j : Fin d,∫ z,
        (D z*ᵥ(G*ᵥPi.single j (1 : ℝ))) ⬝ᵥ
          (D z*ᵥ(G*ᵥPi.single j (1 : ℝ))) ∂μ := integral_finsetSum _ (fun j _ => hint j)
    _ ≤ ∑j : Fin d,t*((G*ᵥPi.single j (1 : ℝ)) ⬝ᵥ (G*ᵥPi.single j (1 : ℝ))) :=
      Finset.sum_le_sum (fun j _ => hdir _)
    _ = _ := by rw [←Finset.mul_sum,←frob_eq_sum_column_energy]

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

theorem trace_four_le_frob_sq {d : ℕ} {A : Mat d} (hA : A.IsSymm) :
    (A^4).trace≤(frobInner A A)^2 := by
  have hH:=isHermitian_iff_isSymm.mpr hA
  have he : frobInner A A=(A^2).trace := by rw [frobInner,hA.eq,pow_two]
  rw [he,trace_pow_eq_sum_eigenvalues hH 4,trace_pow_eq_sum_eigenvalues hH 2]
  simpa only [←pow_mul] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s:=Finset.univ) (f:=fun i=>hH.eigenvalues i^2) (fun i _=>sq_nonneg _)

theorem integral_trace_four_le_frob_fourth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (A : Ω → Mat d)
    (hA : ∀z,(A z).IsSymm) (hm : ∀a b,Measurable (fun z=>A z a b))
    {K : ℝ} (hb : ∀z a b,|A z a b|≤ K) :
    (∫z,(A z^4).trace ∂μ)≤∫z,(frobInner (A z) (A z))^2 ∂μ := by
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z=>by simpa using trace_pow_two_mul_nonneg (hA z) 2))
    (integrable_bounded_sq (measurable_frob_self A hm) (fun z=>frob_self_abs_le (hb z)))
    (Filter.Eventually.of_forall (fun z=>trace_four_le_frob_sq (hA z)))

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance
