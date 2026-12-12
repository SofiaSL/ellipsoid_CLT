import graph.gaussian.chaos_fourth_moment

/-! # Measuring a fourth-chaos matrix in its own Gaussian row

Expanding two Gaussian coordinate multipliers separates the iterated
creation, first derivative, diagonal, and second derivative terms. Gaussian
integration by parts bounds their joint squared norm. -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open GaussianMehler
variable {d m : ℕ}

private theorem creator_adjoint (i : Fin m × Fin d) (P Q : SamplePoly d m) :
    expectation d m (P * creationOperator d i Q) =
      (d:ℝ)⁻¹ * expectation d m (MvPolynomial.pderiv i P * Q) := by
  have h := expectation_X_mul i (P*Q)
  rw [MvPolynomial.pderiv_mul,map_add] at h
  have he : P*creationOperator d i Q =
      MvPolynomial.X i*(P*Q)-(d:ℝ)⁻¹ • (P * MvPolynomial.pderiv i Q) := by
    simp only [creationOperator,LinearMap.coe_mk,AddHom.coe_mk,mul_sub,mul_smul_comm]
    ring
  rw [he,map_sub,map_smul,smul_eq_mul]
  linear_combination h

/-- Summing one Gaussian creation operator per coordinate on a homogeneous
polynomial vector has squared L² norm at most (n+1)/d times the sum of the
coordinate squared norms. This bound is independent of the number of rows. -/
theorem divergence_second {n : ℕ} (P : (Fin m × Fin d) → SamplePoly d m)
    (hP : ∀i, P i ∈ chaosSubmodule d n) :
    let Q := ∑i, creationOperator d i (P i)
    (d:ℝ)*expectation d m (Q^2) ≤ (n+1:ℕ)*∑i, expectation d m ((P i)^2) := by
  intro Q
  let N : ℝ := n+1
  let D i := MvPolynomial.pderiv i Q
  have hN : 0< N := by dsimp only [N];positivity
  have hQ : Q ∈ chaosSubmodule d (n+1) :=
    Submodule.sum_mem _ fun i _ => creation_mem_chaosSubmodule d n (P i) (hP i) i
  have hg := gradient_energy_of_number_eigenvector Q N
    (by simpa only [N,Nat.cast_succ] using chaos_number (n+1) Q hQ)
  have hs : expectation d m (Q^2) = (d:ℝ)⁻¹ * ∑i, expectation d m (D i*P i) := by
    rw [pow_two,show Q*Q = ∑i, Q*creationOperator d i (P i) from Finset.mul_sum _ _ _]
    rw [map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => creator_adjoint i Q (P i)
  have he (i : Fin m × Fin d) :
      (N • P i-D i)^2 = N^2 • (P i)^2-(2*N) • (D i*P i)+(D i)^2 := by
    simp only [MvPolynomial.smul_eq_C_mul,map_mul,map_pow,map_ofNat]
    ring
  have hz (i : Fin m × Fin d) : 0 ≤ expectation d m ((N • P i-D i)^2) := by
    apply expectation_nonneg
    intro v
    rw [map_pow]
    exact sq_nonneg _
  have H := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hz i)
  simp only [he,map_add,map_sub,map_smul,smul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,←Finset.mul_sum] at H
  by_cases hd : (d:ℝ)=0
  · rw [hd,zero_mul]
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun i _ => expectation_nonneg _ (fun v => by rw [map_pow];exact sq_nonneg _))
  · have hg' : (∑i, expectation d m ((D i)^2)) = (d:ℝ)*N*expectation d m (Q^2) := by
      change (d:ℝ)⁻¹*(∑i, expectation d m ((D i)^2)) = _ at hg
      field_simp [hd] at hg; linarith only [hg]
    have hs' : (∑i, expectation d m (D i*P i)) = (d:ℝ)*expectation d m (Q^2) := by
      field_simp [hd] at hs; linarith only [hs]
    rw [hg',hs'] at H
    change _ ≤ ((n+1:ℕ):ℝ)*_
    rw [Nat.cast_succ]
    apply (mul_le_mul_iff_right₀ hN).mp
    change N*((d:ℝ)*expectation d m (Q^2)) ≤ N*(N*(∑i, expectation d m ((P i)^2)))
    linarith only [H]

end EllipsoidFitting.Graph.GaussianPolynomialEnergy

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open GaussianMehler
variable {d m : ℕ}

private theorem coord_creator (i : Fin m × Fin d) (P : SamplePoly d m) :
    MvPolynomial.X i*P=creationOperator d i P+(d:ℝ)⁻¹ • MvPolynomial.pderiv i P := by
  simp only [creationOperator,LinearMap.coe_mk,AddHom.coe_mk,sub_add_cancel]

/-- Cauchy–Schwarz for a finite polynomial sum under the sample Gaussian. -/
theorem polynomial_sum_second_le {ι : Type*} [Fintype ι] (P : ι → SamplePoly d m) :
    expectation d m ((∑i, P i)^2) ≤ (Fintype.card ι:ℝ)*(∑i, expectation d m ((P i)^2)) := by
  let N : ℝ := Fintype.card ι
  have h : 0≤ expectation d m (N • (∑i, (P i)^2)-(∑i, P i)^2) := by
    apply expectation_nonneg
    intro v
    simp only [map_sub,MvPolynomial.smul_eval,map_sum,map_pow]
    apply sub_nonneg.mpr
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ))
      (fun i => MvPolynomial.eval (fun q : Fin m × Fin d => v q.1 q.2) (P i))
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,N] using h
  rw [map_sub,map_smul,map_sum,smul_eq_mul] at h
  exact sub_nonneg.mp h

/-- In a homogeneous Gaussian polynomial one coordinate derivative is
bounded by the total squared gradient, whose exact size is n d times the
squared norm of that polynomial. -/
theorem pderiv_second_le (hd : 0 < d) (n : ℕ) (P : SamplePoly d m)
    (h : P∈chaosSubmodule d n) (i : Fin m × Fin d) :
    expectation d m ((MvPolynomial.pderiv i P)^2) ≤ (d:ℝ)*n*expectation d m (P^2) := by
  have hgrad := gradient_energy_of_number_eigenvector P (n:ℝ) (chaos_number n P h)
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsum := Finset.single_le_sum (s:=Finset.univ) (a:=i) (fun j _ => show 0≤ expectation d m ((MvPolynomial.pderiv j P)^2) from
    expectation_nonneg _ (fun v => by rw [map_pow];exact sq_nonneg _)) (Finset.mem_univ i)
  apply hsum.trans_eq
  field_simp [hd'] at hgrad
  linarith only [hgrad]

end EllipsoidFitting.Graph.GaussianPolynomialEnergy

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open GaussianMehler
variable {d : ℕ}
private abbrev J (d : ℕ) := Fin 1 × Fin d
private abbrev P1 (d : ℕ) := SamplePoly d 1

private theorem expected_square_smul (c : ℝ) (P : P1 d) :
    expectation d 1 ((c • P)^2) = c^2*expectation d 1 (P^2) := by
  rw [show (c • P)^2 = c^2 • P^2 from by simp only [MvPolynomial.smul_eq_C_mul,map_pow,mul_pow],
    map_smul,smul_eq_mul]

private theorem second_nonneg (P : P1 d) : 0≤ expectation d 1 (P^2) :=
  expectation_nonneg _ fun v => by rw [map_pow];exact sq_nonneg _

private theorem creator_creator_second (hd : 0< d) (P : J d → J d → P1 d)
    (hP : ∀i j, P i j ∈ chaosSubmodule d 4) :
    let X i := ∑j,creationOperator d j (P i j)
    (d:ℝ)*expectation d 1 ((∑i,creationOperator d i (X i))^2) ≤
      30*∑i,∑j,expectation d 1 ((P i j)^2) := by
  intro X
  have hx (i) : X i∈chaosSubmodule d 5 :=
    Submodule.sum_mem _ fun j _ => creation_mem_chaosSubmodule d 4 _ (hP i j) j
  have h := divergence_second X hx
  have h1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hrow (i) : expectation d 1 ((X i)^2) ≤ 5*∑j,expectation d 1 ((P i j)^2) := by
    have hr := divergence_second (P i) (hP i)
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at hr
    exact (le_mul_of_one_le_left (second_nonneg _) h1).trans hr
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hrow i
  rw [←Finset.mul_sum] at ha
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at h
  exact h.trans ((mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ)≤6)).trans_eq (by ring))

private theorem creator_derivative_second (hd : 0< d) (P : J d → J d → P1 d)
    (hP : ∀i j, P i j∈chaosSubmodule d 4) :
    let X i := ∑j,MvPolynomial.pderiv j (P i j)
    (d:ℝ)*expectation d 1 (((d:ℝ)⁻¹ • (∑i, creationOperator d i (X i)))^2) ≤
      16*∑i,∑j,expectation d 1 ((P i j)^2) := by
  intro X
  have h0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hx (i) : X i∈chaosSubmodule d 3 :=
    Submodule.sum_mem _ fun j _ => pderiv_mem_chaosSubmodule d 4 _ (hP i j) j
  let M (i : J d) := ∑j, expectation d 1 ((P i j)^2)
  have hrow (i) : expectation d 1 ((X i)^2) ≤ (d:ℝ)*(d*4*M i) := by
    have hc := polynomial_sum_second_le (fun j => MvPolynomial.pderiv j (P i j))
    simp only [Fintype.card_prod,Fintype.card_fin,one_mul] at hc
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [show M i=∑j,expectation d 1 ((P i j)^2) from rfl,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => pderiv_second_le hd 4 _ (hP i j) j)
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hrow i
  rw [←Finset.mul_sum,←Finset.mul_sum] at ha
  have h := divergence_second X hx
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd] at h
  rw [expected_square_smul]
  calc _ = ((d:ℝ)⁻¹)^2*((d:ℝ)*expectation d 1 ((∑i, creationOperator d i (X i))^2)) := by ring
       _ ≤ ((d:ℝ)⁻¹)^2*(4*((d:ℝ)*(d*4*∑i,M i))) := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left ha (by norm_num))) (sq_nonneg _)
       _ = _ := by dsimp only [M]; field_simp; ring

private theorem trace_second (hd : 0< d) (P : J d → J d → P1 d) :
    (d:ℝ)*expectation d 1 (((d:ℝ)⁻¹ • (∑i,P i i))^2) ≤
      ∑i,∑j,expectation d 1 ((P i j)^2) := by
  have h0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hc := polynomial_sum_second_le (fun i => P i i)
  simp only [Fintype.card_prod,Fintype.card_fin,one_mul] at hc
  rw [expected_square_smul]
  calc _ ≤ (d:ℝ)*(((d:ℝ)⁻¹)^2*((d:ℝ)*∑i,expectation d 1 ((P i i)^2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (sq_nonneg _)) (Nat.cast_nonneg _)
       _ = ∑i,expectation d 1 ((P i i)^2) := by field_simp
       _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.single_le_sum (fun j _ => second_nonneg _) (Finset.mem_univ i))

end EllipsoidFitting.Graph.GaussianPolynomialEnergy

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open GaussianMehler
variable {d : ℕ}
private abbrev RI (d : ℕ) := Fin 1 × Fin d
private abbrev RP (d : ℕ) := SamplePoly d 1

/-- The double derivative is the second Gaussian chaos left after the two
fresh-row coordinates have contracted with the fourth-chaos receiver. -/
noncomputable def quadraticDoubleDerivative (P : RI d → RI d → RP d) : RP d :=
  ∑i,∑j,MvPolynomial.pderiv j (MvPolynomial.pderiv i (P i j))

theorem quadraticDoubleDerivative_second_chaos (P : RI d → RI d → RP d)
    (hP : ∀i j, P i j∈chaosSubmodule d 4) :
    quadraticDoubleDerivative P ∈ chaosSubmodule d 2 := by
  exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ fun j _ =>
    pderiv_mem_chaosSubmodule d 3 _ (pderiv_mem_chaosSubmodule d 4 _ (hP i j) i) j)

private theorem full_creator_expansion (i j : RI d) (P : RP d) :
    MvPolynomial.X i*(MvPolynomial.X j*P)=
      creationOperator d i (creationOperator d j P)+(d:ℝ)⁻¹ •
        (creationOperator d i (MvPolynomial.pderiv j P) +
          creationOperator d j (MvPolynomial.pderiv i P)+(if i=j then P else 0)) +
      ((d:ℝ)⁻¹)^2 • MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  rw [coord_creator i,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X]
  nth_rw 1 [coord_creator j]
  rw [map_add,map_smul,coord_creator j (MvPolynomial.pderiv i P)]
  by_cases hij : i=j
  · subst j
    simp only [Pi.single_eq_same,ite_true,one_mul,smul_add,smul_smul,pow_two]
    abel
  · simp only [Pi.single_apply,if_neg hij,if_neg (Ne.symm hij),zero_mul,add_zero,zero_add,smul_add,smul_smul,pow_two]
    abel

/-- A raw quadratic measurement of a fourth-chaos matrix differs from its
double derivative by squared norm at most 252/d times the squared Frobenius
norm in Gaussian L². The matrix may depend on all coordinates being measured. -/
theorem compensated_quadratic_second_le (hd : 0< d) (P : RI d → RI d → RP d)
    (hP : ∀i j, P i j∈chaosSubmodule d 4) :
    let A := ∑i,∑j,MvPolynomial.X i*(MvPolynomial.X j*P i j)
    (d:ℝ)*expectation d 1 ((A-((d:ℝ)⁻¹)^2 • quadraticDoubleDerivative P)^2)
      ≤ 252*∑i,∑j,expectation d 1 ((P i j)^2) := by
  classical
  intro A
  let C := creationOperator (σ:=RI d) d
  let Z (i j : RI d) := MvPolynomial.pderiv j (P i j)
  let W (i j : RI d) := MvPolynomial.pderiv i (P i j)
  let P' (j i : RI d) := P i j
  let T := ∑i,∑j,expectation d 1 ((P i j)^2)
  let E₀ := ∑i,C i (∑j,C j (P i j))
  let E₁ := (d:ℝ)⁻¹ • ∑i,C i (∑j,Z i j)
  let E₂ := (d:ℝ)⁻¹ • ∑j,C j (∑i,W i j)
  let E₃ := (d:ℝ)⁻¹ • ∑i,P i i
  let E : Fin 4 → RP d := ![E₀,E₁,E₂,E₃]
  have he0 : (d:ℝ)*expectation d 1 (E₀^2)≤30*T := creator_creator_second hd P hP
  have he1 : (d:ℝ)*expectation d 1 (E₁^2)≤16*T := creator_derivative_second hd P hP
  have he2 : (d:ℝ)*expectation d 1 (E₂^2)≤16*T := by
    have he := creator_derivative_second hd P' (fun j i => hP i j)
    dsimp only [P'] at he
    rw [Finset.sum_comm (f:=fun j i => expectation d 1 ((P i j)^2))] at he
    exact he
  have he3 : (d:ℝ)*expectation d 1 (E₃^2)≤ T := trace_second hd P
  have hsplit : A = E₀+E₁+E₂+E₃+((d:ℝ)⁻¹)^2 • quadraticDoubleDerivative P := by
    simp only [A,full_creator_expansion,Finset.sum_add_distrib,←Finset.smul_sum,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp only [E₀,E₁,E₂,E₃,C,W,Z,map_sum,quadraticDoubleDerivative,smul_add]
    rw [Finset.sum_comm (f:=fun i j => creationOperator d j (MvPolynomial.pderiv i (P i j)))]
    abel
  have hb := polynomial_sum_second_le E
  have hsum : (∑s,E s)=E₀+E₁+E₂+E₃ := by simp [E,Fin.sum_univ_succ,add_assoc]
  rw [hsum] at hb
  simp only [E,Fintype.card_fin,Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Nat.cast_ofNat] at hb
  rw [hsplit,add_sub_cancel_right]
  have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d)
  linarith only [he0,he1,he2,he3,hh]

end EllipsoidFitting.Graph.GaussianPolynomialEnergy

