import roadmap.ellipsoid_clt_goe_moments

/-!
# Products of traces in two correlated GOE matrices

A word records a product in the two symmetric matrices. Gaussian integration
by parts contracts the first letter against every other letter. The limiting
recursion retains exactly the terms that split a trace into two traces.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix MvPolynomial
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Pair
open Graph.MPInsertion.GaussianIBP Graph.GaussianLinearHilbertMoment Graph.GaussianQuadratic
open TighterWindow

abbrev Index (d : ℕ) := Bool × Idx d
abbrev P (d : ℕ) := MvPolynomial (Index d) ℝ
abbrev A (d : ℕ) := PolyMat (Index d) d
abbrev Word := List Bool

variable {d : ℕ} (r s : ℝ)

def E (d : ℕ) : P d →ₗ[ℝ] ℝ where
  toFun p := ∫ z, eval z p ∂stdGaussianOn (Index d)
  map_add' p q := by
    simp only [map_add]
    exact integral_add (integrable_iid_polynomial_eval 1 p) (integrable_iid_polynomial_eval 1 q)
  map_smul' c p := by simp only [smul_eval, integral_const_mul, smul_eq_mul, RingHom.id_apply]

theorem E_C_mul (x : ℝ) (p : P d) :
    E d (C x * p) = x * E d p := by rw [C_mul',map_smul,smul_eq_mul]

private theorem ibp (i : Index d) (p : P d) :
    E d (X i * p) = E d (pderiv i p) := by
  let e := Fintype.equivFin (Index d)
  have h := integral_coordinate_mul_eval (e i) (rename e p)
  rw [pderiv_rename e.injective] at h
  change (∫ z, eval z (X i * p) ∂stdGaussianOn (Index d)) =
    ∫ z, eval z (pderiv i p) ∂stdGaussianOn (Index d)
  rw [integral_reindex e, integral_reindex e]
  simpa only [standardGaussian,stdGaussianPi,eval_rename,Function.comp_def,map_mul,eval_X] using h

def u (r : ℝ) (a : Bool) := if a then r else 1
def v (s : ℝ) (a : Bool) := if a then s else 0

def corr (r : ℝ) (a b : Bool) := if a = b then 1 else r

def Z (d : ℕ) (b : Bool) (i j : Fin d) : P d :=
  C (coeff d) * (X (b,i,j) + X (b,j,i))

def H (d : ℕ) (a : Bool) : A d :=
  Matrix.of fun i j => C (u r a) * Z d false i j + C (v s a) * Z d true i j

def W (d : ℕ) (w : Word) := (w.map (H r s d)).prod

def T (d : ℕ) (w : Word) : P d := C (d:ℝ)⁻¹ * (W r s d w).trace

def M (d : ℕ) (L : List Word) : P d := (L.map (T r s d)).prod

theorem W_append (d : ℕ) (w z : Word) :
    W r s d (w ++ z) = W r s d w * W r s d z := by simp [W]

theorem W_cons (d : ℕ) (a : Bool) (w : Word) :
    W r s d (a :: w) = H r s d a * W r s d w := by simp [W]

theorem W_reverse (d : ℕ) (w : Word) :
    W r s d w.reverse = (W r s d w)ᵀ := by
  have h (a : Bool) : (H r s d a)ᵀ = H r s d a := by
    ext i j
    simp only [H,transpose_apply,of_apply,Z,add_comm]
  induction w with
  | nil => simp [W]
  | cons a w ih =>
    rw [List.reverse_cons,W_append,ih,W_cons,W_cons,Matrix.transpose_mul,h]
    simp [W]

private def direction (b : Bool) (i j : Fin d) : P d →ₗ[ℝ] P d :=
  coeff d • ((pderiv (b,i,j)).toLinearMap + (pderiv (b,j,i)).toLinearMap)

private def D (a : Bool) (i j : Fin d) : P d →ₗ[ℝ] P d :=
  u r a • direction false i j + v s a • direction true i j

private lemma pderiv_linear (i : Index d) (p : P d) : (pderiv i).toLinearMap p = pderiv i p := rfl

private lemma direction_mul (b : Bool) (i j : Fin d) (p q : P d) :
    direction b i j (p * q) = direction b i j p * q + p * direction b i j q := by
  simp only [direction, LinearMap.smul_apply,LinearMap.add_apply, pderiv_linear,
    pderiv_mul,smul_eq_C_mul]
  ring

private lemma D_mul (a : Bool) (i j : Fin d) (p q : P d) :
    D r s a i j (p * q) = D r s a i j p * q + p * D r s a i j q := by
  simp only [D, LinearMap.smul_apply,LinearMap.add_apply,direction_mul,smul_eq_C_mul]
  ring

private lemma D_C (a : Bool) (i j : Fin d) (c : ℝ) : D r s a i j (C c) = 0 := by
  simp [D,direction]

private lemma E_ibp (a : Bool) (i j : Fin d) (p : P d) :
    E d (H r s d a i j * p) = E d (D r s a i j p) := by
  simp only [H,of_apply,Z,add_mul,mul_assoc,map_add,E_C_mul,ibp,D,direction,
    LinearMap.smul_apply,LinearMap.add_apply,pderiv_linear,map_smul,smul_eq_mul]

private theorem coeff_eq (d : ℕ) : 2 * coeff d * coeff d = (d:ℝ)⁻¹ := by
  unfold coeff
  rw [mul_assoc, ← sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv, mul_inv]
  ring

private def B (i j : Fin d) : A d := Matrix.single i j 1 + Matrix.single j i 1

private lemma dir_Z (a b : Bool) (i j k l : Fin d) :
    direction a i j (Z d b k l) = if a = b then C (d:ℝ)⁻¹ * B i j k l else 0 := by
  have h : C (d:ℝ)⁻¹ = 2 * C (coeff d) * (C (coeff d) : P d) := by
    rw [← coeff_eq, map_mul, map_mul, map_ofNat]
  simp only [direction,Z,LinearMap.smul_apply,LinearMap.add_apply,
    pderiv_linear,pderiv_mul,pderiv_C,zero_mul,zero_add,map_add,
    pderiv_X,Pi.single_apply,Prod.mk.injEq,smul_eq_C_mul,B,Matrix.add_apply,Matrix.single_apply,h]
  by_cases hab : a = b
  · subst b
    simp only [true_and,ite_true,eq_comm (a := k),eq_comm (a := l),
      and_comm (a := j = l), and_comm (a := j = k)]
    ring
  · simp [Ne.symm hab, hab]


private lemma D_H (hr : r^2+s^2=1) (a b : Bool) (i j k l : Fin d) :
    D r s a i j (H r s d b k l) = C ((d:ℝ)⁻¹ * corr r a b) * B i j k l := by
  have hz (y : Bool) (c : ℝ) : D r s a i j (C c * Z d y k l) =
      C c * D r s a i j (Z d y k l) := by rw [D_mul,D_C,zero_mul,zero_add]
  simp only [H,of_apply,map_add,hz]
  simp only [D,LinearMap.smul_apply,LinearMap.add_apply,
    dir_Z,smul_eq_C_mul]
  have hc : C r ^ 2 + (C s : P d)^2 = 1 := by rw [← map_pow, ← map_pow, ← map_add,hr,map_one]
  cases a <;> cases b <;> simp [u,v,corr] <;> try ring1
  linear_combination (C (d:ℝ)⁻¹ * B i j k l) * hc

private def DA (a : Bool) (i j : Fin d) : A d →ₗ[ℝ] A d := (D r s a i j).mapMatrix

private lemma DA_apply (a : Bool) (i j k l : Fin d) (G : A d) :
    DA r s a i j G k l = D r s a i j (G k l) := rfl

private lemma DA_mul (a : Bool) (i j : Fin d) (F G : A d) :
    DA r s a i j (F * G) = DA r s a i j F * G + F * DA r s a i j G := by
  apply Matrix.ext; intro k l
  simp only [DA_apply,Matrix.mul_apply,map_sum,D_mul,Matrix.add_apply,Finset.sum_add_distrib]

private lemma DA_one (a : Bool) (i j : Fin d) : DA r s a i j 1 = 0 := by
  apply Matrix.ext; intro k l
  simp only [DA_apply,Matrix.one_apply,Matrix.zero_apply]
  split
  · exact (show D r s a i j 1 = 0 by simpa only [map_one] using D_C r s a i j 1)
  · exact map_zero _

private lemma DA_H (hr : r^2+s^2=1) (a b : Bool) (i j : Fin d) :
    DA r s a i j (H r s d b) = (C ((d:ℝ)⁻¹ * corr r a b) : P d) • B i j := by
  apply Matrix.ext; intro k l
  rw [DA_apply,D_H r s hr,Matrix.smul_apply,smul_eq_mul]

def letter (w : Word) (k : ℕ) := w[k]?.getD false

private lemma DA_W (hr : r^2+s^2=1) (a : Bool) (i j : Fin d) (w : Word) :
    DA r s a i j (W r s d w) = ∑ k ∈ Finset.range w.length,
      (C ((d:ℝ)⁻¹ * corr r a (letter w k)) : P d) •
       (W r s d (w.take k) * B i j * W r s d (w.drop (k+1))) := by
  induction w with
  | nil => simp [W,DA_one]
  | cons b w ih =>
    rw [W_cons,DA_mul,DA_H r s hr,ih,Finset.mul_sum,List.length_cons,Finset.sum_range_succ',add_comm]
    simp only [letter,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      List.take_succ_cons,List.drop_succ_cons,List.take_zero,List.drop_zero,W_cons,
      show W r s d [] = 1 by simp [W], Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_assoc]


private lemma single_between (F G : A d) (i j a b : Fin d) :
    (F * Matrix.single i j (1 : P d) * G : A d) a b = F a i * G j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same,mul_one]
  · intro l _ hlj
    rw [Matrix.mul_single_apply_of_ne 1 i j a l hlj, zero_mul]
  · simp

private lemma div_B (F G : A d) :
    (∑ i : Fin d, ∑ j : Fin d, (F * B i j * G : A d) j i) = F.trace * G.trace + (Fᵀ * G).trace := by
  simp only [B,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,single_between,Finset.sum_add_distrib]
  simp only [
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [add_comm]
  have he : (∑ i, ∑ j, F j j * G i i) = (∑ j, F j j) * (∑ i, G i i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  rw [he]

private lemma trace_B (F G : A d) (i j : Fin d) :
    (F * B i j * G).trace = (G * F) j i + (G * F) i j := by
  rw [Matrix.trace_mul_cycle]
  simp only [B,Matrix.mul_add,Matrix.trace_add,Matrix.trace_mul_single, MulOpposite.op_one,
    one_smul]


private def cut (a : Bool) (w : Word) (d : ℕ) : P d :=
  C (d:ℝ)⁻¹ * ∑ i, ∑ j, D r s a i j ((W r s d w) j i)

private def join (a : Bool) (w : Word) (p : P d) : P d :=
  C (d:ℝ)⁻¹ * ∑ i, ∑ j, (W r s d w) j i * D r s a i j p

private lemma E_trace (a : Bool) (w : Word) (p : P d) :
    E d (T r s d (a::w) * p) =
      E d (cut r s a w d * p) + E d (join r s a w p) := by
  rw [T,W_cons]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,cut,join,
    mul_assoc (C _),E_C_mul,Finset.sum_mul,map_sum,mul_assoc (H _ _ _ _ _ _),E_ibp,
    D_mul,map_add,Finset.sum_add_distrib,mul_add]

private lemma cut_eq (hr : r^2+s^2=1) (a : Bool) (w : Word) :
    cut r s a w d = ∑ k ∈ Finset.range w.length, C (corr r a (letter w k)) *
      (T r s d (w.take k) * T r s d (w.drop (k+1)) +
       C (d:ℝ)⁻¹ * T r s d ((w.take k).reverse ++ w.drop (k+1))) := by
  unfold cut
  simp only [← DA_apply,DA_W r s hr, Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul]
  conv_lhs => enter [2,2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← Finset.mul_sum,div_B,T,W_append,W_reverse,map_mul]
  ring

private lemma D_T (hr : r^2+s^2=1) (a : Bool) (i j : Fin d) (w : Word) :
    D r s a i j (T r s d w) = ∑ k ∈ Finset.range w.length,
      C ((d:ℝ)⁻¹ ^ 2 * corr r a (letter w k)) *
      ((W r s d (w.drop (k+1) ++ w.take k)) j i +
        (W r s d (w.drop (k+1) ++ w.take k)) i j) := by
  have he : D r s a i j (W r s d w).trace = (DA r s a i j (W r s d w)).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,map_sum,DA_apply]
  rw [T,D_mul,D_C,zero_mul,zero_add,he,DA_W r s hr,Matrix.trace_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_smul,smul_eq_mul,trace_B,W_append,← mul_assoc,← map_mul,← mul_assoc,← sq]


private lemma sum_product (F G : A d) :
    (∑ i, ∑ j, F j i * (G j i + G i j)) =
      (Fᵀ * G).trace + (G * F).trace := by
  simp only [mul_add,Finset.sum_add_distrib,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.transpose_apply]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _)

private lemma join_T (hr : r^2+s^2=1) (a : Bool) (w z : Word) :
    join r s a w (T r s d z) = ∑ k ∈ Finset.range z.length,
      C ((d:ℝ)⁻¹ ^ 2 * corr r a (letter z k)) *
      (T r s d (w.reverse ++ (z.drop (k+1) ++ z.take k)) +
        T r s d ((z.drop (k+1) ++ z.take k) ++ w)) := by
  unfold join
  simp only [D_T r s hr,Finset.mul_sum]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← Finset.mul_sum, mul_left_comm ((W r s d w) _ _) (C _),sum_product,
    T,W_append,W_reverse]
  ring

private lemma join_mul (a : Bool) (w : Word) (p q : P d) :
    join r s a w (p * q) = join r s a w p * q + join r s a w q * p := by
  simp only [join,D_mul,mul_add,Finset.sum_add_distrib,mul_assoc,Finset.sum_mul]
  rw [show (∑ i, ∑ j, (W r s d w) j i * (p * D r s a i j q)) =
      (∑ i, ∑ j, (W r s d w) j i * (D r s a i j q * p)) by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm p]]

/-! ## The limiting word recursion -/

/-- Limiting normalized trace. The first letter is paired with a letter of
the tail, and the two intervening words contribute independently. -/
def R (r : ℝ) : Word → ℝ
  | [] => 1
  | a :: w => ∑ k ∈ Finset.range w.length,
      corr r a (letter w k) * (R r (w.take k) * R r (w.drop (k+1)))
termination_by w => w.length
decreasing_by all_goals simp

def product (r : ℝ) (L : List Word) := (L.map (R r)).prod

private def weight (L : List Word) := (L.map List.length).sum + L.length

private lemma weight_cons (z : Word) (L : List Word) :
    weight (z :: L) = weight L + z.length + 1 := by
  simp only [weight,List.map_cons,List.sum_cons,List.length_cons]
  omega

private lemma weight_append (L K : List Word) : weight (L ++ K) = weight L + weight K := by
  simp only [weight,List.map_append,List.sum_append,List.length_append]
  omega

theorem M_cons (d : ℕ) (z : Word) (L : List Word) :
    M r s d (z :: L) = T r s d z * M r s d L := by simp [M]

private lemma M_append (d : ℕ) (L K : List Word) :
    M r s d (L ++ K) = M r s d L * M r s d K := by simp [M]

private lemma inv_dim : Tendsto (fun d : ℕ => (d:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.inv_tendsto_atTop

private def smaller (N : ℕ) := ∀ L : List Word, weight L < N →
  Tendsto (fun d => E d (M r s d L)) atTop (𝓝 (product r L))

private lemma join_vanish {N : ℕ} (hr : r^2+s^2=1) (ih : smaller r s N)
    (a : Bool) (w : Word) (L K : List Word) (hw : weight K + weight L + w.length + 2 ≤ N) :
    Tendsto (fun d => E d (join r s a w (M r s d L) * M r s d K)) atTop (𝓝 0) := by
  induction L generalizing K with
  | nil =>
    have hz (d : ℕ) (i j : Fin d) : D r s a i j 1 = 0 := by
      simpa only [map_one] using D_C r s a i j 1
    simp only [M,List.map_nil,List.prod_nil,join,hz,mul_zero,Finset.sum_const_zero,
      zero_mul,map_zero]
    exact tendsto_const_nhds
  | cons z L hi =>
    rw [weight_cons] at hw
    have h2 := hi (z :: K) (by rw [weight_cons]; omega)
    have h1 (k : ℕ) (hk : k ∈ Finset.range z.length) :
        Tendsto (fun d : ℕ => (d:ℝ)⁻¹ ^ 2 * corr r a (letter z k) *
          (E d (T r s d (w.reverse ++ (z.drop (k+1) ++ z.take k)) * (M r s d L * M r s d K)) +
            E d (T r s d ((z.drop (k+1) ++ z.take k) ++ w) * (M r s d L * M r s d K))))
          atTop (𝓝 0) := by
      have := Finset.mem_range.mp hk
      have ha := ih ((w.reverse ++ (z.drop (k+1) ++ z.take k)) :: (L ++ K))
        (by simp only [weight_cons,weight_append,List.length_append,List.length_reverse,
          List.length_drop,List.length_take]; omega)
      have hb := ih (((z.drop (k+1) ++ z.take k) ++ w) :: (L ++ K))
        (by simp only [weight_cons,weight_append,List.length_append,List.length_drop,
          List.length_take]; omega)
      simpa only [M_cons,M_append,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_mul] using
        ((inv_dim.pow 2).mul_const (corr r a (letter z k))).mul (ha.add hb)
    have h := (tendsto_finsetSum _ h1).add h2
    simp only [M_cons,join_mul,join_T r s hr,Finset.sum_mul,mul_assoc,add_mul,E_C_mul,map_sum,
      map_add]
    simpa only [M_cons,Finset.sum_const_zero,add_zero,mul_assoc,mul_add] using h


private lemma product_cons (z : Word) (L : List Word) :
    product r (z :: L) = R r z * product r L := by simp [product]

private lemma T_nil (hd : 0 < d) : T r s d [] = 1 := by
  have hp : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [T,show W r s d [] = 1 by simp [W],Matrix.trace_one,Fintype.card_fin,
    ← map_natCast (C (σ := Index d) (R := ℝ)) d, ← map_mul, inv_mul_cancel₀ hp, map_one]

private lemma cut_limit {N : ℕ} (hr : r^2+s^2=1) (ih : smaller r s N)
    (a : Bool) (w : Word) (L : List Word) (hw : weight L + w.length + 2 = N) :
    Tendsto (fun d => E d (cut r s a w d * M r s d L)) atTop
      (𝓝 (R r (a::w) * product r L)) := by
  rw [R,Finset.sum_mul]
  simp only [cut_eq r s hr,Finset.sum_mul,map_sum]
  refine tendsto_finsetSum _ fun k hk => ?_
  have := Finset.mem_range.mp hk
  have ha := ih ((w.take k) :: (w.drop (k+1)) :: L)
    (by simp only [weight_cons,List.length_take,List.length_drop]; omega)
  have hb := ih (((w.take k).reverse ++ w.drop (k+1)) :: L)
    (by simp only [weight_cons,List.length_append,List.length_reverse,List.length_take,
      List.length_drop]; omega)
  have h := (ha.add (inv_dim.mul hb)).const_mul (corr r a (letter w k))
  simpa only [M_cons,product_cons,zero_mul,add_zero,add_mul,mul_assoc,E_C_mul,map_add] using h

/-- Every finite product of normalized trace words converges in expectation
to the product of its limiting moments. -/
theorem moments (hr : r^2+s^2=1) (L : List Word) :
    Tendsto (fun d => E d (M r s d L)) atTop (𝓝 (product r L)) := by
  generalize hw : weight L = N
  induction N using Nat.strong_induction_on generalizing L with
  | ind N ih =>
    have hp : smaller r s N := fun K hk => ih (weight K) hk K rfl
    cases L with
    | nil =>
      have he (d : ℕ) : E d (M r s d []) = 1 := by
        change (∫ z, eval z (M r s d []) ∂stdGaussianOn (Index d)) = 1
        simp [M,stdGaussianOn]
      simp only [he,product,List.map_nil,List.prod_nil]
      exact tendsto_const_nhds
    | cons z L =>
      rw [weight_cons] at hw
      cases z with
      | nil =>
        rw [product_cons,R,one_mul]
        refine (hp L (by omega)).congr' ?_
        filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
        rw [M_cons,T_nil r s hd,one_mul]
      | cons a w =>
        rw [List.length_cons] at hw
        have h1 := cut_limit r s hr hp a w L (by omega)
        have h2 := join_vanish r s hr hp a w L [] (by
          rw [show weight [] = 0 by simp [weight]]; omega)
        simpa only [show ∀ d, M r s d [] = 1 by simp [M],mul_one,add_zero,M_cons,product_cons,
          E_trace] using h1.add h2


/-! ## Two consecutive powers -/

open Graph.OriginalEstimatesProof

def blocks (n m : ℕ) : Word := List.replicate n false ++ List.replicate m true

def mixed (n m : ℕ) := R r (blocks n m)

theorem R_replicate (a : Bool) (n : ℕ) : R r (List.replicate n a) = unitSemicircleMoment n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simpa only [List.replicate_zero,R,Nat.mul_zero,catalan_zero,Nat.cast_one]
        using (unitSemicircleMoment_even 0).symm
    | succ n =>
      rw [List.replicate_succ,R,List.length_replicate,semicircle_recursion]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      simp only [List.take_replicate,min_eq_left hk'.le,List.drop_replicate,letter,
        List.getElem?_replicate,ite_eq_left hk',Option.getD_some,corr,ite_true,one_mul]
      rw [ih k (by omega),show n - (k+1) = n-1-k by omega,ih _ (by omega)]

theorem mixed_zero (m : ℕ) : mixed r 0 m = unitSemicircleMoment m := by
  simpa [mixed,blocks] using R_replicate r true m

theorem mixed_succ (n m : ℕ) :
    mixed r (n+1) m =
      (∑ k ∈ Finset.range n, unitSemicircleMoment k * mixed r (n-1-k) m) +
      r * ∑ k ∈ Finset.range m, mixed r n k * unitSemicircleMoment (m-1-k) := by
  rw [mixed,blocks,List.replicate_succ,List.cons_append,R,List.length_append,
    List.length_replicate,List.length_replicate,Finset.sum_range_add,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have h : k < (List.replicate n false).length := by simpa
    rw [letter,List.getElem?_append_left h,List.getElem?_replicate,ite_eq_left hk',
      List.take_append_of_le_length h.le,List.take_replicate,min_eq_left hk'.le,
      List.drop_append_of_le_length h,List.drop_replicate, R_replicate,
      show n - (k+1) = n - 1 - k by omega]
    simp [corr,mixed,blocks]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have h : (List.replicate n false).length ≤ n+k := by simp
    rw [letter,List.getElem?_append_right h,List.getElem?_replicate,List.length_replicate,
      Nat.add_sub_cancel_left,ite_eq_left hk', List.take_append,List.drop_append]
    simp only [List.take_replicate,List.drop_replicate,List.length_replicate,
      min_eq_right (show n ≤ n + k by omega), Nat.add_sub_cancel_left, min_eq_left hk'.le,
      show n - (n+k+1) = 0 by omega,List.replicate_zero,List.nil_append,
      show m - (n+k+1-n) = m-1-k by omega]
    rw [R_replicate]
    simp [corr,mixed,blocks]

private lemma E_const (d : ℕ) (c : ℝ) : E d (C c) = c := by
  change (∫ z, eval z (C c) ∂stdGaussianOn (Index d)) = c
  simp [stdGaussianOn]

theorem variance_limit (hr : r^2+s^2=1) (w : Word) :
    Tendsto (fun d => E d ((T r s d w - C (R r w))^2)) atTop (𝓝 0) := by
  have h1 := moments r s hr [w,w]
  have h2 := moments r s hr [w]
  have he (d : ℕ) : E d ((T r s d w - C (R r w))^2) =
      E d (T r s d w * T r s d w) - (2 * R r w) * E d (T r s d w) + R r w ^ 2 := by
    rw [show (T r s d w - C (R r w)) ^ 2 = T r s d w * T r s d w -
        C (2 * R r w) * T r s d w + C (R r w ^ 2) from by simp only [map_mul,map_pow,map_ofNat]; ring,
      map_add,map_sub,E_C_mul,E_const]
  simp only [he]
  have h := (h1.sub (h2.const_mul (2 * R r w))).add_const (R r w ^ 2)
  simp only [M,product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  rw [show R r w * R r w - 2 * R r w * R r w + R r w ^ 2 = 0 by ring] at h
  exact h


private lemma abs_le (p : P d) :
    (∫ z, |eval z p| ∂stdGaussianOn (Index d)) ≤ Real.sqrt (E d (p^2)) := by
  let μ := iidGaussian (Index d) 1
  have hf : Integrable (fun z => |eval z p|) μ :=
    (integrable_iid_polynomial_eval 1 p).abs
  have hg : Integrable (fun z => |eval z p| ^ 2) μ := by
    refine (integrable_iid_polynomial_eval 1 (p^2)).congr (.of_forall fun z => ?_)
    simp only [map_pow, sq_abs]
  have hl := (even_two.convexOn_pow (𝕜:=ℝ)).map_integral_le (by fun_prop)
    isClosed_univ (.of_forall (fun _ => Set.mem_univ _)) hf hg
  apply Real.le_sqrt_of_sq_le
  change _ ≤ ∫ z, eval z (p^2) ∂μ
  exact hl.trans_eq (integral_congr_ae (.of_forall fun z => by simp only [sq_abs,map_pow]))

theorem abs_limit (hr : r^2+s^2=1) (w : Word) :
    Tendsto (fun d => ∫ z, |eval z (T r s d w) - R r w| ∂stdGaussianOn (Index d))
      atTop (𝓝 0) := by
  have h := (variance_limit r s hr w).sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero (fun d => integral_nonneg fun z => abs_nonneg _) (fun d => ?_) h
  have hh := abs_le (T r s d w - C (R r w))
  simp only [map_sub,eval_C] at hh
  exact hh

end EllipsoidFitting.CriticalCLT.GOE.Pair
