import graph.reference.quotient_extension_weight

/-! # Label mass of coarsenings of a fixed marked Wick quotient

The denominators below use the actual numbers of available coordinate and
sample labels. The same product of tree coefficients occurs in every
extension with the given Wick mate.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick
open Quantitative CorePhysical

private theorem descFactorial_extend {D k : ℕ} {x : ℝ} (hx : 0≤ x) (hD : 2*x≤ D)
    (a : ℕ) (cap : 2*(k+a)≤ D) :
    (D.descFactorial k:ℝ)*x^a≤(D.descFactorial (k+a):ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hk : k+a≤ D := by omega
    have hx' : x≤(D-(k+a):ℕ) := by
      rw [Nat.cast_sub hk]
      have h : 2*((k+a:ℕ):ℝ)≤ D := by exact_mod_cast (show 2*(k+a)≤ D by omega)
      linarith
    rw [show k+(a+1)=(k+a)+1 by omega,Nat.descFactorial_succ,Nat.cast_mul,pow_succ,←mul_assoc]
    exact (mul_le_mul (ih (by omega)) hx' hx (Nat.cast_nonneg _)).trans_eq (mul_comm ..)

/-- On the same word, each additional row identification costs two
dimension factors and each additional coordinate identification costs one.
The comparison is with the finite descending-factorial mass of the
original quotient. -/
theorem actual_label_extension {k d m : ℕ} (ts : Fin k → DerivationTree) (hd : 0< d)
    (hm : d^2≤8*m) (p0 p : TraceOverlapPattern (Shapes ts))
    (sr : p0.square≤ p.square) (sc : p0.circle≤ p.circle)
    (roomR : 2*Nat.card (Quotient p0.square) ≤ m) (roomC : 2*Nat.card (Quotient p0.circle) ≤ d) :
    actualWickLabelFactor ts d m p ≤ actualWickLabelFactor ts d m p0*(4/(d:ℝ))^(weightedClassLoss p0 p) := by
  let r := Nat.card (Quotient p.square)
  let c := Nat.card (Quotient p.circle)
  let a := Nat.card (Quotient p0.square)-r
  let b := Nat.card (Quotient p0.circle)-c
  have er : r+a=Nat.card (Quotient p0.square) := by
    have := quotient_card_antitone sr
    dsimp only [a,r]
    omega
  have ec : c+b=Nat.card (Quotient p0.circle) := by
    have := quotient_card_antitone sc
    dsimp only [b,c]
    omega
  let x := (d:ℝ)/4
  have hx : 0< x := by dsimp [x]; positivity
  have rows := descFactorial_extend (D:=m) (k:=r) (x:=x^2) (sq_nonneg _) (by
    have h : (d:ℝ)^2≤8*m := by exact_mod_cast hm
    dsimp only [x]; nlinarith only [h]) a (by rwa [er])
  have cols := descFactorial_extend (D:=d) (k:=c) hx.le
    (by dsimp only [x]; linarith only [Nat.cast_nonneg (α:=ℝ) d]) b (by rwa [ec])
  rw [er] at rows
  rw [ec] at cols
  let scale := ((d:ℝ)⁻¹)^(2*∑i,(ts i).cost)
  have comb := mul_le_mul rows cols (by positivity) (Nat.cast_nonneg _)
  have scaled := mul_le_mul_of_nonneg_right comb (by dsimp [scale]; positivity : 0 ≤ scale)
  have rel : actualWickLabelFactor ts d m p*x^(weightedClassLoss p0 p)≤ actualWickLabelFactor ts d m p0 := by
    change (m.descFactorial r:ℝ)*(d.descFactorial c:ℝ)*scale*x^(2*a+b)≤_
    rw [pow_add,pow_mul]
    convert scaled using 1 <;> first | rfl | ring
  have inv : 4/(d:ℝ)=x⁻¹ := by dsimp [x];rw [inv_div]
  rw [inv,inv_pow,←div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hx _)).mpr rel

/-- Sum of the true label weights of all Wick extensions at excess e.
Here B bounds the number of row and coordinate classes of the fixed base
quotient together. The number of ways of introducing the excess is
quadratic in B per unit, including when just one column is identified. -/
theorem exact_extensions_relative_mass {k d m B : ℕ} (ts : Fin k → DerivationTree) (hd : 0< d)
    (hm : d^2≤8*m) (p0 : TraceOverlapPattern (Shapes ts)) (W0 : OverlapWickWitness p0)
    (roomR : 2*Nat.card (Quotient p0.square) ≤ m) (roomC : 2*Nat.card (Quotient p0.circle) ≤ d)
    (hB : 1≤ B) (pool : Nat.card (PooledClass p0)≤ B) (e : ℕ) :
    (∑P : ExactWickExtensions p0 W0 e, actualWickLabelFactor ts d m P.val.1) ≤
      actualWickLabelFactor ts d m p0*(e+1:ℕ)*(4*(B:ℝ)^2/d)^e := by
  let w := actualWickLabelFactor ts d m p0
  have card := (Nat.card_le_card_of_injective (exactWickExtensionPattern p0 W0 e)
    (exactWickExtensionPattern_injective p0 W0 e)).trans (boundedPatternExtensions_natCard_le p0 e)
  have count : Nat.card (ExactWickExtensions p0 W0 e)≤(e+1)*B^(2*e) :=
    card.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le hB pool) _))
  have single (P : ExactWickExtensions p0 W0 e) : actualWickLabelFactor ts d m P.val.1≤ w*(4/(d:ℝ))^e := by
    simpa only [w,P.property.2.2.1] using
      actual_label_extension ts hd hm p0 P.val.1 P.property.1 P.property.2.1 roomR roomC
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun P _ => single P)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card] at bound
  have positive := mul_nonneg (actualWickLabelFactor_nonneg ts d m p0) (pow_nonneg (by positivity : (0:ℝ)≤4/d) e)
  apply bound.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr count) positive).trans_eq ?_)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,pow_mul,div_eq_mul_inv,mul_pow]
  ring

/-- The total weight of the strictly coarser quotients, through any excess
cutoff, costs at most sixteen squared class counts divided by dimension.
The comparison retains the original injective label mass. -/
theorem positive_extensions_relative_mass {k d m B : ℕ} (ts : Fin k → DerivationTree) (hd : 0< d)
    (hm : d^2≤8*m) (p0 : TraceOverlapPattern (Shapes ts)) (W0 : OverlapWickWitness p0)
    (roomR : 2*Nat.card (Quotient p0.square) ≤ m) (roomC : 2*Nat.card (Quotient p0.circle) ≤ d)
    (hB : 1≤ B) (pool : Nat.card (PooledClass p0)≤ B) (small : 16*B^2≤ d) (E : ℕ) :
    (∑j∈Finset.range E, ∑P : ExactWickExtensions p0 W0 (j+1), actualWickLabelFactor ts d m P.val.1) ≤
      actualWickLabelFactor ts d m p0*(16*(B:ℝ)^2/d) := by
  let x := 4*(B:ℝ)^2/d
  let w := actualWickLabelFactor ts d m p0
  have hw : 0≤ w := actualWickLabelFactor_nonneg ..
  have hx : 0≤ x := by dsimp [x]; positivity
  have dd : (0:ℝ)< d := by exact_mod_cast hd
  have price : 2*x≤1/2 := by
    have b : 16*(B:ℝ)^2≤ d := by exact_mod_cast small
    dsimp only [x]
    rw [←mul_div_assoc,div_le_iff₀ dd]
    linarith
  have geom (N : ℕ) : (∑j∈Finset.range N,(2*x)^j)≤2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ,pow_zero,←Finset.sum_mul]
      nlinarith only [mul_le_mul ih price (by positivity) (by norm_num)]
  have coef (j : ℕ) : (j+1:ℝ)≤2^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ,Nat.cast_succ]; linarith only [ih,Nat.cast_nonneg (α:=ℝ) j]
  have point (j : ℕ) : (∑P : ExactWickExtensions p0 W0 (j+1),actualWickLabelFactor ts d m P.val.1) ≤
      w*(2*x)*(2*x)^j := by
    have h := exact_extensions_relative_mass ts hd hm p0 W0 roomR roomC hB pool (j+1)
    have c := coef (j+1)
    simp only [Nat.cast_add,Nat.cast_one] at h c
    apply h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c hw) (pow_nonneg hx (j+1))).trans_eq ?_)
    rw [mul_pow,pow_succ,pow_succ]
    ring
  have total := Finset.sum_le_sum (s:=Finset.range E) (fun j _ => point j)
  rw [←Finset.mul_sum] at total
  apply total.trans ((mul_le_mul_of_nonneg_left (geom E) (mul_nonneg hw (by positivity))).trans_eq ?_)
  dsimp only [w,x]
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick
