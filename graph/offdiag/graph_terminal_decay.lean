import graph.offdiag.lift
import graph.gaussian.fourier
import graph.compressed.mp_inverse_identity
import graph.mp.long_cap_label_room

/-!
# Graph terminal decay

This module collects the following parts, each in its own section:

- `constraint_frobenius`: Frobenius energy of the actual offdiagonal measurements
- `feature_covariance`: Exact covariance of the actual offdiagonal quadratic features
- `graph_terminal_decay`: Genuine terminal graph modes decay after their actual matrix lift
-/

/-! ## `constraint_frobenius` -/

section

/-! # Frobenius energy of the actual offdiagonal measurements

The original measurement operator on a zero-diagonal matrix has energy
at most four times its Frobenius energy on the genuine offdiagonal MP
window. This bound retains the Frobenius scale explicitly.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem frobInner_sq_le_self_mul_self {d : ℕ} (X Y : Mat d) :
    (frobInner X Y)^2 ≤ frobInner X X * frobInner Y Y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d×Fin d))
    (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2)
  simpa only [Fintype.sum_prod_type,frobInner_eq_sum,pow_two] using h

 theorem constraintMap_energy_le_frob_of_mp_window {d m : ℕ}
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (H : Mat d)
    (hH : offdiagProjection d H=H) :
    (constraintMap v H) ⬝ᵥ (constraintMap v H) ≤ 4*frobInner H H := by
  let w := constraintMap v H
  have ha : frobInner (offdiagLift v w) H=w ⬝ᵥw := by
    calc
      _ = frobInner (liftMap v w) (offdiagProjection d H) := frob_offdiagProjection _ _
      _ = frobInner (liftMap v w) H := congrArg (frobInner (liftMap v w)) hH
      _ = _ := frobInner_liftMap_left v w H
  have hcs := frobInner_sq_le_self_mul_self (offdiagLift v w) H
  rw [ha] at hcs
  have hf := offdiagLift_frob_le_of_mp_window v hγ0 hγ1 hG w
  have hb := frobInner_self_nonneg H
  have hw : 0 ≤ w ⬝ᵥw := by simpa using dotProduct_star_self_nonneg w
  by_cases hz : w ⬝ᵥw=0
  · change w ⬝ᵥw ≤ _
    rw [hz]
    positivity
  · have hp : 0 < w ⬝ᵥw := lt_of_le_of_ne hw (Ne.symm hz)
    have hm := mul_le_mul_of_nonneg_right hf hb
    have he : (w ⬝ᵥw)*(w ⬝ᵥw) ≤ (w ⬝ᵥw)*(4*frobInner H H) := by
      nlinarith only [hcs,hm]
    exact le_of_mul_le_mul_left he hp

 theorem frobInner_self_le_dim_mul_opNorm_sq {d : ℕ} (H : Mat d) :
    frobInner H H ≤ (d : ℝ)*‖H‖^2 := by
  have hcol (j : Fin d) : (∑ i, (H i j)^2) ≤ ‖H‖^2 := by
    have h := dotProduct_mulVec_self_le_l2_opNorm H (Pi.single j 1)
    simpa [Matrix.mulVec_single,dotProduct,Pi.single_apply,pow_two] using h
  calc
    _ = ∑ j, ∑ i, (H i j)^2 := by
      rw [frobInner_eq_sum,Finset.sum_comm]
      simp only [pow_two]
    _ ≤ ∑ _j : Fin d, ‖H‖^2 := Finset.sum_le_sum (fun j _ => hcol j)
    _ = _ := by simp

 theorem weighted_constraintMap_energy_le {d m : ℕ}
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (H : Mat d)
    (hH : offdiagProjection d H=H) (r : Fin m → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hr : ∀ a, |r a| ≤ η) :
    (fun a => r a * constraintMap v H a) ⬝ᵥ (fun a => r a * constraintMap v H a) ≤
      4*η^2*frobInner H H := by
  have hpoint (a : Fin m) : (r a * constraintMap v H a)^2 ≤
      η^2*(constraintMap v H a)^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hη).mpr (hr a)
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin m))) => hpoint a)
  have hb := constraintMap_energy_le_frob_of_mp_window v hγ0 hγ1 hG H hH
  have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg η)
  simp only [dotProduct,pow_two] at hs hm ⊢
  rw [←Finset.mul_sum] at hs
  nlinarith only [hs,hm]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `feature_covariance` -/

section

/-! # Exact covariance of the actual offdiagonal quadratic features

A feature uses two distinct original sample coordinates. Its Hermite support
is that unordered coordinate pair. Different supports are exactly orthogonal;
an equal support has norm d^(-2). This is genuine Gaussian isotropy, with no
random spectral-window assertion.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {d m : ℕ}

noncomputable def pairCoordinateIndex (p q : Fin m×Fin d) (i : Fin m) (a : Fin d) : Fin 3 :=
  if (i,a)=p ∨ (i,a)=q then 1 else 0

private theorem prod_pair_support {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α) (hpq : p≠q) (F : α→ℝ) :
    (∏ x : α,if x=p ∨ x=q then F x else 1)=F p*F q := by
  have hs : (Finset.univ.filter (fun x : α => x=p ∨ x=q))={p,q} := by
    ext x
    simp
  rw [←Finset.prod_filter,hs]
  simp [hpq]

/-- The original two Gaussian coordinates are exactly one degree-two
coordinate Hermite monomial, including their actual sample row. -/
theorem coordinateHermite_pairCoordinateIndex (p q : Fin m×Fin d) (hpq : p≠q)
    (v : Fin m → Fin d → ℝ) :
    coordinateHermite (pairCoordinateIndex p q) v=v p.1 p.2*v q.1 q.2 := by
  have he (i : Fin m) (a : Fin d) :
      (sampleHermite d (pairCoordinateIndex p q i a)).eval (v i a)=
        if (i,a)=p ∨ (i,a)=q then v i a else 1 := by
    unfold pairCoordinateIndex
    split_ifs <;> simp
  simp only [coordinateHermite,he]
  simpa only [Fintype.prod_prod_type] using
    prod_pair_support p q hpq (fun x => v x.1 x.2)

/-- Each actual distinct-coordinate feature is centered exactly. -/
theorem integral_pairCoordinateProduct (p q : Fin m×Fin d) (hpq : p≠q) :
    (∫ v : Fin m → Fin d → ℝ,v p.1 p.2*v q.1 q.2 ∂gaussianSample d m)=0 := by
  have hi : pairCoordinateIndex p q≠(fun _ _ => (0 : Fin 3)) := by
    intro hh
    have he := congrFun (congrFun hh p.1) p.2
    simp [pairCoordinateIndex] at he
  have hh := coordinateHermite_orthogonal hi
  have hz (v : Fin m → Fin d → ℝ) : coordinateHermite (fun _ _ => (0 : Fin 3)) v=1 := by
    simp [coordinateHermite]
  simpa only [coordinateHermite_pairCoordinateIndex p q hpq,hz,mul_one] using hh

private theorem pairCoordinateIndex_eq_iff (p q r s : Fin m×Fin d) :
    pairCoordinateIndex p q=pairCoordinateIndex r s ↔
      ({p,q} : Finset (Fin m×Fin d))={r,s} := by
  constructor
  · intro h
    ext x
    have he := congrFun (congrFun h x.1) x.2
    by_cases hleft : x=p ∨ x=q <;> by_cases hright : x=r ∨ x=s <;>
      simp_all [pairCoordinateIndex]
  · intro h
    funext i a
    have he := Finset.ext_iff.mp h (i,a)
    simpa only [pairCoordinateIndex,Finset.mem_insert,Finset.mem_singleton] using
      congrArg (fun t : Prop => if t then (1 : Fin 3) else 0) (propext he)

/-- The two distinct-coordinate feature has exact Gaussian second moment. -/
theorem integral_pairCoordinateProduct_sq (p q : Fin m×Fin d) (hpq : p≠q) :
    (∫ v : Fin m → Fin d → ℝ,(v p.1 p.2*v q.1 q.2)^2 ∂gaussianSample d m)=
      (1/(d : ℝ))^2 := by
  simp_rw [←coordinateHermite_pairCoordinateIndex p q hpq]
  rw [integral_coordinateHermite_sq]
  have he (i : Fin m) (a : Fin d) :
      ((pairCoordinateIndex p q i a).val.factorial : ℝ)*
        (1/(d : ℝ))^(pairCoordinateIndex p q i a).val=
      if (i,a)=p ∨ (i,a)=q then 1/(d : ℝ) else 1 := by
    unfold pairCoordinateIndex
    split_ifs <;> norm_num
  simp only [he]
  have hh := prod_pair_support p q hpq (fun _ : Fin m×Fin d => 1/(d : ℝ))
  simpa only [Fintype.prod_prod_type,pow_two] using hh

/-- Distinct unordered coordinate supports are orthogonal, even if they
share one original coordinate. The true offdiagonal feature covariance
therefore has no independent-label approximation or asymptotic error. -/
theorem integral_pairCoordinateProduct_mul (p q r s : Fin m×Fin d)
    (hpq : p≠q) (hrs : r≠s) :
    (∫ v : Fin m → Fin d → ℝ,
      (v p.1 p.2*v q.1 q.2)*(v r.1 r.2*v s.1 s.2) ∂gaussianSample d m)=
      if ({p,q} : Finset (Fin m×Fin d))={r,s} then (1/(d : ℝ))^2 else 0 := by
  by_cases h : ({p,q} : Finset (Fin m×Fin d))={r,s}
  · rw [ite_eq_left h]
    have hi := (pairCoordinateIndex_eq_iff p q r s).mpr h
    have he : (fun v : Fin m → Fin d → ℝ =>
        (v p.1 p.2*v q.1 q.2)*(v r.1 r.2*v s.1 s.2))=
        fun v => (v p.1 p.2*v q.1 q.2)^2 := by
      funext v
      rw [←coordinateHermite_pairCoordinateIndex p q hpq,
        ←coordinateHermite_pairCoordinateIndex r s hrs,←hi,pow_two]
    rw [he]
    exact integral_pairCoordinateProduct_sq p q hpq
  · rw [ite_eq_right h]
    have hi : pairCoordinateIndex p q≠pairCoordinateIndex r s :=
      fun hh => h ((pairCoordinateIndex_eq_iff p q r s).mp hh)
    simpa only [coordinateHermite_pairCoordinateIndex p q hpq,
      coordinateHermite_pairCoordinateIndex r s hrs] using coordinateHermite_orthogonal hi

/-- The actual offdiagonal entries of the rank-one feature have this exact
unordered-coordinate covariance. Diagonal coordinates are excluded literally. -/
theorem integral_offdiagFeature_entries_mul (i j : Fin m) (a b c e : Fin d)
    (hab : a≠b) (hce : c≠e) :
    (∫ v : Fin m → Fin d → ℝ,offdiagFeature v i a b*offdiagFeature v j c e
      ∂gaussianSample d m)=
      if ({(i,a),(i,b)} : Finset (Fin m×Fin d))={(j,c),(j,e)}
        then (1/(d : ℝ))^2 else 0 := by
  simpa [offdiagFeature,offdiagProjection,SeedAlgebra.seedOffDiag,Matrix.vecMulVec_apply,hab,hce] using integral_pairCoordinateProduct_mul
      (i,a) (i,b) (j,c) (j,e) (by simp [hab]) (by simp [hce])

/-- The actual offdiagonal rank-one feature is entrywise centered, including
its identically zero diagonal. -/
theorem integral_offdiagFeature_entry (i : Fin m) (a b : Fin d) :
    (∫ v : Fin m → Fin d → ℝ,offdiagFeature v i a b ∂gaussianSample d m)=0 := by
  by_cases hab : a=b
  · simp [offdiagFeature,offdiagProjection,SeedAlgebra.seedOffDiag,hab]
  · simpa [offdiagFeature,offdiagProjection,SeedAlgebra.seedOffDiag,Matrix.vecMulVec_apply,hab] using
      integral_pairCoordinateProduct (i,a) (i,b) (by simp [hab])

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `graph_terminal_decay` -/

section

/-! # Genuine terminal graph modes decay after their actual matrix lift

The offdiagonal Gram is the actual compressed operator. Its spectral event
is displayed explicitly. Polynomial sample-energy losses are absorbed only
by the terminal logarithmic decay, never by a collision-noise estimate.
-/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse VerticalInverse

variable {d m : ℕ}

theorem offdiag_graph_terminal_qfBound (v : Fin m → Fin d → ℝ)
    {H : Mat d} {R γ : ℝ} (hH : QFBound H R) (hR : 0 ≤ R)
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (n : ℕ) :
    QFBound (aeval (WrapTelescope.offdiagLiftConstraint v) (mpGraphPolynomial γ (n+1)) H)
      ((2*((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n)*R*
        (1+400*(sampleSquaredNormSum v)^2)) := by
  let B : ℝ := 2*((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n
  have hB : 0 ≤ B := by positivity
  have h0 : |(mpGraphPolynomial γ (n+1)).coeff 0| ≤ B := by
    simpa only [Polynomial.coeff_zero_eq_eval_zero,B] using
      mpGraphPolynomial_zero_or_window_eval_bound hγ hγ1 (x := 0) (Or.inl rfl) n
  have hp : ‖aeval (offdiagGram v) (mpGraphPolynomial γ (n+1))‖ ≤ B := by
    apply norm_mpGraphPolynomial_le_of_zero_or_window (offdiagGram_isSymm v) hγ hγ1
    intro x hx
    exact Or.inr (spectrum_abs_sub_le_of_shifted_qfBound hG hx)
  have hdiv := norm_aeval_divX_le_of_mp_window hγ hγ1 hG _ hB hp h0
  exact offdiagLiftConstraint_polynomial_qfBound v hH hR hB _ h0
    (fun i j => (abs_entry_le_l2_opNorm _ i j).trans hdiv)

/-- The actual terminal graph mode at the long inverse cutoff is O(d^-2)
after the full-input lift. Only the actual Gram band failure remains. -/
theorem eventually_offdiag_graph_terminal_failure_le (κ : ℝ) (hκ : 640 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ R : ℝ)
      (H : (Fin m → Fin d → ℝ) → Mat d),
      1/4 ≤ γ → γ ≤ 3/4 → 0 ≤ R → (m : ℝ) ≤ (d : ℝ)^2/2 →
      gaussianSample d m {v | QFBound (H v) R ∧ ¬QFBound
        (aeval (WrapTelescope.offdiagLiftConstraint v)
          (mpGraphPolynomial γ (mpLongInverseCap κ d N+1)) (H v))
        (6401*(1+R)/(d : ℝ)^2)} ≤
      gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))}+
          ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_mp_inverse_tail_at_long_cap κ hκ,eventually_ge_atTop (1 : ℕ)]
    with d hcap hd
  intro m N γ R H hγ hγ1 hR hm
  have hdpos : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  let L := mpLongInverseCap κ d N
  let B : ℝ := 2*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L
  have hB0 : 0 ≤ B := by positivity
  have hB : B ≤ 1/(d : ℝ)^10 := by
    have hh := hcap N
    rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d)] at hh
    have hcomp : B ≤ 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L := by
      dsimp only [B]
      have h := pow_nonneg (by norm_num : (0 : ℝ) ≤ 15/16) L
      have hL := Nat.cast_nonneg (α := ℝ) (L+2)
      nlinarith
    exact hcomp.trans (by simpa only [L,mpLongInverseCap,one_div,Real.rpow_ofNat] using hh)
  have hpoint (v : Fin m → Fin d → ℝ) (hH : QFBound (H v) R)
      (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)))
      (he : sampleSquaredNormSum v ≤ 4*(d : ℝ)^4) :
      QFBound (aeval (WrapTelescope.offdiagLiftConstraint v)
        (mpGraphPolynomial γ (L+1)) (H v)) (6401*(1+R)/(d : ℝ)^2) := by
    apply (offdiag_graph_terminal_qfBound v hH hR hγ hγ1 hG L).mono
    have hsq := pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) he 2
    have hone : (1 : ℝ) ≤ (d : ℝ)^8 := one_le_pow₀ hdR
    calc
      _ ≤ (1/(d : ℝ)^10)*R*(1+400*(4*(d : ℝ)^4)^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hB hR)
          (by nlinarith) (by positivity) (by positivity)
      _ ≤ 6401*R/(d : ℝ)^2 := by
        field_simp [hd0]
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hsub : {v | QFBound (H v) R ∧ ¬QFBound
      (aeval (WrapTelescope.offdiagLiftConstraint v)
        (mpGraphPolynomial γ (mpLongInverseCap κ d N+1)) (H v))
      (6401*(1+R)/(d : ℝ)^2)} ⊆
      {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} ∪
        {v | 4*(d : ℝ)^4 < sampleSquaredNormSum v} := by
    intro v hv
    by_cases hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))
    · by_cases he : 4*(d : ℝ)^4 < sampleSquaredNormSum v
      · exact Or.inr he
      · exact False.elim (hv.2 (hpoint v hv.1 hG (le_of_not_gt he)))
    · exact Or.inl hG
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (sampleSquaredNormSum_tail_four_dimension_four hdpos hm)))

end EllipsoidFitting.Graph.CompressedLiftGram

end
