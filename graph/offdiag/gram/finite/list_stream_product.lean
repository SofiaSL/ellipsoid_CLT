import graph.offdiag.gram.defect_tail_split
import graph.finite.mp.logarithmic_ratio
import graph.offdiag.gram.actual.strip_source_counts

/-!
# List stream product

This module collects the following parts, each in its own section:

- `detector_high_tail`: The actual finite detector's high-defect contribution is negligible
- `list_stream_summability`: All finite collections of genuine orientation streams are summable
- `list_stream_product`: Full signed products of independent original orientation lists
-/

/-! ## `detector_high_tail` -/

section

/-! # The actual finite detector's high-defect contribution is negligible

Absolute coefficients are paid only after the exact deficit split. The
remaining low-defect signed term is unchanged.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

/-- The concrete square's entire high-defect tail has a raw-mate envelope
after exact variance normalization. -/
theorem abs_gramFiniteHighDefectDetectorMoment_div_le {d m D : ℕ}
    (hd : 2000 ≤ d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (n : ℕ) :
    let a := gramFiniteFeatureScale d
    let p := finiteMPOrthogonal a γ n
    |gramFiniteHighDefectPolynomialMoment d m D (p^2)| /(a*γ)^n ≤
      (finiteMPHighDefectBase n)^(6*n+2)*(d : ℝ)^(2-(D : ℤ)) := by
  dsimp only
  let a := gramFiniteFeatureScale d
  let p := finiteMPOrthogonal a γ n
  let R : ℝ := ((4*(2*n+1) : ℕ) : ℝ)
  let B := finiteMPHighDefectBase n
  let Z : ℝ := (d : ℝ)^(2-(D : ℤ))
  have hp := finite_mp_scale_parameters hd hγ0 hγ1
  change 0 < a ∧ a ≤ 1 ∧ 1-a ≤ 1/2000 ∧ 1/4 ≤ γ/a ∧ γ/a ≤ 4/5 at hp
  have ha2 : (1/2 : ℝ) ≤ a := by linarith [hp.2.2.1]
  have hA : (1/8 : ℝ) ≤ a*γ := by
    have hh := mul_le_mul ha2 hγ0 (by norm_num : (0 : ℝ) ≤ 1/4) hp.1.le
    norm_num at hh
    exact hh
  have hA0 : 0 < a*γ := by linarith
  have hi : (a*γ)⁻¹ ≤ 8 := by
    have hh := inv_anti₀ (by norm_num : (0 : ℝ) < 1/8) hA
    norm_num at hh
    simpa only [mul_inv_rev] using hh
  have hnrm : ((a*γ)^n)⁻¹ ≤ (8 : ℝ)^n := by
    rw [←inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hA0.le) hi n
  have hZ : 0 ≤ Z := zpow_nonneg (Nat.cast_nonneg d) _
  have hR0 : 0 ≤ R := by dsimp only [R];positivity
  have hB1 : (1 : ℝ) ≤ B := by dsimp only [B,finiteMPHighDefectBase];nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hR : R ≤ B := by dsimp only [R,B,finiteMPHighDefectBase];push_cast;nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hN : ((2*n+1 : ℕ) : ℝ) ≤ B := by dsimp only [B,finiteMPHighDefectBase];push_cast;nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h128 : (128 : ℝ) ≤ B := by dsimp only [B,finiteMPHighDefectBase];nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hρ : (m : ℝ)/(d : ℝ)^2 ≤ 1 := by linarith
  have hc := abs_gramFiniteHighDefectPolynomialMoment_le
    (d := d) (m := m) (D := D) (by omega : 0 < d) hρ (p^2)
  rw [finiteMPOrthogonal_square_natDegree hp.1.ne',show 2*(2*n)=4*n by omega] at hc
  have hs := finiteMPOrthogonal_square_abs_coeff_sum_le hp.1 hp.2.1
    (by linarith : 0 ≤ γ) (by linarith : γ ≤ 1) n
  rw [finiteMPOrthogonal_square_natDegree hp.1.ne'] at hs
  change (∑ j∈Finset.range (2*n+1),|(p^2).coeff j|) ≤ _ at hs
  have hcoarse : |gramFiniteHighDefectPolynomialMoment d m D (p^2)| ≤
      (((2*n+1 : ℕ) : ℝ)^2*(16 : ℝ)^n)*R^(4*n)*Z := by
    apply hc.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (pow_nonneg hR0 _)) hZ
  change |gramFiniteHighDefectPolynomialMoment d m D (p^2)| /(a*γ)^n ≤ B^(6*n+2)*Z
  calc
    _ ≤ ((((2*n+1 : ℕ) : ℝ)^2*(16 : ℝ)^n)*R^(4*n)*Z)*(8 : ℝ)^n := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hcoarse hnrm (inv_nonneg.mpr (pow_nonneg hA0.le _))
        (by positivity)
    _=(((2*n+1 : ℕ) : ℝ)^2*(128 : ℝ)^n*R^(4*n))*Z := by
      rw [show (128 : ℝ)^n=(16 : ℝ)^n*8^n by rw [←mul_pow];norm_num]
      ring
    _ ≤ (B^2*B^n*B^(4*n))*Z := by
      apply mul_le_mul_of_nonneg_right _ hZ
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hN 2)
        (pow_le_pow_left₀ (by norm_num) h128 n) (by positivity) (by positivity))
          (pow_le_pow_left₀ hR0 hR _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←pow_add,←pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by omega : 2+n+4*n ≤ 6*n+2)) hZ

/-- The literal logarithmic cutoff makes the actual normalized tail
smaller than d^-8; no low-defect or spectral estimate is a premise. -/
theorem abs_gramFiniteHighDefectDetectorMoment_at_cutoff_le {d m n : ℕ}
    (hd : 2000 ≤ d) {γ K : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (hn : 1 ≤ n)
    (hdegree : (n : ℝ) ≤ K*Real.log (d : ℝ)) :
    let a := gramFiniteFeatureScale d
    let p := finiteMPOrthogonal a γ n
    |gramFiniteHighDefectPolynomialMoment d m (finiteMPHighDefectCutoff K n) (p^2)| /
      (a*γ)^n ≤ (d : ℝ)^(-8 : ℤ) := by
  exact (abs_gramFiniteHighDefectDetectorMoment_div_le hd hcal hγ0 hγ1 n).trans
    (finite_mp_high_defect_gain (by omega : 1 ≤ d) hn hdegree)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `list_stream_summability` -/

section

/-! # All finite collections of genuine orientation streams are summable

For coefficient n, every nonzero list product has every stream length
at most n. The actual finite alphabet therefore gives a finite support.
No numerical absolute-value bound on fixed dirty stream lengths is used.
-/

open scoped BigOperators Classical PowerSeries.WithPiTopology
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem orientationPi_bounded_finite {I : Type*} [Finite I] (n : ℕ) :
    {u : I→ List (Equiv.Perm (Fin 2)) | ∀i,(u i).length ≤ n}.Finite:=by
  let : Finite {l : List (Equiv.Perm (Fin 2)) // l.length ≤ n}:=
    (List.finite_length_le (Equiv.Perm (Fin 2)) n).to_subtype
  let enc : {u : I→ List (Equiv.Perm (Fin 2)) // ∀i,(u i).length ≤ n}→
      (I→{l : List (Equiv.Perm (Fin 2)) // l.length ≤ n}):=fun u i=>⟨u.val i,u.property i⟩
  have he : Function.Injective enc:=by
    intro u v h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  let : Finite {u : I→ List (Equiv.Perm (Fin 2)) // ∀i,(u i).length ≤ n}:=
    Finite.of_injective enc he
  exact Set.finite_coe_iff.mp (Finite.of_injective enc he)

theorem gramOrientationPiLists_summable {I : Type*} [Fintype I]
    (F : I→ PowerSeries ℝ) (hF : ∀i,PowerSeries.constantCoeff (F i)=0) :
    Summable (fun u : I→ List (Equiv.Perm (Fin 2))=>∏i,(F i)^(u i).length):=by
  apply (PowerSeries.WithPiTopology.summable_iff_summable_coeff ℝ).mpr
  intro n
  apply summable_of_hasFiniteSupport
  apply (orientationPi_bounded_finite (I:=I) n).subset
  intro u hu i
  by_contra h
  have hn : n < (u i).length:=Nat.lt_of_not_ge h
  have hp : (∏j,(F j)^(u j).length)=
      (F i)^(u i).length*∏j∈Finset.univ.erase i,(F j)^(u j).length:=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have ho : ((u i).length : ℕ∞) ≤ (∏j,(F j)^(u j).length).order:=by
    rw [hp]
    calc
      _ ≤ ((F i)^(u i).length).order:=
        PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ (hF i)
      _ ≤ ((F i)^(u i).length).order+
          (∏j∈Finset.univ.erase i,(F j)^(u j).length).order:=
        le_add_of_nonneg_right zero_le
      _ ≤ _:=PowerSeries.le_order_mul _ _
  have hz : PowerSeries.coeff n (∏j,(F j)^(u j).length)=0:=
    PowerSeries.coeff_of_lt_order n
      ((show (n : ℕ∞) < (u i).length from by exact_mod_cast hn).trans_le ho)
  exact hu hz

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `list_stream_product` -/

section

/-! # Full signed products of independent original orientation lists

Every list is genuinely independent. Coefficientwise finite support
justifies multiplying all list sums; the conclusion is the actual
finite product of complete clean/dirty resolvents.
-/

open scoped BigOperators Classical PowerSeries.WithPiTopology
namespace EllipsoidFitting.Graph.CompressedLiftGram

private def orientationPiSuccEquiv (n : ℕ) :
    (Fin (n+1)→ List (Equiv.Perm (Fin 2))) ≃
      List (Equiv.Perm (Fin 2)) × (Fin n→ List (Equiv.Perm (Fin 2))) where
  toFun u:=(u 0,fun i=>u i.succ)
  invFun u:=Fin.cons u.1 u.2
  left_inv u:=by funext i;exact Fin.cases rfl (fun _=>rfl) i
  right_inv u:=by cases u;rfl

private theorem orientationPiSucc_summable_reindex (n : ℕ)
    (f : (Fin (n+1)→ List (Equiv.Perm (Fin 2)))→ PowerSeries ℝ) (hs : Summable f) :
    Summable (fun u : List (Equiv.Perm (Fin 2)) × (Fin n→ List (Equiv.Perm (Fin 2)))=>
      f ((orientationPiSuccEquiv n).symm u)):=
  (orientationPiSuccEquiv n).symm.summable_iff.mpr hs

private theorem orientationPiSucc_hasSum_reindex (n : ℕ)
    (f : (Fin (n+1)→ List (Equiv.Perm (Fin 2)))→ PowerSeries ℝ) (a : PowerSeries ℝ)
    (hs : HasSum (fun u : List (Equiv.Perm (Fin 2)) × (Fin n→ List (Equiv.Perm (Fin 2)))=>
      f ((orientationPiSuccEquiv n).symm u)) a) : HasSum f a:=
  (orientationPiSuccEquiv n).symm.hasSum_iff.mp hs

theorem gramOrientationFinLists_hasSum (n : ℕ) (w : Fin n→ℝ)
    (T : Fin n→ PowerSeries ℝ) (hT : ∀i,PowerSeries.constantCoeff (T i)=0) :
    HasSum (fun u : Fin n→ List (Equiv.Perm (Fin 2))=>
      ∏i,(PowerSeries.C (w i/2)*T i)^(u i).length)
      (∏i,(1-PowerSeries.C (w i)*T i)⁻¹):=by
  induction n with
  | zero=>
    let : Fintype (Fin 0→ List (Equiv.Perm (Fin 2))):=Fintype.ofFinite _
    simpa only [Fin.prod_univ_zero,Finset.sum_const,Finset.card_univ,
      Fintype.card_unique,one_nsmul] using
      (hasSum_fintype (fun _u : Fin 0→ List (Equiv.Perm (Fin 2))=>(1 : PowerSeries ℝ)))
  | succ n ih=>
    let F : Fin (n+1)→ PowerSeries ℝ:=fun i=>PowerSeries.C (w i/2)*T i
    have hF : ∀i,PowerSeries.constantCoeff (F i)=0:=by
      intro i
      dsimp only [F]
      rw [map_mul,hT i,mul_zero]
    have hs:=gramOrientationPiLists_summable F hF
    have he : (fun u : List (Equiv.Perm (Fin 2)) × (Fin n→ List (Equiv.Perm (Fin 2)))=>
        ∏i,(F i)^((orientationPiSuccEquiv n).symm u i).length)=
        (fun u=>F 0^u.1.length*∏i,(F i.succ)^(u.2 i).length):=by
      funext u
      rw [Fin.prod_univ_succ]
      rfl
    have hpair : Summable (fun u : List (Equiv.Perm (Fin 2)) ×
        (Fin n→ List (Equiv.Perm (Fin 2)))=>F 0^u.1.length*∏i,(F i.succ)^(u.2 i).length):=by
      have hc:=orientationPiSucc_summable_reindex n
        (fun u : Fin (n+1)→ List (Equiv.Perm (Fin 2))=>∏i,(F i)^(u i).length) hs
      exact he ▸ hc
    have hhead:=gramOrientationLists_hasSum (w 0) (T 0) (hT 0)
    have htail:=ih (fun i=>w i.succ) (fun i=>T i.succ) (fun i=>hT i.succ)
    have hh:=hhead.mul htail hpair
    have hfull : HasSum (fun u : List (Equiv.Perm (Fin 2)) ×
        (Fin n→ List (Equiv.Perm (Fin 2)))=>
        ∏i,(F i)^((orientationPiSuccEquiv n).symm u i).length)
        ((1-PowerSeries.C (w 0)*T 0)⁻¹*
          ∏i : Fin n,(1-PowerSeries.C (w i.succ)*T i.succ)⁻¹):=by
      exact he.symm ▸ hh
    rw [Fin.prod_univ_succ]
    exact orientationPiSucc_hasSum_reindex n
      (fun u : Fin (n+1)→ List (Equiv.Perm (Fin 2))=>∏i,(F i)^(u i).length) _ hfull

end EllipsoidFitting.Graph.CompressedLiftGram

end
