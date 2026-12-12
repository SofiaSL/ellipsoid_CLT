import graph.vertical.offdiag.actual_witness
import graph.offdiag.gram.actual.mp_window
import graph.offdiag.schur.original.source_common_event

/-!
# Witness

This module collects the following parts, each in its own section:

- `witness_eventual`: The actual first vertical long-cap estimate
- `witness_h2_gate`
-/

/-! ## `witness_eventual` -/

section

/-! # The actual first vertical long-cap estimate

The concrete witness uses the actual enlarged raw cutoff minus its two
padding levels. Its diagonal term is retained jointly with corrPrimal;
only the genuine offdiagonal MP window and one sample-energy tail fail.
-/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse VerticalInverse OriginalEstimatesProof

 theorem eventually_offdiagActualVerticalWitness_failure_le (κ : ℝ) (hκ : 640≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ R : ℝ)
      (H : (Fin m → Fin d → ℝ) → Mat d),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4≤γ → γ≤3/4 → 0≤ R →
      gaussianSample d m {v | QFBound (H v) R ∧ ¬QFBound
        (offdiagActualVerticalWitness v γ (mpLongInverseCap κ d N-2) (H v)+corrPrimal v γ (H v))
        (4000000*(1+R)/(d : ℝ)^2)}≤ ENNReal.ofReal (3/(8*(d : ℝ)^2)):=by
  have hlog:∀ᶠ d : ℕ in atTop,(1 : ℝ)≤ Real.log (d : ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_mp_inverse_tail_at_long_cap κ hκ,
    eventually_offdiagGram_window_failure_le,eventually_ge_atTop (1 : ℕ),hlog]
    with d hcap hwindow hd hlog m N γ R H hcal hγ0 hγ1 hR
  have hdpos:0 < d:=by omega
  have hdR:(1 : ℝ)≤ d:=by exact_mod_cast hd
  have hd0:(d : ℝ)≠0:=by exact_mod_cast hdpos.ne'
  let T:=mpLongInverseCap κ d N
  let L:=T-2
  let η:ℝ:=2/(d : ℝ)^10
  have hT:2≤ T:=by
    have hc:κ*Real.log (d : ℝ)≤(Nat.ceil (κ*Real.log (d : ℝ)) : ℝ):=Nat.le_ceil _
    have hlarge:(2 : ℝ)≤(Nat.ceil (κ*Real.log (d : ℝ)) : ℝ):=by nlinarith
    have hn:2≤ Nat.ceil (κ*Real.log (d : ℝ)):=by exact_mod_cast hlarge
    dsimp only [T,mpLongInverseCap]
    omega
  have hη:0≤η:=by positivity
  have htail:200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L≤η:=by
    have hb:=hcap N
    rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d)] at hb
    have hb':200*((T+2 : ℕ) : ℝ)*(15/16 : ℝ)^T≤1/(d : ℝ)^10:=by
      simpa only [T,mpLongInverseCap,one_div,Real.rpow_ofNat] using hb
    exact (mpInverseTail_sub_two_le T hT).trans
      (by simpa only [η,mul_one_div] using mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ)≤2))
  have hm:(m : ℝ)≤(d : ℝ)^2/2:=by
    have hd2:0 < (d : ℝ)^2:=sq_pos_of_ne_zero hd0
    have hh:2*((m : ℝ)/(d : ℝ)^2)≤1:=by linarith
    have hh':(m : ℝ)/(d : ℝ)^2≤1/2:=by linarith
    exact (div_le_iff₀ hd2).mp hh' |>.trans_eq (by ring)
  have hpoint (v : Fin m → Fin d → ℝ) (hH : QFBound (H v) R)
      (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)))
      (he : sampleSquaredNormSum v≤4*(d : ℝ)^4) :
      QFBound (offdiagActualVerticalWitness v γ L (H v)+corrPrimal v γ (H v))
        (4000000*(1+R)/(d : ℝ)^2):=by
    apply (offdiagActualVerticalWitness_qfBound v hγ0 hγ1 hH hR hη hG L htail).mono
    have hs:=pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) he 2
    have hp:(1 : ℝ)≤(d : ℝ)^8:=one_le_pow₀ hdR
    calc
      _≤η*R*(256+102408*(4*(d : ℝ)^4)^2):=
        mul_le_mul_of_nonneg_left (by nlinarith only [hs]) (mul_nonneg hη hR)
      _≤3277568*R/(d : ℝ)^2:=by
        dsimp only [η]
        field_simp [hd0]
        nlinarith
      _≤_:=div_le_div_of_nonneg_right (by nlinarith only [hR]) (sq_nonneg _)
  have hsub:{v | QFBound (H v) R ∧ ¬QFBound
      (offdiagActualVerticalWitness v γ (mpLongInverseCap κ d N-2) (H v)+corrPrimal v γ (H v))
      (4000000*(1+R)/(d : ℝ)^2)}⊆
      {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))} ∪
        {v | 4*(d : ℝ)^4 < sampleSquaredNormSum v}:=by
    intro v hv
    by_cases hG:QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))
    · by_cases he:4*(d : ℝ)^4 < sampleSquaredNormSum v
      · exact Or.inr he
      · exact False.elim (hv.2 (hpoint v hv.1 hG (le_of_not_gt he)))
    · exact Or.inl hG
  calc
    _≤_:=measure_mono hsub
    _≤_:=measure_union_le _ _
    _≤ ENNReal.ofReal (1/(4*(d : ℝ)^2))+ENNReal.ofReal (1/(8*(d : ℝ)^2)):=
      add_le_add (hwindow m γ hcal hγ0 hγ1) (sampleSquaredNormSum_tail_four_dimension_four hdpos hm)
    _=ENNReal.ofReal (3/(8*(d : ℝ)^2)):=by
      rw [←ENNReal.ofReal_add (by positivity : (0 : ℝ)≤1/(4*(d : ℝ)^2))
        (by positivity : (0 : ℝ)≤1/(8*(d : ℝ)^2))]
      congr 1
      field_simp [hd0]
      <;> ring

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `witness_h2_gate` -/

section

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse VerticalInverse OriginalEstimatesProof GramRankOne
variable {d m : ℕ}

/-- The existing H2 gate supplies the whole sample energy, on the SAME
sample. Finite Cauchy is sufficient; no further probability is charged. -/
theorem sampleSquaredNormSum_le_two_dimension_sq_of_h2
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m → Fin d → ℝ)
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2) :
    sampleSquaredNormSum v  ≤  2*(d : ℝ)^2 := by
  have hn (i : Fin m) : sampleNormVector v i=v i ⬝ᵥ v i := by
    rw [sampleNormVector_eq_constraint_one]
    change v i ⬝ᵥ ((1 : Mat d)*ᵥv i)=v i ⬝ᵥ v i
    rw [Matrix.one_mulVec]
  have he : sampleSquaredNormSum v=∑i : Fin m,sampleNormVector v i := by
    unfold sampleSquaredNormSum
    exact Finset.sum_congr rfl (fun i _=>(hn i).symm)
  have hcs : (∑i : Fin m,sampleNormVector v i)^2  ≤ 
      (m : ℝ)*(sampleNormVector v ⬝ᵥ sampleNormVector v) := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin m)) (fun _=> (1 : ℝ)) (sampleNormVector v)
  have henergy:=sampleNormVector_energy_le_four_dimension_sq_of_h2 hd hm v hH2
  have hmR : (m : ℝ)  ≤  (d : ℝ)^2 := by exact_mod_cast hm
  have hn0 : 0  ≤  sampleNormVector v ⬝ᵥ sampleNormVector v := by
    simpa using dotProduct_star_self_nonneg (sampleNormVector v)
  have hs : (sampleSquaredNormSum v)^2  ≤  (2*(d : ℝ)^2)^2 := by
    rw [he]
    apply hcs.trans
    have hh:=mul_le_mul hmR henergy hn0 (sq_nonneg (d : ℝ))
    nlinarith only [hh]
  have ha : |sampleSquaredNormSum v|  ≤  2*(d : ℝ)^2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hs)
  exact (le_abs_self _).trans ha

theorem sampleSquaredNormSum_le_four_dimension_four_of_h2
    (hd : 2  ≤  d) (hm : m  ≤  d^2) (v : Fin m → Fin d → ℝ)
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2) :
    sampleSquaredNormSum v  ≤  4*(d : ℝ)^4 := by
  apply (sampleSquaredNormSum_le_two_dimension_sq_of_h2 hd hm v hH2).trans
  have hdR : (1 : ℝ)  ≤  d := by exact_mod_cast (by omega : 1  ≤  d)
  have hh : (1 : ℝ)  ≤  (d : ℝ)^2:=one_le_pow₀ hdR
  nlinarith only [hh,sq_nonneg ((d : ℝ)^2)]

/-- The first actual vertical-witness estimate holds deterministically
on the already-used MP/H2 gates and the input source-radius event. -/
theorem eventually_offdiagActualVerticalWitness_qfBound_on_h2
    (κ : ℝ) (hκ : 640  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ R : ℝ) (v : Fin m → Fin d → ℝ) (H : Mat d),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4  ≤  γ → γ  ≤  3/4 → 0  ≤  R →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖H2Covariance.h2Gram v‖  ≤  2 → QFBound H R →
      QFBound (offdiagActualVerticalWitness v γ (mpLongInverseCap κ d N-2) H+corrPrimal v γ H)
        (4000000*(1+R)/(d : ℝ)^2) := by
  have hlog : ∀ᶠ d : ℕ in atTop,1  ≤  Real.log (d : ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_mp_inverse_tail_at_long_cap κ hκ,
    eventually_ge_atTop (2 : ℕ),hlog] with d hcap hd hlog m N γ R v H hcal hγ0 hγ1 hR hG hH2 hH
  have hdpos : 0 < d:=by omega
  have hdR : (1 : ℝ)  ≤  d:=by exact_mod_cast (by omega : 1  ≤  d)
  have hd0 : (d : ℝ) ≠ 0:=by exact_mod_cast hdpos.ne'
  have hm : m  ≤  d^2 := by
    have hr : (m : ℝ)/(d : ℝ)^2  ≤  1 := by linarith only [hcal,hγ1]
    have hh:=(div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp hr
    have hmr : (m : ℝ)  ≤  (d : ℝ)^2:=by simpa only [one_mul] using hh
    exact_mod_cast hmr
  let T:=mpLongInverseCap κ d N
  let L:=T-2
  let η : ℝ:=2/(d : ℝ)^10
  have hT : 2  ≤  T := by
    have hc : κ*Real.log (d : ℝ)  ≤  (Nat.ceil (κ*Real.log (d : ℝ)) : ℝ):=Nat.le_ceil _
    have hlarge : (2 : ℝ)  ≤  (Nat.ceil (κ*Real.log (d : ℝ)) : ℝ):=by nlinarith
    have hn : 2  ≤  Nat.ceil (κ*Real.log (d : ℝ)):=by exact_mod_cast hlarge
    dsimp only [T,mpLongInverseCap]
    omega
  have hη : 0  ≤  η:=by positivity
  have htail : 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L  ≤  η := by
    have hb:=hcap N
    rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d)] at hb
    have hb' : 200*((T+2 : ℕ) : ℝ)*(15/16 : ℝ)^T  ≤  1/(d : ℝ)^10:=by
      simpa only [T,mpLongInverseCap,one_div,Real.rpow_ofNat] using hb
    exact (mpInverseTail_sub_two_le T hT).trans (by
      simpa only [η,mul_one_div] using mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ)  ≤  2))
  apply (offdiagActualVerticalWitness_qfBound v hγ0 hγ1 hH hR hη hG L htail).mono
  have he:=sampleSquaredNormSum_le_four_dimension_four_of_h2 hd hm v hH2
  have hs:=pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) he 2
  have hp : (1 : ℝ)  ≤  (d : ℝ)^8:=one_le_pow₀ hdR
  calc
    _  ≤  η*R*(256+102408*(4*(d : ℝ)^4)^2):=
      mul_le_mul_of_nonneg_left (by nlinarith only [hs]) (mul_nonneg hη hR)
    _  ≤  3277568*R/(d : ℝ)^2 := by
      dsimp only [η]
      field_simp [hd0]
      nlinarith
    _  ≤  _ := div_le_div_of_nonneg_right (by nlinarith only [hR]) (sq_nonneg _)

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
