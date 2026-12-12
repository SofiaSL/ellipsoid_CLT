import roadmap.critical_intermediate_low_creation_records
import proof.polynomial.vertical.initial_hilbert

/-! At volume d^(1/22) the trace and source incidences of a repeated or
fresh root allow thirty-seven powers of the volume at deficit two. The
high-deficit strata are summable on the same schedule. -/

open scoped BigOperators Classical Matrix.Norms.L2Operator
open MeasureTheory
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open HorizontalSpaceSupport HorizontalPins InitialWrapHermite Quantitative
  OriginalEstimatesProof ProperRecursion HorizontalMPEvolution VerticalTailVariance
open private rawDeficit from roadmap.critical_intermediate_created_profiles

/-- The full initial collision, including all Hermite sectors with a repeated
root, has this fourth-moment bound on an untruncated retained word. -/
theorem mixed_initial_raw_fourth {d m j N S : ℕ} {γ : ℝ} {f : DerivationTree →₀ ℝ}
    (hd : 512 ≤ d) (hm : 512 ≤ m) (hlo : d^2 ≤ 8*m) (hhi : m ≤ d^2)
    (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hv : orderedMass γ f≤1)
    (hj : 2≤ j) (hN : 2*(j*S)+1≤ N) (hNm : 2*N ≤ m) (hNd : 2*N ≤ d)
    (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ)) (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ)) :
    (∑k : Fin 4 → Fin 5,∑x : Raw f j d m,rawTerm k x) ≤ ((5:ℝ)^4*(12*lowProfileConstant+2))*(d:ℝ)^(15/22:ℝ) := by
  classical
  have hd1 : 1≤ d := by omega
  have hdR : 1≤(d:ℝ) := Nat.one_le_cast.mpr hd1
  have hj0 : 0< j := by omega
  have hsector (k : Fin 4 → Fin 5) : (∑x : Raw f j d m,rawTerm k x) ≤
      (12*lowProfileConstant+2)*(d:ℝ)^(15/22:ℝ) := by
    have hcover x := mixed_record_with_incidence hj hf hs hN k (d:=d) (m:=m) x
    have hlow := low_sector_of_record_prices (A:=31) hd1 hj0 hvol (C:=lowProfileConstant)
      (by dsimp [lowProfileConstant];positivity) k (fun _ hz hu => low_stratum_scaled_le hz hu hd hm hlo hhi)
      (fun x hx => by
        obtain ⟨_,P,hP,hinc⟩ := hcover x hx
        refine ⟨P,hP,?_⟩
        unfold rawDeficit
        omega)
      (fun z _ hu P hp => fixed_record_sum_at_incidence hd1 hγ hcal hf hs hv hj0 hN k hu P (by omega))
    norm_num only [Nat.cast_ofNat,show (((31:ℝ)-16)/22)=(15/22:ℝ) by norm_num] at hlow
    have hhigh := high_raw_sector_of_records hd1 hγ hcal hf hs hv hj0 hN hlo hhi hNm hNd hvol hlarge k
      (fun x hx => by obtain ⟨_,P,hP,_⟩ := hcover x hx;exact ⟨P,hP⟩)
    have he : (∑x : Raw f j d m,rawTerm k x) =
        (∑x : Raw f j d m, if 2≤ rawDeficit x ∧ rawDeficit x<5 then rawTerm k x else 0) +
        ∑x : Raw f j d m, if 5≤ rawDeficit x then rawTerm k x else 0 := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hzero : rawTerm k x=0
      · simp [hzero]
      have h2 : 2≤ rawDeficit x := (hcover x hzero).1
      by_cases h : rawDeficit x<5 <;> simp [h,h2,le_of_not_gt,not_le_of_gt]
    rw [he]
    exact (add_le_add hlow (hhigh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hdR (by norm_num : -(2/3:ℝ)≤15/22)) (by norm_num)))).trans_eq (by ring)
  exact (Finset.sum_le_sum (fun k _ => hsector k)).trans_eq (by norm_num [mul_assoc])

/-- The full initial collision, including all Hermite sectors with a repeated
root, has this fourth-moment bound on an untruncated retained word. -/
theorem mixed_initial_chain_trace_fourth {d m j N S : ℕ} {γ : ℝ} {f : DerivationTree →₀ ℝ}
    (hd : 512 ≤ d) (hm : 512 ≤ m) (hlo : d^2 ≤ 8*m) (hhi : m ≤ d^2)
    (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hv : orderedMass γ f≤1)
    (hj : 2≤ j) (hN : 2*(j*S)+1≤ N) (hNm : 2*N ≤ m) (hNd : 2*N ≤ d)
    (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ)) (hlarge : (2:ℝ)^10000 ≤ (d:ℝ)^(1/660:ℝ)) :
    (∫v : Fin m → Fin d → ℝ, (horizontalPositiveInitialCollision (properHorizontalChain f j) v^4).trace
      ∂gaussianSample d m) ≤ ((5:ℝ)^4*(12*lowProfileConstant+2))*(d:ℝ)^(15/22:ℝ) := by
  exact (integral_chain_trace_le_raw hf hj).trans (mixed_initial_raw_fourth hd hm hlo hhi hγ hcal hf hs hv hj hN hNm hNd hvol hlarge)

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins
