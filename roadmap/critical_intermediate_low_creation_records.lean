import roadmap.critical_intermediate_pinned_inventory
import roadmap.critical_intermediate_created_profiles
import roadmap.critical_intermediate_fresh_record_price

/-! The low-deficit fresh four-copy terms are covered by the records with
at most 6z+18 source incidences. At volume d^(1/22) the largest term comes
from deficit two, with fifteen powers of the volume against one power of d. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.SourcePins
open HorizontalSpaceSupport HorizontalPins InitialWrapHermite Quantitative
  OriginalEstimatesProof ProperRecursion HorizontalMPEvolution VerticalTailVariance
open private recordPrice sum_record_prices from graph.polynomial.vertical.created_fourth
open private rawDeficit from roadmap.critical_intermediate_created_profiles

private theorem absorb_low_stratum {d N z A : ℕ} {s C : ℝ}
    (hd : 1 ≤ d) (hz : 2≤ z) (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ)) (hC : 0≤ C)
    (hs : s*(d:ℝ)^z ≤ C*d) :
    (4*(N:ℝ)^(3*z+A))*s ≤ (4*C)*(d:ℝ)^(((A:ℝ)-16)/22) := by
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := zero_lt_one.trans_le hd1
  have hpow : (N:ℝ)^(3*z+A) ≤ (d:ℝ)^((1/22:ℝ)*(3*z+A:ℕ)) := by
    simpa only [Real.rpow_mul_natCast hd0.le] using pow_le_pow_left₀ (Nat.cast_nonneg _) hvol (3*z+A)
  have hs' : s ≤ C*d/(d:ℝ)^z := (le_div_iff₀ (pow_pos hd0 _)).mpr hs
  calc
    _ ≤ (4*(d:ℝ)^((1/22:ℝ)*(3*z+A:ℕ)))*(C*d/(d:ℝ)^z) :=
      mul_le_mul_of_nonneg_left hs' (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity))
    _ = (4*C)*(d:ℝ)^((1/22:ℝ)*(3*z+A:ℕ)+1-z) := by
      rw [Real.rpow_sub hd0,Real.rpow_add hd0,Real.rpow_one,Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1
      (by push_cast; linarith only [show (2:ℝ)≤ z by exact_mod_cast hz])) (by positivity)

/-- Sum a bounded-deficit record inventory at any nonnegative physical
profile price; the geometric volume in `Covers` only controls admissibility. -/
theorem low_sector_of_stratum_prices {d m j N A : ℕ} {f : DerivationTree →₀ ℝ}
    (hj : 0< j) (k : Fin 4 → Fin 5) (Y : ℕ → ℝ) (hY : ∀ z, 0 ≤ Y z) (U : ℝ)
    (hstratum : ∀z,2≤ z → z≤4 → Y z*initialProfileStratum d m 256 z ≤ U)
    (covering : ∀x : Raw f j d m, rawTerm k x≠0 →
      ∃P : Record (rawDeficit x) d m, P.Covers N k hj x ∧
        P.R+(∑u,Fintype.card (Col P.M u)) ≤ 6*rawDeficit x+2*A)
    (hrec : ∀z,2≤ z → z≤4 → ∀P : Record z d m,
      P.R+(∑u,Fintype.card (Col P.M u)) ≤ 6*z+2*A →
      (∑ x : Raw f j d m,if P.Covers N k hj x then rawTerm k x else 0) ≤ (Y z)*recordPrice P 256) :
    (∑ x : Raw f j d m, if 2≤ rawDeficit x ∧ rawDeficit x<5 then rawTerm k x else 0) ≤ 3*U := by
  classical
  let Z := Finset.Icc 2 4
  let I := Σ z : Z,Record z.val d m
  let M := fun (i : I) => i.2.R+(∑u,Fintype.card (Col i.2.M u)) ≤ 6*i.1.val+2*A
  have hIcc {z : ℕ} (hz : z ∈ Z) : 2≤ z ∧ z≤4 := Finset.mem_Icc.mp hz
  have hcard : Z.card=3 := by decide
  let cover := fun (i : I) (x : Raw f j d m) => M i ∧ i.2.Covers N k hj x
  let live := fun x : Raw f j d m => (2≤ rawDeficit x ∧ rawDeficit x<5) ∧ rawTerm k x≠0
  have hc (x) (hx : live x) : ∃i : I,cover i x := by
    obtain ⟨P,hP,hinc⟩ := covering x hx.2
    have hz' : rawDeficit x∈Z := Finset.mem_Icc.mpr ⟨hx.1.1,by have := hx.1.2;omega⟩
    exact ⟨⟨⟨_,hz'⟩,P⟩,hinc,hP⟩
  have hcover := sum_le_cover live cover (rawTerm k) (rawTerm_nonneg k) hc
  calc
    _ = ∑x : Raw f j d m, if live x then rawTerm k x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hh : rawTerm k x=0 <;> simp [hh,live]
    _ ≤ ∑i : I,∑x : Raw f j d m, if cover i x then rawTerm k x else 0 := by
      convert hcover using 1
      · exact Finset.sum_congr rfl (fun x _ => by by_cases hl : live x <;> simp only [hl,ite_true,ite_false])
      · exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => by
          by_cases hh : cover i x <;> simp only [hh,ite_true,ite_false]))
    _ ≤ ∑i : I,(Y i.1.val)*recordPrice i.2 256 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hg : M i
      · simp only [cover,hg,true_and]
        exact hrec _ (hIcc i.1.property).1 (hIcc i.1.property).2 i.2 hg
      · simp only [cover,hg,false_and,ite_false,Finset.sum_const_zero]
        apply mul_nonneg (hY i.1.val)
        unfold recordPrice
        split <;> first | exact le_rfl | dsimp only [Record.factor]; positivity
    _ = ∑z∈Z,(Y z)*initialProfileStratum d m 256 z := by
      rw [Fintype.sum_sigma]
      rw [←Finset.sum_coe_sort Z (fun z : ℕ => (Y z)*initialProfileStratum d m 256 z)]
      apply Finset.sum_congr rfl
      intro z _
      change (∑P : Record z.val d m, (Y z.val)*recordPrice P 256)=_
      rw [←Finset.mul_sum,sum_record_prices]
    _ ≤ ∑_z∈Z,U := Finset.sum_le_sum fun z hz => hstratum z (hIcc hz).1 (hIcc hz).2
    _ = _ := by rw [Finset.sum_const,hcard,nsmul_eq_mul];norm_num

theorem low_sector_of_record_prices {d m j N A : ℕ} {C : ℝ} {f : DerivationTree →₀ ℝ}
    (hd : 1≤ d) (hj : 0< j) (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ)) (hC : 0≤ C)
    (k : Fin 4 → Fin 5) (hprice : ∀z,2≤ z → z≤4 → initialProfileStratum d m 256 z*(d:ℝ)^z ≤ C*d)
    (covering : ∀x : Raw f j d m, rawTerm k x≠0 →
      ∃P : Record (rawDeficit x) d m, P.Covers N k hj x ∧
        P.R+(∑u,Fintype.card (Col P.M u)) ≤ 6*rawDeficit x+2*A)
    (hrec : ∀z,2≤ z → z≤4 → ∀ P : Record z d m,
      P.R+(∑u,Fintype.card (Col P.M u)) ≤ 6*z+2*A →
      (∑ x : Raw f j d m,if P.Covers N k hj x then rawTerm k x else 0) ≤ (4*(N:ℝ)^(3*z+A))*recordPrice P 256) :
    (∑ x : Raw f j d m, if 2 ≤ rawDeficit x ∧ rawDeficit x < 5 then rawTerm k x else 0) ≤
        (12*C)*(d:ℝ)^(((A:ℝ)-16)/22) := by
  apply (low_sector_of_stratum_prices hj k (fun z => 4*(N:ℝ)^(3*z+A)) (fun _ => by positivity)
    ((4*C)*(d:ℝ)^(((A:ℝ)-16)/22)) (fun z hz hu => absorb_low_stratum hd hz hvol hC (hprice z hz hu))
    covering hrec).trans_eq
  ring

theorem lowFreshRaw_of_record_prices {d m j N S : ℕ} {C : ℝ} {f : DerivationTree →₀ ℝ}
    (hd : 1≤ d) (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost≤ S)
    (hj : 0< j) (hN : 2*(j*S)+1≤ N) (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ)) (hC : 0 ≤ C)
    (hprice : ∀z,2≤ z → z≤4 → initialProfileStratum d m 256 z*(d:ℝ)^z ≤ C*d)
    (hrec : ∀z,2≤ z → z≤4 → ∀ P : Record z d m,
      P.R+(∑u,Fintype.card (Col P.M u)) ≤ 6*z+18 → ∀ k : Fin 4 → Fin 5,
      (∑ x : Raw f j d m,if P.Covers N k hj x then rawTerm k x else 0) ≤
        (4*(N:ℝ)^(3*z+9))*recordPrice P 256) :
    lowFreshRaw f j d m ≤ ((5:ℝ)^4*(12*C))*(d:ℝ)^(-(7/22:ℝ)) := by
  classical
  have hsector (k : Fin 4 → Fin 5) (hk : ∀b,k b≠0) :
      (∑ x : Raw f j d m, if 2 ≤ rawDeficit x ∧ rawDeficit x < 5 then rawTerm k x else 0) ≤
        (12*C)*(d:ℝ)^(-(7/22:ℝ)) := by
    have hh := low_sector_of_record_prices (A:=9) hd hj hvol hC k hprice (fun x hx => by
      obtain ⟨_,P,hP,_,hinc⟩ := fresh_record_with_incidence hj hf hs hN k hk x hx
      exact ⟨P,hP,hinc⟩) (fun z hz hu P hp => hrec z hz hu P hp k)
    convert hh using 1; norm_num
  unfold lowFreshRaw
  calc
    _ ≤ ∑ _k : Fin 4 → Fin 5, (12*C)*(d:ℝ)^(-(7/22:ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      split <;> first | exact hsector k ‹_› | positivity
    _ = _ := by norm_num [mul_assoc]

/-- On both calibrated dimensions, all three remaining fresh strata fit
the fourth-moment radius d^(-7/22), uniformly over arity and stem input. -/
theorem lowFreshRaw_le_low_volume {d m j N S : ℕ} {γ : ℝ} {f : DerivationTree →₀ ℝ}
    (hd : 512 ≤ d) (hm : 512 ≤ m) (hlo : d^2 ≤ 8*m) (hhi : m ≤ d^2)
    (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost≤ S) (hv : orderedMass γ f≤1)
    (hj : 0< j) (hN : 2*(j*S)+1≤ N) (hvol : (N:ℝ)≤(d:ℝ)^(1/22:ℝ)) :
    lowFreshRaw f j d m ≤ ((5:ℝ)^4*(12*lowProfileConstant))*(d:ℝ)^(-(7/22:ℝ)) := by
  apply lowFreshRaw_of_record_prices (by omega) hf hs hj hN hvol (by dsimp [lowProfileConstant]; positivity)
    (fun _ hz hu => low_stratum_scaled_le hz hu hd hm hlo hhi)
  intro z _ hu P hp k
  exact fixed_fresh_record_sum_at_low_volume (by omega) hγ hcal hf hs hv hj hN k hu P hp

end EllipsoidFitting.Graph.InitialRootedWick.SourcePins
