import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import graph.coefficient_contraction
import Mathlib.Data.Fintype.Pi

/-!
# Ladder

This module collects the following parts, each in its own section:

- `ladder_geometric_moments`: Run-length moments with no auxiliary cutoff cost
- `ladder_length_profile_moments`: Joint independent run-length sums retain no auxiliary cap
- `ladder_map_faithfulness`: A rooted literal ladder map is determined by one bit per later pair
- `ladder_map_count`: The finite rooted ladder alphabet has mass at most gamma^N
-/

/-! ## `ladder_geometric_moments` -/

section

/-! # Run-length moments with no auxiliary cutoff cost

Polynomial powers are bounded by a factorial times a binomial coefficient.
The exact binomial geometric sum pays every run length, with no maximum
length or finite number of auxiliary levels in the bound. The true mixed
ledger must still establish which polynomial degree it needs.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RootedStemPayload

 theorem nat_succ_pow_le_factorial_choose (n a : ℕ) :
    ((n+1 : ℕ) : ℝ)^a≤(a.factorial : ℝ)*((n+a).choose a : ℝ):=by
  have h:=Nat.pow_succ_le_ascFactorial (n+1) a
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast h

 theorem geometric_nat_power_summable (a : ℕ) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ=>((n+1 : ℕ) : ℝ)^a*ρ^n):=by
  have hr:‖ρ‖ < 1:=by simpa only [Real.norm_eq_abs,abs_of_nonneg hρ] using hρ1
  have hs:=((hasSum_choose_mul_geometric_of_norm_lt_one a hr).mul_left (a.factorial : ℝ)).summable
  apply Summable.of_nonneg_of_le (fun n=>by positivity) _ hs
  intro n
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (nat_succ_pow_le_factorial_choose n a) (pow_nonneg hρ n)

 theorem geometric_nat_power_tsum_le_factorial (a : ℕ) {ρ : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ < 1) :
    (∑'n : ℕ,((n+1 : ℕ) : ℝ)^a*ρ^n)≤(a.factorial : ℝ)/(1-ρ)^(a+1):=by
  have hr:‖ρ‖ < 1:=by simpa only [Real.norm_eq_abs,abs_of_nonneg hρ] using hρ1
  have hs:=(hasSum_choose_mul_geometric_of_norm_lt_one a hr).mul_left (a.factorial : ℝ)
  calc
    _≤∑'n : ℕ,(a.factorial : ℝ)*(((n+a).choose a : ℝ)*ρ^n):=
      Summable.tsum_le_tsum (fun n=>by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (nat_succ_pow_le_factorial_choose n a) (pow_nonneg hρ n))
        (geometric_nat_power_summable a hρ hρ1) hs.summable
    _=(a.factorial : ℝ)/(1-ρ)^(a+1):=by rw [hs.tsum_eq];ring

 theorem geometric_nat_power_sum_le_factorial (a : ℕ) (S : Finset ℕ) {ρ : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ < 1) :
    (∑n∈S,((n+1 : ℕ) : ℝ)^a*ρ^n)≤(a.factorial : ℝ)/(1-ρ)^(a+1):=by
  exact (Summable.sum_le_tsum S (fun n _=>by positivity)
    (geometric_nat_power_summable a hρ hρ1)).trans
      (geometric_nat_power_tsum_le_factorial a hρ hρ1)

 theorem geometric_nat_power_tsum_le_quarter_window (a : ℕ) {ρ : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑'n : ℕ,((n+1 : ℕ) : ℝ)^a*ρ^n)≤(a.factorial : ℝ)*4^(a+1):=by
  have hp:0 < 1-ρ:=by linarith
  have hi:1/(1-ρ)≤4:=(div_le_iff₀ hp).mpr (by linarith)
  apply (geometric_nat_power_tsum_le_factorial a hρ (by linarith)).trans
  calc
    _=(a.factorial : ℝ)*(1/(1-ρ))^(a+1):=by rw [div_pow,one_pow];ring
    _≤_:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (by norm_num) hp.le) hi _) (Nat.cast_nonneg _)

 theorem geometric_nat_power_sum_le_quarter_window (a : ℕ) (S : Finset ℕ) {ρ : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑n∈S,((n+1 : ℕ) : ℝ)^a*ρ^n)≤(a.factorial : ℝ)*4^(a+1):=by
  exact (Summable.sum_le_tsum S (fun n _=>by positivity)
    (geometric_nat_power_summable a hρ (by linarith))).trans
      (geometric_nat_power_tsum_le_quarter_window a hρ hρ1)

 theorem geometric_nat_offset_power_sum_le (a c : ℕ) (hc : 1≤ c) (S : Finset ℕ) {ρ : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑n∈S,((n+c : ℕ) : ℝ)^a*ρ^n)≤(c : ℝ)^a*(a.factorial : ℝ)*4^(a+1):=by
  have hcR:(1 : ℝ)≤ c:=by exact_mod_cast hc
  calc
    _≤∑n∈S,((c : ℝ)*((n+1 : ℕ) : ℝ))^a*ρ^n:=by
      apply Finset.sum_le_sum
      intro n _
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ n)
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) _
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _=(c : ℝ)^a*∑n∈S,((n+1 : ℕ) : ℝ)^a*ρ^n:=by
      simp only [mul_pow,mul_assoc,Finset.mul_sum]
    _≤(c : ℝ)^a*((a.factorial : ℝ)*4^(a+1)):=
      mul_le_mul_of_nonneg_left (geometric_nat_power_sum_le_quarter_window a S hρ hρ1) (pow_nonneg (Nat.cast_nonneg _) _)
    _=_:=by ring

end EllipsoidFitting.Graph.RootedStemPayload

end

/-! ## `ladder_length_profile_moments` -/

section

/-! # Joint independent run-length sums retain no auxiliary cap

A whole profile of run lengths is summed as a product of its scalar
geometric moments. Only the true number of runs and their proved ledger
powers enter; each auxiliary length cap disappears from the estimate.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RootedStemPayload

 theorem geometric_length_profile_sum_le {I : Type*} [Fintype I]
    (N a : I → ℕ) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑r : ∀i,Fin (N i),∏i,((r i).val+1 : ℝ)^(a i)*ρ^(r i).val)≤
      ∏i,((a i).factorial : ℝ)*4^(a i+1):=by
  calc
    _=∏i,∑r : Fin (N i),((r.val : ℝ)+1)^(a i)*ρ^r.val:=by rw [Fintype.prod_sum]
    _≤_:=by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg (fun r _=>by positivity)
      · intro i _
        have h:=geometric_nat_power_sum_le_quarter_window (a i) (Finset.range (N i)) hρ hρ1
        simpa only [←Fin.sum_univ_eq_sum_range,Nat.cast_add,Nat.cast_one] using h

 theorem geometric_length_profile_total_sum_le {I : Type*} [Fintype I]
    (N a : I → ℕ) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑r : ∀i,Fin (N i),(∏i,((r i).val+1 : ℝ)^(a i))*ρ^(∑i,(r i).val))≤
      (∏i,((a i).factorial : ℝ))*4^(∑i,(a i+1)):=by
  have h:=geometric_length_profile_sum_le N a hρ hρ1
  simpa only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] using h

 theorem geometric_offset_length_profile_sum_le {I : Type*} [Fintype I]
    (N a c : I → ℕ) (hc : ∀i,1≤ c i) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑r : ∀i,Fin (N i),∏i,(((r i).val+c i : ℕ) : ℝ)^(a i)*ρ^(r i).val)≤
      ∏i,(c i : ℝ)^(a i)*((a i).factorial : ℝ)*4^(a i+1):=by
  calc
    _=∏i,∑r : Fin (N i),(((r.val+c i : ℕ) : ℝ))^(a i)*ρ^r.val:=by rw [Fintype.prod_sum]
    _≤_:=by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg (fun r _=>by positivity)
      · intro i _
        have h:=geometric_nat_offset_power_sum_le (a i) (c i) (hc i) (Finset.range (N i)) hρ hρ1
        simpa only [←Fin.sum_univ_eq_sum_range] using h

 theorem geometric_length_profile_mass_le {I : Type*} [Fintype I]
    (N : I → ℕ) {ρ : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤3/4) :
    (∑r : ∀i,Fin (N i),ρ^(∑i,(r i).val))≤4^(Fintype.card I):=by
  have h:=geometric_length_profile_total_sum_le N (fun _=>0) hρ hρ1
  simpa only [pow_zero,Finset.prod_const_one,one_mul,Nat.factorial_zero,Nat.cast_one,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,zero_add,Nat.cast_id] using h

end EllipsoidFitting.Graph.RootedStemPayload

end

/-! ## `ladder_map_faithfulness` -/

section

/-! # A rooted literal ladder map is determined by one bit per later pair

This is the finite combinatorial step after actual receiver extraction.
At least two rows are required: the neighboring row distinguishes the
incoming pair from the outgoing pair. A single four-port row instead has
six maps after one entering port is fixed and is deliberately excluded.
-/

namespace EllipsoidFitting.Graph.RootedStemPayload

def LadderIncidence (a c : ℕ) : Prop:=2*a≤ c ∧ c<2*a+4

private theorem ladder_level_forward (N : ℕ) (hN : 2≤ N) (R E : ℕ→ℕ)
    (hR : ∀a, a < N → R a=R 0+a)
    (hinc : ∀a c, a < N → c < 2*N+2 → (LadderIncidence (R a) (E c) ↔ LadderIncidence a c))
    (c : ℕ) (hc : c<2*N+2) : E c/2=R 0+c/2 := by
  by_cases h0 : c/2=0
  · have hpos : LadderIncidence 0 c:=by unfold LadderIncidence;omega
    have hneg : ¬LadderIncidence 1 c:=by unfold LadderIncidence;omega
    have htp:=(hinc 0 c (by omega) hc).mpr hpos
    have htn : ¬LadderIncidence (R 1) (E c):=fun h=>hneg ((hinc 1 c (by omega) hc).mp h)
    have hr:=hR 1 (by omega)
    unfold LadderIncidence at htp htn
    omega
  · by_cases hlast : c/2=N
    · have hpos : LadderIncidence (N-1) c:=by unfold LadderIncidence;omega
      have hneg : ¬LadderIncidence (N-2) c:=by unfold LadderIncidence;omega
      have htp:=(hinc (N-1) c (by omega) hc).mpr hpos
      have htn : ¬LadderIncidence (R (N-2)) (E c):=
        fun h=>hneg ((hinc (N-2) c (by omega) hc).mp h)
      have hr:=hR (N-1) (by omega)
      have hr':=hR (N-2) (by omega)
      unfold LadderIncidence at htp htn
      omega
    · have hj : 0< c/2 ∧ c/2< N:=by omega
      have hp : LadderIncidence (c/2-1) c:=by unfold LadderIncidence;omega
      have hp' : LadderIncidence (c/2) c:=by unfold LadderIncidence;omega
      have htp:=(hinc (c/2-1) c (by omega) hc).mpr hp
      have htp':=(hinc (c/2) c hj.2 hc).mpr hp'
      have hr:=hR (c/2-1) (by omega)
      have hr':=hR (c/2) hj.2
      unfold LadderIncidence at htp htp'
      omega

private theorem ladder_level_reverse (N : ℕ) (hN : 2≤ N) (R E : ℕ→ℕ)
    (hR : ∀a, a < N → R a+a=R 0)
    (hinc : ∀a c, a < N → c < 2*N+2 → (LadderIncidence (R a) (E c) ↔ LadderIncidence a c))
    (c : ℕ) (hc : c<2*N+2) : E c/2+c/2=R 0+1 := by
  by_cases h0 : c/2=0
  · have hpos : LadderIncidence 0 c:=by unfold LadderIncidence;omega
    have hneg : ¬LadderIncidence 1 c:=by unfold LadderIncidence;omega
    have htp:=(hinc 0 c (by omega) hc).mpr hpos
    have htn : ¬LadderIncidence (R 1) (E c):=fun h=>hneg ((hinc 1 c (by omega) hc).mp h)
    have hr:=hR 1 (by omega)
    unfold LadderIncidence at htp htn
    omega
  · by_cases hlast : c/2=N
    · have hpos : LadderIncidence (N-1) c:=by unfold LadderIncidence;omega
      have hneg : ¬LadderIncidence (N-2) c:=by unfold LadderIncidence;omega
      have htp:=(hinc (N-1) c (by omega) hc).mpr hpos
      have htn : ¬LadderIncidence (R (N-2)) (E c):=
        fun h=>hneg ((hinc (N-2) c (by omega) hc).mp h)
      have hr:=hR (N-1) (by omega)
      have hr':=hR (N-2) (by omega)
      unfold LadderIncidence at htp htn
      omega
    · have hj : 0< c/2 ∧ c/2< N:=by omega
      have hp : LadderIncidence (c/2-1) c:=by unfold LadderIncidence;omega
      have hp' : LadderIncidence (c/2) c:=by unfold LadderIncidence;omega
      have htp:=(hinc (c/2-1) c (by omega) hc).mpr hp
      have htp':=(hinc (c/2) c hj.2 hc).mpr hp'
      have hr:=hR (c/2-1) (by omega)
      have hr':=hR (c/2) hj.2
      unfold LadderIncidence at htp htp'
      omega

private theorem ladder_level_same_pair (N : ℕ) (hN : 2≤ N) (R E : ℕ→ℕ)
    (hR : (∀a, a < N → R a=R 0+a) ∨ (∀a, a < N → R a+a=R 0))
    (hinc : ∀a c, a < N → c < 2*N+2 → (LadderIncidence (R a) (E c) ↔ LadderIncidence a c))
    (c d : ℕ) (hc : c<2*N+2) (hd : d<2*N+2) (hcd : c/2=d/2) : E c/2=E d/2 := by
  rcases hR with hR|hR
  · have h:=ladder_level_forward N hN R E hR hinc c hc
    have h':=ladder_level_forward N hN R E hR hinc d hd
    omega
  · have h:=ladder_level_reverse N hN R E hR hinc c hc
    have h':=ladder_level_reverse N hN R E hR hinc d hd
    omega

/-- One entering row/column and one parity bit for each later source-circle
pair determine the full row and circle map of a genuine simple ladder. -/
theorem rooted_ladder_maps_same_bits (N : ℕ) (hN : 2≤ N) (R E R' E' : ℕ→ℕ)
    (hR : (∀a, a < N → R a=R 0+a) ∨ (∀a, a < N → R a+a=R 0))
    (hR' : (∀a, a < N → R' a=R' 0+a) ∨ (∀a, a < N → R' a+a=R' 0))
    (hinc : ∀a c, a < N → c < 2*N+2 → (LadderIncidence (R a) (E c) ↔ LadderIncidence a c))
    (hinc' : ∀a c, a < N → c < 2*N+2 → (LadderIncidence (R' a) (E' c) ↔ LadderIncidence a c))
    (hE : ∀c d, c < 2*N+2 → d < 2*N+2 → E c=E d → c=d)
    (hE' : ∀c d, c < 2*N+2 → d < 2*N+2 → E' c=E' d → c=d)
    (hrootR : R 0=R' 0) (hrootE : E 0=E' 0)
    (hbits : ∀j, 0 < j → j ≤ N → E (2*j)%2=E' (2*j)%2) :
    (∀a, a < N → R a=R' a) ∧ (∀c, c < 2*N+2 → E c=E' c) := by
  have hsame : (∀a, a < N → R a=R' a) ∧ (∀c, c < 2*N+2 → E c/2=E' c/2) := by
    rcases hR with hr|hr <;> rcases hR' with hr'|hr'
    · constructor
      · intro a ha
        rw [hr a ha,hr' a ha,hrootR]
      · intro c hc
        have h:=ladder_level_forward N hN R E hr hinc c hc
        have h':=ladder_level_forward N hN R' E' hr' hinc' c hc
        omega
    · have h:=ladder_level_forward N hN R E hr hinc 0 (by omega)
      have h':=ladder_level_reverse N hN R' E' hr' hinc' 0 (by omega)
      omega
    · have h:=ladder_level_reverse N hN R E hr hinc 0 (by omega)
      have h':=ladder_level_forward N hN R' E' hr' hinc' 0 (by omega)
      omega
    · constructor
      · intro a ha
        have h:=hr a ha
        have h':=hr' a ha
        omega
      · intro c hc
        have h:=ladder_level_reverse N hN R E hr hinc c hc
        have h':=ladder_level_reverse N hN R' E' hr' hinc' c hc
        omega
  refine ⟨hsame.1,?_⟩
  intro c hc
  let j:=c/2
  have hj : j≤ N:=by dsimp [j];omega
  have he : 2*j<2*N+2:=by omega
  have hpair : E (2*j)/2=E c/2:=
    ladder_level_same_pair N hN R E hR hinc (2*j) c he hc (by dsimp [j];omega)
  have hpair' : E' (2*j)/2=E' c/2:=
    ladder_level_same_pair N hN R' E' hR' hinc' (2*j) c he hc (by dsimp [j];omega)
  have hparity : E (2*j)%2=E' (2*j)%2 := by
    by_cases hj0 : j=0
    · simpa only [hj0,Nat.mul_zero] using congrArg (fun a : ℕ=>a%2) hrootE
    · exact hbits j (by omega) hj
  have hecross:=hsame.2 (2*j) he
  have heq : E (2*j)=E' (2*j):=by omega
  by_cases hc0 : c=2*j
  · rw [hc0]
    exact heq
  · have hne : E c≠E (2*j):=fun hh=>hc0 (hE c (2*j) hc he hh)
    have hne' : E' c≠E' (2*j):=fun hh=>hc0 (hE' c (2*j) hc he hh)
    omega

end EllipsoidFitting.Graph.RootedStemPayload

end

/-! ## `ladder_map_count` -/

section

/-! # The finite rooted ladder alphabet has mass at most gamma^N

The receiver depth and ladder length are arbitrary. Once the genuine
entering row and circle are fixed, one bit for each later circle pair
faithfully records the entire vertex map. The bound is independent of
receiver depth and of the auxiliary stem/Gram length.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.RootedStemPayload

/-- Index-preserving simple ladder maps with their literal entering port.
Monotonicity is the global orientation already derived for actual runs. -/
def RootedLadderMaps (N M : ℕ) (hN : 2≤ N) (a0 : Fin M) (c0 : Fin (2*M+2)):=
  {e : (Fin N↪Fin M)×(Fin (2*N+2)↪Fin (2*M+2)) //
    e.1 ⟨0,by omega⟩=a0 ∧ e.2 ⟨0,by omega⟩=c0 ∧
    (∀a c,LadderIncidence (e.1 a).val (e.2 c).val ↔ LadderIncidence a.val c.val) ∧
    ((∀a,(e.1 a).val=(e.1 ⟨0,by omega⟩).val+a.val) ∨
     (∀a,(e.1 a).val+a.val=(e.1 ⟨0,by omega⟩).val))}

noncomputable instance rootedLadderMapsFintype (N M : ℕ) (hN : 2≤ N)
    (a0 : Fin M) (c0 : Fin (2*M+2)) : Fintype (RootedLadderMaps N M hN a0 c0):=by
  classical
  unfold RootedLadderMaps
  infer_instance

/-- The first circle pair is fixed by the actual entering port, so only
pairs1,...,N contribute bits. -/
def rootedLadderMapBits {N M : ℕ} {hN : 2≤ N} {a0 : Fin M} {c0 : Fin (2*M+2)}
    (e : RootedLadderMaps N M hN a0 c0) : Fin N→ Fin 2:=
  fun j=>⟨(e.val.2 ⟨2*(j.val+1),by have hj:=j.isLt;omega⟩).val%2,Nat.mod_lt _ (by omega)⟩

private def ladderRowExtension {N M : ℕ} (R : Fin N↪Fin M) (a : ℕ) : ℕ:=
  if ha : a< N then (R ⟨a,ha⟩).val else 0

private def ladderCircleExtension {N M : ℕ} (E : Fin (2*N+2)↪Fin (2*M+2)) (c : ℕ) : ℕ:=
  if hc : c<2*N+2 then (E ⟨c,hc⟩).val else 0

private theorem ladderRowExtension_eval {N M : ℕ} (R : Fin N↪Fin M) (a : ℕ) (ha : a< N) :
    ladderRowExtension R a=(R ⟨a,ha⟩).val:=by simp only [ladderRowExtension,dite_eq_left ha]

private theorem ladderCircleExtension_eval {N M : ℕ} (E : Fin (2*N+2)↪Fin (2*M+2))
    (c : ℕ) (hc : c<2*N+2) : ladderCircleExtension E c=(E ⟨c,hc⟩).val:=by
  simp only [ladderCircleExtension,dite_eq_left hc]

private theorem ladderRowExtension_orientation {N M : ℕ} {hN : 2≤ N}
    {a0 : Fin M} {c0 : Fin (2*M+2)} (e : RootedLadderMaps N M hN a0 c0) :
    (∀a, a < N → ladderRowExtension e.val.1 a=ladderRowExtension e.val.1 0+a) ∨
    (∀a, a < N → ladderRowExtension e.val.1 a+a=ladderRowExtension e.val.1 0) := by
  rcases e.property.2.2.2 with h|h
  · left
    intro a ha
    simpa only [ladderRowExtension_eval e.val.1 a ha,ladderRowExtension_eval e.val.1 0 (by omega)] using h ⟨a,ha⟩
  · right
    intro a ha
    simpa only [ladderRowExtension_eval e.val.1 a ha,ladderRowExtension_eval e.val.1 0 (by omega)] using h ⟨a,ha⟩

private theorem ladderExtension_incidence {N M : ℕ} {hN : 2≤ N}
    {a0 : Fin M} {c0 : Fin (2*M+2)} (e : RootedLadderMaps N M hN a0 c0) :
    ∀a c, a < N → c < 2*N+2 →
      (LadderIncidence (ladderRowExtension e.val.1 a) (ladderCircleExtension e.val.2 c) ↔ LadderIncidence a c) := by
  intro a c ha hc
  simpa only [ladderRowExtension_eval _ a ha,ladderCircleExtension_eval _ c hc] using
    e.property.2.2.1 ⟨a,ha⟩ ⟨c,hc⟩

private theorem ladderCircleExtension_injective {N M : ℕ} (E : Fin (2*N+2)↪Fin (2*M+2)) :
    ∀c d, c < 2*N+2 → d < 2*N+2 → ladderCircleExtension E c=ladderCircleExtension E d → c=d := by
  intro c d hc hd he
  rw [ladderCircleExtension_eval E c hc,ladderCircleExtension_eval E d hd] at he
  exact congrArg Fin.val (E.injective (Fin.ext he))

/-- No row or physical-circle map is lost by the N-bit record. -/
theorem rootedLadderMapBits_injective (N M : ℕ) (hN : 2≤ N) (a0 : Fin M) (c0 : Fin (2*M+2)) :
    Function.Injective (@rootedLadderMapBits N M hN a0 c0) := by
  intro e f he
  have hrootR : ladderRowExtension e.val.1 0=ladderRowExtension f.val.1 0 := by
    rw [ladderRowExtension_eval _ 0 (by omega),ladderRowExtension_eval _ 0 (by omega)]
    exact congrArg Fin.val (e.property.1.trans f.property.1.symm)
  have hrootE : ladderCircleExtension e.val.2 0=ladderCircleExtension f.val.2 0 := by
    rw [ladderCircleExtension_eval _ 0 (by omega),ladderCircleExtension_eval _ 0 (by omega)]
    exact congrArg Fin.val (e.property.2.1.trans f.property.2.1.symm)
  have hbits : ∀j, 0 < j → j ≤ N →
      ladderCircleExtension e.val.2 (2*j)%2=ladderCircleExtension f.val.2 (2*j)%2 := by
    intro j hj hjN
    let a : Fin N:=⟨j-1,by omega⟩
    have ha : a.val+1=j:=by dsimp [a];omega
    have hh:=congrArg Fin.val (congrFun he a)
    change (e.val.2 ⟨2*(a.val+1),by have h:=a.isLt;omega⟩).val%2=
      (f.val.2 ⟨2*(a.val+1),by have h:=a.isLt;omega⟩).val%2 at hh
    rw [ladderCircleExtension_eval _ (2*j) (by omega),ladderCircleExtension_eval _ (2*j) (by omega)]
    simpa only [ha] using hh
  have h:=rooted_ladder_maps_same_bits N hN (ladderRowExtension e.val.1) (ladderCircleExtension e.val.2)
    (ladderRowExtension f.val.1) (ladderCircleExtension f.val.2)
    (ladderRowExtension_orientation e) (ladderRowExtension_orientation f)
    (ladderExtension_incidence e) (ladderExtension_incidence f)
    (ladderCircleExtension_injective e.val.2) (ladderCircleExtension_injective f.val.2) hrootR hrootE hbits
  apply Subtype.ext
  apply Prod.ext
  · apply Function.Embedding.ext
    intro a
    apply Fin.ext
    simpa only [ladderRowExtension_eval _ a.val a.isLt,ladderRowExtension_eval _ a.val a.isLt] using h.1 a.val a.isLt
  · apply Function.Embedding.ext
    intro c
    apply Fin.ext
    simpa only [ladderCircleExtension_eval _ c.val c.isLt,ladderCircleExtension_eval _ c.val c.isLt] using h.2 c.val c.isLt

/-- The receiver ladder length contributes no exponential factor. -/
theorem rootedLadderMaps_card_le (N M : ℕ) (hN : 2≤ N) (a0 : Fin M) (c0 : Fin (2*M+2)) :
    Nat.card (RootedLadderMaps N M hN a0 c0)≤2^N := by
  have h:=Fintype.card_le_of_injective (@rootedLadderMapBits N M hN a0 c0)
    (rootedLadderMapBits_injective N M hN a0 c0)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] using h

noncomputable def rootedLadderMapMass (γ : ℝ) (N M : ℕ) (hN : 2≤ N)
    (a0 : Fin M) (c0 : Fin (2*M+2)) : ℝ:=
  (Nat.card (RootedLadderMaps N M hN a0 c0) : ℝ)*(γ/2)^N

/-- The entire rooted vertex-map alphabet has the sharp aspect mass. -/
theorem rootedLadderMapMass_le {γ : ℝ} (hγ : 0≤γ) (N M : ℕ) (hN : 2≤ N)
    (a0 : Fin M) (c0 : Fin (2*M+2)) : rootedLadderMapMass γ N M hN a0 c0≤γ^N := by
  unfold rootedLadderMapMass
  calc
    _≤((2^N : ℕ) : ℝ)*(γ/2)^N:=
      mul_le_mul_of_nonneg_right (by exact_mod_cast rootedLadderMaps_card_le N M hN a0 c0)
        (pow_nonneg (div_nonneg hγ (by norm_num)) N)
    _=γ^N:=by
      rw [Nat.cast_pow,Nat.cast_ofNat,←mul_pow]
      congr 1
      ring

end EllipsoidFitting.Graph.RootedStemPayload

end
