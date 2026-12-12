import graph.multi.walk.clean.marked_gap
import graph.multi.walk.clean.marked_skeleton_run_bound
import graph.mp.long_cap_label_room
import graph.unrestricted_wick_pairing_count

/-!
# Marked gap long cap base room

This module collects the following parts, each in its own section:

- `bounded_skeleton_terminal_hit_sum`: Complete actual terminal/hit regrouping of the bounded skeleton family. Both bounds and finiteness are derived from the literal original profile and zero-gap embedding; no independent terminal alphabe
- `marked_gap_long_cap_base_room`: The actual logarithmic inverse cutoff fits the finite-feature base reserve uniformly in every original source budget. The trace order and auxiliary cap are both retained; their product is paid by dime
-/

/-! ## `bounded_skeleton_terminal_hit_sum` -/

section

/-! Complete actual terminal/hit regrouping of the bounded skeleton
family. Both bounds and finiteness are derived from the literal original
profile and zero-gap embedding; no independent terminal alphabet or
cardinality assumption is supplied. Arbitrary signed sums are preserved. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState
open InitialWrapHermite
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {n : ℕ}

abbrev BoundedMarkedGapTerminal (r : F→ℕ) (α : F→ Attachment R I) (n M : ℕ) :=
  {T : MarkedGapTerminal r α n // ∀b,T.val.length b ≤ M}

omit [Fintype F] in
/-- Every hit contributes one letter at each actual endpoint, including
a returning endpoint. This bound uses the real profile summand. -/
theorem markedSkeletonHitProfile_le_profile_of_incident
    (s : MarkedGapSkeleton r α n) (i : Fin n) (b : I)
    (hb : s.1.val.source i=b ∨s.1.val.target i=b) :
    markedSkeletonHitProfile s i ≤ markedGapSkeletonProfile s b := by
  let c := fun j : Fin n=>
    (if s.1.val.source j=b then 1 else 0)+(if s.1.val.target j=b then 1 else 0)
  let L := fun j : Fin n=>MarkedWordGaps.orientationLetterCount (s.2 j)
  have hc : 1 ≤ c i := by
    rcases hb with hs|ht
    · simp only [c,hs,ite_true]
      omega
    · simp only [c,ht,ite_true]
      omega
  have hl : markedSkeletonHitProfile s i ≤ L i := by
    change (s.2 i).2.length ≤ MarkedWordGaps.orientationLetterCount (s.2 i)
    rw [MarkedWordGaps.orientationLetterCount_eq]
    omega
  have hm : L i ≤ c i*L i := by
    simpa only [one_mul] using Nat.mul_le_mul_right (L i) hc
  have hs : c i*L i ≤ ∑j : Fin n,c j*L j :=
    Finset.single_le_sum (f:=fun j : Fin n=>c j*L j)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  change _ ≤ s.1.val.length b+∑j : Fin n,c j*L j
  omega

noncomputable def boundedSkeletonTerminal (M : ℕ)
    (s : BoundedMarkedGapSkeleton r α n M) : BoundedMarkedGapTerminal r α n M :=
  ⟨s.val.1,fun b=>(markedSkeleton_terminal_length_le_profile s.val b).trans (s.property b)⟩

noncomputable def boundedSkeletonHitProfile (M : ℕ)
    (s : BoundedMarkedGapSkeleton r α n M) : Fin n→ Fin (M+1) :=
  fun i=>⟨markedSkeletonHitProfile s.val i,Nat.lt_succ_of_le
    ((markedSkeletonHitProfile_le_profile_of_incident s.val i _ (Or.inl rfl)).trans
      (s.property (s.val.1.val.source i)))⟩

omit [Fintype F] in
@[simp] theorem boundedSkeletonTerminal_val (M : ℕ)
    (s : BoundedMarkedGapSkeleton r α n M) : (boundedSkeletonTerminal M s).val=s.val.1 := rfl

omit [Fintype F] in
@[simp] theorem boundedSkeletonHitProfile_val (M : ℕ)
    (s : BoundedMarkedGapSkeleton r α n M) (i : Fin n) :
    (boundedSkeletonHitProfile M s i).val=markedSkeletonHitProfile s.val i := rfl

/-- Zero gaps and no marked letters retain the SAME original terminal.
The profile is exactly its original length array. -/
noncomputable def boundedTerminalZeroSkeleton (M : ℕ)
    (T : BoundedMarkedGapTerminal r α n M) : BoundedMarkedGapSkeleton r α n M :=
  ⟨(T.val,fun _=>(0,[])),by
    intro b
    simpa only [markedGapSkeletonProfile,MarkedWordGaps.orientationLetterCount_eq,
      List.length_nil,List.sum_nil,zero_add,Nat.mul_zero,Finset.sum_const_zero,Nat.add_zero]
      using T.property b⟩

omit [Fintype F] in
theorem boundedTerminalZeroSkeleton_injective (M : ℕ) :
    Function.Injective (boundedTerminalZeroSkeleton (r:=r) (α:=α) (n:=n) M) := by
  intro T U he
  apply Subtype.ext
  exact congrArg (fun s : BoundedMarkedGapSkeleton r α n M=>s.val.1) he

instance boundedMarkedGapTerminal_finite (M : ℕ) :
    Finite (BoundedMarkedGapTerminal r α n M) :=
  Finite.of_injective (boundedTerminalZeroSkeleton M) (boundedTerminalZeroSkeleton_injective M)

noncomputable local instance boundedTerminalHitSumTerminalFintype (M : ℕ) :
    Fintype (BoundedMarkedGapTerminal r α n M):=Fintype.ofFinite _
noncomputable local instance boundedTerminalHitSumSkeletonFintype (M : ℕ) :
    Fintype (BoundedMarkedGapSkeleton r α n M):=Fintype.ofFinite _
noncomputable local instance boundedTerminalHitSumFiberFintype
    (T : MarkedGapTerminal r α n) (h : Fin n→ℕ) (M : ℕ) :
    Fintype (BoundedTerminalHitSkeleton T h M):=Fintype.ofFinite _

/-- Full inverse decomposition by the literal terminal and every actual
bounded hit profile. Empty fibers remain present in this finite family. -/
noncomputable def boundedSkeletonTerminalHitEquiv (M : ℕ) :
    BoundedMarkedGapSkeleton r α n M ≃
      (ΣT : BoundedMarkedGapTerminal r α n M,
        Σh : Fin n→ Fin (M+1),BoundedTerminalHitSkeleton T.val (fun i=>(h i).val) M) where
  toFun s := ⟨boundedSkeletonTerminal M s,boundedSkeletonHitProfile M s,
    ⟨s,⟨rfl,rfl⟩⟩⟩
  invFun z := z.2.2.val
  left_inv s := rfl
  right_inv z := by
    rcases z with ⟨⟨T,hT⟩,h,⟨⟨s,hs⟩,hterm,hhits⟩⟩
    change s.1=T at hterm
    subst T
    have hh : boundedSkeletonHitProfile M (⟨s,hs⟩ : BoundedMarkedGapSkeleton r α n M)=h := by
      funext i
      apply Fin.ext
      exact congrFun hhits i
    subst h
    rfl

omit [Fintype F] in
@[simp] theorem boundedSkeletonTerminalHitEquiv_symm_val (M : ℕ)
    (T : BoundedMarkedGapTerminal r α n M) (h : Fin n→ Fin (M+1))
    (s : BoundedTerminalHitSkeleton T.val (fun i=>(h i).val) M) :
    ((boundedSkeletonTerminalHitEquiv M).symm ⟨T,h,s⟩).val=s.val.val := rfl

/-- Exact arbitrary signed summation. Only actual bounded original
terminals and actual bounded terminal/hit fibers occur on the right. -/
theorem sum_boundedSkeleton_terminal_hit {A : Type*} [AddCommMonoid A]
    (M : ℕ) (f : MarkedGapSkeleton r α n→ A) :
    (∑s : BoundedMarkedGapSkeleton r α n M,f s.val)=
    ∑T : BoundedMarkedGapTerminal r α n M,∑h : Fin n→ Fin (M+1),
      ∑s : BoundedTerminalHitSkeleton T.val (fun i=>(h i).val) M,f s.val.val := by
  let D := ΣT : BoundedMarkedGapTerminal r α n M,
    Σh : Fin n→ Fin (M+1),BoundedTerminalHitSkeleton T.val (fun i=>(h i).val) M
  calc
    _=∑z : D,f z.2.2.val.val := by
      exact ((boundedSkeletonTerminalHitEquiv (r:=r) (α:=α) (n:=n) M).symm.sum_comp
        (fun s : BoundedMarkedGapSkeleton r α n M=>f s.val)).symm
    _=_:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro T _
      exact Fintype.sum_sigma _

end EllipsoidFitting.Graph.MultiWalkSource.RawCleanUnitState

end

/-! ## `marked_gap_long_cap_base_room` -/

section

/-! The actual logarithmic inverse cutoff fits the finite-feature base
reserve uniformly in every original source budget. The trace order and
auxiliary cap are both retained; their product is paid by dimension. -/
open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative

theorem mpLongInverseCap_le_log_multiple_of_budget {κ : ℝ} (hκ : 0 ≤ κ)
    {d N Dv : ℕ} (hlog : 1 ≤ Real.log (d : ℝ))
    (hbudget : ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ)) :
    (mpLongInverseCap κ d N : ℝ) ≤ (κ+2)*Real.log (d : ℝ) := by
  have hlog0 : 0 ≤ Real.log (d : ℝ):=by linarith
  have hceil : (Nat.ceil (κ*Real.log (d : ℝ)) : ℝ) ≤ κ*Real.log (d : ℝ)+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hκ hlog0)).le
  have hN : (N : ℝ) ≤ Real.log (d : ℝ) := by
    push_cast at hbudget
    nlinarith [(Nat.cast_nonneg Dv : (0 : ℝ) ≤ Dv),(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hmax : mpLongInverseCap κ d N ≤ N+Nat.ceil (κ*Real.log (d : ℝ)) := by
    dsimp only [mpLongInverseCap]
    omega
  have hmaxR : (mpLongInverseCap κ d N : ℝ) ≤
      (N : ℝ)+(Nat.ceil (κ*Real.log (d : ℝ)) : ℝ) := by exact_mod_cast hmax
  nlinarith

/-- For physical trace order2q there are4q literal copy profiles.
Consequently2*card(copy)*cap<=d, exactly the finite-feature requirement,
holds at the actual enlarged cap for every original logarithmic budget. -/
theorem eventually_trace_mpLongInverseCap_base_room (ε κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ) ≤ Real.log (d : ℝ) →
      8*sharpenedTraceOrder ε d*mpLongInverseCap κ d N ≤ d := by
  have hs:=(((Real.isLittleO_pow_log_id_atTop (n:=4)).const_mul_left
    (8*(κ+2))).comp_tendsto tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop,1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hq:=(sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one
  filter_upwards [hs,hl,hq,eventually_ge_atTop (1 : ℕ)] with d hs hl hq hd N Dv hbudget
  have hdR : (0 : ℝ) ≤ d:=Nat.cast_nonneg d
  have hlog : 0 ≤ Real.log (d : ℝ):=by linarith
  have hdim : 8*(κ+2)*Real.log (d : ℝ)^4 ≤ (d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hdR] using hs)
  have hqb : (sharpenedTraceOrder ε d : ℝ) ≤ Real.log (d : ℝ)^3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hlog 3),one_mul] using hq
  have hcap:=mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hmul:=mul_le_mul hqb hcap (Nat.cast_nonneg _) (pow_nonneg hlog 3)
  have hreal : 8*(sharpenedTraceOrder ε d : ℝ)*(mpLongInverseCap κ d N : ℝ) ≤ d := by
    calc
      _ ≤ 8*(Real.log (d : ℝ)^3*((κ+2)*Real.log (d : ℝ))) := by linarith only [hmul]
      _=8*(κ+2)*Real.log (d : ℝ)^4:=by ring
      _ ≤ d:=hdim
  exact_mod_cast hreal

end EllipsoidFitting.Graph.MPInverse

end
